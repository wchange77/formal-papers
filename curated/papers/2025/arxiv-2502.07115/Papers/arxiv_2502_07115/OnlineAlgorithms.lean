module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Jaillet, Jiashuo Jiang, Konstantina
   Mellou, Marco Molinaro, Chara Podimata, Zijie Zhou, "Online Scheduling for LLM Inference with
   KV Cache Constraints", arXiv:2502.07115 (v1), https://arxiv.org/abs/2502.07115v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07115.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Union

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Batching and Scheduling Algorithms (`MC-SF` and `MC-Benchmark`)

Formalization of Algorithm 1 (`MC-SF`, `sec:stochastic`, `alg:1`), completion-time feasibility
check equivalence (`predMemStep_le_iff_completion`), greedy longest feasible prefix selection
(`mcsfSelectBatch`), full schedule construction (`mcsfSchedule`), and Algorithm 2 (`MC-Benchmark`,
`app:num`, `alg:2`) from `arXiv:2502.07115v1` under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_07115

open scoped Papers.arxiv_2502_07115 Papers.arxiv_2502_07115.KVSchedule

/-! ### Predicted Memory Usage and Completion-Time Equivalence (`alg:1`) -/

section PredMem
variable {ι : Type*}

/-- Predicted KV-cache memory usage at step `t'` given already-started requests `started` and
candidate subset `U` starting at round `t` (`eqn:Constraint`). A previously started request
`started i = some p` belongs to `S^{(t)}` iff `p < t` and `t < p + (req i).outputLen`, clearing
its KV-cache memory once `t ≥ p + (req i).outputLen` (`model.tex`, `sec:stochastic`). -/
@[expose] def predMemStep [Fintype ι] [DecidableEq ι] (req : ι → KVRequest) (predOut : ι → ℕ)
    (started : ι → Option ℕ) (t : ℕ) (U : Finset ι) (t' : ℕ) : ℕ :=
  ∑ i : ι,
    match started i with
    | some p =>
        if p < t ∧ t < p + (req i).outputLen ∧ p < t' ∧ t' ≤ p + predOut i then
          (req i).promptSize + (t' - p)
        else 0
    | none =>
        if i ∈ U ∧ t < t' ∧ t' ≤ t + predOut i then (req i).promptSize + (t' - t) else 0

lemma predMemStep_def [Fintype ι] [DecidableEq ι] (req : ι → KVRequest) (predOut : ι → ℕ)
    (started : ι → Option ℕ) (t : ℕ) (U : Finset ι) (t' : ℕ) :
    predMemStep req predOut started t U t' =
      ∑ i : ι,
        match started i with
        | some p =>
            if p < t ∧ t < p + (req i).outputLen ∧ p < t' ∧ t' ≤ p + predOut i then
              (req i).promptSize + (t' - p)
            else 0
        | none =>
            if i ∈ U ∧ t < t' ∧ t' ≤ t + predOut i then (req i).promptSize + (t' - t) else 0 :=
  rfl

/-- Ongoing requests `S^{(t)}` at round `t`: requests started before `t` that have not yet
completed by round `t` (`t < p + (req i).outputLen`), clearing once `t ≥ p + (req i).outputLen`. -/
@[expose] def ongoingSet [Fintype ι] (req : ι → KVRequest) (started : ι → Option ℕ)
    (t : ℕ) : Finset ι :=
  Finset.univ.filter (fun i ↦ ∃ p, started i = some p ∧ p < t ∧ t < p + (req i).outputLen)

@[simp, grind =]
lemma mem_ongoingSet [Fintype ι] (req : ι → KVRequest) (started : ι → Option ℕ) (t : ℕ) (i : ι) :
    i ∈ ongoingSet req started t ↔
      ∃ p, started i = some p ∧ p < t ∧ t < p + (req i).outputLen := by
  simp [ongoingSet]

/-- Waiting requests `R^{(t)}` at round `t`: unstarted requests that have arrived by round `t`. -/
@[expose] def waitingSet [Fintype ι] (req : ι → KVRequest) (started : ι → Option ℕ)
    (t : ℕ) : Finset ι :=
  Finset.univ.filter (fun i ↦ started i = none ∧ (req i).arrival ≤ t)

@[simp, grind =]
lemma mem_waitingSet [Fintype ι] (req : ι → KVRequest) (started : ι → Option ℕ)
    (t : ℕ) (i : ι) :
    i ∈ waitingSet req started t ↔ started i = none ∧ (req i).arrival ≤ t := by
  simp [waitingSet]

/-- Monotonicity of `predMemStep` in the candidate batch `U`. -/
theorem predMemStep_mono_subset [Fintype ι] [DecidableEq ι] (req : ι → KVRequest)
    (predOut : ι → ℕ) (started : ι → Option ℕ) (t t' : ℕ) {U₁ U₂ : Finset ι}
    (hsub : U₁ ⊆ U₂) :
    predMemStep req predOut started t U₁ t' ≤ predMemStep req predOut started t U₂ t' := by
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  cases started i with
  | some p => exact le_rfl
  | none =>
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 ⟨hsub h1.1, h1.2⟩
      · exact Nat.zero_le _
      · exact le_rfl

/-- Equivalence between checking `predMemStep ... U t' ≤ M` for all `t' ≥ t + 1` and checking it
only at predicted completion times `p_j + predOut j` for `j ∈ S^{(t)} ∪ U` (`alg:1` line 66). -/
theorem predMemStep_le_iff_completion [Fintype ι] [DecidableEq ι] {M : ℕ} {req : ι → KVRequest}
    {predOut : ι → ℕ} {started : ι → Option ℕ} {t : ℕ} {U : Finset ι}
    (hU : ∀ i ∈ U, started i = none)
    (hpos : ∀ i, 1 ≤ predOut i)
    (hpred : ∀ i, (req i).outputLen ≤ predOut i)
    (hongoing : ∀ t' ≥ t + 1, predMemStep req predOut started t ∅ t' ≤ M) :
    (∀ t' ≥ t + 1, predMemStep req predOut started t U t' ≤ M) ↔
      (∀ j ∈ ongoingSet req started t ∪ U,
        predMemStep req predOut started t U
          ((match started j with | some p => p | none => t) + predOut j) ≤ M) := by
  constructor
  · intro hall j hj
    rcases Finset.mem_union.mp hj with hjS | hjU
    · obtain ⟨p, hp, _, hlt⟩ := (mem_ongoingSet req started t j).mp hjS
      have hpo := hpred j
      rw [hp]; exact hall (p + predOut j) (by omega)
    · rw [hU j hjU]; have hp := hpos j; exact hall (t + predOut j) (by omega)
  · intro hcomp t' ht'
    let isAct : ι → Prop := fun i ↦
      match started i with
      | some p => p < t ∧ t < p + (req i).outputLen ∧ p < t' ∧ t' ≤ p + predOut i
      | none => i ∈ U ∧ t < t' ∧ t' ≤ t + predOut i
    have : DecidablePred isAct := fun i ↦ by dsimp [isAct]; cases started i <;> infer_instance
    let A : Finset ι := Finset.univ.filter isAct
    by_cases hUact : ∃ i ∈ A, started i = none
    · have hAne : A.Nonempty := ⟨hUact.choose, hUact.choose_spec.1⟩
      let comp : ι → ℕ :=
        fun i ↦ (match started i with | some p => p | none => t) + predOut i
      obtain ⟨j₀, hj₀A, hj₀min⟩ := Finset.exists_min_image A comp hAne
      have hj₀act : isAct j₀ := (Finset.mem_filter.mp hj₀A).2
      have ht'_le : t' ≤ (match started j₀ with | some p => p | none => t) + predOut j₀ := by
        dsimp [isAct] at hj₀act
        cases hst : started j₀ <;> rw [hst] at hj₀act
        · exact hj₀act.2.2
        · exact hj₀act.2.2.2
      have hj₀mem : j₀ ∈ ongoingSet req started t ∪ U := by
        apply Finset.mem_union.mpr
        dsimp [isAct] at hj₀act
        cases hst : started j₀ <;> rw [hst] at hj₀act
        · exact Or.inr hj₀act.1
        · exact Or.inl ((mem_ongoingSet req started t j₀).mpr ⟨_, hst, hj₀act.1, hj₀act.2.1⟩)
      obtain ⟨tj₀, htj₀⟩ : ∃ tj₀, (match started j₀ with | some p => p | none => t) = tj₀ :=
        ⟨_, rfl⟩
      rw [htj₀] at ht'_le
      refine le_trans (Finset.sum_le_sum (fun i _ ↦ ?_)) (hcomp j₀ hj₀mem)
      rw [htj₀]
      by_cases hiA : i ∈ A
      · have hiact : isAct i := (Finset.mem_filter.mp hiA).2
        have hcomp_le : comp j₀ ≤ comp i := hj₀min i hiA
        dsimp [isAct, comp] at hiact hcomp_le
        rw [htj₀] at hcomp_le; clear htj₀
        cases hst : started i with
        | none =>
            rw [hst] at hiact hcomp_le; dsimp only at hiact hcomp_le ⊢
            rcases hiact with ⟨hiU, ht_lt, ht_le⟩
            have hcond : i ∈ U ∧ t < tj₀ + predOut j₀ ∧ tj₀ + predOut j₀ ≤ t + predOut i :=
              ⟨hiU, by omega, by omega⟩
            simp only [hiU, ht_lt, ht_le, hcond, and_self, ↓reduceIte]
            omega
        | some p =>
            rw [hst] at hiact hcomp_le; dsimp only at hiact hcomp_le ⊢
            rcases hiact with ⟨hp_t, ht_out, hp_lt, hp_le⟩
            have hcond : p < t ∧ t < p + (req i).outputLen ∧
                p < tj₀ + predOut j₀ ∧ tj₀ + predOut j₀ ≤ p + predOut i :=
              ⟨hp_t, ht_out, by omega, by omega⟩
            simp only [hp_t, ht_out, hp_lt, hp_le, hcond, and_self, ↓reduceIte]
            omega
      · clear htj₀
        have hnot : ¬ isAct i := fun h ↦ hiA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        dsimp [isAct] at hnot
        cases hst : started i <;> rw [hst] at hnot <;> dsimp only at hnot ⊢
        · split_ifs <;> omega
        · split_ifs <;> omega
    · push Not at hUact
      have hEq : predMemStep req predOut started t U t' =
          predMemStep req predOut started t ∅ t' := by
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        cases hst : started i with
        | some p => rfl
        | none =>
            have hnotA : i ∉ A := fun hiA ↦ hUact i hiA hst
            have hnot : ¬ isAct i := fun h ↦ hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            dsimp [isAct] at hnot; rw [hst] at hnot; simp [hnot]
      rw [hEq]; exact hongoing t' ht'

end PredMem

/-! ### Greedy Prefix Selection and General Round-Based Scheduler (`alg:1`, `alg:2`) -/

section GreedyScheduler
variable {ι : Type*}

/-- Lexicographic order on `(key i, i)` used to break ties deterministically in `MC-SF` and
`MC-Benchmark`. -/
@[expose] def lexNatLe [LinearOrder ι] (key : ι → ℕ) (i j : ι) : Prop :=
  key i < key j ∨ (key i = key j ∧ i ≤ j)

lemma lexNatLe_iff [LinearOrder ι] (key : ι → ℕ) (i j : ι) :
    lexNatLe key i j ↔ key i < key j ∨ (key i = key j ∧ i ≤ j) := Iff.rfl

/-- Ascending order on `(predOut i, i)` used by `MC-SF` (`alg:1`). -/
@[expose] def mcsfLe [LinearOrder ι] (predOut : ι → ℕ) (i j : ι) : Prop :=
  lexNatLe predOut i j

/-- Ascending order on `((req i).arrival, i)` used by `MC-Benchmark` (`alg:2`). -/
@[expose] def mcbLe [LinearOrder ι] (req : ι → KVRequest) (i j : ι) : Prop :=
  lexNatLe (fun i ↦ (req i).arrival) i j

/-- Transitivity of `lexNatLe key`. -/
scoped instance instIsTransLexNatLe [LinearOrder ι] (key : ι → ℕ) : IsTrans ι (lexNatLe key) where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩

/-- Antisymmetry of `lexNatLe key`. -/
scoped instance instStdAntisymmLexNatLe [LinearOrder ι] (key : ι → ℕ) :
    Std.Antisymm (lexNatLe key) where
  antisymm a b hab hba := by
    rcases hab with h1 | ⟨_, h2⟩ <;> rcases hba with h3 | ⟨_, h4⟩
    · omega
    · omega
    · omega
    · exact le_antisymm h2 h4

/-- Totality of `lexNatLe key`. -/
scoped instance instStdTotalLexNatLe [LinearOrder ι] (key : ι → ℕ) : Std.Total (lexNatLe key) where
  total a b := by
    rcases lt_trichotomy (key a) (key b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)

/-- Decidability of `lexNatLe key`. -/
scoped instance instDecidableRelLexNatLe [LinearOrder ι] (key : ι → ℕ) :
    DecidableRel (lexNatLe key) :=
  fun i j ↦ inferInstanceAs (Decidable (key i < key j ∨ (key i = key j ∧ i ≤ j)))

/-- A candidate batch `U` at round `t` is feasible if predicted memory never exceeds `M` at any
future step `t' ≥ t + 1` (`eqn:Constraint`). -/
@[expose] def IsBatchFeasible [Fintype ι] [DecidableEq ι] (M : ℕ) (req : ι → KVRequest)
    (predOut : ι → ℕ) (started : ι → Option ℕ) (t : ℕ) (U : Finset ι) : Prop :=
  ∀ t' ≥ t + 1, predMemStep req predOut started t U t' ≤ M

/-- Upper bound on predicted completion steps across all requests at round `t`. -/
@[expose] def maxPredHorizon [Fintype ι] (predOut : ι → ℕ) (started : ι → Option ℕ)
    (t : ℕ) : ℕ :=
  Finset.univ.sup (fun i ↦
    max (t + predOut i) (match started i with | some p => p + predOut i | none => 0))

lemma maxPredHorizon_def [Fintype ι] (predOut : ι → ℕ) (started : ι → Option ℕ) (t : ℕ) :
    maxPredHorizon predOut started t =
      Finset.univ.sup (fun i ↦
        max (t + predOut i) (match started i with | some p => p + predOut i | none => 0)) := rfl

/-- Equivalence between `IsBatchFeasible` over all `t' ≥ t + 1` and over `Icc (t + 1)
(maxPredHorizon predOut started t)`. -/
theorem isBatchFeasible_iff_bounded [Fintype ι] [DecidableEq ι] (M : ℕ)
    (req : ι → KVRequest) (predOut : ι → ℕ) (started : ι → Option ℕ) (t : ℕ) (U : Finset ι) :
    IsBatchFeasible M req predOut started t U ↔
      ∀ t' ∈ Finset.Icc (t + 1) (maxPredHorizon predOut started t),
        predMemStep req predOut started t U t' ≤ M := by
  refine ⟨fun hall t' ht' ↦ hall t' (Finset.mem_Icc.mp ht').1, fun hbnd t' ht' ↦ ?_⟩
  by_cases hle : t' ≤ maxPredHorizon predOut started t
  · exact hbnd t' (Finset.mem_Icc.mpr ⟨ht', hle⟩)
  · have hz : predMemStep req predOut started t U t' = 0 := by
      refine Finset.sum_eq_zero (fun i _ ↦ ?_)
      have hi : max (t + predOut i)
          (match started i with | some p => p + predOut i | none => 0) ≤
          maxPredHorizon predOut started t :=
        Finset.le_sup (f := fun j ↦
          max (t + predOut j) (match started j with | some p => p + predOut j | none => 0))
          (Finset.mem_univ i)
      cases hst : started i <;> rw [hst] at hi <;> dsimp only at hi
      · simp only [ite_eq_right_iff]; intro hact; omega
      · simp only [ite_eq_right_iff]; intro hact; omega
    rw [hz]; exact Nat.zero_le _

/-- Decidability instance for `IsBatchFeasible`. -/
scoped instance instDecidableIsBatchFeasible [Fintype ι] [DecidableEq ι] (M : ℕ)
    (req : ι → KVRequest) (predOut : ι → ℕ) (started : ι → Option ℕ) (t : ℕ) (U : Finset ι) :
    Decidable (IsBatchFeasible M req predOut started t U) :=
  decidable_of_iff _ (isBatchFeasible_iff_bounded M req predOut started t U).symm

/-- Antitonicity of `IsBatchFeasible` in the candidate subset `U`. -/
theorem isBatchFeasible_antitone [Fintype ι] [DecidableEq ι] {M : ℕ} {req : ι → KVRequest}
    {predOut : ι → ℕ} {started : ι → Option ℕ} {t : ℕ} {U₁ U₂ : Finset ι}
    (hsub : U₁ ⊆ U₂) (hfeas : IsBatchFeasible M req predOut started t U₂) :
    IsBatchFeasible M req predOut started t U₁ :=
  fun t' ht' ↦ le_trans (predMemStep_mono_subset req predOut started t t' hsub) (hfeas t' ht')

/-- Waiting requests at round `t` sorted in ascending order of `(key i, i)`. -/
@[expose] def sortedWaitingBy [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (req : ι → KVRequest) (started : ι → Option ℕ) (t : ℕ) : List ι :=
  (waitingSet req started t).sort (lexNatLe key)

/-- Greedy prefix loop (`alg:1` lines 65-74, `alg:2` lines 24-33): scans a candidate list in
order, adding requests while `IsBatchFeasible` holds and breaking upon the first violation. -/
@[expose] def greedyPrefixLoop [Fintype ι] [DecidableEq ι] (M : ℕ) (req : ι → KVRequest)
    (predOut : ι → ℕ) (started : ι → Option ℕ) (t : ℕ) (acc : Finset ι) : List ι → Finset ι
  | [] => acc
  | i :: rest =>
      if IsBatchFeasible M req predOut started t (insert i acc) then
        greedyPrefixLoop M req predOut started t (insert i acc) rest
      else
        acc

/-- Batch `U^{(t)}` selected at round `t` by sorting `R^{(t)}` via `(key i, i)` and taking the
longest feasible prefix (`eqn:Selection`). -/
@[expose] def greedySelectBatchBy [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) (started : ι → Option ℕ)
    (t : ℕ) : Finset ι :=
  greedyPrefixLoop M req predOut started t ∅ (sortedWaitingBy key req started t)

/-- `MC-SF` batch selection `U^{(t)}` sorting `R^{(t)}` by `(predOut i, i)` (`eqn:Selection`). -/
@[expose] def mcsfSelectBatch [Fintype ι] [LinearOrder ι] (M : ℕ) (req : ι → KVRequest)
    (predOut : ι → ℕ) (started : ι → Option ℕ) (t : ℕ) : Finset ι :=
  greedySelectBatchBy predOut M req predOut started t

private theorem greedyPrefixLoop_spec [Fintype ι] [DecidableEq ι] (M : ℕ) (req : ι → KVRequest)
    (predOut : ι → ℕ) (started : ι → Option ℕ) (t : ℕ) :
    ∀ (L : List ι) (acc : Finset ι),
      ∃ k ≤ L.length,
        greedyPrefixLoop M req predOut started t acc L = acc ∪ (L.take k).toFinset ∧
        (IsBatchFeasible M req predOut started t acc →
          ∀ j ≤ k, IsBatchFeasible M req predOut started t (acc ∪ (L.take j).toFinset)) ∧
        (∀ hk : k < L.length,
          ¬ IsBatchFeasible M req predOut started t
            (insert L[k] (acc ∪ (L.take k).toFinset)))
  | [], acc => by
      refine ⟨0, le_rfl, by simp [greedyPrefixLoop], fun h j hj ↦ ?_, fun hk ↦ by simp at hk⟩
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj; subst hj0; simpa using h
  | x :: rest, acc => by
      dsimp [greedyPrefixLoop]
      split_ifs with hfeas
      · obtain ⟨k, hklen, heq, hpref, hfail⟩ :=
          greedyPrefixLoop_spec M req predOut started t rest (insert x acc)
        have hcons : ∀ m, insert x acc ∪ (rest.take m).toFinset =
            acc ∪ ((x :: rest).take (m + 1)).toFinset := by
          intro m; rw [List.take_succ_cons, List.toFinset_cons]
          ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        refine ⟨k + 1, Nat.succ_le_succ hklen, by rw [heq, hcons], fun hacc j hj ↦ ?_, fun hk ↦ ?_⟩
        · cases j with
          | zero => simpa using hacc
          | succ j' => rw [← hcons]; exact hpref hfeas j' (Nat.le_of_succ_le_succ hj)
        · have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
          have hf := hfail hk'; rw [hcons] at hf; simpa using hf
      · refine ⟨0, Nat.zero_le _, by simp, fun h j hj ↦ ?_, fun _ ↦ by simpa using hfeas⟩
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj; subst hj0; simpa using h

private theorem mem_sortedWaitingBy_iff [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (req : ι → KVRequest) (started : ι → Option ℕ) (t : ℕ) (i : ι) :
    i ∈ sortedWaitingBy key req started t ↔ i ∈ waitingSet req started t := by
  rw [sortedWaitingBy, ← List.mem_toFinset, Finset.sort_toFinset]

/-- Every request in `greedySelectBatchBy` belongs to `waitingSet`. -/
theorem greedySelectBatchBy_subset_waiting [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) (started : ι → Option ℕ) (t : ℕ) :
    greedySelectBatchBy key M req predOut started t ⊆ waitingSet req started t := by
  obtain ⟨k, _, heq, _, _⟩ :=
    greedyPrefixLoop_spec M req predOut started t (sortedWaitingBy key req started t) ∅
  rw [greedySelectBatchBy, heq, Finset.empty_union]
  intro i hi; rw [List.mem_toFinset] at hi
  exact (mem_sortedWaitingBy_iff key req started t i).mp (List.mem_of_mem_take hi)

/-- `mcsfSelectBatch` is a subset of `waitingSet`. -/
theorem mcsfSelectBatch_subset_waiting [Fintype ι] [LinearOrder ι] (M : ℕ)
    (req : ι → KVRequest) (predOut : ι → ℕ) (started : ι → Option ℕ) (t : ℕ) :
    mcsfSelectBatch M req predOut started t ⊆ waitingSet req started t :=
  greedySelectBatchBy_subset_waiting predOut M req predOut started t

/-- `mcsfSelectBatch` is batch-feasible whenever the empty batch is feasible (`alg:1`). -/
theorem mcsfSelectBatch_feasible [Fintype ι] [LinearOrder ι] {M : ℕ} {req : ι → KVRequest}
    {predOut : ι → ℕ} {started : ι → Option ℕ} {t : ℕ}
    (hongoing : IsBatchFeasible M req predOut started t ∅) :
    IsBatchFeasible M req predOut started t (mcsfSelectBatch M req predOut started t) := by
  obtain ⟨k, _, heq, hpref, _⟩ :=
    greedyPrefixLoop_spec M req predOut started t (sortedWaitingBy predOut req started t) ∅
  rw [mcsfSelectBatch, greedySelectBatchBy, heq]; exact hpref hongoing k le_rfl

/-- `mcsfSelectBatch` equals the longest feasible prefix of `R^{(t)}` sorted in ascending order
of `(predOut i, i)` (`eqn:Selection`). -/
theorem mcsfSelectBatch_eq_longest_feasible_prefix [Fintype ι] [LinearOrder ι] {M : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ} {started : ι → Option ℕ} {t : ℕ}
    (hongoing : IsBatchFeasible M req predOut started t ∅) :
    let L := sortedWaitingBy predOut req started t
    ∃ k ≤ L.length,
      mcsfSelectBatch M req predOut started t = (L.take k).toFinset ∧
      (∀ j ≤ L.length, IsBatchFeasible M req predOut started t (L.take j).toFinset ↔ j ≤ k) := by
  dsimp only
  set L := sortedWaitingBy predOut req started t
  obtain ⟨k, hklen, heq, hpref, hfail⟩ := greedyPrefixLoop_spec M req predOut started t L ∅
  rw [Finset.empty_union] at heq
  refine ⟨k, hklen, ?_, fun j hjlen ↦ ⟨fun hjfeas ↦ ?_, fun hjk ↦ ?_⟩⟩
  · rw [mcsfSelectBatch, greedySelectBatchBy, heq]
  · by_contra hgt
    have hklt : k < L.length := by omega
    have hk1le : k + 1 ≤ j := by omega
    have hsub : insert L[k] (L.take k).toFinset ⊆ (L.take j).toFinset := by
      have htake : insert L[k] (L.take k).toFinset = (L.take (k + 1)).toFinset := by
        rw [List.take_add_one, List.getElem?_eq_getElem hklt]
        ext y
        simp only [Finset.mem_insert, List.mem_toFinset, Option.toList_some, List.mem_append,
          List.mem_singleton, or_comm]
      rw [htake]; intro y hy; rw [List.mem_toFinset] at hy ⊢
      exact List.mem_of_mem_take (by rwa [List.take_take, Nat.min_eq_left hk1le])
    have hf := hfail hklt; rw [Finset.empty_union] at hf
    exact hf (isBatchFeasible_antitone hsub hjfeas)
  · have h := hpref hongoing j hjk; rwa [Finset.empty_union] at h

/-- If a waiting request `i` is not selected by `greedySelectBatchBy`, then some waiting request `x`
with `lexNatLe key x i` fails batch feasibility when added to the selected prefix. -/
theorem greedySelectBatchBy_not_mem_imp [Fintype ι] [LinearOrder ι] {key : ι → ℕ} {M : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ} {started : ι → Option ℕ} {t : ℕ} {i : ι}
    (hwait : i ∈ waitingSet req started t)
    (hnot : i ∉ greedySelectBatchBy key M req predOut started t) :
    ∃ x ∈ waitingSet req started t,
      lexNatLe key x i ∧
      ¬ IsBatchFeasible M req predOut started t
        (insert x (greedySelectBatchBy key M req predOut started t)) := by
  set L := sortedWaitingBy key req started t
  obtain ⟨k, _, heq, _, hfail⟩ := greedyPrefixLoop_spec M req predOut started t L ∅
  rw [Finset.empty_union] at heq
  have hiL : i ∈ L := (mem_sortedWaitingBy_iff key req started t i).mpr hwait
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hiL
  have hk_le_idx : k ≤ idx := by
    by_contra hlt; apply hnot
    rw [greedySelectBatchBy, heq, List.mem_toFinset]
    have hidxk : idx < (L.take k).length := by simp [List.length_take]; omega
    have hget : (L.take k)[idx] = L[idx] := List.getElem_take
    rw [← hget]; exact List.getElem_mem hidxk
  have hklt : k < L.length := lt_of_le_of_lt hk_le_idx hidx
  have hxwait : L[k] ∈ waitingSet req started t :=
    (mem_sortedWaitingBy_iff key req started t L[k]).mp (List.getElem_mem hklt)
  have hle : lexNatLe key L[k] L[idx] := by
    rcases eq_or_lt_of_le hk_le_idx with rfl | hlt
    · exact Or.inr ⟨rfl, le_rfl⟩
    · exact List.pairwise_iff_getElem.mp (Finset.pairwise_sort _ _) k idx hklt hidx hlt
  have hf := hfail hklt; rw [Finset.empty_union, ← heq] at hf
  exact ⟨L[k], hxwait, hle, hf⟩

/-- Greedy non-selection property for `mcsfSelectBatch`: if `i ∈ R^{(t)} \ U^{(t)}`, then some
`x ∈ R^{(t)}` with `mcsfLe predOut x i` (in particular `predOut x ≤ predOut i`) violates
feasibility when added to `U^{(t)}`. -/
theorem mcsfSelectBatch_not_mem_imp [Fintype ι] [LinearOrder ι] {M : ℕ} {req : ι → KVRequest}
    {predOut : ι → ℕ} {started : ι → Option ℕ} {t : ℕ} {i : ι}
    (hwait : i ∈ waitingSet req started t)
    (hnot : i ∉ mcsfSelectBatch M req predOut started t) :
    ∃ x ∈ waitingSet req started t,
      mcsfLe predOut x i ∧
      ¬ IsBatchFeasible M req predOut started t
        (insert x (mcsfSelectBatch M req predOut started t)) :=
  greedySelectBatchBy_not_mem_imp hwait hnot

/-- When all waiting requests preceding `i` have prompt size at most `(req i).promptSize` (for
instance when prompt sizes are uniform), `i ∈ R^{(t)} \ U^{(t)}` implies that adding `i` itself
to `U^{(t)}` violates batch feasibility. -/
theorem mcsfSelectBatch_not_mem_imp_insert_infeasible [Fintype ι] [LinearOrder ι] {M : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ} {started : ι → Option ℕ} {t : ℕ} {i : ι}
    (hwait : i ∈ waitingSet req started t)
    (hnot : i ∉ mcsfSelectBatch M req predOut started t)
    (hprompt : ∀ x ∈ waitingSet req started t,
      mcsfLe predOut x i → (req x).promptSize ≤ (req i).promptSize) :
    ¬ IsBatchFeasible M req predOut started t
      (insert i (mcsfSelectBatch M req predOut started t)) := by
  obtain ⟨x, hxwait, hxle, hxfail⟩ := mcsfSelectBatch_not_mem_imp hwait hnot
  set U := mcsfSelectBatch M req predOut started t
  by_cases hxi : x = i
  · subst hxi; exact hxfail
  · by_cases hxU : x ∈ U
    · have heq : insert x U = U := Finset.insert_eq_of_mem hxU
      rw [heq] at hxfail
      exact fun hifeas ↦ hxfail (isBatchFeasible_antitone (Finset.subset_insert i U) hifeas)
    · have hps : (req x).promptSize ≤ (req i).promptSize := hprompt x hxwait hxle
      have hpo : predOut x ≤ predOut i := by rcases hxle with h1 | ⟨h1, _⟩ <;> omega
      have hstx : started x = none := ((mem_waitingSet req started t x).mp hxwait).1
      have hsti : started i = none := ((mem_waitingSet req started t i).mp hwait).1
      intro hifeas; apply hxfail; intro t' ht'
      refine le_trans ?_ (hifeas t' ht')
      rw [predMemStep, predMemStep, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      refine Nat.add_le_add ?_ ?_
      · simp only [hstx, hsti, Finset.mem_insert, true_or, true_and]
        split_ifs <;> omega
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hxi, Finset.mem_univ i⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩)]
        refine Nat.add_le_add ?_ ?_
        · rw [hstx, hsti]; dsimp only
          simp only [Finset.mem_insert, Ne.symm hxi, false_or, hnot, false_and, ↓reduceIte]
          exact Nat.zero_le _
        · have herase : (Finset.univ.erase x).erase i = (Finset.univ.erase i).erase x :=
            Finset.erase_right_comm
          rw [herase]
          refine Finset.sum_le_sum (fun j hj ↦ ?_)
          have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hjx : j ≠ x := (Finset.mem_erase.mp hj).1
          cases started j <;> simp [hjx, hji]

/-- Update the `started` map after round `t` by recording start time `t` for requests in `U`. -/
@[expose] def advanceStarted [DecidableEq ι] (started : ι → Option ℕ) (t : ℕ)
    (U : Finset ι) : ι → Option ℕ :=
  fun i ↦ match started i with
    | some p => some p
    | none => if i ∈ U then some t else none

/-- Run the greedy scheduler for rounds `0, 1, ..., T`, returning the `started` map after round
`T`. -/
@[expose] def greedyRunRounds [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) : ℕ → (ι → Option ℕ)
  | 0 =>
      let st₀ : ι → Option ℕ := fun _ ↦ none
      advanceStarted st₀ 0 (greedySelectBatchBy key M req predOut st₀ 0)
  | t + 1 =>
      let st := greedyRunRounds key M req predOut t
      advanceStarted st (t + 1) (greedySelectBatchBy key M req predOut st (t + 1))

/-- State of the `started` map at the start of round `t` (before selecting batch `U^{(t)}`). -/
@[expose] def greedyStateBefore [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) : ℕ → (ι → Option ℕ)
  | 0 => fun _ ↦ none
  | t + 1 => greedyRunRounds key M req predOut t

/-- Sufficient scheduling horizon `T_horizon` guaranteed to schedule every request. -/
@[expose] def greedyHorizon [Fintype ι] (req : ι → KVRequest) (predOut : ι → ℕ) : ℕ :=
  Finset.univ.sup (fun i ↦ (req i).arrival) + (∑ i : ι, predOut i) + Fintype.card ι

/-- Full schedule produced by the greedy rule sorted by `(key i, i)` over `greedyHorizon`. -/
@[expose] def greedyScheduleBy [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) : KVSchedule ι where
  start i := (greedyRunRounds key M req predOut (greedyHorizon req predOut) i).getD 0

/-- Full schedule produced by Algorithm 1 (`MC-SF`, `alg:1`). -/
@[expose] def mcsfSchedule [Fintype ι] [LinearOrder ι] (M : ℕ) (req : ι → KVRequest)
    (predOut : ι → ℕ) : KVSchedule ι :=
  greedyScheduleBy predOut M req predOut

/-- Full schedule produced by Algorithm 2 (`MC-Benchmark`, `alg:2`). -/
@[expose] def mcBenchmarkSchedule [Fintype ι] [LinearOrder ι] (M : ℕ)
    (req : ι → KVRequest) : KVSchedule ι :=
  greedyScheduleBy (fun i ↦ (req i).arrival) M req (fun i ↦ (req i).outputLen)

private theorem greedyRunRounds_self_of_mem_selectBatch [Fintype ι] [LinearOrder ι]
    (key : ι → ℕ) (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) (t : ℕ) {j : ι}
    (hbef : greedyStateBefore key M req predOut t j = none)
    (hsel : j ∈ greedySelectBatchBy key M req predOut (greedyStateBefore key M req predOut t) t) :
    greedyRunRounds key M req predOut t j = some t := by
  cases t with
  | zero =>
      change advanceStarted (greedyStateBefore key M req predOut 0) 0
        (greedySelectBatchBy key M req predOut (greedyStateBefore key M req predOut 0) 0) j = some 0
      simp [advanceStarted, hbef, hsel]
  | succ m =>
      change advanceStarted (greedyStateBefore key M req predOut (m + 1)) (m + 1)
        (greedySelectBatchBy key M req predOut (greedyStateBefore key M req predOut (m + 1)) (m +
          1))
        j = some (m + 1)
      simp [advanceStarted, hbef, hsel]

private theorem predMemStep_advanceStarted_le [Fintype ι] [DecidableEq ι] (req : ι → KVRequest)
    (predOut : ι → ℕ) (started : ι → Option ℕ) (t : ℕ) (U : Finset ι) (t' : ℕ)
    (hstarted : ∀ i p, started i = some p → p < t) :
    predMemStep req predOut (advanceStarted started t U) (t + 1) ∅ t' ≤
      predMemStep req predOut started t U t' := by
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  cases hst : started i with
  | some p =>
      have hp := hstarted i p hst
      simp only [advanceStarted, hst]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 ⟨hp, by omega, h1.2.2.1, h1.2.2.2⟩
      · exact Nat.zero_le _
      · exact le_rfl
  | none =>
      simp only [advanceStarted, hst]
      by_cases hiU : i ∈ U
      · simp only [hiU, ↓reduceIte, true_and]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 ⟨h1.2.2.1, h1.2.2.2⟩
        · exact Nat.zero_le _
        · exact le_rfl
      · simp [hiU]

private theorem greedyRunRounds_invariant [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) (T : ℕ) :
    (∀ i p, greedyRunRounds key M req predOut T i = some p → p ≤ T ∧ (req i).arrival ≤ p) ∧
    IsBatchFeasible M req predOut (greedyRunRounds key M req predOut T) (T + 1) ∅ := by
  induction T with
  | zero =>
      dsimp [greedyRunRounds]
      set st₀ : ι → Option ℕ := fun _ ↦ none
      refine ⟨fun i p hp ↦ ?_, fun t' ht' ↦ ?_⟩
      · dsimp [advanceStarted, st₀] at hp; split_ifs at hp with hiU; cases hp
        exact ⟨le_rfl, ((mem_waitingSet req st₀ 0 i).mp
          (greedySelectBatchBy_subset_waiting key M req predOut st₀ 0 hiU)).2⟩
      · refine le_trans (predMemStep_advanceStarted_le req predOut st₀ 0 _ t'
          (fun _ _ h ↦ by simp [st₀] at h)) ?_
        obtain ⟨k, _, heq, hpref, _⟩ :=
          greedyPrefixLoop_spec M req predOut st₀ 0 (sortedWaitingBy key req st₀ 0) ∅
        have h0 : IsBatchFeasible M req predOut st₀ 0 ∅ := fun s _ ↦ by
          have hz : predMemStep req predOut st₀ 0 ∅ s = 0 :=
            Finset.sum_eq_zero (fun _ _ ↦ by simp [st₀])
          rw [hz]; exact Nat.zero_le _
        have hf := hpref h0 k le_rfl
        rw [Finset.empty_union] at heq hf
        rw [greedySelectBatchBy, heq]
        exact hf t' (by omega)
  | succ t ih =>
      obtain ⟨ih_st, ih_mem⟩ := ih
      dsimp [greedyRunRounds]
      set st := greedyRunRounds key M req predOut t
      refine ⟨fun i p hp ↦ ?_, fun t' ht' ↦ ?_⟩
      · dsimp [advanceStarted] at hp
        cases hst : st i with
        | some q =>
            rw [hst] at hp; cases hp
            exact ⟨Nat.le_succ_of_le (ih_st i p hst).1, (ih_st i p hst).2⟩
        | none =>
            rw [hst] at hp; split_ifs at hp with hiU; cases hp
            exact ⟨le_rfl, ((mem_waitingSet req st (t + 1) i).mp
              (greedySelectBatchBy_subset_waiting key M req predOut st (t + 1) hiU)).2⟩
      · refine le_trans (predMemStep_advanceStarted_le req predOut st (t + 1) _ t'
          (fun j p hj ↦ Nat.lt_succ_of_le (ih_st j p hj).1)) ?_
        obtain ⟨k, _, heq, hpref, _⟩ :=
          greedyPrefixLoop_spec M req predOut st (t + 1) (sortedWaitingBy key req st (t + 1)) ∅
        have hf := hpref ih_mem k le_rfl
        rw [Finset.empty_union] at heq hf
        rw [greedySelectBatchBy, heq]
        exact hf t' (by omega)

private theorem greedyRunRounds_mono [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {i : ι} {p : ℕ} (hp : greedyRunRounds key M req predOut t₁ i = some p) :
    greedyRunRounds key M req predOut t₂ i = some p := by
  induction hle with
  | refl => exact hp
  | @step m _ ih => dsimp [greedyRunRounds, advanceStarted]; rw [ih]

private theorem greedyStateBefore_spec [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) (t : ℕ) :
    (∀ i p, greedyStateBefore key M req predOut t i = some p → p < t ∧ (req i).arrival ≤ p) ∧
    IsBatchFeasible M req predOut (greedyStateBefore key M req predOut t) t ∅ := by
  cases t with
  | zero =>
      refine ⟨fun i p hp ↦ by simp [greedyStateBefore] at hp, fun t' _ ↦ ?_⟩
      have hz : predMemStep req predOut (greedyStateBefore key M req predOut 0) 0 ∅ t' = 0 :=
        Finset.sum_eq_zero (fun _ _ ↦ by simp [greedyStateBefore])
      rw [hz]; exact Nat.zero_le _
  | succ m =>
      obtain ⟨h1, h2⟩ := greedyRunRounds_invariant key M req predOut m
      exact ⟨fun i p hp ↦ ⟨Nat.lt_succ_of_le (h1 i p hp).1, (h1 i p hp).2⟩, h2⟩

private theorem greedyStateBefore_eq_none_of_le [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) {T t : ℕ} {i : ι} {p : ℕ}
    (htp : t ≤ p) (htT : t ≤ T) (hstT : greedyRunRounds key M req predOut T i = some p) :
    greedyStateBefore key M req predOut t i = none := by
  cases hstt : greedyStateBefore key M req predOut t i with
  | none => rfl
  | some q =>
      exfalso
      have hqlt : q < t := ((greedyStateBefore_spec key M req predOut t).1 i q hstt).1
      have hqT : greedyRunRounds key M req predOut T i = some q := by
        cases t with
        | zero => simp [greedyStateBefore] at hstt
        | succ m => exact greedyRunRounds_mono key M req predOut (by omega) hstt
      rw [hstT] at hqT; cases hqT; omega

private theorem greedyRunRounds_eq_some_at_start [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) {T : ℕ} {i : ι} {p : ℕ}
    (hpT : p ≤ T) (hstT : greedyRunRounds key M req predOut T i = some p) :
    greedyRunRounds key M req predOut p i = some p := by
  cases hrun : greedyRunRounds key M req predOut p i with
  | some q =>
      have hq := greedyRunRounds_mono key M req predOut hpT hrun
      rw [hstT] at hq; exact hq.symm
  | none =>
      exfalso
      have hall_none : ∀ s ≤ T, greedyRunRounds key M req predOut s i = none := by
        intro s hs
        by_cases hsp : s ≤ p
        · cases hruns : greedyRunRounds key M req predOut s i with
          | none => rfl
          | some q =>
              have hq := greedyRunRounds_mono key M req predOut hsp hruns
              rw [hrun] at hq; cases hq
        · induction s with
          | zero => omega
          | succ m ih =>
              have hm_none : greedyRunRounds key M req predOut m i = none :=
                if hmp : m = p then hmp ▸ hrun else ih (by omega) (by omega)
              dsimp [greedyRunRounds, advanceStarted]; rw [hm_none]
              split_ifs with hmem
              · have hrun_m1 : greedyRunRounds key M req predOut (m + 1) i = some (m + 1) := by
                  dsimp [greedyRunRounds, advanceStarted]; rw [hm_none]; simp [hmem]
                have hqT := greedyRunRounds_mono key M req predOut hs hrun_m1
                rw [hstT] at hqT; cases hqT; omega
              · rfl
      have hT := hall_none T le_rfl; rw [hstT] at hT; cases hT

private theorem mem_greedySelectBatchBy_of_start_eq [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    (M : ℕ) (req : ι → KVRequest) (predOut : ι → ℕ) {T p : ℕ} {i : ι}
    (hpT : p ≤ T) (hstT : greedyRunRounds key M req predOut T i = some p) :
    i ∈ greedySelectBatchBy key M req predOut (greedyStateBefore key M req predOut p) p := by
  have hstp_none : greedyStateBefore key M req predOut p i = none :=
    greedyStateBefore_eq_none_of_le key M req predOut le_rfl hpT hstT
  have hrun_p : greedyRunRounds key M req predOut p i = some p :=
    greedyRunRounds_eq_some_at_start key M req predOut hpT hstT
  cases p with
  | zero =>
      change advanceStarted (greedyStateBefore key M req predOut 0) 0
        (greedySelectBatchBy key M req predOut (greedyStateBefore key M req predOut 0) 0) i =
        some 0 at hrun_p
      simp only [advanceStarted, hstp_none] at hrun_p; split_ifs at hrun_p with hiU; exact hiU
  | succ m =>
      change advanceStarted (greedyStateBefore key M req predOut (m + 1)) (m + 1)
        (greedySelectBatchBy key M req predOut
          (greedyStateBefore key M req predOut (m + 1)) (m + 1)) i = some (m + 1) at hrun_p
      simp only [advanceStarted, hstp_none] at hrun_p; split_ifs at hrun_p with hiU; exact hiU

private theorem greedyScheduleBy_all_started [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    {M : ℕ} {req : ι → KVRequest} {predOut : ι → ℕ}
    (hvalid : ∀ i : ι, (req i).promptSize + predOut i ≤ M) (i : ι) :
    ∃ p ≤ greedyHorizon req predOut,
      greedyRunRounds key M req predOut (greedyHorizon req predOut) i = some p := by
  by_contra hnone; push Not at hnone
  have hi_none : ∀ t ≤ greedyHorizon req predOut,
      greedyRunRounds key M req predOut t i = none := by
    intro t ht
    cases hst : greedyRunRounds key M req predOut t i with
    | none => rfl
    | some p =>
        exfalso
        have hpT := greedyRunRounds_mono key M req predOut ht hst
        exact hnone p ((greedyRunRounds_invariant key M req predOut
          (greedyHorizon req predOut)).1 i p hpT).1 hpT
  set maxArr := Finset.univ.sup (fun j ↦ (req j).arrival)
  set sumPred := ∑ j : ι, predOut j
  set H := greedyHorizon req predOut
  let win : Finset ℕ := Finset.Icc maxArr H
  let isActRound : ℕ → Prop := fun t ↦
    (greedySelectBatchBy key M req predOut (greedyStateBefore key M req predOut t) t).Nonempty
  have : DecidablePred isActRound := fun _ ↦ inferInstance
  let actRounds : Finset ℕ := win.filter isActRound
  let idleRounds : Finset ℕ := win.filter (fun t ↦ ¬ isActRound t)
  have hcard_win : actRounds.card + idleRounds.card = sumPred + Fintype.card ι + 1 := by
    have h := Finset.sum_filter_add_sum_filter_not win isActRound (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    have hwin : win.card = sumPred + Fintype.card ι + 1 := by
      simp only [win, Nat.card_Icc, H, greedyHorizon, maxArr, sumPred]; omega
    change actRounds.card + idleRounds.card = win.card at h
    omega
  have hact_le : actRounds.card ≤ Fintype.card ι := by
    let f : ℕ → ι := fun t ↦ if h : isActRound t then h.choose else i
    have hf_inj : ∀ t₁ ∈ actRounds, ∀ t₂ ∈ actRounds, f t₁ = f t₂ → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ hfeq
      have hne₁ : isActRound t₁ := (Finset.mem_filter.mp ht₁).2
      have hne₂ : isActRound t₂ := (Finset.mem_filter.mp ht₂).2
      have hf1 : f t₁ = hne₁.choose := by simp [f, hne₁]
      have hf2 : f t₂ = hne₂.choose := by simp [f, hne₂]
      have hc₁ : hne₂.choose ∈ greedySelectBatchBy key M req predOut
          (greedyStateBefore key M req predOut t₁) t₁ := by
        rw [← hf2, ← hfeq, hf1]; exact hne₁.choose_spec
      have hc₂ : hne₂.choose ∈ greedySelectBatchBy key M req predOut
          (greedyStateBefore key M req predOut t₂) t₂ := hne₂.choose_spec
      have hbef₁ := ((mem_waitingSet req (greedyStateBefore key M req predOut t₁) t₁ _).mp
        (greedySelectBatchBy_subset_waiting key M req predOut _ t₁ hc₁)).1
      have hbef₂ := ((mem_waitingSet req (greedyStateBefore key M req predOut t₂) t₂ _).mp
        (greedySelectBatchBy_subset_waiting key M req predOut _ t₂ hc₂)).1
      have hst₁ := greedyRunRounds_self_of_mem_selectBatch key M req predOut t₁ hbef₁ hc₁
      have hst₂ := greedyRunRounds_self_of_mem_selectBatch key M req predOut t₂ hbef₂ hc₂
      rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
      · have h := greedyRunRounds_mono key M req predOut (le_of_lt hlt) hst₁
        rw [hst₂] at h; exact (Option.some.inj h).symm
      · exact heq
      · have h := greedyRunRounds_mono key M req predOut (le_of_lt hgt) hst₂
        rw [hst₁] at h; exact Option.some.inj h
    rw [← Finset.card_image_of_injOn hf_inj]; exact Finset.card_le_univ _
  let finalSt := greedyRunRounds key M req predOut H
  let busySet : Finset ℕ := Finset.univ.biUnion (fun j ↦
    match finalSt j with | some p => Finset.Ico p (p + predOut j) | none => ∅)
  have hidle_sub : idleRounds ⊆ busySet := by
    intro t ht
    obtain ⟨htwin, hnotne⟩ := Finset.mem_filter.mp ht
    dsimp [isActRound] at hnotne; rw [Finset.not_nonempty_iff_eq_empty] at hnotne
    obtain ⟨htlo, hthi⟩ := Finset.mem_Icc.mp htwin
    have hi_bef : greedyStateBefore key M req predOut t i = none := by
      cases t with | zero => rfl | succ m => exact hi_none m (by omega)
    have hsup : (req i).arrival ≤ maxArr :=
      Finset.le_sup (f := fun j ↦ (req j).arrival) (Finset.mem_univ i)
    have hi_wait : i ∈ waitingSet req (greedyStateBefore key M req predOut t) t :=
      (mem_waitingSet _ _ _ _).mpr ⟨hi_bef, le_trans hsup htlo⟩
    have hi_not : i ∉ greedySelectBatchBy key M req predOut
        (greedyStateBefore key M req predOut t) t := by rw [hnotne]; exact Finset.notMem_empty i
    obtain ⟨x, hxwait, _, hxfail⟩ := greedySelectBatchBy_not_mem_imp hi_wait hi_not
    rw [hnotne, Finset.insert_empty] at hxfail
    dsimp [IsBatchFeasible] at hxfail; push Not at hxfail; obtain ⟨t', ht'1, ht'2⟩ := hxfail
    by_contra hnotbusy
    have hmem_le :
        predMemStep req predOut (greedyStateBefore key M req predOut t) t {x} t' ≤ M := by
      have hsum : predMemStep req predOut (greedyStateBefore key M req predOut t) t {x} t' =
          if t < t' ∧ t' ≤ t + predOut x then (req x).promptSize + (t' - t) else 0 := by
        rw [predMemStep, Finset.sum_eq_single x]
        · simp [((mem_waitingSet _ _ _ _).mp hxwait).1]
        · intro j _ hjx
          cases hst : greedyStateBefore key M req predOut t j with
          | none => simp [hjx]
          | some p =>
              simp only [ite_eq_right_iff]; intro hact; exfalso; apply hnotbusy
              refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
              have hpH : finalSt j = some p := by
                cases t with
                | zero => simp [greedyStateBefore] at hst
                | succ m => exact greedyRunRounds_mono key M req predOut (by omega) hst
              rw [hpH, Finset.mem_Ico]
              have hp_lt := ((greedyStateBefore_spec key M req predOut t).1 j p hst).1
              omega
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hsum]
      by_cases hact : t < t' ∧ t' ≤ t + predOut x
      · simp only [hact, and_self, ↓reduceIte]; have hv := hvalid x; omega
      · simp only [hact, ↓reduceIte]; exact Nat.zero_le _
    omega
  have hidle_le : idleRounds.card ≤ sumPred := by
    refine le_trans (Finset.card_le_card hidle_sub) (le_trans Finset.card_biUnion_le ?_)
    exact Finset.sum_le_sum (fun j _ ↦ by cases finalSt j <;> simp)
  omega

/-- General feasibility theorem for `greedyScheduleBy` (`alg:1` and `alg:2`): whenever every
request satisfies `1 ≤ o_i ≤ predOut i` and `s_i + predOut i ≤ M`, the schedule produced by
`greedyScheduleBy` is feasible (`IsFeasibleSchedule M req`). -/
theorem greedyScheduleBy_isFeasibleSchedule [Fintype ι] [LinearOrder ι] (key : ι → ℕ)
    {M : ℕ} {req : ι → KVRequest} {predOut : ι → ℕ}
    (hvalid : ∀ i : ι,
      1 ≤ (req i).outputLen ∧ (req i).outputLen ≤ predOut i ∧ (req i).promptSize + predOut i ≤ M) :
    IsFeasibleSchedule M req (greedyScheduleBy key M req predOut) := by
  set H := greedyHorizon req predOut
  have hall := greedyScheduleBy_all_started key (fun i ↦ (hvalid i).2.2)
  have hinv := greedyRunRounds_invariant key M req predOut H
  refine ⟨fun i ↦ ?_, fun t' ↦ ?_⟩
  · obtain ⟨p, _, hp⟩ := hall i
    change (req i).arrival ≤ (greedyRunRounds key M req predOut H i).getD 0
    rw [hp]; exact (hinv.1 i p hp).2
  · by_cases ht0 : t' = 0
    · subst ht0; rw [KVSchedule.memUsageAt_eq_sum_ite]
      have hz : (∑ i : ι, if (greedyScheduleBy key M req predOut).isActiveAt req i 0
          then (req i).promptSize + (0 - (greedyScheduleBy key M req predOut).start i)
          else 0) = 0 :=
        Finset.sum_eq_zero (fun i _ ↦ by simp)
      rw [hz]; exact Nat.zero_le _
    · have ht1 : 1 ≤ t' := Nat.pos_of_ne_zero ht0
      by_cases htH : t' ≤ H + 1
      · set t := t' - 1
        have ht_eq : t + 1 = t' := Nat.sub_add_cancel ht1
        set st := greedyStateBefore key M req predOut t
        set U := greedySelectBatchBy key M req predOut st t
        have hUfeas : IsBatchFeasible M req predOut st t U := by
          obtain ⟨k, _, heq, hpref, _⟩ :=
            greedyPrefixLoop_spec M req predOut st t (sortedWaitingBy key req st t) ∅
          have hf := hpref (greedyStateBefore_spec key M req predOut t).2 k le_rfl
          rw [Finset.empty_union] at heq hf
          change IsBatchFeasible M req predOut st t (greedySelectBatchBy key M req predOut st t)
          rw [greedySelectBatchBy, heq]
          exact hf
        have hmem := hUfeas t' (by omega)
        refine le_trans ?_ hmem
        rw [KVSchedule.memUsageAt_eq_sum_ite, predMemStep]
        refine Finset.sum_le_sum (fun i _ ↦ ?_)
        by_cases hact : (greedyScheduleBy key M req predOut).isActiveAt req i t'
        · simp only [hact, ↓reduceIte]
          simp only [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply] at hact
          obtain ⟨p, hpH, hst⟩ := hall i
          have hst_eq : (greedyScheduleBy key M req predOut).start i = p := by
            change (greedyRunRounds key M req predOut H i).getD 0 = p; rw [hst]; rfl
          rw [hst_eq] at hact ⊢
          have ho := (hvalid i).2.1
          rcases lt_or_eq_of_le (by omega : p ≤ t) with hplt | rfl
          · have hst_t : st i = some p := by
              have hp_at_p := greedyRunRounds_eq_some_at_start key M req predOut hpH hst
              have htm : t = (t - 1) + 1 := by omega
              change greedyStateBefore key M req predOut t i = some p
              rw [htm]
              exact greedyRunRounds_mono key M req predOut (by omega) hp_at_p
            rw [hst_t]
            have hcond : p < t ∧ t < p + (req i).outputLen ∧ p < t' ∧ t' ≤ p + predOut i :=
              ⟨hplt, by omega, hact.1, le_trans hact.2 (by omega)⟩
            simp [hcond]
          · have hst_t : st i = none :=
              greedyStateBefore_eq_none_of_le key M req predOut le_rfl hpH hst
            have hiU : i ∈ U :=
              mem_greedySelectBatchBy_of_start_eq key M req predOut hpH hst
            rw [hst_t]
            have hcond : i ∈ U ∧ t < t' ∧ t' ≤ t + predOut i :=
              ⟨hiU, hact.1, le_trans hact.2 (by omega)⟩
            simp [hcond]
        · simp only [hact, ↓reduceIte]; exact Nat.zero_le _
      · have hmem := (greedyStateBefore_spec key M req predOut (H + 1)).2 t' (by omega)
        refine le_trans ?_ hmem
        rw [KVSchedule.memUsageAt_eq_sum_ite, predMemStep]
        refine Finset.sum_le_sum (fun i _ ↦ ?_)
        by_cases hact : (greedyScheduleBy key M req predOut).isActiveAt req i t'
        · simp only [hact, ↓reduceIte]
          simp only [KVSchedule.isActiveAt_iff, KVSchedule.completion_apply] at hact
          obtain ⟨p, hpH, hst⟩ := hall i
          have hst_eq : (greedyScheduleBy key M req predOut).start i = p := by
            change (greedyRunRounds key M req predOut H i).getD 0 = p; rw [hst]; rfl
          rw [hst_eq] at hact ⊢
          have hst_H1 : greedyStateBefore key M req predOut (H + 1) i = some p := hst
          rw [hst_H1]
          have ho := (hvalid i).2.1
          have hcond : p < H + 1 ∧ H + 1 < p + (req i).outputLen ∧
              p < t' ∧ t' ≤ p + predOut i :=
            ⟨by omega, by omega, hact.1, le_trans hact.2 (by omega)⟩
          simp [hcond]
        · simp only [hact, ↓reduceIte]; exact Nat.zero_le _

/-- Feasibility of Algorithm 1 (`MC-SF`, `alg:1`): whenever `1 ≤ o_i ≤ predOut i` and
`s_i + predOut i ≤ M` for all requests `i`, `mcsfSchedule` produces a feasible schedule. -/
theorem mcsfSchedule_isFeasibleSchedule [Fintype ι] [LinearOrder ι] {M : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ}
    (hvalid : ∀ i : ι,
      1 ≤ (req i).outputLen ∧ (req i).outputLen ≤ predOut i ∧ (req i).promptSize + predOut i ≤ M) :
    IsFeasibleSchedule M req (mcsfSchedule M req predOut) :=
  greedyScheduleBy_isFeasibleSchedule predOut hvalid

/-- Feasibility of Algorithm 2 (`MC-Benchmark`, `alg:2`): whenever `1 ≤ o_i` and `s_i + o_i ≤ M`
for all requests `i`, `mcBenchmarkSchedule` produces a feasible schedule. -/
theorem mcBenchmarkSchedule_isFeasibleSchedule [Fintype ι] [LinearOrder ι] {M : ℕ}
    {req : ι → KVRequest}
    (hvalid : ∀ i : ι, 1 ≤ (req i).outputLen ∧ (req i).peakMem ≤ M) :
    IsFeasibleSchedule M req (mcBenchmarkSchedule M req) :=
  greedyScheduleBy_isFeasibleSchedule (fun i ↦ (req i).arrival)
    (fun i ↦ ⟨(hvalid i).1, le_rfl, (hvalid i).2⟩)

/-- Exact start-round characterization and greedy non-selection property for `mcsfSchedule`:
each request `i` starts at `p = (mcsfSchedule M req predOut).start i ≤ greedyHorizon req predOut`
by being chosen in `mcsfSelectBatch` at round `p`, and at every earlier round `t < p` with
`(req i).arrival ≤ t`, some waiting request `x` with `mcsfLe predOut x i` would violate
`IsBatchFeasible` if added to `U^{(t)}`. -/
theorem mcsfSchedule_started_spec [Fintype ι] [LinearOrder ι] {M : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ}
    (hvalid : ∀ i : ι,
      1 ≤ (req i).outputLen ∧ (req i).outputLen ≤ predOut i ∧ (req i).promptSize + predOut i ≤ M)
    (i : ι) :
    let sched := mcsfSchedule M req predOut
    let st := greedyStateBefore predOut M req predOut
    sched.start i ≤ greedyHorizon req predOut ∧
    i ∈ mcsfSelectBatch M req predOut (st (sched.start i)) (sched.start i) ∧
    ∀ t < sched.start i, (req i).arrival ≤ t →
      ∃ x ∈ waitingSet req (st t) t,
        mcsfLe predOut x i ∧
        ¬ IsBatchFeasible M req predOut (st t) t
          (insert x (mcsfSelectBatch M req predOut (st t) t)) := by
  dsimp only
  set H := greedyHorizon req predOut
  set st := greedyStateBefore predOut M req predOut
  obtain ⟨p, hpH, hstH⟩ := greedyScheduleBy_all_started predOut (fun j ↦ (hvalid j).2.2) i
  have hstart_eq : (mcsfSchedule M req predOut).start i = p := by
    change (greedyRunRounds predOut M req predOut H i).getD 0 = p; rw [hstH]; rfl
  rw [hstart_eq]
  have hnot_before : ∀ t ≤ p, st t i = none := fun t ht ↦
    greedyStateBefore_eq_none_of_le predOut M req predOut ht (le_trans ht hpH) hstH
  have hp_mem : i ∈ mcsfSelectBatch M req predOut (st p) p :=
    mem_greedySelectBatchBy_of_start_eq predOut M req predOut hpH hstH
  refine ⟨hpH, hp_mem, fun t ht harr ↦ ?_⟩
  have hwait : i ∈ waitingSet req (st t) t :=
    (mem_waitingSet req (st t) t i).mpr ⟨hnot_before t (le_of_lt ht), harr⟩
  have hnot_sel : i ∉ mcsfSelectBatch M req predOut (st t) t := by
    intro hmem
    have hrun_t := greedyRunRounds_self_of_mem_selectBatch predOut M req predOut t
      (hnot_before t (le_of_lt ht)) hmem
    have htH := greedyRunRounds_mono predOut M req predOut (by omega : t ≤ H) hrun_t
    rw [hstH] at htH; cases htH; omega
  exact mcsfSelectBatch_not_mem_imp (M := M) hwait hnot_sel

/-- Equal-prompt-size corollary of `mcsfSchedule_started_spec`: if all requests have the same
prompt size `s`, then at any round `t < (mcsfSchedule M req predOut).start i` after `i` has
arrived, there exists a step `t' ∈ [t + 1, t + predOut i]` at which the ongoing requests not yet
completed at round `t` or started at round `t` have total predicted memory strictly exceeding
`M - (s + predOut i)`. -/
theorem mcsfSchedule_exists_high_predMem_of_lt_start [Fintype ι] [LinearOrder ι] {M s : ℕ}
    {req : ι → KVRequest} {predOut : ι → ℕ}
    (hvalid : ∀ i : ι,
      1 ≤ (req i).outputLen ∧ (req i).outputLen ≤ predOut i ∧ (req i).promptSize + predOut i ≤ M)
    (hunif : ∀ i : ι, (req i).promptSize = s)
    {i : ι} {t : ℕ} (ht : t < (mcsfSchedule M req predOut).start i)
    (harr : (req i).arrival ≤ t) :
    ∃ t' ∈ Finset.Icc (t + 1) (t + predOut i),
      let sched := mcsfSchedule M req predOut
      M < (∑ j : ι with sched.start j ≤ t ∧ t < sched.start j + (req j).outputLen ∧
              sched.start j < t' ∧ t' ≤ sched.start j + predOut j,
            (s + (t' - sched.start j))) + (s + predOut i) := by
  set H := greedyHorizon req predOut
  set st := greedyStateBefore predOut M req predOut
  let U : Finset ι := mcsfSelectBatch M req predOut (st t) t
  obtain ⟨p, hpH, hstH⟩ := greedyScheduleBy_all_started predOut (fun j ↦ (hvalid j).2.2) i
  have hstart_eq : (mcsfSchedule M req predOut).start i = p := by
    change (greedyRunRounds predOut M req predOut H i).getD 0 = p; rw [hstH]; rfl
  rw [hstart_eq] at ht
  have hnot_before : st t i = none :=
    greedyStateBefore_eq_none_of_le predOut M req predOut (le_of_lt ht) (by omega) hstH
  have hwait : i ∈ waitingSet req (st t) t :=
    (mem_waitingSet req (st t) t i).mpr ⟨hnot_before, harr⟩
  have hnot_sel : i ∉ U := by
    intro hmem
    have hrun_t := greedyRunRounds_self_of_mem_selectBatch predOut M req predOut t hnot_before hmem
    have htH := greedyRunRounds_mono predOut M req predOut (by omega : t ≤ H) hrun_t
    rw [hstH] at htH; cases htH; omega
  have hifeas : ¬ IsBatchFeasible M req predOut (st t) t (insert i U) :=
    mcsfSelectBatch_not_mem_imp_insert_infeasible (M := M) hwait hnot_sel
      (fun x _ _ ↦ by rw [hunif x, hunif i])
  dsimp [IsBatchFeasible] at hifeas; push Not at hifeas; obtain ⟨t', ht'1, ht'2⟩ := hifeas
  have ht'le : t' ≤ t + predOut i := by
    by_contra hgt
    have hEq : predMemStep req predOut (st t) t (insert i U) t' =
        predMemStep req predOut (st t) t U t' := by
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      cases hstj : st t j with
      | some q => rfl
      | none =>
          by_cases hji : j = i
          · subst hji; simp only [Finset.mem_insert, true_or, true_and]; split_ifs <;> omega
          · simp [Finset.mem_insert, hji]
    have hUfeas :=
      mcsfSelectBatch_feasible (greedyStateBefore_spec predOut M req predOut t).2 t' ht'1
    change predMemStep req predOut (st t) t U t' ≤ M at hUfeas; omega
  refine ⟨t', Finset.mem_Icc.mpr ⟨ht'1, ht'le⟩, ?_⟩
  dsimp only
  set sched := mcsfSchedule M req predOut
  have hbound : predMemStep req predOut (st t) t (insert i U) t' ≤
      (∑ j : ι with sched.start j ≤ t ∧ t < sched.start j + (req j).outputLen ∧
          sched.start j < t' ∧ t' ≤ sched.start j + predOut j,
        (s + (t' - sched.start j))) + (s + predOut i) := by
    rw [predMemStep, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), Finset.sum_filter]
    refine Nat.add_le_add ?_ ?_
    · refine le_trans (Finset.sum_le_sum (fun j hj ↦ ?_))
        (Finset.sum_le_sum_of_subset (Finset.erase_subset i Finset.univ))
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      cases hstj : st t j with
      | some q =>
          dsimp only
          have hqH : greedyRunRounds predOut M req predOut H j = some q := by
            cases t with
            | zero => simp [st, greedyStateBefore] at hstj
            | succ m => exact greedyRunRounds_mono predOut M req predOut (by omega) hstj
          have hst_j : sched.start j = q := by
            change (greedyRunRounds predOut M req predOut H j).getD 0 = q; rw [hqH]; rfl
          have hq_lt : q < t := ((greedyStateBefore_spec predOut M req predOut t).1 j q hstj).1
          split_ifs with h1 h2
          · rw [hst_j, hunif j]
          · exfalso; exact h2 ⟨by omega, by omega, by omega, by omega⟩
          · exact Nat.zero_le _
          · exact le_rfl
      | none =>
          dsimp only
          simp only [Finset.mem_insert, hji, false_or]
          have hst_of_mem : j ∈ U → sched.start j = t := fun hjU ↦ by
            have hrun_t := greedyRunRounds_self_of_mem_selectBatch predOut M req predOut t hstj hjU
            have htH := greedyRunRounds_mono predOut M req predOut (by omega : t ≤ H) hrun_t
            change (greedyRunRounds predOut M req predOut H j).getD 0 = t; rw [htH]; rfl
          have hoj := (hvalid j).1
          split_ifs with h1 h2
          · rw [hst_of_mem h1.1, hunif j]
          · exfalso; have hst_j := hst_of_mem h1.1
            exact h2 ⟨by omega, by omega, by omega, by omega⟩
          · exact Nat.zero_le _
          · exact le_rfl
    · rw [hnot_before]; simp only [Finset.mem_insert, true_or, true_and]
      split_ifs <;> [rw [hunif i]; skip] <;> omega
  omega

end GreedyScheduler

end Papers.arxiv_2502_07115
