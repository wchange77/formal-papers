module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederick Tang, Fareed Sheriff, Andrew
   Wang, "Online variable-weight scheduling with preempting on jobs with linear and exponential
   penalties", arXiv:2301.10377, https://arxiv.org/abs/2301.10377. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10377.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Naïve Algorithm Lower Bound, Smith's Rule, and Decomposition Bound

This module formalizes the results of Sections 2.2, 3.1, and the opening of Section 3.2 of
`arXiv:2301.10377` (*Online variable-weight scheduling with preempting on jobs with linear
and exponential penalties*, Frederick Tang, Fareed Sheriff, Andrew Wang):

## Main results

* `lin_offline_swap_iff`, `lin_offline_smith_optimal`, `lin_preemptive_smith_two_approx`:
  Smith's rule exchange argument, offline optimality over all preemptive schedules, and the
  weighted-completion-time 2-approximation (Section 2.2, lines 373–389).
* `naive_two_job_cost`, `naive_competitive_ratio_tendsto`, `naive_competitive_ratio_lower_bound`:
  the `Ω(M / s_min)` lower bound on the competitive ratio of the Naïve algorithm
  (Section 3.1, lines 434–441).
* `exp_offline_swap_iff`, `exp_offline_smith_optimal`:
  Smith's rule exchange criterion and full offline optimality (over all preemptive schedules)
  of sorting exponential jobs by decreasing `s_i * x ^ p_i / (x ^ p_i - 1)`
  (Section 3.1, lines 444–448).
* `opt_decomposition_bound`: the decomposition lower bound `E_OPT + L_OPT ≤ C_OPT`
  (Section 3.2, line 470).
-/

public section

namespace Papers.arxiv_2301_10377

section NonPreemptiveHelpers

/-- Prefix-sum completion time of job `k` when jobs `Fin n` are executed non-preemptively in
order `0, 1, ..., n - 1` starting at time `0`. -/
def seqCompletionTime {n : ℕ} (p : Fin n → ℕ) (k : Fin n) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ k), p j

/-- Recurrence expressing `seqCompletionTime p k` as `∑_{j < k} p j + p k`. -/
theorem seqCompletionTime_eq_prev_add {n : ℕ} (p : Fin n → ℕ) (k : Fin n) :
    seqCompletionTime p k =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), p j) + p k := by
  unfold seqCompletionTime
  have hunion : Finset.univ.filter (fun j : Fin n ↦ j ≤ k) =
      insert k (Finset.univ.filter (fun j : Fin n ↦ j < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  rw [hunion, Finset.sum_insert, add_comm]
  simp

/-- Non-preemptive schedule executing `0, 1, ..., n - 1` consecutively starting at time `0`:
slot `t` runs the first job `k` with `t < seqCompletionTime p k`. -/
def blockSchedule {n : ℕ} (p : Fin n → ℕ) : Schedule (Fin n) :=
  fun t ↦
    let s := Finset.univ.filter (fun k : Fin n ↦ t < seqCompletionTime p k)
    if h : s.Nonempty then some (s.min' h) else none

/-- `blockSchedule p t = some k` iff `∑_{j < k} p j ≤ t < seqCompletionTime p k`. -/
theorem blockSchedule_eq_some_iff {n : ℕ} (p : Fin n → ℕ) (t : ℕ) (k : Fin n) :
    blockSchedule p t = some k ↔
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), p j) ≤ t ∧
        t < seqCompletionTime p k := by
  unfold blockSchedule
  dsimp only
  set s := Finset.univ.filter (fun j : Fin n ↦ t < seqCompletionTime p j)
  constructor
  · intro h
    split_ifs at h with hne
    have hk_eq : s.min' hne = k := Option.some.inj h
    have hk_mem : k ∈ s := hk_eq ▸ Finset.min'_mem s hne
    have hlt : t < seqCompletionTime p k := (Finset.mem_filter.mp hk_mem).2
    refine ⟨?_, hlt⟩
    by_cases hk0 : k.val = 0
    · have hemp : Finset.univ.filter (fun j : Fin n ↦ j < k) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hjk
        have : j.val < k.val := hjk
        omega
      rw [hemp, Finset.sum_empty]
      exact Nat.zero_le t
    · let kpred : Fin n := ⟨k.val - 1, by omega⟩
      have hkpred_lt : kpred < k := by
        change k.val - 1 < k.val
        omega
      have hnotmem : kpred ∉ s := by
        intro hm
        have hle := Finset.min'_le s kpred hm
        rw [hk_eq] at hle
        exact not_le.mpr hkpred_lt hle
      have hge : seqCompletionTime p kpred ≤ t := by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotmem
        exact hnotmem
      have heq : Finset.univ.filter (fun j : Fin n ↦ j < k) =
          Finset.univ.filter (fun j : Fin n ↦ j ≤ kpred) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change j.val < k.val ↔ j.val ≤ k.val - 1
        omega
      rw [heq]
      exact hge
  · rintro ⟨hge, hlt⟩
    have hk_mem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩
    have hne : s.Nonempty := ⟨k, hk_mem⟩
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    congr 1
    apply le_antisymm (Finset.min'_le s k hk_mem)
    apply Finset.le_min' s hne
    intro j hj
    by_contra hltj
    have hjk : j < k := lt_of_not_ge hltj
    have hlt_t : t < seqCompletionTime p j := (Finset.mem_filter.mp hj).2
    have hsub : seqCompletionTime p j ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ m < k), p m := by
      unfold seqCompletionTime
      refine Finset.sum_le_sum_of_subset ?_
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact lt_of_le_of_lt hm hjk
    omega

/-- `blockSchedule p` is a valid schedule for offline jobs (`r = 0`) with horizon `∑ i, p i`. -/
theorem isValidSchedule_blockSchedule {n : ℕ} (p : Fin n → ℕ) :
    IsValidSchedule (fun _ : Fin n ↦ 0) p (blockSchedule p) := by
  classical
  rw [isValidSchedule_iff]
  refine ⟨∑ i : Fin n, p i, ?_, fun _ _ _ ↦ Nat.zero_le _, ?_⟩
  · intro t ht
    unfold blockSchedule
    dsimp only
    split_ifs with hne
    · rcases hne with ⟨k, hk⟩
      have hlt : t < seqCompletionTime p k := (Finset.mem_filter.mp hk).2
      have hle : seqCompletionTime p k ≤ ∑ i : Fin n, p i :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    · rfl
  · intro k
    have hcard : workDone (blockSchedule p) k (∑ i : Fin n, p i) =
        (Finset.Ico (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), p j)
          (seqCompletionTime p k)).card := by
      refine workDone_eq_card_of_mem_iff _ _ _ _ fun τ ↦ ?_
      simp only [Finset.mem_Ico, blockSchedule_eq_some_iff]
      constructor
      · intro h
        exact ⟨lt_of_lt_of_le h.2 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)), h⟩
      · exact fun h ↦ h.2
    rw [hcard, Nat.card_Ico, seqCompletionTime_eq_prev_add p k]
    omega

/-- In `blockSchedule p` (with `∀ i, 0 < p i`), job `k` completes at `seqCompletionTime p k`. -/
theorem completionTime_blockSchedule {n : ℕ} {p : Fin n → ℕ} (hp : ∀ i, 0 < p i) (k : Fin n) :
    completionTime (blockSchedule p) k = seqCompletionTime p k := by
  have hval := isValidSchedule_blockSchedule p
  have hpos := hp k
  have hprev := seqCompletionTime_eq_prev_add p k
  have hlt : 0 < seqCompletionTime p k := by omega
  have hsucc : seqCompletionTime p k - 1 + 1 = seqCompletionTime p k := Nat.sub_add_cancel hlt
  rw [← hsucc, completionTime_eq_succ_iff hval hpos]
  constructor
  · rw [blockSchedule_eq_some_iff]
    omega
  · have hcard : workDone (blockSchedule p) k (seqCompletionTime p k - 1) =
        (Finset.Ico (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), p j)
          (seqCompletionTime p k - 1)).card := by
      refine workDone_eq_card_of_mem_iff _ _ _ _ fun τ ↦ ?_
      simp only [Finset.mem_Ico, blockSchedule_eq_some_iff]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨h2, h1, by omega⟩
      · intro ⟨h1, h2, _⟩
        exact ⟨h2, h1⟩
    rw [hcard, Nat.card_Ico]
    omega

/-- In any finite set of natural numbers, `s.card * (s.card - 1) ≤ 2 * ∑ t ∈ s, t`. -/
private lemma two_mul_sum_ge_card_mul_pred (s : Finset ℕ) :
    s.card * (s.card - 1) ≤ 2 * ∑ t ∈ s, t := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · let m := s.max' hs
      have hm : m ∈ s := Finset.max'_mem s hs
      let s' := s.erase m
      have hs'_ssub : s' ⊂ s := Finset.erase_ssubset hm
      have hcard : s.card = s'.card + 1 := (Finset.card_erase_add_one hm).symm
      have hsum : ∑ t ∈ s, t = (∑ t ∈ s', t) + m := by
        rw [← Finset.add_sum_erase s _ hm, add_comm]
      have hm_ge : s'.card ≤ m := by
        have hsub : s' ⊆ Finset.range m := by
          intro x hx
          have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
          have hxs : x ∈ s := (Finset.mem_erase.mp hx).2
          have hle : x ≤ m := Finset.le_max' s x hxs
          exact Finset.mem_range.mpr (lt_of_le_of_ne hle hxm)
        calc s'.card ≤ (Finset.range m).card := Finset.card_le_card hsub
          _ = m := Finset.card_range m
      have hrec := ih s' hs'_ssub
      rw [hcard, hsum, Nat.add_sub_cancel]
      cases hc : s'.card with
      | zero => simp
      | succ k =>
        rw [hc, Nat.add_sub_cancel] at hrec
        rw [hc] at hm_ge
        nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

/-- In any valid schedule on a subset of jobs `A`, `2 * ∑ i ∈ A, p_i * C_i` is bounded below by
`(∑ i ∈ A, p_i)^2 + ∑ i ∈ A, p_i^2`. -/
theorem two_mul_sum_procTime_mul_completionTime_ge {ι : Type*}
    {r p : ι → ℕ} {S : Schedule ι} (hS : IsValidSchedule r p S)
    (hp : ∀ i, 0 < p i) (A : Finset ι) :
    (∑ i ∈ A, p i) ^ 2 + ∑ i ∈ A, (p i) ^ 2 ≤ 2 * ∑ i ∈ A, p i * completionTime S i := by
  classical
  rcases (isValidSchedule_iff r p S).mp hS with ⟨H, hidle, hrel, hdone⟩
  let slots : ι → Finset ℕ := fun i ↦ (Finset.range H).filter (fun τ ↦ S τ = some i)
  have hcard : ∀ i, (slots i).card = p i := fun i ↦ by
    have := hdone i
    rwa [workDone_eq_card_filter] at this
  have hdisj : Set.PairwiseDisjoint (A : Set ι) slots := by
    intro i _ j _ hij
    change Disjoint (slots i) (slots j)
    rw [Finset.disjoint_left]
    intro τ h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2
    exact hij (Option.some.inj e2)
  let U : Finset ℕ := A.biUnion slots
  have hU_card : U.card = ∑ i ∈ A, p i := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun i _ ↦ hcard i
  have hU_sum : ∑ τ ∈ U, τ = ∑ i ∈ A, ∑ τ ∈ slots i, τ :=
    Finset.sum_biUnion hdisj
  have hU_bound : (∑ i ∈ A, p i) * ((∑ i ∈ A, p i) - 1) ≤ 2 * ∑ i ∈ A, ∑ τ ∈ slots i, τ := by
    rw [← hU_card, ← hU_sum]
    exact two_mul_sum_ge_card_mul_pred U
  have hjob_bound : ∀ i ∈ A,
      p i * (p i - 1) + 2 * (p i + ∑ τ ∈ slots i, τ) ≤ 2 * (p i * completionTime S i) := by
    intro i _
    let diffs : Finset ℕ := (slots i).image (fun τ ↦ completionTime S i - 1 - τ)
    have hinj : Set.InjOn (fun τ ↦ completionTime S i - 1 - τ) (slots i) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have h1 : x < completionTime S i :=
        lt_completionTime_of_slot hS (hp i) (Finset.mem_filter.mp hx).2
      have h2 : y < completionTime S i :=
        lt_completionTime_of_slot hS (hp i) (Finset.mem_filter.mp hy).2
      omega
    have hdiffs_card : diffs.card = p i := by
      rw [Finset.card_image_of_injOn hinj, hcard i]
    have hdiffs_sum : ∑ d ∈ diffs, d = ∑ τ ∈ slots i, (completionTime S i - 1 - τ) :=
      Finset.sum_image (fun x hx y hy hxy ↦ hinj hx hy hxy)
    have h1 := two_mul_sum_ge_card_mul_pred diffs
    rw [hdiffs_card, hdiffs_sum] at h1
    have hadd : (∑ τ ∈ slots i, (completionTime S i - 1 - τ)) + ∑ τ ∈ slots i, (τ + 1) =
        p i * completionTime S i := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ τ ∈ slots i, completionTime S i - 1 - τ + (τ + 1) = completionTime S i := by
        intro τ hτ
        have hlt := lt_completionTime_of_slot hS (hp i) (Finset.mem_filter.mp hτ).2
        omega
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hcard i]
    have hplus : ∑ τ ∈ slots i, (τ + 1) = (∑ τ ∈ slots i, τ) + p i := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hcard i]
    omega
  have hsum_job := Finset.sum_le_sum hjob_bound
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_job
  have hP_sq : (∑ i ∈ A, p i) ^ 2 = (∑ i ∈ A, p i) * ((∑ i ∈ A, p i) - 1) + ∑ i ∈ A, p i := by
    cases hP : ∑ i ∈ A, p i with
    | zero => simp
    | succ k => simp; ring
  have hpi_sq : ∀ i ∈ A, (p i) ^ 2 = p i * (p i - 1) + p i := by
    intro i _
    have hpi := hp i
    cases h : p i with
    | zero => omega
    | succ k => simp; ring
  have hsum_sq : ∑ i ∈ A, (p i) ^ 2 =
      (∑ i ∈ A, p i * (p i - 1)) + ∑ i ∈ A, p i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpi_sq
  rw [hP_sq, hsum_sq]
  omega

/-- Algebraic identity:
`2 * ∑_{i ≤ k} p_i * seqCompletionTime p i = (∑_{i ≤ k} p_i)^2 + ∑_{i ≤ k} p_i^2`. -/
private lemma two_mul_sum_seqCompletionTime {n : ℕ} (p : Fin n → ℕ) (k : Fin n) :
    2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), p i * seqCompletionTime p i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), p i) ^ 2 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), (p i) ^ 2 := by
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i ≤ k)
  have h1 : ∑ i ∈ s, p i * seqCompletionTime p i =
      ∑ i ∈ s, ∑ j ∈ s, if j ≤ i then p i * p j else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    unfold seqCompletionTime
    rw [Finset.mul_sum, ← Finset.sum_filter]
    congr 1
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨fun hj ↦ ⟨le_trans hj hi, hj⟩, fun h ↦ h.2⟩
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (if j ≤ i then p i * p j else 0) =
      ∑ i ∈ s, ∑ j ∈ s, (if i ≤ j then p i * p j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have h3 : (∑ i ∈ s, p i) ^ 2 + ∑ i ∈ s, (p i) ^ 2 =
      (∑ i ∈ s, ∑ j ∈ s, if j ≤ i then p i * p j else 0) +
      (∑ i ∈ s, ∑ j ∈ s, if i ≤ j then p i * p j else 0) := by
    have hsq : (∑ i ∈ s, p i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, p i * p j := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum s (fun j ↦ p j) (p i)
    have hdiag : ∑ i ∈ s, (p i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, if i = j then p i * p j else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.sum_ite_eq s i]
      simp [hi, sq]
    rw [hsq, hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1' : ¬ (j ≤ i) := not_le.mpr hlt
      have h2' : i ≤ j := le_of_lt hlt
      have h3' : i ≠ j := ne_of_lt hlt
      simp [h1', h2', h3']
    · simp
    · have h1' : j ≤ i := le_of_lt hgt
      have h2' : ¬ (i ≤ j) := not_le.mpr hgt
      have h3' : i ≠ j := ne_of_gt hgt
      simp [h1', h2', h3']
  rw [two_mul, h1, h3, h2]

end NonPreemptiveHelpers

section LinearSmithRule

/-- **Section 2.2 (lines 373–378)**: Swapping adjacent linear jobs `i₁, i₂` strictly reduces
total linear penalty iff `p₁ / w₁ > p₂ / w₂`. -/
theorem lin_offline_swap_iff {p₁ p₂ : ℕ} {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    w₂ * (p₂ : ℝ) + w₁ * ((p₂ + p₁ : ℕ) : ℝ) -
        (w₁ * (p₁ : ℝ) + w₂ * ((p₁ + p₂ : ℕ) : ℝ)) < 0 ↔
      (p₂ : ℝ) / w₂ < (p₁ : ℝ) / w₁ := by
  have hdiff : w₂ * (p₂ : ℝ) + w₁ * ((p₂ + p₁ : ℕ) : ℝ) -
      (w₁ * (p₁ : ℝ) + w₂ * ((p₁ + p₂ : ℕ) : ℝ)) =
      w₁ * (p₂ : ℝ) - w₂ * (p₁ : ℝ) := by
    push_cast
    ring
  rw [hdiff, sub_lt_zero, div_lt_div_iff₀ hw₂ hw₁]
  constructor <;> intro h <;> linarith

/-- **Section 2.2 (lines 373–378)**: Offline optimality of Smith's rule for linear jobs over
all valid (including preemptive!) schedules. If all release times are `0` and jobs `Fin n`
are ordered by non-decreasing `p_i / w_i`, then `blockSchedule` achieves minimum total
weighted completion time. -/
theorem lin_offline_smith_optimal {n : ℕ} (jobs : Fin n → LinearJob)
    (hrel : ∀ i, (jobs i).release = 0)
    (hord : ∀ i j : Fin n, i ≤ j →
      ((jobs i).procTime : ℝ) / (jobs i).weight ≤ ((jobs j).procTime : ℝ) / (jobs j).weight)
    {S : Schedule (Fin n)}
    (hS : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S) :
    linTotalCost jobs (blockSchedule (fun i ↦ (jobs i).procTime)) ≤ linTotalCost jobs S := by
  let p : Fin n → ℕ := fun i ↦ (jobs i).procTime
  let w : Fin n → ℝ := fun i ↦ (jobs i).weight
  let ρ : Fin n → ℝ := fun i ↦ w i / (p i : ℝ)
  have hp_pos : ∀ i, 0 < p i := fun i ↦ (jobs i).procTime_pos
  have hp_rpos : ∀ i, (0 : ℝ) < (p i : ℝ) := fun i ↦ Nat.cast_pos.mpr (hp_pos i)
  have hρ_anti : ∀ i j : Fin n, i ≤ j → ρ j ≤ ρ i := by
    intro i j hij
    have h1 := hord i j hij
    have hw_i := (jobs i).weight_pos
    have hw_j := (jobs j).weight_pos
    have hp_i := hp_rpos i
    have hp_j := hp_rpos j
    rw [div_le_div_iff₀ hw_i hw_j] at h1
    change w j / (p j : ℝ) ≤ w i / (p i : ℝ)
    rw [div_le_div_iff₀ hp_j hp_i]
    linarith
  let α : Fin n → ℝ := fun k ↦
    if h : k.val + 1 < n then ρ k - ρ ⟨k.val + 1, h⟩ else ρ k
  have hα_nonneg : ∀ k : Fin n, 0 ≤ α k := by
    intro k
    unfold α
    split_ifs with h
    · have hle : k ≤ ⟨k.val + 1, h⟩ := Nat.le_succ k.val
      linarith [hρ_anti k ⟨k.val + 1, h⟩ hle]
    · exact div_nonneg (le_of_lt (jobs k).weight_pos) (le_of_lt (hp_rpos k))
  have hρ_eq : ∀ i : Fin n, ρ i = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k), α k := by
    intro i
    suffices ∀ d (i : Fin n), n - 1 - i.val = d →
        ρ i = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k), α k from
      this (n - 1 - i.val) i rfl
    intro d
    induction d with
    | zero =>
      intro i hi
      have hlast : ¬ (i.val + 1 < n) := by omega
      have hfilt : Finset.univ.filter (fun k : Fin n ↦ i ≤ k) = {i} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hik
          ext
          have : i.val ≤ k.val := hik
          omega
        · rintro rfl; exact le_rfl
      rw [hfilt, Finset.sum_singleton]
      simp [α, hlast]
    | succ d ih =>
      intro i hi
      have hlt : i.val + 1 < n := by omega
      let inext : Fin n := ⟨i.val + 1, hlt⟩
      have hfilt : Finset.univ.filter (fun k : Fin n ↦ i ≤ k) =
          insert i (Finset.univ.filter (fun k : Fin n ↦ inext ≤ k)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hik
          rcases eq_or_lt_of_le hik with rfl | hstrict
          · exact Or.inl rfl
          · right
            exact hstrict
        · rintro (rfl | hge)
          · exact le_rfl
          · exact le_trans (Nat.le_succ i.val) hge
      have hnotmem : i ∉ Finset.univ.filter (fun k : Fin n ↦ inext ≤ k) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        exact Nat.lt_succ_self i.val
      have hd_next : n - 1 - inext.val = d := by
        change n - 1 - (i.val + 1) = d
        omega
      rw [hfilt, Finset.sum_insert hnotmem, ← ih inext hd_next]
      simp [α, hlt, inext]
  have hcost_abel : ∀ c : Fin n → ℕ,
      ∑ i : Fin n, w i * (c i : ℝ) =
        ∑ k : Fin n, α k * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k),
          (p i : ℝ) * (c i : ℝ) := by
    intro c
    have h1 : ∀ i : Fin n, w i * (c i : ℝ) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k), α k * ((p i : ℝ) * (c i : ℝ)) := by
      intro i
      rw [← Finset.sum_mul, ← hρ_eq i]
      have hne : (p i : ℝ) ≠ 0 := ne_of_gt (hp_rpos i)
      change w i * (c i : ℝ) = w i / (p i : ℝ) * ((p i : ℝ) * (c i : ℝ))
      field_simp [hne]
    simp_rw [h1]
    have h2 : ∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k),
          α k * ((p i : ℝ) * (c i : ℝ)) =
        ∑ i : Fin n, ∑ k : Fin n, if i ≤ k then α k * ((p i : ℝ) * (c i : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  have hLHS : linTotalCost jobs (blockSchedule p) =
      ∑ i : Fin n, w i * (seqCompletionTime p i : ℝ) := by
    rw [linTotalCost_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [linJobPenalty_eq, completionTime_blockSchedule hp_pos i, hrel i, Nat.sub_zero]
  have hRHS : linTotalCost jobs S = ∑ i : Fin n, w i * (completionTime S i : ℝ) := by
    rw [linTotalCost_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [linJobPenalty_eq, hrel i, Nat.sub_zero]
  rw [hLHS, hRHS, hcost_abel, hcost_abel]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hα_nonneg k)
  have hnat : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), p i * seqCompletionTime p i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), p i * completionTime S i := by
    have h1 := two_mul_sum_seqCompletionTime p k
    have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), p i) ^ 2 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), (p i) ^ 2 ≤
        2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ k), p i * completionTime S i :=
      two_mul_sum_procTime_mul_completionTime_ge hS hp_pos
        (Finset.univ.filter (fun i : Fin n ↦ i ≤ k))
    omega
  exact_mod_cast hnat

/-- **Section 2.2 (lines 382–389)**: 2-approximation for weighted completion time
`1 | r_j, pmtn | ∑ w_j C_j`: if jobs `Fin n` are ordered by non-decreasing `p_i / w_i` and
a schedule `A` satisfies `C_j^A ≤ r_j + ∑_{k ≤ j} p_k`, then for every valid schedule `S`,
`∑ w_j C_j^A ≤ 2 * ∑ w_j C_j^S`. -/
theorem lin_preemptive_smith_two_approx {n : ℕ} (jobs : Fin n → LinearJob)
    (hord : ∀ i j : Fin n, i ≤ j →
      ((jobs i).procTime : ℝ) / (jobs i).weight ≤ ((jobs j).procTime : ℝ) / (jobs j).weight)
    {A S : Schedule (Fin n)}
    (hA_bound : ∀ j : Fin n, completionTime A j ≤ (jobs j).release +
      seqCompletionTime (fun i ↦ (jobs i).procTime) j)
    (hS : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S) :
    ∑ j : Fin n, (jobs j).weight * (completionTime A j : ℝ) ≤
      2 * ∑ j : Fin n, (jobs j).weight * (completionTime S j : ℝ) := by
  have h1 : ∑ j : Fin n, (jobs j).weight * (completionTime A j : ℝ) ≤
      (∑ j : Fin n, (jobs j).weight * ((jobs j).release : ℝ)) +
      ∑ j : Fin n, (jobs j).weight *
        (seqCompletionTime (fun i ↦ (jobs i).procTime) j : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (jobs j).weight_pos)
    exact_mod_cast hA_bound j
  have h2 : ∑ j : Fin n, (jobs j).weight * ((jobs j).release : ℝ) ≤
      ∑ j : Fin n, (jobs j).weight * (completionTime S j : ℝ) := by
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (le_of_lt (jobs j).weight_pos)
    exact_mod_cast release_le_completionTime hS (jobs j).procTime_pos
  let jobs0 : Fin n → LinearJob := fun i ↦
    ⟨0, (jobs i).procTime, (jobs i).weight, (jobs i).procTime_pos, (jobs i).weight_pos⟩
  have hS0 : IsValidSchedule (fun i ↦ (jobs0 i).release) (fun i ↦ (jobs0 i).procTime) S := by
    rcases (isValidSchedule_iff _ _ S).mp hS with ⟨H, hidle, _, hdone⟩
    exact (isValidSchedule_iff _ _ S).mpr ⟨H, hidle, fun _ _ _ ↦ Nat.zero_le _, hdone⟩
  have h3_raw := lin_offline_smith_optimal jobs0 (fun _ ↦ rfl) hord hS0
  have h3 : ∑ j : Fin n, (jobs j).weight *
      (seqCompletionTime (fun i ↦ (jobs i).procTime) j : ℝ) ≤
      ∑ j : Fin n, (jobs j).weight * (completionTime S j : ℝ) := by
    have hL : linTotalCost jobs0 (blockSchedule (fun i ↦ (jobs0 i).procTime)) =
        ∑ j : Fin n, (jobs j).weight *
          (seqCompletionTime (fun i ↦ (jobs i).procTime) j : ℝ) := by
      rw [linTotalCost_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [linJobPenalty_eq, completionTime_blockSchedule (fun i ↦ (jobs0 i).procTime_pos) j]
      simp [jobs0]
    have hR : linTotalCost jobs0 S = ∑ j : Fin n, (jobs j).weight * (completionTime S j : ℝ) := by
      rw [linTotalCost_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [linJobPenalty_eq]; simp [jobs0]
    linarith
  linarith

end LinearSmithRule

section NaiveLowerBound

private lemma sq_le_four_mul_two_pow (n : ℕ) : n ^ 2 ≤ 4 * 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · have h1 : (k + 3 + 1) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
        have hsq : (k + 3 + 1) ^ 2 = k ^ 2 + 8 * k + 16 := by ring
        have hsq2 : 2 * (k + 3) ^ 2 = 2 * k ^ 2 + 12 * k + 18 := by ring
        omega
      calc (k + 3 + 1) ^ 2 ≤ 2 * (k + 3) ^ 2 := h1
        _ ≤ 2 * (4 * 2 ^ (k + 3)) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (k + 3 + 1) := by rw [pow_succ]; ring

private lemma tendsto_nat_div_pow_zero {x : ℝ} (hx : 2 ≤ x) :
    Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) / x ^ t) Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun t : ℕ ↦ (4 : ℝ) / (t : ℝ)) ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨1, fun t ht ↦ ?_⟩
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx_pos : (0 : ℝ) < x := by linarith
    have hpow_ge : (2 : ℝ) ^ t ≤ x ^ t := pow_le_pow_left₀ (by norm_num) hx t
    have hsq : ((t : ℝ) ^ 2) ≤ 4 * (2 : ℝ) ^ t := by exact_mod_cast sq_le_four_mul_two_pow t
    rw [Real.norm_of_nonneg (div_nonneg (le_of_lt ht_pos) (pow_nonneg (le_of_lt hx_pos) t))]
    rw [div_le_div_iff₀ (pow_pos hx_pos t) ht_pos]
    nlinarith
  · exact tendsto_const_div_atTop_nhds_zero_nat 4

/-- Two-job lower-bound instance for the Naïve algorithm (Section 3.1, lines 435–441):
one linear job of processing time `d` and weight `M`, and one exponential job of processing
time `T` and starting penalty `s_min`, both released at time `0`. -/
def naiveLinJob (d : ℕ) (hd : 0 < d) (M : ℝ) (hM : 0 < M) : Unit → LinearJob :=
  fun _ ↦ ⟨0, d, M, hd, hM⟩

/-- The single exponential job in the Naïve algorithm lower-bound instance. -/
def naiveExpJob (T : ℕ) (hT : 0 < T) (sMin : ℝ) (hs : 0 < sMin) : Unit → ExpJob :=
  fun _ ↦ ⟨0, T, sMin, hT, hs⟩

/-- **Section 3.1 (lines 435–437)**: When `s_min * x ^ (d - 1) < M`, every valid Naïve
schedule on the two-job instance completes the linear job at time `d` and the exponential
job at time `d + T`, incurring exact cost `M * d + s_min * x ^ (T + d)`. -/
theorem naive_two_job_cost {x M sMin : ℝ} (hx : 1 ≤ x) (hM : 0 < M) (hs : 0 < sMin)
    {d T : ℕ} (hd : 0 < d) (hT : 0 < T) (hlt : sMin * x ^ (d - 1) < M)
    {S : Schedule (Unit ⊕ Unit)}
    (hval : IsValidSchedule (mixedRelease (naiveLinJob d hd M hM) (naiveExpJob T hT sMin hs))
      (mixedProcTime (naiveLinJob d hd M hM) (naiveExpJob T hT sMin hs)) S)
    (hnaive : IsNaive x (naiveLinJob d hd M hM) (naiveExpJob T hT sMin hs) S) :
    mixedTotalCost x (naiveLinJob d hd M hM) (naiveExpJob T hT sMin hs) S =
      M * (d : ℝ) + sMin * x ^ (T + d) := by
  let lin := naiveLinJob d hd M hM
  let exp := naiveExpJob T hT sMin hs
  have hnaive' := (isNaive_iff x lin exp S).mp hnaive
  have hlin_prefix : ∀ t ≤ d, workDone S (Sum.inl ()) t = t ∧ workDone S (Sum.inr ()) t = 0 := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨hwL, hwE⟩
      have hactL : IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S (Sum.inl ()) k :=
        (isActive_iff _ _ S _ k).mpr
          ⟨by simp [lin, naiveLinJob], by simp [lin, naiveLinJob]; omega⟩
      rcases hnaive' k ⟨Sum.inl (), hactL⟩ with ⟨j, hSk, _, hjmax⟩
      have hjL : j = Sum.inl () := by
        cases j with
        | inl u => cases u; rfl
        | inr u =>
          cases u
          have hcmp := hjmax (Sum.inl ()) hactL
          rw [mixedCurrentPenalty_inl, mixedCurrentPenalty_inr,
            expCurrentPenalty_eq_pow x (exp ()) (Nat.zero_le k)] at hcmp
          simp only [lin, exp, naiveLinJob, naiveExpJob, Nat.sub_zero] at hcmp
          have hk_le : k ≤ d - 1 := by omega
          have hpow : x ^ k ≤ x ^ (d - 1) := pow_le_pow_right₀ hx hk_le
          have : sMin * x ^ k ≤ sMin * x ^ (d - 1) := mul_le_mul_of_nonneg_left hpow (le_of_lt hs)
          linarith
      subst hjL
      have hne : S k ≠ some (Sum.inr ()) := by rw [hSk]; simp
      rw [workDone_succ_eq_self S hSk, workDone_succ_of_ne S hne, hwL, hwE]
      exact ⟨rfl, rfl⟩
  have hcL : completionTime (restrictLin S) () = d := by
    have hvalL := isValidSchedule_restrictLin hval
    have hd_succ : d - 1 + 1 = d := Nat.sub_add_cancel hd
    rw [← hd_succ, completionTime_eq_succ_iff hvalL hd]
    rcases hlin_prefix (d - 1) (by omega) with ⟨hw1, _⟩
    rcases hlin_prefix d le_rfl with ⟨hw2, _⟩
    have hS_last : S (d - 1) = some (Sum.inl ()) := by
      by_contra hne
      have := workDone_succ_of_ne S hne
      rw [hd_succ, hw2, hw1] at this
      omega
    refine ⟨restrictLin_eq_some_of_inl hS_last, ?_⟩
    rw [workDone_restrictLin, hw1]
    exact hd_succ
  have hexp_run : ∀ k ≤ T, workDone S (Sum.inr ()) (d + k) = k := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using (hlin_prefix d le_rfl).2
    | succ m ih =>
      intro hm
      have hwm := ih (by omega)
      have hactE : IsActive (mixedRelease lin exp) (mixedProcTime lin exp) S (Sum.inr ()) (d + m) :=
        (isActive_iff _ _ S _ (d + m)).mpr
          ⟨by simp [exp, naiveExpJob], by simp [exp, naiveExpJob]; omega⟩
      rcases hnaive' (d + m) ⟨Sum.inr (), hactE⟩ with ⟨j, hSdm, hjact, _⟩
      have hjE : j = Sum.inr () := by
        cases j with
        | inr u => cases u; rfl
        | inl u =>
          cases u
          have hwL_d : workDone S (Sum.inl ()) d = d := (hlin_prefix d le_rfl).1
          have hwL_ge : d ≤ workDone S (Sum.inl ()) (d + m) := by
            have hmono := workDone_mono S (Sum.inl ()) (Nat.le_add_right d m)
            omega
          have hltL : workDone S (Sum.inl ()) (d + m) < d := by
            have hlt := ((isActive_iff _ _ S _ _).mp hjact).2
            rw [mixedProcTime_inl] at hlt
            exact hlt
          omega
      subst hjE
      have hsucc : d + (m + 1) = (d + m) + 1 := by omega
      rw [hsucc, workDone_succ_eq_self S hSdm, hwm]
  have hcE : completionTime (restrictExp S) () = d + T := by
    have hvalE := isValidSchedule_restrictExp hval
    have hT_succ : (d + T - 1) + 1 = d + T := by omega
    rw [← hT_succ, completionTime_eq_succ_iff hvalE hT]
    have h1 := hexp_run (T - 1) (by omega)
    have h2 := hexp_run T le_rfl
    have heq_sub : d + (T - 1) = d + T - 1 := by omega
    rw [heq_sub] at h1
    have hS_last : S (d + T - 1) = some (Sum.inr ()) := by
      by_contra hne
      have := workDone_succ_of_ne S hne
      rw [hT_succ, h2, h1] at this
      omega
    refine ⟨restrictExp_eq_some_of_inr hS_last, ?_⟩
    rw [workDone_restrictExp, h1]
    change T - 1 + 1 = T
    omega
  rw [mixedTotalCost_eq, linTotalCost_eq_sum, expTotalCost_eq_sum]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hcL, hcE]
  rw [linJobPenalty_eq, expJobPenalty_eq_pow x (exp ()) (Nat.zero_le _)]
  simp only [exp, naiveLinJob, naiveExpJob, Nat.sub_zero]
  rw [add_comm d T]

/-- Explicit alternative schedule on the two-job Naïve lower-bound instance: process the
exponential job during `[0, T)` and the linear job during `[T, T + d)`. -/
def naiveAltSchedule (d T : ℕ) : Schedule (Unit ⊕ Unit) :=
  fun t ↦ if t < T then some (Sum.inr ()) else if t < T + d then some (Sum.inl ()) else none

/-- The alternative schedule is valid and incurs cost `s_min * x ^ T + M * (T + d)`. -/
theorem naiveAltSchedule_valid_and_cost {x M sMin : ℝ} (hM : 0 < M) (hs : 0 < sMin)
    {d T : ℕ} (hd : 0 < d) (hT : 0 < T) :
    IsValidSchedule (mixedRelease (naiveLinJob d hd M hM) (naiveExpJob T hT sMin hs))
      (mixedProcTime (naiveLinJob d hd M hM) (naiveExpJob T hT sMin hs))
      (naiveAltSchedule d T) ∧
    mixedTotalCost x (naiveLinJob d hd M hM) (naiveExpJob T hT sMin hs) (naiveAltSchedule d T) =
      M * ((T + d : ℕ) : ℝ) + sMin * x ^ T := by
  classical
  let lin := naiveLinJob d hd M hM
  let exp := naiveExpJob T hT sMin hs
  let S := naiveAltSchedule d T
  have hval : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S := by
    rw [isValidSchedule_iff]
    refine ⟨T + d, ?_, ?_, ?_⟩
    · intro t ht
      have h1 : ¬ (t < T) := by omega
      have h2 : ¬ (t < T + d) := by omega
      simp [S, naiveAltSchedule, h1, h2]
    · rintro t (l | e) _ <;> simp [lin, exp, naiveLinJob, naiveExpJob]
    · intro j
      cases j with
      | inl u =>
        cases u
        have hcard : workDone S (Sum.inl ()) (T + d) = (Finset.Ico T (T + d)).card := by
          refine workDone_eq_card_of_mem_iff _ _ _ _ fun τ ↦ ?_
          simp only [Finset.mem_Ico, S, naiveAltSchedule]
          split_ifs with h1 h2
          · simp; omega
          · simp; omega
          · simp; omega
        rw [hcard, Nat.card_Ico, mixedProcTime_inl]
        change T + d - T = d
        omega
      | inr u =>
        cases u
        have hcard : workDone S (Sum.inr ()) (T + d) = (Finset.range T).card := by
          refine workDone_eq_card_of_mem_iff _ _ _ _ fun τ ↦ ?_
          simp only [Finset.mem_range, S, naiveAltSchedule]
          split_ifs with h1 h2
          · simp; omega
          · simp [h1]
          · simp [h1]
        rw [hcard, Finset.card_range, mixedProcTime_inr]
        rfl
  refine ⟨hval, ?_⟩
  have hcL : completionTime (restrictLin S) () = T + d := by
    have hvalL := isValidSchedule_restrictLin hval
    have hsucc : (T + d - 1) + 1 = T + d := by omega
    rw [← hsucc, completionTime_eq_succ_iff hvalL hd]
    constructor
    · have h1 : ¬ (T + d - 1 < T) := by omega
      have h2 : T + d - 1 < T + d := by omega
      have hS_at : S (T + d - 1) = some (Sum.inl ()) := by
        simp [S, naiveAltSchedule, h1, h2]
      exact restrictLin_eq_some_of_inl hS_at
    · rw [workDone_restrictLin]
      have hcard : workDone S (Sum.inl ()) (T + d - 1) = (Finset.Ico T (T + d - 1)).card := by
        refine workDone_eq_card_of_mem_iff _ _ _ _ fun τ ↦ ?_
        simp only [Finset.mem_Ico, S, naiveAltSchedule]
        split_ifs with h1 h2
        · simp; omega
        · simp; omega
        · simp; omega
      rw [hcard, Nat.card_Ico]
      change T + d - 1 - T + 1 = d
      omega
  have hcE : completionTime (restrictExp S) () = T := by
    have hvalE := isValidSchedule_restrictExp hval
    have hsucc : (T - 1) + 1 = T := by omega
    rw [← hsucc, completionTime_eq_succ_iff hvalE hT]
    constructor
    · have h1 : T - 1 < T := by omega
      have hS_at : S (T - 1) = some (Sum.inr ()) := by
        simp [S, naiveAltSchedule, h1]
      exact restrictExp_eq_some_of_inr hS_at
    · rw [workDone_restrictExp]
      have hcard : workDone S (Sum.inr ()) (T - 1) = (Finset.range (T - 1)).card := by
        refine workDone_eq_card_of_mem_iff _ _ _ _ fun τ ↦ ?_
        simp only [Finset.mem_range, S, naiveAltSchedule]
        split_ifs with h1 h2
        · simp
        · simp; omega
        · simp; omega
      rw [hcard, Finset.card_range]
      change T - 1 + 1 = T
      omega
  change mixedTotalCost x lin exp S = M * ((T + d : ℕ) : ℝ) + sMin * x ^ T
  rw [mixedTotalCost_eq, linTotalCost_eq_sum, expTotalCost_eq_sum]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hcL, hcE]
  rw [linJobPenalty_eq, expJobPenalty_eq_pow x (exp ()) (Nat.zero_le _)]
  simp [lin, exp, naiveLinJob, naiveExpJob]

/-- **Section 3.1 (line 438)**: Asymptotic competitive ratio limit of the Naïve algorithm on
the two-job instance: as `T → ∞`, `(M * d + s_min * x ^ (T + d)) / (s_min * x ^ T + M * (T + d))`
converges to `x ^ d` (which equals `M / s_min` when `M = s_min * x ^ d`, and is `≥ M / s_min`
whenever `M ≤ s_min * x ^ d`). -/
theorem naive_competitive_ratio_tendsto {x M sMin : ℝ} (hx : 2 ≤ x) (hs : 0 < sMin) (d : ℕ) :
    Filter.Tendsto
      (fun T : ℕ ↦ (M * (d : ℝ) + sMin * x ^ (T + d)) / (M * ((T + d : ℕ) : ℝ) + sMin * x ^ T))
      Filter.atTop (nhds (x ^ d)) := by
  have hx_pos : 0 < x := by linarith
  have hinv : Filter.Tendsto (fun T : ℕ ↦ (1 : ℝ) / x ^ T) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun T : ℕ ↦ (x⁻¹) ^ T) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (le_of_lt hx_pos))
        (inv_lt_one_of_one_lt₀ (by linarith))
    simpa [one_div, inv_pow] using h1
  have hlin : Filter.Tendsto (fun T : ℕ ↦ (T : ℝ) / x ^ T) Filter.atTop (nhds 0) :=
    tendsto_nat_div_pow_zero hx
  have hnum : Filter.Tendsto (fun T : ℕ ↦ M * (d : ℝ) * (1 / x ^ T) + sMin * x ^ d)
      Filter.atTop (nhds (sMin * x ^ d)) := by
    simpa using (hinv.const_mul (M * (d : ℝ))).add_const (sMin * x ^ d)
  have hden : Filter.Tendsto
      (fun T : ℕ ↦ M * ((T : ℝ) / x ^ T) + M * (d : ℝ) * (1 / x ^ T) + sMin)
      Filter.atTop (nhds sMin) := by
    simpa using ((hlin.const_mul M).add (hinv.const_mul (M * (d : ℝ)))).add_const sMin
  have hdiv : Filter.Tendsto
      (fun T : ℕ ↦ (M * (d : ℝ) * (1 / x ^ T) + sMin * x ^ d) /
        (M * ((T : ℝ) / x ^ T) + M * (d : ℝ) * (1 / x ^ T) + sMin))
      Filter.atTop (nhds (x ^ d)) := by
    have hq := hnum.div hden (ne_of_gt hs)
    have heq : sMin * x ^ d / sMin = x ^ d := mul_div_cancel_left₀ _ (ne_of_gt hs)
    rwa [heq] at hq
  refine hdiv.congr' ?_
  filter_upwards with T
  have hne : x ^ T ≠ 0 := ne_of_gt (pow_pos hx_pos T)
  rw [pow_add]
  push_cast
  field_simp [hne]

/-- **Section 3.1 (lines 434–441)**: The Naïve algorithm has competitive ratio at least
`M / s_min` (`Ω(M / s_min)`): for any `x ≥ 2`, `M > s_min > 0`, and `ε > 0`, there is a
2-job instance with max linear weight `M` and min starting penalty `s_min` and a valid
schedule `S_alt` such that every valid Naïve schedule `S` incurs strictly more than
`(M / s_min - ε) * Cost(S_alt)`. -/
theorem naive_competitive_ratio_lower_bound {x M sMin ε : ℝ}
    (hx : 2 ≤ x) (hs : 0 < sMin) (hMs : sMin < M) (hε : 0 < ε) :
    ∃ (d T : ℕ) (hd : 0 < d) (hT : 0 < T) (S_alt : Schedule (Unit ⊕ Unit)),
      IsValidSchedule (mixedRelease (naiveLinJob d hd M (lt_trans hs hMs))
        (naiveExpJob T hT sMin hs))
        (mixedProcTime (naiveLinJob d hd M (lt_trans hs hMs))
        (naiveExpJob T hT sMin hs)) S_alt ∧
      ∀ S : Schedule (Unit ⊕ Unit),
        IsValidSchedule (mixedRelease (naiveLinJob d hd M (lt_trans hs hMs))
          (naiveExpJob T hT sMin hs))
          (mixedProcTime (naiveLinJob d hd M (lt_trans hs hMs))
          (naiveExpJob T hT sMin hs)) S →
        IsNaive x (naiveLinJob d hd M (lt_trans hs hMs)) (naiveExpJob T hT sMin hs) S →
        (M / sMin - ε) *
          mixedTotalCost x (naiveLinJob d hd M (lt_trans hs hMs))
            (naiveExpJob T hT sMin hs) S_alt <
        mixedTotalCost x (naiveLinJob d hd M (lt_trans hs hMs))
          (naiveExpJob T hT sMin hs) S := by
  classical
  have hM : 0 < M := lt_trans hs hMs
  have hx1 : 1 < x := by linarith
  have hex_d : ∃ k : ℕ, M ≤ sMin * x ^ k := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt hx1
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp ht (M / sMin)).exists
    refine ⟨k, ?_⟩
    have hmul : M ≤ x ^ k * sMin := (div_le_iff₀ hs).mp hk
    linarith
  let d := Nat.find hex_d
  have hd_ge : M ≤ sMin * x ^ d := Nat.find_spec hex_d
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, pow_zero, mul_one] at hd_ge
    linarith
  have hd_lt : sMin * x ^ (d - 1) < M := by
    have hnot : ¬ (M ≤ sMin * x ^ (d - 1)) := Nat.find_min hex_d (by omega)
    linarith
  have hxd_ge : M / sMin ≤ x ^ d := (div_le_iff₀ hs).mpr (by linarith)
  have htend := naive_competitive_ratio_tendsto (M := M) hx hs d
  have hev : ∀ᶠ T : ℕ in Filter.atTop,
      x ^ d - ε < (M * (d : ℝ) + sMin * x ^ (T + d)) / (M * ((T + d : ℕ) : ℝ) + sMin * x ^ T) :=
    (tendsto_order.mp htend).1 (x ^ d - ε) (by linarith)
  rcases Filter.eventually_atTop.mp hev with ⟨T₀, hT₀⟩
  let T := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_max_right T₀ 1)
  have hratio : M / sMin - ε <
      (M * (d : ℝ) + sMin * x ^ (T + d)) / (M * ((T + d : ℕ) : ℝ) + sMin * x ^ T) :=
    lt_of_le_of_lt (by linarith) (hT₀ T (le_max_left T₀ 1))
  rcases naiveAltSchedule_valid_and_cost (x := x) hM hs hd_pos hT_pos with ⟨hval_alt, hcost_alt⟩
  refine ⟨d, T, hd_pos, hT_pos, naiveAltSchedule d T, hval_alt, fun S hvalS hnaiveS ↦ ?_⟩
  rw [hcost_alt, naive_two_job_cost (by linarith) hM hs hd_pos hT_pos hd_lt hvalS hnaiveS]
  have hden_pos : 0 < M * ((T + d : ℕ) : ℝ) + sMin * x ^ T := by positivity
  exact (lt_div_iff₀ hden_pos).mp hratio

end NaiveLowerBound

section ExponentialSmithRule

/-- **Section 3.1 (lines 444–448)**: Exact swap criterion for two back-to-back exponential
jobs starting at time `t₀`: scheduling `j` before `i` reduces total penalty iff
`s_i * x ^ p_i / (x ^ p_i - 1) < s_j * x ^ p_j / (x ^ p_j - 1)`. -/
theorem exp_offline_swap_iff {x s₁ s₂ : ℝ} (hx : 1 < x) {t₀ p₁ p₂ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    s₂ * x ^ (t₀ + p₂) + s₁ * x ^ (t₀ + p₁ + p₂) <
        s₁ * x ^ (t₀ + p₁) + s₂ * x ^ (t₀ + p₁ + p₂) ↔
      s₁ * x ^ p₁ / (x ^ p₁ - 1) < s₂ * x ^ p₂ / (x ^ p₂ - 1) := by
  have hx_pos : 0 < x := by linarith
  have hxt₀ : 0 < x ^ t₀ := pow_pos hx_pos t₀
  have h1 : 0 < x ^ p₁ - 1 := sub_pos.mpr (one_lt_pow₀ hx (Nat.ne_of_gt hp₁))
  have h2 : 0 < x ^ p₂ - 1 := sub_pos.mpr (one_lt_pow₀ hx (Nat.ne_of_gt hp₂))
  rw [div_lt_div_iff₀ h1 h2]
  have hLHS : (s₁ * x ^ (t₀ + p₁) + s₂ * x ^ (t₀ + p₁ + p₂)) -
      (s₂ * x ^ (t₀ + p₂) + s₁ * x ^ (t₀ + p₁ + p₂)) =
      x ^ t₀ * (s₂ * x ^ p₂ * (x ^ p₁ - 1) - s₁ * x ^ p₁ * (x ^ p₂ - 1)) := by
    simp only [pow_add]
    ring
  constructor
  · intro h
    have hpos : 0 < x ^ t₀ * (s₂ * x ^ p₂ * (x ^ p₁ - 1) - s₁ * x ^ p₁ * (x ^ p₂ - 1)) := by
      linarith
    have hpos2 : 0 < s₂ * x ^ p₂ * (x ^ p₁ - 1) - s₁ * x ^ p₁ * (x ^ p₂ - 1) :=
      pos_of_mul_pos_right hpos (le_of_lt hxt₀)
    linarith
  · intro h
    have hpos : 0 < x ^ t₀ * (s₂ * x ^ p₂ * (x ^ p₁ - 1) - s₁ * x ^ p₁ * (x ^ p₂ - 1)) :=
      mul_pos hxt₀ (by linarith)
    linarith

/-- Non-strict swap inequality for exponential jobs. -/
private lemma exp_offline_swap_le {x s₁ s₂ : ℝ} (hx : 1 < x) {t₀ p₁ p₂ : ℕ}
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (h : s₁ * x ^ p₁ / (x ^ p₁ - 1) ≤ s₂ * x ^ p₂ / (x ^ p₂ - 1)) :
    s₂ * x ^ (t₀ + p₂) + s₁ * x ^ (t₀ + p₁ + p₂) ≤
      s₁ * x ^ (t₀ + p₁) + s₂ * x ^ (t₀ + p₁ + p₂) := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact le_of_lt ((exp_offline_swap_iff hx hp₁ hp₂).mpr hlt)
  · have h1 : 0 < x ^ p₁ - 1 := sub_pos.mpr (one_lt_pow₀ hx (Nat.ne_of_gt hp₁))
    have h2 : 0 < x ^ p₂ - 1 := sub_pos.mpr (one_lt_pow₀ hx (Nat.ne_of_gt hp₂))
    have heq' : s₁ * x ^ p₁ * (x ^ p₂ - 1) = s₂ * x ^ p₂ * (x ^ p₁ - 1) :=
      (div_eq_div_iff (ne_of_gt h1) (ne_of_gt h2)).mp heq
    have hdiff : (s₁ * x ^ (t₀ + p₁) + s₂ * x ^ (t₀ + p₁ + p₂)) -
        (s₂ * x ^ (t₀ + p₂) + s₁ * x ^ (t₀ + p₁ + p₂)) =
        x ^ t₀ * (s₂ * x ^ p₂ * (x ^ p₁ - 1) - s₁ * x ^ p₁ * (x ^ p₂ - 1)) := by
      simp only [pow_add]
      ring
    rw [heq', sub_self, mul_zero] at hdiff
    linarith

/-- Exponential Smith priority `s_i * x ^ p_i / (x ^ p_i - 1)`. -/
noncomputable def expSmithRatio (x : ℝ) (job : ExpJob) : ℝ :=
  job.startPenalty * x ^ job.procTime / (x ^ job.procTime - 1)

/-- Non-preemptive offline cost of executing exponential jobs in permutation order `π`. -/
private noncomputable def permExpCost {n : ℕ} (x : ℝ) (jobs : Fin n → ExpJob)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k : Fin n, (jobs (π k)).startPenalty *
    x ^ seqCompletionTime (fun j ↦ (jobs (π j)).procTime) k

/-- Number of inversions of a permutation `π : Equiv.Perm (Fin n)`. -/
private def permInversions {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ π p.2 < π p.1)).card

private lemma exists_adj_inversion {n : ℕ} (π : Equiv.Perm (Fin n)) (h : π ≠ 1) :
    ∃ k : Fin n, ∃ hk : k.val + 1 < n, π ⟨k.val + 1, hk⟩ < π k := by
  by_contra hno
  push Not at hno
  have hmono : ∀ a b : Fin n, a ≤ b → π a ≤ π b := by
    intro a b hab
    suffices ∀ d (a b : Fin n), a.val + d = b.val → π a ≤ π b from
      this (b.val - a.val) a b (by omega)
    intro d
    induction d with
    | zero =>
      intro a b hEq
      have : a = b := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ d ih =>
      intro a b hEq
      have ha1 : a.val + 1 < n := by omega
      let a' : Fin n := ⟨a.val + 1, ha1⟩
      have ha'_eq : a'.val + d = b.val := by
        change a.val + 1 + d = b.val
        omega
      exact le_trans (hno a ha1) (ih a' b ha'_eq)
  have hstrict : StrictMono π := by
    intro a b hab
    exact lt_of_le_of_ne (hmono a b (le_of_lt hab)) (fun heq ↦ ne_of_lt hab (π.injective heq))
  have hid : π = 1 := by
    ext i
    have hge : ∀ k : Fin n, k.val ≤ (π k).val := by
      suffices ∀ m (k : Fin n), k.val = m → m ≤ (π k).val from fun k ↦ this k.val k rfl
      intro m
      induction m with
      | zero => intro k _; exact Nat.zero_le _
      | succ m ih =>
        intro k hk
        let kpred : Fin n := ⟨m, by omega⟩
        have hlt : (π kpred).val < (π k).val := hstrict (by change m < k.val; omega)
        have hm := ih kpred rfl
        omega
    have hle : ∀ k : Fin n, (π k).val ≤ k.val := by
      suffices ∀ d (j : Fin n), n - 1 - j.val = d → (π j).val ≤ j.val from
        fun k ↦ this (n - 1 - k.val) k rfl
      intro d
      induction d with
      | zero =>
        intro j hj
        have h1 := (π j).isLt
        omega
      | succ d ih' =>
        intro j hj
        have hj1 : j.val + 1 < n := by omega
        let j' : Fin n := ⟨j.val + 1, hj1⟩
        have hlt : (π j).val < (π j').val := hstrict (by change j.val < j.val + 1; omega)
        have hdj' : n - 1 - j'.val = d := by
          change n - 1 - (j.val + 1) = d
          omega
        have hle' := ih' j' hdj'
        have hj'v : j'.val = j.val + 1 := rfl
        omega
    exact le_antisymm (hle i) (hge i)
  exact h hid

private lemma permInversions_swap_adj_lt {n : ℕ} (π : Equiv.Perm (Fin n))
    {k : Fin n} (hk : k.val + 1 < n) (hinv : π ⟨k.val + 1, hk⟩ < π k) :
    permInversions (π * Equiv.swap k ⟨k.val + 1, hk⟩) < permInversions π := by
  let k' : Fin n := ⟨k.val + 1, hk⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap k k'
  let π' := π * σ
  let S := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ π p.2 < π p.1)
  let S' := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ π' p.2 < π' p.1)
  have hkk' : k < k' := Nat.lt_succ_self k.val
  have hmem : (k, k') ∈ S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hkk', hinv⟩
  have hnotmem : (k, k') ∉ S' := by
    intro hm
    have hlt := (Finset.mem_filter.mp hm).2.2
    have h1 : π' k' = π k := by simp [π', σ]
    have h2 : π' k = π k' := by simp [π', σ]
    rw [h1, h2] at hlt
    exact not_lt.mpr (le_of_lt hinv) hlt
  have hinj : Finset.card S' ≤ (S.erase (k, k')).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (σ p.1, σ p.2)) ?_ ?_
    · intro ⟨a, b⟩ hab
      have hab_prop : a < b ∧ π' b < π' a := (Finset.mem_filter.mp hab).2
      rcases hab_prop with ⟨hab_lt, hπ'_lt⟩
      have hne_pair : (a, b) ≠ (k, k') := fun hEq ↦ hnotmem (hEq ▸ hab)
      have hlt_σ : σ a < σ b := by
        by_cases ha1 : a = k
        · subst ha1
          have hb_ne : b ≠ k' := fun h ↦ hne_pair (Prod.ext rfl h)
          have hb_gt : k' < b := by
            have hk'v : k'.val = a.val + 1 := rfl
            have hltab : a.val < b.val := hab_lt
            have hnebv : b.val ≠ a.val + 1 := fun h ↦ hb_ne (Fin.ext (by omega))
            change k'.val < b.val
            omega
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hab_lt) hb_ne]
          exact hb_gt
        · by_cases ha2 : a = k'
          · subst ha2
            have hb_gt : k' < b := hab_lt
            rw [Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hkk' hb_gt)) (ne_of_gt hb_gt)]
            exact lt_trans hkk' hb_gt
          · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
            by_cases hb1 : b = k
            · subst hb1
              rw [Equiv.swap_apply_left]
              exact lt_trans hab_lt hkk'
            · by_cases hb2 : b = k'
              · subst hb2
                rw [Equiv.swap_apply_right]
                change a.val < k.val
                have : a.val < k.val + 1 := hab_lt
                have : a.val ≠ k.val := fun h ↦ ha1 (Fin.ext h)
                omega
              · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]
                exact hab_lt
      have hne_σ : (σ a, σ b) ≠ (k, k') := by
        intro hEq
        have h1 : σ a = k := congrArg Prod.fst hEq
        have h2 : σ b = k' := congrArg Prod.snd hEq
        have ha : a = k' := by simpa [σ] using congrArg σ h1
        have hb : b = k := by simpa [σ] using congrArg σ h2
        subst ha hb
        exact not_lt.mpr (le_of_lt hkk') hab_lt
      refine Finset.mem_erase.mpr ⟨hne_σ, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hlt_σ, hπ'_lt⟩
    · intro p₁ _ p₂ _ hEq
      have h1 : σ p₁.1 = σ p₂.1 := congrArg Prod.fst hEq
      have h2 : σ p₁.2 = σ p₂.2 := congrArg Prod.snd hEq
      exact Prod.ext (σ.injective h1) (σ.injective h2)
  unfold permInversions
  have hlt_card : (S.erase (k, k')).card < S.card := Finset.card_erase_lt_of_mem hmem
  exact lt_of_le_of_lt hinj hlt_card

private lemma permExpCost_swap_adj_le {n : ℕ} {x : ℝ} (hx : 1 < x)
    (jobs : Fin n → ExpJob) (π : Equiv.Perm (Fin n))
    {k : Fin n} (hk : k.val + 1 < n)
    (hscore : expSmithRatio x (jobs (π k)) ≤ expSmithRatio x (jobs (π ⟨k.val + 1, hk⟩))) :
    permExpCost x jobs (π * Equiv.swap k ⟨k.val + 1, hk⟩) ≤ permExpCost x jobs π := by
  let k' : Fin n := ⟨k.val + 1, hk⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap k k'
  let π' := π * σ
  let p : Fin n → ℕ := fun j ↦ (jobs (π j)).procTime
  let p' : Fin n → ℕ := fun j ↦ (jobs (π' j)).procTime
  let t₀ : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), p j
  have hct_other : ∀ i : Fin n, i ≠ k → i ≠ k' →
      seqCompletionTime p' i = seqCompletionTime p i := by
    intro i hik hik'
    unfold seqCompletionTime
    by_cases hlt : i < k
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj1 : j ≠ k := ne_of_lt (lt_of_le_of_lt hj hlt)
      have hj2 : j ≠ k' := ne_of_lt (lt_trans (lt_of_le_of_lt hj hlt) (Nat.lt_succ_self k.val))
      simp [p', p, π', σ, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    · have hgt : k' < i := by
        change k.val + 1 < i.val
        have hki : k < i := lt_of_le_of_ne (le_of_not_gt hlt) hik.symm
        have hki_val : k.val < i.val := hki
        have : i.val ≠ k.val + 1 := fun h ↦ hik' (Fin.ext h)
        omega
      refine Finset.sum_bij (fun j _ ↦ σ j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_cases hjk : j = k
        · subst hjk; rw [Equiv.swap_apply_left]; exact le_of_lt hgt
        · by_cases hjk' : j = k'
          · subst hjk'; rw [Equiv.swap_apply_right]
            exact le_of_lt (lt_trans (Nat.lt_succ_self _) hgt)
          · rw [Equiv.swap_apply_of_ne_of_ne hjk hjk']; exact hj
      · intro j₁ _ j₂ _ hEq; exact σ.injective hEq
      · intro j hj
        refine ⟨σ j, ?_, by simp [σ]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_cases hjk : j = k
        · subst hjk; rw [Equiv.swap_apply_left]; exact le_of_lt hgt
        · by_cases hjk' : j = k'
          · subst hjk'; rw [Equiv.swap_apply_right]
            exact le_of_lt (lt_trans (Nat.lt_succ_self _) hgt)
          · rw [Equiv.swap_apply_of_ne_of_ne hjk hjk']; exact hj
      · intro j _
        simp [p', p, π']
  have hct_k : seqCompletionTime p k = t₀ + p k := seqCompletionTime_eq_prev_add p k
  have hct_k' : seqCompletionTime p k' = t₀ + p k + p k' := by
    rw [seqCompletionTime_eq_prev_add p k']
    have heq : Finset.univ.filter (fun j : Fin n ↦ j < k') =
        Finset.univ.filter (fun j : Fin n ↦ j ≤ k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change j.val < k.val + 1 ↔ j.val ≤ k.val
      omega
    rw [heq]
    exact congrArg (· + p k') hct_k
  have hprev_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < k), p' j = t₀ := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj1 : j ≠ k := ne_of_lt hj
    have hj2 : j ≠ k' := ne_of_lt (lt_trans hj (Nat.lt_succ_self k.val))
    simp [p', p, π', σ, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  have hct'_k : seqCompletionTime p' k = t₀ + p k' := by
    rw [seqCompletionTime_eq_prev_add p' k, hprev_eq]
    simp [p', p, π', σ]
  have hct'_k' : seqCompletionTime p' k' = t₀ + p k + p k' := by
    rw [seqCompletionTime_eq_prev_add p' k']
    have heq : Finset.univ.filter (fun j : Fin n ↦ j < k') =
        Finset.univ.filter (fun j : Fin n ↦ j ≤ k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change j.val < k.val + 1 ↔ j.val ≤ k.val
      omega
    rw [heq]
    have h1 : seqCompletionTime p' k = t₀ + p k' := hct'_k
    have h2 : p' k' = p k := by simp [p', p, π', σ]
    change seqCompletionTime p' k + p' k' = t₀ + p k + p k'
    omega
  have hne : k ≠ k' := ne_of_lt (Nat.lt_succ_self k.val)
  let pair : Finset (Fin n) := {k, k'}
  have hsplit : ∀ f : Fin n → ℝ,
      ∑ i : Fin n, f i = (∑ i ∈ Finset.univ \ pair, f i) + (f k + f k') := by
    intro f
    have hsub : pair ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_sdiff hsub, Finset.sum_pair hne, add_comm]
  unfold permExpCost
  rw [hsplit, hsplit]
  have hcomp_eq :
      ∑ i ∈ Finset.univ \ pair,
        (jobs (π' i)).startPenalty * x ^ seqCompletionTime p' i =
      ∑ i ∈ Finset.univ \ pair,
        (jobs (π i)).startPenalty * x ^ seqCompletionTime p i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_not : i ∉ pair := (Finset.mem_sdiff.mp hi).2
    have hik : i ≠ k := fun h ↦ hi_not (by simp [pair, h])
    have hik' : i ≠ k' := fun h ↦ hi_not (by simp [pair, h])
    rw [hct_other i hik hik']
    simp [π', σ, Equiv.swap_apply_of_ne_of_ne hik hik']
  rw [hcomp_eq]
  apply add_le_add_right
  rw [hct_k, hct_k', hct'_k, hct'_k']
  have hπ'k : π' k = π k' := by simp [π', σ]
  have hπ'k' : π' k' = π k := by simp [π', σ]
  rw [hπ'k, hπ'k']
  exact exp_offline_swap_le hx (jobs (π k)).procTime_pos (jobs (π k')).procTime_pos hscore

/-- **Section 3.1 (lines 444–448)**: Full offline optimality of Smith's rule for exponential
jobs over ALL valid (including preemptive!) schedules. If all release times are `0`, `x > 1`,
and jobs `Fin n` are ordered by non-increasing `expSmithRatio x (jobs i)`, then
`blockSchedule` achieves minimum total exponential penalty. -/
theorem exp_offline_smith_optimal {n : ℕ} {x : ℝ} (hx : 1 < x) (jobs : Fin n → ExpJob)
    (hrel : ∀ i, (jobs i).release = 0)
    (hord : ∀ i j : Fin n, i ≤ j → expSmithRatio x (jobs j) ≤ expSmithRatio x (jobs i))
    {S : Schedule (Fin n)}
    (hS : IsValidSchedule (fun i ↦ (jobs i).release) (fun i ↦ (jobs i).procTime) S) :
    expTotalCost x jobs (blockSchedule (fun i ↦ (jobs i).procTime)) ≤ expTotalCost x jobs S := by
  let c : Fin n → ℕ := fun i ↦ completionTime S i
  let π : Equiv.Perm (Fin n) := Tuple.sort c
  have hπ_mono : Monotone (c ∘ π) := Tuple.monotone_sort c
  have hstep1 : permExpCost x jobs π ≤ expTotalCost x jobs S := by
    unfold permExpCost
    rw [expTotalCost_eq_sum]
    rw [← Equiv.sum_comp π (fun i ↦ expJobPenalty x (jobs i) (completionTime S i))]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [expJobPenalty_eq_pow x (jobs (π k)) (by rw [hrel]; exact Nat.zero_le _), hrel, Nat.sub_zero]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_of_lt hx) ?_)
      (le_of_lt (jobs (π k)).startPenalty_pos)
    unfold seqCompletionTime
    let U : Finset (Fin n) := (Finset.univ.filter (fun j : Fin n ↦ j ≤ k)).image π
    have hsum_U : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ k), (jobs (π j)).procTime =
        ∑ i ∈ U, workDone S i (c (π k)) := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ π.injective hab)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hcj : c (π j) ≤ c (π k) := hπ_mono hj
      exact (workDone_eq_procTime_of_ge_completionTime hS (jobs (π j)).procTime_pos hcj).symm
    rw [hsum_U]
    have hle := sum_workDone_sub_le S U (Nat.zero_le (c (π k)))
    simpa only [workDone_zero, Nat.sub_zero] using hle
  have hstep2 : ∀ m (σ : Equiv.Perm (Fin n)), permInversions σ = m →
      permExpCost x jobs 1 ≤ permExpCost x jobs σ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro σ hσ
      by_cases h1 : σ = 1
      · subst h1; exact le_rfl
      · rcases exists_adj_inversion σ h1 with ⟨k, hk, hinv⟩
        let σ' := σ * Equiv.swap k ⟨k.val + 1, hk⟩
        have hlt_inv : permInversions σ' < m := by
          rw [← hσ]
          exact permInversions_swap_adj_lt σ hk hinv
        have hscore : expSmithRatio x (jobs (σ k)) ≤ expSmithRatio x (jobs (σ ⟨k.val + 1, hk⟩)) :=
          hord (σ ⟨k.val + 1, hk⟩) (σ k) (le_of_lt hinv)
        exact le_trans (ih (permInversions σ') hlt_inv σ' rfl)
          (permExpCost_swap_adj_le hx jobs σ hk hscore)
  have hblock : expTotalCost x jobs (blockSchedule (fun i ↦ (jobs i).procTime)) =
      permExpCost x jobs 1 := by
    rw [expTotalCost_eq_sum]
    unfold permExpCost
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [completionTime_blockSchedule (fun i ↦ (jobs i).procTime_pos) k,
      expJobPenalty_eq_pow x (jobs k) (by rw [hrel]; exact Nat.zero_le _), hrel, Nat.sub_zero]
    rfl
  rw [hblock]
  exact le_trans (hstep2 (permInversions π) π rfl) hstep1

end ExponentialSmithRule

section DecompositionBound

/-- **Section 3.2 (line 470)**: The total penalty of any valid mixed schedule splits into
the sum of its restricted linear schedule penalty and restricted exponential schedule penalty,
hence is at least `L_OPT + E_OPT`. -/
theorem opt_decomposition_bound {ιL ιE : Type*} [Fintype ιL] [Fintype ιE]
    (x : ℝ) (lin : ιL → LinearJob) (exp : ιE → ExpJob)
    {L_opt E_opt : ℝ}
    (hL : ∀ SL : Schedule ιL,
      IsValidSchedule (fun l ↦ (lin l).release) (fun l ↦ (lin l).procTime) SL →
      L_opt ≤ linTotalCost lin SL)
    (hE : ∀ SE : Schedule ιE,
      IsValidSchedule (fun e ↦ (exp e).release) (fun e ↦ (exp e).procTime) SE →
      E_opt ≤ expTotalCost x exp SE)
    {S : Schedule (ιL ⊕ ιE)}
    (hS : IsValidSchedule (mixedRelease lin exp) (mixedProcTime lin exp) S) :
    L_opt + E_opt ≤ mixedTotalCost x lin exp S := by
  rw [mixedTotalCost_eq]
  exact add_le_add (hL (restrictLin S) (isValidSchedule_restrictLin hS))
    (hE (restrictExp S) (isValidSchedule_restrictExp hS))

end DecompositionBound

end Papers.arxiv_2301_10377
