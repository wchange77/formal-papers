module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anherutowa Calvo, Dante K. Calvo,
   "Chronology as a Consistency Invariant in Composable Information Systems", arXiv:2601.03330,
   https://arxiv.org/abs/2601.03330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2601_03330.Defs

import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.OuterMeasure

/-!
# Sound Theorems for Composable Information Systems (`arXiv:2601.03330`)

This module proves all mathematically valid general theorems from Anherutowa Calvo and
Dante K. Calvo, *"Chronology as a Consistency Invariant in Composable Information Systems"*
(`arXiv:2601.03330`), together with structural properties of influence, cycles, and branch
determinacy:

- Independence precludes weak and strong influence (`strongInfluence_not_independent`,
  `measuredStrongInfluence_not_independent`, `weakInfluence_not_independent`).
- Monotone tightening forces irreflexivity of strong influence (`strongInfluence_irrefl`,
  `measuredStrongInfluence_irrefl`), giving the exact equivalence between strong-influence
  cycles (`k ≥ 2`) and self-loops in `Chronology` (`hasStrongCycle_iff_exists_chronology_self`).
- Branch determinacy analysis: literal trace-equivalence (BD) follows automatically from
  the diamond property (`HasDiamond.hasBranchDeterminacy`), whereas unrestricted (BD) without
  the first-execution guard collapses strong influence to the empty relation
  (`HasUnrestrictedBranchDeterminacy.not_strongInfluence`).
- **Theorem 2 (`thm:trace`, `main.tex:324-333`)**: Trace invariance of record states,
  strong-influence witnesses, occurrence-level strong-influence graphs, and occurrence-level
  chronology (`theorem_trace_invariance`, `theorem_measured_trace_invariance`).
- **Theorem 3 (`thm:unique`, `main.tex:336-344`)**: Unconditional minimality of `Chronology`
  among transitive extensions of strong influence (`chronology_le_of_isTrans`), and exact
  uniqueness/minimality as a strict partial order iff strong influence is acyclic
  (`chronology_isStrictOrder_iff_not_hasStrongCycle`, `chronology_unique_minimal_strictOrder`).
- **Theorem 4 (`thm:clock`, `main.tex:357-368`)**: Monotonicity and strict monotonicity of
  the canonical information clock `I(R) = -log μ(F(R))` (`theorem_information_clock_monotone`).
- **Repaired Lemma 1 (`lem:binaryweak`, `main.tex:251-263`)**: Sharp binary witness lemma
  when the write-effect symmetric difference has positive measure inside `(U_e(R))_i`
  (`binary_witness_weakInfluence_repaired`).
-/

public section

namespace Papers.arxiv_2601_03330

open MeasureTheory Set

namespace InformationSystem

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} {E : Type*}

/-! ### Independence, irreflexivity, and cycle characterization -/

section BasicInfluence

variable (sys : InformationSystem Ω ι E)

/-- Independent events cannot weakly influence each other (`main.tex:158`). -/
theorem weakInfluence_not_independent {e f : E} (h : sys.WeakInfluence e f) :
    ¬ sys.Independent e f := by
  rw [weakInfluence_iff] at h
  rcases h with ⟨_, _, i, hie, hif, _⟩
  rw [independent_iff]
  exact fun hind ↦ Set.disjoint_left.mp hind hie hif

/-- Independent events cannot strongly influence each other (`main.tex:180`, `main.tex:330`). -/
theorem strongInfluence_not_independent {e f : E} (h : sys.StrongInfluence e f) :
    ¬ sys.Independent e f := by
  rw [strongInfluence_iff] at h
  rcases h with ⟨R, i, B, hsat⟩
  rw [isStrongInfluenceAt_iff] at hsat
  rcases hsat with ⟨_, hie, hif, _, _⟩
  rw [independent_iff]
  exact fun hind ↦ Set.disjoint_left.mp hind hie hif

/-- Independent events cannot strongly influence each other in the measured setting. -/
theorem measuredStrongInfluence_not_independent {μ : Measure Ω} {e f : E}
    (h : sys.MeasuredStrongInfluence μ e f) : ¬ sys.Independent e f := by
  rw [measuredStrongInfluence_iff] at h
  rcases h with ⟨R, i, B, hsat⟩
  rw [isMeasuredStrongInfluenceAt_iff] at hsat
  rcases hsat with ⟨_, hie, hif, _, _⟩
  rw [independent_iff]
  exact fun hind ↦ Set.disjoint_left.mp hind hie hif

/-- Monotone tightening on reachable states makes set-theoretic strong influence irreflexive. -/
theorem strongInfluence_irrefl (hmono : sys.IsMonotoneTighteningOnReachable) (e : E) :
    ¬ sys.StrongInfluence e e := by
  intro h
  rw [strongInfluence_iff] at h
  rcases h with ⟨R, i, B, hsat⟩
  rw [isStrongInfluenceAt_iff, isExclusiveBranchPair_iff] at hsat
  rcases hsat with ⟨hR, hi, _, _, hdisj, _, hne1⟩
  rcases hne1 with ⟨ω, hω⟩
  have hsub : ((sys.event e).update ((sys.event e).update R)).record i ⊆
      ((sys.event e).update R).record i :=
    hmono.update_record_subset (hR.update e) e i
  have hω0 : ω ∈ sys.branchZero e R i B := by
    rw [mem_branchZero]
    rw [mem_branchOne] at hω
    exact ⟨hsub hω.1, hω.2⟩
  have hmem : ω ∈ sys.branchZero e R i B ∩ sys.branchOne e e R i B := ⟨hω0, hω⟩
  rw [hdisj] at hmem
  exact hmem

/-- Monotone tightening on reachable states makes measured strong influence irreflexive. -/
theorem measuredStrongInfluence_irrefl (hmono : sys.IsMonotoneTighteningOnReachable)
    (μ : Measure Ω) (e : E) : ¬ sys.MeasuredStrongInfluence μ e e := by
  intro h
  rw [measuredStrongInfluence_iff] at h
  rcases h with ⟨R, i, B, hsat⟩
  rw [isMeasuredStrongInfluenceAt_iff, isMeasuredExclusiveBranchPair_iff] at hsat
  rcases hsat with ⟨hR, _, _, _, hzero, _, hpos1⟩
  have hsub : sys.branchOne e e R i B ⊆ sys.branchZero e R i B := by
    intro ω hω
    rw [mem_branchZero]
    rw [mem_branchOne] at hω
    exact ⟨hmono.update_record_subset (hR.update e) e i hω.1, hω.2⟩
  have hinter : sys.branchZero e R i B ∩ sys.branchOne e e R i B = sys.branchOne e e R i B :=
    Set.inter_eq_right.mpr hsub
  rw [hinter] at hzero
  rw [hzero] at hpos1
  exact lt_irrefl 0 hpos1

private theorem transGen_to_chain {r : E → E → Prop} {a b : E}
    (h : Relation.TransGen r a b) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (f : Fin (k + 1) → E),
      f ⟨0, by omega⟩ = a ∧ f ⟨k, by omega⟩ = b ∧
      ∀ j : Fin k, r (f ⟨j.1, by omega⟩) (f ⟨j.1 + 1, by omega⟩) := by
  induction h with
  | @single b' hab =>
    refine ⟨1, le_rfl, fun j ↦ if j.1 = 0 then a else b', rfl, rfl, ?_⟩
    intro j
    simp [hab]
  | @tail b' c' _ hbc ih =>
    rcases ih with ⟨k, hk, f, hf0, hfk, hedge⟩
    refine ⟨k + 1, by omega, fun j ↦ if hj : j.1 < k + 1 then f ⟨j.1, hj⟩ else c', ?_, ?_, ?_⟩
    · simpa using hf0
    · simp
    · intro j
      by_cases hjk : j.1 < k
      · have h1 : j.1 < k + 1 := by omega
        have h2 : j.1 + 1 < k + 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact hedge ⟨j.1, hjk⟩
      · have hjeq : j.1 = k := by omega
        have h1 : j.1 < k + 1 := by omega
        have h2 : ¬ j.1 + 1 < k + 1 := by omega
        simp only [h1, h2, ↓reduceDIte]
        have hfeq : f ⟨j.1, h1⟩ = f ⟨k, by omega⟩ := by
          congr 1
          exact Fin.ext hjeq
        rw [hfeq, hfk]
        exact hbc

private theorem exists_cycle_of_transGen_self {r : E → E → Prop} (hirr : ∀ e, ¬ r e e)
    {e : E} (h : Relation.TransGen r e e) :
    ∃ (k : ℕ) (_ : 2 ≤ k) (c : Fin k → E),
      ∀ j : Fin k, r (c j) (c ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
  rcases transGen_to_chain h with ⟨k, hk, f, hf0, hfk, hedge⟩
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    have h0 : r (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := hedge ⟨0, by omega⟩
    rw [hf0, hfk] at h0
    exact hirr e h0
  refine ⟨k, hk2, fun j ↦ f ⟨j.1, by omega⟩, ?_⟩
  intro j
  by_cases hlast : j.1 + 1 < k
  · have hmod : (j.1 + 1) % k = j.1 + 1 := Nat.mod_eq_of_lt hlast
    have heq : (⟨(j.1 + 1) % k, by omega⟩ : Fin (k + 1)) = ⟨j.1 + 1, by omega⟩ :=
      Fin.ext hmod
    dsimp only
    rw [heq]
    exact hedge j
  · have hjeq : j.1 + 1 = k := by omega
    have hmod : (j.1 + 1) % k = 0 := by rw [hjeq, Nat.mod_self]
    have h0 : f ⟨(j.1 + 1) % k, by omega⟩ = f ⟨0, by omega⟩ := by
      congr 1
      exact Fin.ext hmod
    have h1 : f ⟨j.1 + 1, by omega⟩ = f ⟨k, by omega⟩ := by
      congr 1
      exact Fin.ext hjeq
    dsimp only
    rw [h0, hf0, ← hfk, ← h1]
    exact hedge j

private theorem transGen_self_of_cycle {r : E → E → Prop} {k : ℕ} (hk : 2 ≤ k)
    (c : Fin k → E)
    (hc : ∀ j : Fin k, r (c j) (c ⟨(j.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) :
    Relation.TransGen r (c ⟨0, by omega⟩) (c ⟨0, by omega⟩) := by
  have hwalk : ∀ m : ℕ, 1 ≤ m → m ≤ k →
      Relation.TransGen r (c ⟨0, by omega⟩) (c ⟨m % k, Nat.mod_lt _ (by omega)⟩) := by
    intro m hm hmk
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        exact Relation.TransGen.single (hc ⟨0, by omega⟩)
      · have hprev := ih (by omega) (by omega)
        have hmlt : m < k := by omega
        have hstep := hc ⟨m, hmlt⟩
        have hmod : (⟨m % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨m, hmlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hmlt)
        rw [hmod] at hprev
        exact Relation.TransGen.tail hprev hstep
  have hfinal := hwalk k (by omega) le_rfl
  have hmod0 : (⟨k % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
    Fin.ext (Nat.mod_self k)
  rw [hmod0] at hfinal
  exact hfinal

/-- Under monotone tightening, existence of a strong-influence cycle (`k ≥ 2`) is equivalent to
existence of a self-loop in `Chronology`. -/
theorem hasStrongCycle_iff_exists_chronology_self
    (hmono : sys.IsMonotoneTighteningOnReachable) :
    sys.HasStrongCycle ↔ ∃ e, sys.Chronology e e := by
  rw [hasStrongCycle_iff]
  constructor
  · rintro ⟨k, hk, c, hc⟩
    exact ⟨c ⟨0, by omega⟩, (chronology_iff_transGen sys).mpr (transGen_self_of_cycle hk c hc)⟩
  · rintro ⟨e, he⟩
    rw [chronology_iff_transGen] at he
    exact exists_cycle_of_transGen_self (sys.strongInfluence_irrefl hmono) he

/-- Under monotone tightening, existence of a measured strong-influence cycle (`k ≥ 2`) is
equivalent to existence of a self-loop in `MeasuredChronology`. -/
theorem hasMeasuredStrongCycle_iff_exists_measuredChronology_self
    (hmono : sys.IsMonotoneTighteningOnReachable) (μ : Measure Ω) :
    sys.HasMeasuredStrongCycle μ ↔ ∃ e, sys.MeasuredChronology μ e e := by
  rw [hasMeasuredStrongCycle_iff]
  constructor
  · rintro ⟨k, hk, c, hc⟩
    exact ⟨c ⟨0, by omega⟩,
      (measuredChronology_iff_transGen sys).mpr (transGen_self_of_cycle hk c hc)⟩
  · rintro ⟨e, he⟩
    rw [measuredChronology_iff_transGen] at he
    exact exists_cycle_of_transGen_self (sys.measuredStrongInfluence_irrefl hmono μ) he

end BasicInfluence

/-! ### Diamond, trace invariance (Theorem 2), and branch determinacy -/

section TraceAndBD

variable {sys : InformationSystem Ω ι E}

/-- Under the diamond property, swapping two adjacent independent events leaves the resulting
record state unchanged from any reachable starting state (`main.tex:139-141`, `main.tex:330`). -/
theorem HasDiamond.execSeq_eq_of_adjIndepSwap (hdiam : sys.HasDiamond)
    {w₁ w₂ : List E} (hswap : sys.AdjIndepSwap w₁ w₂) {R : RecordState Ω ι}
    (hR : sys.IsReachable R) : sys.execSeq w₁ R = sys.execSeq w₂ R := by
  cases hswap with
  | swap u v hind =>
    rw [execSeq_append, execSeq_append, execSeq_append, execSeq_append]
    simp only [execSeq_cons, execSeq_nil]
    rw [hasDiamond_iff] at hdiam
    rw [hdiam (sys.execSeq u R) (hR.execSeq u) _ _ hind.symm]

/-- Under the diamond property, trace-equivalent schedules reach the exact same record state
(`main.tex:139-141`, `main.tex:330`). -/
theorem HasDiamond.execSeq_eq_of_traceEquiv (hdiam : sys.HasDiamond)
    {w₁ w₂ : List E} (htr : sys.TraceEquiv w₁ w₂) {R : RecordState Ω ι}
    (hR : sys.IsReachable R) : sys.execSeq w₁ R = sys.execSeq w₂ R := by
  rw [traceEquiv_iff] at htr
  induction htr with
  | refl => rfl
  | tail _ hstep ih =>
    rw [ih, hdiam.execSeq_eq_of_adjIndepSwap hstep hR]

/-- Literal trace-equivalence branch determinacy (BD) holds automatically for every system
satisfying the diamond property. -/
theorem HasDiamond.hasBranchDeterminacy (hdiam : sys.HasDiamond) :
    sys.HasBranchDeterminacy := by
  rw [hasBranchDeterminacy_iff]
  intro e f R i B _
  rw [isBranchDeterminateAt_iff]
  intro w hw
  constructor
  · intro h htr
    rw [hdiam.execSeq_eq_of_traceEquiv htr sys.isReachable_initial, hw]
  · intro h htr
    rw [hdiam.execSeq_eq_of_traceEquiv htr sys.isReachable_initial, execSeq_append, hw,
      execSeq_cons, execSeq_nil, branchOne_eq_branchZero_update]

/-- Literal measured trace-equivalence branch determinacy holds automatically under diamond. -/
theorem HasDiamond.hasMeasuredBranchDeterminacy (hdiam : sys.HasDiamond) (μ : Measure Ω) :
    sys.HasMeasuredBranchDeterminacy μ := by
  rw [hasMeasuredBranchDeterminacy_iff]
  intro e f R i B _
  rw [isMeasuredBranchDeterminateAt_iff]
  intro w hw
  constructor
  · intro h htr
    rw [hdiam.execSeq_eq_of_traceEquiv htr sys.isReachable_initial, hw]
    exact NullEquiv.refl μ _
  · intro h htr
    rw [hdiam.execSeq_eq_of_traceEquiv htr sys.isReachable_initial, execSeq_append, hw,
      execSeq_cons, execSeq_nil, branchOne_eq_branchZero_update]
    exact NullEquiv.refl μ _

/-- Unrestricted branch determinacy (omitting the first-execution condition `f ∉ h`) is
incompatible with monotone tightening whenever any strong-influence edge exists: it forces
`StrongInfluence` to be identically empty. -/
theorem HasUnrestrictedBranchDeterminacy.not_strongInfluence
    (hmono : sys.IsMonotoneTightening) (hubd : sys.HasUnrestrictedBranchDeterminacy)
    (e f : E) : ¬ sys.StrongInfluence e f := by
  intro hsf
  rw [strongInfluence_iff] at hsf
  rcases hsf with ⟨R, i, B, hsat⟩
  have hsat' := hsat
  rw [isStrongInfluenceAt_iff, isExclusiveBranchPair_iff] at hsat'
  rcases hsat' with ⟨hR, _, _, _, hdisj, _, hne1⟩
  rw [isReachable_iff] at hR
  rcases hR with ⟨w, hw⟩
  rw [hasUnrestrictedBranchDeterminacy_iff] at hubd
  have hmem : e ∈ w ++ [f, e] := by simp
  have hEq : sys.branchZero f (sys.execSeq (w ++ [f, e]) sys.initial) i B =
      sys.branchOne e f R i B :=
    hubd e f R i B hsat (w ++ [f, e]) hmem
  rw [isMonotoneTightening_iff] at hmono
  have hsub : sys.branchZero f (sys.execSeq (w ++ [f, e]) sys.initial) i B ⊆
      sys.branchZero f R i B := by
    intro ω hω
    rw [mem_branchZero] at hω ⊢
    rw [execSeq_append, hw, execSeq_cons, execSeq_cons, execSeq_nil] at hω
    have h1 := (sys.event f).update_record_subset (hmono f)
      ((sys.event e).update ((sys.event f).update R)) i hω.1
    have h2 := (sys.event e).update_record_subset (hmono e) ((sys.event f).update R) i h1
    exact ⟨h2, hω.2⟩
  rcases hne1 with ⟨ω, hω⟩
  have hω0 : ω ∈ sys.branchZero f R i B := hsub (hEq.symm ▸ hω)
  have hcontra : ω ∈ sys.branchZero f R i B ∩ sys.branchOne e f R i B := ⟨hω0, hω⟩
  rw [hdisj] at hcontra
  exact hcontra

/-- Measured counterpart: unrestricted measured branch determinacy collapses measured strong
influence to the empty relation under monotone tightening. -/
theorem HasMeasuredUnrestrictedBranchDeterminacy.not_measuredStrongInfluence
    {μ : Measure Ω} (hmono : sys.IsMonotoneTightening)
    (hubd : sys.HasMeasuredUnrestrictedBranchDeterminacy μ)
    (e f : E) : ¬ sys.MeasuredStrongInfluence μ e f := by
  intro hsf
  rw [measuredStrongInfluence_iff] at hsf
  rcases hsf with ⟨R, i, B, hsat⟩
  have hsat' := hsat
  rw [isMeasuredStrongInfluenceAt_iff, isMeasuredExclusiveBranchPair_iff] at hsat'
  rcases hsat' with ⟨hR, _, _, _, hzero, _, hpos1⟩
  rw [isReachable_iff] at hR
  rcases hR with ⟨w, hw⟩
  rw [hasMeasuredUnrestrictedBranchDeterminacy_iff] at hubd
  have hmem : e ∈ w ++ [f, e] := by simp
  have hnull : NullEquiv μ (sys.branchZero f (sys.execSeq (w ++ [f, e]) sys.initial) i B)
      (sys.branchOne e f R i B) :=
    hubd e f R i B hsat (w ++ [f, e]) hmem
  rw [isMonotoneTightening_iff] at hmono
  have hsub : sys.branchZero f (sys.execSeq (w ++ [f, e]) sys.initial) i B ⊆
      sys.branchZero f R i B := by
    intro ω hω
    rw [mem_branchZero] at hω ⊢
    rw [execSeq_append, hw, execSeq_cons, execSeq_cons, execSeq_nil] at hω
    have h1 := (sys.event f).update_record_subset (hmono f)
      ((sys.event e).update ((sys.event f).update R)) i hω.1
    have h2 := (sys.event e).update_record_subset (hmono e) ((sys.event f).update R) i h1
    exact ⟨h2, hω.2⟩
  have hdiff_sub : sys.branchOne e f R i B \ sys.branchZero f R i B ⊆
      symmDiff (sys.branchZero f (sys.execSeq (w ++ [f, e]) sys.initial) i B)
        (sys.branchOne e f R i B) := by
    intro ω hω
    exact Or.inr ⟨hω.1, fun h ↦ hω.2 (hsub h)⟩
  rw [nullEquiv_iff] at hnull
  have hdiff_zero : μ (sys.branchOne e f R i B \ sys.branchZero f R i B) = 0 :=
    measure_mono_null hdiff_sub hnull
  have hcov : sys.branchOne e f R i B ⊆
      (sys.branchZero f R i B ∩ sys.branchOne e f R i B) ∪
      (sys.branchOne e f R i B \ sys.branchZero f R i B) := by
    intro ω hω
    by_cases h0 : ω ∈ sys.branchZero f R i B
    · exact Or.inl ⟨h0, hω⟩
    · exact Or.inr ⟨hω, h0⟩
  have hle : μ (sys.branchOne e f R i B) ≤ 0 := by
    calc
      μ (sys.branchOne e f R i B)
          ≤ μ ((sys.branchZero f R i B ∩ sys.branchOne e f R i B) ∪
              (sys.branchOne e f R i B \ sys.branchZero f R i B)) := measure_mono hcov
      _ ≤ μ (sys.branchZero f R i B ∩ sys.branchOne e f R i B) +
            μ (sys.branchOne e f R i B \ sys.branchZero f R i B) := measure_union_le _ _
      _ = 0 := by rw [hzero, hdiff_zero, add_zero]
  exact not_lt_of_ge hle hpos1

/-- Occurrence-level strong influence along a schedule `w`: occurrence `p` precedes `q` and
`w[p] ⇒ w[q]` (`main.tex:324-327`, Theorem 2). -/
def OccurrenceStrongInfluence (sys : InformationSystem Ω ι E) (w : List E)
    (p q : Fin w.length) : Prop :=
  p < q ∧ sys.StrongInfluence w[p] w[q]

/-- Occurrence-level measured strong influence along a schedule `w`. -/
def OccurrenceMeasuredStrongInfluence (sys : InformationSystem Ω ι E) (μ : Measure Ω)
    (w : List E) (p q : Fin w.length) : Prop :=
  p < q ∧ sys.MeasuredStrongInfluence μ w[p] w[q]

/-- Occurrence-level chronology (transitive closure of occurrence-level strong influence) along
a schedule `w` (`main.tex:326`, Theorem 2). -/
def OccurrenceChronology (sys : InformationSystem Ω ι E) (w : List E) :
    Fin w.length → Fin w.length → Prop :=
  Relation.TransGen (sys.OccurrenceStrongInfluence w)

/-- Occurrence-level measured chronology along a schedule `w`. -/
def OccurrenceMeasuredChronology (sys : InformationSystem Ω ι E) (μ : Measure Ω) (w : List E) :
    Fin w.length → Fin w.length → Prop :=
  Relation.TransGen (sys.OccurrenceMeasuredStrongInfluence μ w)

private theorem transGen_iff_of_equiv {α β : Type*} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (σ : α ≃ β) (hσ : ∀ x y, r₁ x y ↔ r₂ (σ x) (σ y)) (x y : α) :
    Relation.TransGen r₁ x y ↔ Relation.TransGen r₂ (σ x) (σ y) := by
  constructor
  · intro h
    induction h with
    | single hxy => exact Relation.TransGen.single ((hσ _ _).mp hxy)
    | tail _ hbc ih => exact Relation.TransGen.tail ih ((hσ _ _).mp hbc)
  · intro h
    have hback : ∀ u v : β, Relation.TransGen r₂ u v →
        Relation.TransGen r₁ (σ.symm u) (σ.symm v) := by
      intro u v huv
      induction huv with
      | single hst =>
        refine Relation.TransGen.single ((hσ _ _).mpr ?_)
        simpa using hst
      | tail _ hst ih =>
        refine Relation.TransGen.tail ih ((hσ _ _).mpr ?_)
        simpa using hst
    simpa using hback (σ x) (σ y) h

private theorem getElem_append_pair {α : Type*} (u v : List α) (x y : α)
    (i : ℕ) (hi : i < (u ++ [x, y] ++ v).length) :
    (u ++ [x, y] ++ v)[i] =
      if hlt : i < u.length then u[i]
      else if heq0 : i = u.length then x
      else if heq1 : i = u.length + 1 then y
      else v[i - (u.length + 2)]'(by simp at hi; omega) := by
  by_cases hlt : i < u.length
  · simp only [hlt, ↓reduceDIte]
    have h1 : i < (u ++ [x, y]).length := by simp; omega
    rw [List.getElem_append_left h1, List.getElem_append_left hlt]
  · by_cases heq0 : i = u.length
    · subst heq0
      simp only [lt_irrefl, ↓reduceDIte]
      have h1 : u.length < (u ++ [x, y]).length := by simp
      rw [List.getElem_append_left h1, List.getElem_append_right le_rfl]
      simp
    · by_cases heq1 : i = u.length + 1
      · subst heq1
        simp only [show ¬ u.length + 1 < u.length by omega, ↓reduceDIte,
          show u.length + 1 ≠ u.length by omega]
        have h1 : u.length + 1 < (u ++ [x, y]).length := by simp
        rw [List.getElem_append_left h1, List.getElem_append_right (by omega)]
        have hsub : u.length + 1 - u.length = 1 := by omega
        simp [hsub]
      · simp only [hlt, ↓reduceDIte, heq0, heq1]
        have h1 : (u ++ [x, y]).length ≤ i := by simp; omega
        rw [List.getElem_append_right h1]
        congr 1
        simp [List.length_append]

private theorem getElem_append_pair_first {α : Type*} (u v : List α) (x y : α)
    {i : ℕ} (hi : i < (u ++ [x, y] ++ v).length) (heq : i = u.length) :
    (u ++ [x, y] ++ v)[i] = x := by
  rw [getElem_append_pair, dite_eq_right (by omega), dite_eq_left heq]

private theorem getElem_append_pair_second {α : Type*} (u v : List α) (x y : α)
    {i : ℕ} (hi : i < (u ++ [x, y] ++ v).length) (heq : i = u.length + 1) :
    (u ++ [x, y] ++ v)[i] = y := by
  rw [getElem_append_pair, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left heq]

private theorem getElem_append_pair_other {α : Type*} (u v : List α) (x y : α)
    {i : ℕ} (hi : i < (u ++ [x, y] ++ v).length) (h1 : i ≠ u.length) (h2 : i ≠ u.length + 1) :
    (u ++ [x, y] ++ v)[i] =
      if hlt : i < u.length then u[i]
      else v[i - (u.length + 2)]'(by simp at hi; omega) := by
  rw [getElem_append_pair]
  by_cases hlt : i < u.length
  · rw [dite_eq_left hlt, dite_eq_left hlt]
  · rw [dite_eq_right hlt, dite_eq_right hlt, dite_eq_right h1, dite_eq_right h2]

private def swapIdx {n m : ℕ} (k : ℕ) (hk : k + 1 < m) (hnm : n = m) (p : Fin n) : Fin m :=
  if p.1 = k then ⟨k + 1, hk⟩
  else if p.1 = k + 1 then ⟨k, by omega⟩
  else ⟨p.1, by omega⟩

private theorem swapIdx_val {n m : ℕ} (k : ℕ) (hk : k + 1 < m) (hnm : n = m) (p : Fin n) :
    (swapIdx k hk hnm p).1 = if p.1 = k then k + 1 else if p.1 = k + 1 then k else p.1 := by
  unfold swapIdx
  split_ifs <;> rfl

private theorem adjIndepSwap_occurrenceRel_iso (rel : E → E → Prop)
    (hdisj : ∀ a b, sys.Independent a b → ¬ rel a b)
    {w₁ w₂ : List E} (hswap : sys.AdjIndepSwap w₁ w₂) :
    ∃ σ : Fin w₁.length ≃ Fin w₂.length,
      (∀ p, w₂[σ p] = w₁[p]) ∧
      (∀ p q, (p < q ∧ rel w₁[p] w₁[q]) ↔ (σ p < σ q ∧ rel w₂[σ p] w₂[σ q])) := by
  cases hswap with
  | swap u v hind =>
    rename_i e f
    have hlen : (u ++ [e, f] ++ v).length = (u ++ [f, e] ++ v).length := by
      simp [List.length_append]
    have hk₁ : u.length + 1 < (u ++ [e, f] ++ v).length := by simp
    have hk₂ : u.length + 1 < (u ++ [f, e] ++ v).length := by simp
    let σ : Fin (u ++ [e, f] ++ v).length ≃ Fin (u ++ [f, e] ++ v).length :=
      { toFun := swapIdx u.length hk₂ hlen
        invFun := swapIdx u.length hk₁ hlen.symm
        left_inv := fun p ↦ by
          apply Fin.ext
          rw [swapIdx_val, swapIdx_val]
          split_ifs <;> omega
        right_inv := fun p ↦ by
          apply Fin.ext
          rw [swapIdx_val, swapIdx_val]
          split_ifs <;> omega }
    have hσ_val : ∀ p : Fin (u ++ [e, f] ++ v).length,
        (σ p).1 = if p.1 = u.length then u.length + 1
          else if p.1 = u.length + 1 then u.length else p.1 :=
      fun p ↦ swapIdx_val u.length hk₂ hlen p
    have hget : ∀ p : Fin (u ++ [e, f] ++ v).length,
        (u ++ [f, e] ++ v)[σ p] = (u ++ [e, f] ++ v)[p] := by
      intro p
      change (u ++ [f, e] ++ v)[(σ p).1] = (u ++ [e, f] ++ v)[p.1]
      have hsp := hσ_val p
      by_cases h1 : p.1 = u.length
      · have hs : (σ p).1 = u.length + 1 := by rw [hsp, ite_eq_left h1]
        rw [getElem_append_pair_second u v f e _ hs, getElem_append_pair_first u v e f _ h1]
      · by_cases h2 : p.1 = u.length + 1
        · have hs : (σ p).1 = u.length := by rw [hsp, ite_eq_right h1, ite_eq_left h2]
          rw [getElem_append_pair_first u v f e _ hs, getElem_append_pair_second u v e f _ h2]
        · have hs : (σ p).1 = p.1 := by rw [hsp, ite_eq_right h1, ite_eq_right h2]
          rw [getElem_append_pair_other u v f e _ (hs ▸ h1) (hs ▸ h2),
            getElem_append_pair_other u v e f _ h1 h2]
          simp only [hs]
    refine ⟨σ, hget, ?_⟩
    intro p q
    rw [hget p, hget q]
    by_cases hpq : p.1 = u.length ∧ q.1 = u.length + 1
    · have hnr : ¬ rel (u ++ [e, f] ++ v)[p] (u ++ [e, f] ++ v)[q] := by
        change ¬ rel (u ++ [e, f] ++ v)[p.1] (u ++ [e, f] ++ v)[q.1]
        rw [getElem_append_pair_first u v e f _ hpq.1,
          getElem_append_pair_second u v e f _ hpq.2]
        exact hdisj e f hind
      exact ⟨fun h ↦ False.elim (hnr h.2), fun h ↦ False.elim (hnr h.2)⟩
    · by_cases hqp : p.1 = u.length + 1 ∧ q.1 = u.length
      · have hnr : ¬ rel (u ++ [e, f] ++ v)[p] (u ++ [e, f] ++ v)[q] := by
          change ¬ rel (u ++ [e, f] ++ v)[p.1] (u ++ [e, f] ++ v)[q.1]
          rw [getElem_append_pair_second u v e f _ hqp.1,
            getElem_append_pair_first u v e f _ hqp.2]
          exact hdisj f e hind.symm
        exact ⟨fun h ↦ False.elim (hnr h.2), fun h ↦ False.elim (hnr h.2)⟩
      · have hord : p < q ↔ σ p < σ q := by
          change p.1 < q.1 ↔ (σ p).1 < (σ q).1
          rw [hσ_val p, hσ_val q]
          split_ifs <;> omega
        rw [hord]

private theorem traceEquiv_occurrenceRel_iso (rel : E → E → Prop)
    (hdisj : ∀ a b, sys.Independent a b → ¬ rel a b)
    {w₁ w₂ : List E} (htr : sys.TraceEquiv w₁ w₂) :
    ∃ σ : Fin w₁.length ≃ Fin w₂.length,
      (∀ p, w₂[σ p] = w₁[p]) ∧
      (∀ p q, (p < q ∧ rel w₁[p] w₁[q]) ↔ (σ p < σ q ∧ rel w₂[σ p] w₂[σ q])) ∧
      (∀ p q, Relation.TransGen (fun a b : Fin w₁.length ↦ a < b ∧ rel w₁[a] w₁[b]) p q ↔
        Relation.TransGen (fun a b : Fin w₂.length ↦ a < b ∧ rel w₂[a] w₂[b]) (σ p) (σ q)) := by
  rw [traceEquiv_iff] at htr
  induction htr with
  | refl =>
    exact ⟨Equiv.refl _, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  | @tail wb wc _ hstep ih =>
    rcases ih with ⟨σ₁, hget₁, hrel₁, _⟩
    rcases adjIndepSwap_occurrenceRel_iso rel hdisj hstep with ⟨σ₂, hget₂, hrel₂⟩
    let σ := σ₁.trans σ₂
    have hget : ∀ p, wc[σ p] = w₁[p] := fun p ↦ (hget₂ (σ₁ p)).trans (hget₁ p)
    have hrel : ∀ p q, (p < q ∧ rel w₁[p] w₁[q]) ↔
        (σ p < σ q ∧ rel wc[σ p] wc[σ q]) := fun p q ↦ (hrel₁ p q).trans (hrel₂ (σ₁ p) (σ₁ q))
    exact ⟨σ, hget, hrel, transGen_iff_of_equiv σ hrel⟩

/-- **Theorem 2 (`thm:trace`, `main.tex:324-333`, set-theoretic)**: Assume diamond. If two
schedules `w₁, w₂` are trace-equivalent (differ only by swaps of adjacent independent events),
then:
1. they produce the exact same resulting record state from `sys.initial`, preserving all
   witnessed strong-influence edges at the resulting state; and
2. there is a label-preserving bijection between their event occurrences that is an isomorphism
   of both the occurrence-level strong-influence graph and its transitive closure (chronology). -/
theorem theorem_trace_invariance (hdiam : sys.HasDiamond)
    {w₁ w₂ : List E} (htr : sys.TraceEquiv w₁ w₂) :
    sys.execSeq w₁ sys.initial = sys.execSeq w₂ sys.initial ∧
    (∀ e f i B,
      sys.IsStrongInfluenceAt e f (sys.execSeq w₁ sys.initial) i B ↔
      sys.IsStrongInfluenceAt e f (sys.execSeq w₂ sys.initial) i B) ∧
    ∃ σ : Fin w₁.length ≃ Fin w₂.length,
      (∀ p, w₂[σ p] = w₁[p]) ∧
      (∀ p q, sys.OccurrenceStrongInfluence w₁ p q ↔
        sys.OccurrenceStrongInfluence w₂ (σ p) (σ q)) ∧
      (∀ p q, sys.OccurrenceChronology w₁ p q ↔
        sys.OccurrenceChronology w₂ (σ p) (σ q)) := by
  have hst := hdiam.execSeq_eq_of_traceEquiv htr sys.isReachable_initial
  refine ⟨hst, fun e f i B ↦ by rw [hst], ?_⟩
  exact traceEquiv_occurrenceRel_iso sys.StrongInfluence
    (fun a b hind hsf ↦ sys.strongInfluence_not_independent hsf hind) htr

/-- **Theorem 2 (`thm:trace`, `main.tex:324-333`, measured setting)**: Measured counterpart of
trace invariance of resulting record states, strong-influence witnesses, occurrence-level
strong-influence edges, and occurrence-level chronology. -/
theorem theorem_measured_trace_invariance (hdiam : sys.HasDiamond) (μ : Measure Ω)
    {w₁ w₂ : List E} (htr : sys.TraceEquiv w₁ w₂) :
    sys.execSeq w₁ sys.initial = sys.execSeq w₂ sys.initial ∧
    (∀ e f i B,
      sys.IsMeasuredStrongInfluenceAt μ e f (sys.execSeq w₁ sys.initial) i B ↔
      sys.IsMeasuredStrongInfluenceAt μ e f (sys.execSeq w₂ sys.initial) i B) ∧
    ∃ σ : Fin w₁.length ≃ Fin w₂.length,
      (∀ p, w₂[σ p] = w₁[p]) ∧
      (∀ p q, sys.OccurrenceMeasuredStrongInfluence μ w₁ p q ↔
        sys.OccurrenceMeasuredStrongInfluence μ w₂ (σ p) (σ q)) ∧
      (∀ p q, sys.OccurrenceMeasuredChronology μ w₁ p q ↔
        sys.OccurrenceMeasuredChronology μ w₂ (σ p) (σ q)) := by
  have hst := hdiam.execSeq_eq_of_traceEquiv htr sys.isReachable_initial
  refine ⟨hst, fun e f i B ↦ by rw [hst], ?_⟩
  exact traceEquiv_occurrenceRel_iso (sys.MeasuredStrongInfluence μ)
    (fun a b hind hsf ↦ sys.measuredStrongInfluence_not_independent hsf hind) htr

end TraceAndBD

/-! ### Minimality and uniqueness of chronology (Theorem 3) -/

section Minimality

variable (sys : InformationSystem Ω ι E)

/-- **Theorem 3 (`thm:unique`, `main.tex:336-344`, unconditional minimality)**: Any transitive
relation containing `StrongInfluence` contains `Chronology`. -/
theorem chronology_le_of_isTrans {r : E → E → Prop} [IsTrans E r]
    (h : ∀ e f, sys.StrongInfluence e f → r e f) {e f : E} (hcf : sys.Chronology e f) :
    r e f := by
  rw [chronology_iff_transGen] at hcf
  induction hcf with
  | single hxy => exact h _ _ hxy
  | tail _ hbc ih => exact _root_.trans ih (h _ _ hbc)

/-- Measured counterpart of unconditional minimality of `MeasuredChronology`. -/
theorem measuredChronology_le_of_isTrans {μ : Measure Ω} {r : E → E → Prop} [IsTrans E r]
    (h : ∀ e f, sys.MeasuredStrongInfluence μ e f → r e f) {e f : E}
    (hcf : sys.MeasuredChronology μ e f) : r e f := by
  rw [measuredChronology_iff_transGen] at hcf
  induction hcf with
  | single hxy => exact h _ _ hxy
  | tail _ hbc ih => exact _root_.trans ih (h _ _ hbc)

/-- Under monotone tightening, `Chronology` is a strict partial order iff there is no
strong-influence cycle (`main.tex:343`). -/
theorem chronology_isStrictOrder_iff_not_hasStrongCycle
    (hmono : sys.IsMonotoneTighteningOnReachable) :
    IsStrictOrder E sys.Chronology ↔ ¬ sys.HasStrongCycle := by
  rw [sys.hasStrongCycle_iff_exists_chronology_self hmono]
  constructor
  · intro hst ⟨e, he⟩
    exact hst.irrefl e he
  · intro hno
    exact
      { irrefl := fun e he ↦ hno ⟨e, he⟩
        trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂ }

/-- Measured counterpart: under monotone tightening, `MeasuredChronology` is a strict partial
order iff there is no measured strong-influence cycle. -/
theorem measuredChronology_isStrictOrder_iff_not_hasMeasuredStrongCycle
    (hmono : sys.IsMonotoneTighteningOnReachable) (μ : Measure Ω) :
    IsStrictOrder E (sys.MeasuredChronology μ) ↔ ¬ sys.HasMeasuredStrongCycle μ := by
  rw [sys.hasMeasuredStrongCycle_iff_exists_measuredChronology_self hmono μ]
  constructor
  · intro hst ⟨e, he⟩
    exact hst.irrefl e he
  · intro hno
    exact
      { irrefl := fun e he ↦ hno ⟨e, he⟩
        trans := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂ }

/-- **Theorem 3 (`thm:unique`, `main.tex:336-344`, acyclic case)**: Whenever strong influence is
acyclic under monotone tightening, `Chronology` is the unique minimal strict partial order
extending `StrongInfluence`. (As shown in `Refutations.lean`, acyclicity does *not*
follow from the premises of Theorem 1.) -/
theorem chronology_unique_minimal_strictOrder
    (hmono : sys.IsMonotoneTighteningOnReachable) (hacyc : ¬ sys.HasStrongCycle) :
    IsStrictOrder E sys.Chronology ∧
    (∀ e f, sys.StrongInfluence e f → sys.Chronology e f) ∧
    (∀ r : E → E → Prop, IsStrictOrder E r →
      (∀ e f, sys.StrongInfluence e f → r e f) → ∀ e f, sys.Chronology e f → r e f) ∧
    (∀ r : E → E → Prop, IsStrictOrder E r →
      (∀ e f, sys.StrongInfluence e f → r e f) →
      (∀ s : E → E → Prop, IsStrictOrder E s →
        (∀ e f, sys.StrongInfluence e f → s e f) → ∀ e f, r e f → s e f) →
      r = sys.Chronology) := by
  have hst : IsStrictOrder E sys.Chronology :=
    (sys.chronology_isStrictOrder_iff_not_hasStrongCycle hmono).mpr hacyc
  refine ⟨hst, fun _ _ h ↦ Chronology.single h, ?_, ?_⟩
  · intro r hr hsub e f hcf
    let _ : IsTrans E r := hr.toIsTrans
    exact sys.chronology_le_of_isTrans hsub hcf
  · intro r hr hsub hmin
    funext e f
    apply propext
    constructor
    · exact hmin sys.Chronology hst (fun _ _ h ↦ Chronology.single h) e f
    · let _ : IsTrans E r := hr.toIsTrans
      exact sys.chronology_le_of_isTrans hsub

/-- Measured counterpart of Theorem 3 (`thm:unique`) in the acyclic case. -/
theorem measuredChronology_unique_minimal_strictOrder
    (hmono : sys.IsMonotoneTighteningOnReachable) (μ : Measure Ω)
    (hacyc : ¬ sys.HasMeasuredStrongCycle μ) :
    IsStrictOrder E (sys.MeasuredChronology μ) ∧
    (∀ e f, sys.MeasuredStrongInfluence μ e f → sys.MeasuredChronology μ e f) ∧
    (∀ r : E → E → Prop, IsStrictOrder E r →
      (∀ e f, sys.MeasuredStrongInfluence μ e f → r e f) →
      ∀ e f, sys.MeasuredChronology μ e f → r e f) ∧
    (∀ r : E → E → Prop, IsStrictOrder E r →
      (∀ e f, sys.MeasuredStrongInfluence μ e f → r e f) →
      (∀ s : E → E → Prop, IsStrictOrder E s →
        (∀ e f, sys.MeasuredStrongInfluence μ e f → s e f) → ∀ e f, r e f → s e f) →
      r = sys.MeasuredChronology μ) := by
  have hst : IsStrictOrder E (sys.MeasuredChronology μ) :=
    (sys.measuredChronology_isStrictOrder_iff_not_hasMeasuredStrongCycle hmono μ).mpr hacyc
  refine ⟨hst, fun _ _ h ↦ MeasuredChronology.single h, ?_, ?_⟩
  · intro r hr hsub e f hcf
    let _ : IsTrans E r := hr.toIsTrans
    exact sys.measuredChronology_le_of_isTrans hsub hcf
  · intro r hr hsub hmin
    funext e f
    apply propext
    constructor
    · exact hmin (sys.MeasuredChronology μ) hst (fun _ _ h ↦ MeasuredChronology.single h) e f
    · let _ : IsTrans E r := hr.toIsTrans
      exact sys.measuredChronology_le_of_isTrans hsub

end Minimality

/-! ### Canonical information clock (Theorem 4) -/

section InformationClock

variable (sys : InformationSystem Ω ι E)

/-- **Theorem 4 (`thm:clock`, `main.tex:357-368`)**: For any monotone-tightening event `e` and
record state `R` (in particular any reachable `R`), the information content `I(R) = -log μ(F(R))`
is nondecreasing under `U_e`, and strictly increases whenever `μ(F(U_e(R))) < μ(F(R))`. -/
theorem theorem_information_clock_monotone (μ : Measure Ω) (e : E)
    (hmono : (sys.event e).IsMonotoneTightening) (R : RecordState Ω ι) :
    informationContent μ R ≤ informationContent μ ((sys.event e).update R) ∧
    (μ (feasibleSet ((sys.event e).update R)) < μ (feasibleSet R) →
      informationContent μ R < informationContent μ ((sys.event e).update R)) := by
  constructor
  · rw [informationContent_le_iff]
    exact measure_mono ((sys.event e).feasibleSet_update_subset hmono R)
  · intro hlt
    exact informationContent_lt_iff.mpr hlt

end InformationClock

/-! ### Repaired binary witness lemma (sharp form of Lemma 1) -/

section RepairedBinaryWitness

variable (sys : InformationSystem Ω ι E)

/-- **Repaired Lemma 1 (`lem:binaryweak`, `main.tex:251-263`)**: The literal statement of Lemma 1
is refuted in `Refutations.lean` because worlds already removed by `e` can contribute
to `Δ_i(f; R) ∆ Δ_i(f; U_e(R))` without changing `(U_f(R))_i`. Restricting the positive-measure
symmetric difference of write effects to the post-`e` surviving record `(U_e(R))_i` yields the
exact sharp condition for a measurable binary witness `B`. -/
theorem binary_witness_weakInfluence_repaired (μ : Measure Ω) {e f : E}
    (hmono : (sys.event e).IsMonotoneTightening)
    {R : RecordState Ω ι} (hR : sys.IsReachable R)
    {i : ι} (hie : i ∈ (sys.event e).support) (hif : i ∈ (sys.event f).support)
    (hpos : 0 < μ (symmDiff (sys.writeEffect f ((sys.event e).update R) i)
      (sys.writeEffect f R i) ∩ ((sys.event e).update R).record i)) :
    ∃ (R' : RecordState Ω ι) (i' : ι) (B : Set Ω),
      sys.IsReachable R' ∧ i' ∈ (sys.event e).support ∧ i' ∈ (sys.event f).support ∧
      MeasurableSet B ∧
      0 < μ (symmDiff (sys.branchZero f R' i' B) (sys.branchOne e f R' i' B)) := by
  let B := symmDiff (sys.writeEffect f ((sys.event e).update R) i) (sys.writeEffect f R i) ∩
    ((sys.event e).update R).record i
  have hBmeas : MeasurableSet B :=
    ((sys.measurableSet_writeEffect f ((sys.event e).update R) i).symmDiff
      (sys.measurableSet_writeEffect f R i)).inter (((sys.event e).update R).measurable i)
  have hsub_e : ((sys.event e).update R).record i ⊆ R.record i :=
    (sys.event e).update_record_subset hmono R i
  have heq : symmDiff (sys.branchZero f R i B) (sys.branchOne e f R i B) = B := by
    ext ω
    simp only [Set.mem_symmDiff, mem_branchZero, mem_branchOne]
    constructor
    · rintro (⟨⟨_, hωB⟩, _⟩ | ⟨⟨_, hωB⟩, _⟩) <;> exact hωB
    · intro hωB
      have hω_e : ω ∈ ((sys.event e).update R).record i := hωB.2
      have hω_R : ω ∈ R.record i := hsub_e hω_e
      have hω_sd : ω ∈ symmDiff (sys.writeEffect f ((sys.event e).update R) i)
          (sys.writeEffect f R i) := hωB.1
      rw [Set.mem_symmDiff] at hω_sd
      rcases hω_sd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [mem_writeEffect] at h1 h2
        have hnot1 : ω ∉ ((sys.event f).update ((sys.event e).update R)).record i := h1.2
        have hmem0 : ω ∈ ((sys.event f).update R).record i := by
          by_contra hc
          exact h2 ⟨hω_R, hc⟩
        exact Or.inl ⟨⟨hmem0, hωB⟩, fun hc ↦ hnot1 hc.1⟩
      · rw [mem_writeEffect] at h1 h2
        have hnot0 : ω ∉ ((sys.event f).update R).record i := h1.2
        have hmem1 : ω ∈ ((sys.event f).update ((sys.event e).update R)).record i := by
          by_contra hc
          exact h2 ⟨hω_e, hc⟩
        exact Or.inr ⟨⟨hmem1, hωB⟩, fun hc ↦ hnot0 hc.1⟩
  refine ⟨R, i, B, hR, hie, hif, hBmeas, ?_⟩
  rw [heq]
  exact hpos

end RepairedBinaryWitness

/-! ### Counting-measure equivalence with the non-measured setting -/

section CountingMeasureBridge

/-- Under counting measure, `0 < Measure.count s` iff `s` is nonempty. -/
theorem count_pos_iff_nonempty (s : Set Ω) :
    0 < (Measure.count : Measure Ω) s ↔ s.Nonempty :=
  pos_iff_ne_zero.trans Measure.count_ne_zero_iff

/-- Under counting measure, null-set equivalence coincides with set equality. -/
theorem nullEquiv_count_iff (A B : Set Ω) :
    NullEquiv (Measure.count : Measure Ω) A B ↔ A = B := by
  rw [nullEquiv_iff, Measure.count_eq_zero_iff]
  constructor
  · intro h
    ext ω
    by_contra hne
    have hmem : ω ∈ symmDiff A B := by
      rw [Set.mem_symmDiff]
      tauto
    rw [h] at hmem
    exact hmem
  · rintro rfl
    rw [symmDiff_self, Set.bot_eq_empty]

variable (sys : InformationSystem Ω ι E)

/-- Under counting measure, measured strong-influence witnesses coincide with set-theoretic ones. -/
theorem isMeasuredStrongInfluenceAt_count_iff
    {e f : E} {R : RecordState Ω ι} {i : ι} {B : Set Ω} :
    sys.IsMeasuredStrongInfluenceAt Measure.count e f R i B ↔
      sys.IsStrongInfluenceAt e f R i B := by
  rw [isMeasuredStrongInfluenceAt_iff, isStrongInfluenceAt_iff,
    isMeasuredExclusiveBranchPair_iff, isExclusiveBranchPair_iff,
    Measure.count_eq_zero_iff, count_pos_iff_nonempty, count_pos_iff_nonempty]

/-- Under counting measure, measured strong influence coincides with set-theoretic strong
influence. -/
theorem measuredStrongInfluence_count_iff {e f : E} :
    sys.MeasuredStrongInfluence Measure.count e f ↔ sys.StrongInfluence e f := by
  rw [measuredStrongInfluence_iff, strongInfluence_iff]
  simp only [isMeasuredStrongInfluenceAt_count_iff]

/-- Under counting measure, measured chronology coincides with set-theoretic chronology. -/
theorem measuredChronology_count_iff {e f : E} :
    sys.MeasuredChronology Measure.count e f ↔ sys.Chronology e f := by
  rw [measuredChronology_iff_transGen, chronology_iff_transGen]
  have heq : sys.MeasuredStrongInfluence Measure.count = sys.StrongInfluence := by
    funext a b
    exact propext (sys.measuredStrongInfluence_count_iff)
  rw [heq]

/-- Under counting measure, measured strong-influence cycles coincide with set-theoretic ones. -/
theorem hasMeasuredStrongCycle_count_iff :
    sys.HasMeasuredStrongCycle Measure.count ↔ sys.HasStrongCycle := by
  rw [hasMeasuredStrongCycle_iff, hasStrongCycle_iff]
  simp only [measuredStrongInfluence_count_iff]

/-- Under counting measure, measured global consistency coincides with set-theoretic global
consistency. -/
theorem measuredGlobalConsistency_count_iff :
    sys.MeasuredGlobalConsistency Measure.count ↔ sys.GlobalConsistency := by
  rw [measuredGlobalConsistency_iff, globalConsistency_iff]
  simp only [isMeasuredConsistent_iff, isGloballyConsistent_iff, count_pos_iff_nonempty]

/-- Under counting measure, strengthened measured branch determinacy coincides with strengthened
set-theoretic branch determinacy. -/
theorem hasMeasuredStrongBranchDeterminacy_count_iff :
    sys.HasMeasuredStrongBranchDeterminacy Measure.count ↔ sys.HasStrongBranchDeterminacy := by
  rw [hasMeasuredStrongBranchDeterminacy_iff, hasStrongBranchDeterminacy_iff]
  simp only [isMeasuredStrongInfluenceAt_count_iff, isMeasuredStrongBranchDeterminateAt_iff,
    isStrongBranchDeterminateAt_iff, nullEquiv_count_iff]

end CountingMeasureBridge

end InformationSystem

end Papers.arxiv_2601_03330

end
