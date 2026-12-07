module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyu Pang, Kostas Margellos, "Efficient
   Quantification of Time-Series Prediction Error: Optimal Selection Conformal Prediction",
   arXiv:2511.02103, https://arxiv.org/abs/2511.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02103.Defs

/-!
# Mixed-Integer Linear Programming Formulation for Optimal Step Radii

This module formalizes under standard Lean axioms the mixed-integer linear programming formulation
`(MILP)` for computing minimum-sum trajectory norm-ball radii, its finite subset-envelope
correspondence, the universal conformal quantile lower bound, a deterministic Borel-measurable
global minimizer, and the residual-sum sorting heuristic from Boyu Pang and Kostas Margellos,
*"Efficient Quantification of Time-Series Prediction Error: Optimal Selection Conformal
Prediction"* (`arXiv:2511.02103`).

Given first-stage normed calibration residual series `e : Fin n₁ → Fin T → ℝ` and target coverage
count `p₁`, the `(MILP)` program minimizes `∑ t, r t` (equivalently `averageRadius r` when `T ≥ 1`)
over step radii `r : Fin T → ℝ` and binary selection indicators `b : Fin n₁ → ℝ` subject to
`b i * (e i t - r t) ≤ 0`, `∑ i, b i = p₁`, and `b i ∈ {0, 1}`.

## Main declarations

- `Papers.arxiv_2511_02103.IsBinaryVec`, `Papers.arxiv_2511_02103.IsMilpFeasible`,
  `Papers.arxiv_2511_02103.milpObjective`, `Papers.arxiv_2511_02103.IsMilpOptimal`:
  feasibility, unnormalized radius-sum objective, and global optimality for `(MILP)`.
- `Papers.arxiv_2511_02103.indicatorBinaryVec`, `Papers.arxiv_2511_02103.supportFinset`,
  `Papers.arxiv_2511_02103.subsetEnvelopeRadii`,
  `Papers.arxiv_2511_02103.exists_isMilpFeasible_iff_card_ge`,
  `Papers.arxiv_2511_02103.kthSmallest_le_of_isMilpFeasible`: binary-indicator bijection with
  `p₁`-element subsets, coordinatewise subset-envelope radii, equivalence between feasibility and
  `p₁`-trajectory containment, and universal step-wise order-statistic lower bound.
- `Papers.arxiv_2511_02103.canonicalMilpSubset`,
  `Papers.arxiv_2511_02103.canonicalMilpRadii`,
  `Papers.arxiv_2511_02103.canonicalMilpBinary`,
  `Papers.arxiv_2511_02103.isMilpOptimal_canonicalMilpRadii`,
  `Papers.arxiv_2511_02103.measurable_canonicalMilpRadii`: deterministic, Borel-measurable
  global minimizer of `(MILP)` via finite subset enumeration.
- `Papers.arxiv_2511_02103.totalRes`, `Papers.arxiv_2511_02103.heuristicFeasSubset`,
  `Papers.arxiv_2511_02103.heuristicFeasRadii`,
  `Papers.arxiv_2511_02103.heuristicFeasBinary`,
  `Papers.arxiv_2511_02103.isMilpFeasible_heuristicFeasRadii`,
  `Papers.arxiv_2511_02103.measurable_heuristicFeasRadii`: `TotalRes` / `ResSum` non-decreasing
  sorting heuristic and its feasibility and Borel measurability.

## Source correspondence

- `ArXiv_version.tex` (`arXiv:2511.02103`):
  - Section III-B, program `(MILP)`
    (`\label{opt-formulation:MILP}`, constraints `\label{opt: line: radius constr}`): `IsBinaryVec`,
    `IsMilpFeasible`, `milpObjective`, `IsMilpOptimal`, `exists_isMilpFeasible_iff_card_ge`,
    `canonicalMilpRadii`, `isMilpOptimal_canonicalMilpRadii`.
  - Section III-B (`TotalRes` heuristic) and Appendix C: `totalRes`, `heuristicFeasSubset`,
    `heuristicFeasRadii`, `heuristicFeasBinary`, `isMilpFeasible_heuristicFeasRadii`.
  - Appendix B:
    `kthSmallest_le_of_isMilpFeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02103

open MeasureTheory

/-! ### `(MILP)` Feasibility, Objective, and Global Optimality -/

section MilpFormulation

/-- Predicate stating that `b : Fin n → ℝ` takes binary values in `{0, 1}` at every coordinate. -/
def IsBinaryVec {n : ℕ} (b : Fin n → ℝ) : Prop := ∀ i : Fin n, b i = 0 ∨ b i = 1

lemma isBinaryVec_def {n : ℕ} (b : Fin n → ℝ) :
    IsBinaryVec b = ∀ i : Fin n, b i = 0 ∨ b i = 1 := by rfl

@[simp, grind =]
lemma isBinaryVec_iff {n : ℕ} {b : Fin n → ℝ} :
    IsBinaryVec b ↔ ∀ i : Fin n, b i = 0 ∨ b i = 1 := by exact Iff.rfl

lemma IsBinaryVec.nonneg {n : ℕ} {b : Fin n → ℝ} (hb : IsBinaryVec b) (i : Fin n) : 0 ≤ b i := by
  rcases hb i with h0 | h1 <;> linarith

lemma IsBinaryVec.le_one {n : ℕ} {b : Fin n → ℝ} (hb : IsBinaryVec b) (i : Fin n) : b i ≤ 1 := by
  rcases hb i with h0 | h1 <;> linarith

/-- Feasibility of step radii `r : Fin T → ℝ` and binary indicators `b : Fin n₁ → ℝ` for the mixed-
integer program `(MILP)` with residual matrix `e` and target selection count `p₁`:
`b i * (e i t - r t) ≤ 0` for all `t, i`, `∑ i, b i = p₁`, and `b i ∈ {0, 1}` for all `i`. -/
def IsMilpFeasible {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (p₁ : ℕ)
    (r : Fin T → ℝ) (b : Fin n₁ → ℝ) : Prop :=
  (∀ (t : Fin T) (i : Fin n₁), b i * (e i t - r t) ≤ 0) ∧
    (∑ i : Fin n₁, b i = (p₁ : ℝ)) ∧ IsBinaryVec b

lemma isMilpFeasible_def {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (p₁ : ℕ)
    (r : Fin T → ℝ) (b : Fin n₁ → ℝ) :
    IsMilpFeasible e p₁ r b = ((∀ (t : Fin T) (i : Fin n₁), b i * (e i t - r t) ≤ 0) ∧
      (∑ i : Fin n₁, b i = (p₁ : ℝ)) ∧ IsBinaryVec b) := by rfl

@[simp, grind =]
lemma isMilpFeasible_iff {n₁ T : ℕ} {e : Fin n₁ → Fin T → ℝ} {p₁ : ℕ}
    {r : Fin T → ℝ} {b : Fin n₁ → ℝ} :
    IsMilpFeasible e p₁ r b ↔ (∀ (t : Fin T) (i : Fin n₁), b i * (e i t - r t) ≤ 0) ∧
      (∑ i : Fin n₁, b i = (p₁ : ℝ)) ∧ IsBinaryVec b := by exact Iff.rfl

/-- Unnormalized radius-sum objective `∑ t : Fin T, r t` of `(MILP)` and `(MILP-fast)`. -/
def milpObjective {T : ℕ} (r : Fin T → ℝ) : ℝ := ∑ t : Fin T, r t

lemma milpObjective_def {T : ℕ} : milpObjective (T := T) = fun r ↦ ∑ t : Fin T, r t := by rfl

@[simp, grind =]
lemma milpObjective_apply {T : ℕ} (r : Fin T → ℝ) : milpObjective r = ∑ t : Fin T, r t := by rfl

/-- Expressing `averageRadius` as `milpObjective` divided by the horizon length `T`. -/
lemma averageRadius_eq_milpObjective_div {T : ℕ} (r : Fin T → ℝ) :
    averageRadius r = milpObjective r / (T : ℝ) := by
  rw [averageRadius_def, milpObjective_apply]

/-- Over a positive horizon `T ≥ 1`, comparing `averageRadius` is equivalent to comparing
`milpObjective`. -/
lemma averageRadius_le_iff_milpObjective_le {T : ℕ} [NeZero T] {r₁ r₂ : Fin T → ℝ} :
    averageRadius r₁ ≤ averageRadius r₂ ↔ milpObjective r₁ ≤ milpObjective r₂ := by
  rw [averageRadius_le_iff, milpObjective_apply, milpObjective_apply]

@[fun_prop]
lemma continuous_milpObjective {T : ℕ} : Continuous (milpObjective (T := T)) := by
  have heq : milpObjective (T := T) = ∑ t : Fin T, fun r : Fin T → ℝ ↦ r t := by ext r; simp
  rw [heq]
  exact Finset.sum_induction (fun (t : Fin T) (r : Fin T → ℝ) ↦ r t) Continuous
    (fun _ _ hf hg ↦ hf.add hg) continuous_const fun t _ ↦ continuous_apply t

@[fun_prop]
lemma measurable_milpObjective {T : ℕ} : Measurable (milpObjective (T := T)) :=
  continuous_milpObjective.measurable

/-- Global optimality of `(r, b)` for `(MILP)`: `(r, b)` is feasible and achieves a radius sum at
most that of every `(MILP)`-feasible pair `(r', b')`. -/
def IsMilpOptimal {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (p₁ : ℕ)
    (r : Fin T → ℝ) (b : Fin n₁ → ℝ) : Prop :=
  IsMilpFeasible e p₁ r b ∧ ∀ (r' : Fin T → ℝ) (b' : Fin n₁ → ℝ),
    IsMilpFeasible e p₁ r' b' → milpObjective r ≤ milpObjective r'

lemma isMilpOptimal_def {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (p₁ : ℕ)
    (r : Fin T → ℝ) (b : Fin n₁ → ℝ) :
    IsMilpOptimal e p₁ r b = (IsMilpFeasible e p₁ r b ∧
      ∀ (r' : Fin T → ℝ) (b' : Fin n₁ → ℝ),
        IsMilpFeasible e p₁ r' b' → milpObjective r ≤ milpObjective r') := by rfl

@[simp, grind =]
lemma isMilpOptimal_iff {n₁ T : ℕ} {e : Fin n₁ → Fin T → ℝ} {p₁ : ℕ}
    {r : Fin T → ℝ} {b : Fin n₁ → ℝ} :
    IsMilpOptimal e p₁ r b ↔ IsMilpFeasible e p₁ r b ∧
      ∀ (r' : Fin T → ℝ) (b' : Fin n₁ → ℝ),
        IsMilpFeasible e p₁ r' b' → milpObjective r ≤ milpObjective r' := by exact Iff.rfl

/-- Any two `(MILP)`-optimal solutions achieve the exact same radius-sum objective value. -/
lemma IsMilpOptimal.milpObjective_eq {n₁ T : ℕ} {e : Fin n₁ → Fin T → ℝ} {p₁ : ℕ}
    {r₁ r₂ : Fin T → ℝ} {b₁ b₂ : Fin n₁ → ℝ}
    (h₁ : IsMilpOptimal e p₁ r₁ b₁) (h₂ : IsMilpOptimal e p₁ r₂ b₂) :
    milpObjective r₁ = milpObjective r₂ :=
  le_antisymm (h₁.2 r₂ b₂ h₂.1) (h₂.2 r₁ b₁ h₁.1)

end MilpFormulation

/-! ### Binary Indicator Subsets, Envelope Radii, and Quantile Lower Bounds -/

section SubsetsAndEnvelopes

/-- Binary indicator vector `fun i ↦ if i ∈ I then 1 else 0` of a subset `I : Finset (Fin n)`. -/
def indicatorBinaryVec {n : ℕ} (I : Finset (Fin n)) : Fin n → ℝ := fun i ↦ if i ∈ I then 1 else 0

lemma indicatorBinaryVec_def {n : ℕ} (I : Finset (Fin n)) :
    indicatorBinaryVec I = fun i ↦ if i ∈ I then 1 else 0 := by rfl

@[simp, grind =]
lemma indicatorBinaryVec_apply {n : ℕ} (I : Finset (Fin n)) (i : Fin n) :
    indicatorBinaryVec I i = if i ∈ I then 1 else 0 := by rfl

lemma isBinaryVec_indicatorBinaryVec {n : ℕ} (I : Finset (Fin n)) :
    IsBinaryVec (indicatorBinaryVec I) := fun i ↦ by by_cases hi : i ∈ I <;> simp [hi]

lemma sum_indicatorBinaryVec {n : ℕ} (I : Finset (Fin n)) :
    ∑ i : Fin n, indicatorBinaryVec I i = (I.card : ℝ) := by simp

/-- Support finset `{i : Fin n | b i = 1}` of indices where `b` takes value `1`. -/
noncomputable def supportFinset {n : ℕ} (b : Fin n → ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ b i = 1) (Classical.decPred _) Finset.univ

@[simp, grind =]
lemma mem_supportFinset_iff {n : ℕ} {b : Fin n → ℝ} {i : Fin n} :
    i ∈ supportFinset b ↔ b i = 1 := by simp [supportFinset]

lemma eq_indicatorBinaryVec_supportFinset {n : ℕ} {b : Fin n → ℝ} (hb : IsBinaryVec b) :
    b = indicatorBinaryVec (supportFinset b) := by
  ext i
  rcases hb i with h0 | h1 <;> [simp [h0]; simp [h1]]

lemma card_supportFinset_of_sum_eq {n p : ℕ} {b : Fin n → ℝ}
    (hb : IsBinaryVec b) (hsum : ∑ i : Fin n, b i = (p : ℝ)) :
    (supportFinset b).card = p := by
  rw [eq_indicatorBinaryVec_supportFinset hb, sum_indicatorBinaryVec] at hsum
  exact Nat.cast_injective hsum

lemma le_of_isMilpFeasible_of_mem_supportFinset {n₁ T : ℕ} {e : Fin n₁ → Fin T → ℝ}
    {p₁ : ℕ} {r : Fin T → ℝ} {b : Fin n₁ → ℝ}
    (hFeas : IsMilpFeasible e p₁ r b) {i : Fin n₁} (hi : i ∈ supportFinset b) (t : Fin T) :
    e i t ≤ r t := by
  have hmul := (isMilpFeasible_iff.mp hFeas).1 t i
  rw [mem_supportFinset_iff.mp hi, one_mul, sub_nonpos] at hmul
  exact hmul

/-- Coordinatewise envelope radii `fun t ↦ I.sup' hI (fun i ↦ e i t)` tightly enclosing a nonempty
subset `I` of calibration residual trajectories. -/
def subsetEnvelopeRadii {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ)
    (I : Finset (Fin n₁)) (hI : I.Nonempty) : Fin T → ℝ := fun t ↦ I.sup' hI fun i ↦ e i t

lemma subsetEnvelopeRadii_def {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ)
    (I : Finset (Fin n₁)) (hI : I.Nonempty) :
    subsetEnvelopeRadii e I hI = fun t ↦ I.sup' hI fun i ↦ e i t := by rfl

@[simp, grind =]
lemma subsetEnvelopeRadii_apply {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ)
    (I : Finset (Fin n₁)) (hI : I.Nonempty) (t : Fin T) :
    subsetEnvelopeRadii e I hI t = I.sup' hI fun i ↦ e i t := by rfl

lemma le_subsetEnvelopeRadii {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ)
    {I : Finset (Fin n₁)} (hI : I.Nonempty) {i : Fin n₁} (hi : i ∈ I) (t : Fin T) :
    e i t ≤ subsetEnvelopeRadii e I hI t := Finset.le_sup' (fun j ↦ e j t) hi

lemma subsetEnvelopeRadii_le_iff {n₁ T : ℕ} {e : Fin n₁ → Fin T → ℝ}
    {I : Finset (Fin n₁)} (hI : I.Nonempty) {r : Fin T → ℝ} :
    (∀ t : Fin T, subsetEnvelopeRadii e I hI t ≤ r t) ↔ ∀ i ∈ I, ∀ t : Fin T, e i t ≤ r t := by
  simp only [subsetEnvelopeRadii_apply, Finset.sup'_le_iff]
  exact ⟨fun h i hi t ↦ h t i hi, fun h t i hi ↦ h i hi t⟩

/-- For any nonempty subset `I` of cardinality `p₁`, `(subsetEnvelopeRadii e I hI,
indicatorBinaryVec I)` is feasible for `(MILP)`. -/
lemma isMilpFeasible_subsetEnvelopeRadii {n₁ T p₁ : ℕ} (e : Fin n₁ → Fin T → ℝ)
    {I : Finset (Fin n₁)} (hI : I.Nonempty) (hcard : I.card = p₁) :
    IsMilpFeasible e p₁ (subsetEnvelopeRadii e I hI) (indicatorBinaryVec I) := by
  refine ⟨fun t i ↦ ?_, by simp [hcard], isBinaryVec_indicatorBinaryVec I⟩
  by_cases hi : i ∈ I
  · simp only [indicatorBinaryVec_apply, hi, ↓reduceIte, one_mul, sub_nonpos]
    exact le_subsetEnvelopeRadii e hI hi t
  · simp [hi]

/-- Any `(MILP)`-feasible pair `(r, b)` with nonempty support `supportFinset b` has objective at
least the envelope objective of `supportFinset b`. -/
lemma milpObjective_subsetEnvelopeRadii_le_of_isMilpFeasible {n₁ T p₁ : ℕ}
    {e : Fin n₁ → Fin T → ℝ} {r : Fin T → ℝ} {b : Fin n₁ → ℝ}
    (hFeas : IsMilpFeasible e p₁ r b) (hI : (supportFinset b).Nonempty) :
    milpObjective (subsetEnvelopeRadii e (supportFinset b) hI) ≤ milpObjective r :=
  Finset.sum_le_sum fun t _ ↦ by
    rw [subsetEnvelopeRadii_apply, Finset.sup'_le_iff]
    exact fun i hi ↦ le_of_isMilpFeasible_of_mem_supportFinset hFeas hi t

@[fun_prop]
lemma continuous_subsetEnvelopeRadii {n₁ T : ℕ} (I : Finset (Fin n₁)) (hI : I.Nonempty) :
    Continuous fun e : Fin n₁ → Fin T → ℝ ↦ subsetEnvelopeRadii e I hI := by
  refine continuous_pi fun t ↦ ?_
  have heq : (fun e : Fin n₁ → Fin T → ℝ ↦ subsetEnvelopeRadii e I hI t) =
      I.sup' hI fun i (e : Fin n₁ → Fin T → ℝ) ↦ e i t := by ext e; simp [Finset.sup'_apply]
  rw [heq]
  exact Finset.sup'_induction hI (fun i (e : Fin n₁ → Fin T → ℝ) ↦ e i t)
    (fun _ hf _ hg ↦ hf.max hg) fun i _ ↦ (continuous_apply t).comp (continuous_apply i)

@[fun_prop]
lemma measurable_subsetEnvelopeRadii {n₁ T : ℕ} (I : Finset (Fin n₁)) (hI : I.Nonempty) :
    Measurable fun e : Fin n₁ → Fin T → ℝ ↦ subsetEnvelopeRadii e I hI :=
  (continuous_subsetEnvelopeRadii I hI).measurable

/-- Equivalence between `(MILP)` feasibility of a radius vector `r` and containment of at least
`p₁` calibration residual trajectories inside the closed box `{y | ∀ t, y t ≤ r t}`. -/
theorem exists_isMilpFeasible_iff_card_ge {n₁ T : ℕ}
    (e : Fin n₁ → Fin T → ℝ) (p₁ : ℕ) (r : Fin T → ℝ) :
    (∃ b : Fin n₁ → ℝ, IsMilpFeasible e p₁ r b) ↔
      p₁ ≤ (Finset.univ.filter fun i : Fin n₁ ↦ ∀ t : Fin T, e i t ≤ r t).card := by
  constructor
  · rintro ⟨b, hFeas⟩
    obtain ⟨_, hsum, hb⟩ := isMilpFeasible_iff.mp hFeas
    rw [← card_supportFinset_of_sum_eq hb hsum]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_of_isMilpFeasible_of_mem_supportFinset hFeas hi
  · intro hge
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hge
    refine ⟨indicatorBinaryVec I, fun t i ↦ ?_, by simp [hIcard], isBinaryVec_indicatorBinaryVec I⟩
    by_cases hi : i ∈ I
    · simp only [indicatorBinaryVec_apply, hi, ↓reduceIte, one_mul, sub_nonpos]
      exact (Finset.mem_filter.mp (hIsub hi)).2 t
    · simp [hi]

/-- Universal step-wise quantile lower bound: for every `(MILP)`-feasible solution `(r, b)` with
`1 ≤ p₁ ≤ n₁`, each step radius `r t` is at least the `p₁`-th smallest residual at step `t`. -/
theorem kthSmallest_le_of_isMilpFeasible {n₁ T : ℕ} {e : Fin n₁ → Fin T → ℝ}
    {p₁ : ℕ} (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁) {r : Fin T → ℝ} {b : Fin n₁ → ℝ}
    (hFeas : IsMilpFeasible e p₁ r b) (t : Fin T) :
    kthSmallest p₁ hp₁ hpn₁ (fun i ↦ e i t) ≤ r t :=
  kthSmallest_le_of_card_le p₁ hp₁ hpn₁
    ((exists_isMilpFeasible_iff_card_ge e p₁ r).mp ⟨b, hFeas⟩)
    fun _ hi ↦ (Finset.mem_filter.mp hi).2 t

/-- Whenever all residuals `e i t` are nonnegative and `1 ≤ p₁ ≤ n₁`, every `(MILP)`-feasible step
radius `r t` is nonnegative. -/
lemma nonneg_of_isMilpFeasible {n₁ T : ℕ} {e : Fin n₁ → Fin T → ℝ}
    {p₁ : ℕ} (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁) (he : ∀ i t, 0 ≤ e i t)
    {r : Fin T → ℝ} {b : Fin n₁ → ℝ} (hFeas : IsMilpFeasible e p₁ r b) (t : Fin T) :
    0 ≤ r t :=
  (kthSmallest_nonneg p₁ hp₁ hpn₁ fun i ↦ he i t).trans
    (kthSmallest_le_of_isMilpFeasible hp₁ hpn₁ hFeas t)

end SubsetsAndEnvelopes

/-! ### Deterministic Borel-Measurable Global Minimizer for `(MILP)` -/

section CanonicalMinimizer

private lemma measurable_of_finite_fibers {X Y F : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Finite F]
    {g : X → F} {H : F → X → Y}
    (hg : ∀ c : F, MeasurableSet {x : X | g x = c})
    (hH : ∀ c : F, Measurable (H c)) :
    Measurable fun x ↦ H (g x) x := by
  have _ : Countable F := Finite.to_countable
  intro s hs
  have hpre :
      (fun x ↦ H (g x) x) ⁻¹' s = ⋃ c : F, ({x : X | g x = c} ∩ H c ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨g x, rfl, hx⟩, fun ⟨c, hc, hx⟩ ↦ hc.symm ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun c ↦ (hg c).inter (hH c hs)

private def cardSubsetsList : (n p : ℕ) → List (Finset (Fin n))
  | _, 0 => [∅]
  | 0, _ + 1 => []
  | n + 1, p + 1 =>
      (cardSubsetsList n (p + 1)).map (Finset.map (Fin.succEmb n)) ++
        (cardSubsetsList n p).map fun s ↦ insert (0 : Fin (n + 1)) (s.map (Fin.succEmb n))

private lemma mem_cardSubsetsList_iff {n p : ℕ} {I : Finset (Fin n)} :
    I ∈ cardSubsetsList n p ↔ I.card = p := by
  induction n generalizing p with
  | zero =>
      cases p with
      | zero => simp [cardSubsetsList, Finset.eq_empty_of_forall_notMem]
      | succ p =>
          have h0 : I.card = 0 := Finset.card_eq_zero.mpr (Subsingleton.elim I ∅)
          simp [cardSubsetsList, h0]
  | succ n ih =>
      cases p with
      | zero => simp [cardSubsetsList, Finset.card_eq_zero]
      | succ p =>
          simp only [cardSubsetsList, List.mem_append, List.mem_map]
          constructor
          · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
            · rw [Finset.card_map, ih.mp hs]
            · have h0 : (0 : Fin (n + 1)) ∉ s.map (Fin.succEmb n) := by simp
              rw [Finset.card_insert_of_notMem h0, Finset.card_map, ih.mp hs]
          · intro hcard
            let s : Finset (Fin n) := Finset.univ.filter fun j ↦ j.succ ∈ I
            have hs_map : s.map (Fin.succEmb n) = I.erase 0 := by
              ext x
              refine Fin.cases (by simp) (fun j ↦ ?_) x
              simp [s, Fin.succ_ne_zero]
            by_cases h0 : (0 : Fin (n + 1)) ∈ I
            · right
              refine ⟨s, ih.mpr ?_, ?_⟩
              · rw [← Finset.card_map (Fin.succEmb n), hs_map, Finset.card_erase_of_mem h0, hcard]
                rfl
              · rw [hs_map, Finset.insert_erase h0]
            · left
              refine ⟨s, ih.mpr ?_, ?_⟩
              · rw [← Finset.card_map (Fin.succEmb n), hs_map, Finset.erase_eq_of_notMem h0, hcard]
              · rw [hs_map, Finset.erase_eq_of_notMem h0]

/-- Envelope objective value of a candidate calibration subset `I`, defaulting to `0` on `∅`. -/
def envelopeObjective {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (I : Finset (Fin n₁)) : ℝ :=
  if hI : I.Nonempty then milpObjective (subsetEnvelopeRadii e I hI) else 0

@[simp]
lemma envelopeObjective_of_nonempty {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ)
    {I : Finset (Fin n₁)} (hI : I.Nonempty) :
    envelopeObjective e I = milpObjective (subsetEnvelopeRadii e I hI) := by
  simp [envelopeObjective, hI]

@[fun_prop]
lemma continuous_envelopeObjective {n₁ T : ℕ} (I : Finset (Fin n₁)) :
    Continuous fun e : Fin n₁ → Fin T → ℝ ↦ envelopeObjective e I := by
  by_cases hI : I.Nonempty
  · simp only [envelopeObjective, hI, ↓reduceDIte]
    exact continuous_milpObjective.comp (continuous_subsetEnvelopeRadii I hI)
  · simp only [envelopeObjective, hI, ↓reduceDIte]
    exact continuous_const

@[fun_prop]
lemma measurable_envelopeObjective {n₁ T : ℕ} (I : Finset (Fin n₁)) :
    Measurable fun e : Fin n₁ → Fin T → ℝ ↦ envelopeObjective e I :=
  (continuous_envelopeObjective I).measurable

/-- Deterministic list selector choosing a subset in `I₀ :: Is` minimizing `envelopeObjective e`. -/
noncomputable def selectMinEnvelopeSubset {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ)
    (I₀ : Finset (Fin n₁)) : List (Finset (Fin n₁)) → Finset (Fin n₁)
  | [] => I₀
  | I :: Is =>
      let best := selectMinEnvelopeSubset e I₀ Is
      if envelopeObjective e I ≤ envelopeObjective e best then I else best

lemma selectMinEnvelopeSubset_mem {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ)
    (I₀ : Finset (Fin n₁)) (Is : List (Finset (Fin n₁))) :
    selectMinEnvelopeSubset e I₀ Is ∈ I₀ :: Is := by
  induction Is with
  | nil => simp [selectMinEnvelopeSubset]
  | cons I Is ih =>
      simp only [selectMinEnvelopeSubset]
      split_ifs
      · exact List.mem_cons_of_mem I₀ List.mem_cons_self
      · rcases List.mem_cons.mp ih with h0 | hmem
        · rw [h0]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem I₀ (List.mem_cons_of_mem I hmem)

lemma envelopeObjective_selectMinEnvelopeSubset_le {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ)
    (I₀ : Finset (Fin n₁)) (Is : List (Finset (Fin n₁))) :
    ∀ J ∈ I₀ :: Is,
      envelopeObjective e (selectMinEnvelopeSubset e I₀ Is) ≤ envelopeObjective e J := by
  induction Is with
  | nil =>
      intro J hJ
      rw [List.mem_singleton.mp hJ]
      simp [selectMinEnvelopeSubset]
  | cons I Is ih =>
      intro J hJ
      simp only [selectMinEnvelopeSubset]
      set best := selectMinEnvelopeSubset e I₀ Is
      have h_le : envelopeObjective e
          (if envelopeObjective e I ≤ envelopeObjective e best then I else best) ≤
          min (envelopeObjective e I) (envelopeObjective e best) := by
        split_ifs with hle
        · exact le_min le_rfl hle
        · exact le_min (le_of_not_ge hle) le_rfl
      rcases List.mem_cons.mp hJ with hhead | htail
      · rw [hhead]
        exact h_le.trans ((min_le_right _ _).trans (ih I₀ List.mem_cons_self))
      · rcases List.mem_cons.mp htail with rfl | hIs
        · exact h_le.trans (min_le_left _ _)
        · exact h_le.trans ((min_le_right _ _).trans (ih J (List.mem_cons_of_mem I₀ hIs)))

lemma measurableSet_selectMinEnvelopeSubset_eq {n₁ T : ℕ}
    (I₀ : Finset (Fin n₁)) (Is : List (Finset (Fin n₁))) (c : Finset (Fin n₁)) :
    MeasurableSet {e : Fin n₁ → Fin T → ℝ | selectMinEnvelopeSubset e I₀ Is = c} := by
  induction Is generalizing c with
  | nil => exact MeasurableSet.const (I₀ = c)
  | cons I Is ih =>
      have hset_le : MeasurableSet {e : Fin n₁ → Fin T → ℝ |
          envelopeObjective e I ≤ envelopeObjective e (selectMinEnvelopeSubset e I₀ Is)} :=
        measurableSet_le (measurable_envelopeObjective I)
          (measurable_of_finite_fibers ih measurable_envelopeObjective)
      have h_eq : {e : Fin n₁ → Fin T → ℝ | selectMinEnvelopeSubset e I₀ (I :: Is) = c} =
          ({e | envelopeObjective e I ≤
              envelopeObjective e (selectMinEnvelopeSubset e I₀ Is)} ∩ {e | I = c}) ∪
          ({e | envelopeObjective e I ≤
              envelopeObjective e (selectMinEnvelopeSubset e I₀ Is)}ᶜ ∩
            {e | selectMinEnvelopeSubset e I₀ Is = c}) := by
        ext e
        simp only [selectMinEnvelopeSubset, Set.mem_ofPred_eq, Set.mem_union,
          Set.mem_inter_iff, Set.mem_compl_iff]
        split_ifs with hle <;> tauto
      rw [h_eq]
      exact (hset_le.inter (MeasurableSet.const (I = c))).union (hset_le.compl.inter (ih c))

private def firstIndicesFinset {n₁ : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁) : Finset (Fin n₁) :=
  (Finset.univ : Finset (Fin p₁)).map (Fin.castLEEmb hpn₁)

/-- Deterministic `p₁`-element calibration subset minimizing the `(MILP)` envelope objective. -/
noncomputable def canonicalMilpSubset {n₁ T : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : Finset (Fin n₁) :=
  selectMinEnvelopeSubset e (firstIndicesFinset p₁ hpn₁) (cardSubsetsList n₁ p₁)

@[simp]
lemma card_canonicalMilpSubset {n₁ T : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : (canonicalMilpSubset p₁ hpn₁ e).card = p₁ := by
  rcases List.mem_cons.mp
      (selectMinEnvelopeSubset_mem e (firstIndicesFinset p₁ hpn₁) (cardSubsetsList n₁ p₁)) with
    hhead | htail
  · rw [canonicalMilpSubset, hhead]
    simp [firstIndicesFinset]
  · exact mem_cardSubsetsList_iff.mp htail

lemma canonicalMilpSubset_nonempty {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : (canonicalMilpSubset p₁ hpn₁ e).Nonempty := by
  rw [← Finset.card_pos, card_canonicalMilpSubset]
  omega

lemma measurableSet_canonicalMilpSubset_eq {n₁ T : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁)
    (c : Finset (Fin n₁)) :
    MeasurableSet {e : Fin n₁ → Fin T → ℝ | canonicalMilpSubset p₁ hpn₁ e = c} :=
  measurableSet_selectMinEnvelopeSubset_eq (firstIndicesFinset p₁ hpn₁) (cardSubsetsList n₁ p₁) c

/-- Deterministic globally optimal step-radius vector for `(MILP)` when `1 ≤ p₁ ≤ n₁`. -/
noncomputable def canonicalMilpRadii {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : Fin T → ℝ :=
  subsetEnvelopeRadii e (canonicalMilpSubset p₁ hpn₁ e) (canonicalMilpSubset_nonempty p₁ hp₁ hpn₁ e)

lemma canonicalMilpRadii_def {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) :
    canonicalMilpRadii p₁ hp₁ hpn₁ e = subsetEnvelopeRadii e (canonicalMilpSubset p₁ hpn₁ e)
      (canonicalMilpSubset_nonempty p₁ hp₁ hpn₁ e) := by rfl

/-- Deterministic binary indicator vector paired with `canonicalMilpRadii`. -/
noncomputable def canonicalMilpBinary {n₁ T : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : Fin n₁ → ℝ :=
  indicatorBinaryVec (canonicalMilpSubset p₁ hpn₁ e)

lemma canonicalMilpBinary_def {n₁ T : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁) (e : Fin n₁ → Fin T → ℝ) :
    canonicalMilpBinary p₁ hpn₁ e = indicatorBinaryVec (canonicalMilpSubset p₁ hpn₁ e) := by rfl

/-- Feasibility of `(canonicalMilpRadii, canonicalMilpBinary)` for `(MILP)`. -/
theorem isMilpFeasible_canonicalMilpRadii {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) :
    IsMilpFeasible e p₁ (canonicalMilpRadii p₁ hp₁ hpn₁ e) (canonicalMilpBinary p₁ hpn₁ e) :=
  isMilpFeasible_subsetEnvelopeRadii e
    (canonicalMilpSubset_nonempty p₁ hp₁ hpn₁ e) (card_canonicalMilpSubset p₁ hpn₁ e)

/-- Global optimality of `(canonicalMilpRadii, canonicalMilpBinary)` for `(MILP)`. -/
theorem isMilpOptimal_canonicalMilpRadii {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) :
    IsMilpOptimal e p₁ (canonicalMilpRadii p₁ hp₁ hpn₁ e) (canonicalMilpBinary p₁ hpn₁ e) := by
  refine ⟨isMilpFeasible_canonicalMilpRadii p₁ hp₁ hpn₁ e, fun r' b' hFeas' ↦ ?_⟩
  obtain ⟨_, hsum', hb'⟩ := isMilpFeasible_iff.mp hFeas'
  let J := supportFinset b'
  have hJcard : J.card = p₁ := card_supportFinset_of_sum_eq hb' hsum'
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  have hmin := envelopeObjective_selectMinEnvelopeSubset_le e
    (firstIndicesFinset p₁ hpn₁) (cardSubsetsList n₁ p₁) J
    (List.mem_cons_of_mem _ (mem_cardSubsetsList_iff.mpr hJcard))
  rw [← canonicalMilpSubset,
    envelopeObjective_of_nonempty e (canonicalMilpSubset_nonempty p₁ hp₁ hpn₁ e),
    envelopeObjective_of_nonempty e hJne] at hmin
  exact hmin.trans (milpObjective_subsetEnvelopeRadii_le_of_isMilpFeasible hFeas' hJne)

/-- Existence of a globally optimal solution to `(MILP)` whenever `1 ≤ p₁ ≤ n₁`. -/
theorem exists_isMilpOptimal {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) :
    ∃ (r : Fin T → ℝ) (b : Fin n₁ → ℝ), IsMilpOptimal e p₁ r b :=
  ⟨canonicalMilpRadii p₁ hp₁ hpn₁ e, canonicalMilpBinary p₁ hpn₁ e,
    isMilpOptimal_canonicalMilpRadii p₁ hp₁ hpn₁ e⟩

/-- Borel measurability of the deterministic `(MILP)` global minimizer `canonicalMilpRadii`. -/
@[fun_prop]
theorem measurable_canonicalMilpRadii {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁) :
    Measurable (canonicalMilpRadii (n₁ := n₁) (T := T) p₁ hp₁ hpn₁) := by
  let H : Finset (Fin n₁) → (Fin n₁ → Fin T → ℝ) → (Fin T → ℝ) :=
    fun c e ↦ if hc : c.Nonempty then subsetEnvelopeRadii e c hc else 0
  have hH : ∀ c : Finset (Fin n₁), Measurable (H c) := fun c ↦ by
    by_cases hc : c.Nonempty
    · simp only [H, hc, ↓reduceDIte]
      exact measurable_subsetEnvelopeRadii c hc
    · simp only [H, hc, ↓reduceDIte]
      exact measurable_const
  have heq : canonicalMilpRadii (n₁ := n₁) (T := T) p₁ hp₁ hpn₁ =
      fun e ↦ H (canonicalMilpSubset p₁ hpn₁ e) e := by
    ext e t
    simp [canonicalMilpRadii, H, canonicalMilpSubset_nonempty p₁ hp₁ hpn₁ e]
  rw [heq]
  exact measurable_of_finite_fibers (measurableSet_canonicalMilpSubset_eq p₁ hpn₁) hH

/-- Borel measurability of `canonicalMilpBinary`. -/
@[fun_prop]
theorem measurable_canonicalMilpBinary {n₁ T : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁) :
    Measurable (canonicalMilpBinary (n₁ := n₁) (T := T) p₁ hpn₁) := by
  let H : Finset (Fin n₁) → (Fin n₁ → Fin T → ℝ) → (Fin n₁ → ℝ) :=
    fun c _ ↦ indicatorBinaryVec c
  have heq : canonicalMilpBinary (n₁ := n₁) (T := T) p₁ hpn₁ =
      fun e ↦ H (canonicalMilpSubset p₁ hpn₁ e) e := rfl
  rw [heq]
  exact measurable_of_finite_fibers (measurableSet_canonicalMilpSubset_eq p₁ hpn₁)
    fun _ ↦ measurable_const

end CanonicalMinimizer

/-! ### `TotalRes` / `ResSum` Sorting Heuristic -/

section TotalResHeuristic

/-- Horizon residual sum `∑ t : Fin T, e i t` of calibration trajectory `i`. -/
def totalRes {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (i : Fin n₁) : ℝ := ∑ t : Fin T, e i t

lemma totalRes_def {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) :
    totalRes e = fun i ↦ ∑ t : Fin T, e i t := by rfl

@[simp, grind =]
lemma totalRes_apply {n₁ T : ℕ} (e : Fin n₁ → Fin T → ℝ) (i : Fin n₁) :
    totalRes e i = ∑ t : Fin T, e i t := by rfl

@[fun_prop]
lemma continuous_totalRes {n₁ T : ℕ} : Continuous (totalRes (n₁ := n₁) (T := T)) := by
  refine continuous_pi fun i ↦ ?_
  have heq : (fun e : Fin n₁ → Fin T → ℝ ↦ totalRes e i) =
      ∑ t : Fin T, fun e : Fin n₁ → Fin T → ℝ ↦ e i t := by ext e; simp
  rw [heq]
  exact Finset.sum_induction (fun (t : Fin T) (e : Fin n₁ → Fin T → ℝ) ↦ e i t) Continuous
    (fun _ _ hf hg ↦ hf.add hg) continuous_const fun t _ ↦
      (continuous_apply t).comp (continuous_apply i)

@[fun_prop]
lemma measurable_totalRes {n₁ T : ℕ} : Measurable (totalRes (n₁ := n₁) (T := T)) :=
  continuous_totalRes.measurable

private lemma measurableSet_tupleSort_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {v : Fin n → ℝ | Tuple.sort v = σ} := by
  have h_eq : {v : Fin n → ℝ | Tuple.sort v = σ} =
      (⋂ i : Fin n, ⋂ j : Fin n, {v : Fin n → ℝ | i ≤ j → v (σ i) ≤ v (σ j)}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n, {v : Fin n → ℝ | i ≤ j → v (σ i) = v (σ j) → σ i ≤ σ j}) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, eq_comm (a := Tuple.sort v),
      Tuple.eq_sort_iff]
    exact ⟨fun ⟨hm, hs⟩ ↦ ⟨fun i j hij ↦ hm hij, fun i j hij hv ↦ hs hij hv⟩,
      fun ⟨hm, hs⟩ ↦ ⟨fun i j hij ↦ hm i j hij, fun i j hij hv ↦ hs i j hij hv⟩⟩
  rw [h_eq]
  refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
  · by_cases hij : i ≤ j
    · simp only [hij, forall_const]
      exact measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))
    · simp [hij]
  · by_cases hij : i ≤ j
    · by_cases hσ : σ i ≤ σ j
      · simp [hij, hσ]
      · have hsimp : {v : Fin n → ℝ | i ≤ j → v (σ i) = v (σ j) → σ i ≤ σ j} =
            {v : Fin n → ℝ | v (σ i) = v (σ j)}ᶜ := by ext v; simp [hij, hσ]
        rw [hsimp]
        exact (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl
    · simp [hij]

/-- Subset of the first `p₁` calibration indices in non-decreasing order of `totalRes e`. -/
noncomputable def heuristicFeasSubset {n₁ T : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : Finset (Fin n₁) :=
  (Finset.univ : Finset (Fin p₁)).map
    ((Fin.castLEEmb hpn₁).trans (Tuple.sort (totalRes e)).toEmbedding)

lemma heuristicFeasSubset_def {n₁ T : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁) (e : Fin n₁ → Fin T → ℝ) :
    heuristicFeasSubset p₁ hpn₁ e = (Finset.univ : Finset (Fin p₁)).map
      ((Fin.castLEEmb hpn₁).trans (Tuple.sort (totalRes e)).toEmbedding) := by rfl

/-- Agreement of `heuristicFeasSubset` with `(Finset.univ.filter (·.val < p₁)).image (Tuple.sort
(totalRes e))`. -/
lemma heuristicFeasSubset_eq_image_filter {n₁ T : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) :
    heuristicFeasSubset p₁ hpn₁ e =
      (Finset.univ.filter fun j : Fin n₁ ↦ j.val < p₁).image (Tuple.sort (totalRes e)) := by
  ext i
  simp only [heuristicFeasSubset, Finset.mem_map, Finset.mem_univ, Function.Embedding.trans_apply,
    Fin.castLEEmb_apply, Equiv.toEmbedding_apply, true_and, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨Fin.castLE hpn₁ k, k.isLt, hk⟩, fun ⟨j, hj, hjeq⟩ ↦ ⟨⟨j.val, hj⟩, hjeq⟩⟩

@[simp]
lemma card_heuristicFeasSubset {n₁ T : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : (heuristicFeasSubset p₁ hpn₁ e).card = p₁ := by
  simp [heuristicFeasSubset]

lemma heuristicFeasSubset_nonempty {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : (heuristicFeasSubset p₁ hpn₁ e).Nonempty := by
  rw [← Finset.card_pos, card_heuristicFeasSubset]
  omega

/-- Heuristic feasible step radii obtained by sorting `totalRes e` in non-decreasing order and
taking the coordinatewise maximum over the first `p₁` trajectories. -/
noncomputable def heuristicFeasRadii {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : Fin T → ℝ :=
  subsetEnvelopeRadii e (heuristicFeasSubset p₁ hpn₁ e) (heuristicFeasSubset_nonempty p₁ hp₁ hpn₁ e)

lemma heuristicFeasRadii_def {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) :
    heuristicFeasRadii p₁ hp₁ hpn₁ e = subsetEnvelopeRadii e (heuristicFeasSubset p₁ hpn₁ e)
      (heuristicFeasSubset_nonempty p₁ hp₁ hpn₁ e) := by rfl

/-- Heuristic binary indicator vector selecting `heuristicFeasSubset p₁ hpn₁ e`. -/
noncomputable def heuristicFeasBinary {n₁ T : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) : Fin n₁ → ℝ :=
  indicatorBinaryVec (heuristicFeasSubset p₁ hpn₁ e)

lemma heuristicFeasBinary_def {n₁ T : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁) (e : Fin n₁ → Fin T → ℝ) :
    heuristicFeasBinary p₁ hpn₁ e = indicatorBinaryVec (heuristicFeasSubset p₁ hpn₁ e) := by rfl

/-- Feasibility of `(heuristicFeasRadii, heuristicFeasBinary)` for `(MILP)` when `1 ≤ p₁ ≤ n₁`. -/
theorem isMilpFeasible_heuristicFeasRadii {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (e : Fin n₁ → Fin T → ℝ) :
    IsMilpFeasible e p₁ (heuristicFeasRadii p₁ hp₁ hpn₁ e) (heuristicFeasBinary p₁ hpn₁ e) :=
  isMilpFeasible_subsetEnvelopeRadii e
    (heuristicFeasSubset_nonempty p₁ hp₁ hpn₁ e) (card_heuristicFeasSubset p₁ hpn₁ e)

/-- Borel measurability of `heuristicFeasRadii` in the residual matrix `e`. -/
@[fun_prop]
theorem measurable_heuristicFeasRadii {n₁ T : ℕ} (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁) :
    Measurable (heuristicFeasRadii (n₁ := n₁) (T := T) p₁ hp₁ hpn₁) := by
  let g : (Fin n₁ → Fin T → ℝ) → Equiv.Perm (Fin n₁) := fun e ↦ Tuple.sort (totalRes e)
  have hg : ∀ σ : Equiv.Perm (Fin n₁), MeasurableSet {e : Fin n₁ → Fin T → ℝ | g e = σ} :=
    fun σ ↦ measurable_totalRes (measurableSet_tupleSort_eq σ)
  let Iσ : Equiv.Perm (Fin n₁) → Finset (Fin n₁) :=
    fun σ ↦ (Finset.univ : Finset (Fin p₁)).map ((Fin.castLEEmb hpn₁).trans σ.toEmbedding)
  have hIσ_ne : ∀ σ : Equiv.Perm (Fin n₁), (Iσ σ).Nonempty := fun σ ↦ by
    rw [← Finset.card_pos]
    simp [Iσ]
    omega
  have heq : heuristicFeasRadii (n₁ := n₁) (T := T) p₁ hp₁ hpn₁ =
      fun e ↦ subsetEnvelopeRadii e (Iσ (g e)) (hIσ_ne (g e)) := rfl
  rw [heq]
  exact measurable_of_finite_fibers hg fun σ ↦ measurable_subsetEnvelopeRadii (Iσ σ) (hIσ_ne σ)

/-- Borel measurability of `heuristicFeasBinary` in the residual matrix `e`. -/
@[fun_prop]
theorem measurable_heuristicFeasBinary {n₁ T : ℕ} (p₁ : ℕ) (hpn₁ : p₁ ≤ n₁) :
    Measurable (heuristicFeasBinary (n₁ := n₁) (T := T) p₁ hpn₁) := by
  let g : (Fin n₁ → Fin T → ℝ) → Equiv.Perm (Fin n₁) := fun e ↦ Tuple.sort (totalRes e)
  have hg : ∀ σ : Equiv.Perm (Fin n₁), MeasurableSet {e : Fin n₁ → Fin T → ℝ | g e = σ} :=
    fun σ ↦ measurable_totalRes (measurableSet_tupleSort_eq σ)
  let H : Equiv.Perm (Fin n₁) → (Fin n₁ → Fin T → ℝ) → (Fin n₁ → ℝ) := fun σ _ ↦
    indicatorBinaryVec ((Finset.univ : Finset (Fin p₁)).map
      ((Fin.castLEEmb hpn₁).trans σ.toEmbedding))
  have heq : heuristicFeasBinary (n₁ := n₁) (T := T) p₁ hpn₁ = fun e ↦ H (g e) e := rfl
  rw [heq]
  exact measurable_of_finite_fibers hg fun _ ↦ measurable_const

end TotalResHeuristic

end Papers.arxiv_2511_02103
