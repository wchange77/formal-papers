module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ioannis Mavrothalassitis, Stratis Skoulakis, Leello Tadesse Dadi, and Volkan Cevher,
"Efficient Continual Finite-Sum Minimization", arXiv:2406.04731 (v1),
https://arxiv.org/abs/2406.04731v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2406_04731.Defs

/-!
# Oracle Lower Bounds for Natural First-Order Continual Methods

Formalizes general and natural first-order methods for continual finite-sum minimization, projected
gradient descent as a canonical natural first-order method, the two-dimensional strongly convex
quadratic lower-bound family on `[-1, 1]^2`, and the oracle-complexity lower bounds and
impossibility theorems from `arXiv:2406.04731v1`.

## Main declarations

* **First-order and natural first-order methods**: `FirstOrderMethod`,
  `FirstOrderMethod.stageFoComplexity`, `FirstOrderMethod.foComplexity`,
  `FirstOrderMethod.previousPoints`,
  `FirstOrderMethod.unqueriedStageIndices`, `IsFirstOrderMethodOn`,
  `IsNaturalFirstOrderMethod`, `gdFirstOrderMethod`,
  `isNaturalFirstOrderMethod_gdFirstOrderMethod`,
  `foComplexity_gdFirstOrderMethod`.
* **Two-dimensional hard quadratic family**: `metricProj_unitHypercube_coord_zero`,
  `hardBaseQuad`, `hardCoupledQuad`, `hardShiftQuad`,
  `hardFamily`, `hardRefFamily`,
  `isContinualComponent_hardFamily`, `isContinualComponent_hardRefFamily`.
* **Zero-stay, unqueried-index coupling, coordinate vanishing, and suboptimality gap**:
  `iterates_eq_zero_and_output_eq_zero_stage_one`,
  `iterates_eq_zero_and_output_eq_zero_of_lt`, `card_unqueried_gt_half`,
  `prob_unqueried_gt_half`,
  `exists_natural_stageFoComplexity_le_half_prob_unqueried_eq_zero`,
  `output_coord_one_eq_zero_of_unqueried`, `prefixObj_hardFamily_eq`,
  `prefixMinimizer_hardFamily_eq`,
  `suboptimality_hardFamily_ge_of_coord_one_eq_zero`.
* **Lower-bound and impossibility theorems**:
  `exists_hard_instance_of_foComplexity_lt`,
  `eventually_exists_hard_instance_of_isLittleO`,
  `not_exists_natural_subquadratic_log`,
  `not_exists_natural_linear_subfourth_power`,
  `impossibility_natural_first_order`.

## Source correspondence

Read against compiled files in `arXiv:2406.04731v1`:

* `sections_updated/prelims.tex` (`\label{c:imp}`,
  Example 1, Remark 3, lines 36–95): `FirstOrderMethod`,
  `FirstOrderMethod.stageFoComplexity`, `FirstOrderMethod.foComplexity`,
  `FirstOrderMethod.previousPoints`, `IsFirstOrderMethodOn`,
  `IsNaturalFirstOrderMethod`, `gdFirstOrderMethod`,
  `isNaturalFirstOrderMethod_gdFirstOrderMethod`,
  `foComplexity_gdFirstOrderMethod`,
  `not_exists_natural_subquadratic_log`,
  `not_exists_natural_linear_subfourth_power`,
  `impossibility_natural_first_order`.
* `appendix_updated/lowerBound2.tex` (`\label{thm:lowerbound}`, lines 1–260): `hardBaseQuad`,
  `hardCoupledQuad`,
  `hardShiftQuad`, `hardFamily`, `hardRefFamily`,
  `isContinualComponent_hardFamily`,
  `iterates_eq_zero_and_output_eq_zero_stage_one`,
  `iterates_eq_zero_and_output_eq_zero_of_lt`, `card_unqueried_gt_half`,
  `prob_unqueried_gt_half`, `output_coord_one_eq_zero_of_unqueried`,
  `prefixObj_hardFamily_eq`, `prefixMinimizer_hardFamily_eq`,
  `suboptimality_hardFamily_ge_of_coord_one_eq_zero`,
  `exists_hard_instance_of_foComplexity_lt`,
  `eventually_exists_hard_instance_of_isLittleO`.

## Formalization Notes

In `arXiv:2406.04731v1`, `appendix_updated/lowerBound2.tex` (lines 29 and 63–68) selects a stage
`i > 1` with stage query count `∑_{t=1}^{T_i} |Q_i^t| ≤ i / 2`
and asserts that for `k` sampled uniformly from `{1, …, i - 1}`, the event that `f_k` is never
queried during stage `i` holds with probability `> 1 / 2` (or `≥ 1 / 2` in the proof). Because
`{1, …, i - 1}` has cardinality `i - 1` rather than `i`, when `i` is even (for instance `n = 2`,
`i = 2`, and `∑_{t=1}^{T_2} |Q_2^t| = 1 ≤ 2 / 2`), a natural zero-initialized method can query all
or at least half of `{1, …, i - 1}`, making the unqueried probability `0 < 1 / 2`
(`exists_natural_stageFoComplexity_le_half_prob_unqueried_eq_zero`). Replacing the
stage threshold by `< (i - 1) / 2` restores strict probability `> 1 / 2`
(`card_unqueried_gt_half`, `prob_unqueried_gt_half`), and since
`∑_{i=2}^n (i - 1) / 2 = n * (n - 1) / 4`, any method with total FO complexity `< n * (n - 1) / 4`
(hence any `o(n^2)` method) still admits a stage `2 ≤ i ≤ n` satisfying `< (i - 1) / 2`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2406_04731

open Optimization

/-! ### First-order methods, FO complexity, and natural first-order methods -/

section FirstOrderMethods

/-- Data carrier of a (possibly randomized) `n`-stage first-order method on `H` over sample space
`Ω`, recording the initial point, per-stage round counts, per-round query budgets, adaptive query
sets `(q_value, q_index)`, intermediate iterates, and stage outputs. -/
@[ext]
structure FirstOrderMethod (Ω H : Type*) (n : ℕ) where
  /-- Initial point `xHat₀(ω)` prior to stage `1`. -/
  initPoint : Ω → H
  /-- Number of rounds `T_i` executed during stage `i`. -/
  numRounds : ℕ → ℕ
  /-- Deterministic per-round first-order oracle budget at stage `i` and round `t`. -/
  roundBudget : ℕ → ℕ → ℕ
  /-- Finite set of first-order oracle queries `(q_value, q_index)` issued at stage `i`, round `t`,
  and sample `ω` given component gradient oracles `g : Fin n → H → H`. -/
  queries : (Fin n → H → H) → ℕ → ℕ → Ω → Finset (H × Fin n)
  /-- Intermediate iterate `x_i^t(ω)` produced after round `t` of stage `i`. -/
  iterates : (Fin n → H → H) → ℕ → ℕ → Ω → H
  /-- Approximate minimizer `xHat_i(ω)` output at the end of stage `i`. -/
  output : (Fin n → H → H) → ℕ → Ω → H

namespace FirstOrderMethod
variable {Ω H : Type*} {n : ℕ}

/-- Stage-`i` first-order oracle complexity `∑_{t=1}^{T_i} roundBudget i t`. -/
def stageFoComplexity (A : FirstOrderMethod Ω H n) (i : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc 1 (A.numRounds i), A.roundBudget i t
/-- Definitional unfolding of `FirstOrderMethod.stageFoComplexity`. -/
theorem stageFoComplexity_def (A : FirstOrderMethod Ω H n) (i : ℕ) :
    A.stageFoComplexity i = ∑ t ∈ Finset.Icc 1 (A.numRounds i), A.roundBudget i t := rfl
/-- Total `n`-stage first-order oracle complexity `∑_{i=1}^n stageFoComplexity A i`. -/
def foComplexity (A : FirstOrderMethod Ω H n) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, A.stageFoComplexity i
/-- Definitional unfolding of `FirstOrderMethod.foComplexity`. -/
theorem foComplexity_def (A : FirstOrderMethod Ω H n) :
    A.foComplexity = ∑ i ∈ Finset.Icc 1 n, A.stageFoComplexity i := rfl
/-- Set of previously generated points `PP_i^t(ω)` up to stage `i` and round `t`: the union of
`{initPoint ω}`, all iterates from earlier stages `1 ≤ m ≤ i - 1`, and iterates `1 ≤ τ ≤ t` of
stage `i`. -/
def previousPoints (A : FirstOrderMethod Ω H n) (g : Fin n → H → H) (i t : ℕ) (ω : Ω) : Set H :=
  {A.initPoint ω} ∪
    (⋃ m ∈ Finset.Icc 1 (i - 1), ⋃ τ ∈ Finset.Icc 1 (A.numRounds m), {A.iterates g m τ ω}) ∪
    (⋃ τ ∈ Finset.Icc 1 t, {A.iterates g i τ ω})
/-- Definitional unfolding of `FirstOrderMethod.previousPoints`. -/
theorem previousPoints_def (A : FirstOrderMethod Ω H n) (g : Fin n → H → H) (i t : ℕ) (ω : Ω) :
    A.previousPoints g i t ω = {A.initPoint ω} ∪
      (⋃ m ∈ Finset.Icc 1 (i - 1), ⋃ τ ∈ Finset.Icc 1 (A.numRounds m), {A.iterates g m τ ω}) ∪
      (⋃ τ ∈ Finset.Icc 1 t, {A.iterates g i τ ω}) := rfl
@[simp, grind =]
theorem mem_previousPoints_iff {A : FirstOrderMethod Ω H n} {g : Fin n → H → H} {i t : ℕ} {ω : Ω}
    {x : H} :
    x ∈ A.previousPoints g i t ω ↔
      x = A.initPoint ω ∨
        (∃ m, (1 ≤ m ∧ m ≤ i - 1) ∧ ∃ τ, (1 ≤ τ ∧ τ ≤ A.numRounds m) ∧ x = A.iterates g m τ ω) ∨
        (∃ τ, (1 ≤ τ ∧ τ ≤ t) ∧ x = A.iterates g i τ ω) := by
  simp only [previousPoints_def, mem_union, mem_singleton_iff, mem_iUnion, Finset.mem_Icc]; grind
/-- The initial point always belongs to `previousPoints`. -/
theorem initPoint_mem_previousPoints (A : FirstOrderMethod Ω H n) (g : Fin n → H → H)
    (i t : ℕ) (ω : Ω) : A.initPoint ω ∈ A.previousPoints g i t ω :=
  mem_previousPoints_iff.mpr (Or.inl rfl)
/-- Any iterate from an earlier stage `1 ≤ m ≤ i - 1` belongs to `previousPoints A g i t ω`. -/
theorem iterates_mem_previousPoints_of_lt (A : FirstOrderMethod Ω H n) (g : Fin n → H → H)
    {m i τ : ℕ} (t : ℕ) (ω : Ω) (hm₁ : 1 ≤ m) (hmi : m ≤ i - 1) (hτ₁ : 1 ≤ τ)
    (hτ : τ ≤ A.numRounds m) : A.iterates g m τ ω ∈ A.previousPoints g i t ω :=
  mem_previousPoints_iff.mpr (Or.inr (Or.inl ⟨m, ⟨hm₁, hmi⟩, τ, ⟨hτ₁, hτ⟩, rfl⟩))
/-- Any iterate from round `1 ≤ τ ≤ t` of stage `i` belongs to `previousPoints A g i t ω`. -/
theorem iterates_mem_previousPoints_self (A : FirstOrderMethod Ω H n) (g : Fin n → H → H)
    (i : ℕ) {τ t : ℕ} (ω : Ω) (hτ₁ : 1 ≤ τ) (hτt : τ ≤ t) :
    A.iterates g i τ ω ∈ A.previousPoints g i t ω :=
  mem_previousPoints_iff.mpr (Or.inr (Or.inr ⟨τ, ⟨hτ₁, hτt⟩, rfl⟩))
/-- `1`-based prior component indices `k ∈ {1, …, i - 1}` never queried during stage `i` under
oracle family `g` at sample `ω`. -/
def unqueriedStageIndices (A : FirstOrderMethod Ω H n) (g : Fin n → H → H) (i : ℕ) (ω : Ω) :
    Finset ℕ :=
  Finset.Icc 1 (i - 1) \
    (Finset.Icc 1 (A.numRounds i)).biUnion (fun t ↦ (A.queries g i t ω).image (fun q ↦ q.2.1 + 1))
/-- Definitional unfolding of `FirstOrderMethod.unqueriedStageIndices`. -/
theorem unqueriedStageIndices_def (A : FirstOrderMethod Ω H n) (g : Fin n → H → H) (i : ℕ)
    (ω : Ω) :
    A.unqueriedStageIndices g i ω = Finset.Icc 1 (i - 1) \
      (Finset.Icc 1 (A.numRounds i)).biUnion
        (fun t ↦ (A.queries g i t ω).image (fun q ↦ q.2.1 + 1)) := rfl
@[simp, grind =]
theorem mem_unqueriedStageIndices_iff {A : FirstOrderMethod Ω H n} {g : Fin n → H → H} {i : ℕ}
    {ω : Ω} {k : ℕ} :
    k ∈ A.unqueriedStageIndices g i ω ↔
      (1 ≤ k ∧ k ≤ i - 1) ∧
        ∀ t ∈ Finset.Icc 1 (A.numRounds i), ∀ q ∈ A.queries g i t ω, q.2.1 + 1 ≠ k := by
  simp only [unqueriedStageIndices_def, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_biUnion,
    Finset.mem_image]
  grind
end FirstOrderMethod

export FirstOrderMethod (stageFoComplexity foComplexity previousPoints unqueriedStageIndices)

/-- Domain-feasibility, measurability, stage-prefix query-budget, and causal first-order
oracle-locality conditions making `A : FirstOrderMethod Ω H n` a valid continual first-order method
on `D : Set H`. -/
def IsFirstOrderMethodOn {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    (D : Set H) {n : ℕ} (A : FirstOrderMethod Ω H n) : Prop :=
  (∀ ω, A.initPoint ω ∈ D) ∧
    (∀ (g : Fin n → H → H) (i : ℕ), 1 ≤ i → i ≤ n →
      (∀ ω, A.output g i ω ∈ D) ∧ StronglyMeasurable (A.output g i)) ∧
    (∀ (g : Fin n → H → H) (ω : Ω) (i : ℕ), 1 ≤ i → i ≤ n → ∀ t, 1 ≤ t → t ≤ A.numRounds i →
      A.iterates g i t ω ∈ D ∧ (A.queries g i t ω).card ≤ A.roundBudget i t ∧
        ∀ q ∈ A.queries g i t ω, q.1 ∈ D ∧ q.2.1 < i) ∧
    (∀ (g₁ g₂ : Fin n → H → H) (ω : Ω) (i t : ℕ), 1 ≤ i → i ≤ n → 1 ≤ t → t ≤ A.numRounds i →
      (∀ m τ, ((1 ≤ m ∧ m < i ∧ 1 ≤ τ ∧ τ ≤ A.numRounds m) ∨ (m = i ∧ 1 ≤ τ ∧ τ < t)) →
        ∀ q ∈ A.queries g₁ m τ ω, g₁ q.2 q.1 = g₂ q.2 q.1) →
      A.queries g₁ i t ω = A.queries g₂ i t ω) ∧
    (∀ (g₁ g₂ : Fin n → H → H) (ω : Ω) (i t : ℕ), 1 ≤ i → i ≤ n → 1 ≤ t → t ≤ A.numRounds i →
      (∀ m τ, ((1 ≤ m ∧ m < i ∧ 1 ≤ τ ∧ τ ≤ A.numRounds m) ∨ (m = i ∧ 1 ≤ τ ∧ τ ≤ t)) →
        ∀ q ∈ A.queries g₁ m τ ω, g₁ q.2 q.1 = g₂ q.2 q.1) →
      A.iterates g₁ i t ω = A.iterates g₂ i t ω) ∧
    (∀ (g₁ g₂ : Fin n → H → H) (ω : Ω) (i : ℕ), 1 ≤ i → i ≤ n →
      (∀ m τ, 1 ≤ m → m ≤ i → 1 ≤ τ → τ ≤ A.numRounds m →
        ∀ q ∈ A.queries g₁ m τ ω, g₁ q.2 q.1 = g₂ q.2 q.1) →
      A.output g₁ i ω = A.output g₂ i ω)
/-- Definitional unfolding of `IsFirstOrderMethodOn`. -/
theorem isFirstOrderMethodOn_def {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    (D : Set H) {n : ℕ} (A : FirstOrderMethod Ω H n) :
    IsFirstOrderMethodOn D A =
      ((∀ ω, A.initPoint ω ∈ D) ∧
        (∀ (g : Fin n → H → H) (i : ℕ), 1 ≤ i → i ≤ n →
          (∀ ω, A.output g i ω ∈ D) ∧ StronglyMeasurable (A.output g i)) ∧
        (∀ (g : Fin n → H → H) (ω : Ω) (i : ℕ), 1 ≤ i → i ≤ n → ∀ t, 1 ≤ t → t ≤ A.numRounds i →
          A.iterates g i t ω ∈ D ∧ (A.queries g i t ω).card ≤ A.roundBudget i t ∧
            ∀ q ∈ A.queries g i t ω, q.1 ∈ D ∧ q.2.1 < i) ∧
        (∀ (g₁ g₂ : Fin n → H → H) (ω : Ω) (i t : ℕ), 1 ≤ i → i ≤ n → 1 ≤ t → t ≤ A.numRounds i →
          (∀ m τ, ((1 ≤ m ∧ m < i ∧ 1 ≤ τ ∧ τ ≤ A.numRounds m) ∨ (m = i ∧ 1 ≤ τ ∧ τ < t)) →
            ∀ q ∈ A.queries g₁ m τ ω, g₁ q.2 q.1 = g₂ q.2 q.1) →
          A.queries g₁ i t ω = A.queries g₂ i t ω) ∧
        (∀ (g₁ g₂ : Fin n → H → H) (ω : Ω) (i t : ℕ), 1 ≤ i → i ≤ n → 1 ≤ t → t ≤ A.numRounds i →
          (∀ m τ, ((1 ≤ m ∧ m < i ∧ 1 ≤ τ ∧ τ ≤ A.numRounds m) ∨ (m = i ∧ 1 ≤ τ ∧ τ ≤ t)) →
            ∀ q ∈ A.queries g₁ m τ ω, g₁ q.2 q.1 = g₂ q.2 q.1) →
          A.iterates g₁ i t ω = A.iterates g₂ i t ω) ∧
        (∀ (g₁ g₂ : Fin n → H → H) (ω : Ω) (i : ℕ), 1 ≤ i → i ≤ n →
          (∀ m τ, 1 ≤ m → m ≤ i → 1 ≤ τ → τ ≤ A.numRounds m →
            ∀ q ∈ A.queries g₁ m τ ω, g₁ q.2 q.1 = g₂ q.2 q.1) →
          A.output g₁ i ω = A.output g₂ i ω)) := rfl
@[simp, grind =]
theorem isFirstOrderMethodOn_iff {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {D : Set H} {n : ℕ} {A : FirstOrderMethod Ω H n} :
    IsFirstOrderMethodOn D A ↔
      (∀ ω, A.initPoint ω ∈ D) ∧
        (∀ (g : Fin n → H → H) (i : ℕ), 1 ≤ i → i ≤ n →
          (∀ ω, A.output g i ω ∈ D) ∧ StronglyMeasurable (A.output g i)) ∧
        (∀ (g : Fin n → H → H) (ω : Ω) (i : ℕ), 1 ≤ i → i ≤ n → ∀ t, 1 ≤ t → t ≤ A.numRounds i →
          A.iterates g i t ω ∈ D ∧ (A.queries g i t ω).card ≤ A.roundBudget i t ∧
            ∀ q ∈ A.queries g i t ω, q.1 ∈ D ∧ q.2.1 < i) ∧
        (∀ (g₁ g₂ : Fin n → H → H) (ω : Ω) (i t : ℕ), 1 ≤ i → i ≤ n → 1 ≤ t → t ≤ A.numRounds i →
          (∀ m τ, ((1 ≤ m ∧ m < i ∧ 1 ≤ τ ∧ τ ≤ A.numRounds m) ∨ (m = i ∧ 1 ≤ τ ∧ τ < t)) →
            ∀ q ∈ A.queries g₁ m τ ω, g₁ q.2 q.1 = g₂ q.2 q.1) →
          A.queries g₁ i t ω = A.queries g₂ i t ω) ∧
        (∀ (g₁ g₂ : Fin n → H → H) (ω : Ω) (i t : ℕ), 1 ≤ i → i ≤ n → 1 ≤ t → t ≤ A.numRounds i →
          (∀ m τ, ((1 ≤ m ∧ m < i ∧ 1 ≤ τ ∧ τ ≤ A.numRounds m) ∨ (m = i ∧ 1 ≤ τ ∧ τ ≤ t)) →
            ∀ q ∈ A.queries g₁ m τ ω, g₁ q.2 q.1 = g₂ q.2 q.1) →
          A.iterates g₁ i t ω = A.iterates g₂ i t ω) ∧
        (∀ (g₁ g₂ : Fin n → H → H) (ω : Ω) (i : ℕ), 1 ≤ i → i ≤ n →
          (∀ m τ, 1 ≤ m → m ≤ i → 1 ≤ τ → τ ≤ A.numRounds m →
            ∀ q ∈ A.queries g₁ m τ ω, g₁ q.2 q.1 = g₂ q.2 q.1) →
          A.output g₁ i ω = A.output g₂ i ω) := Iff.rfl

namespace IsFirstOrderMethodOn
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
  {D : Set H} {n : ℕ} {A : FirstOrderMethod Ω H n}

/-- Stage-`i` output feasibility `output g i ω ∈ D` for `1 ≤ i ≤ n`. -/
theorem output_mem (hA : IsFirstOrderMethodOn D A) (g : Fin n → H → H) {i : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (ω : Ω) : A.output g i ω ∈ D := (hA.2.1 g i hi hin).1 ω
/-- Strong measurability of `output g i` for `1 ≤ i ≤ n`. -/
theorem stronglyMeasurable_output (hA : IsFirstOrderMethodOn D A) (g : Fin n → H → H) {i : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) : StronglyMeasurable (A.output g i) := (hA.2.1 g i hi hin).2
/-- Borel measurability of `output g i` when `H` carries a Borel space. -/
theorem measurable_output [MeasurableSpace H] [BorelSpace H]
    (hA : IsFirstOrderMethodOn D A) (g : Fin n → H → H) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    Measurable (A.output g i) := (hA.stronglyMeasurable_output g hi hin).measurable
/-- Per-round query cardinality bound `(queries g i t ω).card ≤ roundBudget i t`. -/
theorem card_queries_le_roundBudget (hA : IsFirstOrderMethodOn D A) (g : Fin n → H → H) (ω : Ω)
    {i t : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (ht₁ : 1 ≤ t) (ht : t ≤ A.numRounds i) :
    (A.queries g i t ω).card ≤ A.roundBudget i t := (hA.2.2.1 g ω i hi hin t ht₁ ht).2.1
/-- Causal locality of `queries` wrt oracle values strictly prior to `(i, t)`. -/
theorem queries_congr (hA : IsFirstOrderMethodOn D A) {g₁ g₂ : Fin n → H → H} {ω : Ω} {i t : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) (ht₁ : 1 ≤ t) (ht : t ≤ A.numRounds i)
    (hag : ∀ m τ, ((1 ≤ m ∧ m < i ∧ 1 ≤ τ ∧ τ ≤ A.numRounds m) ∨ (m = i ∧ 1 ≤ τ ∧ τ < t)) →
      ∀ q ∈ A.queries g₁ m τ ω, g₁ q.2 q.1 = g₂ q.2 q.1) :
    A.queries g₁ i t ω = A.queries g₂ i t ω := hA.2.2.2.1 g₁ g₂ ω i t hi hin ht₁ ht hag
/-- Causal locality of `output` wrt oracle values across stages `1..i`. -/
theorem output_congr (hA : IsFirstOrderMethodOn D A) {g₁ g₂ : Fin n → H → H} {ω : Ω} {i : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n)
    (hag : ∀ m τ, 1 ≤ m → m ≤ i → 1 ≤ τ → τ ≤ A.numRounds m →
      ∀ q ∈ A.queries g₁ m τ ω, g₁ q.2 q.1 = g₂ q.2 q.1) :
    A.output g₁ i ω = A.output g₂ i ω := hA.2.2.2.2.2 g₁ g₂ ω i hi hin hag
/-- Realized stage-`i` query count is bounded by `A.stageFoComplexity i`. -/
theorem sum_card_queries_le_stageFoComplexity (hA : IsFirstOrderMethodOn D A)
    (g : Fin n → H → H) (ω : Ω) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∑ t ∈ Finset.Icc 1 (A.numRounds i), (A.queries g i t ω).card ≤ A.stageFoComplexity i :=
  FirstOrderMethod.stageFoComplexity_def A i ▸ Finset.sum_le_sum fun _ ht ↦
    hA.card_queries_le_roundBudget g ω hi hin (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
/-- Realized total query count across stages `1..n` is bounded by `A.foComplexity`. -/
theorem sum_sum_card_queries_le_foComplexity (hA : IsFirstOrderMethodOn D A)
    (g : Fin n → H → H) (ω : Ω) :
    ∑ i ∈ Finset.Icc 1 n, ∑ t ∈ Finset.Icc 1 (A.numRounds i), (A.queries g i t ω).card ≤
      A.foComplexity :=
  FirstOrderMethod.foComplexity_def A ▸ Finset.sum_le_sum fun _ hi ↦
    hA.sum_card_queries_le_stageFoComplexity g ω (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
end IsFirstOrderMethodOn

/-- Natural first-order method on `D : Set H`: a valid first-order method whose queries at round
`t` of stage `i` evaluate `g` only at previously generated points `PP_i^{t-1}`, whose round-`t`
iterate lies in `metricProj D` applied to the linear span of those queried gradients together with
`PP_i^{t-1}`, and whose stage-`i` output lies in `metricProj D` applied to the linear span of
`PP_i^{T_i}`. -/
def IsNaturalFirstOrderMethod {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (D : Set H) {n : ℕ}
    (A : FirstOrderMethod Ω H n) : Prop :=
  IsFirstOrderMethodOn D A ∧
    ∀ (g : Fin n → H → H) (ω : Ω) (i : ℕ), 1 ≤ i → i ≤ n →
      (∀ t, 1 ≤ t → t ≤ A.numRounds i →
        (∀ q ∈ A.queries g i t ω, q.2.1 < i ∧ q.1 ∈ A.previousPoints g i (t - 1) ω) ∧
        A.iterates g i t ω ∈ metricProj D ''
          (Submodule.span ℝ
            ((⋃ q ∈ A.queries g i t ω, {g q.2 q.1}) ∪ A.previousPoints g i (t - 1) ω) : Set H)) ∧
      A.output g i ω ∈
        metricProj D '' (Submodule.span ℝ (A.previousPoints g i (A.numRounds i) ω) : Set H)
/-- Definitional unfolding of `IsNaturalFirstOrderMethod`. -/
theorem isNaturalFirstOrderMethod_def {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (D : Set H) {n : ℕ} (A : FirstOrderMethod Ω H n) :
    IsNaturalFirstOrderMethod D A =
      (IsFirstOrderMethodOn D A ∧
        ∀ (g : Fin n → H → H) (ω : Ω) (i : ℕ), 1 ≤ i → i ≤ n →
          (∀ t, 1 ≤ t → t ≤ A.numRounds i →
            (∀ q ∈ A.queries g i t ω, q.2.1 < i ∧ q.1 ∈ A.previousPoints g i (t - 1) ω) ∧
            A.iterates g i t ω ∈ metricProj D ''
              (Submodule.span ℝ ((⋃ q ∈ A.queries g i t ω, {g q.2 q.1}) ∪
                A.previousPoints g i (t - 1) ω) : Set H)) ∧
          A.output g i ω ∈
            metricProj D '' (Submodule.span ℝ (A.previousPoints g i (A.numRounds i) ω) : Set H)) :=
  rfl
@[simp, grind =]
theorem isNaturalFirstOrderMethod_iff {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {D : Set H} {n : ℕ} {A : FirstOrderMethod Ω H n} :
    IsNaturalFirstOrderMethod D A ↔
      IsFirstOrderMethodOn D A ∧
        ∀ (g : Fin n → H → H) (ω : Ω) (i : ℕ), 1 ≤ i → i ≤ n →
          (∀ t, 1 ≤ t → t ≤ A.numRounds i →
            (∀ q ∈ A.queries g i t ω, q.2.1 < i ∧ q.1 ∈ A.previousPoints g i (t - 1) ω) ∧
            A.iterates g i t ω ∈ metricProj D ''
              (Submodule.span ℝ ((⋃ q ∈ A.queries g i t ω, {g q.2 q.1}) ∪
                A.previousPoints g i (t - 1) ω) : Set H)) ∧
          A.output g i ω ∈
            metricProj D '' (Submodule.span ℝ (A.previousPoints g i (A.numRounds i) ω) : Set H) :=
  Iff.rfl

namespace IsNaturalFirstOrderMethod
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {D : Set H} {n : ℕ} {A : FirstOrderMethod Ω H n}

/-- Underlying `IsFirstOrderMethodOn D A` condition of a natural first-order method. -/
theorem isFirstOrderMethodOn (hA : IsNaturalFirstOrderMethod D A) : IsFirstOrderMethodOn D A :=
  hA.1
/-- If `0 ∈ D`, `A.initPoint ω = 0`, and all component oracles `g ℓ` with `ℓ.1 < m` (`m ≤ n`)
vanish at `0`, then every iterate and output of a natural method `A` through stage `m` equals
`0`. -/
theorem iterates_eq_zero_and_output_eq_zero_of_gradient_zero (hA : IsNaturalFirstOrderMethod D A)
    (h0 : (0 : H) ∈ D) {g : Fin n → H → H} {ω : Ω} (hinit : A.initPoint ω = 0)
    {m : ℕ} (hmn : m ≤ n) (hg0 : ∀ ℓ : Fin n, ℓ.1 < m → g ℓ 0 = 0) :
    (∀ j, 1 ≤ j → j ≤ m → ∀ t, 1 ≤ t → t ≤ A.numRounds j → A.iterates g j t ω = 0) ∧
      (∀ j, 1 ≤ j → j ≤ m → A.output g j ω = 0) := by
  have hiter : ∀ j, 1 ≤ j → j ≤ m → ∀ t, 1 ≤ t → t ≤ A.numRounds j → A.iterates g j t ω = 0 := by
    intro j hj₁ hjm; induction j using Nat.strong_induction_on with
    | ind j ihj =>
      intro t ht₁ htj; induction t using Nat.strong_induction_on with
      | ind t iht =>
        have hpp : A.previousPoints g j (t - 1) ω ⊆ ({0} : Set H) := by
          intro x hx; rw [FirstOrderMethod.mem_previousPoints_iff] at hx
          rcases hx with rfl | ⟨m', ⟨hm'₁, _⟩, τ, ⟨hτ₁, hτm'⟩, rfl⟩ | ⟨τ, ⟨hτ₁, _⟩, rfl⟩
          · exact hinit
          · exact ihj m' (by omega) hm'₁ (by omega) τ hτ₁ hτm'
          · exact iht τ (by omega) hτ₁ (by omega)
        obtain ⟨hq_prev, v, hv_span, hv_eq⟩ := (hA.2 g ω j hj₁ (hjm.trans hmn)).1 t ht₁ htj
        have hsub : ((⋃ q ∈ A.queries g j t ω, {g q.2 q.1}) ∪ A.previousPoints g j (t - 1) ω) ⊆
            ((⊥ : Submodule ℝ H) : Set H) := by
          rintro x (hxq | hxpp)
          · simp only [mem_iUnion, mem_singleton_iff] at hxq
            obtain ⟨q, hq, rfl⟩ := hxq; obtain ⟨hq_lt, hq_mem⟩ := hq_prev q hq
            rw [show q.1 = 0 from hpp hq_mem, SetLike.mem_coe, Submodule.mem_bot]
            exact hg0 q.2 (hq_lt.trans_le hjm)
          · rw [SetLike.mem_coe, Submodule.mem_bot]; exact hpp hxpp
        rw [← hv_eq, (Submodule.mem_bot ℝ).mp (Submodule.span_le.mpr hsub hv_span),
          metricProj_eq_self h0]
  refine ⟨hiter, fun j hj₁ hjm ↦ ?_⟩
  have hpp : A.previousPoints g j (A.numRounds j) ω ⊆ ((⊥ : Submodule ℝ H) : Set H) := by
    intro x hx; rw [FirstOrderMethod.mem_previousPoints_iff] at hx
    rw [SetLike.mem_coe, Submodule.mem_bot]
    rcases hx with rfl | ⟨m', ⟨hm'₁, _⟩, τ, ⟨hτ₁, hτm'⟩, rfl⟩ | ⟨τ, ⟨hτ₁, hτj⟩, rfl⟩
    · exact hinit
    · exact hiter m' hm'₁ (by omega) τ hτ₁ hτm'
    · exact hiter j hj₁ hjm τ hτ₁ hτj
  obtain ⟨v, hv_span, hv_eq⟩ := (hA.2 g ω j hj₁ (hjm.trans hmn)).2
  rw [← hv_eq, (Submodule.mem_bot ℝ).mp (Submodule.span_le.mpr hpp hv_span), metricProj_eq_self h0]
end IsNaturalFirstOrderMethod

/-! ### Canonical example: deterministic continual projected gradient descent -/

section GdExample
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `t`-fold round iterate of stage-`i` projected gradient descent with step size `γ` on oracle
family `g : Fin n → H → H`. -/
noncomputable def gdRoundIter {n : ℕ} (D : Set H) (γ : ℝ) (g : Fin n → H → H) (i : ℕ) :
    ℕ → H → H
  | 0, x => x
  | t + 1, x =>
    let y := gdRoundIter D γ g i t x
    metricProj D (y - (γ * (i : ℝ)⁻¹) • ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i), g j y)
/-- Stage-`i` output of continual projected gradient descent initialized at `x₀` with stage round
counts `T` and step size `γ`. -/
noncomputable def gdStageOut {n : ℕ} (D : Set H) (x₀ : H) (T : ℕ → ℕ) (γ : ℝ)
    (g : Fin n → H → H) : ℕ → H
  | 0 => x₀
  | i + 1 => gdRoundIter D γ g (i + 1) (T (i + 1)) (gdStageOut D x₀ T γ g i)

/-- Deterministic continual projected gradient descent as a `FirstOrderMethod Unit H n`: starting
from `x₀`, each stage `i` initializes `x_i^0 = xHat_{i-1}`, performs `T i` steps
`x_i^t = metricProj D (x_i^{t-1} - (γ / i) • ∑_{j < i} g j x_i^{t-1})` querying all `j < i` at
`x_i^{t-1}`, and outputs `xHat_i = x_i^{T_i}`. -/
noncomputable def gdFirstOrderMethod (n : ℕ) (D : Set H) (x₀ : H) (T : ℕ → ℕ) (γ : ℝ) :
    FirstOrderMethod Unit H n where
  initPoint := fun _ ↦ x₀
  numRounds := T
  roundBudget := fun i _ ↦ i
  queries := fun g i t _ ↦
    let y := gdRoundIter D γ g i (t - 1) (gdStageOut D x₀ T γ g (i - 1))
    (Finset.univ.filter (fun j : Fin n ↦ j.1 < i)).map
      ⟨fun j ↦ (y, j), fun _ _ h ↦ congrArg Prod.snd h⟩
  iterates := fun g i t _ ↦ gdRoundIter D γ g i t (gdStageOut D x₀ T γ g (i - 1))
  output := fun g i _ ↦ gdStageOut D x₀ T γ g i
/-- Definitional unfolding of `gdFirstOrderMethod`. -/
theorem gdFirstOrderMethod_def (n : ℕ) (D : Set H) (x₀ : H) (T : ℕ → ℕ) (γ : ℝ) :
    gdFirstOrderMethod n D x₀ T γ =
      { initPoint := fun _ ↦ x₀, numRounds := T, roundBudget := fun i _ ↦ i
        queries := fun g i t _ ↦
          let y := gdRoundIter D γ g i (t - 1) (gdStageOut D x₀ T γ g (i - 1))
          (Finset.univ.filter (fun j : Fin n ↦ j.1 < i)).map
            ⟨fun j ↦ (y, j), fun _ _ h ↦ congrArg Prod.snd h⟩
        iterates := fun g i t _ ↦ gdRoundIter D γ g i t (gdStageOut D x₀ T γ g (i - 1))
        output := fun g i _ ↦ gdStageOut D x₀ T γ g i } := rfl
@[simp, grind =]
theorem gdFirstOrderMethod_initPoint (n : ℕ) (D : Set H) (x₀ : H) (T : ℕ → ℕ) (γ : ℝ)
    (ω : Unit) : (gdFirstOrderMethod n D x₀ T γ).initPoint ω = x₀ := rfl
@[simp, grind =]
theorem gdFirstOrderMethod_numRounds (n : ℕ) (D : Set H) (x₀ : H) (T : ℕ → ℕ) (γ : ℝ)
    (i : ℕ) : (gdFirstOrderMethod n D x₀ T γ).numRounds i = T i := rfl
@[simp, grind =]
theorem stageFoComplexity_gdFirstOrderMethod (n : ℕ) (D : Set H) (x₀ : H) (T : ℕ → ℕ) (γ : ℝ)
    (i : ℕ) : (gdFirstOrderMethod n D x₀ T γ).stageFoComplexity i = i * T i := by
  simp [FirstOrderMethod.stageFoComplexity_def, gdFirstOrderMethod_def, Nat.mul_comm]
/-- The total FO complexity of `gdFirstOrderMethod n D x₀ T γ` equals `∑_{i=1}^n i * T i`. -/
@[simp, grind =]
theorem foComplexity_gdFirstOrderMethod (n : ℕ) (D : Set H) (x₀ : H) (T : ℕ → ℕ) (γ : ℝ) :
    (gdFirstOrderMethod n D x₀ T γ).foComplexity = ∑ i ∈ Finset.Icc 1 n, i * T i := by
  simp [FirstOrderMethod.foComplexity_def]

private lemma gdRoundIter_mem {n : ℕ} {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    (γ : ℝ) (g : Fin n → H → H) (i t : ℕ) {x : H} (hx : x ∈ D) :
    gdRoundIter D γ g i t x ∈ D := by
  induction t with | zero => exact hx | succ _ _ => exact metricProj_mem ⟨x, hx⟩ hD_closed hD_conv _
private lemma gdStageOut_mem {n : ℕ} {D : Set H} (hD_closed : IsClosed D) (hD_conv : Convex ℝ D)
    {x₀ : H} (hx₀ : x₀ ∈ D) (T : ℕ → ℕ) (γ : ℝ) (g : Fin n → H → H) (i : ℕ) :
    gdStageOut D x₀ T γ g i ∈ D := by
  induction i with
  | zero => exact hx₀
  | succ i ih => exact gdRoundIter_mem hD_closed hD_conv γ g (i + 1) (T (i + 1)) ih
private lemma gdStageOut_mem_previousPoints {n : ℕ} (D : Set H) (x₀ : H) (T : ℕ → ℕ) (γ : ℝ)
    (g : Fin n → H → H) {m i : ℕ} (hmi : m ≤ i - 1) (t : ℕ) :
    gdStageOut D x₀ T γ g m ∈ (gdFirstOrderMethod n D x₀ T γ).previousPoints g i t () := by
  induction m with
  | zero => exact FirstOrderMethod.initPoint_mem_previousPoints _ g i t ()
  | succ m ih =>
    rcases Nat.eq_zero_or_pos (T (m + 1)) with hT0 | hTpos
    · simp only [gdStageOut, hT0, gdRoundIter]; exact ih (by omega)
    · exact FirstOrderMethod.iterates_mem_previousPoints_of_lt
        (gdFirstOrderMethod n D x₀ T γ) g t () (by omega) hmi hTpos le_rfl
private lemma gdRoundIter_prev_mem_previousPoints {n : ℕ} (D : Set H) (x₀ : H) (T : ℕ → ℕ)
    (γ : ℝ) (g : Fin n → H → H) (i : ℕ) {t : ℕ} (ht₁ : 1 ≤ t) :
    gdRoundIter D γ g i (t - 1) (gdStageOut D x₀ T γ g (i - 1)) ∈
      (gdFirstOrderMethod n D x₀ T γ).previousPoints g i (t - 1) () := by
  rcases eq_or_lt_of_le ht₁ with rfl | _
  · exact gdStageOut_mem_previousPoints D x₀ T γ g le_rfl 0
  · exact FirstOrderMethod.iterates_mem_previousPoints_self
      (gdFirstOrderMethod n D x₀ T γ) g i () (by omega) le_rfl
private lemma gdRoundIter_congr {n : ℕ} (D : Set H) (x₀ : H) (T : ℕ → ℕ) (γ : ℝ)
    {g₁ g₂ : Fin n → H → H} {i t : ℕ}
    (hx : gdStageOut D x₀ T γ g₁ (i - 1) = gdStageOut D x₀ T γ g₂ (i - 1))
    (hag : ∀ τ, 1 ≤ τ → τ ≤ t →
      ∀ q ∈ (gdFirstOrderMethod n D x₀ T γ).queries g₁ i τ (), g₁ q.2 q.1 = g₂ q.2 q.1) :
    gdRoundIter D γ g₁ i t (gdStageOut D x₀ T γ g₁ (i - 1)) =
      gdRoundIter D γ g₂ i t (gdStageOut D x₀ T γ g₂ (i - 1)) := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    have ih' := ih (fun τ hτ₁ hτ ↦ hag τ hτ₁ (by omega))
    simp only [gdRoundIter]; rw [ih']; congr 2; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hmem : (gdRoundIter D γ g₁ i t (gdStageOut D x₀ T γ g₁ (i - 1)), j) ∈
        (gdFirstOrderMethod n D x₀ T γ).queries g₁ i (t + 1) () := by
      simp only [gdFirstOrderMethod_def, Nat.add_sub_cancel, Finset.mem_map]; exact ⟨j, hj, rfl⟩
    simpa [ih'] using hag (t + 1) (by omega) le_rfl _ hmem
private lemma gdStageOut_congr {n : ℕ} (D : Set H) (x₀ : H) (T : ℕ → ℕ) (γ : ℝ)
    {g₁ g₂ : Fin n → H → H} (m : ℕ)
    (hag : ∀ m' τ, 1 ≤ m' → m' ≤ m → 1 ≤ τ → τ ≤ T m' →
      ∀ q ∈ (gdFirstOrderMethod n D x₀ T γ).queries g₁ m' τ (), g₁ q.2 q.1 = g₂ q.2 q.1) :
    gdStageOut D x₀ T γ g₁ m = gdStageOut D x₀ T γ g₂ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact gdRoundIter_congr D x₀ T γ (i := m + 1) (t := T (m + 1))
      (ih fun m' τ hm'₁ hm' hτ₁ hτ ↦ hag m' τ hm'₁ (by omega) hτ₁ hτ)
      (fun τ hτ₁ hτ ↦ hag (m + 1) τ (by omega) le_rfl hτ₁ hτ)

/-- Deterministic continual projected gradient descent `gdFirstOrderMethod n D x₀ T γ` is a
natural first-order method on any closed convex set `D` containing `x₀`. -/
theorem isNaturalFirstOrderMethod_gdFirstOrderMethod (n : ℕ) {D : Set H}
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) {x₀ : H} (hx₀ : x₀ ∈ D)
    (T : ℕ → ℕ) (γ : ℝ) :
    IsNaturalFirstOrderMethod D (gdFirstOrderMethod n D x₀ T γ) := by
  let A := gdFirstOrderMethod n D x₀ T γ
  have hvalid : IsFirstOrderMethodOn D A := by
    refine ⟨fun _ ↦ hx₀,
      fun g i _ _ ↦
        ⟨fun _ ↦ gdStageOut_mem hD_closed hD_conv hx₀ T γ g i, stronglyMeasurable_const⟩,
      fun g _ i _ _ t _ _ ↦ ⟨gdRoundIter_mem hD_closed hD_conv γ g i t
          (gdStageOut_mem hD_closed hD_conv hx₀ T γ g (i - 1)), ?_, ?_⟩,
      fun g₁ g₂ ω i t _ _ _ _ hag ↦ ?_, fun g₁ g₂ ω i t _ _ _ _ hag ↦ ?_,
      fun g₁ g₂ ω i _ _ hag ↦ ?_⟩
    · simp only [A, gdFirstOrderMethod_def, Finset.card_map]
      exact (Finset.card_le_card_of_injOn Fin.val
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range i)
    · intro q hq
      simp only [A, gdFirstOrderMethod_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      exact ⟨gdRoundIter_mem hD_closed hD_conv γ g i (t - 1)
        (gdStageOut_mem hD_closed hD_conv hx₀ T γ g (i - 1)), hj⟩
    · cases ω
      have hy := gdRoundIter_congr D x₀ T γ (i := i) (t := t - 1)
        (gdStageOut_congr D x₀ T γ (i - 1) fun m' τ hm'₁ hm' hτ₁ hτ ↦
          hag m' τ (Or.inl ⟨hm'₁, by omega, hτ₁, hτ⟩))
        (fun τ hτ₁ hτ ↦ hag i τ (Or.inr ⟨rfl, hτ₁, by omega⟩))
      simp only [A, gdFirstOrderMethod_def]; rw [hy]
    · cases ω
      exact gdRoundIter_congr D x₀ T γ
        (gdStageOut_congr D x₀ T γ (i - 1) fun m' τ hm'₁ hm' hτ₁ hτ ↦
          hag m' τ (Or.inl ⟨hm'₁, by omega, hτ₁, hτ⟩))
        (fun τ hτ₁ hτ ↦ hag i τ (Or.inr ⟨rfl, hτ₁, by omega⟩))
    · cases ω; exact gdStageOut_congr D x₀ T γ i hag
  refine ⟨hvalid, fun g ω i hi hin ↦ ⟨fun t ht₁ _ ↦ ⟨?_, ?_⟩, ?_⟩⟩
  · intro q hq; cases ω
    simp only [gdFirstOrderMethod_def, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    exact ⟨hj, gdRoundIter_prev_mem_previousPoints D x₀ T γ g i ht₁⟩
  · cases ω
    let y := gdRoundIter D γ g i (t - 1) (gdStageOut D x₀ T γ g (i - 1))
    let S := Finset.univ.filter (fun j : Fin n ↦ j.1 < i)
    have hiter_eq : A.iterates g i t () =
        metricProj D (y - (γ * (i : ℝ)⁻¹) • ∑ j ∈ S, g j y) := by
      cases t with | zero => omega | succ _ => rfl
    rw [hiter_eq]
    refine ⟨y - (γ * (i : ℝ)⁻¹) • ∑ j ∈ S, g j y, Submodule.sub_mem _
      (Submodule.subset_span (Or.inr (gdRoundIter_prev_mem_previousPoints D x₀ T γ g i ht₁)))
      (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦ Submodule.subset_span (Or.inl ?_))),
      rfl⟩
    simp only [mem_iUnion, mem_singleton_iff]
    exact ⟨(y, j), by simp only [gdFirstOrderMethod_def, Finset.mem_map]; exact ⟨j, hj, rfl⟩, rfl⟩
  · cases ω
    have hout_mem : A.output g i () ∈ A.previousPoints g i (A.numRounds i) () := by
      rcases Nat.eq_zero_or_pos (T i) with hT0 | hTpos
      · have heq : A.output g i () = gdStageOut D x₀ T γ g (i - 1) := by
          cases i with
          | zero => omega
          | succ i' =>
            change gdStageOut D x₀ T γ g (i' + 1) = gdStageOut D x₀ T γ g i'
            simp [gdStageOut, hT0, gdRoundIter]
        rw [heq]; exact gdStageOut_mem_previousPoints D x₀ T γ g le_rfl (A.numRounds i)
      · have heq : A.output g i () = A.iterates g i (T i) () := by
          cases i with | zero => omega | succ _ => rfl
        rw [heq]; exact FirstOrderMethod.iterates_mem_previousPoints_self A g i () hTpos le_rfl
    exact ⟨A.output g i (), Submodule.subset_span hout_mem,
      metricProj_eq_self (hvalid.output_mem g hi hin ())⟩
end GdExample
end FirstOrderMethods

/-! ### Coordinate projection on `unitHypercube` and the 2D hard quadratic family -/

section HardQuadraticFamily

/-- Metric projection onto `unitHypercube d` preserves any zero coordinate: if `x l = 0`, then
`metricProj (unitHypercube d) x l = 0`. -/
theorem metricProj_unitHypercube_coord_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {l : Fin d}
    (hx : x l = 0) : metricProj (unitHypercube d) x l = 0 := by
  rw [unitHypercube_eq_productSet,
    metricProj_productSet (fun _ ↦ ⟨0, by norm_num⟩) (fun _ ↦ isClosed_Icc)
      (fun _ ↦ convex_Icc (-1 : ℝ) 1),
    hx, metricProj_eq_self (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]

/-- Base isotropic quadratic `x ↦ (x 0)^2 + (x 1)^2` on `EuclideanSpace ℝ (Fin 2)`. -/
def hardBaseQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ 2 + (x 1) ^ 2
/-- Definitional unfolding of `hardBaseQuad`. -/
theorem hardBaseQuad_def (x : EuclideanSpace ℝ (Fin 2)) :
    hardBaseQuad x = (x 0) ^ 2 + (x 1) ^ 2 := rfl
/-- Coupled quadratic `x ↦ (x 0)^2 + (x 1)^2 + (x 0 - x 1)^2` on `EuclideanSpace ℝ (Fin 2)`. -/
def hardCoupledQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2
/-- Definitional unfolding of `hardCoupledQuad`. -/
theorem hardCoupledQuad_def (x : EuclideanSpace ℝ (Fin 2)) :
    hardCoupledQuad x = (x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 := rfl
/-- Shifted quadratic `x ↦ (x 0 - 1)^2 + (x 0)^2 + (x 1)^2` on `EuclideanSpace ℝ (Fin 2)`. -/
def hardShiftQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 - 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2
/-- Definitional unfolding of `hardShiftQuad`. -/
theorem hardShiftQuad_def (x : EuclideanSpace ℝ (Fin 2)) :
    hardShiftQuad x = (x 0 - 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := rfl

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
private lemma inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
private lemma hardBaseQuad_eq_ridgeLoss :
    hardBaseQuad = ridgeLoss (0 : EuclideanSpace ℝ (Fin 2)) 0 1 := by
  ext x; rw [hardBaseQuad_def, ridgeLoss_def, inner_zero_left, sub_zero, zero_pow two_ne_zero,
    zero_add, one_mul, norm_sq_fin2]
private lemma hardCoupledQuad_eq_ridgeLoss :
    hardCoupledQuad = ridgeLoss (WithLp.toLp 2 ![(1 : ℝ), -1]) 0 1 := by
  ext x; rw [hardCoupledQuad_def, ridgeLoss_def, inner_fin2_eq, norm_sq_fin2]
  change (x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 =
    (1 * x 0 + (-1) * x 1 - 0) ^ 2 + 1 * ((x 0) ^ 2 + (x 1) ^ 2); ring
private lemma hardShiftQuad_eq_ridgeLoss :
    hardShiftQuad = ridgeLoss (WithLp.toLp 2 ![(1 : ℝ), 0]) 1 1 := by
  ext x; rw [hardShiftQuad_def, ridgeLoss_def, inner_fin2_eq, norm_sq_fin2]
  change (x 0 - 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 =
    (1 * x 0 + 0 * x 1 - 1) ^ 2 + 1 * ((x 0) ^ 2 + (x 1) ^ 2); ring

/-- Closed-form gradient of `hardBaseQuad`: `gradient hardBaseQuad x = 2 • x`. -/
theorem gradient_hardBaseQuad (x : EuclideanSpace ℝ (Fin 2)) :
    gradient hardBaseQuad x = (2 : ℝ) • x := by
  rw [hardBaseQuad_eq_ridgeLoss, gradient_ridgeLoss]; simp
/-- Closed-form coordinates of `gradient hardCoupledQuad x`. -/
theorem gradient_hardCoupledQuad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    gradient hardCoupledQuad x 0 = 2 * (2 * x 0 - x 1) ∧
      gradient hardCoupledQuad x 1 = 2 * (2 * x 1 - x 0) := by
  rw [hardCoupledQuad_eq_ridgeLoss, gradient_ridgeLoss, inner_fin2_eq]
  exact ⟨by change (2 * (1 * x 0 + (-1) * x 1 - 0)) * 1 + (2 * 1) * x 0 = _; ring,
    by change (2 * (1 * x 0 + (-1) * x 1 - 0)) * (-1) + (2 * 1) * x 1 = _; ring⟩
/-- Closed-form coordinates of `gradient hardShiftQuad x`. -/
theorem gradient_hardShiftQuad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    gradient hardShiftQuad x 0 = 2 * (2 * x 0 - 1) ∧
      gradient hardShiftQuad x 1 = 2 * x 1 := by
  rw [hardShiftQuad_eq_ridgeLoss, gradient_ridgeLoss, inner_fin2_eq]
  exact ⟨by change (2 * (1 * x 0 + 0 * x 1 - 1)) * 1 + (2 * 1) * x 0 = _; ring,
    by change (2 * (1 * x 0 + 0 * x 1 - 1)) * 0 + (2 * 1) * x 1 = _; ring⟩

private lemma isContinualComponent_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {D : Set H} {μ₁ μ₂ L₁ L₂ G₁ G₂ : ℝ} {f : H → ℝ}
    (hf : IsContinualComponent D μ₁ L₁ G₁ f) (hμ : μ₁ = μ₂) (hL : L₁ ≤ L₂) (hG : G₁ ≤ G₂) :
    IsContinualComponent D μ₂ L₂ G₂ f := by
  subst hμ
  exact ⟨hf.mu_pos, hf.smooth_nonneg.trans hL, hf.lip_nonneg.trans hG, hf.differentiable,
    hf.strongConvexOn,
    fun _ hx _ hy ↦ (hf.norm_gradient_sub_le hx hy).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _)),
    fun _ hx ↦ (hf.norm_gradient_le hx).trans hG⟩

/-- `hardBaseQuad` is `(2, 6, 6 * √2)`-regular on `unitHypercube 2`. -/
theorem isContinualComponent_hardBaseQuad :
    IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) hardBaseQuad := by
  rw [hardBaseQuad_eq_ridgeLoss]
  refine isContinualComponent_mono
    (isContinualComponent_unitHypercube_ridgeLoss 2 (0 : EuclideanSpace ℝ (Fin 2)) 0 one_pos)
    (by norm_num) (by norm_num [norm_zero]) ?_
  rw [norm_zero, Nat.cast_ofNat]; linarith [Real.sqrt_nonneg 2]
/-- `hardCoupledQuad` is `(2, 6, 6 * √2)`-regular on `unitHypercube 2`. -/
theorem isContinualComponent_hardCoupledQuad :
    IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) hardCoupledQuad := by
  rw [hardCoupledQuad_eq_ridgeLoss]
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  have ha_sq : ‖a‖ ^ 2 = 2 := by rw [norm_sq_fin2]; change (1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 = 2; norm_num
  have ha_norm : ‖a‖ = Real.sqrt 2 := by rw [← Real.sqrt_sq (norm_nonneg a), ha_sq]
  refine isContinualComponent_mono (isContinualComponent_unitHypercube_ridgeLoss 2 a 0 one_pos)
    (by norm_num) (by linarith) ?_
  rw [ha_norm, Nat.cast_ofNat, abs_zero, add_zero, Real.mul_self_sqrt zero_le_two]
  linarith [Real.sqrt_nonneg 2]
/-- `hardShiftQuad` is `(2, 6, 6 * √2)`-regular on `unitHypercube 2`. -/
theorem isContinualComponent_hardShiftQuad :
    IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) hardShiftQuad := by
  rw [hardShiftQuad_eq_ridgeLoss]
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  have ha_sq : ‖a‖ ^ 2 = 1 := by rw [norm_sq_fin2]; change (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1; norm_num
  have ha_norm : ‖a‖ = 1 := by
    have h1 := Real.sqrt_sq (norm_nonneg a); rw [ha_sq, Real.sqrt_one] at h1; exact h1.symm
  refine isContinualComponent_mono (isContinualComponent_unitHypercube_ridgeLoss 2 a 1 one_pos)
    (by norm_num) (by linarith) ?_
  rw [ha_norm, Nat.cast_ofNat, abs_one]
  have h12 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- Hard 2D quadratic family parameterized by target stage `i` and hidden coupled index `k`
(`1`-based): component `ℓ : Fin n` (`1`-based index `ℓ.1 + 1`) equals `hardShiftQuad` at `i`,
`hardCoupledQuad` at `k` (when `k ≠ i`), and `hardBaseQuad` elsewhere. -/
def hardFamily {n : ℕ} (i k : ℕ) (ℓ : Fin n) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  if ℓ.1 + 1 = i then hardShiftQuad else if ℓ.1 + 1 = k then hardCoupledQuad else hardBaseQuad
/-- Definitional unfolding of `hardFamily`. -/
theorem hardFamily_def {n : ℕ} (i k : ℕ) (ℓ : Fin n) :
    hardFamily i k ℓ =
      if ℓ.1 + 1 = i then hardShiftQuad
      else if ℓ.1 + 1 = k then hardCoupledQuad else hardBaseQuad := rfl
@[simp, grind =]
theorem hardFamily_of_eq_stage {n : ℕ} {i : ℕ} (k : ℕ) {ℓ : Fin n} (hℓ : ℓ.1 + 1 = i) :
    hardFamily i k ℓ = hardShiftQuad := by simp [hardFamily_def, hℓ]
@[simp, grind =]
theorem hardFamily_of_eq_coupled {n : ℕ} {i k : ℕ} {ℓ : Fin n} (hki : k ≠ i) (hℓ : ℓ.1 + 1 = k) :
    hardFamily i k ℓ = hardCoupledQuad := by simp [hardFamily_def, hℓ, hki]
@[simp, grind =]
theorem hardFamily_of_ne {n : ℕ} {i k : ℕ} {ℓ : Fin n} (hℓi : ℓ.1 + 1 ≠ i) (hℓk : ℓ.1 + 1 ≠ k) :
    hardFamily i k ℓ = hardBaseQuad := by simp [hardFamily_def, hℓi, hℓk]
/-- Reference hard quadratic family with `k = 0` (so no `1`-based index `ℓ.1 + 1` matches `k`),
used to couple unqueried indices via causal oracle locality. -/
def hardRefFamily {n : ℕ} (i : ℕ) (ℓ : Fin n) : EuclideanSpace ℝ (Fin 2) → ℝ := hardFamily i 0 ℓ
/-- Definitional unfolding of `hardRefFamily`. -/
theorem hardRefFamily_def {n : ℕ} (i : ℕ) (ℓ : Fin n) : hardRefFamily i ℓ = hardFamily i 0 ℓ := rfl
/-- Every component `hardFamily i k ℓ` is `2`-strongly convex, `6`-smooth, and
`(6 * √2)`-Lipschitz on `unitHypercube 2`. -/
theorem isContinualComponent_hardFamily {n : ℕ} (i k : ℕ) (ℓ : Fin n) :
    IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (hardFamily i k ℓ) := by
  rw [hardFamily_def]; split_ifs
  · exact isContinualComponent_hardShiftQuad
  · exact isContinualComponent_hardCoupledQuad
  · exact isContinualComponent_hardBaseQuad
/-- Every component `hardRefFamily i ℓ` is `2`-strongly convex, `6`-smooth, and
`(6 * √2)`-Lipschitz on `unitHypercube 2`. -/
theorem isContinualComponent_hardRefFamily {n : ℕ} (i : ℕ) (ℓ : Fin n) :
    IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (hardRefFamily i ℓ) :=
  isContinualComponent_hardFamily i 0 ℓ
end HardQuadraticFamily

/-! ### Zero-stay, unqueried-index coupling, coordinate vanishing, and errata witness -/

section HardFamilyDynamics

private lemma gradient_hardFamily_zero_of_lt {n i k : ℕ} {ℓ : Fin n} (hℓ : ℓ.1 + 1 < i) :
    gradient (hardFamily i k ℓ) 0 = 0 := by
  rw [hardFamily_def, ite_eq_right (by omega : ¬(ℓ.1 + 1 = i))]
  split_ifs
  · ext c; have hc := gradient_hardCoupledQuad_apply 0
    fin_cases c
    · simpa using hc.1
    · simpa using hc.2
  · rw [gradient_hardBaseQuad, smul_zero]

private lemma gradient_hardFamily_coord_one_zero {n i k : ℕ} {ℓ : Fin n} (hℓk : ℓ.1 + 1 ≠ k)
    {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 = 0) :
    gradient (hardFamily i k ℓ) x 1 = 0 := by
  rw [hardFamily_def, ite_eq_right hℓk]; split_ifs
  · rw [(gradient_hardShiftQuad_apply x).2, hx1, mul_zero]
  · rw [gradient_hardBaseQuad, PiLp.smul_apply, smul_eq_mul, hx1, mul_zero]

/-- On `hardFamily i k` with `2 ≤ i ≤ n`, any zero-initialized natural first-order method on
`unitHypercube 2` stays identically at `0` across all rounds and outputs of stages
`1 ≤ j ≤ i - 1`. -/
theorem iterates_eq_zero_and_output_eq_zero_of_lt {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : FirstOrderMethod Ω (EuclideanSpace ℝ (Fin 2)) n}
    (hA : IsNaturalFirstOrderMethod (unitHypercube 2) A) {ω : Ω} (hinit : A.initPoint ω = 0)
    {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (k : ℕ) {j : ℕ} (hj₁ : 1 ≤ j) (hji : j ≤ i - 1) :
    A.output (fun ℓ ↦ gradient (hardFamily i k ℓ)) j ω = 0 ∧
      ∀ t, 1 ≤ t → t ≤ A.numRounds j →
        A.iterates (fun ℓ ↦ gradient (hardFamily i k ℓ)) j t ω = 0 := by
  have h := hA.iterates_eq_zero_and_output_eq_zero_of_gradient_zero (zero_mem_unitHypercube 2)
    hinit (m := i - 1) (by omega) (g := fun ℓ ↦ gradient (hardFamily i k ℓ))
    (fun ℓ hℓ ↦ gradient_hardFamily_zero_of_lt (by omega))
  exact ⟨h.2 j hj₁ hji, h.1 j hj₁ hji⟩

/-- Stage-`1` specialization: on `hardFamily i k` with `2 ≤ i ≤ n`, all stage-`1` iterates and the
stage-`1` output of a zero-initialized natural method on `unitHypercube 2` vanish. -/
theorem iterates_eq_zero_and_output_eq_zero_stage_one {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : FirstOrderMethod Ω (EuclideanSpace ℝ (Fin 2)) n}
    (hA : IsNaturalFirstOrderMethod (unitHypercube 2) A) {ω : Ω} (hinit : A.initPoint ω = 0)
    {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (k : ℕ) :
    A.output (fun ℓ ↦ gradient (hardFamily i k ℓ)) 1 ω = 0 ∧
      ∀ t, 1 ≤ t → t ≤ A.numRounds 1 →
        A.iterates (fun ℓ ↦ gradient (hardFamily i k ℓ)) 1 t ω = 0 :=
  iterates_eq_zero_and_output_eq_zero_of_lt hA hinit hi hin k le_rfl (by omega)

private lemma ref_queries_and_output_eq_of_unqueried {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : FirstOrderMethod Ω (EuclideanSpace ℝ (Fin 2)) n}
    (hA : IsNaturalFirstOrderMethod (unitHypercube 2) A) {ω : Ω} (hinit : A.initPoint ω = 0)
    {i k : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (hunq : ∀ t ∈ Finset.Icc 1 (A.numRounds i),
      ∀ q ∈ A.queries (fun ℓ ↦ gradient (hardRefFamily i ℓ)) i t ω, q.2.1 + 1 ≠ k) :
    (∀ t ∈ Finset.Icc 1 (A.numRounds i),
      A.queries (fun ℓ ↦ gradient (hardFamily i k ℓ)) i t ω =
        A.queries (fun ℓ ↦ gradient (hardRefFamily i ℓ)) i t ω) ∧
      A.output (fun ℓ ↦ gradient (hardFamily i k ℓ)) i ω =
        A.output (fun ℓ ↦ gradient (hardRefFamily i ℓ)) i ω := by
  let gRef := fun ℓ : Fin n ↦ gradient (hardRefFamily i ℓ)
  let gk := fun ℓ : Fin n ↦ gradient (hardFamily i k ℓ)
  have hag : ∀ m τ, 1 ≤ m → m ≤ i → 1 ≤ τ → τ ≤ A.numRounds m →
      ∀ q ∈ A.queries gRef m τ ω, gRef q.2 q.1 = gk q.2 q.1 := by
    intro m τ hm₁ hmi hτ₁ hτm q hq
    rcases lt_or_eq_of_le hmi with hmlt | hmeq
    · obtain ⟨hq_lt, hq_pp⟩ := (hA.2 gRef ω m hm₁ (hmi.trans hin)).1 τ hτ₁ hτm |>.1 q hq
      have hq0 : q.1 = 0 := by
        rw [FirstOrderMethod.mem_previousPoints_iff] at hq_pp
        rcases hq_pp with hq_init | ⟨m', ⟨hm'₁, _⟩, τ', ⟨hτ'₁, hτ'm'⟩, hq_it⟩ |
            ⟨τ', ⟨hτ'₁, _⟩, hq_it⟩
        · rw [hq_init, hinit]
        · rw [hq_it]; exact (iterates_eq_zero_and_output_eq_zero_of_lt hA hinit hi hin 0 hm'₁
            (by omega)).2 τ' hτ'₁ hτ'm'
        · rw [hq_it]; exact (iterates_eq_zero_and_output_eq_zero_of_lt hA hinit hi hin 0 hm₁
            (by omega)).2 τ' hτ'₁ (by omega)
      rw [hq0]; dsimp only [gRef, gk, hardRefFamily_def]
      rw [gradient_hardFamily_zero_of_lt (by omega), gradient_hardFamily_zero_of_lt (by omega)]
    · rw [hmeq] at hq hτm
      have hnek : q.2.1 + 1 ≠ k := hunq τ (Finset.mem_Icc.mpr ⟨hτ₁, hτm⟩) q hq
      have hf_eq : hardRefFamily i q.2 = hardFamily i k q.2 := by
        simp [hardRefFamily_def, hardFamily_def, hnek]
      dsimp only [gRef, gk]; rw [hf_eq]
  refine ⟨fun t ht ↦ (hA.isFirstOrderMethodOn.queries_congr (by omega) hin
    (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 fun m τ hmt ↦ ?_).symm,
    (hA.isFirstOrderMethodOn.output_congr (by omega) hin hag).symm⟩
  rcases hmt with ⟨hm₁, hmlt, hτ₁, hτm⟩ | ⟨hmeq, hτ₁, hτlt⟩
  · exact hag m τ hm₁ hmlt.le hτ₁ hτm
  · rw [hmeq]; exact hag i τ (by omega) le_rfl hτ₁ (hτlt.le.trans (Finset.mem_Icc.mp ht).2)

/-- Under the stage query bound `(A.stageFoComplexity i : ℝ) < ((i : ℝ) - 1) / 2` (`2 ≤ i ≤ n`),
`A.unqueriedStageIndices` on the reference run `hardRefFamily i` has cardinality strictly exceeding
`((i : ℝ) - 1) / 2`, and for every `k` in that set causal locality identifies both the stage-`i`
query sets and the stage-`i` output of `hardFamily i k` with those of `hardRefFamily i`. -/
theorem card_unqueried_gt_half {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : FirstOrderMethod Ω (EuclideanSpace ℝ (Fin 2)) n}
    (hA : IsNaturalFirstOrderMethod (unitHypercube 2) A) {ω : Ω} (hinit : A.initPoint ω = 0)
    {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (hfo : (A.stageFoComplexity i : ℝ) < ((i : ℝ) - 1) / 2) :
    let gRef := fun ℓ : Fin n ↦ gradient (hardRefFamily i ℓ)
    ((i : ℝ) - 1) / 2 < ((A.unqueriedStageIndices gRef i ω).card : ℝ) ∧
      ∀ k ∈ A.unqueriedStageIndices gRef i ω,
        (∀ t ∈ Finset.Icc 1 (A.numRounds i),
          A.queries (fun ℓ ↦ gradient (hardFamily i k ℓ)) i t ω = A.queries gRef i t ω) ∧
          A.output (fun ℓ ↦ gradient (hardFamily i k ℓ)) i ω = A.output gRef i ω := by
  intro gRef
  let qIdx := (Finset.Icc 1 (A.numRounds i)).biUnion
    (fun t ↦ (A.queries gRef i t ω).image (fun q ↦ q.2.1 + 1))
  have hsub : Finset.Icc 1 (i - 1) ⊆ A.unqueriedStageIndices gRef i ω ∪ qIdx := fun k hk ↦ by
    by_cases hkq : k ∈ qIdx
    · exact Finset.mem_union_right _ hkq
    · exact Finset.mem_union_left _
        (FirstOrderMethod.unqueriedStageIndices_def A gRef i ω ▸ Finset.mem_sdiff.mpr ⟨hk, hkq⟩)
  have hcard_qIdx : qIdx.card ≤ A.stageFoComplexity i :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans
      (hA.isFirstOrderMethodOn.sum_card_queries_le_stageFoComplexity gRef ω (by omega) hin)
  have hnat : i - 1 ≤ (A.unqueriedStageIndices gRef i ω).card + A.stageFoComplexity i :=
    (by simp : i - 1 = (Finset.Icc 1 (i - 1)).card).trans_le <|
      (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left hcard_qIdx _)
  have hreal : (i : ℝ) - 1 ≤
      ((A.unqueriedStageIndices gRef i ω).card : ℝ) + (A.stageFoComplexity i : ℝ) := by
    have hcast : ((i - 1 : ℕ) : ℝ) ≤
        (((A.unqueriedStageIndices gRef i ω).card + A.stageFoComplexity i : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add] at hcast
  exact ⟨by linarith, fun k hk ↦ ref_queries_and_output_eq_of_unqueried hA hinit hi hin
    (FirstOrderMethod.mem_unqueriedStageIndices_iff.mp hk).2⟩

/-- Under `(A.stageFoComplexity i : ℝ) < ((i : ℝ) - 1) / 2` (`2 ≤ i ≤ n`), a uniformly sampled
index `k ∈ {1, …, i - 1}` is never queried during stage `i` on `hardFamily i k` with probability
strictly greater than `1 / 2`. -/
theorem prob_unqueried_gt_half {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : FirstOrderMethod Ω (EuclideanSpace ℝ (Fin 2)) n}
    (hA : IsNaturalFirstOrderMethod (unitHypercube 2) A) {ω : Ω} (hinit : A.initPoint ω = 0)
    {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (hfo : (A.stageFoComplexity i : ℝ) < ((i : ℝ) - 1) / 2) :
    1 / 2 < (Measure.uniformOfFinset (Finset.Icc 1 (i - 1))).real
      {k : ℕ | ∀ t ∈ Finset.Icc 1 (A.numRounds i),
        ∀ q ∈ A.queries (fun ℓ ↦ gradient (hardFamily i k ℓ)) i t ω, q.2.1 + 1 ≠ k} := by
  let gRef := fun ℓ : Fin n ↦ gradient (hardRefFamily i ℓ)
  obtain ⟨hcard_gt, hcoup⟩ := card_unqueried_gt_half hA hinit hi hin hfo
  have hs_card : ((Finset.Icc 1 (i - 1)).card : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.card_Icc, show i - 1 + 1 - 1 = i - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  have hi_real : (2 : ℝ) ≤ i := by exact_mod_cast hi
  rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, hs_card, div_lt_div_iff₀ zero_lt_two (by linarith)]
  refine lt_of_lt_of_le (b := ((A.unqueriedStageIndices gRef i ω).card : ℝ) * 2) (by linarith) ?_
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦ ?_))
    zero_le_two
  obtain ⟨hk_Icc, hgRef⟩ := FirstOrderMethod.mem_unqueriedStageIndices_iff.mp hk
  exact (@Finset.mem_filter _ _ (fun a ↦ Classical.propDecidable _) _ _).mpr
    ⟨Finset.mem_Icc.mpr hk_Icc, fun t ht q hq ↦ hgRef t ht q ((hcoup k hk).1 t ht ▸ hq)⟩

/-- Sharpness witness for the stage-threshold erratum: at `n = 2` and `i = 2`, there exists a
zero-initialized natural first-order method `A` on `unitHypercube 2` satisfying the un-repaired
bound `(A.stageFoComplexity 2 : ℝ) ≤ (2 : ℝ) / 2` whose uniform unqueried-index probability on
`{1, …, 2 - 1}` equals `0`. -/
theorem exists_natural_stageFoComplexity_le_half_prob_unqueried_eq_zero :
    ∃ A : FirstOrderMethod Unit (EuclideanSpace ℝ (Fin 2)) 2,
      IsNaturalFirstOrderMethod (unitHypercube 2) A ∧ A.initPoint () = 0 ∧
        (A.stageFoComplexity 2 : ℝ) ≤ (2 : ℝ) / 2 ∧
        (Measure.uniformOfFinset (Finset.Icc 1 (2 - 1))).real
          {k : ℕ | ∀ t ∈ Finset.Icc 1 (A.numRounds 2),
            ∀ q ∈ A.queries (fun ℓ ↦ gradient (hardFamily 2 k ℓ)) 2 t (), q.2.1 + 1 ≠ k} = 0 := by
  let q₀ : EuclideanSpace ℝ (Fin 2) × Fin 2 := (0, ⟨0, by decide⟩)
  let A : FirstOrderMethod Unit (EuclideanSpace ℝ (Fin 2)) 2 :=
    { initPoint := fun _ ↦ 0, numRounds := fun i ↦ if i = 2 then 1 else 0
      roundBudget := fun i t ↦ if i = 2 ∧ t = 1 then 1 else 0
      queries := fun _ i t _ ↦ if i = 2 ∧ t = 1 then {q₀} else ∅
      iterates := fun _ _ _ _ ↦ 0, output := fun _ _ _ ↦ 0 }
  have h0D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitHypercube 2 := zero_mem_unitHypercube 2
  have hvalid : IsFirstOrderMethodOn (unitHypercube 2) A := by
    refine ⟨fun _ ↦ h0D, fun _ _ _ _ ↦ ⟨fun _ ↦ h0D, stronglyMeasurable_const⟩,
      fun _ _ _ _ _ _ _ _ ↦ ⟨h0D, by dsimp only [A]; split_ifs <;> simp, fun q hq ↦ ?_⟩,
      fun _ _ _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ rfl⟩
    dsimp only [A] at hq; split_ifs at hq
    · rw [Finset.mem_singleton] at hq; subst hq; exact ⟨h0D, by omega⟩
    · simp at hq
  have hnat : IsNaturalFirstOrderMethod (unitHypercube 2) A := by
    refine ⟨hvalid, fun g ω i _ _ ↦ ⟨fun t _ _ ↦ ⟨fun q hq ↦ ?_,
      ⟨0, Submodule.zero_mem _, metricProj_eq_self h0D⟩⟩,
      ⟨0, Submodule.zero_mem _, metricProj_eq_self h0D⟩⟩⟩
    dsimp only [A] at hq; split_ifs at hq
    · rw [Finset.mem_singleton] at hq; subst hq
      exact ⟨by omega, FirstOrderMethod.initPoint_mem_previousPoints A g i (t - 1) ω⟩
    · simp at hq
  have hfo : (A.stageFoComplexity 2 : ℝ) ≤ (2 : ℝ) / 2 := by
    rw [show A.stageFoComplexity 2 = 1 by simp [FirstOrderMethod.stageFoComplexity_def, A]]
    norm_num
  refine ⟨A, hnat, rfl, hfo, ?_⟩
  rw [measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    div_eq_zero_iff]
  refine Or.inl (Nat.cast_eq_zero.mpr (Finset.card_eq_zero.mpr
    (Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ ?_)))
  obtain ⟨hkIcc, hall⟩ := (@Finset.mem_filter _ _ (fun a ↦ Classical.propDecidable _) _ _).mp hk
  have hk1 : k = 1 := by have := Finset.mem_Icc.mp hkIcc; omega
  subst hk1; exact hall 1 (by simp [A]) q₀ (by simp [A]) rfl

/-- When component `k` is never queried during stage `i` (`2 ≤ i ≤ n`), the stage-`i` output of a
zero-initialized natural method `A` on `unitHypercube 2` has vanishing second coordinate
(`x 1 = 0`). -/
theorem output_coord_one_eq_zero_of_unqueried {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {A : FirstOrderMethod Ω (EuclideanSpace ℝ (Fin 2)) n}
    (hA : IsNaturalFirstOrderMethod (unitHypercube 2) A) {ω : Ω} (hinit : A.initPoint ω = 0)
    {i k : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (hunq : ∀ t ∈ Finset.Icc 1 (A.numRounds i),
      ∀ q ∈ A.queries (fun ℓ ↦ gradient (hardFamily i k ℓ)) i t ω, q.2.1 + 1 ≠ k) :
    A.output (fun ℓ ↦ gradient (hardFamily i k ℓ)) i ω 1 = 0 := by
  let g := fun ℓ : Fin n ↦ gradient (hardFamily i k ℓ)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := {v | v 1 = 0}
      add_mem' := fun {a b} ha hb ↦ by change a 1 + b 1 = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha ↦ by change c * a 1 = 0; rw [ha, mul_zero] }
  have hiter : ∀ t, 1 ≤ t → t ≤ A.numRounds i → A.iterates g i t ω ∈ V := by
    intro t ht₁ hti; induction t using Nat.strong_induction_on with
    | ind t iht =>
      have hpp : A.previousPoints g i (t - 1) ω ⊆ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro x hx; rw [FirstOrderMethod.mem_previousPoints_iff] at hx
        rcases hx with rfl | ⟨m, ⟨hm₁, hmi⟩, τ, ⟨hτ₁, hτm⟩, rfl⟩ | ⟨τ, ⟨hτ₁, _⟩, rfl⟩
        · change A.initPoint ω 1 = 0; rw [hinit]; rfl
        · change A.iterates g m τ ω 1 = 0
          rw [(iterates_eq_zero_and_output_eq_zero_of_lt hA hinit hi hin k hm₁ hmi).2 τ hτ₁ hτm]
          rfl
        · exact iht τ (by omega) hτ₁ (by omega)
      obtain ⟨hq_prev, v, hv_span, hv_eq⟩ := (hA.2 g ω i (by omega) hin).1 t ht₁ hti
      have hsub : ((⋃ q ∈ A.queries g i t ω, {g q.2 q.1}) ∪ A.previousPoints g i (t - 1) ω) ⊆
          (V : Set (EuclideanSpace ℝ (Fin 2))) := by
        rintro x (hxq | hxpp)
        · simp only [mem_iUnion, mem_singleton_iff] at hxq
          obtain ⟨q, hq, rfl⟩ := hxq
          exact gradient_hardFamily_coord_one_zero (hunq t (Finset.mem_Icc.mpr ⟨ht₁, hti⟩) q hq)
            (hpp (hq_prev q hq).2)
        · exact hpp hxpp
      change A.iterates g i t ω 1 = 0
      rw [← hv_eq]; exact metricProj_unitHypercube_coord_zero (Submodule.span_le.mpr hsub hv_span)
  have hpp_end : A.previousPoints g i (A.numRounds i) ω ⊆ (V : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx; rw [FirstOrderMethod.mem_previousPoints_iff] at hx
    rcases hx with rfl | ⟨m, ⟨hm₁, hmi⟩, τ, ⟨hτ₁, hτm⟩, rfl⟩ | ⟨τ, ⟨hτ₁, hτi⟩, rfl⟩
    · change A.initPoint ω 1 = 0; rw [hinit]; rfl
    · change A.iterates g m τ ω 1 = 0
      rw [(iterates_eq_zero_and_output_eq_zero_of_lt hA hinit hi hin k hm₁ hmi).2 τ hτ₁ hτm]; rfl
    · exact hiter τ hτ₁ hτi
  obtain ⟨v, hv_span, hv_eq⟩ := (hA.2 g ω i (by omega) hin).2
  rw [← hv_eq]; exact metricProj_unitHypercube_coord_zero (Submodule.span_le.mpr hpp_end hv_span)
end HardFamilyDynamics

/-! ### Exact prefix objective, constrained minimizer, and suboptimality gap -/

section HardFamilySuboptimality

private lemma hard_poly_lt {n i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    (i : ℝ) ^ 4 + 5 * (i : ℝ) ^ 3 + 7 * (i : ℝ) ^ 2 + 2 * (i : ℝ) < 15 * (n : ℝ) ^ 4 := by
  have hi_real : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hin_real : (i : ℝ) ≤ n := by exact_mod_cast hin
  have hn2 : (2 : ℝ) ≤ n := hi_real.trans hin_real
  have hi_sq : (i : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hin_real 2
  have hi_cu : (i : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hin_real 3
  have hi_qu : (i : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hin_real 4
  have hn_12 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn_23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  have hn_34 : (n : ℝ) ^ 3 < (n : ℝ) ^ 4 := by nlinarith
  linarith

/-- Explicit formula for the stage-`i` prefix objective of `hardFamily i k` when `2 ≤ i ≤ n` and
`1 ≤ k < i`. -/
theorem prefixObj_hardFamily_eq {n i k : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (hk₁ : 1 ≤ k)
    (hki : k < i) (x : EuclideanSpace ℝ (Fin 2)) :
    prefixObj (hardFamily (n := n) i k) i x =
      (x 0) ^ 2 + (1 / (i : ℝ)) * (x 0 - 1) ^ 2 + (1 / (i : ℝ)) * (x 0 - x 1) ^ 2 + (x 1) ^ 2 := by
  let S := Finset.univ.filter (fun ℓ : Fin n ↦ ℓ.1 < i)
  have hcard : (S.card : ℝ) = i := by
    have hc : S.card = (Finset.univ : Finset (Fin i)).card :=
      (Finset.card_bij (fun (u : Fin i) _ ↦ (⟨u.1, by omega⟩ : Fin n))
        (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
        (fun _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
        (fun ℓ hℓ ↦ ⟨⟨ℓ.1, (Finset.mem_filter.mp hℓ).2⟩, Finset.mem_univ _, by ext; rfl⟩)).symm
    rw [hc, Finset.card_fin]
  have hik : i ≠ k := by omega
  have hpt : ∀ ℓ : Fin n, hardFamily i k ℓ x =
      ((x 0) ^ 2 + (x 1) ^ 2) + (if ℓ.1 + 1 = i then (x 0 - 1) ^ 2 else 0) +
        (if ℓ.1 + 1 = k then (x 0 - x 1) ^ 2 else 0) := by
    intro ℓ; rw [hardFamily_def]
    by_cases h1 : ℓ.1 + 1 = i
    · simp only [h1, ite_true, hik, ite_false, hardShiftQuad_def]; ring
    · by_cases h2 : ℓ.1 + 1 = k
      · simp only [h2, hik.symm, ite_false, ite_true, hardCoupledQuad_def]; ring
      · simp [h1, h2, hardBaseQuad_def]
  have hsum_ind : ∀ m, 1 ≤ m → m ≤ i → ∀ v : ℝ,
      ∑ ℓ ∈ S, (if ℓ.1 + 1 = m then v else 0) = v := fun m hm₁ hmi v ↦ by
    let ℓm : Fin n := ⟨m - 1, by omega⟩
    rw [Finset.sum_eq_single ℓm]
    · simp [ℓm]; omega
    · intro ℓ _ hne; simp [show ℓ.1 + 1 ≠ m from fun h ↦ hne (by ext; dsimp [ℓm]; omega)]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [ℓm]; omega⟩) hnot
  have hi_pos : (0 : ℝ) < i := by positivity
  rw [prefixObj_def]; change (i : ℝ)⁻¹ * ∑ ℓ ∈ S, hardFamily i k ℓ x = _
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
    hsum_ind i (by omega) le_rfl, hsum_ind k hk₁ hki.le]
  field_simp [hi_pos.ne']; ring

/-- For `2 ≤ i ≤ n` and `1 ≤ k < i`, the unique constrained minimizer
`prefixMinimizer (unitHypercube 2) (hardFamily i k) i` on `unitHypercube 2` equals
`((i + 1) / (i^2 + 3*i + 1), 1 / (i^2 + 3*i + 1))`. -/
theorem prefixMinimizer_hardFamily_eq {n i k : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) (hk₁ : 1 ≤ k)
    (hki : k < i) :
    prefixMinimizer (unitHypercube 2) (hardFamily (n := n) i k) i =
      WithLp.toLp 2 ![((i : ℝ) + 1) / ((i : ℝ) ^ 2 + 3 * (i : ℝ) + 1),
        1 / ((i : ℝ) ^ 2 + 3 * (i : ℝ) + 1)] := by
  symm
  let xStar : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![((i : ℝ) + 1) / ((i : ℝ) ^ 2 + 3 * (i : ℝ) + 1),
      1 / ((i : ℝ) ^ 2 + 3 * (i : ℝ) + 1)]
  change xStar = prefixMinimizer (unitHypercube 2) (hardFamily (n := n) i k) i
  rw [eq_prefixMinimizer_iff (nonempty_unitHypercube 2) (isCompact_unitHypercube 2)
    (fun ℓ : Fin n ↦ isContinualComponent_hardFamily i k ℓ) (by omega) hin]
  have hi_pos : (0 : ℝ) < i := by positivity
  have hden : (0 : ℝ) < (i : ℝ) ^ 2 + 3 * (i : ℝ) + 1 := by positivity
  refine ⟨mem_unitHypercube_iff.mpr fun l ↦ ?_, fun x _ ↦ ?_⟩
  · fin_cases l
    · change ((i : ℝ) + 1) / ((i : ℝ) ^ 2 + 3 * (i : ℝ) + 1) ∈ Icc (-1 : ℝ) 1
      exact ⟨(le_div_iff₀ hden).mpr (by nlinarith), (div_le_iff₀ hden).mpr (by nlinarith)⟩
    · change 1 / ((i : ℝ) ^ 2 + 3 * (i : ℝ) + 1) ∈ Icc (-1 : ℝ) 1
      exact ⟨(le_div_iff₀ hden).mpr (by nlinarith), (div_le_iff₀ hden).mpr (by nlinarith)⟩
  · have hx0 : xStar 0 = ((i : ℝ) + 1) / ((i : ℝ) ^ 2 + 3 * (i : ℝ) + 1) := rfl
    have hx1 : xStar 1 = 1 / ((i : ℝ) ^ 2 + 3 * (i : ℝ) + 1) := rfl
    have hdiff : prefixObj (hardFamily (n := n) i k) i x -
        prefixObj (hardFamily (n := n) i k) i xStar =
        (x 0 - xStar 0) ^ 2 + (1 / (i : ℝ)) * (x 0 - xStar 0) ^ 2 +
          (1 / (i : ℝ)) * ((x 0 - xStar 0) - (x 1 - xStar 1)) ^ 2 + (x 1 - xStar 1) ^ 2 := by
      rw [prefixObj_hardFamily_eq hi hin hk₁ hki x, prefixObj_hardFamily_eq hi hin hk₁ hki xStar,
        hx0, hx1]
      field_simp [hi_pos.ne', hden.ne']; ring
    have hnn : 0 ≤ (x 0 - xStar 0) ^ 2 + (1 / (i : ℝ)) * (x 0 - xStar 0) ^ 2 +
        (1 / (i : ℝ)) * ((x 0 - xStar 0) - (x 1 - xStar 1)) ^ 2 + (x 1 - xStar 1) ^ 2 := by
      positivity
    change prefixObj (hardFamily (n := n) i k) i xStar ≤ prefixObj (hardFamily (n := n) i k) i x
    linarith

/-- Whenever `2 ≤ i ≤ n`, `1 ≤ k < i`, and `x 1 = 0`, the stage-`i` suboptimality of `x` on
`hardFamily (n := n) i k` is at least `1 / (i^4 + 5*i^3 + 7*i^2 + 2*i)` and strictly exceeds
`1 / (15 * n^4)`. -/
theorem suboptimality_hardFamily_ge_of_coord_one_eq_zero {n i k : ℕ} (hi : 2 ≤ i) (hin : i ≤ n)
    (hk₁ : 1 ≤ k) (hki : k < i) {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 = 0) :
    1 / ((i : ℝ) ^ 4 + 5 * (i : ℝ) ^ 3 + 7 * (i : ℝ) ^ 2 + 2 * (i : ℝ)) ≤
        prefixObj (hardFamily (n := n) i k) i x -
          prefixObj (hardFamily (n := n) i k) i
            (prefixMinimizer (unitHypercube 2) (hardFamily (n := n) i k) i) ∧
      1 / (15 * (n : ℝ) ^ 4) <
        prefixObj (hardFamily (n := n) i k) i x -
          prefixObj (hardFamily (n := n) i k) i
            (prefixMinimizer (unitHypercube 2) (hardFamily (n := n) i k) i) := by
  have hi_pos : (0 : ℝ) < i := by positivity
  have hi2_pos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  have hden_star : (0 : ℝ) < (i : ℝ) ^ 2 + 3 * (i : ℝ) + 1 := by positivity
  have hpoly_pos :
      (0 : ℝ) < (i : ℝ) ^ 4 + 5 * (i : ℝ) ^ 3 + 7 * (i : ℝ) ^ 2 + 2 * (i : ℝ) := by positivity
  rw [prefixMinimizer_hardFamily_eq hi hin hk₁ hki]
  set xStar : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![((i : ℝ) + 1) / ((i : ℝ) ^ 2 + 3 * (i : ℝ) + 1),
      1 / ((i : ℝ) ^ 2 + 3 * (i : ℝ) + 1)]
  have hxStar0 : xStar 0 = ((i : ℝ) + 1) / ((i : ℝ) ^ 2 + 3 * (i : ℝ) + 1) := rfl
  have hxStar1 : xStar 1 = 1 / ((i : ℝ) ^ 2 + 3 * (i : ℝ) + 1) := rfl
  have hsq_id :
      prefixObj (hardFamily (n := n) i k) i x - prefixObj (hardFamily (n := n) i k) i xStar -
          1 / ((i : ℝ) ^ 4 + 5 * (i : ℝ) ^ 3 + 7 * (i : ℝ) ^ 2 + 2 * (i : ℝ)) =
        (((i : ℝ) + 2) / (i : ℝ)) * (x 0 - 1 / ((i : ℝ) + 2)) ^ 2 := by
    rw [prefixObj_hardFamily_eq hi hin hk₁ hki x, prefixObj_hardFamily_eq hi hin hk₁ hki xStar,
      hx1, hxStar0, hxStar1,
      show (i : ℝ) ^ 4 + 5 * (i : ℝ) ^ 3 + 7 * (i : ℝ) ^ 2 + 2 * (i : ℝ) =
        (i : ℝ) * ((i : ℝ) + 2) * ((i : ℝ) ^ 2 + 3 * (i : ℝ) + 1) by ring]
    field_simp [hi_pos.ne', hi2_pos.ne', hden_star.ne']; ring
  have hnn : 0 ≤ (((i : ℝ) + 2) / (i : ℝ)) * (x 0 - 1 / ((i : ℝ) + 2)) ^ 2 := by positivity
  have hge : 1 / ((i : ℝ) ^ 4 + 5 * (i : ℝ) ^ 3 + 7 * (i : ℝ) ^ 2 + 2 * (i : ℝ)) ≤
      prefixObj (hardFamily (n := n) i k) i x -
        prefixObj (hardFamily (n := n) i k) i xStar := by linarith
  have hn_pos : (0 : ℝ) < 15 * (n : ℝ) ^ 4 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  exact ⟨hge, ((one_div_lt_one_div hn_pos hpoly_pos).mpr (hard_poly_lt hi hin)).trans_le hge⟩
end HardFamilySuboptimality

/-! ### Main oracle-complexity lower bounds and impossibility theorems -/

section MainLowerBounds

private lemma sum_Icc_two_sub_one_div_two :
    ∀ m : ℕ, 1 ≤ m →
      ∑ i ∈ Finset.Icc 2 m, (((i : ℝ) - 1) / 2) = (m : ℝ) * ((m : ℝ) - 1) / 4 := by
  intro m hm; induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with _ | _
    · have hm0 : m = 0 := by omega
      subst hm0; simp
    · have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih (by omega), Nat.cast_add, Nat.cast_one]; ring

private lemma exists_stage_stageFoComplexity_lt {Ω H : Type*} {n : ℕ} (hn : 2 ≤ n)
    {A : FirstOrderMethod Ω H n} (hfo : (A.foComplexity : ℝ) < (n : ℝ) * ((n : ℝ) - 1) / 4) :
    ∃ i, 2 ≤ i ∧ i ≤ n ∧ (A.stageFoComplexity i : ℝ) < ((i : ℝ) - 1) / 2 := by
  by_contra h_all; push Not at h_all
  have hsum_ge : (n : ℝ) * ((n : ℝ) - 1) / 4 ≤
      ∑ i ∈ Finset.Icc 2 n, (A.stageFoComplexity i : ℝ) := by
    rw [← sum_Icc_two_sub_one_div_two n (by omega)]
    exact Finset.sum_le_sum fun i hi ↦ h_all i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have hsub : ∑ i ∈ Finset.Icc 2 n, (A.stageFoComplexity i : ℝ) ≤ (A.foComplexity : ℝ) := by
    rw [FirstOrderMethod.foComplexity_def, Nat.cast_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hi).1; omega, (Finset.mem_Icc.mp hi).2⟩)
      (fun _ _ _ ↦ Nat.cast_nonneg _)
  linarith

private lemma integrable_prefixObj_hardFamily_output {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n i k : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    {A : FirstOrderMethod Ω (EuclideanSpace ℝ (Fin 2)) n}
    (hA : IsFirstOrderMethodOn (unitHypercube 2) A) :
    Integrable
      (fun ω ↦ prefixObj (hardFamily (n := n) i k) i
        (A.output (fun ℓ ↦ gradient (hardFamily i k ℓ)) i ω)) P := by
  let g := fun ℓ : Fin n ↦ gradient (hardFamily i k ℓ)
  have hpref :=
    IsContinualComponent.prefixObj (fun ℓ : Fin n ↦ isContinualComponent_hardFamily i k ℓ) hi hin
  have hmeas :
      AEStronglyMeasurable (fun ω ↦ prefixObj (hardFamily (n := n) i k) i (A.output g i ω)) P :=
    (hpref.continuous.comp_stronglyMeasurable
      (hA.stronglyMeasurable_output g hi hin)).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_unitHypercube 2).exists_bound_of_continuousOn hpref.continuousOn
  exact Integrable.of_bound hmeas C (Eventually.of_forall fun ω ↦ hC _ (hA.output_mem g hi hin ω))

/-- Any zero-initialized natural first-order method `A` on `unitHypercube 2` (`2 ≤ n`) whose total
FO complexity satisfies `(A.foComplexity : ℝ) < n * (n - 1) / 4` incurs expected stage-`i`
suboptimality strictly exceeding `1 / (30 * n^4)` at some stage `2 ≤ i ≤ n` on a `(2, 6, 6 * √2)`
hard quadratic sequence `f`. -/
theorem exists_hard_instance_of_foComplexity_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {A : FirstOrderMethod Ω (EuclideanSpace ℝ (Fin 2)) n}
    (hA : IsNaturalFirstOrderMethod (unitHypercube 2) A) (hinit : ∀ ω, A.initPoint ω = 0)
    (hfo : (A.foComplexity : ℝ) < (n : ℝ) * ((n : ℝ) - 1) / 4) :
    ∃ (f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ) (i : ℕ),
      2 ≤ i ∧ i ≤ n ∧
        (∀ ℓ : Fin n, IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (f ℓ)) ∧
        1 / (30 * (n : ℝ) ^ 4) <
          (∫ ω, prefixObj f i (A.output (fun ℓ ↦ gradient (f ℓ)) i ω) ∂P) -
            prefixObj f i (prefixMinimizer (unitHypercube 2) f i) := by
  obtain ⟨i, hi, hin, hstage_lt⟩ := exists_stage_stageFoComplexity_lt hn hfo
  let K := Finset.Icc 1 (i - 1)
  let xStar := fun k ↦ prefixMinimizer (unitHypercube 2) (hardFamily (n := n) i k) i
  let Δ : ℕ → Ω → ℝ := fun k ω ↦
    prefixObj (hardFamily (n := n) i k) i
      (A.output (fun ℓ ↦ gradient (hardFamily i k ℓ)) i ω) -
      prefixObj (hardFamily (n := n) i k) i (xStar k)
  have hΔ_int : ∀ k ∈ K, Integrable (Δ k) P := fun k _ ↦
    (integrable_prefixObj_hardFamily_output P (by omega) hin hA.isFirstOrderMethodOn).sub
      (integrable_const _)
  let γ : ℝ := 1 / ((i : ℝ) ^ 4 + 5 * (i : ℝ) ^ 3 + 7 * (i : ℝ) ^ 2 + 2 * (i : ℝ))
  have hpoly_pos : 0 < (i : ℝ) ^ 4 + 5 * (i : ℝ) ^ 3 + 7 * (i : ℝ) ^ 2 + 2 * (i : ℝ) := by
    have : (0 : ℝ) < i := by positivity
    positivity
  have hγ_pos : 0 < γ := one_div_pos.mpr hpoly_pos
  have hpt_bound : ∀ ω : Ω, (((i : ℝ) - 1) / 2) * γ ≤ ∑ k ∈ K, Δ k ω := fun ω ↦ by
    obtain ⟨hcard_gt, hcoup⟩ := card_unqueried_gt_half hA (hinit ω) hi hin hstage_lt
    let gRef := fun ℓ : Fin n ↦ gradient (hardRefFamily i ℓ)
    let unq := A.unqueriedStageIndices gRef i ω
    have hunq_sub : unq ⊆ K := by
      dsimp only [unq, K]
      rw [FirstOrderMethod.unqueriedStageIndices_def]; exact Finset.sdiff_subset
    have hΔ_nonneg : ∀ k ∈ K, 0 ≤ Δ k ω := fun k _ ↦ sub_nonneg.mpr <|
      isMinOn_prefixMinimizer (nonempty_unitHypercube 2) (isCompact_unitHypercube 2)
        (fun ℓ : Fin n ↦ isContinualComponent_hardFamily i k ℓ) (by omega) hin
        (hA.isFirstOrderMethodOn.output_mem (fun ℓ ↦ gradient (hardFamily i k ℓ)) (by omega) hin ω)
    have hΔ_unq : ∀ k ∈ unq, γ ≤ Δ k ω := fun k hk ↦ by
      obtain ⟨⟨hk₁, hki'⟩, hk_ref⟩ := FirstOrderMethod.mem_unqueriedStageIndices_iff.mp hk
      exact (suboptimality_hardFamily_ge_of_coord_one_eq_zero hi hin hk₁ (by omega)
        (output_coord_one_eq_zero_of_unqueried hA (hinit ω) hi hin
          fun t ht q hq ↦ hk_ref t ht q ((hcoup k hk).1 t ht ▸ hq))).1
    exact (mul_le_mul_of_nonneg_right hcard_gt.le hγ_pos.le).trans <|
      (by rw [Finset.sum_const, nsmul_eq_mul] : (unq.card : ℝ) * γ = ∑ _k ∈ unq, γ).trans_le <|
        (Finset.sum_le_sum hΔ_unq).trans <|
          Finset.sum_le_sum_of_subset_of_nonneg hunq_sub fun k hk _ ↦ hΔ_nonneg k hk
  have hint_sum : (((i : ℝ) - 1) / 2) * γ ≤ ∑ k ∈ K, ∫ ω, Δ k ω ∂P :=
    (by simp [probReal_univ] : (((i : ℝ) - 1) / 2) * γ = ∫ _ω, (((i : ℝ) - 1) / 2) * γ ∂P).trans_le
      ((integral_mono (integrable_const _) (integrable_finsetSum K hΔ_int) hpt_bound).trans_eq
        (integral_finsetSum K hΔ_int))
  have hγ_strict : 1 / (30 * (n : ℝ) ^ 4) < γ / 2 := by
    have hn_pos : 0 < 30 * (n : ℝ) ^ 4 := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      positivity
    rw [show γ / 2 =
        1 / (2 * ((i : ℝ) ^ 4 + 5 * (i : ℝ) ^ 3 + 7 * (i : ℝ) ^ 2 + 2 * (i : ℝ))) by
      dsimp only [γ]; field_simp [hpoly_pos.ne']]
    exact (one_div_lt_one_div hn_pos (by positivity)).mpr (by linarith [hard_poly_lt hi hin])
  have hK_card : (K.card : ℝ) = (i : ℝ) - 1 := by
    simp only [K, Nat.card_Icc]
    rw [show i - 1 + 1 - 1 = i - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  have hsum_strict : ∑ _k ∈ K, (1 / (30 * (n : ℝ) ^ 4)) < ∑ k ∈ K, ∫ ω, Δ k ω ∂P := by
    rw [Finset.sum_const, nsmul_eq_mul, hK_card]
    have hi_sub_pos : (0 : ℝ) < (i : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ i by exact_mod_cast hi]
    exact ((mul_lt_mul_of_pos_left hγ_strict hi_sub_pos).trans_eq (by ring)).trans_le hint_sum
  obtain ⟨k, _, hk_gt⟩ := Finset.exists_lt_of_sum_lt hsum_strict
  refine ⟨hardFamily (n := n) i k, i, hi, hin, isContinualComponent_hardFamily i k, ?_⟩
  have hint_sub : ∫ ω, Δ k ω ∂P =
      (∫ ω, prefixObj (hardFamily (n := n) i k) i
        (A.output (fun ℓ ↦ gradient (hardFamily i k ℓ)) i ω) ∂P) -
        prefixObj (hardFamily (n := n) i k) i (xStar k) := by
    dsimp only [Δ]; rw [integral_sub
      (integrable_prefixObj_hardFamily_output P (by omega) hin hA.isFirstOrderMethodOn)
      (integrable_const _)]; simp [probReal_univ]
  rwa [← hint_sub]

/-- Asymptotic `=o[Filter.atTop]` lower bound: any sequence of zero-initialized natural first-order
methods `A n` on `unitHypercube 2` with `((A n).foComplexity : ℝ) =o[atTop] (n : ℝ)^2` eventually
incurs expected stage suboptimality `> 1 / (30 * n^4)` on some `(2, 6, 6 * √2)` hard quadratic
sequence. -/
theorem eventually_exists_hard_instance_of_isLittleO
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    {A : ∀ n, FirstOrderMethod (Ω n) (EuclideanSpace ℝ (Fin 2)) n}
    (hnat : ∀ n, 2 ≤ n → IsNaturalFirstOrderMethod (unitHypercube 2) (A n))
    (hinit : ∀ n, 2 ≤ n → ∀ ω, (A n).initPoint ω = 0)
    (hfo : (fun n : ℕ ↦ ((A n).foComplexity : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2)) :
    ∀ᶠ n in Filter.atTop, 2 ≤ n ∧
      ∃ (f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ) (i : ℕ),
        2 ≤ i ∧ i ≤ n ∧
          (∀ ℓ : Fin n, IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (f ℓ)) ∧
          1 / (30 * (n : ℝ) ^ 4) <
            (∫ ω, prefixObj f i ((A n).output (fun ℓ ↦ gradient (f ℓ)) i ω) ∂(P n)) -
              prefixObj f i (prefixMinimizer (unitHypercube 2) f i) := by
  filter_upwards [hfo.bound (by norm_num : (0 : ℝ) < 1 / 8), eventually_ge_atTop 3] with n hb hn3
  have hn2 : 2 ≤ n := by omega
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hb
  exact ⟨hn2, exists_hard_instance_of_foComplexity_lt (P n) hn2 (hnat n hn2) (hinit n hn2)
    (by nlinarith)⟩

private lemma one_lt_thirty_mul_pow_four {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) < 30 * (n : ℝ) ^ 4 := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [(by norm_num : (16 : ℝ) = 2 ^ 4).trans_le (pow_le_pow_left₀ zero_le_two hn_real 4)]

private lemma false_of_expected_eps_optimal_eighth_sq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {A : FirstOrderMethod Ω (EuclideanSpace ℝ (Fin 2)) n}
    (hnat : IsNaturalFirstOrderMethod (unitHypercube 2) A) (hinit : ∀ ω, A.initPoint ω = 0)
    (hfo_lt : (A.foComplexity : ℝ) < (n : ℝ) ^ 2 / 8)
    (hopt : ∀ f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ ℓ : Fin n, IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (f ℓ)) →
      IsExpectedEpsOptimalContinualSeq P (unitHypercube 2) f (1 / (30 * (n : ℝ) ^ 4))
        (fun i ω ↦ A.output (fun ℓ ↦ gradient (f ℓ)) i ω)) : False := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨f, i, hi, hin, hf_reg, hgap⟩ :=
    exists_hard_instance_of_foComplexity_lt P hn hnat hinit (by nlinarith)
  linarith [((hopt f hf_reg) i (by omega) hin).2.2]

/-- Impossibility of subquadratic logarithmic continual methods: for any `0 < α` and `0 < C`, no
family of zero-initialized natural first-order methods on `unitHypercube 2` achieves expected
`ε`-optimality on all `(2, 6, 6 * √2)` continual sequences across `2 ≤ n` and `ε ∈ (0, 1)` with
`foComplexity ≤ C * n^(2 - α) * log(1 / ε)`. -/
theorem not_exists_natural_subquadratic_log
    {Ω : ℕ → ℝ → Type*} [∀ n ε, MeasurableSpace (Ω n ε)]
    (P : ∀ n ε, Measure (Ω n ε)) [∀ n ε, IsProbabilityMeasure (P n ε)]
    {α C : ℝ} (hα : 0 < α) (hC : 0 < C) :
    ¬ ∃ A : ∀ (n : ℕ) (ε : ℝ), FirstOrderMethod (Ω n ε) (EuclideanSpace ℝ (Fin 2)) n,
        ∀ n, 2 ≤ n → ∀ ε ∈ Ioo (0 : ℝ) 1,
          IsNaturalFirstOrderMethod (unitHypercube 2) (A n ε) ∧
            (∀ ω, (A n ε).initPoint ω = 0) ∧
            ((A n ε).foComplexity : ℝ) ≤ C * (n : ℝ) ^ (2 - α) * Real.log (1 / ε) ∧
            ∀ f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ,
              (∀ ℓ : Fin n, IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (f ℓ)) →
              IsExpectedEpsOptimalContinualSeq (P n ε) (unitHypercube 2) f ε
                (fun i ω ↦ (A n ε).output (fun ℓ ↦ gradient (f ℓ)) i ω) := by
  rintro ⟨A, hA⟩
  let B : ℝ := (144 * C / α + 1) ^ (2 / α)
  let n : ℕ := Nat.ceil B + 2
  have hn2 : 2 ≤ n := by omega
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn_gt_B : B < (n : ℝ) := by
    have : (n : ℝ) = (Nat.ceil B : ℝ) + 2 := by dsimp [n]; push_cast; ring
    linarith [Nat.le_ceil B]
  let ε : ℝ := 1 / (30 * (n : ℝ) ^ 4)
  have h30n4 := one_lt_thirty_mul_pow_four hn2
  obtain ⟨hnat, hinit, hfo_le, hopt⟩ :=
    hA n hn2 ε ⟨by dsimp [ε]; positivity, (div_lt_one (by linarith)).mpr h30n4⟩
  have hlog_inv : Real.log (1 / ε) ≤ 9 * Real.log (n : ℝ) := by
    have hinv : 1 / ε = 30 * (n : ℝ) ^ 4 := by dsimp [ε]; field_simp
    have h30_le_n5 : (30 : ℝ) ≤ (n : ℝ) ^ 5 :=
      (by norm_num : (30 : ℝ) ≤ 2 ^ 5).trans (pow_le_pow_left₀ zero_le_two hn_real 5)
    rw [hinv, ← Nat.cast_ofNat (n := 9), ← Real.log_pow]
    exact Real.log_le_log (by positivity)
      ((mul_le_mul_of_nonneg_right h30_le_n5 (by positivity)).trans_eq (by ring))
  have hlog_n : Real.log (n : ℝ) ≤ (2 / α) * (n : ℝ) ^ (α / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (α / 2))
    rw [Real.log_rpow hn_pos] at h1
    calc Real.log (n : ℝ) = ((α / 2) * Real.log (n : ℝ)) / (α / 2) := by field_simp [hα.ne']
      _ ≤ (n : ℝ) ^ (α / 2) / (α / 2) := div_le_div_of_nonneg_right (by linarith) (half_pos hα).le
      _ = (2 / α) * (n : ℝ) ^ (α / 2) := by ring
  have hrpow_gt : 144 * C / α < (n : ℝ) ^ (α / 2) := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hn_gt_B (half_pos hα)
    rw [show B ^ (α / 2) = 144 * C / α + 1 by
      dsimp [B]; rw [← Real.rpow_mul (by positivity),
        show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'], Real.rpow_one]] at hpow
    linarith
  have hpos_r : 0 < (n : ℝ) ^ (α / 2) := Real.rpow_pos_of_pos hn_pos _
  have hrpow_split :
      (n : ℝ) ^ (2 - α) * (n : ℝ) ^ (α / 2) = (n : ℝ) ^ 2 / (n : ℝ) ^ (α / 2) := by
    rw [eq_div_iff hpos_r.ne', mul_assoc, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
      show (2 - α) + (α / 2 + α / 2) = (2 : ℝ) by ring, Real.rpow_two]
  have hfo_lt : ((A n ε).foComplexity : ℝ) < (n : ℝ) ^ 2 / 8 := by
    calc ((A n ε).foComplexity : ℝ)
        ≤ C * (n : ℝ) ^ (2 - α) * (9 * ((2 / α) * (n : ℝ) ^ (α / 2))) :=
          hfo_le.trans (mul_le_mul_of_nonneg_left
            (hlog_inv.trans (mul_le_mul_of_nonneg_left hlog_n (by norm_num)))
            (mul_nonneg hC.le (Real.rpow_nonneg hn_pos.le _)))
      _ = ((18 * C / α) / (n : ℝ) ^ (α / 2)) * (n : ℝ) ^ 2 := by
          rw [show C * (n : ℝ) ^ (2 - α) * (9 * ((2 / α) * (n : ℝ) ^ (α / 2))) =
            (18 * C / α) * ((n : ℝ) ^ (2 - α) * (n : ℝ) ^ (α / 2)) by ring, hrpow_split]; ring
      _ < (1 / 8) * (n : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right ((div_lt_div_iff₀ hpos_r (by norm_num)).mpr
            (by linarith [show (18 * C / α) * 8 = 144 * C / α by ring])) (sq_pos_of_pos hn_pos)
      _ = (n : ℝ) ^ 2 / 8 := by ring
  exact false_of_expected_eps_optimal_eighth_sq (P n ε) hn2 hnat hinit hfo_lt hopt

/-- Impossibility of `O(n / ε^α)` natural continual methods for `α < 1 / 4`: for any `α < 1 / 4`
and `0 < C`, no family of zero-initialized natural first-order methods on `unitHypercube 2`
achieves expected `ε`-optimality on all `(2, 6, 6 * √2)` continual sequences across `2 ≤ n` and
`ε ∈ (0, 1)` with `foComplexity ≤ C * n / ε^α`. -/
theorem not_exists_natural_linear_subfourth_power
    {Ω : ℕ → ℝ → Type*} [∀ n ε, MeasurableSpace (Ω n ε)]
    (P : ∀ n ε, Measure (Ω n ε)) [∀ n ε, IsProbabilityMeasure (P n ε)]
    {α C : ℝ} (hα : α < 1 / 4) (hC : 0 < C) :
    ¬ ∃ A : ∀ (n : ℕ) (ε : ℝ), FirstOrderMethod (Ω n ε) (EuclideanSpace ℝ (Fin 2)) n,
        ∀ n, 2 ≤ n → ∀ ε ∈ Ioo (0 : ℝ) 1,
          IsNaturalFirstOrderMethod (unitHypercube 2) (A n ε) ∧
            (∀ ω, (A n ε).initPoint ω = 0) ∧
            ((A n ε).foComplexity : ℝ) ≤ C * (n : ℝ) / ε ^ α ∧
            ∀ f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ,
              (∀ ℓ : Fin n, IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (f ℓ)) →
              IsExpectedEpsOptimalContinualSeq (P n ε) (unitHypercube 2) f ε
                (fun i ω ↦ (A n ε).output (fun ℓ ↦ gradient (f ℓ)) i ω) := by
  rintro ⟨A, hA⟩
  let β : ℝ := max α 0
  have hα_le_β : α ≤ β := le_max_left α 0
  let γ : ℝ := 1 - 4 * β
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith [max_lt hα (by norm_num : (0 : ℝ) < 1 / 4)]
  let B : ℝ := (8 * C * (30 : ℝ) ^ β + 1) ^ (1 / γ)
  let n : ℕ := Nat.ceil B + 2
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_gt_B : B < (n : ℝ) := by
    have : (n : ℝ) = (Nat.ceil B : ℝ) + 2 := by dsimp [n]; push_cast; ring
    linarith [Nat.le_ceil B]
  let ε : ℝ := 1 / (30 * (n : ℝ) ^ 4)
  have h30n4 := one_lt_thirty_mul_pow_four hn2
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨hnat, hinit, hfo_le, hopt⟩ :=
    hA n hn2 ε ⟨hε_pos, (div_lt_one (by linarith)).mpr h30n4⟩
  have hrpow_gt : 8 * C * (30 : ℝ) ^ β < (n : ℝ) ^ γ := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hn_gt_B hγ_pos
    rw [show B ^ γ = 8 * C * (30 : ℝ) ^ β + 1 by
      dsimp [B]; rw [← Real.rpow_mul (by positivity),
        show (1 / γ) * γ = 1 by field_simp [hγ_pos.ne'], Real.rpow_one]] at hpow
    linarith
  have hpos_r : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos _
  have hrpow_split : (n : ℝ) * (n : ℝ) ^ (4 * β) = (n : ℝ) ^ 2 / (n : ℝ) ^ γ := by
    rw [eq_div_iff hpos_r.ne', mul_assoc, ← Real.rpow_add hn_pos]
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos, show 1 + (4 * β + γ) = (2 : ℝ) by dsimp [γ]; ring, Real.rpow_two]
  have hfo_lt : ((A n ε).foComplexity : ℝ) < (n : ℝ) ^ 2 / 8 := by
    have hinv_ε : ε⁻¹ = 30 * (n : ℝ) ^ 4 := by dsimp [ε]; field_simp
    have hmul_rpow : (30 * (n : ℝ) ^ 4) ^ β = (30 : ℝ) ^ β * (n : ℝ) ^ (4 * β) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (n : ℝ) 4,
        ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat]
    calc ((A n ε).foComplexity : ℝ)
        ≤ C * (n : ℝ) * (30 * (n : ℝ) ^ 4) ^ β := by
          refine hfo_le.trans ?_
          rw [div_eq_mul_inv, ← Real.inv_rpow hε_pos.le, hinv_ε]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h30n4.le hα_le_β)
            (by positivity)
      _ = ((C * (30 : ℝ) ^ β) / (n : ℝ) ^ γ) * (n : ℝ) ^ 2 := by
          rw [hmul_rpow, show C * (n : ℝ) * ((30 : ℝ) ^ β * (n : ℝ) ^ (4 * β)) =
            (C * (30 : ℝ) ^ β) * ((n : ℝ) * (n : ℝ) ^ (4 * β)) by ring, hrpow_split]; ring
      _ < (1 / 8) * (n : ℝ) ^ 2 :=
          mul_lt_mul_of_pos_right ((div_lt_div_iff₀ hpos_r (by norm_num)).mpr
            (by linarith [show (C * (30 : ℝ) ^ β) * 8 = 8 * C * (30 : ℝ) ^ β by ring]))
            (sq_pos_of_pos hn_pos)
      _ = (n : ℝ) ^ 2 / 8 := by ring
  exact false_of_expected_eps_optimal_eighth_sq (P n ε) hn2 hnat hinit hfo_lt hopt

/-- Combined oracle-complexity impossibility theorem for zero-initialized natural continual
first-order methods on `unitHypercube 2`: neither `O(n^(2 - α) * log(1 / ε))` for any `0 < α` nor
`O(n / ε^α)` for any `α < 1 / 4` is achievable. -/
theorem impossibility_natural_first_order
    {Ω : ℕ → ℝ → Type*} [∀ n ε, MeasurableSpace (Ω n ε)]
    (P : ∀ n ε, Measure (Ω n ε)) [∀ n ε, IsProbabilityMeasure (P n ε)] :
    (∀ α > (0 : ℝ), ∀ C > (0 : ℝ),
      ¬ ∃ A : ∀ (n : ℕ) (ε : ℝ), FirstOrderMethod (Ω n ε) (EuclideanSpace ℝ (Fin 2)) n,
          ∀ n, 2 ≤ n → ∀ ε ∈ Ioo (0 : ℝ) 1,
            IsNaturalFirstOrderMethod (unitHypercube 2) (A n ε) ∧
              (∀ ω, (A n ε).initPoint ω = 0) ∧
              ((A n ε).foComplexity : ℝ) ≤ C * (n : ℝ) ^ (2 - α) * Real.log (1 / ε) ∧
              ∀ f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ,
                (∀ ℓ : Fin n, IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (f ℓ)) →
                IsExpectedEpsOptimalContinualSeq (P n ε) (unitHypercube 2) f ε
                  (fun i ω ↦ (A n ε).output (fun ℓ ↦ gradient (f ℓ)) i ω)) ∧
      (∀ α < (1 / 4 : ℝ), ∀ C > (0 : ℝ),
        ¬ ∃ A : ∀ (n : ℕ) (ε : ℝ), FirstOrderMethod (Ω n ε) (EuclideanSpace ℝ (Fin 2)) n,
            ∀ n, 2 ≤ n → ∀ ε ∈ Ioo (0 : ℝ) 1,
              IsNaturalFirstOrderMethod (unitHypercube 2) (A n ε) ∧
                (∀ ω, (A n ε).initPoint ω = 0) ∧
                ((A n ε).foComplexity : ℝ) ≤ C * (n : ℝ) / ε ^ α ∧
                ∀ f : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ,
                  (∀ ℓ : Fin n,
                    IsContinualComponent (unitHypercube 2) 2 6 (6 * Real.sqrt 2) (f ℓ)) →
                  IsExpectedEpsOptimalContinualSeq (P n ε) (unitHypercube 2) f ε
                    (fun i ω ↦ (A n ε).output (fun ℓ ↦ gradient (f ℓ)) i ω)) :=
  ⟨fun _ hα _ hC ↦ not_exists_natural_subquadratic_log P hα hC,
    fun _ hα _ hC ↦ not_exists_natural_linear_subfourth_power P hα hC⟩
end MainLowerBounds
end Papers.arxiv_2406_04731
