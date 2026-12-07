module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Chung-Yiu Yau, Hoi-To Wai,
   "Multi-agent Performative Prediction with Greedy Deployment and Consensus Seeking Agents",
   arXiv:2209.03811 (v1), https://arxiv.org/abs/2209.03811. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic
public import PaperLib.Optimization.Performative.Sensitivity
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Problem Setup, Standing Assumptions A1--A6, and Lyapunov Constants (`arXiv:2209.03811v1`)

Canonical problem setup, standing assumptions `A1`--`A6`, iterate summaries, and Lyapunov/step-size
constants for decentralized stochastic gradient descent with greedy deployment (`DSGD-GD`) from
Qiang Li, Chung-Yiu Yau, and Hoi-To Wai, *Multi-agent Performative Prediction with Greedy Deployment
and Consensus Seeking Agents* (`arXiv:2209.03811v1`, 2022-09-08).

## Main declarations

* Objectives & sensitivities: `Papers.arxiv_2209_03811.agentExpectedLoss`,
  `Papers.arxiv_2209_03811.avgExpectedLoss`, `Papers.arxiv_2209_03811.expectedGrad`,
  `Papers.arxiv_2209_03811.avgExpectedGrad`, `Papers.arxiv_2209_03811.avgSensitivity`,
  `Papers.arxiv_2209_03811.maxSensitivity`.
* Standing assumptions (`A1`--`A6`): `Papers.arxiv_2209_03811.HasExpectedGradient`,
  `Papers.arxiv_2209_03811.IsExpectedStronglyConvex`,
  `Papers.arxiv_2209_03811.IsJointlySmoothLoss`, `Papers.arxiv_2209_03811.IsAgentSensitive`,
  `Papers.arxiv_2209_03811.IsMixingMatrix`,
  `Papers.arxiv_2209_03811.HasLinearGrowthSecondMoment`,
  `Papers.arxiv_2209_03811.HasLinearGrowthHeterogeneity`.
* Iterates, consensus error & Lyapunov constants: `Papers.arxiv_2209_03811.avgIterate`,
  `Papers.arxiv_2209_03811.consensusError`, `Papers.arxiv_2209_03811.effStrongConvexity`,
  `Papers.arxiv_2209_03811.repairedC1`, `Papers.arxiv_2209_03811.paperC1`,
  `Papers.arxiv_2209_03811.lyapC2`, `Papers.arxiv_2209_03811.lyapC3`,
  `Papers.arxiv_2209_03811.sum_norm_sub_eq_norm_consensusError_sq`.

## Source correspondence

* Section 2 & 3 (Eq. (1) at `main.tex:254`, Eq. (7) at `main.tex:361`, Eq. (14) at `main.tex:454`),
  Assumptions `A1`--`A6` (`main.tex:367, 375, 382, 419, 426, 436`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2209_03811

/-! ### 1. Expected Objectives, Gradients, and Sensitivity Summaries -/

section Objectives

variable {d n : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- Expected loss of agent `i` at deployed vector `θbar` evaluated at decision vector `θ`:
`f_i(θ; θbar) = ∫ z, ℓ θ z ∂(D i θbar)`. -/
@[nolint defsWithUnderscore]
noncomputable def agentExpectedLoss (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z)
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (i : Fin n) (θ θbar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, ℓ θ z ∂(D i θbar)

/-- Definitional unfolding of `agentExpectedLoss`. -/
theorem agentExpectedLoss_def (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z)
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (i : Fin n) (θ θbar : EuclideanSpace ℝ (Fin d)) :
    agentExpectedLoss D ℓ i θ θbar = ∫ z, ℓ θ z ∂(D i θbar) := by rfl

/-- Network-averaged expected loss `f(θ; θbar) = n⁻¹ * ∑ i, f_i(θ; θbar)`. -/
@[nolint defsWithUnderscore]
noncomputable def avgExpectedLoss (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z)
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (θ θbar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, agentExpectedLoss D ℓ i θ θbar

/-- Definitional unfolding of `avgExpectedLoss`. -/
theorem avgExpectedLoss_def (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z)
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (θ θbar : EuclideanSpace ℝ (Fin d)) :
    avgExpectedLoss D ℓ θ θbar = (n : ℝ)⁻¹ * ∑ i : Fin n, agentExpectedLoss D ℓ i θ θbar := by rfl

/-- Expected gradient `∇ f_i(θ; θbar) = ∫ z, g θ z ∂(D i θbar)` of agent `i` w.r.t. the first
argument. -/
@[nolint defsWithUnderscore]
noncomputable def expectedGrad (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (θ θbar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ z, g θ z ∂(D i θbar)

/-- Definitional unfolding of `expectedGrad`. -/
theorem expectedGrad_def (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)) (i : Fin n)
    (θ θbar : EuclideanSpace ℝ (Fin d)) :
    expectedGrad D g i θ θbar = ∫ z, g θ z ∂(D i θbar) := by rfl

/-- Network-averaged expected gradient `∇ f(θ; θbar) = n⁻¹ • ∑ i, ∇ f_i(θ; θbar)`. -/
@[nolint defsWithUnderscore]
noncomputable def avgExpectedGrad (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (θ θbar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, expectedGrad D g i θ θbar

/-- Definitional unfolding of `avgExpectedGrad`. -/
theorem avgExpectedGrad_def (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (θ θbar : EuclideanSpace ℝ (Fin d)) :
    avgExpectedGrad D g θ θbar = (n : ℝ)⁻¹ • ∑ i : Fin n, expectedGrad D g i θ θbar := by rfl

/-- Average sensitivity `ε_avg = n⁻¹ * ∑ i, ε i`. -/
@[nolint defsWithUnderscore]
noncomputable def avgSensitivity (ε : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ε i

/-- Definitional unfolding of `avgSensitivity`. -/
theorem avgSensitivity_def (ε : Fin n → ℝ) :
    avgSensitivity ε = (n : ℝ)⁻¹ * ∑ i : Fin n, ε i := by rfl

/-- Maximum sensitivity `ε_max = max_{i} ε i` over a nonempty set of agents `[NeZero n]`. -/
@[nolint defsWithUnderscore]
def maxSensitivity [NeZero n] (ε : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty ε

/-- Definitional unfolding of `maxSensitivity`. -/
theorem maxSensitivity_def [NeZero n] (ε : Fin n → ℝ) :
    maxSensitivity ε = Finset.univ.sup' Finset.univ_nonempty ε := by rfl

/-- Every agent's sensitivity `ε i` is bounded above by `maxSensitivity ε`. -/
theorem le_maxSensitivity [NeZero n] (ε : Fin n → ℝ) (i : Fin n) :
    ε i ≤ maxSensitivity ε :=
  Finset.le_sup' ε (Finset.mem_univ i)

/-- Whenever `0 ≤ ε i` for all `i`, `0 ≤ avgSensitivity ε`. -/
theorem avgSensitivity_nonneg {ε : Fin n → ℝ} (hε : ∀ i, 0 ≤ ε i) : 0 ≤ avgSensitivity ε :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ hε i)

/-- Whenever `0 < ε i` for all `i` and `[NeZero n]`, `0 < avgSensitivity ε`. -/
theorem avgSensitivity_pos [NeZero n] {ε : Fin n → ℝ} (hε : ∀ i, 0 < ε i) :
    0 < avgSensitivity ε := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  exact mul_pos (inv_pos.mpr hn) (Finset.sum_pos (fun i _ ↦ hε i) Finset.univ_nonempty)

/-- Whenever `0 < ε i` for all `i` and `[NeZero n]`, `0 < maxSensitivity ε`. -/
theorem maxSensitivity_pos [NeZero n] {ε : Fin n → ℝ} (hε : ∀ i, 0 < ε i) :
    0 < maxSensitivity ε := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin n))
  exact (hε i₀).trans_le (le_maxSensitivity ε i₀)

/-- Average sensitivity is bounded above by maximum sensitivity. -/
theorem avgSensitivity_le_maxSensitivity [NeZero n] (ε : Fin n → ℝ) :
    avgSensitivity ε ≤ maxSensitivity ε := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [avgSensitivity_def, ← div_eq_inv_mul, div_le_iff₀ hn]
  calc ∑ i : Fin n, ε i ≤ ∑ _i : Fin n, maxSensitivity ε :=
        Finset.sum_le_sum fun i _ ↦ le_maxSensitivity ε i
    _ = maxSensitivity ε * (n : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Objectives

/-! ### 2. Standing Assumptions A1--A6 -/

section Assumptions

variable {d n : ℕ} {Z : Type*}

/-- Regularity pairing the pointwise loss `ℓ` and gradient field `g` with Bochner-integrable
expectations and Fréchet differentiation under the expectation for every `D i θbar`:
each `D i θbar` is a probability measure, `ℓ θ` and `g θ` are integrable against `D i θbar`, and
`HasFDerivAt (fun x ↦ agentExpectedLoss D ℓ i x θbar) (innerSL ℝ (expectedGrad D g i θ θbar)) θ`. -/
@[expose, nolint defsWithUnderscore]
def HasExpectedGradient [MeasurableSpace Z]
    (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z)
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i θbar, IsProbabilityMeasure (D i θbar)) ∧
  (∀ i θ θbar, Integrable (ℓ θ) (D i θbar)) ∧
  (∀ i θ θbar, Integrable (g θ) (D i θbar)) ∧
  (∀ i θ θbar,
    HasFDerivAt (fun x ↦ agentExpectedLoss D ℓ i x θbar)
      (innerSL ℝ (expectedGrad D g i θ θbar)) θ)

@[simp, grind =] theorem hasExpectedGradient_iff [MeasurableSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} :
    HasExpectedGradient D ℓ g ↔
      (∀ i θbar, IsProbabilityMeasure (D i θbar)) ∧
      (∀ i θ θbar, Integrable (ℓ θ) (D i θbar)) ∧
      (∀ i θ θbar, Integrable (g θ) (D i θbar)) ∧
      (∀ i θ θbar,
        HasFDerivAt (fun x ↦ agentExpectedLoss D ℓ i x θbar)
          (innerSL ℝ (expectedGrad D g i θ θbar)) θ) := Iff.rfl

/-- Under `HasExpectedGradient`, the averaged objective `avgExpectedLoss D ℓ · θbar` has
Fréchet derivative `innerSL ℝ (avgExpectedGrad D g θ θbar)` at `θ`. -/
theorem HasExpectedGradient.hasFDerivAt_avg [MeasurableSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    (h : HasExpectedGradient D ℓ g) (θ θbar : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x ↦ avgExpectedLoss D ℓ x θbar)
      (innerSL ℝ (avgExpectedGrad D g θ θbar)) θ := by
  have hsum : HasFDerivAt
      (fun x ↦ ∑ i : Fin n, agentExpectedLoss D ℓ i x θbar)
      (∑ i : Fin n, innerSL ℝ (expectedGrad D g i θ θbar)) θ :=
    HasFDerivAt.fun_sum fun i _ ↦ h.2.2.2 i θ θbar
  have hmul : HasFDerivAt
      ((n : ℝ)⁻¹ • fun x ↦ ∑ i : Fin n, agentExpectedLoss D ℓ i x θbar)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (expectedGrad D g i θ θbar)) θ :=
    HasFDerivAt.const_smul hsum (n : ℝ)⁻¹
  have heq : (fun x ↦ avgExpectedLoss D ℓ x θbar) =
      ((n : ℝ)⁻¹ • fun x ↦ ∑ i : Fin n, agentExpectedLoss D ℓ i x θbar) :=
    funext fun x ↦ avgExpectedLoss_def D ℓ x θbar
  rw [heq]
  refine hmul.congr_fderiv ?_
  ext v
  simp only [avgExpectedGrad_def, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, sum_inner]

/-- Assumption **A1** (`main.tex:367`): `0 < μ` and for every fixed deployed vector
`θbar`, the average expected loss `θ ↦ avgExpectedLoss D ℓ θ θbar` is `μ`-strongly convex on
`Set.univ`. -/
@[expose, nolint defsWithUnderscore]
def IsExpectedStronglyConvex [MeasurableSpace Z]
    (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z)
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ ∀ θbar : EuclideanSpace ℝ (Fin d),
    StrongConvexOn Set.univ μ (fun θ ↦ avgExpectedLoss D ℓ θ θbar)

@[simp, grind =] theorem isExpectedStronglyConvex_iff [MeasurableSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {μ : ℝ} :
    IsExpectedStronglyConvex D ℓ μ ↔
      0 < μ ∧ ∀ θbar : EuclideanSpace ℝ (Fin d),
        StrongConvexOn Set.univ μ (fun θ ↦ avgExpectedLoss D ℓ θ θbar) := Iff.rfl

/-- Assumption **A2** (`main.tex:375`): `0 < L`, `g θ z` is the Fréchet gradient of
`θ ↦ ℓ θ z` for every `z`, and `g` is jointly `L`-Lipschitz in `(θ, z)`:
`‖g θ z - g θ' z'‖ ≤ L * (‖θ - θ'‖ + dist z z')`. -/
@[expose, nolint defsWithUnderscore]
def IsJointlySmoothLoss [PseudoMetricSpace Z] (L : ℝ)
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < L ∧ (∀ θ z, HasFDerivAt (fun x ↦ ℓ x z) (innerSL ℝ (g θ z)) θ) ∧
    ∀ θ θ' z z', ‖g θ z - g θ' z'‖ ≤ L * (‖θ - θ'‖ + dist z z')

@[simp, grind =] theorem isJointlySmoothLoss_iff [PseudoMetricSpace Z] {L : ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} :
    IsJointlySmoothLoss L ℓ g ↔
      0 < L ∧ (∀ θ z, HasFDerivAt (fun x ↦ ℓ x z) (innerSL ℝ (g θ z)) θ) ∧
        ∀ θ θ' z z', ‖g θ z - g θ' z'‖ ≤ L * (‖θ - θ'‖ + dist z z') := Iff.rfl

/-- Assumption **A3** (`main.tex:382`): each agent distribution map `D i` has positive
sensitivity `0 < ε i` and is `ε i`-sensitive in the `1`-Wasserstein extended distance. -/
@[expose, nolint defsWithUnderscore]
def IsAgentSensitive [MeasurableSpace Z] [PseudoMetricSpace Z]
    (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z) (ε : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, 0 < ε i ∧ Performative.IsEpsilonSensitive (D i) (ε i)

@[simp, grind =] theorem isAgentSensitive_iff [MeasurableSpace Z] [PseudoMetricSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z} {ε : Fin n → ℝ} :
    IsAgentSensitive D ε ↔
      ∀ i : Fin n, 0 < ε i ∧ Performative.IsEpsilonSensitive (D i) (ε i) := Iff.rfl

/-- Assumption **A4** (`main.tex:419`): `W` is doubly stochastic and contracts the
consensus-orthogonal subspace with spectral gap `ρ ∈ (0, 1]`, i.e.
`‖W - completeConsensus (Fin n)‖ ≤ 1 - ρ`. -/
@[expose, nolint defsWithUnderscore]
def IsMixingMatrix (W : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) : Prop :=
  W ∈ doublyStochastic ℝ (Fin n) ∧ 0 < ρ ∧ ρ ≤ 1 ∧
    ‖W - Matrix.completeConsensus (Fin n)‖ ≤ 1 - ρ

@[simp, grind =] theorem isMixingMatrix_iff {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} :
    IsMixingMatrix W ρ ↔
      W ∈ doublyStochastic ℝ (Fin n) ∧ 0 < ρ ∧ ρ ≤ 1 ∧
        ‖W - Matrix.completeConsensus (Fin n)‖ ≤ 1 - ρ := Iff.rfl

/-- Assumption **A5** (`main.tex:426`): `0 ≤ σ` and at every `θ` and agent `i`, the
stochastic gradient variance around its expectation is bounded by
`σ ^ 2 * (1 + ‖θ - θps‖ ^ 2)`. -/
@[expose, nolint defsWithUnderscore]
def HasLinearGrowthSecondMoment [MeasurableSpace Z]
    (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (θps : EuclideanSpace ℝ (Fin d)) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ i : Fin n, ∀ θ : EuclideanSpace ℝ (Fin d),
    Integrable (fun z ↦ ‖g θ z - expectedGrad D g i θ θ‖ ^ 2) (D i θ) ∧
      ∫ z, ‖g θ z - expectedGrad D g i θ θ‖ ^ 2 ∂(D i θ) ≤ σ ^ 2 * (1 + ‖θ - θps‖ ^ 2)

@[simp, grind =] theorem hasLinearGrowthSecondMoment_iff [MeasurableSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θps : EuclideanSpace ℝ (Fin d)} {σ : ℝ} :
    HasLinearGrowthSecondMoment D g θps σ ↔
      0 ≤ σ ∧ ∀ i : Fin n, ∀ θ : EuclideanSpace ℝ (Fin d),
        Integrable (fun z ↦ ‖g θ z - expectedGrad D g i θ θ‖ ^ 2) (D i θ) ∧
          ∫ z, ‖g θ z - expectedGrad D g i θ θ‖ ^ 2 ∂(D i θ) ≤
            σ ^ 2 * (1 + ‖θ - θps‖ ^ 2) := Iff.rfl

/-- Assumption **A6** (`main.tex:436`): `0 ≤ ς` and at every `θ` and agent `i`, the
heterogeneity discrepancy between the averaged and local expected gradients satisfies
`‖avgExpectedGrad D g θ θ - expectedGrad D g i θ θ‖ ^ 2 ≤ ς ^ 2 * (1 + ‖θ - θps‖ ^ 2)`. -/
@[expose, nolint defsWithUnderscore]
def HasLinearGrowthHeterogeneity [MeasurableSpace Z]
    (D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z)
    (g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (θps : EuclideanSpace ℝ (Fin d)) (ς : ℝ) : Prop :=
  0 ≤ ς ∧ ∀ i : Fin n, ∀ θ : EuclideanSpace ℝ (Fin d),
    ‖avgExpectedGrad D g θ θ - expectedGrad D g i θ θ‖ ^ 2 ≤ ς ^ 2 * (1 + ‖θ - θps‖ ^ 2)

@[simp, grind =] theorem hasLinearGrowthHeterogeneity_iff [MeasurableSpace Z]
    {D : Fin n → EuclideanSpace ℝ (Fin d) → Measure Z}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)}
    {θps : EuclideanSpace ℝ (Fin d)} {ς : ℝ} :
    HasLinearGrowthHeterogeneity D g θps ς ↔
      0 ≤ ς ∧ ∀ i : Fin n, ∀ θ : EuclideanSpace ℝ (Fin d),
        ‖avgExpectedGrad D g θ θ - expectedGrad D g i θ θ‖ ^ 2 ≤
          ς ^ 2 * (1 + ‖θ - θps‖ ^ 2) := Iff.rfl

end Assumptions

/-! ### 3. Iterates, Consensus Errors, and Lyapunov Constants -/

section Constants

variable {d n : ℕ}

/-- Average decision vector `θ̄ = n⁻¹ • ∑ i, θ i` across all `n` agents. -/
@[nolint defsWithUnderscore]
noncomputable def avgIterate (θ : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, θ i

/-- Definitional unfolding of `avgIterate`. -/
theorem avgIterate_def (θ : Fin n → EuclideanSpace ℝ (Fin d)) :
    avgIterate θ = (n : ℝ)⁻¹ • ∑ i : Fin n, θ i := by rfl

/-- Consensus error `Θ_o` as an element of `PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))`
whose squared `L²` norm equals the Frobenius norm squared `∑ i, ‖θ i - avgIterate θ‖ ^ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def consensusError (θ : Fin n → EuclideanSpace ℝ (Fin d)) :
    PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 fun i ↦ θ i - avgIterate θ

/-- Definitional unfolding of `consensusError`. -/
theorem consensusError_def (θ : Fin n → EuclideanSpace ℝ (Fin d)) :
    consensusError θ = WithLp.toLp 2 fun i ↦ θ i - avgIterate θ := by rfl

@[simp, grind =] theorem consensusError_apply (θ : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) : consensusError θ i = θ i - avgIterate θ := by rfl

/-- Squared norm of `consensusError θ` equals `∑ i, ‖θ i - avgIterate θ‖ ^ 2`. -/
theorem norm_consensusError_sq (θ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖consensusError θ‖ ^ 2 = ∑ i : Fin n, ‖θ i - avgIterate θ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [consensusError_apply]

/-- Sum of `θ i - avgIterate θ` across agents vanishes whenever `[NeZero n]`. -/
theorem sum_sub_avgIterate [NeZero n] (θ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, (θ i - avgIterate θ) = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    avgIterate_def, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn, one_smul, sub_self]

/-- Exact Pythagorean identity:
`∑ i, ‖θ i - θps‖ ^ 2 = (n : ℝ) * ‖avgIterate θ - θps‖ ^ 2 + ‖consensusError θ‖ ^ 2`. -/
theorem sum_norm_sub_eq_norm_consensusError_sq [NeZero n]
    (θ : Fin n → EuclideanSpace ℝ (Fin d)) (θps : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, ‖θ i - θps‖ ^ 2 =
      (n : ℝ) * ‖avgIterate θ - θps‖ ^ 2 + ‖consensusError θ‖ ^ 2 := by
  have hsplit : ∀ i : Fin n, ‖θ i - θps‖ ^ 2 =
      ‖avgIterate θ - θps‖ ^ 2 + 2 * ⟪θ i - avgIterate θ, avgIterate θ - θps⟫_ℝ +
        ‖θ i - avgIterate θ‖ ^ 2 := fun i ↦ by
    have heq : θ i - θps = (θ i - avgIterate θ) + (avgIterate θ - θps) := by abel
    rw [heq, norm_add_sq_real]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, sum_sub_avgIterate, inner_zero_left,
    mul_zero, add_zero, norm_consensusError_sq]

/-- Effective strong convexity parameter `μ̃ = μ - (1 + δ) * ε_avg * L`. -/
@[nolint defsWithUnderscore]
def effStrongConvexity (μ L δ εAvg : ℝ) : ℝ :=
  μ - (1 + δ) * εAvg * L

/-- Definitional unfolding of `effStrongConvexity`. -/
theorem effStrongConvexity_def (μ L δ εAvg : ℝ) :
    effStrongConvexity μ L δ εAvg = μ - (1 + δ) * εAvg * L := by rfl

/-- Repaired consensus-coupling constant `c₁ = L * (1 + ε_max) ^ 2 / (2 * δ * ε_avg)`. -/
@[nolint defsWithUnderscore]
noncomputable def repairedC1 (L δ εAvg εMax : ℝ) : ℝ :=
  L * (1 + εMax) ^ 2 / (2 * δ * εAvg)

/-- Definitional unfolding of `repairedC1`. -/
theorem repairedC1_def (L δ εAvg εMax : ℝ) :
    repairedC1 L δ εAvg εMax = L * (1 + εMax) ^ 2 / (2 * δ * εAvg) := by rfl

/-- Literal paper definition `c₁ = L * (1 + ε_max) ^ 2 / (2 * n * δ * ε_avg)` from
Eq. (14) (`main.tex:454`, smaller by `1 / n` than `repairedC1`). -/
@[nolint defsWithUnderscore]
noncomputable def paperC1 (L δ εAvg εMax : ℝ) (n : ℕ) : ℝ :=
  L * (1 + εMax) ^ 2 / (2 * (n : ℝ) * δ * εAvg)

/-- Definitional unfolding of `paperC1`. -/
theorem paperC1_def (L δ εAvg εMax : ℝ) (n : ℕ) :
    paperC1 L δ εAvg εMax n = L * (1 + εMax) ^ 2 / (2 * (n : ℝ) * δ * εAvg) := by rfl

/-- Lyapunov constant `c₂ = 4 * (σ ^ 2 / n + L ^ 2 * (1 + ε_max) ^ 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def lyapC2 (L σ : ℝ) (n : ℕ) (εMax : ℝ) : ℝ :=
  4 * (σ ^ 2 / (n : ℝ) + L ^ 2 * (1 + εMax) ^ 2)

/-- Definitional unfolding of `lyapC2`. -/
theorem lyapC2_def (L σ : ℝ) (n : ℕ) (εMax : ℝ) :
    lyapC2 L σ n εMax = 4 * (σ ^ 2 / (n : ℝ) + L ^ 2 * (1 + εMax) ^ 2) := by rfl

/-- Lyapunov constant `c₃ = 12 * σ ^ 2 + 18 * L ^ 2 * (1 + ε_max) ^ 2`. -/
@[nolint defsWithUnderscore]
def lyapC3 (L σ εMax : ℝ) : ℝ :=
  12 * σ ^ 2 + 18 * L ^ 2 * (1 + εMax) ^ 2

/-- Definitional unfolding of `lyapC3`. -/
theorem lyapC3_def (L σ εMax : ℝ) :
    lyapC3 L σ εMax = 12 * σ ^ 2 + 18 * L ^ 2 * (1 + εMax) ^ 2 := by rfl

/-- Positivity of `repairedC1` under positive `L`, `δ`, `εAvg` and nonnegative `εMax`. -/
theorem repairedC1_pos {L δ εAvg εMax : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hε : 0 < εAvg)
    (hmax : 0 ≤ εMax) : 0 < repairedC1 L δ εAvg εMax := by
  rw [repairedC1_def]
  have h1 : 0 < 1 + εMax := by linarith
  positivity

/-- Positivity of `lyapC2` under positive `L` and nonnegative `εMax`. -/
theorem lyapC2_pos {L σ εMax : ℝ} (hL : 0 < L) (hmax : 0 ≤ εMax) :
    0 < lyapC2 L σ n εMax := by
  rw [lyapC2_def]
  have h1 : 0 < 1 + εMax := by linarith
  have h2 : 0 ≤ σ ^ 2 / (n : ℝ) := div_nonneg (sq_nonneg σ) (Nat.cast_nonneg n)
  have h3 : 0 < L ^ 2 * (1 + εMax) ^ 2 := by positivity
  linarith

/-- Positivity of `lyapC3` under positive `L` and nonnegative `εMax`. -/
theorem lyapC3_pos {L σ εMax : ℝ} (hL : 0 < L) (hmax : 0 ≤ εMax) :
    0 < lyapC3 L σ εMax := by
  rw [lyapC3_def]
  have h1 : 0 < 1 + εMax := by linarith
  have h2 : 0 ≤ 12 * σ ^ 2 := by positivity
  have h3 : 0 < 18 * L ^ 2 * (1 + εMax) ^ 2 := by positivity
  linarith

end Constants

end Papers.arxiv_2209_03811
