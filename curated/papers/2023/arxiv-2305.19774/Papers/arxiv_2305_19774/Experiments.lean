module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Evangelista, Elena Morotti, Elena
   Loli Piccolomini, James Nagy, "Ambiguity in solving imaging inverse problems with deep
   learning based operators", arXiv:2305.19774 (v1), https://arxiv.org/abs/2305.19774. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19774.TikhonovCGLS

/-!
# Empirical Training, Evaluation Metrics, and Intended-Domain Benchmark

This module formalizes Section 3.3 and Section 5 of `arXiv:2305.19774v1`:

1. **Empirical MSE training (`reconstructors.tex`, Section 3.3, `\eqref{eq:nn_training}`)**:
   `mseTrainingLoss`, `IsMSETrainedReconstructor`, and
   `isMSETrainedReconstructor_of_mseTrainingLoss_eq_zero`.
2. **Empirical accuracy and stability metrics (`numerical_experiments.tex`,
   `\eqref{eq:empirical_accuracy}`, `\eqref{eq:empirical_stability}`)**:
   `empiricalInaccuracy`, `empiricalAccuracy`, `empiricalStabilityRatioSet` (filtering out
   `e x = 0`), `empiricalStabilityConstantEReal`, `empiricalStabilityConstant`, finiteness
   bounds (`bddAbove_empiricalStabilityRatioSet_of_finite`,
   `reconstructingError_le_add_empiricalStabilityConstant_mul_norm`), and theoretical comparison
   bounds (`empiricalInaccuracy_le_accuracyMeasure`, `inv_accuracyMeasure_le_empiricalAccuracy`,
   `theoreticalRatio_le_empiricalRatio`, `empiricalStabilityConstant_le_stabilityConstant_of_eq`).
3. **Joint intended-domain non-vacuity benchmark**:
   `exists_intendedDomain_deblurring_benchmark_finTwo` jointly instantiating Theorem 2.1,
   Definition 4.1, Proposition 4.2, and Tikhonov StNN / CGLS stabilization on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2305_19774.mseTrainingLoss`,
  `Papers.arxiv_2305_19774.IsMSETrainedReconstructor`,
  `Papers.arxiv_2305_19774.isMSETrainedReconstructor_of_mseTrainingLoss_eq_zero`,
  `Papers.arxiv_2305_19774.empiricalInaccuracy`, `Papers.arxiv_2305_19774.empiricalAccuracy`,
  `Papers.arxiv_2305_19774.empiricalStabilityConstant`,
  `Papers.arxiv_2305_19774.bddAbove_empiricalStabilityRatioSet_of_finite`,
  `Papers.arxiv_2305_19774.reconstructingError_le_add_empiricalStabilityConstant_mul_norm`,
  `Papers.arxiv_2305_19774.exists_intendedDomain_deblurring_benchmark_finTwo`.

## Source correspondence

* `reconstructors.tex`: Section 3.3 (`\eqref{eq:nn_training}`).
* `numerical_experiments.tex`: Section 5
  (`\eqref{eq:empirical_accuracy}`, `\eqref{eq:empirical_stability}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2305_19774

/-! ### Section 3.3 & Section 5: MSE Training and Guarded Empirical Metrics -/

section EmpiricalMetrics

variable {n : ℕ}

/-- Empirical Mean Squared Error (MSE) training loss `\sum_{i=1}^{N_D} ‖ψ_θ(y^δ_i) - x^{gt}_i‖_2^2`
over an indexed dataset of size `N_D`. -/
def mseTrainingLoss {N_D : ℕ}
    (D : Fin N_D → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin N_D, ‖ψ (D i).1 - (D i).2‖ ^ 2

theorem mseTrainingLoss_def {N_D : ℕ}
    (D : Fin N_D → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    mseTrainingLoss D ψ = ∑ i : Fin N_D, ‖ψ (D i).1 - (D i).2‖ ^ 2 := (rfl)

@[simp]
theorem mseTrainingLoss_nonneg {N_D : ℕ}
    (D : Fin N_D → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    0 ≤ mseTrainingLoss D ψ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A reconstructor `ψ_θ` solves the empirical MSE training problem over a parametric family
`Family` and indexed dataset `D` if `ψ_θ ∈ Family` minimizes `mseTrainingLoss D`. -/
def IsMSETrainedReconstructor {N_D : ℕ}
    (Family : Set (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (D : Fin N_D → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ψ ∈ Family ∧ ∀ ψ' ∈ Family, mseTrainingLoss D ψ ≤ mseTrainingLoss D ψ'

theorem isMSETrainedReconstructor_def {N_D : ℕ}
    (Family : Set (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)))
    (D : Fin N_D → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsMSETrainedReconstructor Family D ψ ↔
      ψ ∈ Family ∧ ∀ ψ' ∈ Family, mseTrainingLoss D ψ ≤ mseTrainingLoss D ψ' := Iff.rfl

/-- Any reconstructor `ψ ∈ Family` attaining zero empirical MSE loss is a minimizer of
`mseTrainingLoss D` over `Family`. -/
theorem isMSETrainedReconstructor_of_mseTrainingLoss_eq_zero {N_D : ℕ}
    {Family : Set (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))}
    {D : Fin N_D → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hmem : ψ ∈ Family) (hzero : mseTrainingLoss D ψ = 0) :
    IsMSETrainedReconstructor Family D ψ :=
  ⟨hmem, fun ψ' _ ↦ hzero.symm ▸ mseTrainingLoss_nonneg D ψ'⟩

/-- Empirical worst-case noiseless error `\hat{η} = \sup_{x ∈ S_T} ‖ψ(K x) - x‖_2` on a test
set `S_T ⊆ X`. -/
def empiricalInaccuracy (S_T : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  accuracyMeasure S_T K ψ

theorem empiricalInaccuracy_def (S_T : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    empiricalInaccuracy S_T K ψ = accuracyMeasure S_T K ψ := (rfl)

/-- Empirical accuracy `\hat{η}^{-1} = (\sup_{x ∈ S_T} ‖ψ(K x) - x‖_2)^{-1}` on `S_T ⊆ X`. -/
def empiricalAccuracy (S_T : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (empiricalInaccuracy S_T K ψ)⁻¹

theorem empiricalAccuracy_def (S_T : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    empiricalAccuracy S_T K ψ = (empiricalInaccuracy S_T K ψ)⁻¹ := (rfl)

/-- Guarded set of empirical stability difference quotients
`{(E_ψ(x, K x + e x) - \hat{η}) / ‖e x‖ | x ∈ S_T, 0 < ‖e x‖}`, excluding degenerate zero
noise realizations `e x = 0`. -/
def empiricalStabilityRatioSet (S_T : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {r | ∃ x ∈ S_T, 0 < ‖e x‖ ∧
    r = (reconstructingError ψ x (noisyObservation K x (e x)) -
      empiricalInaccuracy S_T K ψ) / ‖e x‖}

theorem mem_empiricalStabilityRatioSet_iff {S_T : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    r ∈ empiricalStabilityRatioSet S_T K ψ e ↔
      ∃ x ∈ S_T, 0 < ‖e x‖ ∧
        r = (reconstructingError ψ x (noisyObservation K x (e x)) -
          empiricalInaccuracy S_T K ψ) / ‖e x‖ := Iff.rfl

/-- Extended-real empirical stability constant `\hat{C}^δ_ψ ∈ [-∞, +∞]`. -/
def empiricalStabilityConstantEReal (S_T : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) '' empiricalStabilityRatioSet S_T K ψ e)

/-- Empirical stability constant `\hat{C}^δ_ψ` over test set `S_T`. -/
def empiricalStabilityConstant (S_T : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup (empiricalStabilityRatioSet S_T K ψ e)

theorem empiricalStabilityConstant_def (S_T : Set (EuclideanSpace ℝ (Fin n)))
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    empiricalStabilityConstant S_T K ψ e = sSup (empiricalStabilityRatioSet S_T K ψ e) := (rfl)

/-- For any finite test set `S_T`, `empiricalStabilityRatioSet S_T K ψ e` is bounded above. -/
theorem bddAbove_empiricalStabilityRatioSet_of_finite
    {S_T : Set (EuclideanSpace ℝ (Fin n))} (hS : S_T.Finite)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    BddAbove (empiricalStabilityRatioSet S_T K ψ e) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (reconstructingError ψ x (noisyObservation K x (e x)) - empiricalInaccuracy S_T K ψ) / ‖e x‖
  refine (hS.image g).bddAbove.mono ?_
  rintro r hr
  rw [mem_empiricalStabilityRatioSet_iff] at hr
  rcases hr with ⟨x, hx, _, rfl⟩
  exact ⟨x, hx, rfl⟩

/-- Empirical noise amplification bound on a finite test set `S_T`: for every `x ∈ S_T`,
`E_ψ(x, K x + e x) ≤ \hat{η} + \hat{C}^δ_ψ ‖e x‖`. -/
theorem reconstructingError_le_add_empiricalStabilityConstant_mul_norm
    {S_T : Set (EuclideanSpace ℝ (Fin n))} (hS : S_T.Finite)
    (K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S_T) :
    reconstructingError ψ x (noisyObservation K x (e x)) ≤
      empiricalInaccuracy S_T K ψ + empiricalStabilityConstant S_T K ψ e * ‖e x‖ := by
  by_cases hex : e x = 0
  · rw [hex, noisyObservation_zero_noise, norm_zero, mul_zero, add_zero, empiricalInaccuracy_def,
      accuracyMeasure_def]
    refine le_csSup (hS.image _).bddAbove ⟨x, hx, rfl⟩
  · have he_pos : 0 < ‖e x‖ := norm_pos_iff.mpr hex
    have hdiv : (reconstructingError ψ x (noisyObservation K x (e x)) -
        empiricalInaccuracy S_T K ψ) / ‖e x‖ ≤ empiricalStabilityConstant S_T K ψ e := by
      rw [empiricalStabilityConstant_def]
      exact le_csSup (bddAbove_empiricalStabilityRatioSet_of_finite hS K ψ e)
        (mem_empiricalStabilityRatioSet_iff.mpr ⟨x, hx, he_pos, rfl⟩)
    rw [div_le_iff₀ he_pos] at hdiv
    linarith

/-- For `S_T ⊆ X`, empirical inaccuracy `\hat{η}` never exceeds true inaccuracy `η`. -/
theorem empiricalInaccuracy_le_accuracyMeasure
    {S_T X : Set (EuclideanSpace ℝ (Fin n))} (hS_nonempty : S_T.Nonempty) (hSX : S_T ⊆ X)
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbdd : BddAbove ((fun x_gt ↦ reconstructingError ψ x_gt (K x_gt)) '' X)) :
    empiricalInaccuracy S_T K ψ ≤ accuracyMeasure X K ψ := by
  rw [empiricalInaccuracy_def, accuracyMeasure_def, accuracyMeasure_def]
  exact csSup_le_csSup hbdd (hS_nonempty.image _) (Set.image_mono hSX)

/-- When `0 < \hat{η}` and `S_T ⊆ X`, true accuracy `η⁻¹` is at most empirical accuracy
`\hat{η}^{-1}`. -/
theorem inv_accuracyMeasure_le_empiricalAccuracy
    {S_T X : Set (EuclideanSpace ℝ (Fin n))} (hSX : S_T ⊆ X)
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbdd : BddAbove ((fun x_gt ↦ reconstructingError ψ x_gt (K x_gt)) '' X))
    (hpos : 0 < empiricalInaccuracy S_T K ψ) :
    (accuracyMeasure X K ψ)⁻¹ ≤ empiricalAccuracy S_T K ψ := by
  have hS_ne : S_T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [empiricalInaccuracy_def, accuracyMeasure_def, h] at hpos
    simp at hpos
  rw [empiricalAccuracy_def]
  exact inv_anti₀ hpos (empiricalInaccuracy_le_accuracyMeasure hS_ne hSX hbdd)

/-- Pointwise comparison between theoretical and empirical stability ratios when `S_T ⊆ X`. -/
theorem theoreticalRatio_le_empiricalRatio
    {S_T X : Set (EuclideanSpace ℝ (Fin n))} (hS_nonempty : S_T.Nonempty) (hSX : S_T ⊆ X)
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbdd : BddAbove ((fun x_gt ↦ reconstructingError ψ x_gt (K x_gt)) '' X))
    (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (reconstructingError ψ x (noisyObservation K x (e x)) - accuracyMeasure X K ψ) / ‖e x‖ ≤
      (reconstructingError ψ x (noisyObservation K x (e x)) - empiricalInaccuracy S_T K ψ) /
        ‖e x‖ := by
  have hle := empiricalInaccuracy_le_accuracyMeasure hS_nonempty hSX hbdd
  exact div_le_div_of_nonneg_right (by linarith) (norm_nonneg (e x))

/-- When `\hat{η} = η` and `‖e x‖ ≤ δ` on `S_T ⊆ X`, the empirical stability constant
`\hat{C}^δ_ψ` is bounded above by the theoretical stability constant `C^δ_ψ`. -/
theorem empiricalStabilityConstant_le_stabilityConstant_of_eq
    {S_T X : Set (EuclideanSpace ℝ (Fin n))} (hSX : S_T ⊆ X)
    {K : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hη : empiricalInaccuracy S_T K ψ = accuracyMeasure X K ψ)
    (he_le : ∀ x ∈ S_T, ‖e x‖ ≤ δ)
    (hne : (empiricalStabilityRatioSet S_T K ψ e).Nonempty)
    (hbdd : BddAbove (stabilityRatioSet X K ψ (accuracyMeasure X K ψ) δ)) :
    empiricalStabilityConstant S_T K ψ e ≤ stabilityConstant X K ψ (accuracyMeasure X K ψ) δ := by
  rw [empiricalStabilityConstant_def, stabilityConstant_def]
  refine csSup_le_csSup hbdd hne ?_
  rintro r hr
  rw [mem_empiricalStabilityRatioSet_iff] at hr
  rcases hr with ⟨x, hx, he_pos, rfl⟩
  rw [hη]
  exact mem_stabilityRatioSet_iff.mpr ⟨x, hSX hx, e x, he_pos, he_le x hx, rfl⟩

end EmpiricalMetrics

/-! ### Joint intended-domain non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityBenchmark

/-- Concrete non-degenerate intended-domain benchmark on `EuclideanSpace ℝ (Fin 2)` jointly
inhabiting the stability–accuracy trade-off, `δ`-stabilizers, composite stabilized bounds, and
Tikhonov StNN / CGLS stabilization:
On `X = closedBall 0 1 ⊆ ℝ^2` with ill-conditioned forward operator `K = (1 / 10) • id` and
exact reconstructor `ψ(y) = 10 • y` (`η = 0`, `C^δ_ψ ≥ 10 > 1`), choosing the Tikhonov StNN
pre-processor `φ = tikhonovDeblurringMinimizer K 1 zero_lt_one` (`‖K‖ / 2 = 1 / 20`, matching 2-step
Tikhonov CGLS `tikhonovCGLSStabilizer K 1 0 2`) stabilizes `ψ̄ = ψ ∘ φ` down to
`C^δ_{ψ̄} ≤ 10 * (1 / 20) = 1 / 2 < 1`. -/
theorem exists_intendedDomain_deblurring_benchmark_finTwo :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2)))
      (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (ψ φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x_gt : EuclideanSpace ℝ (Fin 2)) (δ : ℝ),
      IsCompact X ∧ Convex ℝ X ∧ x_gt ∈ X ∧ 0 < δ ∧
      IsAccurateReconstructor X K ψ 0 ∧
      1 < stabilityConstant X K ψ 0 δ ∧
      φ = tikhonovDeblurringMinimizer K 1 zero_lt_one ∧
      φ = tikhonovCGLSStabilizer K 1 0 2 ∧
      IsDeltaStabilizerWith X K δ φ (‖K.toContinuousLinearMap‖ / (2 * 1)) ∧
      stabilityConstant X K (stabilizedReconstructor ψ φ)
        (accuracyMeasure X K (stabilizedReconstructor ψ φ)) δ ≤ (1 / 2 : ℝ) := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (1 / 10 : ℝ) • LinearMap.id
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ (10 : ℝ) • y
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    tikhonovDeblurringMinimizer K 1 zero_lt_one
  let x_gt : EuclideanSpace ℝ (Fin 2) := 0
  let δ : ℝ := 1 / 10
  have hX_compact : IsCompact X := isCompact_closedBall 0 1
  have hX_conv : Convex ℝ X := convex_closedBall 0 1
  have hx_gt : x_gt ∈ X := Metric.mem_closedBall_self zero_le_one
  have hδ_pos : 0 < δ := by norm_num [δ]
  have hK_clm : K.toContinuousLinearMap = (1 / 10 : ℝ) • ContinuousLinearMap.id ℝ _ := by
    ext v i; simp [K]
  have hK_norm : ‖K.toContinuousLinearMap‖ = 1 / 10 := by
    rw [hK_clm, norm_smul, ContinuousLinearMap.norm_id, Real.norm_of_nonneg (by norm_num), mul_one]
  have hK_lt : ‖K.toContinuousLinearMap‖ < 2 * (1 : ℝ) := by rw [hK_norm]; norm_num
  have hψ_cont : Continuous ψ :=
    (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ (10 : ℝ)).smul continuous_id
  have hψK : ∀ x : EuclideanSpace ℝ (Fin 2), ψ (K x) = x := fun x ↦ by
    dsimp [ψ, K]; rw [smul_smul]; norm_num
  have hη_zero : accuracyMeasure X K ψ = 0 := by
    rw [accuracyMeasure_def]
    have himg : ((fun x ↦ reconstructingError ψ x (K x)) '' X) = {0} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, _, rfl⟩; rw [reconstructingError_eq_zero_iff]; exact hψK x
      · rintro rfl; refine ⟨0, hx_gt, ?_⟩; rw [reconstructingError_eq_zero_iff]; exact hψK 0
    rw [himg, csSup_singleton]
  have hacc : IsAccurateReconstructor X K ψ 0 := by
    rw [← hη_zero]
    exact isAccurateReconstructor_of_isCompact hX_compact K hψ_cont
  have hbdd : BddAbove (stabilityRatioSet X K ψ 0 δ) := by
    refine bddAbove_stabilityRatioSet_of_local_lipschitz (L := 10) hacc.error_le ?_
    intro x _ e _
    rw [noisyObservation_def]
    dsimp [ψ]
    rw [← smul_sub, add_sub_cancel_left, norm_smul]
    norm_num
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv_norm : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have hKv_norm : ‖K v‖ = 1 / 10 := by
    dsimp [K]
    rw [norm_smul, hv_norm, Real.norm_of_nonneg (by norm_num), mul_one]
  have hC_ge : (10 : ℝ) ≤ stabilityConstant X K ψ 0 δ := by
    have hdiv := div_le_stabilityConstant hbdd hx_gt
      (e := K v) (by rw [hKv_norm]; norm_num) (by rw [hKv_norm])
    have herr : reconstructingError ψ x_gt (noisyObservation K x_gt (K v)) = 1 := by
      rw [reconstructingError_def, noisyObservation_def]
      dsimp [x_gt]
      rw [map_zero, zero_add, sub_zero, hψK v, hv_norm]
    rw [herr, hKv_norm] at hdiv
    linarith
  have hφ_cgls : φ = tikhonovCGLSStabilizer K 1 0 2 :=
    (funext (tikhonovCGLSStabilizer_eq_tikhonovDeblurringMinimizer K 1 zero_lt_one 0 le_rfl)).symm
  have hφ_stab : IsDeltaStabilizerWith X K δ φ (‖K.toContinuousLinearMap‖ / (2 * 1)) :=
    isDeltaStabilizer_tikhonovDeblurringMinimizer X K δ 1 zero_lt_one hK_lt
  have hacc_bar :
      IsAccurateReconstructor X K (stabilizedReconstructor ψ φ)
        (accuracyMeasure X K (stabilizedReconstructor ψ φ)) :=
    isAccurateReconstructor_of_isCompact hX_compact K
      (by rw [stabilizedReconstructor_def]; exact hψ_cont.comp hφ_stab.continuous_stabilizer)
  have hC_bar :
      stabilityConstant X K (stabilizedReconstructor ψ φ)
        (accuracyMeasure X K (stabilizedReconstructor ψ φ)) δ ≤ (1 / 2 : ℝ) := by
    have hle := stabilityConstant_stabilizedReconstructor_le
      (L_ψ := 10) (L_φ := ‖K.toContinuousLinearMap‖ / (2 * 1))
      (by norm_num) hacc_bar
      (fun x _ e _ ↦ by dsimp [ψ]; rw [← smul_sub, norm_smul]; norm_num)
      hφ_stab.hasStabilizerConstant
    rw [hK_norm] at hle
    linarith
  exact ⟨X, K, ψ, φ, x_gt, δ, hX_compact, hX_conv, hx_gt, hδ_pos, hacc,
    by linarith, rfl, hφ_cgls, hφ_stab, hC_bar⟩

end NonVacuityBenchmark

end Papers.arxiv_2305_19774
