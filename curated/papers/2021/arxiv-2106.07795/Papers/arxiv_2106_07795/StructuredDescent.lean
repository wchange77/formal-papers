module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abinash Nayak, "Interpretation of
   Plug-and-Play (PnP) algorithms from a different angle", arXiv:2106.07795,
   https://arxiv.org/abs/2106.07795. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.LandweberRegularization
public import PaperLib.Analysis.InnerProductSpace.Tikhonov
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Structured Descent Directions, Semi-Iterative Regularization, and Variational Splitting

Formalizes Sections 1 and 2 of Abinash Nayak,
*Interpretation of Plug-and-Play (PnP) algorithms from a different angle*
(`arXiv:2106.07795v1`, https://arxiv.org/abs/2106.07795, dedicated to the public domain under
CC0 1.0).

## Main declarations

* **Section 1.1 — Least-squares inverse problems and ill-conditioning**:
  `Papers.arxiv_2106_07795.lsDiscrepancy`, `Papers.arxiv_2106_07795.lsGrad`,
  `Papers.arxiv_2106_07795.hasGradientAt_lsDiscrepancy`,
  `Papers.arxiv_2106_07795.gradient_lsDiscrepancy`,
  `Papers.arxiv_2106_07795.hasGradientAt_half_lsDiscrepancy`,
  `Papers.arxiv_2106_07795.isMinOn_lsDiscrepancy_univ_iff`,
  `Papers.arxiv_2106_07795.isMinNormLeastSquares_iff_mem_orthogonal_ker`,
  `Papers.arxiv_2106_07795.eq_of_isMinOn_lsDiscrepancy_of_mem_orthogonal_ker`,
  `Papers.arxiv_2106_07795.exists_lsDiscrepancy_eq_zero_iff_mem_range`,
  `Papers.arxiv_2106_07795.ker_coe_eq_bot_iff_injective`,
  `Papers.arxiv_2106_07795.lsDiscrepancy_eq_zero_unique_iff_ker_eq_bot`,
  `Papers.arxiv_2106_07795.eq_of_isMinOn_lsDiscrepancy_of_injective`,
  `Papers.arxiv_2106_07795.illConditioned_amplification`,
  `Papers.arxiv_2106_07795.illConditioned_amplification_gt_mul`.
* **Sections 1.2 & 1.3 — Variational Tikhonov splitting and non-proximal denoisers**:
  `Papers.arxiv_2106_07795.tikhonovVarObj`,
  `Papers.arxiv_2106_07795.hasGradientAt_tikhonovVarObj`,
  `Papers.arxiv_2106_07795.eq_of_isMinOn_tikhonovVarObj_of_strictConvexOn`,
  `Papers.arxiv_2106_07795.tikhonovGradStep`, `Papers.arxiv_2106_07795.tikhonovGradIter`,
  `Papers.arxiv_2106_07795.proxGradStep_tikhonovVarObj_eq_self_iff_isMinOn`,
  `Papers.arxiv_2106_07795.admmVarStep`,
  `Papers.arxiv_2106_07795.isMinOn_tikhonovVarObj_of_admmVarStep_fixedPoint`,
  `Papers.arxiv_2106_07795.setOf_exists_admmVarStep_fixedPoint_eq_isMinOn`,
  `Papers.arxiv_2106_07795.rot90Denoiser`, `Papers.arxiv_2106_07795.isometry_rot90Denoiser`,
  `Papers.arxiv_2106_07795.lipschitzWith_one_rot90Denoiser`,
  `Papers.arxiv_2106_07795.rot90Denoiser_ne_proximalOp`.
* **Sections 2.1 & 2.2 — Landweber semi-iterative regularization and solution families**:
  `Papers.arxiv_2106_07795.landweberGradStep`, `Papers.arxiv_2106_07795.landweberGradIter`,
  `Papers.arxiv_2106_07795.landweberConstIter`,
  `Papers.arxiv_2106_07795.lsDiscrepancy_landweberGradStep_eq`,
  `Papers.arxiv_2106_07795.lsDiscrepancy_landweberGradStep_lt`,
  `Papers.arxiv_2106_07795.landweberConstIter_eq_scaled_landweberIter`,
  `Papers.arxiv_2106_07795.landweberConstIter_sub_landweberConstIter`,
  `Papers.arxiv_2106_07795.norm_landweberConstIter_sub_landweberConstIter_le`,
  `Papers.arxiv_2106_07795.norm_landweberConstIter_sub_le`,
  `Papers.arxiv_2106_07795.tendsto_landweberConstIter_exact`,
  `Papers.arxiv_2106_07795.tendsto_landweberConstIter_of_earlyStop`,
  `Papers.arxiv_2106_07795.tikhonovFamily1`, `Papers.arxiv_2106_07795.tikhonovFamily2`,
  `Papers.arxiv_2106_07795.tikhonovFamily2_subset_tikhonovFamily1`,
  `Papers.arxiv_2106_07795.landweberFamily`.
* **Section 2.3 — Structured iterations, proximity/residual bounds, `ℐ₃`, and FBS directions**:
  `Papers.arxiv_2106_07795.IsDescentDir`,
  `Papers.arxiv_2106_07795.hasDerivAt_along_dir_of_hasGradientAt`,
  `Papers.arxiv_2106_07795.inner_grad_lt_zero_of_isDescentDir`,
  `Papers.arxiv_2106_07795.eventually_apply_lt_of_isDescentDir`,
  `Papers.arxiv_2106_07795.iterFromSteps`,
  `Papers.arxiv_2106_07795.erratum1_proximity_sum_sq_counterexample`,
  `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_le`,
  `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_sq_le`,
  `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_sq_le_of_eq_init`,
  `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_sq_le_mul_eps`,
  `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_sq_le_mul_eps_of_eq_init`,
  `Papers.arxiv_2106_07795.tendsto_structured_of_tendsto_landweber_of_mul_sq_tendsto_zero`,
  `Papers.arxiv_2106_07795.erratum2_residual_sq_add_counterexample`,
  `Papers.arxiv_2106_07795.norm_sub_apply_le_of_norm_sub_sq_le`,
  `Papers.arxiv_2106_07795.lsDiscrepancy_le_sq_add_of_norm_sub_sq_le`,
  `Papers.arxiv_2106_07795.lsDiscrepancy_le_young_of_norm_sub_sq_le`,
  `Papers.arxiv_2106_07795.lsDiscrepancy_le_two_mul_of_norm_sub_sq_le`,
  `Papers.arxiv_2106_07795.structuredFamilyI3`,
  `Papers.arxiv_2106_07795.landweberGradIter_mem_structuredFamilyI3`,
  `Papers.arxiv_2106_07795.landweberFamily_subset_structuredFamilyI3`,
`Papers.arxiv_2106_07795.exists_tikhonovGradIter_not_mem_tikhonovFamily1_and_structuredFamilyI3`,
  `Papers.arxiv_2106_07795.not_subset_structuredFamilyI3_tikhonovFamily1`,
  `Papers.arxiv_2106_07795.not_subset_tikhonovFamily1_structuredFamilyI3`,
  `Papers.arxiv_2106_07795.proxStepDir`, `Papers.arxiv_2106_07795.proxStepDir_eq_add`,
  `Papers.arxiv_2106_07795.inner_proxStepDir_ge`,
  `Papers.arxiv_2106_07795.isDescentDir_proxStepDir_of_norm_lt`.

## Source correspondence

* Section 1.1, Eqs. (1.1)–(1.2) (lines 141–149).
* Sections 1.2–1.3, Eqs. (1.3)–(1.8) (lines 150–194, 542).
* Sections 2.1–2.2, Eqs. (2.1)–(2.3) (lines 213–260).
* Section 2.3, Eqs. (2.6)–(2.13) (lines 261–333).

## Formalization Notes

Two minor inequality discrepancies in Section 2.3 of `arXiv:2106.07795v1` are documented with
explicit full-rank counterexamples on `EuclideanSpace ℝ (Fin 2)` and sharp repaired bounds:
1. Equation `(2.8)` (line 274) omits the Cauchy–Schwarz factor `(k + 1)` when squaring the `k`-step
   sum of step perturbations (`Papers.arxiv_2106_07795.erratum1_proximity_sum_sq_counterexample`,
   repaired by `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_le`,
   `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_sq_le`, and
   `Papers.arxiv_2106_07795.norm_iterFromSteps_sub_sq_le_mul_eps` with `C(k) = (k + 1) ^ 2`).
2. Equation `(2.10)` (line 284) omits the cross term when squaring
   `‖A z_k - b_δ‖ ≤ ‖A x_k - b_δ‖ + ‖A (z_k - x_k)‖`
   (`Papers.arxiv_2106_07795.erratum2_residual_sq_add_counterexample`, repaired by
   `Papers.arxiv_2106_07795.lsDiscrepancy_le_sq_add_of_norm_sub_sq_le` and
   `Papers.arxiv_2106_07795.lsDiscrepancy_le_young_of_norm_sub_sq_le`).
-/

public section

namespace Papers.arxiv_2106_07795

open Filter Set Topology
open scoped InnerProductSpace NNReal Gradient

/-! ### 1. Least-Squares Discrepancy, Normal Equations, and Ill-Conditioning -/

section LeastSquaresSeminormed

variable {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- The least-squares data-discrepancy functional `x ↦ ‖A x - b‖ ^ 2`. -/
@[nolint defsWithUnderscore]
def lsDiscrepancy (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) : ℝ := ‖A x - b‖ ^ 2
theorem lsDiscrepancy_def (A : H₁ →L[ℝ] H₂) (b : H₂) :
    lsDiscrepancy A b = fun x ↦ ‖A x - b‖ ^ 2 := by rfl
@[simp, grind =] theorem lsDiscrepancy_apply (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) :
    lsDiscrepancy A b x = ‖A x - b‖ ^ 2 := by rfl

/-- The least-squares discrepancy is everywhere nonnegative. -/
theorem lsDiscrepancy_nonneg (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) :
    0 ≤ lsDiscrepancy A b x := sq_nonneg _

/-- Identity `lsDiscrepancy A b x = 2 * A.affineMisfit 0 b x`. -/
theorem lsDiscrepancy_eq_two_mul_affineMisfit (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) :
    lsDiscrepancy A b x = 2 * A.affineMisfit 0 b x := by
  rw [lsDiscrepancy_apply, A.affineMisfit_apply, zero_add, norm_sub_rev]; ring

/-- Convexity of `lsDiscrepancy A b` on `Set.univ`. -/
theorem convexOn_lsDiscrepancy (A : H₁ →L[ℝ] H₂) (b : H₂) :
    ConvexOn ℝ Set.univ (lsDiscrepancy A b) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  simp only [lsDiscrepancy_apply, smul_eq_mul]
  have haff : A (a • x + c • y) - b = a • (A x - b) + c • (A y - b) := by
    have hb : a • b + c • b = b := by rw [← add_smul, hac, one_smul]
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub]; nth_rw 1 [← hb]; abel
  have htri : ‖a • (A x - b) + c • (A y - b)‖ ≤ a * ‖A x - b‖ + c * ‖A y - b‖ :=
    (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc])
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖A x - b‖ ^ 2 + c * ‖A y - b‖ ^ 2 - (a * ‖A x - b‖ + c * ‖A y - b‖) ^ 2 =
      a * c * (‖A x - b‖ - ‖A y - b‖) ^ 2 := by
    linear_combination (a * ‖A x - b‖ ^ 2 + c * ‖A y - b‖ ^ 2) * hac.symm
  rw [haff]; nlinarith [sq_nonneg (‖A x - b‖ - ‖A y - b‖), mul_nonneg ha hc]

/-- Quantitative ill-conditioning amplification along a small singular/gain pair `A u = σ • v`. -/
theorem illConditioned_amplification (A : H₁ →L[ℝ] H₂) {u x_dag : H₁} {v b : H₂} {σ δ : ℝ}
    (hAu : A u = σ • v) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (hx : A x_dag = b) :
    ‖b - (b + δ • v)‖ = δ ∧ A (x_dag + (δ / σ) • u) = b + δ • v ∧
      ‖(x_dag + (δ / σ) • u) - x_dag‖ = δ / σ :=
  ⟨by rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ, hv, mul_one],
   by rw [map_add, map_smul, hx, hAu, smul_smul, div_mul_cancel₀ _ hσ.ne'],
   by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hδ hσ.le), hu, mul_one]⟩

omit [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂] in
/-- Whenever `0 < δ`, `0 < M`, and `σ < 1 / M`, `‖(x_dag + (δ / σ) • u) - x_dag‖ > M * δ`. -/
theorem illConditioned_amplification_gt_mul {u : H₁} (x_dag : H₁) {σ δ M : ℝ}
    (hu : ‖u‖ = 1) (hσ : 0 < σ) (hδ : 0 < δ) (hM : 0 < M) (hσ_lt : σ < 1 / M) :
    M * δ < ‖(x_dag + (δ / σ) • u) - x_dag‖ := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_pos hδ hσ).le, hu, mul_one,
    lt_div_iff₀ hσ]
  nlinarith [(lt_div_iff₀' hM).mp hσ_lt]

end LeastSquaresSeminormed

section LeastSquaresNormed

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- Zero-residual characterization of the least-squares discrepancy: `lsDiscrepancy A b x = 0`
if and only if `A x = b`. -/
@[grind =] theorem lsDiscrepancy_eq_zero_iff (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) :
    lsDiscrepancy A b x = 0 ↔ A x = b := by
  rw [lsDiscrepancy_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Hadamard existence criterion: `(∃ x, lsDiscrepancy A b x = 0) ↔ b ∈ Set.range A`. -/
theorem exists_lsDiscrepancy_eq_zero_iff_mem_range (A : H₁ →L[ℝ] H₂) (b : H₂) :
    (∃ x : H₁, lsDiscrepancy A b x = 0) ↔ b ∈ Set.range A := by
  simp only [lsDiscrepancy_eq_zero_iff, Set.mem_range]

/-- Hadamard uniqueness criterion: `LinearMap.ker (A : H₁ →ₗ[ℝ] H₂) = ⊥ ↔ Function.Injective A`. -/
theorem ker_coe_eq_bot_iff_injective (A : H₁ →L[ℝ] H₂) :
    LinearMap.ker (A : H₁ →ₗ[ℝ] H₂) = ⊥ ↔ Function.Injective A := LinearMap.ker_eq_bot

/-- Uniqueness of zero-discrepancy solutions across all `b` is equivalent to `ker A = ⊥`. -/
theorem lsDiscrepancy_eq_zero_unique_iff_ker_eq_bot (A : H₁ →L[ℝ] H₂) :
    (∀ (b : H₂) (x₁ x₂ : H₁),
      lsDiscrepancy A b x₁ = 0 → lsDiscrepancy A b x₂ = 0 → x₁ = x₂) ↔
      LinearMap.ker (A : H₁ →ₗ[ℝ] H₂) = ⊥ := by
  rw [ker_coe_eq_bot_iff_injective]
  refine ⟨fun h x₁ x₂ hx ↦ h (A x₂) x₁ x₂ (by simp [hx]) (by simp), fun hinj b x₁ x₂ h₁ h₂ ↦ ?_⟩
  rw [lsDiscrepancy_eq_zero_iff] at h₁ h₂; exact hinj (h₁.trans h₂.symm)

end LeastSquaresNormed

section LeastSquaresHilbert

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Scaled least-squares gradient `x ↦ A.adjoint (A x - b)`. -/
@[nolint defsWithUnderscore]
noncomputable def lsGrad (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) : H₁ := A.adjoint (A x - b)
theorem lsGrad_def (A : H₁ →L[ℝ] H₂) (b : H₂) : lsGrad A b = fun x ↦ A.adjoint (A x - b) := by rfl
@[simp, grind =] theorem lsGrad_apply (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) :
    lsGrad A b x = A.adjoint (A x - b) := by rfl

/-- `lsGrad A b x = 0` iff `A.IsNormalSolution 0 b x`. -/
theorem lsGrad_eq_zero_iff_isNormalSolution (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) :
    lsGrad A b x = 0 ↔ A.IsNormalSolution 0 b x := by
  rw [lsGrad_apply, map_sub, sub_eq_zero, A.isNormalSolution_iff, sub_zero]

/-- Fréchet gradient of `z ↦ (1 / 2) * lsDiscrepancy A b z` at `x` is `lsGrad A b x`. -/
theorem hasGradientAt_half_lsDiscrepancy (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * lsDiscrepancy A b z) (lsGrad A b x) x := by
  have hfun : (fun z ↦ (1 / 2 : ℝ) * lsDiscrepancy A b z) = A.affineMisfit 0 b := by
    ext z; rw [lsDiscrepancy_eq_two_mul_affineMisfit]; ring
  have hgrad : -(A.adjoint (b - (0 + A x))) = lsGrad A b x := by
    rw [lsGrad_apply, zero_add, ← map_neg, neg_sub]
  simpa only [hfun, hgrad] using A.hasGradientAt_affineMisfit 0 b x

/-- Fréchet gradient of `lsDiscrepancy A b` at `x` is `(2 : ℝ) • lsGrad A b x`. -/
theorem hasGradientAt_lsDiscrepancy (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) :
    HasGradientAt (lsDiscrepancy A b) ((2 : ℝ) • lsGrad A b x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : lsDiscrepancy A b = fun z ↦ (2 : ℝ) * ((1 / 2 : ℝ) * lsDiscrepancy A b z) := by
    ext z; ring
  rw [hfun]
  exact ((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_half_lsDiscrepancy A b x)).const_mul
    (2 : ℝ)).congr_fderiv (by ext v; simp [InnerProductSpace.toDual_apply_apply])

/-- Explicit formula `∇ (lsDiscrepancy A b) x = (2 : ℝ) • lsGrad A b x`. -/
theorem gradient_lsDiscrepancy (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) :
    ∇ (lsDiscrepancy A b) x = (2 : ℝ) • lsGrad A b x :=
  (hasGradientAt_lsDiscrepancy A b x).gradient

/-- Normal-equation characterization of global minimizers of `lsDiscrepancy A b`. -/
theorem isMinOn_lsDiscrepancy_univ_iff (A : H₁ →L[ℝ] H₂) (b : H₂) (x : H₁) :
    IsMinOn (lsDiscrepancy A b) Set.univ x ↔ A.adjoint (A x) = A.adjoint b := by
  rw [isMinOn_univ_iff]
  have heq : (∀ z, lsDiscrepancy A b x ≤ lsDiscrepancy A b z) ↔
      (∀ z, A.affineMisfit 0 b x ≤ A.affineMisfit 0 b z) :=
    forall_congr' fun z ↦ by
      rw [lsDiscrepancy_eq_two_mul_affineMisfit, lsDiscrepancy_eq_two_mul_affineMisfit]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, ← A.isNormalSolution_iff_forall_affineMisfit_le, A.isNormalSolution_iff, sub_zero]

/-- Characterization of minimal-norm least-squares solutions via `(LinearMap.ker A)ᗮ`. -/
theorem isMinNormLeastSquares_iff_mem_orthogonal_ker (A : H₁ →L[ℝ] H₂) (b : H₂) (x_dag : H₁) :
    (IsMinOn (lsDiscrepancy A b) Set.univ x_dag ∧
        ∀ z, IsMinOn (lsDiscrepancy A b) Set.univ z → ‖x_dag‖ ≤ ‖z‖) ↔
      IsMinOn (lsDiscrepancy A b) Set.univ x_dag ∧
        x_dag ∈ (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂))ᗮ := by
  refine and_congr_right fun hmin ↦ ⟨fun hnorm ↦ ?_, fun horth z hz ↦ ?_⟩
  · rw [Submodule.mem_orthogonal]; intro w hw
    have hAw : A w = 0 := hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
      set t : ℝ := ⟪w, x_dag⟫_ℝ / ‖w‖ ^ 2
      have hz_min : IsMinOn (lsDiscrepancy A b) Set.univ (x_dag - t • w) := by
        rw [isMinOn_lsDiscrepancy_univ_iff] at hmin ⊢
        rw [map_sub, map_smul, hAw, smul_zero, sub_zero, hmin]
      have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hnorm _ hz_min)
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, real_inner_comm w x_dag] at hle
      have hcalc : -2 * (t * ⟪w, x_dag⟫_ℝ) + t ^ 2 * ‖w‖ ^ 2 = -(⟪w, x_dag⟫_ℝ ^ 2 / ‖w‖ ^ 2) := by
        dsimp only [t]; field_simp [hw_pos.ne']; ring
      have hsq0 : ⟪w, x_dag⟫_ℝ ^ 2 ≤ 0 :=
        ((div_nonpos_iff.mp (by linarith : ⟪w, x_dag⟫_ℝ ^ 2 / ‖w‖ ^ 2 ≤ 0)).resolve_left
          fun ⟨_, hneg⟩ ↦ absurd hneg (not_le_of_gt hw_pos)).1
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  · have hker : z - x_dag ∈ LinearMap.ker (A : H₁ →ₗ[ℝ] H₂) := by
      rw [← A.ker_gramOp, LinearMap.mem_ker]
      change A.adjoint (A (z - x_dag)) = 0
      rw [map_sub, map_sub, (isMinOn_lsDiscrepancy_univ_iff A b z).mp hz,
        (isMinOn_lsDiscrepancy_univ_iff A b x_dag).mp hmin, sub_self]
    have hinner : ⟪x_dag, z - x_dag⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp horth _ hker
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [show z = x_dag + (z - x_dag) by abel, norm_add_sq_real, hinner]
    linarith [sq_nonneg ‖z - x_dag‖]

/-- Uniqueness of the minimal-norm least-squares solution in `(LinearMap.ker A)ᗮ`. -/
theorem eq_of_isMinOn_lsDiscrepancy_of_mem_orthogonal_ker (A : H₁ →L[ℝ] H₂) {b : H₂}
    {x₁ x₂ : H₁} (hmin₁ : IsMinOn (lsDiscrepancy A b) Set.univ x₁)
    (horth₁ : x₁ ∈ (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂))ᗮ)
    (hmin₂ : IsMinOn (lsDiscrepancy A b) Set.univ x₂)
    (horth₂ : x₂ ∈ (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂))ᗮ) : x₁ = x₂ := by
  let K : Submodule ℝ H₁ := LinearMap.ker (A : H₁ →ₗ[ℝ] H₂)
  have hker : x₁ - x₂ ∈ K := by
    dsimp only [K]; rw [← A.ker_gramOp, LinearMap.mem_ker]
    change A.adjoint (A (x₁ - x₂)) = 0
    rw [map_sub, map_sub, (isMinOn_lsDiscrepancy_univ_iff A b x₁).mp hmin₁,
      (isMinOn_lsDiscrepancy_univ_iff A b x₂).mp hmin₂, sub_self]
  have hbot : x₁ - x₂ ∈ (⊥ : Submodule ℝ H₁) := by
    rw [← K.orthogonal_disjoint.eq_bot]; exact ⟨hker, Submodule.sub_mem _ horth₁ horth₂⟩
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp hbot)

/-- When `A` is injective, `lsDiscrepancy A b` has at most one global minimizer. -/
theorem eq_of_isMinOn_lsDiscrepancy_of_injective {A : H₁ →L[ℝ] H₂} (hinj : Function.Injective A)
    {b : H₂} {x₁ x₂ : H₁} (h₁ : IsMinOn (lsDiscrepancy A b) Set.univ x₁)
    (h₂ : IsMinOn (lsDiscrepancy A b) Set.univ x₂) : x₁ = x₂ := by
  have hker : LinearMap.ker (A : H₁ →ₗ[ℝ] H₂) = ⊥ := (ker_coe_eq_bot_iff_injective A).mpr hinj
  refine eq_of_isMinOn_lsDiscrepancy_of_mem_orthogonal_ker A h₁ ?_ h₂ ?_ <;> simp [hker]

end LeastSquaresHilbert

/-! ### 2. Variational Tikhonov Objective, Proximal Splitting, and Non-Proximal Denoisers -/

section VariationalTikhonov

/-- General penalized variational Tikhonov objective `x ↦ D x + lam * R x`. -/
@[nolint defsWithUnderscore]
def tikhonovVarObj {X : Type*} (D R : X → ℝ) (lam : ℝ) (x : X) : ℝ := D x + lam * R x
theorem tikhonovVarObj_def {X : Type*} (D R : X → ℝ) (lam : ℝ) :
    tikhonovVarObj D R lam = fun x ↦ D x + lam * R x := by rfl
@[simp, grind =] theorem tikhonovVarObj_apply {X : Type*} (D R : X → ℝ) (lam : ℝ) (x : X) :
    tikhonovVarObj D R lam x = D x + lam * R x := by rfl
/-- At zero regularization weight `lam = 0`, `tikhonovVarObj D R 0 x` reduces to `D x`. -/
@[grind =] theorem tikhonovVarObj_zero_lam {X : Type*} (D R : X → ℝ) (x : X) :
    tikhonovVarObj D R 0 x = D x := by simp [tikhonovVarObj_apply]

/-- Bridge from `tikhonovVarObj` with quadratic data/prior to `tikhonovFunctional`. -/
theorem tikhonovVarObj_lsDiscrepancy_eq_tikhonovFunctional {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (A : H₁ →L[ℝ] H₂) (b : H₂) (F : H₁) (lam : ℝ) (x : H₁) :
    tikhonovVarObj (lsDiscrepancy A b) (fun z ↦ ‖z - F‖ ^ 2) lam x =
      A.tikhonovFunctional b F lam x := by
  rw [tikhonovVarObj_apply, lsDiscrepancy_apply, A.tikhonovFunctional_def]

/-- Gradient sum rule for `tikhonovVarObj D R lam`. -/
theorem hasGradientAt_tikhonovVarObj {H₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] {D R : H₁ → ℝ} {gD gR : H₁} {x : H₁}
    (lam : ℝ) (hD : HasGradientAt D gD x) (hR : HasGradientAt R gR x) :
    HasGradientAt (tikhonovVarObj D R lam) (gD + lam • gR) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((hasGradientAt_iff_hasFDerivAt.mp hD).add
    ((hasGradientAt_iff_hasFDerivAt.mp hR).const_mul lam)).congr_fderiv
    (by ext v; simp [InnerProductSpace.toDual_apply_apply])

section ModuleTikhonov

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Strict convexity of `tikhonovVarObj D R lam` when `D` is strictly convex, `R` is convex, and
`0 ≤ lam`. -/
theorem strictConvexOn_tikhonovVarObj_of_left {D R : E → ℝ} {lam : ℝ}
    (hD : StrictConvexOn ℝ Set.univ D) (hR : ConvexOn ℝ Set.univ R) (hlam : 0 ≤ lam) :
    StrictConvexOn ℝ Set.univ (tikhonovVarObj D R lam) := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simpa [tikhonovVarObj_def] using hD
  · exact hD.add_convexOn (hR.smul hpos.le)

/-- Uniqueness of global minimizers of `tikhonovVarObj D R lam` under strict convexity. -/
theorem eq_of_isMinOn_tikhonovVarObj_of_strictConvexOn {D R : E → ℝ} {lam : ℝ}
    (hD : StrictConvexOn ℝ Set.univ D) (hR : ConvexOn ℝ Set.univ R) (hlam : 0 ≤ lam) {x₁ x₂ : E}
    (hx₁ : IsMinOn (tikhonovVarObj D R lam) Set.univ x₁)
    (hx₂ : IsMinOn (tikhonovVarObj D R lam) Set.univ x₂) : x₁ = x₂ :=
  (strictConvexOn_tikhonovVarObj_of_left hD hR hlam).eq_of_isMinOn hx₁ hx₂ (mem_univ x₁)
    (mem_univ x₂)

/-- Explicit gradient-descent step `x ↦ x - τ • (gD x + lam • gR x)` for `tikhonovVarObj`. -/
@[nolint defsWithUnderscore]
def tikhonovGradStep (gD gR : E → E) (lam τ : ℝ) (x : E) : E := x - τ • (gD x + lam • gR x)
theorem tikhonovGradStep_def (gD gR : E → E) (lam τ : ℝ) :
    tikhonovGradStep gD gR lam τ = fun x ↦ x - τ • (gD x + lam • gR x) := by rfl
@[simp, grind =] theorem tikhonovGradStep_apply (gD gR : E → E) (lam τ : ℝ) (x : E) :
    tikhonovGradStep gD gR lam τ x = x - τ • (gD x + lam • gR x) := by rfl
/-- At zero regularization weight `lam = 0`, `tikhonovGradStep` reduces to an unpenalized gradient
step along `gD`. -/
@[grind =] theorem tikhonovGradStep_zero_lam (gD gR : E → E) (τ : ℝ) (x : E) :
    tikhonovGradStep gD gR 0 τ x = x - τ • gD x := by simp [tikhonovGradStep_apply]

/-- Recursive sequence of smooth variational Tikhonov gradient iterates starting from `x₀`. -/
@[nolint defsWithUnderscore]
def tikhonovGradIter (gD gR : E → E) (lam : ℝ) (τ : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => tikhonovGradStep gD gR lam (τ k) (tikhonovGradIter gD gR lam τ x₀ k)
theorem tikhonovGradIter_def (gD gR : E → E) (lam : ℝ) (τ : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    tikhonovGradIter gD gR lam τ x₀ k =
      Nat.casesOn k x₀ (fun m ↦ tikhonovGradStep gD gR lam (τ m)
        (tikhonovGradIter gD gR lam τ x₀ m)) := by cases k <;> rfl
@[simp, grind =] theorem tikhonovGradIter_zero (gD gR : E → E) (lam : ℝ) (τ : ℕ → ℝ) (x₀ : E) :
    tikhonovGradIter gD gR lam τ x₀ 0 = x₀ := by rfl
@[simp, grind =] theorem tikhonovGradIter_succ (gD gR : E → E) (lam : ℝ) (τ : ℕ → ℝ) (x₀ : E)
    (k : ℕ) :
    tikhonovGradIter gD gR lam τ x₀ (k + 1) =
      tikhonovGradStep gD gR lam (τ k) (tikhonovGradIter gD gR lam τ x₀ k) := by rfl

end ModuleTikhonov

end VariationalTikhonov

section SplittingAndNonProximal

private lemma isProperPotential_coe {E : Type*} [Zero E] (f : E → ℝ) :
    VariationalAnalysis.IsProperPotential (fun w ↦ (f w : EReal)) :=
  ⟨fun w ↦ EReal.coe_ne_bot (f w), 0, EReal.coe_ne_top (f 0)⟩

private lemma convex_epigraph_coe {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : Convex ℝ {q : E × ℝ | (f q.1 : EReal) ≤ q.2} := by
  convert hf.convex_epigraph using 1; ext ⟨w, r⟩; simp [EReal.coe_le_coe_iff]

private lemma lowerSemicontinuous_coe {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : Continuous f) : LowerSemicontinuous (fun w ↦ (f w : EReal)) :=
  (continuous_coe_real_ereal.comp hf).lowerSemicontinuous

private lemma hasFDerivAt_innerSL_of_hasGradientAt {H₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] {f : H₁ → ℝ} {g x : H₁}
    (hf : HasGradientAt f g x) : HasFDerivAt f (innerSL ℝ g) x :=
  (hasGradientAt_iff_hasFDerivAt.mp hf).congr_fderiv
    (by ext v; simp [InnerProductSpace.toDual_apply_apply])

/-- Scaled variational ADMM operator mapping `(x, z, u)` to `(x', z', u')`, where
`x' = prox_{ρ⁻¹ D}(z - u)`, `z' = prox_{(lam / ρ) R}(x' + u)`, and `u' = u + x' - z'`. -/
@[nolint defsWithUnderscore]
noncomputable def admmVarStep {E : Type*} [SeminormedAddCommGroup E]
    (D R : E → ℝ) (lam ρ : ℝ≥0) (s : E × E × E) : E × E × E :=
  let x' := VariationalAnalysis.proximalOp (fun w ↦ (D w : EReal)) ρ⁻¹ (s.2.1 - s.2.2)
  let z' := VariationalAnalysis.proximalOp (fun w ↦ (R w : EReal)) (lam / ρ) (x' + s.2.2)
  (x', z', s.2.2 + x' - z')
theorem admmVarStep_def {E : Type*} [SeminormedAddCommGroup E]
    (D R : E → ℝ) (lam ρ : ℝ≥0) (s : E × E × E) :
    admmVarStep D R lam ρ s =
      (let x' := VariationalAnalysis.proximalOp (fun w ↦ (D w : EReal)) ρ⁻¹ (s.2.1 - s.2.2)
       let z' := VariationalAnalysis.proximalOp (fun w ↦ (R w : EReal)) (lam / ρ) (x' + s.2.2)
       (x', z', s.2.2 + x' - z')) := by rfl
@[simp, grind =] theorem admmVarStep_apply {E : Type*} [SeminormedAddCommGroup E]
    (D R : E → ℝ) (lam ρ : ℝ≥0) (x z u : E) :
    admmVarStep D R lam ρ (x, z, u) =
      (let x' := VariationalAnalysis.proximalOp (fun w ↦ (D w : EReal)) ρ⁻¹ (z - u)
       let z' := VariationalAnalysis.proximalOp (fun w ↦ (R w : EReal)) (lam / ρ) (x' + u)
       (x', z', u + x' - z')) := by rfl

section HilbertSplitting

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]

/-- Fixed-point optimality bridge for variational forward–backward splitting (`proxGradStep`). -/
theorem proxGradStep_tikhonovVarObj_eq_self_iff_isMinOn {D R : H₁ → ℝ} {gD : H₁ → H₁}
    {lam : ℝ} {τ : ℝ≥0} (hD_conv : ConvexOn ℝ Set.univ D)
    (hD_grad : ∀ w, HasGradientAt D (gD w) w) (hR_conv : ConvexOn ℝ Set.univ R)
    (hR_cont : Continuous R) (hlam : 0 ≤ lam) (hτ : 0 < τ) (x : H₁) :
    TauCeti.proxGradStep gD (fun w ↦ ((lam * R w : ℝ) : EReal)) τ x = x ↔
      IsMinOn (tikhonovVarObj D R lam) Set.univ x := by
  have hD_fderiv := fun w ↦ hasFDerivAt_innerSL_of_hasGradientAt (hD_grad w)
  rw [TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le
    (TauCeti.isProper_coe (fun w ↦ lam * R w))
    (lowerSemicontinuous_coe (continuous_const.mul hR_cont))
    (convex_epigraph_coe (hR_conv.smul hlam)) hτ hD_conv hD_fderiv x, isMinOn_univ_iff]
  exact forall_congr' fun z ↦ by
    rw [TauCeti.erealCompositeObj_coe, TauCeti.erealCompositeObj_coe, EReal.coe_le_coe_iff,
      tikhonovVarObj_apply, tikhonovVarObj_apply]

/-- **Variational ADMM fixed-point optimality and `ρ`-invariance.** Every fixed point `(x, z, u)`
of `admmVarStep D R lam ρ` (`0 < lam`, `0 < ρ`) satisfies `x = z` and minimizes
`tikhonovVarObj D R lam`. -/
theorem isMinOn_tikhonovVarObj_of_admmVarStep_fixedPoint {D R : H₁ → ℝ} {lam ρ : ℝ≥0}
    (hD_conv : ConvexOn ℝ Set.univ D) (hD_cont : Continuous D)
    (hR_conv : ConvexOn ℝ Set.univ R) (hR_cont : Continuous R)
    (hlam : 0 < lam) (hρ : 0 < ρ) {x z u : H₁}
    (hfix : admmVarStep D R lam ρ (x, z, u) = (x, z, u)) :
    x = z ∧ IsMinOn (tikhonovVarObj D R lam) Set.univ x := by
  rw [admmVarStep_apply] at hfix; dsimp only at hfix
  rcases Prod.mk.inj hfix with ⟨hx_eq, hzu_eq⟩; rcases Prod.mk.inj hzu_eq with ⟨hz_eq, hu_eq⟩
  rw [hx_eq] at hz_eq hu_eq; rw [hz_eq] at hu_eq
  have hxz : x = z := sub_eq_zero.mp (by
    simpa [add_sub_assoc] using congrArg (· - u) hu_eq)
  subst hxz
  have hD_sub :=
    (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential (isProperPotential_coe D)
      (convex_epigraph_coe hD_conv) (lowerSemicontinuous_coe hD_cont) (inv_pos.mpr hρ)).mp
      hx_eq.symm
  have hR_sub :=
    (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential (isProperPotential_coe R)
      (convex_epigraph_coe hR_conv) (lowerSemicontinuous_coe hR_cont) (div_pos hlam hρ)).mp
      hz_eq.symm
  refine ⟨rfl, isMinOn_univ_iff.mpr fun w ↦ ?_⟩
  have hD_ineq := (TauCeti.mem_subdifferential_coe_iff (innerₗ H₁) D).mp hD_sub w
  have hR_ineq := (TauCeti.mem_subdifferential_coe_iff (innerₗ H₁) R).mp hR_sub w
  simp only [innerₗ_apply_apply, sub_sub_cancel_left, add_sub_cancel_left, smul_neg,
    inner_neg_right, real_inner_smul_right, NNReal.coe_inv, inv_inv, NNReal.coe_div,
    inv_div] at hD_ineq hR_ineq
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  have hR_scaled := mul_le_mul_of_nonneg_left hR_ineq hlam_pos.le
  have hcancel : (lam : ℝ) * (((ρ : ℝ) / (lam : ℝ)) * ⟪w - x, u⟫_ℝ) = (ρ : ℝ) * ⟪w - x, u⟫_ℝ := by
    field_simp [hlam_pos.ne']
  rw [mul_add, hcancel] at hR_scaled; rw [tikhonovVarObj_apply, tikhonovVarObj_apply]; linarith

/-- **Exact `ρ`-independence of primal ADMM fixed points** for convex differentiable `D` and convex
continuous `R`. -/
theorem setOf_exists_admmVarStep_fixedPoint_eq_isMinOn {D R : H₁ → ℝ} {gD : H₁ → H₁}
    {lam ρ : ℝ≥0} (hD_conv : ConvexOn ℝ Set.univ D) (hD_grad : ∀ w, HasGradientAt D (gD w) w)
    (hR_conv : ConvexOn ℝ Set.univ R) (hR_cont : Continuous R) (hlam : 0 < lam) (hρ : 0 < ρ) :
    {x : H₁ | ∃ z u, admmVarStep D R lam ρ (x, z, u) = (x, z, u)} =
      {x : H₁ | IsMinOn (tikhonovVarObj D R lam) Set.univ x} := by
  have hD_fderiv := fun w ↦ hasFDerivAt_innerSL_of_hasGradientAt (hD_grad w)
  have hD_cont : Continuous D := continuous_iff_continuousAt.mpr fun w ↦ (hD_fderiv w).continuousAt
  ext x; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨z, u, hfix⟩ ↦
    (isMinOn_tikhonovVarObj_of_admmVarStep_fixedPoint hD_conv hD_cont hR_conv hR_cont hlam hρ
      hfix).2, fun hmin ↦ ?_⟩
  have hlam_pos : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  have hρ_pos : (0 : ℝ) < ρ := NNReal.coe_pos.mpr hρ
  set u : H₁ := -((ρ : ℝ)⁻¹ • gD x); refine ⟨x, u, ?_⟩
  have hD_sub : ((ρ⁻¹ : ℝ≥0) : ℝ)⁻¹ • ((x - u) - x) ∈
      TauCeti.subdifferential (innerₗ H₁) (fun w ↦ (D w : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro w
    have hsub : ((ρ⁻¹ : ℝ≥0) : ℝ)⁻¹ • ((x - u) - x) = gD x := by
      dsimp only [u]; rw [sub_sub_cancel_left, neg_neg, NNReal.coe_inv, inv_inv,
        smul_inv_smul₀ hρ_pos.ne']
    rw [hsub, innerₗ_apply_apply, real_inner_comm]
    simpa only [innerSL_apply_apply, zero_div, zero_mul, add_zero] using
      (strongConvexOn_zero.2 hD_conv).add_add_le_of_hasFDerivWithinAt
        (mem_univ x) (mem_univ w) (hD_fderiv x).hasFDerivWithinAt
  have hneg_sub : -gD x ∈ TauCeti.subdifferential (innerₗ H₁)
      (fun w ↦ (((lam : ℝ) * R w : ℝ) : EReal)) x :=
    (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le
      (TauCeti.isProper_coe _) (convex_epigraph_coe (hR_conv.smul hlam_pos.le)) hD_conv
      hD_fderiv x).mpr fun w ↦ by
      rw [TauCeti.erealCompositeObj_coe, TauCeti.erealCompositeObj_coe, EReal.coe_le_coe_iff]
      exact isMinOn_univ_iff.mp hmin w
  have hR_sub : ((lam / ρ : ℝ≥0) : ℝ)⁻¹ • ((x + u) - x) ∈
      TauCeti.subdifferential (innerₗ H₁) (fun w ↦ (R w : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff] at hneg_sub ⊢; intro w
    have hw := hneg_sub w
    have hcoef : ((lam / ρ : ℝ≥0) : ℝ)⁻¹ * (ρ : ℝ)⁻¹ = (lam : ℝ)⁻¹ := by
      rw [NNReal.coe_div, inv_div]; field_simp [hρ_pos.ne']
    have hvec : ((lam / ρ : ℝ≥0) : ℝ)⁻¹ • ((x + u) - x) = -((lam : ℝ)⁻¹ • gD x) := by
      dsimp only [u]; rw [add_sub_cancel_left, smul_neg, smul_smul, hcoef]
    rw [hvec, innerₗ_apply_apply, inner_neg_right, real_inner_smul_right]
    rw [innerₗ_apply_apply, inner_neg_right] at hw
    have hmul := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hlam_pos.le)
    have h1 : (lam : ℝ)⁻¹ * ((lam : ℝ) * R x - ⟪w - x, gD x⟫_ℝ) =
        R x - (lam : ℝ)⁻¹ * ⟪w - x, gD x⟫_ℝ := by field_simp [hlam_pos.ne']
    have h2 : (lam : ℝ)⁻¹ * ((lam : ℝ) * R w) = R w := inv_mul_cancel_left₀ hlam_pos.ne' (R w)
    linarith
  have hx_prox := (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_coe D) (convex_epigraph_coe hD_conv) (lowerSemicontinuous_coe hD_cont)
    (inv_pos.mpr hρ)).mpr hD_sub
  have hz_prox := (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_coe R) (convex_epigraph_coe hR_conv) (lowerSemicontinuous_coe hR_cont)
    (div_pos hlam hρ)).mpr hR_sub
  rw [admmVarStep_apply]; simp only [← hx_prox, ← hz_prox, add_sub_cancel_right]

end HilbertSplitting

/-- Counterclockwise `90°` rotation `(x 0, x 1) ↦ (-x 1, x 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def rot90Denoiser : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) -
    InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
theorem rot90Denoiser_def :
    rot90Denoiser =
      InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) -
        InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
          rfl
@[simp, grind =] theorem rot90Denoiser_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    rot90Denoiser x i = if i = 0 then -x 1 else x 0 := by
  rw [rot90Denoiser_def, sub_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left]
  fin_cases i <;> simp

/-- `rot90Denoiser` preserves norms (`‖rot90Denoiser x‖ = ‖x‖`). -/
theorem norm_rot90Denoiser (x : EuclideanSpace ℝ (Fin 2)) : ‖rot90Denoiser x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, rot90Denoiser_apply, ↓reduceIte, Fin.one_eq_zero_iff,
    Real.norm_eq_abs, sq_abs]
  norm_num; ring

/-- `rot90Denoiser` is a global metric isometry on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_rot90Denoiser : Isometry rot90Denoiser :=
  AddMonoidHomClass.isometry_of_norm rot90Denoiser norm_rot90Denoiser

/-- `rot90Denoiser` is nonexpansive (`LipschitzWith 1`). -/
theorem lipschitzWith_one_rot90Denoiser : LipschitzWith 1 rot90Denoiser :=
  isometry_rot90Denoiser.lipschitzWith

/-- **Non-proximal nonexpansive denoiser theorem.** For every proper convex lower-semicontinuous
`φ : EuclideanSpace ℝ (Fin 2) → EReal` and every `0 < τ`,
`⇑rot90Denoiser ≠ VariationalAnalysis.proximalOp φ τ`. -/
theorem rot90Denoiser_ne_proximalOp (φ : EuclideanSpace ℝ (Fin 2) → EReal) (τ : ℝ≥0)
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ : 0 < τ) :
    (rot90Denoiser : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ≠
      VariationalAnalysis.proximalOp φ τ := by
  intro heq
  have hfirm : IsFirmlyNonexpansive rot90Denoiser :=
    heq.symm ▸ VariationalAnalysis.isFirmlyNonexpansive_proximalOp hφ hconv hlsc hτ
  have hcoco := (isFirmlyNonexpansive_iff_isCocoercive_one.mp hfirm) !₂[1, 0] 0
  rw [one_mul, map_zero, sub_zero, sub_zero, norm_rot90Denoiser, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hcoco
  simp only [Fin.isValue, rot90Denoiser_apply, ↓reduceIte, Fin.one_eq_zero_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
    conj_trivial] at hcoco
  norm_num at hcoco

end SplittingAndNonProximal

/-! ### 3. Landweber Semi-Iterative Regularization and Regularized Solution Families -/

section LandweberSemiIterative

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- One gradient-descent Landweber step `x ↦ x - τ • lsGrad A b x`. -/
@[nolint defsWithUnderscore]
noncomputable def landweberGradStep (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℝ) (x : H₁) : H₁ :=
  x - τ • lsGrad A b x
theorem landweberGradStep_def (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℝ) :
    landweberGradStep A b τ = fun x ↦ x - τ • lsGrad A b x := by rfl
@[simp, grind =] theorem landweberGradStep_apply (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℝ) (x : H₁) :
    landweberGradStep A b τ x = x - τ • lsGrad A b x := by rfl

/-- Variable-step Landweber gradient iteration starting from `x₀` with schedule `τ : ℕ → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def landweberGradIter (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℕ → ℝ) (x₀ : H₁) : ℕ → H₁
  | 0 => x₀
  | k + 1 => landweberGradStep A b (τ k) (landweberGradIter A b τ x₀ k)
theorem landweberGradIter_def (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℕ → ℝ) (x₀ : H₁) (k : ℕ) :
    landweberGradIter A b τ x₀ k =
      Nat.casesOn k x₀ (fun m ↦ landweberGradStep A b (τ m) (landweberGradIter A b τ x₀ m)) := by
  cases k <;> rfl
@[simp, grind =] theorem landweberGradIter_zero (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℕ → ℝ) (x₀ : H₁) :
    landweberGradIter A b τ x₀ 0 = x₀ := by rfl
@[simp, grind =] theorem landweberGradIter_succ (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℕ → ℝ) (x₀ : H₁)
    (k : ℕ) :
    landweberGradIter A b τ x₀ (k + 1) =
      landweberGradStep A b (τ k) (landweberGradIter A b τ x₀ k) := by rfl

/-- Constant-step Landweber iteration `x_{k+1} = x_k - τ • lsGrad A b x_k`. -/
@[nolint defsWithUnderscore]
noncomputable def landweberConstIter (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℝ) (x₀ : H₁) (k : ℕ) : H₁ :=
  landweberGradIter A b (fun _ ↦ τ) x₀ k
theorem landweberConstIter_def (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℝ) (x₀ : H₁) :
    landweberConstIter A b τ x₀ = landweberGradIter A b (fun _ ↦ τ) x₀ := by rfl
@[simp, grind =] theorem landweberConstIter_zero (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℝ) (x₀ : H₁) :
    landweberConstIter A b τ x₀ 0 = x₀ := by rfl
@[simp, grind =] theorem landweberConstIter_succ (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℝ) (x₀ : H₁)
    (k : ℕ) :
    landweberConstIter A b τ x₀ (k + 1) =
      landweberGradStep A b τ (landweberConstIter A b τ x₀ k) := by rfl

/-- Exact one-step least-squares discrepancy identity along `landweberGradStep`. -/
theorem lsDiscrepancy_landweberGradStep_eq (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℝ) (x : H₁) :
    lsDiscrepancy A b (landweberGradStep A b τ x) =
      lsDiscrepancy A b x - 2 * τ * ‖lsGrad A b x‖ ^ 2 + τ ^ 2 * ‖A (lsGrad A b x)‖ ^ 2 := by
  set r := A x - b; set g := lsGrad A b x
  have hres : A (landweberGradStep A b τ x) - b = r - τ • A g := by
    rw [landweberGradStep_apply, map_sub, map_smul]; dsimp only [r, g]; abel
  have hinner : ⟪r, τ • A g⟫_ℝ = τ * ‖g‖ ^ 2 := by
    rw [real_inner_smul_right, ← A.adjoint_inner_left]
    change τ * ⟪g, g⟫_ℝ = τ * ‖g‖ ^ 2; rw [real_inner_self_eq_norm_sq]
  rw [lsDiscrepancy_apply, lsDiscrepancy_apply, hres, norm_sub_sq_real, hinner, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Strict one-step decrease of `lsDiscrepancy` when `lsGrad A b x ≠ 0`, `0 < τ`, and
`τ * ‖A‖ ^ 2 < 2` (in particular for `0 < τ < 1 / (2 * ‖A‖ ^ 2)`). -/
theorem lsDiscrepancy_landweberGradStep_lt (A : H₁ →L[ℝ] H₂) (b : H₂) {τ : ℝ} {x : H₁}
    (hg : lsGrad A b x ≠ 0) (hτ_pos : 0 < τ) (hτ_lt : τ * ‖A‖ ^ 2 < 2) :
    lsDiscrepancy A b (landweberGradStep A b τ x) < lsDiscrepancy A b x := by
  rw [lsDiscrepancy_landweberGradStep_eq]; set g := lsGrad A b x
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hAg : ‖A g‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖g‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm g) 2
  have hstep := mul_le_mul_of_nonneg_left hAg (sq_nonneg τ)
  have hstrict : τ * (τ * ‖A‖ ^ 2 - 2) * ‖g‖ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hτ_pos (sub_neg.mpr hτ_lt)) hg_pos
  nlinarith

private lemma adjoint_smul_real (c : ℝ) (A : H₁ →L[ℝ] H₂) (v : H₂) :
    (c • A).adjoint v = c • A.adjoint v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, smul_apply, real_inner_smul_right,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

/-- Bridge identifying `landweberConstIter` (`0 ≤ τ`) with `(√τ • A).landweberIter`. -/
theorem landweberConstIter_eq_scaled_landweberIter (A : H₁ →L[ℝ] H₂) (b : H₂) {τ : ℝ}
    (hτ : 0 ≤ τ) (x₀ : H₁) (k : ℕ) :
    landweberConstIter A b τ x₀ k =
      (Real.sqrt τ • A).landweberIter 0 (Real.sqrt τ • b) x₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [landweberConstIter_succ, ContinuousLinearMap.landweberIter_succ, ← ih,
      landweberGradStep_apply, ContinuousLinearMap.landweberStep_def, zero_add, smul_apply,
      ← smul_sub, map_smul, adjoint_smul_real, smul_smul, Real.mul_self_sqrt hτ, lsGrad_apply,
      ← neg_sub (A _) b, map_neg, smul_neg, sub_eq_add_neg]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma scaled_opNorm_le_one (A : H₁ →L[ℝ] H₂) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτA : τ * ‖A‖ ^ 2 ≤ 1) : ‖Real.sqrt τ • A‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg τ)]
  refine (sq_le_sq₀ (by positivity) zero_le_one).mp ?_
  rwa [mul_pow, Real.sq_sqrt hτ, one_pow]

private lemma one_sub_smul_gramOp_eq_scaled_errorOp (A : H₁ →L[ℝ] H₂) {τ : ℝ} (hτ : 0 ≤ τ) :
    (1 : H₁ →L[ℝ] H₁) - τ • A.gramOp = (Real.sqrt τ • A).landweberErrorOp := by
  ext x
  rw [sub_apply, one_apply_eq_self, smul_apply, A.gramOp_apply,
    ContinuousLinearMap.landweberErrorOp_apply, smul_apply, map_smul,
    adjoint_smul_real, smul_smul, Real.mul_self_sqrt hτ]

/-- Exact noisy-versus-exact iterate decomposition for `landweberConstIter`. -/
theorem landweberConstIter_sub_landweberConstIter (A : H₁ →L[ℝ] H₂) (b_δ b : H₂) (τ : ℝ)
    (x₀ : H₁) (k : ℕ) :
    landweberConstIter A b_δ τ x₀ k - landweberConstIter A b τ x₀ k =
      ∑ j ∈ Finset.range k, ((1 - τ • A.gramOp) ^ j) (τ • A.adjoint (b_δ - b)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set u := landweberConstIter A b_δ τ x₀ k; set v := landweberConstIter A b τ x₀ k
    have hstep : landweberGradStep A b_δ τ u - landweberGradStep A b τ v =
        ((1 : H₁ →L[ℝ] H₁) - τ • A.gramOp) (u - v) + τ • A.adjoint (b_δ - b) := by
      simp only [landweberGradStep_apply, lsGrad_apply, sub_apply, one_apply_eq_self,
        smul_apply, A.gramOp_apply, map_sub, smul_sub]; abel
    rw [landweberConstIter_succ, landweberConstIter_succ, hstep, ih, map_sum]
    simp_rw [← mul_apply_eq_comp, ← pow_succ']
    rw [Finset.sum_range_succ' (fun j ↦ (((1 : H₁ →L[ℝ] H₁) - τ • A.gramOp) ^ j)
      (τ • A.adjoint (b_δ - b))), pow_zero, one_apply_eq_self]

/-- Perturbation bound `‖x_k^δ - x_k‖ ≤ k * τ * ‖A‖ * ‖b_δ - b‖` (`0 ≤ τ`, `τ * ‖A‖ ^ 2 ≤ 1`). -/
theorem norm_landweberConstIter_sub_landweberConstIter_le (A : H₁ →L[ℝ] H₂) (b_δ b : H₂)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτA : τ * ‖A‖ ^ 2 ≤ 1) (x₀ : H₁) (k : ℕ) :
    ‖landweberConstIter A b_δ τ x₀ k - landweberConstIter A b τ x₀ k‖ ≤
      (k : ℝ) * τ * ‖A‖ * ‖b_δ - b‖ := by
  rw [landweberConstIter_sub_landweberConstIter, one_sub_smul_gramOp_eq_scaled_errorOp A hτ]
  have hB := scaled_opNorm_le_one A hτ hτA
  have hterm : ∀ j ∈ Finset.range k,
      ‖((Real.sqrt τ • A).landweberErrorOp ^ j) (τ • A.adjoint (b_δ - b))‖ ≤
        τ * ‖A‖ * ‖b_δ - b‖ := fun j _ ↦ by
    have hpow := (Real.sqrt τ • A).opNorm_landweberErrorOp_pow_le_one hB j
    calc ‖((Real.sqrt τ • A).landweberErrorOp ^ j) (τ • A.adjoint (b_δ - b))‖
        ≤ ‖(Real.sqrt τ • A).landweberErrorOp ^ j‖ * ‖τ • A.adjoint (b_δ - b)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖τ • A.adjoint (b_δ - b)‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = τ * ‖A.adjoint (b_δ - b)‖ := by rw [one_mul, norm_smul, Real.norm_of_nonneg hτ]
      _ ≤ τ * (‖A.adjoint‖ * ‖b_δ - b‖) := mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm _) hτ
      _ = τ * ‖A‖ * ‖b_δ - b‖ := by rw [LinearIsometryEquiv.norm_map]; ring
  calc ‖∑ j ∈ Finset.range k, ((Real.sqrt τ • A).landweberErrorOp ^ j) (τ • A.adjoint (b_δ - b))‖
      ≤ ∑ j ∈ Finset.range k,
          ‖((Real.sqrt τ • A).landweberErrorOp ^ j) (τ • A.adjoint (b_δ - b))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range k, τ * ‖A‖ * ‖b_δ - b‖ := Finset.sum_le_sum hterm
    _ = (k : ℝ) * τ * ‖A‖ * ‖b_δ - b‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Semi-convergence error bound `‖x_k^δ - x_hat‖ ≤ ‖x_k - x_hat‖ + k * τ * ‖A‖ * ‖b_δ - b‖`. -/
theorem norm_landweberConstIter_sub_le (A : H₁ →L[ℝ] H₂) (b_δ b : H₂) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτA : τ * ‖A‖ ^ 2 ≤ 1) (x₀ x_hat : H₁) (k : ℕ) :
    ‖landweberConstIter A b_δ τ x₀ k - x_hat‖ ≤
      ‖landweberConstIter A b τ x₀ k - x_hat‖ + (k : ℝ) * τ * ‖A‖ * ‖b_δ - b‖ := by
  rw [show landweberConstIter A b_δ τ x₀ k - x_hat =
    (landweberConstIter A b τ x₀ k - x_hat) +
      (landweberConstIter A b_δ τ x₀ k - landweberConstIter A b τ x₀ k) by abel]
  exact (norm_add_le _ _).trans (add_le_add_right
    (norm_landweberConstIter_sub_landweberConstIter_le A b_δ b hτ hτA x₀ k) _)

/-- Exact-data strong convergence of `landweberConstIter` when `b = A x_hat` and
`x₀ - x_hat ∈ (LinearMap.ker A)ᗮ`. -/
theorem tendsto_landweberConstIter_exact (A : H₁ →L[ℝ] H₂) {b : H₂} {x₀ x_hat : H₁} {τ : ℝ}
    (hb : b = A x_hat) (horth : x₀ - x_hat ∈ (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂))ᗮ)
    (hτ_pos : 0 < τ) (hτA : τ * ‖A‖ ^ 2 ≤ 1) :
    Tendsto (landweberConstIter A b τ x₀) atTop (nhds x_hat) := by
  have hfun : landweberConstIter A b τ x₀ =
      (Real.sqrt τ • A).landweberIter 0 (0 + (Real.sqrt τ • A) x_hat) x₀ := by
    ext k; rw [landweberConstIter_eq_scaled_landweberIter A b hτ_pos.le x₀ k, hb, zero_add,
      smul_apply]
  let K : Submodule ℝ H₁ := LinearMap.ker ((Real.sqrt τ • A : H₁ →L[ℝ] H₂) : H₁ →ₗ[ℝ] H₂)
  have hker : K = LinearMap.ker (A : H₁ →ₗ[ℝ] H₂) := by
    ext w; simp [K, (Real.sqrt_pos.mpr hτ_pos).ne']
  have hproj : K.starProjection (x₀ - x_hat) = 0 := by
    have hmem_orth : K.starProjection (x₀ - x_hat) ∈ Kᗮ := by
      rw [show K.starProjection (x₀ - x_hat) =
        (x₀ - x_hat) - ((x₀ - x_hat) - K.starProjection (x₀ - x_hat)) by abel]
      exact Submodule.sub_mem _ (hker ▸ horth) (K.sub_starProjection_mem_orthogonal (x₀ - x_hat))
    have hbot : K.starProjection (x₀ - x_hat) ∈ (⊥ : Submodule ℝ H₁) := by
      rw [← K.orthogonal_disjoint.eq_bot]
      exact ⟨K.starProjection_apply_mem (x₀ - x_hat), hmem_orth⟩
    exact (Submodule.mem_bot ℝ).mp hbot
  dsimp only [K] at hproj; rw [hfun]
  simpa only [hproj, add_zero] using
    (Real.sqrt τ • A).tendsto_landweberIter (scaled_opNorm_le_one A hτ_pos.le hτA) 0 x₀ x_hat

/-- **Semi-convergence and early-stopping regularization theorem for Landweber iteration.** -/
theorem tendsto_landweberConstIter_of_earlyStop (A : H₁ →L[ℝ] H₂) {b : H₂} {b_δ : ℝ → H₂}
    {x₀ x_hat : H₁} {τ : ℝ} {k_stop : ℝ → ℕ}
    (hb : b = A x_hat) (horth : x₀ - x_hat ∈ (LinearMap.ker (A : H₁ →ₗ[ℝ] H₂))ᗮ)
    (hτ_pos : 0 < τ) (hτA : τ * ‖A‖ ^ 2 ≤ 1)
    (hnoise : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖b_δ δ - b‖ ≤ δ)
    (hk_top : Tendsto k_stop (𝓝[>] (0 : ℝ)) atTop)
    (hk_mul : Tendsto (fun δ ↦ (k_stop δ : ℝ) * δ) (𝓝[>] (0 : ℝ)) (nhds 0)) :
    Tendsto (fun δ ↦ landweberConstIter A (b_δ δ) τ x₀ (k_stop δ)) (𝓝[>] (0 : ℝ)) (nhds x_hat) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexact := (tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_landweberConstIter_exact A hb horth hτ_pos hτA)).comp hk_top
  have hpert : Tendsto (fun δ ↦ (τ * ‖A‖) * ((k_stop δ : ℝ) * δ)) (𝓝[>] (0 : ℝ)) (nhds 0) := by
    simpa only [mul_zero] using hk_mul.const_mul (τ * ‖A‖)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [add_zero] using hexact.add hpert)
  filter_upwards [hnoise] with δ hδ
  refine (norm_landweberConstIter_sub_le A (b_δ δ) b hτ_pos.le hτA x₀ x_hat (k_stop δ)).trans
    (add_le_add_right ?_ _)
  calc (k_stop δ : ℝ) * τ * ‖A‖ * ‖b_δ δ - b‖
      ≤ (k_stop δ : ℝ) * τ * ‖A‖ * δ := mul_le_mul_of_nonneg_left hδ (by positivity)
    _ = (τ * ‖A‖) * ((k_stop δ : ℝ) * δ) := by ring

/-- The Landweber semi-iterative regularized solution family `ℐ₂` up to horizon `kMax : ℕ∞`. -/
@[nolint defsWithUnderscore]
noncomputable def landweberFamily (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℕ → ℝ) (x₀ : H₁)
    (kMax : ℕ∞) : Set H₁ :=
  {x | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ kMax ∧ x = landweberGradIter A b τ x₀ k}
theorem landweberFamily_def (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℕ → ℝ) (x₀ : H₁) (kMax : ℕ∞) :
    landweberFamily A b τ x₀ kMax =
      {x | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ kMax ∧ x = landweberGradIter A b τ x₀ k} := by rfl
@[simp, grind =] theorem mem_landweberFamily_iff {A : H₁ →L[ℝ] H₂} {b : H₂} {τ : ℕ → ℝ}
    {x₀ : H₁} {kMax : ℕ∞} {x : H₁} :
    x ∈ landweberFamily A b τ x₀ kMax ↔
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) ≤ kMax ∧ x = landweberGradIter A b τ x₀ k := by rfl

end LandweberSemiIterative

section TikhonovFamilies

variable {X : Type*}

/-- The variational Tikhonov regularized solution family `𝒯₁` over all `lam ≥ 0`. -/
@[nolint defsWithUnderscore]
def tikhonovFamily1 (D R : X → ℝ) : Set X :=
  {x | ∃ lam ≥ 0, IsMinOn (tikhonovVarObj D R lam) Set.univ x}
theorem tikhonovFamily1_def (D R : X → ℝ) :
    tikhonovFamily1 D R = {x | ∃ lam ≥ 0, IsMinOn (tikhonovVarObj D R lam) Set.univ x} := by rfl
@[simp, grind =] theorem mem_tikhonovFamily1_iff {D R : X → ℝ} {x : X} :
    x ∈ tikhonovFamily1 D R ↔ ∃ lam ≥ 0, IsMinOn (tikhonovVarObj D R lam) Set.univ x := by rfl

/-- The criterion-selected variational Tikhonov regularized solution family `𝒯₂`. -/
@[nolint defsWithUnderscore]
def tikhonovFamily2 (D R : X → ℝ) (lamRule : (X → ℝ) → ℝ) (S : X → ℝ) : Set X :=
  {x | 0 ≤ lamRule S ∧ IsMinOn (tikhonovVarObj D R (lamRule S)) Set.univ x}
theorem tikhonovFamily2_def (D R : X → ℝ) (lamRule : (X → ℝ) → ℝ) (S : X → ℝ) :
    tikhonovFamily2 D R lamRule S =
      {x | 0 ≤ lamRule S ∧ IsMinOn (tikhonovVarObj D R (lamRule S)) Set.univ x} := by rfl
@[simp, grind =] theorem mem_tikhonovFamily2_iff {D R : X → ℝ} {lamRule : (X → ℝ) → ℝ}
    {S : X → ℝ} {x : X} :
    x ∈ tikhonovFamily2 D R lamRule S ↔
      0 ≤ lamRule S ∧ IsMinOn (tikhonovVarObj D R (lamRule S)) Set.univ x := by rfl

/-- Inclusion `tikhonovFamily2 D R lamRule S ⊆ tikhonovFamily1 D R`. -/
theorem tikhonovFamily2_subset_tikhonovFamily1 (D R : X → ℝ) (lamRule : (X → ℝ) → ℝ)
    (S : X → ℝ) : tikhonovFamily2 D R lamRule S ⊆ tikhonovFamily1 D R :=
  fun _ ⟨hlam, hmin⟩ ↦ ⟨lamRule S, hlam, hmin⟩

end TikhonovFamilies

/-! ### 4. Structured Descent Directions, Proximity & Residual Bounds, `ℐ₃`, and FBS Directions -/

section DescentDirections

variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Strict descent direction predicate `0 < ⟪d, -g x⟫_ℝ` relative to `g : H₁ → H₁` at `x`. -/
@[nolint defsWithUnderscore]
def IsDescentDir (g : H₁ → H₁) (x d : H₁) : Prop := 0 < ⟪d, -g x⟫_ℝ
theorem isDescentDir_def (g : H₁ → H₁) (x d : H₁) : IsDescentDir g x d = (0 < ⟪d, -g x⟫_ℝ) := by rfl
@[simp, grind =] theorem isDescentDir_iff {g : H₁ → H₁} {x d : H₁} :
    IsDescentDir g x d ↔ 0 < ⟪d, -g x⟫_ℝ := by rfl

/-- Positive scalar rescaling of the direction preserves `IsDescentDir`. -/
theorem isDescentDir_smul_left_iff {g : H₁ → H₁} {x d : H₁} {c : ℝ} (hc : 0 < c) :
    IsDescentDir g x (c • d) ↔ IsDescentDir g x d := by
  rw [isDescentDir_iff, isDescentDir_iff, real_inner_smul_left, mul_pos_iff_of_pos_left hc]

/-- Positive scalar rescaling of the gradient field preserves `IsDescentDir`. -/
theorem isDescentDir_smul_grad_iff {g : H₁ → H₁} {x d : H₁} {c : ℝ} (hc : 0 < c) :
    IsDescentDir (fun z ↦ c • g z) x d ↔ IsDescentDir g x d := by
  rw [isDescentDir_iff, isDescentDir_iff, ← smul_neg, real_inner_smul_right,
    mul_pos_iff_of_pos_left hc]

/-- `IsDescentDir (∇ (lsDiscrepancy A b)) x d ↔ IsDescentDir (lsGrad A b) x d`. -/
theorem isDescentDir_gradient_lsDiscrepancy_iff {H₂ : Type*} [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (b : H₂) (x d : H₁) :
    IsDescentDir (∇ (lsDiscrepancy A b)) x d ↔ IsDescentDir (lsGrad A b) x d := by
  rw [funext (gradient_lsDiscrepancy A b)]; exact isDescentDir_smul_grad_iff zero_lt_two

/-- Every descent direction satisfies `⟪g x, d⟫_ℝ < 0`. -/
theorem inner_grad_lt_zero_of_isDescentDir {g : H₁ → H₁} {x d : H₁} (hd : IsDescentDir g x d) :
    ⟪g x, d⟫_ℝ < 0 := by
  have h := isDescentDir_iff.mp hd; rw [inner_neg_right, real_inner_comm] at h; linarith

/-- Directional derivative of `D` along `t ↦ x + t • d` at `t = 0`. -/
theorem hasDerivAt_along_dir_of_hasGradientAt [CompleteSpace H₁] {D : H₁ → ℝ} {g : H₁ → H₁}
    {x d : H₁} (hD : HasGradientAt D (g x) x) :
    HasDerivAt (fun t : ℝ ↦ D (x + t • d)) ⟪g x, d⟫_ℝ 0 := by
  have hf : HasFDerivAt D (innerSL ℝ (g x)) (x + (0 : ℝ) • d) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_innerSL_of_hasGradientAt hD
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  rw [← innerSL_apply_apply ℝ (g x) d]
  exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (0 : ℝ) hf hline

/-- Strict local decrease `D (x + t • d) < D x` for small `t > 0` along any `IsDescentDir`. -/
theorem eventually_apply_lt_of_isDescentDir [CompleteSpace H₁] {D : H₁ → ℝ} {g : H₁ → H₁}
    {x d : H₁} (hD : HasGradientAt D (g x) x) (hd : IsDescentDir g x d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), D (x + t • d) < D x := by
  set φ : ℝ → ℝ := fun t ↦ D (x + t • d)
  have hslope : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪g x, d⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hasDerivAt_along_dir_of_hasGradientAt hD (d := d)).hasDerivWithinAt
  filter_upwards [(tendsto_order.mp hslope).2 0 (inner_grad_lt_zero_of_isDescentDir hd),
    self_mem_nhdsWithin] with t ht ht_pos
  simp only [slope_def_field, φ, sub_zero, zero_smul, add_zero] at ht
  linarith [(div_lt_iff₀ ht_pos).mp ht]

end DescentDirections

section IterFromStepsAndProximity

/-- Sequence generated from `x₀` by step displacements `d : ℕ → E`: `x_{k+1} = x_k + d k`. -/
@[nolint defsWithUnderscore]
def iterFromSteps {E : Type*} [Add E] (x₀ : E) (d : ℕ → E) : ℕ → E
  | 0 => x₀
  | k + 1 => iterFromSteps x₀ d k + d k
theorem iterFromSteps_def {E : Type*} [Add E] (x₀ : E) (d : ℕ → E) (k : ℕ) :
    iterFromSteps x₀ d k = Nat.casesOn k x₀ (fun m ↦ iterFromSteps x₀ d m + d m) := by
  cases k <;> rfl
@[simp, grind =] theorem iterFromSteps_zero {E : Type*} [Add E] (x₀ : E) (d : ℕ → E) :
    iterFromSteps x₀ d 0 = x₀ := by rfl
@[simp, grind =] theorem iterFromSteps_succ {E : Type*} [Add E] (x₀ : E) (d : ℕ → E) (k : ℕ) :
    iterFromSteps x₀ d (k + 1) = iterFromSteps x₀ d k + d k := by rfl

/-- Telescoping sum formula `iterFromSteps x₀ d k = x₀ + ∑ i < k, d i`. -/
theorem iterFromSteps_eq_add_sum {E : Type*} [AddCommMonoid E] (x₀ : E) (d : ℕ → E) (k : ℕ) :
    iterFromSteps x₀ d k = x₀ + ∑ i ∈ Finset.range k, d i := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterFromSteps_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Representation of `landweberGradIter` via `iterFromSteps` with negative scaled gradients. -/
theorem landweberGradIter_eq_iterFromSteps {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (b : H₂) (τ : ℕ → ℝ) (x₀ : H₁) (k : ℕ) :
    landweberGradIter A b τ x₀ k =
      iterFromSteps x₀ (fun i ↦ -(τ i) • lsGrad A b (landweberGradIter A b τ x₀ i)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [landweberGradIter_succ, iterFromSteps_succ, ← ih, landweberGradStep_apply, sub_eq_add_neg,
      neg_smul]

private lemma iterFromSteps_sub_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → E} {x : ℕ → E} {τ : ℝ} (hx : ∀ i, x (i + 1) = x i - τ • g (x i))
    (z₀ : E) (e : ℕ → E) (k : ℕ) :
    iterFromSteps z₀ e k - x k = (z₀ - x 0) + ∑ i ∈ Finset.range k, (e i + τ • g (x i)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterFromSteps_succ, hx k, Finset.sum_range_succ, ← add_assoc, ← ih]; abel

private lemma sq_sum_range_le {k : ℕ} (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range k, f i) ^ 2 ≤ (k : ℝ) * ∑ i ∈ Finset.range k, f i ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · set S := ∑ i ∈ Finset.range k, f i; set Q := ∑ i ∈ Finset.range k, f i ^ 2
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; push_cast
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hdiff : (k : ℝ) * ((k + 1) * (Q + f k ^ 2) - (S + f k) ^ 2) =
          (k + 1) * ((k : ℝ) * Q - S ^ 2) + (S - (k : ℝ) * f k) ^ 2 := by ring
      have hnn : 0 ≤ (k : ℝ) * ((k + 1) * (Q + f k ^ 2) - (S + f k) ^ 2) := by
        rw [hdiff]; nlinarith [sq_nonneg (S - (k : ℝ) * f k)]
      linarith [nonneg_of_mul_nonneg_right hnn hk_pos]

section SeminormedProximity

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Sharp unsquared proximity bound:**
`‖z_k - x_k‖ ≤ ‖z₀ - x 0‖ + ∑ i < k, ‖e i + τ • g (x i)‖`. -/
theorem norm_iterFromSteps_sub_le {g : E → E} {x : ℕ → E} {τ : ℝ}
    (hx : ∀ i, x (i + 1) = x i - τ • g (x i)) (z₀ : E) (e : ℕ → E) (k : ℕ) :
    ‖iterFromSteps z₀ e k - x k‖ ≤
      ‖z₀ - x 0‖ + ∑ i ∈ Finset.range k, ‖e i + τ • g (x i)‖ := by
  rw [iterFromSteps_sub_eq hx z₀ e k]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)

/-- **Sharp Cauchy–Schwarz squared proximity bound** with factor `(k + 1)`. -/
theorem norm_iterFromSteps_sub_sq_le {g : E → E} {x : ℕ → E} {τ : ℝ}
    (hx : ∀ i, x (i + 1) = x i - τ • g (x i)) (z₀ : E) (e : ℕ → E) (k : ℕ) :
    ‖iterFromSteps z₀ e k - x k‖ ^ 2 ≤
      (k + 1 : ℝ) * (‖z₀ - x 0‖ ^ 2 + ∑ i ∈ Finset.range k, ‖e i + τ • g (x i)‖ ^ 2) := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_iterFromSteps_sub_le hx z₀ e k) 2
  let f : ℕ → ℝ := fun j ↦ if j = 0 then ‖z₀ - x 0‖ else ‖e (j - 1) + τ • g (x (j - 1))‖
  have hcs := sq_sum_range_le (k := k + 1) f
  rw [Finset.sum_range_succ' f, Finset.sum_range_succ' (fun j ↦ f j ^ 2)] at hcs
  push_cast at hcs; simp only [f, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hcs
  linarith

/-- **Sharp squared proximity bound for matching initial iterates (`z₀ = x 0`)** with factor `k`. -/
theorem norm_iterFromSteps_sub_sq_le_of_eq_init {g : E → E} {x : ℕ → E} {τ : ℝ}
    (hx : ∀ i, x (i + 1) = x i - τ • g (x i)) {z₀ : E} (hz₀ : z₀ = x 0) (e : ℕ → E) (k : ℕ) :
    ‖iterFromSteps z₀ e k - x k‖ ^ 2 ≤ (k : ℝ) * ∑ i ∈ Finset.range k, ‖e i + τ • g (x i)‖ ^ 2 := by
  subst hz₀
  have htri := norm_iterFromSteps_sub_le hx (x 0) e k
  rw [sub_self, norm_zero, zero_add] at htri
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (sq_sum_range_le fun i ↦ ‖e i + τ • g (x i)‖)

/-- **Uniform `ε` proximity bound with explicit `C(k) = (k + 1) ^ 2`.** -/
theorem norm_iterFromSteps_sub_sq_le_mul_eps {g : E → E} {x : ℕ → E} {τ ε : ℝ}
    (hx : ∀ i, x (i + 1) = x i - τ • g (x i)) {z₀ : E} {e : ℕ → E} {k : ℕ}
    (h0 : ‖z₀ - x 0‖ ^ 2 ≤ ε) (he : ∀ i < k, ‖e i + τ • g (x i)‖ ^ 2 ≤ ε) :
    ‖iterFromSteps z₀ e k - x k‖ ^ 2 ≤ (k + 1 : ℝ) ^ 2 * ε := by
  refine (norm_iterFromSteps_sub_sq_le hx z₀ e k).trans ?_
  have hsum : ∑ i ∈ Finset.range k, ‖e i + τ • g (x i)‖ ^ 2 ≤ (k : ℝ) * ε :=
    (Finset.sum_le_sum fun i hi ↦ he i (Finset.mem_range.mp hi)).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  calc (k + 1 : ℝ) * (‖z₀ - x 0‖ ^ 2 + ∑ i ∈ Finset.range k, ‖e i + τ • g (x i)‖ ^ 2)
      ≤ (k + 1 : ℝ) * (ε + (k : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 hsum) (by positivity)
    _ = (k + 1 : ℝ) ^ 2 * ε := by ring

/-- **Uniform `ε` proximity bound for `z₀ = x 0` with `C(k) = k ^ 2`.** -/
theorem norm_iterFromSteps_sub_sq_le_mul_eps_of_eq_init {g : E → E} {x : ℕ → E} {τ ε : ℝ}
    (hx : ∀ i, x (i + 1) = x i - τ • g (x i)) {z₀ : E} (hz₀ : z₀ = x 0) {e : ℕ → E} {k : ℕ}
    (he : ∀ i < k, ‖e i + τ • g (x i)‖ ^ 2 ≤ ε) :
    ‖iterFromSteps z₀ e k - x k‖ ^ 2 ≤ (k : ℝ) ^ 2 * ε := by
  refine (norm_iterFromSteps_sub_sq_le_of_eq_init hx hz₀ e k).trans ?_
  have hsum : ∑ i ∈ Finset.range k, ‖e i + τ • g (x i)‖ ^ 2 ≤ (k : ℝ) * ε :=
    (Finset.sum_le_sum fun i hi ↦ he i (Finset.mem_range.mp hi)).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k)).trans_eq (by ring)

/-- **Asymptotic regularization convergence of structured iterates** under
`((k_stop δ : ℝ) + 1) ^ 2 * ε δ → 0`. -/
theorem tendsto_structured_of_tendsto_landweber_of_mul_sq_tendsto_zero {α : Type*} {l : Filter α}
    {g_fam : α → E → E} {x_fam : α → ℕ → E} {z₀ : α → E} {e_fam : α → ℕ → E} {τ ε : α → ℝ}
    {k_stop : α → ℕ} {x_hat : E}
    (hx : ∀ᶠ δ in l, ∀ i, x_fam δ (i + 1) = x_fam δ i - τ δ • g_fam δ (x_fam δ i))
    (h0 : ∀ᶠ δ in l, ‖z₀ δ - x_fam δ 0‖ ^ 2 ≤ ε δ)
    (he : ∀ᶠ δ in l, ∀ i < k_stop δ, ‖e_fam δ i + τ δ • g_fam δ (x_fam δ i)‖ ^ 2 ≤ ε δ)
    (hx_lim : Tendsto (fun δ ↦ x_fam δ (k_stop δ)) l (nhds x_hat))
    (hε_lim : Tendsto (fun δ ↦ ((k_stop δ : ℝ) + 1) ^ 2 * ε δ) l (nhds 0)) :
    Tendsto (fun δ ↦ iterFromSteps (z₀ δ) (e_fam δ) (k_stop δ)) l (nhds x_hat) := by
  have hdiff_zero : Tendsto (fun δ ↦
      ‖iterFromSteps (z₀ δ) (e_fam δ) (k_stop δ) - x_fam δ (k_stop δ)‖) l (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [Real.sqrt_zero] using hε_lim.sqrt)
    filter_upwards [hx, h0, he] with δ hxδ h0δ heδ
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_iterFromSteps_sub_sq_le_mul_eps hxδ h0δ heδ)
  simpa only [add_zero, add_sub_cancel] using
    hx_lim.add (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_zero)

end SeminormedProximity

private lemma norm_sq_finTwo (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma inner_finTwo (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma opNorm_id_finTwo :
    ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  refine le_antisymm ContinuousLinearMap.norm_id_le ?_
  have h1 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have hsq : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_sq_finTwo]; norm_num
    nlinarith [norm_nonneg (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]
  simpa only [ContinuousLinearMap.id_apply, h1, mul_one] using
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).le_opNorm !₂[1, 0]

private lemma lsGrad_id_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b w : H) :
    lsGrad (ContinuousLinearMap.id ℝ H) b w = w - b := by
  rw [lsGrad_apply, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply]

/-- **Counterexample to the unscaled sum-of-squares step-perturbation inequality.** -/
theorem erratum1_proximity_sum_sq_counterexample :
    ∃ (b_δ : EuclideanSpace ℝ (Fin 2)) (τ ε : ℝ) (e : ℕ → EuclideanSpace ℝ (Fin 2)),
      let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      let z₀ : EuclideanSpace ℝ (Fin 2) := 0
      let x₀ : EuclideanSpace ℝ (Fin 2) := 0
      Function.Bijective A ∧ 0 < τ ∧ τ < 1 / (2 * ‖A‖ ^ 2) ∧ b_δ ≠ 0 ∧ 0 < ε ∧
      (∀ i < 2, IsDescentDir (lsGrad A b_δ) (landweberConstIter A b_δ τ x₀ i) (e i)) ∧
      (∀ i < 2, IsDescentDir (lsGrad A b_δ) (iterFromSteps z₀ e i) (e i)) ∧
      (∀ i < 2, ‖e i + τ • lsGrad A b_δ (landweberConstIter A b_δ τ x₀ i)‖ ^ 2 ≤ ε) ∧
      ‖iterFromSteps z₀ e 2 - landweberConstIter A b_δ τ x₀ 2‖ ^ 2 >
        ‖z₀ - x₀‖ ^ 2 +
          ∑ i ∈ Finset.range 2,
            ‖e i + τ • lsGrad A b_δ (landweberConstIter A b_δ τ x₀ i)‖ ^ 2 := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0; let b_δ : EuclideanSpace ℝ (Fin 2) := !₂[8, 0]
  refine ⟨b_δ, 1 / 4, 1, fun i ↦ if i = 0 then !₂[3, 0] else !₂[5 / 2, 0], ?_⟩; dsimp only
  have hx1 : landweberConstIter A b_δ (1 / 4) x₀ 1 = !₂[2, 0] := by
    rw [landweberConstIter_succ, landweberConstIter_zero, landweberGradStep_apply, lsGrad_id_apply]
    ext j; fin_cases j
    · change (0 : ℝ) - 1 / 4 * (0 - 8) = 2; norm_num
    · simp [x₀, b_δ]
  have hx2 : landweberConstIter A b_δ (1 / 4) x₀ 2 = !₂[7 / 2, 0] := by
    rw [landweberConstIter_succ, hx1, landweberGradStep_apply, lsGrad_id_apply]
    ext j; fin_cases j
    · change (2 : ℝ) - 1 / 4 * (2 - 8) = 7 / 2; norm_num
    · simp [b_δ]
  refine ⟨Function.bijective_id, by norm_num, by rw [opNorm_id_finTwo]; norm_num, ?_, zero_lt_one,
    ?_, ?_, ?_, ?_⟩
  · intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [b_δ] at this
  · intro i hi; interval_cases i
    · rw [isDescentDir_iff, landweberConstIter_zero, lsGrad_id_apply, inner_finTwo]; simp [b_δ]
    · rw [isDescentDir_iff, hx1, lsGrad_id_apply, inner_finTwo]
      norm_num [b_δ]
  · intro i hi; interval_cases i
    · rw [isDescentDir_iff, iterFromSteps_zero, lsGrad_id_apply, inner_finTwo]; simp [b_δ]
    · rw [isDescentDir_iff, iterFromSteps_succ, iterFromSteps_zero, lsGrad_id_apply, inner_finTwo]
      norm_num [b_δ]
  · intro i hi; interval_cases i
    · rw [landweberConstIter_zero, lsGrad_id_apply, norm_sq_finTwo]; norm_num [b_δ]
    · rw [hx1, lsGrad_id_apply, norm_sq_finTwo]; norm_num [b_δ]
  · rw [iterFromSteps_succ, iterFromSteps_succ, iterFromSteps_zero, Finset.sum_range_succ,
      Finset.sum_range_one, landweberConstIter_zero, hx1, hx2, lsGrad_id_apply, lsGrad_id_apply,
      sub_self, norm_zero, norm_sq_finTwo, norm_sq_finTwo, norm_sq_finTwo]
    norm_num [b_δ]

end IterFromStepsAndProximity

section ResidualBounds

variable {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- **Sharp unsquared residual perturbation bound:** if `‖z - x‖ ^ 2 ≤ C_k * ε`, then
`‖A z - b_δ‖ ≤ ‖A x - b_δ‖ + √(C_k * ε) * ‖A‖`. -/
theorem norm_sub_apply_le_of_norm_sub_sq_le (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {z x : H₁}
    {C_k ε : ℝ} (hprox : ‖z - x‖ ^ 2 ≤ C_k * ε) :
    ‖A z - b_δ‖ ≤ ‖A x - b_δ‖ + Real.sqrt (C_k * ε) * ‖A‖ := by
  have hzx : ‖z - x‖ ≤ Real.sqrt (C_k * ε) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hprox
  calc ‖A z - b_δ‖
      ≤ ‖A x - b_δ‖ + ‖A (z - x)‖ := by
        rw [show A z - b_δ = (A x - b_δ) + A (z - x) by rw [map_sub]; abel]; exact norm_add_le _ _
    _ ≤ ‖A x - b_δ‖ + ‖A‖ * ‖z - x‖ := add_le_add_right (A.le_opNorm _) _
    _ ≤ ‖A x - b_δ‖ + ‖A‖ * Real.sqrt (C_k * ε) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hzx (norm_nonneg A)) _
    _ = ‖A x - b_δ‖ + Real.sqrt (C_k * ε) * ‖A‖ := by ring

/-- **Sharp squared residual bound:**
`lsDiscrepancy A b_δ z ≤ (‖A x - b_δ‖ + √(C_k * ε) * ‖A‖) ^ 2`. -/
theorem lsDiscrepancy_le_sq_add_of_norm_sub_sq_le (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {z x : H₁}
    {C_k ε : ℝ} (hprox : ‖z - x‖ ^ 2 ≤ C_k * ε) :
    lsDiscrepancy A b_δ z ≤ (‖A x - b_δ‖ + Real.sqrt (C_k * ε) * ‖A‖) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_sub_apply_le_of_norm_sub_sq_le A b_δ hprox) 2

/-- **Peter–Paul / Young squared residual bound (`0 < η`):**
`lsDiscrepancy A b_δ z ≤ (1 + η) * lsDiscrepancy A b_δ x + (1 + η⁻¹) * (C_k * ε) * ‖A‖ ^ 2`. -/
theorem lsDiscrepancy_le_young_of_norm_sub_sq_le (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {z x : H₁}
    {C_k ε η : ℝ} (hprox : ‖z - x‖ ^ 2 ≤ C_k * ε) (hη : 0 < η) :
    lsDiscrepancy A b_δ z ≤
      (1 + η) * lsDiscrepancy A b_δ x + (1 + η⁻¹) * (C_k * ε) * ‖A‖ ^ 2 := by
  have hnn : 0 ≤ C_k * ε := (sq_nonneg _).trans hprox
  refine (lsDiscrepancy_le_sq_add_of_norm_sub_sq_le A b_δ hprox).trans ?_
  set p := ‖A x - b_δ‖; set q := Real.sqrt (C_k * ε) * ‖A‖
  have hq2 : q ^ 2 = (C_k * ε) * ‖A‖ ^ 2 := by dsimp only [q]; rw [mul_pow, Real.sq_sqrt hnn]
  rw [lsDiscrepancy_apply, mul_assoc (1 + η⁻¹), ← hq2]
  have hid : (1 + η) * p ^ 2 + (1 + η⁻¹) * q ^ 2 - (p + q) ^ 2 =
      η⁻¹ * (η * p - q) ^ 2 := by field_simp [hη.ne']; ring
  linarith [show 0 ≤ η⁻¹ * (η * p - q) ^ 2 by positivity]

/-- **Factor-`2` squared residual bound (`η = 1`).** -/
theorem lsDiscrepancy_le_two_mul_of_norm_sub_sq_le (A : H₁ →L[ℝ] H₂) (b_δ : H₂) {z x : H₁}
    {C_k ε : ℝ} (hprox : ‖z - x‖ ^ 2 ≤ C_k * ε) :
    lsDiscrepancy A b_δ z ≤ 2 * lsDiscrepancy A b_δ x + 2 * (C_k * ε) * ‖A‖ ^ 2 := by
  simpa only [inv_one, one_add_one_eq_two] using
    lsDiscrepancy_le_young_of_norm_sub_sq_le A b_δ hprox zero_lt_one

/-- **Counterexample to the unscaled additive residual square inequality** for every sequence
`C : ℕ → ℝ`. -/
theorem erratum2_residual_sq_add_counterexample (C : ℕ → ℝ) :
    ∃ (b_δ : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) (e : ℕ → EuclideanSpace ℝ (Fin 2)),
      let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      let z₀ : EuclideanSpace ℝ (Fin 2) := 0
      let x₀ : EuclideanSpace ℝ (Fin 2) := 0
      let ε : ℝ := 1
      Function.Bijective A ∧ 0 < τ ∧ τ < 1 / (2 * ‖A‖ ^ 2) ∧ b_δ ≠ 0 ∧
      IsDescentDir (lsGrad A b_δ) (landweberConstIter A b_δ τ x₀ 0) (e 0) ∧
      ‖e 0 + τ • lsGrad A b_δ (landweberConstIter A b_δ τ x₀ 0)‖ ^ 2 ≤ ε ∧
      ‖iterFromSteps z₀ e 1 - landweberConstIter A b_δ τ x₀ 1‖ ^ 2 ≤ ε ∧
      lsDiscrepancy A b_δ (iterFromSteps z₀ e 1) >
        lsDiscrepancy A b_δ (landweberConstIter A b_δ τ x₀ 1) + C 1 * ε * ‖A‖ ^ 2 := by
  set M : ℝ := max (C 1) 1 + 2
  have hM3 : 3 ≤ M := by have := le_max_right (C 1) 1; linarith
  have hMC : C 1 ≤ M - 2 := by have := le_max_left (C 1) 1; linarith
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0; let b_δ : EuclideanSpace ℝ (Fin 2) := !₂[4 * M, 0]
  refine ⟨b_δ, 1 / 4, fun _ ↦ !₂[M - 1, 0], ?_⟩; dsimp only
  have hx1 : landweberConstIter A b_δ (1 / 4) x₀ 1 = !₂[M, 0] := by
    rw [landweberConstIter_succ, landweberConstIter_zero, landweberGradStep_apply, lsGrad_id_apply]
    ext j; fin_cases j
    · change (0 : ℝ) - 1 / 4 * (0 - 4 * M) = M; ring
    · simp [x₀, b_δ]
  refine ⟨Function.bijective_id, by norm_num, by rw [opNorm_id_finTwo]; norm_num, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [b_δ, Fin.isValue, Matrix.cons_val_zero, PiLp.zero_apply] at this; linarith
  · rw [isDescentDir_iff, landweberConstIter_zero, lsGrad_id_apply, inner_finTwo]
    simp only [b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
      PiLp.neg_apply, PiLp.zero_apply]; nlinarith
  · rw [landweberConstIter_zero, lsGrad_id_apply, norm_sq_finTwo]
    simp only [b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring_nf; norm_num
  · rw [iterFromSteps_succ, iterFromSteps_zero, zero_add, hx1, norm_sq_finTwo]; simp
  · rw [iterFromSteps_succ, iterFromSteps_zero, zero_add, hx1, opNorm_id_finTwo,
      lsDiscrepancy_apply, lsDiscrepancy_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply, norm_sq_finTwo, norm_sq_finTwo]
    simp only [b_δ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
    nlinarith

end ResidualBounds

section FamilyI3AndProxDir

/-- The structured iterative regularization family `ℐ₃` up to horizon `kMax : ℕ∞`. -/
@[nolint defsWithUnderscore]
def structuredFamilyI3 {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (g : H₁ → H₁) (x₀ : H₁) (kMax : ℕ∞) : Set H₁ :=
  {x | ∃ (d : ℕ → H₁) (k : ℕ), 1 ≤ k ∧ (k : ℕ∞) ≤ kMax ∧
    (∀ i < k, IsDescentDir g (iterFromSteps x₀ d i) (d i)) ∧ x = iterFromSteps x₀ d k}
theorem structuredFamilyI3_def {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (g : H₁ → H₁) (x₀ : H₁) (kMax : ℕ∞) :
    structuredFamilyI3 g x₀ kMax =
      {x | ∃ (d : ℕ → H₁) (k : ℕ), 1 ≤ k ∧ (k : ℕ∞) ≤ kMax ∧
        (∀ i < k, IsDescentDir g (iterFromSteps x₀ d i) (d i)) ∧ x = iterFromSteps x₀ d k} := by rfl
@[simp, grind =] theorem mem_structuredFamilyI3_iff {H₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] {g : H₁ → H₁} {x₀ : H₁} {kMax : ℕ∞} {x : H₁} :
    x ∈ structuredFamilyI3 g x₀ kMax ↔
      ∃ (d : ℕ → H₁) (k : ℕ), 1 ≤ k ∧ (k : ℕ∞) ≤ kMax ∧
        (∀ i < k, IsDescentDir g (iterFromSteps x₀ d i) (d i)) ∧ x = iterFromSteps x₀ d k := by
  rfl

/-- Every non-stationary positive-step Landweber iterate belongs to `structuredFamilyI3`. -/
theorem landweberGradIter_mem_structuredFamilyI3 {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (b : H₂) {τ : ℕ → ℝ} {x₀ : H₁} {k : ℕ} {kMax : ℕ∞}
    (hk1 : 1 ≤ k) (hkMax : (k : ℕ∞) ≤ kMax) (hτ : ∀ i < k, 0 < τ i)
    (hg : ∀ i < k, lsGrad A b (landweberGradIter A b τ x₀ i) ≠ 0) :
    landweberGradIter A b τ x₀ k ∈ structuredFamilyI3 (lsGrad A b) x₀ kMax := by
  let d : ℕ → H₁ := fun i ↦ -(τ i) • lsGrad A b (landweberGradIter A b τ x₀ i)
  have hiter := fun m ↦ (landweberGradIter_eq_iterFromSteps A b τ x₀ m).symm
  refine ⟨d, k, hk1, hkMax, fun i hi ↦ ?_, (hiter k).symm⟩
  rw [isDescentDir_iff, hiter i]; dsimp only [d]
  rw [real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq, neg_mul_neg]
  exact mul_pos (hτ i hi) (sq_pos_of_pos (norm_pos_iff.mpr (hg i hi)))

/-- Set inclusion `ℐ₂ ⊆ ℐ₃` (`landweberFamily ⊆ structuredFamilyI3`) whenever all active
Landweber step sizes are positive and iterates before the horizon are non-stationary. -/
theorem landweberFamily_subset_structuredFamilyI3 {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℝ] H₂) (b : H₂) {τ : ℕ → ℝ} {x₀ : H₁} {kMax : ℕ∞}
    (hτ : ∀ i : ℕ, (i : ℕ∞) < kMax → 0 < τ i)
    (hg : ∀ i : ℕ, (i : ℕ∞) < kMax → lsGrad A b (landweberGradIter A b τ x₀ i) ≠ 0) :
    landweberFamily A b τ x₀ kMax ⊆ structuredFamilyI3 (lsGrad A b) x₀ kMax := by
  rintro _ ⟨k, hk1, hkMax, rfl⟩
  exact landweberGradIter_mem_structuredFamilyI3 A b hk1 hkMax
    (fun i hi ↦ hτ i ((Nat.cast_lt.mpr hi).trans_le hkMax))
    (fun i hi ↦ hg i ((Nat.cast_lt.mpr hi).trans_le hkMax))

/-- Concrete planar witness that a finite-`k` penalized gradient iterate `tikhonovGradIter` need
belong neither to `tikhonovFamily1` nor to `structuredFamilyI3`. -/
theorem exists_tikhonovGradIter_not_mem_tikhonovFamily1_and_structuredFamilyI3 :
    ∃ (b : EuclideanSpace ℝ (Fin 2)) (R : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gR : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (lam : ℝ) (τ : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
      let D := lsDiscrepancy A b
      (∀ w, HasGradientAt R (gR w) w) ∧ 0 < lam ∧ (∀ k, 0 < τ k) ∧
      tikhonovGradIter (∇ D) gR lam τ x₀ 1 ∉ tikhonovFamily1 D R ∧
      tikhonovGradIter (∇ D) gR lam τ x₀ 1 ∉ structuredFamilyI3 (lsGrad A b) x₀ 1 := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let p : EuclideanSpace ℝ (Fin 2) := !₂[-2, 1]
  have hx1 : tikhonovGradIter (∇ (lsDiscrepancy A b)) (∇ (lsDiscrepancy A p)) 2
      (fun _ ↦ 1 / 4) 0 1 = !₂[-3 / 2, 1] := by
    rw [tikhonovGradIter_succ, tikhonovGradIter_zero, tikhonovGradStep_apply,
      gradient_lsDiscrepancy, gradient_lsDiscrepancy, lsGrad_id_apply, lsGrad_id_apply]
    ext j; fin_cases j
    · change (0 : ℝ) - 1 / 4 * (2 * (0 - 1) + 2 * (2 * (0 - -2))) = -3 / 2; norm_num
    · change (0 : ℝ) - 1 / 4 * (2 * (0 - 0) + 2 * (2 * (0 - 1))) = 1; norm_num
  refine ⟨b, lsDiscrepancy A p, ∇ (lsDiscrepancy A p), 2, fun _ ↦ 1 / 4, 0,
    fun w ↦ (gradient_lsDiscrepancy A p w).symm ▸ hasGradientAt_lsDiscrepancy A p w,
    by norm_num, fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [hx1, mem_tikhonovFamily1_iff]; rintro ⟨lam', hlam', hmin⟩
    set t : ℝ := 1 / (2 * (1 + lam'))
    have ht_pos : 0 < t := by positivity
    have hle := isMinOn_univ_iff.mp hmin !₂[-3 / 2, 1 - t]
    simp only [tikhonovVarObj_apply, lsDiscrepancy_apply, A, ContinuousLinearMap.id_apply,
      norm_sq_finTwo, b, p, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.sub_apply] at hle
    have hdiff : ((-3 / 2 - 1 : ℝ) ^ 2 + (1 - t - 0) ^ 2 +
        lam' * ((-3 / 2 - -2) ^ 2 + (1 - t - 1) ^ 2)) -
        ((-3 / 2 - 1) ^ 2 + (1 - 0) ^ 2 + lam' * ((-3 / 2 - -2) ^ 2 + (1 - 1) ^ 2)) =
        -(3 / 2) * t := by
      dsimp only [t]; have hden : (1 : ℝ) + lam' ≠ 0 := by linarith
      field_simp [hden]; ring
    linarith
  · rw [hx1, mem_structuredFamilyI3_iff]; rintro ⟨d, k, hk1, hkMax, hdesc, heq⟩
    have hk_eq : k = 1 := le_antisymm (WithTop.coe_le_one.mp hkMax) hk1; subst hk_eq
    have hd0 := hdesc 0 zero_lt_one
    rw [iterFromSteps_succ, iterFromSteps_zero, zero_add] at heq
    rw [isDescentDir_iff, iterFromSteps_zero, ← heq, lsGrad_id_apply, inner_finTwo] at hd0
    norm_num [b] at hd0

/-- Mutual non-inclusion `ℐ₃ ⊈ 𝒯₁` on `EuclideanSpace ℝ (Fin 2)` for every horizon `1 ≤ kMax`. -/
theorem not_subset_structuredFamilyI3_tikhonovFamily1 {kMax : ℕ∞} (hkMax : 1 ≤ kMax) :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2)) (R : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      ¬ (structuredFamilyI3 (lsGrad A b) x₀ kMax ⊆ tikhonovFamily1 (lsDiscrepancy A b) R) := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  refine ⟨A, b, fun z ↦ ‖z - !₂[0, 2]‖ ^ 2, 0, fun hsub ↦ ?_⟩
  have hmem : (!₂[(1 / 2 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) ∈
      structuredFamilyI3 (lsGrad A b) 0 kMax := by
    refine ⟨fun _ ↦ !₂[1 / 2, 2], 1, le_rfl, hkMax, fun i hi ↦ ?_, by simp⟩
    interval_cases i; rw [isDescentDir_iff, iterFromSteps_zero, lsGrad_id_apply, inner_finTwo]
    simp [b]
  rcases hsub hmem with ⟨lam, hlam, hmin⟩
  have hle := isMinOn_univ_iff.mp hmin !₂[1 / 2, 2 * lam / (1 + lam)]
  simp only [tikhonovVarObj_apply, lsDiscrepancy_apply, A, b, ContinuousLinearMap.id_apply,
    norm_sq_finTwo, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply] at hle
  have hden : (1 : ℝ) + lam ≠ 0 := by linarith
  have hdiff : ((1 / 2 - 1) ^ 2 + (2 * lam / (1 + lam) - 0) ^ 2 +
      lam * ((1 / 2 - 0) ^ 2 + (2 * lam / (1 + lam) - 2) ^ 2)) -
      ((1 / 2 - 1) ^ 2 + (2 - 0) ^ 2 + lam * ((1 / 2 - 0) ^ 2 + (2 - 2) ^ 2)) =
      -(4 / (1 + lam)) := by field_simp [hden]; ring
  linarith [show 0 < 4 / (1 + lam) by positivity]

/-- Mutual non-inclusion `𝒯₁ ⊈ ℐ₃` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_subset_tikhonovFamily1_structuredFamilyI3 :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2)) (R : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (kMax : ℕ∞),
      1 ≤ kMax ∧
        ¬ (tikhonovFamily1 (lsDiscrepancy A b) R ⊆ structuredFamilyI3 (lsGrad A b) x₀ kMax) := by
  let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  refine ⟨A, b, fun z ↦ ‖z - !₂[-2, 0]‖ ^ 2, 0, 1, le_rfl, fun hsub ↦ ?_⟩
  have hmem_T1 : (!₂[(-1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈
      tikhonovFamily1 (lsDiscrepancy A b) (fun z ↦ ‖z - !₂[-2, 0]‖ ^ 2) := by
    refine ⟨2, by norm_num, isMinOn_univ_iff.mpr fun z ↦ ?_⟩
    simp only [tikhonovVarObj_apply, lsDiscrepancy_apply, A, b, ContinuousLinearMap.id_apply,
      norm_sq_finTwo, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
    have hsq : (z 0 - 1) ^ 2 + (z 1 - 0) ^ 2 + 2 * ((z 0 - -2) ^ 2 + (z 1 - 0) ^ 2) -
        ((-1 - 1) ^ 2 + (0 - 0) ^ 2 + 2 * ((-1 - -2) ^ 2 + (0 - 0) ^ 2)) =
        3 * (z 0 + 1) ^ 2 + 3 * z 1 ^ 2 := by ring
    nlinarith [sq_nonneg (z 0 + 1), sq_nonneg (z 1)]
  rcases hsub hmem_T1 with ⟨d, k, hk1, hkMax, hdesc, heq⟩
  have hk_eq : k = 1 := le_antisymm (WithTop.coe_le_one.mp hkMax) hk1; subst hk_eq
  have hd0 := hdesc 0 zero_lt_one
  rw [iterFromSteps_succ, iterFromSteps_zero, zero_add] at heq
  rw [isDescentDir_iff, iterFromSteps_zero, ← heq, lsGrad_id_apply, inner_finTwo] at hd0
  norm_num [b] at hd0

/-- Forward–backward step displacement `P (x - τ • g x) - x`. -/
@[nolint defsWithUnderscore]
def proxStepDir {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g P : E → E) (τ : ℝ) (x : E) : E := P (x - τ • g x) - x
theorem proxStepDir_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g P : E → E) (τ : ℝ) : proxStepDir g P τ = fun x ↦ P (x - τ • g x) - x := by rfl
@[simp, grind =] theorem proxStepDir_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g P : E → E) (τ : ℝ) (x : E) : proxStepDir g P τ x = P (x - τ • g x) - x := by rfl

/-- Decomposition `proxStepDir g P τ x = (P (x - τ • g x) - (x - τ • g x)) + (-τ • g x)`. -/
theorem proxStepDir_eq_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g P : E → E) (τ : ℝ) (x : E) :
    proxStepDir g P τ x = (P (x - τ • g x) - (x - τ • g x)) + (-τ • g x) := by
  rw [proxStepDir_apply, neg_smul]; abel

/-- Inner-product lower bound for `proxStepDir` against `-τ • g x` (`0 ≤ τ`). -/
theorem inner_proxStepDir_ge {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (g P : H₁ → H₁) {τ : ℝ} (hτ : 0 ≤ τ) (x : H₁) :
    τ * ‖g x‖ * (τ * ‖g x‖ - ‖P (x - τ • g x) - (x - τ • g x)‖) ≤
      ⟪proxStepDir g P τ x, -τ • g x⟫_ℝ := by
  set u := P (x - τ • g x) - (x - τ • g x); set v := -τ • g x
  have hv_norm : ‖v‖ = τ * ‖g x‖ := by
    dsimp only [v]; rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hτ]
  have hcs : -(‖u‖ * ‖v‖) ≤ ⟪u, v⟫_ℝ := neg_le_of_abs_le (abs_real_inner_le_norm u v)
  rw [proxStepDir_eq_add, inner_add_left, real_inner_self_eq_norm_sq, ← hv_norm]; nlinarith

/-- Sufficient norm-dominance condition for `proxStepDir g P τ x` to be a strict descent
direction. -/
theorem isDescentDir_proxStepDir_of_norm_lt {H₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] (g P : H₁ → H₁) {τ : ℝ} (hτ : 0 ≤ τ) {x : H₁}
    (hnorm : ‖P (x - τ • g x) - (x - τ • g x)‖ < ‖-τ • g x‖) :
    0 < τ ∧ g x ≠ 0 ∧ 0 < ⟪proxStepDir g P τ x, -τ • g x⟫_ℝ ∧
      IsDescentDir g x (proxStepDir g P τ x) := by
  have hv_norm : ‖-τ • g x‖ = τ * ‖g x‖ := by
    rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hτ]
  rw [hv_norm] at hnorm
  have hprod_pos : 0 < τ * ‖g x‖ := (norm_nonneg _).trans_lt hnorm
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ fun h0 ↦ by simp [← h0] at hprod_pos
  have hg_ne : g x ≠ 0 := fun hg0 ↦ by simp [hg0] at hprod_pos
  have hinner_pos : 0 < ⟪proxStepDir g P τ x, -τ • g x⟫_ℝ :=
    (mul_pos hprod_pos (sub_pos.mpr hnorm)).trans_le (inner_proxStepDir_ge g P hτ x)
  have hdesc : IsDescentDir g x (proxStepDir g P τ x) := by
    rw [neg_smul, ← smul_neg, real_inner_smul_right] at hinner_pos
    exact isDescentDir_iff.mpr ((mul_pos_iff_of_pos_left hτ_pos).mp hinner_pos)
  exact ⟨hτ_pos, hg_ne, hinner_pos, hdesc⟩

end FamilyI3AndProxDir

end Papers.arxiv_2106_07795
