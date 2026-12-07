module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Jalal Fadili, Jin Guo, Roy Y.
   He, "Physics Matters in PnP: Recovery Guarantees with the MMSE and NN Denoisers",
   arXiv:2607.29525, https://arxiv.org/abs/2607.29525. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2607_29525.Defs
public import Papers.arxiv_2607_29525.MMSEProperties

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Strong Monotonicity, A-2 Vacuity, and Gaussian Counterexamples for the MMSE Denoiser

This module formalizes Remark 4.9 (`rem:stron_monotonicity`) of Wolf, Fadili, Guo, and He
(arXiv:2607.29525):

- `strongMonotone_mmseDenoiser_weighted_of_condCov_ge`: conditional strong monotonicity of `D_μ`
  in `‖·‖_U` and corrected score hypomonotonicity assuming uniform positive definiteness of
  `Σ_{X|z}` on `V`.
- `not_uniform_posDef_condCovMatrix_of_supportsInCompact`: proof that under standing
  Assumption (A-2) (`SupportsInCompact`), `Σ_{X|z}` cannot be uniformly positive definite on `V`.
- `counterexample_rem_strong_monotonicity_gaussian_1d`: 1D Gaussian counterexamples refuting the
  Euclidean weak-convexity and strong-convexity assertions of Remark 4.9.
-/

public section

namespace Papers.arxiv_2607_29525

open MeasureTheory ProbabilityTheory Matrix PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace NNReal MatrixOrder

noncomputable section

section Helpers

private lemma toEuclideanLin_mul_apply {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin u = A.toEuclideanLin (B.toEuclideanLin u) := by
  have h := Matrix.toLin_mul
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin l) ℝ).toBasis A B
  simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal] using LinearMap.congr_fun h u

private lemma toEuclideanLin_one_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u = u := by
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

private lemma adjoint_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm

private lemma inner_toEuclideanLin_symm {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsHermitian) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪U.toEuclideanLin x, y⟫ = ⟪x, U.toEuclideanLin y⟫ := by
  have hadj : U.toEuclideanLin.adjoint = U.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hU.eq]
  rw [← LinearMap.adjoint_inner_right, hadj]

private lemma norm_transpose_toEuclideanLin_le {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Pᵀ.toEuclideanLin v‖ ≤ ‖v‖ := by
  have h1 : ‖Pᵀ.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ * ‖Pᵀ.toEuclideanLin v‖ := by
    rw [← real_inner_self_eq_norm_sq, ← adjoint_toEuclideanLin, LinearMap.adjoint_inner_right,
      adjoint_toEuclideanLin]
    calc ⟪P.toEuclideanLin (Pᵀ.toEuclideanLin v), v⟫
        ≤ ‖P.toEuclideanLin (Pᵀ.toEuclideanLin v)‖ * ‖v‖ := real_inner_le_norm _ _
      _ = ‖Pᵀ.toEuclideanLin v‖ * ‖v‖ := by rw [norm_toEuclideanLin_of_isOrthonormalCols hP]
      _ = ‖v‖ * ‖Pᵀ.toEuclideanLin v‖ := mul_comm _ _
  nlinarith [norm_nonneg (Pᵀ.toEuclideanLin v), norm_nonneg v]

private lemma integrable_gaussianKernel_smul_id {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ gaussianKernel P S_tilde (z - x) • x) μ := by
  obtain ⟨_, _, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have hcont : Continuous fun x ↦ gaussianKernel P S_tilde (z - x) • x :=
    ((continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)).smul
      continuous_id
  have haeX : ∀ᵐ x ∂μ, x ∈ X := ae_iff.mpr (by simpa [Set.compl_def] using hμX)
  refine Integrable.mono' (integrable_const M) hcont.aestronglyMeasurable
    (haeX.mono fun x hx ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (le_of_lt (gaussianKernel_pos P S_tilde _))]
  calc gaussianKernel P S_tilde (z - x) * ‖x‖
      ≤ 1 * M := mul_le_mul (gaussianKernel_le_one P hS _) (hXbound x hx)
        (norm_nonneg _) zero_le_one
    _ = M := one_mul M

private lemma integral_gaussianKernel_smul_id_eq {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∫ x, gaussianKernel P S_tilde (z - x) • x ∂μ =
      marginalDensity P S_tilde μ z • mmseDenoiser P S_tilde μ z := by
  obtain ⟨hXcomp, _, _, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have hp : marginalDensity P S_tilde μ z ≠ 0 :=
    ne_of_gt (marginalDensity_pos P hS hXcomp hμX z)
  rw [mmseDenoiser_apply, smul_smul, mul_inv_cancel₀ hp, one_smul]

private lemma integrable_gaussianKernel_mul_coord_sub {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (z : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      gaussianKernel P S_tilde (z - x) * (x i * x j)) μ := by
  obtain ⟨_, hMpos, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      gaussianKernel P S_tilde (z - x) * (x i * x j) :=
    ((continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)).mul
      ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j))
  have haeX : ∀ᵐ x ∂μ, x ∈ X := ae_iff.mpr (by simpa [Set.compl_def] using hμX)
  refine Integrable.mono' (integrable_const (M ^ 2)) hcont.aestronglyMeasurable
    (haeX.mono fun x hx ↦ ?_)
  have hk0 : 0 ≤ gaussianKernel P S_tilde (z - x) := le_of_lt (gaussianKernel_pos P S_tilde _)
  have hk1 : gaussianKernel P S_tilde (z - x) ≤ 1 := gaussianKernel_le_one P hS _
  have hi : |x i| ≤ M := le_trans (PiLp.norm_apply_le x i) (hXbound x hx)
  have hj : |x j| ≤ M := le_trans (PiLp.norm_apply_le x j) (hXbound x hx)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk0]
  have hij : |x i| * |x j| ≤ M ^ 2 := by
    rw [sq]; exact mul_le_mul hi hj (abs_nonneg _) (le_of_lt hMpos)
  calc gaussianKernel P S_tilde (z - x) * (|x i| * |x j|)
      ≤ 1 * M ^ 2 := mul_le_mul hk1 hij (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    _ = M ^ 2 := one_mul _

private lemma integral_finset_sum_fin {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (t : Finset (Fin n)) (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hg : ∀ a ∈ t, Integrable (g a) μ) :
    Integrable (fun x ↦ ∑ a ∈ t, g a x) μ ∧
      ∑ a ∈ t, ∫ x, g a x ∂μ = ∫ x, ∑ a ∈ t, g a x ∂μ := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    obtain ⟨hi, heq⟩ := ih (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
    have ha' : Integrable (g a) μ := hg a (Finset.mem_insert_self a t)
    refine ⟨(ha'.add hi).congr (Filter.Eventually.of_forall fun x ↦ by
      change g a x + ∑ b ∈ t, g b x = ∑ b ∈ insert a t, g b x
      exact (Finset.sum_insert (f := fun b ↦ g b x) ha).symm), ?_⟩
    rw [Finset.sum_insert ha, heq, ← integral_add ha' hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Finset.sum_insert ha]

private lemma lambdaMin_smul_one {r : ℕ} (hr : 0 < r) (c : ℝ) :
    lambdaMin (c • (1 : Matrix (Fin r) (Fin r) ℝ)) = c := by
  rw [lambdaMin_def]
  have hset : {⟪(c • (1 : Matrix (Fin r) (Fin r) ℝ)).toEuclideanLin u, u⟫ |
      (u : EuclideanSpace ℝ (Fin r)) (_ : ‖u‖ = 1)} = {c} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    · rintro rfl
      refine ⟨EuclideanSpace.single ⟨0, hr⟩ 1, by simp, ?_⟩
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      simp
  rw [hset, csInf_singleton]

private lemma posDef_sq_smul_one {r : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  simpa using (Matrix.PosDef.one (n := Fin r) (R := ℝ)).smul (sq_pos_of_pos hσ)

private lemma precisionOp_isotropic {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    precisionOp P (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)) = (σ ^ 2)⁻¹ • (P * Pᵀ) := by
  have hinv : (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ = (σ ^ 2)⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos hσ)), one_smul]
  rw [precisionOp_def, hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

private lemma hasFDerivAt_norm_sq_euclid {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
  have h := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
  have hfun : (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪id w, id w⟫) =
      fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2 := by
    funext w; exact real_inner_self_eq_norm_sq w
  rw [hfun] at h
  have hderiv : (2 : ℝ) • innerSL ℝ z =
      (fderivInnerCLM ℝ (id z, id z)).comp
        ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)) := by
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_eq_mul]
    rw [real_inner_comm v z]
    ring
  rwa [hderiv]

end Helpers

/-! ### Remark 4.9 (`rem:stron_monotonicity`): Conditional Strong Monotonicity, A-2 Vacuity,
and Gaussian Disproof -/

section Remark4_9

/-- Remark 4.9 (`rem:stron_monotonicity`): for priors (in particular non-compactly supported
priors such as Gaussians) satisfying the MMSE Jacobian identity (`hderiv`) and Tweedie score
identity (`hgrad`), if `Σ_{X|z}` is uniformly positive definite on `V` with lower bound `α > 0`,
then `D_μ` is `α * (λ_max(S_tilde))⁻¹`-strongly monotone in `‖·‖_U`, and when `α ≤ λ_max(S_tilde)`
the score satisfies the corrected hypomonotonicity bound with weak-convexity constant
`(λ_min(S_tilde))⁻¹ - α * (λ_min(S_tilde))⁻¹ * (λ_max(S_tilde))⁻¹`. -/
theorem strongMonotone_mmseDenoiser_weighted_of_condCov_ge {n r : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_tilde : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef) (hr : 0 < r)
    {α : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hderiv : ∀ z : EuclideanSpace ℝ (Fin n),
      HasFDerivAt (mmseDenoiser P S_tilde μ)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (condCovMatrix P S_tilde μ z * precisionOp P S_tilde)) z)
    (hgrad : ∀ z : EuclideanSpace ℝ (Fin n),
      HasGradientAt (fun w ↦ Real.log (marginalDensity P S_tilde μ w))
        ((precisionOp P S_tilde).toEuclideanLin (mmseDenoiser P S_tilde μ z - z)) z)
    (hα_pos : 0 < α)
    (hα : ∀ z ∈ subspaceV P, ∀ w ∈ subspaceV P, ‖w‖ = 1 →
      α ≤ ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin w, w⟫)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ subspaceV P) (hv : v ∈ subspaceV P) :
    α * (lambdaMax S_tilde)⁻¹ * weightedNorm (precisionOp P S_tilde) (u - v) ^ 2 ≤
        weightedInner (precisionOp P S_tilde)
          (mmseDenoiser P S_tilde μ u - mmseDenoiser P S_tilde μ v) (u - v) ∧
      (α ≤ lambdaMax S_tilde →
        0 ≤ ((lambdaMin S_tilde)⁻¹ - α * (lambdaMin S_tilde)⁻¹ * (lambdaMax S_tilde)⁻¹) *
              ‖u - v‖ ^ 2 +
            ⟪gradient (fun z ↦ Real.log (marginalDensity P S_tilde μ z)) u -
              gradient (fun z ↦ Real.log (marginalDensity P S_tilde μ z)) v, u - v⟫) := by
  set U := precisionOp P S_tilde; set h := u - v
  have hU_psd : U.PosSemidef := precisionOp_posSemidef P hS
  have hlmax_pos : 0 < lambdaMax S_tilde :=
    lt_of_lt_of_le (lambdaMin_pos hS hr) (lambdaMin_le_lambdaMax hS.posSemidef hr)
  set c := α * (lambdaMax S_tilde)⁻¹ * weightedNorm U h ^ 2
  have hUh_mem : U.toEuclideanLin h ∈ subspaceV P := by
    rw [show U = P * S_tilde⁻¹ * Pᵀ from precisionOp_def P S_tilde, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply]; exact toEuclideanLin_mem_subspaceV P _
  have hUh_lb : (lambdaMax S_tilde)⁻¹ * weightedInner U h h ≤ ‖U.toEuclideanLin h‖ ^ 2 := by
    set y := S_tilde⁻¹.toEuclideanLin (Pᵀ.toEuclideanLin h)
    have hnorm : ‖U.toEuclideanLin h‖ = ‖y‖ := by
      rw [show U = P * S_tilde⁻¹ * Pᵀ from precisionOp_def P S_tilde, toEuclideanLin_mul_apply,
        toEuclideanLin_mul_apply, norm_toEuclideanLin_of_isOrthonormalCols hP]
    have hSy : S_tilde.toEuclideanLin y = Pᵀ.toEuclideanLin h := by
      rw [← toEuclideanLin_mul_apply,
        Matrix.mul_nonsing_inv S_tilde (isUnit_iff_ne_zero.mpr (ne_of_gt hS.det_pos)),
        toEuclideanLin_one_apply]
    rw [hnorm, inv_mul_le_iff₀ hlmax_pos, weightedInner_precisionOp_eq]
    change ⟪Pᵀ.toEuclideanLin h, y⟫ ≤ _
    rw [← hSy]
    exact inner_le_lambdaMax_mul_norm_sq hS.posSemidef hr y
  have hstrong : c ≤
    weightedInner U (mmseDenoiser P S_tilde μ u - mmseDenoiser P S_tilde μ v) h := by
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ v + t • h
    let φ : ℝ → ℝ := fun t ↦ weightedInner U (mmseDenoiser P S_tilde μ (γ t)) h - c * t
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (⟪(condCovMatrix P S_tilde μ (γ t)).toEuclideanLin (U.toEuclideanLin h),
          U.toEuclideanLin h⟫ - c) t := fun t ↦ by
      have hγ : HasDerivAt γ h t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const h).const_add v
      have hφ1 := (innerSL ℝ (U.toEuclideanLin h)).hasFDerivAt.comp_hasDerivAt t
        ((hderiv (γ t)).comp_hasDerivAt t hγ)
      have hlin : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id' t).const_mul c
      have hφ_eq : φ = fun s ↦ ⟪U.toEuclideanLin h, mmseDenoiser P S_tilde μ (γ s)⟫ - c * s := by
        funext s; simp only [φ, weightedInner_apply, real_inner_comm]
      rw [hφ_eq, show ⟪(condCovMatrix P S_tilde μ (γ t)).toEuclideanLin (U.toEuclideanLin h),
          U.toEuclideanLin h⟫ = ⟪U.toEuclideanLin h, Matrix.toEuclideanCLM (𝕜 := ℝ)
            (condCovMatrix P S_tilde μ (γ t) * U) h⟫ by
        rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_mul_apply, real_inner_comm]]
      exact hφ1.sub hlin
    have hmono : Monotone φ := monotone_of_deriv_nonneg (fun t ↦ (hφ_deriv t).differentiableAt)
      fun t ↦ by
        rw [(hφ_deriv t).deriv, sub_nonneg]
        have hstep : α * ‖U.toEuclideanLin h‖ ^ 2 ≤
            ⟪(condCovMatrix P S_tilde μ (γ t)).toEuclideanLin (U.toEuclideanLin h),
              U.toEuclideanLin h⟫ := by
          by_cases hz : U.toEuclideanLin h = 0
          · simp [hz]
          · have hn : 0 < ‖U.toEuclideanLin h‖ := norm_pos_iff.mpr hz
            have hw := hα (γ t)
              (Submodule.add_mem _ hv (Submodule.smul_mem _ t (Submodule.sub_mem _ hu hv)))
              (‖U.toEuclideanLin h‖⁻¹ • U.toEuclideanLin h) (Submodule.smul_mem _ _ hUh_mem)
              (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hn)),
                inv_mul_cancel₀ (ne_of_gt hn)])
            rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hw
            have hmul := mul_le_mul_of_nonneg_right hw (sq_nonneg ‖U.toEuclideanLin h‖)
            have hne : ‖U.toEuclideanLin h‖ ≠ 0 := ne_of_gt hn
            exact le_trans hmul (le_of_eq (by field_simp [hne]))
        calc c = α * ((lambdaMax S_tilde)⁻¹ * weightedInner U h h) := by
              dsimp only [c]; rw [sq_weightedNorm hU_psd h]; ring
          _ ≤ α * ‖U.toEuclideanLin h‖ ^ 2 := mul_le_mul_of_nonneg_left hUh_lb (le_of_lt hα_pos)
          _ ≤ _ := hstep
    have h01 := hmono zero_le_one
    have hdiff : φ 1 - φ 0 =
        weightedInner U (mmseDenoiser P S_tilde μ u - mmseDenoiser P S_tilde μ v) h - c := by
      simp only [φ, γ, zero_smul, add_zero, one_smul, add_sub_cancel, weightedInner_apply,
        inner_sub_left, mul_one, mul_zero, sub_zero, h]; ring
    linarith
  refine ⟨hstrong, fun hα_le ↦ ?_⟩
  have hscore : ⟪gradient (fun z ↦ Real.log (marginalDensity P S_tilde μ z)) u -
        gradient (fun z ↦ Real.log (marginalDensity P S_tilde μ z)) v, h⟫ =
      weightedInner U (mmseDenoiser P S_tilde μ u - mmseDenoiser P S_tilde μ v) h -
        weightedInner U h h := by
    rw [(hgrad u).gradient, (hgrad v).gradient, ← map_sub,
      show mmseDenoiser P S_tilde μ u - u - (mmseDenoiser P S_tilde μ v - v) =
        (mmseDenoiser P S_tilde μ u - mmseDenoiser P S_tilde μ v) - h by dsimp only [h]; abel,
      map_sub, inner_sub_left, inner_toEuclideanLin_symm hU_psd.isHermitian,
      inner_toEuclideanLin_symm hU_psd.isHermitian, weightedInner_apply, weightedInner_apply]
  have hquad := (precisionOp_quadratic_bounds hP hS hr (Submodule.sub_mem _ hu hv)).2
  rw [inner_toEuclideanLin_symm hU_psd.isHermitian, ← weightedInner_apply] at hquad
  have h1 : 0 ≤ 1 - α * (lambdaMax S_tilde)⁻¹ := by
    rw [sub_nonneg, ← div_eq_mul_inv, div_le_one hlmax_pos]; exact hα_le
  have h2 := mul_le_mul_of_nonneg_left hquad h1
  dsimp only [c] at hstrong
  rw [sq_weightedNorm hU_psd h] at hstrong; rw [hscore]; nlinarith

private lemma inner_condCovMatrix_le_weighted_sq {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (z w : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin w, w⟫ ≤
      (marginalDensity P S_tilde μ z)⁻¹ *
        ∫ x, gaussianKernel P S_tilde (z - x) * (⟪x, w⟫ - s) ^ 2 ∂μ := by
  obtain ⟨hXcomp, hMpos, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have hp : 0 < marginalDensity P S_tilde μ z := marginalDensity_pos P hS hXcomp hμX z
  have hquad : ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin w, w⟫ =
      (marginalDensity P S_tilde μ z)⁻¹ *
        (∫ x, gaussianKernel P S_tilde (z - x) * (⟪x, w⟫) ^ 2 ∂μ) -
      (⟪mmseDenoiser P S_tilde μ z, w⟫) ^ 2 := by
    rw [show ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin w, w⟫ =
        ∑ i : Fin n, ∑ j : Fin n, w i * w j * condCovMatrix P S_tilde μ z i j by
      rw [PiLp.inner_apply]; simp_rw [RCLike.inner_apply, conj_trivial,
        ← Matrix.toEuclideanCLM_apply,
        Matrix.toEuclideanCLM_apply_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    simp_rw [condCovMatrix_apply, mul_sub, Finset.sum_sub_distrib]; congr 1
    · simp_rw [show ∀ i j : Fin n, w i * w j * ((marginalDensity P S_tilde μ z)⁻¹ *
          ∫ x, gaussianKernel P S_tilde (z - x) * (x i * x j) ∂μ) =
          (marginalDensity P S_tilde μ z)⁻¹ *
            ∫ x, w i * w j * (gaussianKernel P S_tilde (z - x) * (x i * x j)) ∂μ from
        fun i j ↦ by rw [integral_const_mul]; ring, ← Finset.mul_sum]; congr 1
      have hij : ∀ i j : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          w i * w j * (gaussianKernel P S_tilde (z - x) * (x i * x j))) μ :=
        fun i j ↦ (integrable_gaussianKernel_mul_coord_sub P hS hX z i j).const_mul _
      simp_rw [fun i ↦ (integral_finset_sum_fin Finset.univ _ fun j _ ↦ hij i j).2]
      rw [(integral_finset_sum_fin Finset.univ _
        fun i _ ↦ (integral_finset_sum_fin Finset.univ _ fun j _ ↦ hij i j).1).2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [sq, PiLp.inner_apply, Finset.sum_mul, Finset.mul_sum]
      simp_rw [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [sq, PiLp.inner_apply, Finset.sum_mul]
      simp_rw [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have haeX : ∀ᵐ x ∂μ, x ∈ X := ae_iff.mpr (by simpa [Set.compl_def] using hμX)
  have hint_k := integrable_gaussianKernel_sub P hS (μ := μ) z
  have hk_bd : ∀ x ∈ X, |⟪x, w⟫| ≤ M * ‖w‖ := fun x hx ↦
    le_trans (abs_real_inner_le_norm x w)
      (mul_le_mul_of_nonneg_right (hXbound x hx) (norm_nonneg w))
  have hint_k1 : Integrable (fun x ↦ gaussianKernel P S_tilde (z - x) * ⟪x, w⟫) μ :=
    Integrable.mono' (integrable_const (M * ‖w‖))
      (((continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)).mul
        (continuous_id.inner continuous_const)).aestronglyMeasurable (haeX.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_of_lt (gaussianKernel_pos P S_tilde _))]
      exact (mul_le_mul (gaussianKernel_le_one P hS _) (hk_bd x hx)
        (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _))
  have hint_k2 : Integrable (fun x ↦ gaussianKernel P S_tilde (z - x) * (⟪x, w⟫) ^ 2) μ :=
    Integrable.mono' (integrable_const ((M * ‖w‖) ^ 2))
      (((continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)).mul
        ((continuous_id.inner continuous_const).pow 2)).aestronglyMeasurable
        (haeX.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg
        (mul_nonneg (le_of_lt (gaussianKernel_pos P S_tilde _)) (sq_nonneg _))]
      have hsq : (⟪x, w⟫) ^ 2 ≤ (M * ‖w‖) ^ 2 := by
        rw [← sq_abs]; nlinarith [hk_bd x hx, abs_nonneg ⟪x, w⟫,
          mul_nonneg (le_of_lt hMpos) (norm_nonneg w)]
      exact (mul_le_mul (gaussianKernel_le_one P hS _) hsq (sq_nonneg _) zero_le_one).trans_eq
        (one_mul _))
  have hmean : ∫ x, gaussianKernel P S_tilde (z - x) * ⟪x, w⟫ ∂μ =
      marginalDensity P S_tilde μ z * ⟪mmseDenoiser P S_tilde μ z, w⟫ := by
    have h1 := integral_inner (𝕜 := ℝ) (c := w) (integrable_gaussianKernel_smul_id P hS hX z)
    rw [integral_gaussianKernel_smul_id_eq P hS hX z, real_inner_smul_right, real_inner_comm] at h1
    rw [← h1]; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [real_inner_smul_right, real_inner_comm])
  have hint_sub : Integrable (fun x ↦ gaussianKernel P S_tilde (z - x) * (⟪x, w⟫) ^ 2 -
      (2 * s) * (gaussianKernel P S_tilde (z - x) * ⟪x, w⟫)) μ :=
    hint_k2.sub (hint_k1.const_mul _)
  have hint_s2 : Integrable (fun x ↦ s ^ 2 * gaussianKernel P S_tilde (z - x)) μ :=
    hint_k.const_mul _
  have hint_k1m : Integrable (fun x ↦ (2 * s) * (gaussianKernel P S_tilde (z - x) * ⟪x, w⟫)) μ :=
    hint_k1.const_mul _
  rw [show (fun x ↦ gaussianKernel P S_tilde (z - x) * (⟪x, w⟫ - s) ^ 2) = fun x ↦
      (gaussianKernel P S_tilde (z - x) * (⟪x, w⟫) ^ 2 -
        (2 * s) * (gaussianKernel P S_tilde (z - x) * ⟪x, w⟫)) +
        s ^ 2 * gaussianKernel P S_tilde (z - x) by funext x; ring,
    integral_add hint_sub hint_s2, integral_sub hint_k2 hint_k1m, integral_const_mul,
    integral_const_mul, hmean, ← marginalDensity_apply, hquad]
  have hp_ne : marginalDensity P S_tilde μ z ≠ 0 := ne_of_gt hp
  have hdiff : (marginalDensity P S_tilde μ z)⁻¹ *
        ((∫ x, gaussianKernel P S_tilde (z - x) * (⟪x, w⟫) ^ 2 ∂μ) -
          2 * s * (marginalDensity P S_tilde μ z * ⟪mmseDenoiser P S_tilde μ z, w⟫) +
          s ^ 2 * marginalDensity P S_tilde μ z) -
      ((marginalDensity P S_tilde μ z)⁻¹ *
        (∫ x, gaussianKernel P S_tilde (z - x) * (⟪x, w⟫) ^ 2 ∂μ) -
        (⟪mmseDenoiser P S_tilde μ z, w⟫) ^ 2) = (⟪mmseDenoiser P S_tilde μ z, w⟫ - s) ^ 2 := by
    field_simp [hp_ne]; ring
  linarith [sq_nonneg (⟪mmseDenoiser P S_tilde μ z, w⟫ - s)]

/-- Vacuity of Remark 4.9 (`rem:stron_monotonicity`) under standing Assumption (A-2):
for any compactly supported probability measure `μ`, the conditional covariance `Σ_{X|z}` cannot
be uniformly positive definite on `V = subspaceV P`. -/
theorem not_uniform_posDef_condCovMatrix_of_supportsInCompact {n r : ℕ}
    {P : Matrix (Fin n) (Fin r) ℝ} {S_tilde : Matrix (Fin r) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef) (hr : 0 < r)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) :
    ¬ ∃ α : ℝ, 0 < α ∧ ∀ z ∈ subspaceV P, ∀ w ∈ subspaceV P, ‖w‖ = 1 →
      α ≤ ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin w, w⟫ := by
  rintro ⟨α, hα_pos, hα⟩
  obtain ⟨hXcomp, hMpos, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  set U := precisionOp P S_tilde; have hU_psd := precisionOp_posSemidef P hS
  set e₀ := hS.inv.isHermitian.eigenvectorBasis ⟨0, hr⟩
  set μ₀ := hS.inv.isHermitian.eigenvalues ⟨0, hr⟩
  have hμ₀ : 0 < μ₀ := hS.inv.eigenvalues_pos ⟨0, hr⟩
  set w := P.toEuclideanLin e₀
  have hw_mem : w ∈ subspaceV P := toEuclideanLin_mem_subspaceV P e₀
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_toEuclideanLin_of_isOrthonormalCols hP]
    exact hS.inv.isHermitian.eigenvectorBasis.orthonormal.1 ⟨0, hr⟩
  have hUw : U.toEuclideanLin w = μ₀ • w := by
    rw [show U = P * S_tilde⁻¹ * Pᵀ from precisionOp_def P S_tilde, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_apply, toEuclideanLin_transpose_mul_self hP,
      hS.inv.isHermitian.toEuclideanLin_eigenvectorBasis, map_smul]; rfl
  obtain ⟨xstar, hxstar_mem, hxstar_max⟩ := hX.isCompact_support.exists_isMaxOn
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ))
    (show Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, w⟫ from
      continuous_id.inner continuous_const).continuousOn
  set s := ⟪xstar, w⟫; set ε := Real.sqrt (α / 2)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (half_pos hα_pos)
  have hε_sq : ε ^ 2 = α / 2 := Real.sq_sqrt (le_of_lt (half_pos hα_pos))
  set B : Set (EuclideanSpace ℝ (Fin n)) := {x | s - ε / 2 < ⟪x, w⟫}
  have hB_open : IsOpen B := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hμB_pos : 0 < μ.real B := ENNReal.toReal_pos
    (ne_of_gt ((Measure.mem_support_iff_forall xstar).mp hxstar_mem B
      (hB_open.mem_nhds (by change s - ε / 2 < s; linarith)))) (measure_ne_top μ B)
  set cU := (lambdaMin S_tilde)⁻¹ * M ^ 2; set K := 4 * M ^ 2 / μ.real B
  have hK_pos : 0 < K := div_pos (by positivity) hμB_pos
  set t := max 0 ((cU / 2 - Real.log (α / (2 * K)) + 1) / (μ₀ * ε / 2))
  have ht_nn : 0 ≤ t := le_max_left _ _; set z := t • w
  have hkern : ∀ x, gaussianKernel P S_tilde (z - x) =
      Real.exp (-t ^ 2 * μ₀ / 2) * Real.exp (-weightedInner U x x / 2 + t * μ₀ * ⟪x, w⟫) :=
        fun x ↦ by
    rw [gaussianKernel_apply, ← Real.exp_add]; congr 1
    have hsym : ⟪w, U.toEuclideanLin x⟫ = μ₀ * ⟪x, w⟫ := by
      rw [← inner_toEuclideanLin_symm hU_psd.isHermitian, hUw, real_inner_smul_left,
        real_inner_comm]
    change -(weightedInner U (z - x) (z - x)) / 2 = _
    simp only [z, weightedInner_apply, map_sub, map_smul, hUw, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hw_norm, one_pow,
      hsym]; ring
  have hsq_bd : ∀ x ∈ μ.support, (⟪x, w⟫ - s) ^ 2 ≤ 4 * M ^ 2 := fun x hx ↦ by
    have hxM : |⟪x, w⟫| ≤ M := by
      simpa [hw_norm] using le_trans (abs_real_inner_le_norm x w)
        (mul_le_mul_of_nonneg_right (hXbound x (hX.support_subset hx)) (norm_nonneg w))
    have hsM : |s| ≤ M := by
      simpa [hw_norm] using le_trans (abs_real_inner_le_norm xstar w)
        (mul_le_mul_of_nonneg_right (hXbound xstar (hX.support_subset hxstar_mem)) (norm_nonneg w))
    have habs : |⟪x, w⟫ - s| ≤ 2 * M := calc
      |⟪x, w⟫ - s| ≤ |⟪x, w⟫| + |s| := abs_sub _ _
      _ ≤ M + M := add_le_add hxM hsM
      _ = 2 * M := by ring
    rw [← sq_abs]; nlinarith [abs_nonneg (⟪x, w⟫ - s), hMpos]
  have hae_supp : ∀ᵐ x ∂μ, x ∈ μ.support := ae_iff.mpr Measure.measure_compl_support
  have hint_k := integrable_gaussianKernel_sub P hS (μ := μ) z
  have hnum_le : ∫ x, gaussianKernel P S_tilde (z - x) * (⟪x, w⟫ - s) ^ 2 ∂μ ≤
      (α / 2) * marginalDensity P S_tilde μ z +
        4 * M ^ 2 * Real.exp (-t ^ 2 * μ₀ / 2) * Real.exp (t * μ₀ * (s - ε)) := by
    have hint_lhs : Integrable (fun x ↦ gaussianKernel P S_tilde (z - x) * (⟪x, w⟫ - s) ^ 2) μ :=
      Integrable.mono' (integrable_const (4 * M ^ 2))
        (((continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)).mul
          (((continuous_id.inner continuous_const).sub
            continuous_const).pow 2)).aestronglyMeasurable
        (hae_supp.mono fun x hx ↦ by
          rw [Real.norm_of_nonneg
            (mul_nonneg (le_of_lt (gaussianKernel_pos P S_tilde _)) (sq_nonneg _))]
          exact (mul_le_mul (gaussianKernel_le_one P hS _) (hsq_bd x hx)
            (sq_nonneg _) zero_le_one).trans_eq
            (one_mul _))
    have hpt : ∀ᵐ x ∂μ, gaussianKernel P S_tilde (z - x) * (⟪x, w⟫ - s) ^ 2 ≤
        (α / 2) * gaussianKernel P S_tilde (z - x) +
          4 * M ^ 2 * Real.exp (-t ^ 2 * μ₀ / 2) * Real.exp (t * μ₀ * (s - ε)) :=
      hae_supp.mono fun x hx ↦ by
        have hxs : ⟪x, w⟫ ≤ s := hxstar_max hx
        have hk_nn : 0 ≤ gaussianKernel P S_tilde (z - x) :=
          le_of_lt (gaussianKernel_pos P S_tilde _)
        by_cases hcase : s - ε < ⟪x, w⟫
        · have hsq : (⟪x, w⟫ - s) ^ 2 ≤ α / 2 := by rw [← hε_sq]; nlinarith
          have h1 : gaussianKernel P S_tilde (z - x) * (⟪x, w⟫ - s) ^ 2 ≤
              (α / 2) * gaussianKernel P S_tilde (z - x) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsq hk_nn
          have h2 : 0 ≤ 4 * M ^ 2 * Real.exp (-t ^ 2 * μ₀ / 2) * Real.exp (t * μ₀ * (s - ε)) := by
            positivity
          linarith
        · push Not at hcase
          have hk_le : gaussianKernel P S_tilde (z - x) ≤
              Real.exp (-t ^ 2 * μ₀ / 2) * Real.exp (t * μ₀ * (s - ε)) := by
            rw [hkern x]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt (Real.exp_pos _))
            have := mul_le_mul_of_nonneg_left hcase (mul_nonneg ht_nn (le_of_lt hμ₀))
            linarith [weightedInner_nonneg hU_psd x]
          have hmul := mul_le_mul hk_le (hsq_bd x hx) (sq_nonneg _)
            (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
          nlinarith
    have hint_rhs : Integrable (fun x ↦ (α / 2) * gaussianKernel P S_tilde (z - x) +
        4 * M ^ 2 * Real.exp (-t ^ 2 * μ₀ / 2) * Real.exp (t * μ₀ * (s - ε))) μ :=
      (hint_k.const_mul _).add (integrable_const _)
    have h1 := integral_mono_ae hint_lhs hint_rhs hpt
    have hint_k_mul : Integrable (fun x ↦ (α / 2) * gaussianKernel P S_tilde (z - x)) μ :=
      hint_k.const_mul _
    have hint_c : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦
        4 * M ^ 2 * Real.exp (-t ^ 2 * μ₀ / 2) * Real.exp (t * μ₀ * (s - ε))) μ :=
      integrable_const _
    rwa [integral_add hint_k_mul hint_c, integral_const_mul,
      integral_const, probReal_univ, one_smul, ← marginalDensity_apply] at h1
  have hden_ge : μ.real B * (Real.exp (-t ^ 2 * μ₀ / 2) *
      Real.exp (-cU / 2 + t * μ₀ * (s - ε / 2))) ≤ marginalDensity P S_tilde μ z := by
    have h1 : ∫ x in B, Real.exp (-t ^ 2 * μ₀ / 2) * Real.exp (-cU / 2 + t * μ₀ * (s - ε / 2)) ∂μ ≤
        ∫ x in B, gaussianKernel P S_tilde (z - x) ∂μ := by
      refine integral_mono_ae (integrableOn_const (measure_ne_top μ B) eNorm_lt_top.ne)
        hint_k.integrableOn ?_
      filter_upwards [ae_restrict_mem hB_open.measurableSet,
        ae_restrict_of_ae (hae_supp.mono fun x hx ↦ hX.support_subset hx)] with x hxB hxX
      rw [hkern x]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt (Real.exp_pos _))
      have hU' : weightedInner U x x ≤ cU := by
        rw [weightedInner_precisionOp_eq, real_inner_comm]
        calc ⟪S_tilde⁻¹.toEuclideanLin (Pᵀ.toEuclideanLin x), Pᵀ.toEuclideanLin x⟫
            ≤ lambdaMax S_tilde⁻¹ * ‖Pᵀ.toEuclideanLin x‖ ^ 2 :=
              inner_le_lambdaMax_mul_norm_sq hS.inv.posSemidef hr _
          _ ≤ (lambdaMin S_tilde)⁻¹ * M ^ 2 := by
              rw [lambdaMax_inv hS hr]
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt (lambdaMin_pos hS hr)))
              have h1 := le_trans (norm_transpose_toEuclideanLin_le hP x) (hXbound x hxX)
              nlinarith [norm_nonneg (Pᵀ.toEuclideanLin x), hMpos]
      have htm := mul_le_mul_of_nonneg_left (le_of_lt (show s - ε / 2 < ⟪x, w⟫ from hxB))
        (mul_nonneg ht_nn (le_of_lt hμ₀))
      linarith
    rw [setIntegral_const, smul_eq_mul] at h1
    exact le_trans h1 ((setIntegral_le_integral hint_k
      (Filter.Eventually.of_forall fun x ↦ le_of_lt (gaussianKernel_pos P S_tilde _))).trans_eq
      (marginalDensity_apply P S_tilde μ z).symm)
  have hp : 0 < marginalDensity P S_tilde μ z := marginalDensity_pos P hS hXcomp hμX z
  have hexp_lt : K * Real.exp (cU / 2 - t * μ₀ * ε / 2) < α / 2 := by
    have hmul := (div_le_iff₀ (show 0 < μ₀ * ε / 2 by positivity)).mp (le_max_right 0
      ((cU / 2 - Real.log (α / (2 * K)) + 1) / (μ₀ * ε / 2)))
    change cU / 2 - Real.log (α / (2 * K)) + 1 ≤ t * (μ₀ * ε / 2) at hmul
    have hlt := Real.exp_lt_exp.mpr (show cU / 2 -
      t * μ₀ * ε / 2 < Real.log (α / (2 * K)) by linarith)
    rw [Real.exp_log (by positivity)] at hlt
    calc K * Real.exp (cU / 2 - t * μ₀ * ε / 2) < K * (α / (2 * K)) :=
      mul_lt_mul_of_pos_left hlt hK_pos
      _ = α / 2 := by field_simp [ne_of_gt hK_pos]
  have hinv := mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hden_ge)
    (show 0 ≤ 4 * M ^ 2 * Real.exp (-t ^ 2 * μ₀ / 2) * Real.exp (t * μ₀ * (s - ε)) by positivity)
  have heq : (μ.real B * (Real.exp (-t ^ 2 * μ₀ / 2) *
        Real.exp (-cU / 2 + t * μ₀ * (s - ε / 2))))⁻¹ *
      (4 * M ^ 2 * Real.exp (-t ^ 2 * μ₀ / 2) * Real.exp (t * μ₀ * (s - ε))) =
      K * Real.exp (cU / 2 - t * μ₀ * ε / 2) := by
    rw [← show Real.exp (t * μ₀ * (s - ε)) / Real.exp (-cU / 2 + t * μ₀ * (s - ε / 2)) =
        Real.exp (cU / 2 - t * μ₀ * ε / 2) by rw [← Real.exp_sub]; congr 1; ring]
    simp only [K]; field_simp [ne_of_gt hμB_pos, ne_of_gt (Real.exp_pos (-t ^ 2 * μ₀ / 2)),
      ne_of_gt (Real.exp_pos (-cU / 2 + t * μ₀ * (s - ε / 2)))]
  have hcov_le := inner_condCovMatrix_le_weighted_sq P hS hX z w s
  have hmul_le := mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr (le_of_lt hp))
  have hsimp : (marginalDensity P S_tilde μ z)⁻¹ * ((α / 2) * marginalDensity P S_tilde μ z +
        4 * M ^ 2 * Real.exp (-t ^ 2 * μ₀ / 2) * Real.exp (t * μ₀ * (s - ε))) =
      α / 2 + (marginalDensity P S_tilde μ z)⁻¹ *
        (4 * M ^ 2 * Real.exp (-t ^ 2 * μ₀ / 2) * Real.exp (t * μ₀ * (s - ε))) := by
    field_simp [ne_of_gt hp]
  linarith [hα z (Submodule.smul_mem _ t hw_mem) w hw_mem hw_norm]

private lemma gaussian1d_density_and_condCov {v : ℝ≥0} (hv : v ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S_tilde : Matrix (Fin 1) (Fin 1) ℝ := σ ^ 2 • 1
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (gaussianReal 0 v).map (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    IsOrthonormalCols P ∧ S_tilde.PosDef ∧ IsProbabilityMeasure μ ∧ SupportedInV P μ ∧
      lambdaMin S_tilde = σ ^ 2 ∧ lambdaMax S_tilde = σ ^ 2 ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), marginalDensity P S_tilde μ z =
        Real.sqrt (σ ^ 2 / ((v : ℝ) + σ ^ 2)) * Real.exp (-(z 0) ^ 2 / (2 * ((v : ℝ) + σ ^ 2)))) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        mmseDenoiser P S_tilde μ z = ((v : ℝ) / ((v : ℝ) + σ ^ 2)) • z) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        condCovMatrix P S_tilde μ z =
          ((v : ℝ) * σ ^ 2 / ((v : ℝ) + σ ^ 2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (∀ z w : EuclideanSpace ℝ (Fin 1), ‖w‖ = 1 →
        ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin w, w⟫ =
          (v : ℝ) * σ ^ 2 / ((v : ℝ) + σ ^ 2)) := by
  intro P S_tilde μ; set e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ t • e0
  have hφ_cont : Continuous φ := continuous_id.smul continuous_const
  have hS : S_tilde.PosDef := posDef_sq_smul_one hσ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hφ_cont.measurable.aemeasurable).mpr inferInstance
  have hlmin : lambdaMin S_tilde = σ ^ 2 := lambdaMin_smul_one Nat.one_pos (σ ^ 2)
  have hlmax : lambdaMax S_tilde = σ ^ 2 := by
    rw [lambdaMax_eq_sup' hS.isHermitian Nat.one_pos, ← hlmin,
      lambdaMin_eq_inf' hS.isHermitian Nat.one_pos]; simp [Finset.univ_unique]
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hvs : 0 < (v : ℝ) + σ ^ 2 := by positivity
  set v_post : ℝ≥0 := ⟨(v : ℝ) * σ ^ 2 / ((v : ℝ) + σ ^ 2), by positivity⟩
  have hv_post_coe : (v_post : ℝ) = (v : ℝ) * σ ^ 2 / ((v : ℝ) + σ ^ 2) := rfl
  have hv_post : v_post ≠ 0 := by
    rw [ne_eq, ← NNReal.coe_eq_zero, hv_post_coe]; exact ne_of_gt (by positivity)
  have he0_0 : e0 0 = 1 := by
    change (PiLp.single (β := fun _ ↦ ℝ) 2 (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1
    rw [PiLp.single_apply]; simp
  have hprod : ∀ (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ),
      gaussianPDFReal 0 v t * gaussianKernel P S_tilde (z - φ t) =
        (Real.sqrt (σ ^ 2 / ((v : ℝ) + σ ^ 2)) * Real.exp (-(z 0) ^ 2 / (2 * ((v : ℝ) + σ ^ 2)))) *
          gaussianPDFReal (((v : ℝ) / ((v : ℝ) + σ ^ 2)) * z 0) v_post t := fun z t ↦ by
    have hkern : gaussianKernel P S_tilde (z - φ t) = Real.exp (-(z 0 - t) ^ 2 / (2 * σ ^ 2)) := by
      rw [gaussianKernel_apply, precisionOp_isotropic P hσ]
      simp only [P, Matrix.transpose_one, weightedInner_apply, map_smul,
        LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_right,
        real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply,
        φ, PiLp.smul_apply, smul_eq_mul, he0_0, mul_one, Real.norm_eq_abs, sq_abs]
      congr 1; field_simp [ne_of_gt hσ]
    rw [hkern, gaussianPDFReal_def, gaussianPDFReal_def]
    have hsqrt : Real.sqrt (2 * Real.pi * (v_post : ℝ)) =
        Real.sqrt (2 * Real.pi * (v : ℝ)) * Real.sqrt (σ ^ 2 / ((v : ℝ) + σ ^ 2)) := by
      rw [← Real.sqrt_mul (by positivity), hv_post_coe]; congr 1; ring
    have hexp : Real.exp (-(t - 0) ^ 2 / (2 * (v : ℝ))) * Real.exp (-(z 0 - t) ^ 2 / (2 * σ ^ 2)) =
        Real.exp (-(z 0) ^ 2 / (2 * ((v : ℝ) + σ ^ 2))) *
          Real.exp (-(t - (v : ℝ) / ((v : ℝ) + σ ^ 2) * z 0) ^ 2 / (2 * (v_post : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add, hv_post_coe]; congr 1
      field_simp [ne_of_gt hv_pos, ne_of_gt hσ, ne_of_gt hvs]; ring
    have hsq1 : Real.sqrt (σ ^ 2 / ((v : ℝ) + σ ^ 2)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    rw [hsqrt, mul_assoc, hexp]; field_simp [hsq1]
  have hmarg : ∀ z : EuclideanSpace ℝ (Fin 1), marginalDensity P S_tilde μ z =
      Real.sqrt (σ ^ 2 / ((v : ℝ) + σ ^ 2)) * Real.exp (-(z 0) ^ 2 / (2 * ((v : ℝ) + σ ^ 2))) :=
        fun z ↦ by
    rw [marginalDensity_apply]
    dsimp only [μ]
    rw [integral_map (f := fun x ↦ gaussianKernel P S_tilde (z - x))
        hφ_cont.measurable.aemeasurable
        ((continuous_gaussianKernel P S_tilde).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable,
      integral_gaussianReal_eq_integral_smul hv]
    simp_rw [smul_eq_mul, hprod z]; rw [integral_const_mul,
      integral_gaussianPDFReal_eq_one _ hv_post, mul_one]
  have hD0_all : ∀ z : EuclideanSpace ℝ (Fin 1),
      mmseDenoiser P S_tilde μ z 0 = ((v : ℝ) / ((v : ℝ) + σ ^ 2)) * z 0 := fun z ↦ by
    set c := Real.sqrt (σ ^ 2 / ((v : ℝ) + σ ^ 2)) * Real.exp (-(z 0) ^ 2 / (2 * ((v : ℝ) + σ ^ 2)))
    set m := ((v : ℝ) / ((v : ℝ) + σ ^ 2)) * z 0; have hc_ne : c ≠ 0 := ne_of_gt (by positivity)
    have hm_int : ∫ t, gaussianPDFReal m v_post t * t = m := by
      have h1 := (integral_gaussianReal_eq_integral_smul (μ := m) (f := id) hv_post).symm.trans
        (integral_id_gaussianReal (μ := m) (v := v_post))
      simpa [smul_eq_mul] using h1
    have hnum : ∫ x, gaussianKernel P S_tilde (z - x) • x ∂μ = (c * m) • e0 := by
      dsimp only [μ]
      rw [integral_map (f := fun x ↦ gaussianKernel P S_tilde (z - x) • x)
          hφ_cont.measurable.aemeasurable (((continuous_gaussianKernel P S_tilde).comp
            (continuous_const.sub continuous_id)).smul continuous_id).aestronglyMeasurable,
        integral_gaussianReal_eq_integral_smul hv,
        show (fun t : ℝ ↦ gaussianPDFReal 0 v t • (gaussianKernel P S_tilde (z - φ t) • φ t)) =
            fun t : ℝ ↦ (c * (gaussianPDFReal m v_post t * t)) • e0 by
          funext t; simp only [φ, smul_smul, ← mul_assoc, hprod z t, c, m],
        integral_smul_const, integral_const_mul, hm_int]
    rw [mmseDenoiser_apply, hmarg z, hnum, smul_smul]
    simp only [PiLp.smul_apply, smul_eq_mul, he0_0, mul_one]
    dsimp only [c]; field_simp [hc_ne]
  have hD : ∀ z : EuclideanSpace ℝ (Fin 1),
      mmseDenoiser P S_tilde μ z = ((v : ℝ) / ((v : ℝ) + σ ^ 2)) • z := fun z ↦ by
    ext i; fin_cases i
    simpa [PiLp.smul_apply, smul_eq_mul] using hD0_all z
  have hcovMat : ∀ z : EuclideanSpace ℝ (Fin 1), condCovMatrix P S_tilde μ z =
      ((v : ℝ) * σ ^ 2 / ((v : ℝ) + σ ^ 2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun z ↦ by
    set c := Real.sqrt (σ ^ 2 / ((v : ℝ) + σ ^ 2)) * Real.exp (-(z 0) ^ 2 / (2 * ((v : ℝ) + σ ^ 2)))
    set m := ((v : ℝ) / ((v : ℝ) + σ ^ 2)) * z 0; have hc_ne : c ≠ 0 := ne_of_gt (by positivity)
    have hD0 : mmseDenoiser P S_tilde μ z 0 = m := hD0_all z
    have hsq_int : ∫ t, gaussianPDFReal m v_post t • (t ^ 2) = (v_post : ℝ) + m ^ 2 := by
      rw [← integral_gaussianReal_eq_integral_smul hv_post]
      have hvar := variance_eq_sub (memLp_id_gaussianReal (μ := m) (v := v_post) 2)
      simp only [Pi.pow_apply, id_eq] at hvar
      rw [variance_id_gaussianReal, integral_id_gaussianReal] at hvar
      linarith
    have hint2 : ∫ x, gaussianKernel P S_tilde (z - x) * (x 0 * x 0) ∂μ =
        c * ((v_post : ℝ) + m ^ 2) := by
      dsimp only [μ]
      rw [integral_map (f := fun x ↦ gaussianKernel P S_tilde (z - x) * (x 0 * x 0))
          hφ_cont.measurable.aemeasurable
          (((continuous_gaussianKernel P S_tilde).comp
            (continuous_const.sub continuous_id)).mul ((PiLp.continuous_apply 2 _ (0 : Fin 1)).mul
            (PiLp.continuous_apply 2 _ (0 : Fin 1)))).aestronglyMeasurable,
        integral_gaussianReal_eq_integral_smul hv,
        show (fun t : ℝ ↦ gaussianPDFReal 0 v t • (gaussianKernel P S_tilde (z - φ t) *
            (φ t 0 * φ t 0))) = fun t : ℝ ↦ c * (gaussianPDFReal m v_post t • (t ^ 2)) by
          funext t; simp only [φ, PiLp.smul_apply, smul_eq_mul, he0_0, mul_one, ← mul_assoc,
            hprod z t, sq, c, m],
        integral_const_mul, hsq_int]
    have hcov00 : condCovMatrix P S_tilde μ z 0 0 = (v_post : ℝ) := by
      rw [condCovMatrix_apply, hmarg z, hD0, hint2]
      dsimp only [c]; field_simp [hc_ne]; ring
    ext i j; fin_cases i; fin_cases j
    simpa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, hv_post_coe] using hcov00
  refine ⟨by simp [isOrthonormalCols_iff, P], hS, inferInstance,
    (supportedInV_iff P μ).mpr fun z _ ↦ (mem_subspaceV_iff P z).mpr ⟨z,
      toEuclideanLin_one_apply z⟩,
    hlmin, hlmax, hmarg, hD, hcovMat, fun z w hw ↦ ?_⟩
  rw [hcovMat z, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hw, one_pow, mul_one]

/-- Non-vacuity witness for `strongMonotone_mmseDenoiser_weighted_of_condCov_ge`: for the 1D
Gaussian prior `X ~ N(0, 4)` and noise `Υ ~ N(0, 4)` (`P = 1`, `S_tilde = 2² • 1`, `α = 2`), all
hypotheses of `strongMonotone_mmseDenoiser_weighted_of_condCov_ge` (including `α ≤ λ_max(S_tilde)`)
hold simultaneously and yield a genuine non-trivial bound at distinct points `u ≠ v`. -/
theorem strongMonotone_mmseDenoiser_weighted_nonvacuous :
    ∃ (P S_tilde : Matrix (Fin 1) (Fin 1) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin 1))) (α : ℝ),
      IsOrthonormalCols P ∧ S_tilde.PosDef ∧ IsProbabilityMeasure μ ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        HasFDerivAt (mmseDenoiser P S_tilde μ)
          (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (condCovMatrix P S_tilde μ z * precisionOp P S_tilde)) z) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        HasGradientAt (fun w ↦ Real.log (marginalDensity P S_tilde μ w))
          ((precisionOp P S_tilde).toEuclideanLin (mmseDenoiser P S_tilde μ z - z)) z) ∧
      0 < α ∧
      (∀ z ∈ subspaceV P, ∀ w ∈ subspaceV P, ‖w‖ = 1 →
        α ≤ ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin w, w⟫) ∧
      α ≤ lambdaMax S_tilde ∧
      ∃ u v : EuclideanSpace ℝ (Fin 1), u ∈ subspaceV P ∧ v ∈ subspaceV P ∧ u ≠ v ∧
        0 < α * (lambdaMax S_tilde)⁻¹ * weightedNorm (precisionOp P S_tilde) (u - v) ^ 2 ∧
        α * (lambdaMax S_tilde)⁻¹ * weightedNorm (precisionOp P S_tilde) (u - v) ^ 2 ≤
          weightedInner (precisionOp P S_tilde)
            (mmseDenoiser P S_tilde μ u - mmseDenoiser P S_tilde μ v) (u - v) ∧
        0 ≤ ((lambdaMin S_tilde)⁻¹ - α * (lambdaMin S_tilde)⁻¹ * (lambdaMax S_tilde)⁻¹) *
              ‖u - v‖ ^ 2 +
            ⟪gradient (fun z ↦ Real.log (marginalDensity P S_tilde μ z)) u -
              gradient (fun z ↦ Real.log (marginalDensity P S_tilde μ z)) v, u - v⟫ := by
  obtain ⟨hP, hS, hprob, _, hlmin, hlmax, hmarg, hD, hcovMat, hcov⟩ :=
    gaussian1d_density_and_condCov (v := (4 : ℝ≥0)) (by norm_num) (σ := 2) (by norm_num)
  set P : Matrix (Fin 1) (Fin 1) ℝ := 1
  set S_tilde : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) ^ 2 • 1
  set μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (gaussianReal 0 (4 : ℝ≥0)).map (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hU_eq : precisionOp P S_tilde = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [precisionOp_isotropic P (by norm_num : (0 : ℝ) < 2)]
    simp only [P, Matrix.transpose_one, Matrix.mul_one]
    norm_num
  have hD_eq : mmseDenoiser P S_tilde μ = fun w ↦ (1 / 2 : ℝ) • w := by
    funext w
    rw [hD w]
    norm_num
  have hderiv : ∀ z : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (mmseDenoiser P S_tilde μ)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (condCovMatrix P S_tilde μ z * precisionOp P S_tilde)) z :=
    fun z ↦ by
      have hmat : condCovMatrix P S_tilde μ z * precisionOp P S_tilde =
          (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [hcovMat z, hU_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        norm_num
      have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ)
          (condCovMatrix P S_tilde μ z * precisionOp P S_tilde) =
          (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
        rw [hmat]
        ext w
        simp
      rw [hD_eq, hclm]
      exact (hasFDerivAt_id z).const_smul (1 / 2 : ℝ)
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun w ↦ Real.log (marginalDensity P S_tilde μ w))
        ((precisionOp P S_tilde).toEuclideanLin (mmseDenoiser P S_tilde μ z - z)) z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hlog_eq : (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.log (marginalDensity P S_tilde μ w)) =
        fun w ↦ Real.log (Real.sqrt ((2 : ℝ) ^ 2 / ((4 : ℝ) + (2 : ℝ) ^ 2))) +
          (-(1 / 16 : ℝ)) * ‖w‖ ^ 2 := by
      funext w
      rw [hmarg w, Real.log_mul (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
        (ne_of_gt (Real.exp_pos _)), Real.log_exp,
        show ‖w‖ ^ 2 = (w 0) ^ 2 by
          simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]]
      norm_num
      ring
    have hvec : (precisionOp P S_tilde).toEuclideanLin (mmseDenoiser P S_tilde μ z - z) =
        (-(1 / 8 : ℝ)) • z := by
      rw [hU_eq, hD_eq, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply]
      module
    have hinner :
        innerSL ℝ ((precisionOp P S_tilde).toEuclideanLin (mmseDenoiser P S_tilde μ z - z)) =
        (-(1 / 16 : ℝ)) • ((2 : ℝ) • innerSL ℝ z) := by
      rw [hvec]
      ext w
      simp
      ring
    rw [hlog_eq, hinner]
    exact ((hasFDerivAt_norm_sq_euclid z).const_mul (-(1 / 16 : ℝ))).const_add _
  have hα_pos : (0 : ℝ) < 2 := by norm_num
  have hα : ∀ z ∈ subspaceV P, ∀ w ∈ subspaceV P, ‖w‖ = 1 →
      (2 : ℝ) ≤ ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin w, w⟫ :=
    fun z _ w _ hw ↦ by rw [hcov z w hw]; norm_num
  have hα_le : (2 : ℝ) ≤ lambdaMax S_tilde := by rw [hlmax]; norm_num
  set u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set v : EuclideanSpace ℝ (Fin 1) := 0
  have hu : u ∈ subspaceV P := (mem_subspaceV_iff P u).mpr ⟨u, toEuclideanLin_one_apply u⟩
  have hv : v ∈ subspaceV P := (subspaceV P).zero_mem
  have huv : u ≠ v := by
    intro h
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    simp [u, v] at h0
  obtain ⟨hstrong, hhypo⟩ :=
    strongMonotone_mmseDenoiser_weighted_of_condCov_ge hP hS Nat.one_pos
      hderiv hgrad hα_pos hα hu hv
  have hpos_lb :
      0 < 2 * (lambdaMax S_tilde)⁻¹ * weightedNorm (precisionOp P S_tilde) (u - v) ^ 2 := by
    rw [sq_weightedNorm (precisionOp_posSemidef P hS) (u - v), weightedInner_apply, hU_eq,
      map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hlmax]
    have hnu : ‖u - v‖ = 1 := by simp [u, v]
    rw [hnu]
    norm_num
  exact ⟨P, S_tilde, μ, 2, hP, hS, hprob, hderiv, hgrad, hα_pos, hα, hα_le, u, v, hu, hv, huv,
    hpos_lb, hstrong, hhypo hα_le⟩

/-- Disproof of the Euclidean weak-convexity and strong-convexity claims of Remark 4.9
(`rem:stron_monotonicity`) on 1D Gaussian priors (dropping compactness so the uniform lower bound
on `Σ_{X|z}` holds):
1. For `X ~ N(0, 4)`, `Υ ~ N(0, 4)` (`α = 2`, `λ_min(S_tilde)⁻¹ - α λ_max(S_tilde)⁻¹ = -1/4`),
   `log p_μ(z) + (-1/8) ‖z‖²` is not convex on `V`.
2. For `X ~ N(0, 1)`, `Υ ~ N(0, 1/4)` (`α = 1/5 < 1 =
  κ(S_tilde)`), `log p_μ` is not convex on `V`. -/
theorem counterexample_rem_strong_monotonicity_gaussian_1d :
    (∃ (P S_tilde : Matrix (Fin 1) (Fin 1) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin 1))) (α : ℝ),
      IsOrthonormalCols P ∧ S_tilde.PosDef ∧ IsProbabilityMeasure μ ∧ SupportedInV P μ ∧ 0 < α ∧
      (∀ z ∈ subspaceV P, ∀ w ∈ subspaceV P, ‖w‖ = 1 →
        α ≤ ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin w, w⟫) ∧
      (lambdaMin S_tilde)⁻¹ - α * (lambdaMax S_tilde)⁻¹ = -(1 / 4 : ℝ) ∧
      ¬ ConvexOn ℝ (subspaceV P : Set (EuclideanSpace ℝ (Fin 1)))
          (fun z ↦ Real.log (marginalDensity P S_tilde μ z) +
            (((lambdaMin S_tilde)⁻¹ - α * (lambdaMax S_tilde)⁻¹) / 2) * ‖z‖ ^ 2)) ∧
    (∃ (P S_tilde : Matrix (Fin 1) (Fin 1) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin 1))) (α : ℝ),
      IsOrthonormalCols P ∧ S_tilde.PosDef ∧ IsProbabilityMeasure μ ∧ SupportedInV P μ ∧ 0 < α ∧
      (∀ z ∈ subspaceV P, ∀ w ∈ subspaceV P, ‖w‖ = 1 →
        α ≤ ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin w, w⟫) ∧
      α < lambdaMax S_tilde / lambdaMin S_tilde ∧
      ¬ ConvexOn ℝ (subspaceV P : Set (EuclideanSpace ℝ (Fin 1)))
          (fun z ↦ Real.log (marginalDensity P S_tilde μ z))) := by
  have hnot_conv : ∀ {c₀ c₁ : ℝ}, 0 < c₁ → ∀ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      (∀ z, f z = c₀ - c₁ * (z 0) ^ 2) →
      ¬ ConvexOn ℝ (subspaceV (1 : Matrix (Fin 1) (Fin 1) ℝ) : Set (EuclideanSpace ℝ (Fin 1))) f :=
    fun {c₀ c₁} hc₁ f hf hconv ↦ by
      set u := EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)
      set v := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
      have hu_mem : u ∈ (subspaceV (1 : Matrix (Fin 1) (Fin 1) ℝ) :
          Set (EuclideanSpace ℝ (Fin 1))) :=
        (mem_subspaceV_iff 1 u).mpr ⟨u, toEuclideanLin_one_apply u⟩
      have hv_mem : v ∈ (subspaceV (1 : Matrix (Fin 1) (Fin 1) ℝ) :
          Set (EuclideanSpace ℝ (Fin 1))) :=
        (mem_subspaceV_iff 1 v).mpr ⟨v, toEuclideanLin_one_apply v⟩
      have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = 0 := by ext i; fin_cases i; simp [u, v]
      have hineq := hconv.2 hu_mem hv_mem
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [hmid, hf 0, hf u, hf v] at hineq
      simp only [PiLp.zero_apply, u, v, PiLp.single_apply, ↓reduceIte, smul_eq_mul] at hineq
      linarith
  constructor
  · obtain ⟨hP, hS, hprob, hV, hlmin, hlmax, hmarg, _, _, hcov⟩ :=
      gaussian1d_density_and_condCov (v := (4 : ℝ≥0)) (by norm_num) (σ := 2) (by norm_num)
    refine ⟨1, (2 : ℝ) ^ 2 • 1, _, 2, hP, hS, hprob, hV, by norm_num,
      fun z _ w _ hw ↦ by rw [hcov z w hw]; norm_num, by rw [hlmin, hlmax]; norm_num,
      hnot_conv (c₀ := Real.log (Real.sqrt ((2 : ℝ) ^ 2 / ((4 : ℝ) + (2 : ℝ) ^ 2))))
        (c₁ := 3 / 16) (by norm_num) _ fun z ↦ ?_⟩
    rw [hmarg z, hlmin, hlmax, Real.log_mul (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
      (ne_of_gt (Real.exp_pos _)), Real.log_exp,
      show ‖z‖ ^ 2 =
        (z 0) ^ 2 by simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]]
    norm_num; ring
  · obtain ⟨hP, hS, hprob, hV, hlmin, hlmax, hmarg, _, _, hcov⟩ :=
      gaussian1d_density_and_condCov (v := (1 : ℝ≥0)) (by norm_num) (σ := 1 / 2) (by norm_num)
    refine ⟨1, (1 / 2 : ℝ) ^ 2 • 1, _, 1 / 5, hP, hS, hprob, hV, by norm_num,
      fun z _ w _ hw ↦ by rw [hcov z w hw]; norm_num, by rw [hlmin, hlmax]; norm_num,
      hnot_conv (c₀ := Real.log (Real.sqrt ((1 / 2 : ℝ) ^ 2 / ((1 : ℝ) + (1 / 2 : ℝ) ^ 2))))
        (c₁ := 2 / 5) (by norm_num) _ fun z ↦ ?_⟩
    rw [hmarg z, Real.log_mul (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
      (ne_of_gt (Real.exp_pos _)), Real.log_exp]; norm_num; ring

end Remark4_9

end

end Papers.arxiv_2607_29525

end
