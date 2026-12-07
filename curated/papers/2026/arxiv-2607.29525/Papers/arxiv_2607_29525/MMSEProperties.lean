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

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2607_29525.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Regularity, Jacobian, Monotonicity, and Cocoercivity of the MMSE Denoiser

This module formalizes Section 4.1 and Section 4.3 of Wolf, Fadili, Guo, and He
(arXiv:2607.29525):

1. **Proposition 4.1 (`prop:jacDmu`) and Tweedie's formula (`eq:pretre`, `eq:tre`)**:
   - `hasFDerivAt_marginalDensity`: Fréchet derivative of `p_μ`.
   - `hasGradientAt_log_marginalDensity`: score identity `∇ log p_μ(z) = U (D_μ(z) - z)`.
   - `tweedie_formula`: `D_μ(z) = z + (P S_tilde Pᵀ) ∇ log p_μ(z)` for `z ∈ V`.
   - `hasFDerivAt_mmseDenoiser`: Jacobian identity `J_{D_μ}(z) = Σ_{X|z} U`.
   - `jacobian_mmseDenoiser_diagonalizable_nonneg`: `Σ_{X|z} U` is diagonalizable over `ℝ` with
     nonnegative eigenvalues.
   - `opNorm_fderiv_mmseDenoiser_le` and `iSup_opNorm_fderiv_mmseDenoiser_le`:
     uniform operator norm bound `M² / λ_min(S_tilde)`.
2. **Lemma 4.3 (`lem:Dmulip`)**:
   - `norm_mmseDenoiser_sub_le`, `lipschitzWith_mmseDenoiser`, `lipschitzOnWith_mmseDenoiser`.
3. **Proposition 4.8 (`prop:Dmumonotone`)**:
   - `monotone_mmseDenoiser_weighted`: `U`-monotonicity of `D_μ`.
   - `lipschitz_mmseDenoiser_weighted`: `M² / λ_min(S_tilde)`-Lipschitz continuity in `‖·‖_U`.
   - `weaklyConvex_log_marginalDensity`: `λ_min(S_tilde)⁻¹`-weak convexity of `log p_μ` on `V`.
4. **Proposition 4.10 (`prop:cocoercive`)**:
   - `isCocoercive_mmseDenoiser_reduced_isotropic`, `cocoercive_mmseDenoiser_isotropic`,
     `cocoercive_mmseDenoiser_isotropic_explicit`: `L⁻¹`-cocoercivity of `D_μ` on `V` when
     `S_tilde = σ² I_r`.

Remark 4.9 (`rem:stron_monotonicity`) is formalized in
`Papers/arxiv_2607_29525/MMSEStrongMonotonicity.lean`.
-/

public section

namespace Papers.arxiv_2607_29525

open MeasureTheory ProbabilityTheory Matrix PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace NNReal MatrixOrder

noncomputable section

/-! ### Private Matrix and Calculus Helpers -/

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

private lemma pos_dim_of_isOrthonormalCols {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    (hP : IsOrthonormalCols P) (hr : 0 < r) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  have hPeq : Pᵀ * P = 1 := (isOrthonormalCols_iff P).mp hP
  have h00 := congr_fun (congr_fun hPeq ⟨0, hr⟩) ⟨0, hr⟩
  simp [Matrix.mul_apply] at h00

private lemma inner_toEuclideanLin_symm {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.IsHermitian) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪U.toEuclideanLin x, y⟫ = ⟪x, U.toEuclideanLin y⟫ := by
  have hadj : U.toEuclideanLin.adjoint = U.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hU.eq]
  rw [← LinearMap.adjoint_inner_right, hadj]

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

private lemma hasFDerivAt_gaussianKernel_sub {n r : ℕ} (P : Matrix (Fin n) (Fin r) ℝ)
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    (x z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w ↦ gaussianKernel P S_tilde (w - x))
      (gaussianKernel P S_tilde (z - x) •
        innerSL ℝ ((precisionOp P S_tilde).toEuclideanLin (x - z))) z := by
  set U := precisionOp P S_tilde
  have hU_herm : U.IsHermitian := (precisionOp_posSemidef P hS).isHermitian
  have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w - x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
    (hasFDerivAt_id z).sub_const x
  have hUlin : HasFDerivAt (fun w ↦ U.toEuclideanLin (w - x))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) U) z := by
    have h1 : HasFDerivAt (fun w ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) U (w - x))
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) U).comp (ContinuousLinearMap.id ℝ _)) z :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) U).hasFDerivAt.comp z hsub
    simpa [Matrix.toEuclideanCLM_apply] using h1
  have hquad : HasFDerivAt (fun w ↦ weightedInner U (w - x) (w - x))
      ((2 : ℝ) • innerSL ℝ (U.toEuclideanLin (z - x))) z := by
    have h1 := hsub.inner ℝ hUlin
    have hfun : (fun w ↦ weightedInner U (w - x) (w - x)) =
        fun w ↦ ⟪w - x, U.toEuclideanLin (w - x)⟫ := by
      funext w; exact weightedInner_apply U (w - x) (w - x)
    rw [hfun]
    have hderiv : (2 : ℝ) • innerSL ℝ (U.toEuclideanLin (z - x)) =
        (fderivInnerCLM ℝ (z - x, U.toEuclideanLin (z - x))).comp
          ((ContinuousLinearMap.id ℝ _).prod (Matrix.toEuclideanCLM (𝕜 := ℝ) U)) := by
      ext h
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, Matrix.toEuclideanCLM_apply,
        smul_eq_mul]
      rw [← inner_toEuclideanLin_symm hU_herm (z - x) h,
        real_inner_comm h (U.toEuclideanLin (z - x))]
      ring
    rwa [hderiv]
  have hexp_arg : HasFDerivAt (fun w ↦ -(weightedInner U (w - x) (w - x)) / 2)
      (innerSL ℝ (U.toEuclideanLin (x - z))) z := by
    have h1 := hquad.const_mul (-(1 / 2 : ℝ))
    have hfun : (fun w ↦ -(weightedInner U (w - x) (w - x)) / 2) =
        fun w ↦ -(1 / 2 : ℝ) * weightedInner U (w - x) (w - x) := by
      funext w; ring
    rw [hfun]
    have hderiv : innerSL ℝ (U.toEuclideanLin (x - z)) =
        (-(1 / 2 : ℝ)) • ((2 : ℝ) • innerSL ℝ (U.toEuclideanLin (z - x))) := by
      ext h
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [show x - z = -(z - x) by abel, map_neg, inner_neg_left]
      ring
    rwa [hderiv]
  have hgf : (fun w ↦ gaussianKernel P S_tilde (w - x)) =
      fun w ↦ Real.exp (-(weightedInner U (w - x) (w - x)) / 2) := by
    funext w; exact gaussianKernel_apply P S_tilde (w - x)
  rw [hgf, gaussianKernel_apply P S_tilde (z - x)]
  exact hexp_arg.exp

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

private lemma proj_mul_condCovMatrix {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ)
    (z : EuclideanSpace ℝ (Fin n)) :
    (P * Pᵀ) * condCovMatrix P S_tilde μ z = condCovMatrix P S_tilde μ z := by
  set S_cov := condCovMatrix P S_tilde μ z
  have hrange : ∀ s : EuclideanSpace ℝ (Fin n),
      (P * Pᵀ).toEuclideanLin (S_cov.toEuclideanLin s) = S_cov.toEuclideanLin s := by
    intro s
    have horth : ∀ w : EuclideanSpace ℝ (Fin n),
        ⟪w, (P * Pᵀ).toEuclideanLin (S_cov.toEuclideanLin s) - S_cov.toEuclideanLin s⟫ = 0 := by
      intro w
      set v := (P * Pᵀ).toEuclideanLin w - w
      have hproj_herm : (P * Pᵀ).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.transpose_transpose]
      have hv_orth : ∀ y ∈ subspaceV P, ⟪v, y⟫ = 0 := by
        intro y hy
        rw [mem_subspaceV_iff, mem_range_toEuclideanLin_iff_proj hP] at hy
        calc ⟪v, y⟫ = ⟪(P * Pᵀ).toEuclideanLin w, y⟫ - ⟪w, y⟫ := inner_sub_left _ _ _
          _ = ⟪w, (P * Pᵀ).toEuclideanLin y⟫ - ⟪w, y⟫ := by
            rw [inner_toEuclideanLin_symm hproj_herm]
          _ = 0 := by rw [hy, sub_self]
      have hstep : ⟪w, (P * Pᵀ).toEuclideanLin (S_cov.toEuclideanLin s) -
          S_cov.toEuclideanLin s⟫ = ⟪v, S_cov.toEuclideanLin s⟫ := by
        rw [inner_sub_right, ← inner_toEuclideanLin_symm hproj_herm, inner_sub_left]
      rw [hstep]
      have hquad : ⟪v, S_cov.toEuclideanLin s⟫ =
          ∑ i : Fin n, ∑ j : Fin n, v i * s j * S_cov i j := by
        have hcoord : ∀ i : Fin n, (S_cov.toEuclideanLin s) i = ∑ j : Fin n, S_cov i j * s j :=
          fun i ↦ by rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
        rw [PiLp.inner_apply]
        simp_rw [RCLike.inner_apply, conj_trivial, hcoord, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hquad]
      simp_rw [show S_cov = condCovMatrix P S_tilde μ z from rfl, condCovMatrix_apply,
        mul_sub, Finset.sum_sub_distrib]
      have hterm2 : ∑ i : Fin n, ∑ j : Fin n,
          v i * s j * (mmseDenoiser P S_tilde μ z i * mmseDenoiser P S_tilde μ z j) =
          ⟪v, mmseDenoiser P S_tilde μ z⟫ * ⟪mmseDenoiser P S_tilde μ z, s⟫ := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
        simp_rw [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hterm2_zero : ⟪v, mmseDenoiser P S_tilde μ z⟫ * ⟪mmseDenoiser P S_tilde μ z, s⟫ = 0 := by
        rw [hv_orth _ (mmseDenoiser_mem_subspaceV P hS hX hV z), zero_mul]
      rw [hterm2, hterm2_zero, sub_zero]
      have hpull : ∀ i j : Fin n, v i * s j * ((marginalDensity P S_tilde μ z)⁻¹ *
          ∫ x, gaussianKernel P S_tilde (z - x) * (x i * x j) ∂μ) =
          (marginalDensity P S_tilde μ z)⁻¹ *
            ∫ x, v i * s j * (gaussianKernel P S_tilde (z - x) * (x i * x j)) ∂μ := by
        intro i j; rw [integral_const_mul]; ring
      simp_rw [hpull, ← Finset.mul_sum]
      have hint_ij : ∀ i j : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          v i * s j * (gaussianKernel P S_tilde (z - x) * (x i * x j))) μ :=
        fun i j ↦ (integrable_gaussianKernel_mul_coord_sub P hS hX z i j).const_mul _
      have hinner : ∀ i : Fin n,
          ∑ j : Fin n, ∫ x, v i * s j * (gaussianKernel P S_tilde (z - x) * (x i * x j)) ∂μ =
          ∫ x, ∑ j : Fin n, v i * s j * (gaussianKernel P S_tilde (z - x) * (x i * x j)) ∂μ :=
        fun i ↦ (integral_finset_sum_fin Finset.univ _ fun j _ ↦ hint_ij i j).2
      have houter := (integral_finset_sum_fin Finset.univ
        (fun i x ↦ ∑ j : Fin n, v i * s j * (gaussianKernel P S_tilde (z - x) * (x i * x j)))
        fun i _ ↦ (integral_finset_sum_fin Finset.univ _ fun j _ ↦ hint_ij i j).1).2
      simp_rw [hinner]
      rw [houter]
      have hzero_ae : ∀ᵐ x ∂μ,
          (∑ i : Fin n, ∑ j : Fin n,
            v i * s j * (gaussianKernel P S_tilde (z - x) * (x i * x j))) = 0 := by
        have hae_supp : ∀ᵐ x ∂μ, x ∈ μ.support := ae_iff.mpr Measure.measure_compl_support
        refine hae_supp.mono fun x hx ↦ ?_
        have hxV : x ∈ subspaceV P :=
          ((supportedInV_iff P μ).mp hV) (subset_convexHull ℝ μ.support hx)
        have hsum_eq : (∑ i : Fin n, ∑ j : Fin n,
            v i * s j * (gaussianKernel P S_tilde (z - x) * (x i * x j))) =
            gaussianKernel P S_tilde (z - x) * (⟪v, x⟫ * ⟪x, s⟫) := by
          rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul, Finset.mul_sum]
          simp_rw [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum_eq, hv_orth x hxV, zero_mul, mul_zero]
      rw [integral_congr_ae hzero_ae, integral_zero, mul_zero]
    have hself := horth ((P * Pᵀ).toEuclideanLin (S_cov.toEuclideanLin s) - S_cov.toEuclideanLin s)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself
    exact hself
  apply Matrix.toEuclideanLin.injective
  ext s i
  rw [toEuclideanLin_mul_apply, hrange s]

end Helpers

/-! ### 1. Proposition 4.1 (`prop:jacDmu`) and Tweedie's Formula (`eq:pretre`, `eq:tre`) -/

section Proposition4_1

/-- Fréchet derivative of the marginal density `p_μ(z) = ∫ φ(z - x) dμ(x)`. -/
theorem hasFDerivAt_marginalDensity {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (marginalDensity P S_tilde μ)
      (innerSL ℝ (marginalDensity P S_tilde μ z •
        (precisionOp P S_tilde).toEuclideanLin (mmseDenoiser P S_tilde μ z - z))) z := by
  obtain ⟨_, _, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  set U := precisionOp P S_tilde
  let UCLM := Matrix.toEuclideanCLM (𝕜 := ℝ) U
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun w x ↦ gaussianKernel P S_tilde (w - x)
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun w x ↦ gaussianKernel P S_tilde (w - x) • innerSL ℝ (U.toEuclideanLin (x - w))
  have haeX : ∀ᵐ x ∂μ, x ∈ X := ae_iff.mpr (by simpa [Set.compl_def] using hμX)
  have hF_meas : ∀ᶠ w in nhds z, AEStronglyMeasurable (F w) μ :=
    Filter.Eventually.of_forall fun w ↦
      ((continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id))
        |>.aestronglyMeasurable
  have hF_int : Integrable (F z) μ := integrable_gaussianKernel_sub P hS z
  have hF'_cont : ∀ w, Continuous (F' w) := fun w ↦ by
    have h1 : Continuous fun x ↦ gaussianKernel P S_tilde (w - x) :=
      (continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)
    have h2 : Continuous fun x ↦ U.toEuclideanLin (x - w) :=
      (LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const)
    exact h1.smul ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp h2)
  have hbound : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball z 1,
      ‖F' w x‖ ≤ ‖UCLM‖ * (M + ‖z‖ + 1) := by
    refine haeX.mono fun x hx w hw ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hxw : ‖x - w‖ ≤ M + ‖z‖ + 1 := by
      have h1 : ‖w‖ ≤ ‖z‖ + 1 := by linarith [norm_sub_norm_le w z]
      calc ‖x - w‖ ≤ ‖x‖ + ‖w‖ := norm_sub_le x w
        _ ≤ M + (‖z‖ + 1) := add_le_add (hXbound x hx) h1
        _ = M + ‖z‖ + 1 := by ring
    change ‖gaussianKernel P S_tilde (w - x) • innerSL ℝ (U.toEuclideanLin (x - w))‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt (gaussianKernel_pos P S_tilde _)),
      innerSL_apply_norm]
    calc gaussianKernel P S_tilde (w - x) * ‖U.toEuclideanLin (x - w)‖
        ≤ 1 * (‖UCLM‖ * ‖x - w‖) := by
          refine mul_le_mul (gaussianKernel_le_one P hS _) ?_ (norm_nonneg _) zero_le_one
          rw [← Matrix.toEuclideanCLM_apply]
          exact UCLM.le_opNorm (x - w)
      _ = ‖UCLM‖ * ‖x - w‖ := one_mul _
      _ ≤ ‖UCLM‖ * (M + ‖z‖ + 1) := mul_le_mul_of_nonneg_left hxw (norm_nonneg _)
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds z one_pos) hF_meas hF_int (hF'_cont z).aestronglyMeasurable
    hbound (integrable_const _)
    (Filter.Eventually.of_forall fun x w _ ↦ hasFDerivAt_gaussianKernel_sub P hS x w)
  have hF'_int : Integrable (F' z) μ :=
    Integrable.mono' (integrable_const (‖UCLM‖ * (M + ‖z‖ + 1)))
      (hF'_cont z).aestronglyMeasurable
      (hbound.mono fun x hx ↦ hx z (Metric.mem_ball_self one_pos))
  have hfun : (fun w ↦ ∫ x, F w x ∂μ) = marginalDensity P S_tilde μ := by
    funext w; exact (marginalDensity_apply P S_tilde μ w).symm
  rw [hfun] at hdiff
  have hderiv : innerSL ℝ (marginalDensity P S_tilde μ z •
      (precisionOp P S_tilde).toEuclideanLin (mmseDenoiser P S_tilde μ z - z)) =
      ∫ x, F' z x ∂μ := by
    ext h
    rw [ContinuousLinearMap.integral_apply hF'_int]
    simp only [F', FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hint_x : Integrable (fun x ↦ gaussianKernel P S_tilde (z - x) • x) μ :=
      integrable_gaussianKernel_smul_id P hS hX z
    have hint_z : Integrable (fun x ↦ gaussianKernel P S_tilde (z - x) • z) μ :=
      (integrable_gaussianKernel_sub P hS z).smul_const z
    have hterm : ∀ x, gaussianKernel P S_tilde (z - x) * ⟪U.toEuclideanLin (x - z), h⟫ =
        ⟪U.toEuclideanLin h, gaussianKernel P S_tilde (z - x) • x -
          gaussianKernel P S_tilde (z - x) • z⟫ := by
      intro x
      rw [inner_toEuclideanLin_symm (precisionOp_posSemidef P hS).isHermitian,
        real_inner_comm _ (x - z), ← smul_sub, inner_smul_right, real_inner_comm]
    simp_rw [hterm]
    have hint_sub : Integrable (fun x ↦ gaussianKernel P S_tilde (z - x) • x -
        gaussianKernel P S_tilde (z - x) • z) μ := hint_x.sub hint_z
    rw [integral_inner hint_sub, integral_sub hint_x hint_z,
      integral_gaussianKernel_smul_id_eq P hS hX z, integral_smul_const, ← marginalDensity_apply,
      ← smul_sub, inner_smul_right, real_inner_comm,
      inner_toEuclideanLin_symm (precisionOp_posSemidef P hS).isHermitian,
      inner_smul_right]
  rwa [hderiv]

/-- Score identity (`eq:pretre`): `∇ log p_μ(z) = U (D_μ(z) - z)`. -/
theorem hasGradientAt_log_marginalDensity {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun w ↦ Real.log (marginalDensity P S_tilde μ w))
      ((precisionOp P S_tilde).toEuclideanLin (mmseDenoiser P S_tilde μ z - z)) z := by
  obtain ⟨hXcomp, _, _, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  have hp : marginalDensity P S_tilde μ z ≠ 0 :=
    ne_of_gt (marginalDensity_pos P hS hXcomp hμX z)
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hlog := (hasFDerivAt_marginalDensity (P := P) hS hX z).log hp
  convert hlog using 1
  ext h
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]
  field_simp [hp]

/-- Tweedie's formula (`eq:tre`) on `V = range(P)`:
`D_μ(z) = z + (P S_tilde Pᵀ) ∇ log p_μ(z)`. -/
theorem tweedie_formula {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ subspaceV P) :
    mmseDenoiser P S_tilde μ z =
      z + (P * S_tilde * Pᵀ).toEuclideanLin
        (gradient (fun w ↦ Real.log (marginalDensity P S_tilde μ w)) z) := by
  have hgrad : gradient (fun w ↦ Real.log (marginalDensity P S_tilde μ w)) z =
      (precisionOp P S_tilde).toEuclideanLin (mmseDenoiser P S_tilde μ z - z) :=
    (hasGradientAt_log_marginalDensity (P := P) hS hX z).gradient
  rw [hgrad, ← toEuclideanLin_mul_apply]
  have hdet : IsUnit S_tilde.det := isUnit_iff_ne_zero.mpr (ne_of_gt hS.det_pos)
  have hPeq : Pᵀ * P = 1 := (isOrthonormalCols_iff P).mp hP
  have hprod : (P * S_tilde * Pᵀ) * precisionOp P S_tilde = P * Pᵀ := by
    rw [precisionOp_def]
    calc (P * S_tilde * Pᵀ) * (P * S_tilde⁻¹ * Pᵀ)
        = P * (S_tilde * ((Pᵀ * P) * S_tilde⁻¹)) * Pᵀ := by simp [Matrix.mul_assoc]
      _ = P * (S_tilde * S_tilde⁻¹) * Pᵀ := by rw [hPeq, Matrix.one_mul]
      _ = P * Pᵀ := by rw [Matrix.mul_nonsing_inv S_tilde hdet, Matrix.mul_one]
  rw [hprod]
  have hdiffV : mmseDenoiser P S_tilde μ z - z ∈ subspaceV P :=
    Submodule.sub_mem _ (mmseDenoiser_mem_subspaceV P hS hX hV z) hz
  rw [mem_subspaceV_iff, mem_range_toEuclideanLin_iff_proj hP] at hdiffV
  rw [hdiffV, add_sub_cancel]

/-- Proposition 4.1 (`prop:jacDmu`, part 1 / `eq:Jacobian_MMSE`):
the Fréchet derivative of `D_μ` at `z` is `Matrix.toEuclideanCLM (Σ_{X|z} * U)`. -/
theorem hasFDerivAt_mmseDenoiser {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (mmseDenoiser P S_tilde μ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (condCovMatrix P S_tilde μ z * precisionOp P S_tilde)) z := by
  obtain ⟨hXcomp, hMpos, hXbound, hμX⟩ := (supportsInCompact_iff X M μ).mp hX
  set U := precisionOp P S_tilde
  let UCLM := Matrix.toEuclideanCLM (𝕜 := ℝ) U
  have hU_herm : U.IsHermitian := (precisionOp_posSemidef P hS).isHermitian
  have hp : marginalDensity P S_tilde μ z ≠ 0 :=
    ne_of_gt (marginalDensity_pos P hS hXcomp hμX z)
  have haeX : ∀ᵐ x ∂μ, x ∈ X := ae_iff.mpr (by simpa [Set.compl_def] using hμX)
  let N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ ∫ x, gaussianKernel P S_tilde (w - x) • x ∂μ
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w x ↦ gaussianKernel P S_tilde (w - x) • x
  let G' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun w x ↦ (gaussianKernel P S_tilde (w - x) • innerSL ℝ (U.toEuclideanLin (x - w))).smulRight x
  have hG_meas : ∀ᶠ w in nhds z, AEStronglyMeasurable (G w) μ :=
    Filter.Eventually.of_forall fun w ↦
      (((continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)).smul
        continuous_id).aestronglyMeasurable
  have hG_int : Integrable (G z) μ := integrable_gaussianKernel_smul_id P hS hX z
  have hG'_cont : ∀ w, Continuous (G' w) := fun w ↦ by
    have h1 : Continuous fun x ↦
        gaussianKernel P S_tilde (w - x) • innerSL ℝ (U.toEuclideanLin (x - w)) := by
      have hk : Continuous fun x ↦ gaussianKernel P S_tilde (w - x) :=
        (continuous_gaussianKernel P S_tilde).comp (continuous_const.sub continuous_id)
      have hu : Continuous fun x ↦ U.toEuclideanLin (x - w) :=
        (LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const)
      exact hk.smul ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).continuous.comp hu)
    exact ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) |>.continuous₂.comp₂ h1 continuous_id
  have hG'_bound : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball z 1,
      ‖G' w x‖ ≤ ‖UCLM‖ * (M + ‖z‖ + 1) * M := by
    refine haeX.mono fun x hx w hw ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hxw : ‖x - w‖ ≤ M + ‖z‖ + 1 := by
      have h1 : ‖w‖ ≤ ‖z‖ + 1 := by linarith [norm_sub_norm_le w z]
      calc ‖x - w‖ ≤ ‖x‖ + ‖w‖ := norm_sub_le x w
        _ ≤ M + (‖z‖ + 1) := add_le_add (hXbound x hx) h1
        _ = M + ‖z‖ + 1 := by ring
    change ‖(gaussianKernel P S_tilde (w - x) •
        innerSL ℝ (U.toEuclideanLin (x - w))).smulRight x‖ ≤ _
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul,
      Real.norm_of_nonneg (le_of_lt (gaussianKernel_pos P S_tilde _)), innerSL_apply_norm]
    have h1 : gaussianKernel P S_tilde (w - x) * ‖U.toEuclideanLin (x - w)‖ ≤
        ‖UCLM‖ * (M + ‖z‖ + 1) := by
      calc gaussianKernel P S_tilde (w - x) * ‖U.toEuclideanLin (x - w)‖
          ≤ 1 * (‖UCLM‖ * ‖x - w‖) := by
            refine mul_le_mul (gaussianKernel_le_one P hS _) ?_ (norm_nonneg _) zero_le_one
            rw [← Matrix.toEuclideanCLM_apply]
            exact UCLM.le_opNorm (x - w)
        _ = ‖UCLM‖ * ‖x - w‖ := one_mul _
        _ ≤ ‖UCLM‖ * (M + ‖z‖ + 1) := mul_le_mul_of_nonneg_left hxw (norm_nonneg _)
    exact mul_le_mul h1 (hXbound x hx) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (by linarith [hMpos, norm_nonneg z]))
  have hN_deriv : HasFDerivAt N (∫ x, G' z x ∂μ) z :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds z one_pos) hG_meas hG_int (hG'_cont z).aestronglyMeasurable
      hG'_bound (integrable_const _)
      (Filter.Eventually.of_forall fun x w _ ↦
        (hasFDerivAt_gaussianKernel_sub P hS x w).smul_const x)
  have hG'_int : Integrable (G' z) μ :=
    Integrable.mono' (integrable_const (‖UCLM‖ * (M + ‖z‖ + 1) * M))
      (hG'_cont z).aestronglyMeasurable
      (hG'_bound.mono fun x hx ↦ hx z (Metric.mem_ball_self one_pos))
  have hinv_deriv := (hasDerivAt_inv hp).comp_hasFDerivAt z
    (hasFDerivAt_marginalDensity (P := P) hS hX z)
  have hprod := hinv_deriv.smul hN_deriv
  have hD_eq : ((fun y : ℝ ↦ y⁻¹) ∘ marginalDensity P S_tilde μ) • N =
      mmseDenoiser P S_tilde μ := by
    funext w; exact (mmseDenoiser_apply P S_tilde μ w).symm
  rw [hD_eq] at hprod
  have hderiv_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) (condCovMatrix P S_tilde μ z * U) =
      ((fun y : ℝ ↦ y⁻¹) ∘ marginalDensity P S_tilde μ) z • ∫ x, G' z x ∂μ +
        ((-(marginalDensity P S_tilde μ z ^ 2)⁻¹) •
          innerSL ℝ (marginalDensity P S_tilde μ z •
            U.toEuclideanLin (mmseDenoiser P S_tilde μ z - z))).smulRight (N z) := by
    ext h i
    simp only [Function.comp_apply, Matrix.toEuclideanCLM_apply, add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [ContinuousLinearMap.integral_apply hG'_int]
    have hN_val : N z = marginalDensity P S_tilde μ z • mmseDenoiser P S_tilde μ z :=
      integral_gaussianKernel_smul_id_eq P hS hX z
    rw [hN_val]
    have hG'h_int : Integrable (fun x ↦ G' z x h) μ :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) h).integrable_comp hG'_int
    have heval_i : (∫ x, G' z x h ∂μ) i = ∫ x, (G' z x h) i ∂μ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hG'h_int).symm
    rw [heval_i]
    have hG'_coord : ∀ x, (G' z x h) i =
        (∑ j : Fin n, (U.toEuclideanLin h) j * (gaussianKernel P S_tilde (z - x) * (x i * x j))) -
          ⟪z, U.toEuclideanLin h⟫ * (gaussianKernel P S_tilde (z - x) * x i) := by
      intro x
      simp only [G', ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
        Pi.smul_apply, innerSL_apply_apply, PiLp.smul_apply, smul_eq_mul]
      rw [inner_toEuclideanLin_symm hU_herm, inner_sub_left, mul_sub, sub_mul, PiLp.inner_apply,
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]
        ring
      · ring
    simp_rw [hG'_coord]
    have hint_j : ∀ j : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (U.toEuclideanLin h) j * (gaussianKernel P S_tilde (z - x) * (x i * x j))) μ :=
      fun j ↦ (integrable_gaussianKernel_mul_coord_sub P hS hX z i j).const_mul _
    have hsum_pair := integral_finset_sum_fin Finset.univ _ fun j _ ↦ hint_j j
    have hint_xi : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ⟪z, U.toEuclideanLin h⟫ * (gaussianKernel P S_tilde (z - x) * x i)) μ := by
      have hxi : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          gaussianKernel P S_tilde (z - x) * x i) μ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hG_int
      exact hxi.const_mul _
    rw [integral_sub hsum_pair.1 hint_xi, ← hsum_pair.2, integral_const_mul]
    have hxi_val : ∫ x, gaussianKernel P S_tilde (z - x) * x i ∂μ =
        marginalDensity P S_tilde μ z * mmseDenoiser P S_tilde μ z i := by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hG_int
      change ∫ x, (EuclideanSpace.proj (𝕜 := ℝ) i) (G z x) ∂μ = _
      rw [h1]
      change (N z) i = _
      rw [hN_val, PiLp.smul_apply, smul_eq_mul]
    rw [hxi_val]
    simp_rw [integral_const_mul]
    rw [toEuclideanLin_mul_apply, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
    simp_rw [condCovMatrix_apply, sub_mul, Finset.sum_sub_distrib]
    have hinner_D : ∑ j : Fin n, mmseDenoiser P S_tilde μ z i * mmseDenoiser P S_tilde μ z j *
        (U.toEuclideanLin h) j =
        ⟪mmseDenoiser P S_tilde μ z, U.toEuclideanLin h⟫ * mmseDenoiser P S_tilde μ z i := by
      rw [PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [hinner_D]
    have hterm_inner : ⟪marginalDensity P S_tilde μ z •
        U.toEuclideanLin (mmseDenoiser P S_tilde μ z - z), h⟫ =
        marginalDensity P S_tilde μ z *
          (⟪mmseDenoiser P S_tilde μ z, U.toEuclideanLin h⟫ - ⟪z, U.toEuclideanLin h⟫) := by
      rw [inner_smul_left, RCLike.conj_to_real, inner_toEuclideanLin_symm hU_herm, inner_sub_left]
    rw [hterm_inner, PiLp.smul_apply, smul_eq_mul]
    have hsum_mul : (marginalDensity P S_tilde μ z)⁻¹ *
        ∑ j : Fin n, (U.toEuclideanLin h) j *
          ∫ x, gaussianKernel P S_tilde (z - x) * (x i * x j) ∂μ =
        ∑ j : Fin n, (marginalDensity P S_tilde μ z)⁻¹ *
          (∫ x, gaussianKernel P S_tilde (z - x) * (x i * x j) ∂μ) * (U.toEuclideanLin h) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [mul_sub, hsum_mul]
    field_simp [hp]
    ring
  rwa [hderiv_eq]

/-- Proposition 4.1 (`prop:jacDmu`, part 2):
the Jacobian `Σ_{X|z} U` is diagonalizable over `ℝ` with nonnegative real eigenvalues. -/
theorem jacobian_mmseDenoiser_diagonalizable_nonneg {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      IsUnit Q.det ∧ (∀ i, 0 ≤ d i) ∧
        condCovMatrix P S_tilde μ z * precisionOp P S_tilde = Q * Matrix.diagonal d * Q⁻¹ := by
  set S_cov := condCovMatrix P S_tilde μ z
  set U := precisionOp P S_tilde
  have hPeq : Pᵀ * P = 1 := (isOrthonormalCols_iff P).mp hP
  have hS_cov_psd : S_cov.PosSemidef := condCovMatrix_posSemidef P hS hX z
  have hprojS : (P * Pᵀ) * S_cov = S_cov := proj_mul_condCovMatrix hP hS hX hV z
  set C : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt S_tilde⁻¹
  have hC_psd : C.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S_tilde⁻¹)
  have hC_symm : Cᵀ = C := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC_psd.isHermitian.eq
  have hC_sq : C * C = S_tilde⁻¹ := CFC.sqrt_mul_sqrt_self S_tilde⁻¹ hS.inv.posSemidef.nonneg
  have hC_det : IsUnit C.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    have hdet : (C * C).det = 0 := by rw [Matrix.det_mul, h0, zero_mul]
    rw [hC_sq] at hdet
    exact ne_of_gt hS.inv.det_pos hdet
  have hCinv_mul : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC_det
  have hC_mul_inv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC_det
  set Mr : Matrix (Fin r) (Fin r) ℝ := (P * C)ᵀ * S_cov * (P * C)
  have hMr_psd : Mr.PosSemidef := by
    simpa [Mr, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hS_cov_psd.conjTranspose_mul_mul_same (P * C)
  set er := hMr_psd.isHermitian.eigenvectorBasis
  set lam := hMr_psd.isHermitian.eigenvalues
  have hP_inj : Function.Injective P.toEuclideanLin := fun u v huv ↦ by
    have := congrArg Pᵀ.toEuclideanLin huv
    rwa [toEuclideanLin_transpose_mul_self hP, toEuclideanLin_transpose_mul_self hP] at this
  have hCinv_det : C⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hC_det.ne_zero
  let eCinv : EuclideanSpace ℝ (Fin r) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    (Matrix.toEuclideanCLE C⁻¹ hCinv_det).toLinearEquiv
  let eV : EuclideanSpace ℝ (Fin r) ≃ₗ[ℝ] subspaceV P :=
    (LinearEquiv.ofInjective P.toEuclideanLin hP_inj).trans
      (LinearEquiv.ofEq _ _ (subspaceV_def P).symm)
  let bV : Module.Basis (Fin r) ℝ (subspaceV P) := (er.toBasis.map eCinv).map eV
  let bOrth : Module.Basis (Fin (Module.finrank ℝ (subspaceV P)ᗮ)) ℝ (subspaceV P)ᗮ :=
    Module.finBasis ℝ (subspaceV P)ᗮ
  have hcompl : IsCompl (subspaceV P) (subspaceV P)ᗮ := Submodule.isCompl_orthogonal (subspaceV P)
  let eSplit : (subspaceV P × (subspaceV P)ᗮ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.prodEquivOfIsCompl (subspaceV P) (subspaceV P)ᗮ hcompl
  let bSum : Module.Basis (Fin r ⊕ Fin (Module.finrank ℝ (subspaceV P)ᗮ)) ℝ
      (EuclideanSpace ℝ (Fin n)) := (bV.prod bOrth).map eSplit
  have hcard : Fintype.card (Fin n) =
      Fintype.card (Fin r ⊕ Fin (Module.finrank ℝ (subspaceV P)ᗮ)) := by
    have hfrV : Module.finrank ℝ (subspaceV P) = r := by
      rw [← eV.finrank_eq, finrank_euclideanSpace_fin]
    have hsum := Submodule.finrank_add_finrank_orthogonal (subspaceV P)
    rw [finrank_euclideanSpace_fin, hfrV] at hsum
    simp [hsum]
  let eIdx : Fin n ≃ Fin r ⊕ Fin (Module.finrank ℝ (subspaceV P)ᗮ) :=
    Fintype.equivOfCardEq hcard
  let b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := bSum.reindex eIdx.symm
  let d : Fin n → ℝ := Sum.elim lam (fun _ ↦ 0) ∘ eIdx
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ by
    dsimp only [d, Function.comp_apply]
    cases eIdx i with
    | inl j => exact hMr_psd.eigenvalues_nonneg j
    | inr k => exact le_refl 0
  have heig : ∀ i, (S_cov * U).toEuclideanLin (b i) = d i • b i := fun i ↦ by
    dsimp only [b, d, Function.comp_apply]
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    cases hidx : eIdx i with
    | inl j =>
      have hbi : bSum (Sum.inl j) = (P * C⁻¹).toEuclideanLin (er j) := by
        simp [bSum, bV, eSplit, eV, eCinv, Matrix.toEuclideanCLE_apply]
      rw [hbi, Sum.elim_inl]
      have hmat : (S_cov * U) * (P * C⁻¹) = (P * C⁻¹) * Mr := by
        calc (S_cov * U) * (P * C⁻¹)
            = ((P * Pᵀ) * S_cov) * (P * (C * C) * Pᵀ) * (P * C⁻¹) := by
              rw [show U = precisionOp P S_tilde from rfl, precisionOp_def, hC_sq]
              nth_rw 1 [← hprojS]
          _ = P * ((C⁻¹ * C) * (Pᵀ * S_cov * P * C)) * ((C * (Pᵀ * P)) * C⁻¹) := by
              rw [hCinv_mul, Matrix.one_mul]; simp [Matrix.mul_assoc]
          _ = (P * C⁻¹) * (C * Pᵀ * S_cov * P * C) * (C * C⁻¹) := by
              rw [hPeq, Matrix.mul_one]; simp [Matrix.mul_assoc]
          _ = (P * C⁻¹) * Mr := by
              rw [hC_mul_inv, Matrix.mul_one]
              simp [Mr, Matrix.transpose_mul, hC_symm, Matrix.mul_assoc]
      rw [← toEuclideanLin_mul_apply, hmat, toEuclideanLin_mul_apply,
        hMr_psd.isHermitian.toEuclideanLin_eigenvectorBasis j, map_smul]
      rfl
    | inr k =>
      have hbi : bSum (Sum.inr k) = (bOrth k : EuclideanSpace ℝ (Fin n)) := by
        simp [bSum, eSplit]
      rw [hbi, Sum.elim_inr, zero_smul]
      have hPt_zero : Pᵀ.toEuclideanLin (bOrth k : EuclideanSpace ℝ (Fin n)) = 0 := by
        have horth : (bOrth k : EuclideanSpace ℝ (Fin n)) ∈ (subspaceV P)ᗮ := (bOrth k).2
        have hself : ⟪Pᵀ.toEuclideanLin (bOrth k : EuclideanSpace ℝ (Fin n)),
            Pᵀ.toEuclideanLin (bOrth k : EuclideanSpace ℝ (Fin n))⟫ = 0 := by
          rw [← adjoint_toEuclideanLin, LinearMap.adjoint_inner_right]
          exact Submodule.inner_right_of_mem_orthogonal (toEuclideanLin_mem_subspaceV P _) horth
        rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
      rw [toEuclideanLin_mul_apply, show U = precisionOp P S_tilde from rfl, precisionOp_def,
        toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hPt_zero, map_zero, map_zero, map_zero]
  let stdB := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let Q : Matrix (Fin n) (Fin n) ℝ := stdB.toMatrix b
  have hQ_det : IsUnit Q.det := by
    have hmul : Q * b.toMatrix stdB = 1 := stdB.toMatrix_mul_toMatrix_flip b
    have hdet_mul : Q.det * (b.toMatrix stdB).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet_mul)
  have hQ_apply : ∀ i, Q.toEuclideanLin (stdB i) = b i := fun i ↦ by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, stdB.repr_self]
    have hmv : ∀ j : Fin n, (Q *ᵥ ⇑(Finsupp.single i (1 : ℝ))) j = stdB.repr (b i) j := fun j ↦ by
      simp [Q, Matrix.mulVec, dotProduct, Finsupp.single_apply, Module.Basis.toMatrix_apply]
    simp_rw [hmv]
    exact stdB.sum_repr (b i)
  have hcomm : (S_cov * U) * Q = Q * Matrix.diagonal d := by
    apply Matrix.toEuclideanLin.injective
    apply stdB.ext
    intro i
    rw [toEuclideanLin_mul_apply (S_cov * U) Q, toEuclideanLin_mul_apply Q (Matrix.diagonal d),
      hQ_apply i, heig i]
    have hdiag : (Matrix.diagonal d).toEuclideanLin (stdB i) = d i • stdB i := by
      ext j
      rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
      simp [stdB, Matrix.diagonal_apply, EuclideanSpace.basisFun_apply, PiLp.smul_apply]
      split_ifs with hji
      · subst hji; rfl
      · rfl
    rw [hdiag, map_smul, hQ_apply i]
  refine ⟨Q, d, hQ_det, hd_nonneg, ?_⟩
  calc S_cov * U = ((S_cov * U) * Q) * Q⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hQ_det, Matrix.mul_one]
    _ = Q * Matrix.diagonal d * Q⁻¹ := by rw [hcomm]

/-- Proposition 4.1 (`prop:jacDmu`, part 3):
uniform operator norm bound `‖J_{D_μ}(z)‖ ≤ M² / λ_min(S_tilde)`. -/
theorem opNorm_fderiv_mmseDenoiser_le {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    (hr : 0 < r) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (z : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (condCovMatrix P S_tilde μ z * precisionOp P S_tilde)‖ ≤
      M ^ 2 / lambdaMin S_tilde := by
  have hn : 0 < n := pos_dim_of_isOrthonormalCols hP hr
  have hlam_pos : 0 < lambdaMin S_tilde := lambdaMin_pos hS hr
  have hS_cov_psd : (condCovMatrix P S_tilde μ z).PosSemidef := condCovMatrix_posSemidef P hS hX z
  have hS_cov_lmax : lambdaMax (condCovMatrix P S_tilde μ z) ≤ M ^ 2 := by
    rw [lambdaMax_def]
    refine csSup_le ⟨_, EuclideanSpace.single ⟨0, hn⟩ 1, by simp, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    calc ⟪(condCovMatrix P S_tilde μ z).toEuclideanLin u, u⟫
        ≤ M ^ 2 * ‖u‖ ^ 2 := inner_condCovMatrix_le_sq P hS hX z u
      _ = M ^ 2 := by rw [hu, one_pow, mul_one]
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (sq_nonneg M) (le_of_lt hlam_pos))
    fun v ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_mul_apply]
  have hU_norm : ‖(precisionOp P S_tilde).toEuclideanLin v‖ ≤ (lambdaMin S_tilde)⁻¹ * ‖v‖ := by
    rw [precisionOp_def, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      norm_toEuclideanLin_of_isOrthonormalCols hP]
    calc ‖S_tilde⁻¹.toEuclideanLin (Pᵀ.toEuclideanLin v)‖
        ≤ lambdaMax S_tilde⁻¹ * ‖Pᵀ.toEuclideanLin v‖ :=
          norm_toEuclideanLin_le_lambdaMax_mul_norm hS.inv.posSemidef hr _
      _ = (lambdaMin S_tilde)⁻¹ * ‖Pᵀ.toEuclideanLin v‖ := by rw [lambdaMax_inv hS hr]
      _ ≤ (lambdaMin S_tilde)⁻¹ * ‖v‖ :=
          mul_le_mul_of_nonneg_left (norm_transpose_toEuclideanLin_le hP v)
            (inv_nonneg.mpr (le_of_lt hlam_pos))
  calc ‖(condCovMatrix P S_tilde μ z).toEuclideanLin ((precisionOp P S_tilde).toEuclideanLin v)‖
      ≤ lambdaMax (condCovMatrix P S_tilde μ z) * ‖(precisionOp P S_tilde).toEuclideanLin v‖ :=
        norm_toEuclideanLin_le_lambdaMax_mul_norm hS_cov_psd hn _
    _ ≤ M ^ 2 * ((lambdaMin S_tilde)⁻¹ * ‖v‖) :=
        mul_le_mul hS_cov_lmax hU_norm (norm_nonneg _) (sq_nonneg M)
    _ = M ^ 2 / lambdaMin S_tilde * ‖v‖ := by rw [div_eq_mul_inv, mul_assoc]

/-- Supremum operator norm bound over `z` (`prop:jacDmu`). -/
theorem iSup_opNorm_fderiv_mmseDenoiser_le {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    (hr : 0 < r) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) :
    ⨆ z : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (mmseDenoiser P S_tilde μ) z‖ ≤
      M ^ 2 / lambdaMin S_tilde := by
  refine ciSup_le fun z ↦ ?_
  rw [(hasFDerivAt_mmseDenoiser (P := P) hS hX z).fderiv]
  exact opNorm_fderiv_mmseDenoiser_le hP hS hr hX z

end Proposition4_1

/-! ### 2. Lemma 4.3 (`lem:Dmulip`): Global Lipschitz Continuity of the MMSE Denoiser -/

section Lemma4_3

/-- Lemma 4.3 (`lem:Dmulip`): pointwise Lipschitz bound for `D_μ`. -/
theorem norm_mmseDenoiser_sub_le {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    (hr : 0 < r) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (u v : EuclideanSpace ℝ (Fin n)) :
    ‖mmseDenoiser P S_tilde μ u - mmseDenoiser P S_tilde μ v‖ ≤
      (M ^ 2 / lambdaMin S_tilde) * ‖u - v‖ := by
  refine Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hasFDerivAt_mmseDenoiser (P := P) hS hX z).differentiableAt)
    (fun z _ ↦ ?_) convex_univ (Set.mem_univ v) (Set.mem_univ u)
  rw [(hasFDerivAt_mmseDenoiser (P := P) hS hX z).fderiv]
  exact opNorm_fderiv_mmseDenoiser_le hP hS hr hX z

/-- Lemma 4.3 (`lem:Dmulip`): `LipschitzWith` formulation on `ℝ^n`. -/
theorem lipschitzWith_mmseDenoiser {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    (hr : 0 < r) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) :
    LipschitzWith (M ^ 2 / lambdaMin S_tilde).toNNReal (mmseDenoiser P S_tilde μ) := by
  have hnn : 0 ≤ M ^ 2 / lambdaMin S_tilde :=
    div_nonneg (sq_nonneg M) (le_of_lt (lambdaMin_pos hS hr))
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hnn]
  exact norm_mmseDenoiser_sub_le hP hS hr hX u v

/-- Lemma 4.3 (`lem:Dmulip`): `LipschitzOnWith` formulation on `V = subspaceV P`. -/
theorem lipschitzOnWith_mmseDenoiser {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    (hr : 0 < r) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) :
    LipschitzOnWith (M ^ 2 / lambdaMin S_tilde).toNNReal (mmseDenoiser P S_tilde μ)
      (subspaceV P : Set (EuclideanSpace ℝ (Fin n))) :=
  (lipschitzWith_mmseDenoiser hP hS hr hX).lipschitzOnWith

end Lemma4_3

/-! ### 3. Proposition 4.8 (`prop:Dmumonotone`): Monotonicity, `U`-Lipschitzness, Weak Convexity -/

section Proposition4_8

/-- Proposition 4.8 (`prop:Dmumonotone`, part 1): `D_μ` is monotone in `⟪·, ·⟫_U`. -/
theorem monotone_mmseDenoiser_weighted {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hS : S_tilde.PosDef)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedInner (precisionOp P S_tilde)
      (mmseDenoiser P S_tilde μ u - mmseDenoiser P S_tilde μ v) (u - v) := by
  set U := precisionOp P S_tilde
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ v + t • (u - v)
  let φ : ℝ → ℝ := fun t ↦ weightedInner U (mmseDenoiser P S_tilde μ (γ t)) (u - v)
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      (⟪(condCovMatrix P S_tilde μ (γ t)).toEuclideanLin (U.toEuclideanLin (u - v)),
        U.toEuclideanLin (u - v)⟫) t := fun t ↦ by
    have hγ : HasDerivAt γ (u - v) t := by
      have h1 := ((hasDerivAt_id' t).smul_const (u - v)).const_add v
      simpa only [one_smul] using h1
    have hD : HasDerivAt (fun s ↦ mmseDenoiser P S_tilde μ (γ s))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (condCovMatrix P S_tilde μ (γ t) * U) (u - v)) t :=
      (hasFDerivAt_mmseDenoiser (P := P) hS hX (γ t)).comp_hasDerivAt t hγ
    have hφ : HasDerivAt (fun s ↦ ⟪U.toEuclideanLin (u - v), mmseDenoiser P S_tilde μ (γ s)⟫)
        ⟪U.toEuclideanLin (u - v),
          Matrix.toEuclideanCLM (𝕜 := ℝ) (condCovMatrix P S_tilde μ (γ t) * U) (u - v)⟫ t :=
      (innerSL ℝ (U.toEuclideanLin (u - v))).hasFDerivAt.comp_hasDerivAt t hD
    have hφ_eq : φ = fun s ↦ ⟪U.toEuclideanLin (u - v), mmseDenoiser P S_tilde μ (γ s)⟫ := by
      funext s; change weightedInner U (mmseDenoiser P S_tilde μ (γ s)) (u - v) = _
      rw [weightedInner_apply, real_inner_comm]
    rw [hφ_eq]
    have hd_eq : ⟪(condCovMatrix P S_tilde μ (γ t)).toEuclideanLin (U.toEuclideanLin (u - v)),
        U.toEuclideanLin (u - v)⟫ =
        ⟪U.toEuclideanLin (u - v),
          Matrix.toEuclideanCLM (𝕜 := ℝ) (condCovMatrix P S_tilde μ (γ t) * U) (u - v)⟫ := by
      rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_mul_apply, real_inner_comm]
    rwa [hd_eq]
  have hmono : Monotone φ := monotone_of_deriv_nonneg
    (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ by
      rw [(hderiv t).deriv]
      have hpos := (Matrix.isPositive_toEuclideanLin_iff
        (A := condCovMatrix P S_tilde μ (γ t))).mpr (condCovMatrix_posSemidef P hS hX (γ t))
      exact hpos.re_inner_nonneg_left _)
  have h01 : φ 0 ≤ φ 1 := hmono zero_le_one
  have hγ0 : γ 0 = v := by simp [γ]
  have hγ1 : γ 1 = u := by simp [γ]
  have hdiff : φ 1 - φ 0 =
      weightedInner U (mmseDenoiser P S_tilde μ u - mmseDenoiser P S_tilde μ v) (u - v) := by
    simp only [φ, hγ0, hγ1, weightedInner_apply, inner_sub_left]
  linarith

/-- Proposition 4.8 (`prop:Dmumonotone`, part 2):
`D_μ` is `(M² / λ_min(S_tilde))`-Lipschitz in the weighted seminorm `‖·‖_U`. -/
theorem lipschitz_mmseDenoiser_weighted {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    (hr : 0 < r) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) (u v : EuclideanSpace ℝ (Fin n)) :
    weightedNorm (precisionOp P S_tilde)
        (mmseDenoiser P S_tilde μ u - mmseDenoiser P S_tilde μ v) ≤
      (M ^ 2 / lambdaMin S_tilde) * weightedNorm (precisionOp P S_tilde) (u - v) := by
  set U := precisionOp P S_tilde
  set C : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt S_tilde⁻¹
  have hC_symm : Cᵀ = C := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S_tilde⁻¹)).isHermitian.eq
  have hC_sq : C * C = S_tilde⁻¹ := CFC.sqrt_mul_sqrt_self S_tilde⁻¹ hS.inv.posSemidef.nonneg
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    LinearMap.toContinuousLinearMap (C * Pᵀ).toEuclideanLin
  have hT_norm : ∀ x, ‖T x‖ = weightedNorm U x := fun x ↦ by
    rw [weightedNorm_apply]
    have hsq : ‖T x‖ ^ 2 = weightedInner U x x := by
      rw [← real_inner_self_eq_norm_sq, weightedInner_precisionOp_eq]
      change ⟪(C * Pᵀ).toEuclideanLin x, (C * Pᵀ).toEuclideanLin x⟫ = _
      rw [toEuclideanLin_mul_apply, ← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin,
        hC_symm, ← toEuclideanLin_mul_apply, hC_sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ v + t • (u - v)
  let g : ℝ → EuclideanSpace ℝ (Fin r) := fun t ↦ T (mmseDenoiser P S_tilde μ (γ t))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      (((P * C)ᵀ * condCovMatrix P S_tilde μ (γ t) * (P * C)).toEuclideanLin (T (u - v))) t := by
    intro t
    have hγ : HasDerivAt γ (u - v) t := by
      have h1 := ((hasDerivAt_id' t).smul_const (u - v)).const_add v
      simpa only [one_smul] using h1
    have hD : HasDerivAt (fun s ↦ mmseDenoiser P S_tilde μ (γ s))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (condCovMatrix P S_tilde μ (γ t) * U) (u - v)) t :=
      (hasFDerivAt_mmseDenoiser (P := P) hS hX (γ t)).comp_hasDerivAt t hγ
    have hg : HasDerivAt g
        (T (Matrix.toEuclideanCLM (𝕜 := ℝ) (condCovMatrix P S_tilde μ (γ t) * U) (u - v))) t :=
      T.hasFDerivAt.comp_hasDerivAt t hD
    have hderiv_eq :
        ((P * C)ᵀ * condCovMatrix P S_tilde μ (γ t) * (P * C)).toEuclideanLin (T (u - v)) =
          T (Matrix.toEuclideanCLM (𝕜 := ℝ) (condCovMatrix P S_tilde μ (γ t) * U) (u - v)) := by
      change ((P * C)ᵀ * condCovMatrix P S_tilde μ (γ t) * (P * C)).toEuclideanLin
          ((C * Pᵀ).toEuclideanLin (u - v)) =
        (C * Pᵀ).toEuclideanLin
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (condCovMatrix P S_tilde μ (γ t) * U) (u - v))
      rw [Matrix.toEuclideanCLM_apply, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
      congr 1
      simp [U, precisionOp_def, ← hC_sq, Matrix.transpose_mul, hC_symm, Matrix.mul_assoc]
    rwa [hderiv_eq]
  have hbound : ∀ t : ℝ, ‖deriv g t‖ ≤ (M ^ 2 / lambdaMin S_tilde) * ‖T (u - v)‖ := fun t ↦ by
    rw [(hg_deriv t).deriv]
    set Mt : Matrix (Fin r) (Fin r) ℝ := (P * C)ᵀ * condCovMatrix P S_tilde μ (γ t) * (P * C)
    have hMt_psd : Mt.PosSemidef := by
      simpa [Mt, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        (condCovMatrix_posSemidef P hS hX (γ t)).conjTranspose_mul_mul_same (P * C)
    have hMt_lmax : lambdaMax Mt ≤ M ^ 2 / lambdaMin S_tilde := by
      rw [lambdaMax_def]
      refine csSup_le ⟨_, EuclideanSpace.single ⟨0, hr⟩ 1, by simp, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      have hquad : ⟪Mt.toEuclideanLin w, w⟫ =
          ⟪(condCovMatrix P S_tilde μ (γ t)).toEuclideanLin ((P * C).toEuclideanLin w),
            (P * C).toEuclideanLin w⟫ := by
        rw [show Mt = (P * C)ᵀ * (condCovMatrix P S_tilde μ (γ t) * (P * C)) by
            simp [Mt, Matrix.mul_assoc],
          toEuclideanLin_mul_apply, ← adjoint_toEuclideanLin, LinearMap.adjoint_inner_left,
          toEuclideanLin_mul_apply]
      have hCw_sq : ‖(P * C).toEuclideanLin w‖ ^ 2 ≤ (lambdaMin S_tilde)⁻¹ := by
        rw [toEuclideanLin_mul_apply, norm_toEuclideanLin_of_isOrthonormalCols hP,
          ← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin,
          hC_symm, ← toEuclideanLin_mul_apply, hC_sq, real_inner_comm]
        calc ⟪S_tilde⁻¹.toEuclideanLin w, w⟫
            ≤ lambdaMax S_tilde⁻¹ * ‖w‖ ^ 2 :=
              inner_le_lambdaMax_mul_norm_sq hS.inv.posSemidef hr w
          _ = (lambdaMin S_tilde)⁻¹ := by rw [lambdaMax_inv hS hr, hw, one_pow, mul_one]
      calc ⟪Mt.toEuclideanLin w, w⟫
          ≤ M ^ 2 * ‖(P * C).toEuclideanLin w‖ ^ 2 := by
            rw [hquad]; exact inner_condCovMatrix_le_sq P hS hX (γ t) _
        _ ≤ M ^ 2 * (lambdaMin S_tilde)⁻¹ := mul_le_mul_of_nonneg_left hCw_sq (sq_nonneg M)
        _ = M ^ 2 / lambdaMin S_tilde := by rw [div_eq_mul_inv]
    calc ‖Mt.toEuclideanLin (T (u - v))‖
        ≤ lambdaMax Mt * ‖T (u - v)‖ := norm_toEuclideanLin_le_lambdaMax_mul_norm hMt_psd hr _
      _ ≤ (M ^ 2 / lambdaMin S_tilde) * ‖T (u - v)‖ :=
          mul_le_mul_of_nonneg_right hMt_lmax (norm_nonneg _)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hg_deriv t).differentiableAt) (fun t _ ↦ hbound t)
    (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = T (mmseDenoiser P S_tilde μ u) := by simp [g, γ]
  have hg0 : g 0 = T (mmseDenoiser P S_tilde μ v) := by simp [g, γ]
  rw [hg1, hg0, ← map_sub, hT_norm, hT_norm] at hmvt
  simpa using hmvt

/-- Proposition 4.8 (`prop:Dmumonotone`, part 3):
`log p_μ` is `(λ_min(S_tilde))⁻¹`-weakly convex on `V = subspaceV P`. -/
theorem weaklyConvex_log_marginalDensity {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {S_tilde : Matrix (Fin r) (Fin r) ℝ} (hP : IsOrthonormalCols P) (hS : S_tilde.PosDef)
    (hr : 0 < r) {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hX : SupportsInCompact X M μ) :
    ConvexOn ℝ (subspaceV P : Set (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ Real.log (marginalDensity P S_tilde μ z) +
        (2 * lambdaMin S_tilde)⁻¹ * ‖z‖ ^ 2) := by
  set U := precisionOp P S_tilde
  have hU_herm : U.IsHermitian := (precisionOp_posSemidef P hS).isHermitian
  have hlam_pos : 0 < lambdaMin S_tilde := lambdaMin_pos hS hr
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ U.toEuclideanLin (mmseDenoiser P S_tilde μ z - z) + (lambdaMin S_tilde)⁻¹ • z
  have hg : ∀ z ∈ (subspaceV P : Set (EuclideanSpace ℝ (Fin n))),
      HasGradientAt (fun w ↦ Real.log (marginalDensity P S_tilde μ w) +
        (2 * lambdaMin S_tilde)⁻¹ * ‖w‖ ^ 2) (g z) z := fun z _ ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have h1 := hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_log_marginalDensity (P := P) hS hX z)
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦
        (2 * lambdaMin S_tilde)⁻¹ * ‖w‖ ^ 2) (innerSL ℝ ((lambdaMin S_tilde)⁻¹ • z)) z := by
      have hmul := (hasFDerivAt_norm_sq_euclid z).const_mul (2 * lambdaMin S_tilde)⁻¹
      have hderiv : innerSL ℝ ((lambdaMin S_tilde)⁻¹ • z) =
          (2 * lambdaMin S_tilde)⁻¹ • ((2 : ℝ) • innerSL ℝ z) := by
        ext h
        simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
          inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
        field_simp [ne_of_gt hlam_pos]
      rwa [hderiv]
    have hsum := h1.add h2
    have hderiv_sum : innerSL ℝ (g z) =
        innerSL ℝ (U.toEuclideanLin (mmseDenoiser P S_tilde μ z - z)) +
          innerSL ℝ ((lambdaMin S_tilde)⁻¹ • z) := by
      ext h
      simp only [g, add_apply, innerSL_apply_apply, inner_add_left]
    rwa [hderiv_sum]
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt (subspaceV P).convex hg]
  intro v hv u hu
  have huv : u - v ∈ subspaceV P := Submodule.sub_mem _ hu hv
  have hmono := monotone_mmseDenoiser_weighted (P := P) hS hX u v
  rw [weightedInner_apply] at hmono
  have hquad := (precisionOp_quadratic_bounds hP hS hr huv).2
  have hexpand : ⟪g u - g v, u - v⟫ =
      ⟪mmseDenoiser P S_tilde μ u - mmseDenoiser P S_tilde μ v, U.toEuclideanLin (u - v)⟫ +
        ((lambdaMin S_tilde)⁻¹ * ‖u - v‖ ^ 2 - ⟪U.toEuclideanLin (u - v), u - v⟫) := by
    have hguv : g u - g v =
        U.toEuclideanLin (mmseDenoiser P S_tilde μ u - mmseDenoiser P S_tilde μ v) -
          U.toEuclideanLin (u - v) + (lambdaMin S_tilde)⁻¹ • (u - v) := by
      simp only [g, map_sub, smul_sub]
      abel
    rw [hguv, inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, inner_toEuclideanLin_symm hU_herm]
    ring
  rw [hexpand]
  linarith

end Proposition4_8

/-! ### 4. Proposition 4.10 (`prop:cocoercive`): Cocoercivity under Isotropic Noise -/

section Proposition4_10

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

/-- Proposition 4.10 (`prop:cocoercive`, reduced `ℝ^r` `IsCocoercive` formulation):
when `S_tilde = σ² I_r`, the reduced denoiser `w ↦ Pᵀ D_μ(P w)` is `L⁻¹`-cocoercive for any
Lipschitz constant `L > 0` of `D_μ` on `V`. -/
theorem isCocoercive_mmseDenoiser_reduced_isotropic {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {σ L : ℝ} (hP : IsOrthonormalCols P) (hσ : 0 < σ) (hL : 0 < L)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ)
    (hLip : ∀ u ∈ subspaceV P, ∀ v ∈ subspaceV P,
      ‖mmseDenoiser P (σ ^ 2 • 1) μ u - mmseDenoiser P (σ ^ 2 • 1) μ v‖ ≤ L * ‖u - v‖) :
    IsCocoercive (1 / L)
      (fun w : EuclideanSpace ℝ (Fin r) ↦
        Pᵀ.toEuclideanLin (mmseDenoiser P (σ ^ 2 • 1) μ (P.toEuclideanLin w))) := by
  set S_tilde : Matrix (Fin r) (Fin r) ℝ := σ ^ 2 • 1
  have hS : S_tilde.PosDef := posDef_sq_smul_one hσ
  have hU : precisionOp P S_tilde = (σ ^ 2)⁻¹ • (P * Pᵀ) := precisionOp_isotropic P hσ
  let h : EuclideanSpace ℝ (Fin r) → ℝ :=
    fun w ↦ (1 / 2) * ‖w‖ ^ 2 + σ ^ 2 * Real.log (marginalDensity P S_tilde μ (P.toEuclideanLin w))
  let G : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) :=
    fun w ↦ Pᵀ.toEuclideanLin (mmseDenoiser P S_tilde μ (P.toEuclideanLin w))
  let P_clm : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap P.toEuclideanLin
  have hgrad : ∀ w : EuclideanSpace ℝ (Fin r), HasGradientAt h (G w) w := fun w ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin r) ↦ (1 / 2) * ‖x‖ ^ 2)
        (innerSL ℝ w) w := by
      have hmul := (hasFDerivAt_norm_sq_euclid w).const_mul (1 / 2 : ℝ)
      have hd : innerSL ℝ w = (1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ w) := by
        ext v
        simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
        ring
      rwa [hd]
    have hlog := hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_log_marginalDensity (P := P) hS hX (P.toEuclideanLin w))
    have h2 : HasFDerivAt
        (fun x ↦ σ ^ 2 * Real.log (marginalDensity P S_tilde μ (P.toEuclideanLin x)))
        (innerSL ℝ (G w - w)) w := by
      have hcomp := (hlog.comp w P_clm.hasFDerivAt).const_mul (σ ^ 2)
      have hd : innerSL ℝ (G w - w) =
          σ ^ 2 • ((innerSL ℝ ((precisionOp P S_tilde).toEuclideanLin
            (mmseDenoiser P S_tilde μ (P.toEuclideanLin w) - P.toEuclideanLin w))).comp P_clm) := by
        ext v
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, smul_eq_mul]
        change ⟪G w - w, v⟫ = σ ^ 2 * ⟪(precisionOp P S_tilde).toEuclideanLin
          (mmseDenoiser P S_tilde μ (P.toEuclideanLin w) - P.toEuclideanLin w),
          P.toEuclideanLin v⟫
        rw [hU, map_smul, LinearMap.smul_apply, real_inner_smul_left, ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos hσ)), one_mul, toEuclideanLin_mul_apply,
          inner_toEuclideanLin_of_isOrthonormalCols hP, map_sub,
          toEuclideanLin_transpose_mul_self hP]
      rw [hd]
      exact hcomp
    have hsum := h1.add h2
    have hderiv_sum : innerSL ℝ (G w) = innerSL ℝ w + innerSL ℝ (G w - w) := by
      ext v
      simp only [add_apply, innerSL_apply_apply]
      rw [inner_sub_left]
      ring
    rwa [hderiv_sum]
  have hconv : ConvexOn ℝ Set.univ h := by
    rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ (fun w _ ↦ hgrad w)]
    intro w₂ _ w₁ _
    have hmono := monotone_mmseDenoiser_weighted (P := P) hS hX
      (P.toEuclideanLin w₁) (P.toEuclideanLin w₂)
    rw [weightedInner_apply, hU, map_smul, LinearMap.smul_apply, inner_smul_right,
      ← map_sub, toEuclideanLin_mul_apply, toEuclideanLin_transpose_mul_self hP] at hmono
    have hinner_eq : ⟪G w₁ - G w₂, w₁ - w₂⟫ =
        ⟪mmseDenoiser P S_tilde μ (P.toEuclideanLin w₁) -
          mmseDenoiser P S_tilde μ (P.toEuclideanLin w₂), P.toEuclideanLin (w₁ - w₂)⟫ := by
      simp only [G, ← map_sub]
      rw [← adjoint_toEuclideanLin, LinearMap.adjoint_inner_left]
    rw [hinner_eq]
    have hσ2 : (0 : ℝ) < (σ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hσ)
    nlinarith
  have hG_lip : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin r), ‖G w₁ - G w₂‖ ≤ L * ‖w₁ - w₂‖ := by
    intro w₁ w₂
    have hD1 : mmseDenoiser P S_tilde μ (P.toEuclideanLin w₁) ∈ subspaceV P :=
      mmseDenoiser_mem_subspaceV P hS hX hV _
    have hD2 : mmseDenoiser P S_tilde μ (P.toEuclideanLin w₂) ∈ subspaceV P :=
      mmseDenoiser_mem_subspaceV P hS hX hV _
    have hDsub : mmseDenoiser P S_tilde μ (P.toEuclideanLin w₁) -
        mmseDenoiser P S_tilde μ (P.toEuclideanLin w₂) ∈ subspaceV P :=
      Submodule.sub_mem _ hD1 hD2
    have hnormG : ‖G w₁ - G w₂‖ =
        ‖mmseDenoiser P S_tilde μ (P.toEuclideanLin w₁) -
          mmseDenoiser P S_tilde μ (P.toEuclideanLin w₂)‖ := by
      simp only [G, ← map_sub]
      rw [← norm_toEuclideanLin_of_isOrthonormalCols hP, ← toEuclideanLin_mul_apply,
        (mem_range_toEuclideanLin_iff_proj hP _).mp ((mem_subspaceV_iff P _).mp hDsub)]
    rw [hnormG, ← norm_toEuclideanLin_of_isOrthonormalCols hP (w₁ - w₂), map_sub]
    exact hLip _ (toEuclideanLin_mem_subspaceV P w₁) _ (toEuclideanLin_mem_subspaceV P w₂)
  exact (baillon_haddad_isCocoercive_iff_of_hasGradientAt hL hgrad).mp ⟨hconv, hG_lip⟩

/-- Proposition 4.10 (`prop:cocoercive`):
when `S_tilde = σ² I_r` (`σ > 0`), `D_μ` is `L⁻¹`-cocoercive on `V = subspaceV P` for any
Lipschitz constant `L > 0` of `D_μ` on `V` (in particular for `L = M² / σ²`). -/
theorem cocoercive_mmseDenoiser_isotropic {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {σ L : ℝ} (hP : IsOrthonormalCols P) (hσ : 0 < σ) (hL : 0 < L)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ)
    (hLip : ∀ u ∈ subspaceV P, ∀ v ∈ subspaceV P,
      ‖mmseDenoiser P (σ ^ 2 • 1) μ u - mmseDenoiser P (σ ^ 2 • 1) μ v‖ ≤ L * ‖u - v‖)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ subspaceV P) (hv : v ∈ subspaceV P) :
    L⁻¹ * ‖mmseDenoiser P (σ ^ 2 • 1) μ u - mmseDenoiser P (σ ^ 2 • 1) μ v‖ ^ 2 ≤
      ⟪mmseDenoiser P (σ ^ 2 • 1) μ u - mmseDenoiser P (σ ^ 2 • 1) μ v, u - v⟫ := by
  have hS : (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := posDef_sq_smul_one hσ
  have hcoco := isCocoercive_mmseDenoiser_reduced_isotropic hP hσ hL hX hV hLip
  rcases (mem_subspaceV_iff P u).mp hu with ⟨w₁, rfl⟩
  rcases (mem_subspaceV_iff P v).mp hv with ⟨w₂, rfl⟩
  have hineq := (isCocoercive_iff.mp hcoco) w₁ w₂
  rw [one_div] at hineq
  have hDsub : mmseDenoiser P (σ ^ 2 • 1) μ (P.toEuclideanLin w₁) -
      mmseDenoiser P (σ ^ 2 • 1) μ (P.toEuclideanLin w₂) ∈ subspaceV P :=
    Submodule.sub_mem _ (mmseDenoiser_mem_subspaceV P hS hX hV _)
      (mmseDenoiser_mem_subspaceV P hS hX hV _)
  have hnorm : ‖Pᵀ.toEuclideanLin (mmseDenoiser P (σ ^ 2 • 1) μ (P.toEuclideanLin w₁)) -
      Pᵀ.toEuclideanLin (mmseDenoiser P (σ ^ 2 • 1) μ (P.toEuclideanLin w₂))‖ =
      ‖mmseDenoiser P (σ ^ 2 • 1) μ (P.toEuclideanLin w₁) -
        mmseDenoiser P (σ ^ 2 • 1) μ (P.toEuclideanLin w₂)‖ := by
    rw [← map_sub, ← norm_toEuclideanLin_of_isOrthonormalCols hP, ← toEuclideanLin_mul_apply,
      (mem_range_toEuclideanLin_iff_proj hP _).mp ((mem_subspaceV_iff P _).mp hDsub)]
  have hinner : ⟪Pᵀ.toEuclideanLin (mmseDenoiser P (σ ^ 2 • 1) μ (P.toEuclideanLin w₁)) -
      Pᵀ.toEuclideanLin (mmseDenoiser P (σ ^ 2 • 1) μ (P.toEuclideanLin w₂)), w₁ - w₂⟫ =
      ⟪mmseDenoiser P (σ ^ 2 • 1) μ (P.toEuclideanLin w₁) -
        mmseDenoiser P (σ ^ 2 • 1) μ (P.toEuclideanLin w₂),
        P.toEuclideanLin w₁ - P.toEuclideanLin w₂⟫ := by
    rw [← map_sub, ← adjoint_toEuclideanLin, LinearMap.adjoint_inner_left, map_sub]
  rwa [hnorm, hinner] at hineq

/-- Corollary of Proposition 4.10 (`prop:cocoercive`) with the explicit constant `L = M² / σ²`. -/
theorem cocoercive_mmseDenoiser_isotropic_explicit {n r : ℕ} {P : Matrix (Fin n) (Fin r) ℝ}
    {σ : ℝ} (hP : IsOrthonormalCols P) (hσ : 0 < σ) (hr : 0 < r)
    {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ] (hX : SupportsInCompact X M μ) (hV : SupportedInV P μ)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ subspaceV P) (hv : v ∈ subspaceV P) :
    (σ ^ 2 / M ^ 2) * ‖mmseDenoiser P (σ ^ 2 • 1) μ u - mmseDenoiser P (σ ^ 2 • 1) μ v‖ ^ 2 ≤
      ⟪mmseDenoiser P (σ ^ 2 • 1) μ u - mmseDenoiser P (σ ^ 2 • 1) μ v, u - v⟫ := by
  obtain ⟨_, hMpos, _, _⟩ := (supportsInCompact_iff X M μ).mp hX
  have hS : (σ ^ 2 • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := posDef_sq_smul_one hσ
  have hL : 0 < M ^ 2 / σ ^ 2 := div_pos (sq_pos_of_pos hMpos) (sq_pos_of_pos hσ)
  have hLip : ∀ a ∈ subspaceV P, ∀ b ∈ subspaceV P,
      ‖mmseDenoiser P (σ ^ 2 • 1) μ a - mmseDenoiser P (σ ^ 2 • 1) μ b‖ ≤
        (M ^ 2 / σ ^ 2) * ‖a - b‖ := by
    intro a _ b _
    simpa [lambdaMin_smul_one hr (σ ^ 2)] using norm_mmseDenoiser_sub_le hP hS hr hX a b
  have h := cocoercive_mmseDenoiser_isotropic hP hσ hL hX hV hLip hu hv
  rwa [inv_div] at h

end Proposition4_10

end

end Papers.arxiv_2607_29525

end
