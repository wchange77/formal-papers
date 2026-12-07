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

public import Papers.arxiv_2511_02103.EllipsoidNorm
public import Papers.arxiv_2511_02103.OSCP
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.PseudoinverseOrder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# SVD and Moore-Penrose Pseudoinverse Ellipsoid Seminorm for Unregularized `OSCP-Ell`

This module formalizes under standard Lean axioms the singular-value-decomposition (SVD) and
Moore-Penrose pseudoinverse ellipsoid seminorm construction from Appendix D-D
(`ArXiv_version.tex:1094–1103`) of Boyu Pang and Kostas Margellos, *"Efficient Quantification of
Time-Series Prediction Error: Optimal Selection Conformal Prediction"* (`arXiv:2511.02103v1`),
handling rank-deficient empirical covariance matrices directly without ridge regularization
($\delta = 0$):

1. **Moore-Penrose pseudoinverse ellipsoid seminorm and SVD formula**: `pinvEllipsoidNorm S v`
   computes $\sqrt{v^\top S^+ v}$ on $\mathbb{R}^d$, satisfies nonnegativity, absolute homogeneity,
   the quadratic identity $(\|v\|_{S^+})^2 = v^\top S^+ v$ for positive-semidefinite $S$, agrees
   with `ellipsoidNorm S v` whenever $S$ is positive definite, and admits the explicit canonical
   thin-SVD pseudoinverse expansion $S^+ = \sum_{k=0}^{d-1} \sigma_k^+ v_k u_k^\top$.
2. **Borel measurability of `Matrix.pinv` and unregularized empirical covariance**: via the
   Tikhonov limit $\lim_{\lambda \downarrow 0} (A^\top A + \lambda I)^{-1} A^\top = A^+$,
   `Matrix.pinv` and `pinvEllipsoidNorm` are Borel measurable, yielding jointly measurable
   time-varying pseudoinverse ellipsoid residual series for unregularized per-step sample
   covariance (`stepEmpiricalSampleCov`) and second moment (`stepEmpiricalSecondMoment`).
3. **Unregularized SVD-pseudoinverse `OSCP-Ell` validity and empirical optimality**: end-to-end
   $(1 - \varepsilon)$ marginal validity (`oscpEll_pinv_centered_validity_fastAlgo` and
   `oscpEll_pinv_validity_fastAlgo`) with zero ridge regularization, empirical quantile vanishing
   $R^{[p_1]} = 0$, and minimum average radius on $D_{\mathrm{cal}, 1}$ even for singular or
   rank-deficient covariance matrices.

## Main declarations

* `Papers.arxiv_2511_02103.pinvEllipsoidNorm`,
  `Papers.arxiv_2511_02103.pinvEllipsoidNorm_sq`,
  `Papers.arxiv_2511_02103.pinvEllipsoidNorm_eq_ellipsoidNorm_of_posDef`,
  `Papers.arxiv_2511_02103.pinv_eq_sum_canonicalThinSVD`
* `Papers.arxiv_2511_02103.measurable_pinv`,
  `Papers.arxiv_2511_02103.measurable_pinvEllipsoidNorm`,
  `Papers.arxiv_2511_02103.pinvEllipsoidResidualSeries`,
  `Papers.arxiv_2511_02103.stepEmpiricalSampleCov`,
  `Papers.arxiv_2511_02103.stepEmpiricalSecondMoment`,
  `Papers.arxiv_2511_02103.measurable_pinvEllipsoidResidualSeries_stepEmpiricalSampleCov`,
  `Papers.arxiv_2511_02103.measurable_pinvEllipsoidResidualSeries_stepEmpiricalSecondMoment`
* `Papers.arxiv_2511_02103.oscpEllPinvScore`,
  `Papers.arxiv_2511_02103.oscpEllPinvStepRegion`,
  `Papers.arxiv_2511_02103.oscpEllPinvRegion`,
  `Papers.arxiv_2511_02103.oscpEllPinvRegion_eq_icpRegion`,
  `Papers.arxiv_2511_02103.oscpEll_pinv_centered_validity_fastAlgo`,
  `Papers.arxiv_2511_02103.oscpEll_pinv_validity_fastAlgo`,
  `Papers.arxiv_2511_02103.oscpEll_pinv_empirical_quantile_eq_zero`,
  `Papers.arxiv_2511_02103.isLeast_averageRadius_empirical_oscpEll_pinv`

## Source correspondence

* Appendix D-D (`ArXiv_version.tex:1094–1103`, SVD pseudoinverse
  construction for per-step empirical covariance matrices): all declarations in this module.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_02103

open Matrix MeasureTheory

/-! ### 1. SVD & Moore-Penrose Pseudoinverse Ellipsoid Seminorm -/

section PinvEllipsoidNorm

/-- Moore-Penrose pseudoinverse ellipsoid seminorm $\sqrt{v^\top S^+ v}$ on $\mathbb{R}^d$
associated with a $d \times d$ covariance matrix `S`. -/
noncomputable def pinvEllipsoidNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ (S.pinv *ᵥ v))

theorem pinvEllipsoidNorm_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    pinvEllipsoidNorm S v = Real.sqrt (v ⬝ᵥ (S.pinv *ᵥ v)) := by rfl

theorem pinvEllipsoidNorm_nonneg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    0 ≤ pinvEllipsoidNorm S v := by
  rw [pinvEllipsoidNorm_def]
  exact Real.sqrt_nonneg _

@[simp, grind =] theorem pinvEllipsoidNorm_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    pinvEllipsoidNorm S 0 = 0 := by simp [pinvEllipsoidNorm]

@[simp, grind =] theorem pinvEllipsoidNorm_neg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : pinvEllipsoidNorm S (-v) = pinvEllipsoidNorm S v := by
  simp [pinvEllipsoidNorm, mulVec_neg]

theorem pinvEllipsoidNorm_sub_rev {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    pinvEllipsoidNorm S (u - v) = pinvEllipsoidNorm S (v - u) := by
  rw [← neg_sub, pinvEllipsoidNorm_neg]

/-- Absolute homogeneity of `pinvEllipsoidNorm` under scalar multiplication. -/
theorem pinvEllipsoidNorm_smul {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (v : Fin d → ℝ) :
    pinvEllipsoidNorm S (c • v) = |c| * pinvEllipsoidNorm S v := by
  have hquad : (c • v) ⬝ᵥ (S.pinv *ᵥ (c • v)) = c ^ 2 * (v ⬝ᵥ (S.pinv *ᵥ v)) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [pinvEllipsoidNorm, pinvEllipsoidNorm, hquad, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- Squaring `pinvEllipsoidNorm S v` recovers $v^\top S^+ v$ when `S` is positive semidefinite. -/
theorem pinvEllipsoidNorm_sq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (v : Fin d → ℝ) :
    pinvEllipsoidNorm S v ^ 2 = v ⬝ᵥ (S.pinv *ᵥ v) := by
  rw [pinvEllipsoidNorm_def]
  exact Real.sq_sqrt (by simpa using (Matrix.PosSemidef.pinv hS).dotProduct_mulVec_nonneg v)

/-- When `S` is strictly positive definite, `pinvEllipsoidNorm S v` coincides identically with
`ellipsoidNorm S v`. -/
theorem pinvEllipsoidNorm_eq_ellipsoidNorm_of_posDef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (v : Fin d → ℝ) :
    pinvEllipsoidNorm S v = ellipsoidNorm S v := by
  rw [pinvEllipsoidNorm_def, ellipsoidNorm_def, Matrix.IsUnit.pinv_eq_inv hS.isUnit]

/-- Continuity of `pinvEllipsoidNorm S` for any fixed $d \times d$ real matrix `S`. -/
@[continuity, fun_prop] theorem continuous_pinvEllipsoidNorm {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) : Continuous (pinvEllipsoidNorm S) := by
  unfold pinvEllipsoidNorm
  exact Real.continuous_sqrt.comp
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))

private lemma vecMulVec_mul_vecMulVec {d : ℕ} (a b c e : Fin d → ℝ) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c e = (b ⬝ᵥ c) • Matrix.vecMulVec a e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  calc ∑ l : Fin d, a i * b l * (c l * e j)
      = ∑ l : Fin d, (b l * c l) * (a i * e j) :=
          Finset.sum_congr rfl fun l _ ↦ by ring
    _ = (∑ l : Fin d, b l * c l) * (a i * e j) := (Finset.sum_mul _ _ _).symm

private lemma isHermitian_sum_smul_vecMulVec {d : ℕ} (c : Fin d → ℝ) (w : Fin d → Fin d → ℝ) :
    (∑ k : Fin d, c k • Matrix.vecMulVec (w k) (w k)).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, star_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Explicit singular-value-decomposition formula for the Moore-Penrose pseudoinverse of any
real $d \times d$ matrix `S`:
$S^+ = \sum_{k=0}^{d-1} \sigma_k^+ v_k u_k^\top$. -/
theorem pinv_eq_sum_canonicalThinSVD {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    let D := (Matrix.canonicalThinSVD S).castRank (Nat.min_self d)
    S.pinv = ∑ k : Fin d, (if D.s k = 0 then 0 else (D.s k)⁻¹) •
      Matrix.vecMulVec (fun j ↦ D.V j k) (fun i ↦ D.U i k) := by
  intro D
  have hD : D.IsCompactSVD S :=
    (Matrix.isOrderedThinSVD_canonicalThinSVD S).1.castRank (Nat.min_self d)
  let u : Fin d → Fin d → ℝ := fun k i ↦ D.U i k
  let v : Fin d → Fin d → ℝ := fun k j ↦ D.V j k
  let t : Fin d → ℝ := fun k ↦ if D.s k = 0 then 0 else (D.s k)⁻¹
  let G : Matrix (Fin d) (Fin d) ℝ := ∑ k : Fin d, t k • Matrix.vecMulVec (v k) (u k)
  have hS : S = ∑ k : Fin d, D.s k • Matrix.vecMulVec (u k) (v k) := hD.eq_sum_smul_vecMulVec
  have hSG : S * G = ∑ k : Fin d, (D.s k * t k) • Matrix.vecMulVec (u k) (u k) := by
    rw [hS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    have hinner : ∑ k₂ : Fin d,
        (D.s k₁ • Matrix.vecMulVec (u k₁) (v k₁)) * (t k₂ • Matrix.vecMulVec (v k₂) (u k₂)) =
        ∑ k₂ : Fin d, if k₁ = k₂ then
          (D.s k₁ * t k₁) • Matrix.vecMulVec (u k₁) (u k₁) else 0 := by
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_vecMulVec,
        hD.dotProduct_col_V k₁ k₂]
      split_ifs with hk
      · subst hk; simp
      · simp
    rw [hinner, Finset.sum_ite_eq Finset.univ k₁]
    simp
  have hGS : G * S = ∑ k : Fin d, (t k * D.s k) • Matrix.vecMulVec (v k) (v k) := by
    rw [hS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    have hinner : ∑ k₂ : Fin d,
        (t k₁ • Matrix.vecMulVec (v k₁) (u k₁)) * (D.s k₂ • Matrix.vecMulVec (u k₂) (v k₂)) =
        ∑ k₂ : Fin d, if k₁ = k₂ then
          (t k₁ * D.s k₁) • Matrix.vecMulVec (v k₁) (v k₁) else 0 := by
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_vecMulVec,
        hD.dotProduct_col_U k₁ k₂]
      split_ifs with hk
      · subst hk; simp
      · simp
    rw [hinner, Finset.sum_ite_eq Finset.univ k₁]
    simp
  have hSGS : S * G * S = S := by
    rw [hSG, hS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    have hinner : ∑ k₂ : Fin d,
        ((D.s k₁ * t k₁) • Matrix.vecMulVec (u k₁) (u k₁)) *
          (D.s k₂ • Matrix.vecMulVec (u k₂) (v k₂)) =
        ∑ k₂ : Fin d, if k₁ = k₂ then
          D.s k₁ • Matrix.vecMulVec (u k₁) (v k₁) else 0 := by
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_vecMulVec,
        hD.dotProduct_col_U k₁ k₂]
      split_ifs with hk
      · subst hk
        by_cases hs0 : D.s k₁ = 0
        · simp [hs0]
        · have hmul : D.s k₁ * t k₁ * D.s k₁ = D.s k₁ := by simp [t, hs0]
          simp [hmul]
      · simp
    rw [hinner, Finset.sum_ite_eq Finset.univ k₁]
    simp
  have hGSG : G * S * G = G := by
    rw [hGS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    have hinner : ∑ k₂ : Fin d,
        ((t k₁ * D.s k₁) • Matrix.vecMulVec (v k₁) (v k₁)) *
          (t k₂ • Matrix.vecMulVec (v k₂) (u k₂)) =
        ∑ k₂ : Fin d, if k₁ = k₂ then
          t k₁ • Matrix.vecMulVec (v k₁) (u k₁) else 0 := by
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, vecMulVec_mul_vecMulVec,
        hD.dotProduct_col_V k₁ k₂]
      split_ifs with hk
      · subst hk
        by_cases hs0 : D.s k₁ = 0
        · simp [t, hs0]
        · have hmul : t k₁ * D.s k₁ * t k₁ = t k₁ := by simp [t, hs0]
          simp [hmul]
      · simp
    rw [hinner, Finset.sum_ite_eq Finset.univ k₁]
    simp
  have hHermSG : (S * G).IsHermitian := by
    rw [hSG]
    exact isHermitian_sum_smul_vecMulVec _ u
  have hHermGS : (G * S).IsHermitian := by
    rw [hGS]
    exact isHermitian_sum_smul_vecMulVec _ v
  exact (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨hSGS, hGSG, hHermSG, hHermGS⟩).symm

end PinvEllipsoidNorm

/-! ### 2. Borel Measurability of `Matrix.pinv` and Unregularized Empirical Covariance -/

section MeasurabilityAndEmpiricalCovariance

private lemma continuous_tikhonovMatrix {d : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.tikhonovMatrix lam) := by
  have hbase : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦
      Aᴴ * A + (lam : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    (continuous_id.matrix_conjTranspose.mul continuous_id).add continuous_const
  have hdet_ne : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      (Aᴴ * A + (lam : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0 := fun A ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.isUnit_conjTranspose_mul_self_add_smul_one A hlam)).ne_zero
  have hinv : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦
      (Aᴴ * A + (lam : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) := by
    have heq : (fun A : Matrix (Fin d) (Fin d) ℝ ↦
        (Aᴴ * A + (lam : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) =
        fun A ↦ ((Aᴴ * A + (lam : ℝ) • 1).det)⁻¹ • (Aᴴ * A + (lam : ℝ) • 1).adjugate := by
      ext A i j
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact (hbase.matrix_det.inv₀ hdet_ne).smul hbase.matrix_adjugate
  have htik : (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.tikhonovMatrix lam) =
      fun A ↦ (Aᴴ * A + (lam : ℝ) • 1)⁻¹ * Aᴴ := by
    funext A
    exact Matrix.tikhonovMatrix_def A lam
  rw [htik]
  exact hinv.mul continuous_id.matrix_conjTranspose

/-- Borel measurability of the Moore-Penrose pseudoinverse `Matrix.pinv` on $d \times d$ real
matrices, proved as the pointwise limit of Tikhonov-regularized matrices
$(A^\top A + \frac{1}{k+1} I_d)^{-1} A^\top$. -/
@[fun_prop] theorem measurable_pinv {d : ℕ} :
    Measurable (Matrix.pinv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  refine measurable_of_tendsto_metrizable
    (fun k : ℕ ↦ ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_tikhonovMatrix (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))).measurable)
    (tendsto_pi_nhds.mpr fun A ↦ ?_)
  have hseq : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun k ↦ by rw [Set.mem_Ioi]; positivity⟩
  have htend := (Matrix.tendsto_tikhonovMatrix_nhdsWithin_zero A).comp hseq
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend i) j

/-- Joint Borel measurability of `(S, v) ↦ pinvEllipsoidNorm S v` on
`(Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ)`. -/
@[fun_prop] theorem measurable_pinvEllipsoidNorm {d : ℕ} :
    Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
      pinvEllipsoidNorm p.1 p.2) := by
  have hcont : Continuous (fun q : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦
      Real.sqrt (q.2 ⬝ᵥ (q.1 *ᵥ q.2))) :=
    Real.continuous_sqrt.comp
      (continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd))
  have heq : (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦ pinvEllipsoidNorm p.1 p.2) =
      (fun q : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦ Real.sqrt (q.2 ⬝ᵥ (q.1 *ᵥ q.2))) ∘
        fun p ↦ (p.1.pinv, p.2) := by
    funext p
    rfl
  rw [heq]
  exact hcont.measurable.comp ((measurable_pinv.comp measurable_fst).prodMk measurable_snd)

/-- Time-varying Moore-Penrose pseudoinverse ellipsoid residual series
$\tilde{e}_t = \sqrt{\tilde{Y}_t^\top S_t^+ \tilde{Y}_t}$ induced by per-step $d \times d$
matrices `S : Fin T → Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def pinvEllipsoidResidualSeries {T d : ℕ}
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (tildeY : Fin T → Fin d → ℝ) : Fin T → ℝ :=
  fun t ↦ pinvEllipsoidNorm (S t) (tildeY t)

theorem pinvEllipsoidResidualSeries_def {T d : ℕ}
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (tildeY : Fin T → Fin d → ℝ) :
    pinvEllipsoidResidualSeries S tildeY = fun t ↦ pinvEllipsoidNorm (S t) (tildeY t) := by rfl

@[simp, grind =] theorem pinvEllipsoidResidualSeries_apply {T d : ℕ}
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (tildeY : Fin T → Fin d → ℝ) (t : Fin T) :
    pinvEllipsoidResidualSeries S tildeY t = pinvEllipsoidNorm (S t) (tildeY t) := by rfl

theorem pinvEllipsoidResidualSeries_nonneg {T d : ℕ}
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (tildeY : Fin T → Fin d → ℝ) (t : Fin T) :
    0 ≤ pinvEllipsoidResidualSeries S tildeY t :=
  pinvEllipsoidNorm_nonneg (S t) (tildeY t)

@[fun_prop] theorem measurable_pinvEllipsoidResidualSeries_pair {T d : ℕ} :
    Measurable (fun p : (Fin T → Matrix (Fin d) (Fin d) ℝ) × (Fin T → Fin d → ℝ) ↦
      pinvEllipsoidResidualSeries p.1 p.2) := by
  refine Measurable.of_eval fun t ↦ ?_
  simp only [pinvEllipsoidResidualSeries_apply]
  have hpair :
      Measurable (fun p : (Fin T → Matrix (Fin d) (Fin d) ℝ) × (Fin T → Fin d → ℝ) ↦
        (p.1 t, p.2 t)) :=
    ((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply t).comp measurable_snd)
  exact measurable_pinvEllipsoidNorm.comp hpair

/-- Unregularized per-step mean-centered empirical sample covariance matrix ($\delta = 0$) fitted
individually at each horizon step $t \in \mathrm{Fin}\,T$ from `Dcal₁`. -/
noncomputable def stepEmpiricalSampleCov {n₁ T d : ℕ}
    (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) (t : Fin T) : Matrix (Fin d) (Fin d) ℝ :=
  empiricalSampleCov (fun i ↦ Dcal₁ i t)

theorem stepEmpiricalSampleCov_def {n₁ T d : ℕ} (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) :
    stepEmpiricalSampleCov Dcal₁ = fun t ↦ empiricalSampleCov (fun i ↦ Dcal₁ i t) := by rfl

@[simp, grind =] theorem stepEmpiricalSampleCov_apply {n₁ T d : ℕ}
    (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) (t : Fin T) :
    stepEmpiricalSampleCov Dcal₁ t = empiricalSampleCov (fun i ↦ Dcal₁ i t) := by rfl

/-- Unregularized per-step empirical second-moment matrix ($\delta = 0$) fitted individually at
each horizon step $t \in \mathrm{Fin}\,T$ from `Dcal₁`. -/
noncomputable def stepEmpiricalSecondMoment {n₁ T d : ℕ}
    (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) (t : Fin T) : Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.sampleSecondMoment (fun i ↦ Dcal₁ i t)

theorem stepEmpiricalSecondMoment_def {n₁ T d : ℕ} (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) :
    stepEmpiricalSecondMoment Dcal₁ = fun t ↦ TauCeti.sampleSecondMoment (fun i ↦ Dcal₁ i t) := by
  rfl

@[simp, grind =] theorem stepEmpiricalSecondMoment_apply {n₁ T d : ℕ}
    (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) (t : Fin T) :
    stepEmpiricalSecondMoment Dcal₁ t = TauCeti.sampleSecondMoment (fun i ↦ Dcal₁ i t) := by rfl

/-- For every horizon step `t`, `stepEmpiricalSampleCov Dcal₁ t` is positive semidefinite
(without requiring positive definiteness or ridge regularization). -/
theorem posSemidef_stepEmpiricalSampleCov {n₁ T d : ℕ}
    (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) (t : Fin T) :
    (stepEmpiricalSampleCov Dcal₁ t).PosSemidef :=
  posSemidef_empiricalSampleCov (fun i ↦ Dcal₁ i t)

/-- For every horizon step `t`, `stepEmpiricalSecondMoment Dcal₁ t` is positive semidefinite
(without requiring positive definiteness or ridge regularization). -/
theorem posSemidef_stepEmpiricalSecondMoment {n₁ T d : ℕ}
    (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) (t : Fin T) :
    (stepEmpiricalSecondMoment Dcal₁ t).PosSemidef :=
  TauCeti.posSemidef_sampleSecondMoment (fun i ↦ Dcal₁ i t)

@[fun_prop] theorem measurable_stepEmpiricalSampleCov {n₁ T d : ℕ} :
    Measurable (stepEmpiricalSampleCov (n₁ := n₁) (T := T) (d := d)) :=
  Measurable.of_eval fun t ↦
    measurable_empiricalSampleCov.comp
      (Measurable.of_eval fun i ↦ (measurable_pi_apply t).comp (measurable_pi_apply i))

private theorem continuous_sampleSecondMoment_aux {n₁ d : ℕ} :
    Continuous (TauCeti.sampleSecondMoment (ι := Fin n₁) (n := Fin d) (𝕜 := ℝ)) := by
  have heq : TauCeti.sampleSecondMoment (ι := Fin n₁) (n := Fin d) (𝕜 := ℝ) =
      fun v ↦ (Fintype.card (Fin n₁) : ℝ)⁻¹ •
        ∑ i : Fin n₁, Matrix.vecMulVec (v i) (star (v i)) := by
    ext v k l
    rw [TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum]
  rw [heq]
  exact (continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_apply i).matrix_vecMulVec
      (continuous_star.comp (continuous_apply i))).const_smul
    ((Fintype.card (Fin n₁) : ℝ)⁻¹)

@[fun_prop] theorem measurable_stepEmpiricalSecondMoment {n₁ T d : ℕ} :
    Measurable (stepEmpiricalSecondMoment (n₁ := n₁) (T := T) (d := d)) :=
  Measurable.of_eval fun t ↦
    continuous_sampleSecondMoment_aux.measurable.comp
      (Measurable.of_eval fun i ↦ (measurable_pi_apply t).comp (measurable_pi_apply i))

/-- Joint Borel measurability of `(Dcal₁, tildeY) ↦ pinvEllipsoidResidualSeries
(stepEmpiricalSampleCov Dcal₁) tildeY` with zero ridge regularization ($\delta = 0$). -/
@[fun_prop] theorem measurable_pinvEllipsoidResidualSeries_stepEmpiricalSampleCov {n₁ T d : ℕ} :
    Measurable (fun p : (Fin n₁ → Fin T → Fin d → ℝ) × (Fin T → Fin d → ℝ) ↦
      pinvEllipsoidResidualSeries (stepEmpiricalSampleCov p.1) p.2) :=
  measurable_pinvEllipsoidResidualSeries_pair.comp
    ((measurable_stepEmpiricalSampleCov.comp measurable_fst).prodMk measurable_snd)

/-- Joint Borel measurability of `(Dcal₁, tildeY) ↦ pinvEllipsoidResidualSeries
(stepEmpiricalSecondMoment Dcal₁) tildeY` with zero ridge regularization ($\delta = 0$). -/
@[fun_prop] theorem measurable_pinvEllipsoidResidualSeries_stepEmpiricalSecondMoment {n₁ T d : ℕ} :
    Measurable (fun p : (Fin n₁ → Fin T → Fin d → ℝ) × (Fin T → Fin d → ℝ) ↦
      pinvEllipsoidResidualSeries (stepEmpiricalSecondMoment p.1) p.2) :=
  measurable_pinvEllipsoidResidualSeries_pair.comp
    ((measurable_stepEmpiricalSecondMoment.comp measurable_fst).prodMk measurable_snd)

end MeasurabilityAndEmpiricalCovariance

/-! ### 3. Unregularized SVD-Pseudoinverse `OSCP-Ell` Validity & Empirical Optimality -/

section UnregularizedOscpEll

/-- Time-varying SVD-pseudoinverse `OSCP-Ell` non-conformity score
$\max_{0 \le t < T} (\sqrt{\tilde{Y}_t^\top S_t^+ \tilde{Y}_t} - r_t)$. -/
noncomputable def oscpEllPinvScore {T d : ℕ} [NeZero T]
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ) (tildeY : Fin T → Fin d → ℝ) : ℝ :=
  oscpSeriesScore r (pinvEllipsoidResidualSeries S tildeY)

theorem oscpEllPinvScore_def {T d : ℕ} [NeZero T]
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ) (tildeY : Fin T → Fin d → ℝ) :
    oscpEllPinvScore S r tildeY = oscpSeriesScore r (pinvEllipsoidResidualSeries S tildeY) := by rfl

@[simp, grind =] theorem oscpEllPinvScore_le_iff {T d : ℕ} [NeZero T]
    {S : Fin T → Matrix (Fin d) (Fin d) ℝ} {r : Fin T → ℝ}
    {tildeY : Fin T → Fin d → ℝ} {q : ℝ} :
    oscpEllPinvScore S r tildeY ≤ q ↔
      ∀ t : Fin T, pinvEllipsoidNorm (S t) (tildeY t) ≤ q + r t := by
  simp [oscpEllPinvScore_def]

/-- Per-step unregularized SVD-pseudoinverse `OSCP-Ell` prediction region
$\mathcal{C}_t = \{y \in \mathbb{R}^d \mid \sqrt{(y - \hat{Y}_t)^\top S_t^+ (y - \hat{Y}_t)}
\le R^{[p_2]} + r_t\}$. -/
noncomputable def oscpEllPinvStepRegion {n₂ T d : ℕ} [NeZero T]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ)
    (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) (t : Fin T) :
    Set (Fin d → ℝ) :=
  {y | pinvEllipsoidNorm (S t) (y - hatY t) ≤
    oscpSeriesCalibratedRadii p₂ hp₂ hpn₂ r
      (fun j ↦ pinvEllipsoidResidualSeries S (Dcal₂ j)) t}

theorem oscpEllPinvStepRegion_def {n₂ T d : ℕ} [NeZero T]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ)
    (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) (t : Fin T) :
    oscpEllPinvStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t =
      {y | pinvEllipsoidNorm (S t) (y - hatY t) ≤
        oscpSeriesCalibratedRadii p₂ hp₂ hpn₂ r
          (fun j ↦ pinvEllipsoidResidualSeries S (Dcal₂ j)) t} := by rfl

@[simp, grind =] theorem mem_oscpEllPinvStepRegion_iff {n₂ T d : ℕ} [NeZero T]
    {p₂ : ℕ} {hp₂ : 1 ≤ p₂} {hpn₂ : p₂ ≤ n₂}
    {S : Fin T → Matrix (Fin d) (Fin d) ℝ} {r : Fin T → ℝ}
    {Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ} {hatY : Fin T → Fin d → ℝ}
    {t : Fin T} {y : Fin d → ℝ} :
    y ∈ oscpEllPinvStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY t ↔
      pinvEllipsoidNorm (S t) (y - hatY t) ≤
        oscpSeriesQuantile p₂ hp₂ hpn₂ r
          (fun j ↦ pinvEllipsoidResidualSeries S (Dcal₂ j)) + r t := by
  simp [oscpEllPinvStepRegion_def]

/-- Decoupled trajectory SVD-pseudoinverse `OSCP-Ell` prediction region
$\bigotimes_{t=0}^{T-1} \mathcal{C}_t$. -/
noncomputable def oscpEllPinvRegion {n₂ T d : ℕ} [NeZero T]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ)
    (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) :
    Set (Fin T → Fin d → ℝ) :=
  decoupledRegion (oscpEllPinvStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY)

theorem oscpEllPinvRegion_def {n₂ T d : ℕ} [NeZero T]
    (p₂ : ℕ) (hp₂ : 1 ≤ p₂) (hpn₂ : p₂ ≤ n₂)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ)
    (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) :
    oscpEllPinvRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY =
      decoupledRegion (oscpEllPinvStepRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY) := by rfl

@[simp, grind =] theorem mem_oscpEllPinvRegion_iff {n₂ T d : ℕ} [NeZero T]
    {p₂ : ℕ} {hp₂ : 1 ≤ p₂} {hpn₂ : p₂ ≤ n₂}
    {S : Fin T → Matrix (Fin d) (Fin d) ℝ} {r : Fin T → ℝ}
    {Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ} {hatY y : Fin T → Fin d → ℝ} :
    y ∈ oscpEllPinvRegion p₂ hp₂ hpn₂ S r Dcal₂ hatY ↔
      ∀ t : Fin T, pinvEllipsoidNorm (S t) (y t - hatY t) ≤
        oscpSeriesQuantile p₂ hp₂ hpn₂ r
          (fun j ↦ pinvEllipsoidResidualSeries S (Dcal₂ j)) + r t := by
  simp [oscpEllPinvRegion_def]

/-- Exact equivalence between `oscpEllPinvRegion` and `icpRegion` induced by
`oscpEllPinvScore S r`. -/
theorem oscpEllPinvRegion_eq_icpRegion {n₂ T d : ℕ} [NeZero T]
    {ε : ℝ} (hε : ε < 1) (hp₂ : conformalRank ε n₂ ≤ n₂)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (r : Fin T → ℝ)
    (Dcal₂ : Fin n₂ → Fin T → Fin d → ℝ) (hatY : Fin T → Fin d → ℝ) :
    oscpEllPinvRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂ S r Dcal₂ hatY =
      icpRegion ε (oscpEllPinvScore S r) Dcal₂ hatY := by
  ext y
  rw [mem_oscpEllPinvRegion_iff, icpRegion_of_le hε hp₂, Set.mem_ofPred_eq,
    oscpEllPinvScore_le_iff, oscpSeriesQuantile_def]
  simp only [oscpEllPinvScore_def, residualSeq_apply]

private lemma oscpEll_pinv_validity_of_covEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n₁ n₂ T d : ℕ} [NeZero T]
    {covEst : (Fin n₁ → Fin T → Fin d → ℝ) → Fin T → Matrix (Fin d) (Fin d) ℝ}
    (hCov_meas : Measurable fun p : (Fin n₁ → Fin T → Fin d → ℝ) × (Fin T → Fin d → ℝ) ↦
      pinvEllipsoidResidualSeries (covEst p.1) p.2)
    {Dcal₁ : Ω → Fin n₁ → Fin T → Fin d → ℝ} {Dcal₂ : Ω → Fin n₂ → Fin T → Fin d → ℝ}
    {Ynew hatYnew : Ω → Fin T → Fin d → ℝ}
    (hDcal₁ : AEMeasurable Dcal₁ P) (hDcal₂ : AEMeasurable Dcal₂ P)
    (hRes : AEMeasurable (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) P)
    (hExch : IsExchangeableCollection
      (fun ω ↦ Fin.append (Dcal₁ ω) (Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)))) P)
    {ε : ℝ} (hε : ε < 1)
    (hp₁ : conformalRank ε n₁ ≤ n₁) (hp₂ : conformalRank ε n₂ ≤ n₂) :
    (1 - ε ≤ P.real {ω | ∀ t : Fin T,
        Ynew ω t ∈ oscpEllPinvStepRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (covEst (Dcal₁ ω))
          (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ pinvEllipsoidResidualSeries (covEst (Dcal₁ ω)) (Dcal₁ ω i)))
          (Dcal₂ ω) (hatYnew ω) t}) ∧
      IsValidPredictor P ε
        (fun ω hatY ↦ oscpEllPinvRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (covEst (Dcal₁ ω))
          (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ pinvEllipsoidResidualSeries (covEst (Dcal₁ ω)) (Dcal₁ ω i)))
          (Dcal₂ ω) hatY)
        Ynew hatYnew := by
  let r_fn : (Fin n₁ → Fin T → Fin d → ℝ) → (Fin T → ℝ) := fun d₁ ↦
    oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
      (fun i ↦ pinvEllipsoidResidualSeries (covEst d₁) (d₁ i))
  have hr_meas : Measurable r_fn :=
    (measurable_oscpFastAlgo _ _ _).comp
      (Measurable.of_eval fun i ↦ hCov_meas.comp (measurable_id.prodMk (measurable_pi_apply i)))
  let Φ : (Fin n₁ → Fin T → Fin d → ℝ) × (Fin T → Fin d → ℝ) → ℝ :=
    fun p ↦ oscpEllPinvScore (covEst p.1) (r_fn p.1) p.2
  have hΦ : Measurable Φ :=
    measurable_oscpSeriesScore_pair.comp ((hr_meas.comp measurable_fst).prodMk hCov_meas)
  have hScoreExch := IsExchangeableCollection.splitCalTestScore hDcal₁ hDcal₂ hRes hExch hΦ
  have hS : AEMeasurable (fun ω (j : Fin n₂) ↦ Φ (Dcal₁ ω, Dcal₂ ω j)) P :=
    AEMeasurable.of_eval fun j ↦
      hΦ.comp_aemeasurable (hDcal₁.prodMk ((measurable_pi_apply j).comp_aemeasurable hDcal₂))
  have hSnew : AEMeasurable (fun ω ↦ Φ (Dcal₁ ω, residualSeq (Ynew ω) (hatYnew ω))) P :=
    hΦ.comp_aemeasurable (hDcal₁.prodMk hRes)
  have hValid : IsValidPredictor P ε
      (fun ω hatY ↦ oscpEllPinvRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
        (covEst (Dcal₁ ω)) (r_fn (Dcal₁ ω)) (Dcal₂ ω) hatY) Ynew hatYnew := by
    rw [isValidPredictor_iff]
    simp only [oscpEllPinvRegion_eq_icpRegion hε hp₂, icpRegion_of_le hε hp₂, Set.mem_ofPred_eq]
    exact icp_score_validity hS hSnew hScoreExch hε hp₂
  exact ⟨isValidPredictor_decoupled_iff.mp (by simpa only [oscpEllPinvRegion_def] using hValid),
    hValid⟩

/-- End-to-end $(1 - \varepsilon)$ marginal validity of unregularized SVD-pseudoinverse
`OSCP-Ell` with mean-centered per-step sample covariance `stepEmpiricalSampleCov` ($\delta = 0$)
and `oscpFastAlgo` radii fitted jointly on $D_{\mathrm{cal}, 1}$ and recalibrated on
$D_{\mathrm{cal}, 2}$. -/
theorem oscpEll_pinv_centered_validity_fastAlgo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n₁ n₂ T d : ℕ} [NeZero T]
    {Dcal₁ : Ω → Fin n₁ → Fin T → Fin d → ℝ} {Dcal₂ : Ω → Fin n₂ → Fin T → Fin d → ℝ}
    {Ynew hatYnew : Ω → Fin T → Fin d → ℝ}
    (hDcal₁ : AEMeasurable Dcal₁ P) (hDcal₂ : AEMeasurable Dcal₂ P)
    (hRes : AEMeasurable (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) P)
    (hExch : IsExchangeableCollection
      (fun ω ↦ Fin.append (Dcal₁ ω) (Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)))) P)
    {ε : ℝ} (hε : ε < 1)
    (hp₁ : conformalRank ε n₁ ≤ n₁) (hp₂ : conformalRank ε n₂ ≤ n₂) :
    (1 - ε ≤ P.real {ω | ∀ t : Fin T,
        Ynew ω t ∈ oscpEllPinvStepRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (stepEmpiricalSampleCov (Dcal₁ ω))
          (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ pinvEllipsoidResidualSeries (stepEmpiricalSampleCov (Dcal₁ ω)) (Dcal₁ ω i)))
          (Dcal₂ ω) (hatYnew ω) t}) ∧
      IsValidPredictor P ε
        (fun ω hatY ↦ oscpEllPinvRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (stepEmpiricalSampleCov (Dcal₁ ω))
          (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ pinvEllipsoidResidualSeries (stepEmpiricalSampleCov (Dcal₁ ω)) (Dcal₁ ω i)))
          (Dcal₂ ω) hatY)
        Ynew hatYnew :=
  oscpEll_pinv_validity_of_covEstimator
    measurable_pinvEllipsoidResidualSeries_stepEmpiricalSampleCov
    hDcal₁ hDcal₂ hRes hExch hε hp₁ hp₂

/-- End-to-end $(1 - \varepsilon)$ marginal validity of unregularized SVD-pseudoinverse
`OSCP-Ell` with uncentered per-step empirical second-moment covariance
`stepEmpiricalSecondMoment` ($\delta = 0$) and `oscpFastAlgo` radii fitted jointly on
$D_{\mathrm{cal}, 1}$ and recalibrated on $D_{\mathrm{cal}, 2}$. -/
theorem oscpEll_pinv_validity_fastAlgo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n₁ n₂ T d : ℕ} [NeZero T]
    {Dcal₁ : Ω → Fin n₁ → Fin T → Fin d → ℝ} {Dcal₂ : Ω → Fin n₂ → Fin T → Fin d → ℝ}
    {Ynew hatYnew : Ω → Fin T → Fin d → ℝ}
    (hDcal₁ : AEMeasurable Dcal₁ P) (hDcal₂ : AEMeasurable Dcal₂ P)
    (hRes : AEMeasurable (fun ω ↦ residualSeq (Ynew ω) (hatYnew ω)) P)
    (hExch : IsExchangeableCollection
      (fun ω ↦ Fin.append (Dcal₁ ω) (Fin.snoc (Dcal₂ ω) (residualSeq (Ynew ω) (hatYnew ω)))) P)
    {ε : ℝ} (hε : ε < 1)
    (hp₁ : conformalRank ε n₁ ≤ n₁) (hp₂ : conformalRank ε n₂ ≤ n₂) :
    (1 - ε ≤ P.real {ω | ∀ t : Fin T,
        Ynew ω t ∈ oscpEllPinvStepRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (stepEmpiricalSecondMoment (Dcal₁ ω))
          (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ pinvEllipsoidResidualSeries
              (stepEmpiricalSecondMoment (Dcal₁ ω)) (Dcal₁ ω i)))
          (Dcal₂ ω) (hatYnew ω) t}) ∧
      IsValidPredictor P ε
        (fun ω hatY ↦ oscpEllPinvRegion (conformalRank ε n₂) (one_le_conformalRank hε) hp₂
          (stepEmpiricalSecondMoment (Dcal₁ ω))
          (oscpFastAlgo (conformalRank ε n₁) (one_le_conformalRank hε) hp₁
            (fun i ↦ pinvEllipsoidResidualSeries
              (stepEmpiricalSecondMoment (Dcal₁ ω)) (Dcal₁ ω i)))
          (Dcal₂ ω) hatY)
        Ynew hatYnew :=
  oscpEll_pinv_validity_of_covEstimator
    measurable_pinvEllipsoidResidualSeries_stepEmpiricalSecondMoment
    hDcal₁ hDcal₂ hRes hExch hε hp₁ hp₂

/-- Exact vanishing $R^{[p_1]} = 0$ of the empirical SVD-pseudoinverse `OSCP-Ell` quantile when
`oscpFastAlgo` radii are evaluated on the same dataset $D_{\mathrm{cal}, 1}$, holding for any
per-step matrices `S` (including singular or rank-deficient positive-semidefinite covariances). -/
theorem oscpEll_pinv_empirical_quantile_eq_zero {n₁ T d : ℕ} [NeZero T]
    (p₁ : ℕ) (hp₁ : 1 ≤ p₁) (hpn₁ : p₁ ≤ n₁)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) :
    oscpSeriesQuantile p₁ hp₁ hpn₁
      (oscpFastAlgo p₁ hp₁ hpn₁ (fun i ↦ pinvEllipsoidResidualSeries S (Dcal₁ i)))
      (fun i ↦ pinvEllipsoidResidualSeries S (Dcal₁ i)) = 0 := by
  obtain ⟨_, hOpt⟩ :=
    exists_isMilpOptimal_oscpFastAlgo p₁ hp₁ hpn₁
      (fun i ↦ pinvEllipsoidResidualSeries S (Dcal₁ i))
  exact oscpSeriesQuantile_eq_zero_of_isMilpOptimal hp₁ hpn₁ hOpt

/-- Empirical average-radius minimization for unregularized SVD-pseudoinverse `OSCP-Ell`: for
any per-step matrices `S` (in particular, any positive-semidefinite covariance matrices, even
singular or rank-deficient), `oscpFastAlgo` yields an empirical region on $D_{\mathrm{cal}, 1}$
whose `averageRadius` is the least among all inductive conformal predictors `icpRegion` on
$D_{\mathrm{cal}, 1}$ of decoupled `pinvEllipsoidNorm (S t)` ball shape. -/
theorem isLeast_averageRadius_empirical_oscpEll_pinv {n₁ T d : ℕ} [NeZero T]
    {ε : ℝ} (hε : ε < 1) (hp₁ : conformalRank ε n₁ ≤ n₁)
    (S : Fin T → Matrix (Fin d) (Fin d) ℝ) (Dcal₁ : Fin n₁ → Fin T → Fin d → ℝ) :
    let p₁ := conformalRank ε n₁
    let rStar := oscpFastAlgo p₁ (one_le_conformalRank hε) hp₁
      (fun i ↦ pinvEllipsoidResidualSeries S (Dcal₁ i))
    IsLeast
      {avg : ℝ | ∃ (A : (Fin T → Fin d → ℝ) → ℝ) (r : Fin T → ℝ),
        (∀ hatY : Fin T → Fin d → ℝ, icpRegion ε A Dcal₁ hatY =
          decoupledRegion fun t ↦ {y | pinvEllipsoidNorm (S t) (y - hatY t) ≤ r t}) ∧
        avg = averageRadius r}
      (averageRadius rStar) := by
  classical
  dsimp only
  let p₁ := conformalRank ε n₁
  let e : Fin n₁ → Fin T → ℝ := fun i ↦ pinvEllipsoidResidualSeries S (Dcal₁ i)
  let rStar := oscpFastAlgo p₁ (one_le_conformalRank hε) hp₁ e
  have hq : oscpSeriesQuantile p₁ (one_le_conformalRank hε) hp₁ rStar e = 0 :=
    oscpEll_pinv_empirical_quantile_eq_zero p₁ (one_le_conformalRank hε) hp₁ S Dcal₁
  refine ⟨⟨oscpEllPinvScore S rStar, rStar, fun hatY ↦ ?_, rfl⟩, ?_⟩
  · rw [← oscpEllPinvRegion_eq_icpRegion hε hp₁ S rStar Dcal₁ hatY, oscpEllPinvRegion_def]
    congr 1
    funext t
    rw [oscpEllPinvStepRegion_def, oscpSeriesCalibratedRadii_apply, hq, zero_add]
  · rintro _ ⟨A, r, hA_eq, rfl⟩
    obtain ⟨bStar, hOpt⟩ := exists_isMilpOptimal_oscpFastAlgo p₁ (one_le_conformalRank hε) hp₁ e
    have hcal : Dcal₁ = fun j ↦ residualSeq (Dcal₁ j) (0 : Fin T → Fin d → ℝ) := by
      ext j t k
      simp
    have hcard_icp := card_cal_mem_icpRegion_ge hε hp₁ A Dcal₁ (fun _ ↦ 0)
    have hfilter_eq :
        (Finset.univ.filter fun i : Fin n₁ ↦
          Dcal₁ i ∈ icpRegion ε A (fun j ↦ residualSeq (Dcal₁ j) 0) 0) =
          Finset.univ.filter fun i : Fin n₁ ↦ ∀ t : Fin T, e i t ≤ r t := by
      ext i
      rw [← hcal, hA_eq 0]
      simp [e]
    have hcard' : p₁ ≤ (Finset.univ.filter fun i : Fin n₁ ↦ ∀ t : Fin T, e i t ≤ r t).card := by
      simpa only [Finset.filter_congr_decidable, ← hfilter_eq] using hcard_icp
    obtain ⟨b, hb⟩ := (exists_isMilpFeasible_iff_card_ge e p₁ r).mpr hcard'
    exact averageRadius_le_iff_milpObjective_le.mpr ((isMilpOptimal_iff.mp hOpt).2 r b hb)

end UnregularizedOscpEll

/-! ### 4. Concrete Rank-Deficient $2 \times 2$ Singular Covariance Benchmark -/

section SingularBenchmark2x2

/-- Rank-deficient positive-semidefinite $2 \times 2$ covariance matrix
$S = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ arising from collinear calibration residuals. -/
def singularCov2x2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]

/-- `singularCov2x2` is positive semidefinite and strictly singular ($\det = 0$, not positive
definite). -/
theorem posSemidef_and_singular_singularCov2x2 :
    singularCov2x2.PosSemidef ∧ singularCov2x2.det = 0 ∧ ¬ singularCov2x2.PosDef := by
  have hpsd : singularCov2x2.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · have hquad : star x ⬝ᵥ (singularCov2x2 *ᵥ x) = (x 0 + x 1) ^ 2 := by
        simp [singularCov2x2, dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [hquad]; positivity
  have hdet : singularCov2x2.det = 0 := by
    simp [singularCov2x2, Matrix.det_fin_two]
  refine ⟨hpsd, hdet, fun hpd ↦ ?_⟩
  linarith [hpd.det_pos]

/-- Explicit Moore-Penrose pseudoinverse
$S^+ = \frac{1}{4} \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ of `singularCov2x2`. -/
theorem singularCov2x2_pinv :
    singularCov2x2.pinv =
      Matrix.of ![![(1 : ℝ) / 4, (1 : ℝ) / 4], ![(1 : ℝ) / 4, (1 : ℝ) / 4]] := by
  let G : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(1 : ℝ) / 4, (1 : ℝ) / 4], ![(1 : ℝ) / 4, (1 : ℝ) / 4]]
  have h1 : singularCov2x2 * G * singularCov2x2 = singularCov2x2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [singularCov2x2, G, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h2 : G * singularCov2x2 * G = G := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [singularCov2x2, G, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have h3 : (singularCov2x2 * G).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [singularCov2x2, G, Matrix.mul_apply, Fin.sum_univ_two]
  have h4 : (G * singularCov2x2).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [singularCov2x2, G, Matrix.mul_apply, Fin.sum_univ_two]
  exact (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨h1, h2, h3, h4⟩).symm

/-- On the rank-deficient covariance `singularCov2x2`, `pinvEllipsoidNorm` assigns unit seminorm
along the range direction $(1, 1)^\top$ and vanishes on the nullspace direction $(1, -1)^\top$. -/
theorem pinvEllipsoidNorm_singularCov2x2_benchmark :
    pinvEllipsoidNorm singularCov2x2 ![1, 1] = 1 ∧
      pinvEllipsoidNorm singularCov2x2 ![1, -1] = 0 := by
  constructor
  · rw [pinvEllipsoidNorm_def, singularCov2x2_pinv]
    have hq : (![(1 : ℝ), 1] ⬝ᵥ
        (Matrix.of ![![(1 : ℝ) / 4, (1 : ℝ) / 4], ![(1 : ℝ) / 4, (1 : ℝ) / 4]] *ᵥ ![1, 1])) =
          1 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]; norm_num
    rw [hq, Real.sqrt_one]
  · rw [pinvEllipsoidNorm_def, singularCov2x2_pinv]
    have hq : (![(1 : ℝ), -1] ⬝ᵥ
        (Matrix.of ![![(1 : ℝ) / 4, (1 : ℝ) / 4], ![(1 : ℝ) / 4, (1 : ℝ) / 4]] *ᵥ ![1, -1])) =
          0 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
    rw [hq, Real.sqrt_zero]

end SingularBenchmark2x2

end Papers.arxiv_2511_02103
