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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import PaperLib.Statistics.Multivariate.MahalanobisCalibration

import Mathlib.Algebra.Order.Star.Real

/-!
# Ellipsoid Norms, Normed Space Carrier, and Regularized Empirical Covariance

This module formalizes under standard Lean axioms the Mahalanobis / ellipsoid norm, its normed
inner-product space carrier, canonical bridges to `ProbabilityTheory.mahalanobisForm` and
`ProbabilityTheory.mahalanobisDist`, uncentered and centered empirical covariance estimators built
on `TauCeti.sampleSecondMoment` and `TauCeti.finiteMean` with ridge regularization, and a
non-diagonal $2 \times 2$ positive-definite benchmark from Boyu Pang and Kostas Margellos,
*"Efficient Quantification of Time-Series Prediction Error: Optimal Selection Conformal Prediction"*
(`arXiv:2511.02103`):

1. **Mahalanobis / ellipsoid norm and `PaperLib` bridges**: `ellipsoidNorm S v` computes
   $\sqrt{v^\top S^{-1} v}$ on $\mathbb{R}^d$ and agrees unconditionally with
   $\sqrt{\mathrm{mahalanobisForm}(S, \mathrm{toLp}_2(v))}$ and, on coordinate differences, with
   `ProbabilityTheory.mahalanobisDist`.
2. **Normed vector space carrier `EllipsoidVec S`**: tagged vector space carrier on $\mathbb{R}^d$
   with `Nontrivial` (when `[NeZero d]`) and `NormedAddCommGroup`, `InnerProductSpace`,
   `NormedSpace`, `FiniteDimensional`, `MeasurableSpace`, and `BorelSpace` instances whenever
   `[Fact S.PosDef]` holds.
3. **Uncentered and centered regularized empirical covariance**: on $n_1$ calibration residuals in
   $\mathbb{R}^d$ with ridge parameter $\delta > 0$, `TauCeti.sampleSecondMoment` and
   `empiricalSampleCov` (centered by `TauCeti.finiteMean`) are positive semidefinite while
   `empiricalRegCov` and `empiricalCenteredRegCov` are strictly positive definite, continuous, and
   induce jointly Borel-measurable data-adaptive ellipsoid norms.
4. **Anisotropic $2 \times 2$ SPD benchmark**: explicit evaluation on `benchmarkCov2x2`
   ($S = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$) witnessing non-diagonality and strict
   anisotropy between correlated and anti-correlated directions of equal Euclidean norm.

## Main declarations

* `Papers.arxiv_2511_02103.ellipsoidNorm`,
  `Papers.arxiv_2511_02103.ellipsoidNorm_eq_sqrt_mahalanobisForm`,
  `Papers.arxiv_2511_02103.ellipsoidNorm_sq_eq_mahalanobisForm`,
  `Papers.arxiv_2511_02103.ellipsoidNorm_sub_eq_mahalanobisDist`,
  `Papers.arxiv_2511_02103.EllipsoidVec`, `Papers.arxiv_2511_02103.instNontrivialEllipsoidVec`
* `Papers.arxiv_2511_02103.empiricalRegCov`, `Papers.arxiv_2511_02103.empiricalSampleCov`,
  `Papers.arxiv_2511_02103.empiricalCenteredRegCov`,
  `Papers.arxiv_2511_02103.measurable_ellipsoidNorm_empiricalRegCov`,
  `Papers.arxiv_2511_02103.measurable_ellipsoidNorm_empiricalCenteredRegCov`,
  `Papers.arxiv_2511_02103.benchmarkCov2x2`,
  `Papers.arxiv_2511_02103.ellipsoidNorm_benchmarkCov2x2_anisotropic`

## Source correspondence

* Normed residual series and ellipsoid-norm shapes (Section III-B):
  `ellipsoidNorm`, `EllipsoidVec`, `norm_ellipsoidVec`, `mem_closedBall_ellipsoidVec_iff`.
* Construction of the ellipsoid norm and empirical covariance estimation on $D_{\mathrm{cal}, 1}$
  (Appendix D-D, `ArXiv_version.tex:1094–1103`): `ellipsoidNorm`,
  `ellipsoidNorm_eq_sqrt_mahalanobisForm`, `ellipsoidNorm_sub_eq_mahalanobisDist`,
  `empiricalRegCov`, `empiricalSampleCov`, `empiricalCenteredRegCov`, `posDef_empiricalRegCov`,
  `posDef_empiricalCenteredRegCov`, `measurable_ellipsoidNorm_empiricalRegCov`,
  `measurable_ellipsoidNorm_empiricalCenteredRegCov`.

## Formalization notes

None. In Appendix D-D, empirical sample covariance matrices estimated from small $n_1$ calibration
splits may be rank-deficient (addressed numerically via SVD pseudo-inverses, formalized directly in
`Papers.arxiv_2511_02103.PinvEllipsoid`); `empiricalRegCov` and `empiricalCenteredRegCov`
formalize positive-definite ridge regularization $\hat{\Sigma} + \delta I_d$ ($\delta > 0$) under
both uncentered and mean-centered sample covariance conventions.
-/

public section

namespace Papers.arxiv_2511_02103

open Matrix MeasureTheory
open scoped RealInnerProductSpace

/-! ### 1. Positive-Definite Matrix Inverse, Ellipsoid Norm, and Mahalanobis Bridges -/

section EllipsoidNorm

/-- The inverse of a real positive-definite $d \times d$ matrix is positive definite. -/
theorem posDef_inv_of_posDef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    (S⁻¹).PosDef := hS.inv

/-- The Mahalanobis / ellipsoid norm $\sqrt{v^\top S^{-1} v}$ on $\mathbb{R}^d$ associated with a
$d \times d$ covariance matrix `S`. -/
noncomputable def ellipsoidNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ (S⁻¹ *ᵥ v))

theorem ellipsoidNorm_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    ellipsoidNorm S v = Real.sqrt (v ⬝ᵥ (S⁻¹ *ᵥ v)) := by rfl
theorem ellipsoidNorm_nonneg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    0 ≤ ellipsoidNorm S v := by rw [ellipsoidNorm_def]; exact Real.sqrt_nonneg _
@[simp, grind =] theorem ellipsoidNorm_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    ellipsoidNorm S 0 = 0 := by simp [ellipsoidNorm]
@[simp, grind =] theorem ellipsoidNorm_neg {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : ellipsoidNorm S (-v) = ellipsoidNorm S v := by
  simp [ellipsoidNorm, mulVec_neg]
theorem ellipsoidNorm_sub_rev {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    ellipsoidNorm S (u - v) = ellipsoidNorm S (v - u) := by rw [← neg_sub, ellipsoidNorm_neg]

/-- Absolute homogeneity of `ellipsoidNorm` under scalar multiplication. -/
theorem ellipsoidNorm_smul {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (v : Fin d → ℝ) :
    ellipsoidNorm S (c • v) = |c| * ellipsoidNorm S v := by
  have hquad : (c • v) ⬝ᵥ (S⁻¹ *ᵥ (c • v)) = c ^ 2 * (v ⬝ᵥ (S⁻¹ *ᵥ v)) := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [ellipsoidNorm, ellipsoidNorm, hquad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem dotProduct_inv_mulVec_nonneg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ (S⁻¹ *ᵥ v) := by
  simpa using hS.inv.dotProduct_mulVec_nonneg v

private theorem dotProduct_inv_mulVec_pos {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (S⁻¹ *ᵥ v) := by
  simpa using hS.inv.dotProduct_mulVec_pos hv

/-- Squaring `ellipsoidNorm S v` recovers $v^\top S^{-1} v$ when `S` is positive semidefinite. -/
theorem ellipsoidNorm_sq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (v : Fin d → ℝ) : ellipsoidNorm S v ^ 2 = v ⬝ᵥ (S⁻¹ *ᵥ v) := by
  rw [ellipsoidNorm_def]; exact Real.sq_sqrt (dotProduct_inv_mulVec_nonneg hS v)

/-- For positive-definite `S`, `ellipsoidNorm S v = 0` holds if and only if `v = 0`. -/
theorem ellipsoidNorm_eq_zero_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (v : Fin d → ℝ) : ellipsoidNorm S v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv ↦ by simp [hv]⟩
  by_contra hv
  have hpos : 0 < ellipsoidNorm S v :=
    (ellipsoidNorm_def S v).symm ▸ Real.sqrt_pos.mpr (dotProduct_inv_mulVec_pos hS hv)
  linarith

/-- For positive-definite `S`, `ellipsoidNorm S v` is strictly positive iff `v ≠ 0`. -/
theorem ellipsoidNorm_pos_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (v : Fin d → ℝ) : 0 < ellipsoidNorm S v ↔ v ≠ 0 := by
  refine ⟨fun h hv ↦ by simp [hv] at h, fun hv ↦ ?_⟩
  exact lt_of_le_of_ne (ellipsoidNorm_nonneg S v)
    (Ne.symm ((ellipsoidNorm_eq_zero_iff hS v).not.mpr hv))

/-- When $S = I_d$, `ellipsoidNorm` coincides with the standard Euclidean $\ell_2$ norm. -/
theorem ellipsoidNorm_one_eq_euclideanNorm {d : ℕ} (v : Fin d → ℝ) :
    ellipsoidNorm (1 : Matrix (Fin d) (Fin d) ℝ) v =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ := by
  have hinv : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
  rw [ellipsoidNorm, hinv, one_mulVec, EuclideanSpace.norm_eq]; congr 1; simp [dotProduct, sq]

/-- On `EuclideanSpace ℝ (Fin d)`, `ProbabilityTheory.mahalanobisForm` agrees unconditionally
with the coordinate quadratic form $v^\top S^{-1} v$. -/
theorem mahalanobisForm_toLp_eq_dotProduct {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    ProbabilityTheory.mahalanobisForm S (WithLp.toLp 2 v) = v ⬝ᵥ (S⁻¹ *ᵥ v) := by
  rw [ProbabilityTheory.mahalanobisForm_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, mul_comm]

/-- `ellipsoidNorm S v` coincides with the square root of `ProbabilityTheory.mahalanobisForm`
applied to `WithLp.toLp 2 v` for every $d \times d$ matrix `S`. -/
theorem ellipsoidNorm_eq_sqrt_mahalanobisForm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    ellipsoidNorm S v = √(ProbabilityTheory.mahalanobisForm S (WithLp.toLp 2 v)) := by
  rw [ellipsoidNorm_def, mahalanobisForm_toLp_eq_dotProduct]

/-- For positive-semidefinite `S`, the squared ellipsoid norm equals
`ProbabilityTheory.mahalanobisForm`. -/
theorem ellipsoidNorm_sq_eq_mahalanobisForm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (v : Fin d → ℝ) :
    ellipsoidNorm S v ^ 2 = ProbabilityTheory.mahalanobisForm S (WithLp.toLp 2 v) := by
  rw [ellipsoidNorm_sq hS, mahalanobisForm_toLp_eq_dotProduct]

/-- `ellipsoidNorm S (x - y)` coincides with `ProbabilityTheory.mahalanobisDist` between
`WithLp.toLp 2 y` and `WithLp.toLp 2 x` for every $d \times d$ matrix `S`. -/
theorem ellipsoidNorm_sub_eq_mahalanobisDist {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : Fin d → ℝ) : ellipsoidNorm S (x - y) =
      ProbabilityTheory.mahalanobisDist S (WithLp.toLp 2 y) (WithLp.toLp 2 x) := by
  rw [ProbabilityTheory.mahalanobisDist_def, ← WithLp.toLp_sub,
    ellipsoidNorm_eq_sqrt_mahalanobisForm]

/-- Continuity of `ellipsoidNorm S` for any $d \times d$ real matrix `S`. -/
@[continuity, fun_prop] theorem continuous_ellipsoidNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (ellipsoidNorm S) := by
  unfold ellipsoidNorm
  exact Real.continuous_sqrt.comp
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))

/-- Borel measurability of `ellipsoidNorm S` for any $d \times d$ real matrix `S`. -/
@[fun_prop] theorem measurable_ellipsoidNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (ellipsoidNorm S) := (continuous_ellipsoidNorm S).measurable

end EllipsoidNorm

/-! ### 2. Normed Vector Space Carrier `EllipsoidVec S` -/

section EllipsoidVec

/-- Coordinate vector in $\mathbb{R}^d$ tagged with a $d \times d$ covariance matrix `S`,
providing a canonical `NormedAddCommGroup` and `InnerProductSpace ℝ` carrier for the Mahalanobis
norm $\|x\| = \sqrt{x^\top S^{-1} x}$ when `[Fact S.PosDef]` holds. -/
@[ext]
structure EllipsoidVec {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) where
  /-- Construct an `EllipsoidVec S` from its coordinate vector in `Fin d → ℝ`. -/
  ofVec ::
  /-- Underlying coordinate vector in `Fin d → ℝ`. -/
  toVec : Fin d → ℝ

@[simp] theorem EllipsoidVec.toVec_ofVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (v : Fin d → ℝ) :
    (EllipsoidVec.ofVec (S := S) v).toVec = v := by rfl
@[simp] theorem EllipsoidVec.ofVec_toVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (x : EllipsoidVec S) : EllipsoidVec.ofVec x.toVec = x := by rfl

/-- Canonical equivalence between `EllipsoidVec S` and `Fin d → ℝ`. -/
def ellipsoidVecEquiv {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    EllipsoidVec S ≃ (Fin d → ℝ) where
  toFun := EllipsoidVec.toVec; invFun := EllipsoidVec.ofVec
  left_inv _ := rfl; right_inv _ := rfl

@[simp, grind =] theorem ellipsoidVecEquiv_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EllipsoidVec S) : ellipsoidVecEquiv S x = x.toVec := by rfl
@[simp, grind =] theorem ellipsoidVecEquiv_symm_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : (ellipsoidVecEquiv S).symm v = EllipsoidVec.ofVec v := by rfl

/-- Whenever the ambient dimension `d` is nonzero, `EllipsoidVec S` is nontrivial. -/
instance instNontrivialEllipsoidVec {d : ℕ} [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ} :
    Nontrivial (EllipsoidVec S) := by exact (ellipsoidVecEquiv S).nontrivial

/-- Coordinatewise additive commutative group structure on `EllipsoidVec S`. -/
instance instAddCommGroupEllipsoidVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} :
    AddCommGroup (EllipsoidVec S) where
  zero := ⟨0⟩; add x y := ⟨x.toVec + y.toVec⟩; neg x := ⟨-x.toVec⟩
  sub x y := ⟨x.toVec - y.toVec⟩; nsmul n x := ⟨n • x.toVec⟩; zsmul z x := ⟨z • x.toVec⟩
  add_assoc _ _ _ := EllipsoidVec.ext <| add_assoc _ _ _
  zero_add _ := EllipsoidVec.ext <| zero_add _; add_zero _ := EllipsoidVec.ext <| add_zero _
  nsmul_zero _ := EllipsoidVec.ext <| zero_smul ℕ _
  nsmul_succ n x := EllipsoidVec.ext <| succ_nsmul x.toVec n
  sub_eq_add_neg _ _ := EllipsoidVec.ext <| sub_eq_add_neg _ _
  zsmul_zero' _ := EllipsoidVec.ext <| zero_smul ℤ _
  zsmul_succ' n x := EllipsoidVec.ext <| SubNegMonoid.zsmul_succ' n x.toVec
  zsmul_neg' n x := EllipsoidVec.ext <| SubNegMonoid.zsmul_neg' n x.toVec
  neg_add_cancel _ := EllipsoidVec.ext <| neg_add_cancel _
  add_comm _ _ := EllipsoidVec.ext <| add_comm _ _

@[simp, grind =] theorem EllipsoidVec.toVec_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} :
    (0 : EllipsoidVec S).toVec = 0 := by rfl
@[simp, grind =] theorem EllipsoidVec.toVec_add {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (x y : EllipsoidVec S) : (x + y).toVec = x.toVec + y.toVec := by rfl
@[simp, grind =] theorem EllipsoidVec.toVec_neg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (x : EllipsoidVec S) : (-x).toVec = -x.toVec := by rfl
@[simp, grind =] theorem EllipsoidVec.toVec_sub {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (x y : EllipsoidVec S) : (x - y).toVec = x.toVec - y.toVec := by rfl
@[simp, grind =] theorem EllipsoidVec.ofVec_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} :
    EllipsoidVec.ofVec (S := S) 0 = 0 := by rfl
@[simp, grind =] theorem EllipsoidVec.ofVec_add {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (u v : Fin d → ℝ) :
    EllipsoidVec.ofVec (S := S) (u + v) = EllipsoidVec.ofVec u + EllipsoidVec.ofVec v := by rfl
@[simp, grind =] theorem EllipsoidVec.ofVec_neg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (v : Fin d → ℝ) : EllipsoidVec.ofVec (S := S) (-v) = -EllipsoidVec.ofVec v := by rfl
@[simp, grind =] theorem EllipsoidVec.ofVec_sub {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (u v : Fin d → ℝ) :
    EllipsoidVec.ofVec (S := S) (u - v) = EllipsoidVec.ofVec u - EllipsoidVec.ofVec v := by rfl

/-- Coordinatewise real vector space structure on `EllipsoidVec S`. -/
instance instModuleRealEllipsoidVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} :
    Module ℝ (EllipsoidVec S) where
  smul c x := ⟨c • x.toVec⟩; one_smul _ := EllipsoidVec.ext <| one_smul ℝ _
  mul_smul _ _ _ := EllipsoidVec.ext <| mul_smul _ _ _
  smul_zero _ := EllipsoidVec.ext <| smul_zero _; zero_smul _ := EllipsoidVec.ext <| zero_smul ℝ _
  smul_add _ _ _ := EllipsoidVec.ext <| smul_add _ _ _
  add_smul _ _ _ := EllipsoidVec.ext <| add_smul _ _ _

@[simp, grind =] theorem EllipsoidVec.toVec_smul {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (c : ℝ) (x : EllipsoidVec S) : (c • x).toVec = c • x.toVec := by rfl
@[simp, grind =] theorem EllipsoidVec.ofVec_smul {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (c : ℝ) (v : Fin d → ℝ) :
    EllipsoidVec.ofVec (S := S) (c • v) = c • EllipsoidVec.ofVec v := by rfl

/-- Canonical `ℝ`-linear equivalence between `EllipsoidVec S` and `Fin d → ℝ`. -/
def ellipsoidVecLinearEquiv {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    EllipsoidVec S ≃ₗ[ℝ] (Fin d → ℝ) where
  __ := ellipsoidVecEquiv S
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem ellipsoidVecLinearEquiv_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EllipsoidVec S) : ellipsoidVecLinearEquiv S x = x.toVec := by rfl
@[simp, grind =] theorem ellipsoidVecLinearEquiv_symm_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : (ellipsoidVecLinearEquiv S).symm v = EllipsoidVec.ofVec v := by rfl

/-- `EllipsoidVec S` is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensionalEllipsoidVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} :
    FiniteDimensional ℝ (EllipsoidVec S) :=
  Module.Finite.equiv (ellipsoidVecLinearEquiv S).symm

/-- Bilinear pairing $\langle x, y \rangle_{S^{-1}} = x^\top S^{-1} y$ on `EllipsoidVec S`. -/
noncomputable instance instInnerEllipsoidVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} :
    Inner ℝ (EllipsoidVec S) := ⟨fun x y ↦ x.toVec ⬝ᵥ (S⁻¹ *ᵥ y.toVec)⟩

/-- Explicit coordinate formula for the inner product on `EllipsoidVec S`. -/
theorem inner_ellipsoidVec_def {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (x y : EllipsoidVec S) :
    ⟪x, y⟫ = x.toVec ⬝ᵥ (S⁻¹ *ᵥ y.toVec) := by rfl

/-- `InnerProductSpace.Core` witness for the $\mathbb{R}$-inner product $x^\top S^{-1} y$ on
`EllipsoidVec S` when `[Fact S.PosDef]` holds. -/
@[instance_reducible]
noncomputable def ellipsoidVecCore {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    [hS : Fact S.PosDef] : InnerProductSpace.Core ℝ (EllipsoidVec S) where
  toInner := instInnerEllipsoidVec
  conj_inner_symm x y := by
    have hsymm : (S⁻¹).IsSymm := isHermitian_iff_isSymm.mp hS.out.inv.isHermitian
    change y.toVec ⬝ᵥ (S⁻¹ *ᵥ x.toVec) = x.toVec ⬝ᵥ (S⁻¹ *ᵥ y.toVec)
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
  re_inner_nonneg x := dotProduct_inv_mulVec_nonneg hS.out.posSemidef x.toVec
  definite x hx := by
    ext j
    have hzero : x.toVec = 0 := by
      by_contra hne; exact (dotProduct_inv_mulVec_pos hS.out hne).ne' hx
    simp [hzero]
  add_left x y z := add_dotProduct x.toVec y.toVec (S⁻¹ *ᵥ z.toVec)
  smul_left x y r := by
    change (r • x.toVec) ⬝ᵥ (S⁻¹ *ᵥ y.toVec) = starRingEnd ℝ r * (x.toVec ⬝ᵥ (S⁻¹ *ᵥ y.toVec))
    rw [smul_dotProduct, smul_eq_mul, starRingEnd_apply, star_trivial]

/-- Normed additive commutative group structure on `EllipsoidVec S` induced by $S^{-1}$. -/
noncomputable instance instNormedAddCommGroupEllipsoidVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    [Fact S.PosDef] : NormedAddCommGroup (EllipsoidVec S) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (EllipsoidVec S) _ _ _ (ellipsoidVecCore (S := S))

/-- Real inner product space structure on `EllipsoidVec S` induced by $S^{-1}$. -/
noncomputable instance instInnerProductSpaceEllipsoidVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    [Fact S.PosDef] : InnerProductSpace ℝ (EllipsoidVec S) :=
  InnerProductSpace.ofCore (ellipsoidVecCore (S := S)).toCore

/-- Real normed space structure on `EllipsoidVec S` induced by $S^{-1}$. -/
noncomputable abbrev instNormedSpaceRealEllipsoidVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    [Fact S.PosDef] : NormedSpace ℝ (EllipsoidVec S) := InnerProductSpace.toNormedSpace

/-- Borel measurable space on `EllipsoidVec S` induced by its Mahalanobis norm topology. -/
noncomputable instance instMeasurableSpaceEllipsoidVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    [Fact S.PosDef] : MeasurableSpace (EllipsoidVec S) := borel (EllipsoidVec S)

/-- `EllipsoidVec S` is a Borel measurable space under its Mahalanobis norm topology. -/
instance instBorelSpaceEllipsoidVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    [Fact S.PosDef] : BorelSpace (EllipsoidVec S) := ⟨rfl⟩

/-- The norm on `EllipsoidVec S` coincides with `ellipsoidNorm S` on `x.toVec`. -/
@[simp, grind =] theorem norm_ellipsoidVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} [Fact S.PosDef]
    (x : EllipsoidVec S) : ‖x‖ = ellipsoidNorm S x.toVec := by rfl

/-- Metric distance on `EllipsoidVec S` equals `ellipsoidNorm S` on the coordinate difference. -/
theorem dist_ellipsoidVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} [Fact S.PosDef]
    (x y : EllipsoidVec S) : dist x y = ellipsoidNorm S (x.toVec - y.toVec) := by
  rw [dist_eq_norm, norm_ellipsoidVec, EllipsoidVec.toVec_sub]

/-- Membership in a closed ball of `EllipsoidVec S` is equivalent to the ellipsoid-norm bound
$\sqrt{(x - c)^\top S^{-1} (x - c)} \le r$. -/
@[grind =] theorem mem_closedBall_ellipsoidVec_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    [Fact S.PosDef] (c x : EllipsoidVec S) (r : ℝ) :
    x ∈ Metric.closedBall c r ↔ ellipsoidNorm S (x.toVec - c.toVec) ≤ r := by
  rw [Metric.mem_closedBall, dist_ellipsoidVec]

/-- Triangle inequality for `ellipsoidNorm S` when `S` is positive definite. -/
theorem ellipsoidNorm_add_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (u v : Fin d → ℝ) :
    ellipsoidNorm S (u + v) ≤ ellipsoidNorm S u + ellipsoidNorm S v := by
  let _ : Fact S.PosDef := ⟨hS⟩
  simpa [norm_ellipsoidVec] using
    norm_add_le (EllipsoidVec.ofVec (S := S) u) (EllipsoidVec.ofVec (S := S) v)

/-- Continuous `ℝ`-linear equivalence between `EllipsoidVec S` and `Fin d → ℝ` for
positive-definite `S`. -/
noncomputable def ellipsoidVecContinuousLinearEquiv {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    [Fact S.PosDef] : EllipsoidVec S ≃L[ℝ] (Fin d → ℝ) :=
  (ellipsoidVecLinearEquiv S).toContinuousLinearEquiv

@[simp, grind =] theorem ellipsoidVecContinuousLinearEquiv_apply {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) [Fact S.PosDef] (x : EllipsoidVec S) :
    ellipsoidVecContinuousLinearEquiv S x = x.toVec := by rfl
@[simp, grind =] theorem ellipsoidVecContinuousLinearEquiv_symm_apply {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) [Fact S.PosDef] (v : Fin d → ℝ) :
    (ellipsoidVecContinuousLinearEquiv S).symm v = EllipsoidVec.ofVec v := by rfl

/-- Measurable equivalence between `EllipsoidVec S` and `Fin d → ℝ` for positive-definite `S`. -/
noncomputable def ellipsoidVecMeasurableEquiv {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    [Fact S.PosDef] : EllipsoidVec S ≃ᵐ (Fin d → ℝ) :=
  (ellipsoidVecContinuousLinearEquiv S).toHomeomorph.toMeasurableEquiv

@[simp, grind =] theorem ellipsoidVecMeasurableEquiv_apply {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) [Fact S.PosDef] (x : EllipsoidVec S) :
    ellipsoidVecMeasurableEquiv S x = x.toVec := by rfl
@[simp, grind =] theorem ellipsoidVecMeasurableEquiv_symm_apply {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) [Fact S.PosDef] (v : Fin d → ℝ) :
    (ellipsoidVecMeasurableEquiv S).symm v = EllipsoidVec.ofVec v := by rfl

/-- Continuity of `EllipsoidVec.toVec` for positive-definite `S`. -/
@[continuity, fun_prop] theorem continuous_ellipsoidVec_toVec {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} [Fact S.PosDef] :
    Continuous (EllipsoidVec.toVec (S := S)) := by
  change Continuous ⇑(ellipsoidVecContinuousLinearEquiv S)
  exact (ellipsoidVecContinuousLinearEquiv S).continuous

/-- Continuity of `EllipsoidVec.ofVec` for positive-definite `S`. -/
@[continuity, fun_prop] theorem continuous_ellipsoidVec_ofVec {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} [Fact S.PosDef] :
    Continuous (EllipsoidVec.ofVec (S := S)) := by
  change Continuous ⇑(ellipsoidVecContinuousLinearEquiv S).symm
  exact (ellipsoidVecContinuousLinearEquiv S).symm.continuous

/-- Borel measurability of `EllipsoidVec.toVec` for positive-definite `S`. -/
@[fun_prop] theorem measurable_ellipsoidVec_toVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    [Fact S.PosDef] : Measurable (EllipsoidVec.toVec (S := S)) :=
  continuous_ellipsoidVec_toVec.measurable

/-- Borel measurability of `EllipsoidVec.ofVec` for positive-definite `S`. -/
@[fun_prop] theorem measurable_ellipsoidVec_ofVec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    [Fact S.PosDef] : Measurable (EllipsoidVec.ofVec (S := S)) :=
  continuous_ellipsoidVec_ofVec.measurable

end EllipsoidVec

/-! ### 3. Uncentered and Centered Empirical Regularized Covariance Estimation -/

section EmpiricalCovariance

private theorem continuous_finiteMean {n₁ : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] :
    Continuous (TauCeti.finiteMean ℝ (ι := Fin n₁) (E := E)) := by
  have heq : TauCeti.finiteMean ℝ (ι := Fin n₁) (E := E) =
      fun z ↦ (Fintype.card (Fin n₁) : ℝ)⁻¹ • ∑ i : Fin n₁, z i := by
    ext z; exact TauCeti.finiteMean_eq_inv_smul_sum z
  rw [heq]
  exact (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i).const_smul _

private theorem continuous_sampleSecondMoment {n₁ d : ℕ} :
    Continuous (TauCeti.sampleSecondMoment (ι := Fin n₁) (n := Fin d) (𝕜 := ℝ)) := by
  have heq : TauCeti.sampleSecondMoment (ι := Fin n₁) (n := Fin d) (𝕜 := ℝ) =
      fun v ↦ TauCeti.finiteMean ℝ fun i : Fin n₁ ↦ Matrix.vecMulVec (v i) (star (v i)) := by
    ext v k l; rw [TauCeti.sampleSecondMoment_def]
  rw [heq]
  exact continuous_finiteMean.comp <| continuous_pi fun i ↦
    (continuous_apply i).matrix_vecMulVec (continuous_star.comp (continuous_apply i))

/-- Ridge-regularized uncentered empirical covariance matrix
$\hat{\Sigma}_\delta = \hat{\Sigma} + \delta I_d$ estimated from residuals on
$D_{\mathrm{cal}, 1}$ via `TauCeti.sampleSecondMoment`. -/
noncomputable def empiricalRegCov {n₁ d : ℕ} (δ : ℝ) (res : Fin n₁ → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.sampleSecondMoment res + δ • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional expansion of `empiricalRegCov` via `TauCeti.sampleSecondMoment`. -/
theorem empiricalRegCov_def {n₁ d : ℕ} (δ : ℝ) (res : Fin n₁ → Fin d → ℝ) :
    empiricalRegCov δ res =
      TauCeti.sampleSecondMoment res + δ • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- For any $\delta > 0$, `empiricalRegCov δ res` is strictly positive definite regardless of
sample size $n_1$ or residual rank. -/
theorem posDef_empiricalRegCov {n₁ d : ℕ} {δ : ℝ} (hδ : 0 < δ) (res : Fin n₁ → Fin d → ℝ) :
    (empiricalRegCov δ res).PosDef := by
  rw [empiricalRegCov_def]
  exact PosDef.posSemidef_add (TauCeti.posSemidef_sampleSecondMoment res) (PosDef.one.smul hδ)

/-- Typeclass wrapper supplying `Fact (empiricalRegCov δ res).PosDef` from `0 < δ`. -/
theorem fact_posDef_empiricalRegCov {n₁ d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (res : Fin n₁ → Fin d → ℝ) : Fact (empiricalRegCov δ res).PosDef :=
  ⟨posDef_empiricalRegCov hδ res⟩

/-- Continuity of `empiricalRegCov δ` in the calibration residual array. -/
@[continuity, fun_prop] theorem continuous_empiricalRegCov {n₁ d : ℕ} (δ : ℝ) :
    Continuous (empiricalRegCov (n₁ := n₁) (d := d) δ) := by
  unfold empiricalRegCov; exact continuous_sampleSecondMoment.add continuous_const

/-- Borel measurability of `empiricalRegCov δ` in the calibration residual array. -/
@[fun_prop] theorem measurable_empiricalRegCov {n₁ d : ℕ} (δ : ℝ) :
    Measurable (empiricalRegCov (n₁ := n₁) (d := d) δ) := (continuous_empiricalRegCov δ).measurable

/-- Continuity of the matrix inverse `(empiricalRegCov δ res)⁻¹` for $\delta > 0$. -/
@[continuity, fun_prop] theorem continuous_inv_empiricalRegCov {n₁ d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun res : Fin n₁ → Fin d → ℝ ↦ (empiricalRegCov δ res)⁻¹) := by
  have hcov : Continuous (empiricalRegCov (n₁ := n₁) (d := d) δ) := continuous_empiricalRegCov δ
  have hdet_ne : ∀ res : Fin n₁ → Fin d → ℝ, (empiricalRegCov δ res).det ≠ 0 :=
    fun res ↦ (posDef_empiricalRegCov hδ res).det_pos.ne'
  have eq_inv : (fun res : Fin n₁ → Fin d → ℝ ↦ (empiricalRegCov δ res)⁻¹) =
      fun res ↦ ((empiricalRegCov δ res).det)⁻¹ • (empiricalRegCov δ res).adjugate := by
    ext res i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [eq_inv]; exact (hcov.matrix_det.inv₀ hdet_ne).smul hcov.matrix_adjugate

/-- Joint continuity of `(res, v) ↦ ellipsoidNorm (empiricalRegCov δ res) v` for $\delta > 0$. -/
@[continuity, fun_prop]
theorem continuous_ellipsoidNorm_empiricalRegCov {n₁ d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun p : (Fin n₁ → Fin d → ℝ) × (Fin d → ℝ) ↦
      ellipsoidNorm (empiricalRegCov δ p.1) p.2) := by
  unfold ellipsoidNorm
  refine Real.continuous_sqrt.comp (continuous_snd.dotProduct ?_)
  exact ((continuous_inv_empiricalRegCov hδ).comp continuous_fst).matrix_mulVec continuous_snd

/-- Joint Borel measurability of `(res, v) ↦ ellipsoidNorm (empiricalRegCov δ res) v` for
$\delta > 0$, establishing measurability of data-adaptive OSCP-Ell nonconformity scores. -/
@[fun_prop] theorem measurable_ellipsoidNorm_empiricalRegCov {n₁ d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Measurable (fun p : (Fin n₁ → Fin d → ℝ) × (Fin d → ℝ) ↦
      ellipsoidNorm (empiricalRegCov δ p.1) p.2) :=
  (continuous_ellipsoidNorm_empiricalRegCov hδ).measurable

/-- Composition measurability helper for `ellipsoidNorm (empiricalRegCov δ (f ω)) (g ω)`. -/
theorem Measurable.ellipsoidNorm_empiricalRegCov {Ω : Type*} [MeasurableSpace Ω]
    {n₁ d : ℕ} {δ : ℝ} (hδ : 0 < δ) {f : Ω → Fin n₁ → Fin d → ℝ} {g : Ω → Fin d → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ ellipsoidNorm (empiricalRegCov δ (f ω)) (g ω)) :=
  (measurable_ellipsoidNorm_empiricalRegCov hδ).comp (hf.prodMk hg)

/-- Mean-centered empirical sample covariance matrix
$\frac{1}{n_1} \sum_{i=1}^{n_1} (e_i - \bar{e})(e_i - \bar{e})^\top$ on $D_{\mathrm{cal}, 1}$,
built on `TauCeti.sampleSecondMoment` and `TauCeti.finiteMean`. -/
noncomputable def empiricalSampleCov {n₁ d : ℕ} (res : Fin n₁ → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.sampleSecondMoment fun i ↦ res i - TauCeti.finiteMean ℝ res

/-- Definitional expansion of `empiricalSampleCov` via `TauCeti.sampleSecondMoment` and
`TauCeti.finiteMean`. -/
theorem empiricalSampleCov_def {n₁ d : ℕ} (res : Fin n₁ → Fin d → ℝ) :
    empiricalSampleCov res =
      TauCeti.sampleSecondMoment fun i ↦ res i - TauCeti.finiteMean ℝ res := by rfl

/-- On an empty sample (`n₁ = 0`), `empiricalSampleCov` evaluates to `0`. -/
@[simp, grind =] theorem empiricalSampleCov_zero_samples {d : ℕ} (res : Fin 0 → Fin d → ℝ) :
    empiricalSampleCov res = 0 := by
  rw [empiricalSampleCov_def, TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_of_isEmpty]

/-- The mean-centered empirical sample covariance matrix is always positive semidefinite. -/
theorem posSemidef_empiricalSampleCov {n₁ d : ℕ} (res : Fin n₁ → Fin d → ℝ) :
    (empiricalSampleCov res).PosSemidef := by
  rw [empiricalSampleCov_def]; exact TauCeti.posSemidef_sampleSecondMoment _

private theorem continuous_centeredResiduals {n₁ d : ℕ} :
    Continuous (fun res : Fin n₁ → Fin d → ℝ ↦
      fun i : Fin n₁ ↦ res i - TauCeti.finiteMean ℝ res) :=
  continuous_pi fun i ↦ (continuous_apply i).sub continuous_finiteMean

/-- Continuity of `empiricalSampleCov` in the calibration residual array. -/
@[continuity, fun_prop] theorem continuous_empiricalSampleCov {n₁ d : ℕ} :
    Continuous (empiricalSampleCov (n₁ := n₁) (d := d)) := by
  unfold empiricalSampleCov; exact continuous_sampleSecondMoment.comp continuous_centeredResiduals

/-- Borel measurability of `empiricalSampleCov` in the calibration residual array. -/
@[fun_prop] theorem measurable_empiricalSampleCov {n₁ d : ℕ} :
    Measurable (empiricalSampleCov (n₁ := n₁) (d := d)) := continuous_empiricalSampleCov.measurable

/-- Ridge-regularized mean-centered empirical covariance matrix
$\hat{\Sigma}_{\mathrm{cen}, \delta} = \hat{\Sigma}_{\mathrm{cen}} + \delta I_d$. -/
noncomputable def empiricalCenteredRegCov {n₁ d : ℕ} (δ : ℝ) (res : Fin n₁ → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  empiricalSampleCov res + δ • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional expansion of `empiricalCenteredRegCov`. -/
theorem empiricalCenteredRegCov_def {n₁ d : ℕ} (δ : ℝ) (res : Fin n₁ → Fin d → ℝ) :
    empiricalCenteredRegCov δ res =
      empiricalSampleCov res + δ • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- Reduction of `empiricalCenteredRegCov` to `empiricalRegCov` on centered residuals. -/
theorem empiricalCenteredRegCov_eq_empiricalRegCov {n₁ d : ℕ} (δ : ℝ)
    (res : Fin n₁ → Fin d → ℝ) : empiricalCenteredRegCov δ res =
      empiricalRegCov δ (fun i ↦ res i - TauCeti.finiteMean ℝ res) := by rfl

/-- For $\delta > 0$, `empiricalCenteredRegCov δ res` is strictly positive definite. -/
theorem posDef_empiricalCenteredRegCov {n₁ d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (res : Fin n₁ → Fin d → ℝ) : (empiricalCenteredRegCov δ res).PosDef := by
  rw [empiricalCenteredRegCov_eq_empiricalRegCov]; exact posDef_empiricalRegCov hδ _

/-- Typeclass wrapper supplying `Fact (empiricalCenteredRegCov δ res).PosDef` from `0 < δ`. -/
theorem fact_posDef_empiricalCenteredRegCov {n₁ d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (res : Fin n₁ → Fin d → ℝ) : Fact (empiricalCenteredRegCov δ res).PosDef :=
  ⟨posDef_empiricalCenteredRegCov hδ res⟩

/-- Continuity of `empiricalCenteredRegCov δ` in the calibration residual array. -/
@[continuity, fun_prop] theorem continuous_empiricalCenteredRegCov {n₁ d : ℕ} (δ : ℝ) :
    Continuous (empiricalCenteredRegCov (n₁ := n₁) (d := d) δ) := by
  change Continuous ((empiricalRegCov δ) ∘ fun res i ↦ res i - TauCeti.finiteMean ℝ res)
  exact (continuous_empiricalRegCov δ).comp continuous_centeredResiduals

/-- Borel measurability of `empiricalCenteredRegCov δ` in the calibration residual array. -/
@[fun_prop] theorem measurable_empiricalCenteredRegCov {n₁ d : ℕ} (δ : ℝ) :
    Measurable (empiricalCenteredRegCov (n₁ := n₁) (d := d) δ) :=
  (continuous_empiricalCenteredRegCov δ).measurable

/-- Joint continuity of `(res, v) ↦ ellipsoidNorm (empiricalCenteredRegCov δ res) v` for
$\delta > 0$. -/
@[continuity, fun_prop]
theorem continuous_ellipsoidNorm_empiricalCenteredRegCov {n₁ d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Continuous (fun p : (Fin n₁ → Fin d → ℝ) × (Fin d → ℝ) ↦
      ellipsoidNorm (empiricalCenteredRegCov δ p.1) p.2) := by
  change Continuous ((fun p : (Fin n₁ → Fin d → ℝ) × (Fin d → ℝ) ↦
    ellipsoidNorm (empiricalRegCov δ p.1) p.2) ∘
      Prod.map (fun res i ↦ res i - TauCeti.finiteMean ℝ res) id)
  exact (continuous_ellipsoidNorm_empiricalRegCov hδ).comp
    (continuous_centeredResiduals.prodMap continuous_id)

/-- Joint Borel measurability of `(res, v) ↦ ellipsoidNorm (empiricalCenteredRegCov δ res) v`
for $\delta > 0$. -/
@[fun_prop]
theorem measurable_ellipsoidNorm_empiricalCenteredRegCov {n₁ d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Measurable (fun p : (Fin n₁ → Fin d → ℝ) × (Fin d → ℝ) ↦
      ellipsoidNorm (empiricalCenteredRegCov δ p.1) p.2) :=
  (continuous_ellipsoidNorm_empiricalCenteredRegCov hδ).measurable

/-- Composition measurability helper for
`ellipsoidNorm (empiricalCenteredRegCov δ (f ω)) (g ω)`. -/
theorem Measurable.ellipsoidNorm_empiricalCenteredRegCov {Ω : Type*} [MeasurableSpace Ω]
    {n₁ d : ℕ} {δ : ℝ} (hδ : 0 < δ) {f : Ω → Fin n₁ → Fin d → ℝ} {g : Ω → Fin d → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ ellipsoidNorm (empiricalCenteredRegCov δ (f ω)) (g ω)) :=
  (measurable_ellipsoidNorm_empiricalCenteredRegCov hδ).comp (hf.prodMk hg)

end EmpiricalCovariance

/-! ### 4. Concrete Non-Diagonal $2 \times 2$ SPD Benchmark -/

section Benchmark2x2

/-- Concrete correlated $2 \times 2$ covariance matrix
$S = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$. -/
def benchmarkCov2x2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]

/-- Definitional expansion of `benchmarkCov2x2`. -/
theorem benchmarkCov2x2_def : benchmarkCov2x2 = Matrix.of ![![2, 1], ![1, 2]] := by rfl

/-- `benchmarkCov2x2` is non-diagonal, witnessing genuinely correlated coordinates. -/
theorem benchmarkCov2x2_not_isDiag : ¬ benchmarkCov2x2.IsDiag := by
  intro hdiag
  have h01 : benchmarkCov2x2 0 1 = 0 := hdiag (by decide : (0 : Fin 2) ≠ 1)
  norm_num [benchmarkCov2x2] at h01

/-- `benchmarkCov2x2` is strictly positive definite. -/
theorem posDef_benchmarkCov2x2 : benchmarkCov2x2.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hquad : star x ⬝ᵥ (benchmarkCov2x2 *ᵥ x) =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [benchmarkCov2x2, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    have hcoord : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! hzero; apply hx; ext i; fin_cases i <;> simp [hzero]
    rcases hcoord with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- Registered `Fact` instance witnessing positive definiteness of `benchmarkCov2x2`. -/
instance instFactPosDefBenchmarkCov2x2 : Fact benchmarkCov2x2.PosDef := ⟨posDef_benchmarkCov2x2⟩

private noncomputable def benchmarkCov2x2Inv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(2 : ℝ) / 3, -(1 : ℝ) / 3], ![-(1 : ℝ) / 3, (2 : ℝ) / 3]]

/-- Explicit inverse $S^{-1} = \frac{1}{3} \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$ of
`benchmarkCov2x2`. -/
theorem benchmarkCov2x2_inv : benchmarkCov2x2⁻¹ =
    Matrix.of ![![(2 : ℝ) / 3, -(1 : ℝ) / 3], ![-(1 : ℝ) / 3, (2 : ℝ) / 3]] := by
  change benchmarkCov2x2⁻¹ = benchmarkCov2x2Inv
  refine Matrix.inv_eq_right_inv ?_; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [benchmarkCov2x2, benchmarkCov2x2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Along the positively correlated direction $(1, 1)^\top$, `benchmarkCov2x2` assigns ellipsoid
norm $\sqrt{2 / 3}$. -/
theorem ellipsoidNorm_benchmarkCov2x2_correlated :
    ellipsoidNorm benchmarkCov2x2 ![1, 1] = Real.sqrt (2 / 3) := by
  rw [ellipsoidNorm, benchmarkCov2x2_inv]; congr 1
  simp [dotProduct, mulVec, Fin.sum_univ_two]; norm_num

/-- Along the anti-correlated direction $(1, -1)^\top$, `benchmarkCov2x2` assigns ellipsoid norm
$\sqrt{2}$. -/
theorem ellipsoidNorm_benchmarkCov2x2_anticorrelated :
    ellipsoidNorm benchmarkCov2x2 ![1, -1] = Real.sqrt 2 := by
  rw [ellipsoidNorm, benchmarkCov2x2_inv]; congr 1
  simp [dotProduct, mulVec, Fin.sum_univ_two]; norm_num

/-- Anisotropy of `benchmarkCov2x2`: the vectors $(1, 1)^\top$ and $(1, -1)^\top$ have identical
Euclidean $\ell_2$ norm $\sqrt{2}$, but strictly different Mahalanobis norms
$\sqrt{2/3} < \sqrt{2}$. -/
theorem ellipsoidNorm_benchmarkCov2x2_anisotropic :
    ellipsoidNorm benchmarkCov2x2 ![1, 1] < ellipsoidNorm benchmarkCov2x2 ![1, -1] ∧
      ‖(!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ =
        ‖(!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2))‖ := by
  refine ⟨?_, by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩
  rw [ellipsoidNorm_benchmarkCov2x2_correlated, ellipsoidNorm_benchmarkCov2x2_anticorrelated]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Benchmark2x2

end Papers.arxiv_2511_02103
