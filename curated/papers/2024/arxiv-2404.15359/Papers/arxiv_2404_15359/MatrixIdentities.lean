module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Kullberg, Martin A. Skoglund,
   Isaac Skog, and Gustaf Hendeby, "Dynamically Iterated Filters: A unified framework for
   improved iterated filtering via smoothing", arXiv:2404.15359 (2024-04-17),
   https://arxiv.org/abs/2404.15359v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Probability.Filtering.KalmanRecursion
public import TauCeti.Analysis.Matrix.PosDef

/-!
# Matrix Identities, Rauch–Tung–Striebel Smoother, and Two-Step Joint Precision

Formalization of the matrix inversion and Kalman gain identities (Appendix A), the affine
Rauch–Tung–Striebel (RTS) smoothing step (`kalmansmoother`), and the two-step joint precision
factorization and unconditional cancellation identity (Appendix B) from Kullberg, Skoglund, Skog,
and Hendeby, *Dynamically Iterated Filters: A unified framework for improved iterated filtering via
smoothing* (`arXiv:2404.15359v1`).

## Main declarations

* **Woodbury and Kalman gain identities**:
  `Papers.arxiv_2404_15359.woodbury_inv_add_mul_transpose`,
  `Papers.arxiv_2404_15359.woodbury_inv_add_mul_transpose_of_isUnit`,
  `Papers.arxiv_2404_15359.posDef_woodbury_inv_add_mul_transpose`,
  `Papers.arxiv_2404_15359.kalman_gain_eq_inv_precision_mul`,
  `Papers.arxiv_2404_15359.kalman_gain_eq_inv_precision_mul_of_isUnit`,
  `Papers.arxiv_2404_15359.posDef_kalman_gain_eq_inv_precision_mul`.
* **Affine Rauch–Tung–Striebel smoother operators**:
  `Papers.arxiv_2404_15359.rtsSmoothingGain`,
  `Papers.arxiv_2404_15359.rtsSmoothingGain_eq_kalmanFilterGain`,
  `Papers.arxiv_2404_15359.rtsSmoothingGain_eq_inv_precision_mul`,
  `Papers.arxiv_2404_15359.rtsSmoothMean`, `Papers.arxiv_2404_15359.rtsSmoothCov`,
  `Papers.arxiv_2404_15359.isSymm_rtsSmoothCov`,
  `Papers.arxiv_2404_15359.rtsSmoothCov_eq_inv_precision_add`,
  `Papers.arxiv_2404_15359.posSemidef_rtsSmoothCov`,
  `Papers.arxiv_2404_15359.posDef_rtsSmoothCov`.
* **Two-step joint precision & Appendix B identities**:
  `Papers.arxiv_2404_15359.jointTwoStepPrecision`,
  `Papers.arxiv_2404_15359.isSymm_jointTwoStepPrecision`,
  `Papers.arxiv_2404_15359.posDef_jointTwoStepPrecision`,
  `Papers.arxiv_2404_15359.inv_jointTwoStepPrecision_eq_fromBlocks`,
  `Papers.arxiv_2404_15359.jointTwoStepPrecision_mulVec_smooth_filt`,
  `Papers.arxiv_2404_15359.inv_jointTwoStepPrecision_mulVec_eq`,
  `Papers.arxiv_2404_15359.appendixB_cancellation_unconditional`,
  `Papers.arxiv_2404_15359.exists_appendixB_cancellation_singular_transition`.

## Source correspondence

* `matrixidentities.tex`, :
  `Papers.arxiv_2404_15359.woodbury_inv_add_mul_transpose`,
  `Papers.arxiv_2404_15359.woodbury_inv_add_mul_transpose_of_isUnit`,
  `Papers.arxiv_2404_15359.posDef_woodbury_inv_add_mul_transpose`.
* `matrixidentities.tex`, :
  `Papers.arxiv_2404_15359.kalman_gain_eq_inv_precision_mul`,
  `Papers.arxiv_2404_15359.kalman_gain_eq_inv_precision_mul_of_isUnit`,
  `Papers.arxiv_2404_15359.posDef_kalman_gain_eq_inv_precision_mul`.
* `kalmansmoother.tex`, :
  `Papers.arxiv_2404_15359.rtsSmoothingGain`, `Papers.arxiv_2404_15359.rtsSmoothMean`,
  `Papers.arxiv_2404_15359.rtsSmoothCov`, and associated symmetry/positivity/precision lemmas.
* `lossequivalence.tex`, lines 1–101:
  `Papers.arxiv_2404_15359.jointTwoStepPrecision`,
  `Papers.arxiv_2404_15359.posDef_jointTwoStepPrecision`,
  `Papers.arxiv_2404_15359.inv_jointTwoStepPrecision_eq_fromBlocks`,
  `Papers.arxiv_2404_15359.jointTwoStepPrecision_mulVec_smooth_filt`,
  `Papers.arxiv_2404_15359.inv_jointTwoStepPrecision_mulVec_eq`,
  `Papers.arxiv_2404_15359.appendixB_cancellation_unconditional`.

## Formalization Notes

* `lossequivalence.tex` (line 21): writes `Q̃ ≜ Q + Ω_h` instead of `Q + Ω_f` (compare line 109
  and `kalmansmoother.tex`, line 28).
* `lossequivalence.tex` (lines 74–97): the intermediate step deriving
  factors out `Λ * Fᵀ * Q̃⁻¹ * F` and writes `(Fᵀ * Q̃⁻¹ * F)⁻¹`, which is undefined when `F` is
  singular. The resulting cancellation identity holds unconditionally for all `F` whenever `Γ` and
  `Λ` are invertible (`Papers.arxiv_2404_15359.appendixB_cancellation_unconditional`).
-/

@[expose] public section

namespace Papers.arxiv_2404_15359

open Matrix ProbabilityTheory

/-! ### 1. Woodbury and Kalman gain matrix identities -/

section CommRingIdentities

variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Woodbury matrix identity**: over any commutative ring `R`, if `L`,
`S`, and the capacitance `L⁻¹ + Aᵀ * S⁻¹ * A` are invertible, then
`(A * L * Aᵀ + S)⁻¹ = S⁻¹ - S⁻¹ * A * (L⁻¹ + Aᵀ * S⁻¹ * A)⁻¹ * Aᵀ * S⁻¹`. -/
theorem woodbury_inv_add_mul_transpose (A : Matrix m n R) {L : Matrix n n R} {S : Matrix m m R}
    (hL : IsUnit L) (hS : IsUnit S) (hC : IsUnit (L⁻¹ + Aᵀ * S⁻¹ * A)) :
    (A * L * Aᵀ + S)⁻¹ = S⁻¹ - S⁻¹ * A * (L⁻¹ + Aᵀ * S⁻¹ * A)⁻¹ * Aᵀ * S⁻¹ := by
  rw [add_comm]
  exact add_mul_mul_inv_eq_sub S A L Aᵀ hS hL hC

/-- **Woodbury matrix identity** assuming invertibility of
`A * L * Aᵀ + S` in place of the capacitance `L⁻¹ + Aᵀ * S⁻¹ * A`. -/
theorem woodbury_inv_add_mul_transpose_of_isUnit (A : Matrix m n R) {L : Matrix n n R}
    {S : Matrix m m R} (hL : IsUnit L) (hS : IsUnit S) (hM : IsUnit (A * L * Aᵀ + S)) :
    (A * L * Aᵀ + S)⁻¹ = S⁻¹ - S⁻¹ * A * (L⁻¹ + Aᵀ * S⁻¹ * A)⁻¹ * Aᵀ * S⁻¹ :=
  woodbury_inv_add_mul_transpose A hL hS
    ((isUnit_add_mul_mul_iff A Aᵀ hS hL).mp (by rwa [add_comm]))

/-- **Kalman gain identity**: over any commutative ring `R`, if `L`, `S`,
and `L⁻¹ + Aᵀ * S⁻¹ * A` are invertible, then
`L * Aᵀ * (A * L * Aᵀ + S)⁻¹ = (L⁻¹ + Aᵀ * S⁻¹ * A)⁻¹ * Aᵀ * S⁻¹`. -/
theorem kalman_gain_eq_inv_precision_mul (A : Matrix m n R) {L : Matrix n n R} {S : Matrix m m R}
    (hL : IsUnit L) (hS : IsUnit S) (hC : IsUnit (L⁻¹ + Aᵀ * S⁻¹ * A)) :
    L * Aᵀ * (A * L * Aᵀ + S)⁻¹ = (L⁻¹ + Aᵀ * S⁻¹ * A)⁻¹ * Aᵀ * S⁻¹ := by
  set C : Matrix n n R := L⁻¹ + Aᵀ * S⁻¹ * A
  have hLmul : L * L⁻¹ = 1 := mul_nonsing_inv L ((isUnit_iff_isUnit_det L).mp hL)
  have hCmul : C * C⁻¹ = 1 := mul_nonsing_inv C ((isUnit_iff_isUnit_det C).mp hC)
  calc
    L * Aᵀ * (A * L * Aᵀ + S)⁻¹
        = L * Aᵀ * (S⁻¹ - S⁻¹ * A * C⁻¹ * Aᵀ * S⁻¹) := by
          rw [woodbury_inv_add_mul_transpose A hL hS hC]
    _ = L * (Aᵀ * S⁻¹ - Aᵀ * S⁻¹ * A * C⁻¹ * Aᵀ * S⁻¹) := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc]
    _ = L * ((C * C⁻¹) * Aᵀ * S⁻¹ - Aᵀ * S⁻¹ * A * C⁻¹ * Aᵀ * S⁻¹) := by
          rw [hCmul, Matrix.one_mul]
    _ = L * ((C - Aᵀ * S⁻¹ * A) * C⁻¹ * Aᵀ * S⁻¹) := by
          simp only [Matrix.sub_mul, Matrix.mul_assoc]
    _ = (L * L⁻¹) * C⁻¹ * Aᵀ * S⁻¹ := by
          simp only [C, add_sub_cancel_right, Matrix.mul_assoc]
    _ = C⁻¹ * Aᵀ * S⁻¹ := by rw [hLmul, Matrix.one_mul]

/-- **Kalman gain identity** assuming invertibility of `A * L * Aᵀ + S`
in place of `L⁻¹ + Aᵀ * S⁻¹ * A`. -/
theorem kalman_gain_eq_inv_precision_mul_of_isUnit (A : Matrix m n R) {L : Matrix n n R}
    {S : Matrix m m R} (hL : IsUnit L) (hS : IsUnit S) (hM : IsUnit (A * L * Aᵀ + S)) :
    L * Aᵀ * (A * L * Aᵀ + S)⁻¹ = (L⁻¹ + Aᵀ * S⁻¹ * A)⁻¹ * Aᵀ * S⁻¹ :=
  kalman_gain_eq_inv_precision_mul A hL hS
    ((isUnit_add_mul_mul_iff A Aᵀ hS hL).mp (by rwa [add_comm]))

end CommRingIdentities

section PosDefIdentities

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Positive-definite Woodbury matrix identity** over `ℝ`: when `L` and
`S` are symmetric positive definite, no additional invertibility hypotheses are required. -/
theorem posDef_woodbury_inv_add_mul_transpose {L : Matrix n n ℝ} {S : Matrix m m ℝ}
    (hL : L.PosDef) (hS : S.PosDef) (A : Matrix m n ℝ) :
    (A * L * Aᵀ + S)⁻¹ = S⁻¹ - S⁻¹ * A * (L⁻¹ + Aᵀ * S⁻¹ * A)⁻¹ * Aᵀ * S⁻¹ := by
  simpa [add_comm, conjTranspose_eq_transpose_of_trivial] using hS.woodbury_inv_eq_sub' hL A

/-- **Positive-definite Kalman gain identity** over `ℝ`: when `L` and
`S` are symmetric positive definite,
`L * Aᵀ * (A * L * Aᵀ + S)⁻¹ = (L⁻¹ + Aᵀ * S⁻¹ * A)⁻¹ * Aᵀ * S⁻¹`. -/
theorem posDef_kalman_gain_eq_inv_precision_mul {L : Matrix n n ℝ} {S : Matrix m m ℝ}
    (hL : L.PosDef) (hS : S.PosDef) (A : Matrix m n ℝ) :
    L * Aᵀ * (A * L * Aᵀ + S)⁻¹ = (L⁻¹ + Aᵀ * S⁻¹ * A)⁻¹ * Aᵀ * S⁻¹ := by
  have hC : (L⁻¹ + Aᵀ * S⁻¹ * A).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hL.inv.add_conjTranspose_mul_posSemidef_mul hS.inv.posSemidef A
  exact kalman_gain_eq_inv_precision_mul A hL.isUnit hS.isUnit hC.isUnit

end PosDefIdentities

/-! ### 2. Affine Rauch–Tung–Striebel smoother operators -/

section RTSSmootherOperators

section RTSGainAndMean

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- Rauch–Tung–Striebel (RTS) smoothing gain
`G = Pfilt * Aᵀ * (A * Pfilt * Aᵀ + Q)⁻¹`, where `Q` denotes the effective transition noise
covariance (`Q + Ω_f`). -/
noncomputable def rtsSmoothingGain (A : Matrix nx nx ℝ) (Q Pfilt : Matrix nx nx ℝ) :
    Matrix nx nx ℝ :=
  Pfilt * Aᵀ * (A * Pfilt * Aᵀ + Q)⁻¹

/-- Definitional unfolding of `rtsSmoothingGain`. -/
lemma rtsSmoothingGain_def (A Q Pfilt : Matrix nx nx ℝ) :
    rtsSmoothingGain A Q Pfilt = Pfilt * Aᵀ * (A * Pfilt * Aᵀ + Q)⁻¹ := rfl

/-- Entry `(i, j)` of `rtsSmoothingGain A Q Pfilt`. -/
@[simp, grind =]
lemma rtsSmoothingGain_apply (A Q Pfilt : Matrix nx nx ℝ) (i j : nx) :
    rtsSmoothingGain A Q Pfilt i j = (Pfilt * Aᵀ * (A * Pfilt * Aᵀ + Q)⁻¹) i j := rfl

/-- The RTS smoothing gain has the same algebraic form as `kalmanFilterGain A Q Pfilt`. -/
theorem rtsSmoothingGain_eq_kalmanFilterGain (A Q Pfilt : Matrix nx nx ℝ) :
    rtsSmoothingGain A Q Pfilt = kalmanFilterGain A Q Pfilt := by
  rw [rtsSmoothingGain_def, kalmanFilterGain_def]

/-- Information-form expression for the RTS smoothing gain when `P₀` and `Q` are positive
definite: `rtsSmoothingGain A Q P₀ = (P₀⁻¹ + Aᵀ * Q⁻¹ * A)⁻¹ * Aᵀ * Q⁻¹`. -/
theorem rtsSmoothingGain_eq_inv_precision_mul (A : Matrix nx nx ℝ) {Q P₀ : Matrix nx nx ℝ}
    (hP₀ : P₀.PosDef) (hQ : Q.PosDef) :
    rtsSmoothingGain A Q P₀ = (P₀⁻¹ + Aᵀ * Q⁻¹ * A)⁻¹ * Aᵀ * Q⁻¹ := by
  rw [rtsSmoothingGain_def]
  exact posDef_kalman_gain_eq_inv_precision_mul hP₀ hQ A

/-- Rauch–Tung–Striebel smoothed mean update
`xFilt + G.toEuclideanLin (xSmoothNext - xPredNext)`. -/
noncomputable def rtsSmoothMean (xFilt xPredNext xSmoothNext : EuclideanSpace ℝ nx)
    (G : Matrix nx nx ℝ) : EuclideanSpace ℝ nx :=
  xFilt + G.toEuclideanLin (xSmoothNext - xPredNext)

/-- Definitional unfolding of `rtsSmoothMean`. -/
lemma rtsSmoothMean_def (xFilt xPredNext xSmoothNext : EuclideanSpace ℝ nx)
    (G : Matrix nx nx ℝ) :
    rtsSmoothMean xFilt xPredNext xSmoothNext G =
      xFilt + G.toEuclideanLin (xSmoothNext - xPredNext) := rfl

/-- Coordinate `i` of `rtsSmoothMean xFilt xPredNext xSmoothNext G`. -/
@[simp, grind =]
lemma rtsSmoothMean_apply (xFilt xPredNext xSmoothNext : EuclideanSpace ℝ nx)
    (G : Matrix nx nx ℝ) (i : nx) :
    rtsSmoothMean xFilt xPredNext xSmoothNext G i =
      xFilt i + (G *ᵥ (xSmoothNext.ofLp - xPredNext.ofLp)) i := by
  rfl

end RTSGainAndMean

section RTSCovDef

variable {nx : Type*} [Fintype nx]

/-- Rauch–Tung–Striebel smoothed covariance update
`Pfilt + G * (PsmoothNext - PpredNext) * Gᵀ`. -/
def rtsSmoothCov (Pfilt PpredNext PsmoothNext G : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  Pfilt + G * (PsmoothNext - PpredNext) * Gᵀ

/-- Definitional unfolding of `rtsSmoothCov`. -/
lemma rtsSmoothCov_def (Pfilt PpredNext PsmoothNext G : Matrix nx nx ℝ) :
    rtsSmoothCov Pfilt PpredNext PsmoothNext G =
      Pfilt + G * (PsmoothNext - PpredNext) * Gᵀ := rfl

/-- Entry `(i, j)` of `rtsSmoothCov Pfilt PpredNext PsmoothNext G`. -/
@[simp, grind =]
lemma rtsSmoothCov_apply (Pfilt PpredNext PsmoothNext G : Matrix nx nx ℝ) (i j : nx) :
    rtsSmoothCov Pfilt PpredNext PsmoothNext G i j =
      Pfilt i j + (G * (PsmoothNext - PpredNext) * Gᵀ) i j := rfl

/-- Symmetry of `rtsSmoothCov` whenever `Pfilt`, `PpredNext`, and `PsmoothNext` are symmetric. -/
theorem isSymm_rtsSmoothCov {Pfilt PpredNext PsmoothNext : Matrix nx nx ℝ}
    (G : Matrix nx nx ℝ) (hPfilt : Pfilt.IsSymm) (hPpred : PpredNext.IsSymm)
    (hPsmooth : PsmoothNext.IsSymm) :
    (rtsSmoothCov Pfilt PpredNext PsmoothNext G).IsSymm := by
  rw [rtsSmoothCov_def]
  refine hPfilt.add ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (hPsmooth.sub hPpred).eq, Matrix.mul_assoc]

end RTSCovDef

section RTSCovPositivity

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

private theorem rtsSmoothCov_eq_kalmanMeasUpdateCov_add (A : Matrix nx nx ℝ)
    {Q P₀ : Matrix nx nx ℝ} (PsmoothNext : Matrix nx nx ℝ)
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosDef) :
    rtsSmoothCov P₀ (A * P₀ * Aᵀ + Q) PsmoothNext (rtsSmoothingGain A Q P₀) =
      kalmanMeasUpdateCov A Q P₀ +
        rtsSmoothingGain A Q P₀ * PsmoothNext * (rtsSmoothingGain A Q P₀)ᵀ := by
  set G := rtsSmoothingGain A Q P₀
  have hG : G = kalmanFilterGain A Q P₀ := rtsSmoothingGain_eq_kalmanFilterGain A Q P₀
  have hQuad := kalmanMeasUpdateCov_eq_sub_quad A hP₀ hQ
  rw [← hG, kalmanInnovCov_def] at hQuad
  rw [rtsSmoothCov_def, hQuad, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Precision decomposition of the RTS smoothed covariance when `P₀` and `Q` are positive
definite: `rtsSmoothCov P₀ (A * P₀ * Aᵀ + Q) PsmoothNext G` equals
`(P₀⁻¹ + Aᵀ * Q⁻¹ * A)⁻¹ + G * PsmoothNext * Gᵀ`. -/
theorem rtsSmoothCov_eq_inv_precision_add (A : Matrix nx nx ℝ) {Q P₀ : Matrix nx nx ℝ}
    (PsmoothNext : Matrix nx nx ℝ) (hP₀ : P₀.PosDef) (hQ : Q.PosDef) :
    rtsSmoothCov P₀ (A * P₀ * Aᵀ + Q) PsmoothNext (rtsSmoothingGain A Q P₀) =
      (P₀⁻¹ + Aᵀ * Q⁻¹ * A)⁻¹ +
        rtsSmoothingGain A Q P₀ * PsmoothNext * (rtsSmoothingGain A Q P₀)ᵀ := by
  rw [rtsSmoothCov_eq_kalmanMeasUpdateCov_add A PsmoothNext hP₀.posSemidef hQ,
    kalmanMeasUpdateCov_eq_inv_precision A hP₀ hQ]

/-- Positive semidefiniteness of `rtsSmoothCov` when `P₀ succeq 0`, `Q ≻ 0`, and
`PsmoothNext succeq 0`. -/
theorem posSemidef_rtsSmoothCov (A : Matrix nx nx ℝ) {Q P₀ PsmoothNext : Matrix nx nx ℝ}
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosDef) (hPsmooth : PsmoothNext.PosSemidef) :
    (rtsSmoothCov P₀ (A * P₀ * Aᵀ + Q) PsmoothNext (rtsSmoothingGain A Q P₀)).PosSemidef := by
  rw [rtsSmoothCov_eq_kalmanMeasUpdateCov_add A PsmoothNext hP₀ hQ]
  refine (posSemidef_kalmanMeasUpdateCov A hP₀ hQ).add ?_
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hPsmooth.mul_mul_conjTranspose_same (rtsSmoothingGain A Q P₀)

/-- Strict positive definiteness of `rtsSmoothCov` when `P₀ ≻ 0`, `Q ≻ 0`, and
`PsmoothNext succeq 0`. -/
theorem posDef_rtsSmoothCov (A : Matrix nx nx ℝ) {Q P₀ PsmoothNext : Matrix nx nx ℝ}
    (hP₀ : P₀.PosDef) (hQ : Q.PosDef) (hPsmooth : PsmoothNext.PosSemidef) :
    (rtsSmoothCov P₀ (A * P₀ * Aᵀ + Q) PsmoothNext (rtsSmoothingGain A Q P₀)).PosDef := by
  rw [rtsSmoothCov_eq_inv_precision_add A PsmoothNext hP₀ hQ]
  refine (posDef_precision_of_posDef A hP₀ hQ).inv.add_posSemidef ?_
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hPsmooth.mul_mul_conjTranspose_same (rtsSmoothingGain A Q P₀)

end RTSCovPositivity

/-! ### 3. Two-step joint precision & Appendix B exact identities -/

section TwoStepJointPrecision

variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]

/-- Two-step joint precision matrix (Hessian of the one-step linearized joint loss over
`(x_{k-1}, x_k)`):
`[[P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f, -(A_fᵀ * Q⁻¹)], [-(Q⁻¹ * A_f), Q⁻¹ + A_hᵀ * R⁻¹ * A_h]]`. -/
noncomputable def jointTwoStepPrecision (P₀ Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ) : Matrix (nx ⊕ nx) (nx ⊕ nx) ℝ :=
  Matrix.fromBlocks (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) (-(A_fᵀ * Q⁻¹)) (-(Q⁻¹ * A_f))
    (Q⁻¹ + A_hᵀ * R⁻¹ * A_h)

/-- Definitional unfolding of `jointTwoStepPrecision`. -/
lemma jointTwoStepPrecision_def (P₀ Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ) :
    jointTwoStepPrecision P₀ Q R A_f A_h =
      Matrix.fromBlocks (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) (-(A_fᵀ * Q⁻¹)) (-(Q⁻¹ * A_f))
        (Q⁻¹ + A_hᵀ * R⁻¹ * A_h) := rfl

/-- Top-left block of `jointTwoStepPrecision P₀ Q R A_f A_h`. -/
@[simp, grind =]
lemma toBlocks₁₁_jointTwoStepPrecision (P₀ Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ) :
    (jointTwoStepPrecision P₀ Q R A_f A_h).toBlocks₁₁ = P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f := rfl

/-- Top-right block of `jointTwoStepPrecision P₀ Q R A_f A_h`. -/
@[simp, grind =]
lemma toBlocks₁₂_jointTwoStepPrecision (P₀ Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ) :
    (jointTwoStepPrecision P₀ Q R A_f A_h).toBlocks₁₂ = -(A_fᵀ * Q⁻¹) := rfl

/-- Bottom-left block of `jointTwoStepPrecision P₀ Q R A_f A_h`. -/
@[simp, grind =]
lemma toBlocks₂₁_jointTwoStepPrecision (P₀ Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ) :
    (jointTwoStepPrecision P₀ Q R A_f A_h).toBlocks₂₁ = -(Q⁻¹ * A_f) := rfl

/-- Bottom-right block of `jointTwoStepPrecision P₀ Q R A_f A_h`. -/
@[simp, grind =]
lemma toBlocks₂₂_jointTwoStepPrecision (P₀ Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ)
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ) :
    (jointTwoStepPrecision P₀ Q R A_f A_h).toBlocks₂₂ = Q⁻¹ + A_hᵀ * R⁻¹ * A_h := rfl

/-- Symmetry of `jointTwoStepPrecision` whenever `P₀`, `Q`, and `R` are symmetric. -/
theorem isSymm_jointTwoStepPrecision {P₀ Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ)
    (hP₀ : P₀.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (jointTwoStepPrecision P₀ Q R A_f A_h).IsSymm := by
  rw [jointTwoStepPrecision_def]
  refine Matrix.IsSymm.fromBlocks ?_ ?_ ?_
  · refine hP₀.inv.add ?_
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hQ.inv.eq, Matrix.mul_assoc]
  · rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose, hQ.inv.eq]
  · refine hQ.inv.add ?_
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hR.inv.eq, Matrix.mul_assoc]

/-- Unconditional positive definiteness of `jointTwoStepPrecision` for all transition and
measurement matrices `A_f` and `A_h` whenever `P₀`, `Q`, and `R` are positive definite. -/
theorem posDef_jointTwoStepPrecision {P₀ Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ)
    (hP₀ : P₀.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    (jointTwoStepPrecision P₀ Q R A_f A_h).PosDef := by
  have hSymm : (jointTwoStepPrecision P₀ Q R A_f A_h).IsSymm :=
    isSymm_jointTwoStepPrecision A_f A_h
      hP₀.isHermitian.isSymm hQ.isHermitian.isSymm hR.isHermitian.isSymm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hSymm) fun x hx ↦ ?_
  let u : nx → ℝ := x ∘ Sum.inl
  let v : nx → ℝ := x ∘ Sum.inr
  have hquad : star x ⬝ᵥ jointTwoStepPrecision P₀ Q R A_f A_h *ᵥ x =
      u ⬝ᵥ (P₀⁻¹ *ᵥ u) + (v - A_f *ᵥ u) ⬝ᵥ (Q⁻¹ *ᵥ (v - A_f *ᵥ u)) +
        (A_h *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ (A_h *ᵥ v)) := by
    have hdot : ∀ (a b : nx → ℝ), x ⬝ᵥ Sum.elim a b = u ⬝ᵥ a + v ⬝ᵥ b := by
      intro a b
      simp [dotProduct, Fintype.sum_sum_type, u, v]
    have h1 : (A_f *ᵥ u) ⬝ᵥ (Q⁻¹ *ᵥ v) = v ⬝ᵥ (Q⁻¹ *ᵥ (A_f *ᵥ u)) := by
      rw [Matrix.dotProduct_mulVec]
      nth_rw 1 [← hQ.inv.isHermitian.isSymm.eq]
      rw [Matrix.vecMul_transpose, dotProduct_comm]
    have h2 : u ⬝ᵥ (A_fᵀ *ᵥ (Q⁻¹ *ᵥ (A_f *ᵥ u))) = (A_f *ᵥ u) ⬝ᵥ (Q⁻¹ *ᵥ (A_f *ᵥ u)) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h3 : u ⬝ᵥ (A_fᵀ *ᵥ (Q⁻¹ *ᵥ v)) = (A_f *ᵥ u) ⬝ᵥ (Q⁻¹ *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h4 : v ⬝ᵥ (A_hᵀ *ᵥ (R⁻¹ *ᵥ (A_h *ᵥ v))) = (A_h *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ (A_h *ᵥ v)) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hLHS :
        x ⬝ᵥ jointTwoStepPrecision P₀ Q R A_f A_h *ᵥ x =
          u ⬝ᵥ (P₀⁻¹ *ᵥ u) + (A_f *ᵥ u) ⬝ᵥ (Q⁻¹ *ᵥ (A_f *ᵥ u)) -
            (A_f *ᵥ u) ⬝ᵥ (Q⁻¹ *ᵥ v) - v ⬝ᵥ (Q⁻¹ *ᵥ (A_f *ᵥ u)) +
            v ⬝ᵥ (Q⁻¹ *ᵥ v) + (A_h *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ (A_h *ᵥ v)) := by
      rw [jointTwoStepPrecision_def, Matrix.fromBlocks_mulVec, hdot]
      change u ⬝ᵥ ((P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) *ᵥ u + -(A_fᵀ * Q⁻¹) *ᵥ v) +
        v ⬝ᵥ (-(Q⁻¹ * A_f) *ᵥ u + (Q⁻¹ + A_hᵀ * R⁻¹ * A_h) *ᵥ v) = _
      simp only [Matrix.add_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_add, dotProduct_neg]
      rw [h2, h3, h4]
      ring
    have hRHS :
        u ⬝ᵥ (P₀⁻¹ *ᵥ u) + (v - A_f *ᵥ u) ⬝ᵥ (Q⁻¹ *ᵥ (v - A_f *ᵥ u)) +
            (A_h *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ (A_h *ᵥ v)) =
          u ⬝ᵥ (P₀⁻¹ *ᵥ u) + (A_f *ᵥ u) ⬝ᵥ (Q⁻¹ *ᵥ (A_f *ᵥ u)) -
            (A_f *ᵥ u) ⬝ᵥ (Q⁻¹ *ᵥ v) - v ⬝ᵥ (Q⁻¹ *ᵥ (A_f *ᵥ u)) +
            v ⬝ᵥ (Q⁻¹ *ᵥ v) + (A_h *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ (A_h *ᵥ v)) := by
      simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, h1]
      ring
    rw [star_trivial, hLHS, hRHS]
  rw [hquad]
  have hR_nonneg : 0 ≤ (A_h *ᵥ v) ⬝ᵥ (R⁻¹ *ᵥ (A_h *ᵥ v)) := by
    simpa [star_trivial] using hR.inv.posSemidef.dotProduct_mulVec_nonneg (A_h *ᵥ v)
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      intro hv0
      apply hx
      ext (i | i)
      · exact congr_fun hu i
      · exact congr_fun hv0 i
    have hvpos : 0 < (v - A_f *ᵥ u) ⬝ᵥ (Q⁻¹ *ᵥ (v - A_f *ᵥ u)) := by
      simpa [hu, star_trivial] using hQ.inv.dotProduct_mulVec_pos hv
    have hupos : u ⬝ᵥ (P₀⁻¹ *ᵥ u) = 0 := by simp [hu]
    linarith
  · have hupos : 0 < u ⬝ᵥ (P₀⁻¹ *ᵥ u) := by
      simpa [star_trivial] using hP₀.inv.dotProduct_mulVec_pos hu
    have hQ_nonneg : 0 ≤ (v - A_f *ᵥ u) ⬝ᵥ (Q⁻¹ *ᵥ (v - A_f *ᵥ u)) := by
      simpa [star_trivial] using hQ.inv.posSemidef.dotProduct_mulVec_nonneg (v - A_f *ᵥ u)
    linarith

private lemma kalmanTimeUpdateCov_one (A_f Q P₀ : Matrix nx nx ℝ) :
    kalmanTimeUpdateCov A_f 1 Q P₀ = A_f * P₀ * A_fᵀ + Q := by
  rw [kalmanTimeUpdateCov_def, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]

private lemma inv_pred_eq_sub_gain {P₀ Q : Matrix nx nx ℝ} (A_f : Matrix nx nx ℝ)
    (hP₀ : P₀.PosDef) (hQ : Q.PosDef) :
    (kalmanTimeUpdateCov A_f 1 Q P₀)⁻¹ = Q⁻¹ - Q⁻¹ * A_f * rtsSmoothingGain A_f Q P₀ := by
  rw [kalmanTimeUpdateCov_one, posDef_woodbury_inv_add_mul_transpose hP₀ hQ A_f,
    rtsSmoothingGain_eq_inv_precision_mul A_f hP₀ hQ]
  simp only [Matrix.mul_assoc]

private lemma precision_mul_rtsSmoothingGain {P₀ Q : Matrix nx nx ℝ} (A_f : Matrix nx nx ℝ)
    (hP₀ : P₀.PosDef) (hQ : Q.PosDef) :
    (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) * rtsSmoothingGain A_f Q P₀ = A_fᵀ * Q⁻¹ := by
  have hC : IsUnit (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) :=
    (posDef_precision_of_posDef A_f hP₀ hQ).isUnit
  have hCmul : (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) * (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC)
  rw [rtsSmoothingGain_eq_inv_precision_mul A_f hP₀ hQ, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hCmul, Matrix.one_mul]

/-- Exact block inverse of `jointTwoStepPrecision P₀ Q R A_f A_h`: the diagonal blocks are the
RTS smoothed covariance `Psmooth` and filtered covariance `Pfilt`, and the off-diagonal cross
covariances are `G * Pfilt` and `Pfilt * Gᵀ`. -/
theorem inv_jointTwoStepPrecision_eq_fromBlocks {P₀ Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ)
    (hP₀ : P₀.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    let Ppred := kalmanTimeUpdateCov A_f 1 Q P₀
    let Pfilt := kalmanMeasUpdateCov A_h R Ppred
    let G := rtsSmoothingGain A_f Q P₀
    let Psmooth := rtsSmoothCov P₀ Ppred Pfilt G
    (jointTwoStepPrecision P₀ Q R A_f A_h)⁻¹ =
      Matrix.fromBlocks Psmooth (G * Pfilt) (Pfilt * Gᵀ) Pfilt := by
  dsimp only
  set Ppred := kalmanTimeUpdateCov A_f 1 Q P₀
  set Pfilt := kalmanMeasUpdateCov A_h R Ppred
  set G := rtsSmoothingGain A_f Q P₀
  set Psmooth := rtsSmoothCov P₀ Ppred Pfilt G
  have hPpred_eq : Ppred = A_f * P₀ * A_fᵀ + Q := kalmanTimeUpdateCov_one A_f Q P₀
  have hPpred_pos : Ppred.PosDef := by
    rw [hPpred_eq]
    exact hQ.posSemidef_add (by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        hP₀.posSemidef.mul_mul_conjTranspose_same A_f)
  have hC_pos : (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f).PosDef := posDef_precision_of_posDef A_f hP₀ hQ
  have hCCinv : (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) * (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC_pos.isUnit)
  have hCG : (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) * G = A_fᵀ * Q⁻¹ :=
    precision_mul_rtsSmoothingGain A_f hP₀ hQ
  have hGT : Gᵀ = Q⁻¹ * A_f * (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f)⁻¹ := by
    dsimp only [G]
    rw [rtsSmoothingGain_eq_inv_precision_mul A_f hP₀ hQ]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ.inv.isHermitian.isSymm.eq,
      hC_pos.inv.isHermitian.isSymm.eq]
    simp only [Matrix.mul_assoc]
  have hPsmooth_eq : Psmooth = (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f)⁻¹ + G * Pfilt * Gᵀ := by
    dsimp only [Psmooth]
    rw [hPpred_eq]
    exact rtsSmoothCov_eq_inv_precision_add A_f Pfilt hP₀ hQ
  have hPpred_inv : Ppred⁻¹ = Q⁻¹ - Q⁻¹ * A_f * G := inv_pred_eq_sub_gain A_f hP₀ hQ
  have hPfilt_inv : (Ppred⁻¹ + A_hᵀ * R⁻¹ * A_h) * Pfilt = 1 := by
    have hPrec := (posDef_precision_of_posDef A_h hPpred_pos hR).isUnit
    rw [← inv_kalmanMeasUpdateCov_eq_precision A_h hPpred_pos hR]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_kalmanMeasUpdateCov_of_posDef A_h hPpred_pos hR).isUnit)
  have h22 : (Q⁻¹ + A_hᵀ * R⁻¹ * A_h - Q⁻¹ * A_f * G) * Pfilt = 1 := by
    have hsub : Q⁻¹ + A_hᵀ * R⁻¹ * A_h - Q⁻¹ * A_f * G = Ppred⁻¹ + A_hᵀ * R⁻¹ * A_h := by
      rw [hPpred_inv]; abel
    rwa [hsub]
  apply Matrix.inv_eq_right_inv
  rw [jointTwoStepPrecision_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc
      (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) * Psmooth + -(A_fᵀ * Q⁻¹) * (Pfilt * Gᵀ)
          = (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) * ((P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f)⁻¹ + G * Pfilt * Gᵀ) -
              A_fᵀ * Q⁻¹ * (Pfilt * Gᵀ) := by
            rw [hPsmooth_eq, Matrix.neg_mul, sub_eq_add_neg]
      _ = (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) * (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f)⁻¹ +
            ((P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) * G - A_fᵀ * Q⁻¹) * (Pfilt * Gᵀ) := by
            simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = 1 := by rw [hCCinv, hCG, sub_self, Matrix.zero_mul, add_zero]
  · calc
      (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) * (G * Pfilt) + -(A_fᵀ * Q⁻¹) * Pfilt
          = ((P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) * G - A_fᵀ * Q⁻¹) * Pfilt := by
            simp only [Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hCG, sub_self, Matrix.zero_mul]
  · calc
      -(Q⁻¹ * A_f) * Psmooth + (Q⁻¹ + A_hᵀ * R⁻¹ * A_h) * (Pfilt * Gᵀ)
          = -(Q⁻¹ * A_f * (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f)⁻¹) -
              Q⁻¹ * A_f * G * (Pfilt * Gᵀ) + (Q⁻¹ + A_hᵀ * R⁻¹ * A_h) * (Pfilt * Gᵀ) := by
            rw [hPsmooth_eq]
            simp only [Matrix.neg_mul, Matrix.mul_add, Matrix.mul_assoc, sub_eq_add_neg]
      _ = -Gᵀ + ((Q⁻¹ + A_hᵀ * R⁻¹ * A_h - Q⁻¹ * A_f * G) * Pfilt) * Gᵀ := by
            rw [hGT]; simp only [Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = 0 := by rw [h22, Matrix.one_mul]; exact neg_add_cancel _
  · calc
      -(Q⁻¹ * A_f) * (G * Pfilt) + (Q⁻¹ + A_hᵀ * R⁻¹ * A_h) * Pfilt
          = (Q⁻¹ + A_hᵀ * R⁻¹ * A_h - Q⁻¹ * A_f * G) * Pfilt := by
            simp only [Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_assoc]; abel
      _ = 1 := h22

/-- Normal equation characterization of the Kalman filtered mean `xFilt` and RTS smoothed mean
`xSmooth`: `Sum.elim xSmooth.ofLp xFilt.ofLp` solves the linear system defined by
`jointTwoStepPrecision P₀ Q R A_f A_h`. -/
theorem jointTwoStepPrecision_mulVec_smooth_filt {P₀ Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ)
    (x₀ b_f : EuclideanSpace ℝ nx) (y b_h : EuclideanSpace ℝ ny)
    (hP₀ : P₀.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    let Ppred := kalmanTimeUpdateCov A_f 1 Q P₀
    let G := rtsSmoothingGain A_f Q P₀
    let xPred := A_f.toEuclideanLin x₀ + b_f
    let xFilt := xPred + (kalmanFilterGain A_h R Ppred).toEuclideanLin
      (y - A_h.toEuclideanLin xPred - b_h)
    let xSmooth := rtsSmoothMean x₀ xPred xFilt G
    jointTwoStepPrecision P₀ Q R A_f A_h *ᵥ Sum.elim xSmooth.ofLp xFilt.ofLp =
      Sum.elim (P₀⁻¹ *ᵥ x₀.ofLp - A_fᵀ *ᵥ (Q⁻¹ *ᵥ b_f.ofLp))
        (Q⁻¹ *ᵥ b_f.ofLp + A_hᵀ *ᵥ (R⁻¹ *ᵥ (y.ofLp - b_h.ofLp))) := by
  dsimp only
  set Ppred := kalmanTimeUpdateCov A_f 1 Q P₀
  set K := kalmanFilterGain A_h R Ppred
  set G := rtsSmoothingGain A_f Q P₀
  set xPred := A_f.toEuclideanLin x₀ + b_f
  set xFilt := xPred + K.toEuclideanLin (y - A_h.toEuclideanLin xPred - b_h)
  set xSmooth := rtsSmoothMean x₀ xPred xFilt G
  have hPpred_eq : Ppred = A_f * P₀ * A_fᵀ + Q := kalmanTimeUpdateCov_one A_f Q P₀
  have hPpred_pos : Ppred.PosDef := by
    rw [hPpred_eq]
    exact hQ.posSemidef_add (by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        hP₀.posSemidef.mul_mul_conjTranspose_same A_f)
  have hCG : (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) * G = A_fᵀ * Q⁻¹ :=
    precision_mul_rtsSmoothingGain A_f hP₀ hQ
  have hPpred_inv : Ppred⁻¹ = Q⁻¹ - Q⁻¹ * A_f * G := inv_pred_eq_sub_gain A_f hP₀ hQ
  have hK : (Ppred⁻¹ + A_hᵀ * R⁻¹ * A_h) * K = A_hᵀ * R⁻¹ := by
    have hKeq : K = (Ppred⁻¹ + A_hᵀ * R⁻¹ * A_h)⁻¹ * A_hᵀ * R⁻¹ := by
      dsimp only [K]; rw [kalmanFilterGain_def]
      exact posDef_kalman_gain_eq_inv_precision_mul hPpred_pos hR A_h
    have hPrec := (posDef_precision_of_posDef A_h hPpred_pos hR).isUnit
    have hMul := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPrec)
    rw [hKeq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMul, Matrix.one_mul]
  have hxPred : xPred.ofLp = A_f *ᵥ x₀.ofLp + b_f.ofLp := by
    simp [xPred, Matrix.toLpLin_apply]
  have hxFilt_sub : xFilt.ofLp - xPred.ofLp =
      K *ᵥ (y.ofLp - A_h *ᵥ xPred.ofLp - b_h.ofLp) := by
    simp [xFilt, Matrix.toLpLin_apply]
  have hxSmooth : xSmooth.ofLp = x₀.ofLp + G *ᵥ (xFilt.ofLp - xPred.ofLp) := by
    simp [xSmooth, rtsSmoothMean_def, Matrix.toLpLin_apply]
  rw [jointTwoStepPrecision_def, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · calc
      (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) *ᵥ xSmooth.ofLp + -(A_fᵀ * Q⁻¹) *ᵥ xFilt.ofLp
          = (P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) *ᵥ x₀.ofLp +
              ((P₀⁻¹ + A_fᵀ * Q⁻¹ * A_f) * G) *ᵥ (xFilt.ofLp - xPred.ofLp) -
              (A_fᵀ * Q⁻¹) *ᵥ xFilt.ofLp := by
            rw [hxSmooth, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.neg_mulVec,
              ← sub_eq_add_neg]
      _ = P₀⁻¹ *ᵥ x₀.ofLp + (A_fᵀ * Q⁻¹ * A_f) *ᵥ x₀.ofLp +
            (A_fᵀ * Q⁻¹) *ᵥ (xFilt.ofLp - (A_f *ᵥ x₀.ofLp + b_f.ofLp)) -
            (A_fᵀ * Q⁻¹) *ᵥ xFilt.ofLp := by
            rw [hCG, hxPred, Matrix.add_mulVec]
      _ = P₀⁻¹ *ᵥ x₀.ofLp - A_fᵀ *ᵥ (Q⁻¹ *ᵥ b_f.ofLp) := by
            simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec]
            abel
  · have hstep1 :
        -(Q⁻¹ * A_f) *ᵥ xSmooth.ofLp + (Q⁻¹ + A_hᵀ * R⁻¹ * A_h) *ᵥ xFilt.ofLp =
          Q⁻¹ *ᵥ b_f.ofLp + Ppred⁻¹ *ᵥ (xFilt.ofLp - xPred.ofLp) +
            (A_hᵀ * R⁻¹ * A_h) *ᵥ xFilt.ofLp := by
      calc
        -(Q⁻¹ * A_f) *ᵥ xSmooth.ofLp + (Q⁻¹ + A_hᵀ * R⁻¹ * A_h) *ᵥ xFilt.ofLp
            = -((Q⁻¹ * A_f) *ᵥ x₀.ofLp) - (Q⁻¹ * A_f * G) *ᵥ (xFilt.ofLp - xPred.ofLp) +
                Q⁻¹ *ᵥ xFilt.ofLp + (A_hᵀ * R⁻¹ * A_h) *ᵥ xFilt.ofLp := by
              rw [hxSmooth, Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
                Matrix.add_mulVec, neg_add]
              abel
        _ = Q⁻¹ *ᵥ b_f.ofLp + (Q⁻¹ - Q⁻¹ * A_f * G) *ᵥ (xFilt.ofLp - xPred.ofLp) +
              (A_hᵀ * R⁻¹ * A_h) *ᵥ xFilt.ofLp := by
              rw [hxPred]
              simp only [Matrix.sub_mul, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add,
                Matrix.mulVec_mulVec]
              abel
        _ = Q⁻¹ *ᵥ b_f.ofLp + Ppred⁻¹ *ᵥ (xFilt.ofLp - xPred.ofLp) +
              (A_hᵀ * R⁻¹ * A_h) *ᵥ xFilt.ofLp := by rw [← hPpred_inv]
    have hstep2 :
        Ppred⁻¹ *ᵥ (xFilt.ofLp - xPred.ofLp) + (A_hᵀ * R⁻¹ * A_h) *ᵥ xFilt.ofLp =
          A_hᵀ *ᵥ (R⁻¹ *ᵥ (y.ofLp - b_h.ofLp)) := by
      calc
        Ppred⁻¹ *ᵥ (xFilt.ofLp - xPred.ofLp) + (A_hᵀ * R⁻¹ * A_h) *ᵥ xFilt.ofLp
            = (Ppred⁻¹ + A_hᵀ * R⁻¹ * A_h) *ᵥ (xFilt.ofLp - xPred.ofLp) +
                (A_hᵀ * R⁻¹ * A_h) *ᵥ xPred.ofLp := by
              simp only [Matrix.add_mulVec, Matrix.mulVec_sub]; abel
        _ = ((Ppred⁻¹ + A_hᵀ * R⁻¹ * A_h) * K) *ᵥ (y.ofLp - A_h *ᵥ xPred.ofLp - b_h.ofLp) +
              (A_hᵀ * R⁻¹) *ᵥ (A_h *ᵥ xPred.ofLp) := by
              rw [hxFilt_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (A_hᵀ * R⁻¹) *ᵥ (y.ofLp - A_h *ᵥ xPred.ofLp - b_h.ofLp) +
              (A_hᵀ * R⁻¹) *ᵥ (A_h *ᵥ xPred.ofLp) := by rw [hK]
        _ = A_hᵀ *ᵥ (R⁻¹ *ᵥ (y.ofLp - b_h.ofLp)) := by
              simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
              abel
    rw [hstep1, add_assoc, hstep2]

/-- Explicit inverse solution of the two-step joint normal equations recovering the RTS
smoothed mean `xSmooth` and Kalman filtered mean `xFilt`. -/
theorem inv_jointTwoStepPrecision_mulVec_eq {P₀ Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ}
    (A_f : Matrix nx nx ℝ) (A_h : Matrix ny nx ℝ)
    (x₀ b_f : EuclideanSpace ℝ nx) (y b_h : EuclideanSpace ℝ ny)
    (hP₀ : P₀.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    let Ppred := kalmanTimeUpdateCov A_f 1 Q P₀
    let G := rtsSmoothingGain A_f Q P₀
    let xPred := A_f.toEuclideanLin x₀ + b_f
    let xFilt := xPred + (kalmanFilterGain A_h R Ppred).toEuclideanLin
      (y - A_h.toEuclideanLin xPred - b_h)
    let xSmooth := rtsSmoothMean x₀ xPred xFilt G
    (jointTwoStepPrecision P₀ Q R A_f A_h)⁻¹ *ᵥ
        Sum.elim (P₀⁻¹ *ᵥ x₀.ofLp - A_fᵀ *ᵥ (Q⁻¹ *ᵥ b_f.ofLp))
          (Q⁻¹ *ᵥ b_f.ofLp + A_hᵀ *ᵥ (R⁻¹ *ᵥ (y.ofLp - b_h.ofLp))) =
      Sum.elim xSmooth.ofLp xFilt.ofLp := by
  have hJ : IsUnit (jointTwoStepPrecision P₀ Q R A_f A_h) :=
    (posDef_jointTwoStepPrecision A_f A_h hP₀ hQ hR).isUnit
  rw [← jointTwoStepPrecision_mulVec_smooth_filt A_f A_h x₀ b_f y b_h hP₀ hQ hR,
    Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hJ),
    Matrix.one_mulVec]

end TwoStepJointPrecision

section AppendixBCancellation

variable {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx] [DecidableEq ny]

/-- **Unconditional Appendix B cancellation identity** (`lossequivalence.tex`, lines 73–101):
whenever `Γ` and `Λ` are invertible and `Λ⁻¹ = Γ⁻¹ + Fᵀ * Qtilde⁻¹ * F`,
`Γ * Hᵀ * Rtilde⁻¹ - Λ * Fᵀ * Qtilde⁻¹ * F * Γ * Hᵀ * Rtilde⁻¹ = Λ * Hᵀ * Rtilde⁻¹`,
without requiring `Fᵀ * Qtilde⁻¹ * F` (or `F`) to be invertible. -/
theorem appendixB_cancellation_unconditional {Γ Λ : Matrix nx nx ℝ} (F Qtilde : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) (Rtilde : Matrix ny ny ℝ)
    (hΓ : IsUnit Γ) (hΛ : IsUnit Λ) (hInv : Λ⁻¹ = Γ⁻¹ + Fᵀ * Qtilde⁻¹ * F) :
    Γ * Hᵀ * Rtilde⁻¹ - Λ * Fᵀ * Qtilde⁻¹ * F * Γ * Hᵀ * Rtilde⁻¹ = Λ * Hᵀ * Rtilde⁻¹ := by
  have hG : Γ⁻¹ * Γ = 1 := Matrix.nonsing_inv_mul Γ ((Matrix.isUnit_iff_isUnit_det Γ).mp hΓ)
  have hL : Λ * Λ⁻¹ = 1 := Matrix.mul_nonsing_inv Λ ((Matrix.isUnit_iff_isUnit_det Λ).mp hΛ)
  calc
    Γ * Hᵀ * Rtilde⁻¹ - Λ * Fᵀ * Qtilde⁻¹ * F * Γ * Hᵀ * Rtilde⁻¹
        = Λ * (Λ⁻¹ * Γ) * Hᵀ * Rtilde⁻¹ - Λ * (Fᵀ * Qtilde⁻¹ * F * Γ) * Hᵀ * Rtilde⁻¹ := by
          rw [← Matrix.mul_assoc Λ Λ⁻¹ Γ, hL, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
    _ = Λ * ((Λ⁻¹ - Fᵀ * Qtilde⁻¹ * F) * Γ) * Hᵀ * Rtilde⁻¹ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    _ = Λ * (Γ⁻¹ * Γ) * Hᵀ * Rtilde⁻¹ := by rw [hInv, add_sub_cancel_right]
    _ = Λ * Hᵀ * Rtilde⁻¹ := by rw [hG, Matrix.mul_one]

/-- Sharpness witness on `Fin 2` showing `appendixB_cancellation_unconditional` holds even when
`F` is singular (so `Fᵀ * Qtilde⁻¹ * F` is non-invertible and cannot be factored out via its
inverse). -/
theorem exists_appendixB_cancellation_singular_transition :
    ∃ (Γ Λ F Qtilde : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 1) (Fin 2) ℝ)
      (Rtilde : Matrix (Fin 1) (Fin 1) ℝ),
      IsUnit Γ ∧ IsUnit Λ ∧ Λ⁻¹ = Γ⁻¹ + Fᵀ * Qtilde⁻¹ * F ∧
        ¬ IsUnit (Fᵀ * Qtilde⁻¹ * F) ∧
        Γ * Hᵀ * Rtilde⁻¹ - Λ * Fᵀ * Qtilde⁻¹ * F * Γ * Hᵀ * Rtilde⁻¹ = Λ * Hᵀ * Rtilde⁻¹ := by
  let Γ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
  let Qtilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let H : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 2
  let Rtilde : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![3]
  have hΓ : IsUnit Γ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    norm_num
  have hΛ : IsUnit Λ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    norm_num
  have hΓinv : Γ⁻¹ = Matrix.diagonal ![1 / 2, 1 / 2] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Γ]
  have hQinv : Qtilde⁻¹ = Matrix.diagonal ![1 / 2, 1 / 2] := hΓinv
  have hFQF : Fᵀ * Qtilde⁻¹ * F = Matrix.diagonal ![1 / 2, 0] := by
    rw [hQinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_two]
  have hInv : Λ⁻¹ = Γ⁻¹ + Fᵀ * Qtilde⁻¹ * F := by
    rw [hFQF, hΓinv]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Λ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hNotUnit : ¬ IsUnit (Fᵀ * Qtilde⁻¹ * F) := by
    rw [hFQF, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    norm_num
  exact ⟨Γ, Λ, F, Qtilde, H, Rtilde, hΓ, hΛ, hInv, hNotUnit,
    appendixB_cancellation_unconditional F Qtilde H Rtilde hΓ hΛ hInv⟩

end AppendixBCancellation

end RTSSmootherOperators

end Papers.arxiv_2404_15359
