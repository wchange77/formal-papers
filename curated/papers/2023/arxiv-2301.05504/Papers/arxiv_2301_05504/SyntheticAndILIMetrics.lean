module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen A Falconer, David J. B. Lloyd,
   Naratip Santitissadeekorn, "Combining Dynamic Mode Decomposition with Ensemble Kalman
   Filtering for Tracking and Forecasting", arXiv:2301.05504 (v1), https://arxiv.org/abs/2301.05504,
   DOI: https://doi.org/10.1016/j.physd.2023.133741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.FinTwo

/-!
# Synthetic Dynamical Systems, Perron–Frobenius Pandemic Model, and ILI Forecast Metrics

Formalization of the synthetic dynamical models and real-world Influenza-like Illness (ILI)
evaluation metrics from `dave_template.tex` (`arXiv:2301.05504v1`):

1. **Time-varying 2D rotation system** (Section 3.1, `\eqref{eqn:xk+1=rotx}` and lines
   478–525): the planar rotation operator `Papers.arxiv_2301_05504.rotMat2`, its `SO(2)`
   orthogonality and unit-determinant properties, the 500-step linear angle schedule
   `Papers.arxiv_2301_05504.rotAngleSchedule` (0-indexed `0..499` corresponding to 1-indexed
   `1..500`), unit-norm state trajectory `Papers.arxiv_2301_05504.rotStateSeq`, and exact
   complex eigenpair diagonalization via `Papers.arxiv_2301_05504.rotEigVecPlus`,
   `Papers.arxiv_2301_05504.rotEigVecMinus`, and `Papers.arxiv_2301_05504.rotModeMatrix`.
2. **Normalized Perron–Frobenius pandemic model** (Section 3.3, lines 620–640): the 1000-step
   linear reproduction-number schedule `Papers.arxiv_2301_05504.pandemicGammaSchedule`
   (0-indexed `0..999` corresponding to 1-indexed `1..1000`), Perron-normalized matrix
   `Papers.arxiv_2301_05504.pandemicNormMatrix`, state recursion
   `Papers.arxiv_2301_05504.pandemicStateSeq`, spectral-radius normalization theorems,
   unconditional subcritical geometric decay
   (`Papers.arxiv_2301_05504.pandemic_subcritical_decay`), supercritical exponential growth
   (`Papers.arxiv_2301_05504.pandemic_supercritical_growth`), and a concrete non-symmetric
   `Fin 3` witness (`Papers.arxiv_2301_05504.pandemicWitnessMatrix`,
   `Papers.arxiv_2301_05504.pandemic_fin_three_witness`).
3. **ILI log-shift transform and FluSight forecast metrics** (Section 4.2, lines 748–757, and
   Section 4.4, lines 849–850): the positivity-preserving log-shift bijection
   `Papers.arxiv_2301_05504.iliLogShift` / `Papers.arxiv_2301_05504.iliLogUnshift`
   (including the 40-stratum specialization `Papers.arxiv_2301_05504.iliLogShift_fin40`), mean
   squared error `Papers.arxiv_2301_05504.iliMSE`, FluSight `± 0.5` accuracy criterion
   `Papers.arxiv_2301_05504.fluSightAccurate`, and geometric-average log score
   `Papers.arxiv_2301_05504.fluSightLogScore`.

## Main declarations

* `Papers.arxiv_2301_05504.rotMat2`, `Papers.arxiv_2301_05504.rotMat2_transpose_mul_self`,
  `Papers.arxiv_2301_05504.rotMat2_det`,
  `Papers.arxiv_2301_05504.rotMat2_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2301_05504.rotAngleSchedule`,
  `Papers.arxiv_2301_05504.rotAngleSchedule_zero`,
  `Papers.arxiv_2301_05504.rotAngleSchedule_499`,
  `Papers.arxiv_2301_05504.rotAngleSchedule_strictMono`,
  `Papers.arxiv_2301_05504.rotAngleSchedule_mem_Icc`,
  `Papers.arxiv_2301_05504.rotStateSeq`, `Papers.arxiv_2301_05504.rotStateSeq_norm_sq`,
  `Papers.arxiv_2301_05504.rotEigVecPlus`, `Papers.arxiv_2301_05504.rotEigVecMinus`,
  `Papers.arxiv_2301_05504.rotModeMatrix`, `Papers.arxiv_2301_05504.rotMat2_map_mulVec_plus`,
  `Papers.arxiv_2301_05504.rotMat2_map_mulVec_minus`,
  `Papers.arxiv_2301_05504.rotMat2_complex_diag`,
  `Papers.arxiv_2301_05504.isUnit_rotModeMatrix`,
  `Papers.arxiv_2301_05504.rotModeMatrix_mul_diagonal_mul_inv`,
  `Papers.arxiv_2301_05504.rotModeMatrix_inv_mul_rotMat2_mul`,
  `Papers.arxiv_2301_05504.rotMat2_pow_complex_diag`,
  `Papers.arxiv_2301_05504.finTwoToUnit_rotMat2`.
* `Papers.arxiv_2301_05504.pandemicGammaSchedule`,
  `Papers.arxiv_2301_05504.pandemicGammaSchedule_zero`,
  `Papers.arxiv_2301_05504.pandemicGammaSchedule_999`,
  `Papers.arxiv_2301_05504.pandemicGammaSchedule_strictAnti`,
  `Papers.arxiv_2301_05504.one_lt_pandemicGammaSchedule_iff`,
  `Papers.arxiv_2301_05504.pandemicGammaSchedule_lt_one_iff`,
  `Papers.arxiv_2301_05504.pandemicNormMatrix`,
  `Papers.arxiv_2301_05504.pandemicStateSeq`, `Papers.arxiv_2301_05504.perronRoot_pos_of_pos`,
  `Papers.arxiv_2301_05504.perronRoot_smul_nonneg`,
  `Papers.arxiv_2301_05504.perronRoot_pandemicNormMatrix`,
  `Papers.arxiv_2301_05504.perronRoot_smul_pandemicNormMatrix`,
  `Papers.arxiv_2301_05504.pandemic_subcritical_decay`,
  `Papers.arxiv_2301_05504.pandemic_supercritical_growth`,
  `Papers.arxiv_2301_05504.tendsto_pandemic_supercritical`,
  `Papers.arxiv_2301_05504.pandemicWitnessMatrix`,
  `Papers.arxiv_2301_05504.pandemic_fin_three_witness`.
* `Papers.arxiv_2301_05504.iliLogShift`, `Papers.arxiv_2301_05504.iliLogUnshift`,
  `Papers.arxiv_2301_05504.iliLogShift_nonneg`,
  `Papers.arxiv_2301_05504.iliLogUnshift_nonneg`,
  `Papers.arxiv_2301_05504.iliLogUnshift_iliLogShift`,
  `Papers.arxiv_2301_05504.iliLogShift_iliLogUnshift`,
  `Papers.arxiv_2301_05504.iliLogShift_fin40`, `Papers.arxiv_2301_05504.iliMSE`,
  `Papers.arxiv_2301_05504.iliMSE_eq_sum_div`, `Papers.arxiv_2301_05504.iliMSE_nonneg`,
  `Papers.arxiv_2301_05504.iliMSE_eq_zero_iff`, `Papers.arxiv_2301_05504.fluSightAccurate`,
  `Papers.arxiv_2301_05504.fluSightAccurate_iff_mem_Icc`,
  `Papers.arxiv_2301_05504.fluSightLogScore`,
  `Papers.arxiv_2301_05504.fluSightLogScore_eq_exp_sum_div`,
  `Papers.arxiv_2301_05504.fluSightLogScore_pos`,
  `Papers.arxiv_2301_05504.fluSightLogScore_le_one`,
  `Papers.arxiv_2301_05504.fluSightLogScore_pow_card`,
  `Papers.arxiv_2301_05504.fluSightLogScore_mono`,
  `Papers.arxiv_2301_05504.fluSightLogScore_const`.

## Source correspondence

* `dave_template.tex`:
  * Section 3.1 (`\eqref{eqn:xk+1=rotx}`, lines 478–495, 518–525):
    `Papers.arxiv_2301_05504.rotMat2`, `Papers.arxiv_2301_05504.rotAngleSchedule`,
    `Papers.arxiv_2301_05504.rotStateSeq`, `Papers.arxiv_2301_05504.rotEigVecPlus`,
    `Papers.arxiv_2301_05504.rotEigVecMinus`, `Papers.arxiv_2301_05504.rotModeMatrix`,
    `Papers.arxiv_2301_05504.rotMat2_complex_diag`,
    `Papers.arxiv_2301_05504.rotModeMatrix_mul_diagonal_mul_inv`.
  * Section 3.3 (lines 620–640):
    `Papers.arxiv_2301_05504.pandemicGammaSchedule`,
    `Papers.arxiv_2301_05504.pandemicNormMatrix`,
    `Papers.arxiv_2301_05504.pandemicStateSeq`,
    `Papers.arxiv_2301_05504.perronRoot_pandemicNormMatrix`,
    `Papers.arxiv_2301_05504.pandemic_subcritical_decay`,
    `Papers.arxiv_2301_05504.pandemic_supercritical_growth`,
    `Papers.arxiv_2301_05504.pandemic_fin_three_witness`.
  * Section 4.2 (lines 748–757) and Section 4.4 (lines 849–850):
    `Papers.arxiv_2301_05504.iliLogShift`, `Papers.arxiv_2301_05504.iliLogUnshift`,
    `Papers.arxiv_2301_05504.iliLogShift_fin40`, `Papers.arxiv_2301_05504.iliMSE`,
    `Papers.arxiv_2301_05504.fluSightAccurate`,
    `Papers.arxiv_2301_05504.fluSightLogScore`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_05504

open Filter Matrix
open scoped Matrix Topology

/-! ### Section 3.1: Time-Varying 2D Rotation Model -/

section RotationModel

/-- Planar `2 × 2` rotation matrix $R(\theta) = \begin{bmatrix} \cos \theta & -\sin \theta \\
\sin \theta & \cos \theta \end{bmatrix}$. -/
noncomputable def rotMat2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ)

/-- Definitional unfolding of `rotMat2`. -/
lemma rotMat2_def (θ : ℝ) :
    rotMat2 θ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ) := rfl

/-- Entrywise evaluation of `rotMat2 θ`. -/
@[simp, grind =] lemma rotMat2_apply (θ : ℝ) (i j : Fin 2) :
    rotMat2 θ i j =
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ) := rfl

/-- Orthogonality of `rotMat2 θ`: $R(\theta)^\top R(\theta) = I_2$. -/
theorem rotMat2_transpose_mul_self (θ : ℝ) : (rotMat2 θ)ᵀ * rotMat2 θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two,
      rotMat2_apply, Fin.isValue] <;> norm_num
  · simpa only [← sq] using Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · simpa only [← sq, add_comm] using Real.cos_sq_add_sin_sq θ

/-- The `2 × 2` rotation matrix `rotMat2 θ` has determinant `1`. -/
theorem rotMat2_det (θ : ℝ) : (rotMat2 θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotMat2_apply, Fin.isValue]
  norm_num
  simpa only [← sq, neg_mul, mul_neg, sub_neg_eq_add] using Real.cos_sq_add_sin_sq θ

/-- The `2 × 2` rotation matrix `rotMat2 θ` belongs to `SO(2, ℝ)`. -/
theorem rotMat2_mem_specialOrthogonalGroup (θ : ℝ) :
    rotMat2 θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  simp only [rotMat2_apply, Fin.isValue]
  norm_num

private lemma rotMat2_mulVec_norm_sq (θ : ℝ) (x : Fin 2 → ℝ) :
    (rotMat2 θ *ᵥ x) 0 ^ 2 + (rotMat2 θ *ᵥ x) 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotMat2_apply, Fin.isValue]
  norm_num
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  nlinarith [sq (x 0), sq (x 1)]

/-- Linearly increasing rotation angle schedule $\theta_k = \pi/64 + \frac{k (7\pi/64)}{499}$
in 0-based indexing (`k = 0, ..., 499` corresponding to 1-based `k = 1, ..., 500`). -/
noncomputable def rotAngleSchedule (k : ℕ) : ℝ :=
  Real.pi / 64 + (k : ℝ) * (7 * Real.pi / 64) / 499

/-- Definitional unfolding of `rotAngleSchedule`. -/
lemma rotAngleSchedule_def (k : ℕ) :
    rotAngleSchedule k = Real.pi / 64 + (k : ℝ) * (7 * Real.pi / 64) / 499 := rfl

/-- Initial rotation angle $\theta_0 = \pi / 64$. -/
@[simp] theorem rotAngleSchedule_zero : rotAngleSchedule 0 = Real.pi / 64 := by
  simp [rotAngleSchedule_def]

/-- Terminal rotation angle $\theta_{499} = \pi / 8$ at the 500th step. -/
@[simp] theorem rotAngleSchedule_499 : rotAngleSchedule 499 = Real.pi / 8 := by
  rw [rotAngleSchedule_def]
  ring

/-- The rotation angle schedule `rotAngleSchedule` is strictly increasing. -/
theorem rotAngleSchedule_strictMono : StrictMono rotAngleSchedule := by
  intro a b hab
  rw [rotAngleSchedule_def, rotAngleSchedule_def]
  have hpi : 0 < 7 * Real.pi / 64 / 499 := by positivity [Real.pi_pos]
  have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  nlinarith

/-- For `k ≤ 499`, `rotAngleSchedule k` lies in `[\pi / 64, \pi / 8]`. -/
theorem rotAngleSchedule_mem_Icc {k : ℕ} (hk : k ≤ 499) :
    rotAngleSchedule k ∈ Set.Icc (Real.pi / 64) (Real.pi / 8) := by
  refine ⟨?_, ?_⟩
  · rw [← rotAngleSchedule_zero]
    exact rotAngleSchedule_strictMono.monotone (Nat.zero_le k)
  · rw [← rotAngleSchedule_499]
    exact rotAngleSchedule_strictMono.monotone hk

/-- State sequence `x_k` of the 2D time-varying rotation system with `x_0 = [1, 0]^T` and
`x_{k+1} = rotMat2 (rotAngleSchedule k) *ᵥ x_k` (0-indexed). -/
noncomputable def rotStateSeq : ℕ → Fin 2 → ℝ
  | 0 => ![1, 0]
  | k + 1 => rotMat2 (rotAngleSchedule k) *ᵥ rotStateSeq k

/-- Initial state of `rotStateSeq`. -/
@[simp, grind =] theorem rotStateSeq_zero : rotStateSeq 0 = ![1, 0] := rfl

/-- One-step update of `rotStateSeq`. -/
@[simp, grind =] theorem rotStateSeq_succ (k : ℕ) :
    rotStateSeq (k + 1) = rotMat2 (rotAngleSchedule k) *ᵥ rotStateSeq k := rfl

/-- Every state of `rotStateSeq` lies on the Euclidean unit circle in $\mathbb{R}^2$. -/
theorem rotStateSeq_norm_sq (k : ℕ) :
    rotStateSeq k 0 ^ 2 + rotStateSeq k 1 ^ 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rotStateSeq_succ, rotMat2_mulVec_norm_sq, ih]

/-- Complex eigenvector $v_+ = [1, -i]^T$ of `rotMat2 θ` associated to $e^{i\theta}$. -/
def rotEigVecPlus : Fin 2 → ℂ := ![1, -Complex.I]

/-- Definitional unfolding of `rotEigVecPlus`. -/
lemma rotEigVecPlus_def : rotEigVecPlus = ![1, -Complex.I] := rfl

/-- Pointwise evaluation of `rotEigVecPlus`. -/
@[simp, grind =] lemma rotEigVecPlus_apply (i : Fin 2) :
    rotEigVecPlus i = ![1, -Complex.I] i := rfl

/-- Complex eigenvector $v_- = [1, i]^T$ of `rotMat2 θ` associated to $e^{-i\theta}$. -/
def rotEigVecMinus : Fin 2 → ℂ := ![1, Complex.I]

/-- Definitional unfolding of `rotEigVecMinus`. -/
lemma rotEigVecMinus_def : rotEigVecMinus = ![1, Complex.I] := rfl

/-- Pointwise evaluation of `rotEigVecMinus`. -/
@[simp, grind =] lemma rotEigVecMinus_apply (i : Fin 2) :
    rotEigVecMinus i = ![1, Complex.I] i := rfl

/-- Complex modal matrix $\Phi = [v_+, v_-]$ diagonalizing `rotMat2 θ`. -/
def rotModeMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then rotEigVecPlus i else rotEigVecMinus i

/-- Definitional unfolding of `rotModeMatrix`. -/
lemma rotModeMatrix_def :
    rotModeMatrix = Matrix.of fun i j ↦ if j = 0 then rotEigVecPlus i else rotEigVecMinus i :=
  rfl

/-- Entrywise evaluation of `rotModeMatrix`. -/
@[simp, grind =] lemma rotModeMatrix_apply (i j : Fin 2) :
    rotModeMatrix i j = if j = 0 then rotEigVecPlus i else rotEigVecMinus i := rfl

/-- `rotEigVecPlus` is an eigenvector of `(rotMat2 θ).map Complex.ofReal` with eigenvalue
`Complex.exp (θ * Complex.I)`. -/
theorem rotMat2_map_mulVec_plus (θ : ℝ) :
    (rotMat2 θ).map Complex.ofReal *ᵥ rotEigVecPlus =
      Complex.exp ((θ : ℂ) * Complex.I) • rotEigVecPlus := by
  rw [Complex.exp_mul_I]
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, rotMat2_apply,
      rotEigVecPlus_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, rotMat2_apply,
      rotEigVecPlus_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
    calc Complex.sin (θ : ℂ) + -(Complex.cos (θ : ℂ) * Complex.I)
        = -(Complex.cos (θ : ℂ) * Complex.I) - Complex.sin (θ : ℂ) * (Complex.I * Complex.I) := by
            rw [Complex.I_mul_I]; ring
      _ = -((Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) * Complex.I) := by ring

/-- `rotEigVecMinus` is an eigenvector of `(rotMat2 θ).map Complex.ofReal` with eigenvalue
`Complex.exp (-θ * Complex.I)`. -/
theorem rotMat2_map_mulVec_minus (θ : ℝ) :
    (rotMat2 θ).map Complex.ofReal *ᵥ rotEigVecMinus =
      Complex.exp (-(θ : ℂ) * Complex.I) • rotEigVecMinus := by
  have hexp : Complex.exp (-(θ : ℂ) * Complex.I) =
      Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, show ((-θ : ℝ) : ℂ) = -(θ : ℂ) by push_cast; rfl,
      Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hexp]
  ext i
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, rotMat2_apply,
      rotEigVecMinus_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, rotMat2_apply,
      rotEigVecMinus_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
    calc Complex.sin (θ : ℂ) + Complex.cos (θ : ℂ) * Complex.I
        = Complex.cos (θ : ℂ) * Complex.I - Complex.sin (θ : ℂ) * (Complex.I * Complex.I) := by
            rw [Complex.I_mul_I]; ring
      _ = (Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I) * Complex.I := by ring

/-- Modal intertwining identity $R(\theta) \Phi = \Phi \mathrm{diag}(e^{i\theta}, e^{-i\theta})$
over $\mathbb{C}$. -/
theorem rotMat2_complex_diag (θ : ℝ) :
    (rotMat2 θ).map Complex.ofReal * rotModeMatrix =
      rotModeMatrix *
        Matrix.diagonal ![Complex.exp ((θ : ℂ) * Complex.I),
          Complex.exp (-(θ : ℂ) * Complex.I)] := by
  ext i j
  have hp := congrFun (rotMat2_map_mulVec_plus θ) i
  have hm := congrFun (rotMat2_map_mulVec_minus θ) i
  fin_cases j
  · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotModeMatrix_apply,
      Matrix.diagonal_apply, mul_comm] using hp
  · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rotModeMatrix_apply,
      Matrix.diagonal_apply, mul_comm] using hm

/-- The complex modal matrix `rotModeMatrix` is invertible (with determinant `2 * Complex.I`). -/
theorem isUnit_rotModeMatrix : IsUnit rotModeMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp only [rotModeMatrix_apply, rotEigVecPlus_apply, rotEigVecMinus_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Exact complex spectral factorization $\Phi \mathrm{diag}(e^{i\theta}, e^{-i\theta})
\Phi^{-1} = R(\theta)$ of the 2D rotation matrix. -/
theorem rotModeMatrix_mul_diagonal_mul_inv (θ : ℝ) :
    rotModeMatrix *
        Matrix.diagonal ![Complex.exp ((θ : ℂ) * Complex.I),
          Complex.exp (-(θ : ℂ) * Complex.I)] *
        rotModeMatrix⁻¹ =
      (rotMat2 θ).map Complex.ofReal := by
  rw [← rotMat2_complex_diag θ, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp isUnit_rotModeMatrix),
    Matrix.mul_one]

/-- Conjugated complex diagonalization $\Phi^{-1} R(\theta) \Phi =
\mathrm{diag}(e^{i\theta}, e^{-i\theta})$. -/
theorem rotModeMatrix_inv_mul_rotMat2_mul (θ : ℝ) :
    rotModeMatrix⁻¹ * (rotMat2 θ).map Complex.ofReal * rotModeMatrix =
      Matrix.diagonal ![Complex.exp ((θ : ℂ) * Complex.I),
        Complex.exp (-(θ : ℂ) * Complex.I)] := by
  rw [Matrix.mul_assoc, rotMat2_complex_diag θ, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp isUnit_rotModeMatrix),
    Matrix.one_mul]

/-- Exact $p$-step power factorization $R(\theta)^p = \Phi \, \mathrm{diag}(e^{i\theta},
e^{-i\theta})^p \, \Phi^{-1}$ over $\mathbb{C}$. -/
theorem rotMat2_pow_complex_diag (θ : ℝ) (p : ℕ) :
    ((rotMat2 θ).map Complex.ofReal) ^ p =
      rotModeMatrix *
        (Matrix.diagonal ![Complex.exp ((θ : ℂ) * Complex.I),
          Complex.exp (-(θ : ℂ) * Complex.I)]) ^ p *
        rotModeMatrix⁻¹ := by
  have hunit : IsUnit rotModeMatrix.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp isUnit_rotModeMatrix
  set D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![Complex.exp ((θ : ℂ) * Complex.I), Complex.exp (-(θ : ℂ) * Complex.I)]
  have hstep : rotModeMatrix⁻¹ * (rotModeMatrix * D * rotModeMatrix⁻¹) = D * rotModeMatrix⁻¹ := by
    rw [Matrix.mul_assoc rotModeMatrix D, ← Matrix.mul_assoc rotModeMatrix⁻¹ rotModeMatrix,
      Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  induction p with
  | zero =>
    simp [Matrix.mul_nonsing_inv _ hunit]
  | succ p ih =>
    rw [pow_succ, ih, pow_succ, ← rotModeMatrix_mul_diagonal_mul_inv θ,
      Matrix.mul_assoc (rotModeMatrix * D ^ p), hstep]
    simp only [Matrix.mul_assoc]

/-- Applying `Matrix.SpecialOrthogonalGroup.finTwoToUnit` to the complexified rotation
matrix `rotMat2 θ` extracts the complex eigenvalue `Complex.exp (-θ * Complex.I)`. -/
theorem finTwoToUnit_rotMat2 (θ : ℝ) :
    (Matrix.SpecialOrthogonalGroup.finTwoToUnit Complex.I Complex.I_sq
      (Matrix.SpecialOrthogonalGroup.map Complex.ofRealHom
        ⟨rotMat2 θ, rotMat2_mem_specialOrthogonalGroup θ⟩) : ℂ) =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [Matrix.SpecialOrthogonalGroup.coe_finTwoToUnit,
    Matrix.SpecialOrthogonalGroup.coe_map]
  have hexp : Complex.exp (-(θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + Complex.I * -(Real.sin θ : ℂ) := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  simpa [rotMat2_apply] using hexp.symm

end RotationModel

/-! ### Section 3.3: Normalized Perron–Frobenius Pandemic Model -/

section PandemicModel

/-- Linearly decreasing growth multiplier $\gamma_k = 1.01 - \frac{0.02 k}{999}$ in 0-based
indexing (`k = 0, ..., 999` corresponding to 1-based `k = 1, ..., 1000`). -/
noncomputable def pandemicGammaSchedule (k : ℕ) : ℝ :=
  1.01 - 0.02 * (k : ℝ) / 999

/-- Definitional unfolding of `pandemicGammaSchedule`. -/
lemma pandemicGammaSchedule_def (k : ℕ) :
    pandemicGammaSchedule k = 1.01 - 0.02 * (k : ℝ) / 999 := rfl

/-- Initial growth multiplier $\gamma_0 = 1.01$. -/
@[simp] theorem pandemicGammaSchedule_zero : pandemicGammaSchedule 0 = (1.01 : ℝ) := by
  simp [pandemicGammaSchedule_def]

/-- Terminal growth multiplier $\gamma_{999} = 0.99$. -/
@[simp] theorem pandemicGammaSchedule_999 : pandemicGammaSchedule 999 = (0.99 : ℝ) := by
  rw [pandemicGammaSchedule_def]
  norm_num

/-- The pandemic multiplier schedule `pandemicGammaSchedule` is strictly decreasing. -/
theorem pandemicGammaSchedule_strictAnti : StrictAnti pandemicGammaSchedule := by
  intro a b hab
  rw [pandemicGammaSchedule_def, pandemicGammaSchedule_def]
  have hlt : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  nlinarith

/-- The multiplier `pandemicGammaSchedule k` is supercritical (`> 1`) iff `k ≤ 499`. -/
theorem one_lt_pandemicGammaSchedule_iff {k : ℕ} :
    1 < pandemicGammaSchedule k ↔ k ≤ 499 := by
  rw [pandemicGammaSchedule_def]
  constructor
  · intro h
    by_contra hk
    have hk500 : (500 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hk
    linarith
  · intro hk
    have hk499 : (k : ℝ) ≤ 499 := by exact_mod_cast hk
    linarith

/-- The multiplier `pandemicGammaSchedule k` is subcritical (`< 1`) iff `500 ≤ k`. -/
theorem pandemicGammaSchedule_lt_one_iff {k : ℕ} :
    pandemicGammaSchedule k < 1 ↔ 500 ≤ k := by
  rw [pandemicGammaSchedule_def]
  constructor
  · intro h
    by_contra hk
    have hk499 : (k : ℝ) ≤ 499 := by
      have : k < 500 := Nat.lt_of_not_ge hk
      exact_mod_cast Nat.lt_succ_iff.mp this
    linarith
  · intro hk
    have hk500 : (500 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith

/-- Perron-normalized matrix $\hat{A} = \rho(A)^{-1} A$ for a square real matrix `A`. -/
noncomputable def pandemicNormMatrix {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    Matrix n n ℝ :=
  (Matrix.perronRoot A)⁻¹ • A

/-- Definitional unfolding of `pandemicNormMatrix`. -/
lemma pandemicNormMatrix_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    pandemicNormMatrix A = (Matrix.perronRoot A)⁻¹ • A := rfl

/-- Entrywise evaluation of `pandemicNormMatrix A`. -/
@[simp, grind =] lemma pandemicNormMatrix_apply {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (i j : n) :
    pandemicNormMatrix A i j = (Matrix.perronRoot A)⁻¹ * A i j := rfl

/-- Pandemic state sequence `x_k` in $\mathbb{R}^3$ with initial state `[1, 1, 1]^T` and
update `x_{k+1} = (pandemicGammaSchedule k • pandemicNormMatrix A) *ᵥ x_k`. -/
noncomputable def pandemicStateSeq (A : Matrix (Fin 3) (Fin 3) ℝ) : ℕ → Fin 3 → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => (pandemicGammaSchedule k • pandemicNormMatrix A) *ᵥ pandemicStateSeq A k

/-- Initial state of `pandemicStateSeq`. -/
@[simp, grind =] theorem pandemicStateSeq_zero (A : Matrix (Fin 3) (Fin 3) ℝ) :
    pandemicStateSeq A 0 = fun _ ↦ 1 := rfl

/-- One-step update of `pandemicStateSeq`. -/
@[simp, grind =] theorem pandemicStateSeq_succ (A : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    pandemicStateSeq A (k + 1) =
      (pandemicGammaSchedule k • pandemicNormMatrix A) *ᵥ pandemicStateSeq A k := rfl

/-- Every entrywise strictly positive square matrix on a nonempty finite index type has strictly
positive `perronRoot`. -/
theorem perronRoot_pos_of_pos {n : Type*} [Fintype n] [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 < A i j) : 0 < Matrix.perronRoot A := by
  obtain ⟨r, hr, v, hv, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_pos hA
  have hspec := Matrix.spectralRadius_eq_of_mulVec_eq_smul (fun i j ↦ (hA i j).le) hv hAv
  rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr.le]
  exact hr

private lemma map_ofReal_smul_eq {n : Type*} (c : ℝ) (A : Matrix n n ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
  ext i j
  simp

/-- Nonnegative scalar homogeneity of `Matrix.perronRoot`: for any real square matrix `A` and
`0 ≤ c`, `Matrix.perronRoot (c • A) = c * Matrix.perronRoot A`. -/
theorem perronRoot_smul_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℝ) {c : ℝ}
    (hc : 0 ≤ c) : Matrix.perronRoot (c • A) = c * Matrix.perronRoot A := by
  classical
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius, map_ofReal_smul_eq]
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [gelfandRadius_zero]
  · set M : Matrix n n ℂ := A.map Complex.ofReal
    have hpow : ∀ᶠ k : ℕ in atTop, ‖((c : ℂ) • M) ^ k‖ ^ (k : ℝ)⁻¹ =
        c * (‖M ^ k‖ ^ (k : ℝ)⁻¹) := by
      filter_upwards [eventually_ne_atTop 0] with k hk
      have hsmul : ((c : ℂ) • M) ^ k = ((c : ℂ) ^ k) • (M ^ k) := by
        rw [smul_pow]
      rw [hsmul, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc]
      rw [Real.mul_rpow (pow_nonneg hc k) (norm_nonneg _),
        Real.pow_rpow_inv_natCast hc hk]
    have ht1 : Tendsto (fun k : ℕ ↦ ‖((c : ℂ) • M) ^ k‖ ^ (k : ℝ)⁻¹)
        atTop (𝓝 (gelfandRadius ((c : ℂ) • M))) :=
      tendsto_gelfandRadius ((c : ℂ) • M)
    have ht2 : Tendsto (fun k : ℕ ↦ c * (‖M ^ k‖ ^ (k : ℝ)⁻¹))
        atTop (𝓝 (c * gelfandRadius M)) :=
      (tendsto_gelfandRadius M).const_mul c
    have ht1' : Tendsto (fun k : ℕ ↦ c * (‖M ^ k‖ ^ (k : ℝ)⁻¹))
        atTop (𝓝 (gelfandRadius ((c : ℂ) • M))) :=
      ht1.congr' hpow
    exact tendsto_nhds_unique ht1' ht2

/-- Normalization identity: for any entrywise strictly positive matrix `A`, `pandemicNormMatrix A`
has Perron root `1`. -/
theorem perronRoot_pandemicNormMatrix {n : Type*} [Fintype n] [Nonempty n] {A : Matrix n n ℝ}
    (hA : ∀ i j, 0 < A i j) : Matrix.perronRoot (pandemicNormMatrix A) = 1 := by
  have hpos : 0 < Matrix.perronRoot A := perronRoot_pos_of_pos hA
  rw [pandemicNormMatrix_def, perronRoot_smul_nonneg A (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Scaling the normalized pandemic matrix by `γ ≥ 0` sets its Perron root to `γ`. -/
theorem perronRoot_smul_pandemicNormMatrix {n : Type*} [Fintype n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j) {γ : ℝ} (hγ : 0 ≤ γ) :
    Matrix.perronRoot (γ • pandemicNormMatrix A) = γ := by
  rw [perronRoot_smul_nonneg (pandemicNormMatrix A) hγ, perronRoot_pandemicNormMatrix hA, mul_one]

/-- Unconditional subcritical geometric decay: when `0 ≤ γ < 1`, every trajectory of
`γ • pandemicNormMatrix A` decays geometrically to `0` at a rate `ρ ∈ (0, 1)` independent of
`x₀` and `k`. -/
theorem pandemic_subcritical_decay {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (k : ℕ) (x₀ : n → ℝ) (i : n),
      |((γ • pandemicNormMatrix A) ^ k *ᵥ x₀) i| ≤ C * (∑ j, |x₀ j|) * ρ ^ k := by
  have hroot : Matrix.perronRoot (γ • pandemicNormMatrix A) < 1 := by
    rw [perronRoot_smul_pandemicNormMatrix hA hγ0]
    exact hγ1
  obtain ⟨C, hC, ρ, hρ, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hroot
  refine ⟨C, hC, ρ, hρ, fun k x₀ i ↦ ?_⟩
  rw [Matrix.mulVec, dotProduct]
  calc |∑ j, ((γ • pandemicNormMatrix A) ^ k) i j * x₀ j|
      ≤ ∑ j, |((γ • pandemicNormMatrix A) ^ k) i j * x₀ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |((γ • pandemicNormMatrix A) ^ k) i j| * |x₀ j| :=
        Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j, (C * ρ ^ k) * |x₀ j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hbound k i j) (abs_nonneg _)
    _ = C * (∑ j, |x₀ j|) * ρ ^ k := by rw [← Finset.mul_sum]; ring

private lemma pow_mulVec_eq_pow_smul' {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) {v : n → ℝ} {γ : ℝ} (hBv : B *ᵥ v = γ • v) (k : ℕ) :
    (B ^ k) *ᵥ v = (γ ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul, mul_comm,
      ← pow_succ']

/-- Supercritical exponential growth: when `1 < γ` and `x₀` is entrywise strictly positive,
every coordinate of `(γ • pandemicNormMatrix A) ^ k *ᵥ x₀` grows at least like `c * γ ^ k`
for some `c > 0`. -/
theorem pandemic_supercritical_growth {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j) {γ : ℝ} (hγ : 1 < γ)
    {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) :
    ∃ c > 0, ∀ (k : ℕ) (i : n), c * γ ^ k ≤ ((γ • pandemicNormMatrix A) ^ k *ᵥ x₀) i := by
  obtain ⟨r, -, v, hv, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_pos hA
  have hspec := Matrix.spectralRadius_eq_of_mulVec_eq_smul (fun i j ↦ (hA i j).le) hv hAv
  have hperron : Matrix.perronRoot A = r := by
    have hApos := perronRoot_pos_of_pos hA
    rw [Matrix.perronRoot_def, hspec] at hApos ⊢
    exact ENNReal.toReal_ofReal (by
      by_contra hrn
      have hrle : r ≤ 0 := le_of_not_ge hrn
      simp [ENNReal.ofReal_eq_zero.mpr hrle] at hApos)
  have hBv : (γ • pandemicNormMatrix A) *ᵥ v = γ • v := by
    rw [Matrix.smul_mulVec, pandemicNormMatrix_def, Matrix.smul_mulVec, hAv,
      hperron, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀, mul_one]
    intro hr0
    rw [hr0, zero_smul] at hAv
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have h0 : 0 < (A *ᵥ v) i₀ := by
      refine Finset.sum_pos (fun j _ ↦ mul_pos (hA i₀ j) (hv j)) Finset.univ_nonempty
    rw [hAv] at h0
    exact lt_irrefl 0 h0
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ x₀ j / v j)
  have hm : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ div_pos (hx₀ j) (hv j)
  have hmv : ∀ j : n, (m • v) j ≤ x₀ j := fun j ↦ by
    have hj : m ≤ x₀ j / v j := Finset.inf'_le _ (Finset.mem_univ j)
    simpa only [Pi.smul_apply, smul_eq_mul] using (le_div_iff₀ (hv j)).mp hj
  set vmin : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  have hvmin : 0 < vmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hv j
  have hBnn : ∀ i j, 0 ≤ (γ • pandemicNormMatrix A) i j := fun i j ↦ by
    have hγpos : 0 < γ := lt_trans zero_lt_one hγ
    have hrootpos : 0 < Matrix.perronRoot A := perronRoot_pos_of_pos hA
    exact mul_nonneg hγpos.le (mul_nonneg (inv_nonneg.mpr hrootpos.le) (hA i j).le)
  refine ⟨m * vmin, mul_pos hm hvmin, fun k i ↦ ?_⟩
  have hpow_nn : ∀ a b, 0 ≤ ((γ • pandemicNormMatrix A) ^ k) a b :=
    Matrix.pow_apply_nonneg hBnn k
  have hmono := Matrix.mulVec_mono hpow_nn hmv i
  rw [Matrix.mulVec_smul, pow_mulVec_eq_pow_smul' _ hBv k] at hmono
  have hvle : vmin ≤ v i := Finset.inf'_le _ (Finset.mem_univ i)
  have hγk : 0 ≤ γ ^ k := pow_nonneg (lt_trans zero_lt_one hγ).le k
  calc (m * vmin) * γ ^ k = m * (γ ^ k * vmin) := by ring
    _ ≤ m * (γ ^ k * v i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvle hγk) hm.le
    _ = (m • (γ ^ k • v)) i := by simp [smul_eq_mul]
    _ ≤ ((γ • pandemicNormMatrix A) ^ k *ᵥ x₀) i := hmono

/-- Divergence to `+∞` of every coordinate in the supercritical regime `1 < γ` from a strictly
positive initial state. -/
theorem tendsto_pandemic_supercritical {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : ∀ i j, 0 < A i j) {γ : ℝ} (hγ : 1 < γ)
    {x₀ : n → ℝ} (hx₀ : ∀ i, 0 < x₀ i) (i : n) :
    Tendsto (fun k : ℕ ↦ ((γ • pandemicNormMatrix A) ^ k *ᵥ x₀) i) atTop atTop := by
  obtain ⟨c, hc, hbound⟩ := pandemic_supercritical_growth hA hγ hx₀
  have hlim : Tendsto (fun k : ℕ ↦ c * γ ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hγ).const_mul_atTop hc
  exact tendsto_atTop_mono (fun k ↦ hbound k i) hlim

/-- Concrete non-symmetric `3 × 3` matrix with entries strictly in `(0, 1)` serving as a
non-degenerate pandemic dynamics witness. -/
noncomputable def pandemicWitnessMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 2 | 0, 1 => 1 / 6 | 0, 2 => 1 / 8
    | 1, 0 => 1 / 3 | 1, 1 => 1 / 4 | 1, 2 => 1 / 6
    | 2, 0 => 1 / 5 | 2, 1 => 2 / 5 | 2, 2 => 1 / 4

/-- Definitional unfolding of `pandemicWitnessMatrix`. -/
lemma pandemicWitnessMatrix_def :
    pandemicWitnessMatrix = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 / 2 | 0, 1 => 1 / 6 | 0, 2 => 1 / 8
      | 1, 0 => 1 / 3 | 1, 1 => 1 / 4 | 1, 2 => 1 / 6
      | 2, 0 => 1 / 5 | 2, 1 => 2 / 5 | 2, 2 => 1 / 4 := rfl

private lemma pandemicWitnessMatrix_pos (i j : Fin 3) : 0 < pandemicWitnessMatrix i j := by
  fin_cases i <;> fin_cases j <;> norm_num [pandemicWitnessMatrix]

/-- Concrete `Fin 3` witness verifying non-symmetry, entries in `[0, 1)`, nontrivial Perron
normalization `perronRoot (pandemicNormMatrix A) = 1`, supercritical growth at `k = 0`
(`γ = 1.01`), and subcritical geometric decay at `k = 999` (`γ = 0.99`). -/
theorem pandemic_fin_three_witness :
    pandemicWitnessMatrix ≠ pandemicWitnessMatrixᵀ ∧
      (∀ i j : Fin 3, pandemicWitnessMatrix i j ∈ Set.Ico (0 : ℝ) 1) ∧
      Matrix.perronRoot pandemicWitnessMatrix < 1 ∧
      Matrix.perronRoot (pandemicNormMatrix pandemicWitnessMatrix) = 1 ∧
      (∃ c > 0, ∀ (m : ℕ) (i : Fin 3),
        c * (pandemicGammaSchedule 0) ^ m ≤
          ((pandemicGammaSchedule 0 • pandemicNormMatrix pandemicWitnessMatrix) ^ m *ᵥ
            pandemicStateSeq pandemicWitnessMatrix 0) i) ∧
      (∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ (m : ℕ) (x₀ : Fin 3 → ℝ) (i : Fin 3),
        |((pandemicGammaSchedule 999 • pandemicNormMatrix pandemicWitnessMatrix) ^ m *ᵥ x₀) i| ≤
          C * (∑ j, |x₀ j|) * ρ ^ m) := by
  have hnsym : pandemicWitnessMatrix ≠ pandemicWitnessMatrixᵀ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    norm_num [pandemicWitnessMatrix] at h01
  have hIco : ∀ i j : Fin 3, pandemicWitnessMatrix i j ∈ Set.Ico (0 : ℝ) 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [pandemicWitnessMatrix]
  have hrow : ∀ i : Fin 3, ∑ j : Fin 3, (pandemicWitnessMatrix ^ 1) i j < 1 := by
    intro i
    rw [pow_one, Fin.sum_univ_three]
    fin_cases i <;> norm_num [pandemicWitnessMatrix]
  have hlt1 : Matrix.perronRoot pandemicWitnessMatrix < 1 := by
    simpa only [pow_one] using
      Matrix.perronRoot_lt_of_pow_rowSum_lt (fun i j ↦ (pandemicWitnessMatrix_pos i j).le)
        zero_lt_one hrow
  have hnorm : Matrix.perronRoot (pandemicNormMatrix pandemicWitnessMatrix) = 1 :=
    perronRoot_pandemicNormMatrix pandemicWitnessMatrix_pos
  have hgrow := pandemic_supercritical_growth pandemicWitnessMatrix_pos
    (one_lt_pandemicGammaSchedule_iff.mpr (by omega : 0 ≤ 499))
    (x₀ := pandemicStateSeq pandemicWitnessMatrix 0) (fun _ ↦ zero_lt_one)
  have hdecay := pandemic_subcritical_decay pandemicWitnessMatrix_pos
    (by rw [pandemicGammaSchedule_999]; norm_num)
    (pandemicGammaSchedule_lt_one_iff.mpr (by omega : 500 ≤ 999))
  exact ⟨hnsym, hIco, hlt1, hnorm, hgrow, hdecay⟩

end PandemicModel

/-! ### Section 4: ILI Log-Shift and FluSight Metrics -/

section ILIMetrics

/-- Log-shift transformation $y_i = \log(x_i + 1)$ mapping $\mathbb{R}_+^d \to \mathbb{R}^d$
(Section 4.2, $d = 40$ demographic strata). -/
noncomputable def iliLogShift {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  Real.log (x i + 1)

/-- Definitional unfolding of `iliLogShift`. -/
lemma iliLogShift_def {d : ℕ} (x : Fin d → ℝ) :
    iliLogShift x = fun i ↦ Real.log (x i + 1) := rfl

/-- Pointwise evaluation of `iliLogShift x i`. -/
@[simp, grind =] lemma iliLogShift_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    iliLogShift x i = Real.log (x i + 1) := rfl

/-- Inverse log-shift transformation $x_i = \exp(y_i) - 1$. -/
noncomputable def iliLogUnshift {d : ℕ} (y : Fin d → ℝ) (i : Fin d) : ℝ :=
  Real.exp (y i) - 1

/-- Definitional unfolding of `iliLogUnshift`. -/
lemma iliLogUnshift_def {d : ℕ} (y : Fin d → ℝ) :
    iliLogUnshift y = fun i ↦ Real.exp (y i) - 1 := rfl

/-- Pointwise evaluation of `iliLogUnshift y i`. -/
@[simp, grind =] lemma iliLogUnshift_apply {d : ℕ} (y : Fin d → ℝ) (i : Fin d) :
    iliLogUnshift y i = Real.exp (y i) - 1 := rfl

/-- If `x` is entrywise nonnegative, then `iliLogShift x` is entrywise nonnegative. -/
theorem iliLogShift_nonneg {d : ℕ} {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin d) :
    0 ≤ iliLogShift x i := by
  rw [iliLogShift_apply]
  exact Real.log_nonneg (by linarith [hx i])

/-- If `y` is entrywise nonnegative, then `iliLogUnshift y` is entrywise nonnegative. -/
theorem iliLogUnshift_nonneg {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, 0 ≤ y i) (i : Fin d) :
    0 ≤ iliLogUnshift y i := by
  rw [iliLogUnshift_apply]
  exact sub_nonneg.mpr (Real.one_le_exp (hy i))

/-- Left inverse property: `iliLogUnshift (iliLogShift x) = x` for entrywise nonnegative `x`. -/
theorem iliLogUnshift_iliLogShift {d : ℕ} {x : Fin d → ℝ} (hx : ∀ i, 0 ≤ x i) :
    iliLogUnshift (iliLogShift x) = x := by
  ext i
  rw [iliLogUnshift_apply, iliLogShift_apply, Real.exp_log (by linarith [hx i])]
  ring

/-- Right inverse property: `iliLogShift (iliLogUnshift y) = y` for every `y : Fin d → ℝ`. -/
theorem iliLogShift_iliLogUnshift {d : ℕ} (y : Fin d → ℝ) :
    iliLogShift (iliLogUnshift y) = y := by
  ext i
  rw [iliLogShift_apply, iliLogUnshift_apply, sub_add_cancel, Real.log_exp]

/-- Specialization of the ILI log-shift bijection and nonnegativity preservation to the
`d = 40` age-by-HHS-region demographic space (`4` age groups × `10` HHS regions). -/
theorem iliLogShift_fin40 (x y : Fin 40 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∀ i, 0 ≤ iliLogShift x i) ∧
      iliLogUnshift (iliLogShift x) = x ∧
      iliLogShift (iliLogUnshift y) = y ∧
      ∀ i, -1 < iliLogUnshift y i := by
  refine ⟨iliLogShift_nonneg hx, iliLogUnshift_iliLogShift hx, iliLogShift_iliLogUnshift y,
    fun i ↦ ?_⟩
  rw [iliLogUnshift_apply]
  linarith [Real.exp_pos (y i)]

/-- Mean squared error $\frac{1}{T} \sum_{t=0}^{T-1} (y_t - \hat{y}_t)^2$ over `T` evaluation
weeks. -/
noncomputable def iliMSE {T : ℕ} (yTrue yPred : Fin T → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, (yTrue t - yPred t) ^ 2

/-- Definitional unfolding of `iliMSE`. -/
lemma iliMSE_def {T : ℕ} (yTrue yPred : Fin T → ℝ) :
    iliMSE yTrue yPred = (T : ℝ)⁻¹ * ∑ t : Fin T, (yTrue t - yPred t) ^ 2 := rfl

/-- Division form of `iliMSE`. -/
lemma iliMSE_eq_sum_div {T : ℕ} (yTrue yPred : Fin T → ℝ) :
    iliMSE yTrue yPred = (∑ t : Fin T, (yTrue t - yPred t) ^ 2) / T := by
  rw [iliMSE_def, div_eq_inv_mul]

/-- The mean squared error `iliMSE` is always nonnegative. -/
theorem iliMSE_nonneg {T : ℕ} (yTrue yPred : Fin T → ℝ) : 0 ≤ iliMSE yTrue yPred := by
  rw [iliMSE_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)

/-- For `0 < T`, `iliMSE yTrue yPred = 0` if and only if `yTrue = yPred`. -/
theorem iliMSE_eq_zero_iff {T : ℕ} (hT : 0 < T) (yTrue yPred : Fin T → ℝ) :
    iliMSE yTrue yPred = 0 ↔ yTrue = yPred := by
  rw [iliMSE_def, mul_eq_zero]
  have hTne : (T : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hT.ne')
  simp only [hTne, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ sq_nonneg _]
  constructor
  · intro h
    ext t
    have ht := h t (Finset.mem_univ t)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)
  · rintro rfl t _
    simp

/-- FluSight accuracy criterion: a forecast `pred` is accurate relative to `truth` if
`|pred - truth| ≤ 0.5`. -/
def fluSightAccurate (pred truth : ℝ) : Prop :=
  |pred - truth| ≤ (0.5 : ℝ)

/-- Definitional unfolding of `fluSightAccurate`. -/
lemma fluSightAccurate_def (pred truth : ℝ) :
    fluSightAccurate pred truth ↔ |pred - truth| ≤ (0.5 : ℝ) := Iff.rfl

/-- Characterization of `fluSightAccurate pred truth`. -/
@[simp, grind =] lemma fluSightAccurate_iff (pred truth : ℝ) :
    fluSightAccurate pred truth ↔ |pred - truth| ≤ (0.5 : ℝ) := Iff.rfl

/-- Interval characterization of `fluSightAccurate`: `pred ∈ [truth - 0.5, truth + 0.5]`. -/
theorem fluSightAccurate_iff_mem_Icc (pred truth : ℝ) :
    fluSightAccurate pred truth ↔ pred ∈ Set.Icc (truth - 0.5) (truth + 0.5) := by
  rw [fluSightAccurate_iff, abs_sub_le_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- FluSight log score $\exp\bigl(\frac{1}{T} \sum_{t=0}^{T-1} \log p_t\bigr)$, the geometric
average probability of an accurate forecast over `T` evaluation weeks. -/
noncomputable def fluSightLogScore {T : ℕ} (probAccurate : Fin T → ℝ) : ℝ :=
  Real.exp ((T : ℝ)⁻¹ * ∑ t : Fin T, Real.log (probAccurate t))

/-- Definitional unfolding of `fluSightLogScore`. -/
lemma fluSightLogScore_def {T : ℕ} (probAccurate : Fin T → ℝ) :
    fluSightLogScore probAccurate =
      Real.exp ((T : ℝ)⁻¹ * ∑ t : Fin T, Real.log (probAccurate t)) := rfl

/-- Division-exponent form of `fluSightLogScore`. -/
lemma fluSightLogScore_eq_exp_sum_div {T : ℕ} (probAccurate : Fin T → ℝ) :
    fluSightLogScore probAccurate =
      Real.exp ((∑ t : Fin T, Real.log (probAccurate t)) / T) := by
  rw [fluSightLogScore_def, div_eq_inv_mul]

/-- The FluSight log score is strictly positive. -/
theorem fluSightLogScore_pos {T : ℕ} (probAccurate : Fin T → ℝ) :
    0 < fluSightLogScore probAccurate :=
  Real.exp_pos _

/-- For probabilities `probAccurate t ∈ (0, 1]`, the FluSight log score is at most `1`. -/
theorem fluSightLogScore_le_one {T : ℕ} (probAccurate : Fin T → ℝ)
    (hpos : ∀ t, 0 < probAccurate t) (hle : ∀ t, probAccurate t ≤ 1) :
    fluSightLogScore probAccurate ≤ 1 := by
  rw [fluSightLogScore_def, Real.exp_le_one_iff]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg T)) ?_
  exact Finset.sum_nonpos fun t _ ↦ Real.log_nonpos (hpos t).le (hle t)

/-- Geometric-mean characterization: for `0 < T` and strictly positive `probAccurate`,
`(fluSightLogScore probAccurate) ^ T = ∏ t : Fin T, probAccurate t`. -/
theorem fluSightLogScore_pow_card {T : ℕ} (hT : 0 < T) (probAccurate : Fin T → ℝ)
    (hpos : ∀ t, 0 < probAccurate t) :
    fluSightLogScore probAccurate ^ T = ∏ t : Fin T, probAccurate t := by
  rw [fluSightLogScore_def, ← Real.exp_nat_mul]
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hTne, one_mul, Real.exp_sum]
  exact Finset.prod_congr rfl fun t _ ↦ Real.exp_log (hpos t)

/-- Monotonicity of `fluSightLogScore` for strictly positive probabilities: higher per-week
accurate probabilities yield a higher log score. -/
theorem fluSightLogScore_mono {T : ℕ} {p q : Fin T → ℝ} (hp : ∀ t, 0 < p t)
    (hpq : ∀ t, p t ≤ q t) :
    fluSightLogScore p ≤ fluSightLogScore q := by
  rw [fluSightLogScore_def, fluSightLogScore_def, Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg T))
  exact Finset.sum_le_sum fun t _ ↦ Real.log_le_log (hp t) (hpq t)

/-- For `0 < T` and a constant positive probability `p > 0`, `fluSightLogScore (fun _ ↦ p) = p`. -/
theorem fluSightLogScore_const {T : ℕ} (hT : 0 < T) {p : ℝ} (hp : 0 < p) :
    fluSightLogScore (fun _ : Fin T ↦ p) = p := by
  rw [fluSightLogScore_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hT.ne'), one_mul, Real.exp_log hp]

end ILIMetrics

end Papers.arxiv_2301_05504
