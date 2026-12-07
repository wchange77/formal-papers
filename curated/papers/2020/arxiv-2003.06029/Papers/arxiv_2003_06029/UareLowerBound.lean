module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya, "Eigen
   Value Analysis in Lower Bounding Uncertainty of Kalman Filter Estimates", arXiv:2003.06029
   (v1), https://arxiv.org/abs/2003.06029. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import Papers.arxiv_2003_06029.KalmanFilter

/-!
# Unified Algebraic Riccati Equation (UARE-R) and Eigenvalue Lower Bound

This module formalizes the Unified Algebraic Riccati Equation (`UARE`), the parameterized
Unified Algebraic Riccati Equation (`UARE-R`), its specializations to continuous-time (`CARE`)
and discrete-time (`DARE`) algebraic Riccati equations, and Theorem 1
of Niladri Das and Raktim Bhattacharya, *Eigen Value Analysis in Lower Bounding Uncertainty of
Kalman Filter Estimates* (`arXiv:2003.06029v1`).

## Main declarations

- `uareResidual`, `IsUARESolution`, `uarerResidual`, `IsUARERSolution`: the Unified Algebraic
  Riccati Equations Eq. (3) and Eq. (4) (Section 5.1).
- `uarerResidual_one_eq_uareResidual`, `uarerResidual_zero_eq_care`,
  `uarerResidual_one_eq_dareResidual`: specialization of `UARE-R` to `UARE` (`R = I`),
  `CARE` (`Δ = 0`), and `DARE` (`Δ = 1`, Section 5.1, Remarks 1(a)–(b)).
- `uarerQuadRoot`, `uarerPhi`, `uarerLowerBound₀`, `uarerLowerBound₁`: the quadratic lower-bound
  root `f(a, b, c)`, scalar spectral lower bound `φ`, and matrix lower bounds `P_{l0}` and `P_{l1}`.
- `uarer_quad_identity`, `uarer_woodbury_form`, `uarer_step_lower_bound`,
  `uarer_phi_le_minEigenvalue`, `uarer_lowerBound₀_le`, `uarer_lowerBound₁_le`: intermediate
  identities (Eqs. (9)–(19)) and Theorem 1 (Section 5.2, Eqs. (5)–(21)).
- `dare_lowerBound₁_le`: direct specialization of Theorem 1 to steady-state Kalman DARE
  solutions.

## Source correspondence

- `ifacconf_EALB.tex`, Section 5.1 (Eqs. (3)–(4), Remarks 1(a)–(b), lines 193–205):
  `uareResidual`, `IsUARESolution`, `uarerResidual`, `IsUARERSolution`,
  `uarerResidual_zero_eq_care`, `uarerResidual_one_eq_dareResidual`.
- `ifacconf_EALB.tex`, Section 5.2, Theorem 1 (Eqs. (5)–(8), lines 298–315) and proof
  (Eqs. (9)–(21), lines 317–380): `uarerQuadRoot`, `uarerPhi`, `uarerLowerBound₀`,
  `uarerLowerBound₁`, `uarer_quad_identity`, `uarer_woodbury_form`, `uarer_step_lower_bound`,
  `uarer_phi_le_minEigenvalue`, `uarer_lowerBound₀_le`, `uarer_lowerBound₁_le`.
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2003_06029

/-! ### 1. Unified Algebraic Riccati Equations (UARE and UARE-R) -/

section UareDefinitions

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Residual of the Unified Algebraic Riccati Equation (Section 5.1, Eq. (3)):
`P A + Aᵀ P + Δ Aᵀ P A - (Δ Aᵀ + I) P B (I + Δ Bᵀ P B)⁻¹ Bᵀ P (Δ A + I) + Q`. -/
noncomputable def uareResidual (A : Matrix nx nx ℝ) (B : Matrix nx ny ℝ)
    (Q : Matrix nx nx ℝ) (Δ : ℝ) (P : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  P * A + Aᵀ * P + Δ • (Aᵀ * P * A) -
    ((Δ • Aᵀ + (1 : Matrix nx nx ℝ)) * P * B *
      ((1 : Matrix ny ny ℝ) + Δ • (Bᵀ * P * B))⁻¹ * Bᵀ * P *
      (Δ • A + (1 : Matrix nx nx ℝ))) + Q

/-- Definitional expansion of `uareResidual`. -/
theorem uareResidual_def (A : Matrix nx nx ℝ) (B : Matrix nx ny ℝ)
    (Q : Matrix nx nx ℝ) (Δ : ℝ) (P : Matrix nx nx ℝ) :
    uareResidual A B Q Δ P =
      P * A + Aᵀ * P + Δ • (Aᵀ * P * A) -
        ((Δ • Aᵀ + (1 : Matrix nx nx ℝ)) * P * B *
          ((1 : Matrix ny ny ℝ) + Δ • (Bᵀ * P * B))⁻¹ * Bᵀ * P *
          (Δ • A + (1 : Matrix nx nx ℝ))) + Q := by
  unfold uareResidual; rfl

/-- Positive-definite solution predicate for `UARE`. -/
def IsUARESolution (A : Matrix nx nx ℝ) (B : Matrix nx ny ℝ)
    (Q : Matrix nx nx ℝ) (Δ : ℝ) (P : Matrix nx nx ℝ) : Prop :=
  P.PosDef ∧ uareResidual A B Q Δ P = 0

/-- Definitional unfolding of `IsUARESolution`. -/
theorem isUARESolution_def (A : Matrix nx nx ℝ) (B : Matrix nx ny ℝ)
    (Q : Matrix nx nx ℝ) (Δ : ℝ) (P : Matrix nx nx ℝ) :
    IsUARESolution A B Q Δ P = (P.PosDef ∧ uareResidual A B Q Δ P = 0) := by
  unfold IsUARESolution; rfl

/-- Residual of the parameterized Unified Algebraic Riccati Equation (`UARE-R`, Section 5.1,
Eq. (4)): `P A + Aᵀ P + Δ Aᵀ P A - (Δ Aᵀ + I) P B (R + Δ Bᵀ P B)⁻¹ Bᵀ P (Δ A + I) + Q`. -/
noncomputable def uarerResidual (A : Matrix nx nx ℝ) (B : Matrix nx ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (Δ : ℝ) (P : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  P * A + Aᵀ * P + Δ • (Aᵀ * P * A) -
    ((Δ • Aᵀ + (1 : Matrix nx nx ℝ)) * P * B *
      (R + Δ • (Bᵀ * P * B))⁻¹ * Bᵀ * P *
      (Δ • A + (1 : Matrix nx nx ℝ))) + Q

/-- Definitional expansion of `uarerResidual`. -/
theorem uarerResidual_def (A : Matrix nx nx ℝ) (B : Matrix nx ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (Δ : ℝ) (P : Matrix nx nx ℝ) :
    uarerResidual A B Q R Δ P =
      P * A + Aᵀ * P + Δ • (Aᵀ * P * A) -
        ((Δ • Aᵀ + (1 : Matrix nx nx ℝ)) * P * B *
          (R + Δ • (Bᵀ * P * B))⁻¹ * Bᵀ * P *
          (Δ • A + (1 : Matrix nx nx ℝ))) + Q := by
  unfold uarerResidual; rfl

/-- Positive-definite solution predicate for `UARE-R`. -/
def IsUARERSolution (A : Matrix nx nx ℝ) (B : Matrix nx ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (Δ : ℝ) (P : Matrix nx nx ℝ) : Prop :=
  P.PosDef ∧ uarerResidual A B Q R Δ P = 0

/-- Definitional unfolding of `IsUARERSolution`. -/
theorem isUARERSolution_def (A : Matrix nx nx ℝ) (B : Matrix nx ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (Δ : ℝ) (P : Matrix nx nx ℝ) :
    IsUARERSolution A B Q R Δ P = (P.PosDef ∧ uarerResidual A B Q R Δ P = 0) := by
  unfold IsUARERSolution; rfl

/-- `UARE-R` with `R = I` coincides with `UARE`. -/
theorem uarerResidual_one_eq_uareResidual (A : Matrix nx nx ℝ) (B : Matrix nx ny ℝ)
    (Q : Matrix nx nx ℝ) (Δ : ℝ) (P : Matrix nx nx ℝ) :
    uarerResidual A B Q (1 : Matrix ny ny ℝ) Δ P = uareResidual A B Q Δ P := by
  rw [uarerResidual_def, uareResidual_def]

/-- **Remarks 1(a)**: setting `Δ = 0` and substituting `(Aᵀ, Cᵀ)` for `(A, B)` in `UARE-R`
recovers the Continuous-Time Algebraic Riccati Equation (`CARE`),
`P Aᵀ + A P - P Cᵀ R⁻¹ C P + Q = 0`. -/
theorem uarerResidual_zero_eq_care (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) :
    uarerResidual Aᵀ Cᵀ Q R 0 P = P * Aᵀ + A * P - P * Cᵀ * R⁻¹ * C * P + Q := by
  rw [uarerResidual_def]
  simp only [zero_smul, zero_add, add_zero, Matrix.transpose_transpose,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]

/-- **Remarks 1(b)**: setting `Δ = 1` and substituting `(Aᵀ - I, Cᵀ)` for `(A, B)` in `UARE-R`
recovers the Discrete Algebraic Riccati Equation (`DARE`). -/
theorem uarerResidual_one_eq_dareResidual (A : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (P : Matrix nx nx ℝ) :
    uarerResidual (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1 P = dareResidual A C Q R P := by
  rw [uarerResidual_def, dareResidual_def]
  have h1 : (1 : ℝ) • (Aᵀ - (1 : Matrix nx nx ℝ)) + (1 : Matrix nx nx ℝ) = Aᵀ := by
    rw [one_smul, sub_add_cancel]
  have h2 : (1 : ℝ) • (Aᵀ - (1 : Matrix nx nx ℝ))ᵀ + (1 : Matrix nx nx ℝ) = A := by
    rw [one_smul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose,
      sub_add_cancel]
  rw [h1, h2]
  simp only [one_smul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

end UareDefinitions

/-! ### 2. Quadratic Root Helper `f(a, b, c)` -/

section QuadraticRoot

/-- Positive quadratic root helper `f(a, b, c) = (-a + √(a² + b c)) / b` from Section 5.2. -/
noncomputable def uarerQuadRoot (a b c : ℝ) : ℝ :=
  (-a + Real.sqrt (a ^ 2 + b * c)) / b

/-- Definitional expansion of `uarerQuadRoot`. -/
theorem uarerQuadRoot_def (a b c : ℝ) :
    uarerQuadRoot a b c = (-a + Real.sqrt (a ^ 2 + b * c)) / b := by
  unfold uarerQuadRoot; rfl

/-- Positivity of `uarerQuadRoot a b c` when `0 < b` and either `0 < b c` or `a < 0`. -/
theorem uarerQuadRoot_pos {a b c : ℝ} (hb : 0 < b) (hpos : 0 < b * c ∨ a < 0) :
    0 < uarerQuadRoot a b c := by
  rw [uarerQuadRoot_def]
  refine div_pos ?_ hb
  rcases hpos with hbc | ha
  · have hlt : a ^ 2 < a ^ 2 + b * c := by linarith
    have hsqrt : a < Real.sqrt (a ^ 2 + b * c) :=
      lt_of_le_of_lt (Real.le_sqrt_of_sq_le le_rfl)
        (Real.sqrt_lt_sqrt (sq_nonneg a) hlt)
    linarith
  · have hs : 0 ≤ Real.sqrt (a ^ 2 + b * c) := Real.sqrt_nonneg _
    linarith

/-- **Quadratic inequality lower bound**: if `0 < B₀`, `0 ≤ C₀`, `0 < x`, and
`0 ≤ B₀ x² + A₀ x - C₀`, then `uarerQuadRoot A₀ (2 * B₀) (2 * C₀) ≤ x`. -/
theorem uarerQuadRoot_le_of_quad_ge {A₀ B₀ C₀ x : ℝ} (hB₀ : 0 < B₀) (hC₀ : 0 ≤ C₀)
    (hx : 0 < x) (hquad : 0 ≤ B₀ * x ^ 2 + A₀ * x - C₀) :
    uarerQuadRoot A₀ (2 * B₀) (2 * C₀) ≤ x := by
  rw [uarerQuadRoot_def, div_le_iff₀ (by linarith)]
  have hlin : 0 ≤ B₀ * x + A₀ := by
    have hprod : 0 ≤ x * (B₀ * x + A₀) := by linarith
    exact nonneg_of_mul_nonneg_right hprod hx
  have hrhs_pos : 0 < x * (2 * B₀) + A₀ := by
    have hBx : 0 < B₀ * x := mul_pos hB₀ hx
    linarith
  have hsq : A₀ ^ 2 + 2 * B₀ * (2 * C₀) ≤ (x * (2 * B₀) + A₀) ^ 2 := by
    nlinarith
  have hsqrt : Real.sqrt (A₀ ^ 2 + 2 * B₀ * (2 * C₀)) ≤ x * (2 * B₀) + A₀ := by
    calc Real.sqrt (A₀ ^ 2 + 2 * B₀ * (2 * C₀))
        ≤ Real.sqrt ((x * (2 * B₀) + A₀) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = |x * (2 * B₀) + A₀| := Real.sqrt_sq_eq_abs _
      _ = x * (2 * B₀) + A₀ := abs_of_pos hrhs_pos
  linarith

/-- **Monotonicity in the noise-precision bound**: for `c₁ > 0`, `c₂ ≥ 0`, and `0 < t ≤ t'`, if the
root `y = uarerQuadRoot (-(c₀ + c₁ * t')) (2 * c₁ * t') (2 * c₂)` satisfies `1 ≤ y`, then
`y ≤ uarerQuadRoot (-(c₀ + c₁ * t)) (2 * c₁ * t) (2 * c₂)`. -/
theorem uarerQuadRoot_antitone_param {c₀ c₁ c₂ t t' : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (ht : 0 < t) (htt' : t ≤ t')
    (hy_ge_one : 1 ≤ uarerQuadRoot (-(c₀ + c₁ * t')) (2 * c₁ * t') (2 * c₂)) :
    uarerQuadRoot (-(c₀ + c₁ * t')) (2 * c₁ * t') (2 * c₂) ≤
      uarerQuadRoot (-(c₀ + c₁ * t)) (2 * c₁ * t) (2 * c₂) := by
  set y := uarerQuadRoot (-(c₀ + c₁ * t')) (2 * c₁ * t') (2 * c₂)
  have ht' : 0 < t' := lt_of_lt_of_le ht htt'
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_ge_one
  have hc₁t' : 0 ≤ c₁ * t' := mul_nonneg hc₁.le ht'.le
  have hc₁t : 0 ≤ c₁ * t := mul_nonneg hc₁.le ht.le
  have hsq1 : 0 ≤ (c₀ + c₁ * t') ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (c₀ + c₁ * t) ^ 2 := sq_nonneg _
  have hdisc' : 0 ≤ (-(c₀ + c₁ * t')) ^ 2 + 2 * c₁ * t' * (2 * c₂) := by
    have : (-(c₀ + c₁ * t')) ^ 2 = (c₀ + c₁ * t') ^ 2 := neg_sq _
    have h4 : 0 ≤ 4 * (c₁ * t') * c₂ := by positivity
    linarith
  have hy_eq : (c₁ * t') * y ^ 2 - (c₀ + c₁ * t') * y - c₂ = 0 := by
    have h1 : 2 * c₁ * t' * y = (c₀ + c₁ * t') +
        Real.sqrt ((-(c₀ + c₁ * t')) ^ 2 + 2 * c₁ * t' * (2 * c₂)) := by
      dsimp only [y]
      rw [uarerQuadRoot_def, mul_div_cancel₀ _ (by positivity)]
      ring
    have h2 : (2 * c₁ * t' * y - (c₀ + c₁ * t')) ^ 2 =
        (-(c₀ + c₁ * t')) ^ 2 + 2 * c₁ * t' * (2 * c₂) := by
      rw [show 2 * c₁ * t' * y - (c₀ + c₁ * t') =
          Real.sqrt ((-(c₀ + c₁ * t')) ^ 2 + 2 * c₁ * t' * (2 * c₂)) by linarith]
      exact Real.sq_sqrt hdisc'
    have hdiff2 : 4 * (c₁ * t') * ((c₁ * t') * y ^ 2 - (c₀ + c₁ * t') * y - c₂) =
        (2 * c₁ * t' * y - (c₀ + c₁ * t')) ^ 2 -
          ((-(c₀ + c₁ * t')) ^ 2 + 2 * c₁ * t' * (2 * c₂)) := by ring
    have hprod0 : 4 * (c₁ * t') * ((c₁ * t') * y ^ 2 - (c₀ + c₁ * t') * y - c₂) = 0 := by
      linarith
    exact (mul_eq_zero.mp hprod0).resolve_left (by positivity)
  have hquad_le : (c₁ * t) * y ^ 2 - (c₀ + c₁ * t) * y - c₂ ≤ 0 := by
    have hdiff : ((c₁ * t) * y ^ 2 - (c₀ + c₁ * t) * y - c₂) -
        ((c₁ * t') * y ^ 2 - (c₀ + c₁ * t') * y - c₂) =
        c₁ * (t - t') * y * (y - 1) := by ring
    have hnonpos : c₁ * (t - t') * y * (y - 1) ≤ 0 := by
      have h1 : c₁ * (t - t') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₁.le (sub_nonpos.mpr htt')
      have h2 : c₁ * (t - t') * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 hy_pos.le
      exact mul_nonpos_of_nonpos_of_nonneg h2 (sub_nonneg.mpr hy_ge_one)
    linarith
  rw [uarerQuadRoot_def, le_div_iff₀ (by positivity)]
  have hdisc : 0 ≤ (-(c₀ + c₁ * t)) ^ 2 + 2 * c₁ * t * (2 * c₂) := by
    have : (-(c₀ + c₁ * t)) ^ 2 = (c₀ + c₁ * t) ^ 2 := neg_sq _
    have h4 : 0 ≤ 4 * (c₁ * t) * c₂ := by positivity
    linarith
  have hsq : (y * (2 * c₁ * t) - (c₀ + c₁ * t)) ^ 2 ≤
      (-(c₀ + c₁ * t)) ^ 2 + 2 * c₁ * t * (2 * c₂) := by
    have hdiff3 : (y * (2 * c₁ * t) - (c₀ + c₁ * t)) ^ 2 -
        ((-(c₀ + c₁ * t)) ^ 2 + 2 * c₁ * t * (2 * c₂)) =
        4 * (c₁ * t) * ((c₁ * t) * y ^ 2 - (c₀ + c₁ * t) * y - c₂) := by ring
    have hprod_le : 4 * (c₁ * t) * ((c₁ * t) * y ^ 2 - (c₀ + c₁ * t) * y - c₂) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hquad_le
    linarith
  have hle_sqrt : y * (2 * c₁ * t) - (c₀ + c₁ * t) ≤
      Real.sqrt ((-(c₀ + c₁ * t)) ^ 2 + 2 * c₁ * t * (2 * c₂)) := by
    calc y * (2 * c₁ * t) - (c₀ + c₁ * t)
        ≤ |y * (2 * c₁ * t) - (c₀ + c₁ * t)| := le_abs_self _
      _ = Real.sqrt ((y * (2 * c₁ * t) - (c₀ + c₁ * t)) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((-(c₀ + c₁ * t)) ^ 2 + 2 * c₁ * t * (2 * c₂)) :=
          Real.sqrt_le_sqrt hsq
  linarith

end QuadraticRoot

/-! ### 3. Theorem 1 (Section 5.2): UARE-R Lower Bound -/

section UareLowerBound

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype ny] [DecidableEq ny]

/-- Scalar lower bound `φ` on the smallest eigenvalue of the `UARE-R` solution (Section 5.2,
Eq. (7) and Eq. (19)):
`φ = f(-[λ_{min}(A + Aᵀ + Δ Aᵀ A) + Δ λ_{min}(Q) λ_{max}(R⁻¹) σ₁(B)²],
2 λ_{max}(R⁻¹) σ₁(B)², 2 λ_{min}(Q))`. -/
noncomputable def uarerPhi [Nonempty nx] [Nonempty ny] (A : Matrix nx nx ℝ) (B : Matrix nx ny ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (Δ : ℝ) : ℝ :=
  let hA_sym : (A + Aᵀ + Δ • (Aᵀ * A)).IsHermitian :=
    (Matrix.isHermitian_add_transpose_self A).add
      ((Matrix.posSemidef_transpose_mul_self A).isHermitian.smul (IsSelfAdjoint.all Δ))
  let qMin : ℝ := by
    classical exact if h : Q.IsHermitian then h.minEigenvalue else 0
  let rInvMax : ℝ := by
    classical exact if h : R⁻¹.IsHermitian then h.maxEigenvalue else 0
  let c₁ := rInvMax * (B.toEuclideanLin.singularValues 0) ^ 2
  uarerQuadRoot
    (-(hA_sym.minEigenvalue + Δ * qMin * c₁))
    (2 * c₁)
    (2 * qMin)

/-- First matrix lower bound `P_{l0}` in Theorem 1 (Section 5.2, Eq. (6)). -/
noncomputable def uarerLowerBound₀ [Nonempty nx] [Nonempty ny] (A : Matrix nx nx ℝ)
    (B : Matrix nx ny ℝ) (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (Δ : ℝ) : Matrix nx nx ℝ :=
  let φ := uarerPhi A B Q R Δ
  (Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
    (φ⁻¹ • (1 : Matrix nx nx ℝ) + Δ • (B * R⁻¹ * Bᵀ))⁻¹ *
    (Δ • A + (1 : Matrix nx nx ℝ)) + Δ • Q

/-- Refined matrix lower bound `P_{l1}` in Theorem 1 (Section 5.2, Eq. (5)). -/
noncomputable def uarerLowerBound₁ [Nonempty nx] [Nonempty ny] (A : Matrix nx nx ℝ)
    (B : Matrix nx ny ℝ) (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (Δ : ℝ) : Matrix nx nx ℝ :=
  let Pl0 := uarerLowerBound₀ A B Q R Δ
  (Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
    (Pl0⁻¹ + Δ • (B * R⁻¹ * Bᵀ))⁻¹ *
    (Δ • A + (1 : Matrix nx nx ℝ)) + Δ • Q

/-- Definitional expansion of `uarerPhi` when `Q` and `R⁻¹` are Hermitian. -/
theorem uarerPhi_eq [Nonempty nx] [Nonempty ny] (A : Matrix nx nx ℝ) (B : Matrix nx ny ℝ)
    {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} (hQ : Q.IsHermitian) (hRinv : R⁻¹.IsHermitian)
    (Δ : ℝ) :
    uarerPhi A B Q R Δ =
      uarerQuadRoot
        (-(((Matrix.isHermitian_add_transpose_self A).add
            ((Matrix.posSemidef_transpose_mul_self A).isHermitian.smul
              (IsSelfAdjoint.all Δ))).minEigenvalue +
          Δ * hQ.minEigenvalue *
            (hRinv.maxEigenvalue * (B.toEuclideanLin.singularValues 0) ^ 2)))
        (2 * (hRinv.maxEigenvalue * (B.toEuclideanLin.singularValues 0) ^ 2))
        (2 * hQ.minEigenvalue) := by
  unfold uarerPhi
  rw [dite_eq_left hQ, dite_eq_left hRinv]
  rfl

/-- Definitional expansion of `uarerLowerBound₀`. -/
theorem uarerLowerBound₀_def [Nonempty nx] [Nonempty ny] (A : Matrix nx nx ℝ)
    (B : Matrix nx ny ℝ) (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (Δ : ℝ) :
    uarerLowerBound₀ A B Q R Δ =
      (Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
        ((uarerPhi A B Q R Δ)⁻¹ • (1 : Matrix nx nx ℝ) + Δ • (B * R⁻¹ * Bᵀ))⁻¹ *
        (Δ • A + (1 : Matrix nx nx ℝ)) + Δ • Q := by
  unfold uarerLowerBound₀; rfl

/-- Definitional expansion of `uarerLowerBound₁`. -/
theorem uarerLowerBound₁_def [Nonempty nx] [Nonempty ny] (A : Matrix nx nx ℝ)
    (B : Matrix nx ny ℝ) (Q : Matrix nx nx ℝ) (R : Matrix ny ny ℝ) (Δ : ℝ) :
    uarerLowerBound₁ A B Q R Δ =
      (Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
        ((uarerLowerBound₀ A B Q R Δ)⁻¹ + Δ • (B * R⁻¹ * Bᵀ))⁻¹ *
        (Δ • A + (1 : Matrix nx nx ℝ)) + Δ • Q := by
  unfold uarerLowerBound₁; rfl

omit [Fintype ny] [DecidableEq ny] in
/-- **Quadratic congruence identity (Section 5.2, Eq. (9))**:
`Δ (P A + Aᵀ P + Δ Aᵀ P A) = (Δ A + I)ᵀ P (Δ A + I) - P`. -/
theorem uarer_quad_identity (A P : Matrix nx nx ℝ) (Δ : ℝ) :
    Δ • (P * A + Aᵀ * P + Δ • (Aᵀ * P * A)) =
      (Δ • A + (1 : Matrix nx nx ℝ))ᵀ * P * (Δ • A + (1 : Matrix nx nx ℝ)) - P := by
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc]
  abel

/-- **Modified Woodbury form of `UARE-R` (Section 5.2, Eq. (12))**: for `P ≻ 0`, `R ≻ 0`, and
`Δ > 0`, any solution of `UARE-R` satisfies
`(Δ A + I)ᵀ (P⁻¹ + Δ B R⁻¹ Bᵀ)⁻¹ (Δ A + I) + Δ Q = P`. -/
theorem uarer_woodbury_form {A : Matrix nx nx ℝ} {B : Matrix nx ny ℝ}
    {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {Δ : ℝ} {P : Matrix nx nx ℝ}
    (hΔ : 0 < Δ) (hR : R.PosDef) (hsol : IsUARERSolution A B Q R Δ P) :
    (Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
      (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ))⁻¹ *
      (Δ • A + (1 : Matrix nx nx ℝ)) + Δ • Q = P := by
  rw [isUARERSolution_def] at hsol
  rcases hsol with ⟨hP, hres⟩
  have hstep1 : (Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
      (P - Δ • (P * B * (R + Δ • (Bᵀ * P * B))⁻¹ * Bᵀ * P)) *
      (Δ • A + (1 : Matrix nx nx ℝ)) + Δ • Q = P := by
    have h0 := congrArg (fun M : Matrix nx nx ℝ ↦ Δ • M) hres
    rw [uarerResidual_def, smul_zero, smul_add, smul_sub, uarer_quad_identity] at h0
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] at h0 ⊢
    rw [← sub_eq_zero, ← h0]
    abel
  have hwood : (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ))⁻¹ =
      P - Δ • (P * B * (R + Δ • (Bᵀ * P * B))⁻¹ * Bᵀ * P) := by
    have hP_inv : P⁻¹ * P = (1 : Matrix nx nx ℝ) :=
      Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
    have hR_inv : R⁻¹ * R = (1 : Matrix ny ny ℝ) :=
      Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit)
    have hcap_pd : (R + Δ • (Bᵀ * P * B)).PosDef := by
      simpa only [Matrix.transpose_transpose] using
        posDef_add_smul_mul_posSemidef_mul_transpose hR hP.posSemidef Bᵀ hΔ.le
    have hcap_inv : (R + Δ • (Bᵀ * P * B)) * (R + Δ • (Bᵀ * P * B))⁻¹ =
        (1 : Matrix ny ny ℝ) :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hcap_pd.isUnit)
    set C_inv := (R + Δ • (Bᵀ * P * B))⁻¹
    have hterm1 : P⁻¹ * (P * B * C_inv * Bᵀ * P) = B * C_inv * Bᵀ * P := by
      simp only [← Matrix.mul_assoc, hP_inv, Matrix.one_mul]
    have hterm2 : B * R⁻¹ * Bᵀ * (P * B * C_inv * Bᵀ * P) =
        B * R⁻¹ * (Bᵀ * P * B) * C_inv * Bᵀ * P := by
      simp only [Matrix.mul_assoc]
    have hR_sum : B * R⁻¹ * Bᵀ * P - Δ • (B * R⁻¹ * (Bᵀ * P * B) * C_inv * Bᵀ * P) =
        B * C_inv * Bᵀ * P := by
      have h1 : B * R⁻¹ * Bᵀ * P =
          (B * R⁻¹) * (R + Δ • (Bᵀ * P * B)) * C_inv * Bᵀ * P := by
        rw [Matrix.mul_assoc (B * R⁻¹) (R + Δ • (Bᵀ * P * B)) C_inv, hcap_inv, Matrix.mul_one]
      rw [h1, Matrix.mul_add (B * R⁻¹), Matrix.mul_smul (B * R⁻¹),
        Matrix.mul_assoc B R⁻¹ R, hR_inv, Matrix.mul_one,
        Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul,
        Matrix.add_mul, Matrix.smul_mul]
      abel
    have hmul : (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ)) * (P - Δ • (P * B * C_inv * Bᵀ * P)) =
        (1 : Matrix nx nx ℝ) := by
      calc (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ)) * (P - Δ • (P * B * C_inv * Bᵀ * P))
          = P⁻¹ * P - Δ • (P⁻¹ * (P * B * C_inv * Bᵀ * P)) +
              (Δ • (B * R⁻¹ * Bᵀ * P) -
                (Δ * Δ) • (B * R⁻¹ * Bᵀ * (P * B * C_inv * Bᵀ * P))) := by
              simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                smul_add, smul_smul]
              abel
        _ = (1 : Matrix nx nx ℝ) - Δ • (B * C_inv * Bᵀ * P) +
              Δ • (B * R⁻¹ * Bᵀ * P - Δ • (B * R⁻¹ * (Bᵀ * P * B) * C_inv * Bᵀ * P)) := by
              rw [hP_inv, hterm1, hterm2, ← smul_smul, ← smul_sub]
        _ = (1 : Matrix nx nx ℝ) := by
              rw [hR_sum]
              abel
    exact Matrix.inv_eq_right_inv hmul
  rw [hwood]
  exact hstep1

/-- **Intermediate Loewner lower bound (Section 5.2, Eq. (15))**: for `P ≻ 0`, `R ≻ 0`, and
`Δ > 0`, `(λ_{min}(P) / (1 + λ_{min}(P) Δ λ_{max}(R⁻¹) σ₁(B)²)) (Δ A + I)ᵀ (Δ A + I) + Δ Q ≤ P`. -/
theorem uarer_step_lower_bound [Nonempty nx] [Nonempty ny] {A : Matrix nx nx ℝ}
    {B : Matrix nx ny ℝ} {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {Δ : ℝ} {P : Matrix nx nx ℝ}
    (hΔ : 0 < Δ) (hR : R.PosDef) (hP : P.PosDef) (hres : uarerResidual A B Q R Δ P = 0) :
    let μ := hP.isHermitian.minEigenvalue
    let β := hR.inv.isHermitian.maxEigenvalue * (B.toEuclideanLin.singularValues 0) ^ 2
    (μ / (1 + μ * Δ * β)) •
        ((Δ • A + (1 : Matrix nx nx ℝ))ᵀ * (Δ • A + (1 : Matrix nx nx ℝ))) + Δ • Q ≤ P := by
  dsimp only
  set μ := hP.isHermitian.minEigenvalue
  set β := hR.inv.isHermitian.maxEigenvalue * (B.toEuclideanLin.singularValues 0) ^ 2
  have hμ : 0 < μ := hP.minEigenvalue_pos
  have hβ : 0 ≤ β := mul_nonneg
    (le_trans (hR.inv.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hR.inv.posSemidef)
      hR.inv.isHermitian.minEigenvalue_le_maxEigenvalue)
    (sq_nonneg _)
  have hdenom : 0 < 1 + μ * Δ * β := by positivity
  have hM_pd : (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ)).PosDef :=
    posDef_add_smul_mul_posSemidef_mul_transpose hP.inv hR.inv.posSemidef B hΔ.le
  have hup : P⁻¹ + Δ • (B * R⁻¹ * Bᵀ) ≤ (μ⁻¹ + Δ * β) • (1 : Matrix nx nx ℝ) := by
    have h1 := posDef_inv_le_minEigenvalue_inv_smul_one hP
    have h2 := mul_posSemidef_mul_transpose_le B hR.inv.posSemidef
    rw [Matrix.le_iff] at h1 h2 ⊢
    have h2' : (Δ • (β • (1 : Matrix nx nx ℝ)) - Δ • (B * R⁻¹ * Bᵀ)).PosSemidef := by
      rw [← smul_sub]; exact h2.smul hΔ.le
    have hsum := h1.add h2'
    have hrew : (μ⁻¹ + Δ * β) • (1 : Matrix nx nx ℝ) - (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ)) =
        (μ⁻¹ • (1 : Matrix nx nx ℝ) - P⁻¹) +
          (Δ • (β • (1 : Matrix nx nx ℝ)) - Δ • (B * R⁻¹ * Bᵀ)) := by
      rw [add_smul, smul_smul]; abel
    rw [hrew]; exact hsum
  have hinv_le : (μ / (1 + μ * Δ * β)) • (1 : Matrix nx nx ℝ) ≤
      (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ))⁻¹ := by
    have hinv := hM_pd.inv_le_inv hup
    have hprod : (μ / (1 + μ * Δ * β)) * (μ⁻¹ + Δ * β) = 1 := by
      field_simp [hμ.ne', hdenom.ne']
    have hscal_eq : ((μ⁻¹ + Δ * β) • (1 : Matrix nx nx ℝ))⁻¹ =
        (μ / (1 + μ * Δ * β)) • (1 : Matrix nx nx ℝ) := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hprod, one_smul]
    rwa [hscal_eq] at hinv
  have hconj : (μ / (1 + μ * Δ * β)) •
      ((Δ • A + (1 : Matrix nx nx ℝ))ᵀ * (Δ • A + (1 : Matrix nx nx ℝ))) ≤
      (Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
        (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ))⁻¹ *
        (Δ • A + (1 : Matrix nx nx ℝ)) := by
    rw [Matrix.le_iff] at hinv_le ⊢
    have hrew : (Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
          (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ))⁻¹ *
          (Δ • A + (1 : Matrix nx nx ℝ)) -
        (μ / (1 + μ * Δ * β)) •
          ((Δ • A + (1 : Matrix nx nx ℝ))ᵀ * (Δ • A + (1 : Matrix nx nx ℝ))) =
        (Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
          ((P⁻¹ + Δ • (B * R⁻¹ * Bᵀ))⁻¹ -
            (μ / (1 + μ * Δ * β)) • (1 : Matrix nx nx ℝ)) *
          (Δ • A + (1 : Matrix nx nx ℝ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    rw [hrew]
    exact hinv_le.conjTranspose_mul_mul_same (Δ • A + (1 : Matrix nx nx ℝ))
  have hwood := uarer_woodbury_form hΔ hR ((isUARERSolution_def A B Q R Δ P).mpr ⟨hP, hres⟩)
  rw [Matrix.le_iff] at hconj ⊢
  have hrew : P - ((μ / (1 + μ * Δ * β)) •
      ((Δ • A + (1 : Matrix nx nx ℝ))ᵀ * (Δ • A + (1 : Matrix nx nx ℝ))) + Δ • Q) =
      (Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
        (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ))⁻¹ *
        (Δ • A + (1 : Matrix nx nx ℝ)) -
      (μ / (1 + μ * Δ * β)) •
        ((Δ • A + (1 : Matrix nx nx ℝ))ᵀ * (Δ • A + (1 : Matrix nx nx ℝ))) := by
    nth_rw 1 [← hwood]; abel
  rw [hrew]; exact hconj

private lemma minEigenvalue_smul_of_nonneg [Nonempty nx] {M : Matrix nx nx ℝ}
    (hM : M.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    (hM.smul (IsSelfAdjoint.all c)).minEigenvalue = c * hM.minEigenvalue := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
    set v : nx → ℝ := (hM.eigenvectorBasis i).ofLp
    have hpsd : (c • M - (hM.smul (IsSelfAdjoint.all c)).minEigenvalue •
        (1 : Matrix nx nx ℝ)).PosSemidef := by
      rw [← Matrix.le_iff]
      exact (smul_one_le_iff_minEigenvalue (hM.smul (IsSelfAdjoint.all c)) _).mpr le_rfl
    have hquad := hpsd.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hquad
    have hvec : M *ᵥ v = hM.eigenvalues i • v := hM.mulVec_eigenvectorBasis i
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hn := hM.eigenvectorBasis.norm_eq_one i
      have hsq : ‖hM.eigenvectorBasis i‖ ^ 2 = v ⬝ᵥ v := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, Real.norm_eq_abs, sq]
      rw [← hsq, hn, one_pow]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hvec, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, ← sub_smul, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, sub_nonneg] at hquad
    rw [← hi]; exact hquad
  · refine (smul_one_le_iff_minEigenvalue (hM.smul (IsSelfAdjoint.all c)) _).mp ?_
    have h1 : hM.minEigenvalue • (1 : Matrix nx nx ℝ) ≤ M :=
      (smul_one_le_iff_minEigenvalue hM _).mpr le_rfl
    rw [Matrix.le_iff] at h1 ⊢
    have hrew : c • M - (c * hM.minEigenvalue) • (1 : Matrix nx nx ℝ) =
        c • (M - hM.minEigenvalue • (1 : Matrix nx nx ℝ)) := by
      rw [smul_sub, smul_smul]
    rw [hrew]; exact h1.smul hc

private lemma minEigenvalue_add_one [Nonempty nx] {M : Matrix nx nx ℝ} (hM : M.IsHermitian) :
    (hM.add Matrix.isHermitian_one).minEigenvalue = hM.minEigenvalue + 1 := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := hM.isLeast_range_eigenvalues_minEigenvalue.1
    set v : nx → ℝ := (hM.eigenvectorBasis i).ofLp
    have hpsd : ((M + (1 : Matrix nx nx ℝ)) -
        (hM.add Matrix.isHermitian_one).minEigenvalue •
        (1 : Matrix nx nx ℝ)).PosSemidef := by
      rw [← Matrix.le_iff]
      exact (smul_one_le_iff_minEigenvalue (hM.add Matrix.isHermitian_one) _).mpr le_rfl
    have hquad := hpsd.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hquad
    have hvec : M *ᵥ v = hM.eigenvalues i • v := hM.mulVec_eigenvectorBasis i
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hn := hM.eigenvectorBasis.norm_eq_one i
      have hsq : ‖hM.eigenvectorBasis i‖ ^ 2 = v ⬝ᵥ v := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, Real.norm_eq_abs, sq]
      rw [← hsq, hn, one_pow]
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, hvec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at hquad
    have hquad' : 0 ≤ ((hM.eigenvalues i + 1) -
        (hM.add Matrix.isHermitian_one).minEigenvalue) * (v ⬝ᵥ v) := by
      have hvec_eq : hM.eigenvalues i • v + v -
          (hM.add Matrix.isHermitian_one).minEigenvalue • v =
          ((hM.eigenvalues i + 1) -
            (hM.add Matrix.isHermitian_one).minEigenvalue) • v := by
        ext k; simp; ring
      rw [hvec_eq, dotProduct_smul, smul_eq_mul] at hquad
      exact hquad
    rw [hv_norm, mul_one, sub_nonneg, hi] at hquad'
    exact hquad'
  · refine (smul_one_le_iff_minEigenvalue (hM.add Matrix.isHermitian_one) _).mp ?_
    have h1 : hM.minEigenvalue • (1 : Matrix nx nx ℝ) ≤ M :=
      (smul_one_le_iff_minEigenvalue hM _).mpr le_rfl
    rw [Matrix.le_iff] at h1 ⊢
    have hrew : (M + (1 : Matrix nx nx ℝ)) -
        (hM.minEigenvalue + 1) • (1 : Matrix nx nx ℝ) =
        M - hM.minEigenvalue • (1 : Matrix nx nx ℝ) := by
      rw [add_smul, one_smul]; abel
    rw [hrew]; exact h1

/-- **Smallest-eigenvalue lower bound (Section 5.2, Eq. (19))**: when `Δ > 0`, `Q ⪰ 0`, `R ≻ 0`,
and `B ≠ 0`, every positive-definite `UARE-R` solution `P` satisfies `φ ≤ λ_{min}(P)`. -/
theorem uarer_phi_le_minEigenvalue [Nonempty nx] [Nonempty ny] {A : Matrix nx nx ℝ}
    {B : Matrix nx ny ℝ} {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {Δ : ℝ} {P : Matrix nx nx ℝ}
    (hΔ : 0 < Δ) (hB : B ≠ 0) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hP : P.PosDef) (hres : uarerResidual A B Q R Δ P = 0) :
    uarerPhi A B Q R Δ ≤ hP.isHermitian.minEigenvalue := by
  set μ := hP.isHermitian.minEigenvalue
  set β := hR.inv.isHermitian.maxEigenvalue * (B.toEuclideanLin.singularValues 0) ^ 2
  have hA_sym : (A + Aᵀ + Δ • (Aᵀ * A)).IsHermitian :=
    (Matrix.isHermitian_add_transpose_self A).add
      ((Matrix.posSemidef_transpose_mul_self A).isHermitian.smul (IsSelfAdjoint.all Δ))
  set α := hA_sym.minEigenvalue
  set q := hQ.isHermitian.minEigenvalue
  have hμ : 0 < μ := hP.minEigenvalue_pos
  have hq : 0 ≤ q := hQ.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hQ
  have hβ : 0 < β := by
    have hRinv_pos : 0 < hR.inv.isHermitian.maxEigenvalue :=
      lt_of_lt_of_le hR.inv.minEigenvalue_pos hR.inv.isHermitian.minEigenvalue_le_maxEigenvalue
    have hsing_ne : B.toEuclideanLin.singularValues 0 ≠ 0 := by
      intro h0
      have hle := mul_transpose_le_sq_singularValues_zero B
      rw [h0, sq, mul_zero, zero_smul, Matrix.le_iff, zero_sub] at hle
      have hneg : (B * Bᵀ).PosSemidef := Matrix.posSemidef_transpose_mul_self Bᵀ
      have hzero : ∀ (i : nx) (k : ny), B i k = 0 := by
        intro i k
        have hd_i : (B * Bᵀ) i i = 0 := by
          have h1 : 0 ≤ (B * Bᵀ) i i := hneg.diag_nonneg
          have h2 : 0 ≤ (-(B * Bᵀ)) i i := hle.diag_nonneg
          simp only [Matrix.neg_apply] at h2
          linarith
        have hsum : ∑ l : ny, B i l ^ 2 = 0 := by
          simpa [Matrix.mul_apply, sq] using hd_i
        exact sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg (B i l))).mp hsum k
            (Finset.mem_univ k))
      apply hB
      ext i k
      exact hzero i k
    exact mul_pos hRinv_pos (sq_pos_of_ne_zero hsing_ne)
  have hstep := uarer_step_lower_bound hΔ hR hP hres
  dsimp only at hstep
  have hgram_id : (Δ • A + (1 : Matrix nx nx ℝ))ᵀ * (Δ • A + (1 : Matrix nx nx ℝ)) =
      Δ • (A + Aᵀ + Δ • (Aᵀ * A)) + (1 : Matrix nx nx ℝ) := by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
    abel
  have hgram_sym :
      ((Δ • A + (1 : Matrix nx nx ℝ))ᵀ * (Δ • A + (1 : Matrix nx nx ℝ))).IsHermitian :=
    (Matrix.posSemidef_transpose_mul_self (Δ • A + (1 : Matrix nx nx ℝ))).isHermitian
  have hgram_eig : hgram_sym.minEigenvalue = Δ * α + 1 := by
    have h1 := ((hA_sym.smul (IsSelfAdjoint.all Δ)).add Matrix.isHermitian_one).minEigenvalue_congr
      hgram_id.symm hgram_sym
    rw [← h1]
    exact (minEigenvalue_add_one (hA_sym.smul (IsSelfAdjoint.all Δ))).trans
      (by rw [minEigenvalue_smul_of_nonneg hA_sym hΔ.le])
  have hcoeff : 0 ≤ μ / (1 + μ * Δ * β) := by positivity
  have hlhs_sym : ((μ / (1 + μ * Δ * β)) •
      ((Δ • A + (1 : Matrix nx nx ℝ))ᵀ * (Δ • A + (1 : Matrix nx nx ℝ))) + Δ • Q).IsHermitian :=
    (hgram_sym.smul (IsSelfAdjoint.all _)).add (hQ.isHermitian.smul (IsSelfAdjoint.all Δ))
  have hweyl : (μ / (1 + μ * Δ * β)) * (Δ * α + 1) + Δ * q ≤ μ := by
    have h1 := ((hgram_sym.smul (IsSelfAdjoint.all (μ / (1 + μ * Δ * β)))).le_minEigenvalue_add
      (hQ.isHermitian.smul (IsSelfAdjoint.all Δ)))
    rw [minEigenvalue_smul_of_nonneg hgram_sym hcoeff, hgram_eig,
      minEigenvalue_smul_of_nonneg hQ.isHermitian hΔ.le] at h1
    have hle_min : hlhs_sym.minEigenvalue ≤ μ := by
      have h2 := (smul_one_le_iff_minEigenvalue hlhs_sym hlhs_sym.minEigenvalue).mpr le_rfl
      exact (smul_one_le_iff_minEigenvalue hP.isHermitian _).mp (h2.trans hstep)
    exact h1.trans hle_min
  have hdenom : 0 < 1 + μ * Δ * β := by positivity
  have hmul : ((μ / (1 + μ * Δ * β)) * (Δ * α + 1) + Δ * q) * (1 + μ * Δ * β) ≤
      μ * (1 + μ * Δ * β) :=
    mul_le_mul_of_nonneg_right hweyl hdenom.le
  rw [add_mul, mul_right_comm (μ / (1 + μ * Δ * β)), div_mul_cancel₀ _ hdenom.ne'] at hmul
  have hquad_Δ : 0 ≤ Δ * (β * μ ^ 2 - (α + Δ * q * β) * μ - q) := by linarith
  have hquad : 0 ≤ β * μ ^ 2 + (-(α + Δ * q * β)) * μ - q := by
    have h1 := nonneg_of_mul_nonneg_right hquad_Δ hΔ
    linarith
  rw [uarerPhi_eq A B hQ.isHermitian hR.inv.isHermitian Δ]
  exact uarerQuadRoot_le_of_quad_ge hβ hq hμ hquad

/-- **First matrix lower bound (`P_{l0} ≤ P`)**: when `Δ > 0`, `Q ⪰ 0`, `R ≻ 0`, `B ≠ 0`, and
`0 < φ`, every positive-definite `UARE-R` solution `P` satisfies
`uarerLowerBound₀ A B Q R Δ ≤ P`. -/
theorem uarer_lowerBound₀_le [Nonempty nx] [Nonempty ny] {A : Matrix nx nx ℝ}
    {B : Matrix nx ny ℝ} {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {Δ : ℝ} {P : Matrix nx nx ℝ}
    (hΔ : 0 < Δ) (hB : B ≠ 0) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hφ : 0 < uarerPhi A B Q R Δ) (hsol : IsUARERSolution A B Q R Δ P) :
    uarerLowerBound₀ A B Q R Δ ≤ P := by
  rw [isUARERSolution_def] at hsol
  rcases hsol with ⟨hP, hres⟩
  have hφ_le := uarer_phi_le_minEigenvalue hΔ hB hQ hR hP hres
  have hinv_le : (hP.isHermitian.minEigenvalue)⁻¹ ≤ (uarerPhi A B Q R Δ)⁻¹ :=
    inv_anti₀ hφ hφ_le
  have hM_pd : (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ)).PosDef :=
    posDef_add_smul_mul_posSemidef_mul_transpose hP.inv hR.inv.posSemidef B hΔ.le
  have hle : P⁻¹ + Δ • (B * R⁻¹ * Bᵀ) ≤
      (uarerPhi A B Q R Δ)⁻¹ • (1 : Matrix nx nx ℝ) + Δ • (B * R⁻¹ * Bᵀ) := by
    have h1 := posDef_inv_le_minEigenvalue_inv_smul_one hP
    rw [Matrix.le_iff] at h1 ⊢
    have hrew : ((uarerPhi A B Q R Δ)⁻¹ • (1 : Matrix nx nx ℝ) + Δ • (B * R⁻¹ * Bᵀ)) -
        (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ)) =
        ((hP.isHermitian.minEigenvalue)⁻¹ • (1 : Matrix nx nx ℝ) - P⁻¹) +
          ((uarerPhi A B Q R Δ)⁻¹ - (hP.isHermitian.minEigenvalue)⁻¹) •
            (1 : Matrix nx nx ℝ) := by
      rw [sub_smul]; abel
    rw [hrew]
    exact h1.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hinv_le))
  have hinv_mat := hM_pd.inv_le_inv hle
  have hwood := uarer_woodbury_form hΔ hR ((isUARERSolution_def A B Q R Δ P).mpr ⟨hP, hres⟩)
  rw [uarerLowerBound₀_def]
  rw [Matrix.le_iff] at hinv_mat ⊢
  have hrew : P - ((Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
      ((uarerPhi A B Q R Δ)⁻¹ • (1 : Matrix nx nx ℝ) + Δ • (B * R⁻¹ * Bᵀ))⁻¹ *
      (Δ • A + (1 : Matrix nx nx ℝ)) + Δ • Q) =
      (Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
        ((P⁻¹ + Δ • (B * R⁻¹ * Bᵀ))⁻¹ -
          ((uarerPhi A B Q R Δ)⁻¹ • (1 : Matrix nx nx ℝ) + Δ • (B * R⁻¹ * Bᵀ))⁻¹) *
        (Δ • A + (1 : Matrix nx nx ℝ)) := by
    nth_rw 1 [← hwood]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hrew]
  exact hinv_mat.conjTranspose_mul_mul_same (Δ • A + (1 : Matrix nx nx ℝ))

/-- Positive definiteness of `P_{l0}` when `Δ > 0`, `R ≻ 0`, `Q ⪰ 0`, `0 < φ`, and either `Q ≻ 0`
or `Δ A + I` is invertible. -/
theorem posDef_uarerLowerBound₀ [Nonempty nx] [Nonempty ny] {A : Matrix nx nx ℝ}
    {B : Matrix nx ny ℝ} {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {Δ : ℝ}
    (hΔ : 0 < Δ) (hQ : Q.PosSemidef) (hR : R.PosDef) (hφ : 0 < uarerPhi A B Q R Δ)
    (hQ_or : Q.PosDef ∨ IsUnit (Δ • A + (1 : Matrix nx nx ℝ))) :
    (uarerLowerBound₀ A B Q R Δ).PosDef := by
  rw [uarerLowerBound₀_def]
  have hinner : ((uarerPhi A B Q R Δ)⁻¹ • (1 : Matrix nx nx ℝ) + Δ • (B * R⁻¹ * Bᵀ)).PosDef :=
    posDef_add_smul_mul_posSemidef_mul_transpose
      (Matrix.PosDef.one.smul (inv_pos.mpr hφ)) hR.inv.posSemidef B hΔ.le
  rcases hQ_or with hQpd | hAunit
  · rw [add_comm]
    exact (hQpd.smul hΔ).add_posSemidef
      (hinner.inv.posSemidef.conjTranspose_mul_mul_same _)
  · refine Matrix.PosDef.add_posSemidef ?_ (hQ.smul hΔ.le)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (hinner.inv.posSemidef.conjTranspose_mul_mul_same _).isHermitian ?_
    intro x hx
    simp only [star_trivial]
    set A_shift := Δ • A + (1 : Matrix nx nx ℝ)
    set M_inv := ((uarerPhi A B Q R Δ)⁻¹ • (1 : Matrix nx nx ℝ) + Δ • (B * R⁻¹ * Bᵀ))⁻¹
    have hM_symm : M_invᵀ = M_inv := hinner.inv.isHermitian
    have hAx_ne : A_shift *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      have h1 : A_shift⁻¹ *ᵥ (A_shift *ᵥ x) = x := by
        rw [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul A_shift ((Matrix.isUnit_iff_isUnit_det A_shift).mp hAunit),
          Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at h1
      exact h1.symm
    have hquad : (A_shift *ᵥ x) ⬝ᵥ (M_inv *ᵥ (A_shift *ᵥ x)) =
        x ⬝ᵥ ((A_shiftᵀ * M_inv * A_shift) *ᵥ x) := by
      calc (A_shift *ᵥ x) ⬝ᵥ (M_inv *ᵥ (A_shift *ᵥ x))
          = (A_shift *ᵥ x) ⬝ᵥ ((M_inv * A_shift) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = ((A_shift *ᵥ x) ᵥ* (M_inv * A_shift)) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
        _ = ((M_inv * A_shift)ᵀ *ᵥ (A_shift *ᵥ x)) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
        _ = x ⬝ᵥ ((M_inv * A_shift)ᵀ *ᵥ (A_shift *ᵥ x)) := dotProduct_comm _ _
        _ = x ⬝ᵥ ((A_shiftᵀ * M_inv * A_shift) *ᵥ x) := by
            rw [Matrix.transpose_mul, hM_symm, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← hquad]
    exact hinner.inv.dotProduct_mulVec_pos hAx_ne

/-- **Theorem 1 (Section 5.2, Eqs. (5)–(8))**: let `P` be a positive-definite solution of `UARE-R`
with `Δ > 0`, `B ≠ 0`, `Q ⪰ 0`, `R ≻ 0`, `φ > 0`, and either `Q ≻ 0` or `Δ A + I` invertible.
Then `P_{l1} ≤ P`, where `P_{l1} = (Δ A + I)ᵀ (P_{l0}⁻¹ + Δ B R⁻¹ Bᵀ)⁻¹ (Δ A + I) + Δ Q`. -/
theorem uarer_lowerBound₁_le [Nonempty nx] [Nonempty ny] {A : Matrix nx nx ℝ}
    {B : Matrix nx ny ℝ} {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {Δ : ℝ} {P : Matrix nx nx ℝ}
    (hΔ : 0 < Δ) (hB : B ≠ 0) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hφ : 0 < uarerPhi A B Q R Δ)
    (hQ_or : Q.PosDef ∨ IsUnit (Δ • A + (1 : Matrix nx nx ℝ)))
    (hsol : IsUARERSolution A B Q R Δ P) :
    uarerLowerBound₁ A B Q R Δ ≤ P := by
  have hPl0_le := uarer_lowerBound₀_le hΔ hB hQ hR hφ hsol
  have hPl0_pd := posDef_uarerLowerBound₀ hΔ hQ hR hφ hQ_or
  rw [isUARERSolution_def] at hsol
  rcases hsol with ⟨hP, hres⟩
  set Pl0 := uarerLowerBound₀ A B Q R Δ
  have hinv_Pl0 : P⁻¹ ≤ Pl0⁻¹ := hPl0_pd.inv_le_inv hPl0_le
  have hM_pd : (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ)).PosDef :=
    posDef_add_smul_mul_posSemidef_mul_transpose hP.inv hR.inv.posSemidef B hΔ.le
  have hle : P⁻¹ + Δ • (B * R⁻¹ * Bᵀ) ≤ Pl0⁻¹ + Δ • (B * R⁻¹ * Bᵀ) := by
    rw [Matrix.le_iff] at hinv_Pl0 ⊢
    have hrew : (Pl0⁻¹ + Δ • (B * R⁻¹ * Bᵀ)) - (P⁻¹ + Δ • (B * R⁻¹ * Bᵀ)) = Pl0⁻¹ - P⁻¹ := by
      abel
    rw [hrew]; exact hinv_Pl0
  have hinv_mat := hM_pd.inv_le_inv hle
  have hwood := uarer_woodbury_form hΔ hR ((isUARERSolution_def A B Q R Δ P).mpr ⟨hP, hres⟩)
  rw [uarerLowerBound₁_def]
  rw [Matrix.le_iff] at hinv_mat ⊢
  have hrew : P - ((Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
      (Pl0⁻¹ + Δ • (B * R⁻¹ * Bᵀ))⁻¹ *
      (Δ • A + (1 : Matrix nx nx ℝ)) + Δ • Q) =
      (Δ • A + (1 : Matrix nx nx ℝ))ᵀ *
        ((P⁻¹ + Δ • (B * R⁻¹ * Bᵀ))⁻¹ - (Pl0⁻¹ + Δ • (B * R⁻¹ * Bᵀ))⁻¹) *
        (Δ • A + (1 : Matrix nx nx ℝ)) := by
    nth_rw 1 [← hwood]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hrew]
  exact hinv_mat.conjTranspose_mul_mul_same (Δ • A + (1 : Matrix nx nx ℝ))

/-- **Theorem 1 specialized to the Kalman filter DARE** (`Δ = 1`, `A_UARE = Aᵀ - I`,
`B_UARE = Cᵀ`). -/
theorem dare_lowerBound₁_le [Nonempty nx] [Nonempty ny] {A : Matrix nx nx ℝ}
    {C : Matrix ny nx ℝ} {Q : Matrix nx nx ℝ} {R : Matrix ny ny ℝ} {P : Matrix nx nx ℝ}
    (hC : C ≠ 0) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hφ : 0 < uarerPhi (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1)
    (hQ_or : Q.PosDef ∨ IsUnit A)
    (hsol : IsDARESolution A C Q R P) :
    uarerLowerBound₁ (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1 ≤ P := by
  have hC' : Cᵀ ≠ 0 := fun h0 ↦ hC (by simpa using congrArg Matrix.transpose h0)
  have hA1 : (1 : ℝ) • (Aᵀ - (1 : Matrix nx nx ℝ)) + (1 : Matrix nx nx ℝ) = Aᵀ := by
    rw [one_smul, sub_add_cancel]
  have hAT_unit : IsUnit A → IsUnit Aᵀ := by
    intro h
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact h
  have hQ_or' : Q.PosDef ∨
      IsUnit ((1 : ℝ) • (Aᵀ - (1 : Matrix nx nx ℝ)) + (1 : Matrix nx nx ℝ)) := by
    rw [hA1]
    exact hQ_or.imp_right hAT_unit
  rw [isDARESolution_def] at hsol
  have hsol' : IsUARERSolution (Aᵀ - (1 : Matrix nx nx ℝ)) Cᵀ Q R 1 P := by
    rw [isUARERSolution_def]
    refine ⟨hsol.1, ?_⟩
    rw [uarerResidual_one_eq_dareResidual]
    exact hsol.2
  exact uarer_lowerBound₁_le zero_lt_one hC' hQ hR hφ hQ_or' hsol'

end UareLowerBound

end Papers.arxiv_2003_06029
