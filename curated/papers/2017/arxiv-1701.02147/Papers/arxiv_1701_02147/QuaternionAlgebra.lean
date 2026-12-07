module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Breiter and K. Langner,
"Kustaanheimo-Stiefel transformation with an arbitrary defining vector",
arXiv:1701.02147v1 (2017-01-09), https://arxiv.org/abs/1701.02147,
DOI 10.1007/s10569-017-9754-z. Original paper copyright (c) 2017 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import PaperLib.Algebra.Quaternion.SpatialRotation
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# KS1 Transformation, Spinor Regularization, and Quaternion Algebra

Formalization of Section 2 (Section 2, lines 134–420) of S. Breiter and K. Langner,
*"Kustaanheimo-Stiefel transformation with an arbitrary defining vector"* (`arXiv:1701.02147v1`,
`main.tex`):

1. **Spinor regularization and KS1 $L$-matrix (§2.1)**:
   - Hermitian Pauli representation `ksPauliMatrix r x` built from `TauCeti.pauli`, its explicit
     matrix form, trace, and null Minkowski determinant `r^2 - x ⬝ᵥ x`.
   - Spinor outer product `spinorOuterProd S₁ S₂`, the spinor KS forward map `ksSpinorForward`
     and radius `ksSpinorRadius`, norm identity `‖WithLp.toLp 2 (ksSpinorForward s)‖ =
     ksSpinorRadius s`, and `U(1)` phase invariance under `(S₁, S₂) ↦ (S₁ e^{iφ}, S₂ e^{iφ})`.
   - Spinor-to-`ℝ⁴` reassignment `spinorOfKS1`, KS1 quadratic map `ks1Forward`, `4 × 4` KS1
     $L$-matrix `ksLMatrix` satisfying `ksLMatrix u *ᵥ u = ![x₀, x₁, x₂, 0]` and
     `(ksLMatrix u)ᵀ * ksLMatrix u = (u ⬝ᵥ u) • 1`.
   - Equivalence of the complex spinor bilinear constraint `spinorBilinear` (and its imaginary-part
     formulation) with the real KS1 bilinear constraint `ks1Bilinear`, first-integral and energy
     identities, Kepler regularization from the spinor oscillator `s'' = (h / 2) • s`, and a
     non-constant circular-orbit spinor witness.
2. **Quaternion algebra, cross product, Vivarelli, and Deprit–Elipe–Ferrer (§2.2)**:
   - Scalar–vector inner product identity and cyclic mixed dot product `⟪star u, v * w⟫ =
     ⟪star w, u * v⟫ = ⟪star v, w * u⟫`.
   - Quaternion outer / cross product `quatWedge u v = (1 / 2) • (v * star u - u * star v)`,
     scalar-vector formula, purity `(quatWedge u v).re = 0`, factor exchange rule
     `quatWedge (u * v) w = quatWedge u (w * star v)`, and full algebraic API.
   - Vivarelli anti-involute `antiInvolute u = ⟨0, 0, 0, 1⟩ * star u * star ⟨0, 0, 0, 1⟩` and
     Deprit–Elipe–Ferrer transformation `v * ⟨0, 1, 0, 0⟩ * star v` under `depritOfVivarelli`,
     both recovering `ks1Forward`.
3. **Kustaanheimo–Stiefel meet Euler–Rodrigues and Saha's KS3 (§2.3)**:
   - Bridges between `Quaternion.axisAngleQuat` / `Quaternion.rotateVec` and
     `Quaternion.axisAngle` / `Quaternion.rotMatrix` (`WithLp.ofLp (rotateVec q v) =
     rotMatrix q *ᵥ WithLp.ofLp v`).
   - Geometric interpretation: normalizing `depritOfVivarelli u` gives a unit quaternion in
     `SO(3)` rotating `e₁ = (1, 0, 0)` onto `r⁻¹ • ks1Forward u`.
   - Saha's KS3 variant `star v * ⟨0, 0, 0, 1⟩ * v` matching `(rotMatrix v)ᵀ *ᵥ ![0, 0, 1]`
     (third row of `rotMatrix v`, i.e., the inverse rotation sending `r⁻¹ • x` to `e₃`).

## Main declarations

* `Papers.arxiv_1701_02147.ksPauliMatrix`, `Papers.arxiv_1701_02147.det_ksPauliMatrix`:
  Hermitian Pauli matrix `S(r, x)` via `TauCeti.pauli` and its Minkowski determinant.
* `Papers.arxiv_1701_02147.spinorOuterProd`, `Papers.arxiv_1701_02147.ksSpinorForward`,
  `Papers.arxiv_1701_02147.ksSpinorRadius`, `Papers.arxiv_1701_02147.ksPauliMatrix_ksSpinorForward`,
  `Papers.arxiv_1701_02147.norm_toLp_ksSpinorForward`,
  `Papers.arxiv_1701_02147.ksSpinorForward_mul_exp`:
  rank-2 spinor outer product, KS spinor map, norm identity, and `U(1)` fiber invariance.
* `Papers.arxiv_1701_02147.spinorOfKS1`, `Papers.arxiv_1701_02147.ks1Forward`,
  `Papers.arxiv_1701_02147.ksLMatrix`, `Papers.arxiv_1701_02147.ksLMatrix_mulVec_self`,
  `Papers.arxiv_1701_02147.ksLMatrix_transpose_mul_self`: KS1 coordinates and $L$-matrix identities.
* `Papers.arxiv_1701_02147.spinorBilinear`, `Papers.arxiv_1701_02147.ks1Bilinear`,
  `Papers.arxiv_1701_02147.spinorBilinear_spinorOfKS1_eq_zero_iff`,
  `Papers.arxiv_1701_02147.hasDerivAt_inv_smul_deriv_ksSpinorForward_of_oscillator`,
  `Papers.arxiv_1701_02147.hasDerivAt_deriv_ksSpinorForward_comp_of_oscillator`,
  `Papers.arxiv_1701_02147.spinorKepler_circular_witness`: bilinear constraint equivalence and
  Kepler regularization from the spinor oscillator.
* `Papers.arxiv_1701_02147.inner_star_mul_cycle`, `Papers.arxiv_1701_02147.quatWedge`,
  `Papers.arxiv_1701_02147.quatWedge_eq_ofVec`, `Papers.arxiv_1701_02147.quatWedge_mul_left`:
  cyclic mixed dot product and quaternion cross product with factor exchange.
* `Papers.arxiv_1701_02147.antiInvolute`,
  `Papers.arxiv_1701_02147.finFourLinearEquiv_mul_antiInvolute`,
  `Papers.arxiv_1701_02147.depritOfVivarelli`,
  `Papers.arxiv_1701_02147.depritOfVivarelli_mul_e1_mul_star`:
  Vivarelli and Deprit–Elipe–Ferrer quaternion formulations of KS1.
* `Papers.arxiv_1701_02147.ofLp_rotateVec`,
  `Papers.arxiv_1701_02147.rotateVec_inv_sqrt_smul_depritOfVivarelli_e1`,
  `Papers.arxiv_1701_02147.vecPart_star_mul_e3_mul_self`,
  `Papers.arxiv_1701_02147.rotateVec_normalized_saha_ks3`:
  Euler–Rodrigues rotation interpretation of KS1 and Saha's KS3 inverse rotation.

## Source correspondence

* `main.tex` (Section 2, lines 134–420):
  - Eq. (1) (148), Eq. (2) (153): `ksPauliMatrix`,
    `ksPauliMatrix_eq_pauli_basis`, `ksPauliMatrix_eq_matrix`, `det_ksPauliMatrix`.
  - Eq. (3) (168), Eq. (4) (186): `spinorOuterProd`, `ksSpinorForward`,
    `ksSpinorRadius`, `ksPauliMatrix_ksSpinorForward`,
    `ksPauliMatrix_eq_spinorOuterProd_iff`, `norm_toLp_ksSpinorForward`,
    `ksSpinorForward_mul_exp`.
  - Eq. (5) (201), Eq. (6) (207), Eq. (7) (211), footnote (214):
    `spinorBilinear`, `spinorBilinear_eq_zero_iff_im_eq_zero`,
    `hasDerivAt_inv_smul_deriv_ksSpinorForward_of_oscillator`,
    `hasDerivAt_deriv_ksSpinorForward_comp_of_oscillator`, `keplerEnergy_of_spinor`.
  - Eq. (8) (224), Eq. (9) (228), Eq. (10) (235), Eq. (11) (242),
    Eq. (12) (246): `spinorOfKS1`, `ks1Forward`, `ks1Bilinear`,
    `spinorBilinear_spinorOfKS1_eq_zero_iff`, `ksLMatrix`, `ksLMatrix_mulVec_self`,
    `ksLMatrix_transpose_mul_self`.
  - Eq. (13)–Eq. (19) (275–307): `inner_eq_re_mul_add_inner_vecPart`,
    `inner_star_mul_cycle`.
  - Eq. (20) (314), Eq. (21) (319): `quatWedge`, `re_quatWedge`,
    `quatWedge_eq_ofVec`, `quatWedge_mul_left`, `quatWedge_mul_right`.
  - Eq. (22) (332), Eq. (23) (345), Eq. (24) (351): `antiInvolute`,
    `finFourLinearEquiv_mul_antiInvolute`, `depritOfVivarelli`,
    `depritOfVivarelli_mul_e1_mul_star` (note footnote 337's Eq. (43) refers to Eq. (10)).
  - Eq. (25)–Eq. (28) (365–387), boxed quote (394–395):
    `axisAngleQuat_half_eq_axisAngle`, `ofLp_rotateVec`,
    `normSq_inv_sqrt_smul_depritOfVivarelli`,
    `rotMatrix_inv_sqrt_smul_depritOfVivarelli_mem_SO3`,
    `rotateVec_inv_sqrt_smul_depritOfVivarelli_e1`.
  - Eq. (29) (413) & lines 417–419: `vecPart_star_mul_e3_mul_self`,
    `star_mul_e3_mul_self_eq_rotMatrix_star_col`, `rotateVec_normalized_saha_ks3`.

-/

public section

open scoped Matrix Quaternion RealInnerProductSpace

namespace Papers.arxiv_1701_02147

/-! ### 1. Spinor regularization and KS1 $L$-matrix (§2.1) -/

section SpinorAndKS1

/-- Hermitian `2 × 2` complex Pauli matrix `S(r, x) = r σ₀ + x₀ σ₃ + x₁ σ₁ - x₂ σ₂`
(with `0`-indexed `x : Fin 3 → ℝ` corresponding to `(x₁, x₂, x₃)`), expressed directly via
`TauCeti.pauli`. -/
@[expose]
noncomputable def ksPauliMatrix (r : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli ![x 1, -x 2, x 0]

/-- Explicit definition of `ksPauliMatrix` in terms of `TauCeti.pauli`. -/
theorem ksPauliMatrix_def (r : ℝ) (x : Fin 3 → ℝ) :
    ksPauliMatrix r x =
      (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli ![x 1, -x 2, x 0] := rfl

/-- Decomposition of `ksPauliMatrix r x` in the Pauli basis `σ₀, σ₃, σ₁, σ₂`. -/
theorem ksPauliMatrix_eq_pauli_basis (r : ℝ) (x : Fin 3 → ℝ) :
    ksPauliMatrix r x =
      (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (x 0 : ℂ) • TauCeti.pauli ![0, 0, 1] +
        (x 1 : ℂ) • TauCeti.pauli ![1, 0, 0] -
        (x 2 : ℂ) • TauCeti.pauli ![0, 1, 0] := by
  rw [ksPauliMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
  ring

/-- Explicit `2 × 2` complex entry form of `ksPauliMatrix r x`. -/
theorem ksPauliMatrix_eq_matrix (r : ℝ) (x : Fin 3 → ℝ) :
    ksPauliMatrix r x =
      Matrix.of
        ![![(r : ℂ) + (x 0 : ℂ), (x 1 : ℂ) + Complex.I * (x 2 : ℂ)],
          ![(x 1 : ℂ) - Complex.I * (x 2 : ℂ), (r : ℂ) - (x 0 : ℂ)]] := by
  rw [ksPauliMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply] <;> ring

@[simp, grind =] theorem ksPauliMatrix_zero_zero (r : ℝ) (x : Fin 3 → ℝ) :
    ksPauliMatrix r x 0 0 = (r : ℂ) + (x 0 : ℂ) := by rw [ksPauliMatrix_eq_matrix]; rfl

@[simp, grind =] theorem ksPauliMatrix_zero_one (r : ℝ) (x : Fin 3 → ℝ) :
    ksPauliMatrix r x 0 1 = (x 1 : ℂ) + Complex.I * (x 2 : ℂ) := by
  rw [ksPauliMatrix_eq_matrix]; rfl

@[simp, grind =] theorem ksPauliMatrix_one_zero (r : ℝ) (x : Fin 3 → ℝ) :
    ksPauliMatrix r x 1 0 = (x 1 : ℂ) - Complex.I * (x 2 : ℂ) := by
  rw [ksPauliMatrix_eq_matrix]; rfl

@[simp, grind =] theorem ksPauliMatrix_one_one (r : ℝ) (x : Fin 3 → ℝ) :
    ksPauliMatrix r x 1 1 = (r : ℂ) - (x 0 : ℂ) := by rw [ksPauliMatrix_eq_matrix]; rfl

/-- The Pauli matrix `ksPauliMatrix r x` is Hermitian for every `r : ℝ` and `x : Fin 3 → ℝ`. -/
theorem isHermitian_ksPauliMatrix (r : ℝ) (x : Fin 3 → ℝ) : (ksPauliMatrix r x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

/-- Trace of `ksPauliMatrix r x` equals `2 * r`. -/
@[simp, grind =] theorem trace_ksPauliMatrix (r : ℝ) (x : Fin 3 → ℝ) :
    (ksPauliMatrix r x).trace = 2 * (r : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp only [ksPauliMatrix_zero_zero, ksPauliMatrix_one_one]
  ring

/-- Determinant of `ksPauliMatrix r x` equals the Minkowski quadratic form `r ^ 2 - x ⬝ᵥ x`. -/
theorem det_ksPauliMatrix (r : ℝ) (x : Fin 3 → ℝ) :
    (ksPauliMatrix r x).det = ((r ^ 2 - dotProduct x x : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [ksPauliMatrix_zero_zero, ksPauliMatrix_zero_one, ksPauliMatrix_one_zero,
    ksPauliMatrix_one_one, dotProduct, Fin.sum_univ_three]
  push_cast
  linear_combination (x 2 : ℂ) ^ 2 * Complex.I_sq

/-- `ksPauliMatrix r x` is singular if and only if `(r, x)` is a Minkowski null vector
`r ^ 2 = x ⬝ᵥ x`. -/
theorem det_ksPauliMatrix_eq_zero_iff (r : ℝ) (x : Fin 3 → ℝ) :
    (ksPauliMatrix r x).det = 0 ↔ r ^ 2 = dotProduct x x := by
  rw [det_ksPauliMatrix, Complex.ofReal_eq_zero, sub_eq_zero]

/-- Spinor Hermitian outer product `2 * s * s^*` for a complex 2-spinor `(S₁, S₂)`. -/
@[expose]
def spinorOuterProd (S₁ S₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ) • Matrix.of ![![S₁ * star S₁, S₁ * star S₂], ![star S₁ * S₂, S₂ * star S₂]]

/-- Explicit definition of `spinorOuterProd`. -/
theorem spinorOuterProd_def (S₁ S₂ : ℂ) :
    spinorOuterProd S₁ S₂ =
      (2 : ℂ) • Matrix.of ![![S₁ * star S₁, S₁ * star S₂], ![star S₁ * S₂, S₂ * star S₂]] := rfl

@[simp, grind =] theorem spinorOuterProd_zero_zero (S₁ S₂ : ℂ) :
    spinorOuterProd S₁ S₂ 0 0 = 2 * (S₁ * star S₁) := by rw [spinorOuterProd_def]; simp

@[simp, grind =] theorem spinorOuterProd_zero_one (S₁ S₂ : ℂ) :
    spinorOuterProd S₁ S₂ 0 1 = 2 * (S₁ * star S₂) := by rw [spinorOuterProd_def]; simp

@[simp, grind =] theorem spinorOuterProd_one_zero (S₁ S₂ : ℂ) :
    spinorOuterProd S₁ S₂ 1 0 = 2 * (star S₁ * S₂) := by rw [spinorOuterProd_def]; simp

@[simp, grind =] theorem spinorOuterProd_one_one (S₁ S₂ : ℂ) :
    spinorOuterProd S₁ S₂ 1 1 = 2 * (S₂ * star S₂) := by rw [spinorOuterProd_def]; simp

/-- The spinor outer product `spinorOuterProd S₁ S₂` is Hermitian. -/
theorem isHermitian_spinorOuterProd (S₁ S₂ : ℂ) : (spinorOuterProd S₁ S₂).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- The spinor outer product `spinorOuterProd S₁ S₂` has rank at most one, hence determinant `0`. -/
@[simp, grind =] theorem det_spinorOuterProd (S₁ S₂ : ℂ) :
    (spinorOuterProd S₁ S₂).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [spinorOuterProd_zero_zero, spinorOuterProd_zero_one,
    spinorOuterProd_one_zero, spinorOuterProd_one_one]
  ring

/-- Kustaanheimo spinor forward transformation `ℂ × ℂ → Fin 3 → ℝ` sending `(S₁, S₂)` to
`(|S₁|² - |S₂|², 2 Re (S₁ S₂*), 2 Im (S₁ S₂*))`. -/
@[expose]
noncomputable def ksSpinorForward (s : ℂ × ℂ) : Fin 3 → ℝ :=
  ![Complex.normSq s.1 - Complex.normSq s.2,
    2 * (s.1 * star s.2).re,
    2 * (s.1 * star s.2).im]

/-- Spinor radius `|S₁|² + |S₂|²` associated with `(S₁, S₂) : ℂ × ℂ`. -/
@[expose]
noncomputable def ksSpinorRadius (s : ℂ × ℂ) : ℝ :=
  Complex.normSq s.1 + Complex.normSq s.2

/-- Explicit definition of `ksSpinorForward`. -/
theorem ksSpinorForward_def (s : ℂ × ℂ) :
    ksSpinorForward s =
      ![Complex.normSq s.1 - Complex.normSq s.2,
        2 * (s.1 * star s.2).re,
        2 * (s.1 * star s.2).im] := rfl

/-- Explicit definition of `ksSpinorRadius`. -/
theorem ksSpinorRadius_def (s : ℂ × ℂ) :
    ksSpinorRadius s = Complex.normSq s.1 + Complex.normSq s.2 := rfl

@[simp, grind =] theorem ksSpinorForward_apply_zero (s : ℂ × ℂ) :
    ksSpinorForward s 0 = Complex.normSq s.1 - Complex.normSq s.2 := by
  rw [ksSpinorForward_def]; rfl
@[simp, grind =] theorem ksSpinorForward_apply_one (s : ℂ × ℂ) :
    ksSpinorForward s 1 = 2 * (s.1 * star s.2).re := by rw [ksSpinorForward_def]; rfl
@[simp, grind =] theorem ksSpinorForward_apply_two (s : ℂ × ℂ) :
    ksSpinorForward s 2 = 2 * (s.1 * star s.2).im := by rw [ksSpinorForward_def]; rfl

/-- The spinor radius `ksSpinorRadius s` is always nonnegative. -/
theorem ksSpinorRadius_nonneg (s : ℂ × ℂ) : 0 ≤ ksSpinorRadius s := by
  rw [ksSpinorRadius_def]
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- `ksSpinorRadius s = 0` if and only if `s = (0, 0)`. -/
theorem ksSpinorRadius_eq_zero_iff (s : ℂ × ℂ) : ksSpinorRadius s = 0 ↔ s = (0, 0) := by
  rw [ksSpinorRadius_def, add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _), Complex.normSq_eq_zero, Complex.normSq_eq_zero, Prod.ext_iff]

/-- Complexified first component of `ksSpinorForward`: `x₀ = S₁ S₁* - S₂ S₂*`. -/
theorem ksSpinorForward_zero_cast (S₁ S₂ : ℂ) :
    (ksSpinorForward (S₁, S₂) 0 : ℂ) = S₁ * star S₁ - S₂ * star S₂ := by
  rw [ksSpinorForward_apply_zero]
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp; ring

/-- Complexified second component of `ksSpinorForward`: `x₁ = S₁* S₂ + S₁ S₂*`. -/
theorem ksSpinorForward_one_cast (S₁ S₂ : ℂ) :
    (ksSpinorForward (S₁, S₂) 1 : ℂ) = star S₁ * S₂ + S₁ * star S₂ := by
  rw [ksSpinorForward_apply_one]
  apply Complex.ext <;> simp <;> ring

/-- Complexified third component of `ksSpinorForward`: `x₂ = i (S₁* S₂ - S₁ S₂*)`. -/
theorem ksSpinorForward_two_cast (S₁ S₂ : ℂ) :
    (ksSpinorForward (S₁, S₂) 2 : ℂ) = Complex.I * (star S₁ * S₂ - S₁ * star S₂) := by
  rw [ksSpinorForward_apply_two]
  apply Complex.ext
  · simp; ring
  · simp

/-- Complexified spinor radius: `r = S₁ S₁* + S₂ S₂*`. -/
theorem ksSpinorRadius_cast (S₁ S₂ : ℂ) :
    (ksSpinorRadius (S₁, S₂) : ℂ) = S₁ * star S₁ + S₂ * star S₂ := by
  rw [ksSpinorRadius_def]
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp; ring

/-- Equivalence of the Pauli matrix `S(r, x)` and the spinor outer product `spinorOuterProd`. -/
theorem ksPauliMatrix_ksSpinorForward (s : ℂ × ℂ) :
    ksPauliMatrix (ksSpinorRadius s) (ksSpinorForward s) = spinorOuterProd s.1 s.2 := by
  rcases s with ⟨S₁, S₂⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [ksSpinorRadius_def, Complex.normSq_apply] <;> ring

/-- `ksPauliMatrix r x = spinorOuterProd s.1 s.2` characterizes `r = ksSpinorRadius s` and
`x = ksSpinorForward s`. -/
theorem ksPauliMatrix_eq_spinorOuterProd_iff (r : ℝ) (x : Fin 3 → ℝ) (s : ℂ × ℂ) :
    ksPauliMatrix r x = spinorOuterProd s.1 s.2 ↔
      r = ksSpinorRadius s ∧ x = ksSpinorForward s := by
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 1 1).re) h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp only [ksPauliMatrix_zero_zero, ksPauliMatrix_one_one, ksPauliMatrix_zero_one,
      spinorOuterProd_zero_zero, spinorOuterProd_one_one, spinorOuterProd_zero_one,
      Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.conj_re, Complex.conj_im, Complex.star_def] at h00 h11 h01
    have h01re := congrArg Complex.re h01
    have h01im := congrArg Complex.im h01
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.add_im, Complex.mul_im,
      Complex.conj_re, Complex.conj_im] at h01re h01im
    refine ⟨?_, ?_⟩
    · rw [ksSpinorRadius_def, Complex.normSq_apply, Complex.normSq_apply]
      linarith
    · ext i
      fin_cases i <;> dsimp
      · rw [ksSpinorForward_apply_zero, Complex.normSq_apply, Complex.normSq_apply]
        linarith
      · rw [ksSpinorForward_apply_one]
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
        linarith
      · rw [ksSpinorForward_apply_two]
        simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        linarith
  · rintro ⟨rfl, rfl⟩
    exact ksPauliMatrix_ksSpinorForward s

/-- Squared Euclidean norm of `ksSpinorForward s` equals `ksSpinorRadius s ^ 2`. -/
theorem dotProduct_ksSpinorForward_self (s : ℂ × ℂ) :
    dotProduct (ksSpinorForward s) (ksSpinorForward s) = ksSpinorRadius s ^ 2 := by
  rw [dotProduct, Fin.sum_univ_three, ksSpinorRadius_def]
  simp only [ksSpinorForward_apply_zero, ksSpinorForward_apply_one, ksSpinorForward_apply_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Euclidean norm of `WithLp.toLp 2 (ksSpinorForward s)` equals `ksSpinorRadius s`. -/
theorem norm_toLp_ksSpinorForward (s : ℂ × ℂ) :
    ‖WithLp.toLp 2 (ksSpinorForward s)‖ = ksSpinorRadius s := by
  have hsq : ‖WithLp.toLp 2 (ksSpinorForward s)‖ ^ 2 = ksSpinorRadius s ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    have hdot := dotProduct_ksSpinorForward_self s
    rw [dotProduct, Fin.sum_univ_three] at hdot
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, ← sq]
    rw [← hdot]
    ring
  nlinarith [norm_nonneg (WithLp.toLp 2 (ksSpinorForward s)), ksSpinorRadius_nonneg s]

/-- Multiplication by a unit complex scalar preserves `ksSpinorForward`. -/
theorem ksSpinorForward_mul_of_normSq_eq_one {u : ℂ} (hu : Complex.normSq u = 1) (S₁ S₂ : ℂ) :
    ksSpinorForward (S₁ * u, S₂ * u) = ksSpinorForward (S₁, S₂) := by
  have hu_mul : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hu, Complex.ofReal_one]
  have hprod : (S₁ * u) * star (S₂ * u) = S₁ * star S₂ := by
    rw [star_mul]
    calc (S₁ * u) * (star u * star S₂) = S₁ * star S₂ * (u * star u) := by ring
      _ = S₁ * star S₂ := by rw [hu_mul, mul_one]
  ext i
  fin_cases i <;> dsimp
  · simp [ksSpinorForward_apply_zero, Complex.normSq_mul, hu]
  · rw [ksSpinorForward_apply_one, ksSpinorForward_apply_one, hprod]
  · rw [ksSpinorForward_apply_two, ksSpinorForward_apply_two, hprod]

/-- Multiplication by a unit complex scalar preserves `ksSpinorRadius`. -/
theorem ksSpinorRadius_mul_of_normSq_eq_one {u : ℂ} (hu : Complex.normSq u = 1) (S₁ S₂ : ℂ) :
    ksSpinorRadius (S₁ * u, S₂ * u) = ksSpinorRadius (S₁, S₂) := by
  simp [ksSpinorRadius_def, Complex.normSq_mul, hu]

private lemma normSq_exp_I_mul_real (φ : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
  rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- `U(1)` gauge invariance of `ksSpinorForward`: simultaneous phase rotation
`(S₁, S₂) ↦ (S₁ exp (i φ), S₂ exp (i φ))` leaves `x` unchanged. -/
theorem ksSpinorForward_mul_exp (S₁ S₂ : ℂ) (φ : ℝ) :
    ksSpinorForward (S₁ * Complex.exp (Complex.I * (φ : ℂ)),
      S₂ * Complex.exp (Complex.I * (φ : ℂ))) = ksSpinorForward (S₁, S₂) :=
  ksSpinorForward_mul_of_normSq_eq_one (normSq_exp_I_mul_real φ) S₁ S₂

/-- `U(1)` gauge invariance of `ksSpinorRadius`. -/
theorem ksSpinorRadius_mul_exp (S₁ S₂ : ℂ) (φ : ℝ) :
    ksSpinorRadius (S₁ * Complex.exp (Complex.I * (φ : ℂ)),
      S₂ * Complex.exp (Complex.I * (φ : ℂ))) = ksSpinorRadius (S₁, S₂) :=
  ksSpinorRadius_mul_of_normSq_eq_one (normSq_exp_I_mul_real φ) S₁ S₂

/-- KS1 spinor-to-4-vector assignment `u ↦ (u₀ + i u₃, u₁ - i u₂)` (in `0`-indexed `Fin 4 → ℝ`
corresponding to `(u₁, u₂, u₃, u₄)`). -/
@[expose]
noncomputable def spinorOfKS1 (u : Fin 4 → ℝ) : ℂ × ℂ :=
  (⟨u 0, u 3⟩, ⟨u 1, -u 2⟩)

/-- Explicit formula `spinorOfKS1 u = (u₀ + i u₃, u₁ - i u₂)`. -/
theorem spinorOfKS1_def (u : Fin 4 → ℝ) :
    spinorOfKS1 u = ((u 0 : ℂ) + Complex.I * (u 3 : ℂ), (u 1 : ℂ) - Complex.I * (u 2 : ℂ)) := by
  rw [spinorOfKS1]
  apply Prod.ext <;> apply Complex.ext <;> simp

@[simp, grind =] theorem spinorOfKS1_fst (u : Fin 4 → ℝ) :
    (spinorOfKS1 u).1 = ⟨u 0, u 3⟩ := rfl

@[simp, grind =] theorem spinorOfKS1_snd (u : Fin 4 → ℝ) :
    (spinorOfKS1 u).2 = ⟨u 1, -u 2⟩ := rfl

/-- Bundled `ℝ`-linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] (ℂ × ℂ)` underlying `spinorOfKS1`. -/
@[expose]
noncomputable def spinorOfKS1LinearEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] ℂ × ℂ where
  toFun := spinorOfKS1
  invFun s := ![s.1.re, s.2.re, -s.2.im, s.1.im]
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv s := by rcases s with ⟨s₁, s₂⟩; ext <;> simp
  map_add' u v := by
    apply Prod.ext <;> apply Complex.ext <;> simp [spinorOfKS1_fst, spinorOfKS1_snd]
    ring
  map_smul' c u := by
    apply Prod.ext <;> apply Complex.ext <;> simp [spinorOfKS1_fst, spinorOfKS1_snd]

@[simp, grind =] theorem spinorOfKS1LinearEquiv_apply (u : Fin 4 → ℝ) :
    spinorOfKS1LinearEquiv u = spinorOfKS1 u := rfl

@[simp, grind =] theorem spinorOfKS1LinearEquiv_symm_apply (s : ℂ × ℂ) :
    spinorOfKS1LinearEquiv.symm s = ![s.1.re, s.2.re, -s.2.im, s.1.im] := rfl

/-- Standard KS1 quadratic forward map `Fin 4 → Fin 3 → ℝ` given by
`![u₀² - u₁² - u₂² + u₃², 2 (u₀ u₁ - u₂ u₃), 2 (u₀ u₂ + u₁ u₃)]`. -/
@[expose]
def ks1Forward (u : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2 + u 3 ^ 2,
    2 * (u 0 * u 1 - u 2 * u 3),
    2 * (u 0 * u 2 + u 1 * u 3)]

/-- Explicit definition of `ks1Forward`. -/
theorem ks1Forward_def (u : Fin 4 → ℝ) :
    ks1Forward u =
      ![u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2 + u 3 ^ 2,
        2 * (u 0 * u 1 - u 2 * u 3),
        2 * (u 0 * u 2 + u 1 * u 3)] := rfl

@[simp, grind =] theorem ks1Forward_apply_zero (u : Fin 4 → ℝ) :
    ks1Forward u 0 = u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2 + u 3 ^ 2 := rfl

@[simp, grind =] theorem ks1Forward_apply_one (u : Fin 4 → ℝ) :
    ks1Forward u 1 = 2 * (u 0 * u 1 - u 2 * u 3) := rfl

@[simp, grind =] theorem ks1Forward_apply_two (u : Fin 4 → ℝ) :
    ks1Forward u 2 = 2 * (u 0 * u 2 + u 1 * u 3) := rfl

@[simp, grind =] theorem ks1Forward_zero : ks1Forward 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp, grind =] theorem ks1Forward_neg (u : Fin 4 → ℝ) : ks1Forward (-u) = ks1Forward u := by
  ext i; fin_cases i <;> simp

@[simp, grind =] theorem ks1Forward_smul (c : ℝ) (u : Fin 4 → ℝ) :
    ks1Forward (c • u) = c ^ 2 • ks1Forward u := by
  ext i; fin_cases i <;> simp <;> ring

/-- Substituting `spinorOfKS1 u` into `ksSpinorForward` produces `ks1Forward u`. -/
theorem ksSpinorForward_spinorOfKS1 (u : Fin 4 → ℝ) :
    ksSpinorForward (spinorOfKS1 u) = ks1Forward u := by
  ext i
  fin_cases i <;>
    simp [ksSpinorForward_apply_zero, ksSpinorForward_apply_one, ksSpinorForward_apply_two,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- Substituting `spinorOfKS1 u` into `ksSpinorRadius` produces `u ⬝ᵥ u`. -/
theorem ksSpinorRadius_spinorOfKS1 (u : Fin 4 → ℝ) :
    ksSpinorRadius (spinorOfKS1 u) = dotProduct u u := by
  rw [ksSpinorRadius_def, dotProduct, Fin.sum_univ_four]
  simp [Complex.normSq_apply]
  ring

/-- Squared Euclidean norm of `ks1Forward u` equals `(u ⬝ᵥ u) ^ 2`. -/
theorem dotProduct_ks1Forward_self (u : Fin 4 → ℝ) :
    dotProduct (ks1Forward u) (ks1Forward u) = dotProduct u u ^ 2 := by
  rw [← ksSpinorForward_spinorOfKS1, ← ksSpinorRadius_spinorOfKS1]
  exact dotProduct_ksSpinorForward_self (spinorOfKS1 u)

/-- Euclidean norm of `WithLp.toLp 2 (ks1Forward u)` equals `u ⬝ᵥ u`. -/
theorem norm_toLp_ks1Forward (u : Fin 4 → ℝ) :
    ‖WithLp.toLp 2 (ks1Forward u)‖ = dotProduct u u := by
  rw [← ksSpinorForward_spinorOfKS1, ← ksSpinorRadius_spinorOfKS1]
  exact norm_toLp_ksSpinorForward (spinorOfKS1 u)

/-- Kustaanheimo–Stiefel `4 × 4` $L$-matrix `ksLMatrix u` for `u : Fin 4 → ℝ`. -/
@[expose]
def ksLMatrix (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![u 0, -u 1, -u 2, u 3],
      ![u 1, u 0, -u 3, -u 2],
      ![u 2, u 3, u 0, u 1],
      ![u 3, -u 2, u 1, -u 0]]

/-- Explicit definition of `ksLMatrix`. -/
theorem ksLMatrix_def (u : Fin 4 → ℝ) :
    ksLMatrix u =
      Matrix.of
        ![![u 0, -u 1, -u 2, u 3],
          ![u 1, u 0, -u 3, -u 2],
          ![u 2, u 3, u 0, u 1],
          ![u 3, -u 2, u 1, -u 0]] := rfl

@[simp, grind =] theorem ksLMatrix_zero_zero (u : Fin 4 → ℝ) : ksLMatrix u 0 0 = u 0 := rfl
@[simp, grind =] theorem ksLMatrix_zero_one (u : Fin 4 → ℝ) : ksLMatrix u 0 1 = -u 1 := rfl
@[simp, grind =] theorem ksLMatrix_zero_two (u : Fin 4 → ℝ) : ksLMatrix u 0 2 = -u 2 := rfl
@[simp, grind =] theorem ksLMatrix_zero_three (u : Fin 4 → ℝ) : ksLMatrix u 0 3 = u 3 := rfl
@[simp, grind =] theorem ksLMatrix_one_zero (u : Fin 4 → ℝ) : ksLMatrix u 1 0 = u 1 := rfl
@[simp, grind =] theorem ksLMatrix_one_one (u : Fin 4 → ℝ) : ksLMatrix u 1 1 = u 0 := rfl
@[simp, grind =] theorem ksLMatrix_one_two (u : Fin 4 → ℝ) : ksLMatrix u 1 2 = -u 3 := rfl
@[simp, grind =] theorem ksLMatrix_one_three (u : Fin 4 → ℝ) : ksLMatrix u 1 3 = -u 2 := rfl
@[simp, grind =] theorem ksLMatrix_two_zero (u : Fin 4 → ℝ) : ksLMatrix u 2 0 = u 2 := rfl
@[simp, grind =] theorem ksLMatrix_two_one (u : Fin 4 → ℝ) : ksLMatrix u 2 1 = u 3 := rfl
@[simp, grind =] theorem ksLMatrix_two_two (u : Fin 4 → ℝ) : ksLMatrix u 2 2 = u 0 := rfl
@[simp, grind =] theorem ksLMatrix_two_three (u : Fin 4 → ℝ) : ksLMatrix u 2 3 = u 1 := rfl
@[simp, grind =] theorem ksLMatrix_three_zero (u : Fin 4 → ℝ) : ksLMatrix u 3 0 = u 3 := rfl
@[simp, grind =] theorem ksLMatrix_three_one (u : Fin 4 → ℝ) : ksLMatrix u 3 1 = -u 2 := rfl
@[simp, grind =] theorem ksLMatrix_three_two (u : Fin 4 → ℝ) : ksLMatrix u 3 2 = u 1 := rfl
@[simp, grind =] theorem ksLMatrix_three_three (u : Fin 4 → ℝ) : ksLMatrix u 3 3 = -u 0 := rfl

@[simp, grind =] theorem ksLMatrix_zero : ksLMatrix 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem ksLMatrix_neg (u : Fin 4 → ℝ) : ksLMatrix (-u) = -ksLMatrix u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp, grind =] theorem ksLMatrix_add (u v : Fin 4 → ℝ) :
    ksLMatrix (u + v) = ksLMatrix u + ksLMatrix v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
@[simp, grind =] theorem ksLMatrix_smul (c : ℝ) (u : Fin 4 → ℝ) :
    ksLMatrix (c • u) = c • ksLMatrix u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix representation of the KS1 transformation: `ksLMatrix u *ᵥ u = ![x₀, x₁, x₂, 0]`. -/
theorem ksLMatrix_mulVec_self (u : Fin 4 → ℝ) :
    ksLMatrix u *ᵥ u = ![ks1Forward u 0, ks1Forward u 1, ks1Forward u 2, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Column orthogonality of the KS1 $L$-matrix: `(ksLMatrix u)ᵀ * ksLMatrix u = (u ⬝ᵥ u) • 1`. -/
theorem ksLMatrix_transpose_mul_self (u : Fin 4 → ℝ) :
    (ksLMatrix u)ᵀ * ksLMatrix u = dotProduct u u • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, dotProduct] <;> ring

/-- Row orthogonality of the KS1 $L$-matrix: `ksLMatrix u * (ksLMatrix u)ᵀ = (u ⬝ᵥ u) • 1`. -/
theorem ksLMatrix_mul_transpose_self (u : Fin 4 → ℝ) :
    ksLMatrix u * (ksLMatrix u)ᵀ = dotProduct u u • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, dotProduct] <;> ring

/-- Complex spinor bilinear expression `S₁* S₁' - S₁'* S₁ + S₂* S₂' - S₂'* S₂` from the
Kustaanheimo bilinear constraint. -/
@[expose]
def spinorBilinear (S₁ S₁' S₂ S₂' : ℂ) : ℂ :=
  star S₁ * S₁' - star S₁' * S₁ + star S₂ * S₂' - star S₂' * S₂

/-- Real KS1 bilinear form `u₃ u'₀ - u₂ u'₁ + u₁ u'₂ - u₀ u'₃`. -/
@[expose]
def ks1Bilinear (u u' : Fin 4 → ℝ) : ℝ :=
  u 3 * u' 0 - u 2 * u' 1 + u 1 * u' 2 - u 0 * u' 3

/-- Explicit definition of `spinorBilinear`. -/
theorem spinorBilinear_def (S₁ S₁' S₂ S₂' : ℂ) :
    spinorBilinear S₁ S₁' S₂ S₂' =
      star S₁ * S₁' - star S₁' * S₁ + star S₂ * S₂' - star S₂' * S₂ := rfl

/-- Explicit definition of `ks1Bilinear`. -/
theorem ks1Bilinear_def (u u' : Fin 4 → ℝ) :
    ks1Bilinear u u' = u 3 * u' 0 - u 2 * u' 1 + u 1 * u' 2 - u 0 * u' 3 := rfl

/-- The real bilinear form `ks1Bilinear u u'` is the fourth component of `ksLMatrix u *ᵥ u'`. -/
theorem ks1Bilinear_eq_ksLMatrix_mulVec_three (u u' : Fin 4 → ℝ) :
    ks1Bilinear u u' = (ksLMatrix u *ᵥ u') 3 := by
  rw [ks1Bilinear_def]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- Symmetry of `ksLMatrix u *ᵥ v` holds if and only if the bilinear constraint
`ks1Bilinear u v = 0` holds. -/
theorem ksLMatrix_mulVec_comm_iff (u v : Fin 4 → ℝ) :
    ksLMatrix u *ᵥ v = ksLMatrix v *ᵥ u ↔ ks1Bilinear u v = 0 := by
  constructor
  · intro h
    have h3 := congrFun h 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ksLMatrix_three_zero,
      ksLMatrix_three_one, ksLMatrix_three_two, ksLMatrix_three_three] at h3
    rw [ks1Bilinear_def]
    linarith
  · intro h
    rw [ks1Bilinear_def] at h
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> linarith

/-- The spinor bilinear expression equals `2 i Im (S₁* S₁' + S₂* S₂')`. -/
theorem spinorBilinear_eq_two_mul_I_mul_im (S₁ S₁' S₂ S₂' : ℂ) :
    spinorBilinear S₁ S₁' S₂ S₂' = 2 * Complex.I * ((star S₁ * S₁' + star S₂ * S₂').im : ℂ) := by
  rw [spinorBilinear_def]
  apply Complex.ext <;> simp <;> ring

/-- Equivalence between the spinor bilinear constraint and the reality of `S₁* S₁' + S₂* S₂'`. -/
theorem spinorBilinear_eq_zero_iff_im_eq_zero (S₁ S₁' S₂ S₂' : ℂ) :
    spinorBilinear S₁ S₁' S₂ S₂' = 0 ↔ (star S₁ * S₁' + star S₂ * S₂').im = 0 := by
  rw [spinorBilinear_eq_two_mul_I_mul_im]
  constructor
  · intro h
    have him := congrArg Complex.im h
    simpa using him
  · intro h
    rw [h]
    simp

/-- Under `spinorOfKS1`, the spinor bilinear form reduces to `-2 i * ks1Bilinear u u'`. -/
theorem spinorBilinear_spinorOfKS1 (u u' : Fin 4 → ℝ) :
    spinorBilinear (spinorOfKS1 u).1 (spinorOfKS1 u').1 (spinorOfKS1 u).2 (spinorOfKS1 u').2 =
      -(2 * Complex.I * (ks1Bilinear u u' : ℂ)) := by
  rw [spinorBilinear_eq_two_mul_I_mul_im, ks1Bilinear_def]
  apply Complex.ext
  · simp
  · simp; ring

/-- Equivalence of the complex spinor bilinear constraint and the real KS1 bilinear constraint. -/
theorem spinorBilinear_spinorOfKS1_eq_zero_iff (u u' : Fin 4 → ℝ) :
    spinorBilinear (spinorOfKS1 u).1 (spinorOfKS1 u').1
      (spinorOfKS1 u).2 (spinorOfKS1 u').2 = 0 ↔ ks1Bilinear u u' = 0 := by
  rw [spinorBilinear_spinorOfKS1]
  constructor
  · intro h
    have him := congrArg Complex.im h
    simp only [Complex.neg_im, Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one,
      Complex.im_ofNat, Complex.I_re, mul_zero, add_zero, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, neg_eq_zero] at him
    linarith
  · intro h
    simp [h]

/-- Explicit derivative formula for `ksSpinorForward (s₁ s, s₂ s)` along `(s₁, s₂)`. -/
@[expose]
def ksSpinorForwardDeriv (S₁ S₁' S₂ S₂' : ℂ) : Fin 3 → ℝ :=
  ![2 * (star S₁ * S₁' - star S₂ * S₂').re,
    2 * (S₁' * star S₂ + S₁ * star S₂').re,
    2 * (S₁' * star S₂ + S₁ * star S₂').im]

/-- Explicit definition of `ksSpinorForwardDeriv`. -/
theorem ksSpinorForwardDeriv_def (S₁ S₁' S₂ S₂' : ℂ) :
    ksSpinorForwardDeriv S₁ S₁' S₂ S₂' =
      ![2 * (star S₁ * S₁' - star S₂ * S₂').re,
        2 * (S₁' * star S₂ + S₁ * star S₂').re,
        2 * (S₁' * star S₂ + S₁ * star S₂').im] := rfl

private lemma hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} {τ : ℝ} (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun s ↦ Complex.normSq (f s)) (2 * (star (f τ) * f').re) τ := by
  have hmul : HasDerivAt (fun s ↦ f s * star (f s)) (f' * star (f τ) + f τ * star f') τ :=
    hf.mul hf.star
  have hre : HasDerivAt (fun s ↦ (f s * star (f s)).re)
      (f' * star (f τ) + f τ * star f').re τ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hmul
  have hnorm : (fun s ↦ (f s * star (f s)).re) = fun s ↦ Complex.normSq (f s) := by
    ext s; simp [Complex.normSq_apply]
  rw [hnorm] at hre
  refine hre.congr_deriv ?_
  simp; ring

/-- Derivative of the spinor radius `ksSpinorRadius (s₁ s, s₂ s)` equals
`2 * Re (s₁* s₁' + s₂* s₂')`. -/
theorem hasDerivAt_ksSpinorRadius {s₁ s₂ : ℝ → ℂ} {s₁' s₂' : ℂ} {τ : ℝ}
    (hs₁ : HasDerivAt s₁ s₁' τ) (hs₂ : HasDerivAt s₂ s₂' τ) :
    HasDerivAt (fun s ↦ ksSpinorRadius (s₁ s, s₂ s))
      (2 * (star (s₁ τ) * s₁' + star (s₂ τ) * s₂').re) τ := by
  have hsum := (hasDerivAt_normSq hs₁).add (hasDerivAt_normSq hs₂)
  refine hsum.congr_deriv ?_
  simp; ring

/-- Under the spinor bilinear constraint, `(r' / 2 : ℂ) = s₁* s₁' + s₂* s₂'`. -/
theorem half_deriv_ksSpinorRadius_cast {S₁ S₁' S₂ S₂' : ℂ}
    (hivm : spinorBilinear S₁ S₁' S₂ S₂' = 0) :
    ((star S₁ * S₁' + star S₂ * S₂').re : ℂ) = star S₁ * S₁' + star S₂ * S₂' := by
  have him := (spinorBilinear_eq_zero_iff_im_eq_zero S₁ S₁' S₂ S₂').mp hivm
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]; exact him.symm

/-- Derivative of `ksSpinorForward (s₁ s, s₂ s)`. -/
theorem hasDerivAt_ksSpinorForward {s₁ s₂ : ℝ → ℂ} {s₁' s₂' : ℂ} {τ : ℝ}
    (hs₁ : HasDerivAt s₁ s₁' τ) (hs₂ : HasDerivAt s₂ s₂' τ) :
    HasDerivAt (fun s ↦ ksSpinorForward (s₁ s, s₂ s))
      (ksSpinorForwardDeriv (s₁ τ) s₁' (s₂ τ) s₂') τ := by
  have hprod : HasDerivAt (fun s ↦ s₁ s * star (s₂ s)) (s₁' * star (s₂ τ) + s₁ τ * star s₂') τ :=
    hs₁.mul hs₂.star
  have h0 : HasDerivAt (fun s ↦ ksSpinorForward (s₁ s, s₂ s) 0)
      (ksSpinorForwardDeriv (s₁ τ) s₁' (s₂ τ) s₂' 0) τ := by
    have hsub := (hasDerivAt_normSq hs₁).sub (hasDerivAt_normSq hs₂)
    refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [ksSpinorForward_apply_zero]
    · simp [ksSpinorForwardDeriv_def]
      ring
  have h1 : HasDerivAt (fun s ↦ ksSpinorForward (s₁ s, s₂ s) 1)
      (ksSpinorForwardDeriv (s₁ τ) s₁' (s₂ τ) s₂' 1) τ := by
    have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hprod).const_mul 2
    refine hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [ksSpinorForward_apply_one]
    · simp [ksSpinorForwardDeriv_def]
  have h2 : HasDerivAt (fun s ↦ ksSpinorForward (s₁ s, s₂ s) 2)
      (ksSpinorForwardDeriv (s₁ τ) s₁' (s₂ τ) s₂' 2) τ := by
    have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hprod).const_mul 2
    refine him.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [ksSpinorForward_apply_two]
    · simp [ksSpinorForwardDeriv_def]
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Under the spinor bilinear constraint, `‖x'‖² = 4 r (|S₁'|² + |S₂'|²)`. -/
theorem dotProduct_ksSpinorForwardDeriv_self {S₁ S₁' S₂ S₂' : ℂ}
    (hivm : spinorBilinear S₁ S₁' S₂ S₂' = 0) :
    dotProduct (ksSpinorForwardDeriv S₁ S₁' S₂ S₂') (ksSpinorForwardDeriv S₁ S₁' S₂ S₂') =
      4 * ksSpinorRadius (S₁, S₂) * (Complex.normSq S₁' + Complex.normSq S₂') := by
  have him := (spinorBilinear_eq_zero_iff_im_eq_zero S₁ S₁' S₂ S₂').mp hivm
  simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    at him
  rw [dotProduct, Fin.sum_univ_three, ksSpinorForwardDeriv_def, ksSpinorRadius_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  linear_combination -4 * (S₁.re * S₁'.im - S₁.im * S₁'.re +
    (S₂.re * S₂'.im - S₂.im * S₂'.re)) * him

/-- Kepler energy identity for spinor coordinates satisfying the bilinear constraint:
`(1 / 2) * (r⁻¹ • x') ⬝ᵥ (r⁻¹ • x') - μ / r = h`. -/
theorem keplerEnergy_of_spinor {S₁ S₁' S₂ S₂' : ℂ} {μ : ℝ}
    (hivm : spinorBilinear S₁ S₁' S₂ S₂' = 0) (hr : ksSpinorRadius (S₁, S₂) ≠ 0) :
    (1 / 2 : ℝ) * dotProduct
        ((ksSpinorRadius (S₁, S₂))⁻¹ • ksSpinorForwardDeriv S₁ S₁' S₂ S₂')
        ((ksSpinorRadius (S₁, S₂))⁻¹ • ksSpinorForwardDeriv S₁ S₁' S₂ S₂') -
      μ / ksSpinorRadius (S₁, S₂) =
      (2 * (Complex.normSq S₁' + Complex.normSq S₂') - μ) / ksSpinorRadius (S₁, S₂) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_ksSpinorForwardDeriv_self hivm]
  field_simp [hr]
  ring

/-- Along any spinor oscillator solution `sⱼ'' = (h / 2) • sⱼ`, the quantity
`2 (|s₁'|² + |s₂'|²) - h r` is constant (`d/dτ = 0`). -/
theorem hasDerivAt_spinorKeplerInvariant {s₁ s₂ s₁' s₂' : ℝ → ℂ} {h τ : ℝ}
    (hs₁ : HasDerivAt s₁ (s₁' τ) τ) (hs₂ : HasDerivAt s₂ (s₂' τ) τ)
    (hs₁' : HasDerivAt s₁' (((h / 2 : ℝ) : ℂ) * s₁ τ) τ)
    (hs₂' : HasDerivAt s₂' (((h / 2 : ℝ) : ℂ) * s₂ τ) τ) :
    HasDerivAt
      (fun s ↦ 2 * (Complex.normSq (s₁' s) + Complex.normSq (s₂' s)) -
        h * ksSpinorRadius (s₁ s, s₂ s))
      0 τ := by
  have h1 := ((hasDerivAt_normSq hs₁').add (hasDerivAt_normSq hs₂')).const_mul 2
  have h2 := (hasDerivAt_ksSpinorRadius hs₁ hs₂).const_mul h
  refine (h1.sub h2).congr_deriv ?_
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma hasDerivAt_ksSpinorForwardDeriv_of_oscillator {s₁ s₂ s₁' s₂' : ℝ → ℂ} {h τ : ℝ}
    (hs₁ : HasDerivAt s₁ (s₁' τ) τ) (hs₂ : HasDerivAt s₂ (s₂' τ) τ)
    (hs₁' : HasDerivAt s₁' (((h / 2 : ℝ) : ℂ) * s₁ τ) τ)
    (hs₂' : HasDerivAt s₂' (((h / 2 : ℝ) : ℂ) * s₂ τ) τ) :
    HasDerivAt (fun s ↦ ksSpinorForwardDeriv (s₁ s) (s₁' s) (s₂ s) (s₂' s))
      (h • ksSpinorForward (s₁ τ, s₂ τ) +
        ![2 * (Complex.normSq (s₁' τ) - Complex.normSq (s₂' τ)),
          4 * (s₁' τ * star (s₂' τ)).re,
          4 * (s₁' τ * star (s₂' τ)).im])
      τ := by
  have hterm1 : HasDerivAt (fun s ↦ star (s₁ s) * s₁' s)
      (star (s₁' τ) * s₁' τ + star (s₁ τ) * (((h / 2 : ℝ) : ℂ) * s₁ τ)) τ :=
    hs₁.star.mul hs₁'
  have hterm2 : HasDerivAt (fun s ↦ star (s₂ s) * s₂' s)
      (star (s₂' τ) * s₂' τ + star (s₂ τ) * (((h / 2 : ℝ) : ℂ) * s₂ τ)) τ :=
    hs₂.star.mul hs₂'
  have h0 : HasDerivAt (fun s ↦ ksSpinorForwardDeriv (s₁ s) (s₁' s) (s₂ s) (s₂' s) 0)
      (h * ksSpinorForward (s₁ τ, s₂ τ) 0 +
        2 * (Complex.normSq (s₁' τ) - Complex.normSq (s₂' τ))) τ := by
    have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hterm1.sub hterm2)).const_mul 2
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [ksSpinorForwardDeriv_def]
    · simp only [ksSpinorForward_apply_zero, Complex.normSq_apply, Complex.reCLM_apply,
        Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
  have hcross : HasDerivAt (fun s ↦ s₁' s * star (s₂ s) + s₁ s * star (s₂' s))
      ((((h / 2 : ℝ) : ℂ) * s₁ τ) * star (s₂ τ) + s₁' τ * star (s₂' τ) +
        (s₁' τ * star (s₂' τ) + s₁ τ * star (((h / 2 : ℝ) : ℂ) * s₂ τ))) τ :=
    (hs₁'.mul hs₂.star).add (hs₁.mul hs₂'.star)
  have h1 : HasDerivAt (fun s ↦ ksSpinorForwardDeriv (s₁ s) (s₁' s) (s₂ s) (s₂' s) 1)
      (h * ksSpinorForward (s₁ τ, s₂ τ) 1 + 4 * (s₁' τ * star (s₂' τ)).re) τ := by
    have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hcross).const_mul 2
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [ksSpinorForwardDeriv_def]
    · simp only [ksSpinorForward_apply_one, Complex.reCLM_apply, Complex.add_re, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
  have h2 : HasDerivAt (fun s ↦ ksSpinorForwardDeriv (s₁ s) (s₁' s) (s₂ s) (s₂' s) 2)
      (h * ksSpinorForward (s₁ τ, s₂ τ) 2 + 4 * (s₁' τ * star (s₂' τ)).im) τ := by
    have hd := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hcross).const_mul 2
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [ksSpinorForwardDeriv_def]
    · simp only [ksSpinorForward_apply_two, Complex.imCLM_apply, Complex.add_im, Complex.mul_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma spinor_kepler_numerator_eq {S₁ S₁' S₂ S₂' : ℂ} {h μ : ℝ}
    (hivm : spinorBilinear S₁ S₁' S₂ S₂' = 0)
    (hh : h = (2 * (Complex.normSq S₁' + Complex.normSq S₂') - μ) / ksSpinorRadius (S₁, S₂))
    (hr : ksSpinorRadius (S₁, S₂) ≠ 0) :
    ksSpinorRadius (S₁, S₂) •
        (h • ksSpinorForward (S₁, S₂) +
          ![2 * (Complex.normSq S₁' - Complex.normSq S₂'),
            4 * (S₁' * star S₂').re,
            4 * (S₁' * star S₂').im]) -
      (2 * (star S₁ * S₁' + star S₂ * S₂').re) • ksSpinorForwardDeriv S₁ S₁' S₂ S₂' =
      -μ • ksSpinorForward (S₁, S₂) := by
  have him := (spinorBilinear_eq_zero_iff_im_eq_zero S₁ S₁' S₂ S₂').mp hivm
  simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    at him
  have hhr : h * ksSpinorRadius (S₁, S₂) = 2 * (Complex.normSq S₁' + Complex.normSq S₂') - μ := by
    rw [hh, div_mul_cancel₀ _ hr]
  have hr' : (star S₁ * S₁' + star S₂ * S₂').re =
      S₁.re * S₁'.re + S₁.im * S₁'.im + (S₂.re * S₂'.re + S₂.im * S₂'.im) := by
    simp [Complex.mul_re]
  rw [hr']
  ext i
  fin_cases i <;> dsimp <;>
    simp only [ksSpinorForward_apply_zero, ksSpinorForward_apply_one, ksSpinorForward_apply_two,
      ksSpinorForwardDeriv_def, ksSpinorRadius_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply] at hhr ⊢
  · linear_combination (S₁.re ^ 2 + S₁.im ^ 2 - (S₂.re ^ 2 + S₂.im ^ 2)) * hhr +
      4 * (S₁.re * S₁'.im - S₁.im * S₁'.re - (S₂.re * S₂'.im - S₂.im * S₂'.re)) * him
  · linear_combination (2 * (S₁.re * S₂.re + S₁.im * S₂.im)) * hhr +
      4 * (S₁'.im * S₂.re - S₁'.re * S₂.im - (S₁.im * S₂'.re - S₁.re * S₂'.im)) * him
  · linear_combination (2 * (S₁.im * S₂.re - S₁.re * S₂.im)) * hhr +
      4 * (S₁.re * S₂'.re + S₁.im * S₂'.im - (S₁'.re * S₂.re + S₁'.im * S₂.im)) * him

/-- Spinor regularization of Kepler motion (pseudo-time form): if spinors `s₁, s₂` solve the
oscillator equation `sⱼ'' = (h / 2) • sⱼ` near `τ` subject to the bilinear constraint
`spinorBilinear` and energy relation `h = (2 (|s₁'|² + |s₂'|²) - μ) / r`, then
`d/dτ (r⁻¹ • dx/dτ) = -(μ / r²) • x`. -/
theorem hasDerivAt_inv_smul_deriv_ksSpinorForward_of_oscillator
    {s₁ s₂ s₁' s₂' : ℝ → ℂ} {h μ τ : ℝ}
    (hs₁ : ∀ᶠ s in nhds τ, HasDerivAt s₁ (s₁' s) s)
    (hs₂ : ∀ᶠ s in nhds τ, HasDerivAt s₂ (s₂' s) s)
    (hs₁' : HasDerivAt s₁' (((h / 2 : ℝ) : ℂ) * s₁ τ) τ)
    (hs₂' : HasDerivAt s₂' (((h / 2 : ℝ) : ℂ) * s₂ τ) τ)
    (hivm : spinorBilinear (s₁ τ) (s₁' τ) (s₂ τ) (s₂' τ) = 0)
    (hr : ksSpinorRadius (s₁ τ, s₂ τ) ≠ 0)
    (hh : h = (2 * (Complex.normSq (s₁' τ) + Complex.normSq (s₂' τ)) - μ) /
      ksSpinorRadius (s₁ τ, s₂ τ)) :
    HasDerivAt
      (fun s ↦ (ksSpinorRadius (s₁ s, s₂ s))⁻¹ • deriv (fun t ↦ ksSpinorForward (s₁ t, s₂ t)) s)
      (-(μ / ksSpinorRadius (s₁ τ, s₂ τ) ^ 2) • ksSpinorForward (s₁ τ, s₂ τ)) τ := by
  have hs₁τ : HasDerivAt s₁ (s₁' τ) τ := hs₁.self_of_nhds
  have hs₂τ : HasDerivAt s₂ (s₂' τ) τ := hs₂.self_of_nhds
  have hr_deriv := hasDerivAt_ksSpinorRadius hs₁τ hs₂τ
  have hinv_deriv : HasDerivAt (fun s ↦ (ksSpinorRadius (s₁ s, s₂ s))⁻¹)
      (-(2 * (star (s₁ τ) * s₁' τ + star (s₂ τ) * s₂' τ).re) /
        ksSpinorRadius (s₁ τ, s₂ τ) ^ 2) τ :=
    hr_deriv.inv hr
  have hx'_deriv := hasDerivAt_ksSpinorForwardDeriv_of_oscillator hs₁τ hs₂τ hs₁' hs₂'
  have hsmul := hinv_deriv.smul hx'_deriv
  have hnum := spinor_kepler_numerator_eq hivm hh hr
  have heq : ∀ᶠ s in nhds τ,
      (ksSpinorRadius (s₁ s, s₂ s))⁻¹ • deriv (fun t ↦ ksSpinorForward (s₁ t, s₂ t)) s =
        (ksSpinorRadius (s₁ s, s₂ s))⁻¹ •
          ksSpinorForwardDeriv (s₁ s) (s₁' s) (s₂ s) (s₂' s) :=
    (hs₁.and hs₂).mono fun s ⟨h1, h2⟩ ↦ by rw [(hasDerivAt_ksSpinorForward h1 h2).deriv]
  refine (hsmul.congr_of_eventuallyEq heq).congr_deriv ?_
  set r := ksSpinorRadius (s₁ τ, s₂ τ)
  set r' := 2 * (star (s₁ τ) * s₁' τ + star (s₂ τ) * s₂' τ).re
  set x'' := h • ksSpinorForward (s₁ τ, s₂ τ) +
    ![2 * (Complex.normSq (s₁' τ) - Complex.normSq (s₂' τ)),
      4 * (s₁' τ * star (s₂' τ)).re, 4 * (s₁' τ * star (s₂' τ)).im]
  calc r⁻¹ • x'' + (-r' / r ^ 2) • ksSpinorForwardDeriv (s₁ τ) (s₁' τ) (s₂ τ) (s₂' τ)
      = (r ^ 2)⁻¹ • (r • x'' - r' • ksSpinorForwardDeriv (s₁ τ) (s₁' τ) (s₂ τ) (s₂' τ)) := by
        rw [smul_sub, smul_smul, smul_smul, neg_div, neg_smul, ← sub_eq_add_neg]
        congr 1
        · rw [show (r ^ 2)⁻¹ * r = r⁻¹ by field_simp [hr]]
        · congr 1; ring
    _ = (r ^ 2)⁻¹ • (-μ • ksSpinorForward (s₁ τ, s₂ τ)) := by rw [hnum]
    _ = -(μ / r ^ 2) • ksSpinorForward (s₁ τ, s₂ τ) := by
        rw [smul_smul]; congr 1; ring

/-- Physical-time Kepler equation via the Sundman clock `dτ/dt = 1 / r`: if `τFun` satisfies
`dτ/dt = r⁻¹` near `t₀` with `τFun t₀ = τ`, then `x_phys t = ksSpinorForward (s₁ (τFun t),
s₂ (τFun t))` satisfies Newton's equation `d²x/dt² = -(μ / r³) • x`. -/
theorem hasDerivAt_deriv_ksSpinorForward_comp_of_oscillator
    {s₁ s₂ s₁' s₂' : ℝ → ℂ} {τFun : ℝ → ℝ} {h μ t₀ τ : ℝ}
    (hτ₀ : τFun t₀ = τ)
    (hτ : ∀ᶠ t in nhds t₀,
      HasDerivAt τFun (ksSpinorRadius (s₁ (τFun t), s₂ (τFun t)))⁻¹ t)
    (hs₁ : ∀ᶠ s in nhds τ, HasDerivAt s₁ (s₁' s) s)
    (hs₂ : ∀ᶠ s in nhds τ, HasDerivAt s₂ (s₂' s) s)
    (hs₁' : HasDerivAt s₁' (((h / 2 : ℝ) : ℂ) * s₁ τ) τ)
    (hs₂' : HasDerivAt s₂' (((h / 2 : ℝ) : ℂ) * s₂ τ) τ)
    (hivm : spinorBilinear (s₁ τ) (s₁' τ) (s₂ τ) (s₂' τ) = 0)
    (hr : ksSpinorRadius (s₁ τ, s₂ τ) ≠ 0)
    (hh : h = (2 * (Complex.normSq (s₁' τ) + Complex.normSq (s₂' τ)) - μ) /
      ksSpinorRadius (s₁ τ, s₂ τ)) :
    HasDerivAt
      (deriv (fun t ↦ ksSpinorForward (s₁ (τFun t), s₂ (τFun t))))
      (-(μ / ksSpinorRadius (s₁ τ, s₂ τ) ^ 3) • ksSpinorForward (s₁ τ, s₂ τ)) t₀ := by
  have hτ_at : HasDerivAt τFun (ksSpinorRadius (s₁ τ, s₂ τ))⁻¹ t₀ := by
    simpa [hτ₀] using hτ.self_of_nhds
  have hcont : ContinuousAt τFun t₀ := hτ_at.continuousAt
  have hs₁_t : ∀ᶠ t in nhds t₀, HasDerivAt s₁ (s₁' (τFun t)) (τFun t) :=
    hcont.tendsto.eventually (hτ₀ ▸ hs₁)
  have hs₂_t : ∀ᶠ t in nhds t₀, HasDerivAt s₂ (s₂' (τFun t)) (τFun t) :=
    hcont.tendsto.eventually (hτ₀ ▸ hs₂)
  have heq : ∀ᶠ t in nhds t₀,
      deriv (fun u ↦ ksSpinorForward (s₁ (τFun u), s₂ (τFun u))) t =
        (ksSpinorRadius (s₁ (τFun t), s₂ (τFun t)))⁻¹ •
          deriv (fun u ↦ ksSpinorForward (s₁ u, s₂ u)) (τFun t) := by
    filter_upwards [hτ, hs₁_t, hs₂_t] with t ht h1 h2
    have hx := hasDerivAt_ksSpinorForward h1 h2
    have hcomp : HasDerivAt (fun u ↦ ksSpinorForward (s₁ (τFun u), s₂ (τFun u)))
        ((ksSpinorRadius (s₁ (τFun t), s₂ (τFun t)))⁻¹ •
          ksSpinorForwardDeriv (s₁ (τFun t)) (s₁' (τFun t)) (s₂ (τFun t)) (s₂' (τFun t))) t :=
      HasDerivAt.scomp t hx ht
    rw [hcomp.deriv, hx.deriv]
  have hreg := hasDerivAt_inv_smul_deriv_ksSpinorForward_of_oscillator
    hs₁ hs₂ hs₁' hs₂' hivm hr hh
  have hreg_t₀ : HasDerivAt
      (fun s ↦ (ksSpinorRadius (s₁ s, s₂ s))⁻¹ • deriv (fun t ↦ ksSpinorForward (s₁ t, s₂ t)) s)
      (-(μ / ksSpinorRadius (s₁ τ, s₂ τ) ^ 2) • ksSpinorForward (s₁ τ, s₂ τ)) (τFun t₀) :=
    hτ₀ ▸ hreg
  have hcomp2 : HasDerivAt
      (fun t ↦ (ksSpinorRadius (s₁ (τFun t), s₂ (τFun t)))⁻¹ •
        deriv (fun u ↦ ksSpinorForward (s₁ u, s₂ u)) (τFun t))
      ((ksSpinorRadius (s₁ τ, s₂ τ))⁻¹ •
        (-(μ / ksSpinorRadius (s₁ τ, s₂ τ) ^ 2) • ksSpinorForward (s₁ τ, s₂ τ))) t₀ :=
    HasDerivAt.scomp t₀ hreg_t₀ hτ_at
  refine (hcomp2.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [smul_smul]
  congr 1
  field_simp [hr]

private lemma hasDerivAt_complex_mk {f g : ℝ → ℝ} {f' g' τ : ℝ}
    (hf : HasDerivAt f f' τ) (hg : HasDerivAt g g' τ) :
    HasDerivAt (fun t ↦ (⟨f t, g t⟩ : ℂ)) ⟨f', g'⟩ τ := by
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hf
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hg).const_mul Complex.I
  refine (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    |>.congr_deriv ?_
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

/-- Concrete circular-orbit witness for spinor Kepler regularization:
`s₁(τ) = cos τ + i sin τ`, `s₂(τ) = cos τ - i sin τ` solves `sⱼ'' = -sⱼ` (`h = -2`),
satisfies the bilinear constraint `spinorBilinear = 0`, and generates the circular Kepler orbit
`x(τ) = (0, 2 cos (2 τ), 2 sin (2 τ))` of radius `r = 2` with `μ = 8`. -/
theorem spinorKepler_circular_witness (τ : ℝ) :
    let s₁ : ℝ → ℂ := fun t ↦ ⟨Real.cos t, Real.sin t⟩
    let s₂ : ℝ → ℂ := fun t ↦ ⟨Real.cos t, -Real.sin t⟩
    let s₁' : ℝ → ℂ := fun t ↦ ⟨-Real.sin t, Real.cos t⟩
    let s₂' : ℝ → ℂ := fun t ↦ ⟨-Real.sin t, -Real.cos t⟩
    ksSpinorRadius (s₁ τ, s₂ τ) = 2 ∧
      ksSpinorForward (s₁ τ, s₂ τ) = ![0, 2 * Real.cos (2 * τ), 2 * Real.sin (2 * τ)] ∧
      spinorBilinear (s₁ τ) (s₁' τ) (s₂ τ) (s₂' τ) = 0 ∧
      HasDerivAt
        (fun s ↦ (ksSpinorRadius (s₁ s, s₂ s))⁻¹ •
          deriv (fun t ↦ ksSpinorForward (s₁ t, s₂ t)) s)
        (-((8 : ℝ) / 2 ^ 2) • ksSpinorForward (s₁ τ, s₂ τ)) τ := by
  intro s₁ s₂ s₁' s₂'
  have hr : ksSpinorRadius (s₁ τ, s₂ τ) = 2 := by
    rw [ksSpinorRadius_def, Complex.normSq_apply, Complex.normSq_apply]
    simp only [s₁, s₂, mul_neg, neg_mul, neg_neg]
    linear_combination 2 * Real.cos_sq_add_sin_sq τ
  have hx : ksSpinorForward (s₁ τ, s₂ τ) = ![0, 2 * Real.cos (2 * τ), 2 * Real.sin (2 * τ)] := by
    ext i
    fin_cases i <;> dsimp
    · simp [ksSpinorForward_apply_zero, s₁, s₂, Complex.normSq_apply]
    · rw [ksSpinorForward_apply_one, Real.cos_two_mul']
      simp [s₁, s₂]
      ring
    · rw [ksSpinorForward_apply_two, Real.sin_two_mul]
      simp [s₁, s₂]
      ring
  have hivm : spinorBilinear (s₁ τ) (s₁' τ) (s₂ τ) (s₂' τ) = 0 := by
    rw [spinorBilinear_eq_zero_iff_im_eq_zero]
    simp only [s₁, s₂, s₁', s₂', Complex.add_im, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hs₁ : ∀ s : ℝ, HasDerivAt s₁ (s₁' s) s := fun s ↦
    hasDerivAt_complex_mk (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s)
  have hs₂ : ∀ s : ℝ, HasDerivAt s₂ (s₂' s) s := fun s ↦
    hasDerivAt_complex_mk (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s).neg
  have hs₁' : HasDerivAt s₁' ((((-2 : ℝ) / 2 : ℝ) : ℂ) * s₁ τ) τ := by
    refine (hasDerivAt_complex_mk (Real.hasDerivAt_sin τ).neg (Real.hasDerivAt_cos τ)).congr_deriv
      ?_
    apply Complex.ext <;> simp [s₁]
  have hs₂' : HasDerivAt s₂' ((((-2 : ℝ) / 2 : ℝ) : ℂ) * s₂ τ) τ := by
    refine (hasDerivAt_complex_mk (Real.hasDerivAt_sin τ).neg
      (Real.hasDerivAt_cos τ).neg).congr_deriv ?_
    apply Complex.ext <;> simp [s₂]
  have hns : Complex.normSq (s₁' τ) + Complex.normSq (s₂' τ) = 2 := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [s₁', s₂', neg_mul, mul_neg, neg_neg]
    linear_combination 2 * Real.cos_sq_add_sin_sq τ
  have hh : (-2 : ℝ) =
      (2 * (Complex.normSq (s₁' τ) + Complex.normSq (s₂' τ)) - 8) /
        ksSpinorRadius (s₁ τ, s₂ τ) := by
    rw [hns, hr]; norm_num
  have hode := hasDerivAt_inv_smul_deriv_ksSpinorForward_of_oscillator
    (Filter.Eventually.of_forall hs₁) (Filter.Eventually.of_forall hs₂)
    hs₁' hs₂' hivm (by rw [hr]; norm_num) hh
  rw [hr] at hode
  exact ⟨hr, hx, hivm, hode⟩

end SpinorAndKS1

/-! ### 2. Quaternion algebra, cross product, Vivarelli, and Deprit–Elipe–Ferrer (§2.2) -/

section QuaternionCrossAndKS1

/-- Scalar–vector decomposition of the real quaternion inner product:
`⟪u, v⟫ = u.re * v.re + ⟪u.vecPart, v.vecPart⟫`. -/
theorem inner_eq_re_mul_add_inner_vecPart (u v : ℍ) :
    ⟪u, v⟫ = u.re * v.re + ⟪u.vecPart, v.vecPart⟫ := by
  rw [Quaternion.inner_def, QuaternionAlgebra.re_mul, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star,
    QuaternionAlgebra.imK_star, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Quaternion.vecPart_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma re_quat_mul_comm (x y : ℍ) : (x * y).re = (y * x).re := by
  simp only [QuaternionAlgebra.re_mul]
  ring

private lemma star_quat_smul (c : ℝ) (q : ℍ) : star (c • q) = c • star q := by
  ext <;> simp

private lemma re_quat_star (q : ℍ) : (star q).re = q.re := by simp

/-- Triple scalar expression `⟪star u, v * w⟫ = (u * v * w).re`. -/
theorem inner_star_mul_eq_re_mul_mul (u v w : ℍ) :
    ⟪star u, v * w⟫ = (u * v * w).re := by
  rw [Quaternion.inner_def, star_mul]
  calc (star u * (star w * star v)).re
      = (star (v * w * u)).re := by rw [← star_mul, ← star_mul, mul_assoc]
    _ = (v * w * u).re := re_quat_star _
    _ = (u * (v * w)).re := re_quat_mul_comm _ _
    _ = (u * v * w).re := by rw [mul_assoc]

/-- Cyclic mixed dot product identity:
`⟪star u, v * w⟫ = ⟪star w, u * v⟫ ∧ ⟪star w, u * v⟫ = ⟪star v, w * u⟫`. -/
theorem inner_star_mul_cycle (u v w : ℍ) :
    ⟪star u, v * w⟫ = ⟪star w, u * v⟫ ∧ ⟪star w, u * v⟫ = ⟪star v, w * u⟫ := by
  rw [inner_star_mul_eq_re_mul_mul, inner_star_mul_eq_re_mul_mul, inner_star_mul_eq_re_mul_mul]
  constructor
  · calc (u * v * w).re = (w * (u * v)).re := re_quat_mul_comm (u * v) w
      _ = (w * u * v).re := by rw [← mul_assoc]
  · calc (w * u * v).re = (v * (w * u)).re := re_quat_mul_comm (w * u) v
      _ = (v * w * u).re := by rw [← mul_assoc]

/-- Quaternion outer (cross) product of Deprit–Elipe–Ferrer:
`quatWedge u v = (1 / 2) • (v * star u - u * star v)`. -/
@[expose]
noncomputable def quatWedge (u v : ℍ) : ℍ :=
  (1 / 2 : ℝ) • (v * star u - u * star v)

/-- Explicit definition of `quatWedge`. -/
theorem quatWedge_def (u v : ℍ) :
    quatWedge u v = (1 / 2 : ℝ) • (v * star u - u * star v) := rfl

/-- The quaternion cross product `quatWedge u v` is always a pure quaternion (zero scalar part). -/
@[simp, grind =] theorem re_quatWedge (u v : ℍ) : (quatWedge u v).re = 0 := by
  rw [quatWedge_def]
  simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.re_sub, smul_eq_mul,
    QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

/-- Scalar–vector formula for the quaternion cross product:
`quatWedge u v = Quaternion.ofVec (u.re • v.vecPart - v.re • u.vecPart + u.vecPart × v.vecPart)`. -/
theorem quatWedge_eq_ofVec (u v : ℍ) :
    quatWedge u v =
      Quaternion.ofVec
        (u.re • v.vecPart - v.re • u.vecPart +
          WithLp.toLp 2 (WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp v.vecPart)) := by
  rw [quatWedge_def]
  have hu_star : star u = Quaternion.mkVec u.re (-u.vecPart) := by
    rw [← Quaternion.star_mkVec, Quaternion.mkVec_re_vecPart]
  have hv_star : star v = Quaternion.mkVec v.re (-v.vecPart) := by
    rw [← Quaternion.star_mkVec, Quaternion.mkVec_re_vecPart]
  have h1 : v * star u = Quaternion.mkVec v.re v.vecPart * Quaternion.mkVec u.re (-u.vecPart) := by
    rw [hu_star, Quaternion.mkVec_re_vecPart]
  have h2 : u * star v = Quaternion.mkVec u.re u.vecPart * Quaternion.mkVec v.re (-v.vecPart) := by
    rw [hv_star, Quaternion.mkVec_re_vecPart]
  rw [h1, h2, Quaternion.mkVec_mul_mkVec, Quaternion.mkVec_mul_mkVec]
  have hc1 : WithLp.ofLp v.vecPart ⨯₃ WithLp.ofLp (-u.vecPart) =
      WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp v.vecPart := by
    change WithLp.ofLp v.vecPart ⨯₃ (-WithLp.ofLp u.vecPart) = _
    rw [map_neg, ← cross_anticomm, neg_neg]
  have hc2 : WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp (-v.vecPart) =
      -(WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp v.vecPart) := by
    change WithLp.ofLp u.vecPart ⨯₃ (-WithLp.ofLp v.vecPart) = _
    rw [map_neg]
  rw [hc1, hc2, WithLp.toLp_neg, inner_neg_right, inner_neg_right,
    real_inner_comm v.vecPart u.vecPart, smul_neg, smul_neg]
  ext
  · simp [Quaternion.re_mkVec]; ring
  · simp only [Quaternion.imI_smul, Quaternion.imI_sub, Quaternion.imI_mkVec, Quaternion.ofVec_def,
      smul_eq_mul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply]; ring
  · simp only [Quaternion.imJ_smul, Quaternion.imJ_sub, Quaternion.imJ_mkVec, Quaternion.ofVec_def,
      smul_eq_mul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply]; ring
  · simp only [Quaternion.imK_smul, Quaternion.imK_sub, Quaternion.imK_mkVec, Quaternion.ofVec_def,
      smul_eq_mul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply]; ring

/-- Vector part of the quaternion cross product `quatWedge u v`. -/
@[simp, grind =] theorem vecPart_quatWedge (u v : ℍ) :
    (quatWedge u v).vecPart =
      u.re • v.vecPart - v.re • u.vecPart +
        WithLp.toLp 2 (WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp v.vecPart) := by
  rw [quatWedge_eq_ofVec, Quaternion.vecPart_ofVec]

/-- Factor exchange rule for the quaternion cross product:
`quatWedge (u * v) w = quatWedge u (w * star v)`. -/
theorem quatWedge_mul_left (u v w : ℍ) :
    quatWedge (u * v) w = quatWedge u (w * star v) := by
  simp only [quatWedge_def, star_mul, star_star, mul_assoc]

/-- Dual factor exchange rule for the quaternion cross product:
`quatWedge u (v * w) = quatWedge (u * star w) v`. -/
theorem quatWedge_mul_right (u v w : ℍ) :
    quatWedge u (v * w) = quatWedge (u * star w) v := by
  rw [quatWedge_mul_left, star_star]

@[simp, grind =] theorem quatWedge_zero_left (v : ℍ) : quatWedge 0 v = 0 := by
  simp [quatWedge_def]
@[simp, grind =] theorem quatWedge_zero_right (u : ℍ) : quatWedge u 0 = 0 := by
  simp [quatWedge_def]
@[simp, grind =] theorem quatWedge_self (u : ℍ) : quatWedge u u = 0 := by
  simp [quatWedge_def]
@[simp, grind =] theorem quatWedge_neg_left (u v : ℍ) : quatWedge (-u) v = -quatWedge u v := by
  rw [quatWedge_def, quatWedge_def]; simp only [star_neg, mul_neg, neg_mul, sub_neg_eq_add]; module
@[simp, grind =] theorem quatWedge_neg_right (u v : ℍ) : quatWedge u (-v) = -quatWedge u v := by
  rw [quatWedge_def, quatWedge_def]; simp only [star_neg, mul_neg, neg_mul, sub_neg_eq_add]; module

/-- Antisymmetry of the quaternion cross product: `quatWedge u v = -quatWedge v u`. -/
theorem quatWedge_anticomm (u v : ℍ) : quatWedge u v = -quatWedge v u := by
  rw [quatWedge_def, quatWedge_def, ← smul_neg, neg_sub]
@[simp, grind =] theorem star_quatWedge (u v : ℍ) : star (quatWedge u v) = -quatWedge u v := by
  rw [quatWedge_eq_ofVec, Quaternion.star_ofVec]

/-- Left additivity of the quaternion cross product. -/
theorem quatWedge_add_left (u₁ u₂ v : ℍ) :
    quatWedge (u₁ + u₂) v = quatWedge u₁ v + quatWedge u₂ v := by
  simp only [quatWedge_def, star_add, mul_add, add_mul, ← smul_add]; congr 1; abel
/-- Right additivity of the quaternion cross product. -/
theorem quatWedge_add_right (u v₁ v₂ : ℍ) :
    quatWedge u (v₁ + v₂) = quatWedge u v₁ + quatWedge u v₂ := by
  simp only [quatWedge_def, star_add, mul_add, add_mul, ← smul_add]; congr 1; abel
/-- Left subtractivity of the quaternion cross product. -/
theorem quatWedge_sub_left (u₁ u₂ v : ℍ) :
    quatWedge (u₁ - u₂) v = quatWedge u₁ v - quatWedge u₂ v := by
  rw [sub_eq_add_neg, quatWedge_add_left, quatWedge_neg_left, ← sub_eq_add_neg]
/-- Right subtractivity of the quaternion cross product. -/
theorem quatWedge_sub_right (u v₁ v₂ : ℍ) :
    quatWedge u (v₁ - v₂) = quatWedge u v₁ - quatWedge u v₂ := by
  rw [sub_eq_add_neg, quatWedge_add_right, quatWedge_neg_right, ← sub_eq_add_neg]
@[simp, grind =] theorem quatWedge_smul_left (c : ℝ) (u v : ℍ) :
    quatWedge (c • u) v = c • quatWedge u v := by
  rw [quatWedge_def, quatWedge_def, star_quat_smul, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, smul_comm c]
@[simp, grind =] theorem quatWedge_smul_right (c : ℝ) (u v : ℍ) :
    quatWedge u (c • v) = c • quatWedge u v := by
  rw [quatWedge_def, quatWedge_def, star_quat_smul, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, smul_comm c]

/-- Algebraic expansion of `quatWedge (star u) (star v)`. -/
theorem quatWedge_star_star_eq (u v : ℍ) :
    quatWedge (star u) (star v) = (1 / 2 : ℝ) • (star v * u - star u * v) := by
  simp [quatWedge_def]

/-- Scalar–vector formula for `quatWedge (star u) (star v)`, reversing the scalar-part terms
relative to `quatWedge u v` while preserving `u.vecPart × v.vecPart`. -/
theorem quatWedge_star_star (u v : ℍ) :
    quatWedge (star u) (star v) =
      Quaternion.ofVec
        (v.re • u.vecPart - u.re • v.vecPart +
          WithLp.toLp 2 (WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp v.vecPart)) := by
  have hre (q : ℍ) : (star q).re = q.re := by simp
  have hc : WithLp.ofLp (-u.vecPart) ⨯₃ WithLp.ofLp (-v.vecPart) =
      WithLp.ofLp u.vecPart ⨯₃ WithLp.ofLp v.vecPart := by
    change (-WithLp.ofLp u.vecPart) ⨯₃ (-WithLp.ofLp v.vecPart) = _
    rw [map_neg, LinearMap.map_neg₂, neg_neg]
  rw [quatWedge_eq_ofVec, hre, hre, Quaternion.vecPart_star, Quaternion.vecPart_star, hc]
  congr 1; module

/-- Specialization of `quatWedge` to pure quaternions recovers the Euclidean cross product. -/
@[simp, grind =] theorem quatWedge_ofVec (u v : EuclideanSpace ℝ (Fin 3)) :
    quatWedge (Quaternion.ofVec u) (Quaternion.ofVec v) =
      Quaternion.ofVec (WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)) := by
  rw [quatWedge_eq_ofVec]; simp

/-- Vivarelli anti-involute `u_* = e₃ * star u * star e₃` on `ℍ`. -/
@[expose]
def antiInvolute (u : ℍ) : ℍ :=
  (⟨0, 0, 0, 1⟩ : ℍ) * star u * star (⟨0, 0, 0, 1⟩ : ℍ)

/-- Explicit definition of `antiInvolute`. -/
theorem antiInvolute_def (u : ℍ) :
    antiInvolute u = (⟨0, 0, 0, 1⟩ : ℍ) * star u * star (⟨0, 0, 0, 1⟩ : ℍ) := rfl

/-- Coordinate action of `antiInvolute`: it negates only the `k`-component `u.imK`. -/
theorem antiInvolute_eq (u : ℍ) : antiInvolute u = ⟨u.re, u.imI, u.imJ, -u.imK⟩ := by
  rw [antiInvolute_def]; ext <;> simp

@[simp, grind =] theorem re_antiInvolute (u : ℍ) : (antiInvolute u).re = u.re := by
  rw [antiInvolute_eq]
@[simp, grind =] theorem imI_antiInvolute (u : ℍ) : (antiInvolute u).imI = u.imI := by
  rw [antiInvolute_eq]
@[simp, grind =] theorem imJ_antiInvolute (u : ℍ) : (antiInvolute u).imJ = u.imJ := by
  rw [antiInvolute_eq]
@[simp, grind =] theorem imK_antiInvolute (u : ℍ) : (antiInvolute u).imK = -u.imK := by
  rw [antiInvolute_eq]
@[simp, grind =] theorem antiInvolute_antiInvolute (u : ℍ) :
    antiInvolute (antiInvolute u) = u := by ext <;> simp
@[simp, grind =] theorem normSq_antiInvolute (u : ℍ) :
    Quaternion.normSq (antiInvolute u) = Quaternion.normSq u := by simp [Quaternion.normSq_def']

/-- Vivarelli quaternion form of the KS1 transformation:
`finFourLinearEquiv u * antiInvolute (finFourLinearEquiv u) = ⟨x₀, x₁, x₂, 0⟩`. -/
theorem finFourLinearEquiv_mul_antiInvolute (u : Fin 4 → ℝ) :
    Quaternion.finFourLinearEquiv u * antiInvolute (Quaternion.finFourLinearEquiv u) =
      ⟨ks1Forward u 0, ks1Forward u 1, ks1Forward u 2, 0⟩ := by
  rw [antiInvolute_eq]
  ext <;> simp [Quaternion.finFourLinearEquiv_apply] <;> ring

/-- Reassignment from Stiefel–Scheifele–Vivarelli variables `u : Fin 4 → ℝ` to the
Deprit–Elipe–Ferrer quaternion `⟨-u₃, u₀, u₁, u₂⟩`. -/
@[expose]
def depritOfVivarelli (u : Fin 4 → ℝ) : ℍ :=
  ⟨-u 3, u 0, u 1, u 2⟩

/-- Explicit definition of `depritOfVivarelli`. -/
theorem depritOfVivarelli_def (u : Fin 4 → ℝ) :
    depritOfVivarelli u = ⟨-u 3, u 0, u 1, u 2⟩ := rfl

@[simp, grind =] theorem re_depritOfVivarelli (u : Fin 4 → ℝ) :
    (depritOfVivarelli u).re = -u 3 := rfl
@[simp, grind =] theorem imI_depritOfVivarelli (u : Fin 4 → ℝ) :
    (depritOfVivarelli u).imI = u 0 := rfl
@[simp, grind =] theorem imJ_depritOfVivarelli (u : Fin 4 → ℝ) :
    (depritOfVivarelli u).imJ = u 1 := rfl
@[simp, grind =] theorem imK_depritOfVivarelli (u : Fin 4 → ℝ) :
    (depritOfVivarelli u).imK = u 2 := rfl

/-- Bundled `ℝ`-linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] ℍ` for `depritOfVivarelli`. -/
@[expose]
def depritOfVivarelliLinearEquiv : (Fin 4 → ℝ) ≃ₗ[ℝ] ℍ where
  toFun := depritOfVivarelli
  invFun v := ![v.imI, v.imJ, v.imK, -v.re]
  left_inv u := by ext i; fin_cases i <;> simp [depritOfVivarelli_def]
  right_inv v := by ext <;> simp [depritOfVivarelli_def]
  map_add' u v := by ext <;> simp [depritOfVivarelli_def]; ring
  map_smul' c u := by ext <;> simp [depritOfVivarelli_def]

@[simp, grind =] theorem depritOfVivarelliLinearEquiv_apply (u : Fin 4 → ℝ) :
    depritOfVivarelliLinearEquiv u = depritOfVivarelli u := rfl

@[simp, grind =] theorem depritOfVivarelliLinearEquiv_symm_apply (v : ℍ) :
    depritOfVivarelliLinearEquiv.symm v = ![v.imI, v.imJ, v.imK, -v.re] := rfl

/-- Reduced norm of `depritOfVivarelli u` equals `u ⬝ᵥ u`. -/
@[simp, grind =] theorem normSq_depritOfVivarelli (u : Fin 4 → ℝ) :
    Quaternion.normSq (depritOfVivarelli u) = dotProduct u u := by
  rw [Quaternion.normSq_def', dotProduct, Fin.sum_univ_four]
  simp only [re_depritOfVivarelli, imI_depritOfVivarelli, imJ_depritOfVivarelli,
    imK_depritOfVivarelli]
  ring

/-- Deprit–Elipe–Ferrer quaternion form of KS1:
`v * ⟨0, 1, 0, 0⟩ * star v = Quaternion.pureOfVec (ks1Forward u)` for `v = depritOfVivarelli u`. -/
theorem depritOfVivarelli_mul_e1_mul_star (u : Fin 4 → ℝ) :
    depritOfVivarelli u * ⟨0, 1, 0, 0⟩ * star (depritOfVivarelli u) =
      Quaternion.pureOfVec (ks1Forward u) := by
  ext <;> simp [depritOfVivarelli_def, Quaternion.pureOfVec_def, ks1Forward_def] <;> ring

end QuaternionCrossAndKS1

/-! ### 3. Kustaanheimo–Stiefel meet Euler–Rodrigues and Saha's KS3 (§2.3) -/

section EulerRodriguesAndKS3

/-- `Quaternion.ofVec v` agrees with `Quaternion.pureOfVec (WithLp.ofLp v)`. -/
theorem ofVec_eq_pureOfVec (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.ofVec v = Quaternion.pureOfVec (WithLp.ofLp v) := by
  rw [Quaternion.ofVec_def, Quaternion.mkVec_def, Quaternion.pureOfVec_def]

/-- `WithLp.ofLp q.vecPart` agrees with `Quaternion.vecOfQuat q`. -/
theorem ofLp_vecPart (q : ℍ) :
    WithLp.ofLp q.vecPart = Quaternion.vecOfQuat q := by
  rw [Quaternion.vecPart_def, Quaternion.vecOfQuat_def]

/-- Half-angle identification linking `Quaternion.axisAngleQuat` and `Quaternion.axisAngle`:
`(cos (θ / 2), sin (θ / 2) N) = axisAngle θ (WithLp.ofLp N)`. -/
theorem axisAngleQuat_half_eq_axisAngle (N : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    Quaternion.axisAngleQuat N (θ / 2) = Quaternion.axisAngle θ (WithLp.ofLp N) := by
  rw [Quaternion.axisAngleQuat_def, Quaternion.mkVec_def, Quaternion.axisAngle_def]
  ext <;> simp [mul_comm]

/-- Matrix form of the quaternionic rotation action:
`WithLp.ofLp (Quaternion.rotateVec q v) = Quaternion.rotMatrix q *ᵥ WithLp.ofLp v`. -/
theorem ofLp_rotateVec (q : ℍ) (v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (Quaternion.rotateVec q v) = Quaternion.rotMatrix q *ᵥ WithLp.ofLp v := by
  apply Quaternion.pureOfVec_injective
  rw [Quaternion.pureOfVec_rotMatrix_mulVec, ← ofVec_eq_pureOfVec, ← ofVec_eq_pureOfVec,
    ← Quaternion.ofVec_rotateVec]

/-- Equivalent `EuclideanSpace ℝ (Fin 3)` form of `ofLp_rotateVec`. -/
theorem rotateVec_eq_toLp_rotMatrix_mulVec (q : ℍ) (v : EuclideanSpace ℝ (Fin 3)) :
    Quaternion.rotateVec q v = WithLp.toLp 2 (Quaternion.rotMatrix q *ᵥ WithLp.ofLp v) := by
  rw [← ofLp_rotateVec, WithLp.toLp_ofLp]

/-- Normalizing `depritOfVivarelli u` by `√(u ⬝ᵥ u)` yields a unit quaternion (`normSq = 1`). -/
theorem normSq_inv_sqrt_smul_depritOfVivarelli {u : Fin 4 → ℝ} (hr : 0 < dotProduct u u) :
    Quaternion.normSq ((Real.sqrt (dotProduct u u))⁻¹ • depritOfVivarelli u) = 1 := by
  rw [Quaternion.normSq_smul, normSq_depritOfVivarelli, inv_pow, Real.sq_sqrt hr.le,
    inv_mul_cancel₀ hr.ne']

/-- The Euler–Rodrigues rotation matrix of the normalized KS1 quaternion lies in `SO(3)`. -/
theorem rotMatrix_inv_sqrt_smul_depritOfVivarelli_mem_SO3 {u : Fin 4 → ℝ}
    (hr : 0 < dotProduct u u) :
    Quaternion.rotMatrix ((Real.sqrt (dotProduct u u))⁻¹ • depritOfVivarelli u) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Quaternion.rotMatrix_mem_specialOrthogonalGroup (normSq_inv_sqrt_smul_depritOfVivarelli hr)

/-- Geometric interpretation of KS1: the normalized quaternion
`q = (√r)⁻¹ • depritOfVivarelli u` rotates `e₁ = (1, 0, 0)` onto the unit radius vector
`r⁻¹ • ks1Forward u`. -/
theorem rotateVec_inv_sqrt_smul_depritOfVivarelli_e1 {u : Fin 4 → ℝ}
    (hr : 0 < dotProduct u u) :
    Quaternion.rotateVec ((Real.sqrt (dotProduct u u))⁻¹ • depritOfVivarelli u)
        (WithLp.toLp 2 ![1, 0, 0]) =
      (dotProduct u u)⁻¹ • WithLp.toLp 2 (ks1Forward u) := by
  have he1 : Quaternion.ofVec (WithLp.toLp 2 ![1, 0, 0]) = (⟨0, 1, 0, 0⟩ : ℍ) := by
    rw [Quaternion.ofVec_def, Quaternion.mkVec_def]; simp
  apply Quaternion.ofVec_inj.mp
  rw [Quaternion.ofVec_rotateVec, he1, star_quat_smul, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, depritOfVivarelli_mul_e1_mul_star, smul_smul, ← sq, inv_pow,
    Real.sq_sqrt hr.le, Quaternion.ofVec_smul, ofVec_eq_pureOfVec, WithLp.ofLp_toLp]

/-- Matrix form of the KS1 Euler–Rodrigues geometric interpretation. -/
theorem rotMatrix_inv_sqrt_smul_depritOfVivarelli_mulVec_e1 {u : Fin 4 → ℝ}
    (hr : 0 < dotProduct u u) :
    Quaternion.rotMatrix ((Real.sqrt (dotProduct u u))⁻¹ • depritOfVivarelli u) *ᵥ ![1, 0, 0] =
      (dotProduct u u)⁻¹ • ks1Forward u := by
  have h := congrArg WithLp.ofLp (rotateVec_inv_sqrt_smul_depritOfVivarelli_e1 hr)
  simpa [ofLp_rotateVec] using h

/-- Concrete geometric witness for KS1: `u = ![1, 0, 1, 0]` (`r = 2`) yields normalized
Deprit–Elipe–Ferrer quaternion `(√2)⁻¹ • ⟨0, 1, 0, 1⟩` rotating `e₁` onto `e₃`. -/
theorem ks1_deprit_rotation_witness :
    let u : Fin 4 → ℝ := ![1, 0, 1, 0]
    let q : ℍ := (Real.sqrt (dotProduct u u))⁻¹ • depritOfVivarelli u
    Quaternion.normSq q = 1 ∧
      Quaternion.rotMatrix q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      Quaternion.rotateVec q (WithLp.toLp 2 ![1, 0, 0]) = WithLp.toLp 2 ![0, 0, 1] := by
  intro u q
  have hdot : dotProduct u u = 2 := by
    simp [u, dotProduct, Fin.sum_univ_four]
    norm_num
  have hpos : 0 < dotProduct u u := by rw [hdot]; norm_num
  have hks : ks1Forward u = ![0, 0, 2] := by
    ext i
    fin_cases i <;> simp [u]
  refine ⟨normSq_inv_sqrt_smul_depritOfVivarelli hpos,
    rotMatrix_inv_sqrt_smul_depritOfVivarelli_mem_SO3 hpos, ?_⟩
  rw [rotateVec_inv_sqrt_smul_depritOfVivarelli_e1 hpos, hdot, hks]
  ext i
  fin_cases i <;> simp

/-- Saha's KS3 transformation equals `pureOfVec ((rotMatrix v)ᵀ *ᵥ ![0, 0, 1])`. -/
theorem star_mul_e3_mul_self_eq_pureOfVec (v : ℍ) :
    star v * (⟨0, 0, 0, 1⟩ : ℍ) * v =
      Quaternion.pureOfVec ((Quaternion.rotMatrix v)ᵀ *ᵥ ![0, 0, 1]) := by
  have he3 : (⟨0, 0, 0, 1⟩ : ℍ) = Quaternion.pureOfVec ![0, 0, 1] := by
    rw [Quaternion.pureOfVec_def]; simp
  rw [← Quaternion.rotMatrix_star v, he3]
  conv_lhs => rhs; rw [← star_star v]
  exact (Quaternion.pureOfVec_rotMatrix_mulVec (star v) ![0, 0, 1]).symm

/-- Saha's KS3 quaternion product `star v * ⟨0, 0, 0, 1⟩ * v` is always a pure quaternion. -/
@[grind =] theorem star_mul_e3_mul_self_re (v : ℍ) :
    (star v * (⟨0, 0, 0, 1⟩ : ℍ) * v).re = 0 := by
  rw [star_mul_e3_mul_self_eq_pureOfVec, Quaternion.pureOfVec_re]

/-- Saha's KS3 transformation matches the third column of `rotMatrix (star v)`, i.e., the third
row of `rotMatrix v`. -/
theorem vecPart_star_mul_e3_mul_self (v : ℍ) :
    (star v * (⟨0, 0, 0, 1⟩ : ℍ) * v).vecPart =
      WithLp.toLp 2 ((Quaternion.rotMatrix v)ᵀ *ᵥ ![0, 0, 1]) := by
  rw [star_mul_e3_mul_self_eq_pureOfVec, ← ofVec_eq_pureOfVec, Quaternion.vecPart_ofVec]

/-- Explicit coordinate form of `star v * ⟨0, 0, 0, 1⟩ * v` showing the sign difference in the
first two entries compared with the third column of `rotMatrix v`. -/
theorem vecPart_star_mul_e3_mul_self_coords (v : ℍ) :
    (star v * (⟨0, 0, 0, 1⟩ : ℍ) * v).vecPart =
      WithLp.toLp 2
        ![2 * (v.imI * v.imK - v.re * v.imJ),
          2 * (v.imJ * v.imK + v.re * v.imI),
          v.re ^ 2 - v.imI ^ 2 - v.imJ ^ 2 + v.imK ^ 2] := by
  rw [vecPart_star_mul_e3_mul_self]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Equivalent matrix-column form of Saha's KS3 identity:
`star v * ⟨0, 0, 0, 1⟩ * v = Quaternion.pureOfVec (Quaternion.rotMatrix (star v) *ᵥ ![0, 0, 1])`. -/
theorem star_mul_e3_mul_self_eq_rotMatrix_star_col (v : ℍ) :
    star v * (⟨0, 0, 0, 1⟩ : ℍ) * v =
      Quaternion.pureOfVec (Quaternion.rotMatrix (star v) *ᵥ ![0, 0, 1]) := by
  rw [star_mul_e3_mul_self_eq_pureOfVec, Quaternion.rotMatrix_star]

/-- Inverse-rotation property of Saha's KS3 transformation: normalizing `v` turns the resulting
unit position vector `(normSq v)⁻¹ • (star v * ⟨0, 0, 0, 1⟩ * v).vecPart` back onto `e₃`. -/
theorem rotateVec_normalized_saha_ks3 {v : ℍ} (hv : 0 < Quaternion.normSq v) :
    Quaternion.rotateVec ((Real.sqrt (Quaternion.normSq v))⁻¹ • v)
        ((Quaternion.normSq v)⁻¹ • (star v * (⟨0, 0, 0, 1⟩ : ℍ) * v).vecPart) =
      WithLp.toLp 2 ![0, 0, 1] := by
  have he3 : Quaternion.ofVec (WithLp.toLp 2 ![0, 0, 1]) = (⟨0, 0, 0, 1⟩ : ℍ) := by
    rw [Quaternion.ofVec_def, Quaternion.mkVec_def]; simp
  have hpure : Quaternion.ofVec (star v * (⟨0, 0, 0, 1⟩ : ℍ) * v).vecPart =
      star v * (⟨0, 0, 0, 1⟩ : ℍ) * v := by
    rw [ofVec_eq_pureOfVec, ofLp_vecPart,
      Quaternion.pureOfVec_vecOfQuat (star_mul_e3_mul_self_re v)]
  have hv_mul : v * star v = ((Quaternion.normSq v : ℝ) : ℍ) := Quaternion.self_mul_star v
  apply Quaternion.ofVec_inj.mp
  rw [Quaternion.ofVec_rotateVec, Quaternion.ofVec_smul, hpure, he3, star_quat_smul,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    smul_smul, smul_smul, ← sq, inv_pow, Real.sq_sqrt hv.le]
  calc ((Quaternion.normSq v)⁻¹ * (Quaternion.normSq v)⁻¹) •
        (v * (star v * ⟨0, 0, 0, 1⟩ * v) * star v)
      = ((Quaternion.normSq v)⁻¹ * (Quaternion.normSq v)⁻¹) •
          ((v * star v) * ⟨0, 0, 0, 1⟩ * (v * star v)) := by simp only [mul_assoc]
    _ = ((Quaternion.normSq v)⁻¹ * (Quaternion.normSq v)⁻¹) •
          ((Quaternion.normSq v : ℝ) • ((Quaternion.normSq v : ℝ) • (⟨0, 0, 0, 1⟩ : ℍ))) := by
        rw [hv_mul, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]
    _ = (((Quaternion.normSq v)⁻¹ * (Quaternion.normSq v)⁻¹) *
          (Quaternion.normSq v * Quaternion.normSq v)) • (⟨0, 0, 0, 1⟩ : ℍ) := by
        rw [smul_smul, smul_smul]; congr 1; ring
    _ = (⟨0, 0, 0, 1⟩ : ℍ) := by
        rw [show ((Quaternion.normSq v)⁻¹ * (Quaternion.normSq v)⁻¹) *
            (Quaternion.normSq v * Quaternion.normSq v) = 1 by field_simp [hv.ne'], one_smul]

end EulerRodriguesAndKS3

end Papers.arxiv_1701_02147
