module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianggui Feng and Kaiming Zhao,
   "A new method of finding all Roots of simple quaternionic polynomials", arXiv:1109.2503v2,
   https://arxiv.org/abs/1109.2503. Original paper copyright (c) 2011 Lianggui Feng and Kaiming
   Zhao, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quaternion.AxialSphere
public import PaperLib.LinearAlgebra.Quaternion.ComplexAdjoint

import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Foundational Objects and APIs for Simple Quaternionic Polynomials

This module develops the foundational objects and algebraic APIs for Lianggui Feng and Kaiming Zhao,
*A new method of finding all Roots of simple quaternionic polynomials* (`arXiv:1109.2503v2`),
building on `ℍ[ℝ][X]`, the complex $2 \times 2$ matrix representation `Quaternion.toComplexMatrix`,
right complex components `Quaternion.cFst` and `Quaternion.cSnd`, and axial $2$-spheres
`Quaternion.sAxialSphere`:

1. **Standard quaternion basis, conjugacy classes $[q]$, and complex-slice geometry**:
   - Standard imaginary units `quatI`, `quatJ`, `quatK`, right
     complex coordinate reconstruction, $\mathbf{j}$-intertwining of `Quaternion.ofComplex`, and the
     explicit conjugation identity $(\bar{a} + b\mathbf{j})\eta(a - b\mathbf{j}) =
     (|a|^2 \eta + |b|^2 \bar{\eta}) - 2\bar{a} b (\mathrm{Im}\,\eta)\mathbf{k}$.
   - Quaternionic conjugacy classes `conjClass`, identification with axial $2$-spheres
     (`conjClass_eq_sAxialSphere`), Ostrowski's real-part/norm criterion
     (`mem_conjClass_iff_re_eq_and_norm_eq`), complex-slice conjugacy classification
     (`conjClass_ofComplex_eq_iff`, `disjoint_conjClass_ofComplex`), real-axis
     disjointness (`not_mem_range_algebraMap_of_mem_conjClass`), and infinitude of
     nonreal conjugacy classes (`infinite_conjClass_of_not_mem_range_algebraMap`,
     `infinite_conjClass_ofComplex_of_im_ne_zero`).
2. **Simple quaternionic polynomials, spherical vs. isolated zeros, and normalization**:
   - Zero sets `zeroSet`, left-scalar evaluation (`eval_C_mul`,
     `eval_smul`), spherical and isolated zeros (`IsSphericalZero`,
     `IsIsolatedZero`, `sphericalZeroSet`, `isolatedZeroSet`),
     disjoint zero-set partition, and constant-term normalization `normalizeConst`
     reducing the constant coefficient to $0$ or $1$.
3. **Complex matrix polynomial $P(t)$, derived polynomials $f_1, f_2, \bar{f}_1, \bar{f}_2$, and
   discriminant polynomial $\tilde{p}(t)$**:
   - Left matrix polynomial evaluation `evalMatrixPoly` and scalar matrix polynomial
     `matrixPoly`, intertwining `Quaternion.toComplexMatrix` with polynomial evaluation.
   - Coefficient conjugation `conjCoeffPoly`, the four derived polynomials
     `derivedFst`, `derivedSnd`, `derivedFstConj`,
     `derivedSndConj`, polynomial reconstruction, real-variable decomposition
     `eval_coe_real_eq_derived`, and the $2 \times 2$ entry formula
     `matrixPoly_eq_derived`.
   - The complex and real discriminant polynomials `discriminantPoly` and
     `realDiscriminantPoly`, determinant identity `det_matrixPoly`, degree
     $2n$ and leading coefficient $\|p_n\|^2$ (`natDegree_discriminantPoly`,
     `leadingCoeff_realDiscriminantPoly`), and real-axis nonnegativity and common-zero
     characterization (`eval_realDiscriminantPoly`).

## Main declarations

* `quatI`, `quatJ`, `quatK`: standard imaginary quaternion units,
  with `quatJ_mul_ofComplex`, `ofComplex_I_mul_quatJ`,
  `mul_ofComplex_mul_conj_sub_quatJ`, and
  `normSq_ofComplex_star_add_mul_quatJ`.
* `conjClass`: conjugacy class $[q] = \{a q a^{-1} \mid a \in \mathbb{H},\, a \neq 0\}$,
  with `conjClass_eq_sAxialSphere`, `mem_conjClass_iff_re_eq_and_norm_eq`,
  `mem_conjClass_iff_re_eq_and_normSq_eq`, `conjClass_eq_iff`,
  `conjClass_coe_real`, `conjClass_star`,
  `ofComplex_mem_range_algebraMap_iff`, `mem_range_algebraMap_iff_im_eq_zero`,
  `mem_range_algebraMap_iff_eq_coe_re`, `conjClass_ofComplex_eq_iff`,
  `disjoint_conjClass_ofComplex`, `not_mem_range_algebraMap_of_mem_conjClass`,
  `infinite_conjClass_of_not_mem_range_algebraMap`, and
  `infinite_conjClass_ofComplex_of_im_ne_zero`.
* `zeroSet`, `IsSphericalZero`, `IsIsolatedZero`,
  `sphericalZeroSet`, `isolatedZeroSet`, `normalizeConst`:
  zero sets, spherical vs. isolated zero classification, and constant-term normalization, with
  `eval_C_mul`, `eval_smul`, `zeroSet_C_mul`,
  `zeroSet_eq_isolatedZeroSet_union_sphericalZeroSet`,
  `disjoint_isolatedZeroSet_sphericalZeroSet`, `coeff_zero_normalizeConst`,
  `natDegree_normalizeConst`, and `zeroSet_normalizeConst`.
* `evalMatrixPoly`, `matrixPoly`: left matrix polynomial evaluation $P_l(Y)$
  and scalar matrix polynomial $P(t)$, with `toComplexMatrix_eq_matrix_cFst_cSnd`,
  `evalMatrixPoly_toComplexMatrix`,
  `evalMatrixPoly_toComplexMatrix_eq_zero_iff`, and `matrixPoly_coe_real`.
* `conjCoeffPoly`, `derivedFst`, `derivedSnd`,
  `derivedFstConj`, `derivedSndConj`: coefficient conjugation and the four
  derived complex polynomials, with `eval_conjCoeffPoly`,
  `eval_conjCoeffPoly_coe_real`, `eval_coe_real_eq_derived`, and
  `matrixPoly_eq_derived`.
* `discriminantPoly`, `realDiscriminantPoly`: complex and real discriminant
  polynomials $\tilde{p}(t) = f_1(t)\bar{f}_1(t) + f_2(t)\bar{f}_2(t)$, with
  `det_matrixPoly`, `conjCoeffPoly_discriminantPoly`,
  `map_realDiscriminantPoly`, `coeff_two_mul_natDegree_discriminantPoly`,
  `natDegree_discriminantPoly`, `natDegree_realDiscriminantPoly`,
  `leadingCoeff_realDiscriminantPoly`, `discriminantPoly_ne_zero`, and
  `eval_realDiscriminantPoly`.

## Source correspondence

* Section 1, quaternionic basis, conjugacy class $[q]$, and Definition 1.1:
  `quatI`, `quatJ`, `quatK`, `conjClass`,
  `IsSphericalZero`, `IsIsolatedZero`, `sphericalZeroSet`,
  `isolatedZeroSet`.
* Section 2, Equations `(2.1)` and `(2.2)`:
  `zeroSet`, `normalizeConst`, `coeff_zero_normalizeConst`,
  `zeroSet_normalizeConst`, `sphericalZeroSet_normalizeConst`,
  `isolatedZeroSet_normalizeConst`.
* Section 2, $\sigma : \mathbb{H} \to \mathbb{C}^{2 \times 2}$ and Equations `(2.3)` and `(2.4)`:
  `toComplexMatrix_eq_matrix_cFst_cSnd`, `evalMatrixPoly`, `matrixPoly`,
  `evalMatrixPoly_toComplexMatrix`, `matrixPoly_coe_real`, `matrixPoly_eq_derived`.
* Section 2, derived polynomials, discriminant polynomial `(2.5)`, and Ostrowski conjugacy
  in Theorem 1 / Corollary 2: `conjCoeffPoly`, `derivedFst`,
  `derivedSnd`, `derivedFstConj`, `derivedSndConj`,
  `discriminantPoly`, `realDiscriminantPoly`, `det_matrixPoly`,
  `natDegree_discriminantPoly`, `eval_realDiscriminantPoly`,
  `mul_ofComplex_mul_conj_sub_quatJ`,
  `infinite_conjClass_ofComplex_of_im_ne_zero`.
-/

public section

open scoped Quaternion Matrix Polynomial

namespace Papers.arxiv_1109_2503

open Quaternion

/-! ### 1. Standard quaternion basis, conjugacy classes `[q]`, and complex-slice geometry -/

/-- The first standard imaginary quaternion unit $\mathbf{i} = \langle 0, 1, 0, 0 \rangle$. -/
def quatI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The second standard imaginary quaternion unit $\mathbf{j} = \langle 0, 0, 1, 0 \rangle$. -/
def quatJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- The third standard imaginary quaternion unit $\mathbf{k} = \langle 0, 0, 0, 1 \rangle$. -/
def quatK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- Defining formula for `quatI`. -/
theorem quatI_def : quatI = ⟨0, 1, 0, 0⟩ := (rfl)

/-- Defining formula for `quatJ`. -/
theorem quatJ_def : quatJ = ⟨0, 0, 1, 0⟩ := (rfl)

/-- Defining formula for `quatK`. -/
theorem quatK_def : quatK = ⟨0, 0, 0, 1⟩ := (rfl)

@[simp, grind =] theorem re_quatI : quatI.re = 0 := (rfl)
@[simp, grind =] theorem imI_quatI : quatI.imI = 1 := (rfl)
@[simp, grind =] theorem imJ_quatI : quatI.imJ = 0 := (rfl)
@[simp, grind =] theorem imK_quatI : quatI.imK = 0 := (rfl)
@[simp, grind =] theorem re_quatJ : quatJ.re = 0 := (rfl)
@[simp, grind =] theorem imI_quatJ : quatJ.imI = 0 := (rfl)
@[simp, grind =] theorem imJ_quatJ : quatJ.imJ = 1 := (rfl)
@[simp, grind =] theorem imK_quatJ : quatJ.imK = 0 := (rfl)
@[simp, grind =] theorem re_quatK : quatK.re = 0 := (rfl)
@[simp, grind =] theorem imI_quatK : quatK.imI = 0 := (rfl)
@[simp, grind =] theorem imJ_quatK : quatK.imJ = 0 := (rfl)
@[simp, grind =] theorem imK_quatK : quatK.imK = 1 := (rfl)

@[simp, grind =] theorem cFst_quatI : cFst quatI = Complex.I := by apply Complex.ext <;> simp
@[simp, grind =] theorem cSnd_quatI : cSnd quatI = 0 := by apply Complex.ext <;> simp
@[simp, grind =] theorem cFst_quatJ : cFst quatJ = 0 := by apply Complex.ext <;> simp
@[simp, grind =] theorem cSnd_quatJ : cSnd quatJ = 1 := by apply Complex.ext <;> simp
@[simp, grind =] theorem cFst_quatK : cFst quatK = 0 := by apply Complex.ext <;> simp
@[simp, grind =] theorem cSnd_quatK : cSnd quatK = Complex.I := by apply Complex.ext <;> simp

@[simp] theorem quatI_ne_zero : quatI ≠ 0 := fun h ↦ one_ne_zero (congrArg QuaternionAlgebra.imI h)
@[simp] theorem quatJ_ne_zero : quatJ ≠ 0 := fun h ↦ one_ne_zero (congrArg QuaternionAlgebra.imJ h)
@[simp] theorem quatK_ne_zero : quatK ≠ 0 := fun h ↦ one_ne_zero (congrArg QuaternionAlgebra.imK h)

@[simp, grind =] theorem quatI_mul_quatI : quatI * quatI = -1 := by ext <;> simp
@[simp, grind =] theorem quatJ_mul_quatJ : quatJ * quatJ = -1 := by ext <;> simp
@[simp, grind =] theorem quatK_mul_quatK : quatK * quatK = -1 := by ext <;> simp
@[simp, grind =] theorem quatI_sq : quatI ^ 2 = -1 := by rw [sq, quatI_mul_quatI]
@[simp, grind =] theorem quatJ_sq : quatJ ^ 2 = -1 := by rw [sq, quatJ_mul_quatJ]
@[simp, grind =] theorem quatK_sq : quatK ^ 2 = -1 := by rw [sq, quatK_mul_quatK]
@[simp, grind =] theorem quatI_mul_quatJ : quatI * quatJ = quatK := by ext <;> simp
@[simp, grind =] theorem quatJ_mul_quatI : quatJ * quatI = -quatK := by ext <;> simp
@[simp, grind =] theorem quatJ_mul_quatK : quatJ * quatK = quatI := by ext <;> simp
@[simp, grind =] theorem quatK_mul_quatJ : quatK * quatJ = -quatI := by ext <;> simp
@[simp, grind =] theorem quatK_mul_quatI : quatK * quatI = quatJ := by ext <;> simp
@[simp, grind =] theorem quatI_mul_quatK : quatI * quatK = -quatJ := by ext <;> simp
@[simp, grind =] theorem star_quatI : star quatI = -quatI := by ext <;> simp
@[simp, grind =] theorem star_quatJ : star quatJ = -quatJ := by ext <;> simp
@[simp, grind =] theorem star_quatK : star quatK = -quatK := by ext <;> simp
@[simp, grind =] theorem normSq_quatI : normSq quatI = 1 := by simp [normSq_def']
@[simp, grind =] theorem normSq_quatJ : normSq quatJ = 1 := by simp [normSq_def']
@[simp, grind =] theorem normSq_quatK : normSq quatK = 1 := by simp [normSq_def']

/-- The unit `quatI` belongs to `Quaternion.imaginaryUnitSphere`. -/
theorem quatI_mem_imaginaryUnitSphere : quatI ∈ imaginaryUnitSphere := imI_mem_imaginaryUnitSphere

/-- The unit `quatJ` belongs to `Quaternion.imaginaryUnitSphere`. -/
theorem quatJ_mem_imaginaryUnitSphere : quatJ ∈ imaginaryUnitSphere := imJ_mem_imaginaryUnitSphere

/-- The unit `quatK` belongs to `Quaternion.imaginaryUnitSphere`. -/
theorem quatK_mem_imaginaryUnitSphere : quatK ∈ imaginaryUnitSphere := imK_mem_imaginaryUnitSphere

@[simp, grind =] theorem norm_quatI : ‖quatI‖ = 1 := quatI_mem_imaginaryUnitSphere.2
@[simp, grind =] theorem norm_quatJ : ‖quatJ‖ = 1 := quatJ_mem_imaginaryUnitSphere.2
@[simp, grind =] theorem norm_quatK : ‖quatK‖ = 1 := quatK_mem_imaginaryUnitSphere.2
@[simp, grind =] theorem inv_quatI : quatI⁻¹ = -quatI :=
  inv_eq_neg_of_mem_imaginaryUnitSphere quatI_mem_imaginaryUnitSphere
@[simp, grind =] theorem inv_quatJ : quatJ⁻¹ = -quatJ :=
  inv_eq_neg_of_mem_imaginaryUnitSphere quatJ_mem_imaginaryUnitSphere
@[simp, grind =] theorem inv_quatK : quatK⁻¹ = -quatK :=
  inv_eq_neg_of_mem_imaginaryUnitSphere quatK_mem_imaginaryUnitSphere

/-- The embedded imaginary unit `ofComplex Complex.I` equals `quatI`. -/
theorem ofComplex_I : ofComplex Complex.I = quatI := by ext <;> simp

/-- Intertwining identity $\mathbf{j} z = \bar{z} \mathbf{j}$ for $z \in \mathbb{C} \subseteq
\mathbb{H}$. -/
theorem quatJ_mul_ofComplex (z : ℂ) : quatJ * ofComplex z = ofComplex (star z) * quatJ := by
  ext <;> simp

/-- Intertwining identity $z \mathbf{j} = \mathbf{j} \bar{z}$ for $z \in \mathbb{C} \subseteq
\mathbb{H}$. -/
theorem ofComplex_mul_quatJ (z : ℂ) : ofComplex z * quatJ = quatJ * ofComplex (star z) := by
  ext <;> simp

/-- Product identity $i \mathbf{j} = \mathbf{k}$ under `Quaternion.ofComplex`. -/
theorem ofComplex_I_mul_quatJ : ofComplex Complex.I * quatJ = quatK := by
  rw [ofComplex_I, quatI_mul_quatJ]

/-- Right complex decomposition $q = c_1(q) + c_2(q)\mathbf{j}$ in terms of `quatJ`. -/
theorem ofComplex_cFst_add_ofComplex_cSnd_mul_quatJ (q : ℍ[ℝ]) :
    ofComplex (cFst q) + ofComplex (cSnd q) * quatJ = q :=
  ofComplex_cFst_add_ofComplex_cSnd_mul_j q

/-- Quaternionic conjugation of $\bar{a} + b\mathbf{j}$ yields $a - b\mathbf{j}$. -/
theorem star_ofComplex_star_add_ofComplex_mul_quatJ (a b : ℂ) :
    star (ofComplex (star a) + ofComplex b * quatJ) = ofComplex a - ofComplex b * quatJ := by
  ext <;> simp

/-- The reduced norm squared of $\bar{a} + b\mathbf{j}$ is $|a|^2 + |b|^2$. -/
theorem normSq_ofComplex_star_add_mul_quatJ (a b : ℂ) :
    Quaternion.normSq (ofComplex (star a) + ofComplex b * quatJ) = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [normSq_eq_normSq_cFst_add_normSq_cSnd]
  have h1 : cFst (ofComplex (star a) + ofComplex b * quatJ) = star a := by
    apply Complex.ext <;> simp
  have h2 : cSnd (ofComplex (star a) + ofComplex b * quatJ) = b := by
    apply Complex.ext <;> simp
  rw [h1, h2, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  simp

/-- Explicit complex-frame conjugation product identity: for $a, b, \eta \in \mathbb{C}$,
$(\bar{a} + b\mathbf{j})\eta(a - b\mathbf{j}) =
(|a|^2 \eta + |b|^2 \bar{\eta}) - 2\bar{a} b (\mathrm{Im}\,\eta)\mathbf{k}$. -/
theorem mul_ofComplex_mul_conj_sub_quatJ (a b η : ℂ) :
    (ofComplex (star a) + ofComplex b * quatJ) * ofComplex η * (ofComplex a - ofComplex b * quatJ) =
      ofComplex (‖a‖ ^ 2 * η + ‖b‖ ^ 2 * star η) -
        ofComplex (2 * star a * b * (η.im : ℂ)) * quatK := by
  have ha : (‖a‖ : ℂ) ^ 2 = ((a.re * a.re + a.im * a.im : ℝ) : ℂ) := by
    norm_cast
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hb : (‖b‖ : ℂ) ^ 2 = ((b.re * b.re + b.im * b.im : ℝ) : ℂ) := by
    norm_cast
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [ha, hb]
  ext <;> simp <;> ring

/-- Inverse formula for $\bar{a} + b\mathbf{j}$ when $|a|^2 + |b|^2 = 1$. -/
theorem inv_ofComplex_star_add_mul_quatJ_of_norm_sq_add_eq_one {a b : ℂ}
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    (ofComplex (star a) + ofComplex b * quatJ)⁻¹ = ofComplex a - ofComplex b * quatJ := by
  rw [Quaternion.inv_def, normSq_ofComplex_star_add_mul_quatJ, hab, inv_one, one_smul,
    star_ofComplex_star_add_ofComplex_mul_quatJ]

/-- Explicit conjugation of $\eta \in \mathbb{C}$ by a unit quaternion $\bar{a} + b\mathbf{j}$ with
$|a|^2 + |b|^2 = 1$. -/
theorem conj_ofComplex_of_norm_sq_add_eq_one {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (η : ℂ) :
    (ofComplex (star a) + ofComplex b * quatJ) * ofComplex η *
        (ofComplex (star a) + ofComplex b * quatJ)⁻¹ =
      ofComplex (‖a‖ ^ 2 * η + ‖b‖ ^ 2 * star η) -
        ofComplex (2 * star a * b * (η.im : ℂ)) * quatK := by
  rw [inv_ofComplex_star_add_mul_quatJ_of_norm_sq_add_eq_one hab,
    mul_ofComplex_mul_conj_sub_quatJ]

/-- Explicit conjugation of $\eta \in \mathbb{C}$ by $\bar{a} + b\mathbf{j}$. -/
theorem conj_ofComplex_eq_inv_smul (a b η : ℂ) :
    (ofComplex (star a) + ofComplex b * quatJ) * ofComplex η *
        (ofComplex (star a) + ofComplex b * quatJ)⁻¹ =
      (‖a‖ ^ 2 + ‖b‖ ^ 2)⁻¹ •
        (ofComplex (‖a‖ ^ 2 * η + ‖b‖ ^ 2 * star η) -
          ofComplex (2 * star a * b * (η.im : ℂ)) * quatK) := by
  rw [Quaternion.inv_def, normSq_ofComplex_star_add_mul_quatJ,
    star_ofComplex_star_add_ofComplex_mul_quatJ, mul_smul_comm, mul_ofComplex_mul_conj_sub_quatJ]

/-- The quaternionic conjugacy class $[q] = \{a q a^{-1} \mid a \in \mathbb{H},\, a \neq 0\}$ of
$q \in \mathbb{H}$. -/
def conjClass (q : ℍ[ℝ]) : Set ℍ[ℝ] :=
  {x : ℍ[ℝ] | ∃ a : ℍ[ℝ], a ≠ 0 ∧ a * q * a⁻¹ = x}

/-- Defining formula for `conjClass`. -/
theorem conjClass_def (q : ℍ[ℝ]) :
    conjClass q = {x : ℍ[ℝ] | ∃ a : ℍ[ℝ], a ≠ 0 ∧ a * q * a⁻¹ = x} := (rfl)

@[simp, grind =] theorem mem_conjClass_iff {q x : ℍ[ℝ]} :
    x ∈ conjClass q ↔ ∃ a : ℍ[ℝ], a ≠ 0 ∧ a * q * a⁻¹ = x := Iff.rfl

/-- Every quaternion belongs to its own conjugacy class. -/
theorem self_mem_conjClass (q : ℍ[ℝ]) : q ∈ conjClass q := ⟨1, one_ne_zero, by simp⟩

/-- Conjugation of `q` by any nonzero `a` belongs to `conjClass q`. -/
theorem conj_mem_conjClass {a : ℍ[ℝ]} (ha : a ≠ 0) (q : ℍ[ℝ]) : a * q * a⁻¹ ∈ conjClass q :=
  ⟨a, ha, rfl⟩

/-- The quaternionic conjugacy class `[q]` coincides with the axial $2$-sphere
`Quaternion.sAxialSphere q`. -/
theorem conjClass_eq_sAxialSphere (q : ℍ[ℝ]) : conjClass q = sAxialSphere q := by
  ext x
  rw [mem_conjClass_iff, mem_sAxialSphere_iff_exists_isUnit_conj]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ ⟨Units.mk0 a ha, by simpa using hax⟩,
    fun ⟨u, hu⟩ ↦ ⟨(u : ℍ[ℝ]), u.ne_zero, by simpa [Units.val_inv_eq_inv_val] using hu⟩⟩

/-- Every quaternion's conjugate belongs to its conjugacy class. -/
theorem star_mem_conjClass (q : ℍ[ℝ]) : star q ∈ conjClass q := by
  rw [conjClass_eq_sAxialSphere]; exact star_mem_sAxialSphere q

/-- Ostrowski's criterion for quaternionic conjugacy: $u_1 \in [u_2]$ if and only if
$\mathrm{Re}(u_1) = \mathrm{Re}(u_2)$ and $\|u_1\| = \|u_2\|$. -/
theorem mem_conjClass_iff_re_eq_and_norm_eq {u₁ u₂ : ℍ[ℝ]} :
    u₁ ∈ conjClass u₂ ↔ u₁.re = u₂.re ∧ ‖u₁‖ = ‖u₂‖ := by
  rw [conjClass_eq_sAxialSphere, mem_sAxialSphere_iff]

/-- Reduced-norm form of Ostrowski's conjugacy criterion: $u_1 \in [u_2]$ if and only if
$\mathrm{Re}(u_1) = \mathrm{Re}(u_2)$ and $\mathrm{normSq}(u_1) = \mathrm{normSq}(u_2)$. -/
theorem mem_conjClass_iff_re_eq_and_normSq_eq {u₁ u₂ : ℍ[ℝ]} :
    u₁ ∈ conjClass u₂ ↔ u₁.re = u₂.re ∧ normSq u₁ = normSq u₂ := by
  rw [mem_conjClass_iff_re_eq_and_norm_eq]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [normSq_eq_norm_mul_self, normSq_eq_norm_mul_self, h]
  · rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_self, inner_self, h]

/-- Imaginary-part norm form of Ostrowski's conjugacy criterion. -/
theorem mem_conjClass_iff_re_eq_and_norm_im_eq {u₁ u₂ : ℍ[ℝ]} :
    u₁ ∈ conjClass u₂ ↔ u₁.re = u₂.re ∧ ‖u₁.im‖ = ‖u₂.im‖ := by
  rw [conjClass_eq_sAxialSphere, mem_sAxialSphere_iff_re_eq_and_norm_im_eq]

/-- Symmetry of membership in quaternionic conjugacy classes. -/
theorem mem_conjClass_comm {u₁ u₂ : ℍ[ℝ]} : u₁ ∈ conjClass u₂ ↔ u₂ ∈ conjClass u₁ := by
  rw [conjClass_eq_sAxialSphere, conjClass_eq_sAxialSphere, mem_sAxialSphere_comm]

/-- If $u_1 \in [u_2]$, then $[u_1] = [u_2]$. -/
theorem conjClass_eq_of_mem {u₁ u₂ : ℍ[ℝ]} (h : u₁ ∈ conjClass u₂) :
    conjClass u₁ = conjClass u₂ := by
  rw [conjClass_eq_sAxialSphere, conjClass_eq_sAxialSphere]
  exact sAxialSphere_eq_of_mem (conjClass_eq_sAxialSphere u₂ ▸ h)

/-- Two quaternions generate the same conjugacy class if and only if they have equal real parts and
norms. -/
theorem conjClass_eq_iff {u₁ u₂ : ℍ[ℝ]} :
    conjClass u₁ = conjClass u₂ ↔ u₁.re = u₂.re ∧ ‖u₁‖ = ‖u₂‖ :=
  ⟨fun h ↦ mem_conjClass_iff_re_eq_and_norm_eq.mp (h ▸ self_mem_conjClass u₁),
    fun h ↦ conjClass_eq_of_mem (mem_conjClass_iff_re_eq_and_norm_eq.mpr h)⟩

/-- Any two distinct conjugacy classes in $\mathbb{H}$ are disjoint. -/
theorem disjoint_conjClass_iff {u₁ u₂ : ℍ[ℝ]} :
    Disjoint (conjClass u₁) (conjClass u₂) ↔ conjClass u₁ ≠ conjClass u₂ := by
  refine ⟨fun h heq ↦ ?_, fun hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_⟩
  · exact Set.disjoint_left.mp h (self_mem_conjClass u₁) (heq ▸ self_mem_conjClass u₁)
  · rw [← conjClass_eq_of_mem hx₁, conjClass_eq_of_mem hx₂]

/-- The conjugacy class of a real quaternion $r \in \mathbb{R} \subseteq \mathbb{H}$ is $\{r\}$. -/
@[simp, grind =] theorem conjClass_coe_real (r : ℝ) : conjClass (r : ℍ[ℝ]) = {(r : ℍ[ℝ])} := by
  rw [conjClass_eq_sAxialSphere, sAxialSphere_coe_real]

@[simp, grind =] theorem conjClass_zero : conjClass (0 : ℍ[ℝ]) = {0} := by
  simpa using conjClass_coe_real 0

@[simp, grind =] theorem conjClass_one : conjClass (1 : ℍ[ℝ]) = {1} := by
  simpa using conjClass_coe_real 1

/-- Quaternionic conjugation preserves conjugacy classes: $[\bar{q}] = [q]$. -/
@[simp, grind =] theorem conjClass_star (q : ℍ[ℝ]) : conjClass (star q) = conjClass q := by
  rw [conjClass_eq_sAxialSphere, conjClass_eq_sAxialSphere, sAxialSphere_star]

/-- Every embedded real scalar belongs to `Set.range (algebraMap ℝ ℍ[ℝ])`. -/
theorem coe_mem_range_algebraMap (r : ℝ) : (r : ℍ[ℝ]) ∈ Set.range (algebraMap ℝ ℍ[ℝ]) := ⟨r, rfl⟩

/-- Characterization of real quaternions by vanishing imaginary part:
$q \in \mathrm{range}(\mathrm{algebraMap}\;\mathbb{R}\;\mathbb{H}) \iff \mathrm{Im}(q) = 0$. -/
theorem mem_range_algebraMap_iff_im_eq_zero {q : ℍ[ℝ]} :
    q ∈ Set.range (algebraMap ℝ ℍ[ℝ]) ↔ q.im = 0 :=
  ⟨fun ⟨r, hr⟩ ↦ hr ▸ im_coe r, fun him ↦ ⟨q.re, by simpa [him] using re_add_im q⟩⟩

/-- Characterization of real quaternions as $q = \mathrm{Re}(q)$. -/
theorem mem_range_algebraMap_iff_eq_coe_re {q : ℍ[ℝ]} :
    q ∈ Set.range (algebraMap ℝ ℍ[ℝ]) ↔ q = (q.re : ℍ[ℝ]) := by
  rw [mem_range_algebraMap_iff_im_eq_zero]
  exact ⟨fun him ↦ by simpa [him] using (re_add_im q).symm, fun hq ↦ by rw [hq, im_coe]⟩

/-- An embedded complex number $\iota_{\mathbb{C}}(z)$ lies in the real axis of $\mathbb{H}$ if and
only if $\mathrm{Im}(z) = 0$. -/
theorem ofComplex_mem_range_algebraMap_iff {z : ℂ} :
    ofComplex z ∈ Set.range (algebraMap ℝ ℍ[ℝ]) ↔ z.im = 0 := by
  rw [mem_range_algebraMap_iff_eq_coe_re]
  exact ⟨fun h ↦ by simpa using congrArg QuaternionAlgebra.imI h, fun him ↦ by ext <;> simp [him]⟩

/-- For $z, w \in \mathbb{C}$, $\iota_{\mathbb{C}}(z) \in [\iota_{\mathbb{C}}(w)]$ if and only if
$z = w$ or $z = \bar{w}$. -/
theorem ofComplex_mem_conjClass_ofComplex_iff {z w : ℂ} :
    ofComplex z ∈ conjClass (ofComplex w) ↔ z = w ∨ z = star w := by
  rw [mem_conjClass_iff_re_eq_and_normSq_eq]
  have hz : normSq (ofComplex z) = z.re ^ 2 + z.im ^ 2 := by simp [normSq_def']
  have hw : normSq (ofComplex w) = w.re ^ 2 + w.im ^ 2 := by simp [normSq_def']
  rw [hz, hw]
  constructor
  · rintro ⟨hre, hnsq⟩
    have hre' : z.re = w.re := by simpa using hre
    have him2 : z.im ^ 2 = w.im ^ 2 := by linarith [show z.re ^ 2 = w.re ^ 2 by rw [hre']]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him2 with him | him
    · exact Or.inl (Complex.ext hre' him)
    · exact Or.inr (Complex.ext hre' (by simpa using him))
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · simp

/-- Two embedded complex numbers generate the same quaternionic conjugacy class if and only if they
are equal or complex conjugates: $[z] = [w] \iff z = w \vee z = \bar{w}$. -/
theorem conjClass_ofComplex_eq_iff {z w : ℂ} :
    conjClass (ofComplex z) = conjClass (ofComplex w) ↔ z = w ∨ z = star w := by
  rw [conjClass_eq_iff, ← mem_conjClass_iff_re_eq_and_norm_eq,
    ofComplex_mem_conjClass_ofComplex_iff]

/-- Complex conjugation preserves the generated quaternionic conjugacy class: $[\bar{z}] = [z]$. -/
theorem conjClass_ofComplex_star (z : ℂ) :
    conjClass (ofComplex (star z)) = conjClass (ofComplex z) :=
  conjClass_ofComplex_eq_iff.mpr (Or.inr rfl)

/-- If $z \neq w$ and $z \neq \bar{w}$, then $[z]$ and $[w]$ in $\mathbb{H}$ are disjoint. -/
theorem disjoint_conjClass_ofComplex {z w : ℂ} (hne : z ≠ w) (hconj : z ≠ star w) :
    Disjoint (conjClass (ofComplex z)) (conjClass (ofComplex w)) := by
  rw [disjoint_conjClass_iff]
  rintro heq
  rcases conjClass_ofComplex_eq_iff.mp heq with rfl | rfl
  · exact hne rfl
  · exact hconj rfl

/-- If $q \in \mathbb{H}$ is nonreal, then no element of $[q]$ is real. -/
theorem not_mem_range_algebraMap_of_mem_conjClass {q x : ℍ[ℝ]}
    (hq : q ∉ Set.range (algebraMap ℝ ℍ[ℝ])) (hx : x ∈ conjClass q) :
    x ∉ Set.range (algebraMap ℝ ℍ[ℝ]) := by
  rw [mem_range_algebraMap_iff_im_eq_zero] at hq ⊢
  obtain ⟨_, him⟩ := mem_conjClass_iff_re_eq_and_norm_im_eq.mp hx
  exact fun hx0 ↦ hq (norm_eq_zero.mp (by simpa [hx0] using him.symm))

/-- A nonreal quaternion's conjugacy class is disjoint from the real axis in $\mathbb{H}$. -/
theorem disjoint_conjClass_range_algebraMap {q : ℍ[ℝ]}
    (hq : q ∉ Set.range (algebraMap ℝ ℍ[ℝ])) :
    Disjoint (conjClass q) (Set.range (algebraMap ℝ ℍ[ℝ])) :=
  Set.disjoint_left.mpr fun _ hx ↦ not_mem_range_algebraMap_of_mem_conjClass hq hx

/-- For $\eta \in \mathbb{C}$ with $\mathrm{Im}(\eta) \neq 0$, $[\eta]$ contains no real numbers. -/
theorem disjoint_conjClass_ofComplex_range_algebraMap {η : ℂ} (hη : η.im ≠ 0) :
    Disjoint (conjClass (ofComplex η)) (Set.range (algebraMap ℝ ℍ[ℝ])) :=
  disjoint_conjClass_range_algebraMap (mt ofComplex_mem_range_algebraMap_iff.mp hη)

/-- Every nonreal quaternion $q \notin \mathbb{R}$ has an infinite conjugacy class $[q]$. -/
theorem infinite_conjClass_of_not_mem_range_algebraMap {q : ℍ[ℝ]}
    (hq : q ∉ Set.range (algebraMap ℝ ℍ[ℝ])) :
    (conjClass q).Infinite := by
  have hr : ‖q.im‖ ≠ 0 := norm_ne_zero_iff.mpr (mt mem_range_algebraMap_iff_im_eq_zero.mpr hq)
  let ψ : ℕ → ℍ[ℝ] := fun n ↦
    ⟨q.re, ‖q.im‖ * ((1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)),
      ‖q.im‖ * (2 * (n : ℝ) / (1 + (n : ℝ) ^ 2)), 0⟩
  have hmem : ∀ n : ℕ, ψ n ∈ conjClass q := fun n ↦ by
    rw [mem_conjClass_iff_re_eq_and_normSq_eq]
    refine ⟨rfl, ?_⟩
    have htrig : ((1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) ^ 2 +
        (2 * (n : ℝ) / (1 + (n : ℝ) ^ 2)) ^ 2 = 1 := by field_simp; ring
    have hqnsq : normSq q = q.re ^ 2 + ‖q.im‖ ^ 2 := by
      have hcross : ((q.re : ℍ[ℝ]) * star q.im).re = 0 := by simp [coe_mul_eq_smul]
      calc normSq q = normSq ((q.re : ℍ[ℝ]) + q.im) := by rw [re_add_im]
        _ = q.re ^ 2 + ‖q.im‖ ^ 2 := by
            rw [normSq_add, normSq_coe, normSq_eq_norm_mul_self, sq (‖q.im‖), hcross, mul_zero,
              add_zero]
    rw [hqnsq, normSq_def']
    dsimp only [ψ]
    calc q.re ^ 2 + (‖q.im‖ * ((1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2))) ^ 2 +
          (‖q.im‖ * (2 * (n : ℝ) / (1 + (n : ℝ) ^ 2))) ^ 2 + (0 : ℝ) ^ 2
        = q.re ^ 2 + ‖q.im‖ ^ 2 * (((1 - (n : ℝ) ^ 2) / (1 + (n : ℝ) ^ 2)) ^ 2 +
            (2 * (n : ℝ) / (1 + (n : ℝ) ^ 2)) ^ 2) := by ring
      _ = q.re ^ 2 + ‖q.im‖ ^ 2 := by rw [htrig, mul_one]
  have hinj : Function.Injective ψ := fun m n hmn ↦ by
    have hI := mul_left_cancel₀ hr (congrArg QuaternionAlgebra.imI hmn)
    have hm_pos : (0 : ℝ) < 1 + (m : ℝ) ^ 2 := by positivity
    have hn_pos : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
    rw [div_eq_div_iff hm_pos.ne' hn_pos.ne'] at hI
    have hsq : (m : ℝ) ^ 2 = (n : ℝ) ^ 2 := by linarith
    exact Nat.cast_injective ((sq_eq_sq₀ (Nat.cast_nonneg m) (Nat.cast_nonneg n)).mp hsq)
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-- For any nonreal complex number $\eta \in \mathbb{C}$ ($\mathrm{Im}(\eta) \neq 0$), its
quaternionic conjugacy class $[\eta]$ is infinite. -/
theorem infinite_conjClass_ofComplex_of_im_ne_zero {η : ℂ} (hη : η.im ≠ 0) :
    (conjClass (ofComplex η)).Infinite :=
  infinite_conjClass_of_not_mem_range_algebraMap (mt ofComplex_mem_range_algebraMap_iff.mp hη)

/-! ### 2. Simple quaternionic polynomials, zero sets, Definition 1.1, and normalization -/

/-- The quaternionic zero set $\{x \in \mathbb{H} \mid p(x) = 0\}$ of a left-coefficient simple
quaternionic polynomial $p \in \mathbb{H}[X]$. -/
def zeroSet (p : ℍ[ℝ][X]) : Set ℍ[ℝ] := {x : ℍ[ℝ] | p.eval x = 0}

/-- Defining formula for `zeroSet`. -/
theorem zeroSet_def (p : ℍ[ℝ][X]) : zeroSet p = {x : ℍ[ℝ] | p.eval x = 0} := (rfl)

@[simp, grind =] theorem mem_zeroSet_iff {p : ℍ[ℝ][X]} {x : ℍ[ℝ]} :
    x ∈ zeroSet p ↔ p.eval x = 0 := Iff.rfl

@[simp, grind =] theorem zeroSet_zero : zeroSet (0 : ℍ[ℝ][X]) = Set.univ := by ext; simp
@[simp, grind =] theorem zeroSet_one : zeroSet (1 : ℍ[ℝ][X]) = ∅ := by ext; simp

/-- Left-multiplication of a simple quaternionic polynomial by a constant $c \in \mathbb{H}$ scales
its evaluation at every $x \in \mathbb{H}$ on the left by $c$. -/
theorem eval_C_mul (c x : ℍ[ℝ]) (p : ℍ[ℝ][X]) :
    (Polynomial.C c * p).eval x = c * p.eval x :=
  Polynomial.eval_C_mul

/-- Real scalar multiplication of $p \in \mathbb{H}[X]$ scales its evaluation by the same real
scalar. -/
theorem eval_smul (r : ℝ) (x : ℍ[ℝ]) (p : ℍ[ℝ][X]) :
    (r • p).eval x = r • p.eval x :=
  Polynomial.eval_smul r p x

/-- Left-multiplying $p \in \mathbb{H}[X]$ by a nonzero constant $c \in \mathbb{H}$ preserves its
quaternionic zero set. -/
@[simp, grind =] theorem zeroSet_C_mul {c : ℍ[ℝ]} (hc : c ≠ 0) (p : ℍ[ℝ][X]) :
    zeroSet (Polynomial.C c * p) = zeroSet p := by ext; simp [hc]

/-- **Spherical zero** of a simple quaternionic polynomial $p \in \mathbb{H}[X]$: a nonreal zero
$z_0 \in \mathbb{H} \setminus \mathbb{R}$ whose entire conjugacy class $[z_0]$ consists of zeros of
$p$. -/
def IsSphericalZero (p : ℍ[ℝ][X]) (z₀ : ℍ[ℝ]) : Prop :=
  p.eval z₀ = 0 ∧ z₀ ∉ Set.range (algebraMap ℝ ℍ[ℝ]) ∧ ∀ z ∈ conjClass z₀, p.eval z = 0

/-- Defining formula for `IsSphericalZero`. -/
theorem isSphericalZero_def (p : ℍ[ℝ][X]) (z₀ : ℍ[ℝ]) :
    IsSphericalZero p z₀ =
      (p.eval z₀ = 0 ∧ z₀ ∉ Set.range (algebraMap ℝ ℍ[ℝ]) ∧ ∀ z ∈ conjClass z₀, p.eval z = 0) :=
  (rfl)

@[grind =] theorem isSphericalZero_iff {p : ℍ[ℝ][X]} {z₀ : ℍ[ℝ]} :
    IsSphericalZero p z₀ ↔
      p.eval z₀ = 0 ∧ z₀ ∉ Set.range (algebraMap ℝ ℍ[ℝ]) ∧ ∀ z ∈ conjClass z₀, p.eval z = 0 :=
  Iff.rfl

/-- **Isolated zero** of a simple quaternionic polynomial $p \in \mathbb{H}[X]$: a zero $z_0$ of
$p$ that is either real or not a spherical zero of $p$. -/
def IsIsolatedZero (p : ℍ[ℝ][X]) (z₀ : ℍ[ℝ]) : Prop :=
  p.eval z₀ = 0 ∧ (z₀ ∈ Set.range (algebraMap ℝ ℍ[ℝ]) ∨ ¬ IsSphericalZero p z₀)

/-- Defining formula for `IsIsolatedZero`. -/
theorem isIsolatedZero_def (p : ℍ[ℝ][X]) (z₀ : ℍ[ℝ]) :
    IsIsolatedZero p z₀ =
      (p.eval z₀ = 0 ∧ (z₀ ∈ Set.range (algebraMap ℝ ℍ[ℝ]) ∨ ¬ IsSphericalZero p z₀)) := (rfl)

/-- A quaternion $z_0$ is an isolated zero of $p$ if and only if $p(z_0) = 0$ and $z_0$ is not a
spherical zero of $p$. -/
@[simp, grind =] theorem isIsolatedZero_iff {p : ℍ[ℝ][X]} {z₀ : ℍ[ℝ]} :
    IsIsolatedZero p z₀ ↔ p.eval z₀ = 0 ∧ ¬ IsSphericalZero p z₀ := by
  rw [isIsolatedZero_def]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.elim (fun hr hs ↦ hs.2.1 hr) id, Or.inr⟩

/-- Every real root of $p \in \mathbb{H}[X]$ is an isolated zero of $p$. -/
theorem isIsolatedZero_of_mem_range_algebraMap {p : ℍ[ℝ][X]} {z₀ : ℍ[ℝ]}
    (hz₀ : p.eval z₀ = 0) (hreal : z₀ ∈ Set.range (algebraMap ℝ ℍ[ℝ])) :
    IsIsolatedZero p z₀ :=
  ⟨hz₀, Or.inl hreal⟩

/-- Saturation of spherical zeros along conjugacy classes: if $z_0$ is a spherical zero of $p$ and
$z \in [z_0]$, then $z$ is also a spherical zero of $p$. -/
theorem IsSphericalZero.of_mem_conjClass {p : ℍ[ℝ][X]} {z₀ z : ℍ[ℝ]}
    (hs : IsSphericalZero p z₀) (hz : z ∈ conjClass z₀) :
    IsSphericalZero p z := by
  refine ⟨hs.2.2 z hz, not_mem_range_algebraMap_of_mem_conjClass hs.2.1 hz, ?_⟩
  rw [conjClass_eq_of_mem hz]; exact hs.2.2

/-- The set of all spherical zeros of $p \in \mathbb{H}[X]$. -/
def sphericalZeroSet (p : ℍ[ℝ][X]) : Set ℍ[ℝ] := {z : ℍ[ℝ] | IsSphericalZero p z}

/-- Defining formula for `sphericalZeroSet`. -/
theorem sphericalZeroSet_def (p : ℍ[ℝ][X]) :
    sphericalZeroSet p = {z : ℍ[ℝ] | IsSphericalZero p z} := (rfl)

@[simp, grind =] theorem mem_sphericalZeroSet_iff {p : ℍ[ℝ][X]} {z : ℍ[ℝ]} :
    z ∈ sphericalZeroSet p ↔ IsSphericalZero p z := Iff.rfl

/-- The set of all isolated zeros of $p \in \mathbb{H}[X]$. -/
def isolatedZeroSet (p : ℍ[ℝ][X]) : Set ℍ[ℝ] := {z : ℍ[ℝ] | IsIsolatedZero p z}

/-- Defining formula for `isolatedZeroSet`. -/
theorem isolatedZeroSet_def (p : ℍ[ℝ][X]) :
    isolatedZeroSet p = {z : ℍ[ℝ] | IsIsolatedZero p z} := (rfl)

@[simp, grind =] theorem mem_isolatedZeroSet_iff {p : ℍ[ℝ][X]} {z : ℍ[ℝ]} :
    z ∈ isolatedZeroSet p ↔ IsIsolatedZero p z := Iff.rfl

/-- The zero set of every simple polynomial $p \in \mathbb{H}[X]$ partitions into its isolated zero
set and its spherical zero set. -/
theorem zeroSet_eq_isolatedZeroSet_union_sphericalZeroSet (p : ℍ[ℝ][X]) :
    zeroSet p = isolatedZeroSet p ∪ sphericalZeroSet p := by
  ext z
  simp only [mem_zeroSet_iff, Set.mem_union, mem_isolatedZeroSet_iff, isIsolatedZero_iff,
    mem_sphericalZeroSet_iff]
  constructor
  · intro hz
    by_cases hs : IsSphericalZero p z
    · exact Or.inr hs
    · exact Or.inl ⟨hz, hs⟩
  · exact fun h ↦ h.elim And.left And.left

/-- The isolated zero set and spherical zero set of $p \in \mathbb{H}[X]$ are disjoint. -/
theorem disjoint_isolatedZeroSet_sphericalZeroSet (p : ℍ[ℝ][X]) :
    Disjoint (isolatedZeroSet p) (sphericalZeroSet p) :=
  Set.disjoint_left.mpr fun _ hi hs ↦ (isIsolatedZero_iff.mp hi).2 hs

/-- If `zeroSet p = I ∪ S` is a disjoint union where `I` is finite and `S` is a union of nonreal
conjugacy classes, then `sphericalZeroSet p = S` and `isolatedZeroSet p = I`. -/
theorem sphericalZeroSet_and_isolatedZeroSet_of_zeroSet_eq_union {p : ℍ[ℝ][X]}
    {I S : Set ℍ[ℝ]} (hzero : zeroSet p = I ∪ S) (hdisj : Disjoint I S) (hfin : I.Finite)
    (hS : ∀ z ∈ S, z ∉ Set.range (algebraMap ℝ ℍ[ℝ]) ∧ conjClass z ⊆ S) :
    sphericalZeroSet p = S ∧ isolatedZeroSet p = I := by
  have hsph : sphericalZeroSet p = S := by
    refine Set.Subset.antisymm ?_ ?_
    · intro z hz
      have hz0 : z ∈ I ∪ S := hzero ▸ mem_zeroSet_iff.mpr hz.1
      rcases hz0 with hzI | hzS
      · exfalso
        have hdisj_conj : Disjoint (conjClass z) S :=
          Set.disjoint_left.mpr fun w hwz hwS ↦
            Set.disjoint_left.mp hdisj hzI ((hS w hwS).2 (mem_conjClass_comm.mp hwz))
        have hsub : conjClass z ⊆ I := fun w hw ↦
          (hzero ▸ mem_zeroSet_iff.mpr (hz.2.2 w hw)).resolve_right
            (Set.disjoint_left.mp hdisj_conj hw)
        exact infinite_conjClass_of_not_mem_range_algebraMap hz.2.1 (hfin.subset hsub)
      · exact hzS
    · intro z hzS
      obtain ⟨hnr, hsub⟩ := hS z hzS
      exact ⟨mem_zeroSet_iff.mp (hzero.symm ▸ Or.inr hzS), hnr,
        fun w hw ↦ mem_zeroSet_iff.mp (hzero.symm ▸ Or.inr (hsub hw))⟩
  refine ⟨hsph, ?_⟩
  ext z
  have hpart : z ∈ isolatedZeroSet p ∪ sphericalZeroSet p ↔ z ∈ I ∪ S := by
    rw [← zeroSet_eq_isolatedZeroSet_union_sphericalZeroSet, hzero]
  rw [hsph] at hpart
  exact ⟨fun hz ↦ (hpart.mp (Or.inl hz)).resolve_right fun hzS ↦
      Set.disjoint_left.mp (disjoint_isolatedZeroSet_sphericalZeroSet p) hz (hsph.symm ▸ hzS),
    fun hzI ↦ (hpart.mpr (Or.inl hzI)).resolve_right fun hzS ↦
      Set.disjoint_left.mp hdisj hzI hzS⟩

@[simp, grind =] theorem isSphericalZero_C_mul {c : ℍ[ℝ]} (hc : c ≠ 0) (p : ℍ[ℝ][X]) (z₀ : ℍ[ℝ]) :
    IsSphericalZero (Polynomial.C c * p) z₀ ↔ IsSphericalZero p z₀ := by
  simp [isSphericalZero_iff, hc]

/-- Left-multiplication by a nonzero quaternion preserves `IsIsolatedZero`. -/
theorem isIsolatedZero_C_mul {c : ℍ[ℝ]} (hc : c ≠ 0) (p : ℍ[ℝ][X]) (z₀ : ℍ[ℝ]) :
    IsIsolatedZero (Polynomial.C c * p) z₀ ↔ IsIsolatedZero p z₀ := by simp [hc]

@[simp, grind =] theorem sphericalZeroSet_C_mul {c : ℍ[ℝ]} (hc : c ≠ 0) (p : ℍ[ℝ][X]) :
    sphericalZeroSet (Polynomial.C c * p) = sphericalZeroSet p := by ext; simp [hc]

@[simp, grind =] theorem isolatedZeroSet_C_mul {c : ℍ[ℝ]} (hc : c ≠ 0) (p : ℍ[ℝ][X]) :
    isolatedZeroSet (Polynomial.C c * p) = isolatedZeroSet p := by ext; simp [hc]

/-- Constant-term normalization of a simple quaternionic polynomial $p \in \mathbb{H}[X]$: leaves
$p$ unchanged when $p(0) = 0$ and left-multiplies by $q_0^{-1}$ when $q_0 = p(0) \neq 0$, so that
the normalized constant coefficient is $0$ or $1$. -/
noncomputable def normalizeConst (p : ℍ[ℝ][X]) : ℍ[ℝ][X] :=
  @ite _ (p.coeff 0 = 0) (Classical.propDecidable _) p (Polynomial.C (p.coeff 0)⁻¹ * p)

/-- Defining formula for `normalizeConst`. -/
theorem normalizeConst_def (p : ℍ[ℝ][X]) :
    normalizeConst p =
      @ite _ (p.coeff 0 = 0) (Classical.propDecidable _) p (Polynomial.C (p.coeff 0)⁻¹ * p) := (rfl)

theorem normalizeConst_of_coeff_zero_eq_zero {p : ℍ[ℝ][X]} (h : p.coeff 0 = 0) :
    normalizeConst p = p := by simp [normalizeConst_def, h]

theorem normalizeConst_of_coeff_zero_ne_zero {p : ℍ[ℝ][X]} (h : p.coeff 0 ≠ 0) :
    normalizeConst p = Polynomial.C (p.coeff 0)⁻¹ * p := by simp [normalizeConst_def, h]

/-- Every polynomial $p \in \mathbb{H}[X]$ differs from `normalizeConst p` by left-multiplication
by a nonzero quaternion constant. -/
theorem exists_ne_zero_C_mul_eq_normalizeConst (p : ℍ[ℝ][X]) :
    ∃ c : ℍ[ℝ], c ≠ 0 ∧ Polynomial.C c * p = normalizeConst p := by
  by_cases h0 : p.coeff 0 = 0
  · exact ⟨1, one_ne_zero, by simp [normalizeConst_def, h0]⟩
  · exact ⟨(p.coeff 0)⁻¹, inv_ne_zero h0, by simp [normalizeConst_def, h0]⟩

/-- The constant coefficient of `normalizeConst p` is always $0$ or $1$. -/
theorem coeff_zero_normalizeConst (p : ℍ[ℝ][X]) :
    (normalizeConst p).coeff 0 = 0 ∨ (normalizeConst p).coeff 0 = 1 := by
  by_cases h0 : p.coeff 0 = 0
  · exact Or.inl (by simp [normalizeConst_def, h0])
  · exact Or.inr (by simp [normalizeConst_def, h0])

/-- The constant coefficient of `normalizeConst p` has zero imaginary part. -/
theorem im_coeff_zero_normalizeConst (p : ℍ[ℝ][X]) :
    ((normalizeConst p).coeff 0).im = 0 := by
  rcases coeff_zero_normalizeConst p with h0 | h1
  · simp [h0]
  · simp [h1]

@[simp, grind =] theorem natDegree_normalizeConst (p : ℍ[ℝ][X]) :
    (normalizeConst p).natDegree = p.natDegree := by
  obtain ⟨c, hc, hcp⟩ := exists_ne_zero_C_mul_eq_normalizeConst p
  rw [← hcp, Polynomial.natDegree_C_mul hc]

@[simp, grind =] theorem normalizeConst_eq_zero_iff {p : ℍ[ℝ][X]} :
    normalizeConst p = 0 ↔ p = 0 := by
  obtain ⟨c, hc, hcp⟩ := exists_ne_zero_C_mul_eq_normalizeConst p
  rw [← hcp, mul_eq_zero, Polynomial.C_eq_zero]
  exact or_iff_right hc

@[simp, grind =] theorem normalizeConst_zero : normalizeConst (0 : ℍ[ℝ][X]) = 0 :=
  normalizeConst_eq_zero_iff.mpr rfl

@[simp, grind =] theorem zeroSet_normalizeConst (p : ℍ[ℝ][X]) :
    zeroSet (normalizeConst p) = zeroSet p := by
  obtain ⟨c, hc, hcp⟩ := exists_ne_zero_C_mul_eq_normalizeConst p
  rw [← hcp, zeroSet_C_mul hc]

@[simp, grind =] theorem isSphericalZero_normalizeConst {p : ℍ[ℝ][X]} {z₀ : ℍ[ℝ]} :
    IsSphericalZero (normalizeConst p) z₀ ↔ IsSphericalZero p z₀ := by
  obtain ⟨c, hc, hcp⟩ := exists_ne_zero_C_mul_eq_normalizeConst p
  rw [← hcp, isSphericalZero_C_mul hc]

/-- Constant-term normalization preserves `IsIsolatedZero`. -/
theorem isIsolatedZero_normalizeConst {p : ℍ[ℝ][X]} {z₀ : ℍ[ℝ]} :
    IsIsolatedZero (normalizeConst p) z₀ ↔ IsIsolatedZero p z₀ := by
  obtain ⟨c, hc, hcp⟩ := exists_ne_zero_C_mul_eq_normalizeConst p
  rw [← hcp, isIsolatedZero_C_mul hc]

@[simp, grind =] theorem sphericalZeroSet_normalizeConst (p : ℍ[ℝ][X]) :
    sphericalZeroSet (normalizeConst p) = sphericalZeroSet p := by
  obtain ⟨c, hc, hcp⟩ := exists_ne_zero_C_mul_eq_normalizeConst p
  rw [← hcp, sphericalZeroSet_C_mul hc]

@[simp, grind =] theorem isolatedZeroSet_normalizeConst (p : ℍ[ℝ][X]) :
    isolatedZeroSet (normalizeConst p) = isolatedZeroSet p := by
  obtain ⟨c, hc, hcp⟩ := exists_ne_zero_C_mul_eq_normalizeConst p
  rw [← hcp, isolatedZeroSet_C_mul hc]

/-! ### 3. Matrix representation, matrix polynomial `P(t)`, derived polynomials, and discriminant -/

/-- Explicit $2 \times 2$ complex matrix representation of $q = c_1(q) + c_2(q)\mathbf{j} \in
\mathbb{H}$ in terms of its right complex components `cFst` and `cSnd`. -/
theorem toComplexMatrix_eq_matrix_cFst_cSnd (q : ℍ[ℝ]) :
    toComplexMatrix q = Matrix.of ![![cFst q, cSnd q], ![-star (cSnd q), star (cFst q)]] := by
  rw [toComplexMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

/-- Under `toComplexMatrix`, $z_1 + z_2\mathbf{j}$ maps to
$\begin{pmatrix} z_1 & z_2 \\ -\bar{z}_2 & \bar{z}_1 \end{pmatrix}$. -/
theorem toComplexMatrix_ofComplex_add_mul_quatJ (z₁ z₂ : ℂ) :
    toComplexMatrix (ofComplex z₁ + ofComplex z₂ * quatJ) =
      Matrix.of ![![z₁, z₂], ![-star z₂, star z₁]] := by
  rw [toComplexMatrix_eq_matrix_cFst_cSnd]
  have h1 : cFst (ofComplex z₁ + ofComplex z₂ * quatJ) = z₁ := by apply Complex.ext <;> simp
  have h2 : cSnd (ofComplex z₁ + ofComplex z₂ * quatJ) = z₂ := by apply Complex.ext <;> simp
  rw [h1, h2]

private lemma toComplexMatrix_ofComplex (z : ℂ) :
    toComplexMatrix (ofComplex z) = Matrix.of ![![z, 0], ![0, star z]] := by
  simpa using toComplexMatrix_ofComplex_add_mul_quatJ z 0

private lemma toComplexMatrix_coe_real (r : ℝ) :
    toComplexMatrix (r : ℍ[ℝ]) = (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simpa [Algebra.algebraMap_eq_smul_one] using toComplexMatrix.commutes r

/-- Left evaluation $P_l(Y) = \sum_k q_k^\sigma Y^k$ of a simple quaternionic polynomial
$p \in \mathbb{H}[X]$ at a $2 \times 2$ complex matrix $Y \in M_2(\mathbb{C})$. -/
noncomputable def evalMatrixPoly (p : ℍ[ℝ][X]) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  p.sum fun k q ↦ toComplexMatrix q * Y ^ k

/-- Defining formula for `evalMatrixPoly`. -/
theorem evalMatrixPoly_def (p : ℍ[ℝ][X]) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMatrixPoly p Y = p.sum fun k q ↦ toComplexMatrix q * Y ^ k := (rfl)

/-- The $2 \times 2$ complex matrix polynomial $P(t) = \sum_k q_k^\sigma (t I_2)^k$ associated to
$p \in \mathbb{H}[X]$ at $t \in \mathbb{C}$. -/
noncomputable def matrixPoly (p : ℍ[ℝ][X]) (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  evalMatrixPoly p (t • 1)

/-- Defining formula for `matrixPoly`. -/
theorem matrixPoly_def (p : ℍ[ℝ][X]) (t : ℂ) : matrixPoly p t = evalMatrixPoly p (t • 1) := (rfl)

@[simp, grind =] theorem evalMatrixPoly_zero (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMatrixPoly 0 Y = 0 := by simp [evalMatrixPoly_def]
@[simp, grind =] theorem evalMatrixPoly_monomial (n : ℕ) (q : ℍ[ℝ]) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMatrixPoly (Polynomial.monomial n q) Y = toComplexMatrix q * Y ^ n := by
  simp [evalMatrixPoly_def]
@[simp, grind =] theorem evalMatrixPoly_C (q : ℍ[ℝ]) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMatrixPoly (Polynomial.C q) Y = toComplexMatrix q := by
  rw [← Polynomial.monomial_zero_left, evalMatrixPoly_monomial, pow_zero, mul_one]
@[simp, grind =] theorem evalMatrixPoly_one (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMatrixPoly 1 Y = 1 := by rw [← Polynomial.C_1, evalMatrixPoly_C, map_one]
@[simp, grind =] theorem evalMatrixPoly_X (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMatrixPoly Polynomial.X Y = Y := by
  rw [← Polynomial.monomial_one_one_eq_X, evalMatrixPoly_monomial, map_one, one_mul, pow_one]
@[simp, grind =] theorem evalMatrixPoly_X_pow (n : ℕ) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMatrixPoly (Polynomial.X ^ n) Y = Y ^ n := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, evalMatrixPoly_monomial, map_one, one_mul]
@[simp, grind =] theorem evalMatrixPoly_add (p₁ p₂ : ℍ[ℝ][X]) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMatrixPoly (p₁ + p₂) Y = evalMatrixPoly p₁ Y + evalMatrixPoly p₂ Y :=
  Polynomial.sum_add_index p₁ p₂ _ (fun _ ↦ by simp) fun _ _ _ ↦ by rw [map_add, add_mul]
@[simp, grind =] theorem evalMatrixPoly_neg (p : ℍ[ℝ][X]) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMatrixPoly (-p) Y = -evalMatrixPoly p Y :=
  eq_neg_iff_add_eq_zero.mpr (by rw [← evalMatrixPoly_add, neg_add_cancel, evalMatrixPoly_zero])
@[simp, grind =] theorem evalMatrixPoly_sub (p₁ p₂ : ℍ[ℝ][X]) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMatrixPoly (p₁ - p₂) Y = evalMatrixPoly p₁ Y - evalMatrixPoly p₂ Y := by
  rw [sub_eq_add_neg, evalMatrixPoly_add, evalMatrixPoly_neg, sub_eq_add_neg]

@[simp, grind =] theorem evalMatrixPoly_C_mul (c : ℍ[ℝ]) (p : ℍ[ℝ][X])
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMatrixPoly (Polynomial.C c * p) Y = toComplexMatrix c * evalMatrixPoly p Y := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [mul_add, evalMatrixPoly_add, evalMatrixPoly_add, ih₁, ih₂, mul_add]
  | monomial n q =>
    rw [Polynomial.C_mul_monomial, evalMatrixPoly_monomial, evalMatrixPoly_monomial, map_mul,
      mul_assoc]

@[simp, grind =] theorem evalMatrixPoly_smul (r : ℝ) (p : ℍ[ℝ][X]) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    evalMatrixPoly (r • p) Y = r • evalMatrixPoly p Y := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [smul_add, evalMatrixPoly_add, evalMatrixPoly_add, ih₁, ih₂, smul_add]
  | monomial n q =>
    rw [Polynomial.smul_monomial, evalMatrixPoly_monomial, evalMatrixPoly_monomial, map_smul,
      smul_mul_assoc]

/-- `evalMatrixPoly` intertwines `Quaternion.toComplexMatrix` with polynomial evaluation
on $\mathbb{H}[X]$. -/
@[simp, grind =] theorem evalMatrixPoly_toComplexMatrix (p : ℍ[ℝ][X]) (x : ℍ[ℝ]) :
    evalMatrixPoly p (toComplexMatrix x) = toComplexMatrix (p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [evalMatrixPoly_add, Polynomial.eval_add, map_add, ih₁, ih₂]
  | monomial n q => rw [evalMatrixPoly_monomial, Polynomial.eval_monomial, map_mul, map_pow]

/-- For $x \in \mathbb{H}$, $x^\sigma$ solves $P_l(Y) = 0$ if and only if $p(x) = 0$. -/
@[grind =] theorem evalMatrixPoly_toComplexMatrix_eq_zero_iff {p : ℍ[ℝ][X]} {x : ℍ[ℝ]} :
    evalMatrixPoly p (toComplexMatrix x) = 0 ↔ p.eval x = 0 := by
  rw [evalMatrixPoly_toComplexMatrix, ← map_zero toComplexMatrix, toComplexMatrix_injective.eq_iff]

@[simp, grind =] theorem matrixPoly_zero (t : ℂ) : matrixPoly 0 t = 0 := evalMatrixPoly_zero _
@[simp, grind =] theorem matrixPoly_one (t : ℂ) : matrixPoly 1 t = 1 := evalMatrixPoly_one _
@[simp, grind =] theorem matrixPoly_X (t : ℂ) : matrixPoly Polynomial.X t = t • 1 :=
  evalMatrixPoly_X _
@[simp, grind =] theorem matrixPoly_monomial (n : ℕ) (q : ℍ[ℝ]) (t : ℂ) :
    matrixPoly (Polynomial.monomial n q) t = t ^ n • toComplexMatrix q := by
  rw [matrixPoly_def, evalMatrixPoly_monomial, smul_pow, one_pow, mul_smul_comm, mul_one]
@[simp, grind =] theorem matrixPoly_C (q : ℍ[ℝ]) (t : ℂ) :
    matrixPoly (Polynomial.C q) t = toComplexMatrix q := evalMatrixPoly_C q _
@[simp, grind =] theorem matrixPoly_add (p₁ p₂ : ℍ[ℝ][X]) (t : ℂ) :
    matrixPoly (p₁ + p₂) t = matrixPoly p₁ t + matrixPoly p₂ t := evalMatrixPoly_add p₁ p₂ _
@[simp, grind =] theorem matrixPoly_neg (p : ℍ[ℝ][X]) (t : ℂ) :
    matrixPoly (-p) t = -matrixPoly p t := evalMatrixPoly_neg p _
@[simp, grind =] theorem matrixPoly_sub (p₁ p₂ : ℍ[ℝ][X]) (t : ℂ) :
    matrixPoly (p₁ - p₂) t = matrixPoly p₁ t - matrixPoly p₂ t := evalMatrixPoly_sub p₁ p₂ _
@[simp, grind =] theorem matrixPoly_C_mul (c : ℍ[ℝ]) (p : ℍ[ℝ][X]) (t : ℂ) :
    matrixPoly (Polynomial.C c * p) t = toComplexMatrix c * matrixPoly p t :=
  evalMatrixPoly_C_mul c p _
@[simp, grind =] theorem matrixPoly_smul (r : ℝ) (p : ℍ[ℝ][X]) (t : ℂ) :
    matrixPoly (r • p) t = r • matrixPoly p t := evalMatrixPoly_smul r p _

/-- At any real scalar $t \in \mathbb{R}$, $P(t) = (p(t))^\sigma$. -/
theorem matrixPoly_coe_real (p : ℍ[ℝ][X]) (t : ℝ) :
    matrixPoly p (t : ℂ) = toComplexMatrix (p.eval (t : ℍ[ℝ])) := by
  rw [matrixPoly_def, ← toComplexMatrix_coe_real, evalMatrixPoly_toComplexMatrix]

/-- Coefficient-wise complex conjugation $f \mapsto \bar{f}$ on $\mathbb{C}[X]$, bundled as a ring
endomorphism. -/
noncomputable def conjCoeffPoly : ℂ[X] →+* ℂ[X] := Polynomial.mapRingHom (starRingEnd ℂ)

/-- Defining formula for `conjCoeffPoly`. -/
theorem conjCoeffPoly_def : conjCoeffPoly = Polynomial.mapRingHom (starRingEnd ℂ) := (rfl)

/-- Pointwise formula for `conjCoeffPoly` via `Polynomial.map`. -/
theorem conjCoeffPoly_apply (f : ℂ[X]) : conjCoeffPoly f = f.map (starRingEnd ℂ) := (rfl)

@[simp, grind =] theorem coeff_conjCoeffPoly (f : ℂ[X]) (k : ℕ) :
    (conjCoeffPoly f).coeff k = star (f.coeff k) := by simp [conjCoeffPoly_apply]

@[simp, grind =] theorem conjCoeffPoly_conjCoeffPoly (f : ℂ[X]) :
    conjCoeffPoly (conjCoeffPoly f) = f := by ext; simp

@[simp, grind =] theorem conjCoeffPoly_C (z : ℂ) :
    conjCoeffPoly (Polynomial.C z) = Polynomial.C (star z) := by
  ext k; rcases k with _ | k <;> simp

@[simp, grind =] theorem conjCoeffPoly_X : conjCoeffPoly Polynomial.X = Polynomial.X := by
  ext k; simp [Polynomial.coeff_X]

@[simp, grind =] theorem conjCoeffPoly_monomial (n : ℕ) (z : ℂ) :
    conjCoeffPoly (Polynomial.monomial n z) = Polynomial.monomial n (star z) := by
  ext k; by_cases h : n = k <;> simp [Polynomial.coeff_monomial, h]

/-- Evaluating the coefficient-conjugated polynomial $\bar{f}$ at $z \in \mathbb{C}$ yields
$\overline{f(\bar{z})}$. -/
theorem eval_conjCoeffPoly (f : ℂ[X]) (z : ℂ) :
    (conjCoeffPoly f).eval z = star (f.eval (star z)) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.eval_add, ih₁, ih₂, Polynomial.eval_add, star_add]
  | monomial n c =>
    rw [conjCoeffPoly_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial, star_mul,
      star_pow, star_star, mul_comm]

/-- Evaluating $\bar{f}$ at $\bar{z}$ yields $\overline{f(z)}$. -/
theorem eval_conjCoeffPoly_star (f : ℂ[X]) (z : ℂ) :
    (conjCoeffPoly f).eval (star z) = star (f.eval z) := by
  rw [eval_conjCoeffPoly, star_star]

/-- At any real scalar $t \in \mathbb{R}$, $\bar{f}(t) = \overline{f(t)}$. -/
theorem eval_conjCoeffPoly_coe_real (f : ℂ[X]) (t : ℝ) :
    (conjCoeffPoly f).eval (t : ℂ) = star (f.eval (t : ℂ)) := by
  simpa using eval_conjCoeffPoly f (t : ℂ)

@[simp, grind =] theorem natDegree_conjCoeffPoly (f : ℂ[X]) :
    (conjCoeffPoly f).natDegree = f.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (RingHom.injective (starRingEnd ℂ)) f

@[simp, grind =] theorem conjCoeffPoly_eq_zero_iff {f : ℂ[X]} : conjCoeffPoly f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by rw [← conjCoeffPoly_conjCoeffPoly f, h, map_zero], fun h ↦ by simp [h]⟩

/-- The first derived complex polynomial $f_1(t) = \sum_k c_1(q_k) t^k \in \mathbb{C}[X]$ of a
simple quaternionic polynomial $p = \sum_k q_k X^k \in \mathbb{H}[X]$. -/
noncomputable def derivedFst (p : ℍ[ℝ][X]) : ℂ[X] :=
  p.sum fun k q ↦ Polynomial.monomial k (cFst q)

/-- Defining formula for `derivedFst`. -/
theorem derivedFst_def (p : ℍ[ℝ][X]) :
    derivedFst p = p.sum fun k q ↦ Polynomial.monomial k (cFst q) := (rfl)

/-- The second derived complex polynomial $f_2(t) = \sum_k c_2(q_k) t^k \in \mathbb{C}[X]$ of a
simple quaternionic polynomial $p = \sum_k q_k X^k \in \mathbb{H}[X]$. -/
noncomputable def derivedSnd (p : ℍ[ℝ][X]) : ℂ[X] :=
  p.sum fun k q ↦ Polynomial.monomial k (cSnd q)

/-- Defining formula for `derivedSnd`. -/
theorem derivedSnd_def (p : ℍ[ℝ][X]) :
    derivedSnd p = p.sum fun k q ↦ Polynomial.monomial k (cSnd q) := (rfl)

/-- The third derived polynomial $\bar{f}_1(t) \in \mathbb{C}[X]$, obtained by conjugating the
coefficients of `derivedFst p`. -/
noncomputable def derivedFstConj (p : ℍ[ℝ][X]) : ℂ[X] := conjCoeffPoly (derivedFst p)

/-- Defining formula for `derivedFstConj`. -/
theorem derivedFstConj_def (p : ℍ[ℝ][X]) : derivedFstConj p = conjCoeffPoly (derivedFst p) := (rfl)

/-- The fourth derived polynomial $\bar{f}_2(t) \in \mathbb{C}[X]$, obtained by conjugating the
coefficients of `derivedSnd p`. -/
noncomputable def derivedSndConj (p : ℍ[ℝ][X]) : ℂ[X] := conjCoeffPoly (derivedSnd p)

/-- Defining formula for `derivedSndConj`. -/
theorem derivedSndConj_def (p : ℍ[ℝ][X]) : derivedSndConj p = conjCoeffPoly (derivedSnd p) := (rfl)

private lemma coeff_sum_monomial_eq {R S : Type*} [Semiring R] [Semiring S] (p : R[X])
    (φ : R → S) (hφ : φ 0 = 0) (k : ℕ) :
    (p.sum fun n r ↦ Polynomial.monomial n (φ r)).coeff k = φ (p.coeff k) := by
  rw [Polynomial.coeff_sum, Polynomial.sum_def]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k
      (fun b _ hbk ↦ by simp [Polynomial.coeff_monomial, hbk])
      (fun h ↦ absurd hk h)]
    simp
  · rw [Finset.sum_eq_zero (fun b hb ↦ by
        simp [Polynomial.coeff_monomial, ne_of_mem_of_not_mem hb hk]),
      Polynomial.notMem_support_iff.mp hk, hφ]

@[simp, grind =] theorem coeff_derivedFst (p : ℍ[ℝ][X]) (k : ℕ) :
    (derivedFst p).coeff k = cFst (p.coeff k) :=
  coeff_sum_monomial_eq p cFst cFst_zero k

@[simp, grind =] theorem coeff_derivedSnd (p : ℍ[ℝ][X]) (k : ℕ) :
    (derivedSnd p).coeff k = cSnd (p.coeff k) :=
  coeff_sum_monomial_eq p cSnd cSnd_zero k

@[simp, grind =] theorem coeff_derivedFstConj (p : ℍ[ℝ][X]) (k : ℕ) :
    (derivedFstConj p).coeff k = star (cFst (p.coeff k)) := by
  rw [derivedFstConj_def, coeff_conjCoeffPoly, coeff_derivedFst]

@[simp, grind =] theorem coeff_derivedSndConj (p : ℍ[ℝ][X]) (k : ℕ) :
    (derivedSndConj p).coeff k = star (cSnd (p.coeff k)) := by
  rw [derivedSndConj_def, coeff_conjCoeffPoly, coeff_derivedSnd]

@[simp, grind =] theorem derivedFst_zero : derivedFst 0 = 0 := by ext; simp
@[simp, grind =] theorem derivedSnd_zero : derivedSnd 0 = 0 := by ext; simp
@[simp, grind =] theorem derivedFstConj_zero : derivedFstConj 0 = 0 := by ext; simp
@[simp, grind =] theorem derivedSndConj_zero : derivedSndConj 0 = 0 := by ext; simp
@[simp, grind =] theorem derivedFst_one : derivedFst 1 = 1 := by
  ext k; by_cases h : k = 0 <;> simp [Polynomial.coeff_one, h]
@[simp, grind =] theorem derivedSnd_one : derivedSnd 1 = 0 := by
  ext k; by_cases h : k = 0 <;> simp [Polynomial.coeff_one, h]
@[simp, grind =] theorem derivedFst_C (q : ℍ[ℝ]) :
    derivedFst (Polynomial.C q) = Polynomial.C (cFst q) := by
  ext k; rcases k with _ | k <;> simp
@[simp, grind =] theorem derivedSnd_C (q : ℍ[ℝ]) :
    derivedSnd (Polynomial.C q) = Polynomial.C (cSnd q) := by
  ext k; rcases k with _ | k <;> simp
@[simp, grind =] theorem derivedFst_X : derivedFst Polynomial.X = Polynomial.X := by
  ext k; by_cases h : 1 = k <;> simp [Polynomial.coeff_X, h]
@[simp, grind =] theorem derivedSnd_X : derivedSnd Polynomial.X = 0 := by
  ext k; by_cases h : 1 = k <;> simp [Polynomial.coeff_X, h]
@[simp, grind =] theorem derivedFst_X_pow (n : ℕ) :
    derivedFst (Polynomial.X ^ n) = Polynomial.X ^ n := by
  ext k; by_cases h : k = n <;> simp [h]
@[simp, grind =] theorem derivedSnd_X_pow (n : ℕ) : derivedSnd (Polynomial.X ^ n) = 0 := by
  ext k; by_cases h : k = n <;> simp [h]
@[simp, grind =] theorem derivedFst_monomial (n : ℕ) (q : ℍ[ℝ]) :
    derivedFst (Polynomial.monomial n q) = Polynomial.monomial n (cFst q) := by
  ext k; by_cases h : n = k <;> simp [Polynomial.coeff_monomial, h]
@[simp, grind =] theorem derivedSnd_monomial (n : ℕ) (q : ℍ[ℝ]) :
    derivedSnd (Polynomial.monomial n q) = Polynomial.monomial n (cSnd q) := by
  ext k; by_cases h : n = k <;> simp [Polynomial.coeff_monomial, h]
@[simp, grind =] theorem derivedFst_add (p₁ p₂ : ℍ[ℝ][X]) :
    derivedFst (p₁ + p₂) = derivedFst p₁ + derivedFst p₂ := by ext; simp
@[simp, grind =] theorem derivedSnd_add (p₁ p₂ : ℍ[ℝ][X]) :
    derivedSnd (p₁ + p₂) = derivedSnd p₁ + derivedSnd p₂ := by ext; simp
@[simp, grind =] theorem derivedFst_sub (p₁ p₂ : ℍ[ℝ][X]) :
    derivedFst (p₁ - p₂) = derivedFst p₁ - derivedFst p₂ := by ext; simp
@[simp, grind =] theorem derivedSnd_sub (p₁ p₂ : ℍ[ℝ][X]) :
    derivedSnd (p₁ - p₂) = derivedSnd p₁ - derivedSnd p₂ := by ext; simp
@[simp, grind =] theorem derivedFst_neg (p : ℍ[ℝ][X]) : derivedFst (-p) = -derivedFst p := by
  ext; simp
@[simp, grind =] theorem derivedSnd_neg (p : ℍ[ℝ][X]) : derivedSnd (-p) = -derivedSnd p := by
  ext; simp
@[simp, grind =] theorem derivedFst_smul (r : ℝ) (p : ℍ[ℝ][X]) :
    derivedFst (r • p) = r • derivedFst p := by ext; simp
@[simp, grind =] theorem derivedSnd_smul (r : ℝ) (p : ℍ[ℝ][X]) :
    derivedSnd (r • p) = r • derivedSnd p := by ext; simp
@[simp, grind =] theorem derivedFst_C_coeComplex_mul (z : ℂ) (p : ℍ[ℝ][X]) :
    derivedFst (Polynomial.C (z : ℍ[ℝ]) * p) = Polynomial.C z * derivedFst p := by ext; simp
@[simp, grind =] theorem derivedSnd_C_coeComplex_mul (z : ℂ) (p : ℍ[ℝ][X]) :
    derivedSnd (Polynomial.C (z : ℍ[ℝ]) * p) = Polynomial.C z * derivedSnd p := by ext; simp

/-- Left-multiplication by $z \in \mathbb{C} \subseteq \mathbb{H}$ scales `derivedFst` by $z$. -/
theorem derivedFst_C_ofComplex_mul (z : ℂ) (p : ℍ[ℝ][X]) :
    derivedFst (Polynomial.C (ofComplex z) * p) = Polynomial.C z * derivedFst p := by simp

/-- Left-multiplication by $z \in \mathbb{C} \subseteq \mathbb{H}$ scales `derivedSnd` by $z$. -/
theorem derivedSnd_C_ofComplex_mul (z : ℂ) (p : ℍ[ℝ][X]) :
    derivedSnd (Polynomial.C (ofComplex z) * p) = Polynomial.C z * derivedSnd p := by simp

/-- Left-multiplication formula for `derivedFst` under $c \in \mathbb{H}$. -/
theorem derivedFst_C_mul (c : ℍ[ℝ]) (p : ℍ[ℝ][X]) :
    derivedFst (Polynomial.C c * p) =
      Polynomial.C (cFst c) * derivedFst p - Polynomial.C (cSnd c) * derivedSndConj p := by
  ext; simp

/-- Left-multiplication formula for `derivedSnd` under $c \in \mathbb{H}$. -/
theorem derivedSnd_C_mul (c : ℍ[ℝ]) (p : ℍ[ℝ][X]) :
    derivedSnd (Polynomial.C c * p) =
      Polynomial.C (cFst c) * derivedSnd p + Polynomial.C (cSnd c) * derivedFstConj p := by
  ext; simp

@[simp, grind =] theorem derivedFst_map_ofComplex (f : ℂ[X]) :
    derivedFst (f.map (↑ofComplex : ℂ →+* ℍ[ℝ])) = f := by ext; simp

@[simp, grind =] theorem derivedSnd_map_ofComplex (f : ℂ[X]) :
    derivedSnd (f.map (↑ofComplex : ℂ →+* ℍ[ℝ])) = 0 := by ext; simp

@[simp, grind =] theorem derivedFst_map_algebraMap_real (f : ℝ[X]) :
    derivedFst (f.map (algebraMap ℝ ℍ[ℝ])) = f.map (algebraMap ℝ ℂ) := by ext; simp

@[simp, grind =] theorem derivedSnd_map_algebraMap_real (f : ℝ[X]) :
    derivedSnd (f.map (algebraMap ℝ ℍ[ℝ])) = 0 := by ext; simp

/-- Evaluation formula for $\bar{f}_1(z) = \overline{f_1(\bar{z})}$. -/
theorem eval_derivedFstConj (p : ℍ[ℝ][X]) (z : ℂ) :
    (derivedFstConj p).eval z = star ((derivedFst p).eval (star z)) :=
  eval_conjCoeffPoly (derivedFst p) z

/-- Evaluation formula for $\bar{f}_2(z) = \overline{f_2(\bar{z})}$. -/
theorem eval_derivedSndConj (p : ℍ[ℝ][X]) (z : ℂ) :
    (derivedSndConj p).eval z = star ((derivedSnd p).eval (star z)) :=
  eval_conjCoeffPoly (derivedSnd p) z

/-- Evaluation formula $\bar{f}_1(\bar{z}) = \overline{f_1(z)}$. -/
theorem eval_derivedFstConj_star (p : ℍ[ℝ][X]) (z : ℂ) :
    (derivedFstConj p).eval (star z) = star ((derivedFst p).eval z) :=
  eval_conjCoeffPoly_star (derivedFst p) z

/-- Evaluation formula $\bar{f}_2(\bar{z}) = \overline{f_2(z)}$. -/
theorem eval_derivedSndConj_star (p : ℍ[ℝ][X]) (z : ℂ) :
    (derivedSndConj p).eval (star z) = star ((derivedSnd p).eval z) :=
  eval_conjCoeffPoly_star (derivedSnd p) z

/-- Degree bound $\deg f_1 \leq \deg p$ for `derivedFst`. -/
theorem natDegree_derivedFst_le (p : ℍ[ℝ][X]) : (derivedFst p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_derivedFst, Polynomial.coeff_eq_zero_of_natDegree_lt hk, cFst_zero]

/-- Degree bound $\deg f_2 \leq \deg p$ for `derivedSnd`. -/
theorem natDegree_derivedSnd_le (p : ℍ[ℝ][X]) : (derivedSnd p).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_derivedSnd, Polynomial.coeff_eq_zero_of_natDegree_lt hk, cSnd_zero]

@[simp, grind =] theorem natDegree_derivedFstConj (p : ℍ[ℝ][X]) :
    (derivedFstConj p).natDegree = (derivedFst p).natDegree :=
  natDegree_conjCoeffPoly (derivedFst p)

@[simp, grind =] theorem natDegree_derivedSndConj (p : ℍ[ℝ][X]) :
    (derivedSndConj p).natDegree = (derivedSnd p).natDegree :=
  natDegree_conjCoeffPoly (derivedSnd p)

/-- Right complex polynomial reconstruction: every simple quaternionic polynomial $p \in
\mathbb{H}[X]$ decomposes as $f_1 + f_2 \mathbf{j}$. -/
theorem map_derivedFst_add_map_derivedSnd_mul_C_quatJ (p : ℍ[ℝ][X]) :
    (derivedFst p).map ofComplex.toRingHom +
      (derivedSnd p).map ofComplex.toRingHom * Polynomial.C quatJ = p := by
  ext1; ext1 k
  rw [Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_mul_C, Polynomial.coeff_map,
    coeff_derivedFst, coeff_derivedSnd]
  exact ofComplex_cFst_add_ofComplex_cSnd_mul_quatJ (p.coeff k)

/-- Both derived polynomials `derivedFst p` and `derivedSnd p` vanish if and only if $p = 0$. -/
theorem derivedFst_eq_zero_and_derivedSnd_eq_zero_iff {p : ℍ[ℝ][X]} :
    derivedFst p = 0 ∧ derivedSnd p = 0 ↔ p = 0 := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun hp ↦ by simp [hp]⟩
  rw [← map_derivedFst_add_map_derivedSnd_mul_C_quatJ p, h₁, h₂]; simp

/-- First right complex component of $p(t)$ for real $t \in \mathbb{R}$. -/
theorem cFst_eval_coe_real (p : ℍ[ℝ][X]) (t : ℝ) :
    cFst (p.eval (t : ℍ[ℝ])) = (derivedFst p).eval (t : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.eval_add, cFst_add, ih₁, ih₂, derivedFst_add, Polynomial.eval_add]
  | monomial n q =>
    rw [Polynomial.eval_monomial, derivedFst_monomial, Polynomial.eval_monomial, ← coe_pow,
      mul_coe_eq_smul, cFst_smul, Complex.real_smul, Complex.ofReal_pow, mul_comm]

/-- Second right complex component of $p(t)$ for real $t \in \mathbb{R}$. -/
theorem cSnd_eval_coe_real (p : ℍ[ℝ][X]) (t : ℝ) :
    cSnd (p.eval (t : ℍ[ℝ])) = (derivedSnd p).eval (t : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.eval_add, cSnd_add, ih₁, ih₂, derivedSnd_add, Polynomial.eval_add]
  | monomial n q =>
    rw [Polynomial.eval_monomial, derivedSnd_monomial, Polynomial.eval_monomial, ← coe_pow,
      mul_coe_eq_smul, cSnd_smul, Complex.real_smul, Complex.ofReal_pow, mul_comm]

/-- Real-variable decomposition $p(t) = f_1(t) + f_2(t)\mathbf{j}$ for all $t \in \mathbb{R}$. -/
theorem eval_coe_real_eq_derived (p : ℍ[ℝ][X]) (t : ℝ) :
    p.eval (t : ℍ[ℝ]) =
      ofComplex ((derivedFst p).eval (t : ℂ)) +
        ofComplex ((derivedSnd p).eval (t : ℂ)) * quatJ := by
  rw [← cFst_eval_coe_real, ← cSnd_eval_coe_real, ofComplex_cFst_add_ofComplex_cSnd_mul_quatJ]

/-- A real number $t \in \mathbb{R}$ is a root of $p \in \mathbb{H}[X]$ if and only if $t$ is a
common root of $f_1$ and $f_2$. -/
theorem eval_coe_real_eq_zero_iff_derived {p : ℍ[ℝ][X]} {t : ℝ} :
    p.eval (t : ℍ[ℝ]) = 0 ↔
      (derivedFst p).eval (t : ℂ) = 0 ∧ (derivedSnd p).eval (t : ℂ) = 0 := by
  rw [← cFst_eval_coe_real, ← cSnd_eval_coe_real]
  exact ⟨fun h ↦ by simp [h], fun ⟨h₁, h₂⟩ ↦ ext_cFst_cSnd (by simpa using h₁) (by simpa using h₂)⟩

/-- Explicit $2 \times 2$ entry formula for the matrix polynomial $P(t)$ in terms of the four
derived polynomials $f_1, f_2, \bar{f}_1, \bar{f}_2$ for all $t \in \mathbb{C}$. -/
theorem matrixPoly_eq_derived (p : ℍ[ℝ][X]) (t : ℂ) :
    matrixPoly p t =
      Matrix.of ![![(derivedFst p).eval t, (derivedSnd p).eval t],
        ![-(derivedSndConj p).eval t, (derivedFstConj p).eval t]] := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [matrixPoly_add, ih₁, ih₂]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [derivedFstConj_def, derivedSndConj_def]; ring
  | monomial n q =>
    rw [matrixPoly_monomial, toComplexMatrix_eq_matrix_cFst_cSnd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [derivedFstConj_def, derivedSndConj_def, mul_comm]

/-- When $p(0)$ is real ($\mathrm{Im}(p_0) = 0$), the constant term of `derivedFst p` is
$\mathrm{Re}(p_0)$. -/
theorem coeff_zero_derivedFst_of_im_eq_zero {p : ℍ[ℝ][X]} (h0 : (p.coeff 0).im = 0) :
    (derivedFst p).coeff 0 = ((p.coeff 0).re : ℂ) := by
  have hp0 : p.coeff 0 = ((p.coeff 0).re : ℍ[ℝ]) :=
    mem_range_algebraMap_iff_eq_coe_re.mp (mem_range_algebraMap_iff_im_eq_zero.mpr h0)
  calc (derivedFst p).coeff 0 = cFst (p.coeff 0) := coeff_derivedFst p 0
    _ = cFst ((p.coeff 0).re : ℍ[ℝ]) := congrArg cFst hp0
    _ = ((p.coeff 0).re : ℂ) := cFst_coe _

/-- When $p(0)$ is real ($\mathrm{Im}(p_0) = 0$), the constant term of `derivedSnd p` vanishes. -/
theorem coeff_zero_derivedSnd_of_im_eq_zero {p : ℍ[ℝ][X]} (h0 : (p.coeff 0).im = 0) :
    (derivedSnd p).coeff 0 = 0 := by
  have hp0 : p.coeff 0 = ((p.coeff 0).re : ℍ[ℝ]) :=
    mem_range_algebraMap_iff_eq_coe_re.mp (mem_range_algebraMap_iff_im_eq_zero.mpr h0)
  rw [coeff_derivedSnd, hp0, cSnd_coe]

/-- When $p(0)$ is real ($\mathrm{Im}(p_0) = 0$), `derivedFstConj p` has constant term
$\mathrm{Re}(p_0)$. -/
theorem coeff_zero_derivedFstConj_of_im_eq_zero {p : ℍ[ℝ][X]} (h0 : (p.coeff 0).im = 0) :
    (derivedFstConj p).coeff 0 = ((p.coeff 0).re : ℂ) := by
  rw [derivedFstConj_def, coeff_conjCoeffPoly, coeff_zero_derivedFst_of_im_eq_zero h0,
    Complex.star_def, Complex.conj_ofReal]

/-- When $p(0)$ is real ($\mathrm{Im}(p_0) = 0$), the constant term of `derivedSndConj p`
vanishes. -/
theorem coeff_zero_derivedSndConj_of_im_eq_zero {p : ℍ[ℝ][X]} (h0 : (p.coeff 0).im = 0) :
    (derivedSndConj p).coeff 0 = 0 := by
  rw [derivedSndConj_def, coeff_conjCoeffPoly, coeff_zero_derivedSnd_of_im_eq_zero h0, star_zero]

/-- The complex discriminant polynomial $\tilde{p}(t) = f_1(t)\bar{f}_1(t) + f_2(t)\bar{f}_2(t)
\in \mathbb{C}[X]$ of $p \in \mathbb{H}[X]$. -/
noncomputable def discriminantPoly (p : ℍ[ℝ][X]) : ℂ[X] :=
  derivedFst p * derivedFstConj p + derivedSnd p * derivedSndConj p

/-- Defining formula for `discriminantPoly`. -/
theorem discriminantPoly_def (p : ℍ[ℝ][X]) :
    discriminantPoly p = derivedFst p * derivedFstConj p + derivedSnd p * derivedSndConj p := (rfl)

@[simp, grind =] theorem discriminantPoly_zero : discriminantPoly 0 = 0 := by
  simp [discriminantPoly_def]

@[simp, grind =] theorem eval_discriminantPoly (p : ℍ[ℝ][X]) (t : ℂ) :
    (discriminantPoly p).eval t =
      (derivedFst p).eval t * (derivedFstConj p).eval t +
        (derivedSnd p).eval t * (derivedSndConj p).eval t := by
  simp [discriminantPoly_def]

/-- **Determinant formula for `matrixPoly`**: $\det P(t) = \tilde{p}(t)$ for all
$t \in \mathbb{C}$. -/
@[simp, grind =] theorem det_matrixPoly (p : ℍ[ℝ][X]) (t : ℂ) :
    (matrixPoly p t).det = (discriminantPoly p).eval t := by
  rw [matrixPoly_eq_derived, Matrix.det_fin_two_of, eval_discriminantPoly]; ring

/-- Left-multiplying $p \in \mathbb{H}[X]$ by $c \in \mathbb{H}$ scales `discriminantPoly p` by
$\|c\|^2 = \mathrm{normSq}(c)$. -/
theorem discriminantPoly_C_mul (c : ℍ[ℝ]) (p : ℍ[ℝ][X]) :
    discriminantPoly (Polynomial.C c * p) =
      Polynomial.C ((Quaternion.normSq c : ℝ) : ℂ) * discriminantPoly p := by
  have hc : ((Quaternion.normSq c : ℝ) : ℂ) =
      cFst c * star (cFst c) + cSnd c * star (cSnd c) := by
    rw [normSq_eq_normSq_cFst_add_normSq_cSnd, Complex.ofReal_add, ← Complex.mul_conj,
      ← Complex.mul_conj, Complex.star_def]
  simp only [discriminantPoly_def, derivedFstConj_def, derivedSndConj_def, derivedFst_C_mul,
    derivedSnd_C_mul, map_sub, map_add, map_mul, conjCoeffPoly_C, conjCoeffPoly_conjCoeffPoly, hc]
  ring

/-- The discriminant polynomial $\tilde{p}$ is invariant under coefficient-wise complex conjugation:
$\overline{\tilde{p}} = \tilde{p}$. -/
@[simp, grind =] theorem conjCoeffPoly_discriminantPoly (p : ℍ[ℝ][X]) :
    conjCoeffPoly (discriminantPoly p) = discriminantPoly p := by
  rw [discriminantPoly_def, derivedFstConj_def, derivedSndConj_def, map_add, map_mul, map_mul,
    conjCoeffPoly_conjCoeffPoly, conjCoeffPoly_conjCoeffPoly]
  ring

/-- Every coefficient of `discriminantPoly p` has zero imaginary part. -/
theorem im_coeff_discriminantPoly (p : ℍ[ℝ][X]) (k : ℕ) :
    ((discriminantPoly p).coeff k).im = 0 := by
  have h := congrArg (fun f : ℂ[X] ↦ (f.coeff k).im) (conjCoeffPoly_discriminantPoly p)
  simp only [coeff_conjCoeffPoly, Complex.star_def, Complex.conj_im] at h
  linarith

/-- Conjugacy symmetry $\tilde{p}(\bar{t}) = \overline{\tilde{p}(t)}$ of `discriminantPoly p`. -/
theorem eval_discriminantPoly_star (p : ℍ[ℝ][X]) (t : ℂ) :
    (discriminantPoly p).eval (star t) = star ((discriminantPoly p).eval t) := by
  calc (discriminantPoly p).eval (star t)
      = (conjCoeffPoly (discriminantPoly p)).eval (star t) := by rw [conjCoeffPoly_discriminantPoly]
    _ = star ((discriminantPoly p).eval t) := eval_conjCoeffPoly_star (discriminantPoly p) t

/-- Complex conjugation preserves roots of `discriminantPoly`. -/
@[grind =] theorem eval_discriminantPoly_star_eq_zero_iff {p : ℍ[ℝ][X]} {t : ℂ} :
    (discriminantPoly p).eval (star t) = 0 ↔ (discriminantPoly p).eval t = 0 := by
  rw [eval_discriminantPoly_star, star_eq_zero]

/-- The real discriminant polynomial in $\mathbb{R}[X]$ whose image in $\mathbb{C}[X]$ is
`discriminantPoly p`. -/
noncomputable def realDiscriminantPoly (p : ℍ[ℝ][X]) : ℝ[X] :=
  (discriminantPoly p).sum fun k z ↦ Polynomial.monomial k z.re

/-- Defining formula for `realDiscriminantPoly`. -/
theorem realDiscriminantPoly_def (p : ℍ[ℝ][X]) :
    realDiscriminantPoly p = (discriminantPoly p).sum fun k z ↦ Polynomial.monomial k z.re := (rfl)

@[simp, grind =] theorem coeff_realDiscriminantPoly (p : ℍ[ℝ][X]) (k : ℕ) :
    (realDiscriminantPoly p).coeff k = ((discriminantPoly p).coeff k).re :=
  coeff_sum_monomial_eq (discriminantPoly p) Complex.re Complex.zero_re k

/-- Mapping `realDiscriminantPoly p` along $\mathbb{R} \hookrightarrow \mathbb{C}$
recovers `discriminantPoly p`. -/
@[simp, grind =] theorem map_realDiscriminantPoly (p : ℍ[ℝ][X]) :
    (realDiscriminantPoly p).map (algebraMap ℝ ℂ) = discriminantPoly p := by
  ext k; apply Complex.ext <;> simp [im_coeff_discriminantPoly]

@[simp, grind =] theorem realDiscriminantPoly_zero : realDiscriminantPoly 0 = 0 := by ext; simp

/-- Left-multiplying $p \in \mathbb{H}[X]$ by $c \in \mathbb{H}$ scales `realDiscriminantPoly p`
by $\mathrm{normSq}(c)$. -/
theorem realDiscriminantPoly_C_mul (c : ℍ[ℝ]) (p : ℍ[ℝ][X]) :
    realDiscriminantPoly (Polynomial.C c * p) =
      Polynomial.C (Quaternion.normSq c) * realDiscriminantPoly p := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  simp [discriminantPoly_C_mul]

private lemma coeff_two_mul_eq_mul {n : ℕ} (f g : ℂ[X]) (hf : f.natDegree ≤ n)
    (hg : g.natDegree ≤ n) : (f * g).coeff (2 * n) = f.coeff n * g.coeff n := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (n, n) ?_ fun hnot ↦
    absurd (Finset.mem_antidiagonal.mpr (two_mul n).symm) hnot
  rintro ⟨i, j⟩ hij hne
  have hij' : i + j = 2 * n := Finset.mem_antidiagonal.mp hij
  by_cases hi : n < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi), zero_mul]
  · have hj : n < j := by
      by_contra hle
      exact hne (Prod.ext (by omega) (by omega))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt hj), mul_zero]

/-- The degree-$2n$ coefficient of `discriminantPoly p` equals $\mathrm{normSq}(p_n)$ where
$p_n = \mathrm{leadingCoeff}(p)$ and $n = \mathrm{natDegree}(p)$. -/
theorem coeff_two_mul_natDegree_discriminantPoly (p : ℍ[ℝ][X]) :
    (discriminantPoly p).coeff (2 * p.natDegree) =
      ((Quaternion.normSq p.leadingCoeff : ℝ) : ℂ) := by
  have hf₁ := natDegree_derivedFst_le p
  have hf₂ := natDegree_derivedSnd_le p
  have hf₁c : (derivedFstConj p).natDegree ≤ p.natDegree :=
    (natDegree_derivedFstConj p).trans_le hf₁
  have hf₂c : (derivedSndConj p).natDegree ≤ p.natDegree :=
    (natDegree_derivedSndConj p).trans_le hf₂
  rw [discriminantPoly_def, Polynomial.coeff_add, coeff_two_mul_eq_mul _ _ hf₁ hf₁c,
    coeff_two_mul_eq_mul _ _ hf₂ hf₂c, coeff_derivedFst, coeff_derivedFstConj, coeff_derivedSnd,
    coeff_derivedSndConj, ← Polynomial.leadingCoeff, Complex.star_def, Complex.mul_conj,
    Complex.mul_conj, ← Complex.ofReal_add, ← normSq_eq_normSq_cFst_add_normSq_cSnd]

/-- Upper degree bound $\deg \tilde{p} \leq 2 \deg p$ for `discriminantPoly p`. -/
theorem natDegree_discriminantPoly_le (p : ℍ[ℝ][X]) :
    (discriminantPoly p).natDegree ≤ 2 * p.natDegree := by
  rw [discriminantPoly_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [natDegree_derivedFstConj, two_mul]
    exact add_le_add (natDegree_derivedFst_le p) (natDegree_derivedFst_le p)
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [natDegree_derivedSndConj, two_mul]
    exact add_le_add (natDegree_derivedSnd_le p) (natDegree_derivedSnd_le p)

/-- For every nonzero polynomial $p \in \mathbb{H}[X]$, $\deg \tilde{p} = 2 \deg p$. -/
theorem natDegree_discriminantPoly {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (discriminantPoly p).natDegree = 2 * p.natDegree := by
  refine le_antisymm (natDegree_discriminantPoly_le p) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_two_mul_natDegree_discriminantPoly, ne_eq, Complex.ofReal_eq_zero, normSq_eq_zero,
    Polynomial.leadingCoeff_eq_zero]
  exact hp

/-- For every nonzero polynomial $p \in \mathbb{H}[X]$, `realDiscriminantPoly p` has degree
$2 \deg p$. -/
theorem natDegree_realDiscriminantPoly {p : ℍ[ℝ][X]} (hp : p ≠ 0) :
    (realDiscriminantPoly p).natDegree = 2 * p.natDegree := by
  rw [← natDegree_discriminantPoly hp, ← map_realDiscriminantPoly p,
    Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]

/-- The leading coefficient of `realDiscriminantPoly p` equals $\mathrm{normSq}(p_n)$ for all
$p \in \mathbb{H}[X]$. -/
theorem leadingCoeff_realDiscriminantPoly (p : ℍ[ℝ][X]) :
    (realDiscriminantPoly p).leadingCoeff = Quaternion.normSq p.leadingCoeff := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [Polynomial.leadingCoeff, natDegree_realDiscriminantPoly hp, coeff_realDiscriminantPoly,
      coeff_two_mul_natDegree_discriminantPoly, Complex.ofReal_re]

/-- For every nonzero polynomial $p \in \mathbb{H}[X]$, `discriminantPoly p` is nonzero. -/
theorem discriminantPoly_ne_zero {p : ℍ[ℝ][X]} (hp : p ≠ 0) : discriminantPoly p ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : ℂ[X] ↦ f.coeff (2 * p.natDegree)) h0
  rw [coeff_two_mul_natDegree_discriminantPoly, Polynomial.coeff_zero, Complex.ofReal_eq_zero,
    normSq_eq_zero, Polynomial.leadingCoeff_eq_zero] at hc
  exact hp hc

@[simp, grind =] theorem discriminantPoly_eq_zero_iff {p : ℍ[ℝ][X]} :
    discriminantPoly p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by_contra fun hp ↦ discriminantPoly_ne_zero hp h, fun h ↦ by simp [h]⟩

/-- For every nonzero polynomial $p \in \mathbb{H}[X]$, `realDiscriminantPoly p` is nonzero. -/
theorem realDiscriminantPoly_ne_zero {p : ℍ[ℝ][X]} (hp : p ≠ 0) : realDiscriminantPoly p ≠ 0 :=
  fun h0 ↦ discriminantPoly_ne_zero hp
    (by rw [← map_realDiscriminantPoly p, h0, Polynomial.map_zero])

@[simp, grind =] theorem realDiscriminantPoly_eq_zero_iff {p : ℍ[ℝ][X]} :
    realDiscriminantPoly p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by_contra fun hp ↦ realDiscriminantPoly_ne_zero hp h, fun h ↦ by simp [h]⟩

@[simp, grind =] theorem coe_eval_realDiscriminantPoly (p : ℍ[ℝ][X]) (t : ℝ) :
    (((realDiscriminantPoly p).eval t : ℝ) : ℂ) = (discriminantPoly p).eval (t : ℂ) := by
  rw [← map_realDiscriminantPoly p, Polynomial.eval_map]
  exact (Polynomial.eval₂_hom (algebraMap ℝ ℂ) t).symm

/-- At any real scalar $t \in \mathbb{R}$, $\tilde{p}(t) = |f_1(t)|^2 + |f_2(t)|^2$. -/
theorem eval_realDiscriminantPoly (p : ℍ[ℝ][X]) (t : ℝ) :
    (realDiscriminantPoly p).eval t =
      Complex.normSq ((derivedFst p).eval (t : ℂ)) +
        Complex.normSq ((derivedSnd p).eval (t : ℂ)) := by
  apply Complex.ofReal_injective
  rw [coe_eval_realDiscriminantPoly, eval_discriminantPoly, derivedFstConj_def, derivedSndConj_def,
    eval_conjCoeffPoly_coe_real, eval_conjCoeffPoly_coe_real, Complex.star_def, Complex.mul_conj,
    Complex.mul_conj, Complex.ofReal_add]

/-- At any real scalar $t \in \mathbb{R}$, $\tilde{p}(t) = \mathrm{normSq}(p(t))$. -/
theorem eval_realDiscriminantPoly_eq_normSq_eval (p : ℍ[ℝ][X]) (t : ℝ) :
    (realDiscriminantPoly p).eval t = Quaternion.normSq (p.eval (t : ℍ[ℝ])) := by
  rw [eval_realDiscriminantPoly, ← cFst_eval_coe_real, ← cSnd_eval_coe_real,
    ← normSq_eq_normSq_cFst_add_normSq_cSnd]

/-- Real-axis nonnegativity: $\tilde{p}(t) \geq 0$ for all $t \in \mathbb{R}$. -/
theorem eval_realDiscriminantPoly_nonneg (p : ℍ[ℝ][X]) (t : ℝ) :
    0 ≤ (realDiscriminantPoly p).eval t := by
  rw [eval_realDiscriminantPoly_eq_normSq_eval]; exact normSq_nonneg

/-- A real number $t \in \mathbb{R}$ is a root of `realDiscriminantPoly p` if and only if $t$ is a
root of $p \in \mathbb{H}[X]$. -/
theorem eval_realDiscriminantPoly_eq_zero_iff {p : ℍ[ℝ][X]} {t : ℝ} :
    (realDiscriminantPoly p).eval t = 0 ↔ p.eval (t : ℍ[ℝ]) = 0 := by
  rw [eval_realDiscriminantPoly_eq_normSq_eval, normSq_eq_zero]

/-- A real number $t \in \mathbb{R}$ is a root of `discriminantPoly p` in $\mathbb{C}$ if and only
if $t$ is a root of $p \in \mathbb{H}[X]$. -/
theorem eval_discriminantPoly_coe_real_eq_zero_iff {p : ℍ[ℝ][X]} {t : ℝ} :
    (discriminantPoly p).eval (t : ℂ) = 0 ↔ p.eval (t : ℍ[ℝ]) = 0 := by
  rw [← coe_eval_realDiscriminantPoly, Complex.ofReal_eq_zero,
    eval_realDiscriminantPoly_eq_zero_iff]

/-- A real number $t \in \mathbb{R}$ is a root of `realDiscriminantPoly p` if and only if $t$ is a
common root of the derived polynomials $f_1$ and $f_2$. -/
theorem eval_realDiscriminantPoly_eq_zero_iff_derived {p : ℍ[ℝ][X]} {t : ℝ} :
    (realDiscriminantPoly p).eval t = 0 ↔
      (derivedFst p).eval (t : ℂ) = 0 ∧ (derivedSnd p).eval (t : ℂ) = 0 := by
  rw [eval_realDiscriminantPoly_eq_zero_iff, eval_coe_real_eq_zero_iff_derived]

end Papers.arxiv_1109_2503

end
