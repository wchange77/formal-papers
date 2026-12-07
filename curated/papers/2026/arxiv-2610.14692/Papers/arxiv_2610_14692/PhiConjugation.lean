module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cailing Yao, Bingzhe Hou, "Diagonalization
   of skew-Hermitian dual quaternion matrices and $\phi$-Hermitian dual quaternion matrices",
   arXiv:2610.14692, https://arxiv.org/abs/2610.14692. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14692.Preliminaries
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# $\phi$-Conjugation, $\phi$-Hermitian Matrices, and Complex Subfield Reduction

This module formalizes the definitions, algebraic properties, and quaternionic reductions from
Section 4 of Cailing Yao and Bingzhe Hou, *Diagonalization of skew-Hermitian dual quaternion
matrices and $\phi$-Hermitian dual quaternion matrices* (`arXiv:2610.14692`).

## Main declarations

* `Papers.arxiv_2610_14692.quatToDualQuat`, `Papers.arxiv_2610_14692.phiConj`,
  `Papers.arxiv_2610_14692.phiConjTranspose`, `Papers.arxiv_2610_14692.quatPhiConj`,
  `Papers.arxiv_2610_14692.quatPhiConjTranspose`: $\phi$-conjugation
  $\overline{A}^\phi = \overline{\phi} A \phi$ and $\phi$-conjugate transpose
  $A^{*\phi} = \overline{A^*}^\phi$ (Definition 4.1).
* `Papers.arxiv_2610_14692.IsPhiHermitian`, `Papers.arxiv_2610_14692.IsQuatPhiHermitian`,
  `Papers.arxiv_2610_14692.isPhiHermitian_iff_eq_phiConjTranspose`: $\phi$-Hermitian dual
  quaternion and quaternion matrices (Definition 4.3 and Remark 4.4 ).
* `Papers.arxiv_2610_14692.IsUnitaryPhiCongruent`,
  `Papers.arxiv_2610_14692.isUnitaryPhiCongruent_equivalence`,
  `Papers.arxiv_2610_14692.isUnitaryPhiCongruent_iff_isUnitarySimilar_left_mul`: unitary
  $\phi$-congruence $A \sim_{\phi\text{-}u} B$ (Definition 4.5).
* `Papers.arxiv_2610_14692.isPhiHermitian_iff_mul_skewHermitian`: equivalence between
  $\phi$-Hermitian $A$ and skew-Hermitian $\phi A$ for $\phi \in \mathbb{S}$
  (Lemma 4.8 ).
* `Papers.arxiv_2610_14692.complexSubfieldMatrices`,
  `Papers.arxiv_2610_14692.mem_complexSubfieldMatrices_of_isQuatPhiHermitian`,
  `Papers.arxiv_2610_14692.isHermitian_of_isQuatPhiHermitian`,
  `Papers.arxiv_2610_14692.exists_unitary_complexSubfieldMatrices_phiCongruence`: reduction of
  $\phi$-Hermitian quaternion matrices for $\phi \in \mathbb{S}'$ to Hermitian matrices over the
  complex subfield $\mathbb{C}_{I_\phi}$ (Definition 4.10 and Lemmas 4.11 , 4.12
  , 4.13 ).

## Source correspondence

* `DiagonalizationofskewHermitiandual.tex` (`arXiv:2610.14692`):
  - Definition 4.1: `phiConj`, `phiConjTranspose`, `quatPhiConj`, `quatPhiConjTranspose`.
  - Lemma 4.2: `conjTranspose_phiConj`, `conjTranspose_phiConjTranspose`,
    `phiConj_inv`, `phiConjTranspose_inv`, `phiConj_add`, `phiConjTranspose_add`,
    `phiConj_mul`, `phiConjTranspose_mul`, `phiConj_transpose`, `phiConjTranspose_transpose`,
    `phiConj_phiConj_of_mem_unitPureImag`, `phiConjTranspose_phiConjTranspose_of_mem_unitPureImag`.
  - Definition 4.3: `IsPhiHermitian`, `IsQuatPhiHermitian`, `isPhiHermitian_iff_parts`.
  - Remark 4.4: `isPhiHermitian_iff_eq_phiConjTranspose`,
    `phiConj_eq_neg_conjTranspose_iff`.
  - Definition 4.5: `IsUnitaryPhiCongruent`, `isUnitaryPhiCongruent_equivalence`,
    `isUnitaryPhiCongruent_iff_isUnitarySimilar_left_mul`,
    `isUnitaryPhiCongruent_iff_isUnitarySimilar_right_mul_star`.
  - Lemma 4.8: `isPhiHermitian_iff_mul_skewHermitian`.
  - Definition 4.10: `complexSubfieldMatrices`,
    `mem_complexSubfieldMatrices_iff_star_phi`,
    `mem_complexSubfieldMatrices_iff_conjTranspose`,
    `complexSubfieldMatrices_eq_sq`.
  - Lemma 4.11: `mem_complexSubfieldMatrices_of_isQuatPhiHermitian`.
  - Lemma 4.12: `isHermitian_of_isQuatPhiHermitian`.
  - Lemma 4.13: `exists_unitary_complexSubfieldMatrices_phiCongruence`.

## Formalization Notes

None.
-/

public section

open DualNumber TrivSqZeroExt
open scoped Quaternion Matrix

namespace Papers.arxiv_2610_14692

/-! ### 1. $\phi$-Conjugation and $\phi$-conjugate transpose (Definition 4.1 & Lemma 4.2) -/

section PhiOperations

/-- Canonical embedding of a real quaternion $\phi \in \mathbb{H}$ into
$\mathbb{H}[\mathbb{R}[\varepsilon]]$ with zero infinitesimal part. -/
@[expose] def quatToDualQuat (φ : ℍ[ℝ]) : ℍ[ℝ[ε]] :=
  Quaternion.dualNumberEquiv.symm (φ, 0)

/-- Defining formula for `quatToDualQuat`. -/
theorem quatToDualQuat_def (φ : ℍ[ℝ]) :
    quatToDualQuat φ = Quaternion.dualNumberEquiv.symm (φ, 0) := rfl

@[simp] theorem quatToDualQuat_re (φ : ℍ[ℝ]) : (quatToDualQuat φ).re = inl φ.re := rfl
@[simp] theorem quatToDualQuat_imI (φ : ℍ[ℝ]) : (quatToDualQuat φ).imI = inl φ.imI := rfl
@[simp] theorem quatToDualQuat_imJ (φ : ℍ[ℝ]) : (quatToDualQuat φ).imJ = inl φ.imJ := rfl
@[simp] theorem quatToDualQuat_imK (φ : ℍ[ℝ]) : (quatToDualQuat φ).imK = inl φ.imK := rfl

@[simp] theorem quatToDualQuat_one : quatToDualQuat 1 = 1 := by
  apply Quaternion.dualNumberEquiv.injective; ext <;> simp [quatToDualQuat]

@[simp] theorem quatToDualQuat_neg (φ : ℍ[ℝ]) : quatToDualQuat (-φ) = -quatToDualQuat φ := by
  apply Quaternion.dualNumberEquiv.injective; ext <;> simp [quatToDualQuat]

@[simp] theorem quatToDualQuat_star (φ : ℍ[ℝ]) :
    quatToDualQuat (star φ) = star (quatToDualQuat φ) := by
  apply Quaternion.dualNumberEquiv.injective; ext <;> simp [quatToDualQuat]

@[simp] theorem quatToDualQuat_mul (φ ψ : ℍ[ℝ]) :
    quatToDualQuat (φ * ψ) = quatToDualQuat φ * quatToDualQuat ψ := by
  apply Quaternion.dualNumberEquiv.injective; ext <;> simp [quatToDualQuat]

@[simp] theorem quatDualFst_quatToDualQuat_smul {m n : Type*} (φ : ℍ[ℝ])
    (A : Matrix m n ℍ[ℝ[ε]]) :
    Matrix.quatDualFst (quatToDualQuat φ • A) = φ • Matrix.quatDualFst A := by
  refine Matrix.ext fun i j ↦ ?_
  ext <;> simp [quatToDualQuat]

@[simp] theorem quatDualSnd_quatToDualQuat_smul {m n : Type*} (φ : ℍ[ℝ])
    (A : Matrix m n ℍ[ℝ[ε]]) :
    Matrix.quatDualSnd (quatToDualQuat φ • A) = φ • Matrix.quatDualSnd A := by
  refine Matrix.ext fun i j ↦ ?_
  ext <;> simp [quatToDualQuat]

@[simp] theorem quatDualFst_op_quatToDualQuat_smul {m n : Type*} (φ : ℍ[ℝ])
    (A : Matrix m n ℍ[ℝ[ε]]) :
    Matrix.quatDualFst (MulOpposite.op (quatToDualQuat φ) • A) =
      MulOpposite.op φ • Matrix.quatDualFst A := by
  refine Matrix.ext fun i j ↦ ?_
  ext <;> simp [quatToDualQuat]

@[simp] theorem quatDualSnd_op_quatToDualQuat_smul {m n : Type*} (φ : ℍ[ℝ])
    (A : Matrix m n ℍ[ℝ[ε]]) :
    Matrix.quatDualSnd (MulOpposite.op (quatToDualQuat φ) • A) =
      MulOpposite.op φ • Matrix.quatDualSnd A := by
  refine Matrix.ext fun i j ↦ ?_
  ext <;> simp [quatToDualQuat]

/-- **Definition 4.1 ($\phi$-conjugation on $\mathbb{H}^{m \times n}$)**:
$\overline{A}^\phi = \overline{\phi} A \phi$. -/
@[expose] def quatPhiConj {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) : Matrix m n ℍ[ℝ] :=
  star φ • (MulOpposite.op φ • A)

/-- **Definition 4.1 ($\phi$-transpose on $\mathbb{H}^{m \times n}$)**:
$A^{*\phi} = \overline{A^*}^\phi$. -/
@[expose] def quatPhiConjTranspose {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) :
    Matrix n m ℍ[ℝ] :=
  quatPhiConj φ Aᴴ

/-- **Definition 4.1 ($\phi$-conjugation on $\mathbb{DQ}^{m \times n}$)**:
$\overline{A}^\phi = \overline{\phi} A \phi$. -/
@[expose] def phiConj {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ[ε]]) :
    Matrix m n ℍ[ℝ[ε]] :=
  star (quatToDualQuat φ) • (MulOpposite.op (quatToDualQuat φ) • A)

/-- **Definition 4.1 ($\phi$-transpose on $\mathbb{DQ}^{m \times n}$)**:
$A^{*\phi} = \overline{A^*}^\phi$. -/
@[expose] def phiConjTranspose {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ[ε]]) :
    Matrix n m ℍ[ℝ[ε]] :=
  phiConj φ Aᴴ

/-- Defining equation for `phiConjTranspose`. -/
theorem phiConjTranspose_def {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ[ε]]) :
    phiConjTranspose φ A = phiConj φ Aᴴ := rfl

@[simp] theorem quatPhiConj_apply {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    quatPhiConj φ A i j = star φ * A i j * φ := by
  simp [quatPhiConj, mul_assoc]

@[simp] theorem quatPhiConjTranspose_apply {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ])
    (i : n) (j : m) :
    quatPhiConjTranspose φ A i j = star φ * star (A j i) * φ := by
  simp [quatPhiConjTranspose, mul_assoc]

@[simp] theorem phiConj_apply {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ[ε]]) (i : m) (j : n) :
    phiConj φ A i j = star (quatToDualQuat φ) * A i j * quatToDualQuat φ := by
  simp [phiConj, mul_assoc]

@[simp] theorem phiConjTranspose_apply {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ[ε]])
    (i : n) (j : m) :
    phiConjTranspose φ A i j = star (quatToDualQuat φ) * star (A j i) * quatToDualQuat φ := by
  simp [phiConjTranspose, mul_assoc]

@[simp] theorem quatDualFst_phiConj {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ[ε]]) :
    Matrix.quatDualFst (phiConj φ A) = quatPhiConj φ (Matrix.quatDualFst A) := by
  refine Matrix.ext fun i j ↦ ?_
  ext <;> simp [quatToDualQuat]

@[simp] theorem quatDualSnd_phiConj {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ[ε]]) :
    Matrix.quatDualSnd (phiConj φ A) = quatPhiConj φ (Matrix.quatDualSnd A) := by
  refine Matrix.ext fun i j ↦ ?_
  ext <;> simp [quatToDualQuat]

@[simp] theorem quatDualFst_phiConjTranspose {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ[ε]]) :
    Matrix.quatDualFst (phiConjTranspose φ A) = quatPhiConjTranspose φ (Matrix.quatDualFst A) := by
  simp [phiConjTranspose, quatPhiConjTranspose]

@[simp] theorem quatDualSnd_phiConjTranspose {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ[ε]]) :
    Matrix.quatDualSnd (phiConjTranspose φ A) = quatPhiConjTranspose φ (Matrix.quatDualSnd A) := by
  simp [phiConjTranspose, quatPhiConjTranspose]

@[simp] theorem phiConj_one {n : Type*} [DecidableEq n] {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuatSphere) :
    phiConj φ (1 : Matrix n n ℍ[ℝ[ε]]) = 1 := by
  have hu := (mem_unitQuatSphere_iff_mem_unitary φ).mp hφ
  have hstar : star φ * φ = 1 := Unitary.star_mul_self_of_mem hu
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [phiConj_apply, Matrix.one_apply_eq, mul_one, ← quatToDualQuat_star,
      ← quatToDualQuat_mul, hstar, quatToDualQuat_one]
  · simp [hij]

@[simp] theorem phiConjTranspose_one {n : Type*} [DecidableEq n] {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuatSphere) :
    phiConjTranspose φ (1 : Matrix n n ℍ[ℝ[ε]]) = 1 := by
  rw [phiConjTranspose, Matrix.conjTranspose_one, phiConj_one hφ]

/-- **Lemma 4.2(1)**: $(\overline{A}^\phi)^* = \overline{A^*}^\phi = A^{*\phi}$. -/
theorem conjTranspose_phiConj {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ[ε]]) :
    (phiConj φ A)ᴴ = phiConjTranspose φ A := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.conjTranspose_apply, star_mul, mul_assoc]

/-- **Lemma 4.2(1b)**: $(A^{*\phi})^* = (A^*)^{*\phi}$. -/
theorem conjTranspose_phiConjTranspose {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ[ε]]) :
    (phiConjTranspose φ A)ᴴ = phiConjTranspose φ Aᴴ := by
  rw [phiConjTranspose, conjTranspose_phiConj]

/-- **Lemma 4.2(3)**: $\overline{A + B}^\phi = \overline{A}^\phi + \overline{B}^\phi$
and $(A + B)^{*\phi} = A^{*\phi} + B^{*\phi}$. -/
theorem phiConj_add {m n : Type*} (φ : ℍ[ℝ]) (A B : Matrix m n ℍ[ℝ[ε]]) :
    phiConj φ (A + B) = phiConj φ A + phiConj φ B := by
  refine Matrix.ext fun i j ↦ ?_
  simp [mul_add, add_mul]

theorem phiConjTranspose_add {m n : Type*} (φ : ℍ[ℝ]) (A B : Matrix m n ℍ[ℝ[ε]]) :
    phiConjTranspose φ (A + B) = phiConjTranspose φ A + phiConjTranspose φ B := by
  rw [phiConjTranspose, Matrix.conjTranspose_add, phiConj_add]; rfl

/-- **Lemma 4.2(4)**: For $\phi \in \mathbb{S}^3$,
$\overline{AB}^\phi = \overline{A}^\phi \overline{B}^\phi$ and
$(AB)^{*\phi} = B^{*\phi} A^{*\phi}$. -/
theorem phiConj_mul {m k n : Type*} [Fintype k] {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuatSphere)
    (A : Matrix m k ℍ[ℝ[ε]]) (B : Matrix k n ℍ[ℝ[ε]]) :
    phiConj φ (A * B) = phiConj φ A * phiConj φ B := by
  have hu := (mem_unitQuatSphere_iff_mem_unitary φ).mp hφ
  have hmul_star : φ * star φ = 1 := Unitary.mul_star_self_of_mem hu
  have hmid : quatToDualQuat φ * star (quatToDualQuat φ) = 1 := by
    rw [← quatToDualQuat_star, ← quatToDualQuat_mul, hmul_star, quatToDualQuat_one]
  refine Matrix.ext fun i j ↦ ?_
  simp only [phiConj_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc star (quatToDualQuat φ) * (A i l * B l j) * quatToDualQuat φ
      = star (quatToDualQuat φ) * A i l * (1 * B l j) * quatToDualQuat φ := by
          simp only [one_mul, mul_assoc]
    _ = star (quatToDualQuat φ) * A i l *
          ((quatToDualQuat φ * star (quatToDualQuat φ)) * B l j) * quatToDualQuat φ := by
          rw [hmid]
    _ = (star (quatToDualQuat φ) * A i l * quatToDualQuat φ) *
          (star (quatToDualQuat φ) * B l j * quatToDualQuat φ) := by
          simp only [mul_assoc]

theorem phiConjTranspose_mul {m k n : Type*} [Fintype k] {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuatSphere)
    (A : Matrix m k ℍ[ℝ[ε]]) (B : Matrix k n ℍ[ℝ[ε]]) :
    phiConjTranspose φ (A * B) = phiConjTranspose φ B * phiConjTranspose φ A := by
  rw [phiConjTranspose, Matrix.conjTranspose_mul, phiConj_mul hφ]; rfl

/-- **Lemma 4.2(2)**: If $A$ is invertible, then $\overline{A}^\phi$ is
invertible with inverse $\overline{A^{-1}}^\phi$, and $A^{*\phi}$ is invertible with inverse
$(A^{-1})^{*\phi}$. -/
theorem phiConj_inv {n : Type*} [Fintype n] [DecidableEq n] {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuatSphere) (u : (Matrix n n ℍ[ℝ[ε]])ˣ) :
    phiConj φ (u : Matrix n n ℍ[ℝ[ε]]) *
        phiConj φ ((u⁻¹ : (Matrix n n ℍ[ℝ[ε]])ˣ) : Matrix n n ℍ[ℝ[ε]]) = 1 ∧
      phiConj φ ((u⁻¹ : (Matrix n n ℍ[ℝ[ε]])ˣ) : Matrix n n ℍ[ℝ[ε]]) *
        phiConj φ (u : Matrix n n ℍ[ℝ[ε]]) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← phiConj_mul hφ, Units.mul_inv, phiConj_one hφ]
  · rw [← phiConj_mul hφ, Units.inv_mul, phiConj_one hφ]

theorem phiConjTranspose_inv {n : Type*} [Fintype n] [DecidableEq n] {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitQuatSphere) (u : (Matrix n n ℍ[ℝ[ε]])ˣ) :
    phiConjTranspose φ (u : Matrix n n ℍ[ℝ[ε]]) *
        phiConjTranspose φ ((u⁻¹ : (Matrix n n ℍ[ℝ[ε]])ˣ) : Matrix n n ℍ[ℝ[ε]]) = 1 ∧
      phiConjTranspose φ ((u⁻¹ : (Matrix n n ℍ[ℝ[ε]])ˣ) : Matrix n n ℍ[ℝ[ε]]) *
        phiConjTranspose φ (u : Matrix n n ℍ[ℝ[ε]]) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← phiConjTranspose_mul hφ, Units.inv_mul, phiConjTranspose_one hφ]
  · rw [← phiConjTranspose_mul hφ, Units.mul_inv, phiConjTranspose_one hφ]

/-- **Lemma 4.2(5)**: $\overline{A^T}^\phi = (\overline{A}^\phi)^T =
\overline{A^{*\phi}} = (\overline{A})^{*\phi}$. -/
theorem phiConj_transpose {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ[ε]]) :
    phiConj φ Aᵀ = (phiConj φ A)ᵀ := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.transpose_apply]

theorem phiConj_transpose_eq_map_star_phiConjTranspose {m n : Type*} (φ : ℍ[ℝ])
    (A : Matrix m n ℍ[ℝ[ε]]) :
    phiConj φ Aᵀ = (phiConjTranspose φ A).map star := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.transpose_apply, star_mul, mul_assoc]

theorem phiConj_transpose_eq_phiConjTranspose_map_star {m n : Type*} (φ : ℍ[ℝ])
    (A : Matrix m n ℍ[ℝ[ε]]) :
    phiConj φ Aᵀ = phiConjTranspose φ (A.map star) := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.transpose_apply]

/-- **Lemma 4.2(6)**: $(A^{*\phi})^T = (A^T)^{*\phi} =
\overline{\overline{A}^\phi} = \overline{\overline{A}}^\phi$. -/
theorem phiConjTranspose_transpose {m n : Type*} (φ : ℍ[ℝ]) (A : Matrix m n ℍ[ℝ[ε]]) :
    (phiConjTranspose φ A)ᵀ = phiConjTranspose φ Aᵀ := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.transpose_apply]

theorem phiConjTranspose_transpose_eq_map_star_phiConj {m n : Type*} (φ : ℍ[ℝ])
    (A : Matrix m n ℍ[ℝ[ε]]) :
    (phiConjTranspose φ A)ᵀ = (phiConj φ A).map star := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.transpose_apply, star_mul, mul_assoc]

theorem phiConjTranspose_transpose_eq_phiConj_map_star {m n : Type*} (φ : ℍ[ℝ])
    (A : Matrix m n ℍ[ℝ[ε]]) :
    (phiConjTranspose φ A)ᵀ = phiConj φ (A.map star) := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.transpose_apply]

private theorem mem_unitQuatSphere_of_mem_unitPureImag {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitPureImagQuatSphere) : φ ∈ unitQuatSphere := by
  have hsq : φ * φ = -1 := (mem_unitPureImagQuatSphere_iff_sq_eq_neg_one φ).mp hφ
  have hns : Quaternion.normSq φ = 1 := by
    have h1 := congrArg Quaternion.normSq hsq
    rw [map_mul Quaternion.normSq, Quaternion.normSq_neg, map_one Quaternion.normSq] at h1
    nlinarith [Quaternion.normSq_nonneg (a := φ)]
  rw [mem_unitQuatSphere_iff_mem_unitary, Unitary.mem_iff, Quaternion.star_mul_self,
    Quaternion.self_mul_star, hns, Quaternion.coe_one, and_self]

private theorem star_of_mem_unitPureImag {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitPureImagQuatSphere) : star φ = -φ := by
  have hsq : φ * φ = -1 := (mem_unitPureImagQuatSphere_iff_sq_eq_neg_one φ).mp hφ
  have hu := (mem_unitQuatSphere_iff_mem_unitary φ).mp
    (mem_unitQuatSphere_of_mem_unitPureImag hφ)
  have h1 : star φ * φ = (-φ) * φ := by
    rw [Unitary.star_mul_self_of_mem hu, neg_mul, hsq, neg_neg]
  have hunit : IsUnit φ :=
    ⟨⟨φ, -φ, by rw [mul_neg, hsq, neg_neg], by rw [neg_mul, hsq, neg_neg]⟩, rfl⟩
  exact hunit.mul_right_cancel h1

/-- **Lemma 4.2 (particular case $\phi \in \mathbb{S}$, )**:
When $\phi \in \mathbb{S}$, $\overline{\overline{A}^\phi}^\phi = A = (A^{*\phi})^{*\phi}$
and $\overline{A^{*\phi}}^\phi = (\overline{A}^\phi)^{*\phi} = A^*$. -/
theorem phiConj_phiConj_of_mem_unitPureImag {m n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitPureImagQuatSphere) (A : Matrix m n ℍ[ℝ[ε]]) :
    phiConj φ (phiConj φ A) = A := by
  have hsq : φ * φ = -1 := (mem_unitPureImagQuatSphere_iff_sq_eq_neg_one φ).mp hφ
  have hstar : star φ = -φ := star_of_mem_unitPureImag hφ
  have hsq_dual : quatToDualQuat φ * quatToDualQuat φ = -1 := by
    rw [← quatToDualQuat_mul, hsq, quatToDualQuat_neg, quatToDualQuat_one]
  have hstar_dual : star (quatToDualQuat φ) = -quatToDualQuat φ := by
    rw [← quatToDualQuat_star, hstar, quatToDualQuat_neg]
  have haux : ∀ (ψ : ℍ[ℝ[ε]]), ψ * ψ = -1 → star ψ = -ψ → ∀ (x : ℍ[ℝ[ε]]),
      star ψ * (star ψ * x * ψ) * ψ = x := by
    intro ψ hψ_sq hψ_star x
    calc star ψ * (star ψ * x * ψ) * ψ
        = (-ψ) * ((-ψ) * x * ψ) * ψ := by rw [hψ_star]
      _ = ψ * ((ψ * x) * (ψ * ψ)) := by
          simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = ψ * ((ψ * x) * (-1)) := by rw [hψ_sq]
      _ = -((ψ * ψ) * x) := by simp only [mul_neg, mul_one, mul_assoc]
      _ = x := by rw [hψ_sq, neg_one_mul, neg_neg]
  refine Matrix.ext fun i j ↦ ?_
  simp only [phiConj_apply]
  exact haux (quatToDualQuat φ) hsq_dual hstar_dual (A i j)

theorem phiConjTranspose_phiConjTranspose_of_mem_unitPureImag {n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitPureImagQuatSphere) (A : Matrix n n ℍ[ℝ[ε]]) :
    phiConjTranspose φ (phiConjTranspose φ A) = A := by
  have hconj : (phiConj φ Aᴴ)ᴴ = phiConjTranspose φ Aᴴ := conjTranspose_phiConj φ Aᴴ
  rw [phiConjTranspose, phiConjTranspose, hconj, phiConjTranspose,
    Matrix.conjTranspose_conjTranspose, phiConj_phiConj_of_mem_unitPureImag hφ]

theorem phiConj_phiConjTranspose_of_mem_unitPureImag {m n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitPureImagQuatSphere) (A : Matrix m n ℍ[ℝ[ε]]) :
    phiConj φ (phiConjTranspose φ A) = Aᴴ := by
  rw [phiConjTranspose, phiConj_phiConj_of_mem_unitPureImag hφ]

end PhiOperations

/-! ### 2. $\phi$-Hermitian matrices and unitary $\phi$-congruence (Definitions 4.3, 4.5) -/

section PhiHermitianAndCongruence

/-- **Definition 4.3 ($\phi$-Hermitian dual quaternion matrix)**: $A \in \mathbb{DQ}^{n \times n}$
is $\phi$-Hermitian if $\overline{A}^\phi = A^*$. -/
@[expose] def IsPhiHermitian {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ[ε]]) : Prop :=
  phiConj φ A = Aᴴ

/-- Defining characterization of `IsPhiHermitian`. -/
theorem isPhiHermitian_def {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ[ε]]) :
    IsPhiHermitian φ A ↔ phiConj φ A = Aᴴ := Iff.rfl

/-- **Definition 4.3 ($\phi$-Hermitian quaternion matrix)**: $A \in \mathbb{H}^{n \times n}$
is $\phi$-Hermitian if $\overline{A}^\phi = A^*$. -/
@[expose] def IsQuatPhiHermitian {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ]) : Prop :=
  quatPhiConj φ A = Aᴴ

/-- A dual quaternion matrix $A = A_{st} + A_{\mathcal{I}}\varepsilon$ is $\phi$-Hermitian if and
only if both $A_{st}$ and $A_{\mathcal{I}}$ are $\phi$-Hermitian. -/
theorem isPhiHermitian_iff_parts {n : Type*} (φ : ℍ[ℝ]) (A : Matrix n n ℍ[ℝ[ε]]) :
    IsPhiHermitian φ A ↔
      IsQuatPhiHermitian φ (Matrix.quatDualFst A) ∧
        IsQuatPhiHermitian φ (Matrix.quatDualSnd A) := by
  simp only [IsPhiHermitian, IsQuatPhiHermitian]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← quatDualFst_phiConj, ← Matrix.quatDualFst_conjTranspose, h]
    · rw [← quatDualSnd_phiConj, ← Matrix.quatDualSnd_conjTranspose, h]
  · rintro ⟨h1, h2⟩
    apply Matrix.ext_quatDual
    · rwa [quatDualFst_phiConj, Matrix.quatDualFst_conjTranspose]
    · rwa [quatDualSnd_phiConj, Matrix.quatDualSnd_conjTranspose]

/-- **Remark 4.4 (, part 1)**: For every $\phi \in \mathbb{S}^3$,
$A = A^{*\phi}$ holds if and only if $\overline{A}^\phi = A^*$ (i.e. $A$ is $\phi$-Hermitian). -/
theorem isPhiHermitian_iff_eq_phiConjTranspose {n : Type*} (φ : ℍ[ℝ])
    (A : Matrix n n ℍ[ℝ[ε]]) :
    IsPhiHermitian φ A ↔ A = phiConjTranspose φ A := by
  simp only [IsPhiHermitian]
  constructor
  · intro h
    calc A = Aᴴᴴ := (Matrix.conjTranspose_conjTranspose A).symm
      _ = (phiConj φ A)ᴴ := by rw [h]
      _ = phiConjTranspose φ A := conjTranspose_phiConj φ A
  · intro h
    have hconj : (phiConjTranspose φ A)ᴴ = phiConj φ A := by
      rw [phiConjTranspose, conjTranspose_phiConj, phiConjTranspose,
        Matrix.conjTranspose_conjTranspose]
    calc phiConj φ A = (phiConjTranspose φ A)ᴴ := hconj.symm
      _ = Aᴴ := by rw [← h]

/-- **Remark 4.4 (, part 2)**: For every $\phi \in \mathbb{S}^3$,
$A = -A^{*\phi}$ holds if and only if $\overline{A}^\phi = -A^*$. -/
theorem phiConj_eq_neg_conjTranspose_iff {n : Type*} (φ : ℍ[ℝ])
    (A : Matrix n n ℍ[ℝ[ε]]) :
    phiConj φ A = -Aᴴ ↔ A = -phiConjTranspose φ A := by
  constructor
  · intro h
    calc A = Aᴴᴴ := (Matrix.conjTranspose_conjTranspose A).symm
      _ = -(-Aᴴ)ᴴ := by rw [Matrix.conjTranspose_neg, neg_neg]
      _ = -(phiConj φ A)ᴴ := by rw [h]
      _ = -phiConjTranspose φ A := by rw [conjTranspose_phiConj]
  · intro h
    have hconj : (phiConjTranspose φ A)ᴴ = phiConj φ A := by
      rw [phiConjTranspose, conjTranspose_phiConj, phiConjTranspose,
        Matrix.conjTranspose_conjTranspose]
    calc phiConj φ A = -(-(phiConjTranspose φ A)ᴴ) := by rw [hconj, neg_neg]
      _ = -(-phiConjTranspose φ A)ᴴ := by rw [Matrix.conjTranspose_neg]
      _ = -Aᴴ := by rw [← h]

/-- **Definition 4.5 (Unitary $\phi$-congruence)**: For $\phi \in \mathbb{S}^3$ and
$A, B \in \mathbb{DQ}^{n \times n}$, $A$ is unitarily $\phi$-congruent to $B$
($A \sim_{\phi\text{-}u} B$) if there exists a unitary matrix $U \in \mathbb{DQ}^{n \times n}$
such that $U A U^{*\phi} = B$. -/
def IsUnitaryPhiCongruent {n : Type*} [Fintype n] [DecidableEq n] (φ : ℍ[ℝ])
    (A B : Matrix n n ℍ[ℝ[ε]]) : Prop :=
  ∃ U ∈ unitary (Matrix n n ℍ[ℝ[ε]]), U * A * phiConjTranspose φ U = B

/-- **Definition 4.5 (Equivalence relation)**: For every $\phi \in \mathbb{S}^3$,
unitary $\phi$-congruence $\sim_{\phi\text{-}u}$ is an equivalence relation on
$\mathbb{DQ}^{n \times n}$. -/
theorem isUnitaryPhiCongruent_equivalence {n : Type*} [Fintype n] [DecidableEq n]
    {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuatSphere) :
    Equivalence (IsUnitaryPhiCongruent (n := n) φ) where
  refl A := ⟨1, one_mem _, by rw [one_mul, phiConjTranspose_one hφ, mul_one]⟩
  symm := by
    rintro A B ⟨U, hU, hAB⟩
    have hUH : Uᴴ ∈ unitary (Matrix n n ℍ[ℝ[ε]]) := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem hU
    have hUHU : Uᴴ * U = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mul_self_of_mem hU
    refine ⟨Uᴴ, hUH, ?_⟩
    calc Uᴴ * B * phiConjTranspose φ Uᴴ
        = Uᴴ * (U * A * phiConjTranspose φ U) * phiConjTranspose φ Uᴴ := by rw [hAB]
      _ = (Uᴴ * U) * A * (phiConjTranspose φ U * phiConjTranspose φ Uᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * A * phiConjTranspose φ (Uᴴ * U) := by rw [← phiConjTranspose_mul hφ, hUHU]
      _ = A := by rw [hUHU, phiConjTranspose_one hφ, one_mul, mul_one]
  trans := by
    rintro A B C ⟨U₁, hU₁, hAB⟩ ⟨U₂, hU₂, hBC⟩
    refine ⟨U₂ * U₁, mul_mem hU₂ hU₁, ?_⟩
    calc (U₂ * U₁) * A * phiConjTranspose φ (U₂ * U₁)
        = (U₂ * U₁) * A * (phiConjTranspose φ U₁ * phiConjTranspose φ U₂) := by
          rw [phiConjTranspose_mul hφ]
      _ = U₂ * (U₁ * A * phiConjTranspose φ U₁) * phiConjTranspose φ U₂ := by
          simp only [Matrix.mul_assoc]
      _ = U₂ * B * phiConjTranspose φ U₂ := by rw [hAB]
      _ = C := hBC

/-- **Definition 4.5(2)**: For $\phi \in \mathbb{S}^3$,
$A \sim_{\phi\text{-}u} B \iff A \overline{\phi} \sim_u B \overline{\phi}$. -/
theorem isUnitaryPhiCongruent_iff_isUnitarySimilar_right_mul_star
    {n : Type*} [Fintype n] [DecidableEq n] {φ : ℍ[ℝ]} (hφ : φ ∈ unitQuatSphere)
    (A B : Matrix n n ℍ[ℝ[ε]]) :
    IsUnitaryPhiCongruent φ A B ↔
      Matrix.IsUnitarySimilar
        (MulOpposite.op (star (quatToDualQuat φ)) • A)
        (MulOpposite.op (star (quatToDualQuat φ)) • B) := by
  have hu := (mem_unitQuatSphere_iff_mem_unitary φ).mp hφ
  have h1 : quatToDualQuat φ * star (quatToDualQuat φ) = 1 := by
    rw [← quatToDualQuat_star, ← quatToDualQuat_mul, Unitary.mul_star_self_of_mem hu,
      quatToDualQuat_one]
  have h2 : star (quatToDualQuat φ) * quatToDualQuat φ = 1 := by
    rw [← quatToDualQuat_star, ← quatToDualQuat_mul, Unitary.star_mul_self_of_mem hu,
      quatToDualQuat_one]
  have hrel : ∀ U : Matrix n n ℍ[ℝ[ε]],
      U * (MulOpposite.op (star (quatToDualQuat φ)) • A) * Uᴴ =
        MulOpposite.op (star (quatToDualQuat φ)) • (U * A * phiConjTranspose φ U) := by
    intro U
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.smul_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, phiConjTranspose_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    calc U i l * (A l k * star (quatToDualQuat φ)) * star (U j k)
        = U i l * A l k * star (quatToDualQuat φ) * star (U j k) * 1 := by
            simp only [mul_assoc, mul_one]
      _ = U i l * A l k * star (quatToDualQuat φ) * star (U j k) *
            (quatToDualQuat φ * star (quatToDualQuat φ)) := by rw [h1]
      _ = (U i l * A l k * (star (quatToDualQuat φ) * star (U j k) * quatToDualQuat φ)) *
            star (quatToDualQuat φ) := by simp only [mul_assoc]
  rw [Matrix.isUnitarySimilar_def]
  constructor
  · rintro ⟨U, hU, hAB⟩
    refine ⟨U, hU, ?_⟩
    rw [hrel U, hAB]
  · rintro ⟨U, hU, hAB⟩
    refine ⟨U, hU, ?_⟩
    have h := hrel U
    rw [hAB] at h
    refine Matrix.ext fun i j ↦ ?_
    have hij := congr_fun₂ h i j
    simp only [Matrix.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at hij
    calc (U * A * phiConjTranspose φ U) i j
        = ((U * A * phiConjTranspose φ U) i j * star (quatToDualQuat φ)) * quatToDualQuat φ := by
            rw [mul_assoc ((U * A * phiConjTranspose φ U) i j), h2, mul_one]
      _ = (B i j * star (quatToDualQuat φ)) * quatToDualQuat φ := by rw [hij]
      _ = B i j := by rw [mul_assoc (B i j), h2, mul_one]

/-- **Definition 4.5(1)**: For $\phi \in \mathbb{S}$,
$A \sim_{\phi\text{-}u} B \iff \phi A \sim_u \phi B$. -/
theorem isUnitaryPhiCongruent_iff_isUnitarySimilar_left_mul
    {n : Type*} [Fintype n] [DecidableEq n] {φ : ℍ[ℝ]} (hφ : φ ∈ unitPureImagQuatSphere)
    (A B : Matrix n n ℍ[ℝ[ε]]) :
    IsUnitaryPhiCongruent φ A B ↔
      Matrix.IsUnitarySimilar (quatToDualQuat φ • A) (quatToDualQuat φ • B) := by
  have hφ_sphere : φ ∈ unitQuatSphere := mem_unitQuatSphere_of_mem_unitPureImag hφ
  have hu := (mem_unitQuatSphere_iff_mem_unitary φ).mp hφ_sphere
  have hsq : φ * φ = -1 := (mem_unitPureImagQuatSphere_iff_sq_eq_neg_one φ).mp hφ
  have hstar : star φ = -φ := star_of_mem_unitPureImag hφ
  have hstar_dual : star (quatToDualQuat φ) = -quatToDualQuat φ := by
    rw [← quatToDualQuat_star, hstar, quatToDualQuat_neg]
  have h2 : star (quatToDualQuat φ) * quatToDualQuat φ = 1 := by
    rw [← quatToDualQuat_star, ← quatToDualQuat_mul, Unitary.star_mul_self_of_mem hu,
      quatToDualQuat_one]
  have hconj_unit : ∀ U ∈ unitary (Matrix n n ℍ[ℝ[ε]]),
      phiConj φ U ∈ unitary (Matrix n n ℍ[ℝ[ε]]) := by
    intro U hU
    rw [Unitary.mem_iff] at hU ⊢
    constructor
    · rw [Matrix.star_eq_conjTranspose, conjTranspose_phiConj, phiConjTranspose,
        ← phiConj_mul hφ_sphere, ← Matrix.star_eq_conjTranspose, hU.1, phiConj_one hφ_sphere]
    · rw [Matrix.star_eq_conjTranspose, conjTranspose_phiConj, phiConjTranspose,
        ← phiConj_mul hφ_sphere, ← Matrix.star_eq_conjTranspose, hU.2, phiConj_one hφ_sphere]
  have hrel : ∀ U : Matrix n n ℍ[ℝ[ε]],
      phiConj φ U * (quatToDualQuat φ • A) * (phiConj φ U)ᴴ =
        quatToDualQuat φ • (U * A * phiConjTranspose φ U) := by
    intro U
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, phiConj_apply,
      phiConjTranspose_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hmid1 : quatToDualQuat φ * (quatToDualQuat φ * A l k) = -A l k := by
      rw [← mul_assoc, ← quatToDualQuat_mul, hsq, quatToDualQuat_neg, quatToDualQuat_one,
        neg_one_mul]
    have hmid2 :
        star (quatToDualQuat φ) * U i l * quatToDualQuat φ * (quatToDualQuat φ * A l k) *
          star (star (quatToDualQuat φ) * U j k * quatToDualQuat φ) =
        star (quatToDualQuat φ) * U i l * (-A l k) *
          (star (quatToDualQuat φ) * star (U j k) * quatToDualQuat φ) := by
      have hst : star (star (quatToDualQuat φ) * U j k * quatToDualQuat φ) =
          star (quatToDualQuat φ) * star (U j k) * quatToDualQuat φ := by
        simp only [star_mul, star_star, mul_assoc]
      rw [hst, mul_assoc (star (quatToDualQuat φ) * U i l), hmid1]
    rw [hmid2, hstar_dual]
    simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
  rw [Matrix.isUnitarySimilar_def]
  constructor
  · rintro ⟨U, hU, hAB⟩
    refine ⟨phiConj φ U, hconj_unit U hU, ?_⟩
    rw [hrel U, hAB]
  · rintro ⟨W, hW, hAB⟩
    refine ⟨phiConj φ W, hconj_unit W hW, ?_⟩
    have h := hrel (phiConj φ W)
    rw [phiConj_phiConj_of_mem_unitPureImag hφ W, hAB] at h
    refine Matrix.ext fun i j ↦ ?_
    have hij := congr_fun₂ h i j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    calc (phiConj φ W * A * phiConjTranspose φ (phiConj φ W)) i j
        = star (quatToDualQuat φ) *
            (quatToDualQuat φ * (phiConj φ W * A * phiConjTranspose φ (phiConj φ W)) i j) := by
            rw [← mul_assoc, h2, one_mul]
      _ = star (quatToDualQuat φ) * (quatToDualQuat φ * B i j) := by rw [hij]
      _ = B i j := by rw [← mul_assoc, h2, one_mul]

/-- **Lemma 4.8**: Assume $\phi \in \mathbb{S}$ and $A \in \mathbb{DQ}^{n \times n}$.
Then $A$ is $\phi$-Hermitian if and only if $\phi A$ is skew-Hermitian. -/
theorem isPhiHermitian_iff_mul_skewHermitian {n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ unitPureImagQuatSphere) (A : Matrix n n ℍ[ℝ[ε]]) :
    IsPhiHermitian φ A ↔ (quatToDualQuat φ • A)ᴴ = -(quatToDualQuat φ • A) := by
  have hsq : φ * φ = -1 := (mem_unitPureImagQuatSphere_iff_sq_eq_neg_one φ).mp hφ
  have hstar : star φ = -φ := star_of_mem_unitPureImag hφ
  have hstar_dual : star (quatToDualQuat φ) = -quatToDualQuat φ := by
    rw [← quatToDualQuat_star, hstar, quatToDualQuat_neg]
  have hsq_dual : quatToDualQuat φ * quatToDualQuat φ = -1 := by
    rw [← quatToDualQuat_mul, hsq, quatToDualQuat_neg, quatToDualQuat_one]
  rw [isPhiHermitian_iff_eq_phiConjTranspose]
  constructor
  · intro hA
    refine Matrix.ext fun i j ↦ ?_
    have hij := congr_fun₂ hA i j
    simp only [phiConjTranspose_apply, hstar_dual, neg_mul] at hij
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      star_mul, hstar_dual, mul_neg]
    rw [hij]
    simp only [mul_neg, neg_neg, ← mul_assoc, hsq_dual, neg_one_mul]
    exact (neg_mul _ _).symm
  · intro hskew
    refine Matrix.ext fun i j ↦ ?_
    have hij := congr_fun₂ hskew i j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      star_mul, hstar_dual, mul_neg] at hij
    simp only [phiConjTranspose_apply, hstar_dual]
    calc A i j
        = -(quatToDualQuat φ * quatToDualQuat φ) * A i j := by
            rw [hsq_dual, neg_neg, one_mul]
      _ = quatToDualQuat φ * -(quatToDualQuat φ * A i j) := by
            simp only [neg_mul, mul_neg, mul_assoc]
      _ = quatToDualQuat φ * (-(star (A j i) * quatToDualQuat φ)) := by rw [hij]
      _ = -quatToDualQuat φ * star (A j i) * quatToDualQuat φ := by
            simp only [neg_mul, mul_neg, mul_assoc]

end PhiHermitianAndCongruence

/-! ### 3. Complex subfield matrices $\mathbb{C}_{I_\phi}^{n \times n}$ and $\mathbb{S}'$
reduction -/

section ComplexSubfieldReduction

/-- **Definition 4.10**: For $\phi \in \mathbb{H} \setminus \mathbb{R}$,
$\mathbb{C}_{I_\phi}^{m \times n}$ is the set of $m \times n$ quaternion matrices whose entries
lie in the complex subfield $\mathbb{C}_{I_\phi} = \{a + b I_\phi : a, b \in \mathbb{R}\}$. -/
def complexSubfieldMatrices {m n : Type*} {φ : ℍ[ℝ]} (hφ : φ.im ≠ 0) :
    Set (Matrix m n ℍ[ℝ]) :=
  { A | ∀ i j, A i j ∈ Set.range (Quaternion.complexSubfieldHom φ hφ) }

/-- Entrywise membership characterization for `complexSubfieldMatrices`. -/
theorem mem_complexSubfieldMatrices_iff {m n : Type*} {φ : ℍ[ℝ]} (hφ : φ.im ≠ 0)
    (A : Matrix m n ℍ[ℝ]) :
    A ∈ complexSubfieldMatrices hφ ↔
      ∀ i j, A i j ∈ Set.range (Quaternion.complexSubfieldHom φ hφ) := Iff.rfl

/-- **Definition 4.10(1)**:
$\mathbb{C}_{I_\phi}^{m \times n} = \mathbb{C}_{I_{\overline{\phi}}}^{m \times n}$. -/
theorem mem_complexSubfieldMatrices_iff_star_phi {m n : Type*} {φ : ℍ[ℝ]} (hφ : φ.im ≠ 0)
    (A : Matrix m n ℍ[ℝ]) :
    A ∈ complexSubfieldMatrices hφ ↔
      A ∈ complexSubfieldMatrices (show (star φ).im ≠ 0 by simpa using hφ) := by
  have hrange := Quaternion.range_complexSubfieldHom_star hφ
  simp only [complexSubfieldMatrices, Set.mem_ofPred_eq, hrange]

/-- **Definition 4.10(2)**: $B \in \mathbb{C}_{I_\phi}^{m \times n}$ if and only if
$B^* \in \mathbb{C}_{I_\phi}^{n \times m}$. -/
theorem mem_complexSubfieldMatrices_iff_conjTranspose {m n : Type*} {φ : ℍ[ℝ]} (hφ : φ.im ≠ 0)
    (B : Matrix m n ℍ[ℝ]) :
    B ∈ complexSubfieldMatrices hφ ↔ Bᴴ ∈ complexSubfieldMatrices hφ := by
  have hstar : ∀ q ∈ Set.range (Quaternion.complexSubfieldHom φ hφ),
      star q ∈ Set.range (Quaternion.complexSubfieldHom φ hφ) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨star z, map_star (Quaternion.complexSubfieldHom φ hφ) z⟩
  constructor
  · intro hB i j
    simpa [Matrix.conjTranspose_apply] using hstar (B j i) (hB j i)
  · intro hBH i j
    have h1 := hstar (Bᴴ j i) (hBH j i)
    simpa [Matrix.conjTranspose_apply] using h1

/-- **Definition 4.10 ($\phi \in \mathbb{S}'$)**: For $\phi \in \mathbb{S}'$,
$\mathbb{C}_{I_{\phi^2}}^{m \times n} = \mathbb{C}_{I_\phi}^{m \times n}$. -/
theorem complexSubfieldMatrices_eq_sq {m n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ nonrealNonpureUnitQuatSphere) :
    (complexSubfieldMatrices (m := m) (n := n)
        (Quaternion.im_sq_ne_zero
          ((mem_nonrealNonpureUnitQuatSphere_iff φ).mp hφ).2.1
          ((mem_nonrealNonpureUnitQuatSphere_iff φ).mp hφ).2.2)) =
      complexSubfieldMatrices (m := m) (n := n)
        ((mem_nonrealNonpureUnitQuatSphere_iff φ).mp hφ).2.2 := by
  have hφ' := (mem_nonrealNonpureUnitQuatSphere_iff φ).mp hφ
  have hrange := Quaternion.range_complexSubfieldHom_sq hφ'.2.1 hφ'.2.2
  ext A
  simp only [complexSubfieldMatrices, Set.mem_ofPred_eq, hrange]

/-- If `q` commutes with `ψ` and `ψ.im ≠ 0`, then `q` commutes with `Quaternion.unitImagDir ψ`. -/
private theorem commute_unitImagDir_of_commute {ψ : ℍ[ℝ]} (hψ : ψ.im ≠ 0) {q : ℍ[ℝ]}
    (hcomm : Commute q ψ) : Commute q (Quaternion.unitImagDir ψ) := by
  obtain ⟨z, hz⟩ := Quaternion.mem_range_complexSubfieldHom_self ψ hψ
  have hz_eq : (z.re : ℍ[ℝ]) + z.im • Quaternion.unitImagDir ψ = ψ := by
    rwa [← Quaternion.complexSubfieldHom_apply]
  have hzim : z.im ≠ 0 := by
    intro h0
    apply hψ
    have hψ_re : ψ = (z.re : ℍ[ℝ]) := by
      rw [← hz_eq, h0, zero_smul, add_zero]
    rw [hψ_re]
    ext <;> simp
  have hcomm_im : Commute q (z.im • Quaternion.unitImagDir ψ) := by
    have hsub : z.im • Quaternion.unitImagDir ψ = ψ - (z.re : ℍ[ℝ]) :=
      eq_sub_of_add_eq' hz_eq
    rw [hsub]
    exact hcomm.sub_right (Quaternion.coe_commute z.re q).symm
  rw [commute_iff_eq] at hcomm_im ⊢
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at hcomm_im
  exact smul_right_injective ℍ[ℝ] hzim hcomm_im

/-- **Lemma 4.11**: Let $\phi \in \mathbb{S}'$ and $A \in \mathbb{H}^{n \times n}$.
If $A$ is $\phi$-Hermitian, then $A \in \mathbb{C}_{I_\phi}^{n \times n}$. -/
theorem mem_complexSubfieldMatrices_of_isQuatPhiHermitian {n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ nonrealNonpureUnitQuatSphere) {A : Matrix n n ℍ[ℝ]} (hA : IsQuatPhiHermitian φ A) :
    A ∈ complexSubfieldMatrices ((mem_nonrealNonpureUnitQuatSphere_iff φ).mp hφ).2.2 := by
  have hφ' := (mem_nonrealNonpureUnitQuatSphere_iff φ).mp hφ
  have hu := (mem_unitQuatSphere_iff_mem_unitary φ).mp hφ'.1
  have h1 : φ * star φ = 1 := Unitary.mul_star_self_of_mem hu
  have hcomm_sq : ∀ i j, Commute (A i j) (φ ^ 2) := by
    intro i j
    have hij := congr_fun₂ hA i j
    have hji := congr_fun₂ hA j i
    simp only [quatPhiConj_apply, Matrix.conjTranspose_apply] at hij hji
    have hji_star : star φ * star (A j i) * φ = A i j := by
      have h := congrArg star hji
      simpa only [star_mul, star_star, mul_assoc] using h
    have hsq_eq : star φ * (star φ * A i j * φ) * φ = A i j := by
      rw [hij, hji_star]
    rw [commute_iff_eq, pow_two]
    calc A i j * (φ * φ)
        = (1 * A i j) * (φ * φ) := by rw [one_mul]
      _ = ((φ * star φ) * A i j) * (φ * φ) := by rw [h1]
      _ = φ * 1 * (star φ * A i j * φ) * φ := by simp only [mul_one, mul_assoc]
      _ = φ * (φ * star φ) * (star φ * A i j * φ) * φ := by rw [h1]
      _ = (φ * φ) * (star φ * (star φ * A i j * φ) * φ) := by simp only [mul_assoc]
      _ = φ * φ * A i j := by rw [hsq_eq]
  intro i j
  rw [← Quaternion.range_complexSubfieldHom_sq hφ'.2.1 hφ'.2.2,
    Quaternion.mem_range_complexSubfieldHom_iff_commute]
  exact commute_unitImagDir_of_commute (Quaternion.im_sq_ne_zero hφ'.2.1 hφ'.2.2) (hcomm_sq i j)

/-- **Lemma 4.12**: Let $\phi \in \mathbb{S}'$ and $A \in \mathbb{H}^{n \times n}$.
If $A$ is $\phi$-Hermitian, then $A$ is Hermitian ($A^* = A$). -/
theorem isHermitian_of_isQuatPhiHermitian {n : Type*} {φ : ℍ[ℝ]}
    (hφ : φ ∈ nonrealNonpureUnitQuatSphere) {A : Matrix n n ℍ[ℝ]} (hA : IsQuatPhiHermitian φ A) :
    A.IsHermitian := by
  have hφ' := (mem_nonrealNonpureUnitQuatSphere_iff φ).mp hφ
  have hu := (mem_unitQuatSphere_iff_mem_unitary φ).mp hφ'.1
  have h2 : star φ * φ = 1 := Unitary.star_mul_self_of_mem hu
  have hmem := mem_complexSubfieldMatrices_of_isQuatPhiHermitian hφ hA
  have hphi_mem : φ ∈ Set.range (Quaternion.complexSubfieldHom φ hφ'.2.2) :=
    Quaternion.mem_range_complexSubfieldHom_self φ hφ'.2.2
  refine Matrix.ext fun i j ↦ ?_
  have hij := congr_fun₂ hA i j
  simp only [quatPhiConj_apply, Matrix.conjTranspose_apply] at hij
  obtain ⟨zA, hzA⟩ := hmem i j
  obtain ⟨zφ, hzφ⟩ := hphi_mem
  have hcomm : A i j * φ = φ * A i j := by
    have h1 : Quaternion.complexSubfieldHom φ hφ'.2.2 zA *
        Quaternion.complexSubfieldHom φ hφ'.2.2 zφ =
        Quaternion.complexSubfieldHom φ hφ'.2.2 zφ *
        Quaternion.complexSubfieldHom φ hφ'.2.2 zA := by
      rw [← map_mul, ← map_mul, mul_comm]
    rwa [hzA, hzφ] at h1
  calc star (A j i) = star φ * A i j * φ := hij.symm
    _ = star φ * (φ * A i j) := by rw [mul_assoc, hcomm]
    _ = (star φ * φ) * A i j := by rw [← mul_assoc]
    _ = A i j := by rw [h2, one_mul]

/-- **Lemma 4.13**: Let $\phi \in \mathbb{S}'$ and $A \in \mathbb{H}^{n \times n}$.
If $A$ is $\phi$-Hermitian, then there exists a unitary matrix
$U \in \mathbb{C}_{I_\phi}^{n \times n}$ and a real diagonal matrix $\Delta$ such that
$\Delta = U A U^{*\phi}$. -/
theorem exists_unitary_complexSubfieldMatrices_phiCongruence {n : Type*} [Fintype n] [DecidableEq n]
    {φ : ℍ[ℝ]} (hφ : φ ∈ nonrealNonpureUnitQuatSphere) {A : Matrix n n ℍ[ℝ]}
    (hA : IsQuatPhiHermitian φ A) :
    ∃ (U : Matrix n n ℍ[ℝ]) (d : n → ℝ),
      U ∈ complexSubfieldMatrices ((mem_nonrealNonpureUnitQuatSphere_iff φ).mp hφ).2.2 ∧
      U ∈ unitary (Matrix n n ℍ[ℝ]) ∧
      U * A * quatPhiConjTranspose φ U = Matrix.diagonal (fun i ↦ (d i : ℍ[ℝ])) := by
  have hφ' := (mem_nonrealNonpureUnitQuatSphere_iff φ).mp hφ
  have hu := (mem_unitQuatSphere_iff_mem_unitary φ).mp hφ'.1
  have h2 : star φ * φ = 1 := Unitary.star_mul_self_of_mem hu
  have hmem := mem_complexSubfieldMatrices_of_isQuatPhiHermitian hφ hA
  have hH := isHermitian_of_isQuatPhiHermitian hφ hA
  let f := Quaternion.complexSubfieldHom φ hφ'.2.2
  have hf_inj : Function.Injective f := Quaternion.complexSubfieldHom_injective φ hφ'.2.2
  let C : Matrix n n ℂ := Matrix.of fun i j ↦ Classical.choose (hmem i j)
  have hCA : C.map f = A := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, C, Matrix.of_apply]
    exact Classical.choose_spec (hmem i j)
  have hCH : C.IsHermitian := by
    refine Matrix.ext fun i j ↦ ?_
    apply hf_inj
    have hij := congr_fun₂ hH.eq i j
    rw [← hCA] at hij
    simpa only [Matrix.conjTranspose_apply, Matrix.map_apply, map_star] using hij
  let V := Matrix.IsHermitian.eigenvectorUnitary hCH
  let d : n → ℝ := Matrix.IsHermitian.eigenvalues hCH
  have hV_unit := V.2
  rw [Unitary.mem_iff] at hV_unit
  have hd : (V : Matrix n n ℂ)ᴴ * C * (V : Matrix n n ℂ) =
      Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    have hspec := Matrix.IsHermitian.spectral_theorem hCH
    have hV_mul : (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using hV_unit.1
    calc (V : Matrix n n ℂ)ᴴ * C * (V : Matrix n n ℂ)
        = (V : Matrix n n ℂ)ᴴ * ((V : Matrix n n ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ d) * (V : Matrix n n ℂ)ᴴ) *
            (V : Matrix n n ℂ) := by
          conv_lhs => rw [hspec]
          simp [V, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
      _ = ((V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)) *
            Matrix.diagonal (RCLike.ofReal ∘ d) *
            ((V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
          rw [hV_mul, Matrix.one_mul, Matrix.mul_one]
          rfl
  let U : Matrix n n ℍ[ℝ] := (V : Matrix n n ℂ)ᴴ.map f
  have hU_mem : U ∈ complexSubfieldMatrices hφ'.2.2 := fun i j ↦ ⟨(V : Matrix n n ℂ)ᴴ i j, rfl⟩
  have hU_star : Uᴴ = (V : Matrix n n ℂ).map f := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [U, Matrix.conjTranspose_apply, Matrix.map_apply, ← map_star, star_star]
  have hmap_mul : ∀ X Y : Matrix n n ℂ, (X * Y).map f = X.map f * Y.map f := by
    intro X Y
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have hmap_one : (1 : Matrix n n ℂ).map f = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [Matrix.map_apply]
    · simp [Matrix.map_apply, hij]
  have hU_unit : U ∈ unitary (Matrix n n ℍ[ℝ]) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hU_star]
    refine ⟨?_, ?_⟩
    · rw [← hmap_mul, ← Matrix.star_eq_conjTranspose, hV_unit.2, hmap_one]
    · rw [← hmap_mul, ← Matrix.star_eq_conjTranspose, hV_unit.1, hmap_one]
  have hU_phi : quatPhiConjTranspose φ U = Uᴴ := by
    refine Matrix.ext fun i j ↦ ?_
    obtain ⟨z, hz⟩ := (mem_complexSubfieldMatrices_iff_conjTranspose hφ'.2.2 U).mp hU_mem i j
    obtain ⟨zφ, hzφ⟩ := Quaternion.mem_range_complexSubfieldHom_self φ hφ'.2.2
    have hcomm : Uᴴ i j * φ = φ * Uᴴ i j := by
      have h1 : f z * f zφ = f zφ * f z := by rw [← map_mul, ← map_mul, mul_comm]
      rwa [hz, hzφ] at h1
    simp only [quatPhiConjTranspose_apply, Matrix.conjTranspose_apply] at hcomm ⊢
    calc star φ * star (U j i) * φ
        = star φ * (star (U j i) * φ) := by rw [mul_assoc]
      _ = star φ * (φ * star (U j i)) := by rw [hcomm]
      _ = (star φ * φ) * star (U j i) := by rw [← mul_assoc]
      _ = star (U j i) := by rw [h2, one_mul]
  refine ⟨U, d, hU_mem, hU_unit, ?_⟩
  rw [hU_phi, hU_star, ← hCA, ← hmap_mul, ← hmap_mul, hd]
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.map_apply, Matrix.diagonal_apply_eq]
    dsimp only [f]
    exact Quaternion.complexSubfieldHom_coe φ hφ'.2.2 (d i)
  · simp [Matrix.map_apply, hij]

end ComplexSubfieldReduction

end Papers.arxiv_2610_14692
