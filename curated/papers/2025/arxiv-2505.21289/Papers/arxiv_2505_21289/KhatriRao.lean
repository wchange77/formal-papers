module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nurbek Tastan, Stefanos Laskaridis, Martin
   Takac, Karthik Nandakumar, Samuel Horvath, "LoFT: Low-Rank Adaptation That Behaves Like Full
   Fine-Tuning", arXiv:2505.21289 (v1), https://arxiv.org/abs/2505.21289. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Face-Splitting Product and Slyusar–Khatri–Rao Identities (Section 2.3)

This module formalizes the row-wise Khatri–Rao (face-splitting) product and the two Slyusar (1999)
mixed-product identities used in Section 2.3 (eq. `eq:kronecker`, Remarks 4–5) of Tastan et al.,
*"LoFT: Low-Rank Adaptation That Behaves Like Full Fine-Tuning"* (`arXiv:2505.21289v1`), built on
the canonical column-wise Khatri–Rao product `Matrix.khatriRao` and Kronecker mixed-product law
`Matrix.kronecker_mul_khatriRao`.

## Main declarations

- `Papers.«arxiv-2505.21289».faceSplit`: the face-splitting (transposed Khatri–Rao) product
  `A • B = (Aᵀ.khatriRao Bᵀ)ᵀ` of matrices `A : Matrix m r₁ R` and `B : Matrix m r₂ R` sharing the
  row index type `m`, together with its algebraic API (`faceSplit_def`, `faceSplit_apply`,
  `transpose_faceSplit`, `faceSplit_transpose`, zero/add/neg/sub/smul laws).
- `Papers.«arxiv-2505.21289».faceSplit_mul_kronecker`: Slyusar (1999) Identity 1,
  `faceSplit A B * (C ⊗ₖ D) = faceSplit (A * C) (B * D)`.
- `Papers.«arxiv-2505.21289».hadamard_mul_eq_faceSplit_mul_khatriRao`: Slyusar (1999) Identity 2,
  `(A * B) ⊙ (C * D) = faceSplit A C * B.khatriRao D`, with the LoFT transpose specializations
  `hadamard_mul_transpose_eq_faceSplit_mul_khatriRao_transpose` and `hadamard_mul_transpose_self`.
- `Papers.«arxiv-2505.21289».weighted_kronecker_add_faceSplit_mul_khatriRao` and
  `Papers.«arxiv-2505.21289».sum_smul_faceSplit_mul_kronecker`,
  `Papers.«arxiv-2505.21289».sum_smul_faceSplit_mul_khatriRao`: second-moment recalibration and
  reconstruction identities for calibrated LoFT second moments.
- `Papers.«arxiv-2505.21289».slyusar_identity_one_fin_two`,
  `Papers.«arxiv-2505.21289».slyusar_identity_two_fin_two`, and
  `Papers.«arxiv-2505.21289».khatriRao_transpose_ne_khatriRao_fin_two`: concrete `2 × 2` real
  verifications and a `2 × 2` invertible counterexample witnessing the transpose discrepancy
  `V.khatriRao V` versus `Vᵀ.khatriRao Vᵀ` in Remarks 4–5 and Algorithm 1.
-/

@[expose] public section

namespace Papers.arxiv_2505_21289

open scoped Matrix Kronecker

/-! ### 1. The face-splitting (transposed Khatri–Rao) product -/

section FaceSplit

/-- The **face-splitting (row-wise / transposed Khatri–Rao) product** `A • B : Matrix m (r₁ × r₂) R`
of two matrices `A : Matrix m r₁ R` and `B : Matrix m r₂ R` sharing the row index type `m`, defined
via `Matrix.khatriRao` as `(Aᵀ.khatriRao Bᵀ)ᵀ`. -/
def faceSplit {m r₁ r₂ R : Type*} [Mul R] (A : Matrix m r₁ R) (B : Matrix m r₂ R) :
    Matrix m (r₁ × r₂) R :=
  (Aᵀ.khatriRao Bᵀ)ᵀ

/-- Definitional expansion of `faceSplit`. -/
theorem faceSplit_def {m r₁ r₂ R : Type*} [Mul R] (A : Matrix m r₁ R) (B : Matrix m r₂ R) :
    faceSplit A B = (Aᵀ.khatriRao Bᵀ)ᵀ :=
  rfl

/-- Entrywise evaluation of `faceSplit`. -/
@[simp, grind =]
theorem faceSplit_apply {m r₁ r₂ R : Type*} [Mul R] (A : Matrix m r₁ R) (B : Matrix m r₂ R)
    (i : m) (p : r₁ × r₂) :
    faceSplit A B i p = A i p.1 * B i p.2 :=
  rfl

/-- Transposing `faceSplit A B` recovers the column-wise Khatri–Rao product `Aᵀ.khatriRao Bᵀ`. -/
@[simp]
theorem transpose_faceSplit {m r₁ r₂ R : Type*} [Mul R] (A : Matrix m r₁ R) (B : Matrix m r₂ R) :
    (faceSplit A B)ᵀ = Aᵀ.khatriRao Bᵀ :=
  rfl

/-- Applying `faceSplit` to transposed matrices yields the transpose of `Matrix.khatriRao`. -/
theorem faceSplit_transpose {m r₁ r₂ R : Type*} [Mul R] (A : Matrix r₁ m R) (B : Matrix r₂ m R) :
    faceSplit Aᵀ Bᵀ = (A.khatriRao B)ᵀ :=
  rfl

/-- Zero on the left annihilates `faceSplit`. -/
@[simp, grind =]
theorem faceSplit_zero_left {m r₁ r₂ R : Type*} [MulZeroClass R] (B : Matrix m r₂ R) :
    faceSplit (0 : Matrix m r₁ R) B = 0 := by
  ext i p
  simp

/-- Zero on the right annihilates `faceSplit`. -/
@[simp, grind =]
theorem faceSplit_zero_right {m r₁ r₂ R : Type*} [MulZeroClass R] (A : Matrix m r₁ R) :
    faceSplit A (0 : Matrix m r₂ R) = 0 := by
  ext i p
  simp

/-- Left additivity of `faceSplit`. -/
theorem faceSplit_add_left {m r₁ r₂ R : Type*} [Distrib R]
    (A₁ A₂ : Matrix m r₁ R) (B : Matrix m r₂ R) :
    faceSplit (A₁ + A₂) B = faceSplit A₁ B + faceSplit A₂ B := by
  ext i p
  simp [add_mul]

/-- Right additivity of `faceSplit`. -/
theorem faceSplit_add_right {m r₁ r₂ R : Type*} [Distrib R]
    (A : Matrix m r₁ R) (B₁ B₂ : Matrix m r₂ R) :
    faceSplit A (B₁ + B₂) = faceSplit A B₁ + faceSplit A B₂ := by
  ext i p
  simp [mul_add]

/-- Left negation of `faceSplit`. -/
theorem faceSplit_neg_left {m r₁ r₂ R : Type*} [Mul R] [HasDistribNeg R]
    (A : Matrix m r₁ R) (B : Matrix m r₂ R) :
    faceSplit (-A) B = -faceSplit A B := by
  ext i p
  simp [neg_mul]

/-- Right negation of `faceSplit`. -/
theorem faceSplit_neg_right {m r₁ r₂ R : Type*} [Mul R] [HasDistribNeg R]
    (A : Matrix m r₁ R) (B : Matrix m r₂ R) :
    faceSplit A (-B) = -faceSplit A B := by
  ext i p
  simp [mul_neg]

/-- Left subtraction of `faceSplit`. -/
theorem faceSplit_sub_left {m r₁ r₂ R : Type*} [NonUnitalNonAssocRing R]
    (A₁ A₂ : Matrix m r₁ R) (B : Matrix m r₂ R) :
    faceSplit (A₁ - A₂) B = faceSplit A₁ B - faceSplit A₂ B := by
  ext i p
  simp [sub_mul]

/-- Right subtraction of `faceSplit`. -/
theorem faceSplit_sub_right {m r₁ r₂ R : Type*} [NonUnitalNonAssocRing R]
    (A : Matrix m r₁ R) (B₁ B₂ : Matrix m r₂ R) :
    faceSplit A (B₁ - B₂) = faceSplit A B₁ - faceSplit A B₂ := by
  ext i p
  simp [mul_sub]

/-- Left scalar homogeneity of `faceSplit`. -/
theorem faceSplit_smul_left {m r₁ r₂ R S : Type*} [Mul R] [SMul S R] [IsScalarTower S R R]
    (s : S) (A : Matrix m r₁ R) (B : Matrix m r₂ R) :
    faceSplit (s • A) B = s • faceSplit A B := by
  ext i p
  simp [smul_mul_assoc]

/-- Right scalar homogeneity of `faceSplit`. -/
theorem faceSplit_smul_right {m r₁ r₂ R S : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    (s : S) (A : Matrix m r₁ R) (B : Matrix m r₂ R) :
    faceSplit A (s • B) = s • faceSplit A B := by
  ext i p
  simp [mul_smul_comm]

end FaceSplit

/-! ### 2. Slyusar (1999) mixed-product identities and LoFT moment reconstruction -/

section Slyusar

/-- **Slyusar (1999) Identity 1**: over a commutative semiring `R`,
`(A • B) * (C ⊗ₖ D) = (A * C) • (B * D)`. -/
theorem faceSplit_mul_kronecker {m r₁ r₂ s₁ s₂ R : Type*} [CommSemiring R]
    [Fintype r₁] [Fintype r₂]
    (A : Matrix m r₁ R) (B : Matrix m r₂ R) (C : Matrix r₁ s₁ R) (D : Matrix r₂ s₂ R) :
    faceSplit A B * (C ⊗ₖ D) = faceSplit (A * C) (B * D) := by
  apply Matrix.transpose_inj.mp
  rw [Matrix.transpose_mul, transpose_faceSplit, ← Matrix.kroneckerMap_transpose,
    Matrix.kronecker_mul_khatriRao, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
    transpose_faceSplit]

/-- Symmetric specialization of Slyusar Identity 1 for second-moment calibration by `C ⊗ₖ C`. -/
theorem faceSplit_mul_kronecker_self {m r s R : Type*} [CommSemiring R] [Fintype r]
    (A : Matrix m r R) (C : Matrix r s R) :
    faceSplit A A * (C ⊗ₖ C) = faceSplit (A * C) (A * C) :=
  faceSplit_mul_kronecker A A C C

/-- **Slyusar (1999) Identity 2**: over a commutative semiring `R`,
`(A * B) ⊙ (C * D) = (A • C) * (B.khatriRao D)`. -/
theorem hadamard_mul_eq_faceSplit_mul_khatriRao {m n r₁ r₂ R : Type*} [CommSemiring R]
    [Fintype r₁] [Fintype r₂]
    (A : Matrix m r₁ R) (B : Matrix r₁ n R) (C : Matrix m r₂ R) (D : Matrix r₂ n R) :
    (A * B) ⊙ (C * D) = faceSplit A C * B.khatriRao D := by
  rw [faceSplit_def, Matrix.transpose_khatriRao_mul_khatriRao_of]
  ext i j
  simp

/-- Transpose-right specialization of Slyusar Identity 2 matching LoFT second-moment
reconstruction: `(A * Bᵀ) ⊙ (C * Dᵀ) = faceSplit A C * Bᵀ.khatriRao Dᵀ`. -/
theorem hadamard_mul_transpose_eq_faceSplit_mul_khatriRao_transpose {m n r₁ r₂ R : Type*}
    [CommSemiring R] [Fintype r₁] [Fintype r₂]
    (A : Matrix m r₁ R) (B : Matrix n r₁ R) (C : Matrix m r₂ R) (D : Matrix n r₂ R) :
    (A * Bᵀ) ⊙ (C * Dᵀ) = faceSplit A C * Bᵀ.khatriRao Dᵀ :=
  hadamard_mul_eq_faceSplit_mul_khatriRao A Bᵀ C Dᵀ

/-- Symmetric LoFT specialization of Slyusar Identity 2:
`(A * Vᵀ) ⊙ (A * Vᵀ) = faceSplit A A * Vᵀ.khatriRao Vᵀ`. -/
theorem hadamard_mul_transpose_self {m n r R : Type*} [CommSemiring R] [Fintype r]
    (A : Matrix m r R) (V : Matrix n r R) :
    (A * Vᵀ) ⊙ (A * Vᵀ) = faceSplit A A * Vᵀ.khatriRao Vᵀ :=
  hadamard_mul_transpose_eq_faceSplit_mul_khatriRao_transpose A V A V

/-- Combined Slyusar mixed-product law:
`(A • B) * (C ⊗ₖ D) * (E.khatriRao F) = (A * C * E) ⊙ (B * D * F)`. -/
theorem faceSplit_mul_kronecker_mul_khatriRao {m n r₁ r₂ s₁ s₂ R : Type*} [CommSemiring R]
    [Fintype r₁] [Fintype r₂] [Fintype s₁] [Fintype s₂]
    (A : Matrix m r₁ R) (B : Matrix m r₂ R) (C : Matrix r₁ s₁ R) (D : Matrix r₂ s₂ R)
    (E : Matrix s₁ n R) (F : Matrix s₂ n R) :
    faceSplit A B * (C ⊗ₖ D) * E.khatriRao F = (A * C * E) ⊙ (B * D * F) := by
  rw [faceSplit_mul_kronecker, ← hadamard_mul_eq_faceSplit_mul_khatriRao]

/-- Symmetric LoFT combined recalibration-and-reconstruction identity:
`(A • A) * (C ⊗ₖ C) * (Vᵀ.khatriRao Vᵀ) = (A * C * Vᵀ) ⊙ (A * C * Vᵀ)`. -/
theorem faceSplit_mul_kronecker_self_mul_khatriRao_transpose {m n r s R : Type*} [CommSemiring R]
    [Fintype r] [Fintype s]
    (A : Matrix m r R) (C : Matrix r s R) (V : Matrix n s R) :
    faceSplit A A * (C ⊗ₖ C) * Vᵀ.khatriRao Vᵀ = (A * C * Vᵀ) ⊙ (A * C * Vᵀ) :=
  faceSplit_mul_kronecker_mul_khatriRao A A C C Vᵀ Vᵀ

/-- Single-step weighted recalibration-and-reconstruction law for LoFT second moments. -/
theorem weighted_kronecker_add_faceSplit_mul_khatriRao {m n r₁ r₂ s₁ s₂ R : Type*}
    [CommSemiring R] [Fintype r₁] [Fintype r₂] [Fintype s₁] [Fintype s₂]
    (a b : R) (P : Matrix m (r₁ × r₂) R)
    (C : Matrix r₁ s₁ R) (D : Matrix r₂ s₂ R)
    (G₁ : Matrix m s₁ R) (G₂ : Matrix m s₂ R)
    (E : Matrix s₁ n R) (F : Matrix s₂ n R) :
    (a • P * (C ⊗ₖ D) + b • faceSplit G₁ G₂) * E.khatriRao F =
      a • (P * (C * E).khatriRao (D * F)) + b • ((G₁ * E) ⊙ (G₂ * F)) := by
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.kronecker_mul_khatriRao, ← hadamard_mul_eq_faceSplit_mul_khatriRao]

/-- Symmetric single-step LoFT second-moment reconstruction identity matching Remark 4 and
eq. `eq:adam_ideal_lora`. -/
theorem weighted_kronecker_self_add_faceSplit_self_mul_khatriRao_transpose {m n r s R : Type*}
    [CommSemiring R] [Fintype r] [Fintype s]
    (a b : R) (P : Matrix m (r × r) R) (C : Matrix r s R) (G : Matrix m s R) (V : Matrix n s R) :
    (a • P * (C ⊗ₖ C) + b • faceSplit G G) * Vᵀ.khatriRao Vᵀ =
      a • (P * (C * Vᵀ).khatriRao (C * Vᵀ)) + b • ((G * Vᵀ) ⊙ (G * Vᵀ)) :=
  weighted_kronecker_add_faceSplit_mul_khatriRao a b P C C G G Vᵀ Vᵀ

/-- Calibration of a finite weighted sum of face-splitting terms by `C ⊗ₖ D`. -/
theorem sum_smul_faceSplit_mul_kronecker {ι m r₁ r₂ s₁ s₂ R : Type*} [CommSemiring R]
    [Fintype r₁] [Fintype r₂] (s : Finset ι) (w : ι → R)
    (A : ι → Matrix m r₁ R) (B : ι → Matrix m r₂ R)
    (C : Matrix r₁ s₁ R) (D : Matrix r₂ s₂ R) :
    (∑ i ∈ s, w i • faceSplit (A i) (B i)) * (C ⊗ₖ D) =
      ∑ i ∈ s, w i • faceSplit (A i * C) (B i * D) := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, faceSplit_mul_kronecker]

/-- Reconstruction of a finite weighted sum of face-splitting terms into Hadamard products. -/
theorem sum_smul_faceSplit_mul_khatriRao {ι m n r₁ r₂ R : Type*} [CommSemiring R]
    [Fintype r₁] [Fintype r₂] (s : Finset ι) (w : ι → R)
    (A : ι → Matrix m r₁ R) (B : ι → Matrix m r₂ R)
    (E : Matrix r₁ n R) (F : Matrix r₂ n R) :
    (∑ i ∈ s, w i • faceSplit (A i) (B i)) * E.khatriRao F =
      ∑ i ∈ s, w i • ((A i * E) ⊙ (B i * F)) := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, ← hadamard_mul_eq_faceSplit_mul_khatriRao]

end Slyusar

/-! ### 3. Concrete `Fin 2 × Fin 2` witnesses and erratum counterexample -/

section Witnesses

/-- Concrete `2 × 2` real verification of Slyusar Identity 1 on nontrivial matrices. -/
theorem slyusar_identity_one_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 4]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 3]]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![1, 3]]
    faceSplit A B * (C ⊗ₖ D) = faceSplit (A * C) (B * D) ∧
      (faceSplit A B * (C ⊗ₖ D)) 1 (1, 1) = 63 := by
  intro A B C D
  refine ⟨faceSplit_mul_kronecker A B C D, ?_⟩
  rw [faceSplit_mul_kronecker, faceSplit_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, A, B, C, D]
  norm_num

/-- Concrete `2 × 2` real verification of Slyusar Identity 2 on nontrivial matrices. -/
theorem slyusar_identity_two_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 4]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 3]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![1, 3]]
    (A * B) ⊙ (C * D) = faceSplit A C * B.khatriRao D ∧
      (A * B) ⊙ (C * D) = Matrix.of ![![5, 9], ![9, 63]] := by
  intro A B C D
  refine ⟨hadamard_mul_eq_faceSplit_mul_khatriRao A B C D, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.hadamard_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, A, B, C, D] <;>
    norm_num

/-- **Erratum witness (Remarks 4–5 and Algorithm 1)**: for explicit invertible `2 × 2` real
matrices `A` and `V`, `faceSplit A A * V.khatriRao V ≠ (A * Vᵀ) ⊙ (A * Vᵀ)`, whereas the
transposed Khatri–Rao form `faceSplit A A * Vᵀ.khatriRao Vᵀ = (A * Vᵀ) ⊙ (A * Vᵀ)` holds. -/
theorem khatriRao_transpose_ne_khatriRao_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![3, 4]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    IsUnit V ∧
      faceSplit A A * V.khatriRao V ≠ (A * Vᵀ) ⊙ (A * Vᵀ) ∧
        faceSplit A A * Vᵀ.khatriRao Vᵀ = (A * Vᵀ) ⊙ (A * Vᵀ) := by
  intro A V
  have hV : IsUnit V := by
    refine ⟨⟨V, Matrix.of ![![1, -1], ![0, 1]], ?_, ?_⟩, rfl⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hV, ?_, (hadamard_mul_transpose_self A V).symm⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, faceSplit_apply,
    Matrix.khatriRao_apply, Matrix.hadamard_apply, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, A, V] at h00
  norm_num at h00

end Witnesses

end Papers.arxiv_2505_21289
