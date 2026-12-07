module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Path
   Tracking using Echoes in an Unknown Environment: the Issue of Symmetries and How to Break
   Them", arXiv:2403.00698, https://arxiv.org/abs/2403.00698. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PaperLib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Cayley–Menger Matrix and Affine Subspaces

Formalization of Section 4 of Mireille Boutin and Gregor Kemper, *Path Tracking using Echoes in
an Unknown Environment: the Issue of Symmetries and How to Break Them* (`arXiv:2403.00698`),
under standard Lean axioms.

## Main Definitions

* `borderMatrix` and `borderedRank`: bordering a matrix by a leading `0` and `1`s, and its
  bordered rank `rank - 2`.
* `sqDistMatrix`, `cayleyMengerMatrix`, `innerBorderMatrix`, and `distBorderMatrix`: Euclidean
  squared-distance, Cayley–Menger, bordered Gram, and cross-distance matrices.
* `quadDistMatrix` and `bilinGramMatrix`: quadratic-form analogues over a field of characteristic
  different from `2`.

## Main Results

* `borderedRank_quadratic_eq`: bordered rank formula for quadratic forms over any field with
  `Invertible (2 : K)` on an arbitrary vector space.
* `cayleyMenger_rank_eq`, `borderedRank_sqDistMatrix_eq_finrank_direction`,
  `cayleyMengerMatrix_rank_eq`: Euclidean Cayley–Menger rank equals affine dimension plus `2`.
* `eq_of_dist_eq_on_affineSpan`, `isUnit_innerBorderMatrix_of_finrank_eq`,
  `barycentric_recovery_of_dist`: unique determination and explicit barycentric recovery of a
  point in an affine subspace from its distances to spanning points.
* `isUnit_cayleyMengerMatrix_of_affineSpan_eq_top` and
  `sqDistMatrix_eq_transpose_mul_inv_cayleyMenger_mul`: direct computation of mutual squared
  distances from distances to a full-dimensional affine frame via the inverse Cayley–Menger
  matrix.
* `cayleyMengerMatrix_rank_eq_simplex` and `cayleyMengerMatrix_det_eq_simplex_cayleyMengerDet`:
  interoperability bridge to `Affine.Simplex.cayleyMengerMatrix` and
  `Affine.Simplex.cayleyMengerDet`.
-/

namespace Papers.arxiv_2403_00698

open scoped Matrix RealInnerProductSpace

public section

/-! ### Bordered Matrices and Bordered Rank -/

section BorderMatrix

variable {m : ℕ} {R : Type*} [Zero R] [One R]

/-- Border a square matrix `M` by prepending a row and column of `1`s with `0` in the top-left
corner. -/
def borderMatrix (M : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 0 (fun _ ↦ 1) j) (fun i' ↦ Fin.cases 1 (fun j' ↦ M i' j') j) i

/-- Definitional unfolding of `borderMatrix`. -/
theorem borderMatrix_def (M : Matrix (Fin m) (Fin m) R) :
    borderMatrix M = Matrix.of fun i j ↦
      Fin.cases (Fin.cases 0 (fun _ ↦ 1) j) (fun i' ↦ Fin.cases 1 (fun j' ↦ M i' j') j) i := by
  rfl

@[simp, grind =]
theorem borderMatrix_zero_zero (M : Matrix (Fin m) (Fin m) R) : borderMatrix M 0 0 = 0 := by
  simp [borderMatrix_def]

@[simp, grind =]
theorem borderMatrix_zero_succ (M : Matrix (Fin m) (Fin m) R) (j : Fin m) :
    borderMatrix M 0 j.succ = 1 := by simp [borderMatrix_def]

@[simp, grind =]
theorem borderMatrix_succ_zero (M : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    borderMatrix M i.succ 0 = 1 := by simp [borderMatrix_def]

@[simp, grind =]
theorem borderMatrix_succ_succ (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    borderMatrix M i.succ j.succ = M i j := by simp [borderMatrix_def]

/-- Bordering preserves symmetry. -/
theorem isSymm_borderMatrix {M : Matrix (Fin m) (Fin m) R} (hM : M.IsSymm) :
    (borderMatrix M).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · simpa using congrArg (fun N : Matrix (Fin m) (Fin m) R ↦ N i' j') hM

end BorderMatrix

/-- The bordered rank `b-rank(M) := rank(borderMatrix M) - 2`. -/
noncomputable def borderedRank {m : ℕ} {K : Type*} [Field K] (M : Matrix (Fin m) (Fin m) K) : ℕ :=
  (borderMatrix M).rank - 2

/-- Definitional unfolding of `borderedRank`. -/
theorem borderedRank_def {m : ℕ} {K : Type*} [Field K] (M : Matrix (Fin m) (Fin m) K) :
    borderedRank M = (borderMatrix M).rank - 2 := by rfl

/-- Splitting `Fin (m + 2)` into `{0, 1}` and the remaining `m` indices. -/
private def splitBorderEquiv (m : ℕ) : Fin 2 ⊕ Fin m ≃ Fin (m + 2) where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => (0 : Fin (m + 1)).succ
    | Sum.inr i => i.succ.succ
  invFun := Fin.cases (Sum.inl 0) (Fin.cases (Sum.inl 1) Sum.inr)
  left_inv x := by
    rcases x with a | i
    · fin_cases a <;> rfl
    · rfl
  right_inv x := by
    refine Fin.cases rfl (fun j ↦ ?_) x
    exact Fin.cases rfl (fun _ ↦ rfl) j

private lemma rank_submatrix_equiv_self {α β K : Type*} [Fintype α] [Fintype β] [Field K]
    (M : Matrix α α K) (e : β ≃ α) :
    (M.submatrix e e).rank = M.rank := by
  rw [Matrix.rank, Matrix.rank]
  let eL : (α → K) ≃ₗ[K] (β → K) := LinearEquiv.funCongrLeft K K e
  have hcomp :
      (M.submatrix e e).mulVecLin =
        eL.toLinearMap.comp (M.mulVecLin.comp eL.symm.toLinearMap) := by
    ext v i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_symm,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, eL]
    exact (Finset.sum_congr rfl fun b _ ↦ by simp).trans <|
      Equiv.sum_comp e (fun a ↦ M (e i) a * v (e.symm a))
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ eL.symm.range,
    LinearEquiv.finrank_map_eq]

/-- Schur-complement rank reduction for `borderMatrix M` on a nonempty square matrix `M`:
`(borderMatrix M).rank = 2 + rank (M_{i+1,j+1} - M_{i+1,0} - M_{0,j+1} + M_{0,0})`. -/
theorem rank_borderMatrix_eq_two_add_diff {m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    (borderMatrix M).rank =
      2 + (Matrix.of fun i j : Fin m ↦
        M i.succ j.succ - M i.succ 0 - M 0 j.succ + M 0 0).rank := by
  let A : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, M 0 0]
  let Ainv : Matrix (Fin 2) (Fin 2) K := !![-(M 0 0), 1; 1, 0]
  let B : Matrix (Fin 2) (Fin m) K := Matrix.of fun a j ↦ if a = 0 then 1 else M 0 j.succ
  let C : Matrix (Fin m) (Fin 2) K := Matrix.of fun i b ↦ if b = 0 then 1 else M i.succ 0
  let D : Matrix (Fin m) (Fin m) K := Matrix.of fun i j ↦ M i.succ j.succ
  have hmulR : A * Ainv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_two]
  have hmulL : Ainv * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ainv, Matrix.mul_apply, Fin.sum_univ_two]
  have hA : IsUnit A := ⟨⟨A, Ainv, hmulR, hmulL⟩, rfl⟩
  have hinv : A⁻¹ = Ainv := Matrix.inv_eq_right_inv hmulR
  have hsub :
      (borderMatrix M).submatrix (splitBorderEquiv m) (splitBorderEquiv m) =
        Matrix.fromBlocks A B C D := by
    ext x y
    rcases x with a | i <;> rcases y with b | j
    · fin_cases a <;> fin_cases b <;>
        (simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, splitBorderEquiv,
          Equiv.coe_fn_mk, A, Matrix.of_apply, borderMatrix_zero_zero, borderMatrix_zero_succ,
          borderMatrix_succ_zero, borderMatrix_succ_succ]; rfl)
    · fin_cases a <;>
        (simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, splitBorderEquiv,
          Equiv.coe_fn_mk, B, Matrix.of_apply, borderMatrix_zero_succ, borderMatrix_succ_succ];
          rfl)
    · fin_cases b <;>
        (simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, splitBorderEquiv,
          Equiv.coe_fn_mk, C, Matrix.of_apply, borderMatrix_succ_zero, borderMatrix_succ_succ];
          rfl)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, splitBorderEquiv,
        Equiv.coe_fn_mk, D, Matrix.of_apply, borderMatrix_succ_succ]
  have hschur :
      D - C * A⁻¹ * B =
        Matrix.of fun i j : Fin m ↦ M i.succ j.succ - M i.succ 0 - M 0 j.succ + M 0 0 := by
    ext i j
    rw [hinv]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      D, C, Ainv, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    ring
  rw [← rank_submatrix_equiv_self (borderMatrix M) (splitBorderEquiv m), hsub,
    Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ B C D hA, Fintype.card_fin, hschur]

/-- For a nonempty square matrix `M`, the bordered matrix has rank at least `2`. -/
theorem two_le_rank_borderMatrix {m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : 2 ≤ (borderMatrix M).rank := by
  rw [rank_borderMatrix_eq_two_add_diff]; omega

/-- Adding `2` to the bordered rank of a nonempty square matrix recovers the rank of its
bordered matrix. -/
theorem borderedRank_add_two {m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : borderedRank M + 2 = (borderMatrix M).rank := by
  have h := two_le_rank_borderMatrix M
  rw [borderedRank_def]; omega

/-- Direct formula for the bordered rank of a nonempty square matrix via its doubly-centered
difference matrix. -/
theorem borderedRank_eq_rank_diff {m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    borderedRank M =
      (Matrix.of fun i j : Fin m ↦ M i.succ j.succ - M i.succ 0 - M 0 j.succ + M 0 0).rank := by
  have h := rank_borderMatrix_eq_two_add_diff M
  rw [borderedRank_def, h]; omega

/-- Permuting rows and columns by the same equivalence preserves bordered rank. -/
theorem borderedRank_submatrix_equiv {m : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin m) (Fin m) K) (e : Fin m ≃ Fin m) :
    borderedRank (M.submatrix e e) = borderedRank M := by
  let e' : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := Fin.cases 0 (fun i ↦ (e i).succ)
      invFun := Fin.cases 0 (fun i ↦ (e.symm i).succ)
      left_inv := fun x ↦ by refine Fin.cases rfl (fun i ↦ ?_) x; simp
      right_inv := fun x ↦ by refine Fin.cases rfl (fun i ↦ ?_) x; simp }
  have hsub : borderMatrix (M.submatrix e e) = (borderMatrix M).submatrix e' e' := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp [e']
  rw [borderedRank_def, borderedRank_def, hsub, rank_submatrix_equiv_self]

/-! ### Squared-Distance, Cayley–Menger, Bordered Gram, and Quadratic Matrices -/

section EuclideanMatrices

variable {m : ℕ} {V : Type*} [NormedAddCommGroup V]

/-- The `m × m` matrix of squared pairwise Euclidean distances `‖v i - v j‖ ^ 2`. -/
noncomputable def sqDistMatrix (v : Fin m → V) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ‖v i - v j‖ ^ 2

/-- Definitional unfolding of `sqDistMatrix`. -/
theorem sqDistMatrix_def (v : Fin m → V) :
    sqDistMatrix v = Matrix.of fun i j ↦ ‖v i - v j‖ ^ 2 := by rfl

@[simp, grind =]
theorem sqDistMatrix_apply (v : Fin m → V) (i j : Fin m) :
    sqDistMatrix v i j = ‖v i - v j‖ ^ 2 := by simp [sqDistMatrix_def]

/-- The squared-distance matrix is symmetric. -/
theorem isSymm_sqDistMatrix (v : Fin m → V) : (sqDistMatrix v).IsSymm := by
  ext i j; simp [norm_sub_rev]

/-- Diagonal entries of the squared-distance matrix vanish. -/
@[grind =]
theorem sqDistMatrix_diag (v : Fin m → V) (i : Fin m) : sqDistMatrix v i i = 0 := by simp

/-- Extracting a principal submatrix of `sqDistMatrix v` matches composing `v` with the index
map. -/
theorem sqDistMatrix_submatrix {k : ℕ} (v : Fin m → V) (f : Fin k → Fin m) :
    (sqDistMatrix v).submatrix f f = sqDistMatrix (v ∘ f) := by ext i j; simp

/-- The `(m + 1) × (m + 1)` Cayley–Menger matrix of `m` points `v : Fin m → V`. -/
noncomputable def cayleyMengerMatrix (v : Fin m → V) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  borderMatrix (sqDistMatrix v)

/-- Definitional unfolding of `cayleyMengerMatrix`. -/
theorem cayleyMengerMatrix_def (v : Fin m → V) :
    cayleyMengerMatrix v = borderMatrix (sqDistMatrix v) := by rfl

@[simp, grind =]
theorem cayleyMengerMatrix_zero_zero (v : Fin m → V) : cayleyMengerMatrix v 0 0 = 0 := by
  simp [cayleyMengerMatrix_def]

@[simp, grind =]
theorem cayleyMengerMatrix_zero_succ (v : Fin m → V) (j : Fin m) :
    cayleyMengerMatrix v 0 j.succ = 1 := by simp [cayleyMengerMatrix_def]

@[simp, grind =]
theorem cayleyMengerMatrix_succ_zero (v : Fin m → V) (i : Fin m) :
    cayleyMengerMatrix v i.succ 0 = 1 := by simp [cayleyMengerMatrix_def]

@[simp, grind =]
theorem cayleyMengerMatrix_succ_succ (v : Fin m → V) (i j : Fin m) :
    cayleyMengerMatrix v i.succ j.succ = ‖v i - v j‖ ^ 2 := by simp [cayleyMengerMatrix_def]

/-- The Cayley–Menger matrix is symmetric. -/
theorem isSymm_cayleyMengerMatrix (v : Fin m → V) : (cayleyMengerMatrix v).IsSymm :=
  isSymm_borderMatrix (isSymm_sqDistMatrix v)

/-- The bordered Gram matrix `I := borderMatrix (Matrix.gram ℝ v)`. -/
noncomputable def innerBorderMatrix [InnerProductSpace ℝ V] (v : Fin m → V) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  borderMatrix (Matrix.gram ℝ v)

/-- Definitional unfolding of `innerBorderMatrix`. -/
theorem innerBorderMatrix_def [InnerProductSpace ℝ V] (v : Fin m → V) :
    innerBorderMatrix v = borderMatrix (Matrix.gram ℝ v) := by rfl

@[simp, grind =]
theorem innerBorderMatrix_zero_zero [InnerProductSpace ℝ V] (v : Fin m → V) :
    innerBorderMatrix v 0 0 = 0 := by simp [innerBorderMatrix_def]

@[simp, grind =]
theorem innerBorderMatrix_zero_succ [InnerProductSpace ℝ V] (v : Fin m → V) (j : Fin m) :
    innerBorderMatrix v 0 j.succ = 1 := by simp [innerBorderMatrix_def]

@[simp, grind =]
theorem innerBorderMatrix_succ_zero [InnerProductSpace ℝ V] (v : Fin m → V) (i : Fin m) :
    innerBorderMatrix v i.succ 0 = 1 := by simp [innerBorderMatrix_def]

@[simp, grind =]
theorem innerBorderMatrix_succ_succ [InnerProductSpace ℝ V] (v : Fin m → V) (i j : Fin m) :
    innerBorderMatrix v i.succ j.succ = ⟪v i, v j⟫ := by
  simp [innerBorderMatrix_def, Matrix.gram_apply]

/-- The bordered Gram matrix is symmetric. -/
theorem isSymm_innerBorderMatrix [InnerProductSpace ℝ V] (v : Fin m → V) :
    (innerBorderMatrix v).IsSymm := by
  refine isSymm_borderMatrix ?_
  ext i j; simp [Matrix.gram_apply, real_inner_comm]

end EuclideanMatrices

section QuadraticMatrices

variable {m : ℕ} {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The quadratic-form analogue of the squared-distance matrix, with entries `q (v i - v j)`. -/
def quadDistMatrix (q : QuadraticForm K V) (v : Fin m → V) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ q (v i - v j)

/-- Definitional unfolding of `quadDistMatrix`. -/
theorem quadDistMatrix_def (q : QuadraticForm K V) (v : Fin m → V) :
    quadDistMatrix q v = Matrix.of fun i j ↦ q (v i - v j) := by rfl

@[simp, grind =]
theorem quadDistMatrix_apply (q : QuadraticForm K V) (v : Fin m → V) (i j : Fin m) :
    quadDistMatrix q v i j = q (v i - v j) := by simp [quadDistMatrix_def]

/-- The Gram matrix of a bilinear form `B` on a family of vectors `v : Fin m → V`. -/
def bilinGramMatrix (B : LinearMap.BilinForm K V) (v : Fin m → V) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ B (v i) (v j)

/-- Definitional unfolding of `bilinGramMatrix`. -/
theorem bilinGramMatrix_def (B : LinearMap.BilinForm K V) (v : Fin m → V) :
    bilinGramMatrix B v = Matrix.of fun i j ↦ B (v i) (v j) := by rfl

@[simp, grind =]
theorem bilinGramMatrix_apply (B : LinearMap.BilinForm K V) (v : Fin m → V) (i j : Fin m) :
    bilinGramMatrix B v i j = B (v i) (v j) := by simp [bilinGramMatrix_def]

end QuadraticMatrices

section DistBorderMatrix

variable {n m : ℕ} {V : Type*} [NormedAddCommGroup V]

/-- The `(n + 2) × m` bordered cross-distance matrix `Δ` whose `j`-th column is
`(1, ‖w j - v 0‖ ^ 2, ..., ‖w j - v n‖ ^ 2)ᵀ`. -/
noncomputable def distBorderMatrix (v : Fin (n + 1) → V) (w : Fin m → V) :
    Matrix (Fin (n + 2)) (Fin m) ℝ :=
  Matrix.of fun i j ↦ Fin.cases 1 (fun k ↦ ‖w j - v k‖ ^ 2) i

/-- Definitional unfolding of `distBorderMatrix`. -/
theorem distBorderMatrix_def (v : Fin (n + 1) → V) (w : Fin m → V) :
    distBorderMatrix v w = Matrix.of fun i j ↦ Fin.cases 1 (fun k ↦ ‖w j - v k‖ ^ 2) i := by rfl

@[simp, grind =]
theorem distBorderMatrix_zero (v : Fin (n + 1) → V) (w : Fin m → V) (j : Fin m) :
    distBorderMatrix v w 0 j = 1 := by simp [distBorderMatrix_def]

@[simp, grind =]
theorem distBorderMatrix_succ (v : Fin (n + 1) → V) (w : Fin m → V)
    (k : Fin (n + 1)) (j : Fin m) :
    distBorderMatrix v w k.succ j = ‖w j - v k‖ ^ 2 := by simp [distBorderMatrix_def]

end DistBorderMatrix

/-! ### Quadratic-Form Bordered Rank Formula -/

private lemma vectorSpan_range_eq_span_sub_zero {m : ℕ} {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (v : Fin (m + 1) → V) :
    vectorSpan K (Set.range v) = Submodule.span K (Set.range fun i : Fin m ↦ v i.succ - v 0) := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro x ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    have hmem (k : Fin (m + 1)) :
        v k - v 0 ∈ Submodule.span K (Set.range fun r : Fin m ↦ v r.succ - v 0) := by
      refine Fin.cases ?_ (fun r ↦ ?_) k
      · simp
      · exact Submodule.subset_span ⟨r, rfl⟩
    have hsub : v i -ᵥ v j = (v i - v 0) - (v j - v 0) := by
      rw [vsub_eq_sub]
      abel
    dsimp only
    rw [hsub]
    exact Submodule.sub_mem _ (hmem i) (hmem j)
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact vsub_mem_vectorSpan K (Set.mem_range_self i.succ) (Set.mem_range_self 0)

private lemma rank_smul_eq_of_ne_zero {m n : ℕ} {K : Type*} [Field K]
    {c : K} (hc : c ≠ 0) (M : Matrix (Fin m) (Fin n) K) :
    (c • M).rank = M.rank := by
  rw [Matrix.rank, Matrix.rank]
  have hlin : (c • M).mulVecLin = c • M.mulVecLin := by
    ext v i
    simp
  rw [hlin]
  have hrange : LinearMap.range (c • M.mulVecLin) = LinearMap.range M.mulVecLin := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c • x, by simp⟩
    · rintro ⟨x, rfl⟩
      exact ⟨c⁻¹ • x, by simp [hc]⟩
  rw [hrange]

private lemma two_mul_associated_eq {K V : Type*} [CommRing K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] (q : QuadraticForm K V) (x y : V) :
    (2 : K) * QuadraticMap.associated (R := K) q x y = q (x + y) - q x - q y := by
  have h1 : (2 : Module.End K K) • QuadraticMap.associated (R := K) q x y =
      q (x + y) - q x - q y := by
    rw [QuadraticMap.associated_apply K q x y, smul_invOf_smul]
  simpa [two_mul, two_smul] using h1

private lemma span_range_subtype_eq_top {ι K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (d : ι → V) (U : Submodule K V) (hU : U = Submodule.span K (Set.range d)) :
    Submodule.span K (Set.range fun i ↦
      (⟨d i, hU ▸ Submodule.subset_span (Set.mem_range_self i)⟩ : U)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨u, hu⟩ _
  have hmap :
      (Submodule.span K (Set.range fun i ↦
        (⟨d i, hU ▸ Submodule.subset_span (Set.mem_range_self i)⟩ : U))).map U.subtype = U := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact hU.symm
  have hu' : u ∈ (Submodule.span K (Set.range fun i ↦
      (⟨d i, hU ▸ Submodule.subset_span (Set.mem_range_self i)⟩ : U))).map U.subtype := by
    rwa [hmap]
  rcases hu' with ⟨w, hw, hwu⟩
  exact (Subtype.ext hwu : w = ⟨u, hu⟩) ▸ hw

/-- Generalized Cayley–Menger bordered rank formula for an arbitrary quadratic form `q` on a
vector space `V` over a field `K` with `Invertible (2 : K)` (without assuming `V` is
finite-dimensional). -/
theorem borderedRank_quadratic_eq {m : ℕ} {K V : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup V] [Module K V] (q : QuadraticForm K V) (v : Fin (m + 1) → V) :
    let B : LinearMap.BilinForm K V := QuadraticMap.associated (R := K) q
    let G := bilinGramMatrix B (fun i : Fin m ↦ v i.succ - v 0)
    let U := vectorSpan K (Set.range v)
    borderedRank (quadDistMatrix q v) = borderedRank (bilinGramMatrix B v) ∧
      borderedRank (bilinGramMatrix B v) = G.rank ∧
      G.rank = Module.finrank K (LinearMap.range (B.restrict U)) := by
  intro B G U
  have hgram : borderedRank (bilinGramMatrix B v) = G.rank := by
    rw [borderedRank_eq_rank_diff]
    congr 1; ext i j
    simp only [Matrix.of_apply, bilinGramMatrix_apply, G, map_sub, LinearMap.sub_apply]
    ring
  have hquad : borderedRank (quadDistMatrix q v) = G.rank := by
    rw [borderedRank_eq_rank_diff]
    have hmat :
        (Matrix.of fun i j : Fin m ↦
          quadDistMatrix q v i.succ j.succ - quadDistMatrix q v i.succ 0 -
            quadDistMatrix q v 0 j.succ + quadDistMatrix q v 0 0) = (-2 : K) • G := by
      ext i j
      simp only [Matrix.of_apply, quadDistMatrix_apply, Matrix.smul_apply, bilinGramMatrix_apply,
        smul_eq_mul, sub_self, map_zero, add_zero, G]
      set a := v i.succ - v 0
      set b := v j.succ - v 0
      have hab : v i.succ - v j.succ = a - b := by simp [a, b]
      have h0j : v 0 - v j.succ = -b := by simp [b]
      rw [hab, h0j, QuadraticMap.map_neg]
      have hassoc := two_mul_associated_eq q a (-b)
      rw [QuadraticMap.map_neg, ← sub_eq_add_neg] at hassoc
      rw [← hassoc, map_neg]
      ring
    rw [hmat, rank_smul_eq_of_ne_zero (neg_ne_zero.mpr (Invertible.ne_zero (2 : K)))]
  have hrank : G.rank = Module.finrank K (LinearMap.range (B.restrict U)) := by
    have hU : U = Submodule.span K (Set.range fun i : Fin m ↦ v i.succ - v 0) :=
      vectorSpan_range_eq_span_sub_zero v
    let d : Fin m → U := fun i ↦
      ⟨v i.succ - v 0, hU ▸ Submodule.subset_span (Set.mem_range_self i)⟩
    have hspan_d : Submodule.span K (Set.range d) = ⊤ :=
      span_range_subtype_eq_top (fun i : Fin m ↦ v i.succ - v 0) U hU
    let E : (Fin m → K) →ₗ[K] U := Fintype.linearCombination K d
    have hE_range : LinearMap.range E = ⊤ := by rw [Fintype.range_linearCombination, hspan_d]
    let ψ : (U →ₗ[K] K) →ₗ[K] (Fin m → K) :=
      { toFun := fun f i ↦ f (d i)
        map_add' := fun _ _ ↦ by ext i; rfl
        map_smul' := fun _ _ ↦ by ext i; rfl }
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro f hf
      rw [LinearMap.mem_ker] at hf
      refine LinearMap.ext fun u ↦ ?_
      have hu : u ∈ Submodule.span K (Set.range d) := by rw [hspan_d]; trivial
      refine Submodule.span_induction (p := fun x _ ↦ f x = 0) ?_ (map_zero f) ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩; exact congrFun hf i
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro c x _ hx; rw [map_smul, hx, smul_zero]
    have hfac : G.mulVecLin = ψ.comp (LinearMap.comp (B.restrict U) E) := by
      ext j i
      simp only [LinearMap.comp_apply, LinearMap.single_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul, one_smul, Matrix.col_apply,
        bilinGramMatrix_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, ψ, E, G]
      have hEj : Fintype.linearCombination K d (Pi.single j (1 : K)) = d j := by
        simp [Fintype.linearCombination_apply, Pi.single_apply]
      rw [hEj]
      exact QuadraticMap.associated_isSymm K q (v i.succ - v 0) (v j.succ - v 0)
    rw [Matrix.rank, hfac, LinearMap.range_comp,
      LinearMap.range_comp_of_range_eq_top _ hE_range,
      (Submodule.equivMapOfInjective ψ hψ_inj _).symm.finrank_eq]
  exact ⟨hquad.trans hgram.symm, hgram, hrank⟩

/-! ### Euclidean Cayley–Menger Rank and Affine Independence -/

/-- The inner product as a `LinearMap.BilinForm ℝ V`. -/
private noncomputable def realInnerBilinForm (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun x y : V ↦ ⟪x, y⟫)
    (fun x y z ↦ inner_add_left x y z)
    (fun c x y ↦ real_inner_smul_left x y c)
    (fun x y z ↦ inner_add_right x y z)
    (fun c x y ↦ real_inner_smul_right x y c)

/-- Euclidean Cayley–Menger rank chain: bordered squared-distance rank, bordered Gram rank,
shifted Gram rank, and affine subspace dimension all coincide. -/
theorem cayleyMenger_rank_eq {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : Fin (m + 1) → V) :
    borderedRank (sqDistMatrix v) = borderedRank (Matrix.gram ℝ v) ∧
      borderedRank (Matrix.gram ℝ v) =
        (Matrix.gram ℝ (fun i : Fin m ↦ v i.succ - v 0)).rank ∧
      (Matrix.gram ℝ (fun i : Fin m ↦ v i.succ - v 0)).rank =
        Module.finrank ℝ (affineSpan ℝ (Set.range v)).direction := by
  let B := realInnerBilinForm V
  let q : QuadraticForm ℝ V := B.toQuadraticMap
  have hB : QuadraticMap.associated (R := ℝ) q = B := by
    ext x y
    have h2 : (2 : ℝ) * QuadraticMap.associated (R := ℝ) q x y = (2 : ℝ) * B x y := by
      rw [two_mul_associated_eq]
      simp only [q, LinearMap.BilinMap.toQuadraticMap_apply, B, realInnerBilinForm,
        LinearMap.mk₂_apply, inner_add_left, inner_add_right, real_inner_comm y x]
      ring
    linarith
  have hqDist : quadDistMatrix q v = sqDistMatrix v := by
    ext i j
    simp only [quadDistMatrix_apply, sqDistMatrix_apply, q,
      LinearMap.BilinMap.toQuadraticMap_apply, B, realInnerBilinForm, LinearMap.mk₂_apply,
      real_inner_self_eq_norm_sq]
  have hgram₁ : bilinGramMatrix (QuadraticMap.associated (R := ℝ) q) v = Matrix.gram ℝ v := by
    ext i j
    simp only [bilinGramMatrix_apply, Matrix.gram_apply, hB, B, realInnerBilinForm,
      LinearMap.mk₂_apply]
  have hgram₂ :
      bilinGramMatrix (QuadraticMap.associated (R := ℝ) q) (fun i : Fin m ↦ v i.succ - v 0) =
        Matrix.gram ℝ (fun i : Fin m ↦ v i.succ - v 0) := by
    ext i j
    simp only [bilinGramMatrix_apply, Matrix.gram_apply, hB, B, realInnerBilinForm,
      LinearMap.mk₂_apply]
  have hmain := borderedRank_quadratic_eq q v
  dsimp only at hmain
  rw [hqDist, hgram₁, hgram₂, hB] at hmain
  have hinj : Function.Injective (B.restrict (vectorSpan ℝ (Set.range v))) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have h0 : ⟪(u : V), (u : V)⟫ = 0 := by
      simpa [B, realInnerBilinForm] using congrArg (fun f ↦ f u) hu
    exact Subtype.ext (inner_self_eq_zero.mp h0)
  have hfin :
      Module.finrank ℝ (LinearMap.range (B.restrict (vectorSpan ℝ (Set.range v)))) =
        Module.finrank ℝ (affineSpan ℝ (Set.range v)).direction := by
    rw [LinearMap.finrank_range_of_inj hinj, direction_affineSpan]
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.trans hfin⟩

/-- The bordered rank of the squared-distance matrix equals the affine dimension of the span. -/
theorem borderedRank_sqDistMatrix_eq_finrank_direction {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : Fin (m + 1) → V) :
    borderedRank (sqDistMatrix v) =
      Module.finrank ℝ (affineSpan ℝ (Set.range v)).direction := by
  have h := cayleyMenger_rank_eq v
  exact h.1.trans (h.2.1.trans h.2.2)

/-- The rank of the Cayley–Menger matrix equals the affine dimension plus `2`. -/
theorem cayleyMengerMatrix_rank_eq {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : Fin (m + 1) → V) :
    (cayleyMengerMatrix v).rank =
      Module.finrank ℝ (affineSpan ℝ (Set.range v)).direction + 2 := by
  rw [cayleyMengerMatrix_def, ← borderedRank_add_two (sqDistMatrix v),
    borderedRank_sqDistMatrix_eq_finrank_direction]

/-- Points `v : Fin (m + 1) → V` are affinely independent if and only if the bordered rank of
their squared-distance matrix is `m`. -/
theorem affineIndependent_iff_borderedRank_sqDistMatrix {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : Fin (m + 1) → V) :
    AffineIndependent ℝ v ↔ borderedRank (sqDistMatrix v) = m := by
  rw [borderedRank_sqDistMatrix_eq_finrank_direction, direction_affineSpan]
  let d : Fin m → V := fun i ↦ v i.succ - v 0
  let e : Fin m ≃ {i : Fin (m + 1) // i ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun i ↦ i.1.pred i.2
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2) }
  have haff : AffineIndependent ℝ v ↔ LinearIndependent ℝ d := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ v (0 : Fin (m + 1))]
    have hcomp : d = (fun i : {x : Fin (m + 1) // x ≠ 0} ↦ v i -ᵥ v 0) ∘ e := by
      ext i; simp [d, e, vsub_eq_sub]
    rw [hcomp]
    exact (linearIndependent_equiv e).symm
  rw [haff, vectorSpan_range_eq_span_sub_zero]
  have hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range d)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range d)
  constructor
  · intro hli
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  · intro hdim
    let d' : Fin m → Submodule.span ℝ (Set.range d) :=
      fun i ↦ ⟨d i, Submodule.subset_span (Set.mem_range_self i)⟩
    have hspan : ⊤ ≤ Submodule.span ℝ (Set.range d') :=
      (span_range_subtype_eq_top d (Submodule.span ℝ (Set.range d)) rfl).ge
    have hli' : LinearIndependent ℝ d' :=
      linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by rw [Fintype.card_fin, hdim])
    exact hli'.map' (Submodule.span ℝ (Set.range d)).subtype (Submodule.ker_subtype _)

/-- Any injective subfamily of a full-bordered-rank Euclidean point family also has full
bordered rank. -/
theorem borderedRank_sqDistMatrix_comp_eq_of_injective {m k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : Fin (m + 1) → V}
    (hv : borderedRank (sqDistMatrix v) = m) {f : Fin (k + 1) → Fin (m + 1)}
    (hf : Function.Injective f) :
    borderedRank (sqDistMatrix (v ∘ f)) = k := by
  rw [← affineIndependent_iff_borderedRank_sqDistMatrix] at hv ⊢
  exact hv.comp_embedding ⟨f, hf⟩

/-! ### Determination and Barycentric Recovery from Distances -/

/-- A point in `affineSpan ℝ (Set.range v)` is uniquely determined by its distances to the
generating points `v i`. -/
theorem eq_of_dist_eq_on_affineSpan {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : Fin (m + 1) → V)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ affineSpan ℝ (Set.range v)) (hw₂ : w₂ ∈ affineSpan ℝ (Set.range v))
    (hdist : ∀ i, ‖w₁ - v i‖ = ‖w₂ - v i‖) : w₁ = w₂ := by
  have hmem : w₁ - w₂ ∈ Submodule.span ℝ (Set.range fun i : Fin m ↦ v i.succ - v 0) := by
    rw [← vectorSpan_range_eq_span_sub_zero, ← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hw₁ hw₂
  have horth_gen : ∀ i : Fin m, ⟪w₁ - w₂, v i.succ - v 0⟫ = 0 := by
    intro i
    have hsq (k : Fin (m + 1)) : 2 * ⟪w₁ - w₂, v k⟫ = ‖w₁‖ ^ 2 - ‖w₂‖ ^ 2 := by
      have hk : ‖w₁ - v k‖ ^ 2 = ‖w₂ - v k‖ ^ 2 := by rw [hdist k]
      rw [norm_sub_sq_real, norm_sub_sq_real] at hk
      rw [inner_sub_left]; linarith
    have hdiff := congrArg₂ (· - ·) (hsq i.succ) (hsq 0)
    rw [inner_sub_right]; linarith
  have hself : ⟪w₁ - w₂, w₁ - w₂⟫ = 0 := by
    refine Submodule.span_induction (p := fun x _ ↦ ⟪w₁ - w₂, x⟫ = 0) ?_ (inner_zero_right _)
      ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩; exact horth_gen i
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [real_inner_smul_right, hx, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private lemma isUnit_of_rank_eq_card {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (h : A.rank = n) : IsUnit A := by
  have hsurj : Function.Surjective A.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank] using h)
  have hinj : Function.Injective A.mulVecLin := LinearMap.injective_iff_surjective.mpr hsurj
  let e : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective A.mulVecLin ⟨hinj, hsurj⟩
  let B : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun x ↦ e.apply_symm_apply x
  have hBA : B * A = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun x ↦ e.symm_apply_apply x
  exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩

/-- When `v : Fin (n + 1) → V` spans an `n`-dimensional affine subspace, its bordered Gram
matrix `innerBorderMatrix v` is invertible. -/
theorem isUnit_innerBorderMatrix_of_finrank_eq {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : Fin (n + 1) → V}
    (hdim : Module.finrank ℝ (affineSpan ℝ (Set.range v)).direction = n) :
    IsUnit (innerBorderMatrix v) := by
  refine isUnit_of_rank_eq_card (innerBorderMatrix v) ?_
  have h := cayleyMenger_rank_eq v
  rw [innerBorderMatrix_def, ← borderedRank_add_two (Matrix.gram ℝ v), h.2.1, h.2.2, hdim]

private lemma exists_barycentric_of_mem_affineSpan {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : Fin (n + 1) → V}
    {w : V} (hw : w ∈ affineSpan ℝ (Set.range v)) :
    ∃ β : Fin (n + 1) → ℝ, ∑ i : Fin (n + 1), β i = 1 ∧ w = ∑ i : Fin (n + 1), β i • v i := by
  have hsub : w - v 0 ∈ Submodule.span ℝ (Set.range fun i : Fin n ↦ v i.succ - v 0) := by
    rw [← vectorSpan_range_eq_span_sub_zero, ← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hw (subset_affineSpan ℝ _ (Set.mem_range_self 0))
  rw [← Fintype.range_linearCombination] at hsub
  rcases hsub with ⟨c, hc⟩
  refine ⟨Fin.cons (1 - ∑ i : Fin n, c i) c, ?_, ?_⟩
  · rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; ring
  · rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
    have hc' : ∑ i : Fin n, c i • (v i.succ - v 0) = w - v 0 := by
      simpa [Fintype.linearCombination_apply] using hc
    have hsum :
        ∑ i : Fin n, c i • (v i.succ - v 0) =
          (∑ i : Fin n, c i • v i.succ) - (∑ i : Fin n, c i) • v 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [hsum] at hc'
    calc w = (w - v 0) + v 0 := (sub_add_cancel w (v 0)).symm
      _ = ((∑ i : Fin n, c i • v i.succ) - (∑ i : Fin n, c i) • v 0) + v 0 := by rw [← hc']
      _ = (1 - ∑ i : Fin n, c i) • v 0 + ∑ i : Fin n, c i • v i.succ := by
          rw [sub_smul, one_smul]; abel

/-- Explicit barycentric recovery of a point `w ∈ affineSpan ℝ (Set.range v)` from its squared
distances to `v 0, ..., v n` via the inverse bordered Gram matrix `(innerBorderMatrix v)⁻¹`. -/
theorem barycentric_recovery_of_dist {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : Fin (n + 1) → V}
    (hdim : Module.finrank ℝ (affineSpan ℝ (Set.range v)).direction = n)
    {w : V} (hw : w ∈ affineSpan ℝ (Set.range v)) :
    let rhs : Fin (n + 2) → ℝ := Fin.cons 2 (fun i ↦ ‖v i‖ ^ 2 - ‖w - v i‖ ^ 2)
    let α : Fin (n + 1) → ℝ := fun i ↦ (1 / 2 : ℝ) * ((innerBorderMatrix v)⁻¹ *ᵥ rhs) i.succ
    w = ∑ i : Fin (n + 1), α i • v i ∧ ∑ i : Fin (n + 1), α i = 1 := by
  intro rhs α
  rcases exists_barycentric_of_mem_affineSpan hw with ⟨β, hβsum, hβw⟩
  let x : Fin (n + 2) → ℝ := Fin.cons (-(‖w‖ ^ 2)) (fun i ↦ 2 * β i)
  have hIx : innerBorderMatrix v *ᵥ x = rhs := by
    ext k
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      simp only [innerBorderMatrix_zero_zero, innerBorderMatrix_zero_succ, Fin.cons_zero,
        Fin.cons_succ, zero_mul, one_mul, zero_add, x, rhs, ← Finset.mul_sum, hβsum, mul_one]
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      simp only [innerBorderMatrix_succ_zero, innerBorderMatrix_succ_succ, Fin.cons_zero,
        Fin.cons_succ, one_mul, x, rhs]
      have hinner : ∑ j : Fin (n + 1), ⟪v i, v j⟫ * (2 * β j) = 2 * ⟪v i, w⟫ := by
        rw [hβw, inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right]; ring
      rw [hinner, norm_sub_sq_real, real_inner_comm w (v i)]; ring
  have hunit : IsUnit (innerBorderMatrix v) := isUnit_innerBorderMatrix_of_finrank_eq hdim
  have hdet : IsUnit (innerBorderMatrix v).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hsol : (innerBorderMatrix v)⁻¹ *ᵥ rhs = x := by
    rw [← hIx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hα : α = β := by ext i; simp only [α, hsol, x, Fin.cons_succ]; ring
  rw [hα]
  exact ⟨hβw, hβsum⟩

/-! ### Mutual Distances via the Inverse Cayley–Menger Matrix -/

/-- When `v : Fin (n + 1) → V` spans an `n`-dimensional affine subspace, its Cayley–Menger
matrix is invertible. -/
theorem isUnit_cayleyMengerMatrix_of_finrank_eq {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : Fin (n + 1) → V}
    (hdim : Module.finrank ℝ (affineSpan ℝ (Set.range v)).direction = n) :
    IsUnit (cayleyMengerMatrix v) := by
  refine isUnit_of_rank_eq_card (cayleyMengerMatrix v) ?_
  rw [cayleyMengerMatrix_rank_eq, hdim]

/-- When `v : Fin (n + 1) → V` spans the whole `n`-dimensional space `V`, its Cayley–Menger
matrix is invertible. -/
theorem isUnit_cayleyMengerMatrix_of_affineSpan_eq_top {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hdim : Module.finrank ℝ V = n) {v : Fin (n + 1) → V}
    (hspan : affineSpan ℝ (Set.range v) = ⊤) :
    IsUnit (cayleyMengerMatrix v) := by
  refine isUnit_cayleyMengerMatrix_of_finrank_eq ?_
  rw [hspan, AffineSubspace.direction_top, finrank_top, hdim]

/-- The Cayley–Menger matrix of `v : Fin (m + 1) → V` has nonzero determinant if and only if
`v` is affinely independent. -/
theorem det_cayleyMengerMatrix_ne_zero_iff_affineIndependent {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : Fin (m + 1) → V) :
    (cayleyMengerMatrix v).det ≠ 0 ↔ AffineIndependent ℝ v := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    affineIndependent_iff_borderedRank_sqDistMatrix]
  constructor
  · intro h
    have hr := Matrix.rank_of_isUnit (cayleyMengerMatrix v) h
    rw [Fintype.card_fin, cayleyMengerMatrix_def, ← borderedRank_add_two] at hr; omega
  · intro h
    refine isUnit_of_rank_eq_card (cayleyMengerMatrix v) ?_
    rw [cayleyMengerMatrix_def, ← borderedRank_add_two, h]

/-- Index equivalence identifying `Fin (n + 2) ⊕ Fin m` with `Fin (n + m + 2)`. -/
private def appendCMBlockEquiv (n m : ℕ) : Fin (n + 2) ⊕ Fin m ≃ Fin (n + m + 2) :=
  let e1 : Fin (n + 1) ⊕ Fin m ≃ Fin (n + m + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  { toFun := fun
      | Sum.inl x => Fin.cases 0 (fun k ↦ (e1 (Sum.inl k)).succ) x
      | Sum.inr j => (e1 (Sum.inr j)).succ
    invFun :=
      Fin.cases (Sum.inl 0) fun r ↦
        match e1.symm r with
        | Sum.inl k => Sum.inl k.succ
        | Sum.inr j => Sum.inr j
    left_inv := fun x ↦ by
      rcases x with a | j
      · refine Fin.cases rfl (fun k ↦ ?_) a; simp
      · simp
    right_inv := fun r ↦ by
      refine Fin.cases rfl (fun r' ↦ ?_) r
      dsimp only
      rcases h : e1.symm r' with k | j <;>
        simp only [Fin.cases_succ, h] <;> rw [← h, Equiv.apply_symm_apply] }

/-- Block Schur-complement distance formula for points `w j` lying in an `n`-dimensional affine
subspace spanned by `v : Fin (n + 1) → V`. -/
theorem sqDistMatrix_eq_transpose_mul_inv_cayleyMenger_mul_of_mem_affineSpan {n m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : Fin (n + 1) → V}
    (hdim : Module.finrank ℝ (affineSpan ℝ (Set.range v)).direction = n)
    {w : Fin m → V} (hw : ∀ j, w j ∈ affineSpan ℝ (Set.range v)) :
    sqDistMatrix w =
      (distBorderMatrix v w)ᵀ * (cayleyMengerMatrix v)⁻¹ * distBorderMatrix v w := by
  let e1 : Fin (n + 1) ⊕ Fin m ≃ Fin (n + m + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let u : Fin (n + m + 1) → V := Sum.elim v w ∘ e1.symm
  have hsub :
      (cayleyMengerMatrix u).submatrix (appendCMBlockEquiv n m) (appendCMBlockEquiv n m) =
        Matrix.fromBlocks (cayleyMengerMatrix v) (distBorderMatrix v w)
          (distBorderMatrix v w)ᵀ (sqDistMatrix w) := by
    ext x y
    rcases x with a | i <;> rcases y with b | j
    · refine Fin.cases ?_ (fun k ↦ ?_) a <;> refine Fin.cases ?_ (fun l ↦ ?_) b <;>
        simp [appendCMBlockEquiv, u, e1]
    · refine Fin.cases ?_ (fun k ↦ ?_) a <;> simp [appendCMBlockEquiv, u, e1, norm_sub_rev]
    · refine Fin.cases ?_ (fun l ↦ ?_) b <;> simp [appendCMBlockEquiv, u, e1]
    · simp [appendCMBlockEquiv, u, e1]
  have hspan_eq : affineSpan ℝ (Set.range u) = affineSpan ℝ (Set.range v) := by
    refine le_antisymm ?_ ?_
    · rw [affineSpan_le]
      rintro _ ⟨r, rfl⟩
      rcases h : e1.symm r with k | j
      · simpa [u, h] using subset_affineSpan ℝ (Set.range v) (Set.mem_range_self k)
      · simpa [u, h] using hw j
    · refine affineSpan_mono ℝ ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨e1 (Sum.inl k), by simp [u]⟩
  have hrank :
      (Matrix.fromBlocks (cayleyMengerMatrix v) (distBorderMatrix v w)
        (distBorderMatrix v w)ᵀ (sqDistMatrix w)).rank = (cayleyMengerMatrix v).rank := by
    rw [← hsub, rank_submatrix_equiv_self, cayleyMengerMatrix_rank_eq, cayleyMengerMatrix_rank_eq,
      hspan_eq]
  have hunit : IsUnit (cayleyMengerMatrix v) := isUnit_cayleyMengerMatrix_of_finrank_eq hdim
  exact (Matrix.rank_fromBlocks_eq_rank_iff_of_isUnit₁₁ hunit).mp hrank

/-- Mutual squared distances among points `w : Fin m → V` in an `n`-dimensional Euclidean space
recovered directly from distances to an affine frame `v : Fin (n + 1) → V` via the inverse
Cayley–Menger matrix: `D(w) = Δᵀ * C⁻¹ * Δ`. -/
theorem sqDistMatrix_eq_transpose_mul_inv_cayleyMenger_mul {n m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hdim : Module.finrank ℝ V = n) {v : Fin (n + 1) → V}
    (hspan : affineSpan ℝ (Set.range v) = ⊤) (w : Fin m → V) :
    sqDistMatrix w =
      (distBorderMatrix v w)ᵀ * (cayleyMengerMatrix v)⁻¹ * distBorderMatrix v w := by
  refine sqDistMatrix_eq_transpose_mul_inv_cayleyMenger_mul_of_mem_affineSpan ?_ ?_
  · rw [hspan, AffineSubspace.direction_top, finrank_top, hdim]
  · intro j; rw [hspan]; trivial

/-! ### Interoperability Bridge to `Affine.Simplex.cayleyMengerMatrix` -/

/-- Index permutation moving `0 ↔ Fin.last (n + 1)` and shifting `i.succ ↔ i.castSucc`. -/
private def cmBorderSwapEquiv (n : ℕ) : Fin (n + 2) ≃ Fin (n + 2) where
  toFun := Fin.cases (Fin.last (n + 1)) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv x := by
    refine Fin.cases ?_ (fun i ↦ ?_) x <;> simp
  right_inv x := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> simp

private lemma cayleyMengerMatrix_eq_simplex_submatrix {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : Affine.Simplex ℝ V n) :
    cayleyMengerMatrix s.points =
      s.cayleyMengerMatrix.submatrix (cmBorderSwapEquiv n) (cmBorderSwapEquiv n) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [cmBorderSwapEquiv, dist_eq_norm]

/-- Interoperability bridge: the Cayley–Menger matrix of a simplex `s` defined with border at
index `0` has the same rank as `s.cayleyMengerMatrix` (bordered at `Fin.last`). -/
theorem cayleyMengerMatrix_rank_eq_simplex {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : Affine.Simplex ℝ V n) :
    (cayleyMengerMatrix s.points).rank = s.cayleyMengerMatrix.rank := by
  rw [cayleyMengerMatrix_eq_simplex_submatrix, rank_submatrix_equiv_self]

/-- Interoperability bridge: the determinant of `cayleyMengerMatrix s.points` equals
`s.cayleyMengerDet`. -/
theorem cayleyMengerMatrix_det_eq_simplex_cayleyMengerDet {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (s : Affine.Simplex ℝ V n) :
    (cayleyMengerMatrix s.points).det = s.cayleyMengerDet := by
  rw [cayleyMengerMatrix_eq_simplex_submatrix, Matrix.det_submatrix_equiv_self,
    Affine.Simplex.cayleyMengerDet_def]

end

end Papers.arxiv_2403_00698
