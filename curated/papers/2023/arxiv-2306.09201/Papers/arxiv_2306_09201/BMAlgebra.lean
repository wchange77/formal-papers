module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Tian, Misha E. Kilmer, Eric Miller,
   Abani Patra, "Tensor BM-Decomposition for Compression and Analysis of Video Data",
   arXiv:2306.09201 (v1), https://arxiv.org/abs/2306.09201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Third-Order Tensor Operations and the Bhattacharya–Mesner Algebra

This module formalizes the foundational tensor operations, matrix/vector flattenings, Frobenius
norm, Bhattacharya–Mesner (BM) product, BM-outer product, BM-rank, and cyclic tensor transposes
from Section 2 of Fan Tian, Misha E. Kilmer, Eric Miller, and Abani Patra,
*Tensor BM-Decomposition for Compression and Analysis of Video Data* (`arXiv:2306.09201v1`).
All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09201.Tensor3`, `Papers.arxiv_2306_09201.Tensor4`,
  `Papers.arxiv_2306_09201.ones3`, `Papers.arxiv_2306_09201.ones4`,
  `Papers.arxiv_2306_09201.onesMat`: third- and fourth-order arrays and all-ones arrays.
- `Papers.arxiv_2306_09201.lateralSlice`, `Papers.arxiv_2306_09201.frontalSlice`,
  `Papers.arxiv_2306_09201.horizontalSlice`, `Papers.arxiv_2306_09201.tubeFiber`, together
  with `squeeze*` / `unsqueeze*` conversions and direct matrix/vector extractors
  `lateralMat`, `frontalMat`, `horizontalMat`, and `tubeVec`.
- `Papers.arxiv_2306_09201.colMajorEquiv`, `Papers.arxiv_2306_09201.vecMat`,
  `Papers.arxiv_2306_09201.reshapeMat`, `Papers.arxiv_2306_09201.vecLinearEquiv`:
  column-major matrix vectorization and reshaping.
- `Papers.arxiv_2306_09201.rowMajor3Equiv`, `Papers.arxiv_2306_09201.tvec`,
  `Papers.arxiv_2306_09201.tfold`, `Papers.arxiv_2306_09201.tvecLinearEquiv`:
  row-major tube-stacking tensor vectorization and folding.
- `Papers.arxiv_2306_09201.matBlock`, `Papers.arxiv_2306_09201.matOp`:
  tube-wise coefficient blocks and block-diagonal flattening operator.
- `Papers.arxiv_2306_09201.bmp`, `Papers.arxiv_2306_09201.bmOuter`,
  `Papers.arxiv_2306_09201.bmRank`: Bhattacharya–Mesner product, BM-outer product, outer-slice
  decomposition, ALS matrix-vector identities, and BM-rank bounds.
- `Papers.arxiv_2306_09201.transpose3`, `Papers.arxiv_2306_09201.transpose3Sq`:
  cyclic third-order tensor transposes and invariance of `bmp` and `bmRank`.
- `Papers.arxiv_2306_09201.frobNormSq3`, `Papers.arxiv_2306_09201.frobNorm3`,
  `Papers.arxiv_2306_09201.tvecEuclidean`, `Papers.arxiv_2306_09201.tvecEuclideanEquiv`:
  third-order Frobenius norm and slicewise/vectorized isometry identities.

## Source correspondence

- `bmp_paper.tex`, lines 76–115 (Section 2, Figure 1): third-order slices, tube fibers, and
  `squeeze` operations.
- `bmp_paper.tex`, lines 114–197 (Section 2, Figure 2): `vec`, `reshape`, `Tvec`, `Tfold`,
  block-diagonal `Mat`, and tensor Frobenius norm.
- `bmp_paper.tex`, lines 199–276 (Subsection 2.1, Figure 3, Definitions 2.1–2.3, Eq. (2.2),
  Remark 1): BM-product, BM-outer product expansion, BM-rank, and cyclic tensor transposes.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_09201

open scoped Matrix Matrix.Norms.Frobenius

/-! ### Carriers and all-ones arrays -/

/-- A third-order tensor of dimensions `m × p × n` over `R`. -/
abbrev Tensor3 (m p n : ℕ) (R : Type*) := Fin m → Fin p → Fin n → R

/-- A fourth-order tensor of dimensions `m × p × n × q` over `R`. -/
abbrev Tensor4 (m p n q : ℕ) (R : Type*) := Fin m → Fin p → Fin n → Fin q → R

/-- The `m × p × n` third-order tensor whose entries are all `1`. -/
def ones3 (m p n : ℕ) (R : Type*) [One R] : Tensor3 m p n R := fun _ _ _ ↦ 1
theorem ones3_def (m p n : ℕ) (R : Type*) [One R] : ones3 m p n R = fun _ _ _ ↦ 1 := rfl
@[simp, grind =] theorem ones3_apply {m p n : ℕ} {R : Type*} [One R] (i : Fin m) (j : Fin p)
    (k : Fin n) : ones3 m p n R i j k = 1 := rfl

/-- The `m × p × n × q` fourth-order tensor whose entries are all `1`. -/
def ones4 (m p n q : ℕ) (R : Type*) [One R] : Tensor4 m p n q R := fun _ _ _ _ ↦ 1
theorem ones4_def (m p n q : ℕ) (R : Type*) [One R] : ones4 m p n q R = fun _ _ _ _ ↦ 1 := rfl
@[simp, grind =] theorem ones4_apply {m p n q : ℕ} {R : Type*} [One R]
    (i : Fin m) (j : Fin p) (k : Fin n) (z : Fin q) : ones4 m p n q R i j k z = 1 := rfl

/-- The `m × n` matrix whose entries are all `1`. -/
def onesMat (m n : ℕ) (R : Type*) [One R] : Matrix (Fin m) (Fin n) R := Matrix.of fun _ _ ↦ 1
theorem onesMat_def (m n : ℕ) (R : Type*) [One R] : onesMat m n R = Matrix.of fun _ _ ↦ 1 := rfl
@[simp, grind =] theorem onesMat_apply {m n : ℕ} {R : Type*} [One R] (i : Fin m) (j : Fin n) :
    onesMat m n R i j = 1 := rfl

/-! ### Slices, tube fibers, and squeeze/unsqueeze operations -/

section Slices

variable {m p n : ℕ} {R S : Type*}

/-- The `j`-th lateral slice `X_{:, j, :}` of a third-order tensor `X`, as an `m × 1 × n` tensor. -/
def lateralSlice (X : Tensor3 m p n R) (j : Fin p) : Tensor3 m 1 n R := fun i _ k ↦ X i j k
theorem lateralSlice_def (X : Tensor3 m p n R) (j : Fin p) :
    lateralSlice X j = fun i _ k ↦ X i j k := rfl
@[simp, grind =] theorem lateralSlice_apply (X : Tensor3 m p n R) (j : Fin p) (i : Fin m)
    (u : Fin 1) (k : Fin n) : lateralSlice X j i u k = X i j k := rfl

/-- The `k`-th frontal slice `X_{:, :, k}` of a third-order tensor `X`, as an `m × p × 1` tensor. -/
def frontalSlice (X : Tensor3 m p n R) (k : Fin n) : Tensor3 m p 1 R := fun i j _ ↦ X i j k
theorem frontalSlice_def (X : Tensor3 m p n R) (k : Fin n) :
    frontalSlice X k = fun i j _ ↦ X i j k := rfl
@[simp, grind =] theorem frontalSlice_apply (X : Tensor3 m p n R) (k : Fin n) (i : Fin m)
    (j : Fin p) (u : Fin 1) : frontalSlice X k i j u = X i j k := rfl

/-- The `i`-th horizontal slice `X_{i, :, :}` of `X`, as a `1 × p × n` tensor. -/
def horizontalSlice (X : Tensor3 m p n R) (i : Fin m) : Tensor3 1 p n R := fun _ j k ↦ X i j k
theorem horizontalSlice_def (X : Tensor3 m p n R) (i : Fin m) :
    horizontalSlice X i = fun _ j k ↦ X i j k := rfl
@[simp, grind =] theorem horizontalSlice_apply (X : Tensor3 m p n R) (i : Fin m) (u : Fin 1)
    (j : Fin p) (k : Fin n) : horizontalSlice X i u j k = X i j k := rfl

/-- The `(i, j)`-th tube fiber `X_{i, j, :}` of `X`, as a `1 × 1 × n` tensor. -/
def tubeFiber (X : Tensor3 m p n R) (i : Fin m) (j : Fin p) : Tensor3 1 1 n R := fun _ _ k ↦ X i j k
theorem tubeFiber_def (X : Tensor3 m p n R) (i : Fin m) (j : Fin p) :
    tubeFiber X i j = fun _ _ k ↦ X i j k := rfl
@[simp, grind =] theorem tubeFiber_apply (X : Tensor3 m p n R) (i : Fin m) (j : Fin p)
    (u v : Fin 1) (k : Fin n) : tubeFiber X i j u v k = X i j k := rfl

/-- Converts an `m × 1 × n` lateral slice tensor into an `m × n` matrix. -/
def squeezeLateral (A : Tensor3 m 1 n R) : Matrix (Fin m) (Fin n) R := Matrix.of fun i k ↦ A i 0 k
theorem squeezeLateral_def (A : Tensor3 m 1 n R) :
    squeezeLateral A = Matrix.of fun i k ↦ A i 0 k := rfl
@[simp, grind =] theorem squeezeLateral_apply (A : Tensor3 m 1 n R) (i : Fin m) (k : Fin n) :
    squeezeLateral A i k = A i 0 k := rfl

/-- Embeds an `m × n` matrix as an `m × 1 × n` lateral slice tensor. -/
def unsqueezeLateral (M : Matrix (Fin m) (Fin n) R) : Tensor3 m 1 n R := fun i _ k ↦ M i k
theorem unsqueezeLateral_def (M : Matrix (Fin m) (Fin n) R) :
    unsqueezeLateral M = fun i _ k ↦ M i k := rfl
@[simp, grind =] theorem unsqueezeLateral_apply (M : Matrix (Fin m) (Fin n) R) (i : Fin m)
    (u : Fin 1) (k : Fin n) : unsqueezeLateral M i u k = M i k := rfl
/-- Squeezing an unsqueezed lateral matrix recovers the original matrix. -/
@[simp, grind =] theorem squeezeLateral_unsqueezeLateral (M : Matrix (Fin m) (Fin n) R) :
    squeezeLateral (unsqueezeLateral M) = M := by ext; rfl
/-- Unsqueezing a squeezed lateral slice recovers the original `m × 1 × n` tensor. -/
@[simp, grind =] theorem unsqueezeLateral_squeezeLateral (A : Tensor3 m 1 n R) :
    unsqueezeLateral (squeezeLateral A) = A := by
  ext i u k; rw [unsqueezeLateral_apply, squeezeLateral_apply, Fin.eq_zero u]

/-- Converts an `m × p × 1` frontal slice tensor into an `m × p` matrix. -/
def squeezeFrontal (B : Tensor3 m p 1 R) : Matrix (Fin m) (Fin p) R := Matrix.of fun i j ↦ B i j 0
theorem squeezeFrontal_def (B : Tensor3 m p 1 R) :
    squeezeFrontal B = Matrix.of fun i j ↦ B i j 0 := rfl
@[simp, grind =] theorem squeezeFrontal_apply (B : Tensor3 m p 1 R) (i : Fin m) (j : Fin p) :
    squeezeFrontal B i j = B i j 0 := rfl

/-- Embeds an `m × p` matrix as an `m × p × 1` frontal slice tensor. -/
def unsqueezeFrontal (M : Matrix (Fin m) (Fin p) R) : Tensor3 m p 1 R := fun i j _ ↦ M i j
theorem unsqueezeFrontal_def (M : Matrix (Fin m) (Fin p) R) :
    unsqueezeFrontal M = fun i j _ ↦ M i j := rfl
@[simp, grind =] theorem unsqueezeFrontal_apply (M : Matrix (Fin m) (Fin p) R) (i : Fin m)
    (j : Fin p) (u : Fin 1) : unsqueezeFrontal M i j u = M i j := rfl
/-- Squeezing an unsqueezed frontal matrix recovers the original matrix. -/
@[simp, grind =] theorem squeezeFrontal_unsqueezeFrontal (M : Matrix (Fin m) (Fin p) R) :
    squeezeFrontal (unsqueezeFrontal M) = M := by ext; rfl
/-- Unsqueezing a squeezed frontal slice recovers the original `m × p × 1` tensor. -/
@[simp, grind =] theorem unsqueezeFrontal_squeezeFrontal (B : Tensor3 m p 1 R) :
    unsqueezeFrontal (squeezeFrontal B) = B := by
  ext i j u; rw [unsqueezeFrontal_apply, squeezeFrontal_apply, Fin.eq_zero u]

/-- Converts a `1 × p × n` horizontal slice tensor into a `p × n` matrix. -/
def squeezeHorizontal (C : Tensor3 1 p n R) : Matrix (Fin p) (Fin n) R :=
  Matrix.of fun j k ↦ C 0 j k
theorem squeezeHorizontal_def (C : Tensor3 1 p n R) :
    squeezeHorizontal C = Matrix.of fun j k ↦ C 0 j k := rfl
@[simp, grind =] theorem squeezeHorizontal_apply (C : Tensor3 1 p n R) (j : Fin p) (k : Fin n) :
    squeezeHorizontal C j k = C 0 j k := rfl

/-- Embeds a `p × n` matrix as a `1 × p × n` horizontal slice tensor. -/
def unsqueezeHorizontal (M : Matrix (Fin p) (Fin n) R) : Tensor3 1 p n R := fun _ j k ↦ M j k
theorem unsqueezeHorizontal_def (M : Matrix (Fin p) (Fin n) R) :
    unsqueezeHorizontal M = fun _ j k ↦ M j k := rfl
@[simp, grind =] theorem unsqueezeHorizontal_apply (M : Matrix (Fin p) (Fin n) R) (u : Fin 1)
    (j : Fin p) (k : Fin n) : unsqueezeHorizontal M u j k = M j k := rfl
/-- Squeezing an unsqueezed horizontal matrix recovers the original matrix. -/
@[simp, grind =] theorem squeezeHorizontal_unsqueezeHorizontal (M : Matrix (Fin p) (Fin n) R) :
    squeezeHorizontal (unsqueezeHorizontal M) = M := by ext; rfl
/-- Unsqueezing a squeezed horizontal slice recovers the original `1 × p × n` tensor. -/
@[simp, grind =] theorem unsqueezeHorizontal_squeezeHorizontal (C : Tensor3 1 p n R) :
    unsqueezeHorizontal (squeezeHorizontal C) = C := by
  ext u j k; rw [unsqueezeHorizontal_apply, squeezeHorizontal_apply, Fin.eq_zero u]

/-- Converts a `1 × 1 × n` tube fiber into a vector of length `n`. -/
def squeezeTube (v : Tensor3 1 1 n R) : Fin n → R := fun k ↦ v 0 0 k
theorem squeezeTube_def (v : Tensor3 1 1 n R) : squeezeTube v = fun k ↦ v 0 0 k := rfl
@[simp, grind =] theorem squeezeTube_apply (v : Tensor3 1 1 n R) (k : Fin n) :
    squeezeTube v k = v 0 0 k := rfl

/-- Embeds a vector of length `n` as a `1 × 1 × n` tube fiber. -/
def unsqueezeTube (v : Fin n → R) : Tensor3 1 1 n R := fun _ _ k ↦ v k
theorem unsqueezeTube_def (v : Fin n → R) : unsqueezeTube v = fun _ _ k ↦ v k := rfl
@[simp, grind =] theorem unsqueezeTube_apply (v : Fin n → R) (u w : Fin 1) (k : Fin n) :
    unsqueezeTube v u w k = v k := rfl
/-- Squeezing an unsqueezed tube vector recovers the original vector. -/
@[simp, grind =] theorem squeezeTube_unsqueezeTube (v : Fin n → R) :
    squeezeTube (unsqueezeTube v) = v := rfl
/-- Unsqueezing a squeezed tube fiber recovers the original `1 × 1 × n` tensor. -/
@[simp, grind =] theorem unsqueezeTube_squeezeTube (v : Tensor3 1 1 n R) :
    unsqueezeTube (squeezeTube v) = v := by
  ext u w k; rw [unsqueezeTube_apply, squeezeTube_apply, Fin.eq_zero u, Fin.eq_zero w]

/-- Direct extraction of the `j`-th lateral slice of `X` as an `m × n` matrix. -/
def lateralMat (X : Tensor3 m p n R) (j : Fin p) : Matrix (Fin m) (Fin n) R :=
  squeezeLateral (lateralSlice X j)
theorem lateralMat_def (X : Tensor3 m p n R) (j : Fin p) :
    lateralMat X j = squeezeLateral (lateralSlice X j) := rfl
@[simp, grind =] theorem lateralMat_apply (X : Tensor3 m p n R) (j : Fin p) (i : Fin m)
    (k : Fin n) : lateralMat X j i k = X i j k := rfl
@[simp, grind =] theorem unsqueezeLateral_lateralMat (X : Tensor3 m p n R) (j : Fin p) :
    unsqueezeLateral (lateralMat X j) = lateralSlice X j := by
  rw [lateralMat_def, unsqueezeLateral_squeezeLateral]

/-- Direct extraction of the `k`-th frontal slice of `X` as an `m × p` matrix. -/
def frontalMat (X : Tensor3 m p n R) (k : Fin n) : Matrix (Fin m) (Fin p) R :=
  squeezeFrontal (frontalSlice X k)
theorem frontalMat_def (X : Tensor3 m p n R) (k : Fin n) :
    frontalMat X k = squeezeFrontal (frontalSlice X k) := rfl
@[simp, grind =] theorem frontalMat_apply (X : Tensor3 m p n R) (k : Fin n) (i : Fin m)
    (j : Fin p) : frontalMat X k i j = X i j k := rfl
@[simp, grind =] theorem unsqueezeFrontal_frontalMat (X : Tensor3 m p n R) (k : Fin n) :
    unsqueezeFrontal (frontalMat X k) = frontalSlice X k := by
  rw [frontalMat_def, unsqueezeFrontal_squeezeFrontal]

/-- Direct extraction of the `i`-th horizontal slice of `X` as a `p × n` matrix. -/
def horizontalMat (X : Tensor3 m p n R) (i : Fin m) : Matrix (Fin p) (Fin n) R :=
  squeezeHorizontal (horizontalSlice X i)
theorem horizontalMat_def (X : Tensor3 m p n R) (i : Fin m) :
    horizontalMat X i = squeezeHorizontal (horizontalSlice X i) := rfl
@[simp, grind =] theorem horizontalMat_apply (X : Tensor3 m p n R) (i : Fin m) (j : Fin p)
    (k : Fin n) : horizontalMat X i j k = X i j k := rfl
@[simp, grind =] theorem unsqueezeHorizontal_horizontalMat (X : Tensor3 m p n R) (i : Fin m) :
    unsqueezeHorizontal (horizontalMat X i) = horizontalSlice X i := by
  rw [horizontalMat_def, unsqueezeHorizontal_squeezeHorizontal]

/-- Direct extraction of the `(i, j)`-th tube fiber of `X` as a vector of length `n`. -/
def tubeVec (X : Tensor3 m p n R) (i : Fin m) (j : Fin p) : Fin n → R :=
  squeezeTube (tubeFiber X i j)
theorem tubeVec_def (X : Tensor3 m p n R) (i : Fin m) (j : Fin p) :
    tubeVec X i j = squeezeTube (tubeFiber X i j) := rfl
@[simp, grind =] theorem tubeVec_apply (X : Tensor3 m p n R) (i : Fin m) (j : Fin p) (k : Fin n) :
    tubeVec X i j k = X i j k := rfl
@[simp, grind =] theorem unsqueezeTube_tubeVec (X : Tensor3 m p n R) (i : Fin m) (j : Fin p) :
    unsqueezeTube (tubeVec X i j) = tubeFiber X i j := by
  rw [tubeVec_def, unsqueezeTube_squeezeTube]

@[simp] theorem lateralSlice_zero [Zero R] (j : Fin p) :
    lateralSlice (0 : Tensor3 m p n R) j = 0 := rfl
theorem lateralSlice_add [Add R] (X Y : Tensor3 m p n R) (j : Fin p) :
    lateralSlice (X + Y) j = lateralSlice X j + lateralSlice Y j := rfl
theorem lateralSlice_sub [Sub R] (X Y : Tensor3 m p n R) (j : Fin p) :
    lateralSlice (X - Y) j = lateralSlice X j - lateralSlice Y j := rfl
theorem lateralSlice_smul [SMul S R] (c : S) (X : Tensor3 m p n R) (j : Fin p) :
    lateralSlice (c • X) j = c • lateralSlice X j := rfl

@[simp] theorem frontalSlice_zero [Zero R] (k : Fin n) :
    frontalSlice (0 : Tensor3 m p n R) k = 0 := rfl
theorem frontalSlice_add [Add R] (X Y : Tensor3 m p n R) (k : Fin n) :
    frontalSlice (X + Y) k = frontalSlice X k + frontalSlice Y k := rfl
theorem frontalSlice_sub [Sub R] (X Y : Tensor3 m p n R) (k : Fin n) :
    frontalSlice (X - Y) k = frontalSlice X k - frontalSlice Y k := rfl
theorem frontalSlice_smul [SMul S R] (c : S) (X : Tensor3 m p n R) (k : Fin n) :
    frontalSlice (c • X) k = c • frontalSlice X k := rfl

@[simp] theorem horizontalSlice_zero [Zero R] (i : Fin m) :
    horizontalSlice (0 : Tensor3 m p n R) i = 0 := rfl
theorem horizontalSlice_add [Add R] (X Y : Tensor3 m p n R) (i : Fin m) :
    horizontalSlice (X + Y) i = horizontalSlice X i + horizontalSlice Y i := rfl
theorem horizontalSlice_sub [Sub R] (X Y : Tensor3 m p n R) (i : Fin m) :
    horizontalSlice (X - Y) i = horizontalSlice X i - horizontalSlice Y i := rfl
theorem horizontalSlice_smul [SMul S R] (c : S) (X : Tensor3 m p n R) (i : Fin m) :
    horizontalSlice (c • X) i = c • horizontalSlice X i := rfl

@[simp] theorem tubeFiber_zero [Zero R] (i : Fin m) (j : Fin p) :
    tubeFiber (0 : Tensor3 m p n R) i j = 0 := rfl
theorem tubeFiber_add [Add R] (X Y : Tensor3 m p n R) (i : Fin m) (j : Fin p) :
    tubeFiber (X + Y) i j = tubeFiber X i j + tubeFiber Y i j := rfl
theorem tubeFiber_sub [Sub R] (X Y : Tensor3 m p n R) (i : Fin m) (j : Fin p) :
    tubeFiber (X - Y) i j = tubeFiber X i j - tubeFiber Y i j := rfl
theorem tubeFiber_smul [SMul S R] (c : S) (X : Tensor3 m p n R) (i : Fin m) (j : Fin p) :
    tubeFiber (c • X) i j = c • tubeFiber X i j := rfl

@[simp] theorem squeezeLateral_zero [Zero R] : squeezeLateral (0 : Tensor3 m 1 n R) = 0 := by
  ext; rfl
theorem squeezeLateral_add [Add R] (A B : Tensor3 m 1 n R) :
    squeezeLateral (A + B) = squeezeLateral A + squeezeLateral B := by ext; rfl
theorem squeezeLateral_sub [Sub R] (A B : Tensor3 m 1 n R) :
    squeezeLateral (A - B) = squeezeLateral A - squeezeLateral B := by ext; rfl
theorem squeezeLateral_smul [SMul S R] (c : S) (A : Tensor3 m 1 n R) :
    squeezeLateral (c • A) = c • squeezeLateral A := by ext; rfl

@[simp] theorem unsqueezeLateral_zero [Zero R] :
    unsqueezeLateral (0 : Matrix (Fin m) (Fin n) R) = 0 := rfl
theorem unsqueezeLateral_add [Add R] (M N : Matrix (Fin m) (Fin n) R) :
    unsqueezeLateral (M + N) = unsqueezeLateral M + unsqueezeLateral N := rfl
theorem unsqueezeLateral_sub [Sub R] (M N : Matrix (Fin m) (Fin n) R) :
    unsqueezeLateral (M - N) = unsqueezeLateral M - unsqueezeLateral N := rfl
theorem unsqueezeLateral_smul [SMul S R] (c : S) (M : Matrix (Fin m) (Fin n) R) :
    unsqueezeLateral (c • M) = c • unsqueezeLateral M := rfl

@[simp] theorem squeezeFrontal_zero [Zero R] : squeezeFrontal (0 : Tensor3 m p 1 R) = 0 := by
  ext; rfl
theorem squeezeFrontal_add [Add R] (A B : Tensor3 m p 1 R) :
    squeezeFrontal (A + B) = squeezeFrontal A + squeezeFrontal B := by ext; rfl
theorem squeezeFrontal_sub [Sub R] (A B : Tensor3 m p 1 R) :
    squeezeFrontal (A - B) = squeezeFrontal A - squeezeFrontal B := by ext; rfl
theorem squeezeFrontal_smul [SMul S R] (c : S) (A : Tensor3 m p 1 R) :
    squeezeFrontal (c • A) = c • squeezeFrontal A := by ext; rfl

@[simp] theorem unsqueezeFrontal_zero [Zero R] :
    unsqueezeFrontal (0 : Matrix (Fin m) (Fin p) R) = 0 := rfl
theorem unsqueezeFrontal_add [Add R] (M N : Matrix (Fin m) (Fin p) R) :
    unsqueezeFrontal (M + N) = unsqueezeFrontal M + unsqueezeFrontal N := rfl
theorem unsqueezeFrontal_sub [Sub R] (M N : Matrix (Fin m) (Fin p) R) :
    unsqueezeFrontal (M - N) = unsqueezeFrontal M - unsqueezeFrontal N := rfl
theorem unsqueezeFrontal_smul [SMul S R] (c : S) (M : Matrix (Fin m) (Fin p) R) :
    unsqueezeFrontal (c • M) = c • unsqueezeFrontal M := rfl

@[simp] theorem squeezeHorizontal_zero [Zero R] : squeezeHorizontal (0 : Tensor3 1 p n R) = 0 := by
  ext; rfl
theorem squeezeHorizontal_add [Add R] (A B : Tensor3 1 p n R) :
    squeezeHorizontal (A + B) = squeezeHorizontal A + squeezeHorizontal B := by ext; rfl
theorem squeezeHorizontal_sub [Sub R] (A B : Tensor3 1 p n R) :
    squeezeHorizontal (A - B) = squeezeHorizontal A - squeezeHorizontal B := by ext; rfl
theorem squeezeHorizontal_smul [SMul S R] (c : S) (A : Tensor3 1 p n R) :
    squeezeHorizontal (c • A) = c • squeezeHorizontal A := by ext; rfl

@[simp] theorem unsqueezeHorizontal_zero [Zero R] :
    unsqueezeHorizontal (0 : Matrix (Fin p) (Fin n) R) = 0 := rfl
theorem unsqueezeHorizontal_add [Add R] (M N : Matrix (Fin p) (Fin n) R) :
    unsqueezeHorizontal (M + N) = unsqueezeHorizontal M + unsqueezeHorizontal N := rfl
theorem unsqueezeHorizontal_sub [Sub R] (M N : Matrix (Fin p) (Fin n) R) :
    unsqueezeHorizontal (M - N) = unsqueezeHorizontal M - unsqueezeHorizontal N := rfl
theorem unsqueezeHorizontal_smul [SMul S R] (c : S) (M : Matrix (Fin p) (Fin n) R) :
    unsqueezeHorizontal (c • M) = c • unsqueezeHorizontal M := rfl

@[simp] theorem squeezeTube_zero [Zero R] : squeezeTube (0 : Tensor3 1 1 n R) = 0 := rfl
theorem squeezeTube_add [Add R] (u v : Tensor3 1 1 n R) :
    squeezeTube (u + v) = squeezeTube u + squeezeTube v := rfl
theorem squeezeTube_sub [Sub R] (u v : Tensor3 1 1 n R) :
    squeezeTube (u - v) = squeezeTube u - squeezeTube v := rfl
theorem squeezeTube_smul [SMul S R] (c : S) (u : Tensor3 1 1 n R) :
    squeezeTube (c • u) = c • squeezeTube u := rfl

@[simp] theorem unsqueezeTube_zero [Zero R] : unsqueezeTube (0 : Fin n → R) = 0 := rfl
theorem unsqueezeTube_add [Add R] (u v : Fin n → R) :
    unsqueezeTube (u + v) = unsqueezeTube u + unsqueezeTube v := rfl
theorem unsqueezeTube_sub [Sub R] (u v : Fin n → R) :
    unsqueezeTube (u - v) = unsqueezeTube u - unsqueezeTube v := rfl
theorem unsqueezeTube_smul [SMul S R] (c : S) (u : Fin n → R) :
    unsqueezeTube (c • u) = c • unsqueezeTube u := rfl

@[simp] theorem lateralMat_zero [Zero R] (j : Fin p) :
    lateralMat (0 : Tensor3 m p n R) j = 0 := by ext; rfl
theorem lateralMat_add [Add R] (X Y : Tensor3 m p n R) (j : Fin p) :
    lateralMat (X + Y) j = lateralMat X j + lateralMat Y j := by ext; rfl
theorem lateralMat_sub [Sub R] (X Y : Tensor3 m p n R) (j : Fin p) :
    lateralMat (X - Y) j = lateralMat X j - lateralMat Y j := by ext; rfl
theorem lateralMat_smul [SMul S R] (c : S) (X : Tensor3 m p n R) (j : Fin p) :
    lateralMat (c • X) j = c • lateralMat X j := by ext; rfl

@[simp] theorem frontalMat_zero [Zero R] (k : Fin n) :
    frontalMat (0 : Tensor3 m p n R) k = 0 := by ext; rfl
theorem frontalMat_add [Add R] (X Y : Tensor3 m p n R) (k : Fin n) :
    frontalMat (X + Y) k = frontalMat X k + frontalMat Y k := by ext; rfl
theorem frontalMat_sub [Sub R] (X Y : Tensor3 m p n R) (k : Fin n) :
    frontalMat (X - Y) k = frontalMat X k - frontalMat Y k := by ext; rfl
theorem frontalMat_smul [SMul S R] (c : S) (X : Tensor3 m p n R) (k : Fin n) :
    frontalMat (c • X) k = c • frontalMat X k := by ext; rfl

@[simp] theorem horizontalMat_zero [Zero R] (i : Fin m) :
    horizontalMat (0 : Tensor3 m p n R) i = 0 := by ext; rfl
theorem horizontalMat_add [Add R] (X Y : Tensor3 m p n R) (i : Fin m) :
    horizontalMat (X + Y) i = horizontalMat X i + horizontalMat Y i := by ext; rfl
theorem horizontalMat_sub [Sub R] (X Y : Tensor3 m p n R) (i : Fin m) :
    horizontalMat (X - Y) i = horizontalMat X i - horizontalMat Y i := by ext; rfl
theorem horizontalMat_smul [SMul S R] (c : S) (X : Tensor3 m p n R) (i : Fin m) :
    horizontalMat (c • X) i = c • horizontalMat X i := by ext; rfl

@[simp] theorem tubeVec_zero [Zero R] (i : Fin m) (j : Fin p) :
    tubeVec (0 : Tensor3 m p n R) i j = 0 := rfl
theorem tubeVec_add [Add R] (X Y : Tensor3 m p n R) (i : Fin m) (j : Fin p) :
    tubeVec (X + Y) i j = tubeVec X i j + tubeVec Y i j := rfl
theorem tubeVec_sub [Sub R] (X Y : Tensor3 m p n R) (i : Fin m) (j : Fin p) :
    tubeVec (X - Y) i j = tubeVec X i j - tubeVec Y i j := rfl
theorem tubeVec_smul [SMul S R] (c : S) (X : Tensor3 m p n R) (i : Fin m) (j : Fin p) :
    tubeVec (c • X) i j = c • tubeVec X i j := rfl

end Slices

/-! ### Column-major matrix vectorization and row-major tensor unfolding -/

section Vectorization

variable {m p n : ℕ} {R S : Type*}

/-- Column-major index equivalence `Fin m × Fin n ≃ Fin (m * n)` sending `(i, k)` to linear index
`k * m + i`. -/
def colMajorEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) :=
  (Equiv.prodComm (Fin m) (Fin n)).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m)))
theorem colMajorEquiv_def (m n : ℕ) :
    colMajorEquiv m n =
      (Equiv.prodComm (Fin m) (Fin n)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))) := rfl
/-- The underlying natural number value of `colMajorEquiv m n (i, k)` is `k * m + i`. -/
@[simp] theorem val_colMajorEquiv (i : Fin m) (k : Fin n) :
    (colMajorEquiv m n (i, k)).val = k.val * m + i.val := by
  simp [colMajorEquiv, Nat.mul_comm, Nat.add_comm]

/-- Column-major vectorization of an `m × n` matrix into a vector of length `m * n`. -/
def vecMat (A : Matrix (Fin m) (Fin n) R) : Fin (m * n) → R :=
  fun idx ↦ A ((colMajorEquiv m n).symm idx).1 ((colMajorEquiv m n).symm idx).2
theorem vecMat_def (A : Matrix (Fin m) (Fin n) R) :
    vecMat A = fun idx ↦ A ((colMajorEquiv m n).symm idx).1 ((colMajorEquiv m n).symm idx).2 := rfl

/-- Reshapes a vector of length `m * n` into an `m × n` matrix in column-major order. -/
def reshapeMat (m n : ℕ) (v : Fin (m * n) → R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i k ↦ v (colMajorEquiv m n (i, k))
theorem reshapeMat_def (m n : ℕ) (v : Fin (m * n) → R) :
    reshapeMat m n v = Matrix.of fun i k ↦ v (colMajorEquiv m n (i, k)) := rfl
@[simp, grind =] theorem vecMat_colMajorEquiv (A : Matrix (Fin m) (Fin n) R) (i : Fin m)
    (k : Fin n) : vecMat A (colMajorEquiv m n (i, k)) = A i k := by simp [vecMat]
@[simp, grind =] theorem reshapeMat_apply (m n : ℕ) (v : Fin (m * n) → R) (i : Fin m) (k : Fin n) :
    reshapeMat m n v i k = v (colMajorEquiv m n (i, k)) := rfl
/-- Vectorizing a reshaped vector recovers the original vector. -/
@[simp, grind =] theorem vecMat_reshapeMat (v : Fin (m * n) → R) :
    vecMat (reshapeMat m n v) = v := by ext idx; simp [vecMat]
/-- Reshaping a vectorized matrix recovers the original matrix. -/
@[simp, grind =] theorem reshapeMat_vecMat (A : Matrix (Fin m) (Fin n) R) :
    reshapeMat m n (vecMat A) = A := by ext; simp

@[simp] theorem vecMat_zero [Zero R] : vecMat (0 : Matrix (Fin m) (Fin n) R) = 0 := rfl
theorem vecMat_add [Add R] (A B : Matrix (Fin m) (Fin n) R) :
    vecMat (A + B) = vecMat A + vecMat B := rfl
theorem vecMat_sub [Sub R] (A B : Matrix (Fin m) (Fin n) R) :
    vecMat (A - B) = vecMat A - vecMat B := rfl
theorem vecMat_smul [SMul S R] (c : S) (A : Matrix (Fin m) (Fin n) R) :
    vecMat (c • A) = c • vecMat A := rfl

@[simp] theorem reshapeMat_zero (m n : ℕ) [Zero R] :
    reshapeMat m n (0 : Fin (m * n) → R) = 0 := by ext; rfl
theorem reshapeMat_add (m n : ℕ) [Add R] (u v : Fin (m * n) → R) :
    reshapeMat m n (u + v) = reshapeMat m n u + reshapeMat m n v := by ext; rfl
theorem reshapeMat_sub (m n : ℕ) [Sub R] (u v : Fin (m * n) → R) :
    reshapeMat m n (u - v) = reshapeMat m n u - reshapeMat m n v := by ext; rfl
theorem reshapeMat_smul (m n : ℕ) [SMul S R] (c : S) (v : Fin (m * n) → R) :
    reshapeMat m n (c • v) = c • reshapeMat m n v := by ext; rfl

/-- Linear equivalence between `m × n` matrices and length-`(m * n)` vectors via `vecMat`. -/
def vecLinearEquiv (m n : ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] (Fin (m * n) → R) where
  toFun := vecMat
  invFun := reshapeMat m n
  left_inv := reshapeMat_vecMat
  right_inv := vecMat_reshapeMat
  map_add' := vecMat_add
  map_smul' := vecMat_smul
@[simp] theorem vecLinearEquiv_apply [Semiring R] (A : Matrix (Fin m) (Fin n) R) :
    vecLinearEquiv m n R A = vecMat A := rfl
@[simp] theorem vecLinearEquiv_symm_apply [Semiring R] (v : Fin (m * n) → R) :
    (vecLinearEquiv m n R).symm v = reshapeMat m n v := rfl

/-- Row-major three-index equivalence `((Fin m × Fin p) × Fin n) ≃ Fin (m * p * n)` sending
`((i, j), k)` to linear index `(i * p + j) * n + k`. -/
def rowMajor3Equiv (m p n : ℕ) : (Fin m × Fin p) × Fin n ≃ Fin (m * p * n) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin n))).trans finProdFinEquiv
theorem rowMajor3Equiv_def (m p n : ℕ) :
    rowMajor3Equiv m p n =
      (finProdFinEquiv.prodCongr (Equiv.refl (Fin n))).trans finProdFinEquiv := rfl
/-- The natural number value of `rowMajor3Equiv m p n ((i, j), k)` is `(i * p + j) * n + k`. -/
@[simp] theorem val_rowMajor3Equiv (i : Fin m) (j : Fin p) (k : Fin n) :
    (rowMajor3Equiv m p n ((i, j), k)).val = (i.val * p + j.val) * n + k.val := by
  simp [rowMajor3Equiv]; ring

/-- Tube-stacking row-major vectorization of an `m × p × n` tensor into `Fin (m * p * n) → R`. -/
def tvec (X : Tensor3 m p n R) : Fin (m * p * n) → R :=
  fun idx ↦
    let q := (rowMajor3Equiv m p n).symm idx
    X q.1.1 q.1.2 q.2
theorem tvec_def (X : Tensor3 m p n R) :
    tvec X = fun idx ↦
      let q := (rowMajor3Equiv m p n).symm idx
      X q.1.1 q.1.2 q.2 := rfl

/-- Folds a vector in `Fin (m * p * n) → R` back into an `m × p × n` third-order tensor. -/
def tfold (m p n : ℕ) (v : Fin (m * p * n) → R) : Tensor3 m p n R :=
  fun i j k ↦ v (rowMajor3Equiv m p n ((i, j), k))
theorem tfold_def (m p n : ℕ) (v : Fin (m * p * n) → R) :
    tfold m p n v = fun i j k ↦ v (rowMajor3Equiv m p n ((i, j), k)) := rfl
@[simp, grind =] theorem tvec_rowMajor3Equiv (X : Tensor3 m p n R) (i : Fin m) (j : Fin p)
    (k : Fin n) : tvec X (rowMajor3Equiv m p n ((i, j), k)) = X i j k := by simp [tvec]
@[simp, grind =] theorem tfold_apply (m p n : ℕ) (v : Fin (m * p * n) → R) (i : Fin m) (j : Fin p)
    (k : Fin n) : tfold m p n v i j k = v (rowMajor3Equiv m p n ((i, j), k)) := rfl
/-- Folding a vectorized third-order tensor recovers the original tensor. -/
@[simp, grind =] theorem tfold_tvec (X : Tensor3 m p n R) : tfold m p n (tvec X) = X := by ext; simp
/-- Vectorizing a folded vector recovers the original vector. -/
@[simp, grind =] theorem tvec_tfold (v : Fin (m * p * n) → R) : tvec (tfold m p n v) = v := by
  ext idx; simp [tvec]

@[simp] theorem tvec_zero [Zero R] : tvec (0 : Tensor3 m p n R) = 0 := rfl
theorem tvec_add [Add R] (X Y : Tensor3 m p n R) : tvec (X + Y) = tvec X + tvec Y := rfl
theorem tvec_neg [Neg R] (X : Tensor3 m p n R) : tvec (-X) = -tvec X := rfl
theorem tvec_sub [Sub R] (X Y : Tensor3 m p n R) : tvec (X - Y) = tvec X - tvec Y := rfl
theorem tvec_smul [SMul S R] (c : S) (X : Tensor3 m p n R) : tvec (c • X) = c • tvec X := rfl

@[simp] theorem tfold_zero (m p n : ℕ) [Zero R] : tfold m p n (0 : Fin (m * p * n) → R) = 0 := rfl
theorem tfold_add (m p n : ℕ) [Add R] (u v : Fin (m * p * n) → R) :
    tfold m p n (u + v) = tfold m p n u + tfold m p n v := rfl
theorem tfold_sub (m p n : ℕ) [Sub R] (u v : Fin (m * p * n) → R) :
    tfold m p n (u - v) = tfold m p n u - tfold m p n v := rfl
theorem tfold_smul (m p n : ℕ) [SMul S R] (c : S) (v : Fin (m * p * n) → R) :
    tfold m p n (c • v) = c • tfold m p n v := rfl

/-- Linear equivalence between `m × p × n` tensors and length-`(m * p * n)` vectors via `tvec`. -/
def tvecLinearEquiv (m p n : ℕ) (R : Type*) [Semiring R] :
    Tensor3 m p n R ≃ₗ[R] (Fin (m * p * n) → R) where
  toFun := tvec
  invFun := tfold m p n
  left_inv := tfold_tvec
  right_inv := tvec_tfold
  map_add' := tvec_add
  map_smul' := tvec_smul
@[simp] theorem tvecLinearEquiv_apply [Semiring R] (X : Tensor3 m p n R) :
    tvecLinearEquiv m p n R X = tvec X := rfl
@[simp] theorem tvecLinearEquiv_symm_apply [Semiring R] (v : Fin (m * p * n) → R) :
    (tvecLinearEquiv m p n R).symm v = tfold m p n v := rfl

end Vectorization

/-! ### Block-diagonal flattening operator -/

section MatOp

variable {m ℓ p n : ℕ} {R : Type*}

/-- The `(i, j)`-th `n × ℓ` block matrix `H^{(i, j)}` with entries `A_{i, t, k} * B_{t, j, k}`. -/
def matBlock [Mul R] (A : Tensor3 m ℓ n R) (B : Tensor3 ℓ p n R) (i : Fin m) (j : Fin p) :
    Matrix (Fin n) (Fin ℓ) R :=
  Matrix.of fun k t ↦ A i t k * B t j k
theorem matBlock_def [Mul R] (A : Tensor3 m ℓ n R) (B : Tensor3 ℓ p n R) (i : Fin m) (j : Fin p) :
    matBlock A B i j = Matrix.of fun k t ↦ A i t k * B t j k := rfl
@[simp, grind =] theorem matBlock_apply [Mul R] (A : Tensor3 m ℓ n R) (B : Tensor3 ℓ p n R)
    (i : Fin m) (j : Fin p) (k : Fin n) (t : Fin ℓ) :
    matBlock A B i j k t = A i t k * B t j k := rfl

/-- Block-diagonal `(m * p * n) × (m * p * ℓ)` matrix placing `matBlock A B i j` on block `(i, j)`
ordered by `rowMajor3Equiv`. -/
def matOp [Mul R] [Zero R] (A : Tensor3 m ℓ n R) (B : Tensor3 ℓ p n R) :
    Matrix (Fin (m * p * n)) (Fin (m * p * ℓ)) R :=
  Matrix.of fun r c ↦
    let p₁ := (rowMajor3Equiv m p n).symm r
    let p₂ := (rowMajor3Equiv m p ℓ).symm c
    if p₁.1 = p₂.1 then matBlock A B p₁.1.1 p₁.1.2 p₁.2 p₂.2 else 0
theorem matOp_def [Mul R] [Zero R] (A : Tensor3 m ℓ n R) (B : Tensor3 ℓ p n R) :
    matOp A B = Matrix.of fun r c ↦
      let p₁ := (rowMajor3Equiv m p n).symm r
      let p₂ := (rowMajor3Equiv m p ℓ).symm c
      if p₁.1 = p₂.1 then matBlock A B p₁.1.1 p₁.1.2 p₁.2 p₂.2 else 0 := rfl
/-- Evaluation of `matOp` at row-major indices `(ij, k)` and `(ij', t)`. -/
theorem matOp_rowMajor3Equiv [Mul R] [Zero R] (A : Tensor3 m ℓ n R) (B : Tensor3 ℓ p n R)
    (ij ij' : Fin m × Fin p) (k : Fin n) (t : Fin ℓ) :
    matOp A B (rowMajor3Equiv m p n (ij, k)) (rowMajor3Equiv m p ℓ (ij', t)) =
      if ij = ij' then A ij.1 t k * B t ij.2 k else 0 := by simp [matOp]
@[simp, grind =] theorem matOp_rowMajor3Equiv_same [Mul R] [Zero R]
    (A : Tensor3 m ℓ n R) (B : Tensor3 ℓ p n R) (i : Fin m) (j : Fin p) (k : Fin n) (t : Fin ℓ) :
    matOp A B (rowMajor3Equiv m p n ((i, j), k)) (rowMajor3Equiv m p ℓ ((i, j), t)) =
      A i t k * B t j k := by simp [matOp]
@[simp, grind =] theorem matOp_rowMajor3Equiv_of_ne [Mul R] [Zero R]
    (A : Tensor3 m ℓ n R) (B : Tensor3 ℓ p n R) {i i' : Fin m} {j j' : Fin p}
    (h : (i, j) ≠ (i', j')) (k : Fin n) (t : Fin ℓ) :
    matOp A B (rowMajor3Equiv m p n ((i, j), k)) (rowMajor3Equiv m p ℓ ((i', j'), t)) = 0 := by
  simp [matOp, h]

end MatOp

/-! ### Bhattacharya–Mesner product, BM-outer product, and BM-rank -/

section BMP

variable {m ℓ p n : ℕ} {R : Type*}

/-- The third-order Bhattacharya–Mesner product of a conformable tensor triplet
`A : m × ℓ × n`, `B : m × p × ℓ`, and `C : ℓ × p × n`. -/
def bmp [Semiring R] (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R) (C : Tensor3 ℓ p n R) :
    Tensor3 m p n R :=
  fun i j k ↦ ∑ t : Fin ℓ, A i t k * B i j t * C t j k
theorem bmp_def [Semiring R] (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R) (C : Tensor3 ℓ p n R) :
    bmp A B C = fun i j k ↦ ∑ t : Fin ℓ, A i t k * B i j t * C t j k := rfl
@[simp, grind =] theorem bmp_apply [Semiring R] (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R)
    (C : Tensor3 ℓ p n R) (i : Fin m) (j : Fin p) (k : Fin n) :
    bmp A B C i j k = ∑ t : Fin ℓ, A i t k * B i j t * C t j k := rfl
@[simp] theorem bmp_zero_left [Semiring R] (B : Tensor3 m p ℓ R) (C : Tensor3 ℓ p n R) :
    bmp (0 : Tensor3 m ℓ n R) B C = 0 := by ext; simp
@[simp] theorem bmp_zero_mid [Semiring R] (A : Tensor3 m ℓ n R) (C : Tensor3 ℓ p n R) :
    bmp A (0 : Tensor3 m p ℓ R) C = 0 := by ext; simp
@[simp] theorem bmp_zero_right [Semiring R] (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R) :
    bmp A B (0 : Tensor3 ℓ p n R) = 0 := by ext; simp
/-- `bmp` over empty inner dimension `ℓ = 0` is zero. -/
@[simp] theorem bmp_fin_zero [Semiring R] (A : Tensor3 m 0 n R) (B : Tensor3 m p 0 R)
    (C : Tensor3 0 p n R) : bmp A B C = 0 := by ext; simp

theorem bmp_add_left [Semiring R] (A₁ A₂ : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R)
    (C : Tensor3 ℓ p n R) : bmp (A₁ + A₂) B C = bmp A₁ B C + bmp A₂ B C := by
  ext; simp [add_mul, Finset.sum_add_distrib]
theorem bmp_add_mid [Semiring R] (A : Tensor3 m ℓ n R) (B₁ B₂ : Tensor3 m p ℓ R)
    (C : Tensor3 ℓ p n R) : bmp A (B₁ + B₂) C = bmp A B₁ C + bmp A B₂ C := by
  ext; simp [mul_add, add_mul, Finset.sum_add_distrib]
theorem bmp_add_right [Semiring R] (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R)
    (C₁ C₂ : Tensor3 ℓ p n R) : bmp A B (C₁ + C₂) = bmp A B C₁ + bmp A B C₂ := by
  ext; simp [mul_add, Finset.sum_add_distrib]
theorem bmp_smul_left [Semiring R] (r : R) (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R)
    (C : Tensor3 ℓ p n R) : bmp (r • A) B C = r • bmp A B C := by
  ext; simp [mul_assoc, Finset.mul_sum]
theorem bmp_smul_mid [CommSemiring R] (r : R) (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R)
    (C : Tensor3 ℓ p n R) : bmp A (r • B) C = r • bmp A B C := by
  ext i j k
  simp only [bmp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem bmp_smul_right [CommSemiring R] (r : R) (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R)
    (C : Tensor3 ℓ p n R) : bmp A B (r • C) = r • bmp A B C := by
  ext i j k
  simp only [bmp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The BM-outer product of conformable matrices `A : m × n`, `B : m × p`, and `C : p × n`,
realized as a `bmp` of inner dimension `1`. -/
def bmOuter [Semiring R] (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin m) (Fin p) R)
    (C : Matrix (Fin p) (Fin n) R) : Tensor3 m p n R :=
  bmp (unsqueezeLateral A) (unsqueezeFrontal B) (unsqueezeHorizontal C)
theorem bmOuter_def [Semiring R] (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin m) (Fin p) R)
    (C : Matrix (Fin p) (Fin n) R) :
    bmOuter A B C = bmp (unsqueezeLateral A) (unsqueezeFrontal B) (unsqueezeHorizontal C) := rfl
@[simp, grind =] theorem bmOuter_apply [Semiring R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin m) (Fin p) R) (C : Matrix (Fin p) (Fin n) R)
    (i : Fin m) (j : Fin p) (k : Fin n) :
    bmOuter A B C i j k = A i k * B i j * C j k := by simp [bmOuter]

/-- Every BM-product expands as the sum over `t` of BM-outer products of the `t`-th lateral,
frontal, and horizontal slices. -/
theorem bmp_eq_sum_outerSlices [Semiring R] (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R)
    (C : Tensor3 ℓ p n R) :
    bmp A B C = ∑ t : Fin ℓ, bmp (lateralSlice A t) (frontalSlice B t) (horizontalSlice C t) := by
  ext; simp

/-- Every BM-product expands as the sum over `t` of `bmOuter` products of extracted slice
matrices. -/
theorem bmp_eq_sum_bmOuter [Semiring R] (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R)
    (C : Tensor3 ℓ p n R) :
    bmp A B C = ∑ t : Fin ℓ, bmOuter (lateralMat A t) (frontalMat B t) (horizontalMat C t) := by
  ext; simp

/-- A third-order tensor `X` is a `bmp` of inner dimension `ℓ` if and only if `X` is a sum of `ℓ`
conformable order-2 slice `bmp` outer products. -/
theorem exists_bmp_iff_exists_sum_outerSlices [Semiring R] (X : Tensor3 m p n R) (ℓ : ℕ) :
    (∃ (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R) (C : Tensor3 ℓ p n R), X = bmp A B C) ↔
      ∃ (As : Fin ℓ → Tensor3 m 1 n R) (Bs : Fin ℓ → Tensor3 m p 1 R)
        (Cs : Fin ℓ → Tensor3 1 p n R), X = ∑ t : Fin ℓ, bmp (As t) (Bs t) (Cs t) := by
  constructor
  · rintro ⟨A, B, C, rfl⟩
    exact ⟨lateralSlice A, frontalSlice B, horizontalSlice C, bmp_eq_sum_outerSlices A B C⟩
  · rintro ⟨As, Bs, Cs, rfl⟩
    refine ⟨fun i t k ↦ As t i 0 k, fun i j t ↦ Bs t i j 0, fun t j k ↦ Cs t 0 j k, ?_⟩
    ext; simp

/-- A third-order tensor `X` is a `bmp` of inner dimension `ℓ` if and only if `X` is a sum of `ℓ`
matrix `bmOuter` terms. -/
theorem exists_bmp_iff_exists_sum_bmOuter [Semiring R] (X : Tensor3 m p n R) (ℓ : ℕ) :
    (∃ (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R) (C : Tensor3 ℓ p n R), X = bmp A B C) ↔
      ∃ (As : Fin ℓ → Matrix (Fin m) (Fin n) R) (Bs : Fin ℓ → Matrix (Fin m) (Fin p) R)
        (Cs : Fin ℓ → Matrix (Fin p) (Fin n) R), X = ∑ t : Fin ℓ, bmOuter (As t) (Bs t) (Cs t) := by
  constructor
  · rintro ⟨A, B, C, rfl⟩
    exact ⟨lateralMat A, frontalMat B, horizontalMat C, bmp_eq_sum_bmOuter A B C⟩
  · rintro ⟨As, Bs, Cs, rfl⟩
    refine ⟨fun i t k ↦ As t i k, fun i j t ↦ Bs t i j, fun t j k ↦ Cs t j k, ?_⟩
    ext; simp

/-- Tube-wise ALS identity: multiplying `matBlock A C i j` by the `(i, j)`-th tube vector of `B`
yields the `(i, j)`-th tube vector of `bmp A B C`. -/
theorem matBlock_mulVec_tubeVec [CommSemiring R] (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R)
    (C : Tensor3 ℓ p n R) (i : Fin m) (j : Fin p) :
    matBlock A C i j *ᵥ tubeVec B i j = tubeVec (bmp A B C) i j := by
  ext k
  simp only [tubeVec_apply, bmp_apply]
  change (∑ t : Fin ℓ, (A i t k * C t j k) * B i j t) = ∑ t : Fin ℓ, A i t k * B i j t * C t j k
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Blockwise evaluation of `matOp A C *ᵥ v` at row-major index `((i, j), k)`. -/
theorem matOp_mulVec_rowMajor3Equiv [Semiring R] (A : Tensor3 m ℓ n R) (C : Tensor3 ℓ p n R)
    (v : Fin (m * p * ℓ) → R) (i : Fin m) (j : Fin p) (k : Fin n) :
    (matOp A C *ᵥ v) (rowMajor3Equiv m p n ((i, j), k)) =
      (matBlock A C i j *ᵥ fun t ↦ v (rowMajor3Equiv m p ℓ ((i, j), t))) k := by
  change (∑ c : Fin (m * p * ℓ), matOp A C (rowMajor3Equiv m p n ((i, j), k)) c * v c) =
    ∑ t : Fin ℓ, (A i t k * C t j k) * v (rowMajor3Equiv m p ℓ ((i, j), t))
  rw [← Equiv.sum_comp (rowMajor3Equiv m p ℓ), Fintype.sum_prod_type]
  simp_rw [matOp_rowMajor3Equiv]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro ij' _ hij'; simp [hij'.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Global ALS flattening identity: multiplying `matOp A C` by `tvec B` yields
`tvec (bmp A B C)`. -/
theorem matOp_mulVec_tvec [CommSemiring R] (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R)
    (C : Tensor3 ℓ p n R) : matOp A C *ᵥ tvec B = tvec (bmp A B C) := by
  ext idx
  obtain ⟨⟨i, j⟩, k, rfl⟩ : ∃ ij : Fin m × Fin p, ∃ k : Fin n,
      rowMajor3Equiv m p n (ij, k) = idx :=
    ⟨((rowMajor3Equiv m p n).symm idx).1, ((rowMajor3Equiv m p n).symm idx).2,
      (rowMajor3Equiv m p n).apply_symm_apply idx⟩
  have hB : (fun t ↦ tvec B (rowMajor3Equiv m p ℓ ((i, j), t))) = tubeVec B i j := by
    ext t; simp
  rw [matOp_mulVec_rowMajor3Equiv, hB, matBlock_mulVec_tubeVec, tvec_rowMajor3Equiv, tubeVec_apply]

/-- The BM-rank of a third-order tensor `X`, defined as the minimum inner dimension `ℓ` over all
BM-product factorizations `X = bmp A B C`. -/
noncomputable def bmRank [Semiring R] (X : Tensor3 m p n R) : ℕ :=
  sInf {ℓ : ℕ | ∃ (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R) (C : Tensor3 ℓ p n R), X = bmp A B C}
theorem bmRank_def [Semiring R] (X : Tensor3 m p n R) :
    bmRank X = sInf {ℓ : ℕ |
      ∃ (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R) (C : Tensor3 ℓ p n R), X = bmp A B C} := rfl

/-- Equivalent characterization of `bmRank` as the minimum number of `bmOuter` matrix-slice terms
summing to `X`. -/
theorem bmRank_eq_sInf_bmOuter [Semiring R] (X : Tensor3 m p n R) :
    bmRank X = sInf {ℓ : ℕ |
      ∃ (As : Fin ℓ → Matrix (Fin m) (Fin n) R) (Bs : Fin ℓ → Matrix (Fin m) (Fin p) R)
        (Cs : Fin ℓ → Matrix (Fin p) (Fin n) R),
        X = ∑ t : Fin ℓ, bmOuter (As t) (Bs t) (Cs t)} := by
  rw [bmRank_def]; congr 1; ext ℓ; exact exists_bmp_iff_exists_sum_bmOuter X ℓ

/-- Every `m × p × n` tensor admits an exact BM-product factorization of inner dimension `m`. -/
theorem exists_bmp_dim_left [Semiring R] (X : Tensor3 m p n R) :
    ∃ (A : Tensor3 m m n R) (B : Tensor3 m p m R) (C : Tensor3 m p n R), X = bmp A B C := by
  refine ⟨fun i t _ ↦ if i = t then 1 else 0, ones3 m p m R, X, ?_⟩
  ext i j k
  simp only [bmp_apply, ones3_apply, mul_one]
  rw [Finset.sum_eq_single i]
  · simp
  · intro t _ hti; simp [hti.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Every `m × p × n` tensor admits an exact BM-product factorization of inner dimension `p`. -/
theorem exists_bmp_dim_mid [Semiring R] (X : Tensor3 m p n R) :
    ∃ (A : Tensor3 m p n R) (B : Tensor3 m p p R) (C : Tensor3 p p n R), X = bmp A B C := by
  refine ⟨X, fun _ j t ↦ if t = j then 1 else 0, ones3 p p n R, ?_⟩
  ext i j k
  simp only [bmp_apply, ones3_apply, mul_one]
  rw [Finset.sum_eq_single j]
  · simp
  · intro t _ htj; simp [htj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Every `m × p × n` tensor admits an exact BM-product factorization of inner dimension `n`. -/
theorem exists_bmp_dim_right [Semiring R] (X : Tensor3 m p n R) :
    ∃ (A : Tensor3 m n n R) (B : Tensor3 m p n R) (C : Tensor3 n p n R), X = bmp A B C := by
  refine ⟨fun _ t k ↦ if t = k then 1 else 0, X, ones3 n p n R, ?_⟩
  ext i j k
  simp only [bmp_apply, ones3_apply, mul_one]
  rw [Finset.sum_eq_single k]
  · simp
  · intro t _ htk; simp [htk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private theorem bmp_set_nonempty [Semiring R] (X : Tensor3 m p n R) :
    {ℓ : ℕ | ∃ (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R) (C : Tensor3 ℓ p n R),
      X = bmp A B C}.Nonempty :=
  ⟨m, exists_bmp_dim_left X⟩

/-- Every tensor `X` admits an exact BM-product factorization achieving inner dimension
`bmRank X`. -/
theorem exists_bmp_bmRank [Semiring R] (X : Tensor3 m p n R) :
    ∃ (A : Tensor3 m (bmRank X) n R) (B : Tensor3 m p (bmRank X) R)
      (C : Tensor3 (bmRank X) p n R), X = bmp A B C :=
  Nat.sInf_mem (bmp_set_nonempty X)

private theorem exists_bmp_mono [Semiring R] {X : Tensor3 m p n R} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂)
    (hX : ∃ (A : Tensor3 m ℓ₁ n R) (B : Tensor3 m p ℓ₁ R) (C : Tensor3 ℓ₁ p n R), X = bmp A B C) :
    ∃ (A : Tensor3 m ℓ₂ n R) (B : Tensor3 m p ℓ₂ R) (C : Tensor3 ℓ₂ p n R), X = bmp A B C := by
  induction h with
  | refl => exact hX
  | @step ℓ _ ih =>
    obtain ⟨A, B, C, rfl⟩ := ih
    refine ⟨fun i t k ↦ Fin.lastCases 0 (fun t₀ ↦ A i t₀ k) t,
      fun i j t ↦ Fin.lastCases 0 (B i j) t,
      fun t j k ↦ Fin.lastCases 0 (fun t₀ ↦ C t₀ j k) t, ?_⟩
    ext; simp [Fin.sum_univ_castSucc]

/-- Zero-padding lemma: if `bmRank X ≤ ℓ`, then `X` admits a `bmp` factorization of inner
dimension `ℓ`. -/
theorem exists_bmp_of_le [Semiring R] {X : Tensor3 m p n R} (h : bmRank X ≤ ℓ) :
    ∃ (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R) (C : Tensor3 ℓ p n R), X = bmp A B C :=
  exists_bmp_mono h (exists_bmp_bmRank X)

/-- Any `bmp` of inner dimension `ℓ` has `bmRank` at most `ℓ`. -/
theorem bmRank_bmp_le [Semiring R] (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R)
    (C : Tensor3 ℓ p n R) : bmRank (bmp A B C) ≤ ℓ :=
  Nat.sInf_le ⟨A, B, C, rfl⟩

/-- `bmRank X ≤ ℓ` if and only if `X` can be written as a `bmp` of inner dimension `ℓ`. -/
@[simp, grind =] theorem bmRank_le_iff [Semiring R] {X : Tensor3 m p n R} :
    bmRank X ≤ ℓ ↔
      ∃ (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R) (C : Tensor3 ℓ p n R), X = bmp A B C :=
  ⟨exists_bmp_of_le, fun h ↦ Nat.sInf_le h⟩

/-- The zero tensor has BM-rank `0`. -/
@[simp] theorem bmRank_zero [Semiring R] : bmRank (0 : Tensor3 m p n R) = 0 :=
  Nat.eq_zero_of_le_zero (bmRank_le_iff.mpr ⟨0, 0, 0, (bmp_fin_zero 0 0 0).symm⟩)

/-- A tensor has BM-rank `0` if and only if it is the zero tensor. -/
theorem bmRank_eq_zero_iff [Semiring R] {X : Tensor3 m p n R} : bmRank X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bmRank_zero⟩
  obtain ⟨A, B, C, rfl⟩ := bmRank_le_iff.mp h.le
  exact bmp_fin_zero A B C

/-- Every `bmOuter` matrix-slice product has BM-rank at most `1`. -/
theorem bmRank_bmOuter_le_one [Semiring R] (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin m) (Fin p) R) (C : Matrix (Fin p) (Fin n) R) :
    bmRank (bmOuter A B C) ≤ 1 :=
  bmRank_bmp_le (unsqueezeLateral A) (unsqueezeFrontal B) (unsqueezeHorizontal C)

/-- Every `bmp` of order-2 slice tensors of inner dimension `1` has BM-rank at most `1`. -/
theorem bmRank_outerSlices_le_one [Semiring R] (A : Tensor3 m 1 n R) (B : Tensor3 m p 1 R)
    (C : Tensor3 1 p n R) : bmRank (bmp A B C) ≤ 1 :=
  bmRank_bmp_le A B C

/-- All-ones tensor `ones3` has BM-rank `1` whenever all three dimensions are positive over a
nontrivial semiring. -/
theorem bmRank_ones3 [Semiring R] [Nontrivial R] (hm : 0 < m) (hp : 0 < p) (hn : 0 < n) :
    bmRank (ones3 m p n R) = 1 := by
  have hle : bmRank (ones3 m p n R) ≤ 1 :=
    bmRank_le_iff.mpr ⟨ones3 m 1 n R, ones3 m p 1 R, ones3 1 p n R, by ext; simp⟩
  have hne : bmRank (ones3 m p n R) ≠ 0 := by
    intro h0
    rw [bmRank_eq_zero_iff] at h0
    exact one_ne_zero (congr_fun (congr_fun (congr_fun h0 ⟨0, hm⟩) ⟨0, hp⟩) ⟨0, hn⟩)
  omega

/-- Subadditivity of `bmRank` under tensor addition. -/
theorem bmRank_add_le [Semiring R] (X Y : Tensor3 m p n R) :
    bmRank (X + Y) ≤ bmRank X + bmRank Y := by
  obtain ⟨A₁, B₁, C₁, hX⟩ := exists_bmp_bmRank X
  obtain ⟨A₂, B₂, C₂, hY⟩ := exists_bmp_bmRank Y
  refine bmRank_le_iff.mpr ⟨fun i t k ↦ Fin.addCases (fun t₁ ↦ A₁ i t₁ k) (fun t₂ ↦ A₂ i t₂ k) t,
    fun i j t ↦ Fin.addCases (B₁ i j) (B₂ i j) t,
    fun t j k ↦ Fin.addCases (fun t₁ ↦ C₁ t₁ j k) (fun t₂ ↦ C₂ t₂ j k) t, ?_⟩
  ext i j k
  have hXi := congr_fun (congr_fun (congr_fun hX i) j) k
  have hYi := congr_fun (congr_fun (congr_fun hY i) j) k
  simp [Fin.sum_univ_add, hXi, hYi]

/-- Subadditivity of `bmRank` over finite sums. -/
theorem bmRank_sum_le {ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Tensor3 m p n R) :
    bmRank (∑ x ∈ s, f x) ≤ ∑ x ∈ s, bmRank (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (bmRank_add_le (f a) (∑ x ∈ s, f x)).trans (Nat.add_le_add_left ih _)

/-- Scalar multiplication cannot increase `bmRank`. -/
theorem bmRank_smul_le [Semiring R] (r : R) (X : Tensor3 m p n R) :
    bmRank (r • X) ≤ bmRank X := by
  obtain ⟨A, B, C, hX⟩ := exists_bmp_bmRank X
  refine bmRank_le_iff.mpr ⟨r • A, B, C, ?_⟩
  calc
    r • X = r • bmp A B C := congrArg (r • ·) hX
    _ = bmp (r • A) B C := (bmp_smul_left r A B C).symm

/-- `bmRank X` is bounded above by the first dimension `m`. -/
theorem bmRank_le_left [Semiring R] (X : Tensor3 m p n R) : bmRank X ≤ m :=
  bmRank_le_iff.mpr (exists_bmp_dim_left X)

/-- `bmRank X` is bounded above by the second dimension `p`. -/
theorem bmRank_le_mid [Semiring R] (X : Tensor3 m p n R) : bmRank X ≤ p :=
  bmRank_le_iff.mpr (exists_bmp_dim_mid X)

/-- `bmRank X` is bounded above by the third dimension `n`. -/
theorem bmRank_le_right [Semiring R] (X : Tensor3 m p n R) : bmRank X ≤ n :=
  bmRank_le_iff.mpr (exists_bmp_dim_right X)

/-- Generic upper bound `bmRank X ≤ min m (min p n)` in terms of the three ambient dimensions. -/
theorem bmRank_le_min [Semiring R] (X : Tensor3 m p n R) : bmRank X ≤ min m (min p n) := by
  simp only [le_min_iff]
  exact ⟨bmRank_le_left X, bmRank_le_mid X, bmRank_le_right X⟩

end BMP

/-! ### Cyclic tensor transposes -/

section Transpose

variable {m ℓ p n : ℕ} {R S : Type*}

/-- First cyclic transpose `X^⊤` of an `m × p × n` tensor, producing a `p × n × m` tensor with
`(X^⊤)_{i, j, k} = X_{k, i, j}`. -/
def transpose3 (X : Tensor3 m p n R) : Tensor3 p n m R := fun i j k ↦ X k i j

theorem transpose3_def (X : Tensor3 m p n R) : transpose3 X = fun i j k ↦ X k i j := rfl

@[simp, grind =] theorem transpose3_apply (X : Tensor3 m p n R) (i : Fin p) (j : Fin n)
    (k : Fin m) : transpose3 X i j k = X k i j := rfl

/-- Second cyclic transpose `X^{⊤²}` of an `m × p × n` tensor, producing an `n × m × p` tensor
with `(X^{⊤²})_{i, j, k} = X_{j, k, i}`. -/
def transpose3Sq (X : Tensor3 m p n R) : Tensor3 n m p R := fun i j k ↦ X j k i

theorem transpose3Sq_def (X : Tensor3 m p n R) : transpose3Sq X = fun i j k ↦ X j k i := rfl

@[simp, grind =] theorem transpose3Sq_apply (X : Tensor3 m p n R) (i : Fin n) (j : Fin m)
    (k : Fin p) : transpose3Sq X i j k = X j k i := rfl

@[simp] theorem transpose3_transpose3 (X : Tensor3 m p n R) :
    transpose3 (transpose3 X) = transpose3Sq X := rfl
@[simp] theorem transpose3_transpose3Sq (X : Tensor3 m p n R) :
    transpose3 (transpose3Sq X) = X := rfl
@[simp] theorem transpose3Sq_transpose3 (X : Tensor3 m p n R) :
    transpose3Sq (transpose3 X) = X := rfl
@[simp] theorem transpose3Sq_transpose3Sq (X : Tensor3 m p n R) :
    transpose3Sq (transpose3Sq X) = transpose3 X := rfl

@[simp] theorem transpose3_zero [Zero R] : transpose3 (0 : Tensor3 m p n R) = 0 := rfl
theorem transpose3_add [Add R] (X Y : Tensor3 m p n R) :
    transpose3 (X + Y) = transpose3 X + transpose3 Y := rfl
theorem transpose3_neg [Neg R] (X : Tensor3 m p n R) : transpose3 (-X) = -transpose3 X := rfl
theorem transpose3_sub [Sub R] (X Y : Tensor3 m p n R) :
    transpose3 (X - Y) = transpose3 X - transpose3 Y := rfl
theorem transpose3_smul [SMul S R] (c : S) (X : Tensor3 m p n R) :
    transpose3 (c • X) = c • transpose3 X := rfl
@[simp] theorem transpose3_ones3 (m p n : ℕ) (R : Type*) [One R] :
    transpose3 (ones3 m p n R) = ones3 p n m R := rfl

@[simp] theorem transpose3Sq_zero [Zero R] : transpose3Sq (0 : Tensor3 m p n R) = 0 := rfl
theorem transpose3Sq_add [Add R] (X Y : Tensor3 m p n R) :
    transpose3Sq (X + Y) = transpose3Sq X + transpose3Sq Y := rfl
theorem transpose3Sq_neg [Neg R] (X : Tensor3 m p n R) : transpose3Sq (-X) = -transpose3Sq X := rfl
theorem transpose3Sq_sub [Sub R] (X Y : Tensor3 m p n R) :
    transpose3Sq (X - Y) = transpose3Sq X - transpose3Sq Y := rfl
theorem transpose3Sq_smul [SMul S R] (c : S) (X : Tensor3 m p n R) :
    transpose3Sq (c • X) = c • transpose3Sq X := rfl
@[simp] theorem transpose3Sq_ones3 (m p n : ℕ) (R : Type*) [One R] :
    transpose3Sq (ones3 m p n R) = ones3 n m p R := rfl

/-- The `i`-th frontal matrix of `transpose3 X` equals the `i`-th horizontal matrix of `X`. -/
@[simp] theorem frontalMat_transpose3 (X : Tensor3 m p n R) (i : Fin m) :
    frontalMat (transpose3 X) i = horizontalMat X i := rfl

/-- The `j`-th frontal matrix of `transpose3Sq X` equals the transpose of `lateralMat X j`. -/
@[simp] theorem frontalMat_transpose3Sq (X : Tensor3 m p n R) (j : Fin p) :
    frontalMat (transpose3Sq X) j = (lateralMat X j)ᵀ := rfl

/-- The `k`-th lateral matrix of `transpose3 X` equals the transpose of `frontalMat X k`. -/
@[simp] theorem lateralMat_transpose3 (X : Tensor3 m p n R) (k : Fin n) :
    lateralMat (transpose3 X) k = (frontalMat X k)ᵀ := rfl

/-- The `i`-th lateral matrix of `transpose3Sq X` equals the transpose of `horizontalMat X i`. -/
@[simp] theorem lateralMat_transpose3Sq (X : Tensor3 m p n R) (i : Fin m) :
    lateralMat (transpose3Sq X) i = (horizontalMat X i)ᵀ := rfl

/-- Cyclic equivariance of `bmp` under `transpose3`:
`(bmp A B C)^⊤ = bmp (B^⊤) (C^⊤) (A^⊤)`. -/
theorem bmp_transpose3 [CommSemiring R] (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R)
    (C : Tensor3 ℓ p n R) :
    transpose3 (bmp A B C) = bmp (transpose3 B) (transpose3 C) (transpose3 A) := by
  ext j k i
  simp only [transpose3_apply, bmp_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Cyclic equivariance of `bmp` under `transpose3Sq`:
`(bmp A B C)^{⊤²} = bmp (C^{⊤²}) (A^{⊤²}) (B^{⊤²})`. -/
theorem bmp_transpose3Sq [CommSemiring R] (A : Tensor3 m ℓ n R) (B : Tensor3 m p ℓ R)
    (C : Tensor3 ℓ p n R) :
    transpose3Sq (bmp A B C) = bmp (transpose3Sq C) (transpose3Sq A) (transpose3Sq B) := by
  rw [← transpose3_transpose3, bmp_transpose3, bmp_transpose3]; simp

private theorem bmRank_transpose3_le [CommSemiring R] (X : Tensor3 m p n R) :
    bmRank (transpose3 X) ≤ bmRank X := by
  obtain ⟨A, B, C, hX⟩ := exists_bmp_bmRank X
  refine bmRank_le_iff.mpr ⟨transpose3 B, transpose3 C, transpose3 A, ?_⟩
  calc
    transpose3 X = transpose3 (bmp A B C) := congrArg transpose3 hX
    _ = bmp (transpose3 B) (transpose3 C) (transpose3 A) := bmp_transpose3 A B C

/-- Invariance of `bmRank` under `transpose3`. -/
@[simp] theorem bmRank_transpose3 [CommSemiring R] (X : Tensor3 m p n R) :
    bmRank (transpose3 X) = bmRank X := by
  apply le_antisymm (bmRank_transpose3_le X)
  calc
    bmRank X = bmRank (transpose3 (transpose3 (transpose3 X))) := rfl
    _ ≤ bmRank (transpose3 (transpose3 X)) := bmRank_transpose3_le _
    _ ≤ bmRank (transpose3 X) := bmRank_transpose3_le _

/-- Invariance of `bmRank` under `transpose3Sq`. -/
@[simp] theorem bmRank_transpose3Sq [CommSemiring R] (X : Tensor3 m p n R) :
    bmRank (transpose3Sq X) = bmRank X := by
  rw [← transpose3_transpose3, bmRank_transpose3, bmRank_transpose3]

end Transpose

/-! ### Tensor Frobenius norm and Euclidean flattenings -/

/-- Embedding of an `m × p × n` tensor into `EuclideanSpace 𝕜 (Fin (m * p * n))` via `tvec`. -/
def tvecEuclidean {m p n : ℕ} {𝕜 : Type*} (X : Tensor3 m p n 𝕜) :
    EuclideanSpace 𝕜 (Fin (m * p * n)) :=
  WithLp.toLp 2 (tvec X)

theorem tvecEuclidean_def {m p n : ℕ} {𝕜 : Type*} (X : Tensor3 m p n 𝕜) :
    tvecEuclidean X = WithLp.toLp 2 (tvec X) := rfl

/-- Linear equivalence between `Tensor3 m p n 𝕜` and `EuclideanSpace 𝕜 (Fin (m * p * n))`. -/
def tvecEuclideanEquiv (m p n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Tensor3 m p n 𝕜 ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin (m * p * n)) :=
  (tvecLinearEquiv m p n 𝕜).trans (WithLp.linearEquiv 2 𝕜 (Fin (m * p * n) → 𝕜)).symm

section Frobenius

variable {m ℓ p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Squared Frobenius norm `∑_{i, j, k} ‖X_{i, j, k}‖²` of a third-order tensor over `𝕜`. -/
noncomputable def frobNormSq3 (X : Tensor3 m p n 𝕜) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin p, ∑ k : Fin n, ‖X i j k‖ ^ 2

theorem frobNormSq3_def (X : Tensor3 m p n 𝕜) :
    frobNormSq3 X = ∑ i : Fin m, ∑ j : Fin p, ∑ k : Fin n, ‖X i j k‖ ^ 2 := rfl

/-- Frobenius norm `√(frobNormSq3 X)` of a third-order tensor over `𝕜`. -/
noncomputable def frobNorm3 (X : Tensor3 m p n 𝕜) : ℝ := Real.sqrt (frobNormSq3 X)

theorem frobNorm3_def (X : Tensor3 m p n 𝕜) : frobNorm3 X = Real.sqrt (frobNormSq3 X) := rfl

@[simp] theorem tvecEuclideanEquiv_apply (X : Tensor3 m p n 𝕜) :
    tvecEuclideanEquiv m p n 𝕜 X = tvecEuclidean X := rfl

@[simp] theorem tvecEuclideanEquiv_symm_apply (v : EuclideanSpace 𝕜 (Fin (m * p * n))) :
    (tvecEuclideanEquiv m p n 𝕜).symm v = tfold m p n (WithLp.ofLp v) := rfl

/-- Nonnegativity of `frobNormSq3`. -/
theorem frobNormSq3_nonneg (X : Tensor3 m p n 𝕜) : 0 ≤ frobNormSq3 X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `frobNorm3`. -/
theorem frobNorm3_nonneg (X : Tensor3 m p n 𝕜) : 0 ≤ frobNorm3 X := Real.sqrt_nonneg _

/-- Squaring `frobNorm3 X` recovers `frobNormSq3 X`. -/
@[simp] theorem frobNorm3_sq (X : Tensor3 m p n 𝕜) : frobNorm3 X ^ 2 = frobNormSq3 X :=
  Real.sq_sqrt (frobNormSq3_nonneg X)

@[simp] theorem frobNormSq3_zero : frobNormSq3 (0 : Tensor3 m p n 𝕜) = 0 := by simp [frobNormSq3]

@[simp] theorem frobNorm3_zero : frobNorm3 (0 : Tensor3 m p n 𝕜) = 0 := by simp [frobNorm3]

/-- `frobNormSq3 X = 0` if and only if `X = 0`. -/
theorem frobNormSq3_eq_zero_iff {X : Tensor3 m p n 𝕜} : frobNormSq3 X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖X i j k‖).mp h
    ext i j k
    have h₂ := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      Finset.sum_nonneg fun k' _ ↦ sq_nonneg ‖X i j' k'‖).mp (h₁ i (Finset.mem_univ i))
    have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
      sq_nonneg ‖X i j k'‖).mp (h₂ j (Finset.mem_univ j))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h₃ k (Finset.mem_univ k)))
  · rintro rfl; exact frobNormSq3_zero

/-- `frobNorm3 X = 0` if and only if `X = 0`. -/
theorem frobNorm3_eq_zero_iff {X : Tensor3 m p n 𝕜} : frobNorm3 X = 0 ↔ X = 0 := by
  rw [frobNorm3_def, Real.sqrt_eq_zero (frobNormSq3_nonneg X), frobNormSq3_eq_zero_iff]

/-- The squared Euclidean norm of `tvecEuclidean X` equals `frobNormSq3 X`. -/
theorem norm_tvecEuclidean_sq (X : Tensor3 m p n 𝕜) :
    ‖tvecEuclidean X‖ ^ 2 = frobNormSq3 X := by
  rw [tvecEuclidean_def, EuclideanSpace.norm_sq_eq]
  change (∑ idx : Fin (m * p * n), ‖tvec X idx‖ ^ 2) = frobNormSq3 X
  rw [← Equiv.sum_comp (rowMajor3Equiv m p n), Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp [frobNormSq3]

/-- The Euclidean norm of `tvecEuclidean X` equals `frobNorm3 X`. -/
@[simp] theorem norm_tvecEuclidean (X : Tensor3 m p n 𝕜) : ‖tvecEuclidean X‖ = frobNorm3 X := by
  rw [frobNorm3_def, ← norm_tvecEuclidean_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality for `frobNorm3`. -/
theorem frobNorm3_add_le (X Y : Tensor3 m p n 𝕜) :
    frobNorm3 (X + Y) ≤ frobNorm3 X + frobNorm3 Y := by
  rw [← norm_tvecEuclidean, ← norm_tvecEuclidean X, ← norm_tvecEuclidean Y,
    ← tvecEuclideanEquiv_apply, map_add]
  exact norm_add_le _ _

@[simp] theorem frobNormSq3_neg (X : Tensor3 m p n 𝕜) : frobNormSq3 (-X) = frobNormSq3 X := by
  simp [frobNormSq3]

@[simp] theorem frobNorm3_neg (X : Tensor3 m p n 𝕜) : frobNorm3 (-X) = frobNorm3 X := by
  simp [frobNorm3]

/-- Invariance of `frobNormSq3` under `transpose3`. -/
@[simp] theorem frobNormSq3_transpose3 (X : Tensor3 m p n 𝕜) :
    frobNormSq3 (transpose3 X) = frobNormSq3 X := by
  simp only [frobNormSq3, transpose3_apply]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Invariance of `frobNorm3` under `transpose3`. -/
@[simp] theorem frobNorm3_transpose3 (X : Tensor3 m p n 𝕜) :
    frobNorm3 (transpose3 X) = frobNorm3 X := by
  rw [frobNorm3_def, frobNormSq3_transpose3, ← frobNorm3_def]

/-- Invariance of `frobNormSq3` under `transpose3Sq`. -/
@[simp] theorem frobNormSq3_transpose3Sq (X : Tensor3 m p n 𝕜) :
    frobNormSq3 (transpose3Sq X) = frobNormSq3 X := by
  rw [← transpose3_transpose3, frobNormSq3_transpose3, frobNormSq3_transpose3]

/-- Invariance of `frobNorm3` under `transpose3Sq`. -/
@[simp] theorem frobNorm3_transpose3Sq (X : Tensor3 m p n 𝕜) :
    frobNorm3 (transpose3Sq X) = frobNorm3 X := by
  rw [frobNorm3_def, frobNormSq3_transpose3Sq, ← frobNorm3_def]

private theorem frobenius_norm_sq (M : Matrix (Fin m) (Fin n) 𝕜) :
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two]

/-- Frontal-slice decomposition of the squared Frobenius norm. -/
theorem frobNormSq3_eq_sum_frontalMat (X : Tensor3 m p n 𝕜) :
    frobNormSq3 X = ∑ k : Fin n, ‖frontalMat X k‖ ^ 2 := by
  simp_rw [frobenius_norm_sq, frontalMat_apply, frobNormSq3]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Lateral-slice decomposition of the squared Frobenius norm. -/
theorem frobNormSq3_eq_sum_lateralMat (X : Tensor3 m p n 𝕜) :
    frobNormSq3 X = ∑ j : Fin p, ‖lateralMat X j‖ ^ 2 := by
  simp_rw [frobenius_norm_sq, lateralMat_apply, frobNormSq3]
  rw [Finset.sum_comm]

/-- Horizontal-slice decomposition of the squared Frobenius norm. -/
theorem frobNormSq3_eq_sum_horizontalMat (X : Tensor3 m p n 𝕜) :
    frobNormSq3 X = ∑ i : Fin m, ‖horizontalMat X i‖ ^ 2 := by
  simp_rw [frobenius_norm_sq, horizontalMat_apply, frobNormSq3]

/-- Tube-fiber decomposition of the squared Frobenius norm. -/
theorem frobNormSq3_eq_sum_tubeVec (X : Tensor3 m p n 𝕜) :
    frobNormSq3 X = ∑ i : Fin m, ∑ j : Fin p, ‖WithLp.toLp 2 (tubeVec X i j)‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]; rfl

/-- Column-major vectorization `vecMat` preserves the squared Frobenius norm. -/
theorem norm_vecMat_sq (M : Matrix (Fin m) (Fin n) 𝕜) :
    ‖WithLp.toLp 2 (vecMat M)‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, frobenius_norm_sq]
  change (∑ idx : Fin (m * n), ‖vecMat M idx‖ ^ 2) = ∑ i : Fin m, ∑ k : Fin n, ‖M i k‖ ^ 2
  rw [← Equiv.sum_comp (colMajorEquiv m n), Fintype.sum_prod_type]
  simp

/-- Column-major vectorization `vecMat` preserves the Frobenius norm. -/
@[simp] theorem norm_vecMat (M : Matrix (Fin m) (Fin n) 𝕜) :
    ‖WithLp.toLp 2 (vecMat M)‖ = ‖M‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (vecMat M))), norm_vecMat_sq,
    Real.sqrt_sq (norm_nonneg M)]

/-- Reshaping a vector via `reshapeMat` preserves the squared Euclidean norm. -/
theorem norm_reshapeMat_sq (m n : ℕ) (v : Fin (m * n) → 𝕜) :
    ‖reshapeMat m n v‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [← norm_vecMat_sq, vecMat_reshapeMat]

/-- Reshaping a vector via `reshapeMat` preserves the Euclidean norm. -/
@[simp] theorem norm_reshapeMat (m n : ℕ) (v : Fin (m * n) → 𝕜) :
    ‖reshapeMat m n v‖ = ‖WithLp.toLp 2 v‖ := by
  rw [← norm_vecMat, vecMat_reshapeMat]

/-- Global ALS least-squares objective identity: `frobNormSq3 (T - bmp A B C)` equals the squared
Euclidean residual norm `‖tvec T - matOp A C *ᵥ tvec B‖²`. -/
theorem frobNormSq3_sub_bmp_eq_matOp (T : Tensor3 m p n 𝕜) (A : Tensor3 m ℓ n 𝕜)
    (B : Tensor3 m p ℓ 𝕜) (C : Tensor3 ℓ p n 𝕜) :
    frobNormSq3 (T - bmp A B C) = ‖WithLp.toLp 2 (tvec T - matOp A C *ᵥ tvec B)‖ ^ 2 := by
  rw [← norm_tvecEuclidean_sq, tvecEuclidean_def, tvec_sub, matOp_mulVec_tvec]

/-- Decoupled ALS least-squares objective identity: `frobNormSq3 (T - bmp A B C)` decomposes into
the sum of `m * p` independent tube-wise squared Euclidean residuals. -/
theorem frobNormSq3_sub_bmp_eq_sum_matBlock (T : Tensor3 m p n 𝕜) (A : Tensor3 m ℓ n 𝕜)
    (B : Tensor3 m p ℓ 𝕜) (C : Tensor3 ℓ p n 𝕜) :
    frobNormSq3 (T - bmp A B C) =
      ∑ i : Fin m, ∑ j : Fin p,
        ‖WithLp.toLp 2 (tubeVec T i j - matBlock A C i j *ᵥ tubeVec B i j)‖ ^ 2 := by
  rw [frobNormSq3_eq_sum_tubeVec]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tubeVec_sub, matBlock_mulVec_tubeVec]

end Frobenius

end Papers.arxiv_2306_09201
