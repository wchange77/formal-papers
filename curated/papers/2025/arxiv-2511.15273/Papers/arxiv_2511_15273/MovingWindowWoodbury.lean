module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Stotsky, "RLS Framework with
   Segmentation of the Forgetting Profile and Low Rank Updates", arXiv:2511.15273,
   https://arxiv.org/abs/2511.15273, DOI: https://doi.org/10.5120/ijca2025925940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NormNum

/-!
# Moving-Window Low-Rank Batch Updates and Woodbury Inversion

Formalization of the moving-window batch update representation and Sherman–Morrison–Woodbury
matrix inversion lemma from Section `\label{lem}` of *RLS Framework with Segmentation of the
Forgetting Profile and Low Rank Updates* (`arXiv:2511.15273`).

Updating a matrix $B \in R^{n \times n}$ by $d$ rank-one additions $x_j x_j^{\mathsf{T}}$ and $r$
rank-one removals $y_j y_j^{\mathsf{T}}$ equals $B + Q D Q^{\mathsf{T}}$ where $Q$ stacks the
column vectors $x_j$ and $y_j$ and $D = \mathrm{diag}(1, \dots, 1, -1, \dots, -1)$. When $B$ is
invertible, $A = B + Q D Q^{\mathsf{T}}$ is invertible iff the capacitance matrix
$U = D + Q^{\mathsf{T}} B^{-1} Q$ is invertible, in which case
$A^{-1} = B^{-1} - B^{-1} Q U^{-1} Q^{\mathsf{T}} B^{-1}$. Specializing to $d = r = 1$ yields the
rank-two sliding-window batch update formula and avoids sequential intermediate singularities when
a downdate step alone would cross a singular matrix.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2511.15273»`:

* `windowRegressor`, `windowSignature`, `windowUpdateCap`: augmented regressor matrix $Q$, block
  sign signature $D$, and capacitance matrix $D + Q^{\mathsf{T}} B^{-1} Q$.
* `windowRegressorTwo`, `windowSignatureTwo`: rank-two ($d = r = 1$) regressor and signature
  specialization.
* `movingWindow_eq_add_mul_transpose`: equivalence of the rank-one sum update and the factored
  form $B + Q D Q^{\mathsf{T}}$.
* `isUnit_add_mul_transpose_of_sq_one`, `inv_add_mul_transpose_of_sq_one`,
  `inv_add_mul_transpose_of_isUnit_sq_one`, `det_add_mul_transpose_of_sq_one`: general Woodbury
  invertibility, inversion, and determinant formulas for involutive diagonal sign matrices
  ($D^2 = 1$).
* `isUnit_movingWindow_iff`, `movingWindow_inv_eq_sub`, `movingWindow_inv_eq_sub_of_isUnit`:
  batch moving-window matrix inversion lemma.
* `rankTwo_eq_add_mul_transpose`, `det_windowUpdateCap_rankTwo`, `isUnit_rankTwo_iff`,
  `rankTwo_inv_eq_sub`, `rankTwo_inv_eq_sub_of_isUnit`: rank-two ($d = r = 1$) batch update
  corollary.
* `movingWindow_spd_witness`, `movingWindow_intermediate_singularity_witness`,
  `movingWindow_intermediate_indefinite_witness`: positive-definite moving-window witness,
  sequential intermediate-singularity contrast witness, and sequential loss-of-positive-definiteness
  contrast witness.

## Source correspondence

From `LowRank_Arxiv2.tex` (`arXiv:2511.15273`), Section
`\label{lem}`:
* Eq. `\label{fform}`, `\label{sform}`:
  `Papers.«arxiv-2511.15273».movingWindow_eq_add_mul_transpose`.
* Eq. `\label{minv1}`: `Papers.«arxiv-2511.15273».isUnit_movingWindow_iff`,
  `Papers.«arxiv-2511.15273».movingWindow_inv_eq_sub`,
  `Papers.«arxiv-2511.15273».movingWindow_inv_eq_sub_of_isUnit`.
* Corollary ($d = r = 1$): `Papers.«arxiv-2511.15273».rankTwo_eq_add_mul_transpose`,
  `Papers.«arxiv-2511.15273».det_windowUpdateCap_rankTwo`,
  `Papers.«arxiv-2511.15273».isUnit_rankTwo_iff`,
  `Papers.«arxiv-2511.15273».rankTwo_inv_eq_sub`,
  `Papers.«arxiv-2511.15273».rankTwo_inv_eq_sub_of_isUnit`.
* Iterative Sherman–Morrison limitations (Bullets 2–3):
  `Papers.«arxiv-2511.15273».movingWindow_intermediate_indefinite_witness`,
  `Papers.«arxiv-2511.15273».movingWindow_intermediate_singularity_witness`.
-/

public section

namespace Papers.arxiv_2511_15273

open Matrix

/-! ### Moving-Window Regressor, Signature, and Capacitance Definitions -/

section Defs

/-- Augmented moving-window regressor matrix $Q = [x_1 \cdots x_d\; y_1 \cdots y_r]$ of size
$n \times (\iota_1 \oplus \iota_2)$ formed from added vectors `x` and removed vectors `y`. -/
def windowRegressor {n ι₁ ι₂ R : Type*} (x : ι₁ → n → R) (y : ι₂ → n → R) :
    Matrix n (ι₁ ⊕ ι₂) R :=
  Matrix.of fun i c ↦ Sum.elim (fun j ↦ x j i) (fun j ↦ y j i) c

lemma windowRegressor_def {n ι₁ ι₂ R : Type*} (x : ι₁ → n → R) (y : ι₂ → n → R) :
    windowRegressor x y = Matrix.of fun i c ↦ Sum.elim (fun j ↦ x j i) (fun j ↦ y j i) c := by
  unfold windowRegressor; rfl

@[simp, grind =]
lemma windowRegressor_apply_inl {n ι₁ ι₂ R : Type*} (x : ι₁ → n → R) (y : ι₂ → n → R)
    (i : n) (j : ι₁) : windowRegressor x y i (Sum.inl j) = x j i := by
  unfold windowRegressor; rfl

@[simp, grind =]
lemma windowRegressor_apply_inr {n ι₁ ι₂ R : Type*} (x : ι₁ → n → R) (y : ι₂ → n → R)
    (i : n) (j : ι₂) : windowRegressor x y i (Sum.inr j) = y j i := by
  unfold windowRegressor; rfl

/-- Block diagonal signature matrix $\mathrm{diag}(1, \dots, 1, -1, \dots, -1)$ on
$\iota_1 \oplus \iota_2$. -/
def windowSignature (ι₁ ι₂ R : Type*) [Zero R] [One R] [Neg R]
    [DecidableEq ι₁] [DecidableEq ι₂] : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  Matrix.diagonal (Sum.elim (fun _ ↦ (1 : R)) (fun _ ↦ (-1 : R)))

lemma windowSignature_def (ι₁ ι₂ R : Type*) [Zero R] [One R] [Neg R]
    [DecidableEq ι₁] [DecidableEq ι₂] :
    windowSignature ι₁ ι₂ R =
      Matrix.diagonal (Sum.elim (fun _ ↦ (1 : R)) (fun _ ↦ (-1 : R))) := by
  unfold windowSignature; rfl

@[simp, grind =]
lemma windowSignature_apply (ι₁ ι₂ R : Type*) [Zero R] [One R] [Neg R]
    [DecidableEq ι₁] [DecidableEq ι₂] (a b : ι₁ ⊕ ι₂) :
    windowSignature ι₁ ι₂ R a b =
      Matrix.diagonal (Sum.elim (fun _ ↦ (1 : R)) (fun _ ↦ (-1 : R))) a b := by
  unfold windowSignature; rfl

/-- Rank-two ($d = r = 1$) regressor matrix $Q = [x_1\; y_1]$ of size $n \times 2$. -/
def windowRegressorTwo {n R : Type*} (x₁ y₁ : n → R) : Matrix n (Fin 2) R :=
  Matrix.of fun i j ↦ if j = 0 then x₁ i else y₁ i

lemma windowRegressorTwo_def {n R : Type*} (x₁ y₁ : n → R) :
    windowRegressorTwo x₁ y₁ = Matrix.of fun i j ↦ if j = 0 then x₁ i else y₁ i := by
  unfold windowRegressorTwo; rfl

@[simp, grind =]
lemma windowRegressorTwo_apply_zero {n R : Type*} (x₁ y₁ : n → R) (i : n) :
    windowRegressorTwo x₁ y₁ i 0 = x₁ i := by
  unfold windowRegressorTwo; rfl

@[simp, grind =]
lemma windowRegressorTwo_apply_one {n R : Type*} (x₁ y₁ : n → R) (i : n) :
    windowRegressorTwo x₁ y₁ i 1 = y₁ i := by
  unfold windowRegressorTwo; rfl

/-- Rank-two signature matrix $D = \mathrm{diag}(1, -1)$ on `Fin 2`. -/
def windowSignatureTwo (R : Type*) [Zero R] [One R] [Neg R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.diagonal ![1, -1]

lemma windowSignatureTwo_def (R : Type*) [Zero R] [One R] [Neg R] :
    windowSignatureTwo R = Matrix.diagonal ![1, -1] := by
  unfold windowSignatureTwo; rfl

@[simp, grind =]
lemma windowSignatureTwo_apply (R : Type*) [Zero R] [One R] [Neg R] (i j : Fin 2) :
    windowSignatureTwo R i j = Matrix.diagonal ![1, -1] i j := by
  unfold windowSignatureTwo; rfl

/-- Moving-window capacitance matrix $U = D + Q^{\mathsf{T}} B^{-1} Q$. -/
noncomputable def windowUpdateCap {n k R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (B : Matrix n n R) (Q : Matrix n k R) (D : Matrix k k R) : Matrix k k R :=
  D + Qᵀ * B⁻¹ * Q

lemma windowUpdateCap_def {n k R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (B : Matrix n n R) (Q : Matrix n k R) (D : Matrix k k R) :
    windowUpdateCap B Q D = D + Qᵀ * B⁻¹ * Q := by
  unfold windowUpdateCap; rfl

@[simp, grind =]
lemma windowUpdateCap_apply {n k R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (B : Matrix n n R) (Q : Matrix n k R) (D : Matrix k k R) (i j : k) :
    windowUpdateCap B Q D i j = (D + Qᵀ * B⁻¹ * Q) i j := by
  unfold windowUpdateCap; rfl

end Defs

/-! ### Algebraic Signature Properties -/

section SignatureAPI

@[simp, grind =]
theorem windowSignature_mul_self (ι₁ ι₂ R : Type*) [Ring R] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] :
    windowSignature ι₁ ι₂ R * windowSignature ι₁ ι₂ R = 1 := by
  rw [windowSignature_def, Matrix.diagonal_mul_diagonal]
  ext a b
  cases a <;> cases b <;> simp [Matrix.diagonal, Matrix.one_apply]

/-- The block signature matrix `windowSignature ι₁ ι₂ R` is a two-sided unit over any ring. -/
theorem isUnit_windowSignature (ι₁ ι₂ R : Type*) [Ring R] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] :
    IsUnit (windowSignature ι₁ ι₂ R) :=
  ⟨⟨windowSignature ι₁ ι₂ R, windowSignature ι₁ ι₂ R,
      windowSignature_mul_self ι₁ ι₂ R, windowSignature_mul_self ι₁ ι₂ R⟩, rfl⟩

/-- Over a commutative ring, `(windowSignature ι₁ ι₂ R)⁻¹ = windowSignature ι₁ ι₂ R`. -/
@[simp, grind =]
theorem windowSignature_inv (ι₁ ι₂ R : Type*) [CommRing R] [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] :
    (windowSignature ι₁ ι₂ R)⁻¹ = windowSignature ι₁ ι₂ R :=
  inv_eq_right_inv (windowSignature_mul_self ι₁ ι₂ R)

@[simp, grind =]
theorem windowSignatureTwo_mul_self (R : Type*) [Ring R] :
    windowSignatureTwo R * windowSignatureTwo R = 1 := by
  rw [windowSignatureTwo_def, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- The rank-two signature matrix `windowSignatureTwo R` is a unit over any ring. -/
theorem isUnit_windowSignatureTwo (R : Type*) [Ring R] :
    IsUnit (windowSignatureTwo R) :=
  ⟨⟨windowSignatureTwo R, windowSignatureTwo R,
      windowSignatureTwo_mul_self R, windowSignatureTwo_mul_self R⟩, rfl⟩

/-- Over a commutative ring, `(windowSignatureTwo R)⁻¹ = windowSignatureTwo R`. -/
@[simp, grind =]
theorem windowSignatureTwo_inv (R : Type*) [CommRing R] :
    (windowSignatureTwo R)⁻¹ = windowSignatureTwo R :=
  inv_eq_right_inv (windowSignatureTwo_mul_self R)

end SignatureAPI

/-! ### Involutive-Signature Woodbury Matrix Inversion (`D^2 = 1`) -/

section InvolutiveWoodbury

variable {n k R : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

private theorem isUnit_of_sq_one {D : Matrix k k R} (hD : D * D = 1) : IsUnit D :=
  ⟨⟨D, D, hD, hD⟩, rfl⟩

private theorem inv_eq_self_of_sq_one {D : Matrix k k R} (hD : D * D = 1) : D⁻¹ = D :=
  inv_eq_right_inv hD

/-- Bidirectional Woodbury invertibility equivalence for `B + Q * D * Qᵀ` whenever `D * D = 1`
and `B` is invertible over a commutative ring `R`. -/
theorem isUnit_add_mul_transpose_of_sq_one {B : Matrix n n R} (Q : Matrix n k R)
    {D : Matrix k k R} (hD : D * D = 1) (hB : IsUnit B) :
    IsUnit (B + Q * D * Qᵀ) ↔ IsUnit (windowUpdateCap B Q D) := by
  have hiff := isUnit_add_mul_mul_iff Q Qᵀ hB (isUnit_of_sq_one hD)
  rwa [inv_eq_self_of_sq_one hD, ← windowUpdateCap_def] at hiff

/-- Woodbury matrix inversion formula for `B + Q * D * Qᵀ` when `D * D = 1`, `IsUnit B`, and
`IsUnit (windowUpdateCap B Q D)`. -/
theorem inv_add_mul_transpose_of_sq_one {B : Matrix n n R} (Q : Matrix n k R) {D : Matrix k k R}
    (hD : D * D = 1) (hB : IsUnit B) (hU : IsUnit (windowUpdateCap B Q D)) :
    (B + Q * D * Qᵀ)⁻¹ = B⁻¹ - B⁻¹ * Q * (windowUpdateCap B Q D)⁻¹ * Qᵀ * B⁻¹ := by
  have hDinv := inv_eq_self_of_sq_one hD
  have hC : IsUnit (D⁻¹ + Qᵀ * B⁻¹ * Q) := by
    rw [hDinv, ← windowUpdateCap_def]
    exact hU
  simpa only [hDinv, ← windowUpdateCap_def] using
    add_mul_mul_inv_eq_sub B Q D Qᵀ hB (isUnit_of_sq_one hD) hC

/-- Woodbury matrix inversion formula for `B + Q * D * Qᵀ` when `D * D = 1`, `IsUnit B`, and
`IsUnit (B + Q * D * Qᵀ)`. -/
theorem inv_add_mul_transpose_of_isUnit_sq_one {B : Matrix n n R} (Q : Matrix n k R)
    {D : Matrix k k R} (hD : D * D = 1) (hB : IsUnit B) (hA : IsUnit (B + Q * D * Qᵀ)) :
    (B + Q * D * Qᵀ)⁻¹ = B⁻¹ - B⁻¹ * Q * (windowUpdateCap B Q D)⁻¹ * Qᵀ * B⁻¹ :=
  inv_add_mul_transpose_of_sq_one Q hD hB ((isUnit_add_mul_transpose_of_sq_one Q hD hB).mp hA)

/-- Determinant lemma for `B + Q * D * Qᵀ` when `D * D = 1` and `IsUnit B`. -/
theorem det_add_mul_transpose_of_sq_one {B : Matrix n n R} (Q : Matrix n k R) {D : Matrix k k R}
    (hD : D * D = 1) (hB : IsUnit B) :
    (B + Q * D * Qᵀ).det = B.det * D.det * (windowUpdateCap B Q D).det := by
  simpa only [inv_eq_self_of_sq_one hD, ← windowUpdateCap_def] using
    det_add_mul_mul_eq_mul_det Q Qᵀ hB (isUnit_of_sq_one hD)

end InvolutiveWoodbury

/-! ### Moving-Window Batch Update Lemma and Rank-Two Corollary -/

section BatchUpdate

variable {n ι₁ ι₂ R : Type*} [CommRing R]

/-- Equivalence of the rank-one addition/removal sum and the compact block factorization
$B + \sum_{j \in \iota_1} x_j x_j^{\mathsf{T}} - \sum_{j \in \iota_2} y_j y_j^{\mathsf{T}}
= B + Q D Q^{\mathsf{T}}$. -/
theorem movingWindow_eq_add_mul_transpose [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (B : Matrix n n R) (x : ι₁ → n → R) (y : ι₂ → n → R) :
    B + (∑ j : ι₁, vecMulVec (x j) (x j)) - (∑ j : ι₂, vecMulVec (y j) (y j)) =
      B + windowRegressor x y * windowSignature ι₁ ι₂ R * (windowRegressor x y)ᵀ := by
  ext i l
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply,
    Matrix.mul_apply, Matrix.transpose_apply, windowSignature_def, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Fintype.sum_sum_type]
  simp only [windowRegressor_apply_inl, windowRegressor_apply_inr, Sum.elim_inl, Sum.elim_inr,
    mul_one, mul_neg, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Symmetry preservation under symmetric rank-one additions and removals. -/
theorem isSymm_movingWindowUpdate [Fintype ι₁] [Fintype ι₂]
    {B : Matrix n n R} (hB : B.IsSymm) (x : ι₁ → n → R) (y : ι₂ → n → R) :
    (B + (∑ j : ι₁, vecMulVec (x j) (x j)) - (∑ j : ι₂, vecMulVec (y j) (y j))).IsSymm := by
  classical
  rw [movingWindow_eq_add_mul_transpose, Matrix.IsSymm, Matrix.transpose_add, hB.eq,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    windowSignature_def, Matrix.diagonal_transpose, Matrix.mul_assoc]

variable [Fintype n] [DecidableEq n] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- Moving-window invertibility equivalence: when `B` is invertible,
$B + \sum_j x_j x_j^{\mathsf{T}} - \sum_j y_j y_j^{\mathsf{T}}$ is invertible iff the
capacitance matrix `windowUpdateCap B (windowRegressor x y) (windowSignature ι₁ ι₂ R)` is
invertible. -/
theorem isUnit_movingWindow_iff {B : Matrix n n R} (hB : IsUnit B)
    (x : ι₁ → n → R) (y : ι₂ → n → R) :
    IsUnit (B + (∑ j : ι₁, vecMulVec (x j) (x j)) - (∑ j : ι₂, vecMulVec (y j) (y j))) ↔
      IsUnit (windowUpdateCap B (windowRegressor x y) (windowSignature ι₁ ι₂ R)) := by
  rw [movingWindow_eq_add_mul_transpose]
  exact isUnit_add_mul_transpose_of_sq_one (windowRegressor x y)
    (windowSignature_mul_self ι₁ ι₂ R) hB

/-- **Batch moving-window Woodbury inversion formula**, assuming invertibility of the
capacitance matrix `windowUpdateCap B (windowRegressor x y) (windowSignature ι₁ ι₂ R)`. -/
theorem movingWindow_inv_eq_sub {B : Matrix n n R} (hB : IsUnit B)
    (x : ι₁ → n → R) (y : ι₂ → n → R)
    (hU : IsUnit (windowUpdateCap B (windowRegressor x y) (windowSignature ι₁ ι₂ R))) :
    let Q := windowRegressor x y
    let U := windowUpdateCap B Q (windowSignature ι₁ ι₂ R)
    (B + (∑ j : ι₁, vecMulVec (x j) (x j)) - (∑ j : ι₂, vecMulVec (y j) (y j)))⁻¹ =
      B⁻¹ - B⁻¹ * Q * U⁻¹ * Qᵀ * B⁻¹ := by
  rw [movingWindow_eq_add_mul_transpose]
  exact inv_add_mul_transpose_of_sq_one (windowRegressor x y)
    (windowSignature_mul_self ι₁ ι₂ R) hB hU

/-- **Batch moving-window Woodbury inversion formula**, assuming invertibility of the updated
matrix $A = B + \sum_j x_j x_j^{\mathsf{T}} - \sum_j y_j y_j^{\mathsf{T}}$. -/
theorem movingWindow_inv_eq_sub_of_isUnit {B : Matrix n n R} (hB : IsUnit B)
    (x : ι₁ → n → R) (y : ι₂ → n → R)
    (hA : IsUnit (B + (∑ j : ι₁, vecMulVec (x j) (x j)) - (∑ j : ι₂, vecMulVec (y j) (y j)))) :
    let Q := windowRegressor x y
    let U := windowUpdateCap B Q (windowSignature ι₁ ι₂ R)
    (B + (∑ j : ι₁, vecMulVec (x j) (x j)) - (∑ j : ι₂, vecMulVec (y j) (y j)))⁻¹ =
      B⁻¹ - B⁻¹ * Q * U⁻¹ * Qᵀ * B⁻¹ :=
  movingWindow_inv_eq_sub hB x y ((isUnit_movingWindow_iff hB x y).mp hA)

/-- Determinant formula for the moving-window batch update matrix. -/
theorem det_movingWindow_eq_mul_det {B : Matrix n n R} (hB : IsUnit B)
    (x : ι₁ → n → R) (y : ι₂ → n → R) :
    (B + (∑ j : ι₁, vecMulVec (x j) (x j)) - (∑ j : ι₂, vecMulVec (y j) (y j))).det =
      B.det * (windowSignature ι₁ ι₂ R).det *
        (windowUpdateCap B (windowRegressor x y) (windowSignature ι₁ ι₂ R)).det := by
  rw [movingWindow_eq_add_mul_transpose]
  exact det_add_mul_transpose_of_sq_one (windowRegressor x y)
    (windowSignature_mul_self ι₁ ι₂ R) hB

end BatchUpdate

section RankTwoCorollary

variable {n R : Type*} [CommRing R]

/-- Rank-two ($d = r = 1$) compact update factorization:
$B + x_1 x_1^{\mathsf{T}} - y_1 y_1^{\mathsf{T}} = B + [x_1\; y_1]\, \mathrm{diag}(1, -1)\,
[x_1\; y_1]^{\mathsf{T}}$. -/
theorem rankTwo_eq_add_mul_transpose (B : Matrix n n R) (x₁ y₁ : n → R) :
    B + vecMulVec x₁ x₁ - vecMulVec y₁ y₁ =
      B + windowRegressorTwo x₁ y₁ * windowSignatureTwo R * (windowRegressorTwo x₁ y₁)ᵀ := by
  ext i l
  simp only [Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, windowSignatureTwo_def, Matrix.diagonal_apply,
    Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, mul_zero, zero_add, add_zero,
    windowRegressorTwo_apply_zero, windowRegressorTwo_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one]
  ring

variable [Fintype n] [DecidableEq n]

/-- Explicit $2 \times 2$ determinant formula for the rank-two capacitance matrix
$U = \mathrm{diag}(1, -1) + [x_1\; y_1]^{\mathsf{T}} B^{-1} [x_1\; y_1]$. -/
theorem det_windowUpdateCap_rankTwo (B : Matrix n n R) (x₁ y₁ : n → R) :
    (windowUpdateCap B (windowRegressorTwo x₁ y₁) (windowSignatureTwo R)).det =
      (1 + x₁ ⬝ᵥ (B⁻¹ *ᵥ x₁)) * (-1 + y₁ ⬝ᵥ (B⁻¹ *ᵥ y₁)) -
        (x₁ ⬝ᵥ (B⁻¹ *ᵥ y₁)) * (y₁ ⬝ᵥ (B⁻¹ *ᵥ x₁)) := by
  have hdiag00 : windowSignatureTwo R 0 0 = 1 := by simp [Matrix.diagonal]
  have hdiag11 : windowSignatureTwo R 1 1 = -1 := by simp [Matrix.diagonal]
  have hdiag01 : windowSignatureTwo R 0 1 = 0 := by simp [Matrix.diagonal]
  have hdiag10 : windowSignatureTwo R 1 0 = 0 := by simp [Matrix.diagonal]
  have hquad (u v : n → R) (j k : Fin 2) (hju : ∀ i, windowRegressorTwo x₁ y₁ i j = u i)
      (hkv : ∀ i, windowRegressorTwo x₁ y₁ i k = v i) :
      ((windowRegressorTwo x₁ y₁)ᵀ * B⁻¹ * windowRegressorTwo x₁ y₁) j k = u ⬝ᵥ (B⁻¹ *ᵥ v) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, hju, hkv,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [Matrix.det_fin_two]
  simp only [windowUpdateCap_apply, Matrix.add_apply, hdiag00, hdiag11, hdiag01, hdiag10,
    zero_add,
    hquad x₁ x₁ 0 0 (windowRegressorTwo_apply_zero x₁ y₁) (windowRegressorTwo_apply_zero x₁ y₁),
    hquad y₁ y₁ 1 1 (windowRegressorTwo_apply_one x₁ y₁) (windowRegressorTwo_apply_one x₁ y₁),
    hquad x₁ y₁ 0 1 (windowRegressorTwo_apply_zero x₁ y₁) (windowRegressorTwo_apply_one x₁ y₁),
    hquad y₁ x₁ 1 0 (windowRegressorTwo_apply_one x₁ y₁) (windowRegressorTwo_apply_zero x₁ y₁)]

/-- Rank-two ($d = r = 1$) bidirectional invertibility equivalence. -/
theorem isUnit_rankTwo_iff {B : Matrix n n R} (hB : IsUnit B) (x₁ y₁ : n → R) :
    IsUnit (B + vecMulVec x₁ x₁ - vecMulVec y₁ y₁) ↔
      IsUnit (windowUpdateCap B (windowRegressorTwo x₁ y₁) (windowSignatureTwo R)) := by
  rw [rankTwo_eq_add_mul_transpose]
  exact isUnit_add_mul_transpose_of_sq_one (windowRegressorTwo x₁ y₁)
    (windowSignatureTwo_mul_self R) hB

/-- Rank-two ($d = r = 1$) batch Woodbury inversion corollary assuming capacitance invertibility. -/
theorem rankTwo_inv_eq_sub {B : Matrix n n R} (hB : IsUnit B) (x₁ y₁ : n → R)
    (hU : IsUnit (windowUpdateCap B (windowRegressorTwo x₁ y₁) (windowSignatureTwo R))) :
    let Q := windowRegressorTwo x₁ y₁
    let U := windowUpdateCap B Q (windowSignatureTwo R)
    (B + vecMulVec x₁ x₁ - vecMulVec y₁ y₁)⁻¹ = B⁻¹ - B⁻¹ * Q * U⁻¹ * Qᵀ * B⁻¹ := by
  rw [rankTwo_eq_add_mul_transpose]
  exact inv_add_mul_transpose_of_sq_one (windowRegressorTwo x₁ y₁)
    (windowSignatureTwo_mul_self R) hB hU

/-- Rank-two ($d = r = 1$) batch Woodbury inversion corollary assuming updated-matrix
invertibility. -/
theorem rankTwo_inv_eq_sub_of_isUnit {B : Matrix n n R} (hB : IsUnit B) (x₁ y₁ : n → R)
    (hA : IsUnit (B + vecMulVec x₁ x₁ - vecMulVec y₁ y₁)) :
    let Q := windowRegressorTwo x₁ y₁
    let U := windowUpdateCap B Q (windowSignatureTwo R)
    (B + vecMulVec x₁ x₁ - vecMulVec y₁ y₁)⁻¹ = B⁻¹ - B⁻¹ * Q * U⁻¹ * Qᵀ * B⁻¹ :=
  rankTwo_inv_eq_sub hB x₁ y₁ ((isUnit_rankTwo_iff hB x₁ y₁).mp hA)

end RankTwoCorollary

/-! ### Positive-Definite and Intermediate-Singularity Witnesses -/

section Witnesses

/-- Concrete $3 \times 3$ positive-definite moving-window update witness with $d = 1, r = 1$:
starting from $B = \mathrm{diag}(2, 4, 2) \succ 0$, adding $x_1 = (1, 0, 1)^{\mathsf{T}}$ and
removing $y_1 = (0, 1, 0)^{\mathsf{T}}$ simultaneously yields
$A = B + x_1 x_1^{\mathsf{T}} - y_1 y_1^{\mathsf{T}} \ne B$ positive definite, invertible
capacitance matrix, and exact agreement with the Woodbury batch inverse. -/
theorem movingWindow_spd_witness :
    Nontrivial (Fin 3) ∧
      let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 4, 2]
      let x : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![1, 0, 1]
      let y : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![0, 1, 0]
      let A := B + (∑ j : Fin 1, vecMulVec (x j) (x j)) - (∑ j : Fin 1, vecMulVec (y j) (y j))
      let Q := windowRegressor x y
      let U := windowUpdateCap B Q (windowSignature (Fin 1) (Fin 1) ℝ)
      B.PosDef ∧
        A.PosDef ∧
        A ≠ B ∧
        IsUnit U ∧
        A⁻¹ = B⁻¹ - B⁻¹ * Q * U⁻¹ * Qᵀ * B⁻¹ := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 4, 2]
  let x : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![1, 0, 1]
  let y : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![0, 1, 0]
  let A := B + (∑ j : Fin 1, vecMulVec (x j) (x j)) - (∑ j : Fin 1, vecMulVec (y j) (y j))
  have hB : B.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hSym : A.IsSymm := isSymm_movingWindowUpdate hB.isHermitian.isSymm x y
  have hA : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hSym fun v hv ↦ ?_
    have hq : star v ⬝ᵥ (A *ᵥ v) =
        2 * v 0 ^ 2 + 3 * v 1 ^ 2 + 2 * v 2 ^ 2 + (v 0 + v 2) ^ 2 := by
      simp [A, B, x, y, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      ring
    rw [hq]
    have hsum : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      exact hv (funext fun i ↦ by fin_cases i <;> assumption)
    nlinarith [sq_nonneg (v 0 + v 2)]
  have hAne : A ≠ B := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    simp only [A, B, x, y, Fin.sum_univ_one, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply_eq, vecMulVec_apply, Matrix.cons_val_zero] at h00
    norm_num at h00
  have hU : IsUnit (windowUpdateCap B (windowRegressor x y) (windowSignature (Fin 1) (Fin 1) ℝ)) :=
    (isUnit_movingWindow_iff hB.isUnit x y).mp hA.isUnit
  exact ⟨hB, hA, hAne, hU, movingWindow_inv_eq_sub hB.isUnit x y hU⟩

/-- Concrete intermediate-singularity witness illustrating why single-pass batch Woodbury avoids
step-by-step Sherman–Morrison failures: for $B = I_2 \succ 0$, adding $x_1 = (2, 0)^{\mathsf{T}}$
and removing $y_1 = (1, 0)^{\mathsf{T}}$ yields
$A = B + x_1 x_1^{\mathsf{T}} - y_1 y_1^{\mathsf{T}} = \mathrm{diag}(4, 1) \succ 0$ ($A \ne B$) with
invertible capacitance matrix, even though performing the rank-one removal
$B - y_1 y_1^{\mathsf{T}}$ first yields a singular intermediate matrix $\mathrm{diag}(0, 1)$. -/
theorem movingWindow_intermediate_singularity_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x₁ : Fin 2 → ℝ := ![2, 0]
    let y₁ : Fin 2 → ℝ := ![1, 0]
    let A := B + vecMulVec x₁ x₁ - vecMulVec y₁ y₁
    let Q := windowRegressorTwo x₁ y₁
    let U := windowUpdateCap B Q (windowSignatureTwo ℝ)
    B.PosDef ∧
      A.PosDef ∧
      A ≠ B ∧
      ¬ IsUnit (B - vecMulVec y₁ y₁) ∧
      IsUnit U ∧
      A⁻¹ = B⁻¹ - B⁻¹ * Q * U⁻¹ * Qᵀ * B⁻¹ := by
  intro B x₁ y₁ A Q U
  have hB : B.PosDef := PosDef.one
  have hAeq : A = Matrix.diagonal ![4, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, x₁, y₁]
    norm_num
  have hA : A.PosDef := by
    rw [hAeq]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAne : A ≠ B := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    rw [hAeq] at h00
    simp only [B, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.one_apply_eq] at h00
    norm_num at h00
  have hMidDet : (B - vecMulVec y₁ y₁).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [B, y₁]
  have hMidNotUnit : ¬ IsUnit (B - vecMulVec y₁ y₁) := by
    rw [Matrix.isUnit_iff_isUnit_det, hMidDet]
    exact not_isUnit_zero
  have hU : IsUnit U := (isUnit_rankTwo_iff hB.isUnit x₁ y₁).mp hA.isUnit
  exact ⟨hB, hA, hAne, hMidNotUnit, hU, rankTwo_inv_eq_sub hB.isUnit x₁ y₁ hU⟩

/-- Concrete intermediate loss-of-positive-definiteness witness illustrating iterative
Sherman–Morrison instability: for $B = I_2 \succ 0$, adding $x_1 = (3, 0)^{\mathsf{T}}$ and
removing $y_1 = (2, 0)^{\mathsf{T}}$ produces $A = \mathrm{diag}(6, 1) \succ 0$ ($A \ne B$) with
invertible capacitance matrix and exact Woodbury batch inverse, whereas performing the rank-one
downdate first produces an invertible symmetric intermediate matrix
$M = B - y_1 y_1^{\mathsf{T}} = \mathrm{diag}(-3, 1)$ that is no longer positive definite. -/
theorem movingWindow_intermediate_indefinite_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let x₁ : Fin 2 → ℝ := ![3, 0]
    let y₁ : Fin 2 → ℝ := ![2, 0]
    let A := B + vecMulVec x₁ x₁ - vecMulVec y₁ y₁
    let M := B - vecMulVec y₁ y₁
    let Q := windowRegressorTwo x₁ y₁
    let U := windowUpdateCap B Q (windowSignatureTwo ℝ)
    B.PosDef ∧
      A.PosDef ∧
      A ≠ B ∧
      IsUnit M ∧
      M.IsSymm ∧
      ¬ M.PosDef ∧
      IsUnit U ∧
      A⁻¹ = B⁻¹ - B⁻¹ * Q * U⁻¹ * Qᵀ * B⁻¹ := by
  intro B x₁ y₁ A M Q U
  have hB : B.PosDef := PosDef.one
  have hAeq : A = Matrix.diagonal ![6, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, x₁, y₁]
    norm_num
  have hA : A.PosDef := by
    rw [hAeq]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAne : A ≠ B := by
    intro h
    have h00 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 0) h
    rw [hAeq] at h00
    simp only [B, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.one_apply_eq] at h00
    norm_num at h00
  have hMeq : M = Matrix.diagonal ![-3, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, B, y₁]
    norm_num
  have hMDet : M.det = -3 := by
    rw [hMeq, Matrix.det_fin_two]
    simp
  have hMUnit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, hMDet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hMSymm : M.IsSymm := by
    rw [hMeq]
    exact Matrix.isSymm_diagonal _
  have hMNotPosDef : ¬ M.PosDef := by
    intro hM
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      simp at h00
    have hpos := hM.dotProduct_mulVec_pos hv
    rw [hMeq] at hpos
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hpos
    norm_num at hpos
  have hU : IsUnit U := (isUnit_rankTwo_iff hB.isUnit x₁ y₁).mp hA.isUnit
  exact ⟨hB, hA, hAne, hMUnit, hMSymm, hMNotPosDef, hU, rankTwo_inv_eq_sub hB.isUnit x₁ y₁ hU⟩

end Witnesses

end Papers.arxiv_2511_15273
