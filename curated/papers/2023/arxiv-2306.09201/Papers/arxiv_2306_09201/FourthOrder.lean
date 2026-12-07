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

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2306_09201.BMAlgebra

/-!
# Fourth-Order Tensor BM-Decomposition and Color Video Regularization

This module formalizes the fourth-order Bhattacharya–Mesner product (`bmp4`), `BM₄`-rank
(`bm4Rank`), decoupled fourth-order linear least-squares subproblems, fourth-order cyclic tensor
transposes, alternating least-squares (ALS) updates, and cross-channel regularized color video
decomposition from Section 9 of Fan Tian, Misha E. Kilmer, Eric Miller, and Abani Patra,
*Tensor BM-Decomposition for Compression and Analysis of Video Data* (`arXiv:2306.09201v1`).
All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09201.channelSlice4`, `Papers.arxiv_2306_09201.lateralSlice4`,
  `Papers.arxiv_2306_09201.frontalSlice4`, `Papers.arxiv_2306_09201.horizontalSlice4`:
  order-3 channel slices and conformable inner-dimension factor slices of fourth-order tensors.
- `Papers.arxiv_2306_09201.bmp4`, `Papers.arxiv_2306_09201.bm4Rank`,
  `Papers.arxiv_2306_09201.bm4Rank_eq_sup_bmRank`: fourth-order triplet product, outer-slice
  decomposition, `BM₄`-rank bounds, and exact channel-supremum characterization.
- `Papers.arxiv_2306_09201.frobNormSq4`, `Papers.arxiv_2306_09201.frobNorm4`,
  `Papers.arxiv_2306_09201.vecTube4`, `Papers.arxiv_2306_09201.foldTube4`,
  `Papers.arxiv_2306_09201.matBlock4`: fourth-order Frobenius norm, column-major tube-channel
  vectorization, block-diagonal coefficient matrices, and fiberwise least-squares decoupling.
- `Papers.arxiv_2306_09201.transpose4`, `Papers.arxiv_2306_09201.transpose4Sq`,
  `Papers.arxiv_2306_09201.bmp4_transpose4`, `Papers.arxiv_2306_09201.bmd4AlsStep`,
  `Papers.arxiv_2306_09201.bmd4AlsIter`: fourth-order cyclic transposes, transpose covariance
  of `bmp4`, invariance of `bm4Rank`, and monotonic residual descent of fourth-order BMD-ALS.
- `Papers.arxiv_2306_09201.colorDiffMat`, `Papers.arxiv_2306_09201.colorRegObj`,
  `Papers.arxiv_2306_09201.colorRegAlsStep`, `Papers.arxiv_2306_09201.colorRegAlsIter`:
  inter-channel finite-difference operator, pairwise channel norm bounds, color-regularized
  fourth-order objective, fiberwise least-squares decoupling, and monotonic ALS descent.

## Source correspondence

- `bmp_paper.tex`, lines 691–702 (Section 9, Definitions 9.1–9.2, Eq. (9.1)): `channelSlice4`,
  `lateralSlice4`, `frontalSlice4`, `horizontalSlice4`, `bmp4`, `bmp4_eq_sum_outerSlices4`,
  `bm4Rank`, `bm4Rank_eq_sInf_outerSlices4`, and `bm4Rank_eq_sup_bmRank`.
- `bmp_paper.tex`, lines 705–755 (Subsection 9.1, Eqs. (9.2)–(9.4), Definition 9.3, Theorem 9.4):
  `frobNormSq4`, `frobNorm4`, `vecTube4`, `matBlock4`, `frobNormSq4_sub_bmp4_eq_sum_matBlock4`,
  `forall_frobNormSq4_sub_bmp4_le_iff`, `transpose4`, `transpose4Sq`, `bmp4_transpose4`,
  `bmd4AlsStep`, `bmd4AlsIter`, and `frobNormSq4_bmd4AlsStep_le`.
- `bmp_paper.tex`, lines 756–793 (Subsection 9.2, Eqs. (9.5)–(9.8)): `colorDiffMat`,
  `norm_colorDiffMat_mulVec_vecTube4_sq`, `norm_colorDiffMat_mulVec_vecTube4_lt_imp`,
  `colorRegObj`, fiberwise subproblem characterizations, `colorRegAlsStep`, `colorRegAlsIter`,
  and `colorRegObj_colorRegAlsStep_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_09201

open scoped Matrix ComplexOrder

/-! ### Channel slices, inner-dimension factor slices, and `bmp4` -/

section BMP4

variable {m ℓ p n q : ℕ} {R S : Type*}

/-- Extracts the `z`-th channel slice `X_{:, :, :, z}` of a fourth-order tensor `X` as an
`m × p × n` third-order tensor. -/
def channelSlice4 (X : Tensor4 m p n q R) (z : Fin q) : Tensor3 m p n R :=
  fun i j k ↦ X i j k z
theorem channelSlice4_def (X : Tensor4 m p n q R) (z : Fin q) :
    channelSlice4 X z = fun i j k ↦ X i j k z := rfl
@[simp, grind =] theorem channelSlice4_apply (X : Tensor4 m p n q R) (z : Fin q)
    (i : Fin m) (j : Fin p) (k : Fin n) : channelSlice4 X z i j k = X i j k z := rfl

/-- Two fourth-order tensors are equal if and only if all of their order-3 channel slices agree. -/
theorem tensor4_ext_channelSlice4 {X Y : Tensor4 m p n q R} :
    X = Y ↔ ∀ z : Fin q, channelSlice4 X z = channelSlice4 Y z :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ funext fun i ↦ funext fun j ↦ funext fun k ↦ funext fun z ↦
    congr_fun (congr_fun (congr_fun (h z) i) j) k⟩

@[simp] theorem channelSlice4_zero [Zero R] (z : Fin q) :
    channelSlice4 (0 : Tensor4 m p n q R) z = 0 := rfl
theorem channelSlice4_add [Add R] (X Y : Tensor4 m p n q R) (z : Fin q) :
    channelSlice4 (X + Y) z = channelSlice4 X z + channelSlice4 Y z := rfl
theorem channelSlice4_neg [Neg R] (X : Tensor4 m p n q R) (z : Fin q) :
    channelSlice4 (-X) z = -channelSlice4 X z := rfl
theorem channelSlice4_sub [Sub R] (X Y : Tensor4 m p n q R) (z : Fin q) :
    channelSlice4 (X - Y) z = channelSlice4 X z - channelSlice4 Y z := rfl
theorem channelSlice4_smul [SMul S R] (c : S) (X : Tensor4 m p n q R) (z : Fin q) :
    channelSlice4 (c • X) z = c • channelSlice4 X z := rfl
@[simp] theorem channelSlice4_ones4 (m p n q : ℕ) (R : Type*) [One R] (z : Fin q) :
    channelSlice4 (ones4 m p n q R) z = ones3 m p n R := by ext i j k; simp

/-- Extracts the `t`-th lateral inner slice `A_{:, t, :, :}` of `A : Tensor4 m ℓ n q R` as an
`m × 1 × n × q` fourth-order slice tensor. -/
def lateralSlice4 (A : Tensor4 m ℓ n q R) (t : Fin ℓ) : Tensor4 m 1 n q R :=
  fun i _ k z ↦ A i t k z
theorem lateralSlice4_def (A : Tensor4 m ℓ n q R) (t : Fin ℓ) :
    lateralSlice4 A t = fun i _ k z ↦ A i t k z := rfl
@[simp, grind =] theorem lateralSlice4_apply (A : Tensor4 m ℓ n q R) (t : Fin ℓ)
    (i : Fin m) (u : Fin 1) (k : Fin n) (z : Fin q) :
    lateralSlice4 A t i u k z = A i t k z := rfl

/-- Extracts the `t`-th frontal inner slice `B_{:, :, t, :}` of `B : Tensor4 m p ℓ q R` as an
`m × p × 1 × q` fourth-order slice tensor. -/
def frontalSlice4 (B : Tensor4 m p ℓ q R) (t : Fin ℓ) : Tensor4 m p 1 q R :=
  fun i j _ z ↦ B i j t z
theorem frontalSlice4_def (B : Tensor4 m p ℓ q R) (t : Fin ℓ) :
    frontalSlice4 B t = fun i j _ z ↦ B i j t z := rfl
@[simp, grind =] theorem frontalSlice4_apply (B : Tensor4 m p ℓ q R) (t : Fin ℓ)
    (i : Fin m) (j : Fin p) (u : Fin 1) (z : Fin q) :
    frontalSlice4 B t i j u z = B i j t z := rfl

/-- Extracts the `t`-th horizontal inner slice `C_{t, :, :, :}` of `C : Tensor4 ℓ p n q R` as a
`1 × p × n × q` fourth-order slice tensor. -/
def horizontalSlice4 (C : Tensor4 ℓ p n q R) (t : Fin ℓ) : Tensor4 1 p n q R :=
  fun _ j k z ↦ C t j k z
theorem horizontalSlice4_def (C : Tensor4 ℓ p n q R) (t : Fin ℓ) :
    horizontalSlice4 C t = fun _ j k z ↦ C t j k z := rfl
@[simp, grind =] theorem horizontalSlice4_apply (C : Tensor4 ℓ p n q R) (t : Fin ℓ)
    (u : Fin 1) (j : Fin p) (k : Fin n) (z : Fin q) :
    horizontalSlice4 C t u j k z = C t j k z := rfl

@[simp] theorem channelSlice4_lateralSlice4 (A : Tensor4 m ℓ n q R) (t : Fin ℓ) (z : Fin q) :
    channelSlice4 (lateralSlice4 A t) z = lateralSlice (channelSlice4 A z) t := by ext; simp
@[simp] theorem channelSlice4_frontalSlice4 (B : Tensor4 m p ℓ q R) (t : Fin ℓ) (z : Fin q) :
    channelSlice4 (frontalSlice4 B t) z = frontalSlice (channelSlice4 B z) t := by ext; simp
@[simp] theorem channelSlice4_horizontalSlice4 (C : Tensor4 ℓ p n q R) (t : Fin ℓ) (z : Fin q) :
    channelSlice4 (horizontalSlice4 C t) z = horizontalSlice (channelSlice4 C z) t := by ext; simp

/-- Fourth-order Bhattacharya–Mesner-like triplet product `bmp4 A B C` of conformable fourth-order
tensors `A : m × ℓ × n × q`, `B : m × p × ℓ × q`, and `C : ℓ × p × n × q`, holding the fourth
(channel) index fixed across the inner contraction. -/
def bmp4 [Semiring R] (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R) (C : Tensor4 ℓ p n q R) :
    Tensor4 m p n q R :=
  fun i j k z ↦ ∑ t : Fin ℓ, A i t k z * B i j t z * C t j k z
theorem bmp4_def [Semiring R] (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R)
    (C : Tensor4 ℓ p n q R) :
    bmp4 A B C = fun i j k z ↦ ∑ t : Fin ℓ, A i t k z * B i j t z * C t j k z := rfl
@[simp, grind =] theorem bmp4_apply [Semiring R] (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R)
    (C : Tensor4 ℓ p n q R) (i : Fin m) (j : Fin p) (k : Fin n) (z : Fin q) :
    bmp4 A B C i j k z = ∑ t : Fin ℓ, A i t k z * B i j t z * C t j k z := rfl

@[simp] theorem bmp4_zero_left [Semiring R] (B : Tensor4 m p ℓ q R) (C : Tensor4 ℓ p n q R) :
    bmp4 (0 : Tensor4 m ℓ n q R) B C = 0 := by ext; simp
@[simp] theorem bmp4_zero_mid [Semiring R] (A : Tensor4 m ℓ n q R) (C : Tensor4 ℓ p n q R) :
    bmp4 A (0 : Tensor4 m p ℓ q R) C = 0 := by ext; simp
@[simp] theorem bmp4_zero_right [Semiring R] (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R) :
    bmp4 A B (0 : Tensor4 ℓ p n q R) = 0 := by ext; simp
/-- `bmp4` over empty inner dimension `ℓ = 0` is zero. -/
@[simp] theorem bmp4_fin_zero [Semiring R] (A : Tensor4 m 0 n q R) (B : Tensor4 m p 0 q R)
    (C : Tensor4 0 p n q R) : bmp4 A B C = 0 := by ext; simp

theorem bmp4_add_left [Semiring R] (A₁ A₂ : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R)
    (C : Tensor4 ℓ p n q R) : bmp4 (A₁ + A₂) B C = bmp4 A₁ B C + bmp4 A₂ B C := by
  ext; simp [add_mul, Finset.sum_add_distrib]
theorem bmp4_add_mid [Semiring R] (A : Tensor4 m ℓ n q R) (B₁ B₂ : Tensor4 m p ℓ q R)
    (C : Tensor4 ℓ p n q R) : bmp4 A (B₁ + B₂) C = bmp4 A B₁ C + bmp4 A B₂ C := by
  ext; simp [mul_add, add_mul, Finset.sum_add_distrib]
theorem bmp4_add_right [Semiring R] (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R)
    (C₁ C₂ : Tensor4 ℓ p n q R) : bmp4 A B (C₁ + C₂) = bmp4 A B C₁ + bmp4 A B C₂ := by
  ext; simp [mul_add, Finset.sum_add_distrib]
theorem bmp4_smul_left [Semiring R] (r : R) (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R)
    (C : Tensor4 ℓ p n q R) : bmp4 (r • A) B C = r • bmp4 A B C := by
  ext; simp [mul_assoc, Finset.mul_sum]
theorem bmp4_smul_mid [CommSemiring R] (r : R) (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R)
    (C : Tensor4 ℓ p n q R) : bmp4 A (r • B) C = r • bmp4 A B C := by
  ext i j k z
  simp only [bmp4_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem bmp4_smul_right [CommSemiring R] (r : R) (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R)
    (C : Tensor4 ℓ p n q R) : bmp4 A B (r • C) = r • bmp4 A B C := by
  ext i j k z
  simp only [bmp4_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Each channel slice `z` of `bmp4 A B C` is the third-order `bmp` of the `z`-th channel slices
of `A`, `B`, and `C`. -/
@[simp] theorem channelSlice4_bmp4 [Semiring R] (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R)
    (C : Tensor4 ℓ p n q R) (z : Fin q) :
    channelSlice4 (bmp4 A B C) z =
      bmp (channelSlice4 A z) (channelSlice4 B z) (channelSlice4 C z) := by
  ext i j k; simp

/-- Every `bmp4` product expands as the sum over `t : Fin ℓ` of `BM₄`-outer products of the `t`-th
conformable lateral, frontal, and horizontal slice tensors. -/
theorem bmp4_eq_sum_outerSlices4 [Semiring R] (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R)
    (C : Tensor4 ℓ p n q R) :
    bmp4 A B C =
      ∑ t : Fin ℓ, bmp4 (lateralSlice4 A t) (frontalSlice4 B t) (horizontalSlice4 C t) := by
  ext i j k z; simp

/-- A fourth-order tensor `X` is a `bmp4` of inner dimension `ℓ` if and only if `X` is a sum of `ℓ`
`BM₄`-outer products of conformable inner-dimension-`1` slice tensors. -/
theorem exists_bmp4_iff_exists_sum_outerSlices4 [Semiring R] (X : Tensor4 m p n q R) (ℓ : ℕ) :
    (∃ (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R) (C : Tensor4 ℓ p n q R), X = bmp4 A B C) ↔
      ∃ (As : Fin ℓ → Tensor4 m 1 n q R) (Bs : Fin ℓ → Tensor4 m p 1 q R)
        (Cs : Fin ℓ → Tensor4 1 p n q R), X = ∑ t : Fin ℓ, bmp4 (As t) (Bs t) (Cs t) := by
  constructor
  · rintro ⟨A, B, C, rfl⟩
    exact ⟨lateralSlice4 A, frontalSlice4 B, horizontalSlice4 C, bmp4_eq_sum_outerSlices4 A B C⟩
  · rintro ⟨As, Bs, Cs, rfl⟩
    refine ⟨fun i t k z ↦ As t i 0 k z, fun i j t z ↦ Bs t i j 0 z,
      fun t j k z ↦ Cs t 0 j k z, ?_⟩
    ext i j k z; simp

/-- A fourth-order tensor `X` admits a `bmp4` factorization of inner dimension `ℓ` if and only if
every order-3 channel slice `channelSlice4 X z` admits a `bmp` factorization of inner dimension
`ℓ`. -/
theorem exists_bmp4_iff_forall_channelSlice4 [Semiring R] (X : Tensor4 m p n q R) (ℓ : ℕ) :
    (∃ (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R) (C : Tensor4 ℓ p n q R), X = bmp4 A B C) ↔
      ∀ z : Fin q, ∃ (Az : Tensor3 m ℓ n R) (Bz : Tensor3 m p ℓ R) (Cz : Tensor3 ℓ p n R),
        channelSlice4 X z = bmp Az Bz Cz := by
  constructor
  · rintro ⟨A, B, C, rfl⟩ z
    exact ⟨channelSlice4 A z, channelSlice4 B z, channelSlice4 C z, channelSlice4_bmp4 A B C z⟩
  · intro h
    choose Az Bz Cz hEq using h
    refine ⟨fun i t k z ↦ Az z i t k, fun i j t z ↦ Bz z i j t, fun t j k z ↦ Cz z t j k, ?_⟩
    rw [tensor4_ext_channelSlice4]
    intro z; rw [hEq z, channelSlice4_bmp4]; rfl

/-! ### `BM₄`-rank and channel-supremum characterization -/

/-- The `BM₄`-rank of a fourth-order tensor `X`, defined as the minimum inner dimension `ℓ` over
all `bmp4` factorizations `X = bmp4 A B C`. -/
noncomputable def bm4Rank [Semiring R] (X : Tensor4 m p n q R) : ℕ :=
  sInf {ℓ : ℕ |
    ∃ (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R) (C : Tensor4 ℓ p n q R), X = bmp4 A B C}
theorem bm4Rank_def [Semiring R] (X : Tensor4 m p n q R) :
    bm4Rank X = sInf {ℓ : ℕ |
      ∃ (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R) (C : Tensor4 ℓ p n q R),
        X = bmp4 A B C} := rfl

/-- Equivalent characterization of `bm4Rank` as the minimum number of `BM₄`-outer products of
conformable slice tensors summing to `X`. -/
theorem bm4Rank_eq_sInf_outerSlices4 [Semiring R] (X : Tensor4 m p n q R) :
    bm4Rank X = sInf {ℓ : ℕ |
      ∃ (As : Fin ℓ → Tensor4 m 1 n q R) (Bs : Fin ℓ → Tensor4 m p 1 q R)
        (Cs : Fin ℓ → Tensor4 1 p n q R), X = ∑ t : Fin ℓ, bmp4 (As t) (Bs t) (Cs t)} := by
  rw [bm4Rank_def]; congr 1; ext ℓ; exact exists_bmp4_iff_exists_sum_outerSlices4 X ℓ

/-- Every `m × p × n × q` tensor admits an exact `bmp4` factorization of inner dimension `m`. -/
theorem exists_bmp4_dim_left [Semiring R] (X : Tensor4 m p n q R) :
    ∃ (A : Tensor4 m m n q R) (B : Tensor4 m p m q R) (C : Tensor4 m p n q R), X = bmp4 A B C := by
  refine ⟨fun i t _ _ ↦ if i = t then 1 else 0, ones4 m p m q R, X, ?_⟩
  ext i j k z; simp only [bmp4_apply, ones4_apply, mul_one]
  rw [Finset.sum_eq_single i]
  · simp
  · intro t _ hti; simp [hti.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Every `m × p × n × q` tensor admits an exact `bmp4` factorization of inner dimension `p`. -/
theorem exists_bmp4_dim_mid [Semiring R] (X : Tensor4 m p n q R) :
    ∃ (A : Tensor4 m p n q R) (B : Tensor4 m p p q R) (C : Tensor4 p p n q R), X = bmp4 A B C := by
  refine ⟨X, fun _ j t _ ↦ if t = j then 1 else 0, ones4 p p n q R, ?_⟩
  ext i j k z; simp only [bmp4_apply, ones4_apply, mul_one]
  rw [Finset.sum_eq_single j]
  · simp
  · intro t _ htj; simp [htj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Every `m × p × n × q` tensor admits an exact `bmp4` factorization of inner dimension `n`. -/
theorem exists_bmp4_dim_right [Semiring R] (X : Tensor4 m p n q R) :
    ∃ (A : Tensor4 m n n q R) (B : Tensor4 m p n q R) (C : Tensor4 n p n q R), X = bmp4 A B C := by
  refine ⟨fun _ t k _ ↦ if t = k then 1 else 0, X, ones4 n p n q R, ?_⟩
  ext i j k z; simp only [bmp4_apply, ones4_apply, mul_one]
  rw [Finset.sum_eq_single k]
  · simp
  · intro t _ htk; simp [htk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private theorem bmp4_set_nonempty [Semiring R] (X : Tensor4 m p n q R) :
    {ℓ : ℕ | ∃ (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R) (C : Tensor4 ℓ p n q R),
      X = bmp4 A B C}.Nonempty :=
  ⟨m, exists_bmp4_dim_left X⟩

/-- Every fourth-order tensor `X` admits an exact `bmp4` factorization achieving inner dimension
`bm4Rank X`. -/
theorem exists_bmp4_bm4Rank [Semiring R] (X : Tensor4 m p n q R) :
    ∃ (A : Tensor4 m (bm4Rank X) n q R) (B : Tensor4 m p (bm4Rank X) q R)
      (C : Tensor4 (bm4Rank X) p n q R), X = bmp4 A B C :=
  Nat.sInf_mem (bmp4_set_nonempty X)

private theorem exists_bmp4_mono [Semiring R] {X : Tensor4 m p n q R} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂)
    (hX : ∃ (A : Tensor4 m ℓ₁ n q R) (B : Tensor4 m p ℓ₁ q R) (C : Tensor4 ℓ₁ p n q R),
      X = bmp4 A B C) :
    ∃ (A : Tensor4 m ℓ₂ n q R) (B : Tensor4 m p ℓ₂ q R) (C : Tensor4 ℓ₂ p n q R),
      X = bmp4 A B C := by
  induction h with
  | refl => exact hX
  | @step ℓ _ ih =>
    obtain ⟨A, B, C, rfl⟩ := ih
    refine ⟨fun i t k z ↦ Fin.lastCases 0 (fun t₀ ↦ A i t₀ k z) t,
      fun i j t z ↦ Fin.lastCases 0 (fun t₀ ↦ B i j t₀ z) t,
      fun t j k z ↦ Fin.lastCases 0 (fun t₀ ↦ C t₀ j k z) t, ?_⟩
    ext i j k z; simp [Fin.sum_univ_castSucc]

/-- Zero-padding lemma: if `bm4Rank X ≤ ℓ`, then `X` admits a `bmp4` factorization of inner
dimension `ℓ`. -/
theorem exists_bmp4_of_le [Semiring R] {X : Tensor4 m p n q R} (h : bm4Rank X ≤ ℓ) :
    ∃ (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R) (C : Tensor4 ℓ p n q R), X = bmp4 A B C :=
  exists_bmp4_mono h (exists_bmp4_bm4Rank X)

/-- Any `bmp4` product of inner dimension `ℓ` has `bm4Rank` at most `ℓ`. -/
theorem bm4Rank_bmp4_le [Semiring R] (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R)
    (C : Tensor4 ℓ p n q R) : bm4Rank (bmp4 A B C) ≤ ℓ :=
  Nat.sInf_le ⟨A, B, C, rfl⟩

/-- `bm4Rank X ≤ ℓ` if and only if `X` can be written as a `bmp4` of inner dimension `ℓ`. -/
@[simp, grind =] theorem bm4Rank_le_iff [Semiring R] {X : Tensor4 m p n q R} :
    bm4Rank X ≤ ℓ ↔
      ∃ (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R) (C : Tensor4 ℓ p n q R), X = bmp4 A B C :=
  ⟨exists_bmp4_of_le, fun h ↦ Nat.sInf_le h⟩

/-- The zero fourth-order tensor has `BM₄`-rank `0`. -/
@[simp] theorem bm4Rank_zero [Semiring R] : bm4Rank (0 : Tensor4 m p n q R) = 0 :=
  Nat.eq_zero_of_le_zero (bm4Rank_le_iff.mpr ⟨0, 0, 0, (bmp4_fin_zero 0 0 0).symm⟩)

/-- A fourth-order tensor has `BM₄`-rank `0` if and only if it is the zero tensor. -/
theorem bm4Rank_eq_zero_iff [Semiring R] {X : Tensor4 m p n q R} : bm4Rank X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bm4Rank_zero⟩
  obtain ⟨A, B, C, rfl⟩ := bm4Rank_le_iff.mp h.le
  exact bmp4_fin_zero A B C

/-- Every `BM₄`-outer product of inner dimension `1` has `bm4Rank` at most `1`. -/
theorem bm4Rank_outerSlices4_le_one [Semiring R] (A : Tensor4 m 1 n q R) (B : Tensor4 m p 1 q R)
    (C : Tensor4 1 p n q R) : bm4Rank (bmp4 A B C) ≤ 1 :=
  bm4Rank_bmp4_le A B C

/-- Subadditivity of `bm4Rank` under tensor addition. -/
theorem bm4Rank_add_le [Semiring R] (X Y : Tensor4 m p n q R) :
    bm4Rank (X + Y) ≤ bm4Rank X + bm4Rank Y := by
  obtain ⟨A₁, B₁, C₁, hX⟩ := exists_bmp4_bm4Rank X
  obtain ⟨A₂, B₂, C₂, hY⟩ := exists_bmp4_bm4Rank Y
  refine bm4Rank_le_iff.mpr
    ⟨fun i t k z ↦ Fin.addCases (fun t₁ ↦ A₁ i t₁ k z) (fun t₂ ↦ A₂ i t₂ k z) t,
      fun i j t z ↦ Fin.addCases (fun t₁ ↦ B₁ i j t₁ z) (fun t₂ ↦ B₂ i j t₂ z) t,
      fun t j k z ↦ Fin.addCases (fun t₁ ↦ C₁ t₁ j k z) (fun t₂ ↦ C₂ t₂ j k z) t, ?_⟩
  ext i j k z
  have hXi := congr_fun (congr_fun (congr_fun (congr_fun hX i) j) k) z
  have hYi := congr_fun (congr_fun (congr_fun (congr_fun hY i) j) k) z
  simp [Fin.sum_univ_add, hXi, hYi]

/-- Scalar multiplication cannot increase `bm4Rank`. -/
theorem bm4Rank_smul_le [Semiring R] (r : R) (X : Tensor4 m p n q R) :
    bm4Rank (r • X) ≤ bm4Rank X := by
  obtain ⟨A, B, C, hX⟩ := exists_bmp4_bm4Rank X
  refine bm4Rank_le_iff.mpr ⟨r • A, B, C, ?_⟩
  calc r • X = r • bmp4 A B C := congrArg (r • ·) hX
    _ = bmp4 (r • A) B C := (bmp4_smul_left r A B C).symm

/-- Generic upper bound `bm4Rank X ≤ min m (min p n)` in terms of the first three dimensions. -/
theorem bm4Rank_le_min [Semiring R] (X : Tensor4 m p n q R) : bm4Rank X ≤ min m (min p n) := by
  simp only [le_min_iff]
  exact ⟨bm4Rank_le_iff.mpr (exists_bmp4_dim_left X),
    bm4Rank_le_iff.mpr (exists_bmp4_dim_mid X),
    bm4Rank_le_iff.mpr (exists_bmp4_dim_right X)⟩

/-- Exact channel-supremum characterization: the `BM₄`-rank of a fourth-order tensor `X` equals
the supremum of the third-order `BM`-ranks of its channel slices `channelSlice4 X z`. -/
theorem bm4Rank_eq_sup_bmRank [Semiring R] (X : Tensor4 m p n q R) :
    bm4Rank X = Finset.univ.sup (fun z : Fin q ↦ bmRank (channelSlice4 X z)) := by
  have hiff : ∀ ℓ : ℕ,
      bm4Rank X ≤ ℓ ↔ Finset.univ.sup (fun z : Fin q ↦ bmRank (channelSlice4 X z)) ≤ ℓ := by
    intro ℓ
    rw [bm4Rank_le_iff, exists_bmp4_iff_forall_channelSlice4, Finset.sup_le_iff]
    simp_rw [← bmRank_le_iff, Finset.mem_univ, forall_true_left]
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- Every channel slice of `X` has third-order `BM`-rank bounded above by `bm4Rank X`. -/
theorem bmRank_channelSlice4_le [Semiring R] (X : Tensor4 m p n q R) (z : Fin q) :
    bmRank (channelSlice4 X z) ≤ bm4Rank X := by
  rw [bm4Rank_eq_sup_bmRank]
  exact Finset.le_sup (f := fun w : Fin q ↦ bmRank (channelSlice4 X w)) (Finset.mem_univ z)

/-- The all-ones fourth-order tensor `ones4` has `BM₄`-rank `1` whenever all four dimensions are
positive over a nontrivial semiring. -/
theorem bm4Rank_ones4 [Semiring R] [Nontrivial R] (hm : 0 < m) (hp : 0 < p) (hn : 0 < n)
    (hq : 0 < q) : bm4Rank (ones4 m p n q R) = 1 := by
  rw [bm4Rank_eq_sup_bmRank]
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro z _; rw [channelSlice4_ones4, bmRank_ones3 hm hp hn]
  · have hz := Finset.le_sup (f := fun z : Fin q ↦ bmRank (channelSlice4 (ones4 m p n q R) z))
      (Finset.mem_univ ⟨0, hq⟩)
    rwa [channelSlice4_ones4, bmRank_ones3 hm hp hn] at hz

end BMP4

/-! ### Fourth-order cyclic transposes and `bmp4` covariance -/

section Transpose4

variable {m ℓ p n q : ℕ} {R S : Type*}

/-- First fourth-order cyclic transpose `X^{⊤₄}` permuting dimensions `[1, 2, 3, 4] ↦ [2, 3, 1, 4]`
with the fourth dimension fixed: `(transpose4 X)_{i, j, k, z} = X_{k, i, j, z}`. -/
def transpose4 (X : Tensor4 m p n q R) : Tensor4 p n m q R := fun i j k z ↦ X k i j z
theorem transpose4_def (X : Tensor4 m p n q R) : transpose4 X = fun i j k z ↦ X k i j z := rfl
@[simp, grind =] theorem transpose4_apply (X : Tensor4 m p n q R) (i : Fin p) (j : Fin n)
    (k : Fin m) (z : Fin q) : transpose4 X i j k z = X k i j z := rfl

/-- Second fourth-order cyclic transpose `X^{⊤₄²}` permuting dimensions
`[1, 2, 3, 4] ↦ [3, 1, 2, 4]` while holding the fourth dimension fixed:
`(transpose4Sq X)_{i, j, k, z} = X_{j, k, i, z}`. -/
def transpose4Sq (X : Tensor4 m p n q R) : Tensor4 n m p q R := fun i j k z ↦ X j k i z
theorem transpose4Sq_def (X : Tensor4 m p n q R) : transpose4Sq X = fun i j k z ↦ X j k i z := rfl
@[simp, grind =] theorem transpose4Sq_apply (X : Tensor4 m p n q R) (i : Fin n) (j : Fin m)
    (k : Fin p) (z : Fin q) : transpose4Sq X i j k z = X j k i z := rfl

@[simp] theorem transpose4_transpose4 (X : Tensor4 m p n q R) :
    transpose4 (transpose4 X) = transpose4Sq X := rfl
@[simp] theorem transpose4_transpose4Sq (X : Tensor4 m p n q R) :
    transpose4 (transpose4Sq X) = X := rfl
@[simp] theorem transpose4Sq_transpose4 (X : Tensor4 m p n q R) :
    transpose4Sq (transpose4 X) = X := rfl
@[simp] theorem transpose4Sq_transpose4Sq (X : Tensor4 m p n q R) :
    transpose4Sq (transpose4Sq X) = transpose4 X := rfl

@[simp] theorem transpose4_zero [Zero R] : transpose4 (0 : Tensor4 m p n q R) = 0 := rfl
theorem transpose4_add [Add R] (X Y : Tensor4 m p n q R) :
    transpose4 (X + Y) = transpose4 X + transpose4 Y := rfl
theorem transpose4_neg [Neg R] (X : Tensor4 m p n q R) : transpose4 (-X) = -transpose4 X := rfl
theorem transpose4_sub [Sub R] (X Y : Tensor4 m p n q R) :
    transpose4 (X - Y) = transpose4 X - transpose4 Y := rfl
theorem transpose4_smul [SMul S R] (c : S) (X : Tensor4 m p n q R) :
    transpose4 (c • X) = c • transpose4 X := rfl

@[simp] theorem transpose4Sq_zero [Zero R] : transpose4Sq (0 : Tensor4 m p n q R) = 0 := rfl
theorem transpose4Sq_add [Add R] (X Y : Tensor4 m p n q R) :
    transpose4Sq (X + Y) = transpose4Sq X + transpose4Sq Y := rfl
theorem transpose4Sq_neg [Neg R] (X : Tensor4 m p n q R) :
    transpose4Sq (-X) = -transpose4Sq X := rfl
theorem transpose4Sq_sub [Sub R] (X Y : Tensor4 m p n q R) :
    transpose4Sq (X - Y) = transpose4Sq X - transpose4Sq Y := rfl
theorem transpose4Sq_smul [SMul S R] (c : S) (X : Tensor4 m p n q R) :
    transpose4Sq (c • X) = c • transpose4Sq X := rfl

/-- Each channel slice of `transpose4 X` is `transpose3` of the channel slice of `X`. -/
@[simp] theorem channelSlice4_transpose4 (X : Tensor4 m p n q R) (z : Fin q) :
    channelSlice4 (transpose4 X) z = transpose3 (channelSlice4 X z) := rfl

/-- Each channel slice of `transpose4Sq X` is `transpose3Sq` of the channel slice of `X`. -/
@[simp] theorem channelSlice4_transpose4Sq (X : Tensor4 m p n q R) (z : Fin q) :
    channelSlice4 (transpose4Sq X) z = transpose3Sq (channelSlice4 X z) := rfl

/-- Cyclic covariance of `bmp4` under `transpose4`:
`(bmp4 A B C)^{⊤₄} = bmp4 (B^{⊤₄}) (C^{⊤₄}) (A^{⊤₄})`. -/
theorem bmp4_transpose4 [CommSemiring R] (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R)
    (C : Tensor4 ℓ p n q R) :
    transpose4 (bmp4 A B C) = bmp4 (transpose4 B) (transpose4 C) (transpose4 A) := by
  rw [tensor4_ext_channelSlice4]
  intro z; rw [channelSlice4_transpose4, channelSlice4_bmp4, bmp_transpose3, channelSlice4_bmp4]
  rfl

/-- Cyclic covariance of `bmp4` under `transpose4Sq`:
`(bmp4 A B C)^{⊤₄²} = bmp4 (C^{⊤₄²}) (A^{⊤₄²}) (B^{⊤₄²})`. -/
theorem bmp4_transpose4Sq [CommSemiring R] (A : Tensor4 m ℓ n q R) (B : Tensor4 m p ℓ q R)
    (C : Tensor4 ℓ p n q R) :
    transpose4Sq (bmp4 A B C) = bmp4 (transpose4Sq C) (transpose4Sq A) (transpose4Sq B) := by
  rw [← transpose4_transpose4, bmp4_transpose4, bmp4_transpose4]; simp

/-- Invariance of `bm4Rank` under `transpose4`. -/
@[simp] theorem bm4Rank_transpose4 [CommSemiring R] (X : Tensor4 m p n q R) :
    bm4Rank (transpose4 X) = bm4Rank X := by
  simp [bm4Rank_eq_sup_bmRank]

/-- Invariance of `bm4Rank` under `transpose4Sq`. -/
@[simp] theorem bm4Rank_transpose4Sq [CommSemiring R] (X : Tensor4 m p n q R) :
    bm4Rank (transpose4Sq X) = bm4Rank X := by
  simp [bm4Rank_eq_sup_bmRank]

end Transpose4

/-! ### Tube-channel vectorization and block-diagonal 4D ALS matrices -/

section Flattening4

variable {m ℓ p n q : ℕ} {R S : Type*}

/-- Column-major vectorization of the `(i, j)`-th `n × q` tube-channel matrix `X_{i, j, :, :}` into
a vector of length `n * q` indexed via `colMajorEquiv n q`. -/
def vecTube4 (X : Tensor4 m p n q R) (i : Fin m) (j : Fin p) : Fin (n * q) → R :=
  vecMat (Matrix.of fun k z ↦ X i j k z)
theorem vecTube4_def (X : Tensor4 m p n q R) (i : Fin m) (j : Fin p) :
    vecTube4 X i j = vecMat (Matrix.of fun k z ↦ X i j k z) := rfl

/-- Evaluating `vecTube4 X i j` at `colMajorEquiv n q (k, z)` recovers `X i j k z`. -/
@[simp, grind =] theorem vecTube4_colMajorEquiv (X : Tensor4 m p n q R) (i : Fin m) (j : Fin p)
    (k : Fin n) (z : Fin q) : vecTube4 X i j (colMajorEquiv n q (k, z)) = X i j k z := by
  rw [vecTube4_def, vecMat_colMajorEquiv]; rfl

@[simp] theorem vecTube4_zero [Zero R] (i : Fin m) (j : Fin p) :
    vecTube4 (0 : Tensor4 m p n q R) i j = 0 := by rw [vecTube4_def]; exact vecMat_zero
theorem vecTube4_add [Add R] (X Y : Tensor4 m p n q R) (i : Fin m) (j : Fin p) :
    vecTube4 (X + Y) i j = vecTube4 X i j + vecTube4 Y i j := by
  rw [vecTube4_def, vecTube4_def, vecTube4_def, ← vecMat_add]; rfl
theorem vecTube4_sub [Sub R] (X Y : Tensor4 m p n q R) (i : Fin m) (j : Fin p) :
    vecTube4 (X - Y) i j = vecTube4 X i j - vecTube4 Y i j := by
  rw [vecTube4_def, vecTube4_def, vecTube4_def, ← vecMat_sub]; rfl
theorem vecTube4_smul [SMul S R] (c : S) (X : Tensor4 m p n q R) (i : Fin m) (j : Fin p) :
    vecTube4 (c • X) i j = c • vecTube4 X i j := by
  rw [vecTube4_def, vecTube4_def, ← vecMat_smul]; rfl

/-- Folds a family of `(i, j)`-th vectors of length `ℓ * q` back into a fourth-order tensor of
dimensions `m × p × ℓ × q` by reshaping each fiber into an `ℓ × q` matrix in column-major order. -/
def foldTube4 (v : Fin m → Fin p → Fin (ℓ * q) → R) : Tensor4 m p ℓ q R :=
  fun i j t z ↦ reshapeMat ℓ q (v i j) t z
theorem foldTube4_def (v : Fin m → Fin p → Fin (ℓ * q) → R) :
    foldTube4 v = fun i j t z ↦ reshapeMat ℓ q (v i j) t z := rfl
@[simp, grind =] theorem foldTube4_apply (v : Fin m → Fin p → Fin (ℓ * q) → R)
    (i : Fin m) (j : Fin p) (t : Fin ℓ) (z : Fin q) :
    foldTube4 v i j t z = v i j (colMajorEquiv ℓ q (t, z)) :=
  reshapeMat_apply ℓ q (v i j) t z

/-- Vectorizing the `(i, j)`-th fiber of `foldTube4 v` recovers `v i j`. -/
@[simp, grind =] theorem vecTube4_foldTube4 (v : Fin m → Fin p → Fin (ℓ * q) → R)
    (i : Fin m) (j : Fin p) : vecTube4 (foldTube4 v) i j = v i j := by
  rw [vecTube4_def]
  have hM : (Matrix.of fun t z ↦ foldTube4 v i j t z) = reshapeMat ℓ q (v i j) := by
    ext t z; rw [Matrix.of_apply, foldTube4_apply, reshapeMat_apply]
  rw [hM, vecMat_reshapeMat]

/-- Folding the vectorized fibers `vecTube4 B` recovers `B`. -/
@[simp, grind =] theorem foldTube4_vecTube4 (B : Tensor4 m p ℓ q R) :
    foldTube4 (vecTube4 B) = B := by ext i j t z; simp

/-- The `(i, j)`-th `(n * q) × (ℓ * q)` channel-block-diagonal coefficient matrix `H^{(i, j)}`
associated with `A : Tensor4 m ℓ n q R` and `C : Tensor4 ℓ p n q R`, placing entry
`A i t k z * C t j k z` at column-major pair `(k, z)` and `(t, z)`. -/
def matBlock4 [Mul R] [Zero R] (A : Tensor4 m ℓ n q R) (C : Tensor4 ℓ p n q R)
    (i : Fin m) (j : Fin p) : Matrix (Fin (n * q)) (Fin (ℓ * q)) R :=
  Matrix.of fun r c ↦
    let kz := (colMajorEquiv n q).symm r
    let tz := (colMajorEquiv ℓ q).symm c
    if kz.2 = tz.2 then A i tz.1 kz.1 kz.2 * C tz.1 j kz.1 kz.2 else 0
theorem matBlock4_def [Mul R] [Zero R] (A : Tensor4 m ℓ n q R) (C : Tensor4 ℓ p n q R)
    (i : Fin m) (j : Fin p) :
    matBlock4 A C i j = Matrix.of fun r c ↦
      let kz := (colMajorEquiv n q).symm r
      let tz := (colMajorEquiv ℓ q).symm c
      if kz.2 = tz.2 then A i tz.1 kz.1 kz.2 * C tz.1 j kz.1 kz.2 else 0 := rfl

/-- Evaluation of `matBlock4` at column-major indices `(k, z)` and `(t, z')`. -/
theorem matBlock4_colMajorEquiv [Mul R] [Zero R] (A : Tensor4 m ℓ n q R) (C : Tensor4 ℓ p n q R)
    (i : Fin m) (j : Fin p) (k : Fin n) (z : Fin q) (t : Fin ℓ) (z' : Fin q) :
    matBlock4 A C i j (colMajorEquiv n q (k, z)) (colMajorEquiv ℓ q (t, z')) =
      if z = z' then A i t k z * C t j k z else 0 := by simp [matBlock4_def]

@[simp, grind =] theorem matBlock4_colMajorEquiv_same [Mul R] [Zero R]
    (A : Tensor4 m ℓ n q R) (C : Tensor4 ℓ p n q R) (i : Fin m) (j : Fin p)
    (k : Fin n) (t : Fin ℓ) (z : Fin q) :
    matBlock4 A C i j (colMajorEquiv n q (k, z)) (colMajorEquiv ℓ q (t, z)) =
      A i t k z * C t j k z := by simp [matBlock4_colMajorEquiv]

@[simp, grind =] theorem matBlock4_colMajorEquiv_of_ne [Mul R] [Zero R]
    (A : Tensor4 m ℓ n q R) (C : Tensor4 ℓ p n q R) (i : Fin m) (j : Fin p)
    (k : Fin n) (t : Fin ℓ) {z z' : Fin q} (h : z ≠ z') :
    matBlock4 A C i j (colMajorEquiv n q (k, z)) (colMajorEquiv ℓ q (t, z')) = 0 := by
  simp [matBlock4_colMajorEquiv, h]

/-- Tube-channel ALS identity: multiplying `matBlock4 A C i j` by `vecTube4 B i j` produces the
`(i, j)`-th vectorized tube-channel slice `vecTube4 (bmp4 A B C) i j`. -/
theorem matBlock4_mulVec_vecTube4 [CommSemiring R] (A : Tensor4 m ℓ n q R)
    (B : Tensor4 m p ℓ q R) (C : Tensor4 ℓ p n q R) (i : Fin m) (j : Fin p) :
    matBlock4 A C i j *ᵥ vecTube4 B i j = vecTube4 (bmp4 A B C) i j := by
  ext idx
  obtain ⟨⟨k, z⟩, rfl⟩ := (colMajorEquiv n q).surjective idx
  rw [vecTube4_colMajorEquiv, bmp4_apply]
  change (∑ c : Fin (ℓ * q),
      matBlock4 A C i j (colMajorEquiv n q (k, z)) c * vecTube4 B i j c) =
    ∑ t : Fin ℓ, A i t k z * B i j t z * C t j k z
  rw [← Equiv.sum_comp (colMajorEquiv ℓ q), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single z]
  · rw [matBlock4_colMajorEquiv_same, vecTube4_colMajorEquiv]; ring
  · intro z' _ hz'; rw [matBlock4_colMajorEquiv_of_ne A C i j k t hz'.symm, zero_mul]
  · intro hz; exact False.elim (hz (Finset.mem_univ z))

end Flattening4

/-! ### Fourth-order Frobenius norm, decoupled least squares, and 4D BMD-ALS -/

section ALS4D

variable {m ℓ p n q : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Squared Frobenius norm `∑_{i, j, k, z} ‖X_{i, j, k, z}‖²` of a fourth-order tensor over `𝕜`. -/
noncomputable def frobNormSq4 (X : Tensor4 m p n q 𝕜) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin p, ∑ k : Fin n, ∑ z : Fin q, ‖X i j k z‖ ^ 2
theorem frobNormSq4_def (X : Tensor4 m p n q 𝕜) :
    frobNormSq4 X = ∑ i : Fin m, ∑ j : Fin p, ∑ k : Fin n, ∑ z : Fin q, ‖X i j k z‖ ^ 2 := rfl

/-- Frobenius norm `√(frobNormSq4 X)` of a fourth-order tensor over `𝕜`. -/
noncomputable def frobNorm4 (X : Tensor4 m p n q 𝕜) : ℝ := Real.sqrt (frobNormSq4 X)
theorem frobNorm4_def (X : Tensor4 m p n q 𝕜) : frobNorm4 X = Real.sqrt (frobNormSq4 X) := rfl

/-- Nonnegativity of `frobNormSq4`. -/
theorem frobNormSq4_nonneg (X : Tensor4 m p n q 𝕜) : 0 ≤ frobNormSq4 X :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `frobNorm4`. -/
theorem frobNorm4_nonneg (X : Tensor4 m p n q 𝕜) : 0 ≤ frobNorm4 X := Real.sqrt_nonneg _

/-- Squaring `frobNorm4 X` recovers `frobNormSq4 X`. -/
@[simp] theorem frobNorm4_sq (X : Tensor4 m p n q 𝕜) : frobNorm4 X ^ 2 = frobNormSq4 X :=
  Real.sq_sqrt (frobNormSq4_nonneg X)

@[simp] theorem frobNormSq4_zero : frobNormSq4 (0 : Tensor4 m p n q 𝕜) = 0 := by
  simp [frobNormSq4_def]
@[simp] theorem frobNorm4_zero : frobNorm4 (0 : Tensor4 m p n q 𝕜) = 0 := by simp [frobNorm4_def]
@[simp] theorem frobNormSq4_neg (X : Tensor4 m p n q 𝕜) : frobNormSq4 (-X) = frobNormSq4 X := by
  simp [frobNormSq4_def]
@[simp] theorem frobNorm4_neg (X : Tensor4 m p n q 𝕜) : frobNorm4 (-X) = frobNorm4 X := by
  simp [frobNorm4_def]

/-- Channel-slice decomposition of the fourth-order squared Frobenius norm. -/
theorem frobNormSq4_eq_sum_channelSlice4 (X : Tensor4 m p n q 𝕜) :
    frobNormSq4 X = ∑ z : Fin q, frobNormSq3 (channelSlice4 X z) := by
  simp_rw [frobNormSq4_def, frobNormSq3_def, channelSlice4_apply]
  conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- `frobNormSq4 X = 0` if and only if `X = 0`. -/
theorem frobNormSq4_eq_zero_iff {X : Tensor4 m p n q 𝕜} : frobNormSq4 X = 0 ↔ X = 0 := by
  rw [frobNormSq4_eq_sum_channelSlice4,
    Finset.sum_eq_zero_iff_of_nonneg (fun z _ ↦ frobNormSq3_nonneg (channelSlice4 X z)),
    tensor4_ext_channelSlice4]
  simp [frobNormSq3_eq_zero_iff]

/-- `frobNorm4 X = 0` if and only if `X = 0`. -/
theorem frobNorm4_eq_zero_iff {X : Tensor4 m p n q 𝕜} : frobNorm4 X = 0 ↔ X = 0 := by
  rw [frobNorm4_def, Real.sqrt_eq_zero (frobNormSq4_nonneg X), frobNormSq4_eq_zero_iff]

private def toLpTensor4 (X : Tensor4 m p n q 𝕜) :
    EuclideanSpace 𝕜 (Fin m × Fin p × Fin n × Fin q) :=
  WithLp.toLp 2 fun idx ↦ X idx.1 idx.2.1 idx.2.2.1 idx.2.2.2

private lemma norm_toLpTensor4 (X : Tensor4 m p n q 𝕜) : ‖toLpTensor4 X‖ = frobNorm4 X := by
  have hsq : ‖toLpTensor4 X‖ ^ 2 = frobNormSq4 X := by
    rw [EuclideanSpace.norm_sq_eq]; simp_rw [Fintype.sum_prod_type]; rfl
  rw [frobNorm4_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality for the fourth-order Frobenius norm `frobNorm4`. -/
theorem frobNorm4_add_le (X Y : Tensor4 m p n q 𝕜) :
    frobNorm4 (X + Y) ≤ frobNorm4 X + frobNorm4 Y := by
  rw [← norm_toLpTensor4 (X + Y), ← norm_toLpTensor4 X, ← norm_toLpTensor4 Y]
  exact norm_add_le (toLpTensor4 X) (toLpTensor4 Y)

/-- Invariance of `frobNormSq4` under `transpose4`. -/
@[simp] theorem frobNormSq4_transpose4 (X : Tensor4 m p n q 𝕜) :
    frobNormSq4 (transpose4 X) = frobNormSq4 X := by simp [frobNormSq4_eq_sum_channelSlice4]

/-- Invariance of `frobNorm4` under `transpose4`. -/
@[simp] theorem frobNorm4_transpose4 (X : Tensor4 m p n q 𝕜) :
    frobNorm4 (transpose4 X) = frobNorm4 X := by
  rw [frobNorm4_def, frobNormSq4_transpose4, ← frobNorm4_def]

/-- Invariance of `frobNormSq4` under `transpose4Sq`. -/
@[simp] theorem frobNormSq4_transpose4Sq (X : Tensor4 m p n q 𝕜) :
    frobNormSq4 (transpose4Sq X) = frobNormSq4 X := by simp [frobNormSq4_eq_sum_channelSlice4]

/-- Invariance of `frobNorm4` under `transpose4Sq`. -/
@[simp] theorem frobNorm4_transpose4Sq (X : Tensor4 m p n q 𝕜) :
    frobNorm4 (transpose4Sq X) = frobNorm4 X := by
  rw [frobNorm4_def, frobNormSq4_transpose4Sq, ← frobNorm4_def]

/-- Fiberwise decomposition of `frobNormSq4` over the `(i, j)`-th vectorized tube-channel slices
`vecTube4 X i j`. -/
theorem frobNormSq4_eq_sum_vecTube4 (X : Tensor4 m p n q 𝕜) :
    frobNormSq4 X = ∑ i : Fin m, ∑ j : Fin p, ‖WithLp.toLp 2 (vecTube4 X i j)‖ ^ 2 := by
  rw [frobNormSq4_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ k : Fin n, ∑ z : Fin q, ‖X i j k z‖ ^ 2) =
    ∑ idx : Fin (n * q), ‖vecTube4 X i j idx‖ ^ 2
  rw [← Equiv.sum_comp (colMajorEquiv n q), Fintype.sum_prod_type]
  simp

/-- Decoupled fourth-order least-squares identity: `frobNormSq4 (X - bmp4 A B C)` decomposes into
`m * p` independent Euclidean residual norms over `(i, j)`. -/
theorem frobNormSq4_sub_bmp4_eq_sum_matBlock4 (X : Tensor4 m p n q 𝕜) (A : Tensor4 m ℓ n q 𝕜)
    (B : Tensor4 m p ℓ q 𝕜) (C : Tensor4 ℓ p n q 𝕜) :
    frobNormSq4 (X - bmp4 A B C) =
      ∑ i : Fin m, ∑ j : Fin p,
        ‖WithLp.toLp 2 (vecTube4 X i j - matBlock4 A C i j *ᵥ vecTube4 B i j)‖ ^ 2 := by
  rw [frobNormSq4_eq_sum_vecTube4]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vecTube4_sub, matBlock4_mulVec_vecTube4]

private lemma forall_sum_le_iff {m p : ℕ} {α : Type*} (f : Fin m → Fin p → α → ℝ)
    (x₀ : Fin m → Fin p → α) :
    (∀ x : Fin m → Fin p → α, (∑ i, ∑ j, f i j (x₀ i j)) ≤ ∑ i, ∑ j, f i j (x i j)) ↔
      ∀ i j (y : α), f i j (x₀ i j) ≤ f i j y := by
  refine ⟨fun h i₀ j₀ y ↦ ?_, fun h x ↦
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j (x i j)⟩
  let x : Fin m → Fin p → α := fun i j ↦ if i = i₀ ∧ j = j₀ then y else x₀ i j
  have hdiff : 0 ≤ ∑ i : Fin m, ∑ j : Fin p, (f i j (x i j) - f i j (x₀ i j)) := by
    simp_rw [Finset.sum_sub_distrib]
    exact sub_nonneg.mpr (h x)
  have hcollapse : (∑ i : Fin m, ∑ j : Fin p, (f i j (x i j) - f i j (x₀ i j))) =
      f i₀ j₀ y - f i₀ j₀ (x₀ i₀ j₀) := by
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp [x]
      · intro j _ hj; simp [x, hj]
      · intro hj₀; exact False.elim (hj₀ (Finset.mem_univ j₀))
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [x, hi]
    · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
  rw [hcollapse] at hdiff
  exact sub_nonneg.mp hdiff

private lemma toEuclideanLin_toLp {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ 𝕜) (v : κ → 𝕜) :
    M.toEuclideanLin (WithLp.toLp 2 v) = WithLp.toLp 2 (M *ᵥ v) := by
  ext r; simp [Matrix.toLpLin_apply]

private lemma isLeastSquaresSol_iff_forall_residual_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ 𝕜) (y : ι → 𝕜) (x : κ → 𝕜) :
    M.IsLeastSquaresSol (WithLp.toLp 2 y) (WithLp.toLp 2 x) ↔
      ∀ z : κ → 𝕜, ‖WithLp.toLp 2 (y - M *ᵥ x)‖ ^ 2 ≤ ‖WithLp.toLp 2 (y - M *ᵥ z)‖ ^ 2 := by
  rw [Matrix.isLeastSquaresSol_iff]
  have hnorm (v : κ → 𝕜) :
      ‖M.toEuclideanLin (WithLp.toLp 2 v) - WithLp.toLp 2 y‖ = ‖WithLp.toLp 2 (y - M *ᵥ v)‖ := by
    have hsub : M.toEuclideanLin (WithLp.toLp 2 v) - WithLp.toLp 2 y =
        -WithLp.toLp 2 (y - M *ᵥ v) := by
      rw [toEuclideanLin_toLp]; ext r; simp
    rw [hsub, norm_neg]
  constructor
  · intro h z
    have hz := h (WithLp.toLp 2 z)
    rw [hnorm x, hnorm z] at hz
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  · intro h z
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hz : z = WithLp.toLp 2 z.ofLp := rfl
    rw [hz, hnorm x, hnorm z.ofLp]
    exact h z.ofLp

/-- Fiberwise least-squares optimality characterization for updating `B` in fourth-order BMD:
`B` globally minimizes `B' ↦ frobNormSq4 (X - bmp4 A B' C)` if and only if every tube-channel
vector `vecTube4 B i j` is a Euclidean least-squares solution for `matBlock4 A C i j` and
`vecTube4 X i j`. -/
theorem forall_frobNormSq4_sub_bmp4_le_iff (X : Tensor4 m p n q 𝕜) (A : Tensor4 m ℓ n q 𝕜)
    (B : Tensor4 m p ℓ q 𝕜) (C : Tensor4 ℓ p n q 𝕜) :
    (∀ B' : Tensor4 m p ℓ q 𝕜,
      frobNormSq4 (X - bmp4 A B C) ≤ frobNormSq4 (X - bmp4 A B' C)) ↔
      ∀ (i : Fin m) (j : Fin p),
        (matBlock4 A C i j).IsLeastSquaresSol
          (WithLp.toLp 2 (vecTube4 X i j)) (WithLp.toLp 2 (vecTube4 B i j)) := by
  simp_rw [frobNormSq4_sub_bmp4_eq_sum_matBlock4, isLeastSquaresSol_iff_forall_residual_sq_le]
  rw [← forall_sum_le_iff
    (fun i j z ↦ ‖WithLp.toLp 2 (vecTube4 X i j - matBlock4 A C i j *ᵥ z)‖ ^ 2) (vecTube4 B)]
  exact ⟨fun h v ↦ by simpa only [vecTube4_foldTube4] using h (foldTube4 v),
    fun h B' ↦ h (vecTube4 B')⟩

/-- Minimum-norm fiberwise pseudoinverse update for factor `B` in fourth-order BMD-ALS. -/
noncomputable def bmd4UpdateB (X : Tensor4 m p n q 𝕜) (A : Tensor4 m ℓ n q 𝕜)
    (C : Tensor4 ℓ p n q 𝕜) : Tensor4 m p ℓ q 𝕜 :=
  foldTube4 fun i j ↦ (matBlock4 A C i j).pinv *ᵥ vecTube4 X i j
theorem bmd4UpdateB_def (X : Tensor4 m p n q 𝕜) (A : Tensor4 m ℓ n q 𝕜) (C : Tensor4 ℓ p n q 𝕜) :
    bmd4UpdateB X A C = foldTube4 fun i j ↦ (matBlock4 A C i j).pinv *ᵥ vecTube4 X i j := rfl

/-- Each `(i, j)`-th vectorized fiber of `bmd4UpdateB X A C` is `(matBlock4 A C i j).pinv` applied
to `vecTube4 X i j`. -/
@[simp] theorem vecTube4_bmd4UpdateB (X : Tensor4 m p n q 𝕜) (A : Tensor4 m ℓ n q 𝕜)
    (C : Tensor4 ℓ p n q 𝕜) (i : Fin m) (j : Fin p) :
    vecTube4 (bmd4UpdateB X A C) i j = (matBlock4 A C i j).pinv *ᵥ vecTube4 X i j := by
  rw [bmd4UpdateB_def, vecTube4_foldTube4]

/-- Every fiber of `bmd4UpdateB X A C` is a Euclidean least-squares solution of its decoupled
`(i, j)` subproblem. -/
theorem isLeastSquaresSol_bmd4UpdateB (X : Tensor4 m p n q 𝕜) (A : Tensor4 m ℓ n q 𝕜)
    (C : Tensor4 ℓ p n q 𝕜) (i : Fin m) (j : Fin p) :
    (matBlock4 A C i j).IsLeastSquaresSol
      (WithLp.toLp 2 (vecTube4 X i j)) (WithLp.toLp 2 (vecTube4 (bmd4UpdateB X A C) i j)) := by
  rw [vecTube4_bmd4UpdateB, ← toEuclideanLin_toLp]
  exact Matrix.isLeastSquaresSol_pinv (matBlock4 A C i j) (WithLp.toLp 2 (vecTube4 X i j))

/-- `bmd4UpdateB X A C` globally minimizes `B' ↦ frobNormSq4 (X - bmp4 A B' C)`. -/
theorem frobNormSq4_bmd4UpdateB_le (X : Tensor4 m p n q 𝕜) (A : Tensor4 m ℓ n q 𝕜)
    (C : Tensor4 ℓ p n q 𝕜) (B' : Tensor4 m p ℓ q 𝕜) :
    frobNormSq4 (X - bmp4 A (bmd4UpdateB X A C) C) ≤ frobNormSq4 (X - bmp4 A B' C) :=
  (forall_frobNormSq4_sub_bmp4_le_iff X A (bmd4UpdateB X A C) C).mpr
    (isLeastSquaresSol_bmd4UpdateB X A C) B'

/-- Among all global minimizers of `B' ↦ frobNormSq4 (X - bmp4 A B' C)`, `bmd4UpdateB X A C` has
minimum fourth-order Frobenius norm. -/
theorem frobNormSq4_bmd4UpdateB_min_norm (X : Tensor4 m p n q 𝕜) (A : Tensor4 m ℓ n q 𝕜)
    (C : Tensor4 ℓ p n q 𝕜) {B : Tensor4 m p ℓ q 𝕜}
    (hB : ∀ B', frobNormSq4 (X - bmp4 A B C) ≤ frobNormSq4 (X - bmp4 A B' C)) :
    frobNormSq4 (bmd4UpdateB X A C) ≤ frobNormSq4 B := by
  have hls := (forall_frobNormSq4_sub_bmp4_le_iff X A B C).mp hB
  rw [frobNormSq4_eq_sum_vecTube4, frobNormSq4_eq_sum_vecTube4]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [vecTube4_bmd4UpdateB, ← toEuclideanLin_toLp]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_pinv_toEuclideanLin_le (hls i j)) 2

/-- Minimum-norm fiberwise pseudoinverse update for factor `C` in fourth-order BMD-ALS via
`transpose4`. -/
noncomputable def bmd4UpdateC (X : Tensor4 m p n q 𝕜) (A : Tensor4 m ℓ n q 𝕜)
    (B : Tensor4 m p ℓ q 𝕜) : Tensor4 ℓ p n q 𝕜 :=
  transpose4Sq (bmd4UpdateB (transpose4 X) (transpose4 B) (transpose4 A))
theorem bmd4UpdateC_def (X : Tensor4 m p n q 𝕜) (A : Tensor4 m ℓ n q 𝕜) (B : Tensor4 m p ℓ q 𝕜) :
    bmd4UpdateC X A B =
      transpose4Sq (bmd4UpdateB (transpose4 X) (transpose4 B) (transpose4 A)) := rfl

/-- `bmd4UpdateC X A B` globally minimizes `C' ↦ frobNormSq4 (X - bmp4 A B C')`. -/
theorem frobNormSq4_bmd4UpdateC_le (X : Tensor4 m p n q 𝕜) (A : Tensor4 m ℓ n q 𝕜)
    (B : Tensor4 m p ℓ q 𝕜) (C' : Tensor4 ℓ p n q 𝕜) :
    frobNormSq4 (X - bmp4 A B (bmd4UpdateC X A B)) ≤ frobNormSq4 (X - bmp4 A B C') := by
  rw [← frobNormSq4_transpose4 (X - bmp4 A B (bmd4UpdateC X A B)),
    ← frobNormSq4_transpose4 (X - bmp4 A B C'), transpose4_sub, transpose4_sub,
    bmp4_transpose4, bmp4_transpose4, bmd4UpdateC_def, transpose4_transpose4Sq]
  exact frobNormSq4_bmd4UpdateB_le (transpose4 X) (transpose4 B) (transpose4 A) (transpose4 C')

/-- Minimum-norm fiberwise pseudoinverse update for factor `A` in fourth-order BMD-ALS via
`transpose4Sq`. -/
noncomputable def bmd4UpdateA (X : Tensor4 m p n q 𝕜) (B : Tensor4 m p ℓ q 𝕜)
    (C : Tensor4 ℓ p n q 𝕜) : Tensor4 m ℓ n q 𝕜 :=
  transpose4 (bmd4UpdateB (transpose4Sq X) (transpose4Sq C) (transpose4Sq B))
theorem bmd4UpdateA_def (X : Tensor4 m p n q 𝕜) (B : Tensor4 m p ℓ q 𝕜) (C : Tensor4 ℓ p n q 𝕜) :
    bmd4UpdateA X B C =
      transpose4 (bmd4UpdateB (transpose4Sq X) (transpose4Sq C) (transpose4Sq B)) := rfl

/-- `bmd4UpdateA X B C` globally minimizes `A' ↦ frobNormSq4 (X - bmp4 A' B C)`. -/
theorem frobNormSq4_bmd4UpdateA_le (X : Tensor4 m p n q 𝕜) (B : Tensor4 m p ℓ q 𝕜)
    (C : Tensor4 ℓ p n q 𝕜) (A' : Tensor4 m ℓ n q 𝕜) :
    frobNormSq4 (X - bmp4 (bmd4UpdateA X B C) B C) ≤ frobNormSq4 (X - bmp4 A' B C) := by
  rw [← frobNormSq4_transpose4Sq (X - bmp4 (bmd4UpdateA X B C) B C),
    ← frobNormSq4_transpose4Sq (X - bmp4 A' B C), transpose4Sq_sub, transpose4Sq_sub,
    bmp4_transpose4Sq, bmp4_transpose4Sq, bmd4UpdateA_def, transpose4Sq_transpose4]
  exact frobNormSq4_bmd4UpdateB_le (transpose4Sq X) (transpose4Sq C) (transpose4Sq B)
    (transpose4Sq A')

/-- One full sweep `(A, B, C) ↦ (A^{k+1}, B^{k+1}, C^{k+1})` of the fourth-order BMD-ALS
algorithm sequentially updating `B`, `C`, and `A`. -/
noncomputable def bmd4AlsStep (X : Tensor4 m p n q 𝕜)
    (S : Tensor4 m ℓ n q 𝕜 × Tensor4 m p ℓ q 𝕜 × Tensor4 ℓ p n q 𝕜) :
    Tensor4 m ℓ n q 𝕜 × Tensor4 m p ℓ q 𝕜 × Tensor4 ℓ p n q 𝕜 :=
  let B' := bmd4UpdateB X S.1 S.2.2
  let C' := bmd4UpdateC X S.1 B'
  let A' := bmd4UpdateA X B' C'
  (A', B', C')
theorem bmd4AlsStep_def (X : Tensor4 m p n q 𝕜)
    (S : Tensor4 m ℓ n q 𝕜 × Tensor4 m p ℓ q 𝕜 × Tensor4 ℓ p n q 𝕜) :
    bmd4AlsStep X S =
      let B' := bmd4UpdateB X S.1 S.2.2
      let C' := bmd4UpdateC X S.1 B'
      let A' := bmd4UpdateA X B' C'
      (A', B', C') := rfl

/-- Iterated trajectory of fourth-order BMD-ALS starting from initial triplet `S₀`. -/
noncomputable def bmd4AlsIter (X : Tensor4 m p n q 𝕜)
    (S₀ : Tensor4 m ℓ n q 𝕜 × Tensor4 m p ℓ q 𝕜 × Tensor4 ℓ p n q 𝕜) :
    ℕ → Tensor4 m ℓ n q 𝕜 × Tensor4 m p ℓ q 𝕜 × Tensor4 ℓ p n q 𝕜
  | 0 => S₀
  | k + 1 => bmd4AlsStep X (bmd4AlsIter X S₀ k)

@[simp] theorem bmd4AlsIter_zero (X : Tensor4 m p n q 𝕜)
    (S₀ : Tensor4 m ℓ n q 𝕜 × Tensor4 m p ℓ q 𝕜 × Tensor4 ℓ p n q 𝕜) :
    bmd4AlsIter X S₀ 0 = S₀ := rfl
@[simp] theorem bmd4AlsIter_succ (X : Tensor4 m p n q 𝕜)
    (S₀ : Tensor4 m ℓ n q 𝕜 × Tensor4 m p ℓ q 𝕜 × Tensor4 ℓ p n q 𝕜) (k : ℕ) :
    bmd4AlsIter X S₀ (k + 1) = bmd4AlsStep X (bmd4AlsIter X S₀ k) := rfl

/-- Monotonic residual decrease of a single fourth-order BMD-ALS sweep. -/
theorem frobNormSq4_bmd4AlsStep_le (X : Tensor4 m p n q 𝕜)
    (S : Tensor4 m ℓ n q 𝕜 × Tensor4 m p ℓ q 𝕜 × Tensor4 ℓ p n q 𝕜) :
    frobNormSq4 (X - bmp4 (bmd4AlsStep X S).1 (bmd4AlsStep X S).2.1 (bmd4AlsStep X S).2.2) ≤
      frobNormSq4 (X - bmp4 S.1 S.2.1 S.2.2) := by
  let B' := bmd4UpdateB X S.1 S.2.2
  let C' := bmd4UpdateC X S.1 B'
  calc frobNormSq4 (X - bmp4 (bmd4UpdateA X B' C') B' C')
      ≤ frobNormSq4 (X - bmp4 S.1 B' C') := frobNormSq4_bmd4UpdateA_le X B' C' S.1
    _ ≤ frobNormSq4 (X - bmp4 S.1 B' S.2.2) := frobNormSq4_bmd4UpdateC_le X S.1 B' S.2.2
    _ ≤ frobNormSq4 (X - bmp4 S.1 S.2.1 S.2.2) := frobNormSq4_bmd4UpdateB_le X S.1 S.2.2 S.2.1

/-- Monotonic residual decrease between consecutive iterates of `bmd4AlsIter`. -/
theorem frobNormSq4_bmd4AlsIter_succ_le (X : Tensor4 m p n q 𝕜)
    (S₀ : Tensor4 m ℓ n q 𝕜 × Tensor4 m p ℓ q 𝕜 × Tensor4 ℓ p n q 𝕜) (k : ℕ) :
    frobNormSq4
        (X - bmp4 (bmd4AlsIter X S₀ (k + 1)).1 (bmd4AlsIter X S₀ (k + 1)).2.1
          (bmd4AlsIter X S₀ (k + 1)).2.2) ≤
      frobNormSq4
        (X - bmp4 (bmd4AlsIter X S₀ k).1 (bmd4AlsIter X S₀ k).2.1
          (bmd4AlsIter X S₀ k).2.2) :=
  frobNormSq4_bmd4AlsStep_le X (bmd4AlsIter X S₀ k)

/-- The sequence of squared Frobenius residuals produced by `bmd4AlsIter` is antitone. -/
theorem frobNormSq4_bmd4AlsIter_antitone (X : Tensor4 m p n q 𝕜)
    (S₀ : Tensor4 m ℓ n q 𝕜 × Tensor4 m p ℓ q 𝕜 × Tensor4 ℓ p n q 𝕜) :
    Antitone fun k ↦
      frobNormSq4
        (X - bmp4 (bmd4AlsIter X S₀ k).1 (bmd4AlsIter X S₀ k).2.1
          (bmd4AlsIter X S₀ k).2.2) :=
  antitone_nat_of_succ_le (frobNormSq4_bmd4AlsIter_succ_le X S₀)

end ALS4D

/-! ### Color video inter-channel regularization and constrained 4D ALS -/

section ColorVideo

/-- Color-channel finite-difference matrix `R : Matrix (Fin (ℓ * 2)) (Fin (ℓ * 3)) R` placing `1`
at `(colMajorEquiv ℓ 2 (t, v), colMajorEquiv ℓ 3 (t, v.castSucc))` and `-1` at
`(colMajorEquiv ℓ 2 (t, v), colMajorEquiv ℓ 3 (t, v.succ))` for all `t : Fin ℓ` and `v : Fin 2`. -/
def colorDiffMat {R : Type*} [Ring R] (ℓ : ℕ) : Matrix (Fin (ℓ * 2)) (Fin (ℓ * 3)) R :=
  Matrix.of fun r c ↦
    let tv := (colMajorEquiv ℓ 2).symm r
    let tw := (colMajorEquiv ℓ 3).symm c
    if tv.1 = tw.1 then
      if tw.2 = tv.2.castSucc then 1
      else if tw.2 = tv.2.succ then -1
      else 0
    else 0
theorem colorDiffMat_def {R : Type*} [Ring R] (ℓ : ℕ) :
    colorDiffMat (R := R) ℓ = Matrix.of fun r c ↦
      let tv := (colMajorEquiv ℓ 2).symm r
      let tw := (colMajorEquiv ℓ 3).symm c
      if tv.1 = tw.1 then
        if tw.2 = tv.2.castSucc then 1
        else if tw.2 = tv.2.succ then -1
        else 0
      else 0 := rfl

/-- Entry of `colorDiffMat ℓ` at column-major row `(t, v)` and column `(t', w)`. -/
theorem colorDiffMat_colMajorEquiv {R : Type*} [Ring R] (ℓ : ℕ) (t t' : Fin ℓ)
    (v : Fin 2) (w : Fin 3) :
    colorDiffMat (R := R) ℓ (colMajorEquiv ℓ 2 (t, v)) (colMajorEquiv ℓ 3 (t', w)) =
      if t = t' then
        if w = v.castSucc then 1 else if w = v.succ then -1 else 0
      else 0 := by simp [colorDiffMat_def]

@[simp, grind =] theorem colorDiffMat_colMajorEquiv_castSucc {R : Type*} [Ring R] (ℓ : ℕ)
    (t : Fin ℓ) (v : Fin 2) :
    colorDiffMat (R := R) ℓ (colMajorEquiv ℓ 2 (t, v)) (colMajorEquiv ℓ 3 (t, v.castSucc)) = 1 := by
  simp [colorDiffMat_colMajorEquiv]

@[simp, grind =] theorem colorDiffMat_colMajorEquiv_succ {R : Type*} [Ring R] (ℓ : ℕ)
    (t : Fin ℓ) (v : Fin 2) :
    colorDiffMat (R := R) ℓ (colMajorEquiv ℓ 2 (t, v)) (colMajorEquiv ℓ 3 (t, v.succ)) = -1 := by
  have hne : v.succ ≠ v.castSucc := by fin_cases v <;> decide
  simp [colorDiffMat_colMajorEquiv, hne]

/-- Action of `colorDiffMat ℓ` on an arbitrary vector `u : Fin (ℓ * 3) → R` at column-major index
`(t, v)`. -/
@[simp] theorem colorDiffMat_mulVec_colMajorEquiv {R : Type*} [Ring R] (ℓ : ℕ)
    (u : Fin (ℓ * 3) → R) (t : Fin ℓ) (v : Fin 2) :
    (colorDiffMat ℓ *ᵥ u) (colMajorEquiv ℓ 2 (t, v)) =
      u (colMajorEquiv ℓ 3 (t, v.castSucc)) - u (colMajorEquiv ℓ 3 (t, v.succ)) := by
  change (∑ c : Fin (ℓ * 3), colorDiffMat ℓ (colMajorEquiv ℓ 2 (t, v)) c * u c) = _
  rw [← Equiv.sum_comp (colMajorEquiv ℓ 3), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · simp only [colorDiffMat_colMajorEquiv, ↓reduceIte]
    fin_cases v <;> simp [Fin.sum_univ_three, sub_eq_add_neg]
  · intro t' _ ht'
    exact Finset.sum_eq_zero fun w _ ↦ by simp [colorDiffMat_colMajorEquiv, ht'.symm]
  · intro ht; exact False.elim (ht (Finset.mem_univ t))

/-- Action of `colorDiffMat ℓ` on `vecTube4 B i j`: row `(t, v)` computes the adjacent channel
difference `B i j t v.castSucc - B i j t v.succ`. -/
theorem colorDiffMat_mulVec_vecTube4 {m p ℓ : ℕ} {R : Type*} [Ring R]
    (B : Tensor4 m p ℓ 3 R) (i : Fin m) (j : Fin p) (t : Fin ℓ) (v : Fin 2) :
    (colorDiffMat ℓ *ᵥ vecTube4 B i j) (colMajorEquiv ℓ 2 (t, v)) =
      B i j t v.castSucc - B i j t v.succ := by simp

/-- Nullspace characterization of `colorDiffMat ℓ` on `vecTube4 B i j`: `R *ᵥ b^{(i,j)} = 0` if
and only if all three color channels agree along the `(i, j)`-th fiber. -/
theorem colorDiffMat_mulVec_vecTube4_eq_zero_iff {m p ℓ : ℕ} {R : Type*} [Ring R]
    (B : Tensor4 m p ℓ 3 R) (i : Fin m) (j : Fin p) :
    colorDiffMat ℓ *ᵥ vecTube4 B i j = 0 ↔
      ∀ t : Fin ℓ, B i j t 0 = B i j t 1 ∧ B i j t 1 = B i j t 2 := by
  constructor
  · intro h t
    have h0 := congr_fun h (colMajorEquiv ℓ 2 (t, 0))
    have h1 := congr_fun h (colMajorEquiv ℓ 2 (t, 1))
    simp only [colorDiffMat_mulVec_vecTube4, Pi.zero_apply] at h0 h1
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩
  · intro h; ext idx
    obtain ⟨⟨t, v⟩, rfl⟩ := (colMajorEquiv ℓ 2).surjective idx
    rw [colorDiffMat_mulVec_vecTube4, Pi.zero_apply, sub_eq_zero]
    fin_cases v
    · exact (h t).1
    · exact (h t).2

variable {m ℓ p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Exact channel-difference norm identity: the squared Euclidean norm of
`colorDiffMat ℓ *ᵥ vecTube4 B i j` equals the sum of the squared Euclidean norms of the adjacent
color-channel differences `B_{i,j,:,0} - B_{i,j,:,1}` and `B_{i,j,:,1} - B_{i,j,:,2}`. -/
theorem norm_colorDiffMat_mulVec_vecTube4_sq (B : Tensor4 m p ℓ 3 𝕜) (i : Fin m) (j : Fin p) :
    ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 B i j)‖ ^ 2 =
      ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ B i j t 0 - B i j t 1)‖ ^ 2 +
        ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ B i j t 1 - B i j t 2)‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  change (∑ idx : Fin (ℓ * 2), ‖(colorDiffMat ℓ *ᵥ vecTube4 B i j) idx‖ ^ 2) = _
  rw [← Equiv.sum_comp (colMajorEquiv ℓ 2), Fintype.sum_prod_type, Finset.sum_comm,
    Fin.sum_univ_two]
  simp

/-- If `‖colorDiffMat ℓ *ᵥ vecTube4 B i j‖₂ < ε`, then both adjacent channel-difference vectors
`B_{i,j,:,0} - B_{i,j,:,1}` and `B_{i,j,:,1} - B_{i,j,:,2}` have Euclidean norm strictly less
than `ε`. -/
theorem norm_colorDiffMat_mulVec_vecTube4_lt_imp {B : Tensor4 m p ℓ 3 𝕜} {i : Fin m} {j : Fin p}
    {ε : ℝ} (h : ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 B i j)‖ < ε) :
    ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ B i j t 0 - B i j t 1)‖ < ε ∧
      ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ B i j t 1 - B i j t 2)‖ < ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h.le
  have hsq : ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 B i j)‖ ^ 2 < ε ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) hε).mpr h
  rw [norm_colorDiffMat_mulVec_vecTube4_sq] at hsq
  have h1 : 0 ≤ ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ B i j t 0 - B i j t 1)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ B i j t 1 - B i j t 2)‖ ^ 2 := sq_nonneg _
  exact ⟨(sq_lt_sq₀ (norm_nonneg _) hε).mp (by linarith),
    (sq_lt_sq₀ (norm_nonneg _) hε).mp (by linarith)⟩

/-- Converse pairwise channel bound: if both adjacent channel-difference vectors have Euclidean
norm strictly less than `ε`, then `‖colorDiffMat ℓ *ᵥ vecTube4 B i j‖₂ < √2 * ε`. -/
theorem norm_colorDiffMat_mulVec_vecTube4_lt_sqrt_two_mul {B : Tensor4 m p ℓ 3 𝕜} {i : Fin m}
    {j : Fin p} {ε : ℝ}
    (h01 : ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ B i j t 0 - B i j t 1)‖ < ε)
    (h12 : ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ B i j t 1 - B i j t 2)‖ < ε) :
    ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 B i j)‖ < Real.sqrt 2 * ε := by
  have hε : 0 < ε := (norm_nonneg _).trans_lt h01
  refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_colorDiffMat_mulVec_vecTube4_sq, mul_pow, Real.sq_sqrt (by positivity)]
  have h1 : ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ B i j t 0 - B i j t 1)‖ ^ 2 < ε ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) hε.le).mpr h01
  have h2 : ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ B i j t 1 - B i j t 2)‖ ^ 2 < ε ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) hε.le).mpr h12
  linarith

/-- Sufficient pairwise channel bound: if both adjacent channel-difference vectors have Euclidean
norm strictly less than `ε / √2`, then `‖colorDiffMat ℓ *ᵥ vecTube4 B i j‖₂ < ε`. -/
theorem norm_colorDiffMat_mulVec_vecTube4_lt_of_lt_div_sqrt_two {B : Tensor4 m p ℓ 3 𝕜} {i : Fin m}
    {j : Fin p} {ε : ℝ}
    (h01 : ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ B i j t 0 - B i j t 1)‖ < ε / Real.sqrt 2)
    (h12 : ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ B i j t 1 - B i j t 2)‖ < ε / Real.sqrt 2) :
    ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 B i j)‖ < ε := by
  have hlt := norm_colorDiffMat_mulVec_vecTube4_lt_sqrt_two_mul h01 h12
  rwa [mul_div_cancel₀ ε (Real.sqrt_ne_zero'.mpr two_pos)] at hlt

/-- Exact channel-difference norm identity for the transposed temporal factor `transpose4 C`:
`‖colorDiffMat ℓ *ᵥ vecTube4 (transpose4 C) j k‖₂²` equals the sum of squared norms of
`t ↦ C t j k 0 - C t j k 1` and `t ↦ C t j k 1 - C t j k 2`. -/
theorem norm_colorDiffMat_mulVec_transpose4_sq (C : Tensor4 ℓ p n 3 𝕜) (j : Fin p) (k : Fin n) :
    ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 (transpose4 C) j k)‖ ^ 2 =
      ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ C t j k 0 - C t j k 1)‖ ^ 2 +
        ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ C t j k 1 - C t j k 2)‖ ^ 2 := by
  simpa only [transpose4_apply] using norm_colorDiffMat_mulVec_vecTube4_sq (transpose4 C) j k

/-- Pairwise channel-difference bound for `transpose4 C` implied by
`‖colorDiffMat ℓ *ᵥ vecTube4 (transpose4 C) j k‖₂ < ε`. -/
theorem norm_colorDiffMat_mulVec_transpose4_lt_imp {C : Tensor4 ℓ p n 3 𝕜} {j : Fin p}
    {k : Fin n} {ε : ℝ}
    (h : ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 (transpose4 C) j k)‖ < ε) :
    ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ C t j k 0 - C t j k 1)‖ < ε ∧
      ‖WithLp.toLp 2 (fun t : Fin ℓ ↦ C t j k 1 - C t j k 2)‖ < ε := by
  simpa only [transpose4_apply] using norm_colorDiffMat_mulVec_vecTube4_lt_imp h

/-- Global cross-channel regularized fourth-order BMD objective for three-channel color videos
`X : Tensor4 m p n 3 𝕜`, penalizing adjacent channel variations of the temporal factor tensors `B`
and `transpose4 C`. -/
noncomputable def colorRegObj (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (B : Tensor4 m p ℓ 3 𝕜) (C : Tensor4 ℓ p n 3 𝕜) : ℝ :=
  frobNormSq4 (X - bmp4 A B C) +
    ∑ i : Fin m, ∑ j : Fin p, ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 B i j)‖ ^ 2 +
    ∑ j : Fin p, ∑ k : Fin n, ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 (transpose4 C) j k)‖ ^ 2
theorem colorRegObj_def (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (B : Tensor4 m p ℓ 3 𝕜) (C : Tensor4 ℓ p n 3 𝕜) :
    colorRegObj X A B C =
      frobNormSq4 (X - bmp4 A B C) +
        ∑ i : Fin m, ∑ j : Fin p, ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 B i j)‖ ^ 2 +
        ∑ j : Fin p, ∑ k : Fin n,
          ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 (transpose4 C) j k)‖ ^ 2 := rfl

/-- Nonnegativity of `colorRegObj`. -/
theorem colorRegObj_nonneg (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (B : Tensor4 m p ℓ 3 𝕜) (C : Tensor4 ℓ p n 3 𝕜) : 0 ≤ colorRegObj X A B C :=
  add_nonneg
    (add_nonneg (frobNormSq4_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Fiberwise decomposition of `colorRegObj` with respect to the `(i, j)`-th fibers of `B`. -/
theorem colorRegObj_eq_sum_B (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (B : Tensor4 m p ℓ 3 𝕜) (C : Tensor4 ℓ p n 3 𝕜) :
    colorRegObj X A B C =
      (∑ i : Fin m, ∑ j : Fin p,
        (‖WithLp.toLp 2 (vecTube4 X i j - matBlock4 A C i j *ᵥ vecTube4 B i j)‖ ^ 2 +
          ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 B i j)‖ ^ 2)) +
      ∑ j : Fin p, ∑ k : Fin n,
        ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 (transpose4 C) j k)‖ ^ 2 := by
  rw [colorRegObj_def, frobNormSq4_sub_bmp4_eq_sum_matBlock4]
  simp_rw [Finset.sum_add_distrib]

/-- Fiberwise decomposition of `colorRegObj` with respect to the `(j, k)`-th fibers of
`transpose4 C`. -/
theorem colorRegObj_eq_sum_C (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (B : Tensor4 m p ℓ 3 𝕜) (C : Tensor4 ℓ p n 3 𝕜) :
    colorRegObj X A B C =
      (∑ j : Fin p, ∑ k : Fin n,
        (‖WithLp.toLp 2 (vecTube4 (transpose4 X) j k -
            matBlock4 (transpose4 B) (transpose4 A) j k *ᵥ vecTube4 (transpose4 C) j k)‖ ^ 2 +
          ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 (transpose4 C) j k)‖ ^ 2)) +
      ∑ i : Fin m, ∑ j : Fin p, ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 B i j)‖ ^ 2 := by
  rw [colorRegObj_def, ← frobNormSq4_transpose4 (X - bmp4 A B C), transpose4_sub, bmp4_transpose4,
    frobNormSq4_sub_bmp4_eq_sum_matBlock4]
  simp_rw [Finset.sum_add_distrib]; ring

/-- Fiberwise decomposition of `colorRegObj` with respect to the `(k, i)`-th fibers of
`transpose4Sq A`. -/
theorem colorRegObj_eq_sum_A (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (B : Tensor4 m p ℓ 3 𝕜) (C : Tensor4 ℓ p n 3 𝕜) :
    colorRegObj X A B C =
      (∑ k : Fin n, ∑ i : Fin m,
        ‖WithLp.toLp 2 (vecTube4 (transpose4Sq X) k i -
          matBlock4 (transpose4Sq C) (transpose4Sq B) k i *ᵥ
            vecTube4 (transpose4Sq A) k i)‖ ^ 2) +
      ∑ i : Fin m, ∑ j : Fin p, ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 B i j)‖ ^ 2 +
      ∑ j : Fin p, ∑ k : Fin n,
        ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 (transpose4 C) j k)‖ ^ 2 := by
  rw [colorRegObj_def, ← frobNormSq4_transpose4Sq (X - bmp4 A B C), transpose4Sq_sub,
    bmp4_transpose4Sq, frobNormSq4_sub_bmp4_eq_sum_matBlock4]

/-- Stacked least-squares coefficient matrix `[H; R]` combining `H` with `colorDiffMat ℓ`. -/
def colorStackMat {d : ℕ} (H : Matrix (Fin (d * 3)) (Fin (ℓ * 3)) 𝕜) :
    Matrix (Fin (d * 3) ⊕ Fin (ℓ * 2)) (Fin (ℓ * 3)) 𝕜 :=
  Matrix.of (Sum.elim H (colorDiffMat ℓ))

/-- Stacked right-hand side vector `[y; 0]` padding `y : Fin (d * 3) → 𝕜` with zeros on the
color-regularization rows. -/
def colorStackVec {d : ℕ} (ℓ : ℕ) (y : Fin (d * 3) → 𝕜) : Fin (d * 3) ⊕ Fin (ℓ * 2) → 𝕜 :=
  Sum.elim y 0

private lemma norm_colorStack_sub_mulVec_sq {d : ℕ} (H : Matrix (Fin (d * 3)) (Fin (ℓ * 3)) 𝕜)
    (y : Fin (d * 3) → 𝕜) (b : Fin (ℓ * 3) → 𝕜) :
    ‖WithLp.toLp 2 (colorStackVec ℓ y - colorStackMat H *ᵥ b)‖ ^ 2 =
      ‖WithLp.toLp 2 (y - H *ᵥ b)‖ ^ 2 + ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ b)‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_sum_type]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : (colorStackVec ℓ y - colorStackMat H *ᵥ b) (Sum.inr s) =
      -(colorDiffMat ℓ *ᵥ b) s := zero_sub _
  rw [hs, norm_neg]

/-- Fiberwise optimality equivalence for the regularized `B`-subproblem: `B` globally minimizes
`B' ↦ colorRegObj X A B' C` if and only if each fiber `vecTube4 B i j` minimizes the color-penalized
least-squares objective `‖vecTube4 X i j - matBlock4 A C i j *ᵥ b‖² + ‖colorDiffMat ℓ *ᵥ b‖²`. -/
theorem forall_colorRegObj_le_B_iff (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (B : Tensor4 m p ℓ 3 𝕜) (C : Tensor4 ℓ p n 3 𝕜) :
    (∀ B' : Tensor4 m p ℓ 3 𝕜, colorRegObj X A B C ≤ colorRegObj X A B' C) ↔
      ∀ (i : Fin m) (j : Fin p) (b : Fin (ℓ * 3) → 𝕜),
        ‖WithLp.toLp 2 (vecTube4 X i j - matBlock4 A C i j *ᵥ vecTube4 B i j)‖ ^ 2 +
          ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 B i j)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (vecTube4 X i j - matBlock4 A C i j *ᵥ b)‖ ^ 2 +
          ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ b)‖ ^ 2 := by
  simp_rw [colorRegObj_eq_sum_B, add_le_add_iff_right]
  rw [← forall_sum_le_iff
    (fun i j b ↦ ‖WithLp.toLp 2 (vecTube4 X i j - matBlock4 A C i j *ᵥ b)‖ ^ 2 +
      ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ b)‖ ^ 2) (vecTube4 B)]
  exact ⟨fun h v ↦ by simpa only [vecTube4_foldTube4] using h (foldTube4 v),
    fun h B' ↦ h (vecTube4 B')⟩

/-- Fiberwise optimality equivalence for the regularized `C`-subproblem: `C` globally minimizes
`C' ↦ colorRegObj X A B C'` if and only if each fiber `vecTube4 (transpose4 C) j k` minimizes the
color-penalized least-squares objective for `transpose4 X`. -/
theorem forall_colorRegObj_le_C_iff (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (B : Tensor4 m p ℓ 3 𝕜) (C : Tensor4 ℓ p n 3 𝕜) :
    (∀ C' : Tensor4 ℓ p n 3 𝕜, colorRegObj X A B C ≤ colorRegObj X A B C') ↔
      ∀ (j : Fin p) (k : Fin n) (c : Fin (ℓ * 3) → 𝕜),
        ‖WithLp.toLp 2 (vecTube4 (transpose4 X) j k -
            matBlock4 (transpose4 B) (transpose4 A) j k *ᵥ vecTube4 (transpose4 C) j k)‖ ^ 2 +
          ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ vecTube4 (transpose4 C) j k)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (vecTube4 (transpose4 X) j k -
            matBlock4 (transpose4 B) (transpose4 A) j k *ᵥ c)‖ ^ 2 +
          ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ c)‖ ^ 2 := by
  simp_rw [colorRegObj_eq_sum_C, add_le_add_iff_right]
  rw [← forall_sum_le_iff
    (fun j k c ↦ ‖WithLp.toLp 2 (vecTube4 (transpose4 X) j k -
        matBlock4 (transpose4 B) (transpose4 A) j k *ᵥ c)‖ ^ 2 +
      ‖WithLp.toLp 2 (colorDiffMat ℓ *ᵥ c)‖ ^ 2) (vecTube4 (transpose4 C))]
  exact ⟨fun h v ↦ by
      simpa only [transpose4_transpose4Sq, vecTube4_foldTube4] using h (transpose4Sq (foldTube4 v)),
    fun h C' ↦ h (vecTube4 (transpose4 C'))⟩

/-- Fiberwise optimality equivalence for the `A`-subproblem in color-regularized BMD: `A` globally
minimizes `A' ↦ colorRegObj X A' B C` if and only if each fiber `vecTube4 (transpose4Sq A) k i` is
a Euclidean least-squares solution for `matBlock4 (transpose4Sq C) (transpose4Sq B) k i` and
`vecTube4 (transpose4Sq X) k i`. -/
theorem forall_colorRegObj_le_A_iff (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (B : Tensor4 m p ℓ 3 𝕜) (C : Tensor4 ℓ p n 3 𝕜) :
    (∀ A' : Tensor4 m ℓ n 3 𝕜, colorRegObj X A B C ≤ colorRegObj X A' B C) ↔
      ∀ (k : Fin n) (i : Fin m),
        (matBlock4 (transpose4Sq C) (transpose4Sq B) k i).IsLeastSquaresSol
          (WithLp.toLp 2 (vecTube4 (transpose4Sq X) k i))
          (WithLp.toLp 2 (vecTube4 (transpose4Sq A) k i)) := by
  simp_rw [colorRegObj_def, add_assoc, add_le_add_iff_right,
    ← frobNormSq4_transpose4Sq (X - bmp4 _ B C), transpose4Sq_sub, bmp4_transpose4Sq]
  exact ⟨fun h ↦ (forall_frobNormSq4_sub_bmp4_le_iff (transpose4Sq X) (transpose4Sq C)
      (transpose4Sq A) (transpose4Sq B)).mp fun U ↦ by
        simpa only [transpose4Sq_transpose4] using h (transpose4 U),
    fun h A' ↦ (forall_frobNormSq4_sub_bmp4_le_iff (transpose4Sq X) (transpose4Sq C)
      (transpose4Sq A) (transpose4Sq B)).mpr h (transpose4Sq A')⟩

/-- Stacked pseudoinverse update for factor `B` in color-regularized fourth-order BMD-ALS. -/
noncomputable def colorRegUpdateB (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (C : Tensor4 ℓ p n 3 𝕜) : Tensor4 m p ℓ 3 𝕜 :=
  foldTube4 fun i j ↦
    (colorStackMat (matBlock4 A C i j)).pinv *ᵥ colorStackVec ℓ (vecTube4 X i j)
theorem colorRegUpdateB_def (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (C : Tensor4 ℓ p n 3 𝕜) :
    colorRegUpdateB X A C = foldTube4 fun i j ↦
      (colorStackMat (matBlock4 A C i j)).pinv *ᵥ colorStackVec ℓ (vecTube4 X i j) := rfl

/-- `colorRegUpdateB X A C` globally minimizes `B' ↦ colorRegObj X A B' C`. -/
theorem colorRegObj_colorRegUpdateB_le (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (C : Tensor4 ℓ p n 3 𝕜) (B' : Tensor4 m p ℓ 3 𝕜) :
    colorRegObj X A (colorRegUpdateB X A C) C ≤ colorRegObj X A B' C := by
  refine (forall_colorRegObj_le_B_iff X A (colorRegUpdateB X A C) C).mpr (fun i j b ↦ ?_) B'
  rw [← norm_colorStack_sub_mulVec_sq, ← norm_colorStack_sub_mulVec_sq]
  refine (isLeastSquaresSol_iff_forall_residual_sq_le
    (colorStackMat (matBlock4 A C i j)) (colorStackVec ℓ (vecTube4 X i j)) _).mp ?_ b
  rw [colorRegUpdateB_def, vecTube4_foldTube4, ← toEuclideanLin_toLp]
  exact Matrix.isLeastSquaresSol_pinv _ _

/-- Stacked pseudoinverse update for factor `C` in color-regularized fourth-order BMD-ALS. -/
noncomputable def colorRegUpdateC (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (B : Tensor4 m p ℓ 3 𝕜) : Tensor4 ℓ p n 3 𝕜 :=
  transpose4Sq (colorRegUpdateB (transpose4 X) (transpose4 B) (transpose4 A))
theorem colorRegUpdateC_def (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (B : Tensor4 m p ℓ 3 𝕜) :
    colorRegUpdateC X A B =
      transpose4Sq (colorRegUpdateB (transpose4 X) (transpose4 B) (transpose4 A)) := rfl

/-- `colorRegUpdateC X A B` globally minimizes `C' ↦ colorRegObj X A B C'`. -/
theorem colorRegObj_colorRegUpdateC_le (X : Tensor4 m p n 3 𝕜) (A : Tensor4 m ℓ n 3 𝕜)
    (B : Tensor4 m p ℓ 3 𝕜) (C' : Tensor4 ℓ p n 3 𝕜) :
    colorRegObj X A B (colorRegUpdateC X A B) ≤ colorRegObj X A B C' := by
  refine (forall_colorRegObj_le_C_iff X A B (colorRegUpdateC X A B)).mpr (fun j k c ↦ ?_) C'
  rw [colorRegUpdateC_def, transpose4_transpose4Sq]
  exact (forall_colorRegObj_le_B_iff (transpose4 X) (transpose4 B)
    (colorRegUpdateB (transpose4 X) (transpose4 B) (transpose4 A)) (transpose4 A)).mp
    (colorRegObj_colorRegUpdateB_le (transpose4 X) (transpose4 B) (transpose4 A)) j k c

/-- `bmd4UpdateA X B C` globally minimizes `A' ↦ colorRegObj X A' B C`. -/
theorem colorRegObj_bmd4UpdateA_le (X : Tensor4 m p n 3 𝕜) (B : Tensor4 m p ℓ 3 𝕜)
    (C : Tensor4 ℓ p n 3 𝕜) (A' : Tensor4 m ℓ n 3 𝕜) :
    colorRegObj X (bmd4UpdateA X B C) B C ≤ colorRegObj X A' B C := by
  rw [colorRegObj_def, colorRegObj_def]
  linarith [frobNormSq4_bmd4UpdateA_le X B C A']

/-- One full sweep `(A, B, C) ↦ (A^{k+1}, B^{k+1}, C^{k+1})` of the color-regularized fourth-order
BMD-ALS algorithm sequentially updating `B`, `C`, and `A`. -/
noncomputable def colorRegAlsStep (X : Tensor4 m p n 3 𝕜)
    (S : Tensor4 m ℓ n 3 𝕜 × Tensor4 m p ℓ 3 𝕜 × Tensor4 ℓ p n 3 𝕜) :
    Tensor4 m ℓ n 3 𝕜 × Tensor4 m p ℓ 3 𝕜 × Tensor4 ℓ p n 3 𝕜 :=
  let B' := colorRegUpdateB X S.1 S.2.2
  let C' := colorRegUpdateC X S.1 B'
  let A' := bmd4UpdateA X B' C'
  (A', B', C')
theorem colorRegAlsStep_def (X : Tensor4 m p n 3 𝕜)
    (S : Tensor4 m ℓ n 3 𝕜 × Tensor4 m p ℓ 3 𝕜 × Tensor4 ℓ p n 3 𝕜) :
    colorRegAlsStep X S =
      let B' := colorRegUpdateB X S.1 S.2.2
      let C' := colorRegUpdateC X S.1 B'
      let A' := bmd4UpdateA X B' C'
      (A', B', C') := rfl

/-- Iterated trajectory of color-regularized fourth-order BMD-ALS starting from `S₀`. -/
noncomputable def colorRegAlsIter (X : Tensor4 m p n 3 𝕜)
    (S₀ : Tensor4 m ℓ n 3 𝕜 × Tensor4 m p ℓ 3 𝕜 × Tensor4 ℓ p n 3 𝕜) :
    ℕ → Tensor4 m ℓ n 3 𝕜 × Tensor4 m p ℓ 3 𝕜 × Tensor4 ℓ p n 3 𝕜
  | 0 => S₀
  | k + 1 => colorRegAlsStep X (colorRegAlsIter X S₀ k)

@[simp] theorem colorRegAlsIter_zero (X : Tensor4 m p n 3 𝕜)
    (S₀ : Tensor4 m ℓ n 3 𝕜 × Tensor4 m p ℓ 3 𝕜 × Tensor4 ℓ p n 3 𝕜) :
    colorRegAlsIter X S₀ 0 = S₀ := rfl
@[simp] theorem colorRegAlsIter_succ (X : Tensor4 m p n 3 𝕜)
    (S₀ : Tensor4 m ℓ n 3 𝕜 × Tensor4 m p ℓ 3 𝕜 × Tensor4 ℓ p n 3 𝕜) (k : ℕ) :
    colorRegAlsIter X S₀ (k + 1) = colorRegAlsStep X (colorRegAlsIter X S₀ k) := rfl

/-- Monotonic decrease of `colorRegObj` across a single sweep of `colorRegAlsStep`. -/
theorem colorRegObj_colorRegAlsStep_le (X : Tensor4 m p n 3 𝕜)
    (S : Tensor4 m ℓ n 3 𝕜 × Tensor4 m p ℓ 3 𝕜 × Tensor4 ℓ p n 3 𝕜) :
    colorRegObj X (colorRegAlsStep X S).1 (colorRegAlsStep X S).2.1 (colorRegAlsStep X S).2.2 ≤
      colorRegObj X S.1 S.2.1 S.2.2 := by
  let B' := colorRegUpdateB X S.1 S.2.2
  let C' := colorRegUpdateC X S.1 B'
  calc colorRegObj X (bmd4UpdateA X B' C') B' C'
      ≤ colorRegObj X S.1 B' C' := colorRegObj_bmd4UpdateA_le X B' C' S.1
    _ ≤ colorRegObj X S.1 B' S.2.2 := colorRegObj_colorRegUpdateC_le X S.1 B' S.2.2
    _ ≤ colorRegObj X S.1 S.2.1 S.2.2 := colorRegObj_colorRegUpdateB_le X S.1 S.2.2 S.2.1

/-- Monotonic decrease of `colorRegObj` between consecutive iterates of `colorRegAlsIter`. -/
theorem colorRegObj_colorRegAlsIter_succ_le (X : Tensor4 m p n 3 𝕜)
    (S₀ : Tensor4 m ℓ n 3 𝕜 × Tensor4 m p ℓ 3 𝕜 × Tensor4 ℓ p n 3 𝕜) (k : ℕ) :
    colorRegObj X
        (colorRegAlsIter X S₀ (k + 1)).1 (colorRegAlsIter X S₀ (k + 1)).2.1
        (colorRegAlsIter X S₀ (k + 1)).2.2 ≤
      colorRegObj X
        (colorRegAlsIter X S₀ k).1 (colorRegAlsIter X S₀ k).2.1
        (colorRegAlsIter X S₀ k).2.2 :=
  colorRegObj_colorRegAlsStep_le X (colorRegAlsIter X S₀ k)

/-- The sequence of regularized objective values produced by `colorRegAlsIter` is antitone. -/
theorem colorRegObj_colorRegAlsIter_antitone (X : Tensor4 m p n 3 𝕜)
    (S₀ : Tensor4 m ℓ n 3 𝕜 × Tensor4 m p ℓ 3 𝕜 × Tensor4 ℓ p n 3 𝕜) :
    Antitone fun k ↦
      colorRegObj X
        (colorRegAlsIter X S₀ k).1 (colorRegAlsIter X S₀ k).2.1
        (colorRegAlsIter X S₀ k).2.2 :=
  antitone_nat_of_succ_le (colorRegObj_colorRegAlsIter_succ_le X S₀)

end ColorVideo

end Papers.arxiv_2306_09201
