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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2306_09201.BMAlgebra

/-!
# Spatiotemporal Generative Video Models and Low BM-Rank Structure

This module formalizes Section 5 of Fan Tian, Misha E. Kilmer, Eric Miller, and Abani Patra,
*Tensor BM-Decomposition for Compression and Analysis of Video Data* (`arXiv:2306.09201v1`),
covering BM-product spatiotemporal generative models for one and two moving foreground objects over
a stationary background image, together with the slicewise matrix-rank connection to
spatiotemporal slicewise SVD (SS-SVD). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09201.indVec`, `Papers.arxiv_2306_09201.boxFinset`,
  `Papers.arxiv_2306_09201.rectMask`, `Papers.arxiv_2306_09201.genFrame`: binary support
  indicators, discrete intervals `[start, start + len]`, constant-intensity foreground masks, and
  single-object video frames zeroing out occluded background pixels.
- `Papers.arxiv_2306_09201.genFactorA`, `Papers.arxiv_2306_09201.genFactorB`,
  `Papers.arxiv_2306_09201.genFactorC`, `Papers.arxiv_2306_09201.genVideoTensor`,
  `Papers.arxiv_2306_09201.genBgTensor`, `Papers.arxiv_2306_09201.genFgTensor`,
  `Papers.arxiv_2306_09201.genRectVideoTensor`: single-object BM-rank-2 video factorization,
  stationary background / moving foreground BM-rank-1 decomposition, frame extraction, and
  specialization to constant-size rectangular boxes.
- `Papers.arxiv_2306_09201.genSharedHorizB`,
  `Papers.arxiv_2306_09201.genSharedHorizVideoTensor`,
  `Papers.arxiv_2306_09201.genSharedVertC`,
  `Papers.arxiv_2306_09201.genSharedVertVideoTensor`: two-object BM-rank-2 augmentations for
  objects sharing a horizontal or vertical trajectory with disjoint cross-axis supports.
- `Papers.arxiv_2306_09201.genTwoObjA`, `Papers.arxiv_2306_09201.genTwoObjB`,
  `Papers.arxiv_2306_09201.genTwoObjC`, `Papers.arxiv_2306_09201.genTwoObjVideoTensor`:
  two-object BM-rank-3 model for arbitrary trajectories and distinct intensities, decomposition
  into background plus two BM-rank-1 foreground terms, and pixelwise evaluation on non-overlapping
  supports.
- `Papers.arxiv_2306_09201.col_frontalMat_genVideoTensor_singleRow`,
  `Papers.arxiv_2306_09201.rank_frontalMat_genVideoTensor_singleRow_le_two`,
  `Papers.arxiv_2306_09201.rank_frontalMat_genVideoTensor_singleRow_eq_one`,
  `Papers.arxiv_2306_09201.rank_frontalMat_genVideoTensor_singleRow_eq_two`,
  `Papers.arxiv_2306_09201.singlePixelRowWitness`: SS-SVD frontal-slice column decomposition,
  frontal-slice rank bounds (`≤ 2`, `= 1`, `= 2`), and concrete `3 × 3 × 3` witness attaining
  `bmRank = 2` and frontal-slice rank `2`.

## Source correspondence

- `generative_model.tex`, lines 4–38 (Subsection 5.1, Eqs. (5.1)–(5.4)): single-object mask,
  diagonal mask factorization, frame formula, and BM-rank-2 background/foreground split.
- `generative_model.tex`, lines 39–41 and 45–125 (Subsection 5.1, Figure 4): two-object BM-rank-2
  augmentation for shared horizontal or vertical motion.
- `generative_model.tex`, lines 41–42 and 127–233 (Subsection 5.1, Figure 5): two-object BM-rank-3
  model with independent trajectories and distinct intensities.
- `generative_model.tex`, lines 235–241 (Subsection 5.2): single-pixel row traversal and low
  matrix rank (`1` or `2`) of frontal slices in SS-SVD.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_09201

open scoped Matrix

/-! ### Support indicator vectors, discrete box intervals, and foreground frames -/

section SingleObjectFrames

variable {d m n : ℕ}

/-- Binary indicator vector in `Fin d → ℝ` equal to `1` on `S` and `0` outside `S`. -/
def indVec (S : Finset (Fin d)) : Fin d → ℝ := fun i ↦ if i ∈ S then 1 else 0
theorem indVec_def (S : Finset (Fin d)) : indVec S = fun i ↦ if i ∈ S then 1 else 0 := rfl
@[simp, grind =] theorem indVec_apply (S : Finset (Fin d)) (i : Fin d) :
    indVec S i = if i ∈ S then 1 else 0 := rfl

/-- Evaluating `indVec S` at a member of `S` yields `1`. -/
theorem indVec_apply_of_mem {S : Finset (Fin d)} {i : Fin d} (hi : i ∈ S) : indVec S i = 1 := by
  simp [hi]

/-- Evaluating `indVec S` outside `S` yields `0`. -/
theorem indVec_apply_of_notMem {S : Finset (Fin d)} {i : Fin d} (hi : i ∉ S) : indVec S i = 0 := by
  simp [hi]

/-- The indicator vector of the empty finset is zero. -/
@[simp] theorem indVec_empty : indVec (∅ : Finset (Fin d)) = 0 := by ext; simp

/-- The indicator vector of `Finset.univ` is the all-ones vector. -/
@[simp] theorem indVec_univ : indVec (Finset.univ : Finset (Fin d)) = fun _ ↦ 1 := by ext; simp

/-- The indicator vector of a singleton `{i₀}` equals the standard basis vector `Pi.single i₀ 1`. -/
theorem indVec_singleton (i₀ : Fin d) :
    indVec ({i₀} : Finset (Fin d)) = Pi.single i₀ (1 : ℝ) := by
  ext i; simp [Pi.single_apply, eq_comm]

/-- On disjoint finsets `S₁` and `S₂`, the indicator vector of `S₁ ∪ S₂` is the sum of their
indicator vectors. -/
theorem indVec_union_of_disjoint {S₁ S₂ : Finset (Fin d)} (h : Disjoint S₁ S₂) :
    indVec (S₁ ∪ S₂) = indVec S₁ + indVec S₂ := by
  ext i; simp only [indVec_apply, Finset.mem_union, Pi.add_apply]
  by_cases hi₁ : i ∈ S₁
  · simp [hi₁, Finset.disjoint_left.mp h hi₁]
  · by_cases hi₂ : i ∈ S₂ <;> simp [hi₁, hi₂]

/-- Discrete interval `{i : Fin d | start ≤ i.val ∧ i.val ≤ start + len}` of length `len + 1`
starting at `start`. -/
def boxFinset (start len : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ start ≤ i.val ∧ i.val ≤ start + len
theorem boxFinset_def (start len : ℕ) :
    boxFinset (d := d) start len =
      Finset.univ.filter fun i ↦ start ≤ i.val ∧ i.val ≤ start + len := rfl
@[simp, grind =] theorem mem_boxFinset {start len : ℕ} {i : Fin d} :
    i ∈ boxFinset start len ↔ start ≤ i.val ∧ i.val ≤ start + len := by simp [boxFinset]

/-- A box interval of spread `0` at a valid index `i₀ : Fin d` is the singleton `{i₀}`. -/
@[simp] theorem boxFinset_zero (i₀ : Fin d) : boxFinset i₀.val 0 = ({i₀} : Finset (Fin d)) := by
  ext i; simp only [mem_boxFinset, Nat.add_zero, Finset.mem_singleton, Fin.ext_iff]; omega

/-- Whenever `start < d`, the discrete box `boxFinset start len` is nonempty. -/
theorem boxFinset_nonempty {start len : ℕ} (h : start < d) :
    (boxFinset (d := d) start len).Nonempty :=
  ⟨⟨start, h⟩, mem_boxFinset.mpr ⟨le_rfl, Nat.le_add_right start len⟩⟩

/-- Constant-intensity rectangular object mask equal to `α` on `I × J` and `0` elsewhere. -/
def rectMask (α : ℝ) (I : Finset (Fin m)) (J : Finset (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ∈ I ∧ j ∈ J then α else 0
theorem rectMask_def (α : ℝ) (I : Finset (Fin m)) (J : Finset (Fin n)) :
    rectMask α I J = Matrix.of fun i j ↦ if i ∈ I ∧ j ∈ J then α else 0 := rfl
@[simp, grind =] theorem rectMask_apply (α : ℝ) (I : Finset (Fin m)) (J : Finset (Fin n))
    (i : Fin m) (j : Fin n) : rectMask α I J i j = if i ∈ I ∧ j ∈ J then α else 0 := rfl

/-- Inside `I × J`, `rectMask α I J` takes value `α`. -/
theorem rectMask_apply_of_mem (α : ℝ) {I : Finset (Fin m)} {J : Finset (Fin n)}
    {i : Fin m} {j : Fin n} (hi : i ∈ I) (hj : j ∈ J) : rectMask α I J i j = α := by simp [hi, hj]

/-- Outside `I × J`, `rectMask α I J` takes value `0`. -/
theorem rectMask_apply_of_notMem (α : ℝ) {I : Finset (Fin m)} {J : Finset (Fin n)}
    {i : Fin m} {j : Fin n} (h : ¬ (i ∈ I ∧ j ∈ J)) : rectMask α I J i j = 0 := by simp [h]

private theorem diagonal_mul_mul_diagonal_apply (u : Fin m → ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    (Matrix.diagonal u * M * Matrix.diagonal v) i j = u i * M i j * v j := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Factorization of the constant-intensity mask `rectMask α I J` as `α` times the product of
row-indicator diagonal, all-ones matrix, and column-indicator diagonal. -/
theorem rectMask_eq_diagonal_mul_onesMat_mul_diagonal (α : ℝ) (I : Finset (Fin m))
    (J : Finset (Fin n)) : rectMask α I J =
      α • (Matrix.diagonal (indVec I) * onesMat m n ℝ * Matrix.diagonal (indVec J)) := by
  ext i j
  rw [rectMask_apply, Matrix.smul_apply, diagonal_mul_mul_diagonal_apply, onesMat_apply,
    indVec_apply, indVec_apply, smul_eq_mul]
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ J <;> simp [hi, hj]

/-- Single-object video frame overlaying an object of constant intensity `α` on `I × J` atop a
stationary background image `X` by zeroing out the occluded background patch. -/
def genFrame (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) (I : Finset (Fin m)) (J : Finset (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  X - Matrix.diagonal (indVec I) * X * Matrix.diagonal (indVec J) + rectMask α I J
theorem genFrame_def (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) (I : Finset (Fin m))
    (J : Finset (Fin n)) : genFrame X α I J =
      X - Matrix.diagonal (indVec I) * X * Matrix.diagonal (indVec J) + rectMask α I J := rfl

/-- Decomposition of `genFrame X α I J` into an all-ones-sandwiched background term plus an
indicator-sandwiched foreground residual `-X + α • onesMat m n ℝ`. -/
theorem genFrame_eq_diagonal_ones_add_fg (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : genFrame X α I J =
      Matrix.diagonal (fun _ : Fin m ↦ (1 : ℝ)) * X * Matrix.diagonal (fun _ : Fin n ↦ (1 : ℝ)) +
        Matrix.diagonal (indVec I) * (-X + α • onesMat m n ℝ) * Matrix.diagonal (indVec J) := by
  ext i j
  rw [genFrame_def, Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply,
    diagonal_mul_mul_diagonal_apply, diagonal_mul_mul_diagonal_apply,
    diagonal_mul_mul_diagonal_apply, rectMask_eq_diagonal_mul_onesMat_mul_diagonal,
    Matrix.smul_apply, diagonal_mul_mul_diagonal_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, onesMat_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Pixelwise evaluation of `genFrame X α I J`: pixels inside `I × J` have constant intensity `α`,
while exterior pixels retain background intensity `X i j`. -/
@[simp, grind =] theorem genFrame_apply (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (i : Fin m) (j : Fin n) :
    genFrame X α I J i j = if i ∈ I ∧ j ∈ J then α else X i j := by
  rw [genFrame_def, Matrix.add_apply, Matrix.sub_apply, diagonal_mul_mul_diagonal_apply,
    rectMask_apply, indVec_apply, indVec_apply]
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ J <;> simp [hi, hj]

/-- At any pixel `(i, j)` in the object region `I × J`, `genFrame X α I J` evaluates to `α`. -/
theorem genFrame_apply_of_mem (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    {I : Finset (Fin m)} {J : Finset (Fin n)} {i : Fin m} {j : Fin n}
    (hi : i ∈ I) (hj : j ∈ J) : genFrame X α I J i j = α := by simp [hi, hj]

/-- At any pixel `(i, j)` outside `I × J`, `genFrame X α I J` evaluates to `X i j`. -/
theorem genFrame_apply_of_notMem (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    {I : Finset (Fin m)} {J : Finset (Fin n)} {i : Fin m} {j : Fin n}
    (h : ¬ (i ∈ I ∧ j ∈ J)) : genFrame X α I J i j = X i j := by simp [h]

end SingleObjectFrames

/-! ### Single-object BM-rank-2 generative video tensor (Subsection 5.1, Eq. (5.4)) -/

section SingleObjectTensor

variable {m p n : ℕ}

/-- First factor tensor `A : m × 2 × n` of the single-object generative model, storing `X` in
lateral slice `0` and `-X + α • onesMat m n ℝ` in lateral slice `1`. -/
def genFactorA (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) : Tensor3 m 2 n ℝ :=
  fun i t j ↦ if t = 0 then X i j else (-X + α • onesMat m n ℝ) i j
theorem genFactorA_def (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) :
    genFactorA X α = fun i t j ↦ if t = 0 then X i j else (-X + α • onesMat m n ℝ) i j := rfl
@[simp, grind =] theorem genFactorA_zero (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (i : Fin m) (j : Fin n) : genFactorA X α i 0 j = X i j := rfl
@[simp, grind =] theorem genFactorA_one (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (i : Fin m) (j : Fin n) : genFactorA X α i 1 j = -X i j + α := by simp [genFactorA]

/-- Lateral matrix `0` of `genFactorA X α` is the background image `X`. -/
@[simp] theorem lateralMat_genFactorA_zero (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) :
    lateralMat (genFactorA X α) 0 = X := by ext; simp

/-- Lateral matrix `1` of `genFactorA X α` is `-X + α • onesMat m n ℝ`. -/
@[simp] theorem lateralMat_genFactorA_one (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ) :
    lateralMat (genFactorA X α) 1 = -X + α • onesMat m n ℝ := by ext; simp

/-- Second factor tensor `B : m × p × 2` of the single-object generative model, storing all ones
in frontal slice `0` and vertical support indicators `indVec (I k)` in frontal slice `1`. -/
def genFactorB (I : Fin p → Finset (Fin m)) : Tensor3 m p 2 ℝ :=
  fun i k t ↦ if t = 0 then 1 else indVec (I k) i
theorem genFactorB_def (I : Fin p → Finset (Fin m)) :
    genFactorB I = fun i k t ↦ if t = 0 then 1 else indVec (I k) i := rfl
@[simp, grind =] theorem genFactorB_zero (I : Fin p → Finset (Fin m)) (i : Fin m) (k : Fin p) :
    genFactorB I i k 0 = 1 := rfl
@[simp, grind =] theorem genFactorB_one (I : Fin p → Finset (Fin m)) (i : Fin m) (k : Fin p) :
    genFactorB I i k 1 = indVec (I k) i := rfl

/-- Frontal matrix `0` of `genFactorB I` is the all-ones matrix `onesMat m p ℝ`. -/
@[simp] theorem frontalMat_genFactorB_zero (I : Fin p → Finset (Fin m)) :
    frontalMat (genFactorB I) 0 = onesMat m p ℝ := by ext; simp

/-- Third factor tensor `C : 2 × p × n` of the single-object generative model, storing all ones
in horizontal slice `0` and horizontal support indicators `indVec (J k)` in horizontal slice `1`. -/
def genFactorC (J : Fin p → Finset (Fin n)) : Tensor3 2 p n ℝ :=
  fun t k j ↦ if t = 0 then 1 else indVec (J k) j
theorem genFactorC_def (J : Fin p → Finset (Fin n)) :
    genFactorC J = fun t k j ↦ if t = 0 then 1 else indVec (J k) j := rfl
@[simp, grind =] theorem genFactorC_zero (J : Fin p → Finset (Fin n)) (k : Fin p) (j : Fin n) :
    genFactorC J 0 k j = 1 := rfl
@[simp, grind =] theorem genFactorC_one (J : Fin p → Finset (Fin n)) (k : Fin p) (j : Fin n) :
    genFactorC J 1 k j = indVec (J k) j := rfl

/-- Horizontal matrix `0` of `genFactorC J` is the all-ones matrix `onesMat p n ℝ`. -/
@[simp] theorem horizontalMat_genFactorC_zero (J : Fin p → Finset (Fin n)) :
    horizontalMat (genFactorC J) 0 = onesMat p n ℝ := by ext; simp

/-- Single-object spatiotemporal video tensor `bmp (genFactorA X α) (genFactorB I) (genFactorC J)`
of dimensions `m × p × n`, with frames indexed along the lateral dimension `Fin p`. -/
def genVideoTensor (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) : Tensor3 m p n ℝ :=
  bmp (genFactorA X α) (genFactorB I) (genFactorC J)
theorem genVideoTensor_def (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) :
    genVideoTensor X α I J = bmp (genFactorA X α) (genFactorB I) (genFactorC J) := rfl

/-- Stationary background video tensor repeating background image `X` across all `p` frames as a
BM-outer product `bmOuter X (onesMat m p ℝ) (onesMat p n ℝ)`. -/
def genBgTensor (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) : Tensor3 m p n ℝ :=
  bmOuter X (onesMat m p ℝ) (onesMat p n ℝ)
theorem genBgTensor_def (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) :
    genBgTensor X p = bmOuter X (onesMat m p ℝ) (onesMat p n ℝ) := rfl
@[simp, grind =] theorem genBgTensor_apply (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ)
    (i : Fin m) (k : Fin p) (j : Fin n) : genBgTensor X p i k j = X i j := by simp [genBgTensor]

/-- The stationary background tensor coincides with the `t = 0` slice BM-product of
`genFactorA`, `genFactorB`, and `genFactorC`. -/
theorem genBgTensor_eq_bmp_slices (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) : genBgTensor X p =
      bmp (lateralSlice (genFactorA X α) 0) (frontalSlice (genFactorB I) 0)
        (horizontalSlice (genFactorC J) 0) := by ext; simp

/-- Moving foreground component tensor given by the `t = 1` slice BM-product of `genFactorA`,
`genFactorB`, and `genFactorC`. -/
def genFgTensor (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) : Tensor3 m p n ℝ :=
  bmp (lateralSlice (genFactorA X α) 1) (frontalSlice (genFactorB I) 1)
    (horizontalSlice (genFactorC J) 1)
theorem genFgTensor_def (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) : genFgTensor X α I J =
      bmp (lateralSlice (genFactorA X α) 1) (frontalSlice (genFactorB I) 1)
        (horizontalSlice (genFactorC J) 1) := rfl
@[simp, grind =] theorem genFgTensor_apply (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) (i : Fin m) (k : Fin p) (j : Fin n) :
    genFgTensor X α I J i k j = (-X i j + α) * indVec (I k) i * indVec (J k) j := by
  rw [genFgTensor_def, bmp_apply, Fin.sum_univ_one]; simp

/-- Additive decomposition of `genVideoTensor X α I J` into the stationary background BM-rank-1
component `genBgTensor X p` and the moving foreground BM-rank-1 component `genFgTensor X α I J`. -/
theorem genVideoTensor_eq_bg_add_fg (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) :
    genVideoTensor X α I J = genBgTensor X p + genFgTensor X α I J := by
  rw [genVideoTensor_def, bmp_eq_sum_outerSlices, Fin.sum_univ_two,
    ← genBgTensor_eq_bmp_slices X α I J, ← genFgTensor_def]

/-- The stationary background video tensor has BM-rank at most `1`. -/
theorem bmRank_genBgTensor_le_one (X : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) :
    bmRank (genBgTensor X p) ≤ 1 := by rw [genBgTensor_def]; exact bmRank_bmOuter_le_one _ _ _

/-- For any nonzero background image `X` and positive frame count `0 < p`, the stationary
background tensor has exact BM-rank `1`. -/
theorem bmRank_genBgTensor_eq_one {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ≠ 0) (hp : 0 < p) :
    bmRank (genBgTensor X p) = 1 := by
  have hle := bmRank_genBgTensor_le_one X p
  have hne : bmRank (genBgTensor X p) ≠ 0 := by
    intro h0; rw [bmRank_eq_zero_iff] at h0; apply hX; ext i j
    simpa using congr_fun (congr_fun (congr_fun h0 i) ⟨0, hp⟩) j
  omega

/-- The moving foreground component tensor has BM-rank at most `1`. -/
theorem bmRank_genFgTensor_le_one (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) :
    bmRank (genFgTensor X α I J) ≤ 1 := by
  rw [genFgTensor_def]; exact bmRank_outerSlices_le_one _ _ _

/-- Whenever at least one occluded pixel `(i, j) ∈ I k × J k` has background value `X i j ≠ α`,
the foreground component tensor has exact BM-rank `1`. -/
theorem bmRank_genFgTensor_eq_one {X : Matrix (Fin m) (Fin n) ℝ} {α : ℝ}
    {I : Fin p → Finset (Fin m)} {J : Fin p → Finset (Fin n)} {k : Fin p}
    {i : Fin m} {j : Fin n} (hi : i ∈ I k) (hj : j ∈ J k) (hα : X i j ≠ α) :
    bmRank (genFgTensor X α I J) = 1 := by
  have hle := bmRank_genFgTensor_le_one X α I J
  have hne : bmRank (genFgTensor X α I J) ≠ 0 := by
    intro h0; rw [bmRank_eq_zero_iff] at h0
    have hij := congr_fun (congr_fun (congr_fun h0 i) k) j
    simp only [genFgTensor_apply, indVec_apply_of_mem hi, indVec_apply_of_mem hj, mul_one,
      Pi.zero_apply] at hij
    exact hα (by linarith)
  omega

/-- The single-object generative video tensor has BM-rank at most `2`. -/
theorem bmRank_genVideoTensor_le_two (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) :
    bmRank (genVideoTensor X α I J) ≤ 2 := by rw [genVideoTensor_def]; exact bmRank_bmp_le _ _ _

private theorem genFgTensor_apply_ite (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) (i : Fin m) (k : Fin p) (j : Fin n) :
    genFgTensor X α I J i k j = if (i, j) ∈ I k ×ˢ J k then -X i j + α else 0 := by
  simp only [genFgTensor_apply, indVec_apply, Finset.mem_product]
  by_cases hi : i ∈ I k <;> by_cases hj : j ∈ J k <;> simp [hi, hj]

/-- Pixelwise evaluation of `genVideoTensor X α I J`: at frame `k`, pixels inside `I k × J k`
equal `α` and exterior pixels equal `X i j`. -/
@[simp, grind =] theorem genVideoTensor_apply (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) (i : Fin m) (k : Fin p) (j : Fin n) :
    genVideoTensor X α I J i k j = if i ∈ I k ∧ j ∈ J k then α else X i j := by
  rw [genVideoTensor_eq_bg_add_fg]
  simp only [Pi.add_apply, genBgTensor_apply, genFgTensor_apply_ite, Finset.mem_product]
  split_ifs <;> ring

/-- Inside the object support `I k × J k` at frame `k`, `genVideoTensor` evaluates to `α`. -/
theorem genVideoTensor_apply_of_mem (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    {I : Fin p → Finset (Fin m)} {J : Fin p → Finset (Fin n)} {i : Fin m} {k : Fin p} {j : Fin n}
    (hi : i ∈ I k) (hj : j ∈ J k) : genVideoTensor X α I J i k j = α := by simp [hi, hj]

/-- Outside the object support `I k × J k` at frame `k`, `genVideoTensor` evaluates to `X i j`. -/
theorem genVideoTensor_apply_of_notMem (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    {I : Fin p → Finset (Fin m)} {J : Fin p → Finset (Fin n)} {i : Fin m} {k : Fin p} {j : Fin n}
    (h : ¬ (i ∈ I k ∧ j ∈ J k)) : genVideoTensor X α I J i k j = X i j := by simp [h]

/-- The `k`-th lateral matrix of `genVideoTensor X α I J` is exactly the `k`-th frame
`genFrame X α (I k) (J k)`. -/
@[simp] theorem lateralMat_genVideoTensor (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) (k : Fin p) :
    lateralMat (genVideoTensor X α I J) k = genFrame X α (I k) (J k) := by ext; simp

/-- Squeezing the `k`-th lateral slice of `genVideoTensor X α I J` recovers
`genFrame X α (I k) (J k)`. -/
theorem squeezeLateral_lateralSlice_genVideoTensor (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) (k : Fin p) :
    squeezeLateral (lateralSlice (genVideoTensor X α I J) k) = genFrame X α (I k) (J k) := by
  rw [← lateralMat_def, lateralMat_genVideoTensor]

/-- Specialization of `genVideoTensor` to a constant-size `(r₁ + 1) × (r₂ + 1)` rectangular object
with top-left trajectory `(rowStart k, colStart k)` across frames `k : Fin p`. -/
def genRectVideoTensor (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (rowStart colStart : Fin p → ℕ) (r₁ r₂ : ℕ) : Tensor3 m p n ℝ :=
  genVideoTensor X α (fun k ↦ boxFinset (rowStart k) r₁) (fun k ↦ boxFinset (colStart k) r₂)
theorem genRectVideoTensor_def (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (rowStart colStart : Fin p → ℕ) (r₁ r₂ : ℕ) : genRectVideoTensor X α rowStart colStart r₁ r₂ =
      genVideoTensor X α (fun k ↦ boxFinset (rowStart k) r₁)
        (fun k ↦ boxFinset (colStart k) r₂) := rfl

/-- Pixelwise evaluation of `genRectVideoTensor` on rectangular coordinate intervals
`[rowStart k, rowStart k + r₁] × [colStart k, colStart k + r₂]`. -/
@[simp, grind =] theorem genRectVideoTensor_apply (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (rowStart colStart : Fin p → ℕ) (r₁ r₂ : ℕ) (i : Fin m) (k : Fin p) (j : Fin n) :
    genRectVideoTensor X α rowStart colStart r₁ r₂ i k j =
      if (rowStart k ≤ i.val ∧ i.val ≤ rowStart k + r₁) ∧
        (colStart k ≤ j.val ∧ j.val ≤ colStart k + r₂) then α else X i j := by
  simp [genRectVideoTensor]

/-- Lateral slice `k` of `genRectVideoTensor` equals the rectangular-box frame
`genFrame X α (boxFinset (rowStart k) r₁) (boxFinset (colStart k) r₂)`. -/
@[simp] theorem lateralMat_genRectVideoTensor (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (rowStart colStart : Fin p → ℕ) (r₁ r₂ : ℕ) (k : Fin p) :
    lateralMat (genRectVideoTensor X α rowStart colStart r₁ r₂) k =
      genFrame X α (boxFinset (rowStart k) r₁) (boxFinset (colStart k) r₂) := by
  simp [genRectVideoTensor]

/-- Background/foreground BM-rank-1 split of `genRectVideoTensor`. -/
theorem genRectVideoTensor_eq_bg_add_fg (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (rowStart colStart : Fin p → ℕ) (r₁ r₂ : ℕ) :
    genRectVideoTensor X α rowStart colStart r₁ r₂ = genBgTensor X p +
      genFgTensor X α (fun k ↦ boxFinset (rowStart k) r₁) (fun k ↦ boxFinset (colStart k) r₂) :=
  genVideoTensor_eq_bg_add_fg _ _ _ _

/-- Every constant-size rectangular single-object video tensor has BM-rank at most `2`. -/
theorem bmRank_genRectVideoTensor_le_two (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (rowStart colStart : Fin p → ℕ) (r₁ r₂ : ℕ) :
    bmRank (genRectVideoTensor X α rowStart colStart r₁ r₂) ≤ 2 :=
  bmRank_genVideoTensor_le_two _ _ _ _

end SingleObjectTensor

/-! ### Two-object shared-axis BM-rank-2 augmentations (Subsection 5.1, Figure 4) -/

section TwoObjectSharedAxis

variable {m p n : ℕ}

/-- Augmented vertical factor tensor `B : m × p × 2` summing two vertical support indicators
`indVec (I₁ k) + indVec (I₂ k)` in frontal slice `1` for two objects sharing horizontal motion. -/
def genSharedHorizB (I₁ I₂ : Fin p → Finset (Fin m)) : Tensor3 m p 2 ℝ :=
  fun i k t ↦ if t = 0 then 1 else indVec (I₁ k) i + indVec (I₂ k) i
theorem genSharedHorizB_def (I₁ I₂ : Fin p → Finset (Fin m)) :
    genSharedHorizB I₁ I₂ =
      fun i k t ↦ if t = 0 then 1 else indVec (I₁ k) i + indVec (I₂ k) i := rfl

/-- Two-object video tensor for two intensity-`α` objects sharing horizontal trajectory `J` via
column augmentation of `B`. -/
def genSharedHorizVideoTensor (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I₁ I₂ : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) : Tensor3 m p n ℝ :=
  bmp (genFactorA X α) (genSharedHorizB I₁ I₂) (genFactorC J)
theorem genSharedHorizVideoTensor_def (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I₁ I₂ : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) :
    genSharedHorizVideoTensor X α I₁ I₂ J =
      bmp (genFactorA X α) (genSharedHorizB I₁ I₂) (genFactorC J) := rfl

/-- Augmenting the vertical factor `B` for a second object sharing horizontal motion preserves
the BM-rank bound `≤ 2`. -/
theorem bmRank_genSharedHorizVideoTensor_le_two (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I₁ I₂ : Fin p → Finset (Fin m)) (J : Fin p → Finset (Fin n)) :
    bmRank (genSharedHorizVideoTensor X α I₁ I₂ J) ≤ 2 := bmRank_bmp_le _ _ _

/-- When the two vertical supports `I₁ k` and `I₂ k` are disjoint in every frame `k`, the
augmented factor `genSharedHorizB I₁ I₂` equals `genFactorB (fun k ↦ I₁ k ∪ I₂ k)`. -/
theorem genSharedHorizB_eq_genFactorB_union {I₁ I₂ : Fin p → Finset (Fin m)}
    (hDisj : ∀ k, Disjoint (I₁ k) (I₂ k)) :
    genSharedHorizB I₁ I₂ = genFactorB (fun k ↦ I₁ k ∪ I₂ k) := by
  ext i k t
  change (if t = 0 then 1 else indVec (I₁ k) i + indVec (I₂ k) i) =
    if t = 0 then 1 else indVec (I₁ k ∪ I₂ k) i
  rw [indVec_union_of_disjoint (hDisj k), Pi.add_apply]

/-- When `I₁ k` and `I₂ k` are disjoint in every frame, the shared-horizontal two-object video
tensor equals `genVideoTensor X α (fun k ↦ I₁ k ∪ I₂ k) J`. -/
theorem genSharedHorizVideoTensor_eq_genVideoTensor_union (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    {I₁ I₂ : Fin p → Finset (Fin m)} (J : Fin p → Finset (Fin n))
    (hDisj : ∀ k, Disjoint (I₁ k) (I₂ k)) :
    genSharedHorizVideoTensor X α I₁ I₂ J = genVideoTensor X α (fun k ↦ I₁ k ∪ I₂ k) J := by
  rw [genSharedHorizVideoTensor_def, genSharedHorizB_eq_genFactorB_union hDisj, genVideoTensor_def]

/-- Frame extraction for the shared-horizontal two-object BM-rank-2 model under disjoint vertical
supports. -/
theorem lateralMat_genSharedHorizVideoTensor (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    {I₁ I₂ : Fin p → Finset (Fin m)} (J : Fin p → Finset (Fin n))
    (hDisj : ∀ k, Disjoint (I₁ k) (I₂ k)) (k : Fin p) :
    lateralMat (genSharedHorizVideoTensor X α I₁ I₂ J) k = genFrame X α (I₁ k ∪ I₂ k) (J k) := by
  rw [genSharedHorizVideoTensor_eq_genVideoTensor_union X α J hDisj, lateralMat_genVideoTensor]

/-- Exact pixelwise evaluation of the shared-horizontal two-object BM-rank-2 video tensor: pixels
in `(I₁ k ∪ I₂ k) × J k` evaluate to `α` and all other pixels evaluate to `X i j`. -/
theorem genSharedHorizVideoTensor_apply (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    {I₁ I₂ : Fin p → Finset (Fin m)} (J : Fin p → Finset (Fin n))
    (hDisj : ∀ k, Disjoint (I₁ k) (I₂ k)) (i : Fin m) (k : Fin p) (j : Fin n) :
    genSharedHorizVideoTensor X α I₁ I₂ J i k j =
      if (i ∈ I₁ k ∨ i ∈ I₂ k) ∧ j ∈ J k then α else X i j := by
  rw [genSharedHorizVideoTensor_eq_genVideoTensor_union X α J hDisj, genVideoTensor_apply]
  simp [Finset.mem_union]

/-- Augmented horizontal factor tensor `C : 2 × p × n` summing two horizontal support indicators
`indVec (J₁ k) + indVec (J₂ k)` in horizontal slice `1` for two objects sharing vertical motion. -/
def genSharedVertC (J₁ J₂ : Fin p → Finset (Fin n)) : Tensor3 2 p n ℝ :=
  fun t k j ↦ if t = 0 then 1 else indVec (J₁ k) j + indVec (J₂ k) j
theorem genSharedVertC_def (J₁ J₂ : Fin p → Finset (Fin n)) :
    genSharedVertC J₁ J₂ =
      fun t k j ↦ if t = 0 then 1 else indVec (J₁ k) j + indVec (J₂ k) j := rfl

/-- Symmetric two-object video tensor for two intensity-`α` objects sharing vertical trajectory `I`
via row augmentation of `C`. -/
def genSharedVertVideoTensor (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J₁ J₂ : Fin p → Finset (Fin n)) : Tensor3 m p n ℝ :=
  bmp (genFactorA X α) (genFactorB I) (genSharedVertC J₁ J₂)
theorem genSharedVertVideoTensor_def (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J₁ J₂ : Fin p → Finset (Fin n)) :
    genSharedVertVideoTensor X α I J₁ J₂ =
      bmp (genFactorA X α) (genFactorB I) (genSharedVertC J₁ J₂) := rfl

/-- Augmenting the horizontal factor `C` for a second object sharing vertical motion preserves
the BM-rank bound `≤ 2`. -/
theorem bmRank_genSharedVertVideoTensor_le_two (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) (J₁ J₂ : Fin p → Finset (Fin n)) :
    bmRank (genSharedVertVideoTensor X α I J₁ J₂) ≤ 2 := bmRank_bmp_le _ _ _

/-- When the two horizontal supports `J₁ k` and `J₂ k` are disjoint in every frame `k`, the
augmented factor `genSharedVertC J₁ J₂` equals `genFactorC (fun k ↦ J₁ k ∪ J₂ k)`. -/
theorem genSharedVertC_eq_genFactorC_union {J₁ J₂ : Fin p → Finset (Fin n)}
    (hDisj : ∀ k, Disjoint (J₁ k) (J₂ k)) :
    genSharedVertC J₁ J₂ = genFactorC (fun k ↦ J₁ k ∪ J₂ k) := by
  ext t k j
  change (if t = 0 then 1 else indVec (J₁ k) j + indVec (J₂ k) j) =
    if t = 0 then 1 else indVec (J₁ k ∪ J₂ k) j
  rw [indVec_union_of_disjoint (hDisj k), Pi.add_apply]

/-- When `J₁ k` and `J₂ k` are disjoint in every frame, the shared-vertical two-object video
tensor equals `genVideoTensor X α I (fun k ↦ J₁ k ∪ J₂ k)`. -/
theorem genSharedVertVideoTensor_eq_genVideoTensor_union (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) {J₁ J₂ : Fin p → Finset (Fin n)}
    (hDisj : ∀ k, Disjoint (J₁ k) (J₂ k)) :
    genSharedVertVideoTensor X α I J₁ J₂ = genVideoTensor X α I (fun k ↦ J₁ k ∪ J₂ k) := by
  rw [genSharedVertVideoTensor_def, genSharedVertC_eq_genFactorC_union hDisj, genVideoTensor_def]

/-- Frame extraction for the shared-vertical two-object BM-rank-2 model under disjoint horizontal
supports. -/
theorem lateralMat_genSharedVertVideoTensor (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) {J₁ J₂ : Fin p → Finset (Fin n)}
    (hDisj : ∀ k, Disjoint (J₁ k) (J₂ k)) (k : Fin p) :
    lateralMat (genSharedVertVideoTensor X α I J₁ J₂) k = genFrame X α (I k) (J₁ k ∪ J₂ k) := by
  rw [genSharedVertVideoTensor_eq_genVideoTensor_union X α I hDisj, lateralMat_genVideoTensor]

/-- Exact pixelwise evaluation of the shared-vertical two-object BM-rank-2 video tensor: pixels
in `I k × (J₁ k ∪ J₂ k)` evaluate to `α` and all other pixels evaluate to `X i j`. -/
theorem genSharedVertVideoTensor_apply (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (I : Fin p → Finset (Fin m)) {J₁ J₂ : Fin p → Finset (Fin n)}
    (hDisj : ∀ k, Disjoint (J₁ k) (J₂ k)) (i : Fin m) (k : Fin p) (j : Fin n) :
    genSharedVertVideoTensor X α I J₁ J₂ i k j =
      if i ∈ I k ∧ (j ∈ J₁ k ∨ j ∈ J₂ k) then α else X i j := by
  rw [genSharedVertVideoTensor_eq_genVideoTensor_union X α I hDisj, genVideoTensor_apply]
  simp [Finset.mem_union]

end TwoObjectSharedAxis

/-! ### Two-object arbitrary-trajectory BM-rank-3 generative model (Subsection 5.1, Figure 5) -/

section TwoObjectRank3

variable {m p n : ℕ}

/-- First factor tensor `A : m × 3 × n` for two objects of intensities `α₁` and `α₂`, storing `X`
in slice `0`, `-X + α₁ • onesMat m n ℝ` in slice `1`, and `-X + α₂ • onesMat m n ℝ` in slice `2`. -/
def genTwoObjA (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ) : Tensor3 m 3 n ℝ :=
  fun i t j ↦ if t = 0 then X i j else if t = 1 then (-X + α₁ • onesMat m n ℝ) i j
    else (-X + α₂ • onesMat m n ℝ) i j
theorem genTwoObjA_def (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ) :
    genTwoObjA X α₁ α₂ = fun i t j ↦ if t = 0 then X i j
      else if t = 1 then (-X + α₁ • onesMat m n ℝ) i j else (-X + α₂ • onesMat m n ℝ) i j := rfl
@[simp, grind =] theorem genTwoObjA_zero (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ)
    (i : Fin m) (j : Fin n) : genTwoObjA X α₁ α₂ i 0 j = X i j := rfl
@[simp, grind =] theorem genTwoObjA_one (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ)
    (i : Fin m) (j : Fin n) : genTwoObjA X α₁ α₂ i 1 j = -X i j + α₁ := by simp [genTwoObjA]
@[simp, grind =] theorem genTwoObjA_two (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ)
    (i : Fin m) (j : Fin n) : genTwoObjA X α₁ α₂ i 2 j = -X i j + α₂ := by simp [genTwoObjA]

/-- Second factor tensor `B : m × p × 3` storing all ones in frontal slice `0` and the vertical
trajectory indicators `indVec (I₁ k)` and `indVec (I₂ k)` in frontal slices `1` and `2`. -/
def genTwoObjB (I₁ I₂ : Fin p → Finset (Fin m)) : Tensor3 m p 3 ℝ :=
  fun i k t ↦ if t = 0 then 1 else if t = 1 then indVec (I₁ k) i else indVec (I₂ k) i
theorem genTwoObjB_def (I₁ I₂ : Fin p → Finset (Fin m)) :
    genTwoObjB I₁ I₂ =
      fun i k t ↦ if t = 0 then 1 else if t = 1 then indVec (I₁ k) i else indVec (I₂ k) i := rfl
@[simp, grind =] theorem genTwoObjB_zero (I₁ I₂ : Fin p → Finset (Fin m)) (i : Fin m) (k : Fin p) :
    genTwoObjB I₁ I₂ i k 0 = 1 := rfl
@[simp, grind =] theorem genTwoObjB_one (I₁ I₂ : Fin p → Finset (Fin m)) (i : Fin m) (k : Fin p) :
    genTwoObjB I₁ I₂ i k 1 = indVec (I₁ k) i := rfl
@[simp, grind =] theorem genTwoObjB_two (I₁ I₂ : Fin p → Finset (Fin m)) (i : Fin m) (k : Fin p) :
    genTwoObjB I₁ I₂ i k 2 = indVec (I₂ k) i := rfl

/-- Third factor tensor `C : 3 × p × n` storing all ones in horizontal slice `0` and the horizontal
trajectory indicators `indVec (J₁ k)` and `indVec (J₂ k)` in horizontal slices `1` and `2`. -/
def genTwoObjC (J₁ J₂ : Fin p → Finset (Fin n)) : Tensor3 3 p n ℝ :=
  fun t k j ↦ if t = 0 then 1 else if t = 1 then indVec (J₁ k) j else indVec (J₂ k) j
theorem genTwoObjC_def (J₁ J₂ : Fin p → Finset (Fin n)) :
    genTwoObjC J₁ J₂ =
      fun t k j ↦ if t = 0 then 1 else if t = 1 then indVec (J₁ k) j else indVec (J₂ k) j := rfl
@[simp, grind =] theorem genTwoObjC_zero (J₁ J₂ : Fin p → Finset (Fin n)) (k : Fin p) (j : Fin n) :
    genTwoObjC J₁ J₂ 0 k j = 1 := rfl
@[simp, grind =] theorem genTwoObjC_one (J₁ J₂ : Fin p → Finset (Fin n)) (k : Fin p) (j : Fin n) :
    genTwoObjC J₁ J₂ 1 k j = indVec (J₁ k) j := rfl
@[simp, grind =] theorem genTwoObjC_two (J₁ J₂ : Fin p → Finset (Fin n)) (k : Fin p) (j : Fin n) :
    genTwoObjC J₁ J₂ 2 k j = indVec (J₂ k) j := rfl

/-- Two-object spatiotemporal video tensor `bmp (genTwoObjA X α₁ α₂) (genTwoObjB I₁ I₂)
(genTwoObjC J₁ J₂)` modeling two objects of intensities `α₁`, `α₂` moving along arbitrary
trajectories `(I₁, J₁)` and `(I₂, J₂)`. -/
def genTwoObjVideoTensor (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ)
    (I₁ : Fin p → Finset (Fin m)) (J₁ : Fin p → Finset (Fin n))
    (I₂ : Fin p → Finset (Fin m)) (J₂ : Fin p → Finset (Fin n)) : Tensor3 m p n ℝ :=
  bmp (genTwoObjA X α₁ α₂) (genTwoObjB I₁ I₂) (genTwoObjC J₁ J₂)
theorem genTwoObjVideoTensor_def (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ)
    (I₁ : Fin p → Finset (Fin m)) (J₁ : Fin p → Finset (Fin n))
    (I₂ : Fin p → Finset (Fin m)) (J₂ : Fin p → Finset (Fin n)) :
    genTwoObjVideoTensor X α₁ α₂ I₁ J₁ I₂ J₂ =
      bmp (genTwoObjA X α₁ α₂) (genTwoObjB I₁ I₂) (genTwoObjC J₁ J₂) := rfl

/-- Decomposition of the two-object video tensor into the stationary background BM-rank-1 tensor
plus two BM-rank-1 foreground tensors corresponding to the first and second moving objects. -/
theorem genTwoObjVideoTensor_eq_bg_add_fg_add_fg (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ)
    (I₁ : Fin p → Finset (Fin m)) (J₁ : Fin p → Finset (Fin n))
    (I₂ : Fin p → Finset (Fin m)) (J₂ : Fin p → Finset (Fin n)) :
    genTwoObjVideoTensor X α₁ α₂ I₁ J₁ I₂ J₂ =
      genBgTensor X p + genFgTensor X α₁ I₁ J₁ + genFgTensor X α₂ I₂ J₂ := by
  ext i k j; rw [genTwoObjVideoTensor_def, bmp_apply, Fin.sum_univ_three]; simp

/-- The two-object arbitrary-trajectory video tensor has BM-rank at most `3`. -/
theorem bmRank_genTwoObjVideoTensor_le_three (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ)
    (I₁ : Fin p → Finset (Fin m)) (J₁ : Fin p → Finset (Fin n))
    (I₂ : Fin p → Finset (Fin m)) (J₂ : Fin p → Finset (Fin n)) :
    bmRank (genTwoObjVideoTensor X α₁ α₂ I₁ J₁ I₂ J₂) ≤ 3 := by
  rw [genTwoObjVideoTensor_def]; exact bmRank_bmp_le _ _ _

/-- At any frame `k` where the object supports `I₁ k ×ˢ J₁ k` and `I₂ k ×ˢ J₂ k` are disjoint,
`genTwoObjVideoTensor` evaluates to `α₁` on `I₁ k ×ˢ J₁ k`, `α₂` on `I₂ k ×ˢ J₂ k`, and `X i j`
elsewhere. -/
theorem genTwoObjVideoTensor_apply_of_disjoint (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ)
    {I₁ I₂ : Fin p → Finset (Fin m)} {J₁ J₂ : Fin p → Finset (Fin n)}
    {k : Fin p} (hDisj : Disjoint (I₁ k ×ˢ J₁ k) (I₂ k ×ˢ J₂ k)) (i : Fin m) (j : Fin n) :
    genTwoObjVideoTensor X α₁ α₂ I₁ J₁ I₂ J₂ i k j =
      if (i, j) ∈ I₁ k ×ˢ J₁ k then α₁ else if (i, j) ∈ I₂ k ×ˢ J₂ k then α₂ else X i j := by
  rw [genTwoObjVideoTensor_eq_bg_add_fg_add_fg]
  simp only [Pi.add_apply, genBgTensor_apply, genFgTensor_apply_ite]
  by_cases h₁ : (i, j) ∈ I₁ k ×ˢ J₁ k
  · simp [h₁, Finset.disjoint_left.mp hDisj h₁]
  · by_cases h₂ : (i, j) ∈ I₂ k ×ˢ J₂ k <;> simp [h₁, h₂]

/-- Global pixelwise evaluation of `genTwoObjVideoTensor` under per-frame non-overlap
`∀ k, Disjoint (I₁ k ×ˢ J₁ k) (I₂ k ×ˢ J₂ k)`. -/
theorem genTwoObjVideoTensor_apply (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ)
    {I₁ I₂ : Fin p → Finset (Fin m)} {J₁ J₂ : Fin p → Finset (Fin n)}
    (hDisj : ∀ k, Disjoint (I₁ k ×ˢ J₁ k) (I₂ k ×ˢ J₂ k)) (i : Fin m) (k : Fin p) (j : Fin n) :
    genTwoObjVideoTensor X α₁ α₂ I₁ J₁ I₂ J₂ i k j =
      if (i, j) ∈ I₁ k ×ˢ J₁ k then α₁ else if (i, j) ∈ I₂ k ×ˢ J₂ k then α₂ else X i j :=
  genTwoObjVideoTensor_apply_of_disjoint X α₁ α₂ (hDisj k) i j

/-- Under per-frame non-overlap, pixels in the first object's region `I₁ k ×ˢ J₁ k` evaluate to
`α₁`. -/
theorem genTwoObjVideoTensor_apply_of_mem_first (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ)
    {I₁ I₂ : Fin p → Finset (Fin m)} {J₁ J₂ : Fin p → Finset (Fin n)}
    (hDisj : ∀ k, Disjoint (I₁ k ×ˢ J₁ k) (I₂ k ×ˢ J₂ k))
    {i : Fin m} {k : Fin p} {j : Fin n} (h₁ : (i, j) ∈ I₁ k ×ˢ J₁ k) :
    genTwoObjVideoTensor X α₁ α₂ I₁ J₁ I₂ J₂ i k j = α₁ := by
  rw [genTwoObjVideoTensor_apply X α₁ α₂ hDisj]; simp [h₁]

/-- Under per-frame non-overlap, pixels in the second object's region `I₂ k ×ˢ J₂ k` evaluate to
`α₂`. -/
theorem genTwoObjVideoTensor_apply_of_mem_second (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ)
    {I₁ I₂ : Fin p → Finset (Fin m)} {J₁ J₂ : Fin p → Finset (Fin n)}
    (hDisj : ∀ k, Disjoint (I₁ k ×ˢ J₁ k) (I₂ k ×ˢ J₂ k))
    {i : Fin m} {k : Fin p} {j : Fin n} (h₂ : (i, j) ∈ I₂ k ×ˢ J₂ k) :
    genTwoObjVideoTensor X α₁ α₂ I₁ J₁ I₂ J₂ i k j = α₂ := by
  rw [genTwoObjVideoTensor_apply X α₁ α₂ hDisj]
  simp [Finset.disjoint_right.mp (hDisj k) h₂, h₂]

/-- Outside both object supports `I₁ k ×ˢ J₁ k` and `I₂ k ×ˢ J₂ k`, `genTwoObjVideoTensor`
retains the background intensity `X i j`. -/
theorem genTwoObjVideoTensor_apply_of_notMem (X : Matrix (Fin m) (Fin n) ℝ) (α₁ α₂ : ℝ)
    {I₁ I₂ : Fin p → Finset (Fin m)} {J₁ J₂ : Fin p → Finset (Fin n)}
    {i : Fin m} {k : Fin p} {j : Fin n}
    (h₁ : (i, j) ∉ I₁ k ×ˢ J₁ k) (h₂ : (i, j) ∉ I₂ k ×ˢ J₂ k) :
    genTwoObjVideoTensor X α₁ α₂ I₁ J₁ I₂ J₂ i k j = X i j := by
  rw [genTwoObjVideoTensor_eq_bg_add_fg_add_fg]
  simp only [Pi.add_apply, genBgTensor_apply, genFgTensor_apply_ite]; simp [h₁, h₂]

end TwoObjectRank3

/-! ### Subsection 5.2: SS-SVD frontal-slice low-rank structure and concrete witness -/

section SSSVDConnection

variable {m p n : ℕ}

/-- Column `j` of the `k`-th frontal matrix of a single-pixel row-`i₀` traversal video tensor
equals the background column `fun i ↦ X i k` when `k ∉ J j`, and equals
`(fun i ↦ X i k) + (-X i₀ k + α) • Pi.single i₀ 1` when `k ∈ J j`. -/
theorem col_frontalMat_genVideoTensor_singleRow (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (i₀ : Fin m) (J : Fin p → Finset (Fin n)) (k : Fin n) (j : Fin p) :
    (frontalMat (genVideoTensor X α (fun _ ↦ {i₀}) J) k).col j =
      if k ∈ J j then (fun i ↦ X i k) + (-X i₀ k + α) • Pi.single i₀ (1 : ℝ)
      else fun i ↦ X i k := by
  ext i
  simp only [Matrix.col_apply, frontalMat_apply, genVideoTensor_apply, Finset.mem_singleton]
  by_cases hk : k ∈ J j
  · by_cases hi : i = i₀
    · subst hi; simp [hk]
    · simp [hk, hi]
  · simp [hk]

/-- When the object does not occupy column `k` at frame `j` (`k ∉ J j`), column `j` of frontal
slice `k` is the unperturbed background column `fun i ↦ X i k`. -/
theorem col_frontalMat_genVideoTensor_singleRow_of_notMem (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (i₀ : Fin m) {J : Fin p → Finset (Fin n)} {k : Fin n} {j : Fin p} (hk : k ∉ J j) :
    (frontalMat (genVideoTensor X α (fun _ ↦ {i₀}) J) k).col j = fun i ↦ X i k := by
  rw [col_frontalMat_genVideoTensor_singleRow]; simp [hk]

/-- When the single-pixel object occupies `(i₀, k)` at frame `j` (`k ∈ J j`), column `j` of
frontal slice `k` equals `(fun i ↦ X i k) + (-X i₀ k + α) • Pi.single i₀ 1`. -/
theorem col_frontalMat_genVideoTensor_singleRow_of_mem (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (i₀ : Fin m) {J : Fin p → Finset (Fin n)} {k : Fin n} {j : Fin p} (hk : k ∈ J j) :
    (frontalMat (genVideoTensor X α (fun _ ↦ {i₀}) J) k).col j =
      (fun i ↦ X i k) + (-X i₀ k + α) • Pi.single i₀ (1 : ℝ) := by
  rw [col_frontalMat_genVideoTensor_singleRow]; simp [hk]

/-- Every frontal slice of the single-pixel row-`i₀` traversal video tensor has matrix rank at
most `2`, factoring through an `m × 2` basis matrix with columns `fun i ↦ X i k` and
`Pi.single i₀ 1`. -/
theorem rank_frontalMat_genVideoTensor_singleRow_le_two (X : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (i₀ : Fin m) (J : Fin p → Finset (Fin n)) (k : Fin n) :
    (frontalMat (genVideoTensor X α (fun _ ↦ {i₀}) J) k).rank ≤ 2 := by
  let e : Fin m → ℝ := Pi.single i₀ (1 : ℝ)
  let W : Matrix (Fin m) (Fin 2) ℝ := Matrix.of fun i t ↦ if t = 0 then X i k else e i
  let V : Matrix (Fin 2) (Fin p) ℝ :=
    Matrix.of fun t j ↦ if t = 0 then 1 else if k ∈ J j then -X i₀ k + α else 0
  have hWV : frontalMat (genVideoTensor X α (fun _ ↦ {i₀}) J) k = W * V := by
    ext i j; rw [frontalMat_apply, genVideoTensor_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [W, V, e, Matrix.of_apply, Finset.mem_singleton]
    by_cases hk : k ∈ J j
    · by_cases hi : i = i₀
      · subst hi; simp [hk]
      · simp [hk, hi]
    · simp [hk]
  rw [hWV]; exact (Matrix.rank_mul_le_left W V).trans (Matrix.rank_le_width W)

/-- Whenever no frame places the single-pixel object in column `k` (`∀ j, k ∉ J j`), the
background column `fun i ↦ X i k` is nonzero, and `0 < p`, frontal slice `k` has exact matrix
rank `1`. -/
theorem rank_frontalMat_genVideoTensor_singleRow_eq_one {X : Matrix (Fin m) (Fin n) ℝ} (α : ℝ)
    (i₀ : Fin m) {J : Fin p → Finset (Fin n)} {k : Fin n}
    (hJ : ∀ j, k ∉ J j) (hX : (fun i ↦ X i k) ≠ 0) (hp : 0 < p) :
    (frontalMat (genVideoTensor X α (fun _ ↦ {i₀}) J) k).rank = 1 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have hrange : Set.range (frontalMat (genVideoTensor X α (fun _ ↦ {i₀}) J) k).col =
      {fun i ↦ X i k} := by
    ext v; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ col_frontalMat_genVideoTensor_singleRow_of_notMem X α i₀ (hJ j),
      fun hv ↦ ⟨⟨0, hp⟩,
        (col_frontalMat_genVideoTensor_singleRow_of_notMem X α i₀ (hJ ⟨0, hp⟩)).trans hv.symm⟩⟩
  rw [hrange, finrank_span_singleton hX]

/-- Whenever column `k` is unoccluded in at least one frame `j₀` (`k ∉ J j₀`), occluded in at
least one frame `j₁` (`k ∈ J j₁`), `α ≠ X i₀ k`, and the background column has a nonzero entry
outside row `i₀`, frontal slice `k` has exact matrix rank `2`. -/
theorem rank_frontalMat_genVideoTensor_singleRow_eq_two {X : Matrix (Fin m) (Fin n) ℝ} {α : ℝ}
    {i₀ : Fin m} {J : Fin p → Finset (Fin n)} {k : Fin n}
    {j₀ j₁ : Fin p} (hj₀ : k ∉ J j₀) (hj₁ : k ∈ J j₁) (hα : α ≠ X i₀ k)
    {i₁ : Fin m} (hi₁ : i₁ ≠ i₀) (hXi₁ : X i₁ k ≠ 0) :
    (frontalMat (genVideoTensor X α (fun _ ↦ {i₀}) J) k).rank = 2 := by
  let u : Fin m → ℝ := fun i ↦ X i k
  let e : Fin m → ℝ := Pi.single i₀ (1 : ℝ)
  let M := frontalMat (genVideoTensor X α (fun _ ↦ {i₀}) J) k
  have hle : M.rank ≤ 2 := rank_frontalMat_genVideoTensor_singleRow_le_two X α i₀ J k
  have hu_mem : u ∈ Submodule.span ℝ (Set.range M.col) :=
    Submodule.subset_span ⟨j₀, col_frontalMat_genVideoTensor_singleRow_of_notMem X α i₀ hj₀⟩
  have hsum_mem : u + (-X i₀ k + α) • e ∈ Submodule.span ℝ (Set.range M.col) :=
    Submodule.subset_span ⟨j₁, col_frontalMat_genVideoTensor_singleRow_of_mem X α i₀ hj₁⟩
  have hcoef : -X i₀ k + α ≠ 0 := fun h0 ↦ hα (by linarith)
  have he_mem : e ∈ Submodule.span ℝ (Set.range M.col) := by
    have hsmul : (-X i₀ k + α) • e ∈ Submodule.span ℝ (Set.range M.col) := by
      simpa using sub_mem hsum_mem hu_mem
    simpa [smul_smul, inv_mul_cancel₀ hcoef] using
      Submodule.smul_mem (Submodule.span ℝ (Set.range M.col)) (-X i₀ k + α)⁻¹ hsmul
  have hlin : LinearIndependent ℝ ![u, e] := by
    rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
    have hc_i₁ := congr_fun hc i₁
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, u, e, Pi.single_eq_of_ne hi₁, mul_zero, add_zero] at hc_i₁
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hc_i₁).resolve_right hXi₁
    have hc_i₀ := congr_fun hc i₀
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, hc0, zero_mul, zero_add, e, Pi.single_eq_same, mul_one] at hc_i₀
    intro t; fin_cases t <;> assumption
  have hge : 2 ≤ M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hsub : Submodule.span ℝ (Set.range ![u, e]) ≤ Submodule.span ℝ (Set.range M.col) :=
      Submodule.span_le.mpr fun _ ⟨t, ht⟩ ↦ ht ▸ by fin_cases t <;> assumption
    calc
      2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range ![u, e])) :=
          (finrank_span_eq_card hlin).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range M.col)) := Submodule.finrank_mono hsub
  change M.rank = 2; omega

/-- Whenever column `k` is unoccluded in at least one frame `j₀` (`k ∉ J j₀`) and the background
column `fun i ↦ X i k` is nonzero, the rank of frontal slice `k` is either `1` or `2`. -/
theorem rank_frontalMat_genVideoTensor_singleRow_eq_one_or_two
    {X : Matrix (Fin m) (Fin n) ℝ} (α : ℝ) (i₀ : Fin m)
    {J : Fin p → Finset (Fin n)} {k : Fin n} {j₀ : Fin p} (hj₀ : k ∉ J j₀)
    (hX : (fun i ↦ X i k) ≠ 0) :
    (frontalMat (genVideoTensor X α (fun _ ↦ {i₀}) J) k).rank = 1 ∨
      (frontalMat (genVideoTensor X α (fun _ ↦ {i₀}) J) k).rank = 2 := by
  let M := frontalMat (genVideoTensor X α (fun _ ↦ {i₀}) J) k
  have hle : M.rank ≤ 2 := rank_frontalMat_genVideoTensor_singleRow_le_two X α i₀ J k
  have hge : 1 ≤ M.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have hsub : Submodule.span ℝ ({fun i ↦ X i k} : Set (Fin m → ℝ)) ≤
        Submodule.span ℝ (Set.range M.col) := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span
        ⟨j₀, col_frontalMat_genVideoTensor_singleRow_of_notMem X α i₀ hj₀⟩
    calc
      1 = Module.finrank ℝ (Submodule.span ℝ ({fun i ↦ X i k} : Set (Fin m → ℝ))) :=
          (finrank_span_singleton hX).symm
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range M.col)) := Submodule.finrank_mono hsub
  change M.rank = 1 ∨ M.rank = 2; omega

/-- Alternating `2 × 2 × 2` cube product identity satisfied by every tensor of BM-rank at most `1`
over a commutative semiring. -/
private theorem bmp_cube_even_eq_odd {R : Type*} [CommSemiring R] {T : Tensor3 m p n R}
    (hT : bmRank T ≤ 1) (i₀ i₁ : Fin m) (j₀ j₁ : Fin p) (k₀ k₁ : Fin n) :
    T i₀ j₀ k₀ * T i₀ j₁ k₁ * T i₁ j₀ k₁ * T i₁ j₁ k₀ =
      T i₀ j₀ k₁ * T i₀ j₁ k₀ * T i₁ j₀ k₀ * T i₁ j₁ k₁ := by
  obtain ⟨A, B, C, rfl⟩ := bmRank_le_iff.mp hT
  simp only [bmp_apply, Fin.sum_univ_one]; ring

/-- Concrete `3 × 3 × 3` single-pixel row-traversal video tensor in which an object of intensity
`2` traverses row `0` from column `0` to column `2` across `3` frames over an all-ones background
`onesMat 3 3 ℝ`. -/
def singlePixelRowWitness : Tensor3 3 3 3 ℝ :=
  genVideoTensor (onesMat 3 3 ℝ) 2 (fun _ ↦ {0}) (fun j ↦ {j})
theorem singlePixelRowWitness_def :
    singlePixelRowWitness = genVideoTensor (onesMat 3 3 ℝ) 2 (fun _ ↦ {0}) (fun j ↦ {j}) := rfl

/-- The concrete `3 × 3 × 3` single-pixel row-traversal witness has exact BM-rank `2`. -/
theorem bmRank_singlePixelRowWitness : bmRank singlePixelRowWitness = 2 := by
  have hle : bmRank singlePixelRowWitness ≤ 2 := by
    rw [singlePixelRowWitness_def]; exact bmRank_genVideoTensor_le_two _ _ _ _
  have hnot1 : ¬ bmRank singlePixelRowWitness ≤ 1 := by
    intro h1
    have hcube := bmp_cube_even_eq_odd h1 0 1 0 1 0 1
    simp only [singlePixelRowWitness_def, genVideoTensor_apply, onesMat_apply,
      Finset.mem_singleton] at hcube
    norm_num at hcube
  omega

/-- Every frontal slice `k : Fin 3` of `singlePixelRowWitness` has exact matrix rank `2`. -/
theorem rank_frontalMat_singlePixelRowWitness (k : Fin 3) :
    (frontalMat singlePixelRowWitness k).rank = 2 := by
  rw [singlePixelRowWitness_def]
  refine rank_frontalMat_genVideoTensor_singleRow_eq_two (j₀ := k + 1) (j₁ := k) (i₁ := 1)
    (by simp only [Finset.mem_singleton]; fin_cases k <;> decide)
    (by simp) (by simp) (by decide) (by simp)

end SSSVDConnection

end Papers.arxiv_2306_09201
