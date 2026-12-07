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

public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2306_09201.BMAlgebra

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Matrix-to-BMD Connections, Slicewise SVD, and DMD/CP/t-SVD Bridges

This module formalizes the matrix-to-tensor Bhattacharya–Mesner decomposition (BMD) factorizations,
orientation-invariant BM-rank upper bounds, spatiotemporal slice-based singular value decomposition
(SS-SVD / slicewise SVD), dynamic mode decomposition (DMD) mode projection and BMP reconstruction,
canonical polyadic (CP) rank bridges in both directions, and comparison with the identity-transform
truncated $\star_M$ tensor SVD from Sections 3–4 and Supplement Sections 3–4 of Fan Tian, Misha E.
Kilmer, Eric Miller, and Abani Patra, *Tensor BM-Decomposition for Compression and Analysis of
Video Data* (`arXiv:2306.09201v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09201.lateralUnfold`, `Papers.arxiv_2306_09201.matrix2bmdA`,
  `Papers.arxiv_2306_09201.matrix2bmdC`, `Papers.arxiv_2306_09201.eq_bmp_matrix2bmd`,
  `Papers.arxiv_2306_09201.bmRank_le_min_rank_lateralUnfold`,
  `Papers.arxiv_2306_09201.exists_bmRank_one_lt_rank_lateralUnfold`: column-wise lateral-slice
  matrix unfolding, Frobenius norm isometry, conversion of `U * Vᵀ` matrix factorizations to BMDs,
  orientation-invariant unfolding rank upper bound on `bmRank`, and converse separation witness.
- `Papers.arxiv_2306_09201.slice2bmdA`, `Papers.arxiv_2306_09201.slice2bmdC`,
  `Papers.arxiv_2306_09201.eq_bmp_slice2bmd`, `Papers.arxiv_2306_09201.maxFrontalRank`,
  `Papers.arxiv_2306_09201.maxHorizontalRank`, `Papers.arxiv_2306_09201.maxLateralRank`,
  `Papers.arxiv_2306_09201.bmRank_le_min_maxSliceRank`: independent frontal-slice matrix
  factorizations as a BMD and unconditional bound of `bmRank` by the minimum of the three maximum
  slice ranks across all `n + m + p` slices.
- `Papers.arxiv_2306_09201.slicewiseW`, `Papers.arxiv_2306_09201.slicewiseV`,
  `Papers.arxiv_2306_09201.slicewiseSVDApprox`, `Papers.arxiv_2306_09201.ssSvdBg`,
  `Papers.arxiv_2306_09201.ssSvdFg`,
  `Papers.arxiv_2306_09201.slicewiseW_mul_transpose_slicewiseV`,
  `Papers.arxiv_2306_09201.frobNorm3_sub_slicewiseSVDApprox_sq`,
  `Papers.arxiv_2306_09201.frobNorm3_sub_slicewiseSVDApprox_le_of_rank_le`: spatiotemporal
  slicewise truncated SVD factors, equivalence with `Matrix.truncatedSVD`, BMP representation,
  exact squared Frobenius tail singular-value error, and slicewise Eckart–Young optimality.
- `Papers.arxiv_2306_09201.dmdModeMatrix`, `Papers.arxiv_2306_09201.dmdReconTensor`,
  `Papers.arxiv_2306_09201.dmdFactorA`, `Papers.arxiv_2306_09201.dmdFactorC`,
  `Papers.arxiv_2306_09201.dmdBgTensor`, `Papers.arxiv_2306_09201.dmdFgTensor`,
  `Papers.arxiv_2306_09201.mul_conjTranspose_dmdModeMatrix`,
  `Papers.arxiv_2306_09201.dmdModeMatrix_eq_mul_diagonal`,
  `Papers.arxiv_2306_09201.exists_dmdModeMatrix_ne_mul_diagonal`,
  `Papers.arxiv_2306_09201.dmdReconTensor_eq_bmp`,
  `Papers.arxiv_2306_09201.dmdBgTensor_add_dmdFgTensor`: complex DMD mode matrix, projected and
  exact left-singular eigenmode expansions, exact-DMD column-space counterexample, BMP
  reformulation, and background/foreground partition.
- `Papers.arxiv_2306_09201.tensor3ToCoord`,
  `Papers.arxiv_2306_09201.bmOuter_eq_sum_svd_hadamard`,
  `Papers.arxiv_2306_09201.cpRank_bmOuter_le_mul_rank`,
  `Papers.arxiv_2306_09201.bmRank_le_min_rank_of_cp`,
  `Papers.arxiv_2306_09201.frobNorm3_sub_slicewiseSVDApprox_le_lateralUnfold`,
  `Papers.arxiv_2306_09201.exists_frobNorm3_sub_slicewiseSVDApprox_lt`: compact-SVD Hadamard
  outer-product expansion of `bmOuter` with unit-bounded factor two-norms, `Matrix.cpRank` upper
  bound, CP-to-BMD factor-rank bound over arbitrary fields, and Frobenius error dominance (with
  strict separation witness) of slicewise SVD over truncated SVD of the lateral unfolding.

## Source correspondence

- `bmp_paper.tex`, lines 277–300 (Section 3.1, Theorem `\label{thm:matrix2bmd}`, Corollary 3.2):
  matrix unfolding to BMD, orientation-invariant unfolding rank bound, and converse non-equivalence.
- `bmp_paper.tex`, lines 301–326 (Section 3.2, Theorem `\label{thm:slice2bmd}`, Corollary 3.4):
  slice-wise matrix decomposition to BMD and minimum-of-max-slice-rank upper bound.
- `video_surveillance.tex`, lines 18–41 (Section 4.2, Eqs. `\label{eq:sssvd}`–`\label{eq:ssvd_bg}`,
  Theorem `\label{th:slicewise}`): SS-SVD / slicewise SVD, BMD form, and Frobenius tail error.
- `Supplement.tex`, lines 116–197 (Supplement Section 3, Eqs. `\label{eq:dmd_mode_matrix}`): DMD
  mode matrix,
  BMP representation, background/foreground splitting, and left-singular vector expansion.
- `Supplement.tex`, lines 199–263 (Supplement Sections 4.1–4.2): Hadamard compact-SVD CP expansion
  of `bmOuter`, CP factor-rank upper bound on `bmRank`, and $\star_M$ ($M = I$) Frobenius bound.

## Formalization Notes

- `Supplement.tex`, lines 125–128 and 176–187 (Supplement Section 3 / Appendix C, Eqs.
  `\label{eq:dmd_mode_matrix}` `(C.1)` and `\label{eq:dmd_bg_sum}` `(C.7)`): for the DMD mode
  matrix `Φ = X₂ V Σ⁻¹ W` (generalizing the real-transpose formulation over `ℂ` via `Uᴴ, Vᴴ`), the
  projected identity `U Uᴴ Φ = U W Λ` (`mul_conjTranspose_dmdModeMatrix`) holds unconditionally,
  whereas the unprojected equality `Φ = U W Λ` requires the shifted snapshot matrix `X₂` to lie in
  `range(U)` (`U * Uᴴ * X₂ = X₂`, formalized in `dmdModeMatrix_eq_mul_diagonal`,
  `dmdModeMatrix_apply_eq_sum`, and `dmdModeMatrix_eq_mul_diagonal_of_conjTranspose_mul_self`). When
  `X₂` has a component orthogonal to `range(U)`, `Φ ≠ U W Λ` even on real-entry data
  (`exists_dmdModeMatrix_ne_mul_diagonal`). The BMP reformulation of DMD (`dmdReconTensor_eq_bmp`
  and `dmdBgTensor_add_dmdFgTensor`) holds unconditionally for every `Φ`. See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2306_09201

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Euclidean and rank-factorization helpers -/

section PrivateHelpers

private theorem frob_sq_matrix {a b : ℕ} {𝕜 : Type*} [RCLike 𝕜] (M : Matrix (Fin a) (Fin b) 𝕜) :
    ‖M‖ ^ 2 = ∑ i : Fin a, ∑ j : Fin b, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two]

private theorem toEuclideanLin_apply_ofLp {a b : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin a) (Fin b) 𝕜) (x : EuclideanSpace 𝕜 (Fin b)) (i : Fin a) :
    (M.toEuclideanLin x).ofLp i = ∑ j : Fin b, M i j * x.ofLp j := rfl

private theorem finrank_eucl_fin {𝕜 : Type*} [RCLike 𝕜] (d : ℕ) :
    Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin d)) = d := by
  rw [finrank_euclideanSpace, Fintype.card_fin]

private theorem inner_real_ofLp {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin d, x.ofLp i * y.ofLp i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem sum_tensor3_apply {ι : Type*} {m p n : ℕ} {R : Type*} [AddCommMonoid R]
    (s : Finset ι) (f : ι → Tensor3 m p n R) (i : Fin m) (j : Fin p) (k : Fin n) :
    (∑ x ∈ s, f x) i j k = ∑ x ∈ s, f x i j k := by simp only [Finset.sum_apply]

private theorem smul_tensor3_apply {m p n : ℕ} {R : Type*} [Mul R]
    (c : R) (X : Tensor3 m p n R) (i : Fin m) (j : Fin p) (k : Fin n) :
    (c • X) i j k = c * X i j k := rfl

end PrivateHelpers

/-! ### Section 3.1: Matrix-based decomposition and unfolding rank bounds -/

section MatrixBasedDecomposition

variable {m p n ℓ : ℕ} {R S : Type*}

/-- Column-wise lateral-slice unfolding of an `m × p × n` tensor `X` into an `(m * n) × p` matrix
whose `j`-th column is `vecMat (lateralMat X j)`. -/
def lateralUnfold (X : Tensor3 m p n R) : Matrix (Fin (m * n)) (Fin p) R :=
  Matrix.of fun s j ↦ vecMat (lateralMat X j) s
theorem lateralUnfold_def (X : Tensor3 m p n R) :
    lateralUnfold X = Matrix.of fun s j ↦ vecMat (lateralMat X j) s := rfl
@[simp, grind =] theorem lateralUnfold_apply (X : Tensor3 m p n R) (s : Fin (m * n)) (j : Fin p) :
    lateralUnfold X s j = vecMat (lateralMat X j) s := rfl

/-- Evaluating `lateralUnfold X` at column-major spatial index `(i, k)` and column `j` recovers
`X i j k`. -/
theorem lateralUnfold_colMajorEquiv (X : Tensor3 m p n R) (i : Fin m) (k : Fin n)
    (j : Fin p) : lateralUnfold X (colMajorEquiv m n (i, k)) j = X i j k := by
  rw [lateralUnfold_apply, vecMat_colMajorEquiv, lateralMat_apply]

/-- Reshaping the `j`-th column of `lateralUnfold X` recovers the `j`-th lateral matrix slice. -/
theorem reshapeMat_lateralUnfold_col (X : Tensor3 m p n R) (j : Fin p) :
    reshapeMat m n (fun s ↦ lateralUnfold X s j) = lateralMat X j := by
  simp_rw [lateralUnfold_apply]; exact reshapeMat_vecMat (lateralMat X j)

@[simp] theorem lateralUnfold_zero [Zero R] : lateralUnfold (0 : Tensor3 m p n R) = 0 := by
  ext s j; rw [lateralUnfold_apply, lateralMat_zero, vecMat_zero]; rfl
theorem lateralUnfold_add [Add R] (X Y : Tensor3 m p n R) :
    lateralUnfold (X + Y) = lateralUnfold X + lateralUnfold Y := by
  ext s j; rw [lateralUnfold_apply, lateralMat_add, vecMat_add]; rfl
theorem lateralUnfold_sub [Sub R] (X Y : Tensor3 m p n R) :
    lateralUnfold (X - Y) = lateralUnfold X - lateralUnfold Y := by
  ext s j; rw [lateralUnfold_apply, lateralMat_sub, vecMat_sub]; rfl
theorem lateralUnfold_smul [SMul S R] (c : S) (X : Tensor3 m p n R) :
    lateralUnfold (c • X) = c • lateralUnfold X := by
  ext s j; rw [lateralUnfold_apply, lateralMat_smul, vecMat_smul]; rfl

/-- Squared Frobenius norm isometry for `lateralUnfold`: `‖lateralUnfold X‖ ^ 2 = frobNormSq3 X`. -/
theorem norm_lateralUnfold_sq {𝕜 : Type*} [RCLike 𝕜] (X : Tensor3 m p n 𝕜) :
    ‖lateralUnfold X‖ ^ 2 = frobNormSq3 X := by
  rw [frob_sq_matrix, Finset.sum_comm, frobNormSq3_eq_sum_lateralMat]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [lateralUnfold_apply]
  rw [← norm_vecMat_sq (lateralMat X j), EuclideanSpace.norm_sq_eq]

/-- Frobenius norm isometry for `lateralUnfold`: `‖lateralUnfold X‖ = frobNorm3 X`. -/
@[simp] theorem norm_lateralUnfold {𝕜 : Type*} [RCLike 𝕜] (X : Tensor3 m p n 𝕜) :
    ‖lateralUnfold X‖ = frobNorm3 X := by
  rw [frobNorm3_def, ← norm_lateralUnfold_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Left BMD factor tensor associated to an `(m * n) × ℓ` factor matrix `U`, whose `t`-th lateral
slice is `reshapeMat m n (fun s ↦ U s t)`. -/
def matrix2bmdA (U : Matrix (Fin (m * n)) (Fin ℓ) R) : Tensor3 m ℓ n R :=
  fun i t k ↦ reshapeMat m n (fun s ↦ U s t) i k
theorem matrix2bmdA_def (U : Matrix (Fin (m * n)) (Fin ℓ) R) :
    matrix2bmdA (m := m) (n := n) U = fun i t k ↦ reshapeMat m n (fun s ↦ U s t) i k := rfl
@[simp, grind =] theorem matrix2bmdA_apply (U : Matrix (Fin (m * n)) (Fin ℓ) R) (i : Fin m)
    (t : Fin ℓ) (k : Fin n) :
    matrix2bmdA (m := m) (n := n) U i t k = U (colMajorEquiv m n (i, k)) t := rfl

/-- The `t`-th lateral matrix slice of `matrix2bmdA U` is `reshapeMat m n (fun s ↦ U s t)`. -/
@[simp] theorem lateralMat_matrix2bmdA (U : Matrix (Fin (m * n)) (Fin ℓ) R) (t : Fin ℓ) :
    lateralMat (matrix2bmdA (m := m) (n := n) U) t = reshapeMat m n (fun s ↦ U s t) := by
  ext i k; simp

/-- Right BMD factor tensor associated to a `p × ℓ` factor matrix `V`, whose frontal slices are all
equal to `Vᵀ`. -/
def matrix2bmdC (V : Matrix (Fin p) (Fin ℓ) R) : Tensor3 ℓ p n R := fun t j _ ↦ Vᵀ t j
theorem matrix2bmdC_def (V : Matrix (Fin p) (Fin ℓ) R) :
    matrix2bmdC (n := n) V = fun t j _ ↦ Vᵀ t j := rfl
@[simp, grind =] theorem matrix2bmdC_apply (V : Matrix (Fin p) (Fin ℓ) R) (t : Fin ℓ) (j : Fin p)
    (k : Fin n) : matrix2bmdC (n := n) V t j k = V j t := rfl

/-- Every frontal matrix slice of `matrix2bmdC V` equals `Vᵀ`. -/
@[simp] theorem frontalMat_matrix2bmdC (V : Matrix (Fin p) (Fin ℓ) R) (k : Fin n) :
    frontalMat (matrix2bmdC (n := n) V) k = Vᵀ := by ext t j; simp

/-- Lateral unfolding of the BMD `(matrix2bmdA U, ones3 m p ℓ R, matrix2bmdC V)` equals `U * Vᵀ`. -/
theorem lateralUnfold_bmp_matrix2bmd [Semiring R] (U : Matrix (Fin (m * n)) (Fin ℓ) R)
    (V : Matrix (Fin p) (Fin ℓ) R) :
    lateralUnfold (bmp (matrix2bmdA U) (ones3 m p ℓ R) (matrix2bmdC V)) = U * Vᵀ := by
  ext s j; obtain ⟨⟨i, k⟩, rfl⟩ := (colMajorEquiv m n).surjective s; simp [Matrix.mul_apply]

/-- Matrix-to-BMD conversion: if `lateralUnfold X = U * Vᵀ` with `U : (m * n) × ℓ` and `V : p × ℓ`,
then `X = bmp (matrix2bmdA U) (ones3 m p ℓ R) (matrix2bmdC V)`. -/
theorem eq_bmp_matrix2bmd [Semiring R] {X : Tensor3 m p n R} {U : Matrix (Fin (m * n)) (Fin ℓ) R}
    {V : Matrix (Fin p) (Fin ℓ) R} (hUV : lateralUnfold X = U * Vᵀ) :
    X = bmp (matrix2bmdA U) (ones3 m p ℓ R) (matrix2bmdC V) := by
  ext i j k; rw [← lateralUnfold_colMajorEquiv X i k j, hUV]; simp [Matrix.mul_apply]

/-- Any rank-`ℓ` matrix factorization `lateralUnfold X = U * Vᵀ` bounds `bmRank X ≤ ℓ`. -/
theorem bmRank_le_of_lateralUnfold_eq_mul_transpose [Semiring R] {X : Tensor3 m p n R}
    {U : Matrix (Fin (m * n)) (Fin ℓ) R} {V : Matrix (Fin p) (Fin ℓ) R}
    (hUV : lateralUnfold X = U * Vᵀ) : bmRank X ≤ ℓ := by
  rw [eq_bmp_matrix2bmd hUV]; exact bmRank_bmp_le _ _ _

/-- Every matrix `M : Matrix (Fin a) (Fin b) K` over a field `K` admits an exact rank-revealing
factorization `M = U * Vᵀ` of inner dimension `M.rank`. -/
theorem exists_eq_mul_transpose_rank {a b : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin a) (Fin b) K) :
    ∃ (U : Matrix (Fin a) (Fin M.rank) K) (V : Matrix (Fin b) (Fin M.rank) K), M = U * Vᵀ := by
  let S : Submodule K (Fin a → K) := LinearMap.range M.mulVecLin
  have hfin : Module.finrank K S = M.rank := rfl
  let eb : Module.Basis (Fin M.rank) K S := Module.finBasisOfFinrankEq K S hfin
  let colMem (j : Fin b) : S := ⟨M.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  let U : Matrix (Fin a) (Fin M.rank) K := Matrix.of fun i t ↦ (eb t : Fin a → K) i
  let V : Matrix (Fin b) (Fin M.rank) K := Matrix.of fun j t ↦ eb.repr (colMem j) t
  refine ⟨U, V, ?_⟩
  ext i j
  have hcol : (colMem j : Fin a → K) i = M i j := by
    change (M *ᵥ Pi.single j 1) i = M i j; simp [Matrix.mulVec_single]
  have hrepr := congr_fun (congrArg Subtype.val (eb.sum_repr (colMem j))) i
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hcol] at hrepr
  rw [← hrepr, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Over a field `K`, every matrix `M` with `M.rank ≤ ℓ` factors as `U * Vᵀ` of inner width `ℓ`. -/
theorem exists_eq_mul_transpose_of_rank_le {a b ℓ : ℕ} {K : Type*} [Field K]
    {M : Matrix (Fin a) (Fin b) K} (h : M.rank ≤ ℓ) :
    ∃ (U : Matrix (Fin a) (Fin ℓ) K) (V : Matrix (Fin b) (Fin ℓ) K), M = U * Vᵀ := by
  obtain ⟨U₀, V₀, hM⟩ := exists_eq_mul_transpose_rank M
  let U : Matrix (Fin a) (Fin ℓ) K :=
    Matrix.of fun i t ↦ if ht : t.val < M.rank then U₀ i ⟨t.val, ht⟩ else 0
  let V : Matrix (Fin b) (Fin ℓ) K :=
    Matrix.of fun j t ↦ if ht : t.val < M.rank then V₀ j ⟨t.val, ht⟩ else 0
  refine ⟨U, V, hM.trans ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE h)))]
  · rw [Finset.sum_image fun _ _ _ _ hxy ↦ Fin.castLE_injective h hxy]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [U, V, t.isLt]
  · intro t _ hnot
    have hge : ¬ t.val < M.rank := fun hlt ↦
      hnot (Finset.mem_image.mpr ⟨⟨t.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [U, V, hge]

/-- Over a field `K`, `bmRank X` is bounded above by the matrix rank of `lateralUnfold X`. -/
theorem bmRank_le_rank_lateralUnfold {K : Type*} [Field K] (X : Tensor3 m p n K) :
    bmRank X ≤ (lateralUnfold X).rank := by
  obtain ⟨U, V, hUV⟩ := exists_eq_mul_transpose_rank (lateralUnfold X)
  exact bmRank_le_of_lateralUnfold_eq_mul_transpose hUV

/-- Orientation-invariant unfolding upper bound: over any field `K`, `bmRank X` is bounded above by
the minimum matrix rank among the lateral unfoldings of `X`, `transpose3 X`, and `transpose3Sq X`.
-/
theorem bmRank_le_min_rank_lateralUnfold {K : Type*} [Field K] (X : Tensor3 m p n K) :
    bmRank X ≤
      min (lateralUnfold X).rank
        (min (lateralUnfold (transpose3 X)).rank (lateralUnfold (transpose3Sq X)).rank) := by
  refine le_min (bmRank_le_rank_lateralUnfold X) (le_min ?_ ?_)
  · simpa only [bmRank_transpose3] using bmRank_le_rank_lateralUnfold (transpose3 X)
  · simpa only [bmRank_transpose3Sq] using bmRank_le_rank_lateralUnfold (transpose3Sq X)

private def diagTensorFinTwo : Tensor3 2 2 2 ℝ := fun i j k ↦ if i = j ∧ j = k then 1 else 0

private theorem frontalMat_diagTensorFinTwo_eq (k : Fin 2) :
    frontalMat diagTensorFinTwo k =
      (Matrix.of fun i (_ : Fin 1) ↦ if i = k then (1 : ℝ) else 0) *
        (Matrix.of fun j (_ : Fin 1) ↦ if j = k then (1 : ℝ) else 0)ᵀ := by
  ext i j
  rw [frontalMat_apply, Matrix.mul_apply, Fin.sum_univ_one]
  change (if i = j ∧ j = k then (1 : ℝ) else 0) =
    (if i = k then 1 else 0) * (if j = k then 1 else 0)
  by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk]

private theorem rank_frontalMat_diagTensorFinTwo_le (k : Fin 2) :
    (frontalMat diagTensorFinTwo k).rank ≤ 1 := by
  let L : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = k then 1 else 0
  let R : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = k then 1 else 0
  have hLR : frontalMat diagTensorFinTwo k = L * Rᵀ := frontalMat_diagTensorFinTwo_eq k
  rw [hLR]; exact (Matrix.rank_mul_le_left L Rᵀ).trans (by simpa using L.rank_le_card_width)

private theorem bmRank_diagTensorFinTwo : bmRank diagTensorFinTwo = 1 := by
  let A : Tensor3 2 1 2 ℝ := fun i _ k ↦ if i = k then 1 else 0
  let C : Tensor3 1 2 2 ℝ := fun _ j k ↦ if j = k then 1 else 0
  have hbmp : diagTensorFinTwo = bmp A (ones3 2 2 1 ℝ) C := by
    ext i j k; rw [bmp_apply, Fin.sum_univ_one, ones3_apply, mul_one]
    change (if i = j ∧ j = k then (1 : ℝ) else 0) =
      (if i = k then 1 else 0) * (if j = k then 1 else 0)
    by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk]
  have hle : bmRank diagTensorFinTwo ≤ 1 := hbmp ▸ bmRank_bmp_le A (ones3 2 2 1 ℝ) C
  have hne : bmRank diagTensorFinTwo ≠ 0 := by
    intro h0
    have h000 : diagTensorFinTwo 0 0 0 = 0 :=
      congr_fun (congr_fun (congr_fun (bmRank_eq_zero_iff.mp h0) 0) 0) 0
    norm_num [diagTensorFinTwo] at h000
  omega

private theorem rank_lateralUnfold_diagTensorFinTwo :
    (lateralUnfold diagTensorFinTwo).rank = 2 := by
  let P : Matrix (Fin 2) (Fin (2 * 2)) ℝ :=
    Matrix.of fun i s ↦ if s = colMajorEquiv 2 2 (i, i) then 1 else 0
  have hPM : P * lateralUnfold diagTensorFinTwo = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (colMajorEquiv 2 2 (i, i))]
    · rw [lateralUnfold_colMajorEquiv]
      by_cases hij : i = j <;> simp [P, diagTensorFinTwo, Matrix.one_apply, hij]
    · intro s _ hs; simp [P, hs]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hge : 2 ≤ (lateralUnfold diagTensorFinTwo).rank :=
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
      _ = (P * lateralUnfold diagTensorFinTwo).rank := by rw [hPM]
      _ ≤ (lateralUnfold diagTensorFinTwo).rank :=
          Matrix.rank_mul_le_right P (lateralUnfold diagTensorFinTwo)
  have hle : (lateralUnfold diagTensorFinTwo).rank ≤ 2 := by
    simpa using (lateralUnfold diagTensorFinTwo).rank_le_card_width
  omega

/-- Converse separation witness: there exists a `2 × 2 × 2` real tensor of BM-rank `1` whose lateral
matrix unfolding has rank `2`. -/
theorem exists_bmRank_one_lt_rank_lateralUnfold :
    ∃ X : Tensor3 2 2 2 ℝ, bmRank X = 1 ∧ (lateralUnfold X).rank = 2 :=
  ⟨diagTensorFinTwo, bmRank_diagTensorFinTwo, rank_lateralUnfold_diagTensorFinTwo⟩

end MatrixBasedDecomposition

/-! ### Section 3.2: Slice-wise decomposition and slice-rank bounds -/

section SlicewiseDecomposition

variable {m p n ℓ : ℕ} {R : Type*}

/-- Left BMD factor tensor constructed from frontal-slice factor matrices
`W : Fin n → Matrix (Fin m) (Fin ℓ) R` by setting the `k`-th frontal slice to `W k`. -/
def slice2bmdA (W : Fin n → Matrix (Fin m) (Fin ℓ) R) : Tensor3 m ℓ n R := fun i t k ↦ W k i t
theorem slice2bmdA_def (W : Fin n → Matrix (Fin m) (Fin ℓ) R) :
    slice2bmdA W = fun i t k ↦ W k i t := rfl
@[simp, grind =] theorem slice2bmdA_apply (W : Fin n → Matrix (Fin m) (Fin ℓ) R) (i : Fin m)
    (t : Fin ℓ) (k : Fin n) : slice2bmdA W i t k = W k i t := rfl

/-- The `k`-th frontal matrix slice of `slice2bmdA W` is `W k`. -/
@[simp] theorem frontalMat_slice2bmdA (W : Fin n → Matrix (Fin m) (Fin ℓ) R) (k : Fin n) :
    frontalMat (slice2bmdA W) k = W k := by ext i t; simp

/-- Right BMD factor tensor constructed from frontal-slice factor matrices
`V : Fin n → Matrix (Fin p) (Fin ℓ) R` by setting the `k`-th frontal slice to `(V k)ᵀ`. -/
def slice2bmdC (V : Fin n → Matrix (Fin p) (Fin ℓ) R) : Tensor3 ℓ p n R := fun t j k ↦ (V k)ᵀ t j
theorem slice2bmdC_def (V : Fin n → Matrix (Fin p) (Fin ℓ) R) :
    slice2bmdC V = fun t j k ↦ (V k)ᵀ t j := rfl
@[simp, grind =] theorem slice2bmdC_apply (V : Fin n → Matrix (Fin p) (Fin ℓ) R) (t : Fin ℓ)
    (j : Fin p) (k : Fin n) : slice2bmdC V t j k = V k j t := rfl

/-- The `k`-th frontal matrix slice of `slice2bmdC V` is `(V k)ᵀ`. -/
@[simp] theorem frontalMat_slice2bmdC (V : Fin n → Matrix (Fin p) (Fin ℓ) R) (k : Fin n) :
    frontalMat (slice2bmdC V) k = (V k)ᵀ := by ext t j; simp

/-- The `k`-th frontal slice of `bmp (slice2bmdA W) (ones3 m p ℓ R) (slice2bmdC V)` equals
`W k * (V k)ᵀ`. -/
@[simp] theorem frontalMat_bmp_slice2bmd [Semiring R] (W : Fin n → Matrix (Fin m) (Fin ℓ) R)
    (V : Fin n → Matrix (Fin p) (Fin ℓ) R) (k : Fin n) :
    frontalMat (bmp (slice2bmdA W) (ones3 m p ℓ R) (slice2bmdC V)) k = W k * (V k)ᵀ := by
  ext i j; simp [Matrix.mul_apply]

/-- Slice-wise decomposition to BMD: if every frontal slice factors as
`frontalMat X k = W k * (V k)ᵀ` of inner width `ℓ`, then
`X = bmp (slice2bmdA W) (ones3 m p ℓ R) (slice2bmdC V)`. -/
theorem eq_bmp_slice2bmd [Semiring R] {X : Tensor3 m p n R}
    {W : Fin n → Matrix (Fin m) (Fin ℓ) R} {V : Fin n → Matrix (Fin p) (Fin ℓ) R}
    (hWV : ∀ k : Fin n, frontalMat X k = W k * (V k)ᵀ) :
    X = bmp (slice2bmdA W) (ones3 m p ℓ R) (slice2bmdC V) := by
  ext i j k
  rw [← frontalMat_apply X k i j, hWV k, ← frontalMat_bmp_slice2bmd W V k, frontalMat_apply]

/-- If every frontal slice of `X` factors as `W k * (V k)ᵀ` of inner width `ℓ`, then
`bmRank X ≤ ℓ`. -/
theorem bmRank_le_of_frontalMat_eq_mul_transpose [Semiring R] {X : Tensor3 m p n R}
    {W : Fin n → Matrix (Fin m) (Fin ℓ) R} {V : Fin n → Matrix (Fin p) (Fin ℓ) R}
    (hWV : ∀ k : Fin n, frontalMat X k = W k * (V k)ᵀ) : bmRank X ≤ ℓ := by
  rw [eq_bmp_slice2bmd hWV]; exact bmRank_bmp_le _ _ _

/-- Maximum matrix rank across all `n` frontal slices of `X`. -/
noncomputable def maxFrontalRank [CommRing R] (X : Tensor3 m p n R) : ℕ :=
  Finset.univ.sup fun k ↦ (frontalMat X k).rank
theorem maxFrontalRank_def [CommRing R] (X : Tensor3 m p n R) :
    maxFrontalRank X = Finset.univ.sup fun k ↦ (frontalMat X k).rank := rfl

/-- Maximum matrix rank across all `m` horizontal slices of `X`. -/
noncomputable def maxHorizontalRank [CommRing R] (X : Tensor3 m p n R) : ℕ :=
  Finset.univ.sup fun i ↦ (horizontalMat X i).rank
theorem maxHorizontalRank_def [CommRing R] (X : Tensor3 m p n R) :
    maxHorizontalRank X = Finset.univ.sup fun i ↦ (horizontalMat X i).rank := rfl

/-- Maximum matrix rank across all `p` lateral slices of `X`. -/
noncomputable def maxLateralRank [CommRing R] (X : Tensor3 m p n R) : ℕ :=
  Finset.univ.sup fun j ↦ (lateralMat X j).rank
theorem maxLateralRank_def [CommRing R] (X : Tensor3 m p n R) :
    maxLateralRank X = Finset.univ.sup fun j ↦ (lateralMat X j).rank := rfl

/-- `maxFrontalRank (transpose3 X)` coincides with `maxHorizontalRank X`. -/
@[simp] theorem maxFrontalRank_transpose3 [CommRing R] (X : Tensor3 m p n R) :
    maxFrontalRank (transpose3 X) = maxHorizontalRank X := by
  simp [maxFrontalRank_def, maxHorizontalRank_def]

/-- Over a field `K`, `maxFrontalRank (transpose3Sq X)` coincides with `maxLateralRank X`. -/
@[simp] theorem maxFrontalRank_transpose3Sq {K : Type*} [Field K] (X : Tensor3 m p n K) :
    maxFrontalRank (transpose3Sq X) = maxLateralRank X := by
  simp [maxFrontalRank_def, maxLateralRank_def]

/-- Over a field `K`, `bmRank X` is bounded above by the maximum frontal-slice rank
`maxFrontalRank X`. -/
theorem bmRank_le_maxFrontalRank {K : Type*} [Field K] (X : Tensor3 m p n K) :
    bmRank X ≤ maxFrontalRank X := by
  have hle : ∀ k : Fin n, (frontalMat X k).rank ≤ maxFrontalRank X := fun k ↦
    Finset.le_sup (f := fun k' ↦ (frontalMat X k').rank) (Finset.mem_univ k)
  choose W V hWV using fun k : Fin n ↦ exists_eq_mul_transpose_of_rank_le (hle k)
  exact bmRank_le_of_frontalMat_eq_mul_transpose hWV

/-- Unconditional slice-rank upper bound: over any field `K`, `bmRank X` cannot exceed the smallest
of the maximum slicewise ranks across all frontal, horizontal, and lateral matrix slices of `X`. -/
theorem bmRank_le_min_maxSliceRank {K : Type*} [Field K] (X : Tensor3 m p n K) :
    bmRank X ≤ min (maxFrontalRank X) (min (maxHorizontalRank X) (maxLateralRank X)) := by
  refine le_min (bmRank_le_maxFrontalRank X) (le_min ?_ ?_)
  · simpa only [bmRank_transpose3, maxFrontalRank_transpose3] using
      bmRank_le_maxFrontalRank (transpose3 X)
  · simpa only [bmRank_transpose3Sq, maxFrontalRank_transpose3Sq] using
      bmRank_le_maxFrontalRank (transpose3Sq X)

end SlicewiseDecomposition

/-! ### Section 4.2: Spatiotemporal slice-based SVD (SS-SVD) -/

section SlicewiseSVD

variable {m p n : ℕ}

/-- Left `m × ℓ` singular factor `W^{(k)}` of the `k`-th frontal slice of `X`, whose `t`-th column
is `σ_t^{(k)} • u_t^{(k)}` when `t < p` and `0` when `p ≤ t`. -/
noncomputable def slicewiseW (X : Tensor3 m p n ℝ) (ℓ : ℕ) (k : Fin n) :
    Matrix (Fin m) (Fin ℓ) ℝ :=
  let L := (frontalMat X k).toEuclideanLin
  Matrix.of fun i t ↦
    if ht : t.val < p then
      L.singularValues t.val *
        (L.leftSingularVector ⟨t.val, by simpa [finrank_euclideanSpace] using ht⟩).ofLp i
    else 0
theorem slicewiseW_def (X : Tensor3 m p n ℝ) (ℓ : ℕ) (k : Fin n) :
    slicewiseW X ℓ k =
      let L := (frontalMat X k).toEuclideanLin
      Matrix.of fun i t ↦
        if ht : t.val < p then
          L.singularValues t.val *
            (L.leftSingularVector ⟨t.val, by simpa [finrank_euclideanSpace] using ht⟩).ofLp i
        else 0 := rfl
@[simp, grind =] theorem slicewiseW_apply (X : Tensor3 m p n ℝ) (ℓ : ℕ) (k : Fin n) (i : Fin m)
    (t : Fin ℓ) :
    slicewiseW X ℓ k i t =
      if ht : t.val < p then
        (frontalMat X k).toEuclideanLin.singularValues t.val *
          ((frontalMat X k).toEuclideanLin.leftSingularVector
            ⟨t.val, by simpa [finrank_euclideanSpace] using ht⟩).ofLp i
      else 0 := rfl

/-- Right `p × ℓ` singular factor `V^{(k)}` of the `k`-th frontal slice of `X`, whose `t`-th column
is the right singular vector `v_t^{(k)}` when `t < p` and `0` when `p ≤ t`. -/
noncomputable def slicewiseV (X : Tensor3 m p n ℝ) (ℓ : ℕ) (k : Fin n) :
    Matrix (Fin p) (Fin ℓ) ℝ :=
  let L := (frontalMat X k).toEuclideanLin
  Matrix.of fun j t ↦
    if ht : t.val < p then
      (L.rightSingularBasis ⟨t.val, by simpa [finrank_euclideanSpace] using ht⟩).ofLp j
    else 0
theorem slicewiseV_def (X : Tensor3 m p n ℝ) (ℓ : ℕ) (k : Fin n) :
    slicewiseV X ℓ k =
      let L := (frontalMat X k).toEuclideanLin
      Matrix.of fun j t ↦
        if ht : t.val < p then
          (L.rightSingularBasis ⟨t.val, by simpa [finrank_euclideanSpace] using ht⟩).ofLp j
        else 0 := rfl
@[simp, grind =] theorem slicewiseV_apply (X : Tensor3 m p n ℝ) (ℓ : ℕ) (k : Fin n) (j : Fin p)
    (t : Fin ℓ) :
    slicewiseV X ℓ k j t =
      if ht : t.val < p then
        ((frontalMat X k).toEuclideanLin.rightSingularBasis
          ⟨t.val, by simpa [finrank_euclideanSpace] using ht⟩).ofLp j
      else 0 := rfl

/-- Rank-`ℓ` spatiotemporal slicewise SVD approximation of `X`, whose `k`-th frontal slice is
`slicewiseW X ℓ k * (slicewiseV X ℓ k)ᵀ`. -/
noncomputable def slicewiseSVDApprox (X : Tensor3 m p n ℝ) (ℓ : ℕ) : Tensor3 m p n ℝ :=
  fun i j k ↦ (slicewiseW X ℓ k * (slicewiseV X ℓ k)ᵀ) i j
theorem slicewiseSVDApprox_def (X : Tensor3 m p n ℝ) (ℓ : ℕ) :
    slicewiseSVDApprox X ℓ = fun i j k ↦ (slicewiseW X ℓ k * (slicewiseV X ℓ k)ᵀ) i j := rfl
@[simp, grind =] theorem slicewiseSVDApprox_apply (X : Tensor3 m p n ℝ) (ℓ : ℕ) (i : Fin m)
    (j : Fin p) (k : Fin n) :
    slicewiseSVDApprox X ℓ i j k = (slicewiseW X ℓ k * (slicewiseV X ℓ k)ᵀ) i j := rfl

/-- The `k`-th frontal slice of `slicewiseSVDApprox X ℓ` is
`slicewiseW X ℓ k * (slicewiseV X ℓ k)ᵀ`. -/
@[simp] theorem frontalMat_slicewiseSVDApprox (X : Tensor3 m p n ℝ) (ℓ : ℕ) (k : Fin n) :
    frontalMat (slicewiseSVDApprox X ℓ) k = slicewiseW X ℓ k * (slicewiseV X ℓ k)ᵀ := by
  ext i j; simp

/-- Rank-`1` spatiotemporal slice-based SVD background tensor `ssSvdBg X := slicewiseSVDApprox X 1`.
-/
noncomputable def ssSvdBg (X : Tensor3 m p n ℝ) : Tensor3 m p n ℝ := slicewiseSVDApprox X 1
theorem ssSvdBg_def (X : Tensor3 m p n ℝ) : ssSvdBg X = slicewiseSVDApprox X 1 := rfl

/-- Spatiotemporal slice-based SVD foreground residual `ssSvdFg X := X - ssSvdBg X`. -/
noncomputable def ssSvdFg (X : Tensor3 m p n ℝ) : Tensor3 m p n ℝ := X - ssSvdBg X
theorem ssSvdFg_def (X : Tensor3 m p n ℝ) : ssSvdFg X = X - ssSvdBg X := rfl

/-- Exact background/foreground additive recovery `ssSvdBg X + ssSvdFg X = X`. -/
@[simp] theorem ssSvdBg_add_ssSvdFg (X : Tensor3 m p n ℝ) : ssSvdBg X + ssSvdFg X = X :=
  add_sub_cancel _ _

/-- For every frontal slice `k` and truncation rank `ℓ`, the matrix product
`slicewiseW X ℓ k * (slicewiseV X ℓ k)ᵀ` equals `(frontalMat X k).truncatedSVD ℓ`. -/
theorem slicewiseW_mul_transpose_slicewiseV (X : Tensor3 m p n ℝ) (ℓ : ℕ) (k : Fin n) :
    slicewiseW X ℓ k * (slicewiseV X ℓ k)ᵀ = (frontalMat X k).truncatedSVD ℓ := by
  let M := frontalMat X k
  let L := M.toEuclideanLin
  let v := L.rightSingularBasis
  let V := v.spanIndices {idx | (idx : ℕ) < ℓ}
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.truncatedSVD_def, Matrix.toEuclideanLin.apply_symm_apply]
  refine v.toBasis.ext fun r ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis]
  have hrp : r.val < p := r.isLt.trans_eq (finrank_eucl_fin p)
  have hcoeff (t : Fin ℓ) :
      ∑ j : Fin p, slicewiseV X ℓ k j t * (v r).ofLp j = if t.val = r.val then 1 else 0 := by
    by_cases ht : t.val < p
    · let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p))) :=
        ⟨t.val, by simpa [finrank_euclideanSpace] using ht⟩
      have hsum : ∑ j : Fin p, slicewiseV X ℓ k j t * (v r).ofLp j = ⟪v idx, v r⟫_ℝ := by
        rw [inner_real_ofLp]; exact Finset.sum_congr rfl fun j _ ↦ by simp [ht, idx, v, L, M]
      rw [hsum, orthonormal_iff_ite.mp v.orthonormal idx r]; simp [idx, Fin.ext_iff]
    · have hne : t.val ≠ r.val := fun heq ↦ ht (heq ▸ hrp); simp [ht, hne]
  have hrhs :
      ((frontalMat X k).toEuclideanLin ∘ₗ (V.starProjection : _ →ₗ[ℝ] _)) (v r) =
        if r.val < ℓ then L (v r) else 0 := by
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    by_cases hr : r.val < ℓ
    · have hmem : r ∈ {idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p))) | (idx : ℕ) < ℓ} :=
        hr
      rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hmem),
        ite_eq_left_iff.mpr fun hnot ↦ absurd hr hnot]
    · have hmem :
          r ∈ {idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p))) | ¬ (idx : ℕ) < ℓ} := hr
      have horth : v r ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hmem
      rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero,
        ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hr]
  change (slicewiseW X ℓ k * (slicewiseV X ℓ k)ᵀ).toEuclideanLin (v r) =
    ((frontalMat X k).toEuclideanLin ∘ₗ (V.starProjection : _ →ₗ[ℝ] _)) (v r)
  rw [hrhs]
  ext i
  rw [toEuclideanLin_apply_ofLp]
  have hlhs :
      (∑ j : Fin p, (slicewiseW X ℓ k * (slicewiseV X ℓ k)ᵀ) i j * (v r).ofLp j) =
        ∑ t : Fin ℓ, slicewiseW X ℓ k i t * (if t.val = r.val then 1 else 0) := by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← hcoeff t, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hlhs]
  by_cases hr : r.val < ℓ
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hr hnot, Finset.sum_eq_single ⟨r.val, hr⟩]
    · have hr_idx : (⟨r.val, by simpa [finrank_euclideanSpace] using hrp⟩ :
          Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin p)))) = r := Fin.ext rfl
      have happly := congrArg (fun y : EuclideanSpace ℝ (Fin m) ↦ y.ofLp i)
        (L.apply_rightSingularBasis r)
      simp only [WithLp.ofLp_smul, Pi.smul_apply, RCLike.ofReal_real_eq_id, id_eq,
        smul_eq_mul] at happly
      simp only [↓reduceIte, mul_one, slicewiseW_apply, hrp, ↓reduceDIte, hr_idx, v, L, M]
        at happly ⊢
      exact happly.symm
    · intro t _ htr; have hne : t.val ≠ r.val := fun heq ↦ htr (Fin.ext heq); simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hr]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hne : t.val ≠ r.val := fun heq ↦ hr (heq ▸ t.isLt); simp [hne]

/-- Every frontal slice of `slicewiseSVDApprox X ℓ` equals `(frontalMat X k).truncatedSVD ℓ`. -/
theorem frontalMat_slicewiseSVDApprox_eq_truncatedSVD (X : Tensor3 m p n ℝ) (ℓ : ℕ) (k : Fin n) :
    frontalMat (slicewiseSVDApprox X ℓ) k = (frontalMat X k).truncatedSVD ℓ := by
  rw [frontalMat_slicewiseSVDApprox, slicewiseW_mul_transpose_slicewiseV]

/-- Exact BMP representation of the rank-`ℓ` spatiotemporal slicewise SVD approximation. -/
theorem slicewiseSVDApprox_eq_bmp (X : Tensor3 m p n ℝ) (ℓ : ℕ) :
    slicewiseSVDApprox X ℓ =
      bmp (slice2bmdA (slicewiseW X ℓ)) (ones3 m p ℓ ℝ) (slice2bmdC (slicewiseV X ℓ)) :=
  eq_bmp_slice2bmd (frontalMat_slicewiseSVDApprox X ℓ)

/-- The spatiotemporal slicewise SVD approximation `slicewiseSVDApprox X ℓ` has BM-rank at most `ℓ`.
-/
theorem bmRank_slicewiseSVDApprox_le (X : Tensor3 m p n ℝ) (ℓ : ℕ) :
    bmRank (slicewiseSVDApprox X ℓ) ≤ ℓ := by
  rw [slicewiseSVDApprox_eq_bmp]; exact bmRank_bmp_le _ _ _

/-- The SS-SVD background tensor `ssSvdBg X` has BM-rank at most `1`. -/
theorem bmRank_ssSvdBg_le_one (X : Tensor3 m p n ℝ) : bmRank (ssSvdBg X) ≤ 1 :=
  bmRank_slicewiseSVDApprox_le X 1

/-- Squared Frobenius approximation error of `slicewiseSVDApprox X ℓ` summed over singular indices
`i : Fin (min p m)` with `ℓ ≤ i`. -/
theorem frobNorm3_sub_slicewiseSVDApprox_sq_fin (X : Tensor3 m p n ℝ) (ℓ : ℕ) :
    frobNorm3 (X - slicewiseSVDApprox X ℓ) ^ 2 =
      ∑ k : Fin n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin (min p m) ↦ ℓ ≤ (i : ℕ)),
          ((frontalMat X k).toEuclideanLin.singularValues i) ^ 2 := by
  rw [frobNorm3_sq, frobNormSq3_eq_sum_frontalMat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [frontalMat_sub, frontalMat_slicewiseSVDApprox_eq_truncatedSVD,
    Matrix.frobenius_norm_sub_truncatedSVD_sq]
  have hcard : min (Fintype.card (Fin p)) (Fintype.card (Fin m)) = min p m := by simp
  let e := finCongr hcard
  refine Finset.sum_bij (fun j _ ↦ e j) (fun j hj ↦ by simpa [e] using hj)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun i hi ↦ ⟨e.symm i, by simpa [e] using hi, e.apply_symm_apply i⟩) (fun _ _ ↦ rfl)

/-- Squared Frobenius approximation error of `slicewiseSVDApprox X ℓ` summed over active tail
singular indices `Finset.Ico ℓ (frontalMat X k).rank` of each frontal slice. -/
theorem frobNorm3_sub_slicewiseSVDApprox_sq (X : Tensor3 m p n ℝ) (ℓ : ℕ) :
    frobNorm3 (X - slicewiseSVDApprox X ℓ) ^ 2 =
      ∑ k : Fin n,
        ∑ i ∈ Finset.Ico ℓ (frontalMat X k).rank,
          ((frontalMat X k).toEuclideanLin.singularValues i) ^ 2 := by
  rw [frobNorm3_sub_slicewiseSVDApprox_sq_fin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let A := frontalMat X k
  let L := A.toEuclideanLin
  have hrank_le : A.rank ≤ min p m :=
    le_min (by simpa using A.rank_le_card_width) (by simpa using A.rank_le_card_height)
  have hrange : Module.finrank ℝ (LinearMap.range L) = A.rank :=
    A.rank_eq_finrank_range_toEuclideanLin.symm
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ (j : ℕ)) ?_ (fun _ _ _ _ _ _ h ↦ Fin.ext h) ?_
    (fun _ _ _ ↦ rfl)
  · intro j hj hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine Finset.mem_Ico.mpr ⟨hj, lt_of_not_ge fun hge ↦ hne ?_⟩
    have hz : L.singularValues j = 0 :=
      L.singularValues_eq_zero_iff_le_finrank_range.mpr (hrange ▸ hge)
    rw [hz, zero_pow two_ne_zero]
  · intro i hi hne
    rw [Finset.mem_Ico] at hi
    exact ⟨⟨i, hi.2.trans_le hrank_le⟩, by simp [hi.1], hne, rfl⟩

/-- Slicewise Mirsky–Eckart–Young squared Frobenius optimality: `slicewiseSVDApprox X ℓ` minimizes
`frobNorm3 (X - Y) ^ 2` among all tensors `Y` whose frontal slices have matrix rank at most `ℓ`. -/
theorem frobNorm3_sub_slicewiseSVDApprox_sq_le_of_rank_le (X : Tensor3 m p n ℝ)
    {Y : Tensor3 m p n ℝ} {ℓ : ℕ} (hY : ∀ k : Fin n, (frontalMat Y k).rank ≤ ℓ) :
    frobNorm3 (X - slicewiseSVDApprox X ℓ) ^ 2 ≤ frobNorm3 (X - Y) ^ 2 := by
  rw [frobNorm3_sq, frobNorm3_sq, frobNormSq3_eq_sum_frontalMat, frobNormSq3_eq_sum_frontalMat]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [frontalMat_sub, frontalMat_sub, frontalMat_slicewiseSVDApprox_eq_truncatedSVD,
    Matrix.frobenius_norm_sub_truncatedSVD_sq]
  exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (frontalMat X k) (hY k)

/-- Slicewise Mirsky–Eckart–Young Frobenius optimality: `slicewiseSVDApprox X ℓ` minimizes
`frobNorm3 (X - Y)` among all tensors `Y` whose frontal slices have matrix rank at most `ℓ`. -/
theorem frobNorm3_sub_slicewiseSVDApprox_le_of_rank_le (X : Tensor3 m p n ℝ)
    {Y : Tensor3 m p n ℝ} {ℓ : ℕ} (hY : ∀ k : Fin n, (frontalMat Y k).rank ≤ ℓ) :
    frobNorm3 (X - slicewiseSVDApprox X ℓ) ≤ frobNorm3 (X - Y) :=
  (sq_le_sq₀ (frobNorm3_nonneg _) (frobNorm3_nonneg _)).mp
    (frobNorm3_sub_slicewiseSVDApprox_sq_le_of_rank_le X hY)

end SlicewiseSVD

/-! ### Supplement Section 3: From DMD to tensor BMP -/

section DMDToBMP

variable {r q m p n ℓ : ℕ}

/-- Exact Dynamic Mode Decomposition (DMD) mode matrix
`Φ = X₂ * V * SigmaMat⁻¹ * W : Matrix (Fin r) (Fin ℓ) ℂ`. -/
noncomputable def dmdModeMatrix (X₂ : Matrix (Fin r) (Fin q) ℂ) (V : Matrix (Fin q) (Fin ℓ) ℂ)
    (SigmaMat W : Matrix (Fin ℓ) (Fin ℓ) ℂ) : Matrix (Fin r) (Fin ℓ) ℂ :=
  X₂ * V * SigmaMat⁻¹ * W
theorem dmdModeMatrix_def (X₂ : Matrix (Fin r) (Fin q) ℂ) (V : Matrix (Fin q) (Fin ℓ) ℂ)
    (SigmaMat W : Matrix (Fin ℓ) (Fin ℓ) ℂ) :
    dmdModeMatrix X₂ V SigmaMat W = X₂ * V * SigmaMat⁻¹ * W := rfl

/-- Projected DMD eigenmode identity: if the reduced operator `Uᴴ * X₂ * V * SigmaMat⁻¹` satisfies
`(Uᴴ * X₂ * V * SigmaMat⁻¹) * W = W * Matrix.diagonal lam`, then projecting `dmdModeMatrix` onto
`U * Uᴴ` yields `U * W * Matrix.diagonal lam`. -/
theorem mul_conjTranspose_dmdModeMatrix {U : Matrix (Fin r) (Fin ℓ) ℂ}
    {X₂ : Matrix (Fin r) (Fin q) ℂ} {V : Matrix (Fin q) (Fin ℓ) ℂ}
    {SigmaMat W : Matrix (Fin ℓ) (Fin ℓ) ℂ} {lam : Fin ℓ → ℂ}
    (hEig : (Uᴴ * X₂ * V * SigmaMat⁻¹) * W = W * Matrix.diagonal lam) :
    U * Uᴴ * dmdModeMatrix X₂ V SigmaMat W = U * W * Matrix.diagonal lam := by
  calc U * Uᴴ * dmdModeMatrix X₂ V SigmaMat W
      = U * ((Uᴴ * X₂ * V * SigmaMat⁻¹) * W) := by
          rw [dmdModeMatrix_def]; simp only [Matrix.mul_assoc]
    _ = U * (W * Matrix.diagonal lam) := by rw [hEig]
    _ = U * W * Matrix.diagonal lam := (Matrix.mul_assoc U W _).symm

/-- Exact DMD mode expansion when `U * Uᴴ * X₂ = X₂` (columns of `X₂` lie in the range of the
orthogonal projector `U * Uᴴ`): `dmdModeMatrix X₂ V SigmaMat W = U * W * Matrix.diagonal lam`. -/
theorem dmdModeMatrix_eq_mul_diagonal {U : Matrix (Fin r) (Fin ℓ) ℂ}
    {X₂ : Matrix (Fin r) (Fin q) ℂ} {V : Matrix (Fin q) (Fin ℓ) ℂ}
    {SigmaMat W : Matrix (Fin ℓ) (Fin ℓ) ℂ} {lam : Fin ℓ → ℂ}
    (hProj : U * Uᴴ * X₂ = X₂)
    (hEig : (Uᴴ * X₂ * V * SigmaMat⁻¹) * W = W * Matrix.diagonal lam) :
    dmdModeMatrix X₂ V SigmaMat W = U * W * Matrix.diagonal lam := by
  have hX₂ : U * Uᴴ * dmdModeMatrix X₂ V SigmaMat W = dmdModeMatrix X₂ V SigmaMat W := by
    calc U * Uᴴ * dmdModeMatrix X₂ V SigmaMat W
        = ((U * Uᴴ * X₂) * V * SigmaMat⁻¹) * W := by
            rw [dmdModeMatrix_def]; simp only [Matrix.mul_assoc]
      _ = dmdModeMatrix X₂ V SigmaMat W := by rw [hProj, dmdModeMatrix_def]
  rw [← hX₂, mul_conjTranspose_dmdModeMatrix hEig]

/-- Entrywise expansion of the `j`-th DMD mode as a weighted linear combination of the left-singular
columns of `U`: `(dmdModeMatrix X₂ V SigmaMat W) i j = ∑ s, lam j * U i s * W s j`. -/
theorem dmdModeMatrix_apply_eq_sum {U : Matrix (Fin r) (Fin ℓ) ℂ}
    {X₂ : Matrix (Fin r) (Fin q) ℂ} {V : Matrix (Fin q) (Fin ℓ) ℂ}
    {SigmaMat W : Matrix (Fin ℓ) (Fin ℓ) ℂ} {lam : Fin ℓ → ℂ}
    (hProj : U * Uᴴ * X₂ = X₂)
    (hEig : (Uᴴ * X₂ * V * SigmaMat⁻¹) * W = W * Matrix.diagonal lam)
    (i : Fin r) (j : Fin ℓ) :
    dmdModeMatrix X₂ V SigmaMat W i j = ∑ s : Fin ℓ, lam j * U i s * W s j := by
  rw [dmdModeMatrix_eq_mul_diagonal hProj hEig, Matrix.mul_diagonal, Matrix.mul_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- If `U` has orthonormal columns (`Uᴴ * U = 1`) and `X₂ = U * C` lies in the column space of `U`,
then `dmdModeMatrix X₂ V SigmaMat W = U * W * Matrix.diagonal lam`. -/
theorem dmdModeMatrix_eq_mul_diagonal_of_conjTranspose_mul_self {U : Matrix (Fin r) (Fin ℓ) ℂ}
    {X₂ : Matrix (Fin r) (Fin q) ℂ} {V : Matrix (Fin q) (Fin ℓ) ℂ}
    {SigmaMat W : Matrix (Fin ℓ) (Fin ℓ) ℂ} {lam : Fin ℓ → ℂ}
    (hU : Uᴴ * U = 1) (hCol : ∃ C : Matrix (Fin ℓ) (Fin q) ℂ, X₂ = U * C)
    (hEig : (Uᴴ * X₂ * V * SigmaMat⁻¹) * W = W * Matrix.diagonal lam) :
    dmdModeMatrix X₂ V SigmaMat W = U * W * Matrix.diagonal lam := by
  obtain ⟨C, hC⟩ := hCol
  refine dmdModeMatrix_eq_mul_diagonal ?_ hEig
  rw [hC, Matrix.mul_assoc U Uᴴ, ← Matrix.mul_assoc Uᴴ U C, hU, Matrix.one_mul]

/-- Explicit `2 × 1` complex snapshot counterexample (`ℓ = 1`) showing that without the column-space
hypothesis `U * Uᴴ * X₂ = X₂`, a rank-`1` compact SVD `X₁ = U * SigmaMat * Vᴴ ≠ 0` (`Uᴴ * U = 1`,
`Vᴴ * V = 1`, `IsUnit SigmaMat`) and eigenbasis `(Uᴴ * X₂ * V * SigmaMat⁻¹) * W = W * diagonal lam`
can satisfy `dmdModeMatrix X₂ V SigmaMat W ≠ U * W * Matrix.diagonal lam`. -/
theorem exists_dmdModeMatrix_ne_mul_diagonal :
    ∃ (U : Matrix (Fin 2) (Fin 1) ℂ) (X₂ : Matrix (Fin 2) (Fin 1) ℂ)
      (V SigmaMat W : Matrix (Fin 1) (Fin 1) ℂ) (lam : Fin 1 → ℂ),
      U * SigmaMat * Vᴴ ≠ 0 ∧ X₂ ≠ 0 ∧ Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      IsUnit SigmaMat ∧ IsUnit W ∧
      (Uᴴ * X₂ * V * SigmaMat⁻¹) * W = W * Matrix.diagonal lam ∧
      dmdModeMatrix X₂ V SigmaMat W ≠ U * W * Matrix.diagonal lam := by
  let U : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let X₂ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  refine ⟨U, X₂, 1, 1, 1, fun _ ↦ 1, ?_, ?_, ?_, ?_, isUnit_one, isUnit_one, ?_, ?_⟩
  · intro h0; have h := congrFun (congrFun h0 0) 0; simp [U, Matrix.mul_apply] at h
  · intro h0; have h := congrFun (congrFun h0 0) 0; simp [X₂] at h
  · ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [U, Matrix.mul_apply]
  · ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  · ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [U, X₂, Matrix.mul_apply]
  · intro heq; have h := congrFun (congrFun heq 1) 0
    rw [dmdModeMatrix_def] at h; simp [U, X₂, Matrix.mul_apply] at h

/-- Complex third-order DMD video reconstruction tensor of dimensions `m × p × n`, whose `j`-th
lateral slice reshapes `s ↦ ∑ t : Fin ℓ, b t * Φ s t * lam t ^ (j : ℕ)`. -/
def dmdReconTensor (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ)
    (b lam : Fin ℓ → ℂ) : Tensor3 m p n ℂ :=
  fun i j k ↦ reshapeMat m n (fun s ↦ ∑ t : Fin ℓ, b t * Φ s t * lam t ^ (j : ℕ)) i k
theorem dmdReconTensor_def (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ)
    (b lam : Fin ℓ → ℂ) :
    dmdReconTensor m p n Φ b lam =
      fun (i : Fin m) (j : Fin p) (k : Fin n) ↦
        reshapeMat m n (fun s ↦ ∑ t : Fin ℓ, b t * Φ s t * lam t ^ (j : ℕ)) i k := rfl
@[simp, grind =] theorem dmdReconTensor_apply (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ)
    (b lam : Fin ℓ → ℂ) (i : Fin m) (j : Fin p) (k : Fin n) :
    dmdReconTensor m p n Φ b lam i j k =
      ∑ t : Fin ℓ, b t * Φ (colMajorEquiv m n (i, k)) t * lam t ^ (j : ℕ) := rfl

/-- The `j`-th lateral slice of `dmdReconTensor` equals the reshaped `j`-th DMD frame vector. -/
@[simp] theorem lateralMat_dmdReconTensor (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ)
    (b lam : Fin ℓ → ℂ) (j : Fin p) :
    lateralMat (dmdReconTensor m p n Φ b lam) j =
      reshapeMat m n (fun s ↦ ∑ t : Fin ℓ, b t * Φ s t * lam t ^ (j : ℕ)) := by ext i k; simp

/-- Vectorizing the `j`-th lateral slice of `dmdReconTensor` recovers the DMD frame sum
`s ↦ ∑ t, b t * Φ s t * lam t ^ j`. -/
theorem vecMat_lateralMat_dmdReconTensor (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ)
    (b lam : Fin ℓ → ℂ) (j : Fin p) :
    vecMat (lateralMat (dmdReconTensor m p n Φ b lam) j) =
      fun s ↦ ∑ t : Fin ℓ, b t * Φ s t * lam t ^ (j : ℕ) := by
  rw [lateralMat_dmdReconTensor, vecMat_reshapeMat]

/-- Left `m × ℓ × n` DMD mode factor tensor `A`, whose `t`-th lateral slice reshapes the
amplitude-scaled mode `b t • Φ_{:, t}`. -/
def dmdFactorA (m n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ) (b : Fin ℓ → ℂ) :
    Tensor3 m ℓ n ℂ :=
  fun i t k ↦ reshapeMat m n (fun s ↦ b t * Φ s t) i k
theorem dmdFactorA_def (m n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ) (b : Fin ℓ → ℂ) :
    dmdFactorA m n Φ b = fun i t k ↦ reshapeMat m n (fun s ↦ b t * Φ s t) i k := rfl
@[simp, grind =] theorem dmdFactorA_apply (m n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ)
    (b : Fin ℓ → ℂ) (i : Fin m) (t : Fin ℓ) (k : Fin n) :
    dmdFactorA m n Φ b i t k = b t * Φ (colMajorEquiv m n (i, k)) t := rfl

/-- The `t`-th lateral slice of `dmdFactorA m n Φ b` is `reshapeMat m n (fun s ↦ b t * Φ s t)`. -/
@[simp] theorem lateralMat_dmdFactorA (m n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ)
    (b : Fin ℓ → ℂ) (t : Fin ℓ) :
    lateralMat (dmdFactorA m n Φ b) t = reshapeMat m n (fun s ↦ b t * Φ s t) := by ext i k; simp

/-- Right `ℓ × p × n` DMD temporal eigenvalue factor tensor `C` with entries
`C_{t, j, k} = lam t ^ (j : ℕ)`. -/
def dmdFactorC (p n : ℕ) (lam : Fin ℓ → ℂ) : Tensor3 ℓ p n ℂ := fun t j _ ↦ lam t ^ (j : ℕ)
theorem dmdFactorC_def (p n : ℕ) (lam : Fin ℓ → ℂ) :
    dmdFactorC p n lam = fun (t : Fin ℓ) (j : Fin p) (_ : Fin n) ↦ lam t ^ (j : ℕ) := rfl
@[simp, grind =] theorem dmdFactorC_apply (p n : ℕ) (lam : Fin ℓ → ℂ) (t : Fin ℓ) (j : Fin p)
    (k : Fin n) : dmdFactorC p n lam t j k = lam t ^ (j : ℕ) := rfl

/-- Exact equivalence between the `ℓ`-mode DMD tensor reconstruction and the BM-product
`bmp (dmdFactorA m n Φ b) (ones3 m p ℓ ℂ) (dmdFactorC p n lam)`. -/
theorem dmdReconTensor_eq_bmp (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ)
    (b lam : Fin ℓ → ℂ) :
    dmdReconTensor m p n Φ b lam =
      bmp (dmdFactorA m n Φ b) (ones3 m p ℓ ℂ) (dmdFactorC p n lam) := by ext i j k; simp

/-- Every `ℓ`-mode DMD tensor reconstruction has BM-rank at most `ℓ`. -/
theorem bmRank_dmdReconTensor_le (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ)
    (b lam : Fin ℓ → ℂ) : bmRank (dmdReconTensor m p n Φ b lam) ≤ ℓ := by
  rw [dmdReconTensor_eq_bmp]; exact bmRank_bmp_le _ _ _

/-- DMD background tensor summed over a selected stationary/near-zero-frequency mode index subset
`S : Finset (Fin ℓ)`. -/
def dmdBgTensor (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ) (b lam : Fin ℓ → ℂ)
    (S : Finset (Fin ℓ)) : Tensor3 m p n ℂ :=
  ∑ t ∈ S, bmp (lateralSlice (dmdFactorA m n Φ b) t)
    (frontalSlice (ones3 m p ℓ ℂ) t) (horizontalSlice (dmdFactorC p n lam) t)
theorem dmdBgTensor_def (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ) (b lam : Fin ℓ → ℂ)
    (S : Finset (Fin ℓ)) :
    dmdBgTensor m p n Φ b lam S =
      ∑ t ∈ S, bmp (lateralSlice (dmdFactorA m n Φ b) t)
        (frontalSlice (ones3 m p ℓ ℂ) t) (horizontalSlice (dmdFactorC p n lam) t) := rfl
@[simp, grind =] theorem dmdBgTensor_apply (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ)
    (b lam : Fin ℓ → ℂ) (S : Finset (Fin ℓ)) (i : Fin m) (j : Fin p) (k : Fin n) :
    dmdBgTensor m p n Φ b lam S i j k =
      ∑ t ∈ S, b t * Φ (colMajorEquiv m n (i, k)) t * lam t ^ (j : ℕ) := by
  rw [dmdBgTensor_def]; simp

/-- DMD foreground tensor summed over the complementary non-stationary mode indices `Sᶜ`. -/
def dmdFgTensor (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ) (b lam : Fin ℓ → ℂ)
    (S : Finset (Fin ℓ)) : Tensor3 m p n ℂ := dmdBgTensor m p n Φ b lam Sᶜ
theorem dmdFgTensor_def (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ) (b lam : Fin ℓ → ℂ)
    (S : Finset (Fin ℓ)) :
    dmdFgTensor m p n Φ b lam S = dmdBgTensor m p n Φ b lam Sᶜ := rfl

/-- Exact additive partition of `dmdReconTensor` into background (`S`) and foreground (`Sᶜ`)
components for any background mode subset `S : Finset (Fin ℓ)`. -/
theorem dmdBgTensor_add_dmdFgTensor (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ)
    (b lam : Fin ℓ → ℂ) (S : Finset (Fin ℓ)) :
    dmdBgTensor m p n Φ b lam S + dmdFgTensor m p n Φ b lam S = dmdReconTensor m p n Φ b lam := by
  rw [dmdFgTensor_def, dmdBgTensor_def, dmdBgTensor_def, Finset.sum_add_sum_compl,
    ← bmp_eq_sum_outerSlices, ← dmdReconTensor_eq_bmp]

/-- The DMD background tensor over mode subset `S` has BM-rank at most `S.card`. -/
theorem bmRank_dmdBgTensor_le (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ)
    (b lam : Fin ℓ → ℂ) (S : Finset (Fin ℓ)) :
    bmRank (dmdBgTensor m p n Φ b lam S) ≤ S.card := by
  rw [dmdBgTensor_def]
  calc bmRank (∑ t ∈ S, bmp (lateralSlice (dmdFactorA m n Φ b) t)
        (frontalSlice (ones3 m p ℓ ℂ) t) (horizontalSlice (dmdFactorC p n lam) t))
      ≤ ∑ t ∈ S, bmRank (bmp (lateralSlice (dmdFactorA m n Φ b) t)
          (frontalSlice (ones3 m p ℓ ℂ) t) (horizontalSlice (dmdFactorC p n lam) t)) :=
        bmRank_sum_le S _
    _ ≤ ∑ _t ∈ S, 1 := Finset.sum_le_sum fun _ _ ↦ bmRank_outerSlices_le_one _ _ _
    _ = S.card := by simp

/-- The DMD foreground tensor over `Sᶜ` has BM-rank at most `ℓ - S.card`. -/
theorem bmRank_dmdFgTensor_le (m p n : ℕ) (Φ : Matrix (Fin (m * n)) (Fin ℓ) ℂ)
    (b lam : Fin ℓ → ℂ) (S : Finset (Fin ℓ)) :
    bmRank (dmdFgTensor m p n Φ b lam S) ≤ ℓ - S.card := by
  rw [dmdFgTensor_def]
  refine (bmRank_dmdBgTensor_le m p n Φ b lam Sᶜ).trans ?_
  rw [Finset.card_compl, Fintype.card_fin]

end DMDToBMP

/-! ### Supplement Section 4.1: Bidirectional comparison between BMD and CP form -/

section CPComparison

variable {m p n ℓ : ℕ}

/-- Coordinate conversion of `Tensor3 m p n R` to the multiway array carrier
`((d : Fin 3) → Fin (![m, p, n] d)) → R` used by `Matrix.cpRank`. -/
def tensor3ToCoord {R : Type*} (X : Tensor3 m p n R) :
    ((d : Fin 3) → Fin (![m, p, n] d)) → R := fun idx ↦ X (idx 0) (idx 1) (idx 2)
theorem tensor3ToCoord_def {R : Type*} (X : Tensor3 m p n R) :
    tensor3ToCoord X = fun idx ↦ X (idx 0) (idx 1) (idx 2) := rfl
@[simp, grind =] theorem tensor3ToCoord_apply {R : Type*} (X : Tensor3 m p n R)
    (idx : (d : Fin 3) → Fin (![m, p, n] d)) :
    tensor3ToCoord X idx = X (idx 0) (idx 1) (idx 2) := rfl

/-- Packaging three mode vectors `(u, v, w)` into `(d : Fin 3) → Fin (![m, p, n] d) → R`. -/
def vec3 {R : Type*} (u : Fin m → R) (v : Fin p → R) (w : Fin n → R) :
    (d : Fin 3) → Fin (![m, p, n] d) → R
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => v
  | ⟨2, _⟩ => w

/-- Three-way vector outer product `(u ∘ v ∘ w)_{i, j, k} = u i * v j * w k` on `Tensor3 m p n R`.
-/
def outerVec3 {R : Type*} [Mul R] (u : Fin m → R) (v : Fin p → R) (w : Fin n → R) :
    Tensor3 m p n R := fun i j k ↦ u i * v j * w k
theorem outerVec3_def {R : Type*} [Mul R] (u : Fin m → R) (v : Fin p → R) (w : Fin n → R) :
    outerVec3 u v w = fun i j k ↦ u i * v j * w k := rfl
@[simp, grind =] theorem outerVec3_apply {R : Type*} [Mul R] (u : Fin m → R) (v : Fin p → R)
    (w : Fin n → R) (i : Fin m) (j : Fin p) (k : Fin n) :
    outerVec3 u v w i j k = u i * v j * w k := rfl

/-- `tensor3ToCoord` sends `outerVec3 u v w` to `Matrix.outerProd (vec3 u v w)`. -/
@[simp] theorem tensor3ToCoord_outerVec3 {R : Type*} [CommSemiring R] (u : Fin m → R)
    (v : Fin p → R) (w : Fin n → R) :
    tensor3ToCoord (outerVec3 u v w) = Matrix.outerProd (vec3 u v w) := by
  ext idx; rw [Matrix.outerProd_apply, Fin.prod_univ_three]; rfl

/-- Frontal-slice diagonal factorization of `bmOuter A B C`: the `k`-th frontal slice equals
`Matrix.diagonal (fun i ↦ A i k) * B * Matrix.diagonal (fun j ↦ C j k)`. -/
theorem frontalMat_bmOuter_eq_diagonal_mul_diagonal {R : Type*} [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin m) (Fin p) R) (C : Matrix (Fin p) (Fin n) R)
    (k : Fin n) :
    frontalMat (bmOuter A B C) k =
      Matrix.diagonal (fun i ↦ A i k) * B * Matrix.diagonal (fun j ↦ C j k) := by
  ext i j; rw [frontalMat_apply, bmOuter_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Euclidean two-norm submultiplicativity of the Hadamard (entrywise) product `u * w`. -/
theorem norm_hadamard_le {d : ℕ} (u w : Fin d → ℝ) :
    ‖WithLp.toLp 2 (u * w)‖ ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ‖u i * w i‖ ^ 2 ≤ ∑ j : Fin d, ‖u i‖ ^ 2 * ‖w j‖ ^ 2
  rw [norm_mul, mul_pow]
  exact Finset.single_le_sum (f := fun j : Fin d ↦ ‖u i‖ ^ 2 * ‖w j‖ ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ i)

/-- Compact-SVD `t`-th singular value of `M : Matrix (Fin a) (Fin b) ℝ` for `t : Fin M.rank`. -/
noncomputable def compactSigma {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (t : Fin M.rank) : ℝ :=
  M.toEuclideanLin.singularValues t.val
theorem compactSigma_def {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (t : Fin M.rank) :
    compactSigma M t = M.toEuclideanLin.singularValues t.val := rfl

/-- Compact-SVD `t`-th left singular vector of `M : Matrix (Fin a) (Fin b) ℝ` for `t : Fin M.rank`.
-/
noncomputable def compactLeftSV {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (t : Fin M.rank) :
    Fin a → ℝ :=
  (M.toEuclideanLin.leftSingularVector
    (Fin.castLE (M.rank_le_card_width.trans_eq finrank_euclideanSpace.symm) t)).ofLp
theorem compactLeftSV_def {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (t : Fin M.rank) :
    compactLeftSV M t =
      (M.toEuclideanLin.leftSingularVector
        (Fin.castLE (M.rank_le_card_width.trans_eq finrank_euclideanSpace.symm) t)).ofLp := rfl

/-- Compact-SVD `t`-th right singular vector of `M : Matrix (Fin a) (Fin b) ℝ` for `t : Fin M.rank`.
-/
noncomputable def compactRightSV {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (t : Fin M.rank) :
    Fin b → ℝ :=
  (M.toEuclideanLin.rightSingularBasis
    (Fin.castLE (M.rank_le_card_width.trans_eq finrank_euclideanSpace.symm) t)).ofLp
theorem compactRightSV_def {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (t : Fin M.rank) :
    compactRightSV M t =
      (M.toEuclideanLin.rightSingularBasis
        (Fin.castLE (M.rank_le_card_width.trans_eq finrank_euclideanSpace.symm) t)).ofLp := rfl

/-- Every compact left singular vector of `M` has Euclidean two-norm bounded above by `1`. -/
theorem norm_compactLeftSV_le_one {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (t : Fin M.rank) :
    ‖WithLp.toLp 2 (compactLeftSV M t)‖ ≤ 1 :=
  M.toEuclideanLin.norm_leftSingularVector_le_one
    (Fin.castLE (M.rank_le_card_width.trans_eq finrank_euclideanSpace.symm) t)

/-- Every compact right singular vector of `M` has unit Euclidean two-norm. -/
theorem norm_compactRightSV_eq_one {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (t : Fin M.rank) :
    ‖WithLp.toLp 2 (compactRightSV M t)‖ = 1 :=
  M.toEuclideanLin.rightSingularBasis.norm_eq_one
    (Fin.castLE (M.rank_le_card_width.trans_eq finrank_euclideanSpace.symm) t)

/-- Entrywise compact SVD expansion of any real matrix `M : Matrix (Fin a) (Fin b) ℝ` over its
`M.rank` active singular triplets. -/
theorem matrix_apply_eq_sum_compactSVD {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a)
    (j : Fin b) :
    M i j = ∑ t : Fin M.rank, compactSigma M t * compactLeftSV M t i * compactRightSV M t j := by
  let L := M.toEuclideanLin
  let ej : EuclideanSpace ℝ (Fin b) := WithLp.toLp 2 (Pi.single j 1)
  have hej : (L ej).ofLp i = M i j := by
    rw [toEuclideanLin_apply_ofLp, Finset.sum_eq_single j]
    · simp [ej]
    · intro j' _ hj'; simp [ej, hj']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hexp := congrArg (fun y : EuclideanSpace ℝ (Fin a) ↦ y.ofLp i)
    (L.apply_eq_sum_singularValues_smul ej)
  simp only [hej, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul] at hexp
  rw [hexp]
  have hle : M.rank ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin b)) :=
    M.rank_le_card_width.trans_eq finrank_euclideanSpace.symm
  have hrange : Module.finrank ℝ (LinearMap.range L) = M.rank :=
    M.rank_eq_finrank_range_toEuclideanLin.symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hle)))]
  · rw [Finset.sum_image fun _ _ _ _ hxy ↦ Fin.castLE_injective hle hxy]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hinner : ⟪L.rightSingularBasis (Fin.castLE hle t), ej⟫_ℝ = compactRightSV M t j := by
      rw [inner_real_ofLp, Finset.sum_eq_single j]
      · simp [ej, compactRightSV_def, L]
      · intro j' _ hj'; simp [ej, hj']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hinner, compactSigma_def, compactLeftSV_def]
    simp only [Fin.val_castLE, L]; ring
  · intro s _ hs
    have hge : M.rank ≤ s.val := by
      by_contra hlt
      exact hs (Finset.mem_image.mpr ⟨⟨s.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
    have hz : L.singularValues s.val = 0 :=
      L.singularValues_eq_zero_iff_le_finrank_range.mpr (hrange ▸ hge)
    simp [hz]

/-- Compact-SVD expansion of `bmOuter A B C` as a sum of `A.rank * B.rank * C.rank` three-way
Hadamard outer products `(u_k^A ⊙ u_i^B) ∘ (v_i^B ⊙ u_s^C) ∘ (v_k^A ⊙ v_s^C)` weighted by
`σ_k^A σ_i^B σ_s^C`, together with Euclidean two-norm bounds `≤ 1` on every Hadamard factor vector.
-/
theorem bmOuter_eq_sum_svd_hadamard (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    bmOuter A B C =
      (∑ kA : Fin A.rank, ∑ iB : Fin B.rank, ∑ sC : Fin C.rank,
        (compactSigma A kA * compactSigma B iB * compactSigma C sC) •
          outerVec3 (compactLeftSV A kA * compactLeftSV B iB)
            (compactRightSV B iB * compactLeftSV C sC)
            (compactRightSV A kA * compactRightSV C sC)) ∧
      (∀ (kA : Fin A.rank) (iB : Fin B.rank),
        ‖WithLp.toLp 2 (compactLeftSV A kA * compactLeftSV B iB)‖ ≤ 1) ∧
      (∀ (iB : Fin B.rank) (sC : Fin C.rank),
        ‖WithLp.toLp 2 (compactRightSV B iB * compactLeftSV C sC)‖ ≤ 1) ∧
      (∀ (kA : Fin A.rank) (sC : Fin C.rank),
        ‖WithLp.toLp 2 (compactRightSV A kA * compactRightSV C sC)‖ ≤ 1) := by
  refine ⟨?_, fun kA iB ↦ ?_, fun iB sC ↦ ?_, fun kA sC ↦ ?_⟩
  · ext i j k
    rw [bmOuter_apply, matrix_apply_eq_sum_compactSVD A i k, matrix_apply_eq_sum_compactSVD B i j,
      matrix_apply_eq_sum_compactSVD C j k, Finset.sum_mul, Finset.sum_mul]
    simp only [sum_tensor3_apply, smul_tensor3_apply, outerVec3_apply, Pi.mul_apply]
    refine Finset.sum_congr rfl fun kA _ ↦ ?_
    conv_lhs => enter [1]; rw [Finset.mul_sum]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun iB _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · calc ‖WithLp.toLp 2 (compactLeftSV A kA * compactLeftSV B iB)‖
        ≤ ‖WithLp.toLp 2 (compactLeftSV A kA)‖ * ‖WithLp.toLp 2 (compactLeftSV B iB)‖ :=
          norm_hadamard_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_compactLeftSV_le_one A kA) (norm_compactLeftSV_le_one B iB)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · calc ‖WithLp.toLp 2 (compactRightSV B iB * compactLeftSV C sC)‖
        ≤ ‖WithLp.toLp 2 (compactRightSV B iB)‖ * ‖WithLp.toLp 2 (compactLeftSV C sC)‖ :=
          norm_hadamard_le _ _
      _ ≤ 1 * 1 := by
          rw [norm_compactRightSV_eq_one]
          exact mul_le_mul_of_nonneg_left (norm_compactLeftSV_le_one C sC) zero_le_one
      _ = 1 := one_mul 1
  · calc ‖WithLp.toLp 2 (compactRightSV A kA * compactRightSV C sC)‖
        ≤ ‖WithLp.toLp 2 (compactRightSV A kA)‖ * ‖WithLp.toLp 2 (compactRightSV C sC)‖ :=
          norm_hadamard_le _ _
      _ = 1 := by rw [norm_compactRightSV_eq_one, norm_compactRightSV_eq_one, one_mul]

/-- The canonical polyadic rank `Matrix.cpRank` of `bmOuter A B C` is bounded above by the product
`A.rank * B.rank * C.rank` of the three slice matrix ranks. -/
theorem cpRank_bmOuter_le_mul_rank (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    Matrix.cpRank (tensor3ToCoord (bmOuter A B C)) ≤ A.rank * B.rank * C.rank := by
  let e := rowMajor3Equiv A.rank B.rank C.rank
  let wt : Fin (A.rank * B.rank * C.rank) → ℝ := fun t ↦
    let q := e.symm t
    compactSigma A q.1.1 * compactSigma B q.1.2 * compactSigma C q.2
  let fac : Fin (A.rank * B.rank * C.rank) → (d : Fin 3) → Fin (![m, p, n] d) → ℝ := fun t ↦
    let q := e.symm t
    vec3 (compactLeftSV A q.1.1 * compactLeftSV B q.1.2)
      (compactRightSV B q.1.2 * compactLeftSV C q.2)
      (compactRightSV A q.1.1 * compactRightSV C q.2)
  refine Matrix.cpRank_le_of_isCPDecomp ((Matrix.isCPDecomp_def _ _).mpr ⟨wt, fac, ?_⟩)
  have hexp := (bmOuter_eq_sum_svd_hadamard A B C).1
  ext idx
  let i : Fin m := idx 0
  let j : Fin p := idx 1
  let k : Fin n := idx 2
  have hlhs : tensor3ToCoord (bmOuter A B C) idx = bmOuter A B C i j k := rfl
  rw [hlhs, hexp]
  simp only [sum_tensor3_apply, smul_tensor3_apply, outerVec3_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  symm
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun kA _ ↦ Finset.sum_congr rfl fun iB _ ↦
    Finset.sum_congr rfl fun sC _ ↦ ?_
  have hsymm : e.symm (e ((kA, iB), sC)) = ((kA, iB), sC) := e.symm_apply_apply _
  have hcoord :
      Matrix.outerProd (vec3
        (compactLeftSV A kA * compactLeftSV B iB)
        (compactRightSV B iB * compactLeftSV C sC)
        (compactRightSV A kA * compactRightSV C sC)) idx =
      (compactLeftSV A kA * compactLeftSV B iB) i *
        (compactRightSV B iB * compactLeftSV C sC) j *
        (compactRightSV A kA * compactRightSV C sC) k := by
    rw [Matrix.outerProd_apply, Fin.prod_univ_three]; rfl
  simp only [wt, fac, hsymm, hcoord]

/-- Extension of the CP-rank upper bound to arbitrary inner dimension `ℓ`: the CP rank of
`bmp A B C` is bounded above by `∑ t : Fin ℓ, (lateralMat A t).rank * (frontalMat B t).rank *
(horizontalMat C t).rank`. -/
theorem cpRank_bmp_le_sum_mul_rank (A : Tensor3 m ℓ n ℝ) (B : Tensor3 m p ℓ ℝ)
    (C : Tensor3 ℓ p n ℝ) :
    Matrix.cpRank (tensor3ToCoord (bmp A B C)) ≤
      ∑ t : Fin ℓ, (lateralMat A t).rank * (frontalMat B t).rank * (horizontalMat C t).rank := by
  have hsum : tensor3ToCoord (bmp A B C) =
      ∑ t : Fin ℓ, tensor3ToCoord (bmOuter (lateralMat A t) (frontalMat B t) (horizontalMat C t)) :=
    by
      rw [bmp_eq_sum_bmOuter]; ext idx; rw [Finset.sum_apply]
      exact sum_tensor3_apply Finset.univ _ (idx 0) (idx 1) (idx 2)
  rw [hsum]
  have hsub : ∀ s : Finset (Fin ℓ),
      Matrix.cpRank (∑ t ∈ s,
        tensor3ToCoord (bmOuter (lateralMat A t) (frontalMat B t) (horizontalMat C t))) ≤
        ∑ t ∈ s, (lateralMat A t).rank * (frontalMat B t).rank * (horizontalMat C t).rank := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.cpRank_add_le _ _).trans
        (Nat.add_le_add (cpRank_bmOuter_le_mul_rank _ _ _) ih)
  exact hsub Finset.univ

/-- Frontal-slice matrix formula for a three-way CP decomposition: if
`∀ i j k, X i j k = ∑ t : Fin r, A i t * B j t * C k t`, then the `k`-th frontal slice of `X` is
`A * Matrix.diagonal (fun t ↦ C k t) * Bᵀ`. -/
theorem frontalMat_eq_mul_diagonal_mul_transpose_of_cp {r : ℕ} {R : Type*} [CommSemiring R]
    {X : Tensor3 m p n R} {A : Matrix (Fin m) (Fin r) R} {B : Matrix (Fin p) (Fin r) R}
    {C : Matrix (Fin n) (Fin r) R}
    (hX : ∀ (i : Fin m) (j : Fin p) (k : Fin n), X i j k = ∑ t : Fin r, A i t * B j t * C k t)
    (k : Fin n) :
    frontalMat X k = A * Matrix.diagonal (fun t ↦ C k t) * Bᵀ := by
  ext i j
  rw [frontalMat_apply, hX i j k, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring

private theorem bmRank_le_left_rank_of_cp {r : ℕ} {K : Type*} [Field K]
    {X : Tensor3 m p n K} {A : Matrix (Fin m) (Fin r) K} {B : Matrix (Fin p) (Fin r) K}
    {C : Matrix (Fin n) (Fin r) K}
    (hX : ∀ (i : Fin m) (j : Fin p) (k : Fin n), X i j k = ∑ t : Fin r, A i t * B j t * C k t) :
    bmRank X ≤ A.rank := by
  obtain ⟨UA, VA, hA⟩ := exists_eq_mul_transpose_rank A
  let W : Fin n → Matrix (Fin m) (Fin A.rank) K := fun _ ↦ UA
  let V : Fin n → Matrix (Fin p) (Fin A.rank) K :=
    fun k ↦ B * Matrix.diagonal (fun t ↦ C k t) * VA
  refine bmRank_le_of_frontalMat_eq_mul_transpose (W := W) (V := V) fun k ↦ ?_
  calc frontalMat X k
      = A * Matrix.diagonal (fun t ↦ C k t) * Bᵀ :=
          frontalMat_eq_mul_diagonal_mul_transpose_of_cp hX k
    _ = (UA * VAᵀ) * Matrix.diagonal (fun t ↦ C k t) * Bᵀ := by congr 2
    _ = W k * (V k)ᵀ := by
          simp only [W, V, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- CP-to-BMD factor-rank bound: over any field `K` (including `ℂ` and `ℝ`), if `X` admits a CP
decomposition `X i j k = ∑ t : Fin r, A i t * B j t * C k t` with factor matrices `A`, `B`, `C`,
then `bmRank X ≤ min A.rank (min B.rank C.rank)`. -/
theorem bmRank_le_min_rank_of_cp {r : ℕ} {K : Type*} [Field K]
    {X : Tensor3 m p n K} {A : Matrix (Fin m) (Fin r) K} {B : Matrix (Fin p) (Fin r) K}
    {C : Matrix (Fin n) (Fin r) K}
    (hX : ∀ (i : Fin m) (j : Fin p) (k : Fin n), X i j k = ∑ t : Fin r, A i t * B j t * C k t) :
    bmRank X ≤ min A.rank (min B.rank C.rank) := by
  refine le_min (bmRank_le_left_rank_of_cp hX) (le_min ?_ ?_)
  · have hXt : ∀ (j : Fin p) (k : Fin n) (i : Fin m),
        transpose3 X j k i = ∑ t : Fin r, B j t * C k t * A i t := fun j k i ↦ by
      rw [transpose3_apply, hX i j k]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simpa only [bmRank_transpose3] using bmRank_le_left_rank_of_cp hXt
  · have hXt2 : ∀ (k : Fin n) (i : Fin m) (j : Fin p),
        transpose3Sq X k i j = ∑ t : Fin r, C k t * A i t * B j t := fun k i j ↦ by
      rw [transpose3Sq_apply, hX i j k]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simpa only [bmRank_transpose3Sq] using bmRank_le_left_rank_of_cp hXt2

/-- Over any field `K`, `bmRank X` is bounded above by the canonical polyadic rank
`Matrix.cpRank (tensor3ToCoord X)`. -/
theorem bmRank_le_cpRank {K : Type*} [Field K] (X : Tensor3 m p n K) :
    bmRank X ≤ Matrix.cpRank (tensor3ToCoord X) := by
  let r := Matrix.cpRank (tensor3ToCoord X)
  obtain ⟨c, u, hcp⟩ := (Matrix.isCPDecomp_def _ _).mp (Matrix.isCPDecomp_cpRank (tensor3ToCoord X))
  let A : Matrix (Fin m) (Fin r) K := Matrix.of fun i t ↦ c t * u t 0 i
  let B : Matrix (Fin p) (Fin r) K := Matrix.of fun j t ↦ u t 1 j
  let C : Matrix (Fin n) (Fin r) K := Matrix.of fun k t ↦ u t 2 k
  have hX : ∀ (i : Fin m) (j : Fin p) (k : Fin n),
      X i j k = ∑ t : Fin r, A i t * B j t * C k t := fun i j k ↦ by
    let idx : (d : Fin 3) → Fin (![m, p, n] d)
      | ⟨0, _⟩ => i
      | ⟨1, _⟩ => j
      | ⟨2, _⟩ => k
    have hidx := congr_fun hcp idx
    simp only [tensor3ToCoord_apply, idx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.outerProd_apply, Fin.prod_univ_three] at hidx
    rw [hidx]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [A, B, C, mul_assoc]
  exact (bmRank_le_min_rank_of_cp hX).trans
    ((min_le_left _ _).trans (by simpa [r] using A.rank_le_card_width))

end CPComparison

/-! ### Supplement Section 4.2: Comparison to identity-transform $\star_M$ tensor SVD -/

section TensorSVDComparison

variable {m p n : ℕ}

/-- The identity-transform truncated $\star_M$ tensor SVD (`slicewiseSVDApprox X ℓ`) achieves a
Frobenius approximation error no larger than the rank-`ℓ` truncated matrix SVD of the lateral
unfolding `lateralUnfold X`. -/
theorem frobNorm3_sub_slicewiseSVDApprox_le_lateralUnfold (X : Tensor3 m p n ℝ) (ℓ : ℕ) :
    frobNorm3 (X - slicewiseSVDApprox X ℓ) ≤
      ‖lateralUnfold X - (lateralUnfold X).truncatedSVD ℓ‖ := by
  let M : Matrix (Fin (m * n)) (Fin p) ℝ := (lateralUnfold X).truncatedSVD ℓ
  let Y : Tensor3 m p n ℝ := fun i j k ↦ M (colMajorEquiv m n (i, k)) j
  have hunfoldY : lateralUnfold Y = M := by
    ext s j; obtain ⟨⟨i, k⟩, rfl⟩ := (colMajorEquiv m n).surjective s; simp [Y]
  have hYrank : ∀ k : Fin n, (frontalMat Y k).rank ≤ ℓ := fun k ↦ by
    let Pk : Matrix (Fin m) (Fin (m * n)) ℝ :=
      Matrix.of fun i s ↦ if s = colMajorEquiv m n (i, k) then 1 else 0
    have hPkM : Pk * M = frontalMat Y k := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (colMajorEquiv m n (i, k))]
      · simp [Pk, Y]
      · intro s _ hs; simp [Pk, hs]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [← hPkM]
    exact (Matrix.rank_mul_le_right Pk M).trans (Matrix.rank_truncatedSVD_le (lateralUnfold X) ℓ)
  calc frobNorm3 (X - slicewiseSVDApprox X ℓ)
      ≤ frobNorm3 (X - Y) := frobNorm3_sub_slicewiseSVDApprox_le_of_rank_le X hYrank
    _ = ‖lateralUnfold (X - Y)‖ := (norm_lateralUnfold (X - Y)).symm
    _ = ‖lateralUnfold X - M‖ := by rw [lateralUnfold_sub, hunfoldY]

/-- Explicit `2 × 2 × 2` strict-inequality witness: there exists a real tensor `X` for which the
rank-`1` slicewise SVD error is strictly smaller than the rank-`1` truncated SVD error of
`lateralUnfold X`. -/
theorem exists_frobNorm3_sub_slicewiseSVDApprox_lt :
    ∃ X : Tensor3 2 2 2 ℝ,
      frobNorm3 (X - slicewiseSVDApprox X 1) <
        ‖lateralUnfold X - (lateralUnfold X).truncatedSVD 1‖ := by
  refine ⟨diagTensorFinTwo, ?_⟩
  have hzero : frobNorm3 (diagTensorFinTwo - slicewiseSVDApprox diagTensorFinTwo 1) = 0 := by
    have hle := frobNorm3_sub_slicewiseSVDApprox_le_of_rank_le diagTensorFinTwo
      rank_frontalMat_diagTensorFinTwo_le
    rw [sub_self, frobNorm3_zero] at hle
    exact le_antisymm hle (frobNorm3_nonneg _)
  rw [hzero]
  refine lt_of_le_of_ne (norm_nonneg _) fun hnorm0 ↦ ?_
  have heq : lateralUnfold diagTensorFinTwo = (lateralUnfold diagTensorFinTwo).truncatedSVD 1 :=
    sub_eq_zero.mp (norm_eq_zero.mp hnorm0.symm)
  have hrank : (lateralUnfold diagTensorFinTwo).rank ≤ 1 := by
    rw [heq]; exact Matrix.rank_truncatedSVD_le _ 1
  rw [rank_lateralUnfold_diagTensorFinTwo] at hrank
  omega

end TensorSVDComparison

end Papers.arxiv_2306_09201
