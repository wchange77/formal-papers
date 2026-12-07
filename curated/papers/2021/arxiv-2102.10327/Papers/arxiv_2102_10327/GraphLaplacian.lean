module

/- Source paper attribution (adapted work):
Title: Graph Laplacian for image deblurring
Authors: Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo
Source: arXiv:2102.10327 (v1), https://arxiv.org/abs/2102.10327
Copyright: Copyright (c) 2021 Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Weighted Graph Laplacian, Frobenius Bounds, and Pixel Similarity Graph

Formalization of the weighted graph Laplacian construction, measure choices, Frobenius norm
bounds, and lexicographic pixel-similarity graph from Section 2 (``) of
Bianchi, Buccini, Donatelli, and Randazzo, *Graph Laplacian for image deblurring*
(`arXiv:2102.10327v1`).

## Main declarations

- **Weighted graph Laplacian & measures**: `Papers.arxiv_2102_10327.adjacencyMatrix`,
  `Papers.arxiv_2102_10327.degreeMatrix`,
  `Papers.arxiv_2102_10327.unnormalizedGraphLaplacian`, `Papers.arxiv_2102_10327.weightedInner`,
  `Papers.arxiv_2102_10327.graphLaplacianOp`,
  `Papers.arxiv_2102_10327.weightedInner_graphLaplacianOp_symm`,
  `Papers.arxiv_2102_10327.weightedInner_self_graphLaplacianOp_nonneg`,
  `Papers.arxiv_2102_10327.graphLaplacianOp_const_measure`,
  `Papers.arxiv_2102_10327.path3Weight`,
  `Papers.arxiv_2102_10327.degree_graphLaplacianOp_not_euclid_symm`.
- **Frobenius measure & norm bounds**: `Papers.arxiv_2102_10327.frobGraphLaplacian`,
  `Papers.arxiv_2102_10327.matrixL1OpNorm`, `Papers.arxiv_2102_10327.matrixEntryL1Norm`,
  `Papers.arxiv_2102_10327.frobNorm_adjacencyMatrix_le_frobNorm_degreeMatrix`,
  `Papers.arxiv_2102_10327.frobNorm_degreeMatrix_le_trace`,
  `Papers.arxiv_2102_10327.frobNorm_adjacencyMatrix_le_sqrt_card_mul_l2OpNorm_degreeMatrix`,
  `Papers.arxiv_2102_10327.k2Weight`, `Papers.arxiv_2102_10327.star3Weight`,
  `Papers.arxiv_2102_10327.erratum1_k2_frobNorm_gt_l2OpNorm_degreeMatrix`,
  `Papers.arxiv_2102_10327.erratum1_k2_entryL1Norm_degreeMatrix_gt_frobNorm`,
  `Papers.arxiv_2102_10327.erratum1_star3_l1OpNorm_degreeMatrix_gt_frobNorm`.
- **Pixel graph & flattening**: `Papers.arxiv_2102_10327.gridLInfDist`,
  `Papers.arxiv_2102_10327.pixelWeight`, `Papers.arxiv_2102_10327.pixelWeightFlat`,
  `Papers.arxiv_2102_10327.pixelGraphLaplacian`,
  `Papers.arxiv_2102_10327.pixelGraphLaplacianFlat`,
  `Papers.arxiv_2102_10327.frobNorm_adjacencyMatrix_pixelWeight_pos`,
  `Papers.arxiv_2102_10327.pixelGraphLaplacian_mulVec_eq_zero_iff`,
  `Papers.arxiv_2102_10327.pixelGraphLaplacianFlat_mulVec_eq_zero_iff`.

## Source correspondence

`final_arxiv.tex` (`arXiv:2102.10327v1`, ``):
L298 (lexicographic flattening), L304–327 (`graphLaplacianOp`, `weightedInner`,
`degree_graphLaplacianOp_not_euclid_symm`, `frobGraphLaplacian`, sharp norm bounds), and
L332–340 (`pixelWeight`, `pixelWeightFlat`, `pixelGraphLaplacian`).

## Formalization Notes

1. L322 (`\|D\|_1 \leq \|\Omega\|_F \leq \|D\|_2`): disproved on `K_2` (`Fin 2`) for `‖D‖_{2→2}`
   and `‖D‖_{ℓ₁}` and on `K_{1,3}` (`Fin 4`) for `‖D‖_{1→1}`.
-/

@[expose] public section

namespace Papers.arxiv_2102_10327

open scoped BigOperators Matrix NNReal

/-! ### 1. Weighted Graph Laplacian, Weighted Inner Product, and Measure Choices -/

section WeightedGraphLaplacian

variable {V : Type*}

/-- Adjacency matrix `Ω i j = ω i j` of a graph weight `ω : V → V → ℝ`. -/
def adjacencyMatrix (ω : V → V → ℝ) : Matrix V V ℝ := Matrix.of ω

@[simp, grind =]
lemma adjacencyMatrix_apply (ω : V → V → ℝ) (i j : V) : adjacencyMatrix ω i j = ω i j := rfl

/-- Degree diagonal matrix `D = diag(weightedDegree ω)`. -/
noncomputable def degreeMatrix [DecidableEq V] (ω : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (WeightedGraph.weightedDegree ω)

@[simp, grind =]
lemma degreeMatrix_apply [DecidableEq V] (ω : V → V → ℝ) (i j : V) :
    degreeMatrix ω i j = if i = j then WeightedGraph.weightedDegree ω i else 0 :=
  Matrix.diagonal_apply _ i j

/-- Unnormalized graph Laplacian matrix `D - Ω`. -/
noncomputable def unnormalizedGraphLaplacian [DecidableEq V] (ω : V → V → ℝ) : Matrix V V ℝ :=
  degreeMatrix ω - adjacencyMatrix ω

@[simp, grind =]
lemma unnormalizedGraphLaplacian_apply [DecidableEq V] (ω : V → V → ℝ) (i j : V) :
    unnormalizedGraphLaplacian ω i j =
      (if i = j then WeightedGraph.weightedDegree ω i else 0) - ω i j := rfl

private lemma isGraphWeight_of_finite [Finite V] {ω : V → V → ℝ}
    (hnn : ∀ i j, 0 ≤ ω i j) (hsymm : ∀ i j, ω i j = ω j i) (hdiag : ∀ i, ω i i = 0) :
    WeightedGraph.IsGraphWeight ω := by
  let : Fintype V := Fintype.ofFinite V
  exact ⟨hnn, hsymm, hdiag, fun _ ↦
    summable_of_ne_finset_zero (s := Finset.univ) fun j hj ↦ (hj (Finset.mem_univ j)).elim⟩

private lemma sum_edge_diff_mul_eq_half_sum [Fintype V] {ω : V → V → ℝ}
    (hsymm : ∀ i j, ω i j = ω j i) (x y : V → ℝ) :
    ∑ i : V, ∑ j : V, ω i j * (x i - x j) * y i =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, ω i j * (x i - x j) * (y i - y j) := by
  have hswap : ∑ i : V, ∑ j : V, ω i j * (x i - x j) * y j =
      -(∑ i : V, ∑ j : V, ω i j * (x i - x j) * y i) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hsymm i j]; ring
  have hdiff : ∑ i : V, ∑ j : V, ω i j * (x i - x j) * (y i - y j) =
      (∑ i : V, ∑ j : V, ω i j * (x i - x j) * y i) -
        ∑ i : V, ∑ j : V, ω i j * (x i - x j) * y j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiff, hswap]; ring

/-- Symmetry of `unnormalizedGraphLaplacian ω` for symmetric weights. -/
theorem isSymm_unnormalizedGraphLaplacian [DecidableEq V] {ω : V → V → ℝ}
    (hsymm : ∀ i j, ω i j = ω j i) : (unnormalizedGraphLaplacian ω).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij, hsymm j i]

/-- Matrix-vector action of `unnormalizedGraphLaplacian ω` matches `WeightedGraph.formalLaplacian`.
-/
theorem unnormalizedGraphLaplacian_mulVec [Fintype V] [DecidableEq V] (ω : V → V → ℝ)
    (x : V → ℝ) (i : V) :
    (unnormalizedGraphLaplacian ω *ᵥ x) i = WeightedGraph.formalLaplacian ω x i := by
  rw [unnormalizedGraphLaplacian, Matrix.sub_mulVec, Pi.sub_apply, degreeMatrix,
    Matrix.mulVec_diagonal, WeightedGraph.formalLaplacian_def, WeightedGraph.weightedDegree_def,
    tsum_fintype, tsum_fintype, Matrix.mulVec, dotProduct]
  simp_rw [adjacencyMatrix_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Discrete Dirichlet energy identity for `unnormalizedGraphLaplacian ω`. -/
theorem dotProduct_unnormalizedGraphLaplacian_mulVec [Fintype V] [DecidableEq V] {ω : V → V → ℝ}
    (hsymm : ∀ i j, ω i j = ω j i) (x : V → ℝ) :
    dotProduct x (unnormalizedGraphLaplacian ω *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, ω i j * (x i - x j) ^ 2 := by
  have h1 : dotProduct x (unnormalizedGraphLaplacian ω *ᵥ x) =
      ∑ i : V, ∑ j : V, ω i j * (x i - x j) * x i := by
    simp_rw [dotProduct, unnormalizedGraphLaplacian_mulVec, WeightedGraph.formalLaplacian_def,
      tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, sum_edge_diff_mul_eq_half_sum hsymm x x]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `unnormalizedGraphLaplacian ω` is positive semidefinite for any finite graph weight `ω`. -/
theorem posSemidef_unnormalizedGraphLaplacian [Finite V] [DecidableEq V] {ω : V → V → ℝ}
    (hω : WeightedGraph.IsGraphWeight ω) : (unnormalizedGraphLaplacian ω).PosSemidef := by
  let : Fintype V := Fintype.ofFinite V
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by simpa [Matrix.isHermitian_iff_isSymm] using isSymm_unnormalizedGraphLaplacian hω.symm)
    fun x ↦ ?_
  rw [star_trivial, dotProduct_unnormalizedGraphLaplacian_mulVec hω.symm]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hω.nonneg _ _) (sq_nonneg _))

section FiniteVertex

variable [Fintype V]

/-- Measure-weighted inner product `⟨x, y⟩_ν = ∑ i, x i * y i * ν i`. -/
def weightedInner (ν x y : V → ℝ) : ℝ := ∑ i : V, x i * y i * ν i

lemma weightedInner_symm (ν x y : V → ℝ) : weightedInner ν x y = weightedInner ν y x :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Measure-weighted graph Laplacian operator
`(L_ω x) i = (1 / ν i) * ∑ j, ω i j * (x i - x j)`. -/
noncomputable def graphLaplacianOp (ω : V → V → ℝ) (ν : V → ℝ) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x i := (1 / ν i) * WeightedGraph.formalLaplacian ω x i
  map_add' x y := by
    ext i; simp only [Pi.add_apply, WeightedGraph.formalLaplacian_def, tsum_fintype]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' c x := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      WeightedGraph.formalLaplacian_def, tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
lemma graphLaplacianOp_apply (ω : V → V → ℝ) (ν x : V → ℝ) (i : V) :
    graphLaplacianOp ω ν x i = (1 / ν i) * ∑ j : V, ω i j * (x i - x j) := by
  change (1 / ν i) * WeightedGraph.formalLaplacian ω x i = _
  rw [WeightedGraph.formalLaplacian_def, tsum_fintype]

/-- Bilinear Dirichlet energy formula for `graphLaplacianOp` in `weightedInner ν`. -/
theorem weightedInner_graphLaplacianOp_eq_half_sum {ω : V → V → ℝ}
    (hsymm : ∀ i j, ω i j = ω j i) {ν : V → ℝ} (hν : ∀ i, ν i ≠ 0) (x y : V → ℝ) :
    weightedInner ν (graphLaplacianOp ω ν x) y =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, ω i j * (x i - x j) * (y i - y j) := by
  have h1 : weightedInner ν (graphLaplacianOp ω ν x) y =
      ∑ i : V, ∑ j : V, ω i j * (x i - x j) * y i := by
    simp only [weightedInner, graphLaplacianOp_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hi := hν i; field_simp [hi]
  rw [h1, sum_edge_diff_mul_eq_half_sum hsymm x y]

/-- Symmetry of `graphLaplacianOp ω ν` with respect to `weightedInner ν`. -/
theorem weightedInner_graphLaplacianOp_symm {ω : V → V → ℝ} (hsymm : ∀ i j, ω i j = ω j i)
    {ν : V → ℝ} (hν : ∀ i, ν i ≠ 0) (x y : V → ℝ) :
    weightedInner ν (graphLaplacianOp ω ν x) y = weightedInner ν x (graphLaplacianOp ω ν y) := by
  rw [weightedInner_graphLaplacianOp_eq_half_sum hsymm hν x y, weightedInner_symm,
    weightedInner_graphLaplacianOp_eq_half_sum hsymm hν y x]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive semidefiniteness of `graphLaplacianOp ω ν` in `weightedInner ν`. -/
theorem weightedInner_self_graphLaplacianOp_nonneg {ω : V → V → ℝ}
    (hω : WeightedGraph.IsGraphWeight ω) {ν : V → ℝ} (hν : ∀ i, 0 < ν i) (x : V → ℝ) :
    0 ≤ weightedInner ν x (graphLaplacianOp ω ν x) := by
  rw [weightedInner_symm,
    weightedInner_graphLaplacianOp_eq_half_sum hω.symm (fun i ↦ (hν i).ne') x x]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  rw [show ω i j * (x i - x j) * (x i - x j) = ω i j * (x i - x j) ^ 2 by ring]
  exact mul_nonneg (hω.nonneg i j) (sq_nonneg _)

/-- For constant measure `ν = fun _ ↦ c`, `graphLaplacianOp` equals matrix multiplication by
`c⁻¹ • unnormalizedGraphLaplacian ω`. -/
theorem graphLaplacianOp_const_measure [DecidableEq V] (ω : V → V → ℝ) (c : ℝ) (x : V → ℝ) :
    graphLaplacianOp ω (fun _ ↦ c) x = (c⁻¹ • unnormalizedGraphLaplacian ω) *ᵥ x := by
  ext i
  rw [graphLaplacianOp_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    unnormalizedGraphLaplacian_mulVec, WeightedGraph.formalLaplacian_def, tsum_fintype, one_div]

/-- Edge weight on the 3-vertex path `0 ~ 1 ~ 2` witnessing non-symmetry under `ν = deg`. -/
def path3Weight (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

/-- `path3Weight` satisfies `WeightedGraph.IsGraphWeight`. -/
theorem isGraphWeight_path3Weight : WeightedGraph.IsGraphWeight path3Weight :=
  isGraphWeight_of_finite (fun _ _ ↦ by dsimp [path3Weight]; split_ifs <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [path3Weight])
    (fun i ↦ by fin_cases i <;> simp [path3Weight])

/-- Every vertex in `path3Weight` has strictly positive weighted degree. -/
theorem weightedDegree_path3Weight_pos (i : Fin 3) :
    0 < WeightedGraph.weightedDegree path3Weight i := by
  rw [WeightedGraph.weightedDegree_def, tsum_fintype, Fin.sum_univ_three]
  fin_cases i <;> simp [path3Weight]

/-- Choice `ν = weightedDegree` makes `L_ω` asymmetric under the Euclidean inner product on
`path3Weight`. -/
theorem degree_graphLaplacianOp_not_euclid_symm :
    ∃ x y : Fin 3 → ℝ,
      dotProduct x (graphLaplacianOp path3Weight (WeightedGraph.weightedDegree path3Weight) y) ≠
      dotProduct y (graphLaplacianOp path3Weight (WeightedGraph.weightedDegree path3Weight) x) := by
  let deg := WeightedGraph.weightedDegree path3Weight
  have hdeg0 : deg 0 = 1 := by
    dsimp [deg]; rw [WeightedGraph.weightedDegree_def, tsum_fintype, Fin.sum_univ_three]
    norm_num [path3Weight]
  have hdeg1 : deg 1 = 2 := by
    dsimp [deg]; rw [WeightedGraph.weightedDegree_def, tsum_fintype, Fin.sum_univ_three]
    norm_num [path3Weight]
  refine ⟨Pi.single 0 1, Pi.single 1 1, ?_⟩
  have hl : dotProduct (Pi.single 0 (1 : ℝ)) (graphLaplacianOp path3Weight deg (Pi.single 1 1)) =
      -1 := by
    rw [dotProduct, Fin.sum_univ_three]
    simp [graphLaplacianOp_apply, Fin.sum_univ_three, hdeg0, path3Weight]
  have hr : dotProduct (Pi.single 1 (1 : ℝ)) (graphLaplacianOp path3Weight deg (Pi.single 0 1)) =
      -(1 / 2 : ℝ) := by
    rw [dotProduct, Fin.sum_univ_three]
    simp [graphLaplacianOp_apply, Fin.sum_univ_three, hdeg1, path3Weight]
  rw [hl, hr]; norm_num

end FiniteVertex

end WeightedGraphLaplacian

/-! ### 2. Homogeneous Frobenius Measure, Sharp Norm Inequalities, and Norm-Bound Disproofs -/

section FrobeniusLaplacianAndNorms

open scoped Matrix.Norms.Frobenius

variable {V : Type*} [Fintype V]

/-- Graph Laplacian normalized by the Frobenius norm of `Ω`: `L_ω = (D - Ω) / ‖Ω‖_F`. -/
noncomputable def frobGraphLaplacian [DecidableEq V] (ω : V → V → ℝ) : Matrix V V ℝ :=
  (‖adjacencyMatrix ω‖)⁻¹ • unnormalizedGraphLaplacian ω

/-- `frobGraphLaplacian ω *ᵥ x` matches `graphLaplacianOp` at `ν ≡ ‖Ω‖_F`. -/
theorem frobGraphLaplacian_mulVec_eq_graphLaplacianOp [DecidableEq V] (ω : V → V → ℝ)
    (x : V → ℝ) :
    frobGraphLaplacian ω *ᵥ x = graphLaplacianOp ω (fun _ ↦ ‖adjacencyMatrix ω‖) x :=
  (graphLaplacianOp_const_measure ω ‖adjacencyMatrix ω‖ x).symm

/-- `frobGraphLaplacian ω` is symmetric whenever `ω` is symmetric. -/
theorem isSymm_frobGraphLaplacian [DecidableEq V] {ω : V → V → ℝ}
    (hsymm : ∀ i j, ω i j = ω j i) : (frobGraphLaplacian ω).IsSymm := by
  rw [frobGraphLaplacian, Matrix.IsSymm, Matrix.transpose_smul,
    (isSymm_unnormalizedGraphLaplacian hsymm).eq]

/-- `frobGraphLaplacian ω` is positive semidefinite for any finite graph weight `ω`. -/
theorem posSemidef_frobGraphLaplacian [DecidableEq V] {ω : V → V → ℝ}
    (hω : WeightedGraph.IsGraphWeight ω) : (frobGraphLaplacian ω).PosSemidef :=
  (posSemidef_unnormalizedGraphLaplacian hω).smul (inv_nonneg.mpr (norm_nonneg _))

/-- Constant vectors lie in the kernel of `frobGraphLaplacian ω`. -/
@[simp]
theorem frobGraphLaplacian_mulVec_const [DecidableEq V] (ω : V → V → ℝ) (c : ℝ) :
    frobGraphLaplacian ω *ᵥ (fun _ ↦ c) = 0 := by
  ext i; rw [frobGraphLaplacian, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    unnormalizedGraphLaplacian_mulVec, WeightedGraph.formalLaplacian_def, tsum_fintype]; simp

/-- Induced `ℓ¹ → ℓ¹` operator norm (maximum absolute column sum) of a finite real matrix. -/
noncomputable def matrixL1OpNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  (((Finset.univ : Finset n).sup fun j : n ↦ ∑ i : m, ‖A i j‖₊ : ℝ≥0) : ℝ)

/-- Evaluation of `matrixL1OpNorm` on a diagonal matrix with nonnegative entries. -/
theorem matrixL1OpNorm_diagonal [DecidableEq V] {d : V → ℝ} (hd : ∀ i, 0 ≤ d i) :
    matrixL1OpNorm (Matrix.diagonal d) =
      (((Finset.univ : Finset V).sup fun j : V ↦ (⟨d j, hd j⟩ : ℝ≥0) : ℝ≥0) : ℝ) := by
  rw [matrixL1OpNorm]; congr 1
  refine Finset.sup_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · exact Subtype.ext (by simp [Matrix.diagonal_apply_eq, abs_of_nonneg (hd j)])
  · intro i _ hij; simp [Matrix.diagonal_apply_ne d hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Entrywise `ℓ¹` norm `∑ i j, |A i j|` of a finite real matrix. -/
def matrixEntryL1Norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, |A i j|

/-- For a nonnegative graph weight `ω`,
`matrixEntryL1Norm (degreeMatrix ω) = trace (degreeMatrix ω)`. -/
theorem matrixEntryL1Norm_degreeMatrix [DecidableEq V] {ω : V → V → ℝ}
    (hω : WeightedGraph.IsGraphWeight ω) :
    matrixEntryL1Norm (degreeMatrix ω) = (degreeMatrix ω).trace := by
  rw [matrixEntryL1Norm, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [degreeMatrix_apply, abs_of_nonneg (WeightedGraph.weightedDegree_nonneg hω i)]
  · intro j _ hji; simp [degreeMatrix_apply, hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_norm_sq_degreeMatrix [DecidableEq V] (ω : V → V → ℝ) :
    ∑ i : V, ∑ j : V, ‖degreeMatrix ω i j‖ ^ (2 : ℝ) =
      ∑ i : V, (WeightedGraph.weightedDegree ω i) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [degreeMatrix_apply, Real.norm_eq_abs, sq_abs]
  · intro j _ hji; simp [degreeMatrix_apply, hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Sharp Frobenius comparison: `‖Ω‖_F ≤ ‖D‖_F` for every finite graph weight `ω`. -/
theorem frobNorm_adjacencyMatrix_le_frobNorm_degreeMatrix [DecidableEq V] {ω : V → V → ℝ}
    (hω : WeightedGraph.IsGraphWeight ω) : ‖adjacencyMatrix ω‖ ≤ ‖degreeMatrix ω‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) ?_ (by norm_num)
  rw [sum_norm_sq_degreeMatrix]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : ∑ j : V, ‖adjacencyMatrix ω i j‖ ^ (2 : ℝ) = ∑ j : V, (ω i j) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by
      simp only [adjacencyMatrix_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [hrow, WeightedGraph.weightedDegree_def, tsum_fintype]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hω.nonneg i j

/-- Sharp trace bound: `‖D‖_F ≤ trace D = ‖D‖_{ℓ₁}` for every finite graph weight `ω`. -/
theorem frobNorm_degreeMatrix_le_trace [DecidableEq V] {ω : V → V → ℝ}
    (hω : WeightedGraph.IsGraphWeight ω) : ‖degreeMatrix ω‖ ≤ (degreeMatrix ω).trace := by
  have htr : 0 ≤ (degreeMatrix ω).trace := Finset.sum_nonneg fun i _ ↦ by
    simpa [degreeMatrix_apply] using WeightedGraph.weightedDegree_nonneg hω i
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; refine Real.sqrt_le_iff.mpr ⟨htr, ?_⟩
  rw [sum_norm_sq_degreeMatrix, Matrix.trace]
  simp_rw [Matrix.diag_apply, degreeMatrix_apply, ite_true]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ WeightedGraph.weightedDegree_nonneg hω i

/-- Sharp spectral bound: `‖Ω‖_F ≤ √|V| * ‖Matrix.toEuclideanCLM D‖`. -/
theorem frobNorm_adjacencyMatrix_le_sqrt_card_mul_l2OpNorm_degreeMatrix [DecidableEq V]
    {ω : V → V → ℝ} (hω : WeightedGraph.IsGraphWeight ω) :
    ‖adjacencyMatrix ω‖ ≤
      Real.sqrt (Fintype.card V) *
        ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (degreeMatrix ω)‖ := by
  refine (frobNorm_adjacencyMatrix_le_frobNorm_degreeMatrix hω).trans ?_
  have hdeg_le : ∀ i : V, WeightedGraph.weightedDegree ω i ≤
      ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (degreeMatrix ω)‖ := by
    intro i; let e : EuclideanSpace ℝ V := EuclideanSpace.single i 1
    have hle := (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (degreeMatrix ω)).le_opNorm e
    rw [show ‖e‖ = 1 by simp [e], mul_one] at hle
    have hi := PiLp.norm_apply_le (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (degreeMatrix ω) e) i
    have heval : (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (degreeMatrix ω) e) i =
        WeightedGraph.weightedDegree ω i := by simp [e, degreeMatrix, Matrix.mulVec_diagonal]
    rw [heval, Real.norm_eq_abs, abs_of_nonneg (WeightedGraph.weightedDegree_nonneg hω i)] at hi
    exact hi.trans hle
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), ?_⟩
  rw [sum_norm_sq_degreeMatrix, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ i : V, (WeightedGraph.weightedDegree ω i) ^ 2
      ≤ ∑ _i : V, ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (degreeMatrix ω)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (WeightedGraph.weightedDegree_nonneg hω i)
          (hdeg_le i) 2
    _ = (Fintype.card V : ℝ) *
          ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (degreeMatrix ω)‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Complete 2-vertex unit-weight graph `K_2` on `Fin 2`. -/
def k2Weight (i j : Fin 2) : ℝ := if i ≠ j then 1 else 0

/-- `k2Weight` satisfies `WeightedGraph.IsGraphWeight`. -/
theorem isGraphWeight_k2Weight : WeightedGraph.IsGraphWeight k2Weight :=
  isGraphWeight_of_finite (fun _ _ ↦ by dsimp [k2Weight]; split_ifs <;> norm_num)
    (fun _ _ ↦ by simp [k2Weight, ne_comm]) (fun _ ↦ by simp [k2Weight])

private lemma weightedDegree_k2Weight (i : Fin 2) :
    WeightedGraph.weightedDegree k2Weight i = 1 := by
  rw [WeightedGraph.weightedDegree_def, tsum_fintype, Fin.sum_univ_two]
  fin_cases i <;> simp [k2Weight]

private lemma frobNorm_k2Weight : ‖adjacencyMatrix k2Weight‖ = Real.sqrt 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; congr 1
  simp only [Fin.sum_univ_two, adjacencyMatrix_apply, k2Weight, ne_eq, not_true_eq_false,
    ↓reduceIte, norm_zero, Real.rpow_two]; norm_num

/-- Counterexample on `K_2` disproving `‖Ω‖_F ≤ ‖D‖_{2→2}` (`√2 > 1`). -/
theorem erratum1_k2_frobNorm_gt_l2OpNorm_degreeMatrix :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (degreeMatrix k2Weight)‖ <
      ‖adjacencyMatrix k2Weight‖ := by
  have hD : degreeMatrix k2Weight = 1 := by
    ext i j; simp [degreeMatrix_apply, weightedDegree_k2Weight, Matrix.one_apply]
  have hDnorm : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (degreeMatrix k2Weight)‖ ≤ 1 := by
    rw [hD, map_one]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith [frobNorm_k2Weight]

/-- Counterexample on `K_2` disproving `‖D‖_{ℓ₁} ≤ ‖Ω‖_F` (`2 > √2`). -/
theorem erratum1_k2_entryL1Norm_degreeMatrix_gt_frobNorm :
    ‖adjacencyMatrix k2Weight‖ < matrixEntryL1Norm (degreeMatrix k2Weight) := by
  have hD : matrixEntryL1Norm (degreeMatrix k2Weight) = 2 := by
    rw [matrixEntryL1Norm_degreeMatrix isGraphWeight_k2Weight, Matrix.trace, Fin.sum_univ_two]
    simp [degreeMatrix_apply, weightedDegree_k2Weight]; norm_num
  have hsqrt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith [frobNorm_k2Weight]

/-- Star graph `K_{1,3}` on `Fin 4` with center `0` and leaves `1, 2, 3`. -/
def star3Weight (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then 1 else 0

/-- `star3Weight` satisfies `WeightedGraph.IsGraphWeight`. -/
theorem isGraphWeight_star3Weight : WeightedGraph.IsGraphWeight star3Weight :=
  isGraphWeight_of_finite (fun _ _ ↦ by dsimp [star3Weight]; split_ifs <;> norm_num)
    (fun _ _ ↦ by simp [star3Weight, or_comm]) (fun _ ↦ by simp [star3Weight])

/-- Counterexample on `K_{1,3}` disproving `‖D‖_{1→1} ≤ ‖Ω‖_F` (`3 > √6`). -/
theorem erratum1_star3_l1OpNorm_degreeMatrix_gt_frobNorm :
    ‖adjacencyMatrix star3Weight‖ < matrixL1OpNorm (degreeMatrix star3Weight) := by
  have hdeg0 : WeightedGraph.weightedDegree star3Weight 0 = 3 := by
    rw [WeightedGraph.weightedDegree_def, tsum_fintype, Fin.sum_univ_four]
    simp [star3Weight]; norm_num
  have hDge : (3 : ℝ) ≤ matrixL1OpNorm (degreeMatrix star3Weight) := by
    have hd := WeightedGraph.weightedDegree_nonneg isGraphWeight_star3Weight
    rw [degreeMatrix, matrixL1OpNorm_diagonal hd]
    let f : Fin 4 → ℝ≥0 := fun j ↦ ⟨WeightedGraph.weightedDegree star3Weight j, hd j⟩
    have h0 : (⟨3, by norm_num⟩ : ℝ≥0) = f 0 := Subtype.ext hdeg0.symm
    exact_mod_cast h0.le.trans (Finset.le_sup (Finset.mem_univ (0 : Fin 4)))
  have hOmega : ‖adjacencyMatrix star3Weight‖ = Real.sqrt 6 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; congr 1
    simp only [Fin.sum_univ_four, adjacencyMatrix_apply, star3Weight]; norm_num
  have hsqrt : Real.sqrt 6 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

end FrobeniusLaplacianAndNorms

/-! ### 3. Pixel Similarity Graph and Lexicographic Flattening -/

section PixelGraph

open scoped Matrix.Norms.Frobenius

/-- Spatial `ℓ_∞` grid distance `max |i₁ - j₁| |i₂ - j₂|` on `Fin n × Fin n`. -/
def gridLInfDist {n : ℕ} (p q : Fin n × Fin n) : ℕ :=
  max (max (p.1.val - q.1.val) (q.1.val - p.1.val))
    (max (p.2.val - q.2.val) (q.2.val - p.2.val))

@[simp, grind =]
lemma gridLInfDist_apply {n : ℕ} (p q : Fin n × Fin n) :
    gridLInfDist p q =
      max (max (p.1.val - q.1.val) (q.1.val - p.1.val))
        (max (p.2.val - q.2.val) (q.2.val - p.2.val)) := rfl

lemma gridLInfDist_self {n : ℕ} (p : Fin n × Fin n) : gridLInfDist p p = 0 := by
  simp [gridLInfDist]

lemma gridLInfDist_symm {n : ℕ} (p q : Fin n × Fin n) : gridLInfDist p q = gridLInfDist q p := by
  simp only [gridLInfDist]; rw [max_comm (p.1.val - q.1.val), max_comm (p.2.val - q.2.val)]

/-- Pixel similarity weight on `Fin n × Fin n`:
`exp(-(xStar p - xStar q)^2 / σ)` if `p ≠ q` and `gridLInfDist p q ≤ R`, and `0` otherwise. -/
noncomputable def pixelWeight {n : ℕ} (xStar : Fin n × Fin n → ℝ) (σ : ℝ) (R : ℕ)
    (p q : Fin n × Fin n) : ℝ :=
  if p ≠ q ∧ gridLInfDist p q ≤ R then Real.exp (-((xStar p - xStar q) ^ 2) / σ) else 0

@[simp, grind =]
lemma pixelWeight_apply {n : ℕ} (xStar : Fin n × Fin n → ℝ) (σ : ℝ) (R : ℕ)
    (p q : Fin n × Fin n) :
    pixelWeight xStar σ R p q =
      if p ≠ q ∧ gridLInfDist p q ≤ R then Real.exp (-((xStar p - xStar q) ^ 2) / σ) else 0 :=
  rfl

/-- `pixelWeight xStar σ R` is a valid graph weight on `Fin n × Fin n`. -/
theorem isGraphWeight_pixelWeight {n : ℕ} (xStar : Fin n × Fin n → ℝ) (σ : ℝ) (R : ℕ) :
    WeightedGraph.IsGraphWeight (pixelWeight xStar σ R) := by
  refine isGraphWeight_of_finite (fun p q ↦ by dsimp [pixelWeight]; split_ifs <;> positivity)
    (fun p q ↦ ?_) (fun p ↦ by simp [pixelWeight])
  have hcond : (p ≠ q ∧ gridLInfDist p q ≤ R) ↔ (q ≠ p ∧ gridLInfDist q p ≤ R) := by
    rw [ne_comm, gridLInfDist_symm]
  dsimp only [pixelWeight]; split_ifs with h1 h2 h2
  · congr 2; ring
  · exact (h2 (hcond.mp h1)).elim
  · exact (h1 (hcond.mpr h2)).elim
  · rfl

/-- For `σ > 0`, every edge weight of `pixelWeight` lies in `[0, 1]`. -/
theorem pixelWeight_le_one {n : ℕ} (xStar : Fin n × Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ) (R : ℕ)
    (p q : Fin n × Fin n) : pixelWeight xStar σ R p q ≤ 1 := by
  dsimp only [pixelWeight]; split_ifs
  · rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hσ.le
  · norm_num

/-- Lexicographic order agreement for `finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)`. -/
theorem finProdFinEquiv_lt_iff_lex {n : ℕ} (p q : Fin n × Fin n) :
    (finProdFinEquiv p : ℕ) < finProdFinEquiv q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  change p.2.val + n * p.1.val < q.2.val + n * q.1.val ↔
    p.1.val < q.1.val ∨ (p.1 = q.1 ∧ p.2.val < q.2.val)
  constructor
  · intro h; rcases lt_trichotomy p.1.val q.1.val with h1 | h1 | h1
    · exact Or.inl h1
    · have hp1 : p.1 = q.1 := Fin.ext h1; refine Or.inr ⟨hp1, ?_⟩
      rw [hp1] at h; exact Nat.lt_of_add_lt_add_right h
    · have : (q.1.val + 1) * n ≤ p.1.val * n := Nat.mul_le_mul_right n h1
      nlinarith [q.2.isLt]
  · rintro (h1 | ⟨h1, h2⟩)
    · have : (p.1.val + 1) * n ≤ q.1.val * n := Nat.mul_le_mul_right n h1
      nlinarith [p.2.isLt]
    · rw [h1]; exact Nat.add_lt_add_right h2 _

/-- Lexicographically flattened pixel similarity weight on `Fin (n * n)`. -/
noncomputable def pixelWeightFlat {n : ℕ} (xStar : Fin (n * n) → ℝ) (σ : ℝ) (R : ℕ)
    (i j : Fin (n * n)) : ℝ :=
  pixelWeight (xStar ∘ finProdFinEquiv) σ R (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)

@[simp, grind =]
lemma pixelWeightFlat_apply {n : ℕ} (xStar : Fin (n * n) → ℝ) (σ : ℝ) (R : ℕ)
    (i j : Fin (n * n)) :
    pixelWeightFlat xStar σ R i j =
      pixelWeight (xStar ∘ finProdFinEquiv) σ R
        (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := rfl

/-- `pixelWeightFlat xStar σ R` is a valid graph weight on `Fin (n * n)`. -/
theorem isGraphWeight_pixelWeightFlat {n : ℕ} (xStar : Fin (n * n) → ℝ) (σ : ℝ) (R : ℕ) :
    WeightedGraph.IsGraphWeight (pixelWeightFlat xStar σ R) :=
  have hw := isGraphWeight_pixelWeight (xStar ∘ finProdFinEquiv) σ R
  isGraphWeight_of_finite (fun _ _ ↦ hw.nonneg _ _) (fun _ _ ↦ hw.symm _ _)
    (fun _ ↦ hw.diag _)

/-- Nondegeneracy of the pixel adjacency matrix: `0 < ‖Ω‖_F` whenever `2 ≤ n` and `1 ≤ R`. -/
theorem frobNorm_adjacencyMatrix_pixelWeight_pos {n : ℕ} (hn : 2 ≤ n) {R : ℕ} (hR : 1 ≤ R)
    (xStar : Fin n × Fin n → ℝ) (σ : ℝ) : 0 < ‖adjacencyMatrix (pixelWeight xStar σ R)‖ := by
  let p : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let q : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hpq : p ≠ q := fun h ↦ by
    have := congrArg (fun z : Fin n × Fin n ↦ z.2.val) h; norm_num [p, q] at this
  have hpos : 0 < pixelWeight xStar σ R p q := by
    dsimp only [pixelWeight]; split_ifs with hc
    · exact Real.exp_pos _
    · exact (hc ⟨hpq, by simp [gridLInfDist, p, q]; omega⟩).elim
  have hle : |adjacencyMatrix (pixelWeight xStar σ R) p q| ≤
      ‖adjacencyMatrix (pixelWeight xStar σ R)‖ := by
    rw [← Real.norm_eq_abs]; exact Matrix.norm_apply_le_frobenius_norm _ p q
  rw [adjacencyMatrix_apply, abs_of_pos hpos] at hle; exact hpos.trans_le hle

private lemma frobNorm_adjacencyMatrix_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (ω : α → α → ℝ) :
    ‖adjacencyMatrix (fun i j ↦ ω (e.symm i) (e.symm j))‖ = ‖adjacencyMatrix ω‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]; congr 1
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Flattened pixel adjacency norm positivity: `0 < ‖Ω_flat‖_F` for `2 ≤ n` and `1 ≤ R`. -/
theorem frobNorm_adjacencyMatrix_pixelWeightFlat_pos {n : ℕ} (hn : 2 ≤ n) {R : ℕ} (hR : 1 ≤ R)
    (xStar : Fin (n * n) → ℝ) (σ : ℝ) : 0 < ‖adjacencyMatrix (pixelWeightFlat xStar σ R)‖ := by
  change 0 < ‖adjacencyMatrix (fun i j ↦ pixelWeight (xStar ∘ finProdFinEquiv) σ R
    (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))‖
  rw [frobNorm_adjacencyMatrix_reindex]; exact frobNorm_adjacencyMatrix_pixelWeight_pos hn hR _ σ

/-- Pixel-similarity Frobenius graph Laplacian on `Fin n × Fin n`. -/
noncomputable def pixelGraphLaplacian {n : ℕ} (xStar : Fin n × Fin n → ℝ) (σ : ℝ) (R : ℕ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ := frobGraphLaplacian (pixelWeight xStar σ R)

/-- Flattened lexicographic pixel-similarity Frobenius graph Laplacian on `Fin (n * n)`. -/
noncomputable def pixelGraphLaplacianFlat {n : ℕ} (xStar : Fin (n * n) → ℝ) (σ : ℝ) (R : ℕ) :
    Matrix (Fin (n * n)) (Fin (n * n)) ℝ := frobGraphLaplacian (pixelWeightFlat xStar σ R)

@[simp, grind =]
lemma pixelGraphLaplacianFlat_apply {n : ℕ} (xStar : Fin (n * n) → ℝ) (σ : ℝ) (R : ℕ)
    (i j : Fin (n * n)) :
    pixelGraphLaplacianFlat xStar σ R i j =
      (‖adjacencyMatrix (pixelWeightFlat xStar σ R)‖)⁻¹ *
        unnormalizedGraphLaplacian (pixelWeightFlat xStar σ R) i j := rfl

/-- Nondegeneracy of `pixelGraphLaplacianFlat`: for `2 ≤ n` and `1 ≤ R`, it is nonzero. -/
theorem pixelGraphLaplacianFlat_ne_zero {n : ℕ} (hn : 2 ≤ n) (xStar : Fin (n * n) → ℝ)
    (σ : ℝ) {R : ℕ} (hR : 1 ≤ R) : pixelGraphLaplacianFlat xStar σ R ≠ 0 := by
  intro h0
  let p : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let q : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hpq : p ≠ q := fun h ↦ by
    have := congrArg (fun z : Fin n × Fin n ↦ z.2.val) h; norm_num [p, q] at this
  have hne : finProdFinEquiv p ≠ finProdFinEquiv q := fun h ↦ hpq (finProdFinEquiv.injective h)
  have hw_pos : 0 < pixelWeightFlat xStar σ R (finProdFinEquiv p) (finProdFinEquiv q) := by
    rw [pixelWeightFlat, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    dsimp only [pixelWeight]; split_ifs with hc
    · exact Real.exp_pos _
    · exact (hc ⟨hpq, by simp [gridLInfDist, p, q]; omega⟩).elim
  have hnorm_pos : 0 < ‖adjacencyMatrix (pixelWeightFlat xStar σ R)‖ :=
    frobNorm_adjacencyMatrix_pixelWeightFlat_pos hn hR xStar σ
  have hentry := congrFun₂ h0 (finProdFinEquiv p) (finProdFinEquiv q)
  simp only [pixelGraphLaplacianFlat_apply, unnormalizedGraphLaplacian_apply, hne, ite_false,
    zero_sub, Matrix.zero_apply, mul_eq_zero, inv_eq_zero, neg_eq_zero] at hentry
  exact hentry.elim hnorm_pos.ne' hw_pos.ne'

/-- `pixelGraphLaplacian xStar σ R` is symmetric. -/
theorem isSymm_pixelGraphLaplacian {n : ℕ} (xStar : Fin n × Fin n → ℝ) (σ : ℝ) (R : ℕ) :
    (pixelGraphLaplacian xStar σ R).IsSymm :=
  isSymm_frobGraphLaplacian (isGraphWeight_pixelWeight xStar σ R).symm

/-- `pixelGraphLaplacian xStar σ R` is positive semidefinite. -/
theorem posSemidef_pixelGraphLaplacian {n : ℕ} (xStar : Fin n × Fin n → ℝ) (σ : ℝ) (R : ℕ) :
    (pixelGraphLaplacian xStar σ R).PosSemidef :=
  posSemidef_frobGraphLaplacian (isGraphWeight_pixelWeight xStar σ R)

/-- `pixelGraphLaplacianFlat xStar σ R` is symmetric. -/
theorem isSymm_pixelGraphLaplacianFlat {n : ℕ} (xStar : Fin (n * n) → ℝ) (σ : ℝ) (R : ℕ) :
    (pixelGraphLaplacianFlat xStar σ R).IsSymm :=
  isSymm_frobGraphLaplacian (isGraphWeight_pixelWeightFlat xStar σ R).symm

/-- `pixelGraphLaplacianFlat xStar σ R` is positive semidefinite. -/
theorem posSemidef_pixelGraphLaplacianFlat {n : ℕ} (xStar : Fin (n * n) → ℝ) (σ : ℝ) (R : ℕ) :
    (pixelGraphLaplacianFlat xStar σ R).PosSemidef :=
  posSemidef_frobGraphLaplacian (isGraphWeight_pixelWeightFlat xStar σ R)

private lemma eq_const_of_grid_steps {n : ℕ} {x : Fin n × Fin n → ℝ}
    (hx : ∀ i j : ℕ, ∀ (hi : i < n) (hj : j + 1 < n),
      x (⟨i, hi⟩, ⟨j, by omega⟩) = x (⟨i, hi⟩, ⟨j + 1, hj⟩))
    (hy : ∀ i j : ℕ, ∀ (hi : i + 1 < n) (hj : j < n),
      x (⟨i, by omega⟩, ⟨j, hj⟩) = x (⟨i + 1, hi⟩, ⟨j, hj⟩))
    (p q : Fin n × Fin n) : x p = x q := by
  have hcol : ∀ (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n),
      x (⟨i, hi⟩, ⟨0, by omega⟩) = x (⟨i, hi⟩, ⟨j, hj⟩) := fun i hi j ↦ by
    induction j with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact (ih (by omega)).trans (hx i k hi hk)
  have hrow : ∀ (i : ℕ) (hi : i < n),
      x (⟨0, by omega⟩, ⟨0, by omega⟩) = x (⟨i, hi⟩, ⟨0, by omega⟩) := fun i ↦ by
    induction i with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact (ih (by omega)).trans (hy k 0 hk (by omega))
  have h0 : ∀ r : Fin n × Fin n, x (⟨0, p.1.pos⟩, ⟨0, p.1.pos⟩) = x r := fun r ↦
    (hrow r.1.val r.1.isLt).trans (hcol r.1.val r.1.isLt r.2.val r.2.isLt)
  exact (h0 p).symm.trans (h0 q)

/-- Exact kernel characterization of `pixelGraphLaplacian`: for `1 ≤ R`,
`L_ω *ᵥ x = 0` iff `x` is constant. -/
theorem pixelGraphLaplacian_mulVec_eq_zero_iff {n : ℕ} (xStar : Fin n × Fin n → ℝ) (σ : ℝ)
    {R : ℕ} (hR : 1 ≤ R) (x : Fin n × Fin n → ℝ) :
    pixelGraphLaplacian xStar σ R *ᵥ x = 0 ↔ ∀ p q : Fin n × Fin n, x p = x q := by
  constructor
  · intro h0 p q; rcases le_or_gt n 1 with hn1 | hn2
    · exact congrArg x (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · have hnorm := frobNorm_adjacencyMatrix_pixelWeight_pos hn2 hR xStar σ
      have hunnorm : unnormalizedGraphLaplacian (pixelWeight xStar σ R) *ᵥ x = 0 := by
        have hs := congrArg (fun v ↦ ‖adjacencyMatrix (pixelWeight xStar σ R)‖ • v) h0
        rw [pixelGraphLaplacian, frobGraphLaplacian, Matrix.smul_mulVec, smul_smul,
          mul_inv_cancel₀ hnorm.ne', one_smul, smul_zero] at hs; exact hs
      have henergy : ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n,
          pixelWeight xStar σ R a b * (x a - x b) ^ 2 = 0 := by
        have hd := dotProduct_unnormalizedGraphLaplacian_mulVec
          (isGraphWeight_pixelWeight xStar σ R).symm x
        rw [hunnorm, dotProduct_zero] at hd; linarith
      have hstep : ∀ a b : Fin n × Fin n, gridLInfDist a b ≤ 1 → a ≠ b → x a = x b := by
        intro a b hab hne
        have ha := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
          mul_nonneg ((isGraphWeight_pixelWeight xStar σ R).nonneg u v) (sq_nonneg _)).mp
          henergy a (Finset.mem_univ a)
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
          mul_nonneg ((isGraphWeight_pixelWeight xStar σ R).nonneg a v) (sq_nonneg _)).mp
          ha b (Finset.mem_univ b)
        have hwpos : 0 < pixelWeight xStar σ R a b := by
          dsimp only [pixelWeight]; split_ifs with hc
          · exact Real.exp_pos _
          · exact (hc ⟨hne, hab.trans hR⟩).elim
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hwpos.ne'))
      refine eq_const_of_grid_steps (fun i j hi hj ↦ ?_) (fun i j hi hj ↦ ?_) p q
      · exact hstep _ _ (by simp [gridLInfDist])
          (fun h ↦ by have := Fin.ext_iff.mp (congrArg Prod.snd h); norm_num at this)
      · exact hstep _ _ (by simp [gridLInfDist])
          (fun h ↦ by have := Fin.ext_iff.mp (congrArg Prod.fst h); norm_num at this)
  · intro hconst
    obtain ⟨c, hc⟩ : ∃ c : ℝ, x = fun _ ↦ c := by
      rcases isEmpty_or_nonempty (Fin n × Fin n) with he | ⟨⟨p₀⟩⟩
      · exact ⟨0, funext fun p ↦ (he.false p).elim⟩
      · exact ⟨x p₀, funext fun p ↦ hconst p p₀⟩
    rw [hc, pixelGraphLaplacian, frobGraphLaplacian_mulVec_const]

/-- Flattened kernel characterization: for `1 ≤ R`,
`pixelGraphLaplacianFlat xStar σ R *ᵥ x = 0 ↔ ∀ i j, x i = x j`. -/
theorem pixelGraphLaplacianFlat_mulVec_eq_zero_iff {n : ℕ} (xStar : Fin (n * n) → ℝ) (σ : ℝ)
    {R : ℕ} (hR : 1 ≤ R) (x : Fin (n * n) → ℝ) :
    pixelGraphLaplacianFlat xStar σ R *ᵥ x = 0 ↔ ∀ i j : Fin (n * n), x i = x j := by
  have hnorm : ‖adjacencyMatrix (pixelWeightFlat xStar σ R)‖ =
      ‖adjacencyMatrix (pixelWeight (xStar ∘ finProdFinEquiv) σ R)‖ :=
    frobNorm_adjacencyMatrix_reindex finProdFinEquiv (pixelWeight (xStar ∘ finProdFinEquiv) σ R)
  have heq : pixelGraphLaplacianFlat xStar σ R =
      Matrix.reindex finProdFinEquiv finProdFinEquiv
        (pixelGraphLaplacian (xStar ∘ finProdFinEquiv) σ R) := by
    ext i j
    have hdeg : WeightedGraph.weightedDegree (pixelWeightFlat xStar σ R) i =
        WeightedGraph.weightedDegree (pixelWeight (xStar ∘ finProdFinEquiv) σ R)
          (finProdFinEquiv.symm i) := by
      simp only [WeightedGraph.weightedDegree_def, tsum_fintype, pixelWeightFlat]
      exact (finProdFinEquiv (m := n) (n := n)).symm.sum_comp fun q : Fin n × Fin n ↦
        pixelWeight (xStar ∘ finProdFinEquiv) σ R (finProdFinEquiv.symm i) q
    simp only [pixelGraphLaplacianFlat, pixelGraphLaplacian, frobGraphLaplacian,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
      unnormalizedGraphLaplacian_apply, hnorm, hdeg, finProdFinEquiv.symm.injective.eq_iff,
      pixelWeightFlat]
  have hmul : Matrix.reindex finProdFinEquiv finProdFinEquiv
      (pixelGraphLaplacian (xStar ∘ finProdFinEquiv) σ R) *ᵥ x =
      (pixelGraphLaplacian (xStar ∘ finProdFinEquiv) σ R *ᵥ (x ∘ finProdFinEquiv)) ∘
        finProdFinEquiv.symm := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact ((finProdFinEquiv (m := n) (n := n)).sum_comp fun j ↦
      pixelGraphLaplacian (xStar ∘ finProdFinEquiv) σ R (finProdFinEquiv.symm i)
        (finProdFinEquiv.symm j) * x j).symm.trans (Finset.sum_congr rfl fun q _ ↦ by simp)
  have hzero : (pixelGraphLaplacian (xStar ∘ finProdFinEquiv) σ R *ᵥ (x ∘ finProdFinEquiv)) ∘
      finProdFinEquiv.symm = 0 ↔
      pixelGraphLaplacian (xStar ∘ finProdFinEquiv) σ R *ᵥ (x ∘ finProdFinEquiv) = 0 :=
    ⟨fun h ↦ funext fun p ↦ by simpa using congrFun h (finProdFinEquiv p),
     fun h ↦ by rw [h]; rfl⟩
  rw [heq, hmul, hzero, pixelGraphLaplacian_mulVec_eq_zero_iff (xStar ∘ finProdFinEquiv) σ hR]
  exact ⟨fun h i j ↦ by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        h (finProdFinEquiv.symm i) (finProdFinEquiv.symm j),
    fun h p q ↦ h (finProdFinEquiv p) (finProdFinEquiv q)⟩

end PixelGraph

end Papers.arxiv_2102_10327
