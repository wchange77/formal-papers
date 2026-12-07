module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. T. Ma, K. C. Huang, X. K. Jiang, M. L.
   Wang, X. Yao, R. H. Chen, G. Zhang, Z. L. Shao, "CS-PQ: Cache-Friendly SIMD Product
   Quantization for Large-Scale ANNS Index Construction", arXiv:2605.25521,
   https://arxiv.org/abs/2605.25521. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_25521.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ranking-Oriented Distance Reformulation and Correctness

This module formalizes the algebraic expansion, ranking invariance, transformed score,
offline/online decomposition, and exact correctness proof from Ma et al., *CS-PQ: Cache-Friendly
SIMD Product Quantization for Large-Scale ANNS Index Construction* (`arXiv:2605.25521`, Section 2.1,
Section 3.2 Eq. (5), and Section 4.4 `sec:stage1`).

## Main results

* `Papers.arxiv_2605_25521.sqDist_eq_expand`: squared Euclidean distance expansion
  `‖v - c‖² = ‖v‖² + ‖c‖² - 2 ⟨v, c⟩` (Eq. (5), `eq:l2-expand`).
* `Papers.arxiv_2605_25521.sqDist_eq_norm_sq_add_two_mul_rankingScore`: exact affine relation
  `D_k = ‖v‖² + 2 S_k` (Section 4.4, Correctness).
* `Papers.arxiv_2605_25521.sqDist_lt_iff_rankingScore_lt`: strict order preservation
  `D_i < D_j ↔ S_i < S_j` (Section 4.4, Correctness).
* `Papers.arxiv_2605_25521.detArgMin_sqDist_sub_const` and
  `Papers.arxiv_2605_25521.argMinSet_sqDist_sub_const`: ranking invariance under subtracting any
  centroid-independent term `α(v)` (`eq:ranking-invariance`).
* `Papers.arxiv_2605_25521.detArgMin_sqDist_eq_no_vecNorm`: elimination of `‖v‖²`
  (`eq:score-no-v2`).
* `Papers.arxiv_2605_25521.subspaceEncodeReformulated_eq_subspaceEncode` and
  `Papers.arxiv_2605_25521.pqEncodeReformulated_eq_pqEncode`: exact PQ code identity between the
  reformulated score and baseline squared Euclidean distance (Section 4.4, Correctness).
* `Papers.arxiv_2605_25521.pqEncode_minimizes_sqDist`: global Cartesian-product squared
  quantization error optimality of per-subspace PQ encoding (Section 2.1).
-/

public section

namespace Papers.arxiv_2605_25521

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Ranking invariance (set of minimizers): subtracting any centroid-independent quantity `α`
does not change the set of nearest centroids (Section 4.4, Eq. `eq:ranking-invariance`). -/
theorem argMinSet_sqDist_sub_const {K : ℕ} (C : Fin K → E) (v : E) (α : ℝ) :
    argMinSet (fun l ↦ ‖v - C l‖ ^ 2 - α) = argMinSet (fun l ↦ ‖v - C l‖ ^ 2) :=
  argMinSet_sub_const (fun l ↦ ‖v - C l‖ ^ 2) α

/-- Ranking invariance (deterministic tie-broken argmin): subtracting any centroid-independent
quantity `α` does not change the selected centroid (Section 4.4, Eq. `eq:ranking-invariance`). -/
theorem detArgMin_sqDist_sub_const {K : ℕ} [NeZero K] (C : Fin K → E) (v : E) (α : ℝ) :
    detArgMin (fun l ↦ ‖v - C l‖ ^ 2 - α) = detArgMin (fun l ↦ ‖v - C l‖ ^ 2) :=
  detArgMin_sub_const (fun l ↦ ‖v - C l‖ ^ 2) α

end NormedGroup

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Standard squared Euclidean distance expansion `‖v - c‖² = ‖v‖² + ‖c‖² - 2 ⟨v, c⟩`
(Section 3.2 Eq. (5); Section 4.4 Eq. `eq:l2-expand`). -/
theorem sqDist_eq_expand (v c : E) :
    ‖v - c‖ ^ 2 = ‖v‖ ^ 2 + ‖c‖ ^ 2 - 2 * inner ℝ v c := by
  rw [norm_sub_sq_real]
  ring

/-- Exact affine identity relating squared Euclidean distance `D_k = ‖v - c_k‖²` to the
ranking-oriented transformed score `S_k = (1/2) ‖c_k‖² - ⟨v, c_k⟩`:
`D_k = ‖v‖² + 2 S_k` (Section 4.4, Correctness). -/
theorem sqDist_eq_norm_sq_add_two_mul_rankingScore (v c : E) :
    ‖v - c‖ ^ 2 = ‖v‖ ^ 2 + 2 * rankingScore v c := by
  rw [sqDist_eq_expand, rankingScore_eq_bias_sub_inner (C := fun _ : Fin 1 ↦ c) v 0,
    centroidBias_eq]
  ring

/-- Strict ranking equivalence: for any two centroids `c₁, c₂`, `D₁ < D₂ ↔ S₁ < S₂`
(Section 4.4, Correctness). -/
theorem sqDist_lt_iff_rankingScore_lt (v c₁ c₂ : E) :
    ‖v - c₁‖ ^ 2 < ‖v - c₂‖ ^ 2 ↔ rankingScore v c₁ < rankingScore v c₂ := by
  rw [sqDist_eq_norm_sq_add_two_mul_rankingScore v c₁,
    sqDist_eq_norm_sq_add_two_mul_rankingScore v c₂]
  constructor <;> intro h <;> linarith

/-- Weak ranking equivalence: `D₁ ≤ D₂ ↔ S₁ ≤ S₂` (Section 4.4, Correctness). -/
theorem sqDist_le_iff_rankingScore_le (v c₁ c₂ : E) :
    ‖v - c₁‖ ^ 2 ≤ ‖v - c₂‖ ^ 2 ↔ rankingScore v c₁ ≤ rankingScore v c₂ := by
  rw [sqDist_eq_norm_sq_add_two_mul_rankingScore v c₁,
    sqDist_eq_norm_sq_add_two_mul_rankingScore v c₂]
  constructor <;> intro h <;> linarith

/-- Tie equivalence: `D₁ = D₂ ↔ S₁ = S₂` (Section 4.4, Correctness). -/
theorem sqDist_eq_iff_rankingScore_eq (v c₁ c₂ : E) :
    ‖v - c₁‖ ^ 2 = ‖v - c₂‖ ^ 2 ↔ rankingScore v c₁ = rankingScore v c₂ := by
  rw [sqDist_eq_norm_sq_add_two_mul_rankingScore v c₁,
    sqDist_eq_norm_sq_add_two_mul_rankingScore v c₂]
  constructor <;> intro h <;> linarith

/-- Eliminating `‖v‖²` by setting `α(v) = ‖v‖²` preserves the set of nearest centroids
(Section 4.4, Eq. `eq:score-no-v2`). -/
theorem argMinSet_sqDist_eq_no_vecNorm {K : ℕ} (C : Fin K → E) (v : E) :
    argMinSet (fun l ↦ ‖v - C l‖ ^ 2) = argMinSet (fun l ↦ ‖C l‖ ^ 2 - 2 * inner ℝ v (C l)) := by
  rw [← argMinSet_sqDist_sub_const C v (‖v‖ ^ 2)]
  congr 1
  funext l
  rw [sqDist_eq_expand]
  ring

/-- Eliminating `‖v‖²` by setting `α(v) = ‖v‖²` preserves the deterministic argmin
(Section 4.4, Eq. `eq:score-no-v2`). -/
theorem detArgMin_sqDist_eq_no_vecNorm {K : ℕ} [NeZero K] (C : Fin K → E) (v : E) :
    detArgMin (fun l ↦ ‖v - C l‖ ^ 2) = detArgMin (fun l ↦ ‖C l‖ ^ 2 - 2 * inner ℝ v (C l)) := by
  rw [← detArgMin_sqDist_sub_const C v (‖v‖ ^ 2)]
  refine detArgMin_congr fun l ↦ ?_
  rw [sqDist_eq_expand]
  ring

/-- The set of minimizers of the transformed ranking score equals the set of nearest centroids
under squared Euclidean distance (Section 4.4, Correctness). -/
theorem argMinSet_rankingScore_eq_sqDist {K : ℕ} (C : Fin K → E) (v : E) :
    argMinSet (fun l ↦ rankingScore v (C l)) = argMinSet (fun l ↦ ‖v - C l‖ ^ 2) :=
  argMinSet_congr_order fun i j ↦ (sqDist_lt_iff_rankingScore_lt v (C i) (C j)).symm

/-- Exact correctness of the ranking-oriented subspace PQ encoder: minimizing `rankingScore`
produces the exact same deterministic centroid index as minimizing squared Euclidean distance
for every vector `v` and codebook `C` (Section 4.4, Correctness). -/
theorem subspaceEncodeReformulated_eq_subspaceEncode {K : ℕ} [NeZero K] (C : Fin K → E) (v : E) :
    subspaceEncodeReformulated C v = subspaceEncode C v := by
  rw [subspaceEncodeReformulated_eq_detArgMin, subspaceEncode_eq_detArgMin]
  exact detArgMin_congr_order fun i j ↦ (sqDist_lt_iff_rankingScore_lt v (C i) (C j)).symm

/-- Offline/online separation: baseline subspace PQ encoding equals minimizing
`centroidBias C l - inner ℝ v (C l)` (Section 4.4, Offline and online computation). -/
theorem subspaceEncode_eq_detArgMin_bias_sub_inner {K : ℕ} [NeZero K] (C : Fin K → E) (v : E) :
    subspaceEncode C v = detArgMin (fun l ↦ centroidBias C l - inner ℝ v (C l)) := by
  rw [← subspaceEncodeReformulated_eq_subspaceEncode, subspaceEncodeReformulated_eq_detArgMin]
  exact detArgMin_congr fun l ↦ rankingScore_eq_bias_sub_inner C v l

end InnerProductSpace

section FullPQ

variable {M d_s K : ℕ} [NeZero K]

/-- Full vector PQ encoding equivalence: applying the ranking-oriented reformulation to every
subspace produces identical PQ codes to baseline squared-distance PQ encoding
(Section 4.4, Correctness). -/
theorem pqEncodeReformulated_eq_pqEncode (C : PQCodebook M d_s K)
    (v : EuclideanSpace ℝ (Fin (M * d_s))) :
    pqEncodeReformulated C v = pqEncode C v := by
  funext j
  rw [pqEncodeReformulated_apply, pqEncode_apply]
  exact subspaceEncodeReformulated_eq_subspaceEncode (C j) (subvector v j)

/-- Per-subspace PQ encoding globally minimizes squared Euclidean reconstruction error over the
entire Cartesian-product codebook `C^(1) × ⋯ × C^(M)` (Section 2.1). -/
theorem pqEncode_minimizes_sqDist (C : PQCodebook M d_s K)
    (v : EuclideanSpace ℝ (Fin (M * d_s))) (z : Fin M → Fin K) :
    ‖v - pqReconstruct C (pqEncode C v)‖ ^ 2 ≤ ‖v - pqReconstruct C z‖ ^ 2 := by
  rw [norm_sub_sq_eq_sum_subvector, norm_sub_sq_eq_sum_subvector]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [subvector_pqReconstruct, subvector_pqReconstruct, pqEncode_apply]
  exact subspaceEncode_le (C j) (subvector v j) (z j)

/-- Reformulated PQ encoding globally minimizes squared Euclidean reconstruction error over all
PQ codewords `z : Fin M → Fin K`. -/
theorem pqEncodeReformulated_minimizes_sqDist (C : PQCodebook M d_s K)
    (v : EuclideanSpace ℝ (Fin (M * d_s))) (z : Fin M → Fin K) :
    ‖v - pqReconstruct C (pqEncodeReformulated C v)‖ ^ 2 ≤ ‖v - pqReconstruct C z‖ ^ 2 := by
  rw [pqEncodeReformulated_eq_pqEncode]
  exact pqEncode_minimizes_sqDist C v z

end FullPQ

section FullPQGeneral

variable {M d_s K : ℕ}

/-- A PQ codeword `z` globally minimizes squared reconstruction error iff each subspace code
`z j` minimizes squared Euclidean distance in subspace `j`. -/
theorem pqReconstruct_isMinimizer_iff (C : PQCodebook M d_s K)
    (v : EuclideanSpace ℝ (Fin (M * d_s))) (z : Fin M → Fin K) :
    (∀ z' : Fin M → Fin K, ‖v - pqReconstruct C z‖ ^ 2 ≤ ‖v - pqReconstruct C z'‖ ^ 2) ↔
      ∀ j : Fin M, z j ∈ argMinSet (fun l ↦ ‖subvector v j - C j l‖ ^ 2) := by
  constructor
  · intro hmin j
    rw [mem_argMinSet_iff]
    intro l
    classical
    let z' : Fin M → Fin K := Function.update z j l
    have hle := hmin z'
    rw [norm_sub_sq_eq_sum_subvector, norm_sub_sq_eq_sum_subvector] at hle
    simp only [subvector_pqReconstruct] at hle
    have hsub : ∀ i : Fin M, i ≠ j →
        ‖subvector v i - C i (z' i)‖ ^ 2 = ‖subvector v i - C i (z i)‖ ^ 2 := by
      intro i hij
      simp only [z', Function.update_of_ne hij]
    have hsplit : ∀ f : Fin M → ℝ, ∑ i : Fin M, f i =
        f j + ∑ i ∈ Finset.univ.erase j, f i := fun f ↦
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)).symm
    rw [hsplit (fun i ↦ ‖subvector v i - C i (z i)‖ ^ 2),
      hsplit (fun i ↦ ‖subvector v i - C i (z' i)‖ ^ 2)] at hle
    have hrest : ∑ i ∈ Finset.univ.erase j, ‖subvector v i - C i (z' i)‖ ^ 2 =
        ∑ i ∈ Finset.univ.erase j, ‖subvector v i - C i (z i)‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ hsub i (Finset.ne_of_mem_erase hi)
    rw [hrest] at hle
    have hzj : z' j = l := Function.update_self j l z
    rw [hzj] at hle
    linarith
  · intro hj z'
    rw [norm_sub_sq_eq_sum_subvector, norm_sub_sq_eq_sum_subvector]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [subvector_pqReconstruct, subvector_pqReconstruct]
    exact (mem_argMinSet_iff _ _).mp (hj j) (z' j)

end FullPQGeneral

end Papers.arxiv_2605_25521
