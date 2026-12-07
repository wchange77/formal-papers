/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiang Zhou, Dewei Li, Furong Gao,
   "Optimal Synchronization Control for Heterogeneous Multi-Agent Systems: Online Adaptive
   Learning Solutions", arXiv:2011.05663 (v1), https://arxiv.org/abs/2011.05663. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05663.Defs
import PaperLib.Analysis.ODE.HyperbolicLinear
import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Communication Graph Laplacian, Compensator Hurwitz Stability, and Lemma 1

This module proves the Laplacian block decomposition, directed acyclic graph topological
ordering, lower-triangular structure of the follower matrix `H`, Hurwitz stability of the
distributed compensator matrix `I_N ⊗ S + (Λ H) ⊗ I_q`, and asymptotic convergence of the
distributed compensator (Lemma 1 of `arXiv:2011.05663v1`).

## Main declarations

- `Papers.arxiv_2011_05663.followerHMatrix_eq_add`: block identity `H = A_0 + L_s` (Eq. (7)).
- `Papers.arxiv_2011_05663.laplacianMatrix_zero_row_of_no_incoming_leader`: vanishing first row
  and `-A_0 1_N` first column of `L` when the leader receives no incoming edges.
- `Papers.arxiv_2011_05663.irrefl_adj_of_assumption5`: absence of self-loops under Assumption 5.
- `Papers.arxiv_2011_05663.follower_inDegree_pos_of_assumption5`: positivity of follower
  in-degrees `d_i > 0` under Assumption 5.
- `Papers.arxiv_2011_05663.exists_topological_perm_of_assumption5`: existence of a topological
  ordering permutation `σ` of follower agents under Assumption 5.
- `Papers.arxiv_2011_05663.followerHMatrix_submatrix_blockTriangular`: lower-triangularity of
  `H` under `σ` with diagonal entries `d_{σ(i)} > 0`.
- `Papers.arxiv_2011_05663.re_eigenvalue_le_maxEigenvalueRe`: upper bound `Re(μ) ≤ λ_M(S)` for
  every eigenvalue `μ` of `S`.
- `Papers.arxiv_2011_05663.compensatorMatrix_isHurwitzStable`: Hurwitz stability of
  `I_N ⊗ S + (Λ H) ⊗ I_q` under Assumption 5 and `α_i d_i + λ_M(S) < 0`.
- `Papers.arxiv_2011_05663.lemma1_compensator_asymptotic_convergence` and
  `Papers.arxiv_2011_05663.lemma1_compensator_asymptotic_convergence_of_assumptions1To5`:
  asymptotic convergence `lim_{t → ∞} (ξ_i(t) - w(t)) = 0` (Lemma 1).

## Source correspondence

Corresponds to `template.tex` (`arXiv:2011.05663v1`), Sections 2–3:
- Laplacian block decomposition (`template.tex` lines 194–201, Eq. (7)).
- Assumption 5 and topological ordering (`template.tex` lines 206–212).
- Distributed compensator and Lemma 1 (`template.tex` lines 235–279, Eqs. (11)–(14)).

## Formalization notes

None in this module; Lemma 1 holds under the stated hypotheses (`template.tex` line 277 contains
a minor typographical reference to "Assumption 3" where Assumption 5 is used for `H`).
-/

public section

noncomputable section

open Filter Matrix Polynomial
open scoped Kronecker Topology

namespace Papers.arxiv_2011_05663

/-! ### 1. Laplacian Block Decomposition (Eq. (7)) -/

section LaplacianDecomposition

variable {N : ℕ}

private theorem edgeWeight_nonneg (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj]
    (i j : Fin (N + 1)) : 0 ≤ edgeWeight G i j := by
  rw [edgeWeight_def]
  split_ifs <;> norm_num

private theorem edgeWeight_eq_zero_of_not_adj {G : Digraph (Fin (N + 1))} [DecidableRel G.Adj]
    {i j : Fin (N + 1)} (h : ¬ G.Adj j i) : edgeWeight G i j = 0 := by
  rw [edgeWeight_def, ite_eq_right_iff]
  exact fun hadj ↦ absurd hadj h

private theorem edgeWeight_eq_one_of_adj {G : Digraph (Fin (N + 1))} [DecidableRel G.Adj]
    {i j : Fin (N + 1)} (h : G.Adj j i) : edgeWeight G i j = 1 := by
  rw [edgeWeight_def, ite_eq_left_iff]
  exact fun hnadj ↦ absurd h hnadj

private theorem nodeInDegree_succ_eq (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj]
    (i : Fin N) :
    nodeInDegree G i.succ =
      edgeWeight G i.succ 0 + ∑ k : Fin N, edgeWeight G i.succ k.succ := by
  rw [nodeInDegree_def, Fin.sum_univ_succ]

/-- Block decomposition `H = A_0 + L_s` of the lower-right `N × N` follower submatrix of the graph
Laplacian (Eq. (7)). -/
theorem followerHMatrix_eq_add (G : Digraph (Fin (N + 1))) [DecidableRel G.Adj] :
    followerHMatrix G = leaderPinningMatrix G + followerLaplacian G := by
  ext i j
  simp only [followerHMatrix_apply, laplacianMatrix_apply, Matrix.add_apply,
    leaderPinningMatrix_apply, followerLaplacian_apply, Fin.succ_inj]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, nodeInDegree_succ_eq]
    ring
  · simp [hij]

/-- When the leader vertex `0` has no incoming edges (`∀ j, ¬ G.Adj j 0`), the `0`-th row of
`laplacianMatrix G` vanishes identically and the `(i.succ, 0)` entries equal `-ρ_{i0}`
(Eq. (7)). -/
theorem laplacianMatrix_zero_row_of_no_incoming_leader (G : Digraph (Fin (N + 1)))
    [DecidableRel G.Adj] (hleader : ∀ j : Fin (N + 1), ¬ G.Adj j 0) :
    (∀ j : Fin (N + 1), laplacianMatrix G 0 j = 0) ∧
      (∀ i : Fin N, laplacianMatrix G i.succ 0 = -edgeWeight G i.succ 0) := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · have hdeg0 : nodeInDegree G 0 = 0 := by
      rw [nodeInDegree_def]
      exact Finset.sum_eq_zero fun k _ ↦ edgeWeight_eq_zero_of_not_adj (hleader k)
    rw [laplacianMatrix_apply, hdeg0, edgeWeight_eq_zero_of_not_adj (hleader j)]
    split_ifs <;> norm_num
  · rw [laplacianMatrix_apply, ite_eq_right_iff]
    exact fun h ↦ absurd h (Fin.succ_ne_zero i)

end LaplacianDecomposition

/-! ### 2. DAG Topological Ordering and Lower-Triangularity of `H` -/

section TopologicalOrdering

variable {N : ℕ}

/-- Under Assumption 5 (`¬ HasDirectedCycle G`), the communication graph `G` has no self-loops. -/
theorem irrefl_adj_of_assumption5 {G : Digraph (Fin (N + 1))} (h5 : Assumption5 G)
    (v : Fin (N + 1)) : ¬ G.Adj v v :=
  fun hadj ↦ h5.1 ⟨v, Relation.TransGen.single hadj⟩

/-- Under Assumption 5, every follower node `i.succ` (`i : Fin N`) has at least one incoming
directed edge, so its weighted in-degree `d_i` is strictly positive. -/
theorem follower_inDegree_pos_of_assumption5 {G : Digraph (Fin (N + 1))} [DecidableRel G.Adj]
    (h5 : Assumption5 G) (i : Fin N) :
    0 < nodeInDegree G i.succ := by
  obtain h0 | ⟨u, _, hu⟩ := Relation.ReflTransGen.cases_tail (h5.2 i.succ)
  · exact absurd h0 (Fin.succ_ne_zero i)
  · have h1 : (1 : ℝ) ≤ edgeWeight G i.succ u := by
      rw [edgeWeight_eq_one_of_adj hu]
    have hle : edgeWeight G i.succ u ≤ nodeInDegree G i.succ := by
      rw [nodeInDegree_def]
      exact Finset.single_le_sum (fun j _ ↦ edgeWeight_nonneg G i.succ j) (Finset.mem_univ u)
    linarith

private noncomputable def followerAncestorSet (G : Digraph (Fin (N + 1))) (i : Fin N) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun u : Fin N ↦ Relation.TransGen G.Adj u.succ i.succ

private noncomputable def followerHeight (G : Digraph (Fin (N + 1))) (i : Fin N) : ℕ :=
  (followerAncestorSet G i).card

private theorem followerHeight_lt_of_adj {G : Digraph (Fin (N + 1))} (h5 : Assumption5 G)
    {u v : Fin N} (hadj : G.Adj u.succ v.succ) :
    followerHeight G u < followerHeight G v := by
  classical
  have hsub : followerAncestorSet G u ⊆ followerAncestorSet G v := by
    intro w hw
    simp only [followerAncestorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact Relation.TransGen.tail hw hadj
  have hu_mem : u ∈ followerAncestorSet G v := by
    simp only [followerAncestorSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.TransGen.single hadj
  have hu_not_mem : u ∉ followerAncestorSet G u := by
    simp only [followerAncestorSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun hcycle ↦ h5.1 ⟨u.succ, hcycle⟩
  exact Finset.card_lt_card ⟨hsub, fun hle ↦ hu_not_mem (hle hu_mem)⟩

/-- Under Assumption 5, there exists a permutation `σ` of follower indices `{0, ..., N - 1}`
ordering followers topologically along directed edges: if `G.Adj (σ j).succ (σ i).succ`, then
`j < i`. -/
theorem exists_topological_perm_of_assumption5 {G : Digraph (Fin (N + 1))} (h5 : Assumption5 G) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i j : Fin N, G.Adj (σ j).succ (σ i).succ → j < i := by
  refine ⟨Tuple.sort (followerHeight G), fun i j hadj ↦ ?_⟩
  have hlt : followerHeight G (Tuple.sort (followerHeight G) j) <
      followerHeight G (Tuple.sort (followerHeight G) i) :=
    followerHeight_lt_of_adj h5 hadj
  refine lt_of_not_ge fun hij ↦ ?_
  have hle : followerHeight G (Tuple.sort (followerHeight G) i) ≤
      followerHeight G (Tuple.sort (followerHeight G) j) :=
    Tuple.monotone_sort (followerHeight G) hij
  exact not_lt_of_ge hle hlt

/-- Under Assumption 5, reindexing `followerHMatrix G` by a topological permutation `σ` yields a
lower-triangular matrix (`BlockTriangular _ OrderDual.toDual`) whose diagonal entries are
`nodeInDegree G (σ i).succ > 0`. -/
theorem followerHMatrix_submatrix_blockTriangular {G : Digraph (Fin (N + 1))} [DecidableRel G.Adj]
    (h5 : Assumption5 G) {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ i j : Fin N, G.Adj (σ j).succ (σ i).succ → j < i) :
    ((followerHMatrix G).submatrix σ σ).BlockTriangular OrderDual.toDual ∧
      ∀ i : Fin N,
        ((followerHMatrix G).submatrix σ σ) i i = nodeInDegree G (σ i).succ ∧
          0 < ((followerHMatrix G).submatrix σ σ) i i := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hiltj : i < j := OrderDual.toDual_lt_toDual.mp hij
    have hne : (σ i).succ ≠ (σ j).succ := fun h ↦
      ne_of_lt hiltj (σ.injective (Fin.succ_inj.mp h))
    have hnadj : ¬ G.Adj (σ j).succ (σ i).succ := fun hadj ↦
      not_lt_of_gt hiltj (hσ i j hadj)
    rw [Matrix.submatrix_apply, followerHMatrix_apply, laplacianMatrix_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), edgeWeight_eq_zero_of_not_adj hnadj, neg_zero]
  · have hdiag : ((followerHMatrix G).submatrix σ σ) i i = nodeInDegree G (σ i).succ := by
      rw [Matrix.submatrix_apply, followerHMatrix_apply, laplacianMatrix_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        edgeWeight_eq_zero_of_not_adj (irrefl_adj_of_assumption5 h5 (σ i).succ), sub_zero]
    exact ⟨hdiag, hdiag ▸ follower_inDegree_pos_of_assumption5 h5 (σ i)⟩

end TopologicalOrdering

/-! ### 3. Kronecker-Sum Spectrum and Hurwitz Stability of the Compensator -/

section CompensatorHurwitz

/-- Every complex eigenvalue `μ` of `S` satisfies `μ.re ≤ maxEigenvalueRe S`. -/
theorem re_eigenvalue_le_maxEigenvalueRe {q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ} {μ : ℂ}
    (hμ : Polynomial.aeval μ S.charpoly = 0) :
    μ.re ≤ maxEigenvalueRe S := by
  have hne : S.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    (S.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  have heval : (S.charpoly.map (algebraMap ℝ ℂ)).eval μ = 0 := by
    simpa [Polynomial.aeval_def] using hμ
  have hmem_roots : μ ∈ (S.charpoly.map (algebraMap ℝ ℂ)).roots :=
    (Polynomial.mem_roots hne).2 heval
  have hmem_finset : μ ∈ (S.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset :=
    Multiset.mem_toFinset.2 hmem_roots
  have hnonempty : (S.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset.Nonempty :=
    ⟨μ, hmem_finset⟩
  rw [maxEigenvalueRe_def]
  split_ifs
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem Complex.re hmem_finset)

private def blockFiberEquiv (N q : ℕ) (i : Fin N) :
    Fin q ≃ {p : Fin N × Fin q // OrderDual.toDual p.1 = OrderDual.toDual i} where
  toFun j := ⟨(i, j), rfl⟩
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨i', j'⟩, hp⟩
    have hi : i' = i := OrderDual.toDual.injective hp
    subst hi
    rfl

private theorem compensator_reindex_blockTriangular {N q : ℕ} {G : Digraph (Fin (N + 1))}
    [DecidableRel G.Adj] (h5 : Assumption5 G) (S : Matrix (Fin q) (Fin q) ℝ) (α : Fin N → ℝ)
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ i j : Fin N, G.Adj (σ j).succ (σ i).succ → j < i) :
    let e : (Fin N × Fin q) ≃ (Fin N × Fin q) := Equiv.prodCongr σ (Equiv.refl (Fin q))
    (Matrix.reindex e.symm e.symm (compensatorMatrix G S α)).BlockTriangular
      (fun p : Fin N × Fin q ↦ OrderDual.toDual p.1) := by
  intro e p₁ p₂ hp
  rcases p₁ with ⟨i₁, j₁⟩
  rcases p₂ with ⟨i₂, j₂⟩
  have hilt : i₁ < i₂ := OrderDual.toDual_lt_toDual.mp hp
  have hne : σ i₁ ≠ σ i₂ := fun h ↦ ne_of_lt hilt (σ.injective h)
  have hH_tri := (followerHMatrix_submatrix_blockTriangular h5 hσ).1
  have hH_zero : followerHMatrix G (σ i₁) (σ i₂) = 0 :=
    hH_tri (OrderDual.toDual_lt_toDual.mpr hilt)
  simp only [e, compensatorMatrix_def, Matrix.kroneckerSum_def, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm, Equiv.prodCongr_apply, Prod.map_apply,
    Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_mul, hH_zero, mul_zero,
    zero_mul, Matrix.one_apply, hne, ↓reduceIte, add_zero]

private theorem compensator_reindex_squareBlock {N q : ℕ} {G : Digraph (Fin (N + 1))}
    [DecidableRel G.Adj] (h5 : Assumption5 G) (S : Matrix (Fin q) (Fin q) ℝ) (α : Fin N → ℝ)
    {σ : Equiv.Perm (Fin N)} (hσ : ∀ i j : Fin N, G.Adj (σ j).succ (σ i).succ → j < i)
    (i : Fin N) :
    let e : (Fin N × Fin q) ≃ (Fin N × Fin q) := Equiv.prodCongr σ (Equiv.refl (Fin q))
    let M' := Matrix.reindex e.symm e.symm (compensatorMatrix G S α)
    Matrix.reindex (blockFiberEquiv N q i).symm (blockFiberEquiv N q i).symm
      (M'.toSquareBlock (fun p : Fin N × Fin q ↦ OrderDual.toDual p.1) (OrderDual.toDual i)) =
      S + (α (σ i) * nodeInDegree G (σ i).succ) • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  intro e M'
  ext j₁ j₂
  have hH_diag : followerHMatrix G (σ i) (σ i) = nodeInDegree G (σ i).succ :=
    ((followerHMatrix_submatrix_blockTriangular h5 hσ).2 i).1
  simp only [M', e, blockFiberEquiv, Matrix.reindex_apply, Equiv.symm_symm,
    Equiv.coe_fn_mk, Matrix.toSquareBlock_def, Matrix.submatrix_apply, Matrix.of_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, compensatorMatrix_def,
    Matrix.kroneckerSum_def, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_mul,
    hH_diag, Matrix.one_apply, ↓reduceIte, one_mul, Matrix.smul_apply, smul_eq_mul]
  exact add_comm _ _

/-- Under Assumption 5 and the gain condition `α_i d_i + λ_M(S) < 0` for all `i = 1, ..., N`,
the stacked compensator matrix `I_N ⊗ S + (Λ H) ⊗ I_q` (`compensatorMatrix G S α`) is Hurwitz
stable. -/
theorem compensatorMatrix_isHurwitzStable {N q : ℕ} {G : Digraph (Fin (N + 1))}
    [DecidableRel G.Adj] {S : Matrix (Fin q) (Fin q) ℝ} {α : Fin N → ℝ}
    (h5 : Assumption5 G) (hα : ∀ i : Fin N, α i * nodeInDegree G i.succ + maxEigenvalueRe S < 0) :
    (compensatorMatrix G S α).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  obtain ⟨σ, hσ⟩ := exists_topological_perm_of_assumption5 h5
  let e : (Fin N × Fin q) ≃ (Fin N × Fin q) := Equiv.prodCongr σ (Equiv.refl (Fin q))
  let M' := Matrix.reindex e.symm e.symm (compensatorMatrix G S α)
  have hz' : Polynomial.aeval z M'.charpoly = 0 := by
    rwa [Matrix.charpoly_reindex e.symm (compensatorMatrix G S α)]
  have htri : M'.BlockTriangular (fun p : Fin N × Fin q ↦ OrderDual.toDual p.1) :=
    compensator_reindex_blockTriangular h5 S α hσ
  rw [htri.charpoly, map_prod, Finset.prod_eq_zero_iff] at hz'
  obtain ⟨a, ha_mem, ha_zero⟩ := hz'
  rcases Finset.mem_image.mp ha_mem with ⟨⟨i, _⟩, _, rfl⟩
  have hblock_char :
      (M'.toSquareBlock (fun p : Fin N × Fin q ↦ OrderDual.toDual p.1)
        (OrderDual.toDual i)).charpoly =
      (S + (α (σ i) * nodeInDegree G (σ i).succ) • (1 : Matrix (Fin q) (Fin q) ℝ)).charpoly := by
    rw [← compensator_reindex_squareBlock h5 S α hσ i, Matrix.charpoly_reindex]
  rw [hblock_char, Matrix.charpoly_add_smul_one, Polynomial.aeval_comp] at ha_zero
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at ha_zero
  have hre_le : (z - ((α (σ i) * nodeInDegree G (σ i).succ : ℝ) : ℂ)).re ≤ maxEigenvalueRe S :=
    re_eigenvalue_le_maxEigenvalueRe ha_zero
  simp only [Complex.sub_re, Complex.ofReal_re] at hre_le
  linarith [hα (σ i)]

end CompensatorHurwitz

/-! ### 4. Lemma 1: Asymptotic Convergence of the Distributed Compensator -/

section Lemma1

private theorem followerHMatrix_mulVec_entry {N q : ℕ} (G : Digraph (Fin (N + 1)))
    [DecidableRel G.Adj] (v : Fin N → Fin q → ℝ) (i : Fin N) (k : Fin q) :
    (∑ j : Fin N, followerHMatrix G i j * v j k) =
      edgeWeight G i.succ 0 * v i k +
        ∑ j : Fin N, edgeWeight G i.succ j.succ * (v i k - v j k) := by
  have hsum_split :
      (∑ j : Fin N, followerHMatrix G i j * v j k) =
        nodeInDegree G i.succ * v i k - ∑ j : Fin N, edgeWeight G i.succ j.succ * v j k := by
    have hterm : ∀ j : Fin N,
        followerHMatrix G i j * v j k =
          (if i = j then nodeInDegree G i.succ * v i k else 0) -
            edgeWeight G i.succ j.succ * v j k := by
      intro j
      simp only [followerHMatrix_apply, laplacianMatrix_apply, Fin.succ_inj]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        ring
      · simp [hij]
    simp_rw [hterm]
    simp [Finset.sum_sub_distrib, Finset.sum_ite_eq]
  rw [hsum_split, nodeInDegree_succ_eq]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
  ring

private theorem compensatorMatrix_mulVec_apply {N q : ℕ} (G : Digraph (Fin (N + 1)))
    [DecidableRel G.Adj] (S : Matrix (Fin q) (Fin q) ℝ) (α : Fin N → ℝ)
    (v : Fin N → Fin q → ℝ) (i : Fin N) (k : Fin q) :
    (compensatorMatrix G S α *ᵥ fun p : Fin N × Fin q ↦ v p.1 p.2) (i, k) =
      (S *ᵥ v i) k +
        α i * (edgeWeight G i.succ 0 * v i k +
          ∑ j : Fin N, edgeWeight G i.succ j.succ * (v i k - v j k)) := by
  have hprod :
      (∑ p : Fin N × Fin q, compensatorMatrix G S α (i, k) p * v p.1 p.2) =
        ∑ j : Fin N, ∑ l : Fin q, compensatorMatrix G S α (i, k) (j, l) * v j l :=
    Fintype.sum_prod_type _
  rw [Matrix.mulVec, dotProduct, hprod]
  simp only [compensatorMatrix_def, Matrix.kroneckerSum_def, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.diagonal_mul, Matrix.one_apply, add_mul,
    Finset.sum_add_distrib]
  have hfirst :
      (∑ j : Fin N, ∑ l : Fin q,
        α i * followerHMatrix G i j * (if k = l then (1 : ℝ) else 0) * v j l) =
      α i * ∑ j : Fin N, followerHMatrix G i j * v j k := by
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, mul_one, mul_assoc, ← Finset.mul_sum]
  have hsecond :
      (∑ j : Fin N, ∑ l : Fin q, (if i = j then (1 : ℝ) else 0) * S k l * v j l) =
      (S *ᵥ v i) k := by
    rw [Finset.sum_comm]
    simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.mulVec, dotProduct]
  rw [hfirst, hsecond, followerHMatrix_mulVec_entry, add_comm]

/-- **Lemma 1** (`arXiv:2011.05663v1`, Eqs. (11)–(14)): under Assumption 5, if
`α_i d_i + λ_M(S) < 0` for all `i = 1, ..., N`, `w` solves `\dot{w} = S w`, and `ξ_i` solves the
distributed compensator dynamics Eq. (11), then `lim_{t → ∞} (ξ_i(t) - w(t)) = 0` for every
follower `i = 1, ..., N`. -/
theorem lemma1_compensator_asymptotic_convergence {N q : ℕ} {G : Digraph (Fin (N + 1))}
    [DecidableRel G.Adj] {S : Matrix (Fin q) (Fin q) ℝ} {α : Fin N → ℝ}
    (h5 : Assumption5 G)
    (hα : ∀ i : Fin N, α i * nodeInDegree G i.succ + maxEigenvalueRe S < 0)
    {w : ℝ → Fin q → ℝ} (hw : ∀ t : ℝ, HasDerivAt w (S *ᵥ w t) t)
    {ξ : ℝ → Fin N → Fin q → ℝ}
    (hξ : ∀ (i : Fin N) (t : ℝ),
      HasDerivAt (fun s ↦ ξ s i)
        (S *ᵥ ξ t i +
          α i • (edgeWeight G i.succ 0 • (ξ t i - w t) +
            ∑ j : Fin N, edgeWeight G i.succ j.succ • (ξ t i - ξ t j))) t) :
    ∀ i : Fin N, Tendsto (fun t ↦ ξ t i - w t) atTop (𝓝 0) := by
  let M : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ := compensatorMatrix G S α
  let A : ((Fin N × Fin q) → ℝ) →L[ℝ] ((Fin N × Fin q) → ℝ) :=
    LinearMap.toContinuousLinearMap M.mulVecLin
  let e : ℝ → (Fin N × Fin q) → ℝ := fun t p ↦ ξ t p.1 p.2 - w t p.2
  have hM_hurw : M.IsHurwitzStable := compensatorMatrix_isHurwitzStable h5 hα
  have hA_hurw : A.IsHurwitzStable :=
    (Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff M).2 hM_hurw
  have he_sol : ODE.IsLinearSol A 0 e := by
    rw [ODE.isLinearSol_iff]
    intro t
    rw [hasDerivAt_pi]
    intro p
    rcases p with ⟨i, k⟩
    have hξ_ik := hasDerivAt_pi.mp (hξ i t) k
    have hw_k := hasDerivAt_pi.mp (hw t) k
    have hsub := hξ_ik.sub hw_k
    have hS_sub : (S *ᵥ ξ t i) k - (S *ᵥ w t) k = (S *ᵥ fun l ↦ ξ t i l - w t l) k := by
      have hvec : S *ᵥ ξ t i - S *ᵥ w t = S *ᵥ (ξ t i - w t) := (Matrix.mulVec_sub S _ _).symm
      exact congrFun hvec k
    have hdiff_id : ∀ j : Fin N,
        ξ t i k - ξ t j k = (ξ t i k - w t k) - (ξ t j k - w t k) := fun j ↦ by ring
    have hrhs :
        (S *ᵥ ξ t i +
          α i • (edgeWeight G i.succ 0 • (ξ t i - w t) +
            ∑ j : Fin N, edgeWeight G i.succ j.succ • (ξ t i - ξ t j))) k -
          (S *ᵥ w t) k =
        (A (e t) + 0) (i, k) := by
      simp only [A, e, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
        Pi.add_apply, Pi.zero_apply, add_zero, M, Pi.smul_apply, Pi.sub_apply,
        Finset.sum_apply, smul_eq_mul]
      rw [compensatorMatrix_mulVec_apply G S α (fun i' k' ↦ ξ t i' k' - w t k') i k]
      simp_rw [hdiff_id]
      linarith [hS_sub]
    rwa [hrhs] at hsub
  obtain ⟨K, c, hK, hc, hdecay⟩ := hA_hurw.exists_exp_decay
  have he_tendsto : Tendsto e atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ t : ℝ in atTop,
        ‖e t‖ ≤ (K * ‖e 0‖) * Real.exp (-c * t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hexp_eq : e t = NormedSpace.exp (t • A) (e 0) := by
        simpa [sub_zero] using ODE.eq_exp_smul_of_isLinearSol_zero he_sol t 0
      calc
        ‖e t‖ = ‖NormedSpace.exp (t • A) (e 0)‖ := by rw [hexp_eq]
        _ ≤ ‖NormedSpace.exp (t • A)‖ * ‖e 0‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (-c * t)) * ‖e 0‖ :=
          mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _)
        _ = (K * ‖e 0‖) * Real.exp (-c * t) := by ring
    have hlim_neg : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    have hlim_rhs : Tendsto (fun t : ℝ ↦ (K * ‖e 0‖) * Real.exp (-c * t)) atTop (𝓝 0) := by
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hlim_neg).const_mul (K * ‖e 0‖)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim_rhs
  intro i
  rw [tendsto_pi_nhds] at he_tendsto ⊢
  intro k
  exact he_tendsto (i, k)

/-- **Lemma 1** (`arXiv:2011.05663v1`) stated directly under the full hypotheses Assumptions 1–5
on heterogeneous follower plants `(A_i, B_i, C_i, D_i, E_i, F_i)` and exosystem `S`. -/
theorem lemma1_compensator_asymptotic_convergence_of_assumptions1To5
    {N q : ℕ} {n m p : Fin N → ℕ}
    {plants : ∀ i : Fin N, FollowerPlant (n i) (m i) (p i) q}
    {G : Digraph (Fin (N + 1))} [DecidableRel G.Adj]
    {S : Matrix (Fin q) (Fin q) ℝ} {α : Fin N → ℝ}
    (_h1 : ∀ i : Fin N, Assumption1 (plants i))
    (_h2 : ∀ i : Fin N, Assumption2 (plants i))
    (_h3 : Assumption3 S)
    (_h4 : ∀ i : Fin N, Assumption4 (plants i) S)
    (h5 : Assumption5 G)
    (hα : ∀ i : Fin N, α i * nodeInDegree G i.succ + maxEigenvalueRe S < 0)
    {w : ℝ → Fin q → ℝ} (hw : ∀ t : ℝ, HasDerivAt w (S *ᵥ w t) t)
    {ξ : ℝ → Fin N → Fin q → ℝ}
    (hξ : ∀ (i : Fin N) (t : ℝ),
      HasDerivAt (fun s ↦ ξ s i)
        (S *ᵥ ξ t i +
          α i • (edgeWeight G i.succ 0 • (ξ t i - w t) +
            ∑ j : Fin N, edgeWeight G i.succ j.succ • (ξ t i - ξ t j))) t) :
    ∀ i : Fin N, Tendsto (fun t ↦ ξ t i - w t) atTop (𝓝 0) :=
  lemma1_compensator_asymptotic_convergence h5 hα hw hξ

end Lemma1

/-! ### 5. Non-Vacuity Witness on a Two-Follower Directed Path -/

section Witness

/-- Concrete non-vacuity witness on the two-follower directed path `0 → 1 → 2` (where follower `2`
is not directly pinned to the leader `0`): `Assumption5` holds, each follower has in-degree `1`,
and the compensator matrix for `S = 0 ∈ ℝ^{1 × 1}` and `α = (-1, -1)` is Hurwitz stable. -/
theorem compensator_pathDigraph_witness :
    let G : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
    let _ : DecidableRel G.Adj :=
      fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)))
    Assumption5 G ∧
      (∀ i : Fin 2, nodeInDegree G i.succ = 1) ∧
      (compensatorMatrix G (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ -1)).IsHurwitzStable := by
  intro G
  have h5 : Assumption5 G := by
    refine ⟨?_, ?_⟩
    · rintro ⟨v, hv⟩
      have hlt : ∀ {a b : Fin 3}, G.Adj a b → (a : ℕ) < (b : ℕ) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [G]
      have htrans : ∀ {a b : Fin 3}, Relation.TransGen G.Adj a b → (a : ℕ) < (b : ℕ) := by
        intro a b hab
        induction hab with
        | single h => exact hlt h
        | tail _ h ih => exact lt_trans ih (hlt h)
      exact lt_irrefl _ (htrans hv)
    · intro v
      fin_cases v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)
      · exact Relation.ReflTransGen.tail
          (Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr ⟨rfl, rfl⟩)
  have hdeg : ∀ i : Fin 2, nodeInDegree G i.succ = 1 := by
    intro i
    fin_cases i <;>
      simp [nodeInDegree_def, edgeWeight_def, G]
  have hmax : maxEigenvalueRe (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    simp [maxEigenvalueRe_def, Matrix.charpoly, Matrix.charmatrix]
  refine ⟨h5, hdeg, ?_⟩
  refine compensatorMatrix_isHurwitzStable h5 fun i ↦ ?_
  rw [hdeg i, hmax]
  norm_num

end Witness

end Papers.arxiv_2011_05663
