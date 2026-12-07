module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Candelier, "Graph matching based on
   similarities in structure and attributes", arXiv:2409.20212,
   https://arxiv.org/abs/2409.20212. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20212.Defs
public import Papers.arxiv_2409_20212.DirectedGASM
public import Papers.arxiv_2409_20212.IsomorphicAccuracy
public import Papers.arxiv_2409_20212.StructuralQuality
public import Papers.arxiv_2409_20212.UndirectedGASM

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Indeterminacy Resolution, Attribute Propagation, and Symmetry-Breaking Examples

This module formalizes the exact five-vertex directed branched-graph examples from Section 4.1
(`\label{sec:degeneracy_handling}`,
`main.tex:385-433`) of Raphaël Candelier, *Graph matching based on similarities in structure and
attributes* (`arXiv:2409.20212`).

In zero-based indexing `Fin 5`, vertex `0` is the root (labelled `1` in the paper) with two
symmetric directed branches `0 → 1 → 3` (paper's `1 → 2 → 4`) and `0 → 2 → 4` (paper's
`1 → 3 → 5`).

## Main results

* `branchedDigraph_noiseless_degeneracy`: without attributes or noise, `X_2` attains maximum LAP
  score `48` on all 4 branch-preserving permutations, of which 2 have `q_S = 1` and 2 have
  `q_S = 1 / 2`, with average accuracy `3 / 5 = 0.6` (`main.tex:399, 412`).
* `branchedDigraph_attribute_propagation`: placing a distinguishing categorical attribute on
  vertex `1` (paper's vertex `2`) propagates through `X_1 → X_2` so that `(3, 3)` and `(4, 4)`
  score `3` while `(3, 4)` and `(4, 3)` score `1`, making the identity matching (`q_S = 1`,
  `γ = 1`) the unique optimal LAP matching (`main.tex:421-432`).
* `branchedDigraph_branch_gap_recurrence` and `branchedDigraph_noise_symmetry_breaking`: exact
  linear recurrence `(δ₁₂', δ₃₄') = (2 δ₁₂ + δ₃₄, δ₁₂ + δ₃₄)` explaining how initial noise
  propagates across branches to filter out structurally unsound matchings (`main.tex:412`).
-/

public section

namespace Papers.arxiv_2409_20212

open Matrix

/-- The 5-vertex directed branched graph of Section 4.1 (`0 → 1 → 3` and `0 → 2 → 4`,
labelled `1 → 2 → 4` and `1 → 3 → 5` in `main.tex:397-450`). -/
@[expose] def branchedDigraph : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 4)

instance instDecidableRelBranchedDigraph : DecidableRel branchedDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 4)))

/-- Outgoing-branch contrast `δ₁₂(X) = (X₁₁ + X₂₂) - (X₁₂ + X₂₁)` on vertices `{1, 2}`
(paper's `{2, 3}`). -/
def branchGapMid (X : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  (X 1 1 + X 2 2) - (X 1 2 + X 2 1)

/-- Leaf-branch contrast `δ₃₄(X) = (X₃₃ + X₄₄) - (X₃₄ + X₄₃)` on vertices `{3, 4}`
(paper's `{4, 5}`). -/
def branchGapLeaf (X : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  (X 3 3 + X 4 4) - (X 3 4 + X 4 3)

private theorem branchedDigraph_edgeCount : directedEdgeCount branchedDigraph = 4 := by
  rw [directedEdgeCount_eq_card]
  have hset :
      directedEdgeFinset branchedDigraph = {(0, 1), (0, 2), (1, 3), (2, 4)} := by
    ext ⟨u, v⟩
    rw [mem_directedEdgeFinset_iff]
    fin_cases u <;> fin_cases v <;> simp [branchedDigraph]
  rw [hset]
  decide

private theorem branchedDigraph_outDegree :
    directedOutDegree branchedDigraph 0 = 2 ∧
    directedOutDegree branchedDigraph 1 = 1 ∧
    directedOutDegree branchedDigraph 2 = 1 ∧
    directedOutDegree branchedDigraph 3 = 0 ∧
    directedOutDegree branchedDigraph 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [directedOutDegree_eq_card]
  · have h : (Finset.univ.filter fun v : Fin 5 ↦ branchedDigraph.Adj 0 v) = {1, 2} := by
      ext v; fin_cases v <;> simp [branchedDigraph]
    rw [h]; decide
  · have h : (Finset.univ.filter fun v : Fin 5 ↦ branchedDigraph.Adj 1 v) = {3} := by
      ext v; fin_cases v <;> simp [branchedDigraph]
    rw [h]; decide
  · have h : (Finset.univ.filter fun v : Fin 5 ↦ branchedDigraph.Adj 2 v) = {4} := by
      ext v; fin_cases v <;> simp [branchedDigraph]
    rw [h]; decide
  · have h : (Finset.univ.filter fun v : Fin 5 ↦ branchedDigraph.Adj 3 v) = ∅ := by
      ext v; fin_cases v <;> simp [branchedDigraph]
    rw [h]; decide
  · have h : (Finset.univ.filter fun v : Fin 5 ↦ branchedDigraph.Adj 4 v) = ∅ := by
      ext v; fin_cases v <;> simp [branchedDigraph]
    rw [h]; decide

private theorem branchedDigraph_inDegree :
    directedInDegree branchedDigraph 0 = 0 ∧
    directedInDegree branchedDigraph 1 = 1 ∧
    directedInDegree branchedDigraph 2 = 1 ∧
    directedInDegree branchedDigraph 3 = 1 ∧
    directedInDegree branchedDigraph 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [directedInDegree_eq_card]
  · have h : (Finset.univ.filter fun v : Fin 5 ↦ branchedDigraph.Adj v 0) = ∅ := by
      ext v; fin_cases v <;> simp [branchedDigraph]
    rw [h]; decide
  · have h : (Finset.univ.filter fun v : Fin 5 ↦ branchedDigraph.Adj v 1) = {0} := by
      ext v; fin_cases v <;> simp [branchedDigraph]
    rw [h]; decide
  · have h : (Finset.univ.filter fun v : Fin 5 ↦ branchedDigraph.Adj v 2) = {0} := by
      ext v; fin_cases v <;> simp [branchedDigraph]
    rw [h]; decide
  · have h : (Finset.univ.filter fun v : Fin 5 ↦ branchedDigraph.Adj v 3) = {1} := by
      ext v; fin_cases v <;> simp [branchedDigraph]
    rw [h]; decide
  · have h : (Finset.univ.filter fun v : Fin 5 ↦ branchedDigraph.Adj v 4) = {2} := by
      ext v; fin_cases v <;> simp [branchedDigraph]
    rw [h]; decide

private theorem branchedDigraph_outDegree_val (u : Fin 5) :
    directedOutDegree branchedDigraph u =
      match u with
      | 0 => 2
      | 1 => 1
      | 2 => 1
      | 3 => 0
      | 4 => 0 := by
  rcases branchedDigraph_outDegree with ⟨h0, h1, h2, h3, h4⟩
  fin_cases u <;> assumption

private theorem branchedDigraph_inDegree_val (u : Fin 5) :
    directedInDegree branchedDigraph u =
      match u with
      | 0 => 0
      | 1 => 1
      | 2 => 1
      | 3 => 1
      | 4 => 1 := by
  rcases branchedDigraph_inDegree with ⟨h0, h1, h2, h3, h4⟩
  fin_cases u <;> assumption

private theorem branchedDigraph_step_expand (X : Matrix (Fin 5) (Fin 5) ℝ) :
    let Dout := Matrix.diagonal fun u : Fin 5 ↦ (directedOutDegree branchedDigraph u : ℝ)
    let Din := Matrix.diagonal fun u : Fin 5 ↦ (directedInDegree branchedDigraph u : ℝ)
    let Λ := directedAdjMatrix branchedDigraph
    dgMatrixStepX branchedDigraph branchedDigraph
        (dgMatrixStepY branchedDigraph branchedDigraph X) =
      Dout * X * Dout + Λ * X * Λᵀ + Λᵀ * X * Λ + Din * X * Din := by
  intro Dout Din Λ
  rw [dgMatrixStepX_eq, dgMatrixStepY_eq]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have h1 :
      sourceMatrix branchedDigraph *
          ((sourceMatrix branchedDigraph)ᵀ *
            (X * (sourceMatrix branchedDigraph * (sourceMatrix branchedDigraph)ᵀ))) =
        Dout * X * Dout := by
    rw [← Matrix.mul_assoc (sourceMatrix branchedDigraph) (sourceMatrix branchedDigraph)ᵀ,
      sourceMatrix_mul_sourceMatrix_transpose, Matrix.mul_assoc]
  have h2 :
      sourceMatrix branchedDigraph *
          ((terminusMatrix branchedDigraph)ᵀ *
            (X * (terminusMatrix branchedDigraph * (sourceMatrix branchedDigraph)ᵀ))) =
        Λ * X * Λᵀ := by
    rw [← Matrix.mul_assoc (sourceMatrix branchedDigraph) (terminusMatrix branchedDigraph)ᵀ,
      sourceMatrix_mul_terminusMatrix_transpose, terminusMatrix_mul_sourceMatrix_transpose,
      Matrix.mul_assoc]
  have h3 :
      terminusMatrix branchedDigraph *
          ((sourceMatrix branchedDigraph)ᵀ *
            (X * (sourceMatrix branchedDigraph * (terminusMatrix branchedDigraph)ᵀ))) =
        Λᵀ * X * Λ := by
    rw [← Matrix.mul_assoc (terminusMatrix branchedDigraph) (sourceMatrix branchedDigraph)ᵀ,
      terminusMatrix_mul_sourceMatrix_transpose, sourceMatrix_mul_terminusMatrix_transpose,
      Matrix.mul_assoc]
  have h4 :
      terminusMatrix branchedDigraph *
          ((terminusMatrix branchedDigraph)ᵀ *
            (X * (terminusMatrix branchedDigraph * (terminusMatrix branchedDigraph)ᵀ))) =
        Din * X * Din := by
    rw [← Matrix.mul_assoc (terminusMatrix branchedDigraph) (terminusMatrix branchedDigraph)ᵀ,
      terminusMatrix_mul_terminusMatrix_transpose, Matrix.mul_assoc]
  rw [h1, h2, h3, h4]
  simp only [Matrix.mul_assoc]
  abel

private theorem branchedDigraph_step_entries (X : Matrix (Fin 5) (Fin 5) ℝ) :
    let X' := dgMatrixStepX branchedDigraph branchedDigraph
      (dgMatrixStepY branchedDigraph branchedDigraph X)
    X' 0 0 = 4 * X 0 0 + X 1 1 + X 1 2 + X 2 1 + X 2 2 ∧
    X' 1 1 = 2 * X 1 1 + X 3 3 + X 0 0 ∧
    X' 1 2 = 2 * X 1 2 + X 3 4 + X 0 0 ∧
    X' 2 1 = 2 * X 2 1 + X 4 3 + X 0 0 ∧
    X' 2 2 = 2 * X 2 2 + X 4 4 + X 0 0 ∧
    X' 3 3 = X 3 3 + X 1 1 ∧
    X' 3 4 = X 3 4 + X 1 2 ∧
    X' 4 3 = X 4 3 + X 2 1 ∧
    X' 4 4 = X 4 4 + X 2 2 := by
  intro X'
  have hexp := branchedDigraph_step_expand X
  dsimp only at hexp
  have heval : ∀ u v : Fin 5,
      X' u v =
        (directedOutDegree branchedDigraph u : ℝ) * X u v *
          (directedOutDegree branchedDigraph v : ℝ) +
        (directedInDegree branchedDigraph u : ℝ) * X u v *
          (directedInDegree branchedDigraph v : ℝ) +
        (∑ a : Fin 5, ∑ b : Fin 5,
          directedAdjMatrix branchedDigraph u a * X a b *
            directedAdjMatrix branchedDigraph v b) +
        (∑ a : Fin 5, ∑ b : Fin 5,
          directedAdjMatrix branchedDigraph a u * X a b *
            directedAdjMatrix branchedDigraph b v) := by
    intro u v
    change (dgMatrixStepX branchedDigraph branchedDigraph
      (dgMatrixStepY branchedDigraph branchedDigraph X)) u v = _
    rw [hexp]
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hA1 :
        (directedAdjMatrix branchedDigraph * X * (directedAdjMatrix branchedDigraph)ᵀ) u v =
          ∑ a : Fin 5, ∑ b : Fin 5,
            directedAdjMatrix branchedDigraph u a * X a b *
              directedAdjMatrix branchedDigraph v b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hA2 :
        ((directedAdjMatrix branchedDigraph)ᵀ * X * directedAdjMatrix branchedDigraph) u v =
          ∑ a : Fin 5, ∑ b : Fin 5,
            directedAdjMatrix branchedDigraph a u * X a b *
              directedAdjMatrix branchedDigraph b v := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hA1, hA2]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [heval]
    simp only [branchedDigraph_outDegree_val, branchedDigraph_inDegree_val, Fin.sum_univ_five,
      directedAdjMatrix_apply]
    simp only [branchedDigraph]
    norm_num
  all_goals ring

/-- Exact linear recurrence for branch contrasts on the 5-vertex branched digraph
(Section 4.1.1, `main.tex:412`):
`δ₁₂(X_{t+2}) = 2 δ₁₂(X_{t+1}) + δ₃₄(X_{t+1})` and
`δ₃₄(X_{t+2}) = δ₁₂(X_{t+1}) + δ₃₄(X_{t+1})`. -/
theorem branchedDigraph_branch_gap_recurrence (X : Matrix (Fin 5) (Fin 5) ℝ) :
    let X' := dgMatrixStepX branchedDigraph branchedDigraph
      (dgMatrixStepY branchedDigraph branchedDigraph X)
    branchGapMid X' = 2 * branchGapMid X + branchGapLeaf X ∧
    branchGapLeaf X' = branchGapMid X + branchGapLeaf X := by
  intro X'
  rcases branchedDigraph_step_entries X with ⟨_, h11, h12, h21, h22, h33, h34, h43, h44⟩
  dsimp only [X']
  constructor
  · simp only [branchGapMid, branchGapLeaf, h11, h12, h21, h22]
    ring
  · simp only [branchGapMid, branchGapLeaf, h33, h34, h43, h44]
    ring

/-- Noise symmetry-breaking propagation theorem (Section 4.1.1,
`main.tex:412`): if the initial scores `X_1` have non-conflicting branch noise
(`δ₁₂(X_1) > 0, δ₃₄(X_1) ≥ 0` or `δ₁₂(X_1) ≥ 0, δ₃₄(X_1) > 0`), then for EVERY iteration `t ≥ 1`
(`k ≥ 2`) both `δ₁₂(X_{t+1}) > 0` and `δ₃₄(X_{t+1}) > 0`, so the identity isomorphism strictly
beats both structurally unsound branch-mixing matchings `swap 1 2` and `swap 3 4` (as well as
the branch-swap isomorphism `swap 1 2 * swap 3 4`). -/
theorem branchedDigraph_noise_symmetry_breaking
    (V H : Matrix (Fin 5) (Fin 5) ℝ)
    (E : Matrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph) ℝ)
    (hpos : (0 < branchGapMid (dgMatrixX branchedDigraph branchedDigraph V H E 0) ∧
        0 ≤ branchGapLeaf (dgMatrixX branchedDigraph branchedDigraph V H E 0)) ∨
      (0 ≤ branchGapMid (dgMatrixX branchedDigraph branchedDigraph V H E 0) ∧
        0 < branchGapLeaf (dgMatrixX branchedDigraph branchedDigraph V H E 0)))
    (t : ℕ) :
    let X := dgMatrixX branchedDigraph branchedDigraph V H E (t + 1)
    0 < branchGapMid X ∧ 0 < branchGapLeaf X ∧
    lapScoreBijection X (Equiv.swap (1 : Fin 5) 2) < lapScoreBijection X (Equiv.refl (Fin 5)) ∧
    lapScoreBijection X (Equiv.swap (3 : Fin 5) 4) < lapScoreBijection X (Equiv.refl (Fin 5)) ∧
    lapScoreBijection X (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4) <
      lapScoreBijection X (Equiv.refl (Fin 5)) := by
  have hstrict : ∀ s : ℕ,
      0 < branchGapMid (dgMatrixX branchedDigraph branchedDigraph V H E (s + 1)) ∧
      0 < branchGapLeaf (dgMatrixX branchedDigraph branchedDigraph V H E (s + 1)) := by
    intro s
    induction s with
    | zero =>
      rcases branchedDigraph_branch_gap_recurrence
          (dgMatrixX branchedDigraph branchedDigraph V H E 0) with ⟨hrm, hrl⟩
      rw [dgMatrixX_succ]
      rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    | succ s ih =>
      rcases branchedDigraph_branch_gap_recurrence
          (dgMatrixX branchedDigraph branchedDigraph V H E (s + 1)) with ⟨hrm, hrl⟩
      rw [dgMatrixX_succ]
      exact ⟨by linarith, by linarith⟩
  intro X
  obtain ⟨hm, hl⟩ := hstrict t
  have hdiff12 :
      lapScoreBijection X (Equiv.refl (Fin 5)) - lapScoreBijection X (Equiv.swap (1 : Fin 5) 2) =
        branchGapMid X := by
    simp only [lapScoreBijection_eq, Fin.sum_univ_five, Equiv.refl_apply, Equiv.swap_apply_def,
      branchGapMid]
    norm_num
    ring
  have hdiff34 :
      lapScoreBijection X (Equiv.refl (Fin 5)) - lapScoreBijection X (Equiv.swap (3 : Fin 5) 4) =
        branchGapLeaf X := by
    simp only [lapScoreBijection_eq, Fin.sum_univ_five, Equiv.refl_apply, Equiv.swap_apply_def,
      branchGapLeaf]
    norm_num
    ring
  have hdiffboth :
      lapScoreBijection X (Equiv.refl (Fin 5)) -
          lapScoreBijection X (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4) =
        branchGapMid X + branchGapLeaf X := by
    simp only [lapScoreBijection_eq, Fin.sum_univ_five, Equiv.refl_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, branchGapMid, branchGapLeaf]
    norm_num
    ring
  exact ⟨hm, hl, by linarith, by linarith, by linarith⟩

private theorem branchedDigraph_init_allOnes_E (V : Matrix (Fin 5) (Fin 5) ℝ) :
    let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
    ∀ u v : Fin 5,
      dgInitMatrix branchedDigraph branchedDigraph V 0 E u v =
        V u v *
          ((directedOutDegree branchedDigraph u : ℝ) * (directedOutDegree branchedDigraph v : ℝ) +
            (directedInDegree branchedDigraph u : ℝ) *
              (directedInDegree branchedDigraph v : ℝ)) := by
  intro E u v
  simpa [E] using dgInitMatrix_allOnes_E_apply branchedDigraph branchedDigraph V 0 u v

private theorem branchedDigraph_X2_eq (V : Matrix (Fin 5) (Fin 5) ℝ)
    (E : Matrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph) ℝ) :
    dgMatrixX branchedDigraph branchedDigraph V 0 E 1 =
      dgMatrixStepX branchedDigraph branchedDigraph
        (dgMatrixStepY branchedDigraph branchedDigraph
          (dgInitMatrix branchedDigraph branchedDigraph V 0 E)) := by
  rw [dgMatrixX_succ, dgMatrixX_zero]

/-- Noiseless structural degeneracy on the 5-vertex branched digraph (Section 4.1.1,
`main.tex:399, 412`): with `V = J`, `H = 0`, `E = J`, at iteration
`k = 2` (`t = 1`), all 4 branch-preserving permutations attain exact LAP score `48`; two
(`id` and `swap 1 2 * swap 3 4`) have `q_S = 1`, two (`swap 1 2` and `swap 3 4`) have
`q_S = 1 / 2`, and the average accuracy of both the 4-solution set and the 2-solution set is
`3 / 5 = 0.6`. -/
theorem branchedDigraph_noiseless_degeneracy :
    let V := allOnesMatrix (Fin 5) (Fin 5)
    let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
    let X2 := dgMatrixX branchedDigraph branchedDigraph V 0 E 1
    let σ_id : Equiv.Perm (Fin 5) := Equiv.refl (Fin 5)
    let σ_iso : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 3 4
    let σ_m1 : Equiv.Perm (Fin 5) := Equiv.swap 1 2
    let σ_m2 : Equiv.Perm (Fin 5) := Equiv.swap 3 4
    lapScoreBijection X2 σ_id = 48 ∧
    lapScoreBijection X2 σ_iso = 48 ∧
    lapScoreBijection X2 σ_m1 = 48 ∧
    lapScoreBijection X2 σ_m2 = 48 ∧
    directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_id) = 1 ∧
    directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_iso) = 1 ∧
    directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_m1) = 1 / 2 ∧
    directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_m2) = 1 / 2 ∧
    (matchingAccuracy σ_id σ_id + matchingAccuracy σ_iso σ_id +
      matchingAccuracy σ_m1 σ_id + matchingAccuracy σ_m2 σ_id) / 4 = 3 / 5 ∧
    (matchingAccuracy σ_id σ_id + matchingAccuracy σ_iso σ_id) / 2 = 3 / 5 := by
  intro V E X2 σ_id σ_iso σ_m1 σ_m2
  have hX1 : ∀ u v : Fin 5,
      dgInitMatrix branchedDigraph branchedDigraph V 0 E u v =
        V u v *
          ((directedOutDegree branchedDigraph u : ℝ) * (directedOutDegree branchedDigraph v : ℝ) +
            (directedInDegree branchedDigraph u : ℝ) * (directedInDegree branchedDigraph v : ℝ)) :=
    branchedDigraph_init_allOnes_E V
  rcases branchedDigraph_step_entries (dgInitMatrix branchedDigraph branchedDigraph V 0 E) with
    ⟨h00, h11, h12, h21, h22, h33, h34, h43, h44⟩
  have hX2_eq : X2 = dgMatrixStepX branchedDigraph branchedDigraph
      (dgMatrixStepY branchedDigraph branchedDigraph
        (dgInitMatrix branchedDigraph branchedDigraph V 0 E)) :=
    branchedDigraph_X2_eq V E
  have hscores :
      X2 0 0 = 24 ∧ X2 1 1 = 9 ∧ X2 1 2 = 9 ∧ X2 2 1 = 9 ∧ X2 2 2 = 9 ∧
        X2 3 3 = 3 ∧ X2 3 4 = 3 ∧ X2 4 3 = 3 ∧ X2 4 4 = 3 := by
    rw [hX2_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [h00, h11, h12, h21, h22, h33, h34, h43, h44, hX1, V, allOnesMatrix_apply,
        branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]
      norm_num
  rcases hscores with ⟨s00, s11, s12, s21, s22, s33, s34, s43, s44⟩
  have hl_id : lapScoreBijection X2 σ_id = 48 := by
    simp only [lapScoreBijection_eq, Fin.sum_univ_five, σ_id, Equiv.refl_apply,
      s00, s11, s22, s33, s44]
    norm_num
  have hl_iso : lapScoreBijection X2 σ_iso = 48 := by
    simp only [lapScoreBijection_eq, Fin.sum_univ_five, σ_iso, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def]
    norm_num [s00, s12, s21, s34, s43]
  have hl_m1 : lapScoreBijection X2 σ_m1 = 48 := by
    simp only [lapScoreBijection_eq, Fin.sum_univ_five, σ_m1, Equiv.swap_apply_def]
    norm_num [s00, s12, s21, s33, s44]
  have hl_m2 : lapScoreBijection X2 σ_m2 = 48 := by
    simp only [lapScoreBijection_eq, Fin.sum_univ_five, σ_m2, Equiv.swap_apply_def]
    norm_num [s00, s11, s22, s34, s43]
  have hq_id :
      directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_id) =
        1 := by
    rw [directedStructuralQuality_equiv_eq_one_iff branchedDigraph branchedDigraph (by
      rw [branchedDigraph_edgeCount]; norm_num)]
    intro u v; rfl
  have hq_iso :
      directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_iso) =
        1 := by
    rw [directedStructuralQuality_equiv_eq_one_iff branchedDigraph branchedDigraph (by
      rw [branchedDigraph_edgeCount]; norm_num)]
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  have hq_m1 :
      directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_m1) =
        1 / 2 := by
    rw [directedStructuralQuality_eq, branchedDigraph_edgeCount]
    simp only [OfNat.ofNat_ne_zero, and_self, ↓reduceIte, trace_transpose_mul_eq_sum_sq,
      discrepancyMatrix_eq, Matrix.sub_apply, Matrix.mul_apply, directedAdjMatrix_apply,
      equivMatchingMatrix_apply, Fin.sum_univ_five, σ_m1, Equiv.swap_apply_def]
    norm_num [branchedDigraph]
  have hq_m2 :
      directedStructuralQuality branchedDigraph branchedDigraph (equivMatchingMatrix σ_m2) =
        1 / 2 := by
    rw [directedStructuralQuality_eq, branchedDigraph_edgeCount]
    simp only [OfNat.ofNat_ne_zero, and_self, ↓reduceIte, trace_transpose_mul_eq_sum_sq,
      discrepancyMatrix_eq, Matrix.sub_apply, Matrix.mul_apply, directedAdjMatrix_apply,
      equivMatchingMatrix_apply, Fin.sum_univ_five, σ_m2, Equiv.swap_apply_def]
    norm_num [branchedDigraph]
  have hacc_id : matchingAccuracy σ_id σ_id = 1 := by
    simp only [matchingAccuracy_eq, σ_id, Equiv.refl_apply, Finset.filter_true, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  have hacc_iso : matchingAccuracy σ_iso σ_id = 1 / 5 := by
    rw [matchingAccuracy_eq]
    have hcard : (Finset.univ.filter fun v : Fin 5 ↦ σ_iso v = σ_id v).card = 1 := by decide
    rw [hcard, Fintype.card_fin]; norm_num
  have hacc_m1 : matchingAccuracy σ_m1 σ_id = 3 / 5 := by
    rw [matchingAccuracy_eq]
    have hcard : (Finset.univ.filter fun v : Fin 5 ↦ σ_m1 v = σ_id v).card = 3 := by decide
    rw [hcard, Fintype.card_fin]; norm_num
  have hacc_m2 : matchingAccuracy σ_m2 σ_id = 3 / 5 := by
    rw [matchingAccuracy_eq]
    have hcard : (Finset.univ.filter fun v : Fin 5 ↦ σ_m2 v = σ_id v).card = 3 := by decide
    rw [hcard, Fintype.card_fin]; norm_num
  refine ⟨hl_id, hl_iso, hl_m1, hl_m2, hq_id, hq_iso, hq_m1, hq_m2, ?_, ?_⟩
  · rw [hacc_id, hacc_iso, hacc_m1, hacc_m2]; norm_num
  · rw [hacc_id, hacc_iso]; norm_num

/-- Attribute propagation theorem on the 5-vertex branched digraph (Section 4.1.2,
`main.tex:421-432`): distinguishing vertex `1` (paper's vertex `2`) with
a categorical attribute propagates across the branch `1 → 3` in GASM so that at `k = 2` (`t = 1`),
`X_2(3, 3) = X_2(4, 4) = 3` while `X_2(3, 4) = X_2(4, 3) = 1`, strictly lifting the degeneracy
between vertices `3` and `4` (paper's `4` and `5`) and making `id` strictly beat `swap 3 4`,
`swap 1 2`, and `swap 1 2 * swap 3 4`. -/
theorem branchedDigraph_attribute_propagation :
    let attr : Fin 5 → Bool := fun v ↦ v == 1
    let V := categoricalAttrMatrixNoError attr attr
    let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
    let X2 := dgMatrixX branchedDigraph branchedDigraph V 0 E 1
    X2 3 3 = 3 ∧ X2 4 4 = 3 ∧ X2 3 4 = 1 ∧ X2 4 3 = 1 ∧
    lapScoreBijection X2 (Equiv.swap (3 : Fin 5) 4) <
      lapScoreBijection X2 (Equiv.refl (Fin 5)) ∧
    lapScoreBijection X2 (Equiv.swap (1 : Fin 5) 2) <
      lapScoreBijection X2 (Equiv.refl (Fin 5)) ∧
    lapScoreBijection X2 (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4) <
      lapScoreBijection X2 (Equiv.refl (Fin 5)) := by
  intro attr V E X2
  have hX1 : ∀ u v : Fin 5,
      dgInitMatrix branchedDigraph branchedDigraph V 0 E u v =
        V u v *
          ((directedOutDegree branchedDigraph u : ℝ) * (directedOutDegree branchedDigraph v : ℝ) +
            (directedInDegree branchedDigraph u : ℝ) * (directedInDegree branchedDigraph v : ℝ)) :=
    branchedDigraph_init_allOnes_E V
  rcases branchedDigraph_step_entries (dgInitMatrix branchedDigraph branchedDigraph V 0 E) with
    ⟨_, h11, h12, h21, h22, h33, h34, h43, h44⟩
  have hX2_eq : X2 = dgMatrixStepX branchedDigraph branchedDigraph
      (dgMatrixStepY branchedDigraph branchedDigraph
        (dgInitMatrix branchedDigraph branchedDigraph V 0 E)) :=
    branchedDigraph_X2_eq V E
  have h11' : X2 1 1 = 9 := by
    rw [hX2_eq, h11]; simp only [hX1, V, categoricalAttrMatrixNoError_apply, attr,
      branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]; norm_num
  have h22' : X2 2 2 = 9 := by
    rw [hX2_eq, h22]; simp only [hX1, V, categoricalAttrMatrixNoError_apply, attr,
      branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]; norm_num
  have h12' : X2 1 2 = 5 := by
    rw [hX2_eq, h12]; simp only [hX1, V, categoricalAttrMatrixNoError_apply, attr,
      branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]; norm_num
  have h21' : X2 2 1 = 5 := by
    rw [hX2_eq, h21]; simp only [hX1, V, categoricalAttrMatrixNoError_apply, attr,
      branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]; norm_num
  have h33' : X2 3 3 = 3 := by
    rw [hX2_eq, h33]; simp only [hX1, V, categoricalAttrMatrixNoError_apply, attr,
      branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]; norm_num
  have h44' : X2 4 4 = 3 := by
    rw [hX2_eq, h44]; simp only [hX1, V, categoricalAttrMatrixNoError_apply, attr,
      branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]; norm_num
  have h34' : X2 3 4 = 1 := by
    rw [hX2_eq, h34]; simp only [hX1, V, categoricalAttrMatrixNoError_apply, attr,
      branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]; norm_num
  have h43' : X2 4 3 = 1 := by
    rw [hX2_eq, h43]; simp only [hX1, V, categoricalAttrMatrixNoError_apply, attr,
      branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]; norm_num
  refine ⟨h33', h44', h34', h43', ?_, ?_, ?_⟩
  · simp only [lapScoreBijection_eq, Fin.sum_univ_five, Equiv.refl_apply, Equiv.swap_apply_def]
    norm_num [h11', h22', h33', h44', h34', h43']
    linarith
  · simp only [lapScoreBijection_eq, Fin.sum_univ_five, Equiv.refl_apply, Equiv.swap_apply_def]
    norm_num [h11', h22', h12', h21', h33', h44']
    linarith
  · simp only [lapScoreBijection_eq, Fin.sum_univ_five, Equiv.refl_apply, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def]
    norm_num [h11', h22', h12', h21', h33', h44', h34', h43']
    linarith

/-- Incompatible single-vertex attribute theorem on the 5-vertex branched digraph (Section
4.1.3, `main.tex:434-454`): when all
vertices of `G_A` share attribute `false` while vertex `1` (paper's vertex `2`) of `G_B` has
incompatible attribute `true`, GASM modifies `X_1` symmetrically (`δ₁₂(X_1) = 0`, `δ₃₄(X_1) = 0`)
and yields `X_2` scores `X_2(0,0) = 20`, `X_2(1,1) = X_2(2,1) = 5`, `X_2(1,2) = X_2(2,2) = 9`,
`X_2(3,3) = X_2(4,3) = 1`, `X_2(3,4) = X_2(4,4) = 3`, so all 4 branch-preserving matchings
(including both `q_S = 1` isomorphisms `id` and `swap 1 2 * swap 3 4`) tie at LAP score `38`,
preserving the structural preference over mismatched levels (and allowing arbitrarily small
symmetric noise via `branchedDigraph_noise_symmetry_breaking` to isolate the `q_S = 1`
solutions). -/
theorem branchedDigraph_incompatible_attribute :
    let attrA : Fin 5 → Bool := fun _ ↦ false
    let attrB : Fin 5 → Bool := fun v ↦ v == 1
    let V := categoricalAttrMatrixNoError attrA attrB
    let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
    let X1 := dgMatrixX branchedDigraph branchedDigraph V 0 E 0
    let X2 := dgMatrixX branchedDigraph branchedDigraph V 0 E 1
    let σ_id : Equiv.Perm (Fin 5) := Equiv.refl (Fin 5)
    let σ_iso : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 3 4
    branchGapMid X1 = 0 ∧ branchGapLeaf X1 = 0 ∧
    X2 0 0 = 20 ∧ X2 1 1 = 5 ∧ X2 2 1 = 5 ∧ X2 1 2 = 9 ∧ X2 2 2 = 9 ∧
    X2 3 3 = 1 ∧ X2 4 3 = 1 ∧ X2 3 4 = 3 ∧ X2 4 4 = 3 ∧
    lapScoreBijection X2 σ_id = 38 ∧ lapScoreBijection X2 σ_iso = 38 := by
  intro attrA attrB V E X1 X2 σ_id σ_iso
  have hX1 : ∀ u v : Fin 5,
      dgInitMatrix branchedDigraph branchedDigraph V 0 E u v =
        V u v *
          ((directedOutDegree branchedDigraph u : ℝ) * (directedOutDegree branchedDigraph v : ℝ) +
            (directedInDegree branchedDigraph u : ℝ) *
              (directedInDegree branchedDigraph v : ℝ)) :=
    branchedDigraph_init_allOnes_E V
  rcases branchedDigraph_step_entries (dgInitMatrix branchedDigraph branchedDigraph V 0 E) with
    ⟨h00, h11, h12, h21, h22, h33, h34, h43, h44⟩
  have hX2_eq : X2 = dgMatrixStepX branchedDigraph branchedDigraph
      (dgMatrixStepY branchedDigraph branchedDigraph
        (dgInitMatrix branchedDigraph branchedDigraph V 0 E)) :=
    branchedDigraph_X2_eq V E
  have hgap1 : branchGapMid X1 = 0 := by
    dsimp only [X1]
    rw [dgMatrixX_zero]
    simp only [branchGapMid, hX1, V, categoricalAttrMatrixNoError_apply, attrA, attrB,
      branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]
    norm_num
  have hgap2 : branchGapLeaf X1 = 0 := by
    dsimp only [X1]
    rw [dgMatrixX_zero]
    simp only [branchGapLeaf, hX1, V, categoricalAttrMatrixNoError_apply, attrA, attrB,
      branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]
    norm_num
  have hscores :
      X2 0 0 = 20 ∧ X2 1 1 = 5 ∧ X2 2 1 = 5 ∧ X2 1 2 = 9 ∧ X2 2 2 = 9 ∧
        X2 3 3 = 1 ∧ X2 4 3 = 1 ∧ X2 3 4 = 3 ∧ X2 4 4 = 3 := by
    rw [hX2_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp only [h00, h11, h12, h21, h22, h33, h34, h43, h44, hX1, V,
        categoricalAttrMatrixNoError_apply, attrA, attrB,
        branchedDigraph_outDegree_val, branchedDigraph_inDegree_val]
      norm_num
  rcases hscores with ⟨s00, s11, s21, s12, s22, s33, s43, s34, s44⟩
  refine ⟨hgap1, hgap2, s00, s11, s21, s12, s22, s33, s43, s34, s44, ?_, ?_⟩
  · simp only [lapScoreBijection_eq, Fin.sum_univ_five, σ_id, Equiv.refl_apply,
      s00, s11, s22, s33, s44]
    norm_num
  · simp only [lapScoreBijection_eq, Fin.sum_univ_five, σ_iso, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def]
    norm_num [s00, s12, s21, s34, s43]

/-- Unconditional non-vacuity witness for the directed and undirected GASM spectral convergence
theorems (`dgScoreX_normalized_tendsto`, `ugScoreX_normalized_tendsto`) and the symmetry-breaking
recurrence (`branchedDigraph_noise_symmetry_breaking`) on non-degenerate graphs (`branchedDigraph`
on 5 vertices and `path4Graph` on 4 vertices). -/
theorem gasm_convergence_and_symmetry_nonvacuity :
    (dgMatrixX branchedDigraph branchedDigraph (allOnesMatrix (Fin 5) (Fin 5)) 0
      (allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)) 1 ≠ 0) ∧
    (ugMatrixX path4Graph path4Graph (allOnesMatrix (Fin 4) (Fin 4)) 0
      (allOnesMatrix path4Graph.Edge path4Graph.Edge) 1 ≠ 0) ∧
    (let attr : Fin 5 → Bool := fun v ↦ v == 1
     let V := categoricalAttrMatrixNoError attr attr
     let E := allOnesMatrix (DirectedEdge branchedDigraph) (DirectedEdge branchedDigraph)
     0 < branchGapMid (dgMatrixX branchedDigraph branchedDigraph V 0 E 0) ∧
     0 ≤ branchGapLeaf (dgMatrixX branchedDigraph branchedDigraph V 0 E 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h48 := branchedDigraph_noiseless_degeneracy.1
    rw [h0] at h48
    simp only [lapScoreBijection_eq, Matrix.zero_apply, Finset.sum_const_zero] at h48
    norm_num at h48
  · intro h0
    have hpos : 0 < ugMatrixX path4Graph path4Graph (allOnesMatrix (Fin 4) (Fin 4)) 0
        (allOnesMatrix path4Graph.Edge path4Graph.Edge) 1 0 0 := by
      rw [ugMatrixX_succ, ugMatrixX_zero, ugMatrixStepX_eq, ugMatrixStepY_eq]
      let e₀ : path4Graph.Edge := ⟨s(0, 1), by
        rw [UndirectedGraph.hasEdge_mk, path4Graph_adj_iff]
        simp [SimpleGraph.pathGraph_adj]⟩
      have hinc : path4Graph.incidenceMatrix 0 e₀ = 1 := by
        simp [UndirectedGraph.incidenceMatrix_apply, e₀]
      have hinc_nn : ∀ (u : Fin 4) (e : path4Graph.Edge), 0 ≤ path4Graph.incidenceMatrix u e := by
        intro u e
        simp only [UndirectedGraph.incidenceMatrix_apply]
        split_ifs <;> norm_num
      have hinit_nn : ∀ u v : Fin 4,
          0 ≤ ugInitMatrix path4Graph path4Graph (allOnesMatrix (Fin 4) (Fin 4)) 0
            (allOnesMatrix path4Graph.Edge path4Graph.Edge) u v := by
        intro u v
        rw [ugInitMatrix_eq]
        simp only [Matrix.hadamard_apply, allOnesMatrix_apply, add_zero, one_mul,
          Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_nonneg fun eB _ ↦ mul_nonneg
          (Finset.sum_nonneg fun eA _ ↦ mul_nonneg (hinc_nn u eA) zero_le_one) (hinc_nn v eB)
      have hinit_pos :
          0 < ugInitMatrix path4Graph path4Graph (allOnesMatrix (Fin 4) (Fin 4)) 0
            (allOnesMatrix path4Graph.Edge path4Graph.Edge) 0 0 := by
        rw [ugInitMatrix_eq]
        simp only [Matrix.hadamard_apply, allOnesMatrix_apply, add_zero, one_mul,
          Matrix.mul_apply, Matrix.transpose_apply]
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun eB _ ↦ mul_nonneg
          (Finset.sum_nonneg fun eA _ ↦ mul_nonneg (hinc_nn 0 eA) zero_le_one) (hinc_nn 0 eB))
          (Finset.mem_univ e₀))
        rw [hinc, mul_one]
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun eA _ ↦ mul_nonneg
          (hinc_nn 0 eA) zero_le_one) (Finset.mem_univ e₀))
        rw [hinc, mul_one]
        exact zero_lt_one
      have hY_nn : ∀ a b : path4Graph.Edge,
          0 ≤ (path4Graph.incidenceMatrixᵀ *
            ugInitMatrix path4Graph path4Graph (allOnesMatrix (Fin 4) (Fin 4)) 0
              (allOnesMatrix path4Graph.Edge path4Graph.Edge) *
            path4Graph.incidenceMatrix) a b := by
        intro a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_nonneg fun x _ ↦ mul_nonneg
          (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hinc_nn y a) (hinit_nn y x)) (hinc_nn x b)
      have hY_pos :
          0 < (path4Graph.incidenceMatrixᵀ *
            ugInitMatrix path4Graph path4Graph (allOnesMatrix (Fin 4) (Fin 4)) 0
              (allOnesMatrix path4Graph.Edge path4Graph.Edge) *
            path4Graph.incidenceMatrix) e₀ e₀ := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun x _ ↦ mul_nonneg
          (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hinc_nn y e₀) (hinit_nn y x)) (hinc_nn x e₀))
          (Finset.mem_univ (0 : Fin 4)))
        rw [hinc, mul_one]
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun y _ ↦ mul_nonneg
          (hinc_nn y e₀) (hinit_nn y 0)) (Finset.mem_univ (0 : Fin 4)))
        rw [hinc, one_mul]
        exact hinit_pos
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun b _ ↦ mul_nonneg
        (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hinc_nn 0 a) (hY_nn a b)) (hinc_nn 0 b))
        (Finset.mem_univ e₀))
      rw [hinc, mul_one]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun a _ ↦ mul_nonneg
        (hinc_nn 0 a) (hY_nn a e₀)) (Finset.mem_univ e₀))
      rw [hinc, one_mul]
      exact hY_pos
    rw [h0, Matrix.zero_apply] at hpos
    exact lt_irrefl 0 hpos
  · intro attr V E
    have hX1 : ∀ u v : Fin 5,
        dgInitMatrix branchedDigraph branchedDigraph V 0 E u v =
          V u v *
            ((directedOutDegree branchedDigraph u : ℝ) * (directedOutDegree branchedDigraph v : ℝ) +
              (directedInDegree branchedDigraph u : ℝ) *
                (directedInDegree branchedDigraph v : ℝ)) :=
      branchedDigraph_init_allOnes_E V
    rw [dgMatrixX_zero]
    constructor <;>
      simp only [branchGapMid, branchGapLeaf, hX1, V, categoricalAttrMatrixNoError_apply, attr,
        branchedDigraph_outDegree_val, branchedDigraph_inDegree_val] <;>
      norm_num

end Papers.arxiv_2409_20212
