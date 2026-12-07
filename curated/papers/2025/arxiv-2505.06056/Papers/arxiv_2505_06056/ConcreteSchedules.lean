module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Simon Märtens, Uwe Naumann,
"Scheduled Jacobian Chaining", arXiv:2505.06056 (v1),
https://arxiv.org/abs/2505.06056v1. Original paper copyright (c) 2025 Simon Märtens,
Uwe Naumann, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06056.Scheduling
public import Papers.arxiv_2505_06056.ChainProduct

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Concrete Task Graphs, Scheduled Example, and Machine-Pool Erratum

Concrete task-dependency digraphs, the 3-machine scheduled elimination example, lowest-machine
assignments, and the Case-1 `MachinePool.literalRight` counterexamples for Simon Märtens and
Uwe Naumann, *"Scheduled Jacobian Chaining"* (`arXiv:2505.06056v1`), inside
`namespace Papers.arxiv_2505_06056`:

1. **Figure 4, Section 2.2 Scheduled Example, and Figure 5**: `fig4Digraph`,
   `exampleScheduledSeqLength6` (step/accumulation counts, pooled steps, lowest-machine rule,
   symbolic `scheduledCost`, and matrix equivalence with `exampleSeqLength6`), and `fig5Digraph`.
2. **Case-1 Source Erratum Witnesses (`MachinePool.literalRight`)**:
   `literalRight_size_counterexample` and `literalRight_overlap_counterexample`.

## Main declarations

* `Papers.arxiv_2505_06056.fig4Digraph`,
  `Papers.arxiv_2505_06056.fig4Digraph_eq_exampleSeqLength6`,
  `Papers.arxiv_2505_06056.fig4Digraph_isStrictRootedInTree`
* `Papers.arxiv_2505_06056.exampleScheduledSeqLength6`,
  `Papers.arxiv_2505_06056.exampleScheduledSeqLength6_toPooledSteps`,
  `Papers.arxiv_2505_06056.exampleScheduledSeqLength6_lowestMachines`,
  `Papers.arxiv_2505_06056.exampleScheduledSeqLength6_scheduledCost`,
  `Papers.arxiv_2505_06056.exampleScheduledSeqLength6_evalMatrix_eq_exampleSeqLength6`
* `Papers.arxiv_2505_06056.fig5Digraph`,
  `Papers.arxiv_2505_06056.fig5Digraph_eq_exampleScheduledSeqLength6`,
  `Papers.arxiv_2505_06056.fig5Digraph_isStrictRootedInTree`
* `Papers.arxiv_2505_06056.literalRight_size_counterexample`,
  `Papers.arxiv_2505_06056.literalRight_overlap_counterexample`

## Source correspondence

* `\label{ssec:scheduling_problem}` and `\label{fig:task_dependencies}`
  (`content/02_scheduled_jacobian_chaining.tex:22-44`, `1234567.pdf`): `fig4Digraph` and its
  strict rooted in-tree coincidence with `exampleSeqLength6.depDigraph`.
* `\label{ssec:dp_with_scheduling}` and `\label{fig:task_dependencies_scheduled}`
  (`content/02_scheduled_jacobian_chaining.tex:129-165`, `12345678.pdf`):
  `exampleScheduledSeqLength6`, `exampleScheduledSeqLength6_toPooledSteps`,
  `exampleScheduledSeqLength6_lowestMachines`, `fig5Digraph`, and their properties.

## Formalization Notes

* Case-1 discrepancy at `content/02_scheduled_jacobian_chaining.tex:129`:
  `literalRight_size_counterexample` and `literalRight_overlap_counterexample` witness the
  failure of `[i_u - t^* + 1, i_u]` relative to `MachinePool.splitRight`.
-/

public section

namespace Papers.arxiv_2505_06056

/-! ### 1. Figure 4, Section 2.2 Scheduled Example, and Figure 5 -/

/-- The 6-vertex task dependency digraph from Figure 4 (`\label{fig:task_dependencies}`,
`1234567.pdf`) for the 6-step elimination sequence `exampleSeqLength6`. -/
def fig4Digraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5)

/-- Definitional unfolding of `fig4Digraph`. -/
theorem fig4Digraph_def :
    fig4Digraph =
      ⟨fun u v : Fin 6 ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨
          (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5)⟩ := by
  rfl

/-- Adjacency characterization of `fig4Digraph`. -/
@[simp]
theorem fig4Digraph_adj (u v : Fin 6) :
    fig4Digraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) := by
  exact Iff.rfl

private lemma depDigraph_adj_val_iff {i j : ℕ} (T : ElimTree i j) (u v : Fin T.numSteps) :
    T.depDigraph.Adj u v ↔ u.1 ≠ T.rootIdx.1 ∧ (T.parentIdx u).1 = v.1 := by
  rw [ElimTree.depDigraph_adj_iff]
  exact ⟨fun h ↦ ⟨fun heq ↦ h.1 (Fin.ext heq), congrArg Fin.val h.2⟩,
    fun h ↦ ⟨fun heq ↦ h.1 (congrArg Fin.val heq), Fin.ext h.2⟩⟩

/-- `fig4Digraph` coincides with the dependency digraph `exampleSeqLength6.depDigraph`. -/
theorem fig4Digraph_eq_exampleSeqLength6 : fig4Digraph = exampleSeqLength6.depDigraph := by
  ext u v
  rw [fig4Digraph_adj]
  have hEq : exampleSeqLength6.depDigraph.Adj u v ↔
      u.1 ≠ exampleSeqLength6.rootIdx.1 ∧ (exampleSeqLength6.parentIdx u).1 = v.1 :=
    depDigraph_adj_val_iff exampleSeqLength6 u v
  rw [hEq]
  clear hEq
  revert u v
  decide

/-- The Figure 4 dependency graph `fig4Digraph` is a strict rooted in-tree at root vertex `5`. -/
theorem fig4Digraph_isStrictRootedInTree : fig4Digraph.IsStrictRootedInTree 5 := by
  rw [fig4Digraph_eq_exampleSeqLength6]
  exact exampleSeqLength6.depDigraph_isStrictRootedInTree

/-- The 8-step scheduled elimination sequence for a chain of length 6 with 3 available machines
from Section 2.2 and Figure 5 (`\label{fig:task_dependencies_scheduled}`, `12345678.pdf`). -/
def exampleScheduledSeqLength6 : ScheduledElimTree 1 6 3 :=
  .eliMulPar 4 (by decide) (by decide) 1 (le_refl 1) (by decide)
    (.eliTan 5 (le_refl 5) (by decide) (.accTan 5 1))
    (.eliAdj 1 (le_refl 1) (by decide)
      (.eliMulPar 2 (le_refl 2) (by decide) 1 (le_refl 1) (by decide)
        (.eliAdj 3 (le_refl 3) (by decide) (.accAdj 4 1))
        (.accTan 2 1)))

/-- Definitional unfolding of `exampleScheduledSeqLength6`. -/
theorem exampleScheduledSeqLength6_def :
    exampleScheduledSeqLength6 =
      .eliMulPar 4 (by decide) (by decide) 1 (le_refl 1) (by decide)
        (.eliTan 5 (le_refl 5) (by decide) (.accTan 5 1))
        (.eliAdj 1 (le_refl 1) (by decide)
          (.eliMulPar 2 (le_refl 2) (by decide) 1 (le_refl 1) (by decide)
            (.eliAdj 3 (le_refl 3) (by decide) (.accAdj 4 1))
            (.accTan 2 1))) := by
  rfl

/-- `exampleScheduledSeqLength6` has 8 elimination/accumulation steps. -/
@[simp]
theorem exampleScheduledSeqLength6_numSteps :
    exampleScheduledSeqLength6.toElimTree.numSteps = 8 := by
  rw [exampleScheduledSeqLength6_def]; simp

/-- `exampleScheduledSeqLength6` performs 3 elemental accumulations. -/
@[simp]
theorem exampleScheduledSeqLength6_numAccumulations :
    exampleScheduledSeqLength6.toElimTree.numAccumulations = 3 := by
  rw [exampleScheduledSeqLength6_def]; simp

/-- Backtracking machine-pool assignment on `exampleScheduledSeqLength6` with `MachinePool.full 3`
produces the exact 8 pooled instructions from Section 2.2 and Figure 5. -/
theorem exampleScheduledSeqLength6_toPooledSteps :
    exampleScheduledSeqLength6.toPooledSteps (MachinePool.full 3) =
      [ (.accTan 5, ⟨1, 1⟩),
        (.eliTan 5 5 6, ⟨1, 1⟩),
        (.accAdj 4, ⟨2, 2⟩),
        (.eliAdj 3 3 4, ⟨2, 2⟩),
        (.accTan 2, ⟨3, 3⟩),
        (.eliMul 2 2 4, ⟨2, 3⟩),
        (.eliAdj 1 1 4, ⟨2, 3⟩),
        (.eliMul 1 4 6, ⟨1, 3⟩) ] := by
  rw [exampleScheduledSeqLength6_def]
  simp [MachinePool.ext_iff]

/-- Choosing the lowest machine identifier in each task's machine pool
(`content/02_scheduled_jacobian_chaining.tex:129`) on `exampleScheduledSeqLength6` yields the
machine assignment `[1, 1, 2, 2, 3, 2, 2, 1]`. -/
theorem exampleScheduledSeqLength6_lowestMachines :
    (exampleScheduledSeqLength6.toPooledSteps (MachinePool.full 3)).map
        (fun x ↦ x.2.lowestMachine) =
      [1, 1, 2, 2, 3, 2, 2, 1] := by
  rw [exampleScheduledSeqLength6_toPooledSteps]
  simp [MachinePool.lowestMachine_def]

/-- Exact symbolic scheduled makespan FMA cost of `exampleScheduledSeqLength6`. -/
theorem exampleScheduledSeqLength6_scheduledCost (n m E : ℕ → ℕ) :
    exampleScheduledSeqLength6.scheduledCost n m E =
      m 6 * m 4 * n 1 +
        max (E 5 * n 5 + n 5 * E 6)
          ((m 4 * m 2 * n 2 + max (E 4 * m 4 + m 4 * E 3) (E 2 * n 2)) + m 4 * E 1) := by
  rw [exampleScheduledSeqLength6_def]; simp

/-- Evaluating `exampleScheduledSeqLength6` yields the same Jacobian matrix product as
`exampleSeqLength6`. -/
theorem exampleScheduledSeqLength6_evalMatrix_eq_exampleSeqLength6 {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ) :
    exampleScheduledSeqLength6.toElimTree.evalMatrix F' =
      exampleSeqLength6.evalMatrix F' :=
  ElimTree.evalMatrix_eq F' exampleScheduledSeqLength6.toElimTree exampleSeqLength6

/-- The 8-vertex scheduled task dependency digraph from Figure 5
(`\label{fig:task_dependencies_scheduled}`, `12345678.pdf`) for `exampleScheduledSeqLength6`. -/
def fig5Digraph : Digraph (Fin 8) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 7) ∨ (u = 2 ∧ v = 3) ∨
      (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7)

/-- Definitional unfolding of `fig5Digraph`. -/
theorem fig5Digraph_def :
    fig5Digraph =
      ⟨fun u v : Fin 8 ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 7) ∨ (u = 2 ∧ v = 3) ∨
          (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7)⟩ := by
  rfl

/-- Adjacency characterization of `fig5Digraph`. -/
@[simp]
theorem fig5Digraph_adj (u v : Fin 8) :
    fig5Digraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 7) ∨ (u = 2 ∧ v = 3) ∨
        (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7) := by
  exact Iff.rfl

private def exampleScheduledSeqLength6Tree : ElimTree 1 6 :=
  .eliMul 4 (by decide) (by decide)
    (.eliTan 5 (le_refl 5) (by decide) (.accTan 5))
    (.eliAdj 1 (le_refl 1) (by decide)
      (.eliMul 2 (le_refl 2) (by decide)
        (.eliAdj 3 (le_refl 3) (by decide) (.accAdj 4))
        (.accTan 2)))

private lemma exampleScheduledSeqLength6_toElimTree_eq :
    exampleScheduledSeqLength6.toElimTree = exampleScheduledSeqLength6Tree := by
  rw [exampleScheduledSeqLength6_def]
  simp [exampleScheduledSeqLength6Tree]

private lemma fig5Digraph_eq_tree :
    fig5Digraph = exampleScheduledSeqLength6Tree.depDigraph := by
  ext u v
  rw [fig5Digraph_adj]
  have hEq : exampleScheduledSeqLength6Tree.depDigraph.Adj u v ↔
      u.1 ≠ exampleScheduledSeqLength6Tree.rootIdx.1 ∧
        (exampleScheduledSeqLength6Tree.parentIdx u).1 = v.1 :=
    depDigraph_adj_val_iff exampleScheduledSeqLength6Tree u v
  rw [hEq]
  clear hEq
  revert u v
  decide

/-- `fig5Digraph` coincides with the dependency digraph of `exampleScheduledSeqLength6.toElimTree`
(transported along `exampleScheduledSeqLength6_numSteps`). -/
theorem fig5Digraph_eq_exampleScheduledSeqLength6 :
    fig5Digraph =
      exampleScheduledSeqLength6_numSteps ▸
        exampleScheduledSeqLength6.toElimTree.depDigraph := by
  have haux : ∀ (T : ElimTree 1 6) (hN : T.numSteps = 8),
      T = exampleScheduledSeqLength6Tree → fig5Digraph = hN ▸ T.depDigraph := by
    rintro T hN rfl
    exact fig5Digraph_eq_tree
  exact haux exampleScheduledSeqLength6.toElimTree exampleScheduledSeqLength6_numSteps
    exampleScheduledSeqLength6_toElimTree_eq

/-- The Figure 5 scheduled dependency graph `fig5Digraph` is a strict rooted in-tree at `7`. -/
theorem fig5Digraph_isStrictRootedInTree : fig5Digraph.IsStrictRootedInTree 7 := by
  rw [fig5Digraph_eq_tree]
  exact exampleScheduledSeqLength6Tree.depDigraph_isStrictRootedInTree

/-! ### 2. Case-1 Source Erratum Witnesses (`MachinePool.literalRight`) -/

/-- Counterexample showing that `[i_u - t^* + 1, i_u]`
(`content/02_scheduled_jacobian_chaining.tex:129`) gives size `1 ≠ 3 - 1` on `MachinePool.full 3`
at `t^* = 1`, unlike `MachinePool.splitRight`. -/
theorem literalRight_size_counterexample :
    (MachinePool.full 3).literalRight 1 = ⟨3, 3⟩ ∧
      ((MachinePool.full 3).literalRight 1).size = 1 ∧
      ((MachinePool.full 3).literalRight 1).size ≠ 3 - 1 ∧
      (MachinePool.full 3).splitRight 1 = ⟨2, 3⟩ ∧
      ((MachinePool.full 3).splitRight 1).size = 2 := by
  refine ⟨by ext <;> simp, by simp [MachinePool.size_def],
    by simp [MachinePool.size_def], by ext <;> simp, by simp⟩

/-- Counterexample showing that on `MachinePool.full 3` with `t^* = 2`, `literalRight` overlaps
`splitLeft` at machine `2`, whereas `splitRight = [3, 3]` is strictly disjoint (`2 < 3`). -/
theorem literalRight_overlap_counterexample :
    (MachinePool.full 3).splitLeft 2 = ⟨1, 2⟩ ∧
      (MachinePool.full 3).literalRight 2 = ⟨2, 3⟩ ∧
      ((MachinePool.full 3).literalRight 2).il ≤ ((MachinePool.full 3).splitLeft 2).iu ∧
      ((MachinePool.full 3).splitLeft 2).iu < ((MachinePool.full 3).splitRight 2).il := by
  refine ⟨by ext <;> simp, by ext <;> simp, by simp, by simp⟩

end Papers.arxiv_2505_06056
