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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Core Sub-Chain and Elimination Tree Definitions

Core shared definitions for Simon Märtens and Uwe Naumann, *"Scheduled Jacobian Chaining"*
(`arXiv:2505.06056v1`), inside `namespace Papers.arxiv_2505_06056`:

1. **Cumulative DAG edge counts (`subchainEdges`)**: unified definition $\sum_{\nu=i}^j |E_\nu|$.
2. **Elimination trees and steps (`ElimTree`, `ElimStep`)**: syntax trees of `ACC TAN`, `ACC ADJ`,
   `ELI TAN`, `ELI ADJ`, and `ELI MUL` operations with post-order linearization, step and
   accumulation counts, sequential and critical-path FMA costs, dense-only and memory-feasibility
   predicates, and canonical tangent tree construction.

## Main declarations

* `Papers.arxiv_2505_06056.subchainEdges`
* `Papers.arxiv_2505_06056.ElimTree`, `Papers.arxiv_2505_06056.ElimStep`
* `Papers.arxiv_2505_06056.ElimTree.toSteps`, `Papers.arxiv_2505_06056.ElimTree.numSteps`,
  `Papers.arxiv_2505_06056.ElimTree.numAccumulations`
* `Papers.arxiv_2505_06056.ElimTree.rootStepCost`, `Papers.arxiv_2505_06056.ElimTree.seqCost`,
  `Papers.arxiv_2505_06056.ElimTree.parallelCost`
* `Papers.arxiv_2505_06056.ElimTree.IsDenseOnly`,
  `Papers.arxiv_2505_06056.ElimTree.IsMemoryFeasible`

## Source correspondence

Corresponds to Section 1.2–1.3 and Section 2.1–2.3 of
`content/`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_06056

open scoped BigOperators

/-! ### 1. Sub-Chain DAG Edge Counts -/

/-- The cumulative number of DAG edges $\sum_{\nu = i}^{j} |E_\nu|$ in the elemental modules
$F_i, \dots, F_j$ of a sub-chain. -/
def subchainEdges (E : ℕ → ℕ) (i j : ℕ) : ℕ :=
  ∑ ν ∈ Finset.Icc i j, E ν

theorem subchainEdges_def (E : ℕ → ℕ) (i j : ℕ) :
    subchainEdges E i j = ∑ ν ∈ Finset.Icc i j, E ν := by rfl

@[simp, grind =]
theorem subchainEdges_self (E : ℕ → ℕ) (i : ℕ) : subchainEdges E i i = E i := by
  simp [subchainEdges]

/-- When $j < i$, the sub-chain interval $[i, j]$ is empty and has zero cumulative edges. -/
theorem subchainEdges_of_gt {E : ℕ → ℕ} {i j : ℕ} (h : j < i) : subchainEdges E i j = 0 := by
  simp [subchainEdges, Finset.Icc_eq_empty (not_le_of_gt h)]

theorem le_subchainEdges_of_mem (E : ℕ → ℕ) {i j ν : ℕ} (hν : ν ∈ Finset.Icc i j) :
    E ν ≤ subchainEdges E i j :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hν

theorem subchainEdges_mono_left (E : ℕ → ℕ) {i₁ i₂ j : ℕ} (hi : i₁ ≤ i₂) :
    subchainEdges E i₂ j ≤ subchainEdges E i₁ j :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left hi)

theorem subchainEdges_mono_right (E : ℕ → ℕ) {i j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    subchainEdges E i j₁ ≤ subchainEdges E i j₂ :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hj)

/-- Splitting the cumulative edge count of $[i, j]$ at an intermediate index $k \in [i, j - 1]$. -/
theorem subchainEdges_split (E : ℕ → ℕ) {i k j : ℕ} (hik : i ≤ k) (hkj : k < j) :
    subchainEdges E i k + subchainEdges E (k + 1) j = subchainEdges E i j := by
  rw [subchainEdges_def, subchainEdges_def, subchainEdges_def]
  have hdisj : Disjoint (Finset.Icc i k) (Finset.Icc (k + 1) j) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_Icc] at hx₁ hx₂
    omega
  rw [← Finset.sum_union hdisj]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

/-- Monotonicity of `subchainEdges` under sub-interval inclusion $[i', j'] \subseteq [i, j]$. -/
theorem subchainEdges_le_of_subset (E : ℕ → ℕ) {i i' j' j : ℕ}
    (hi : i ≤ i') (hj : j' ≤ j) :
    subchainEdges E i' j' ≤ subchainEdges E i j :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc hi hj)

/-- If every elemental DAG in $[i, j]$ with $i \le j$ has at least one edge, the sub-chain edge
count is strictly positive. -/
theorem subchainEdges_pos {E : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j)
    (hE : ∀ ν ∈ Finset.Icc i j, 0 < E ν) :
    0 < subchainEdges E i j := by
  have hi : i ∈ Finset.Icc i j := Finset.mem_Icc.mpr ⟨le_refl i, hij⟩
  exact lt_of_lt_of_le (hE i hi) (le_subchainEdges_of_mem E hi)

/-! ### 2. Elimination Trees and Steps -/

/-- A typed elimination tree (bracketing / elimination sequence) computing the sub-chain Jacobian
$F'_{j, i}$ for indices $i \le j$ via `accTan`, `accAdj`, `eliTan`, `eliAdj`, and `eliMul`. -/
inductive ElimTree : ℕ → ℕ → Type
  | accTan (i : ℕ) : ElimTree i i
  | accAdj (i : ℕ) : ElimTree i i
  | eliTan {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
      (right : ElimTree i k) : ElimTree i j
  | eliAdj {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
      (left : ElimTree (k + 1) j) : ElimTree i j
  | eliMul {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
      (left : ElimTree (k + 1) j) (right : ElimTree i k) : ElimTree i j

/-- Every elimination tree `ElimTree i j` witnesses $i \le j$. -/
theorem ElimTree.le {i j : ℕ} (T : ElimTree i j) : i ≤ j := by
  cases T with
  | accTan i => exact le_refl i
  | accAdj i => exact le_refl i
  | eliTan _ hik hkj _ => exact le_trans hik (le_of_lt hkj)
  | eliAdj _ hik hkj _ => exact le_trans hik (le_of_lt hkj)
  | eliMul _ hik hkj _ _ => exact le_trans hik (le_of_lt hkj)

/-- A flat instruction in a linearized elimination sequence (Section 1.3). -/
inductive ElimStep : Type
  | accTan (i : ℕ) : ElimStep
  | accAdj (i : ℕ) : ElimStep
  | eliTan (i k j : ℕ) : ElimStep
  | eliAdj (i k j : ℕ) : ElimStep
  | eliMul (i k j : ℕ) : ElimStep
  deriving DecidableEq, Repr

/-- Topological post-order linearization of an `ElimTree i j` into a flat list of `ElimStep`
instructions. -/
def ElimTree.toSteps : {i j : ℕ} → ElimTree i j → List ElimStep
  | _, _, .accTan i => [.accTan i]
  | _, _, .accAdj i => [.accAdj i]
  | i, j, .eliTan k _ _ right => right.toSteps ++ [.eliTan i k j]
  | i, j, .eliAdj k _ _ left => left.toSteps ++ [.eliAdj i k j]
  | i, j, .eliMul k _ _ left right => left.toSteps ++ right.toSteps ++ [.eliMul i k j]

@[simp]
theorem ElimTree.toSteps_accTan (i : ℕ) :
    (ElimTree.accTan i).toSteps = [.accTan i] := by rfl

@[simp]
theorem ElimTree.toSteps_accAdj (i : ℕ) :
    (ElimTree.accAdj i).toSteps = [.accAdj i] := by rfl

@[simp]
theorem ElimTree.toSteps_eliTan {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (right : ElimTree i k) :
    (ElimTree.eliTan k hik hkj right).toSteps = right.toSteps ++ [.eliTan i k j] := by rfl

@[simp]
theorem ElimTree.toSteps_eliAdj {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) :
    (ElimTree.eliAdj k hik hkj left).toSteps = left.toSteps ++ [.eliAdj i k j] := by rfl

@[simp]
theorem ElimTree.toSteps_eliMul {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (right : ElimTree i k) :
    (ElimTree.eliMul k hik hkj left right).toSteps =
      left.toSteps ++ right.toSteps ++ [.eliMul i k j] := by rfl

/-- Total number of accumulation and elimination steps in an `ElimTree`. -/
@[expose] def ElimTree.numSteps : {i j : ℕ} → ElimTree i j → ℕ
  | _, _, .accTan _ => 1
  | _, _, .accAdj _ => 1
  | _, _, .eliTan _ _ _ right => right.numSteps + 1
  | _, _, .eliAdj _ _ _ left => left.numSteps + 1
  | _, _, .eliMul _ _ _ left right => left.numSteps + right.numSteps + 1

@[simp]
theorem ElimTree.numSteps_accTan (i : ℕ) : (ElimTree.accTan i).numSteps = 1 := rfl

@[simp]
theorem ElimTree.numSteps_accAdj (i : ℕ) : (ElimTree.accAdj i).numSteps = 1 := rfl

@[simp]
theorem ElimTree.numSteps_eliTan {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (right : ElimTree i k) :
    (ElimTree.eliTan k hik hkj right).numSteps = right.numSteps + 1 := rfl

@[simp]
theorem ElimTree.numSteps_eliAdj {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) :
    (ElimTree.eliAdj k hik hkj left).numSteps = left.numSteps + 1 := rfl

@[simp]
theorem ElimTree.numSteps_eliMul {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (right : ElimTree i k) :
    (ElimTree.eliMul k hik hkj left right).numSteps =
      left.numSteps + right.numSteps + 1 := rfl

@[simp]
theorem ElimTree.length_toSteps {i j : ℕ} (T : ElimTree i j) :
    T.toSteps.length = T.numSteps := by
  induction T with
  | accTan _ => rfl
  | accAdj _ => rfl
  | eliTan _ _ _ _ ih => simp [ih]
  | eliAdj _ _ _ _ ih => simp [ih]
  | eliMul _ _ _ _ _ ihL ihR => simp [ihL, ihR, Nat.add_assoc]

/-- Every elimination tree contains at least one step. -/
theorem ElimTree.numSteps_pos {i j : ℕ} (T : ElimTree i j) : 0 < T.numSteps := by
  cases T <;> simp

/-- Number of elemental Jacobian accumulation (`ACC TAN` / `ACC ADJ`) leaves in an `ElimTree`. -/
@[expose] def ElimTree.numAccumulations : {i j : ℕ} → ElimTree i j → ℕ
  | _, _, .accTan _ => 1
  | _, _, .accAdj _ => 1
  | _, _, .eliTan _ _ _ right => right.numAccumulations
  | _, _, .eliAdj _ _ _ left => left.numAccumulations
  | _, _, .eliMul _ _ _ left right => left.numAccumulations + right.numAccumulations

@[simp]
theorem ElimTree.numAccumulations_accTan (i : ℕ) :
    (ElimTree.accTan i).numAccumulations = 1 := rfl

@[simp]
theorem ElimTree.numAccumulations_accAdj (i : ℕ) :
    (ElimTree.accAdj i).numAccumulations = 1 := rfl

@[simp]
theorem ElimTree.numAccumulations_eliTan {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (right : ElimTree i k) :
    (ElimTree.eliTan k hik hkj right).numAccumulations = right.numAccumulations := rfl

@[simp]
theorem ElimTree.numAccumulations_eliAdj {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) :
    (ElimTree.eliAdj k hik hkj left).numAccumulations = left.numAccumulations := rfl

@[simp]
theorem ElimTree.numAccumulations_eliMul {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (right : ElimTree i k) :
    (ElimTree.numAccumulations (.eliMul k hik hkj left right)) =
      left.numAccumulations + right.numAccumulations := rfl

/-- Every elimination tree starts with at least one elemental accumulation step. -/
theorem ElimTree.one_le_numAccumulations {i j : ℕ} (T : ElimTree i j) :
    1 ≤ T.numAccumulations := by
  induction T with
  | accTan _ => exact le_refl 1
  | accAdj _ => exact le_refl 1
  | eliTan _ _ _ _ ih => exact ih
  | eliAdj _ _ _ _ ih => exact ih
  | eliMul _ _ _ _ _ ihL _ =>
    simp only [numAccumulations_eliMul]
    omega

/-- An elimination tree over $[i, j]$ performs at most $j - i + 1$ elemental accumulation steps. -/
theorem ElimTree.numAccumulations_le {i j : ℕ} (T : ElimTree i j) :
    T.numAccumulations ≤ j - i + 1 := by
  induction T with
  | accTan _ => simp
  | accAdj _ => simp
  | eliTan _ hik hkj _ ih =>
    simp only [numAccumulations_eliTan]
    omega
  | eliAdj _ hik hkj _ ih =>
    simp only [numAccumulations_eliAdj]
    omega
  | eliMul _ hik hkj _ _ ihL ihR =>
    simp only [numAccumulations_eliMul]
    omega

/-- Scalar FMA cost of the final (root) operation of an elimination tree `T : ElimTree i j`. -/
def ElimTree.rootStepCost (n m E : ℕ → ℕ) : {i j : ℕ} → ElimTree i j → ℕ
  | _, _, .accTan i => E i * n i
  | _, _, .accAdj i => E i * m i
  | i, j, .eliTan k _ _ _ => n i * subchainEdges E (k + 1) j
  | i, j, .eliAdj k _ _ _ => m j * subchainEdges E i k
  | i, j, .eliMul k _ _ _ _ => m j * m k * n i

@[simp]
theorem ElimTree.rootStepCost_accTan (n m E : ℕ → ℕ) (i : ℕ) :
    (ElimTree.accTan i).rootStepCost n m E = E i * n i := by rfl

@[simp]
theorem ElimTree.rootStepCost_accAdj (n m E : ℕ → ℕ) (i : ℕ) :
    (ElimTree.accAdj i).rootStepCost n m E = E i * m i := by rfl

@[simp]
theorem ElimTree.rootStepCost_eliTan (n m E : ℕ → ℕ) {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (right : ElimTree i k) :
    (ElimTree.eliTan k hik hkj right).rootStepCost n m E =
      n i * subchainEdges E (k + 1) j := by rfl

@[simp]
theorem ElimTree.rootStepCost_eliAdj (n m E : ℕ → ℕ) {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) :
    (ElimTree.eliAdj k hik hkj left).rootStepCost n m E =
      m j * subchainEdges E i k := by rfl

@[simp]
theorem ElimTree.rootStepCost_eliMul (n m E : ℕ → ℕ) {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (right : ElimTree i k) :
    (ElimTree.eliMul k hik hkj left right).rootStepCost n m E = m j * m k * n i := by rfl

/-- Total sequential scalar FMA cost of evaluating an elimination tree `T : ElimTree i j`. -/
def ElimTree.seqCost (n m E : ℕ → ℕ) : {i j : ℕ} → ElimTree i j → ℕ
  | _, _, .accTan i => E i * n i
  | _, _, .accAdj i => E i * m i
  | i, j, .eliTan k _ _ right =>
      right.seqCost n m E + n i * subchainEdges E (k + 1) j
  | i, j, .eliAdj k _ _ left =>
      left.seqCost n m E + m j * subchainEdges E i k
  | i, j, .eliMul k _ _ left right =>
      left.seqCost n m E + right.seqCost n m E + m j * m k * n i

@[simp]
theorem ElimTree.seqCost_accTan (n m E : ℕ → ℕ) (i : ℕ) :
    (ElimTree.accTan i).seqCost n m E = E i * n i := by rfl

@[simp]
theorem ElimTree.seqCost_accAdj (n m E : ℕ → ℕ) (i : ℕ) :
    (ElimTree.accAdj i).seqCost n m E = E i * m i := by rfl

@[simp]
theorem ElimTree.seqCost_eliTan (n m E : ℕ → ℕ) {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (right : ElimTree i k) :
    (ElimTree.eliTan k hik hkj right).seqCost n m E =
      right.seqCost n m E + n i * subchainEdges E (k + 1) j := by rfl

@[simp]
theorem ElimTree.seqCost_eliAdj (n m E : ℕ → ℕ) {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) :
    (ElimTree.eliAdj k hik hkj left).seqCost n m E =
      left.seqCost n m E + m j * subchainEdges E i k := by rfl

@[simp]
theorem ElimTree.seqCost_eliMul (n m E : ℕ → ℕ) {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (right : ElimTree i k) :
    (ElimTree.eliMul k hik hkj left right).seqCost n m E =
      left.seqCost n m E + right.seqCost n m E + m j * m k * n i := by rfl

/-- Critical-path makespan FMA cost of evaluating an elimination tree `T : ElimTree i j` under
unlimited parallelism ($t = \infty$). -/
def ElimTree.parallelCost (n m E : ℕ → ℕ) : {i j : ℕ} → ElimTree i j → ℕ
  | _, _, .accTan i => E i * n i
  | _, _, .accAdj i => E i * m i
  | i, j, .eliTan k _ _ right =>
      right.parallelCost n m E + n i * subchainEdges E (k + 1) j
  | i, j, .eliAdj k _ _ left =>
      left.parallelCost n m E + m j * subchainEdges E i k
  | i, j, .eliMul k _ _ left right =>
      m j * m k * n i + max (left.parallelCost n m E) (right.parallelCost n m E)

@[simp]
theorem ElimTree.parallelCost_accTan (n m E : ℕ → ℕ) (i : ℕ) :
    (ElimTree.accTan i).parallelCost n m E = E i * n i := by rfl

@[simp]
theorem ElimTree.parallelCost_accAdj (n m E : ℕ → ℕ) (i : ℕ) :
    (ElimTree.accAdj i).parallelCost n m E = E i * m i := by rfl

@[simp]
theorem ElimTree.parallelCost_eliTan (n m E : ℕ → ℕ) {i j : ℕ} (k : ℕ) (hik : i ≤ k)
    (hkj : k < j) (right : ElimTree i k) :
    (ElimTree.eliTan k hik hkj right).parallelCost n m E =
      right.parallelCost n m E + n i * subchainEdges E (k + 1) j := by rfl

@[simp]
theorem ElimTree.parallelCost_eliAdj (n m E : ℕ → ℕ) {i j : ℕ} (k : ℕ) (hik : i ≤ k)
    (hkj : k < j) (left : ElimTree (k + 1) j) :
    (ElimTree.eliAdj k hik hkj left).parallelCost n m E =
      left.parallelCost n m E + m j * subchainEdges E i k := by rfl

@[simp]
theorem ElimTree.parallelCost_eliMul (n m E : ℕ → ℕ) {i j : ℕ} (k : ℕ) (hik : i ≤ k)
    (hkj : k < j) (left : ElimTree (k + 1) j) (right : ElimTree i k) :
    (ElimTree.eliMul k hik hkj left right).parallelCost n m E =
      m j * m k * n i + max (left.parallelCost n m E) (right.parallelCost n m E) := by rfl

theorem ElimTree.parallelCost_le_seqCost (n m E : ℕ → ℕ) {i j : ℕ} (T : ElimTree i j) :
    T.parallelCost n m E ≤ T.seqCost n m E := by
  induction T <;> simp <;> omega

theorem ElimTree.rootStepCost_le_parallelCost (n m E : ℕ → ℕ) {i j : ℕ} (T : ElimTree i j) :
    T.rootStepCost n m E ≤ T.parallelCost n m E := by
  cases T <;> simp

theorem ElimTree.rootStepCost_le_seqCost (n m E : ℕ → ℕ) {i j : ℕ} (T : ElimTree i j) :
    T.rootStepCost n m E ≤ T.seqCost n m E :=
  le_trans (T.rootStepCost_le_parallelCost n m E) (T.parallelCost_le_seqCost n m E)

theorem ElimTree.rootStepCost_pos {n m E : ℕ → ℕ} {i j : ℕ} (T : ElimTree i j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m ν ∧ 0 < E ν) :
    0 < T.rootStepCost n m E := by
  cases T with
  | accTan i =>
    have hi := hpos i (Finset.mem_Icc.mpr ⟨le_refl i, le_refl i⟩)
    exact Nat.mul_pos hi.2.2 hi.1
  | accAdj i =>
    have hi := hpos i (Finset.mem_Icc.mpr ⟨le_refl i, le_refl i⟩)
    exact Nat.mul_pos hi.2.2 hi.2.1
  | eliTan k hik hkj _ =>
    have hi := hpos i (Finset.mem_Icc.mpr ⟨le_refl i, le_trans hik (le_of_lt hkj)⟩)
    refine Nat.mul_pos hi.1 (subchainEdges_pos (Nat.succ_le_of_lt hkj) fun ν hν ↦ ?_)
    rw [Finset.mem_Icc] at hν
    exact (hpos ν (Finset.mem_Icc.mpr ⟨by omega, hν.2⟩)).2.2
  | eliAdj k hik hkj _ =>
    have hj := hpos j (Finset.mem_Icc.mpr ⟨le_trans hik (le_of_lt hkj), le_refl j⟩)
    refine Nat.mul_pos hj.2.1 (subchainEdges_pos hik fun ν hν ↦ ?_)
    rw [Finset.mem_Icc] at hν
    exact (hpos ν (Finset.mem_Icc.mpr ⟨hν.1, by omega⟩)).2.2
  | eliMul k hik hkj _ _ =>
    have hi := hpos i (Finset.mem_Icc.mpr ⟨le_refl i, le_trans hik (le_of_lt hkj)⟩)
    have hk := hpos k (Finset.mem_Icc.mpr ⟨hik, le_of_lt hkj⟩)
    have hj := hpos j (Finset.mem_Icc.mpr ⟨le_trans hik (le_of_lt hkj), le_refl j⟩)
    exact Nat.mul_pos (Nat.mul_pos hj.2.1 hk.2.1) hi.1

theorem ElimTree.parallelCost_pos {n m E : ℕ → ℕ} {i j : ℕ} (T : ElimTree i j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m ν ∧ 0 < E ν) :
    0 < T.parallelCost n m E :=
  lt_of_lt_of_le (T.rootStepCost_pos hpos) (T.rootStepCost_le_parallelCost n m E)

theorem ElimTree.seqCost_pos {n m E : ℕ → ℕ} {i j : ℕ} (T : ElimTree i j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m ν ∧ 0 < E ν) :
    0 < T.seqCost n m E :=
  lt_of_lt_of_le (T.parallelCost_pos hpos) (T.parallelCost_le_seqCost n m E)

/-- Predicate characterizing dense-only Jacobian Chain Product bracketings (`accTan`, `accAdj`,
and `eliMul` only). -/
def ElimTree.IsDenseOnly : {i j : ℕ} → ElimTree i j → Prop
  | _, _, .accTan _ => True
  | _, _, .accAdj _ => True
  | _, _, .eliTan _ _ _ _ => False
  | _, _, .eliAdj _ _ _ _ => False
  | _, _, .eliMul _ _ _ left right => left.IsDenseOnly ∧ right.IsDenseOnly

@[simp] theorem ElimTree.isDenseOnly_accTan (i : ℕ) : (ElimTree.accTan i).IsDenseOnly := trivial
@[simp] theorem ElimTree.isDenseOnly_accAdj (i : ℕ) : (ElimTree.accAdj i).IsDenseOnly := trivial
@[simp] theorem ElimTree.isDenseOnly_eliTan {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (right : ElimTree i k) : (ElimTree.eliTan k hik hkj right).IsDenseOnly ↔ False := by
  exact Iff.rfl
@[simp] theorem ElimTree.isDenseOnly_eliAdj {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) : (ElimTree.eliAdj k hik hkj left).IsDenseOnly ↔ False := by
  exact Iff.rfl
@[simp] theorem ElimTree.isDenseOnly_eliMul {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (right : ElimTree i k) :
    (ElimTree.eliMul k hik hkj left right).IsDenseOnly ↔
      left.IsDenseOnly ∧ right.IsDenseOnly := by
  exact Iff.rfl

/-- Limited-memory feasibility predicate on an elimination tree `T : ElimTree i j` with respect to
an adjoint tape memory bound $\bar{M}$ (`Mbar`). -/
def ElimTree.IsMemoryFeasible (E : ℕ → ℕ) (Mbar : ℕ) : {i j : ℕ} → ElimTree i j → Prop
  | _, _, .accTan _ => True
  | _, _, .accAdj i => E i ≤ Mbar
  | _, _, .eliTan _ _ _ right => right.IsMemoryFeasible E Mbar
  | i, _, .eliAdj k _ _ left =>
      left.IsMemoryFeasible E Mbar ∧ subchainEdges E i k ≤ Mbar
  | _, _, .eliMul _ _ _ left right =>
      left.IsMemoryFeasible E Mbar ∧ right.IsMemoryFeasible E Mbar

@[simp] theorem ElimTree.isMemoryFeasible_accTan (E : ℕ → ℕ) (Mbar i : ℕ) :
    (ElimTree.accTan i).IsMemoryFeasible E Mbar := trivial
@[simp] theorem ElimTree.isMemoryFeasible_accAdj (E : ℕ → ℕ) (Mbar i : ℕ) :
    (ElimTree.accAdj i).IsMemoryFeasible E Mbar ↔ E i ≤ Mbar := by exact Iff.rfl
@[simp] theorem ElimTree.isMemoryFeasible_eliTan (E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ} (k : ℕ)
    (hik : i ≤ k) (hkj : k < j) (right : ElimTree i k) :
    (ElimTree.eliTan k hik hkj right).IsMemoryFeasible E Mbar ↔
      right.IsMemoryFeasible E Mbar := by exact Iff.rfl
@[simp] theorem ElimTree.isMemoryFeasible_eliAdj (E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ} (k : ℕ)
    (hik : i ≤ k) (hkj : k < j) (left : ElimTree (k + 1) j) :
    (ElimTree.eliAdj k hik hkj left).IsMemoryFeasible E Mbar ↔
      left.IsMemoryFeasible E Mbar ∧ subchainEdges E i k ≤ Mbar := by exact Iff.rfl
@[simp] theorem ElimTree.isMemoryFeasible_eliMul (E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ} (k : ℕ)
    (hik : i ≤ k) (hkj : k < j) (left : ElimTree (k + 1) j) (right : ElimTree i k) :
    (ElimTree.eliMul k hik hkj left right).IsMemoryFeasible E Mbar ↔
      left.IsMemoryFeasible E Mbar ∧ right.IsMemoryFeasible E Mbar := by exact Iff.rfl

theorem ElimTree.IsMemoryFeasible.mono {E : ℕ → ℕ} {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂)
    {i j : ℕ} {T : ElimTree i j} (hT : T.IsMemoryFeasible E M₁) :
    T.IsMemoryFeasible E M₂ := by
  induction T with
  | accTan _ => trivial
  | accAdj _ => simp only [isMemoryFeasible_accAdj] at hT ⊢; exact le_trans hT hM
  | eliTan _ _ _ _ ih => exact ih hT
  | eliAdj _ _ _ _ ih =>
    simp only [isMemoryFeasible_eliAdj] at hT ⊢
    exact ⟨ih hT.1, le_trans hT.2 hM⟩
  | eliMul _ _ _ _ _ ihL ihR =>
    simp only [isMemoryFeasible_eliMul] at hT ⊢
    exact ⟨ihL hT.1, ihR hT.2⟩

theorem ElimTree.isMemoryFeasible_of_subchainEdges_le {E : ℕ → ℕ} {Mbar : ℕ}
    {i j : ℕ} (T : ElimTree i j) (hM : subchainEdges E i j ≤ Mbar) :
    T.IsMemoryFeasible E Mbar := by
  induction T with
  | accTan _ => trivial
  | accAdj i => simpa using hM
  | eliTan k hik hkj _ ih =>
    exact ih (le_trans (subchainEdges_le_of_subset E (le_refl _) (le_of_lt hkj)) hM)
  | eliAdj k hik hkj _ ih =>
    refine ⟨ih (le_trans (subchainEdges_le_of_subset E (by omega) (le_refl _)) hM), ?_⟩
    exact le_trans (subchainEdges_le_of_subset E (le_refl _) (le_of_lt hkj)) hM
  | eliMul k hik hkj _ _ ihL ihR =>
    exact ⟨ihL (le_trans (subchainEdges_le_of_subset E (by omega) (le_refl _)) hM),
      ihR (le_trans (subchainEdges_le_of_subset E (le_refl _) (le_of_lt hkj)) hM)⟩

/-- Canonical right-associated dense elimination tree over $[i, j]$ ($i \le j$). -/
def ElimTree.canonicalTanTree (i : ℕ) : (j : ℕ) → i ≤ j → ElimTree i j
  | 0, hij => Nat.eq_zero_of_le_zero hij ▸ .accTan 0
  | j + 1, hij =>
      if h : i ≤ j then
        .eliMul j h (Nat.lt_succ_self j) (.accTan (j + 1)) (canonicalTanTree i j h)
      else
        have heq : i = j + 1 := by omega
        heq ▸ .accTan (j + 1)

theorem ElimTree.isDenseOnly_canonicalTanTree {i j : ℕ} (hij : i ≤ j) :
    (ElimTree.canonicalTanTree i j hij).IsDenseOnly := by
  induction j with
  | zero => have hi : i = 0 := Nat.eq_zero_of_le_zero hij; subst hi; trivial
  | succ j ih =>
    unfold ElimTree.canonicalTanTree
    split_ifs with h
    · exact ⟨trivial, ih h⟩
    · have heq : i = j + 1 := by omega
      subst heq; trivial

theorem ElimTree.isMemoryFeasible_canonicalTanTree (E : ℕ → ℕ) (Mbar : ℕ)
    {i j : ℕ} (hij : i ≤ j) :
    (ElimTree.canonicalTanTree i j hij).IsMemoryFeasible E Mbar := by
  induction j with
  | zero => have hi : i = 0 := Nat.eq_zero_of_le_zero hij; subst hi; trivial
  | succ j ih =>
    unfold ElimTree.canonicalTanTree
    split_ifs with h
    · exact ⟨trivial, ih h⟩
    · have heq : i = j + 1 := by omega
      subst heq; trivial

theorem ElimTree.exists_isDenseOnly_and_isMemoryFeasible (E : ℕ → ℕ) (Mbar : ℕ)
    {i j : ℕ} (hij : i ≤ j) :
    ∃ T : ElimTree i j, T.IsDenseOnly ∧ T.IsMemoryFeasible E Mbar :=
  ⟨ElimTree.canonicalTanTree i j hij,
    ElimTree.isDenseOnly_canonicalTanTree hij,
    ElimTree.isMemoryFeasible_canonicalTanTree E Mbar hij⟩

end Papers.arxiv_2505_06056
