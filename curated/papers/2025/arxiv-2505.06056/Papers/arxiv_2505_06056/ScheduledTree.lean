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

public import Papers.arxiv_2505_06056.Defs

import Mathlib.Tactic.Linarith

/-!
# Machine Pools and Scheduled Elimination Trees

Machine pools and thread-partitioned scheduled elimination trees (`MachinePool` and
`ScheduledElimTree`) for Simon Märtens and Uwe Naumann, *"Scheduled Jacobian Chaining"*
(`arXiv:2505.06056v1`), inside `namespace Papers.arxiv_2505_06056`:

1. **`MachinePool`**: contiguous machine identifier pools $[i_l, i_u]$, repaired right split
   `[i_l + t^*, i_u] = [i_u - (t - t^*) + 1, i_u]`, and literal paper formula `literalRight`
   ($[i_u - t^* + 1, i_u]$).
2. **`ScheduledElimTree`**: elimination trees augmented with thread counts and serial/parallel
   multiplication splits, scheduled makespan cost `scheduledCost`, backtracking pooled step list
   `toPooledSteps`, and canonical serial embedding `ElimTree.toSerialScheduled`.

## Main declarations

* `Papers.arxiv_2505_06056.MachinePool`, `Papers.arxiv_2505_06056.MachinePool.splitLeft`,
  `Papers.arxiv_2505_06056.MachinePool.splitRight`,
  `Papers.arxiv_2505_06056.MachinePool.literalRight`
* `Papers.arxiv_2505_06056.ScheduledElimTree`,
  `Papers.arxiv_2505_06056.ScheduledElimTree.toElimTree`,
  `Papers.arxiv_2505_06056.ScheduledElimTree.scheduledCost`,
  `Papers.arxiv_2505_06056.ScheduledElimTree.toPooledSteps`
* `Papers.arxiv_2505_06056.ElimTree.toSerialScheduled`

## Source correspondence

Corresponds to Section 2.2 (`\label{ssec:dp_with_scheduling}`, Figure 3
`\label{eqn:scheduled_chaining}`) of
`content/02_scheduled_jacobian_chaining.tex`.

## Formalization Notes

Includes `MachinePool.literalRight` representing the literal formula $[i_u - t^* + 1, i_u]$ at
`content/02_scheduled_jacobian_chaining.tex:129` alongside the repaired partition
`MachinePool.splitRight` ($[i_l + t^*, i_u] = [i_u - (t - t^*) + 1, i_u]$).
-/

public section

namespace Papers.arxiv_2505_06056

/-! ### 1. Machine Pools -/

/-- A contiguous pool $[i_l, i_u]$ of 1-indexed machine identifiers (Section 2.2, line 129). -/
@[ext]
structure MachinePool where
  /-- Lower bound $i_l$ of the contiguous machine identifier pool $[i_l, i_u]$. -/
  il : ℕ
  /-- Upper bound $i_u$ of the contiguous machine identifier pool $[i_l, i_u]$. -/
  iu : ℕ
  deriving DecidableEq, Repr

namespace MachinePool

/-- Number of machines $i_u - i_l + 1$ in the contiguous pool $[i_l, i_u]$. -/
def size (p : MachinePool) : ℕ := p.iu + 1 - p.il

theorem size_def (p : MachinePool) : p.size = p.iu + 1 - p.il := by rfl

/-- Validity predicate on a machine pool $[i_l, i_u]$ requiring 1-based non-empty bounds
($1 \le i_l \le i_u$). -/
def IsValid (p : MachinePool) : Prop := 1 ≤ p.il ∧ p.il ≤ p.iu

theorem isValid_def (p : MachinePool) : p.IsValid ↔ 1 ≤ p.il ∧ p.il ≤ p.iu := by exact Iff.rfl

theorem IsValid.size_pos {p : MachinePool} (hp : p.IsValid) : 1 ≤ p.size := by
  rcases hp with ⟨_, hle⟩
  rw [size_def]
  omega

/-- Lowest machine identifier $i_l$ selected from a machine pool $[i_l, i_u]$. -/
def lowestMachine (p : MachinePool) : ℕ := p.il

theorem lowestMachine_def (p : MachinePool) : p.lowestMachine = p.il := by rfl

/-- The full $t$-machine pool $[1, t]$ assigned to the root of a scheduled elimination tree. -/
def full (t : ℕ) : MachinePool := ⟨1, t⟩

@[simp] theorem full_il (t : ℕ) : (full t).il = 1 := by rfl
@[simp] theorem full_iu (t : ℕ) : (full t).iu = t := by rfl
@[simp] theorem full_size (t : ℕ) : (full t).size = t := by simp [full, size_def]

theorem full_isValid {t : ℕ} (ht : 1 ≤ t) : (full t).IsValid := ⟨le_rfl, ht⟩

/-- Left sub-problem machine pool $[i_l, i_l + t^* - 1]$ allocated to `left` in a parallel split. -/
def splitLeft (p : MachinePool) (tstar : ℕ) : MachinePool := ⟨p.il, p.il + tstar - 1⟩

@[simp] theorem splitLeft_il (p : MachinePool) (tstar : ℕ) :
    (p.splitLeft tstar).il = p.il := by rfl
@[simp] theorem splitLeft_iu (p : MachinePool) (tstar : ℕ) :
    (p.splitLeft tstar).iu = p.il + tstar - 1 := by rfl

/-- Repaired right sub-problem machine pool $[i_l + t^*, i_u] = [i_u - (t - t^*) + 1, i_u]$. -/
def splitRight (p : MachinePool) (tstar : ℕ) : MachinePool := ⟨p.il + tstar, p.iu⟩

@[simp] theorem splitRight_il (p : MachinePool) (tstar : ℕ) :
    (p.splitRight tstar).il = p.il + tstar := by rfl
@[simp] theorem splitRight_iu (p : MachinePool) (tstar : ℕ) :
    (p.splitRight tstar).iu = p.iu := by rfl

/-- Literal right sub-problem formula $[i_u - t^* + 1, i_u]$ printed at
`content/02_scheduled_jacobian_chaining.tex:129` (Case-1 erratum). -/
def literalRight (p : MachinePool) (tstar : ℕ) : MachinePool := ⟨p.iu - tstar + 1, p.iu⟩

@[simp] theorem literalRight_il (p : MachinePool) (tstar : ℕ) :
    (p.literalRight tstar).il = p.iu - tstar + 1 := by rfl
@[simp] theorem literalRight_iu (p : MachinePool) (tstar : ℕ) :
    (p.literalRight tstar).iu = p.iu := by rfl

theorem splitRight_il_eq {p : MachinePool} {tstar : ℕ} (hp : p.IsValid)
    (htstar : tstar < p.size) :
    (p.splitRight tstar).il = p.iu - (p.size - tstar) + 1 := by
  rcases hp with ⟨_, _⟩
  simp only [splitRight_il, size_def] at *
  omega

@[simp]
theorem splitLeft_size (p : MachinePool) {tstar : ℕ} (htstar : 1 ≤ tstar) :
    (p.splitLeft tstar).size = tstar := by
  simp only [size_def, splitLeft_il, splitLeft_iu]
  omega

@[simp]
theorem splitRight_size (p : MachinePool) (tstar : ℕ) :
    (p.splitRight tstar).size = p.size - tstar := by
  simp only [size_def, splitRight_il, splitRight_iu]
  omega

theorem splitLeft_isValid {p : MachinePool} {tstar : ℕ} (hp : p.IsValid) (htstar : 1 ≤ tstar) :
    (p.splitLeft tstar).IsValid := by
  rcases hp with ⟨_, _⟩
  simp only [isValid_def, splitLeft_il, splitLeft_iu] at *
  omega

theorem splitRight_isValid {p : MachinePool} {tstar : ℕ} (hp : p.IsValid)
    (htstar : tstar < p.size) :
    (p.splitRight tstar).IsValid := by
  rcases hp with ⟨_, _⟩
  simp only [isValid_def, splitRight_il, splitRight_iu, size_def] at *
  omega

theorem splitLeft_size_add_splitRight_size {p : MachinePool} {tstar : ℕ}
    (htstar_pos : 1 ≤ tstar) (htstar_lt : tstar < p.size) :
    (p.splitLeft tstar).size + (p.splitRight tstar).size = p.size := by
  rw [splitLeft_size p htstar_pos, splitRight_size p tstar]
  omega

theorem splitLeft_iu_lt_splitRight_il (p : MachinePool) {tstar : ℕ} (htstar : 1 ≤ tstar) :
    (p.splitLeft tstar).iu < (p.splitRight tstar).il := by
  simp only [splitLeft_iu, splitRight_il]
  omega

end MachinePool

/-! ### 2. Scheduled Elimination Trees -/

/-- A scheduled elimination tree over sub-chain $[i, j]$ with $t$ available machines/threads. -/
inductive ScheduledElimTree : ℕ → ℕ → ℕ → Type
  | accTan (i t : ℕ) : ScheduledElimTree i i t
  | accAdj (i t : ℕ) : ScheduledElimTree i i t
  | eliTan {i j t : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
      (right : ScheduledElimTree i k t) : ScheduledElimTree i j t
  | eliAdj {i j t : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
      (left : ScheduledElimTree (k + 1) j t) : ScheduledElimTree i j t
  | eliMulSerial {i j t : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
      (left : ScheduledElimTree (k + 1) j t) (right : ScheduledElimTree i k t) :
      ScheduledElimTree i j t
  | eliMulPar {i j t : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
      (tstar : ℕ) (htstar_pos : 1 ≤ tstar) (htstar_lt : tstar < t)
      (left : ScheduledElimTree (k + 1) j tstar)
      (right : ScheduledElimTree i k (t - tstar)) :
      ScheduledElimTree i j t

namespace ScheduledElimTree

/-- Forgetful projection mapping a `ScheduledElimTree i j t` to its underlying `ElimTree i j`. -/
def toElimTree : {i j t : ℕ} → ScheduledElimTree i j t → ElimTree i j
  | _, _, _, .accTan i _ => .accTan i
  | _, _, _, .accAdj i _ => .accAdj i
  | _, _, _, .eliTan k hik hkj right => .eliTan k hik hkj right.toElimTree
  | _, _, _, .eliAdj k hik hkj left => .eliAdj k hik hkj left.toElimTree
  | _, _, _, .eliMulSerial k hik hkj left right =>
      .eliMul k hik hkj left.toElimTree right.toElimTree
  | _, _, _, .eliMulPar k hik hkj _ _ _ left right =>
      .eliMul k hik hkj left.toElimTree right.toElimTree

@[simp] theorem toElimTree_accTan (i t : ℕ) :
    (ScheduledElimTree.accTan i t).toElimTree = .accTan i := by rfl
@[simp] theorem toElimTree_accAdj (i t : ℕ) :
    (ScheduledElimTree.accAdj i t).toElimTree = .accAdj i := by rfl
@[simp] theorem toElimTree_eliTan {i j t : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (right : ScheduledElimTree i k t) :
    (ScheduledElimTree.eliTan k hik hkj right).toElimTree =
      .eliTan k hik hkj right.toElimTree := by rfl
@[simp] theorem toElimTree_eliAdj {i j t : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ScheduledElimTree (k + 1) j t) :
    (ScheduledElimTree.eliAdj k hik hkj left).toElimTree =
      .eliAdj k hik hkj left.toElimTree := by rfl
@[simp] theorem toElimTree_eliMulSerial {i j t : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ScheduledElimTree (k + 1) j t) (right : ScheduledElimTree i k t) :
    (ScheduledElimTree.eliMulSerial k hik hkj left right).toElimTree =
      .eliMul k hik hkj left.toElimTree right.toElimTree := by rfl
@[simp] theorem toElimTree_eliMulPar {i j t : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (tstar : ℕ) (htstar_pos : 1 ≤ tstar) (htstar_lt : tstar < t)
    (left : ScheduledElimTree (k + 1) j tstar) (right : ScheduledElimTree i k (t - tstar)) :
    (ScheduledElimTree.eliMulPar k hik hkj tstar htstar_pos htstar_lt left right).toElimTree =
      .eliMul k hik hkj left.toElimTree right.toElimTree := by rfl

theorem le {i j t : ℕ} (S : ScheduledElimTree i j t) : i ≤ j :=
  S.toElimTree.le

/-- Scheduled makespan FMA cost of a `ScheduledElimTree i j t`. -/
def scheduledCost (n m E : ℕ → ℕ) : {i j t : ℕ} → ScheduledElimTree i j t → ℕ
  | _, _, _, .accTan i _ => E i * n i
  | _, _, _, .accAdj i _ => E i * m i
  | i, j, _, .eliTan k _ _ right =>
      right.scheduledCost n m E + n i * subchainEdges E (k + 1) j
  | i, j, _, .eliAdj k _ _ left =>
      left.scheduledCost n m E + m j * subchainEdges E i k
  | i, j, _, .eliMulSerial k _ _ left right =>
      m j * m k * n i + (left.scheduledCost n m E + right.scheduledCost n m E)
  | i, j, _, .eliMulPar k _ _ _ _ _ left right =>
      m j * m k * n i + max (left.scheduledCost n m E) (right.scheduledCost n m E)

@[simp] theorem scheduledCost_accTan (n m E : ℕ → ℕ) (i t : ℕ) :
    (ScheduledElimTree.accTan i t).scheduledCost n m E = E i * n i := by rfl
@[simp] theorem scheduledCost_accAdj (n m E : ℕ → ℕ) (i t : ℕ) :
    (ScheduledElimTree.accAdj i t).scheduledCost n m E = E i * m i := by rfl
@[simp] theorem scheduledCost_eliTan (n m E : ℕ → ℕ) {i j t : ℕ} (k : ℕ) (hik : i ≤ k)
    (hkj : k < j) (right : ScheduledElimTree i k t) :
    (ScheduledElimTree.eliTan k hik hkj right).scheduledCost n m E =
      right.scheduledCost n m E + n i * subchainEdges E (k + 1) j := by rfl
@[simp] theorem scheduledCost_eliAdj (n m E : ℕ → ℕ) {i j t : ℕ} (k : ℕ) (hik : i ≤ k)
    (hkj : k < j) (left : ScheduledElimTree (k + 1) j t) :
    (ScheduledElimTree.eliAdj k hik hkj left).scheduledCost n m E =
      left.scheduledCost n m E + m j * subchainEdges E i k := by rfl
@[simp] theorem scheduledCost_eliMulSerial (n m E : ℕ → ℕ) {i j t : ℕ} (k : ℕ) (hik : i ≤ k)
    (hkj : k < j) (left : ScheduledElimTree (k + 1) j t) (right : ScheduledElimTree i k t) :
    (ScheduledElimTree.eliMulSerial k hik hkj left right).scheduledCost n m E =
      m j * m k * n i + (left.scheduledCost n m E + right.scheduledCost n m E) := by rfl
@[simp] theorem scheduledCost_eliMulPar (n m E : ℕ → ℕ) {i j t : ℕ} (k : ℕ) (hik : i ≤ k)
    (hkj : k < j) (tstar : ℕ) (htstar_pos : 1 ≤ tstar) (htstar_lt : tstar < t)
    (left : ScheduledElimTree (k + 1) j tstar) (right : ScheduledElimTree i k (t - tstar)) :
    (ScheduledElimTree.eliMulPar k hik hkj tstar htstar_pos htstar_lt left right).scheduledCost
        n m E =
      m j * m k * n i + max (left.scheduledCost n m E) (right.scheduledCost n m E) := by rfl

theorem parallelCost_le_scheduledCost (n m E : ℕ → ℕ) {i j t : ℕ}
    (S : ScheduledElimTree i j t) :
    S.toElimTree.parallelCost n m E ≤ S.scheduledCost n m E := by
  induction S <;> simp <;> omega

theorem scheduledCost_le_seqCost (n m E : ℕ → ℕ) {i j t : ℕ}
    (S : ScheduledElimTree i j t) :
    S.scheduledCost n m E ≤ S.toElimTree.seqCost n m E := by
  induction S <;> simp <;> omega

theorem scheduledCost_eq_seqCost_of_le_one (n m E : ℕ → ℕ) {i j t : ℕ}
    (S : ScheduledElimTree i j t) (ht : t ≤ 1) :
    S.scheduledCost n m E = S.toElimTree.seqCost n m E := by
  induction S with
  | accTan _ _ => simp
  | accAdj _ _ => simp
  | eliTan _ _ _ _ ih => simp [ih ht]
  | eliAdj _ _ _ _ ih => simp [ih ht]
  | eliMulSerial _ _ _ _ _ ihL ihR => simp [ihL ht, ihR ht]; omega
  | eliMulPar _ _ _ _ htstar_pos htstar_lt _ _ _ _ => omega

@[simp]
theorem scheduledCost_one_eq_seqCost (n m E : ℕ → ℕ) {i j : ℕ}
    (S : ScheduledElimTree i j 1) :
    S.scheduledCost n m E = S.toElimTree.seqCost n m E :=
  S.scheduledCost_eq_seqCost_of_le_one n m E le_rfl

/-- Backtracking machine-pool assignment (Section 2.2, line 129). -/
def toPooledSteps : {i j t : ℕ} → ScheduledElimTree i j t → MachinePool →
    List (ElimStep × MachinePool)
  | _, _, _, .accTan i _, p => [(.accTan i, p)]
  | _, _, _, .accAdj i _, p => [(.accAdj i, p)]
  | i, j, _, .eliTan k _ _ right, p => right.toPooledSteps p ++ [(.eliTan i k j, p)]
  | i, j, _, .eliAdj k _ _ left, p => left.toPooledSteps p ++ [(.eliAdj i k j, p)]
  | i, j, _, .eliMulSerial k _ _ left right, p =>
      left.toPooledSteps p ++ right.toPooledSteps p ++ [(.eliMul i k j, p)]
  | i, j, _, .eliMulPar k _ _ tstar _ _ left right, p =>
      left.toPooledSteps (p.splitLeft tstar) ++
        right.toPooledSteps (p.splitRight tstar) ++ [(.eliMul i k j, p)]

@[simp] theorem toPooledSteps_accTan (i t : ℕ) (p : MachinePool) :
    (ScheduledElimTree.accTan i t).toPooledSteps p = [(.accTan i, p)] := by rfl
@[simp] theorem toPooledSteps_accAdj (i t : ℕ) (p : MachinePool) :
    (ScheduledElimTree.accAdj i t).toPooledSteps p = [(.accAdj i, p)] := by rfl
@[simp] theorem toPooledSteps_eliTan {i j t : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (right : ScheduledElimTree i k t) (p : MachinePool) :
    (ScheduledElimTree.eliTan k hik hkj right).toPooledSteps p =
      right.toPooledSteps p ++ [(.eliTan i k j, p)] := by rfl
@[simp] theorem toPooledSteps_eliAdj {i j t : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ScheduledElimTree (k + 1) j t) (p : MachinePool) :
    (ScheduledElimTree.eliAdj k hik hkj left).toPooledSteps p =
      left.toPooledSteps p ++ [(.eliAdj i k j, p)] := by rfl
@[simp] theorem toPooledSteps_eliMulSerial {i j t : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ScheduledElimTree (k + 1) j t) (right : ScheduledElimTree i k t) (p : MachinePool) :
    (ScheduledElimTree.eliMulSerial k hik hkj left right).toPooledSteps p =
      left.toPooledSteps p ++ right.toPooledSteps p ++ [(.eliMul i k j, p)] := by rfl
@[simp] theorem toPooledSteps_eliMulPar {i j t : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (tstar : ℕ) (htstar_pos : 1 ≤ tstar) (htstar_lt : tstar < t)
    (left : ScheduledElimTree (k + 1) j tstar) (right : ScheduledElimTree i k (t - tstar))
    (p : MachinePool) :
    (ScheduledElimTree.eliMulPar k hik hkj tstar htstar_pos htstar_lt left right).toPooledSteps p
      = left.toPooledSteps (p.splitLeft tstar) ++
        right.toPooledSteps (p.splitRight tstar) ++ [(.eliMul i k j, p)] := by rfl

@[simp]
theorem map_fst_toPooledSteps {i j t : ℕ} (S : ScheduledElimTree i j t) (p : MachinePool) :
    (S.toPooledSteps p).map Prod.fst = S.toElimTree.toSteps := by
  induction S generalizing p <;> simp [*]

@[simp]
theorem length_toPooledSteps {i j t : ℕ} (S : ScheduledElimTree i j t) (p : MachinePool) :
    (S.toPooledSteps p).length = S.toElimTree.numSteps := by
  rw [← List.length_map (f := Prod.fst), map_fst_toPooledSteps, ElimTree.length_toSteps]

theorem length_toPooledSteps_pos {i j t : ℕ} (S : ScheduledElimTree i j t) (p : MachinePool) :
    0 < (S.toPooledSteps p).length := by
  rw [length_toPooledSteps]
  exact S.toElimTree.numSteps_pos

theorem isValid_of_mem_toPooledSteps {i j t : ℕ} (S : ScheduledElimTree i j t)
    {p : MachinePool} (hp : p.IsValid) (hsize : p.size = t)
    {step : ElimStep} {q : MachinePool} (hmem : (step, q) ∈ S.toPooledSteps p) :
    q.IsValid := by
  induction S generalizing p step q with
  | accTan _ _ =>
    simp only [toPooledSteps_accTan, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hp
  | accAdj _ _ =>
    simp only [toPooledSteps_accAdj, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨_, rfl⟩; exact hp
  | eliTan _ _ _ _ ih =>
    simp only [toPooledSteps_eliTan, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with hmem | ⟨_, rfl⟩
    · exact ih hp hsize hmem
    · exact hp
  | eliAdj _ _ _ _ ih =>
    simp only [toPooledSteps_eliAdj, List.mem_append, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with hmem | ⟨_, rfl⟩
    · exact ih hp hsize hmem
    · exact hp
  | eliMulSerial _ _ _ _ _ ihL ihR =>
    simp only [toPooledSteps_eliMulSerial, List.mem_append, List.mem_singleton,
      Prod.mk.injEq] at hmem
    rcases hmem with (hmem | hmem) | ⟨_, rfl⟩
    · exact ihL hp hsize hmem
    · exact ihR hp hsize hmem
    · exact hp
  | eliMulPar _ _ _ tstar htstar_pos htstar_lt _ _ ihL ihR =>
    have htstar_lt' : tstar < p.size := hsize ▸ htstar_lt
    simp only [toPooledSteps_eliMulPar, List.mem_append, List.mem_singleton,
      Prod.mk.injEq] at hmem
    rcases hmem with (hmem | hmem) | ⟨_, rfl⟩
    · exact ihL (p.splitLeft_isValid hp htstar_pos) (p.splitLeft_size htstar_pos) hmem
    · exact ihR (p.splitRight_isValid hp htstar_lt')
        (by rw [p.splitRight_size tstar, hsize]) hmem
    · exact hp

theorem size_pos_of_mem_toPooledSteps_full {i j t : ℕ} (S : ScheduledElimTree i j t)
    (ht : 1 ≤ t) {step : ElimStep} {q : MachinePool}
    (hmem : (step, q) ∈ S.toPooledSteps (MachinePool.full t)) :
    q.IsValid ∧ 1 ≤ q.size := by
  have hvalid : q.IsValid :=
    S.isValid_of_mem_toPooledSteps (MachinePool.full_isValid ht) (MachinePool.full_size t) hmem
  exact ⟨hvalid, hvalid.size_pos⟩

end ScheduledElimTree

/-- Canonical embedding of an unscheduled `ElimTree i j` into `ScheduledElimTree i j t`
executing all multiplications serially. -/
def ElimTree.toSerialScheduled (t : ℕ) : {i j : ℕ} → ElimTree i j → ScheduledElimTree i j t
  | _, _, .accTan i => .accTan i t
  | _, _, .accAdj i => .accAdj i t
  | _, _, .eliTan k hik hkj right => .eliTan k hik hkj (right.toSerialScheduled t)
  | _, _, .eliAdj k hik hkj left => .eliAdj k hik hkj (left.toSerialScheduled t)
  | _, _, .eliMul k hik hkj left right =>
      .eliMulSerial k hik hkj (left.toSerialScheduled t) (right.toSerialScheduled t)

@[simp]
theorem ElimTree.toElimTree_toSerialScheduled (t : ℕ) {i j : ℕ} (T : ElimTree i j) :
    (T.toSerialScheduled t).toElimTree = T := by
  induction T <;> simp [toSerialScheduled, *]

@[simp]
theorem ElimTree.scheduledCost_toSerialScheduled (n m E : ℕ → ℕ) (t : ℕ)
    {i j : ℕ} (T : ElimTree i j) :
    (T.toSerialScheduled t).scheduledCost n m E = T.seqCost n m E := by
  induction T with
  | accTan _ => simp [toSerialScheduled]
  | accAdj _ => simp [toSerialScheduled]
  | eliTan _ _ _ _ ih => simp [toSerialScheduled, ih]
  | eliAdj _ _ _ _ ih => simp [toSerialScheduled, ih]
  | eliMul _ _ _ _ _ ihL ihR => simp [toSerialScheduled, ihL, ihR]; omega

end Papers.arxiv_2505_06056
