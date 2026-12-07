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

public import Papers.arxiv_2505_06056.ScheduledTree
public import Papers.arxiv_2505_06056.UnlimitedDP
public import Papers.arxiv_2505_06056.ChainProduct

import Mathlib.Tactic.Linarith

/-!
# Dynamic Programming Optimality and Matrix Semantics Determinism

DP optimality proofs for finite-thread scheduled, sequential ($t = 1$), and unlimited-parallelism
($t = \infty$) Jacobian chain product bracketing, machine-count limiters, Theorem 2.1, and
Section 2.4 matrix-semantics determinism (part of Theorem 2.2) from Simon Märtens and Uwe Naumann,
*"Scheduled Jacobian Chaining"* (`arXiv:2505.06056v1`), inside `namespace Papers.arxiv_2505_06056`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Optimal leaf trees**: `optScheduledLeafTree`, `optScheduledLeafTreeLM`, and their feasibility
   and cost characterizations.
2. **Finite-thread $t$ DP optimality over `ScheduledElimTree`**: lower bounds and exact
   achievability for `fmaScheduledDense`, `fmaScheduledMatrixFree`, and
   `fmaScheduledLimitedMemory`.
3. **Single-thread ($t = 1$) sequential DP optimality over `ElimTree`**: lower bounds and
   achievability for `fmaDense`, `fmaMatrixFree`, and `fmaLimitedMemory`.
4. **Natural machine-count limiters and Theorem 2.1 ($t = \infty$ optimality)**:
   `exists_scheduledElimTree_eq_parallelCost_of_numAccumulations_le`,
   `exists_scheduledElimTree_eq_parallelCost_of_chainLength_le`, `theorem_2_1_infty_optimality`,
   `scheduledDP_eq_infty_of_numAccumulations_le`, and `scheduledDP_optimal_of_chainLength_le`.
5. **Section 2.4 matrix semantics determinism**: `ScheduledElimTree.evalMatrix_eq_subchainMatrix`,
   `ScheduledElimTree.evalMatrix_eq`, and
   `ScheduledElimTree.evalMatrix_jacobianMatrix_eq_subchainMap`.

## Main declarations

* `Papers.arxiv_2505_06056.optScheduledLeafTree`,
  `Papers.arxiv_2505_06056.optScheduledLeafTreeLM`
* `Papers.arxiv_2505_06056.fmaScheduledDense_le_scheduledCost`,
  `Papers.arxiv_2505_06056.fmaScheduledMatrixFree_le_scheduledCost`,
  `Papers.arxiv_2505_06056.fmaScheduledLimitedMemory_le_scheduledCost`
* `Papers.arxiv_2505_06056.exists_scheduledElimTree_scheduledCost_eq_fmaScheduledDense`,
  `Papers.arxiv_2505_06056.exists_scheduledElimTree_scheduledCost_eq_fmaScheduledMatrixFree`,
  `Papers.arxiv_2505_06056.exists_scheduledElimTree_scheduledCost_eq_fmaScheduledLimitedMemory`
* `Papers.arxiv_2505_06056.fmaDense_le_elimTree_seqCost`,
  `Papers.arxiv_2505_06056.fmaMatrixFree_le_elimTree_seqCost`,
  `Papers.arxiv_2505_06056.fmaLimitedMemory_le_elimTree_seqCost`
* `Papers.arxiv_2505_06056.theorem_2_1_infty_optimality`,
  `Papers.arxiv_2505_06056.scheduledDP_eq_infty_of_numAccumulations_le`,
  `Papers.arxiv_2505_06056.scheduledDP_optimal_of_chainLength_le`
* `Papers.arxiv_2505_06056.ScheduledElimTree.evalMatrix_eq_subchainMatrix`,
  `Papers.arxiv_2505_06056.ScheduledElimTree.evalMatrix_eq`,
  `Papers.arxiv_2505_06056.ScheduledElimTree.evalMatrix_jacobianMatrix_eq_subchainMap`

## Source correspondence

* Section 2.2 (`\label{ssec:dp_with_scheduling}`, Figure 3 `\label{eqn:scheduled_chaining}`):
  finite-thread DP lower bounds and achievability.
* Section 2.3 (`\label{eqn:unlimited}`, Theorem 2.1, lines 172–186): sequential ($t = 1$)
  optimality, accumulation/chain-length machine-count limiters, and `theorem_2_1_infty_optimality`.
* Section 2.4 (`\label{ssec:correctness_determinism}`, Theorem 2.2, lines 192–197): matrix
  evaluation correctness and schedule/thread-partition invariance for `ScheduledElimTree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_06056

/-! ### 1. Optimal Leaf Trees -/

/-- Optimal scheduled leaf accumulation tree for unconstrained dense or matrix-free bracketing at
index `i` with `t` threads: chooses `accTan i t` if $n_i \le m_i$ and `accAdj i t` otherwise. -/
def optScheduledLeafTree (n m : ℕ → ℕ) (i t : ℕ) : ScheduledElimTree i i t :=
  if n i ≤ m i then .accTan i t else .accAdj i t

theorem optScheduledLeafTree_def (n m : ℕ → ℕ) (i t : ℕ) :
    optScheduledLeafTree n m i t = if n i ≤ m i then .accTan i t else .accAdj i t := by rfl

/-- The optimal unconstrained leaf tree `optScheduledLeafTree` is dense-only. -/
theorem optScheduledLeafTree_isDenseOnly (n m : ℕ → ℕ) (i t : ℕ) :
    (optScheduledLeafTree n m i t).toElimTree.IsDenseOnly := by
  rw [optScheduledLeafTree_def]
  split_ifs <;> simp

/-- The scheduled cost of `optScheduledLeafTree` equals $E_i \cdot \min(n_i, m_i)$. -/
theorem optScheduledLeafTree_scheduledCost (n m E : ℕ → ℕ) (i t : ℕ) :
    (optScheduledLeafTree n m i t).scheduledCost n m E = E i * min (n i) (m i) := by
  rw [optScheduledLeafTree_def]
  split_ifs with h
  · simp [Nat.min_eq_left h]
  · simp [Nat.min_eq_right (le_of_not_ge h)]

/-- Optimal scheduled leaf accumulation tree for limited-memory bracketing at index `i` with
persistent tape limit `Mbar` and `t` threads. -/
def optScheduledLeafTreeLM (n m E : ℕ → ℕ) (Mbar i t : ℕ) : ScheduledElimTree i i t :=
  if Mbar < E i then .accTan i t else optScheduledLeafTree n m i t

theorem optScheduledLeafTreeLM_def (n m E : ℕ → ℕ) (Mbar i t : ℕ) :
    optScheduledLeafTreeLM n m E Mbar i t =
      if Mbar < E i then .accTan i t else optScheduledLeafTree n m i t := by rfl

/-- The optimal limited-memory leaf tree `optScheduledLeafTreeLM` satisfies `IsMemoryFeasible`. -/
theorem optScheduledLeafTreeLM_isMemoryFeasible (n m E : ℕ → ℕ) (Mbar i t : ℕ) :
    (optScheduledLeafTreeLM n m E Mbar i t).toElimTree.IsMemoryFeasible E Mbar := by
  rw [optScheduledLeafTreeLM_def, optScheduledLeafTree_def]
  split_ifs with h₁ _
  · simp
  · simp
  · simp [not_lt.mp h₁]

/-- The scheduled cost of `optScheduledLeafTreeLM` matches the limited-memory leaf DP base case. -/
theorem optScheduledLeafTreeLM_scheduledCost (n m E : ℕ → ℕ) (Mbar i t : ℕ) :
    (optScheduledLeafTreeLM n m E Mbar i t).scheduledCost n m E =
      E i * (if Mbar < E i then n i else min (n i) (m i)) := by
  rw [optScheduledLeafTreeLM_def]
  split_ifs with h
  · simp
  · exact optScheduledLeafTree_scheduledCost n m E i t

/-! ### 2. Finite-Thread $t$ DP Lower Bounds & Achievability over `ScheduledElimTree` -/

/-- Every dense-only scheduled elimination tree `S : ScheduledElimTree i₀ j₀ t₀` has `scheduledCost`
at least `fmaScheduledDense n m E t₀ j₀ i₀`. -/
theorem fmaScheduledDense_le_scheduledCost (n m E : ℕ → ℕ) {i₀ j₀ t₀ : ℕ}
    (S : ScheduledElimTree i₀ j₀ t₀) (hS : S.toElimTree.IsDenseOnly) :
    fmaScheduledDense n m E t₀ j₀ i₀ ≤ S.scheduledCost n m E := by
  induction S with
  | accTan i t =>
    rw [fmaScheduledDense_self, ScheduledElimTree.scheduledCost_accTan]
    exact Nat.mul_le_mul_left (E i) (Nat.min_le_left (n i) (m i))
  | accAdj i t =>
    rw [fmaScheduledDense_self, ScheduledElimTree.scheduledCost_accAdj]
    exact Nat.mul_le_mul_left (E i) (Nat.min_le_right (n i) (m i))
  | eliTan k hik hkj _ _ =>
    simp only [ScheduledElimTree.toElimTree_eliTan, ElimTree.isDenseOnly_eliTan] at hS
  | eliAdj k hik hkj _ _ =>
    simp only [ScheduledElimTree.toElimTree_eliAdj, ElimTree.isDenseOnly_eliAdj] at hS
  | eliMulSerial k hik hkj _ _ ihL ihR =>
    simp only [ScheduledElimTree.toElimTree_eliMulSerial, ElimTree.isDenseOnly_eliMul] at hS
    have hij := lt_of_le_of_lt hik hkj
    rw [fmaScheduledDense_of_gt n m E _ hij]
    refine le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hik, hkj⟩)) ?_
    have hL := ihL hS.1
    have hR := ihR hS.2
    split_ifs <;> simp only [ScheduledElimTree.scheduledCost_eliMulSerial] <;> omega
  | @eliMulPar i j t k hik hkj tstar htstar_pos htstar_lt _ _ ihL ihR =>
    simp only [ScheduledElimTree.toElimTree_eliMulPar, ElimTree.isDenseOnly_eliMul] at hS
    have hij := lt_of_le_of_lt hik hkj
    have ht := lt_of_le_of_lt htstar_pos htstar_lt
    rw [fmaScheduledDense_of_gt n m E t hij]
    refine le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hik, hkj⟩)) ?_
    have hL := ihL hS.1
    have hR := ihR hS.2
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    have hpar := Finset.inf'_le
      (fun s ↦
        max (fmaScheduledDense n m E s j (k + 1)) (fmaScheduledDense n m E (t - s) k i))
      (Finset.mem_Ico.mpr ⟨htstar_pos, htstar_lt⟩)
    simp only [ScheduledElimTree.scheduledCost_eliMulPar]
    omega

/-- Every scheduled elimination tree `S : ScheduledElimTree i₀ j₀ t₀` has `scheduledCost` at least
`fmaScheduledMatrixFree n m E t₀ j₀ i₀`. -/
theorem fmaScheduledMatrixFree_le_scheduledCost (n m E : ℕ → ℕ) {i₀ j₀ t₀ : ℕ}
    (S : ScheduledElimTree i₀ j₀ t₀) :
    fmaScheduledMatrixFree n m E t₀ j₀ i₀ ≤ S.scheduledCost n m E := by
  induction S with
  | accTan i t =>
    rw [fmaScheduledMatrixFree_self, ScheduledElimTree.scheduledCost_accTan]
    exact Nat.mul_le_mul_left (E i) (Nat.min_le_left (n i) (m i))
  | accAdj i t =>
    rw [fmaScheduledMatrixFree_self, ScheduledElimTree.scheduledCost_accAdj]
    exact Nat.mul_le_mul_left (E i) (Nat.min_le_right (n i) (m i))
  | eliTan k hik hkj _ ih =>
    rw [fmaScheduledMatrixFree_of_gt n m E _ (lt_of_le_of_lt hik hkj)]
    refine le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hik, hkj⟩)) ?_
    dsimp only
    simp only [ScheduledElimTree.scheduledCost_eliTan]
    omega
  | eliAdj k hik hkj _ ih =>
    rw [fmaScheduledMatrixFree_of_gt n m E _ (lt_of_le_of_lt hik hkj)]
    refine le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hik, hkj⟩)) ?_
    dsimp only
    simp only [ScheduledElimTree.scheduledCost_eliAdj]
    omega
  | eliMulSerial k hik hkj _ _ ihL ihR =>
    rw [fmaScheduledMatrixFree_of_gt n m E _ (lt_of_le_of_lt hik hkj)]
    refine le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hik, hkj⟩)) ?_
    dsimp only
    split_ifs <;> simp only [ScheduledElimTree.scheduledCost_eliMulSerial] <;> omega
  | @eliMulPar i j t k hik hkj tstar htstar_pos htstar_lt _ _ ihL ihR =>
    have ht := lt_of_le_of_lt htstar_pos htstar_lt
    rw [fmaScheduledMatrixFree_of_gt n m E t (lt_of_le_of_lt hik hkj)]
    refine le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hik, hkj⟩)) ?_
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    have hpar := Finset.inf'_le
      (fun s ↦
        max (fmaScheduledMatrixFree n m E s j (k + 1))
          (fmaScheduledMatrixFree n m E (t - s) k i))
      (Finset.mem_Ico.mpr ⟨htstar_pos, htstar_lt⟩)
    simp only [ScheduledElimTree.scheduledCost_eliMulPar]
    omega

/-- Every memory-feasible scheduled elimination tree `S : ScheduledElimTree i₀ j₀ t₀`
(`S.toElimTree.IsMemoryFeasible E Mbar`) has `scheduledCost` at least
`fmaScheduledLimitedMemory n m E Mbar t₀ j₀ i₀` (Figure 3 `\label{eqn:scheduled_chaining}`). -/
theorem fmaScheduledLimitedMemory_le_scheduledCost (n m E : ℕ → ℕ) (Mbar : ℕ) {i₀ j₀ t₀ : ℕ}
    (S : ScheduledElimTree i₀ j₀ t₀) (hS : S.toElimTree.IsMemoryFeasible E Mbar) :
    fmaScheduledLimitedMemory n m E Mbar t₀ j₀ i₀ ≤ S.scheduledCost n m E := by
  induction S with
  | accTan i t =>
    rw [fmaScheduledLimitedMemory_self, ScheduledElimTree.scheduledCost_accTan]
    split_ifs
    · exact le_rfl
    · exact Nat.mul_le_mul_left (E i) (Nat.min_le_left (n i) (m i))
  | accAdj i t =>
    simp only [ScheduledElimTree.toElimTree_accAdj, ElimTree.isMemoryFeasible_accAdj] at hS
    have hnot : ¬ Mbar < E i := not_lt.mpr hS
    rw [fmaScheduledLimitedMemory_self, ScheduledElimTree.scheduledCost_accAdj]
    simp only [hnot, ↓reduceIte]
    exact Nat.mul_le_mul_left (E i) (Nat.min_le_right (n i) (m i))
  | eliTan k hik hkj _ ih =>
    simp only [ScheduledElimTree.toElimTree_eliTan, ElimTree.isMemoryFeasible_eliTan] at hS
    rw [fmaScheduledLimitedMemory_of_gt n m E Mbar _ (lt_of_le_of_lt hik hkj)]
    refine le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hik, hkj⟩)) ?_
    have hR := ih hS
    dsimp only
    split_ifs <;> simp only [ScheduledElimTree.scheduledCost_eliTan] <;> omega
  | eliAdj k hik hkj _ ih =>
    simp only [ScheduledElimTree.toElimTree_eliAdj, ElimTree.isMemoryFeasible_eliAdj] at hS
    rw [fmaScheduledLimitedMemory_of_gt n m E Mbar _ (lt_of_le_of_lt hik hkj)]
    refine le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hik, hkj⟩)) ?_
    have hL := ih hS.1
    have hmem := hS.2
    dsimp only
    simp only [hmem, ↓reduceIte, ScheduledElimTree.scheduledCost_eliAdj]
    omega
  | eliMulSerial k hik hkj _ _ ihL ihR =>
    simp only [ScheduledElimTree.toElimTree_eliMulSerial, ElimTree.isMemoryFeasible_eliMul] at hS
    rw [fmaScheduledLimitedMemory_of_gt n m E Mbar _ (lt_of_le_of_lt hik hkj)]
    refine le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hik, hkj⟩)) ?_
    have hL := ihL hS.1
    have hR := ihR hS.2
    dsimp only
    split_ifs <;> simp only [ScheduledElimTree.scheduledCost_eliMulSerial] <;> omega
  | @eliMulPar i j t k hik hkj tstar htstar_pos htstar_lt _ _ ihL ihR =>
    simp only [ScheduledElimTree.toElimTree_eliMulPar, ElimTree.isMemoryFeasible_eliMul] at hS
    have ht := lt_of_le_of_lt htstar_pos htstar_lt
    rw [fmaScheduledLimitedMemory_of_gt n m E Mbar t (lt_of_le_of_lt hik hkj)]
    refine le_trans (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hik, hkj⟩)) ?_
    have hL := ihL hS.1
    have hR := ihR hS.2
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    have hpar := Finset.inf'_le
      (fun s ↦
        max (fmaScheduledLimitedMemory n m E Mbar s j (k + 1))
          (fmaScheduledLimitedMemory n m E Mbar (t - s) k i))
      (Finset.mem_Ico.mpr ⟨htstar_pos, htstar_lt⟩)
    split_ifs <;> simp only [ScheduledElimTree.scheduledCost_eliMulPar] <;> omega

private theorem exists_scheduledMulNode
    {i k j t : ℕ} (hik : i ≤ k) (hkj : k < j)
    {L R : ℕ → ℕ}
    {P : ∀ {a b}, ElimTree a b → Prop}
    (hP : ∀ {TL : ElimTree (k + 1) j} {TR : ElimTree i k},
      P TL → P TR → P (.eliMul k hik hkj TL TR))
    (n m E : ℕ → ℕ)
    (hL : ∀ s, ∃ SL : ScheduledElimTree (k + 1) j s, P SL.toElimTree ∧ SL.scheduledCost n m E = L s)
    (hR : ∀ s, ∃ SR : ScheduledElimTree i k s, P SR.toElimTree ∧ SR.scheduledCost n m E = R s) :
    ∃ S : ScheduledElimTree i j t,
      P S.toElimTree ∧
        S.scheduledCost n m E =
          m j * m k * n i +
            (if ht : 1 < t then
              min (L t + R t)
                ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) fun tstar ↦
                  max (L tstar) (R (t - tstar)))
            else
              L t + R t) := by
  by_cases ht : 1 < t
  · rw [dite_eq_left_of_eq_true (eq_true ht)]
    set cSer := L t + R t
    set cPar := (Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) fun tstar ↦
      max (L tstar) (R (t - tstar))
    by_cases hser : cSer ≤ cPar
    · obtain ⟨SL, hPL, hcostL⟩ := hL t
      obtain ⟨SR, hPR, hcostR⟩ := hR t
      refine ⟨.eliMulSerial k hik hkj SL SR, by simpa using hP hPL hPR, ?_⟩
      rw [Nat.min_eq_left hser]
      simp only [ScheduledElimTree.scheduledCost_eliMulSerial, hcostL, hcostR, cSer]
    · rw [Nat.min_eq_right (le_of_not_ge hser)]
      obtain ⟨tstar, htstar, hmin⟩ :=
        exists_mem_eq_inf' (Finset.Ico 1 t) (Finset.nonempty_Ico.mpr ht) fun tstar ↦
          max (L tstar) (R (t - tstar))
      have htstar' := Finset.mem_Ico.mp htstar
      obtain ⟨SL, hPL, hcostL⟩ := hL tstar
      obtain ⟨SR, hPR, hcostR⟩ := hR (t - tstar)
      refine ⟨.eliMulPar k hik hkj tstar htstar'.1 htstar'.2 SL SR,
        by simpa using hP hPL hPR, ?_⟩
      simp only [ScheduledElimTree.scheduledCost_eliMulPar, hcostL, hcostR, cPar, hmin]
  · rw [dite_eq_right_of_eq_false (eq_false ht)]
    obtain ⟨SL, hPL, hcostL⟩ := hL t
    obtain ⟨SR, hPR, hcostR⟩ := hR t
    refine ⟨.eliMulSerial k hik hkj SL SR, by simpa using hP hPL hPR, ?_⟩
    simp only [ScheduledElimTree.scheduledCost_eliMulSerial, hcostL, hcostR]

/-- For any $i \le j$ and thread budget $t$, there exists a dense-only scheduled elimination tree
`S : ScheduledElimTree i j t` whose `scheduledCost` achieves `fmaScheduledDense n m E t j i`. -/
theorem exists_scheduledElimTree_scheduledCost_eq_fmaScheduledDense (n m E : ℕ → ℕ)
    {i j : ℕ} (hij : i ≤ j) (t : ℕ) :
    ∃ S : ScheduledElimTree i j t,
      S.toElimTree.IsDenseOnly ∧ S.scheduledCost n m E = fmaScheduledDense n m E t j i := by
  revert t
  refine subchain_le_induction
    (P := fun i j ↦ ∀ t, ∃ S : ScheduledElimTree i j t,
      S.toElimTree.IsDenseOnly ∧ S.scheduledCost n m E = fmaScheduledDense n m E t j i)
    (fun i t ↦ ?_) (fun i j hlt ih t ↦ ?_) hij
  · refine ⟨optScheduledLeafTree n m i t, optScheduledLeafTree_isDenseOnly n m i t, ?_⟩
    rw [optScheduledLeafTree_scheduledCost, fmaScheduledDense_self]
  · rw [fmaScheduledDense_of_gt n m E t hlt]
    obtain ⟨k, hk, hmin⟩ :=
      exists_mem_eq_inf' (Finset.Ico i j) (Finset.nonempty_Ico.mpr hlt) fun k ↦
        m j * m k * n i +
          if ht : 1 < t then
            min (fmaScheduledDense n m E t j (k + 1) + fmaScheduledDense n m E t k i)
              ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) fun tstar ↦
                max (fmaScheduledDense n m E tstar j (k + 1))
                  (fmaScheduledDense n m E (t - tstar) k i))
          else
            fmaScheduledDense n m E t j (k + 1) + fmaScheduledDense n m E t k i
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨ihL, ihR⟩ := ih k hk'.1 hk'.2
    rw [hmin]
    exact exists_scheduledMulNode hk'.1 hk'.2
      (P := fun T ↦ T.IsDenseOnly)
      (fun hL hR ↦ (ElimTree.isDenseOnly_eliMul k hk'.1 hk'.2 _ _).mpr ⟨hL, hR⟩)
      n m E ihL ihR

/-- For any $i \le j$ and thread budget $t$, there exists a scheduled elimination tree
`S : ScheduledElimTree i j t` whose `scheduledCost` achieves
`fmaScheduledMatrixFree n m E t j i`. -/
theorem exists_scheduledElimTree_scheduledCost_eq_fmaScheduledMatrixFree (n m E : ℕ → ℕ)
    {i j : ℕ} (hij : i ≤ j) (t : ℕ) :
    ∃ S : ScheduledElimTree i j t,
      S.scheduledCost n m E = fmaScheduledMatrixFree n m E t j i := by
  revert t
  refine subchain_le_induction
    (P := fun i j ↦ ∀ t, ∃ S : ScheduledElimTree i j t,
      S.scheduledCost n m E = fmaScheduledMatrixFree n m E t j i)
    (fun i t ↦ ?_) (fun i j hlt ih t ↦ ?_) hij
  · refine ⟨optScheduledLeafTree n m i t, ?_⟩
    rw [optScheduledLeafTree_scheduledCost, fmaScheduledMatrixFree_self]
  · rw [fmaScheduledMatrixFree_of_gt n m E t hlt]
    obtain ⟨k, hk, hmin⟩ :=
      exists_mem_eq_inf' (Finset.Ico i j) (Finset.nonempty_Ico.mpr hlt) fun k ↦
        let mulSub :=
          if ht : 1 < t then
            min (fmaScheduledMatrixFree n m E t j (k + 1) + fmaScheduledMatrixFree n m E t k i)
              ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) fun tstar ↦
                max (fmaScheduledMatrixFree n m E tstar j (k + 1))
                  (fmaScheduledMatrixFree n m E (t - tstar) k i))
          else
            fmaScheduledMatrixFree n m E t j (k + 1) + fmaScheduledMatrixFree n m E t k i
        min (m j * m k * n i + mulSub)
          (min (fmaScheduledMatrixFree n m E t j (k + 1) + m j * subchainEdges E i k)
            (fmaScheduledMatrixFree n m E t k i + n i * subchainEdges E (k + 1) j))
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨ihL, ihR⟩ := ih k hk'.1 hk'.2
    rw [hmin]
    dsimp only
    obtain ⟨SMul, _, hSMul⟩ :=
      exists_scheduledMulNode hk'.1 hk'.2
        (P := fun _ ↦ True) (fun _ _ ↦ trivial)
        n m E
        (fun s ↦ let ⟨S, hS⟩ := ihL s; ⟨S, trivial, hS⟩)
        (fun s ↦ let ⟨S, hS⟩ := ihR s; ⟨S, trivial, hS⟩)
    set cMul := SMul.scheduledCost n m E
    rw [← hSMul]
    set cAdj := fmaScheduledMatrixFree n m E t j (k + 1) + m j * subchainEdges E i k
    set cTan := fmaScheduledMatrixFree n m E t k i + n i * subchainEdges E (k + 1) j
    by_cases h1 : cMul ≤ min cAdj cTan
    · refine ⟨SMul, ?_⟩
      rw [Nat.min_eq_left h1]
    · rw [Nat.min_eq_right (le_of_not_ge h1)]
      by_cases h2 : cAdj ≤ cTan
      · obtain ⟨SL, hSL⟩ := ihL t
        refine ⟨.eliAdj k hk'.1 hk'.2 SL, ?_⟩
        rw [Nat.min_eq_left h2]
        simp only [ScheduledElimTree.scheduledCost_eliAdj, hSL, cAdj]
      · obtain ⟨SR, hSR⟩ := ihR t
        refine ⟨.eliTan k hk'.1 hk'.2 SR, ?_⟩
        rw [Nat.min_eq_right (le_of_not_ge h2)]
        simp only [ScheduledElimTree.scheduledCost_eliTan, hSR, cTan]

/-- For any $i \le j$ and thread budget $t$, there exists a memory-feasible scheduled elimination
tree `S : ScheduledElimTree i j t` whose `scheduledCost` achieves the Figure 3 DP recurrence
`fmaScheduledLimitedMemory n m E Mbar t j i`. -/
theorem exists_scheduledElimTree_scheduledCost_eq_fmaScheduledLimitedMemory
    (n m E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ} (hij : i ≤ j) (t : ℕ) :
    ∃ S : ScheduledElimTree i j t,
      S.toElimTree.IsMemoryFeasible E Mbar ∧
        S.scheduledCost n m E = fmaScheduledLimitedMemory n m E Mbar t j i := by
  revert t
  refine subchain_le_induction
    (P := fun i j ↦ ∀ t, ∃ S : ScheduledElimTree i j t,
      S.toElimTree.IsMemoryFeasible E Mbar ∧
        S.scheduledCost n m E = fmaScheduledLimitedMemory n m E Mbar t j i)
    (fun i t ↦ ?_) (fun i j hlt ih t ↦ ?_) hij
  · refine ⟨optScheduledLeafTreeLM n m E Mbar i t,
      optScheduledLeafTreeLM_isMemoryFeasible n m E Mbar i t, ?_⟩
    rw [optScheduledLeafTreeLM_scheduledCost, fmaScheduledLimitedMemory_self]
  · rw [fmaScheduledLimitedMemory_of_gt n m E Mbar t hlt]
    obtain ⟨k, hk, hmin⟩ :=
      exists_mem_eq_inf' (Finset.Ico i j) (Finset.nonempty_Ico.mpr hlt) fun k ↦
        let mulSub :=
          if ht : 1 < t then
            min
              (fmaScheduledLimitedMemory n m E Mbar t j (k + 1) +
                fmaScheduledLimitedMemory n m E Mbar t k i)
              ((Finset.Ico 1 t).inf' (Finset.nonempty_Ico.mpr ht) fun tstar ↦
                max (fmaScheduledLimitedMemory n m E Mbar tstar j (k + 1))
                  (fmaScheduledLimitedMemory n m E Mbar (t - tstar) k i))
          else
            fmaScheduledLimitedMemory n m E Mbar t j (k + 1) +
              fmaScheduledLimitedMemory n m E Mbar t k i
        let mulCost := m j * m k * n i + mulSub
        let tanCost :=
          fmaScheduledLimitedMemory n m E Mbar t k i + n i * subchainEdges E (k + 1) j
        if subchainEdges E i k ≤ Mbar then
          min mulCost
            (min (fmaScheduledLimitedMemory n m E Mbar t j (k + 1) + m j * subchainEdges E i k)
              tanCost)
        else
          min mulCost tanCost
    have hk' := Finset.mem_Ico.mp hk
    obtain ⟨ihL, ihR⟩ := ih k hk'.1 hk'.2
    rw [hmin]
    dsimp only
    obtain ⟨SMul, hSMul_feas, hSMul_cost⟩ :=
      exists_scheduledMulNode hk'.1 hk'.2
        (P := fun T ↦ T.IsMemoryFeasible E Mbar)
        (fun hL hR ↦ (ElimTree.isMemoryFeasible_eliMul E Mbar k hk'.1 hk'.2 _ _).mpr ⟨hL, hR⟩)
        n m E ihL ihR
    set cMul := SMul.scheduledCost n m E
    rw [← hSMul_cost]
    set cAdj := fmaScheduledLimitedMemory n m E Mbar t j (k + 1) + m j * subchainEdges E i k
    set cTan := fmaScheduledLimitedMemory n m E Mbar t k i + n i * subchainEdges E (k + 1) j
    by_cases hmem : subchainEdges E i k ≤ Mbar
    · simp only [hmem, ↓reduceIte]
      by_cases h1 : cMul ≤ min cAdj cTan
      · refine ⟨SMul, hSMul_feas, ?_⟩
        rw [Nat.min_eq_left h1]
      · rw [Nat.min_eq_right (le_of_not_ge h1)]
        by_cases h2 : cAdj ≤ cTan
        · obtain ⟨SL, hSL_feas, hSL_cost⟩ := ihL t
          refine ⟨.eliAdj k hk'.1 hk'.2 SL, ?_, ?_⟩
          · simp [hSL_feas, hmem]
          · rw [Nat.min_eq_left h2]
            simp only [ScheduledElimTree.scheduledCost_eliAdj, hSL_cost, cAdj]
        · obtain ⟨SR, hSR_feas, hSR_cost⟩ := ihR t
          refine ⟨.eliTan k hk'.1 hk'.2 SR, ?_, ?_⟩
          · simpa using hSR_feas
          · rw [Nat.min_eq_right (le_of_not_ge h2)]
            simp only [ScheduledElimTree.scheduledCost_eliTan, hSR_cost, cTan]
    · simp only [hmem, ↓reduceIte]
      by_cases h1 : cMul ≤ cTan
      · refine ⟨SMul, hSMul_feas, ?_⟩
        rw [Nat.min_eq_left h1]
      · obtain ⟨SR, hSR_feas, hSR_cost⟩ := ihR t
        refine ⟨.eliTan k hk'.1 hk'.2 SR, ?_, ?_⟩
        · simpa using hSR_feas
        · rw [Nat.min_eq_right (le_of_not_ge h1)]
          simp only [ScheduledElimTree.scheduledCost_eliTan, hSR_cost, cTan]

/-! ### 3. Single-Thread ($t = 1$) Sequential DP Optimality over `ElimTree` -/

/-- Every dense-only elimination tree `T : ElimTree i j` has sequential FMA cost at least
`fmaDense n m E j i` (derived from the $t = 1$ collapse of `fmaScheduledDense`,
Section 2.3 line 172). -/
theorem fmaDense_le_elimTree_seqCost (n m E : ℕ → ℕ) {i j : ℕ}
    (T : ElimTree i j) (hT : T.IsDenseOnly) :
    fmaDense n m E j i ≤ T.seqCost n m E := by
  rw [← fmaScheduledDense_one n m E j i, ← T.scheduledCost_toSerialScheduled n m E 1]
  refine fmaScheduledDense_le_scheduledCost n m E (T.toSerialScheduled 1) ?_
  simpa using hT

/-- For any $i \le j$, there exists a dense-only elimination tree `T : ElimTree i j` whose
sequential FMA cost achieves `fmaDense n m E j i`. -/
theorem exists_elimTree_seqCost_eq_fmaDense (n m E : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    ∃ T : ElimTree i j, T.IsDenseOnly ∧ T.seqCost n m E = fmaDense n m E j i := by
  obtain ⟨S, hS_dense, hS_cost⟩ :=
    exists_scheduledElimTree_scheduledCost_eq_fmaScheduledDense n m E hij 1
  refine ⟨S.toElimTree, hS_dense, ?_⟩
  rw [← S.scheduledCost_one_eq_seqCost n m E, hS_cost, fmaScheduledDense_one]

/-- Every elimination tree `T : ElimTree i j` has sequential FMA cost at least
`fmaMatrixFree n m E j i` (Section 2.3, line 172). -/
theorem fmaMatrixFree_le_elimTree_seqCost (n m E : ℕ → ℕ) {i j : ℕ}
    (T : ElimTree i j) :
    fmaMatrixFree n m E j i ≤ T.seqCost n m E := by
  rw [← fmaScheduledMatrixFree_one n m E j i, ← T.scheduledCost_toSerialScheduled n m E 1]
  exact fmaScheduledMatrixFree_le_scheduledCost n m E (T.toSerialScheduled 1)

/-- For any $i \le j$, there exists an elimination tree `T : ElimTree i j` whose sequential FMA cost
achieves `fmaMatrixFree n m E j i`. -/
theorem exists_elimTree_seqCost_eq_fmaMatrixFree (n m E : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    ∃ T : ElimTree i j, T.seqCost n m E = fmaMatrixFree n m E j i := by
  obtain ⟨S, hS_cost⟩ :=
    exists_scheduledElimTree_scheduledCost_eq_fmaScheduledMatrixFree n m E hij 1
  refine ⟨S.toElimTree, ?_⟩
  rw [← S.scheduledCost_one_eq_seqCost n m E, hS_cost, fmaScheduledMatrixFree_one]

/-- Every memory-feasible elimination tree `T : ElimTree i j` (`T.IsMemoryFeasible E Mbar`) has
sequential FMA cost at least `fmaLimitedMemory n m E Mbar j i` (Section 2.3, line 172). -/
theorem fmaLimitedMemory_le_elimTree_seqCost (n m E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ}
    (T : ElimTree i j) (hT : T.IsMemoryFeasible E Mbar) :
    fmaLimitedMemory n m E Mbar j i ≤ T.seqCost n m E := by
  rw [← fmaScheduledLimitedMemory_one n m E Mbar j i, ← T.scheduledCost_toSerialScheduled n m E 1]
  refine fmaScheduledLimitedMemory_le_scheduledCost n m E Mbar (T.toSerialScheduled 1) ?_
  simpa using hT

/-- For any $i \le j$, there exists a memory-feasible elimination tree `T : ElimTree i j` whose
sequential FMA cost achieves `fmaLimitedMemory n m E Mbar j i`. -/
theorem exists_elimTree_seqCost_eq_fmaLimitedMemory (n m E : ℕ → ℕ) (Mbar : ℕ)
    {i j : ℕ} (hij : i ≤ j) :
    ∃ T : ElimTree i j,
      T.IsMemoryFeasible E Mbar ∧ T.seqCost n m E = fmaLimitedMemory n m E Mbar j i := by
  obtain ⟨S, hS_feas, hS_cost⟩ :=
    exists_scheduledElimTree_scheduledCost_eq_fmaScheduledLimitedMemory n m E Mbar hij 1
  refine ⟨S.toElimTree, hS_feas, ?_⟩
  rw [← S.scheduledCost_one_eq_seqCost n m E, hS_cost, fmaScheduledLimitedMemory_one]

/-! ### 4. Natural Machine-Count Limiters and Theorem 2.1 ($t = \infty$ Optimality) -/

/-- **Natural Accumulation-Count Machine Limiter Theorem** (Section 2.3, line 185):
for any elimination tree `T : ElimTree i j` and any machine count
$t \ge T.\mathrm{numAccumulations}$, there exists a scheduled elimination tree
`S : ScheduledElimTree i j t` with `S.toElimTree = T` whose $t$-machine `scheduledCost` equals the
unlimited-parallelism cost `T.parallelCost`. -/
theorem exists_scheduledElimTree_eq_parallelCost_of_numAccumulations_le
    (n m E : ℕ → ℕ) {i j : ℕ} (T : ElimTree i j) {t : ℕ} (ht : T.numAccumulations ≤ t) :
    ∃ S : ScheduledElimTree i j t,
      S.toElimTree = T ∧ S.scheduledCost n m E = T.parallelCost n m E := by
  induction T generalizing t with
  | accTan i =>
    exact ⟨.accTan i t, by simp, by simp⟩
  | accAdj i =>
    exact ⟨.accAdj i t, by simp, by simp⟩
  | eliTan k hik hkj _ ih =>
    obtain ⟨SR, hSR_tree, hSR_cost⟩ := ih ht
    refine ⟨.eliTan k hik hkj SR, ?_, ?_⟩
    · simp [hSR_tree]
    · simp [hSR_cost]
  | eliAdj k hik hkj _ ih =>
    obtain ⟨SL, hSL_tree, hSL_cost⟩ := ih ht
    refine ⟨.eliAdj k hik hkj SL, ?_, ?_⟩
    · simp [hSL_tree]
    · simp [hSL_cost]
  | eliMul k hik hkj left right ihL ihR =>
    simp only [ElimTree.numAccumulations_eliMul] at ht
    have hL_pos : 1 ≤ left.numAccumulations := left.one_le_numAccumulations
    have hR_pos : 1 ≤ right.numAccumulations := right.one_le_numAccumulations
    set tstar := left.numAccumulations
    have htstar_lt : tstar < t := by omega
    have hR_le : right.numAccumulations ≤ t - tstar := by omega
    obtain ⟨SL, hSL_tree, hSL_cost⟩ := ihL (le_refl tstar)
    obtain ⟨SR, hSR_tree, hSR_cost⟩ := ihR hR_le
    refine ⟨.eliMulPar k hik hkj tstar hL_pos htstar_lt SL SR, ?_, ?_⟩
    · simp [hSL_tree, hSR_tree]
    · simp [hSL_cost, hSR_cost]

/-- Since every elimination tree `T : ElimTree i j` satisfies $T.\mathrm{numAccumulations} \le
j - i + 1$, any machine count $t \ge j - i + 1$ suffices to schedule `T` at its
unlimited-parallelism cost `T.parallelCost`. -/
theorem exists_scheduledElimTree_eq_parallelCost_of_chainLength_le
    (n m E : ℕ → ℕ) {i j : ℕ} (T : ElimTree i j) {t : ℕ} (ht : j - i + 1 ≤ t) :
    ∃ S : ScheduledElimTree i j t,
      S.toElimTree = T ∧ S.scheduledCost n m E = T.parallelCost n m E :=
  exists_scheduledElimTree_eq_parallelCost_of_numAccumulations_le n m E T
    (le_trans T.numAccumulations_le ht)

/-- Every dense-only elimination tree `T : ElimTree i j` has unlimited-parallelism cost at least
`fmaInftyDense n m E j i`. -/
theorem fmaInftyDense_le_elimTree_parallelCost (n m E : ℕ → ℕ) {i j : ℕ}
    (T : ElimTree i j) (hT : T.IsDenseOnly) :
    fmaInftyDense n m E j i ≤ T.parallelCost n m E := by
  obtain ⟨S, hS_tree, hS_cost⟩ :=
    exists_scheduledElimTree_eq_parallelCost_of_chainLength_le n m E T le_rfl
  rw [← fmaScheduledDense_eq_fmaInftyDense_of_ge n m E le_rfl, ← hS_cost]
  exact fmaScheduledDense_le_scheduledCost n m E S (hS_tree.symm ▸ hT)

/-- For any $i \le j$, there exists a dense-only elimination tree `T : ElimTree i j` whose
unlimited-parallelism cost achieves `fmaInftyDense n m E j i`. -/
theorem exists_elimTree_parallelCost_eq_fmaInftyDense (n m E : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    ∃ T : ElimTree i j, T.IsDenseOnly ∧ T.parallelCost n m E = fmaInftyDense n m E j i := by
  obtain ⟨S, hS_dense, hS_cost⟩ :=
    exists_scheduledElimTree_scheduledCost_eq_fmaScheduledDense n m E hij (j - i + 1)
  refine ⟨S.toElimTree, hS_dense, le_antisymm ?_
    (fmaInftyDense_le_elimTree_parallelCost n m E S.toElimTree hS_dense)⟩
  rw [← fmaScheduledDense_eq_fmaInftyDense_of_ge n m E le_rfl, ← hS_cost]
  exact S.parallelCost_le_scheduledCost n m E

/-- Every elimination tree `T : ElimTree i j` has unlimited-parallelism cost at least
`fmaInftyMatrixFree n m E j i`. -/
theorem fmaInftyMatrixFree_le_elimTree_parallelCost (n m E : ℕ → ℕ) {i j : ℕ}
    (T : ElimTree i j) :
    fmaInftyMatrixFree n m E j i ≤ T.parallelCost n m E := by
  obtain ⟨S, _, hS_cost⟩ :=
    exists_scheduledElimTree_eq_parallelCost_of_chainLength_le n m E T le_rfl
  rw [← fmaScheduledMatrixFree_eq_fmaInftyMatrixFree_of_ge n m E le_rfl, ← hS_cost]
  exact fmaScheduledMatrixFree_le_scheduledCost n m E S

/-- For any $i \le j$, there exists an elimination tree `T : ElimTree i j` whose
unlimited-parallelism cost achieves `fmaInftyMatrixFree n m E j i`. -/
theorem exists_elimTree_parallelCost_eq_fmaInftyMatrixFree (n m E : ℕ → ℕ)
    {i j : ℕ} (hij : i ≤ j) :
    ∃ T : ElimTree i j, T.parallelCost n m E = fmaInftyMatrixFree n m E j i := by
  obtain ⟨S, hS_cost⟩ :=
    exists_scheduledElimTree_scheduledCost_eq_fmaScheduledMatrixFree n m E hij (j - i + 1)
  refine ⟨S.toElimTree, le_antisymm ?_
    (fmaInftyMatrixFree_le_elimTree_parallelCost n m E S.toElimTree)⟩
  rw [← fmaScheduledMatrixFree_eq_fmaInftyMatrixFree_of_ge n m E le_rfl, ← hS_cost]
  exact S.parallelCost_le_scheduledCost n m E

/-- **Theorem 2.1 (Lower Bound)** (`content/02_scheduled_jacobian_chaining.tex` lines 178–183):
every memory-feasible elimination tree `T : ElimTree i j` (`T.IsMemoryFeasible E Mbar`) has
unlimited-parallelism cost at least `fmaInftyLimitedMemory n m E Mbar j i`. -/
theorem fmaInftyLimitedMemory_le_elimTree_parallelCost (n m E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ}
    (T : ElimTree i j) (hT : T.IsMemoryFeasible E Mbar) :
    fmaInftyLimitedMemory n m E Mbar j i ≤ T.parallelCost n m E := by
  obtain ⟨S, hS_tree, hS_cost⟩ :=
    exists_scheduledElimTree_eq_parallelCost_of_chainLength_le n m E T le_rfl
  rw [← fmaScheduledLimitedMemory_eq_fmaInftyLimitedMemory_of_ge n m E Mbar le_rfl, ← hS_cost]
  exact fmaScheduledLimitedMemory_le_scheduledCost n m E Mbar S (hS_tree.symm ▸ hT)

/-- **Theorem 2.1 (Achievability)** (`content/02_scheduled_jacobian_chaining.tex` lines 178–183):
for any $i \le j$, there exists a memory-feasible elimination tree `T : ElimTree i j` whose
unlimited-parallelism cost achieves `fmaInftyLimitedMemory n m E Mbar j i`. -/
theorem exists_elimTree_parallelCost_eq_fmaInftyLimitedMemory (n m E : ℕ → ℕ) (Mbar : ℕ)
    {i j : ℕ} (hij : i ≤ j) :
    ∃ T : ElimTree i j,
      T.IsMemoryFeasible E Mbar ∧ T.parallelCost n m E = fmaInftyLimitedMemory n m E Mbar j i := by
  obtain ⟨S, hS_feas, hS_cost⟩ :=
    exists_scheduledElimTree_scheduledCost_eq_fmaScheduledLimitedMemory n m E Mbar hij (j - i + 1)
  refine ⟨S.toElimTree, hS_feas, le_antisymm ?_
    (fmaInftyLimitedMemory_le_elimTree_parallelCost n m E Mbar S.toElimTree hS_feas)⟩
  rw [← fmaScheduledLimitedMemory_eq_fmaInftyLimitedMemory_of_ge n m E Mbar le_rfl, ← hS_cost]
  exact S.parallelCost_le_scheduledCost n m E

/-- **Theorem 2.1** (`content/02_scheduled_jacobian_chaining.tex` lines 178–183):
Figure 3 with $t = \infty$ (`fmaInftyLimitedMemory`) solves the **Scheduled Limited-Memory
Matrix-Free Dense Jacobian Chain Product Bracketing** problem under unlimited parallelism: it is a
global lower bound on `T.parallelCost n m E` over all memory-feasible bracketings `T : ElimTree i j`
and is attained by an optimal memory-feasible bracketing. -/
theorem theorem_2_1_infty_optimality (n m E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ} (hij : i ≤ j) :
    (∀ T : ElimTree i j, T.IsMemoryFeasible E Mbar →
      fmaInftyLimitedMemory n m E Mbar j i ≤ T.parallelCost n m E) ∧
    (∃ T : ElimTree i j,
      T.IsMemoryFeasible E Mbar ∧
        T.parallelCost n m E = fmaInftyLimitedMemory n m E Mbar j i) :=
  ⟨fun T hT ↦ fmaInftyLimitedMemory_le_elimTree_parallelCost n m E Mbar T hT,
    exists_elimTree_parallelCost_eq_fmaInftyLimitedMemory n m E Mbar hij⟩

/-- If `T : ElimTree i j` is an unlimited-parallelism optimal memory-feasible tree
(`T.parallelCost n m E = fmaInftyLimitedMemory n m E Mbar j i`) and
$t \ge T.\mathrm{numAccumulations}$, then the $t$-machine scheduled DP recurrence achieves the
global unlimited-parallelism optimum
`fmaScheduledLimitedMemory n m E Mbar t j i = fmaInftyLimitedMemory n m E Mbar j i`. -/
theorem scheduledDP_eq_infty_of_numAccumulations_le
    (n m E : ℕ → ℕ) (Mbar : ℕ) {i j : ℕ} (T : ElimTree i j)
    (hT_feas : T.IsMemoryFeasible E Mbar)
    (hT_opt : T.parallelCost n m E = fmaInftyLimitedMemory n m E Mbar j i)
    {t : ℕ} (ht : T.numAccumulations ≤ t) :
    fmaScheduledLimitedMemory n m E Mbar t j i = fmaInftyLimitedMemory n m E Mbar j i := by
  apply le_antisymm
  · obtain ⟨S, hS_tree, hS_cost⟩ :=
      exists_scheduledElimTree_eq_parallelCost_of_numAccumulations_le n m E T ht
    have hS_feas : S.toElimTree.IsMemoryFeasible E Mbar := hS_tree.symm ▸ hT_feas
    calc
      fmaScheduledLimitedMemory n m E Mbar t j i ≤ S.scheduledCost n m E :=
        fmaScheduledLimitedMemory_le_scheduledCost n m E Mbar S hS_feas
      _ = T.parallelCost n m E := hS_cost
      _ = fmaInftyLimitedMemory n m E Mbar j i := hT_opt
  · exact fmaInftyLimitedMemory_le_fmaScheduledLimitedMemory n m E Mbar t j i

/-- When the number of available machines satisfies $t \ge j - i + 1$ ($i \le j$), the scheduled DP
produces a memory-feasible `ScheduledElimTree i j t` whose $t$-machine scheduled cost achieves the
global unlimited-parallelism optimal cost `fmaInftyLimitedMemory n m E Mbar j i`
(Section 2.3, lines 178–186). -/
theorem scheduledDP_optimal_of_chainLength_le
    (n m E : ℕ → ℕ) (Mbar : ℕ) {i j t : ℕ} (hij : i ≤ j) (ht : j - i + 1 ≤ t) :
    ∃ S : ScheduledElimTree i j t,
      S.toElimTree.IsMemoryFeasible E Mbar ∧
        S.scheduledCost n m E = fmaScheduledLimitedMemory n m E Mbar t j i ∧
        S.scheduledCost n m E = fmaInftyLimitedMemory n m E Mbar j i ∧
        ∀ T : ElimTree i j, T.IsMemoryFeasible E Mbar →
          S.scheduledCost n m E ≤ T.parallelCost n m E := by
  obtain ⟨S, hS_feas, hS_cost⟩ :=
    exists_scheduledElimTree_scheduledCost_eq_fmaScheduledLimitedMemory n m E Mbar hij t
  have hstab := fmaScheduledLimitedMemory_eq_fmaInftyLimitedMemory_of_ge n m E Mbar ht
  refine ⟨S, hS_feas, hS_cost, hS_cost.trans hstab, fun T hT ↦ ?_⟩
  rw [hS_cost, hstab]
  exact fmaInftyLimitedMemory_le_elimTree_parallelCost n m E Mbar T hT

/-! ### 5. Section 2.4: Matrix Semantics Determinism (Part of Theorem 2.2) -/

/-- **Theorem 2.2 (Matrix Semantics Correctness)** (`content/02_scheduled_jacobian_chaining.tex`
lines 192–197): every scheduled elimination tree `S : ScheduledElimTree i j t` deterministically
evaluates to the exact sub-chain Jacobian matrix product `subchainMatrix F' i j S.le`. -/
theorem ScheduledElimTree.evalMatrix_eq_subchainMatrix {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ)
    {i j t : ℕ} (S : ScheduledElimTree i j t) :
    S.toElimTree.evalMatrix F' = subchainMatrix F' i j S.le :=
  ElimTree.evalMatrix_eq_subchainMatrix F' S.toElimTree

/-- **Theorem 2.2 (Schedule & Thread-Partition Invariance)**: any two scheduled elimination trees
`S₁ : ScheduledElimTree i j t₁` and `S₂ : ScheduledElimTree i j t₂` over $[i, j]$ — regardless of
their thread counts or serial/parallel split choices — evaluate to the exact same Jacobian
matrix. -/
theorem ScheduledElimTree.evalMatrix_eq {d : ℕ → ℕ}
    (F' : ∀ ν : ℕ, Matrix (Fin (d (ν + 1))) (Fin (d ν)) ℝ)
    {i j t₁ t₂ : ℕ} (S₁ : ScheduledElimTree i j t₁) (S₂ : ScheduledElimTree i j t₂) :
    S₁.toElimTree.evalMatrix F' = S₂.toElimTree.evalMatrix F' :=
  ElimTree.evalMatrix_eq F' S₁.toElimTree S₂.toElimTree

/-- **Theorem 2.2 (Fréchet Jacobian Correctness)**: for differentiable primal modules $F_\nu$ along
the primal trajectory $z_\nu$, every scheduled elimination tree `S : ScheduledElimTree i j t`
evaluates to the Fréchet Jacobian matrix `jacobianMatrix (subchainMap F i j S.le) z_i` of the
composed sub-chain $F_{j, i} = F_j \circ \dots \circ F_i$. -/
theorem ScheduledElimTree.evalMatrix_jacobianMatrix_eq_subchainMap {d : ℕ → ℕ}
    (F : ∀ ν : ℕ, EuclideanSpace ℝ (Fin (d ν)) → EuclideanSpace ℝ (Fin (d (ν + 1))))
    (z₀ : EuclideanSpace ℝ (Fin (d 0))) {i j t : ℕ} (S : ScheduledElimTree i j t)
    (hdiff : ∀ ν ∈ Finset.Icc i j, DifferentiableAt ℝ (F ν) (primalTrajectory F z₀ ν)) :
    S.toElimTree.evalMatrix (fun ν ↦ jacobianMatrix (F ν) (primalTrajectory F z₀ ν)) =
      jacobianMatrix (subchainMap F i j S.le) (primalTrajectory F z₀ i) := by
  rw [S.evalMatrix_eq_subchainMatrix,
    jacobianMatrix_subchainMap_primalTrajectory F z₀ S.le hdiff]

end Papers.arxiv_2505_06056
