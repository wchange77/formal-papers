module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonin Clerc, Michael Quellmalz, Moritz Piening, Philipp Flotho, Gregor Kornhardt, and Gabriele
Steidl, "HOT-POT: Optimal Transport for Sparse Stereo Matching", arXiv:2601.12423 (v2),
https://arxiv.org/abs/2601.12423, published in Journal of Mathematical Imaging and Vision 68(6),
pages 951-976, 2026, https://doi.org/10.1007/s10851-026-01336-3. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12423.EqualizedPartialTransport

/-!
# Hierarchical Optimal Transport, Algorithmic Matching, and Evaluation Metrics

Formalization under standard Lean axioms of Sections 3.2, 4.1, and 4.2 of `arXiv:2601.12423v2` in
`namespace Papers.arxiv_2601_12423`: two-level `HOT` / `HOT-POT`, Algorithm 1 two-level convex
optimization well-posedness (`algorithm1_hotPot_wellPosed`) and attainment, Remark 4.1
`projectToBinary` (`List.finRange M`), Remark 4.2 `naiveGreedyAux` / `naiveGreedyMatch` in
row-major `List.finRange` order with rectangular `naiveGreedyEqPotPlan` and suboptimality bounds,
and Section 4.2 `mismatchCount`, `mismatchRate`, and `otCost_sq_dist_eq_wassersteinEDist_sq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12423

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Hierarchical Optimal Transport (`HOT` / `HOT-POT`, Section 3.2) -/

section HierarchicalDefs

variable {N M : ℕ} {N_obj : Fin N → ℕ} {M_obj : Fin M → ℕ}

/-- Step 1 of Algorithm 1 (`\eqref{eq:hot_step1}`):
$c^{\mathrm{obj}}(X_i, Y_j) := \mathrm{POT}_c(X_i, Y_j)$. -/
def hotObjectCost {α β : Type*} (c : α → β → ℝ) (mLocal : Fin N → Fin M → ℝ)
    (X : ∀ i, Fin (N_obj i) → α) (Y : ∀ j, Fin (M_obj j) → β) (i : Fin N) (j : Fin M) : ℝ :=
  potCost c (mLocal i j) (X i) (Y j)

/-- Definitional unfolding of `hotObjectCost`. -/
theorem hotObjectCost_def {α β : Type*} (c : α → β → ℝ) (mLocal : Fin N → Fin M → ℝ)
    (X : ∀ i, Fin (N_obj i) → α) (Y : ∀ j, Fin (M_obj j) → β) (i : Fin N) (j : Fin M) :
    hotObjectCost c mLocal X Y i j = potCost c (mLocal i j) (X i) (Y j) := by
  unfold hotObjectCost; rfl

/-- Step 2 of Algorithm 1 (`\eqref{eq:hot_step2}`):
$\mathrm{HOT\text{-}POT}_c(\boldsymbol{X}, \boldsymbol{Y})$. -/
def hotPotCost {α β : Type*} (c : α → β → ℝ) (mLocal : Fin N → Fin M → ℝ) (mObj : ℝ)
    (X : ∀ i, Fin (N_obj i) → α) (Y : ∀ j, Fin (M_obj j) → β) : ℝ :=
  potCost (hotObjectCost c mLocal X Y) mObj id id

/-- Definitional unfolding of `hotPotCost`. -/
theorem hotPotCost_def {α β : Type*} (c : α → β → ℝ) (mLocal : Fin N → Fin M → ℝ) (mObj : ℝ)
    (X : ∀ i, Fin (N_obj i) → α) (Y : ∀ j, Fin (M_obj j) → β) :
    hotPotCost c mLocal mObj X Y = potCost (hotObjectCost c mLocal X Y) mObj id id := by
  unfold hotPotCost; rfl

/-- Balanced object-to-object OT cost $c^{\mathrm{obj}}(X_i, Y_j) := \mathrm{OT}_c(X_i, Y_j)$. -/
def hotBalancedObjectCost {α β : Type*} (c : α → β → ℝ) (X : ∀ i, Fin (N_obj i) → α)
    (Y : ∀ j, Fin (M_obj j) → β) (i : Fin N) (j : Fin M) : ℝ := otCost c (X i) (Y j)

/-- Definitional unfolding of `hotBalancedObjectCost`. -/
theorem hotBalancedObjectCost_def {α β : Type*} (c : α → β → ℝ) (X : ∀ i, Fin (N_obj i) → α)
    (Y : ∀ j, Fin (M_obj j) → β) (i : Fin N) (j : Fin M) :
    hotBalancedObjectCost c X Y i j = otCost c (X i) (Y j) := by
  unfold hotBalancedObjectCost; rfl

/-- Balanced hierarchical OT cost $\mathrm{HOT}_c(\boldsymbol{X}, \boldsymbol{Y})$ (Sec. 3.2). -/
def hotBalancedCost {α β : Type*} (c : α → β → ℝ) (X : ∀ i, Fin (N_obj i) → α)
    (Y : ∀ j, Fin (M_obj j) → β) : ℝ := otCost (hotBalancedObjectCost c X Y) id id

/-- Definitional unfolding of `hotBalancedCost`. -/
theorem hotBalancedCost_def {α β : Type*} (c : α → β → ℝ) (X : ∀ i, Fin (N_obj i) → α)
    (Y : ∀ j, Fin (M_obj j) → β) :
    hotBalancedCost c X Y = otCost (hotBalancedObjectCost c X Y) id id := by
  unfold hotBalancedCost; rfl

/-- Equalized-marginal local OT cost at ratio $\frac{\min\{N_i, M_j\}}{\max\{N_i, M_j\}}$. -/
def hotEqPotObjectCost {α β : Type*} (c : α → β → ℝ) (X : ∀ i, Fin (N_obj i) → α)
    (Y : ∀ j, Fin (M_obj j) → β) (i : Fin N) (j : Fin M) : ℝ :=
  eqPotCost c (((min (N_obj i) (M_obj j) : ℕ) : ℝ) / ((max (N_obj i) (M_obj j) : ℕ) : ℝ))
    (X i) (Y j)

/-- Definitional unfolding of `hotEqPotObjectCost`. -/
theorem hotEqPotObjectCost_def {α β : Type*} (c : α → β → ℝ) (X : ∀ i, Fin (N_obj i) → α)
    (Y : ∀ j, Fin (M_obj j) → β) (i : Fin N) (j : Fin M) :
    hotEqPotObjectCost c X Y i j = eqPotCost c
      (((min (N_obj i) (M_obj j) : ℕ) : ℝ) / ((max (N_obj i) (M_obj j) : ℕ) : ℝ)) (X i) (Y j) := by
  unfold hotEqPotObjectCost; rfl

/-- Equalized-marginal hierarchical partial OT cost (Algorithm 1 with equalized mass ratios
$\frac{\min\{N_i, M_j\}}{\max\{N_i, M_j\}}$ and $\frac{\min\{N, M\}}{\max\{N, M\}}$). -/
def hotEqPotCost {α β : Type*} (c : α → β → ℝ) (X : ∀ i, Fin (N_obj i) → α)
    (Y : ∀ j, Fin (M_obj j) → β) : ℝ :=
  eqPotCost (hotEqPotObjectCost c X Y) (((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ)) id id

/-- Definitional unfolding of `hotEqPotCost`. -/
theorem hotEqPotCost_def {α β : Type*} (c : α → β → ℝ) (X : ∀ i, Fin (N_obj i) → α)
    (Y : ∀ j, Fin (M_obj j) → β) :
    hotEqPotCost c X Y =
      eqPotCost (hotEqPotObjectCost c X Y) (((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ)) id id := by
  unfold hotEqPotCost; rfl

/-- Global pointwise plan `\eqref{eq:global_plan}`:
$\Pi^{\mathrm{glob}}_{(i, r), (j, s)} := \Pi^{\mathrm{obj}}_{i, j} \cdot \Pi^{i, j}_{r, s}$. -/
def globalPointwisePlan (PObj : Matrix (Fin N) (Fin M) ℝ)
    (PLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ)
    (p : (i : Fin N) × Fin (N_obj i)) (q : (j : Fin M) × Fin (M_obj j)) : ℝ :=
  PObj p.1 q.1 * PLocal p.1 q.1 p.2 q.2

/-- Definitional unfolding of `globalPointwisePlan`. -/
theorem globalPointwisePlan_def (PObj : Matrix (Fin N) (Fin M) ℝ)
    (PLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ)
    (p : (i : Fin N) × Fin (N_obj i)) (q : (j : Fin M) × Fin (M_obj j)) :
    globalPointwisePlan PObj PLocal p q = PObj p.1 q.1 * PLocal p.1 q.1 p.2 q.2 := by
  unfold globalPointwisePlan; rfl

/-- Nonnegativity of `globalPointwisePlan` when both object and local plans are nonnegative. -/
theorem globalPointwisePlan_nonneg {PObj : Matrix (Fin N) (Fin M) ℝ}
    {PLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ}
    (hObj : ∀ i j, 0 ≤ PObj i j) (hLoc : ∀ i j r s, 0 ≤ PLocal i j r s)
    (p : (i : Fin N) × Fin (N_obj i)) (q : (j : Fin M) × Fin (M_obj j)) :
    0 ≤ globalPointwisePlan PObj PLocal p q := mul_nonneg (hObj p.1 q.1) (hLoc p.1 q.1 p.2 q.2)

/-- Exact cost factorization of `globalPointwisePlan` `\eqref{eq:global_plan}`. -/
theorem globalPointwisePlan_cost_eq {α β : Type*} (c : α → β → ℝ) (X : ∀ i, Fin (N_obj i) → α)
    (Y : ∀ j, Fin (M_obj j) → β) (PObj : Matrix (Fin N) (Fin M) ℝ)
    (PLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ) :
    (∑ p : (i : Fin N) × Fin (N_obj i), ∑ q : (j : Fin M) × Fin (M_obj j),
      c (X p.1 p.2) (Y q.1 q.2) * globalPointwisePlan PObj PLocal p q) =
      ∑ i : Fin N, ∑ j : Fin M, transportCost c (X i) (Y j) (PLocal i j) * PObj i j := by
  simp_rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [globalPointwisePlan_def, transportCost_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Binary preservation (Section 3.2): if $\Pi^{\mathrm{obj}}$ and every $\Pi^{i, j}$ have entries
in `{0, 1}`, then $\Pi^{\mathrm{glob}}$ has entries in `{0, 1}`. -/
theorem globalPointwisePlan_binary_of_binary {PObj : Matrix (Fin N) (Fin M) ℝ}
    {PLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ}
    (hObj : ∀ i j, PObj i j = 0 ∨ PObj i j = 1)
    (hLoc : ∀ i j r s, PLocal i j r s = 0 ∨ PLocal i j r s = 1)
    (p : (i : Fin N) × Fin (N_obj i)) (q : (j : Fin M) × Fin (M_obj j)) :
    globalPointwisePlan PObj PLocal p q = 0 ∨ globalPointwisePlan PObj PLocal p q = 1 := by
  rw [globalPointwisePlan_def]
  rcases hObj p.1 q.1 with h1 | h1 <;> rcases hLoc p.1 q.1 p.2 q.2 with h2 | h2 <;> simp [h1, h2]

/-- Row-sum bound for `globalPointwisePlan` induced by object and local partial plans. -/
theorem globalPointwisePlan_row_sum_le {mObj : ℝ} {mLocal : Fin N → Fin M → ℝ}
    {PObj : Matrix (Fin N) (Fin M) ℝ}
    {PLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ}
    (hObj : IsPartialTransportPlan N M mObj PObj)
    (hLoc : ∀ i j, IsPartialTransportPlan (N_obj i) (M_obj j) (mLocal i j) (PLocal i j))
    (p : (i : Fin N) × Fin (N_obj i)) :
    (∑ q : (j : Fin M) × Fin (M_obj j), globalPointwisePlan PObj PLocal p q) ≤
      ((N : ℝ) * N_obj p.1)⁻¹ := by
  have hObj' := (isPartialTransportPlan_iff N M mObj PObj).1 hObj
  rw [Fintype.sum_sigma]; simp_rw [globalPointwisePlan_def, ← Finset.mul_sum, mul_inv]
  refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (((isPartialTransportPlan_iff _ _ _ _).1 (hLoc p.1 j)).2.2.1 p.2) (hObj'.1 p.1 j)).trans ?_
  rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hObj'.2.2.1 p.1) (by positivity)

/-- Column-sum bound for `globalPointwisePlan` induced by object and local partial plans. -/
theorem globalPointwisePlan_col_sum_le {mObj : ℝ} {mLocal : Fin N → Fin M → ℝ}
    {PObj : Matrix (Fin N) (Fin M) ℝ}
    {PLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ}
    (hObj : IsPartialTransportPlan N M mObj PObj)
    (hLoc : ∀ i j, IsPartialTransportPlan (N_obj i) (M_obj j) (mLocal i j) (PLocal i j))
    (q : (j : Fin M) × Fin (M_obj j)) :
    (∑ p : (i : Fin N) × Fin (N_obj i), globalPointwisePlan PObj PLocal p q) ≤
      ((M : ℝ) * M_obj q.1)⁻¹ := by
  have hObj' := (isPartialTransportPlan_iff N M mObj PObj).1 hObj
  rw [Fintype.sum_sigma]; simp_rw [globalPointwisePlan_def, ← Finset.mul_sum, mul_inv]
  refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (((isPartialTransportPlan_iff _ _ _ _).1 (hLoc i q.1)).2.2.2 q.2) (hObj'.1 i q.1)).trans ?_
  rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hObj'.2.2.2 q.1) (by positivity)

/-- Exact total-mass factorization of `globalPointwisePlan`. -/
theorem globalPointwisePlan_sum_eq (PObj : Matrix (Fin N) (Fin M) ℝ)
    (PLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ) :
    (∑ p : (i : Fin N) × Fin (N_obj i), ∑ q : (j : Fin M) × Fin (M_obj j),
      globalPointwisePlan PObj PLocal p q) =
      ∑ i : Fin N, ∑ j : Fin M,
        PObj i j * (∑ r : Fin (N_obj i), ∑ s : Fin (M_obj j), PLocal i j r s) := by
  simp_rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [globalPointwisePlan_def, Finset.mul_sum]

end HierarchicalDefs

private theorem hot_global_cost_eq {N M : ℕ} {N_obj : Fin N → ℕ} {M_obj : Fin M → ℕ}
    {α β : Type*} (c : α → β → ℝ) (X : ∀ i, Fin (N_obj i) → α) (Y : ∀ j, Fin (M_obj j) → β)
    (cObj : Fin N → Fin M → ℝ) (PObj : Matrix (Fin N) (Fin M) ℝ)
    (PLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ)
    (hLoc : ∀ i j, cObj i j = transportCost c (X i) (Y j) (PLocal i j))
    {v : ℝ} (hObj : v = transportCost cObj id id PObj) :
    v = ∑ p : (i : Fin N) × Fin (N_obj i), ∑ q : (j : Fin M) × Fin (M_obj j),
      c (X p.1 p.2) (Y q.1 q.2) * globalPointwisePlan PObj PLocal p q := by
  rw [globalPointwisePlan_cost_eq]; simp_rw [← hLoc]; simpa [transportCost_def] using hObj

/-- **Algorithm 1 attainment for balanced HOT** (Section 3.2): for $N \ge 1$ and $N_i, M_j \ge 1$,
an object permutation $\sigma$ and local OT plans attain `hotBalancedCost` and factor through
`globalPointwisePlan`. -/
theorem exists_perm_hotBalancedCost_eq {N : ℕ} [NeZero N] {N_obj M_obj : Fin N → ℕ}
    [∀ i, NeZero (N_obj i)] [∀ j, NeZero (M_obj j)] {α β : Type*} (c : α → β → ℝ)
    (X : ∀ i, Fin (N_obj i) → α) (Y : ∀ j, Fin (M_obj j) → β) :
    ∃ (σ : Equiv.Perm (Fin N)) (PLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ),
      (∀ i j, IsTransportPlan (N_obj i) (M_obj j) (PLocal i j)) ∧
      (∀ i j, hotBalancedObjectCost c X Y i j = transportCost c (X i) (Y j) (PLocal i j)) ∧
      hotBalancedCost c X Y =
        transportCost (hotBalancedObjectCost c X Y) id id (permTransportPlan σ) ∧
      hotBalancedCost c X Y = (N : ℝ)⁻¹ * ∑ i : Fin N, otCost c (X i) (Y (σ i)) ∧
      hotBalancedCost c X Y =
        ∑ p : (i : Fin N) × Fin (N_obj i), ∑ q : (j : Fin N) × Fin (M_obj j),
          c (X p.1 p.2) (Y q.1 q.2) *
            globalPointwisePlan (permTransportPlan σ) PLocal p q := by
  classical
  have hexLoc : ∀ i j, ∃ P : Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ,
      IsTransportPlan (N_obj i) (M_obj j) P ∧
      hotBalancedObjectCost c X Y i j = transportCost c (X i) (Y j) P := fun i j ↦ by
    rw [hotBalancedObjectCost_def]; exact exists_isTransportPlan_otCost_eq c (X i) (Y j)
  choose PLocal hLocPlan hLocCost using hexLoc
  obtain ⟨σ, hσPlan, hσSum⟩ := exists_perm_otCost_eq (hotBalancedObjectCost c X Y) id id
  rw [← hotBalancedCost_def] at hσPlan hσSum
  exact ⟨σ, PLocal, hLocPlan, hLocCost, hσPlan, by simpa [hotBalancedObjectCost_def] using hσSum,
    hot_global_cost_eq c X Y _ (permTransportPlan σ) PLocal hLocCost hσPlan⟩

/-- **Algorithm 1 attainment for general HOT-POT** (Section 3.2): for $N, M \ge 1$,
$N_i, M_j \ge 1$, $0 \le m_{\mathrm{loc}}(i, j) \le 1$, and $0 \le m_{\mathrm{obj}} \le 1$, plans
`PObj` and `PLocal` attain `hotPotCost` and factor through `globalPointwisePlan`. -/
theorem exists_hotPot_plans_eq {N M : ℕ} [NeZero N] [NeZero M]
    {N_obj : Fin N → ℕ} {M_obj : Fin M → ℕ} [∀ i, NeZero (N_obj i)] [∀ j, NeZero (M_obj j)]
    {α β : Type*} (c : α → β → ℝ) {mLocal : Fin N → Fin M → ℝ}
    (hmLoc0 : ∀ i j, 0 ≤ mLocal i j) (hmLoc1 : ∀ i j, mLocal i j ≤ 1)
    {mObj : ℝ} (hmObj0 : 0 ≤ mObj) (hmObj1 : mObj ≤ 1)
    (X : ∀ i, Fin (N_obj i) → α) (Y : ∀ j, Fin (M_obj j) → β) :
    ∃ (PObj : Matrix (Fin N) (Fin M) ℝ)
      (PLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ),
      IsPartialTransportPlan N M mObj PObj ∧
      (∀ i j, IsPartialTransportPlan (N_obj i) (M_obj j) (mLocal i j) (PLocal i j)) ∧
      (∀ i j, hotObjectCost c mLocal X Y i j = transportCost c (X i) (Y j) (PLocal i j)) ∧
      hotPotCost c mLocal mObj X Y = transportCost (hotObjectCost c mLocal X Y) id id PObj ∧
      hotPotCost c mLocal mObj X Y =
        ∑ p : (i : Fin N) × Fin (N_obj i), ∑ q : (j : Fin M) × Fin (M_obj j),
          c (X p.1 p.2) (Y q.1 q.2) * globalPointwisePlan PObj PLocal p q := by
  classical
  have hexLoc : ∀ i j, ∃ P : Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ,
      IsPartialTransportPlan (N_obj i) (M_obj j) (mLocal i j) P ∧
      hotObjectCost c mLocal X Y i j = transportCost c (X i) (Y j) P := fun i j ↦ by
    rw [hotObjectCost_def]
    exact exists_isPartialTransportPlan_potCost_eq c (hmLoc0 i j) (hmLoc1 i j) (X i) (Y j)
  choose PLocal hLocPlan hLocCost using hexLoc
  obtain ⟨PObj, hObjPlan, hObjCost⟩ :=
    exists_isPartialTransportPlan_potCost_eq (hotObjectCost c mLocal X Y) hmObj0 hmObj1 id id
  rw [← hotPotCost_def] at hObjCost
  exact ⟨PObj, PLocal, hObjPlan, hLocPlan, hLocCost, hObjCost,
    hot_global_cost_eq c X Y _ PObj PLocal hLocCost hObjCost⟩

/-- **Algorithm 1 two-level convex optimization well-posedness** (Section 3.2, lines 922–923
of `arXiv:2601.12423v2`): both the first-level and second-level POT problems have nonempty,
convex, compact feasible polytopes and convex (linear) objectives attaining their minima at
plans `PLocal` and `PObj`, factoring into `globalPointwisePlan PObj PLocal`, and preserving
cost nonnegativity. -/
theorem algorithm1_hotPot_wellPosed {N M : ℕ} [NeZero N] [NeZero M]
    {N_obj : Fin N → ℕ} {M_obj : Fin M → ℕ} [∀ i, NeZero (N_obj i)] [∀ j, NeZero (M_obj j)]
    {α β : Type*} (c : α → β → ℝ) {mLocal : Fin N → Fin M → ℝ}
    (hmLoc0 : ∀ i j, 0 ≤ mLocal i j) (hmLoc1 : ∀ i j, mLocal i j ≤ 1)
    {mObj : ℝ} (hmObj0 : 0 ≤ mObj) (hmObj1 : mObj ≤ 1)
    (X : ∀ i, Fin (N_obj i) → α) (Y : ∀ j, Fin (M_obj j) → β) :
    (∀ i j,
      ({P : Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ |
        IsPartialTransportPlan (N_obj i) (M_obj j) (mLocal i j) P}).Nonempty ∧
      Convex ℝ {P : Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ |
        IsPartialTransportPlan (N_obj i) (M_obj j) (mLocal i j) P} ∧
      IsCompact {W : Fin (N_obj i) → Fin (M_obj j) → ℝ |
        IsPartialTransportPlan (N_obj i) (M_obj j) (mLocal i j) (Matrix.of W)} ∧
      ConvexOn ℝ {P : Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ |
        IsPartialTransportPlan (N_obj i) (M_obj j) (mLocal i j) P}
        (transportCost c (X i) (Y j))) ∧
    ({P : Matrix (Fin N) (Fin M) ℝ | IsPartialTransportPlan N M mObj P}).Nonempty ∧
    Convex ℝ {P : Matrix (Fin N) (Fin M) ℝ | IsPartialTransportPlan N M mObj P} ∧
    IsCompact {W : Fin N → Fin M → ℝ | IsPartialTransportPlan N M mObj (Matrix.of W)} ∧
    ConvexOn ℝ {P : Matrix (Fin N) (Fin M) ℝ | IsPartialTransportPlan N M mObj P}
      (transportCost (hotObjectCost c mLocal X Y) id id) ∧
    (∃ (PObj : Matrix (Fin N) (Fin M) ℝ)
      (PLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ),
      IsPartialTransportPlan N M mObj PObj ∧
      (∀ i j, IsPartialTransportPlan (N_obj i) (M_obj j) (mLocal i j) (PLocal i j)) ∧
      (∀ i j, hotObjectCost c mLocal X Y i j = transportCost c (X i) (Y j) (PLocal i j)) ∧
      (∀ i j P, IsPartialTransportPlan (N_obj i) (M_obj j) (mLocal i j) P →
        transportCost c (X i) (Y j) (PLocal i j) ≤ transportCost c (X i) (Y j) P) ∧
      hotPotCost c mLocal mObj X Y = transportCost (hotObjectCost c mLocal X Y) id id PObj ∧
      (∀ P, IsPartialTransportPlan N M mObj P →
        transportCost (hotObjectCost c mLocal X Y) id id PObj ≤
          transportCost (hotObjectCost c mLocal X Y) id id P) ∧
      hotPotCost c mLocal mObj X Y =
        ∑ p : (i : Fin N) × Fin (N_obj i), ∑ q : (j : Fin M) × Fin (M_obj j),
          c (X p.1 p.2) (Y q.1 q.2) * globalPointwisePlan PObj PLocal p q) ∧
    ((∀ a b, 0 ≤ c a b) →
      (∀ i j, 0 ≤ hotObjectCost c mLocal X Y i j) ∧ 0 ≤ hotPotCost c mLocal mObj X Y) := by
  obtain ⟨PObj, PLocal, hObjPlan, hLocPlan, hLocCost, hObjCost, hGlob⟩ :=
    exists_hotPot_plans_eq c hmLoc0 hmLoc1 hmObj0 hmObj1 X Y
  refine ⟨fun i j ↦ ⟨⟨scaledUniformPlan (N_obj i) (M_obj j) (mLocal i j),
      isPartialTransportPlan_scaledUniformPlan (N_obj i) (M_obj j) (hmLoc0 i j) (hmLoc1 i j)⟩,
      convex_setOf_isPartialTransportPlan (N_obj i) (M_obj j) (mLocal i j),
      isCompact_setOf_isPartialTransportPlan (N_obj i) (M_obj j) (mLocal i j),
      convexOn_transportCost c (X i) (Y j)
        (convex_setOf_isPartialTransportPlan (N_obj i) (M_obj j) (mLocal i j))⟩,
    ⟨scaledUniformPlan N M mObj, isPartialTransportPlan_scaledUniformPlan N M hmObj0 hmObj1⟩,
    convex_setOf_isPartialTransportPlan N M mObj,
    isCompact_setOf_isPartialTransportPlan N M mObj,
    convexOn_transportCost (hotObjectCost c mLocal X Y) id id
      (convex_setOf_isPartialTransportPlan N M mObj),
    ⟨PObj, PLocal, hObjPlan, hLocPlan, hLocCost,
      fun i j P hP ↦ by
        rw [← hLocCost i j, hotObjectCost_def]
        exact potCost_le_of_isPartialTransportPlan c (X i) (Y j) hP,
      hObjCost,
      fun P hP ↦ by
        rw [← hObjCost, hotPotCost_def]
        exact potCost_le_of_isPartialTransportPlan (hotObjectCost c mLocal X Y) id id hP,
      hGlob⟩,
    fun hc ↦ ?_⟩
  have hObj_nn : ∀ i j, 0 ≤ hotObjectCost c mLocal X Y i j := fun i j ↦ by
    rw [hotObjectCost_def]
    exact potCost_nonneg hc (hmLoc0 i j) (hmLoc1 i j) (X i) (Y j)
  refine ⟨hObj_nn, ?_⟩
  rw [hotPotCost_def]
  exact potCost_nonneg hObj_nn hmObj0 hmObj1 id id

/-- **Algorithm 1 binary matching matrix attainment for equalized-marginal HOT-POT** (Section 3.2):
optimal equalized-marginal plans `PObj` and `PLocal` attain `hotEqPotCost` with scaled binary
partial-permutation matrices `QObj` and `QLocal` and binary `globalPointwisePlan QObj QLocal`. -/
theorem exists_binary_hotEqPot_plans_eq {N M : ℕ} [NeZero N] [NeZero M]
    {N_obj : Fin N → ℕ} {M_obj : Fin M → ℕ} [∀ i, NeZero (N_obj i)] [∀ j, NeZero (M_obj j)]
    {α β : Type*} (c : α → β → ℝ) (X : ∀ i, Fin (N_obj i) → α) (Y : ∀ j, Fin (M_obj j) → β) :
    let mObj : ℝ := ((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ)
    let mLoc : Fin N → Fin M → ℝ := fun i j ↦
      ((min (N_obj i) (M_obj j) : ℕ) : ℝ) / ((max (N_obj i) (M_obj j) : ℕ) : ℝ)
    ∃ (PObj : Matrix (Fin N) (Fin M) ℝ)
      (PLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ),
      let QObj : Matrix (Fin N) (Fin M) ℝ := ((max N M : ℕ) : ℝ) • PObj
      let QLocal : ∀ i, ∀ j, Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ :=
        fun i j ↦ ((max (N_obj i) (M_obj j) : ℕ) : ℝ) • PLocal i j
      IsEqPartialTransportPlan N M mObj PObj ∧
      (∀ i j, IsEqPartialTransportPlan (N_obj i) (M_obj j) (mLoc i j) (PLocal i j)) ∧
      (∀ i j, hotEqPotObjectCost c X Y i j = transportCost c (X i) (Y j) (PLocal i j)) ∧
      hotEqPotCost c X Y = transportCost (hotEqPotObjectCost c X Y) id id PObj ∧
      hotEqPotCost c X Y =
        (∑ p : (i : Fin N) × Fin (N_obj i), ∑ q : (j : Fin M) × Fin (M_obj j),
          c (X p.1 p.2) (Y q.1 q.2) * globalPointwisePlan PObj PLocal p q) ∧
      IsPartialPermMatrix N M (min N M) QObj ∧
      (∀ i j, IsPartialPermMatrix (N_obj i) (M_obj j) (min (N_obj i) (M_obj j)) (QLocal i j)) ∧
      (∀ (p : (i : Fin N) × Fin (N_obj i)) (q : (j : Fin M) × Fin (M_obj j)),
        globalPointwisePlan QObj QLocal p q = 0 ∨
          globalPointwisePlan QObj QLocal p q = 1) := by
  classical
  intro mObj mLoc
  have hexLoc : ∀ i j, ∃ P : Matrix (Fin (N_obj i)) (Fin (M_obj j)) ℝ,
      IsEqPartialTransportPlan (N_obj i) (M_obj j) (mLoc i j) P ∧
      hotEqPotObjectCost c X Y i j = transportCost c (X i) (Y j) P ∧
      IsPartialPermMatrix (N_obj i) (M_obj j) (min (N_obj i) (M_obj j))
        (((max (N_obj i) (M_obj j) : ℕ) : ℝ) • P) := fun i j ↦ by
    rw [hotEqPotObjectCost_def]; exact exists_partialPerm_eqPotCost_eq c (X i) (Y j)
  choose PLocal hLocPlan hLocCost hLocPerm using hexLoc
  obtain ⟨PObj, hObjPlan, hObjCost, hObjPerm⟩ :=
    exists_partialPerm_eqPotCost_eq (hotEqPotObjectCost c X Y) id id
  rw [← hotEqPotCost_def] at hObjCost
  exact ⟨PObj, PLocal, hObjPlan, hLocPlan, hLocCost, hObjCost,
    hot_global_cost_eq c X Y _ PObj PLocal hLocCost hObjCost, hObjPerm, hLocPerm,
    globalPointwisePlan_binary_of_binary ((isPartialPermMatrix_iff _ _ _ _).1 hObjPerm).1
      fun i j ↦ ((isPartialPermMatrix_iff _ _ _ _).1 (hLocPerm i j)).1⟩

/-- **Algorithm 1 unequal-marginal object-level POT counterexample** (Section 3.2, Algorithm 1,
lines 901–921): for $N = 2$ source objects and $M = 3$ target objects of size $1$,
`hotPotCost` with unequal object marginals $\frac{1}{N}, \frac{1}{M}$ and $m_{\mathrm{obj}} =
\frac{2}{3}$ satisfies `hotPotCost ≤ 1 / 6 < 1 / 3 = hotEqPotCost`, and no scaled partial
permutation matrix `(max 2 3 : ℝ) • PObj` attains `hotPotCost`. -/
theorem hotPotCost_lt_hotEqPotCost_witness :
    let X : ∀ _ : Fin 2, Fin 1 → ImagePlane := fun i _ ↦ ImagePlane.mkXY (i : ℝ) 0
    let Y : ∀ _ : Fin 3, Fin 1 → ImagePlane := fun j _ ↦ ImagePlane.mkXY (j : ℝ) 0
    let c : ImagePlane → ImagePlane → ℝ := fun x y ↦
      if (x : EuclideanSpace ℝ (Fin 3)) 0 = 0 ∧ (y : EuclideanSpace ℝ (Fin 3)) 0 ≠ 2 then 0 else 1
    let mObj : ℝ := ((min 2 3 : ℕ) : ℝ) / ((max 2 3 : ℕ) : ℝ)
    hotPotCost c (fun _ _ ↦ 1) mObj X Y ≤ 1 / 6 ∧
      hotEqPotCost c X Y = 1 / 3 ∧
      hotPotCost c (fun _ _ ↦ 1) mObj X Y < hotEqPotCost c X Y ∧
      ∀ PObj : Matrix (Fin 2) (Fin 3) ℝ,
        IsPartialTransportPlan 2 3 mObj PObj →
        IsPartialPermMatrix 2 3 (min 2 3) (((max 2 3 : ℕ) : ℝ) • PObj) →
        1 / 3 ≤ transportCost (hotObjectCost c (fun _ _ ↦ 1) X Y) id id PObj := by
  intro X Y c mObj
  let xPt : Fin 2 → ImagePlane := fun i ↦ ImagePlane.mkXY (i : ℝ) 0
  let yPt : Fin 3 → ImagePlane := fun j ↦ ImagePlane.mkXY (j : ℝ) 0
  obtain ⟨_, hpot_le, heq_pot, hlt, hno⟩ := potCost_lt_eqPotCost_and_no_partialPerm_witness
  have hot1 : ∀ i j, otCost c (X i) (Y j) = c (xPt i) (yPt j) := fun i j ↦ by
    refine le_antisymm ?_ ?_
    · refine (otCost_le_of_isTransportPlan c (X i) (Y j)
        (isTransportPlan_permTransportPlan (Equiv.refl (Fin 1)))).trans_eq ?_
      simp [transportCost_permTransportPlan, X, Y, xPt, yPt]
    · refine le_otCost fun P hP ↦ ?_
      rw [isTransportPlan_iff] at hP
      have h00 : P 0 0 = 1 := by simpa using hP.2.1 0
      simp [transportCost_def, h00, X, Y, xPt, yPt]
  have hobj1 : hotObjectCost c (fun _ _ ↦ 1) X Y = fun i j ↦ c (xPt i) (yPt j) := by
    ext i j
    rw [hotObjectCost_def, potCost_one_eq_otCost]
    exact hot1 i j
  have hobj2 : hotEqPotObjectCost c X Y = fun i j ↦ c (xPt i) (yPt j) := by
    ext i j
    have hm1 : (((min 1 1 : ℕ) : ℝ) / ((max 1 1 : ℕ) : ℝ)) = 1 := by norm_num
    rw [hotEqPotObjectCost_def, hm1, eqPotCost_one_eq_otCost]
    exact hot1 i j
  have hhp : hotPotCost c (fun _ _ ↦ 1) mObj X Y = potCost c mObj xPt yPt := by
    rw [hotPotCost_def, hobj1]
    simp [potCost_def, transportCost_def]
  have hhep : hotEqPotCost c X Y = eqPotCost c mObj xPt yPt := by
    rw [hotEqPotCost_def, hobj2]
    simp [eqPotCost_def, transportCost_def, mObj]
  rw [hhp, hhep]
  refine ⟨hpot_le, heq_pot, hlt, fun PObj hPObj hQObj ↦ ?_⟩
  have hcost : transportCost (hotObjectCost c (fun _ _ ↦ 1) X Y) id id PObj =
      transportCost c xPt yPt PObj := by
    simp [transportCost_def, hobj1]
  rw [hcost]
  exact hno PObj hPObj hQObj

/-! ### 2. Binary Projection and Naive Greedy Matching (Section 4.1) -/

/-- Row-wise binary projection (Remark 4.1) using canonical `List.finRange M` order. -/
def projectToBinary {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    if hM : 0 < M then
      let jStar : Fin M :=
        (List.finRange M).foldl (fun best k ↦ if P i best < P i k then k else best) ⟨0, hM⟩
      if (1 / 2 : ℝ) ≤ P i jStar ∧ j = jStar then 1 else 0
    else 0

/-- Definitional unfolding of `projectToBinary`. -/
theorem projectToBinary_def {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ) :
    projectToBinary P =
      Matrix.of fun i j ↦
        if hM : 0 < M then
          let jStar : Fin M :=
            (List.finRange M).foldl (fun best k ↦ if P i best < P i k then k else best) ⟨0, hM⟩
          if (1 / 2 : ℝ) ≤ P i jStar ∧ j = jStar then 1 else 0
        else 0 := by unfold projectToBinary; rfl

/-- Every entry of `projectToBinary P` lies in `{0, 1}`. -/
theorem projectToBinary_zero_or_one {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ)
    (i : Fin N) (j : Fin M) : projectToBinary P i j = 0 ∨ projectToBinary P i j = 1 := by
  rw [projectToBinary_def]; dsimp only [Matrix.of_apply]; split_ifs <;> simp

/-- Every row of `projectToBinary P` has at most one `1` (row sum `≤ 1`). -/
theorem projectToBinary_row_sum_le_one {N M : ℕ} (P : Matrix (Fin N) (Fin M) ℝ) (i : Fin N) :
    ∑ j : Fin M, projectToBinary P i j ≤ 1 := by
  by_cases hM : 0 < M
  · set jStar : Fin M :=
      (List.finRange M).foldl (fun best k ↦ if P i best < P i k then k else best) ⟨0, hM⟩
    have hentry : ∀ j : Fin M,
        projectToBinary P i j = if (1 / 2 : ℝ) ≤ P i jStar ∧ j = jStar then 1 else 0 := fun j ↦ by
      rw [projectToBinary_def]; simp [hM, jStar]
    simp_rw [hentry]
    by_cases hhalf : (1 / 2 : ℝ) ≤ P i jStar
    · rw [Finset.sum_eq_single jStar
        (fun j _ hj ↦ ite_eq_right_iff.2 fun h ↦ False.elim (hj h.2))
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact (ite_eq_left_iff.2 fun h ↦ False.elim (h ⟨hhalf, rfl⟩)).le
    · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.2 fun h ↦ absurd h.1 hhalf]
      exact zero_le_one
  · simp [projectToBinary_def, hM]

private theorem foldl_argmax_le {M : ℕ} (v : Fin M → ℝ) (l : List (Fin M)) (init : Fin M) :
    ∀ k ∈ init :: l, v k ≤ v (l.foldl (fun best k ↦ if v best < v k then k else best) init) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons]; set next := if v init < v a then a else init
      have h1 : v init ≤ v next := by dsimp [next]; split_ifs with h <;> [exact h.le; exact le_rfl]
      have h2 : v a ≤ v next := by
        dsimp [next]; split_ifs with h <;> [exact le_rfl; exact not_lt.1 h]
      intro k hk; rcases List.mem_cons.1 hk with rfl | hk'
      · exact h1.trans (ih next next (List.mem_cons_self ..))
      · rcases List.mem_cons.1 hk' with rfl | hk''
        · exact h2.trans (ih next next (List.mem_cons_self ..))
        · exact ih next k (List.mem_cons_of_mem next hk'')

/-- `projectToBinary` leaves any binary partial-permutation matrix unchanged. -/
theorem projectToBinary_eq_self_of_isPartialPermMatrix {N M k : ℕ}
    {Q : Matrix (Fin N) (Fin M) ℝ} (hQ : IsPartialPermMatrix N M k Q) : projectToBinary Q = Q := by
  have hQ' := (isPartialPermMatrix_iff N M k Q).1 hQ
  ext i j; have hM : 0 < M := j.pos
  set jStar : Fin M :=
    (List.finRange M).foldl (fun best k ↦ if Q i best < Q i k then k else best) ⟨0, hM⟩
  have hentry : projectToBinary Q i j = if (1 / 2 : ℝ) ≤ Q i jStar ∧ j = jStar then 1 else 0 := by
    rw [projectToBinary_def]; simp [hM, jStar]
  rw [hentry]
  have hmax : ∀ c : Fin M, Q i c ≤ Q i jStar := fun c ↦ foldl_argmax_le (fun col ↦ Q i col)
    (List.finRange M) ⟨0, hM⟩ c (List.mem_cons_of_mem _ (List.mem_finRange c))
  rcases hQ'.1 i j with hij0 | hij1
  · rw [hij0]; exact ite_eq_right_iff.2 fun ⟨hhalf, rfl⟩ ↦ by linarith
  · rw [hij1]
    have hjStar1 : Q i jStar = 1 := le_antisymm (hQ.le_one i jStar) (hij1 ▸ hmax j)
    have huniq : j = jStar := by
      by_contra hne
      have hsum : Q i j + Q i jStar ≤ ∑ c : Fin M, Q i c := by
        rw [← Finset.sum_pair hne]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ ↦ hQ.nonneg i c
      linarith [hQ'.2.1 i]
    exact ite_eq_left_iff.2 fun h ↦ False.elim (h ⟨by linarith, huniq⟩)

/-- Recursive greedy minimum-cost matching (Remark 4.2) scanning active pairs
in canonical row-major `List.finRange` order. -/
def naiveGreedyAux {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℝ) :
    ℕ → Finset (Fin N) → Finset (Fin M) → List (Fin N × Fin M)
  | 0, _, _ => []
  | k + 1, rows, cols =>
      let pairs : List (Fin N × Fin M) :=
        ((List.finRange N).flatMap (fun i ↦ (List.finRange M).map (fun j ↦ (i, j)))).filter
          (fun p : Fin N × Fin M ↦ p.1 ∈ rows ∧ p.2 ∈ cols)
      match pairs with
      | [] => []
      | p₀ :: ps =>
          let best : Fin N × Fin M :=
            ps.foldl (fun acc p ↦ if C p.1 p.2 < C acc.1 acc.2 then p else acc) p₀
          best :: naiveGreedyAux C k (rows.erase best.1) (cols.erase best.2)

/-- Base case of `naiveGreedyAux` at step count `0`. -/
@[simp] theorem naiveGreedyAux_zero {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℝ)
    (rows : Finset (Fin N)) (cols : Finset (Fin M)) : naiveGreedyAux C 0 rows cols = [] := by
  unfold naiveGreedyAux; rfl

/-- Inductive step unfolding of `naiveGreedyAux` in canonical row-major `List.finRange` order. -/
theorem naiveGreedyAux_succ {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℝ)
    (k : ℕ) (rows : Finset (Fin N)) (cols : Finset (Fin M)) :
    naiveGreedyAux C (k + 1) rows cols =
      match ((List.finRange N).flatMap (fun i ↦ (List.finRange M).map (fun j ↦ (i, j)))).filter
          (fun p : Fin N × Fin M ↦ p.1 ∈ rows ∧ p.2 ∈ cols) with
      | [] => []
      | p₀ :: ps =>
          let best : Fin N × Fin M :=
            ps.foldl (fun acc p ↦ if C p.1 p.2 < C acc.1 acc.2 then p else acc) p₀
          best :: naiveGreedyAux C k (rows.erase best.1) (cols.erase best.2) := by
  conv_lhs => unfold naiveGreedyAux
  rfl

/-- Naive greedy matching of `X : Fin N → α` and `Y : Fin M → β` under cost `c` (Remark 4.2). -/
def naiveGreedyMatch {N M : ℕ} {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin M → β) : List (Fin N × Fin M) :=
  naiveGreedyAux (Matrix.of fun i j ↦ c (X i) (Y j)) (min N M) Finset.univ Finset.univ

/-- Definitional unfolding of `naiveGreedyMatch`. -/
theorem naiveGreedyMatch_def {N M : ℕ} {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin M → β) :
    naiveGreedyMatch c X Y =
      naiveGreedyAux (Matrix.of fun i j ↦ c (X i) (Y j)) (min N M) Finset.univ Finset.univ := by
  unfold naiveGreedyMatch; rfl

private theorem foldl_argmin_pair_mem {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℝ)
    (p₀ : Fin N × Fin M) (ps : List (Fin N × Fin M)) :
    ps.foldl (fun acc p ↦ if C p.1 p.2 < C acc.1 acc.2 then p else acc) p₀ ∈ p₀ :: ps := by
  induction ps generalizing p₀ with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons]; set next := if C a.1 a.2 < C p₀.1 p₀.2 then a else p₀
      rcases List.mem_cons.1 (ih next) with heq | ht
      · rw [heq]; dsimp [next]; split_ifs
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)

private theorem naiveGreedyAux_spec {N M : ℕ} (C : Matrix (Fin N) (Fin M) ℝ)
    (k : ℕ) (rows : Finset (Fin N)) (cols : Finset (Fin M)) (hk : k ≤ min rows.card cols.card) :
    (naiveGreedyAux C k rows cols).length = k ∧
      (∀ p ∈ naiveGreedyAux C k rows cols, p.1 ∈ rows ∧ p.2 ∈ cols) ∧
      ((naiveGreedyAux C k rows cols).map Prod.fst).Nodup ∧
      ((naiveGreedyAux C k rows cols).map Prod.snd).Nodup := by
  induction k generalizing rows cols with
  | zero => simp
  | succ k ih =>
      obtain ⟨r₀, hr₀⟩ := Finset.card_pos.1
        (lt_of_lt_of_le (Nat.zero_lt_succ k) (hk.trans (min_le_left _ _)))
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.1
        (lt_of_lt_of_le (Nat.zero_lt_succ k) (hk.trans (min_le_right _ _)))
      let pairs : List (Fin N × Fin M) :=
        ((List.finRange N).flatMap (fun i ↦ (List.finRange M).map (fun j ↦ (i, j)))).filter
          (fun p : Fin N × Fin M ↦ p.1 ∈ rows ∧ p.2 ∈ cols)
      have hp0 : (r₀, c₀) ∈ pairs := List.mem_filter.2 ⟨List.mem_flatMap.2
        ⟨r₀, List.mem_finRange r₀, List.mem_map.2 ⟨c₀, List.mem_finRange c₀, rfl⟩⟩,
        by simp [hr₀, hc₀]⟩
      cases hp : pairs with
      | nil => rw [hp] at hp0; simp at hp0
      | cons p₀ ps =>
          have hstep : naiveGreedyAux C (k + 1) rows cols =
              let best := ps.foldl (fun acc p ↦ if C p.1 p.2 < C acc.1 acc.2 then p else acc) p₀
              best :: naiveGreedyAux C k (rows.erase best.1) (cols.erase best.2) := by
            rw [naiveGreedyAux_succ]; change (match pairs with | [] => [] | p₀ :: ps => _) = _
            rw [hp]
          rw [hstep]
          set best := ps.foldl (fun acc p ↦ if C p.1 p.2 < C acc.1 acc.2 then p else acc) p₀
          have hrc : best.1 ∈ rows ∧ best.2 ∈ cols := by
            have hb : best ∈ pairs := hp ▸ foldl_argmin_pair_mem C p₀ ps
            simpa [pairs] using (List.mem_filter.1 hb).2
          have hk' : k ≤ min (rows.erase best.1).card (cols.erase best.2).card := by
            rw [Finset.card_erase_of_mem hrc.1, Finset.card_erase_of_mem hrc.2]; omega
          obtain ⟨hlen, hmem, hn1, hn2⟩ := ih (rows.erase best.1) (cols.erase best.2) hk'
          refine ⟨by simp [hlen], fun p hm ↦ ?_, ?_, ?_⟩
          · rcases List.mem_cons.1 hm with rfl | ht
            · exact hrc
            · exact ⟨Finset.mem_of_mem_erase (hmem p ht).1, Finset.mem_of_mem_erase (hmem p ht).2⟩
          · simp only [List.map_cons, List.nodup_cons]
            exact ⟨fun hc ↦ let ⟨q, hq, heq⟩ := List.mem_map.1 hc
              Finset.notMem_erase best.1 rows (heq ▸ (hmem q hq).1), hn1⟩
          · simp only [List.map_cons, List.nodup_cons]
            exact ⟨fun hc ↦ let ⟨q, hq, heq⟩ := List.mem_map.1 hc
              Finset.notMem_erase best.2 cols (heq ▸ (hmem q hq).2), hn2⟩

/-- `naiveGreedyMatch` outputs exactly $\min\{N, M\}$ pairs (Remark 4.2). -/
theorem naiveGreedyMatch_length {N M : ℕ} {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin M → β) : (naiveGreedyMatch c X Y).length = min N M :=
  (naiveGreedyAux_spec _ (min N M) Finset.univ Finset.univ (by simp)).1

/-- All left indices selected by `naiveGreedyMatch` are pairwise distinct. -/
theorem naiveGreedyMatch_nodup_fst {N M : ℕ} {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin M → β) : ((naiveGreedyMatch c X Y).map Prod.fst).Nodup :=
  (naiveGreedyAux_spec _ (min N M) Finset.univ Finset.univ (by simp)).2.2.1

/-- All right indices selected by `naiveGreedyMatch` are pairwise distinct. -/
theorem naiveGreedyMatch_nodup_snd {N M : ℕ} {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin M → β) : ((naiveGreedyMatch c X Y).map Prod.snd).Nodup :=
  (naiveGreedyAux_spec _ (min N M) Finset.univ Finset.univ (by simp)).2.2.2

/-- Rectangular equalized-marginal plan induced by `naiveGreedyMatch` with weight
$\frac{1}{\max\{N, M\}}$. -/
def naiveGreedyEqPotPlan {N M : ℕ} {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin M → β) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ if (i, j) ∈ naiveGreedyMatch c X Y then ((max N M : ℕ) : ℝ)⁻¹ else 0

/-- Definitional unfolding of `naiveGreedyEqPotPlan`. -/
theorem naiveGreedyEqPotPlan_def {N M : ℕ} {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin M → β) :
    naiveGreedyEqPotPlan c X Y = Matrix.of fun i j ↦
      if (i, j) ∈ naiveGreedyMatch c X Y then ((max N M : ℕ) : ℝ)⁻¹ else 0 := by
  unfold naiveGreedyEqPotPlan; rfl

private theorem eq_of_nodup_map_eq {α β : Type*} {L : List α} {f : α → β}
    (hnodup : (L.map f).Nodup) {p q : α} (hp : p ∈ L) (hq : q ∈ L) (h : f p = f q) : p = q := by
  obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hq
  have hmap : (L.map f)[k₁]'(by simpa using hk₁) = (L.map f)[k₂]'(by simpa using hk₂) := by
    simpa using h
  have hidx : k₁ = k₂ := hnodup.getElem_inj_iff.1 hmap
  subst hidx; rfl

private theorem sum_ite_mem_le {α β γ : Type*} [DecidableEq α] [Fintype β] {L : List α}
    {g : α → γ} (hg : (L.map g).Nodup) (p : β → α) (hp : Function.Injective p)
    {k : γ} (hpk : ∀ x, g (p x) = k) (r : ℝ) (hr : 0 ≤ r) :
    (∑ x : β, if p x ∈ L then r else 0) ≤ r := by
  by_cases h : ∃ x₀ : β, p x₀ ∈ L
  · obtain ⟨x₀, hx₀⟩ := h
    rw [Finset.sum_eq_single x₀
      (fun x _ hx ↦ ite_eq_right_iff.2 fun hm ↦ False.elim <| hx <|
        hp <| eq_of_nodup_map_eq hg hm hx₀ ((hpk x).trans (hpk x₀).symm))
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    exact (ite_eq_left_iff.2 fun hm ↦ False.elim (hm hx₀)).le
  · push Not at h
    have hz : ∀ x : β, (if p x ∈ L then r else 0) = 0 := fun x ↦ ite_eq_right_iff.2 (h x).elim
    simp_rw [hz]; simpa using hr

/-- `naiveGreedyEqPotPlan c X Y` is a feasible equalized-marginal partial plan
at $m = \frac{\min\{N, M\}}{\max\{N, M\}}$. -/
theorem isEqPartialTransportPlan_naiveGreedyEqPotPlan {N M : ℕ}
    {α β : Type*} (c : α → β → ℝ) (X : Fin N → α) (Y : Fin M → β) :
    IsEqPartialTransportPlan N M (((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ))
      (naiveGreedyEqPotPlan c X Y) := by
  classical
  let L := naiveGreedyMatch c X Y
  have hn1 : (L.map Prod.fst).Nodup := naiveGreedyMatch_nodup_fst c X Y
  have hn2 : (L.map Prod.snd).Nodup := naiveGreedyMatch_nodup_snd c X Y
  rw [isEqPartialTransportPlan_iff]
  refine ⟨fun i j ↦ ?_, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [naiveGreedyEqPotPlan_def]; dsimp only [Matrix.of_apply]; split_ifs <;> positivity
  · have hsum : (∑ i : Fin N, ∑ j : Fin M, naiveGreedyEqPotPlan c X Y i j) =
        ∑ p : Fin N × Fin M, if p ∈ L then ((max N M : ℕ) : ℝ)⁻¹ else 0 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [naiveGreedyEqPotPlan_def]; rfl
    rw [hsum, ← Finset.sum_filter,
      show Finset.univ.filter (fun p : Fin N × Fin M ↦ p ∈ L) = L.toFinset by ext p; simp,
      Finset.sum_const, List.toFinset_card_of_nodup (hn1.of_map Prod.fst),
      naiveGreedyMatch_length, nsmul_eq_mul, div_eq_mul_inv]
  · simp_rw [naiveGreedyEqPotPlan_def, Matrix.of_apply]
    exact sum_ite_mem_le hn1 (fun j ↦ (i, j)) (fun _ _ h ↦ congrArg Prod.snd h) (fun _ ↦ rfl)
      ((max N M : ℕ) : ℝ)⁻¹ (by positivity)
  · simp_rw [naiveGreedyEqPotPlan_def, Matrix.of_apply]
    exact sum_ite_mem_le hn2 (fun i ↦ (i, j)) (fun _ _ h ↦ congrArg Prod.fst h) (fun _ ↦ rfl)
      ((max N M : ℕ) : ℝ)⁻¹ (by positivity)

/-- For $N, M \ge 1$, `naiveGreedyEqPotPlan c X Y` is a feasible partial transport plan at
$m = \frac{\min\{N, M\}}{\max\{N, M\}}$. -/
theorem isPartialTransportPlan_naiveGreedyEqPotPlan {N M : ℕ} [NeZero N] [NeZero M]
    {α β : Type*} (c : α → β → ℝ) (X : Fin N → α) (Y : Fin M → β) :
    IsPartialTransportPlan N M (((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ))
      (naiveGreedyEqPotPlan c X Y) :=
  isPartialTransportPlan_of_isEqPartialTransportPlan
    (isEqPartialTransportPlan_naiveGreedyEqPotPlan c X Y)

private theorem list_sum_map_mul_left {α : Type*} (a : ℝ) (f : α → ℝ) (l : List α) :
    (l.map fun x ↦ a * f x).sum = a * (l.map f).sum := by
  induction l with | nil => simp | cons x xs ih => simp [ih, mul_add]

private theorem transportCost_naiveGreedyEqPotPlan {N M : ℕ} {α β : Type*}
    (c : α → β → ℝ) (X : Fin N → α) (Y : Fin M → β) :
    transportCost c X Y (naiveGreedyEqPotPlan c X Y) =
      ((max N M : ℕ) : ℝ)⁻¹ * ((naiveGreedyMatch c X Y).map fun p ↦ c (X p.1) (Y p.2)).sum := by
  classical
  let L := naiveGreedyMatch c X Y; rw [transportCost_def]
  have hprod : (∑ i : Fin N, ∑ j : Fin M, c (X i) (Y j) * naiveGreedyEqPotPlan c X Y i j) =
      ∑ p : Fin N × Fin M, if p ∈ L then ((max N M : ℕ) : ℝ)⁻¹ * c (X p.1) (Y p.2) else 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [naiveGreedyEqPotPlan_def]; dsimp only [Matrix.of_apply]; split_ifs <;> ring
  rw [hprod, ← Finset.sum_filter,
    show Finset.univ.filter (fun p : Fin N × Fin M ↦ p ∈ L) = L.toFinset by ext p; simp,
    List.sum_toFinset _ ((naiveGreedyMatch_nodup_fst c X Y).of_map Prod.fst)]
  exact list_sum_map_mul_left ((max N M : ℕ) : ℝ)⁻¹ (fun p : Fin N × Fin M ↦ c (X p.1) (Y p.2)) L

/-- `eqPotCost c m X Y` at $m = \frac{\min\{N, M\}}{\max\{N, M\}}$ is at most
the normalized naive greedy matching cost. -/
theorem eqPotCost_le_naiveGreedy_sum {N M : ℕ} {α β : Type*}
    (c : α → β → ℝ) (X : Fin N → α) (Y : Fin M → β) :
    eqPotCost c (((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ)) X Y ≤
      ((max N M : ℕ) : ℝ)⁻¹ * ((naiveGreedyMatch c X Y).map fun p ↦ c (X p.1) (Y p.2)).sum :=
  (eqPotCost_le_of_isEqPartialTransportPlan c X Y
    (isEqPartialTransportPlan_naiveGreedyEqPotPlan c X Y)).trans_eq
    (transportCost_naiveGreedyEqPotPlan c X Y)

/-- For $N, M \ge 1$ and $m = \frac{\min\{N, M\}}{\max\{N, M\}}$, `potCost c m X Y` is at most the
normalized naive greedy matching cost. -/
theorem potCost_le_naiveGreedy_sum {N M : ℕ} [NeZero N] [NeZero M] {α β : Type*}
    (c : α → β → ℝ) (X : Fin N → α) (Y : Fin M → β) :
    potCost c (((min N M : ℕ) : ℝ) / ((max N M : ℕ) : ℝ)) X Y ≤
      ((max N M : ℕ) : ℝ)⁻¹ * ((naiveGreedyMatch c X Y).map fun p ↦ c (X p.1) (Y p.2)).sum :=
  (potCost_le_of_isPartialTransportPlan c X Y
    (isPartialTransportPlan_naiveGreedyEqPotPlan c X Y)).trans_eq
    (transportCost_naiveGreedyEqPotPlan c X Y)

/-- Total normalized cost $\frac{1}{N} \sum_{(i, j) \in L} c(X_i, Y_j)$ of `naiveGreedyMatch`. -/
def naiveGreedyMatchCost {N : ℕ} {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin N → β) : ℝ :=
  (N : ℝ)⁻¹ * ((naiveGreedyMatch c X Y).map fun p ↦ c (X p.1) (Y p.2)).sum

/-- Definitional unfolding of `naiveGreedyMatchCost`. -/
theorem naiveGreedyMatchCost_def {N : ℕ} {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin N → β) :
    naiveGreedyMatchCost c X Y =
      (N : ℝ)⁻¹ * ((naiveGreedyMatch c X Y).map fun p ↦ c (X p.1) (Y p.2)).sum := by
  unfold naiveGreedyMatchCost; rfl

/-- For $N = M \ge 1$, `otCost c X Y` never exceeds `naiveGreedyMatchCost c X Y`. -/
theorem otCost_le_naiveGreedyMatchCost {N : ℕ} [NeZero N] {α β : Type*} (c : α → β → ℝ)
    (X : Fin N → α) (Y : Fin N → β) : otCost c X Y ≤ naiveGreedyMatchCost c X Y := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [← eqPotCost_one_eq_otCost, naiveGreedyMatchCost_def]
  simpa [div_self hN] using eqPotCost_le_naiveGreedy_sum c X Y

/-! ### 3. Evaluation Criteria (Section 4.2) -/

section Mismatch

variable {N M : ℕ} (isMatch : Fin N → Fin M → Prop)
  [DecidablePred (fun p : Fin N × Fin M ↦ isMatch p.1 p.2)]
  (matchesList : List (Fin N × Fin M))

/-- Number of mismatched pairs in `matchesList` relative to `isMatch`. -/
def mismatchCount : ℕ := (matchesList.filter (fun p ↦ ¬ isMatch p.1 p.2)).length

/-- Definitional unfolding of `mismatchCount`. -/
theorem mismatchCount_def :
    mismatchCount isMatch matchesList =
      (matchesList.filter (fun p ↦ ¬ isMatch p.1 p.2)).length := by unfold mismatchCount; rfl

/-- Pointwise or objectwise mismatch rate $\frac{\#\text{incorrect matches}}{\min\{N, M\}}$. -/
def mismatchRate : ℝ := (mismatchCount isMatch matchesList : ℝ) / ((min N M : ℕ) : ℝ)

/-- Definitional unfolding of `mismatchRate`. -/
theorem mismatchRate_def :
    mismatchRate isMatch matchesList =
      (mismatchCount isMatch matchesList : ℝ) / ((min N M : ℕ) : ℝ) := by unfold mismatchRate; rfl

/-- `mismatchRate` is always nonnegative. -/
theorem mismatchRate_nonneg : 0 ≤ mismatchRate isMatch matchesList := by
  unfold mismatchRate; positivity

/-- When `matchesList` has length $\min\{N, M\}$, `mismatchRate` lies in `[0, 1]`. -/
theorem mismatchRate_le_one (hlen : matchesList.length = min N M) :
    mismatchRate isMatch matchesList ≤ 1 := by
  unfold mismatchRate mismatchCount
  by_cases h0 : min N M = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.2 ((List.length_filter_le _ _).trans hlen.le)

end Mismatch

/-- When $\min\{N, M\} \ge 1$, `mismatchRate = 0` iff every pair in `matchesList` matches. -/
theorem mismatchRate_eq_zero_iff {N M : ℕ} [NeZero N] [NeZero M] (isMatch : Fin N → Fin M → Prop)
    [DecidablePred (fun p : Fin N × Fin M ↦ isMatch p.1 p.2)] (matchesList : List (Fin N × Fin M)) :
    mismatchRate isMatch matchesList = 0 ↔ ∀ p ∈ matchesList, isMatch p.1 p.2 := by
  have hpos : (0 : ℝ) < ((min N M : ℕ) : ℝ) := Nat.cast_pos.2 (lt_min (NeZero.pos N) (NeZero.pos M))
  unfold mismatchRate mismatchCount; rw [div_eq_zero_iff]
  simp only [Nat.cast_eq_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff,
    decide_eq_true_eq, not_not, hpos.ne', or_false]

/-- **Squared 2-Wasserstein 3D point-cloud evaluation**: for
$N \ge 1$ and $W, \widehat{W} \in (\mathbb{R}^3)^N$, $\mathrm{OT}_{\|\cdot - \cdot\|^2}(W,
\widehat{W})$ equals $W_2(\mu_W, \mu_{\widehat{W}})^2$. -/
theorem otCost_sq_dist_eq_wassersteinEDist_sq {N : ℕ} [NeZero N]
    (W W_hat : Fin N → EuclideanSpace ℝ (Fin 3)) :
    otCost (fun u v : EuclideanSpace ℝ (Fin 3) ↦ dist u v ^ 2) W W_hat =
      (TauCeti.wassersteinEDist 2
        (empiricalPointMeasure W) (empiricalPointMeasure W_hat)).toReal ^ 2 := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  rw [empiricalPointMeasure_eq_empiricalMeasureOfFintype,
    empiricalPointMeasure_eq_empiricalMeasureOfFintype]
  obtain ⟨σ₀, _, hσ₀eq⟩ :=
    exists_perm_otCost_eq (fun u v : EuclideanSpace ℝ (Fin 3) ↦ dist u v ^ 2) W W_hat
  have hW2 := MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq W W_hat
  have hofReal : ∀ σ : Equiv.Perm (Fin N),
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (W i) (W_hat (σ i)) ^ 2) =
        (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (W i) (W_hat (σ i)) ^ 2 := fun σ ↦ by
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hNpos.le), ENNReal.ofReal_inv_of_pos hNpos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ sq_nonneg _)]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
      rw [edist_dist, ENNReal.ofReal_pow dist_nonneg 2])
  have hinf_eq :
      (⨅ σ : Equiv.Perm (Fin N), (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (W i) (W_hat (σ i)) ^ 2) =
        ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (W i) (W_hat (σ₀ i)) ^ 2) :=
    le_antisymm ((iInf_le _ σ₀).trans_eq (hofReal σ₀).symm) (le_iInf fun σ ↦
      (ENNReal.ofReal_le_ofReal (by
        rw [← hσ₀eq, ← transportCost_permTransportPlan (fun u v ↦ dist u v ^ 2)]
        exact otCost_le_of_isTransportPlan _ W W_hat
          (isTransportPlan_permTransportPlan σ))).trans_eq (hofReal σ))
  rw [hσ₀eq]
  have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, dist (W i) (W_hat (σ₀ i)) ^ 2 :=
    mul_nonneg (inv_nonneg.2 hNpos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have htoReal := congrArg ENNReal.toReal (hW2.trans hinf_eq)
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal hnn, eq_comm] at htoReal

end Papers.arxiv_2601_12423
