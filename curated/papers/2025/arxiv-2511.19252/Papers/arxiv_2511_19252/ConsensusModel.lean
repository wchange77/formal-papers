module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, "Exponential
   Consensus through Z-Control in High-Order Multi-Agent Systems", arXiv:2511.19252 (v1),
   https://arxiv.org/abs/2511.19252v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# High-Order Multi-Agent Consensus Models and Direct Z-Control

Under standard Lean axioms, general `(k + 1)`-th order continuous-time multi-agent consensus
dynamics over a finite agent index type `ι` and a real normed state space `E` (including
`EuclideanSpace ℝ (Fin d)`), under weight-balanced state-dependent interaction matrices, together
with direct and indirect control formulations and exponential stabilization via direct Z-control.

## Indexing convention for system order

For `k : ℕ`, state trajectories have type `Fin (k + 1) → ℝ → ι → E` representing a multi-agent
system of differential order `k + 1 ≥ 1`:
- `x 0` is the base state (`x^{(1)}`, e.g. opinion or position),
- `x l` (`l : Fin (k + 1)`) is the `(l + 1)`-th observable state `x^{(l+1)}`,
- `x (Fin.last k)` is the highest-order observable state (`x^{(k+1)}`).

In particular, `k = 0` models first-order systems, `k = 1` models second-order systems, and
`k = 2` models third-order systems without natural-number subtraction edge cases.

## Main declarations

- `agentMean`, `agentMean_const`, `sum_sub_agentMean_eq_zero`, `hasDerivAt_agentMean`
- `sum_interaction_eq_zero_of_isWeightBalanced`,
  `isWeightBalanced_iff_neg_outLaplacian_row_col_sum`
- `IsKthOrderConsensusSol`, `hasDerivAt_agentMean_top_eq_zero`, `agentMean_top_eq_initial`
- `AchievesTopConsensus`, `consensusParam`, `consensusParam_nonneg`, `consensusParam_eq_zero_iff`,
  `achievesTopConsensus_iff_tendsto_consensusParam`
- `topConsensusError`, `IsDirectControlledSol`, `hasDerivAt_agentMean_directControlled`,
  `agentMean_preserved_iff_sum_control_eq_zero`
- `directZControl`, `sum_directZControl_eq_zero`, `agentMean_top_eq_initial_of_directZControl`,
  `hasDerivAt_topConsensusError_of_directZControl`,
  `topConsensusError_eq_exp_smul_of_directZControl`,
  `consensusParam_eq_exp_mul_initial_of_directZControl`,
  `achievesTopConsensus_of_directZControl`,
  `directZControl_preserves_mean_and_exponential_consensus`
- `IsIndirectControlledSol`, `agentMean_top_eq_initial_of_isIndirectControlledSol`
- `directZTrajectory`, `isDirectControlledSol_directZTrajectory`,
  `kthOrderConsensus_fin3_euclidean2_witness`, `directZControl_fin3_euclidean2_witness`,
  `indirectControl_nonzero_sum_preserves_mean_witness`

## Source correspondence

Corresponds to `arXiv:2511.19252v1`, Section 2 and Section 3.1:
- Section 2, Equation `(2.1)` (`\eqref{k-order_system}`) and weight-balanced Laplacian discussion
  (p. 3): `IsKthOrderConsensusSol`, `sum_interaction_eq_zero_of_isWeightBalanced`,
  `sum_neg_outLaplacian_smul_sub_eq`, `isWeightBalanced_iff_neg_outLaplacian_row_col_sum`.
- Section 2.1, Lemma 1 (invariance of the average under weight-balanced interactions):
  `hasDerivAt_agentMean_top_eq_zero`, `agentMean_top_eq_initial`.
- Section 2.1, Equation `(2.2)` (`\eqref{eq:consensus}`) and consensus equivalence:
  `AchievesTopConsensus`, `consensusParam`, `achievesTopConsensus_iff_tendsto_consensusParam`.
- Section 3.1, Equations `(3.1)`–`(3.2)` (`\eqref{errore}`, `\eqref{eq:ultima}`) and Theorem 1:
  `topConsensusError`, `IsDirectControlledSol`,
  `hasDerivAt_agentMean_directControlled`, `agentMean_preserved_iff_sum_control_eq_zero`.
- Section 3.1, Equation `(3.3)` (`\eqref{eq:direct-control}`) and Theorem 2:
  `directZControl`, `sum_directZControl_eq_zero`, `agentMean_top_eq_initial_of_directZControl`,
  `hasDerivAt_topConsensusError_of_directZControl`,
  `topConsensusError_eq_exp_smul_of_directZControl`,
  `consensusParam_eq_exp_mul_initial_of_directZControl`,
  `tendsto_consensusParam_of_directZControl`, `achievesTopConsensus_of_directZControl`,
  `directZControl_preserves_mean_and_exponential_consensus`.
- Section 3.1, Equation `(3.4)` (`\eqref{eq:indirect-kr}`) and Remark 1:
  `IsIndirectControlledSol`, `hasDerivAt_agentMean_top_eq_zero_of_isIndirectControlledSol`,
  `agentMean_top_eq_initial_of_isIndirectControlledSol`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_19252

open scoped Matrix

/-! ### 1. Population Average, Weight-Balanced Sums, and Laplacian Row/Column Sums -/

section AgentMeanAlgebra

variable {ι E : Type*} [Fintype ι]

section AddCommMonoid

variable [AddCommMonoid E] [Module ℝ E]

/-- Arithmetic population mean `(card ι)⁻¹ • ∑ i, x i` of an `ι`-indexed configuration `x`
(`0` when `ι` is empty). -/
noncomputable def agentMean (x : ι → E) : E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, x i

theorem agentMean_def (x : ι → E) :
    agentMean x = (Fintype.card ι : ℝ)⁻¹ • ∑ i, x i := rfl

@[simp, grind =]
theorem agentMean_zero : agentMean (0 : ι → E) = 0 := by
  simp [agentMean_def]

/-- On a nonempty finite index type, the arithmetic mean of a constant configuration `fun _ ↦ c`
is `c`. -/
@[simp]
theorem agentMean_const [Nonempty ι] (c : E) :
    agentMean (fun _ : ι ↦ c) = c := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [agentMean_def, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Multiplying `agentMean x` by `card ι` recovers the population sum `∑ i, x i` when `ι` is
nonempty. -/
theorem card_smul_agentMean [Nonempty ι] (x : ι → E) :
    (Fintype.card ι : ℝ) • agentMean x = ∑ i, x i := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [agentMean_def, smul_smul, mul_inv_cancel₀ hne, one_smul]

theorem agentMean_add (x y : ι → E) :
    agentMean (fun i ↦ x i + y i) = agentMean x + agentMean y := by
  rw [agentMean_def, agentMean_def, agentMean_def, Finset.sum_add_distrib, smul_add]

theorem agentMean_smul (c : ℝ) (x : ι → E) :
    agentMean (fun i ↦ c • x i) = c • agentMean x := by
  rw [agentMean_def, agentMean_def, ← Finset.smul_sum, smul_comm]

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup E] [Module ℝ E]

theorem agentMean_neg (x : ι → E) :
    agentMean (fun i ↦ -x i) = -agentMean x := by
  rw [agentMean_def, agentMean_def, Finset.sum_neg_distrib, smul_neg]

theorem agentMean_sub (x y : ι → E) :
    agentMean (fun i ↦ x i - y i) = agentMean x - agentMean y := by
  rw [agentMean_def, agentMean_def, agentMean_def, Finset.sum_sub_distrib, smul_sub]

/-- Deviations `x i - agentMean x` from the population mean have zero total sum on any nonempty
finite agent set. -/
theorem sum_sub_agentMean_eq_zero [Nonempty ι] (x : ι → E) :
    ∑ i, (x i - agentMean x) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    card_smul_agentMean, sub_self]

/-- Double-sum cancellation for weight-balanced interaction matrices:
`∑ i, ∑ j, A i j • (w j - w i) = 0` whenever `A.IsWeightBalanced`. -/
theorem sum_interaction_eq_zero_of_isWeightBalanced {A : Matrix ι ι ℝ}
    (hbal : A.IsWeightBalanced) (w : ι → E) :
    ∑ i, ∑ j, A i j • (w j - w i) = 0 := by
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  have hleft : ∑ i, ∑ j, A i j • w j = ∑ j, A.inWeight j • w j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, Matrix.inWeight_def]
  have hright : ∑ i, ∑ j, A i j • w i = ∑ i, A.outWeight i • w i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul, Matrix.outWeight_def]
  rw [hleft, hright]
  have heq : ∑ j, A.inWeight j • w j = ∑ i, A.outWeight i • w i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hbal.outWeight_eq_inWeight i]
  rw [heq, sub_self]

/-- The population mean of a weight-balanced pairwise difference sum vanishes. -/
theorem agentMean_interaction_eq_zero_of_isWeightBalanced {A : Matrix ι ι ℝ}
    (hbal : A.IsWeightBalanced) (w : ι → E) :
    agentMean (fun i ↦ ∑ j, A i j • (w j - w i)) = 0 := by
  rw [agentMean_def, sum_interaction_eq_zero_of_isWeightBalanced hbal, smul_zero]

/-- First-order consensus error `w t i - agentMean (w 0)` relative to the initial population
mean. -/
noncomputable def topConsensusError (w : ℝ → ι → E) (t : ℝ) (i : ι) : E :=
  w t i - agentMean (w 0)

theorem topConsensusError_def (w : ℝ → ι → E) (t : ℝ) (i : ι) :
    topConsensusError w t i = w t i - agentMean (w 0) := rfl

@[simp, grind =]
theorem topConsensusError_apply (w : ℝ → ι → E) (t : ℝ) (i : ι) :
    topConsensusError w t i = w t i - agentMean (w 0) := rfl

/-- Direct Z-control feedback law `-lam • (w i - agentMean w) - ∑ j, A i j • (w j - w i)`
canceling the open-loop interaction sum and imposing linear decay toward `agentMean w`. -/
noncomputable def directZControl (lam : ℝ) (A : Matrix ι ι ℝ) (w : ι → E) (i : ι) : E :=
  -lam • (w i - agentMean w) - ∑ j, A i j • (w j - w i)

theorem directZControl_def (lam : ℝ) (A : Matrix ι ι ℝ) (w : ι → E) (i : ι) :
    directZControl lam A w i = -lam • (w i - agentMean w) - ∑ j, A i j • (w j - w i) := rfl

@[simp, grind =]
theorem directZControl_apply (lam : ℝ) (A : Matrix ι ι ℝ) (w : ι → E) (i : ι) :
    directZControl lam A w i = -lam • (w i - agentMean w) - ∑ j, A i j • (w j - w i) := rfl

/-- Adding `directZControl lam A w i` to the open-loop consensus interaction sum yields
`-lam • (w i - agentMean w)`. -/
theorem interaction_add_directZControl (lam : ℝ) (A : Matrix ι ι ℝ) (w : ι → E) (i : ι) :
    (∑ j, A i j • (w j - w i)) + directZControl lam A w i = -lam • (w i - agentMean w) := by
  rw [directZControl_apply]
  abel

/-- On a nonempty finite agent set with a weight-balanced interaction matrix `A`, the direct
Z-control inputs have zero total sum across agents. -/
theorem sum_directZControl_eq_zero [Nonempty ι] (lam : ℝ) {A : Matrix ι ι ℝ}
    (hbal : A.IsWeightBalanced) (w : ι → E) :
    ∑ i, directZControl lam A w i = 0 := by
  simp_rw [directZControl_apply, Finset.sum_sub_distrib, neg_smul, Finset.sum_neg_distrib,
    ← Finset.smul_sum, sum_sub_agentMean_eq_zero, smul_zero, neg_zero,
    sum_interaction_eq_zero_of_isWeightBalanced hbal, sub_zero]

end AddCommGroup

end AgentMeanAlgebra

section LaplacianBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Off-diagonal entries of `-A.outLaplacian` coincide with the interaction weights `A i j`. -/
theorem neg_outLaplacian_apply_of_ne (A : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    (-A.outLaplacian) i j = A i j := by
  rw [Matrix.neg_apply, Matrix.outLaplacian_apply_of_ne A hij, neg_neg]

/-- Diagonal entries of `-A.outLaplacian` equal `-∑ j ∈ Finset.univ.erase i, A i j`. -/
theorem neg_outLaplacian_diag (A : Matrix ι ι ℝ) (i : ι) :
    (-A.outLaplacian) i i = -∑ j ∈ Finset.univ.erase i, A i j := by
  have herase : A i i + ∑ j ∈ Finset.univ.erase i, A i j = A.outWeight i := by
    rw [Matrix.outWeight_def]
    exact Finset.add_sum_erase Finset.univ (fun j ↦ A i j) (Finset.mem_univ i)
  rw [Matrix.neg_apply, Matrix.outLaplacian_diag]
  linarith

/-- Replacing `A` by the negative out-Laplacian `-A.outLaplacian` leaves the pairwise consensus
interaction sum unchanged because self-interaction terms `w i - w i` vanish. -/
theorem sum_neg_outLaplacian_smul_sub_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Matrix ι ι ℝ) (w : ι → E) (i : ι) :
    ∑ j, (-A.outLaplacian) i j • (w j - w i) = ∑ j, A i j • (w j - w i) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [neg_outLaplacian_apply_of_ne A hij]

/-- A matrix `A` is weight-balanced if and only if its consensus Laplacian `-A.outLaplacian`
simultaneously has zero row sums and zero column sums. -/
theorem isWeightBalanced_iff_neg_outLaplacian_row_col_sum (A : Matrix ι ι ℝ) :
    A.IsWeightBalanced ↔
      (-A.outLaplacian) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 ∧
        (fun _ ↦ (1 : ℝ)) ᵥ* (-A.outLaplacian) = 0 := by
  have hrow : (-A.outLaplacian) *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    rw [Matrix.neg_mulVec, Matrix.outLaplacian_mulVec_const, neg_zero]
  rw [hrow, eq_self, true_and, Matrix.vecMul_neg, neg_eq_zero,
    Matrix.isWeightBalanced_iff_vecMul_one_outLaplacian]

end LaplacianBridge

/-! ### 2. Uncontrolled `(k + 1)`-th Order Consensus Dynamics and Consensus Parameter -/

section ConsensusDynamics

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiating the population mean `t ↦ agentMean (w t)` commutes with `HasDerivAt`. -/
theorem hasDerivAt_agentMean {w : ℝ → ι → E} {v : ι → E} {t : ℝ}
    (hw : ∀ i, HasDerivAt (fun s ↦ w s i) (v i) t) :
    HasDerivAt (fun s ↦ agentMean (w s)) (agentMean v) t := by
  have hsum : ∀ s : Finset ι,
      HasDerivAt (fun r ↦ ∑ i ∈ s, w r i) (∑ i ∈ s, v i) t := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hasDerivAt_const t (0 : E)
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hw a).fun_add ih
  simp only [agentMean_def]
  exact (hsum Finset.univ).const_smul (Fintype.card ι : ℝ)⁻¹

private lemma eq_of_forall_hasDerivAt_zero (f : ℝ → E)
    (hf : ∀ s : ℝ, HasDerivAt f 0 s) (t₁ t₂ : ℝ) : f t₁ = f t₂ :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t₁ t₂

/-- Trajectory predicate for the uncontrolled `(k + 1)`-th order multi-agent consensus system:
lower states form a derivative chain `d/dt (x l.castSucc t i) = x l.succ t i`, and the top state
`x (Fin.last k)` evolves by pairwise weighted differences with state-dependent matrix `A (x 0 t)`.
-/
def IsKthOrderConsensusSol {k : ℕ} (A : (ι → E) → Matrix ι ι ℝ)
    (x : Fin (k + 1) → ℝ → ι → E) : Prop :=
  (∀ (l : Fin k) (t : ℝ) (i : ι), HasDerivAt (fun s ↦ x l.castSucc s i) (x l.succ t i) t) ∧
    ∀ (t : ℝ) (i : ι),
      HasDerivAt (fun s ↦ x (Fin.last k) s i)
        (∑ j, A (x 0 t) i j • (x (Fin.last k) t j - x (Fin.last k) t i)) t

theorem isKthOrderConsensusSol_def {k : ℕ} (A : (ι → E) → Matrix ι ι ℝ)
    (x : Fin (k + 1) → ℝ → ι → E) :
    IsKthOrderConsensusSol A x ↔
      (∀ (l : Fin k) (t : ℝ) (i : ι), HasDerivAt (fun s ↦ x l.castSucc s i) (x l.succ t i) t) ∧
        ∀ (t : ℝ) (i : ι),
          HasDerivAt (fun s ↦ x (Fin.last k) s i)
            (∑ j, A (x 0 t) i j • (x (Fin.last k) t j - x (Fin.last k) t i)) t := Iff.rfl

@[grind =]
theorem isKthOrderConsensusSol_iff {k : ℕ} {A : (ι → E) → Matrix ι ι ℝ}
    {x : Fin (k + 1) → ℝ → ι → E} :
    IsKthOrderConsensusSol A x ↔
      (∀ (l : Fin k) (t : ℝ) (i : ι), HasDerivAt (fun s ↦ x l.castSucc s i) (x l.succ t i) t) ∧
        ∀ (t : ℝ) (i : ι),
          HasDerivAt (fun s ↦ x (Fin.last k) s i)
            (∑ j, A (x 0 t) i j • (x (Fin.last k) t j - x (Fin.last k) t i)) t := Iff.rfl

/-- Under weight-balanced interactions at every time `t`, the time derivative of the top-level
population mean `agentMean (x (Fin.last k) t)` vanishes identically. -/
theorem hasDerivAt_agentMean_top_eq_zero {k : ℕ} {A : (ι → E) → Matrix ι ι ℝ}
    {x : Fin (k + 1) → ℝ → ι → E} (hx : IsKthOrderConsensusSol A x)
    (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced) (t : ℝ) :
    HasDerivAt (fun s ↦ agentMean (x (Fin.last k) s)) 0 t := by
  simpa [agentMean_interaction_eq_zero_of_isWeightBalanced (hbal t)] using
    hasDerivAt_agentMean (hx.2 t)

/-- Invariance of the highest-order population average along solutions of the uncontrolled
`(k + 1)`-th order consensus system with weight-balanced interaction matrices. -/
theorem agentMean_top_eq_initial {k : ℕ} {A : (ι → E) → Matrix ι ι ℝ}
    {x : Fin (k + 1) → ℝ → ι → E} (hx : IsKthOrderConsensusSol A x)
    (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced) (t : ℝ) :
    agentMean (x (Fin.last k) t) = agentMean (x (Fin.last k) 0) :=
  eq_of_forall_hasDerivAt_zero (fun s ↦ agentMean (x (Fin.last k) s))
    (hasDerivAt_agentMean_top_eq_zero hx hbal) t 0

/-- Asymptotic consensus predicate: every agent's deviation `‖w t i - agentMean (w t)‖` from the
instantaneous population mean converges to `0` as `t → +∞`. -/
def AchievesTopConsensus (w : ℝ → ι → E) : Prop :=
  ∀ i : ι, Filter.Tendsto (fun t ↦ ‖w t i - agentMean (w t)‖) Filter.atTop (nhds 0)

theorem achievesTopConsensus_def (w : ℝ → ι → E) :
    AchievesTopConsensus w ↔
      ∀ i : ι, Filter.Tendsto (fun t ↦ ‖w t i - agentMean (w t)‖) Filter.atTop (nhds 0) :=
  Iff.rfl

@[grind =]
theorem achievesTopConsensus_iff {w : ℝ → ι → E} :
    AchievesTopConsensus w ↔
      ∀ i : ι, Filter.Tendsto (fun t ↦ ‖w t i - agentMean (w t)‖) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Normalized mean-square consensus parameter
`(card ι)⁻¹ ^ 2 * ∑ i, ‖w i - agentMean w‖ ^ 2` quantifying deviation from consensus. -/
noncomputable def consensusParam (w : ι → E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ i, ‖w i - agentMean w‖ ^ 2

theorem consensusParam_def (w : ι → E) :
    consensusParam w = (Fintype.card ι : ℝ)⁻¹ ^ 2 * ∑ i, ‖w i - agentMean w‖ ^ 2 := rfl

@[simp]
theorem consensusParam_const [Nonempty ι] (c : E) :
    consensusParam (fun _ : ι ↦ c) = 0 := by
  simp [consensusParam_def]

/-- The consensus parameter `consensusParam w` is always nonnegative. -/
theorem consensusParam_nonneg (w : ι → E) : 0 ≤ consensusParam w := by
  rw [consensusParam_def]
  positivity

/-- Each agent's squared norm deviation `‖w i - agentMean w‖ ^ 2` is bounded above by
`(card ι) ^ 2 * consensusParam w` on a nonempty finite agent set. -/
theorem norm_sub_agentMean_sq_le_card_sq_mul_consensusParam [Nonempty ι]
    (w : ι → E) (i : ι) :
    ‖w i - agentMean w‖ ^ 2 ≤ (Fintype.card ι : ℝ) ^ 2 * consensusParam w := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcancel : (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι : ℝ)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hne, one_pow]
  rw [consensusParam_def, ← mul_assoc, hcancel, one_mul]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖w j - agentMean w‖) (Finset.mem_univ i)

/-- On a nonempty finite agent set, `consensusParam w = 0` if and only if every agent state equals
the population mean `agentMean w`. -/
theorem consensusParam_eq_zero_iff [Nonempty ι] (w : ι → E) :
    consensusParam w = 0 ↔ ∀ i : ι, w i = agentMean w := by
  have hpos : 0 < (Fintype.card ι : ℝ)⁻¹ ^ 2 := by
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  rw [consensusParam_def, mul_eq_zero, or_iff_right hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  exact forall_congr' fun i ↦ by
    simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t ↦ ∑ a ∈ s, f a t) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa using h1.add h2

/-- On a nonempty finite agent set, `AchievesTopConsensus w` holds if and only if the scalar
consensus parameter `t ↦ consensusParam (w t)` converges to `0` as `t → +∞`. -/
theorem achievesTopConsensus_iff_tendsto_consensusParam [Nonempty ι] (w : ℝ → ι → E) :
    AchievesTopConsensus w ↔
      Filter.Tendsto (fun t ↦ consensusParam (w t)) Filter.atTop (nhds 0) := by
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · have hsum : Filter.Tendsto (fun t ↦ ∑ i : ι, ‖w t i - agentMean (w t)‖ ^ 2)
        Filter.atTop (nhds 0) :=
      tendsto_finset_sum_zero Finset.univ fun i _ ↦ by simpa using (h i).pow 2
    have hmul := hsum.const_mul ((Fintype.card ι : ℝ)⁻¹ ^ 2)
    rw [mul_zero] at hmul
    simpa only [consensusParam_def] using hmul
  · have hmul : Filter.Tendsto (fun t ↦ (Fintype.card ι : ℝ) ^ 2 * consensusParam (w t))
        Filter.atTop (nhds 0) := by
      have hm := h.const_mul ((Fintype.card ι : ℝ) ^ 2)
      rwa [mul_zero] at hm
    have hupper : Filter.Tendsto
        (fun t ↦ Real.sqrt ((Fintype.card ι : ℝ) ^ 2 * consensusParam (w t)))
        Filter.atTop (nhds 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp hmul
      rwa [Real.sqrt_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun t ↦ norm_nonneg _) fun t ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg (w t i - agentMean (w t)))]
    exact Real.sqrt_le_sqrt (norm_sub_agentMean_sq_le_card_sq_mul_consensusParam (w t) i)

/-! ### 3. Direct Control, Zero-Sum Criterion, and Direct Z-Control Exponential Consensus -/

/-- Trajectory predicate for the directly controlled `(k + 1)`-th order multi-agent system, in
which the control input `u : ℝ → ι → E` enters additively at the top level `x (Fin.last k)`. -/
def IsDirectControlledSol {k : ℕ} (A : (ι → E) → Matrix ι ι ℝ) (u : ℝ → ι → E)
    (x : Fin (k + 1) → ℝ → ι → E) : Prop :=
  (∀ (l : Fin k) (t : ℝ) (i : ι), HasDerivAt (fun s ↦ x l.castSucc s i) (x l.succ t i) t) ∧
    ∀ (t : ℝ) (i : ι),
      HasDerivAt (fun s ↦ x (Fin.last k) s i)
        ((∑ j, A (x 0 t) i j • (x (Fin.last k) t j - x (Fin.last k) t i)) + u t i) t

theorem isDirectControlledSol_def {k : ℕ} (A : (ι → E) → Matrix ι ι ℝ) (u : ℝ → ι → E)
    (x : Fin (k + 1) → ℝ → ι → E) :
    IsDirectControlledSol A u x ↔
      (∀ (l : Fin k) (t : ℝ) (i : ι), HasDerivAt (fun s ↦ x l.castSucc s i) (x l.succ t i) t) ∧
        ∀ (t : ℝ) (i : ι),
          HasDerivAt (fun s ↦ x (Fin.last k) s i)
            ((∑ j, A (x 0 t) i j • (x (Fin.last k) t j - x (Fin.last k) t i)) + u t i) t :=
  Iff.rfl

@[grind =]
theorem isDirectControlledSol_iff {k : ℕ} {A : (ι → E) → Matrix ι ι ℝ} {u : ℝ → ι → E}
    {x : Fin (k + 1) → ℝ → ι → E} :
    IsDirectControlledSol A u x ↔
      (∀ (l : Fin k) (t : ℝ) (i : ι), HasDerivAt (fun s ↦ x l.castSucc s i) (x l.succ t i) t) ∧
        ∀ (t : ℝ) (i : ι),
          HasDerivAt (fun s ↦ x (Fin.last k) s i)
            ((∑ j, A (x 0 t) i j • (x (Fin.last k) t j - x (Fin.last k) t i)) + u t i) t :=
  Iff.rfl

@[simp]
theorem isDirectControlledSol_zero_iff {k : ℕ} (A : (ι → E) → Matrix ι ι ℝ)
    (x : Fin (k + 1) → ℝ → ι → E) :
    IsDirectControlledSol A 0 x ↔ IsKthOrderConsensusSol A x := by
  simp [isDirectControlledSol_iff, isKthOrderConsensusSol_iff]

/-- Under weight-balanced interactions, the time derivative of the top-level population mean along
any directly controlled trajectory equals the instantaneous control mean `agentMean (u t)`. -/
theorem hasDerivAt_agentMean_directControlled {k : ℕ} {A : (ι → E) → Matrix ι ι ℝ}
    {u : ℝ → ι → E} {x : Fin (k + 1) → ℝ → ι → E}
    (hx : IsDirectControlledSol A u x) (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced) (t : ℝ) :
    HasDerivAt (fun s ↦ agentMean (x (Fin.last k) s)) (agentMean (u t)) t := by
  have hmean := hasDerivAt_agentMean (hx.2 t)
  rwa [agentMean_add, agentMean_interaction_eq_zero_of_isWeightBalanced (hbal t), zero_add]
    at hmean

/-- On a nonempty finite agent set with weight-balanced interaction matrices, a direct control input
`u` preserves the highest-order population mean for all `t : ℝ` if and only if `u` is zero-sum
(`∑ i, u t i = 0`) at all times `t : ℝ`. -/
theorem agentMean_preserved_iff_sum_control_eq_zero [Nonempty ι] {k : ℕ}
    {A : (ι → E) → Matrix ι ι ℝ} {u : ℝ → ι → E} {x : Fin (k + 1) → ℝ → ι → E}
    (hx : IsDirectControlledSol A u x) (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced) :
    (∀ t : ℝ, agentMean (x (Fin.last k) t) = agentMean (x (Fin.last k) 0)) ↔
      ∀ t : ℝ, ∑ i, u t i = 0 := by
  refine ⟨fun hconst t ↦ ?_, fun hsum t ↦ ?_⟩
  · have hderiv_zero : HasDerivAt (fun s ↦ agentMean (x (Fin.last k) s)) 0 t := by
      rw [funext hconst]
      exact hasDerivAt_const t (agentMean (x (Fin.last k) 0))
    have hu_mean : agentMean (u t) = 0 :=
      (hasDerivAt_agentMean_directControlled hx hbal t).unique hderiv_zero
    rw [← card_smul_agentMean (u t), hu_mean, smul_zero]
  · refine eq_of_forall_hasDerivAt_zero (fun s ↦ agentMean (x (Fin.last k) s)) (fun s ↦ ?_) t 0
    have hu_mean : agentMean (u s) = 0 := by rw [agentMean_def, hsum s, smul_zero]
    simpa [hu_mean] using hasDerivAt_agentMean_directControlled hx hbal s

/-- Under direct Z-control with weight-balanced interactions on a nonempty finite agent set, the
highest-order population mean `agentMean (x (Fin.last k) t)` is conserved for all `t : ℝ`. -/
theorem agentMean_top_eq_initial_of_directZControl [Nonempty ι] {k : ℕ} {lam : ℝ}
    {A : (ι → E) → Matrix ι ι ℝ} {x : Fin (k + 1) → ℝ → ι → E}
    (hx : IsDirectControlledSol A
      (fun t ↦ directZControl lam (A (x 0 t)) (x (Fin.last k) t)) x)
    (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced) (t : ℝ) :
    agentMean (x (Fin.last k) t) = agentMean (x (Fin.last k) 0) :=
  (agentMean_preserved_iff_sum_control_eq_zero hx hbal).mpr
    (fun s ↦ sum_directZControl_eq_zero lam (hbal s) (x (Fin.last k) s)) t

/-- Under direct Z-control with weight-balanced interactions on a nonempty finite agent set, each
agent's consensus error `topConsensusError (x (Fin.last k)) t i` satisfies the linear Z-design
differential equation `d/dt e_i = -lam • e_i`. -/
theorem hasDerivAt_topConsensusError_of_directZControl [Nonempty ι] {k : ℕ} {lam : ℝ}
    {A : (ι → E) → Matrix ι ι ℝ} {x : Fin (k + 1) → ℝ → ι → E}
    (hx : IsDirectControlledSol A
      (fun t ↦ directZControl lam (A (x 0 t)) (x (Fin.last k) t)) x)
    (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced) (t : ℝ) (i : ι) :
    HasDerivAt (fun s ↦ topConsensusError (x (Fin.last k)) s i)
      (-lam • topConsensusError (x (Fin.last k)) t i) t := by
  have hmean := agentMean_top_eq_initial_of_directZControl hx hbal t
  have hsub := (hx.2 t i).sub_const (agentMean (x (Fin.last k) 0))
  simpa only [topConsensusError_apply, interaction_add_directZControl, hmean] using hsub

private lemma eq_exp_neg_mul_smul_of_hasDerivAt {lam : ℝ} {e : ℝ → E}
    (he : ∀ s : ℝ, HasDerivAt e (-lam • e s) s) (t : ℝ) :
    e t = Real.exp (-lam * t) • e 0 := by
  have hg : ∀ s : ℝ, HasDerivAt (fun r ↦ Real.exp (lam * r) • e r) 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (lam * r)) (Real.exp (lam * s) * (lam * 1)) s :=
      ((hasDerivAt_id s).const_mul lam).exp
    have hprod := hexp.smul (he s)
    have hzero : Real.exp (lam * s) • (-lam • e s) +
        (Real.exp (lam * s) * (lam * 1)) • e s = 0 := by
      rw [smul_smul, ← add_smul]
      have hsc : Real.exp (lam * s) * -lam + Real.exp (lam * s) * (lam * 1) = 0 := by ring
      rw [hsc, zero_smul]
    rwa [hzero] at hprod
  have hconst : Real.exp (lam * t) • e t = Real.exp (lam * 0) • e 0 :=
    eq_of_forall_hasDerivAt_zero (fun r ↦ Real.exp (lam * r) • e r) hg t 0
  rw [mul_zero, Real.exp_zero, one_smul] at hconst
  calc
    e t = (Real.exp (-lam * t) * Real.exp (lam * t)) • e t := by
      rw [← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero, one_smul]
    _ = Real.exp (-lam * t) • (Real.exp (lam * t) • e t) := by rw [smul_smul]
    _ = Real.exp (-lam * t) • e 0 := by rw [hconst]

/-- Exact closed-form exponential evolution `e_i(t) = exp (-lam * t) • e_i(0)` of every agent's
top-level consensus error under direct Z-control and weight-balanced interactions. -/
theorem topConsensusError_eq_exp_smul_of_directZControl [Nonempty ι] {k : ℕ} {lam : ℝ}
    {A : (ι → E) → Matrix ι ι ℝ} {x : Fin (k + 1) → ℝ → ι → E}
    (hx : IsDirectControlledSol A
      (fun t ↦ directZControl lam (A (x 0 t)) (x (Fin.last k) t)) x)
    (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced) (t : ℝ) (i : ι) :
    topConsensusError (x (Fin.last k)) t i =
      Real.exp (-lam * t) • topConsensusError (x (Fin.last k)) 0 i :=
  eq_exp_neg_mul_smul_of_hasDerivAt
    (fun s ↦ hasDerivAt_topConsensusError_of_directZControl hx hbal s i) t

/-- Under direct Z-control and weight-balanced interactions, the consensus parameter satisfies
`consensusParam (x (Fin.last k) t) = exp (-2 * lam * t) * consensusParam (x (Fin.last k) 0)`. -/
theorem consensusParam_eq_exp_mul_initial_of_directZControl [Nonempty ι] {k : ℕ} {lam : ℝ}
    {A : (ι → E) → Matrix ι ι ℝ} {x : Fin (k + 1) → ℝ → ι → E}
    (hx : IsDirectControlledSol A
      (fun t ↦ directZControl lam (A (x 0 t)) (x (Fin.last k) t)) x)
    (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced) (t : ℝ) :
    consensusParam (x (Fin.last k) t) =
      Real.exp (-2 * lam * t) * consensusParam (x (Fin.last k) 0) := by
  have hmean := agentMean_top_eq_initial_of_directZControl hx hbal t
  have hterm : ∀ i : ι, ‖x (Fin.last k) t i - agentMean (x (Fin.last k) t)‖ ^ 2 =
      Real.exp (-2 * lam * t) * ‖x (Fin.last k) 0 i - agentMean (x (Fin.last k) 0)‖ ^ 2 :=
    fun i ↦ by
      have herr := topConsensusError_eq_exp_smul_of_directZControl hx hbal t i
      rw [hmean, ← topConsensusError_apply, herr, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
        topConsensusError_apply]
      ring_nf
  simp only [consensusParam_def, hterm, ← Finset.mul_sum]
  ring

/-- For `0 < lam`, the consensus parameter `consensusParam (x (Fin.last k) t)` converges
exponentially to `0` as `t → +∞` under direct Z-control and weight-balanced interactions. -/
theorem tendsto_consensusParam_of_directZControl [Nonempty ι] {k : ℕ} {lam : ℝ}
    (hlam : 0 < lam) {A : (ι → E) → Matrix ι ι ℝ} {x : Fin (k + 1) → ℝ → ι → E}
    (hx : IsDirectControlledSol A
      (fun t ↦ directZControl lam (A (x 0 t)) (x (Fin.last k) t)) x)
    (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced) :
    Filter.Tendsto (fun t ↦ consensusParam (x (Fin.last k) t)) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * lam * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hmul : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (-2 * lam * t) * consensusParam (x (Fin.last k) 0))
      Filter.atTop (nhds 0) := by
    simpa using hexp.mul_const (consensusParam (x (Fin.last k) 0))
  simpa only [← consensusParam_eq_exp_mul_initial_of_directZControl hx hbal] using hmul

/-- For `0 < lam`, direct Z-control drives the highest-order state `x (Fin.last k)` to asymptotic
consensus under weight-balanced interactions. -/
theorem achievesTopConsensus_of_directZControl [Nonempty ι] {k : ℕ} {lam : ℝ}
    (hlam : 0 < lam) {A : (ι → E) → Matrix ι ι ℝ} {x : Fin (k + 1) → ℝ → ι → E}
    (hx : IsDirectControlledSol A
      (fun t ↦ directZControl lam (A (x 0 t)) (x (Fin.last k) t)) x)
    (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced) :
    AchievesTopConsensus (x (Fin.last k)) :=
  (achievesTopConsensus_iff_tendsto_consensusParam (x (Fin.last k))).mpr
    (tendsto_consensusParam_of_directZControl hlam hx hbal)

/-- Combined direct Z-control stabilization theorem: for `0 < lam` and weight-balanced interaction
matrices on a nonempty finite agent set, direct Z-control preserves the highest-order population
mean, enforces `d/dt e_i = -lam • e_i` with closed-form exponential error decay at rate `lam`, and
achieves consensus. -/
theorem directZControl_preserves_mean_and_exponential_consensus [Nonempty ι] {k : ℕ} {lam : ℝ}
    (hlam : 0 < lam) {A : (ι → E) → Matrix ι ι ℝ} {x : Fin (k + 1) → ℝ → ι → E}
    (hx : IsDirectControlledSol A
      (fun t ↦ directZControl lam (A (x 0 t)) (x (Fin.last k) t)) x)
    (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced) :
    (∀ t : ℝ, agentMean (x (Fin.last k) t) = agentMean (x (Fin.last k) 0)) ∧
      (∀ (t : ℝ) (i : ι), HasDerivAt (fun s ↦ topConsensusError (x (Fin.last k)) s i)
        (-lam • topConsensusError (x (Fin.last k)) t i) t) ∧
      (∀ (t : ℝ) (i : ι), topConsensusError (x (Fin.last k)) t i =
        Real.exp (-lam * t) • topConsensusError (x (Fin.last k)) 0 i) ∧
      AchievesTopConsensus (x (Fin.last k)) :=
  ⟨agentMean_top_eq_initial_of_directZControl hx hbal,
    hasDerivAt_topConsensusError_of_directZControl hx hbal,
    topConsensusError_eq_exp_smul_of_directZControl hx hbal,
    achievesTopConsensus_of_directZControl hlam hx hbal⟩

/-! ### 4. Indirect Control Actuation and Conservation of the Top-Order Mean -/

/-- Trajectory predicate for the indirectly controlled `(k + 1)`-th order multi-agent system
actuated exclusively at lower level `r : Fin k`: `d/dt (x r.castSucc t i) = x r.succ t i + u t i`,
`d/dt (x l.castSucc t i) = x l.succ t i` for `l ≠ r`, and `x (Fin.last k)` evolves by the
uncontrolled consensus interaction sum. -/
def IsIndirectControlledSol {k : ℕ} (r : Fin k) (A : (ι → E) → Matrix ι ι ℝ)
    (u : ℝ → ι → E) (x : Fin (k + 1) → ℝ → ι → E) : Prop :=
  (∀ (t : ℝ) (i : ι), HasDerivAt (fun s ↦ x r.castSucc s i) (x r.succ t i + u t i) t) ∧
    (∀ (l : Fin k), l ≠ r → ∀ (t : ℝ) (i : ι),
      HasDerivAt (fun s ↦ x l.castSucc s i) (x l.succ t i) t) ∧
    ∀ (t : ℝ) (i : ι),
      HasDerivAt (fun s ↦ x (Fin.last k) s i)
        (∑ j, A (x 0 t) i j • (x (Fin.last k) t j - x (Fin.last k) t i)) t

theorem isIndirectControlledSol_def {k : ℕ} (r : Fin k) (A : (ι → E) → Matrix ι ι ℝ)
    (u : ℝ → ι → E) (x : Fin (k + 1) → ℝ → ι → E) :
    IsIndirectControlledSol r A u x ↔
      (∀ (t : ℝ) (i : ι), HasDerivAt (fun s ↦ x r.castSucc s i) (x r.succ t i + u t i) t) ∧
        (∀ (l : Fin k), l ≠ r → ∀ (t : ℝ) (i : ι),
          HasDerivAt (fun s ↦ x l.castSucc s i) (x l.succ t i) t) ∧
        ∀ (t : ℝ) (i : ι),
          HasDerivAt (fun s ↦ x (Fin.last k) s i)
            (∑ j, A (x 0 t) i j • (x (Fin.last k) t j - x (Fin.last k) t i)) t := Iff.rfl

@[grind =]
theorem isIndirectControlledSol_iff {k : ℕ} {r : Fin k} {A : (ι → E) → Matrix ι ι ℝ}
    {u : ℝ → ι → E} {x : Fin (k + 1) → ℝ → ι → E} :
    IsIndirectControlledSol r A u x ↔
      (∀ (t : ℝ) (i : ι), HasDerivAt (fun s ↦ x r.castSucc s i) (x r.succ t i + u t i) t) ∧
        (∀ (l : Fin k), l ≠ r → ∀ (t : ℝ) (i : ι),
          HasDerivAt (fun s ↦ x l.castSucc s i) (x l.succ t i) t) ∧
        ∀ (t : ℝ) (i : ι),
          HasDerivAt (fun s ↦ x (Fin.last k) s i)
            (∑ j, A (x 0 t) i j • (x (Fin.last k) t j - x (Fin.last k) t i)) t := Iff.rfl

/-- Because an indirect control input `u` enters only at level `r : Fin k` strictly below
`Fin.last k`, the time derivative of `agentMean (x (Fin.last k) t)` vanishes under weight-balanced
interactions for arbitrary (possibly nonzero-sum) `u`. -/
theorem hasDerivAt_agentMean_top_eq_zero_of_isIndirectControlledSol {k : ℕ} {r : Fin k}
    {A : (ι → E) → Matrix ι ι ℝ} {u : ℝ → ι → E} {x : Fin (k + 1) → ℝ → ι → E}
    (hx : IsIndirectControlledSol r A u x) (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced) (t : ℝ) :
    HasDerivAt (fun s ↦ agentMean (x (Fin.last k) s)) 0 t := by
  simpa [agentMean_interaction_eq_zero_of_isWeightBalanced (hbal t)] using
    hasDerivAt_agentMean (hx.2.2 t)

/-- Conservation of the highest-order population mean under arbitrary indirect actuation at level
`r : Fin k` and weight-balanced interaction matrices. -/
theorem agentMean_top_eq_initial_of_isIndirectControlledSol {k : ℕ} {r : Fin k}
    {A : (ι → E) → Matrix ι ι ℝ} {u : ℝ → ι → E} {x : Fin (k + 1) → ℝ → ι → E}
    (hx : IsIndirectControlledSol r A u x) (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced) (t : ℝ) :
    agentMean (x (Fin.last k) t) = agentMean (x (Fin.last k) 0) :=
  eq_of_forall_hasDerivAt_zero (fun s ↦ agentMean (x (Fin.last k) s))
    (hasDerivAt_agentMean_top_eq_zero_of_isIndirectControlledSol hx hbal) t 0

/-! ### 5. Explicit Closed-Form Direct Z-Control Trajectories and Concrete Witnesses -/

private lemma hasDerivAt_pow_succ (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ (m + 1)) ((m + 1 : ℝ) * t ^ m) t := by
  induction m with
  | zero =>
    simpa using hasDerivAt_id' t
  | succ m ih =>
    have hprod := ih.fun_mul (hasDerivAt_id' t)
    have hfn : (fun s : ℝ ↦ s ^ (m + 1) * s) = fun s : ℝ ↦ s ^ (m + 2) := by
      ext s; rw [← pow_succ]
    have hrhs : (m + 1 : ℝ) * t ^ m * t + t ^ (m + 1) * 1 =
        ((m + 1 : ℕ) + 1 : ℝ) * t ^ (m + 1) := by
      rw [pow_succ t m, Nat.cast_add, Nat.cast_one]
      ring
    rwa [hfn, hrhs] at hprod

private lemma hasDerivAt_pow_div_factorial_succ (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
      (t ^ m / (Nat.factorial m : ℝ)) t := by
  have hdiv := (hasDerivAt_pow_succ m t).div_const (Nat.factorial (m + 1) : ℝ)
  have hfac : (Nat.factorial (m + 1) : ℝ) = (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have hrhs : (m + 1 : ℝ) * t ^ m / (Nat.factorial (m + 1) : ℝ) =
      t ^ m / (Nat.factorial m : ℝ) := by
    rw [hfac, mul_div_mul_left (t ^ m) (Nat.factorial m : ℝ) hm1]
  rwa [hrhs] at hdiv

private lemma hasDerivAt_inv_pow_mul_exp_succ {lam : ℝ} (hlam : lam ≠ 0) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((-lam)⁻¹) ^ (m + 1) * Real.exp (-lam * s))
      (((-lam)⁻¹) ^ m * Real.exp (-lam * t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam * 1)) t :=
    ((hasDerivAt_id t).const_mul (-lam)).exp
  have hmul := hexp.const_mul (((-lam)⁻¹) ^ (m + 1))
  have hneg : -lam ≠ 0 := neg_ne_zero.mpr hlam
  have hsimp : ((-lam)⁻¹) ^ (m + 1) * (Real.exp (-lam * t) * (-lam * 1)) =
      ((-lam)⁻¹) ^ m * Real.exp (-lam * t) := by
    rw [pow_succ, mul_one, mul_comm (Real.exp (-lam * t)) (-lam), ← mul_assoc,
      mul_assoc (((-lam)⁻¹) ^ m) (-lam)⁻¹ (-lam), inv_mul_cancel₀ hneg, mul_one]
  rwa [hsimp] at hmul

/-- Explicit closed-form `(k + 1)`-th order trajectory integrating the direct Z-control dynamics
from any initial highest-order configuration `v₀ : ι → E` by polynomial-plus-exponential
antiderivatives across all `k + 1` levels. -/
noncomputable def directZTrajectory (k : ℕ) (lam : ℝ) (v₀ : ι → E)
    (l : Fin (k + 1)) (t : ℝ) (i : ι) : E :=
  (t ^ (k - (l : ℕ)) / (Nat.factorial (k - (l : ℕ)) : ℝ)) • agentMean v₀ +
    (((-lam)⁻¹) ^ (k - (l : ℕ)) * Real.exp (-lam * t)) • (v₀ i - agentMean v₀)

theorem directZTrajectory_def (k : ℕ) (lam : ℝ) (v₀ : ι → E)
    (l : Fin (k + 1)) (t : ℝ) (i : ι) :
    directZTrajectory k lam v₀ l t i =
      (t ^ (k - (l : ℕ)) / (Nat.factorial (k - (l : ℕ)) : ℝ)) • agentMean v₀ +
        (((-lam)⁻¹) ^ (k - (l : ℕ)) * Real.exp (-lam * t)) • (v₀ i - agentMean v₀) := rfl

/-- At the highest level `Fin.last k`, `directZTrajectory k lam v₀` equals
`agentMean v₀ + exp (-lam * t) • (v₀ i - agentMean v₀)`. -/
@[simp, grind =]
theorem directZTrajectory_last (k : ℕ) (lam : ℝ) (v₀ : ι → E) (t : ℝ) (i : ι) :
    directZTrajectory k lam v₀ (Fin.last k) t i =
      agentMean v₀ + Real.exp (-lam * t) • (v₀ i - agentMean v₀) := by
  simp [directZTrajectory_def]

/-- At `t = 0` and level `Fin.last k`, `directZTrajectory k lam v₀` matches `v₀` identically. -/
@[simp, grind =]
theorem directZTrajectory_last_zero (k : ℕ) (lam : ℝ) (v₀ : ι → E) :
    directZTrajectory k lam v₀ (Fin.last k) 0 = v₀ := by
  ext i
  simp [directZTrajectory_last]

/-- For every order `k : ℕ`, nonzero rate `lam ≠ 0`, state-dependent interaction matrix family
`A : (ι → E) → Matrix ι ι ℝ`, and initial top-level profile `v₀ : ι → E` on a nonempty finite
agent set, `directZTrajectory k lam v₀` is an exact global solution of `IsDirectControlledSol`
under `directZControl lam`. -/
theorem isDirectControlledSol_directZTrajectory [Nonempty ι] (k : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (A : (ι → E) → Matrix ι ι ℝ) (v₀ : ι → E) :
    IsDirectControlledSol A
      (fun t ↦ directZControl lam (A (directZTrajectory k lam v₀ 0 t))
        (directZTrajectory k lam v₀ (Fin.last k) t))
      (directZTrajectory k lam v₀) := by
  refine ⟨fun l t i ↦ ?_, fun t i ↦ ?_⟩
  · have hidx : k - (l.castSucc : ℕ) = (k - (l.succ : ℕ)) + 1 := by
      have hlt : (l : ℕ) < k := l.isLt
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    have hfun : (fun s ↦ directZTrajectory k lam v₀ l.castSucc s i) =
        fun s ↦ (s ^ ((k - (l.succ : ℕ)) + 1) /
            (Nat.factorial ((k - (l.succ : ℕ)) + 1) : ℝ)) • agentMean v₀ +
          (((-lam)⁻¹) ^ ((k - (l.succ : ℕ)) + 1) * Real.exp (-lam * s)) •
            (v₀ i - agentMean v₀) := by
      ext s
      simp only [directZTrajectory_def, hidx]
    rw [hfun, directZTrajectory_def]
    exact ((hasDerivAt_pow_div_factorial_succ (k - (l.succ : ℕ)) t).smul_const
      (agentMean v₀)).fun_add
      ((hasDerivAt_inv_pow_mul_exp_succ hlam (k - (l.succ : ℕ)) t).smul_const
        (v₀ i - agentMean v₀))
  · have hmean_t : agentMean (directZTrajectory k lam v₀ (Fin.last k) t) = agentMean v₀ := by
      have hsub0 : agentMean (fun j ↦ v₀ j - agentMean v₀) = 0 := by
        rw [agentMean_def, sum_sub_agentMean_eq_zero, smul_zero]
      have hfn : directZTrajectory k lam v₀ (Fin.last k) t =
          fun j ↦ agentMean v₀ + Real.exp (-lam * t) • (v₀ j - agentMean v₀) := by
        ext j; exact directZTrajectory_last k lam v₀ t j
      rw [hfn, agentMean_add, agentMean_const, agentMean_smul, hsub0, smul_zero, add_zero]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-lam)).exp
    have htop : HasDerivAt (fun s ↦ directZTrajectory k lam v₀ (Fin.last k) s i)
        ((-lam * Real.exp (-lam * t)) • (v₀ i - agentMean v₀)) t := by
      have hfn : (fun s ↦ directZTrajectory k lam v₀ (Fin.last k) s i) =
          fun s ↦ agentMean v₀ + Real.exp (-lam * s) • (v₀ i - agentMean v₀) := by
        ext s; exact directZTrajectory_last k lam v₀ s i
      rw [hfn]
      have hsum := (hasDerivAt_const t (agentMean v₀)).fun_add
        (hexp.smul_const (v₀ i - agentMean v₀))
      rwa [zero_add] at hsum
    have hrhs : (∑ j, A (directZTrajectory k lam v₀ 0 t) i j •
          (directZTrajectory k lam v₀ (Fin.last k) t j -
            directZTrajectory k lam v₀ (Fin.last k) t i)) +
        directZControl lam (A (directZTrajectory k lam v₀ 0 t))
          (directZTrajectory k lam v₀ (Fin.last k) t) i =
        (-lam * Real.exp (-lam * t)) • (v₀ i - agentMean v₀) := by
      rw [interaction_add_directZControl, hmean_t, directZTrajectory_last, add_sub_cancel_left,
        smul_smul]
    rwa [hrhs]

end ConsensusDynamics

section ConcreteWitnesses

/-- Concrete intended-domain non-vacuity witness on `Fin 3` and `EuclideanSpace ℝ (Fin 2)` across
all system orders `k : ℕ` for the uncontrolled `(k + 1)`-th order consensus system `(2.1)` with
`Matrix.undirectedCycle3`: a smooth global trajectory with strictly positive initial dispersion
satisfies `IsKthOrderConsensusSol`, conserves the highest-order population mean (Lemma 1), and
achieves top-order consensus. -/
theorem kthOrderConsensus_fin3_euclidean2_witness (k : ℕ) :
    ∃ (A : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin 3) (Fin 3) ℝ)
      (x : Fin (k + 1) → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ y, (A y).IsNonnegWeightMatrix ∧ (A y).IsSymm ∧
        (A y).IsWeightBalanced ∧ (A y).IsStronglyConnected) ∧
      0 < consensusParam (x (Fin.last k) 0) ∧
      IsKthOrderConsensusSol A x ∧
      (∀ t, agentMean (x (Fin.last k) t) = agentMean (x (Fin.last k) 0)) ∧
      AchievesTopConsensus (x (Fin.last k)) := by
  let A : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun _ ↦ Matrix.undirectedCycle3
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let v₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, 0]
  let x := directZTrajectory k 3 v₀
  have hsum_v₀ : ∑ i : Fin 3, v₀ i = 0 := by
    simp [Fin.sum_univ_three, v₀]
  have hmean_v₀ : agentMean v₀ = 0 := by
    rw [agentMean_def, hsum_v₀, smul_zero]
  have hsol := isDirectControlledSol_directZTrajectory k (by norm_num : (3 : ℝ) ≠ 0) A v₀
  have hbal : ∀ t : ℝ, (A (x 0 t)).IsWeightBalanced :=
    fun _ ↦ Matrix.undirectedCycle3_properties.2.2.1
  have hctrl :
      (fun t ↦ directZControl 3 (A (x 0 t)) (x (Fin.last k) t)) = 0 := by
    funext t i
    have hxlast : ∀ j : Fin 3, x (Fin.last k) t j = Real.exp (-3 * t) • v₀ j := fun j ↦ by
      simp [x, directZTrajectory_last, hmean_v₀]
    have hmean_t : agentMean (x (Fin.last k) t) = 0 := by
      rw [agentMean_top_eq_initial_of_directZControl hsol hbal t,
        directZTrajectory_last_zero, hmean_v₀]
    have hinter : ∑ j : Fin 3, Matrix.undirectedCycle3 i j • (v₀ j - v₀ i) = (-3 : ℝ) • v₀ i := by
      have hterm : ∀ j : Fin 3,
          Matrix.undirectedCycle3 i j • (v₀ j - v₀ i) = v₀ j - v₀ i := fun j ↦ by
        rw [Matrix.undirectedCycle3_apply]
        split_ifs with hij
        · exact one_smul ℝ _
        · rw [not_ne_iff.mp hij]
          simp
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, hsum_v₀, zero_sub, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, ← neg_smul]
      norm_num
    simp only [Pi.zero_apply, directZControl_apply, hmean_t, sub_zero, hxlast]
    have hsum_scaled :
        ∑ j : Fin 3, A (x 0 t) i j • (Real.exp (-3 * t) • v₀ j - Real.exp (-3 * t) • v₀ i) =
          Real.exp (-3 * t) • ∑ j : Fin 3, Matrix.undirectedCycle3 i j • (v₀ j - v₀ i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← smul_sub, smul_comm]
    rw [hsum_scaled, hinter, smul_smul, smul_smul, mul_comm (Real.exp (-3 * t)), sub_self]
  have hkth : IsKthOrderConsensusSol A x :=
    (isDirectControlledSol_zero_iff A x).mp (hctrl ▸ hsol)
  refine ⟨A, x, ?_, ?_, hkth, agentMean_top_eq_initial hkth hbal,
    achievesTopConsensus_of_directZControl (by norm_num : (0 : ℝ) < 3) hsol hbal⟩
  · intro _
    exact ⟨Matrix.undirectedCycle3_properties.1, Matrix.undirectedCycle3_properties.2.1,
      Matrix.undirectedCycle3_properties.2.2.1, Matrix.undirectedCycle3_properties.2.2.2.1⟩
  · rw [show x (Fin.last k) 0 = v₀ from directZTrajectory_last_zero k 3 v₀]
    refine lt_of_le_of_ne (consensusParam_nonneg v₀) fun h0 ↦ ?_
    have hall := (consensusParam_eq_zero_iff v₀).mp h0.symm
    have h02 : v₀ 0 = v₀ 2 := (hall 0).trans (hall 2).symm
    have hcoord : ((v₀ 0).ofLp 0 : ℝ) = (v₀ 2).ofLp 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h02
    norm_num [v₀, e₀] at hcoord

/-- Concrete intended-domain non-vacuity witness on `Fin 3` and `EuclideanSpace ℝ (Fin 2)` across
all system orders `k : ℕ` (including `k = 0, 1, 2`, i.e., first-, second-, and third-order
systems) with the non-symmetric, weight-balanced directed `3`-cycle `Matrix.directedCycle3`: a
smooth global trajectory with strictly positive initial consensus dispersion satisfies
`IsDirectControlledSol`, conserves the population mean, and converges exponentially to consensus.
-/
theorem directZControl_fin3_euclidean2_witness (k : ℕ) :
    ∃ (A : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin 3) (Fin 3) ℝ)
      (x : Fin (k + 1) → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ y, (A y).IsNonnegWeightMatrix ∧ (A y).IsWeightBalanced ∧ ¬ (A y).IsSymm) ∧
      0 < consensusParam (x (Fin.last k) 0) ∧
      IsDirectControlledSol A
        (fun t ↦ directZControl 1 (A (x 0 t)) (x (Fin.last k) t)) x ∧
      (∀ t, agentMean (x (Fin.last k) t) = agentMean (x (Fin.last k) 0)) ∧
      AchievesTopConsensus (x (Fin.last k)) := by
  let A : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun _ ↦ Matrix.directedCycle3
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let v₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (i : ℝ) • e₀
  have hsol := isDirectControlledSol_directZTrajectory k one_ne_zero A v₀
  have hbal : ∀ t : ℝ, (A (directZTrajectory k 1 v₀ 0 t)).IsWeightBalanced :=
    fun _ ↦ Matrix.directedCycle3_properties.2.1
  refine ⟨A, directZTrajectory k 1 v₀, ?_, ?_, hsol,
    agentMean_top_eq_initial_of_directZControl hsol hbal,
    achievesTopConsensus_of_directZControl zero_lt_one hsol hbal⟩
  · intro _
    exact ⟨Matrix.directedCycle3_properties.1, Matrix.directedCycle3_properties.2.1,
      Matrix.directedCycle3_properties.2.2.2.1⟩
  · rw [directZTrajectory_last_zero]
    refine lt_of_le_of_ne (consensusParam_nonneg v₀) fun h0 ↦ ?_
    have hall := (consensusParam_eq_zero_iff v₀).mp h0.symm
    have h01 : v₀ 0 = v₀ 1 := (hall 0).trans (hall 1).symm
    have hcoord : ((v₀ 0).ofLp 0 : ℝ) = (v₀ 1).ofLp 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h01
    norm_num [v₀, e₀] at hcoord

/-- Concrete second-order (`k = 1`, `r = 0`) witness on `Fin 3` and `EuclideanSpace ℝ (Fin 2)`
confirming that an indirect control `u` with strictly nonzero sum `∑ i, u t i ≠ 0` still preserves
the highest-order population mean `agentMean (x (Fin.last 1) t)`. -/
theorem indirectControl_nonzero_sum_preserves_mean_witness :
    ∃ (A : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin 3) (Fin 3) ℝ)
      (u : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2))
      (x : Fin 2 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ y, (A y).IsWeightBalanced) ∧
      (∀ t, ∑ i, u t i ≠ 0) ∧
      IsIndirectControlledSol (0 : Fin 1) A u x ∧
      ∀ t, agentMean (x (Fin.last 1) t) = agentMean (x (Fin.last 1) 0) := by
  let A : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun _ ↦ Matrix.directedCycle3
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let u : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ e₀
  let x : Fin 2 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun l t _ ↦ if (l : ℕ) = 0 then (2 * t) • e₀ else e₀
  have hsol : IsIndirectControlledSol (0 : Fin 1) A u x := by
    refine ⟨fun t i ↦ ?_, fun l hl ↦ (hl (Subsingleton.elim l 0)).elim, fun t i ↦ ?_⟩
    · have hfn : (fun s ↦ x (0 : Fin 1).castSucc s i) = fun s ↦ (2 * s) • e₀ := rfl
      have hrhs : x (0 : Fin 1).succ t i + u t i = (2 * 1 : ℝ) • e₀ := by
        change e₀ + e₀ = (2 * 1 : ℝ) • e₀
        rw [mul_one, two_smul]
      rw [hfn, hrhs]
      exact ((hasDerivAt_id t).const_mul 2).smul_const e₀
    · have hfn : (fun s ↦ x (Fin.last 1) s i) = fun _ ↦ e₀ := rfl
      have hrhs : (∑ j : Fin 3, A (x 0 t) i j •
          (x (Fin.last 1) t j - x (Fin.last 1) t i)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          change A (x 0 t) i j • (e₀ - e₀) = 0
          rw [sub_self, smul_zero]
      rw [hfn, hrhs]
      exact hasDerivAt_const t e₀
  refine ⟨A, u, x, fun _ ↦ Matrix.directedCycle3_properties.2.1, fun t hsum ↦ ?_, hsol,
    agentMean_top_eq_initial_of_isIndirectControlledSol hsol
      (fun _ ↦ Matrix.directedCycle3_properties.2.1)⟩
  have hsum_eq : (∑ _ : Fin 3, e₀) = (3 : ℝ) • e₀ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  change (∑ _ : Fin 3, e₀) = 0 at hsum
  rw [hsum_eq] at hsum
  have hcoord : (((3 : ℝ) • e₀).ofLp 0 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 :=
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hsum
  norm_num [e₀] at hcoord

end ConcreteWitnesses

end Papers.arxiv_2511_19252
