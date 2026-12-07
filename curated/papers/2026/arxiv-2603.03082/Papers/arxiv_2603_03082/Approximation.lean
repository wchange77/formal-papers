module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Maxwell Fitzsimmons, Jun
   Liu, "Safe and Robust Domains of Attraction for Discrete-Time Systems: A Set-Based
   Characterization and Certifiable Neural Network Estimation", arXiv:2603.03082 (v1),
   https://arxiv.org/abs/2603.03082v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2603_03082.BellmanEquations

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Finite-Horizon Reachable-Set Approximations, Set Embeddings, and Physics-Informed Learning

This module formalizes Sections VI.A and VI.B (together with singleton-disturbance trajectory
exactness from Section VII.A) of Serry, Fitzsimmons, and Liu (`arXiv:2603.03082v1`) in Lean under
standard Lean axioms: finite-horizon truncations $\mathcal{V}_{N_s}$ and $\mathcal{W}_{N_s}$ and
their convergence to $\mathcal{V}$ and $\mathcal{W}$, approximate reachable-set value functions
$\tilde{\mathcal{V}}_{N_s}$ and $\tilde{\mathcal{W}}_{N_s}$ with inner and outer comparison
bounds, trajectory-sampled reachable sets $\tilde{\mathcal{R}}(\{x\}, k)$ and singleton
disturbance exactness, injective set embeddings $\mathcal{T} : \mathcal{S} \to G$ with
coordinate-supremum and hyper-interval center-radius realizations, conservative outer
approximations $\tilde{F}$, the composite physics-informed neural network (PINN) loss functional
$\mathcal{L}(\theta)$ with exact zero Bellman residual at $\mathcal{W}$, and continuity of the
learned neural Lyapunov candidate $\omega_{\mathrm{nn},\theta}$.

## Main declarations

- `Papers.arxiv_2603_03082.finiteHorizonValueV`, `finiteHorizonValueVReal`,
  `finiteHorizonValueW`, `tendsto_finiteHorizonValueV`, `tendsto_finiteHorizonValueVReal`,
  `tendsto_finiteHorizonValueW`: finite-horizon value function truncations, monotonicity, real
  projection agreement on compact subsets of the safe robust DOUA, and convergence as
  $N_s \to \infty$.
- `Papers.arxiv_2603_03082.approxValueV`, `approxValueW`, `sampledReachableSetRaw`,
  `sampledReachableSet`, `sampledApproxValueV`, `sampledApproxValueW`,
  `sampledReachableSet_subset_reachableSet`,
  `sampledReachableSet_eq_reachableSet_of_const_disturbance`: approximate reachable-set value
  functions, trajectory-sampled reachable sets, inner/outer bounds, and singleton disturbance
  exactness.
- `Papers.arxiv_2603_03082.oneStepSetFamily`, `IsInjectiveSetEmbedding`, `coordSupMap`,
  `hyperRectCompact`, `hyperRectCenter`, `hyperRectRadius`, `compactBoxLower`, `compactBoxUpper`,
  `hyperRectCenterRadiusEmbedding`,
  `isInjectiveSetEmbedding_coordSupMap_of_singleton_disturbance`,
  `isInjectiveSetEmbedding_hyperRectCenterRadiusEmbedding`,
  `isInjectiveSetEmbedding_hyperRectCenterRadiusEmbedding_of_componentwise_disturbance`:
  one-step set family $\mathcal{S}$, injective embeddings, coordinate-supremum singleton
  embedding, and hyper-interval center-radius embedding.
- `Papers.arxiv_2603_03082.reachableSet_subset_iterate_of_singleton_subset`,
  `reachableSet_subset_reachableSet_of_singleton_subset`,
  `safeRobustDOUA_subset_of_singleton_setMap_subset`,
  `safeRobustDOA_subset_of_singleton_setMap_subset`,
  `valueV_le_of_singleton_setMap_subset`, `valueW_le_of_singleton_setMap_subset`: conservative
  outer-approximation inclusions and value-function bounds.
- `Papers.arxiv_2603_03082.IsLearningDomain`, `dataResidual`, `physicsResidual`,
  `empiricalDataLoss`, `empiricalPhysicsLoss`, `compositePinnLoss`,
  `compositePinnLoss_eq_zero_iff`, `physicsResidual_eq_zero_of_eq_valueW`,
  `exists_omegaTilde_eq_valueW_and_physicsResidual_eq_zero`, `neuralLyapunovCandidate`,
  `feedforwardLyapunovCandidate`, `continuous_feedforwardLyapunovCandidate`: PINN residuals,
  composite loss functional, zero-residual ground-truth consistency, and continuity of the neural
  Lyapunov candidate.

## Source correspondence

- `\label{sec:VFApproximation}`, `\label{sec:ReachSetApproximation}` (`ArxiV.tex:1209-1267`) and
  singleton-disturbance trajectory exactness (`ArxiV.tex:1722-1724`): `finiteHorizonValueV`,
  `finiteHorizonValueVReal`, `finiteHorizonValueW`, `tendsto_finiteHorizonValueV`,
  `tendsto_finiteHorizonValueVReal`, `tendsto_finiteHorizonValueW`, `approxValueV`,
  `approxValueW`, `sampledReachableSetRaw`, `sampledReachableSet`, `sampledApproxValueV`,
  `sampledApproxValueW`, `sampledReachableSet_subset_reachableSet`,
  `sampledReachableSet_eq_reachableSet_of_const_disturbance`,
  `sampledReachableSet_eq_reachableSet_of_singleton_disturbance`.
- `\label{sec:PINNLearning}`, `\label{assumption:embedding}` (`ArxiV.tex:1272-1306`):
  `oneStepSetFamily`, `IsInjectiveSetEmbedding`.
- Concrete embeddings and conservative outer approximation (`ArxiV.tex:1308-1347`):
  `setMap_singletonCompact_of_singleton_disturbance`, `coordSupMap`,
  `isInjectiveSetEmbedding_coordSupMap_of_singleton_disturbance`, `hyperRectCompact`,
  `hyperRectCenter`, `hyperRectRadius`, `compactBoxLower`, `compactBoxUpper`,
  `hyperRectCenterRadiusEmbedding`, `isInjectiveSetEmbedding_hyperRectCenterRadiusEmbedding`,
  `exists_hyperRectCompact_setMap_of_componentwise_disturbance`,
  `isInjectiveSetEmbedding_hyperRectCenterRadiusEmbedding_of_componentwise_disturbance`,
  `reachableSet_subset_iterate_of_singleton_subset`,
  `reachableSet_subset_reachableSet_of_singleton_subset`,
  `safeRobustDOUA_subset_of_singleton_setMap_subset`,
  `safeRobustDOA_subset_of_singleton_setMap_subset`,
  `valueV_le_of_singleton_setMap_subset`, `valueW_le_of_singleton_setMap_subset`.
- `\label{eq:lossV}` and neural Lyapunov candidate (`ArxiV.tex:1349-1449`):
  `IsLearningDomain`, `dataResidual`, `physicsResidual`, `empiricalDataLoss`,
  `empiricalPhysicsLoss`, `compositePinnLoss`, `compositePinnLoss_nonneg`,
  `compositePinnLoss_eq_zero_iff`, `physicsResidual_eq_zero_of_eq_valueW`,
  `exists_omegaTilde_eq_valueW_and_physicsResidual_eq_zero`, `neuralLyapunovCandidate`,
  `feedforwardLyapunovCandidate`, `continuous_feedforwardLyapunovCandidate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Metric Filter TopologicalSpace
open scoped Pointwise Topology ENNReal NNReal

namespace Papers.arxiv_2603_03082

/-! ### Kruzhkov Transform Helpers -/

section KruzhkovHelpers

private def kruzhkovMap (z : ENNReal) : ℝ :=
  if z = ⊤ then 1 else 1 - Real.exp (-z.toReal)

private lemma kruzhkovMap_nonneg (z : ENNReal) : 0 ≤ kruzhkovMap z := by
  dsimp [kruzhkovMap]; split_ifs
  · exact zero_le_one
  · have h : Real.exp (-z.toReal) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
    linarith

private lemma kruzhkovMap_le_one (z : ENNReal) : kruzhkovMap z ≤ 1 := by
  dsimp [kruzhkovMap]; split_ifs
  · exact le_rfl
  · linarith [Real.exp_pos (-z.toReal)]

private lemma kruzhkovMap_mono : Monotone kruzhkovMap := by
  intro z₁ z₂ hz
  by_cases hz₂ : z₂ = ⊤
  · simpa [kruzhkovMap, hz₂] using kruzhkovMap_le_one z₁
  · have hz₁ : z₁ ≠ ⊤ := (lt_of_le_of_lt hz (lt_top_iff_ne_top.mpr hz₂)).ne
    simp only [kruzhkovMap, hz₁, hz₂, ↓reduceIte]
    linarith [Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono hz₂ hz))]

private lemma continuous_kruzhkovMap : Continuous kruzhkovMap := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = ⊤
  · subst hz
    rw [ContinuousAt]
    simp only [kruzhkovMap, ↓reduceIte]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := -Real.log (ε / 2)))] with w hw
    dsimp only [kruzhkovMap]
    split_ifs with hw_top
    · simpa using hε
    · rw [Real.dist_eq, show (1 - Real.exp (-w.toReal)) - 1 = -Real.exp (-w.toReal) by ring,
        abs_neg, abs_of_pos (Real.exp_pos _)]
      have hlog_lt : -Real.log (ε / 2) < w.toReal := by
        rcases lt_or_ge (-Real.log (ε / 2)) 0 with hneg | _
        · exact hneg.trans_le ENNReal.toReal_nonneg
        · have hw_pos : 0 < w.toReal := ENNReal.toReal_pos (zero_le.trans_lt hw).ne' hw_top
          rw [Set.mem_Ioi, ← ENNReal.ofReal_toReal hw_top] at hw
          exact (ENNReal.ofReal_lt_ofReal_iff hw_pos).mp hw
      have hexp_lt : Real.exp (-w.toReal) < ε / 2 :=
        (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log (half_pos hε))
      exact hexp_lt.trans (half_lt_self hε)
  · have hopen : IsOpen {w : ENNReal | w ≠ ⊤} := isOpen_ne
    have hcontOn : ContinuousOn (fun w : ENNReal ↦ 1 - Real.exp (-w.toReal))
        {w : ENNReal | w ≠ ⊤} :=
      continuousOn_const.sub
        (Real.continuous_exp.comp_continuousOn ENNReal.continuousOn_toReal.neg)
    have hcongr : kruzhkovMap =ᶠ[𝓝 z] (fun w : ENNReal ↦ 1 - Real.exp (-w.toReal)) := by
      filter_upwards [hopen.mem_nhds hz] with w hw; simp [kruzhkovMap, hw]
    exact (hcontOn.continuousAt (hopen.mem_nhds hz)).congr hcongr.symm

end KruzhkovHelpers

/-! ### Finite-Horizon Value Function Approximations and Convergence -/

section FiniteHorizonApproximation

section Topological

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- Exact finite-horizon truncation
$\mathcal{V}_{N_s}(X) = \sum_{k=0}^{N_s} \Psi(\mathcal{R}(X, k))$ valued in $[0, \infty]$. -/
def finiteHorizonValueV (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) : ENNReal :=
  ∑ k ∈ Finset.range (Ns + 1), stageCostPsi γ α (reachableSet f hf W X k)

theorem finiteHorizonValueV_def (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueV f hf W γ α Ns X =
      ∑ k ∈ Finset.range (Ns + 1), stageCostPsi γ α (reachableSet f hf W X k) := by rfl

/-- At horizon `0`, `finiteHorizonValueV` reduces to `stageCostPsi`. -/
@[simp] theorem finiteHorizonValueV_zero (f : E × F → E) (hf : Continuous f)
    (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ) (X : NonemptyCompacts E) :
    finiteHorizonValueV f hf W γ α 0 X = stageCostPsi γ α X := by
  simp [finiteHorizonValueV_def]

/-- Stepwise recursion appending the `(Ns + 1)`-th reachable-set stage cost. -/
theorem finiteHorizonValueV_succ (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueV f hf W γ α (Ns + 1) X =
      finiteHorizonValueV f hf W γ α Ns X +
        stageCostPsi γ α (reachableSet f hf W X (Ns + 1)) := by
  rw [finiteHorizonValueV_def, Finset.sum_range_succ, ← finiteHorizonValueV_def]

/-- Dynamic programming recursion
$\mathcal{V}_{N_s + 1}(X) = \Psi(X) + \mathcal{V}_{N_s}(F(X))$. -/
theorem finiteHorizonValueV_succ' (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueV f hf W γ α (Ns + 1) X =
      stageCostPsi γ α X + finiteHorizonValueV f hf W γ α Ns (setMap f hf W X) := by
  rw [finiteHorizonValueV_def, Finset.sum_range_succ', reachableSet_zero, add_comm,
    finiteHorizonValueV_def]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [reachableSet_succ']

/-- Real-valued finite-horizon truncation
$\mathcal{V}_{N_s, \mathbb{R}}(X) = \sum_{k=0}^{N_s} \Psi_{\mathbb{R}}(\mathcal{R}(X, k))$. -/
def finiteHorizonValueVReal (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) : ℝ :=
  ∑ k ∈ Finset.range (Ns + 1), stageCostPsiReal γ α (reachableSet f hf W X k)

theorem finiteHorizonValueVReal_def (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueVReal f hf W γ α Ns X =
      ∑ k ∈ Finset.range (Ns + 1), stageCostPsiReal γ α (reachableSet f hf W X k) := by rfl

/-- At horizon `0`, `finiteHorizonValueVReal` reduces to `stageCostPsiReal`. -/
@[simp] theorem finiteHorizonValueVReal_zero (f : E × F → E) (hf : Continuous f)
    (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ) (X : NonemptyCompacts E) :
    finiteHorizonValueVReal f hf W γ α 0 X = stageCostPsiReal γ α X := by
  simp [finiteHorizonValueVReal_def]

/-- Stepwise recursion for `finiteHorizonValueVReal`. -/
theorem finiteHorizonValueVReal_succ (f : E × F → E) (hf : Continuous f)
    (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueVReal f hf W γ α (Ns + 1) X =
      finiteHorizonValueVReal f hf W γ α Ns X +
        stageCostPsiReal γ α (reachableSet f hf W X (Ns + 1)) := by
  rw [finiteHorizonValueVReal_def, Finset.sum_range_succ, ← finiteHorizonValueVReal_def]

/-- Kruzhkov-transformed finite-horizon value function
$\mathcal{W}_{N_s}(X) = 1 - \exp(-\mathcal{V}_{N_s}(X))$ valued in $[0, 1]$, with
$\exp(-\infty) = 0$. -/
def finiteHorizonValueW (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) : ℝ :=
  if finiteHorizonValueV f hf W γ α Ns X = ⊤ then 1
  else 1 - Real.exp (-(finiteHorizonValueV f hf W γ α Ns X).toReal)

theorem finiteHorizonValueW_def (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueW f hf W γ α Ns X =
      if finiteHorizonValueV f hf W γ α Ns X = ⊤ then 1
      else 1 - Real.exp (-(finiteHorizonValueV f hf W γ α Ns X).toReal) := by rfl

/-- At horizon `0`, `finiteHorizonValueW` coincides with `zubovXi`. -/
@[simp] theorem finiteHorizonValueW_zero (f : E × F → E) (hf : Continuous f)
    (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ) (X : NonemptyCompacts E) :
    finiteHorizonValueW f hf W γ α 0 X = zubovXi γ α X := by
  rw [finiteHorizonValueW_def, finiteHorizonValueV_zero, zubovXi_def]

/-- Nonnegativity `0 ≤ finiteHorizonValueW f hf W γ α Ns X`. -/
theorem finiteHorizonValueW_nonneg (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    0 ≤ finiteHorizonValueW f hf W γ α Ns X := kruzhkovMap_nonneg _

/-- Upper bound `finiteHorizonValueW f hf W γ α Ns X ≤ 1`. -/
theorem finiteHorizonValueW_le_one (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueW f hf W γ α Ns X ≤ 1 := kruzhkovMap_le_one _

/-- Monotonicity of `finiteHorizonValueV` with respect to the horizon `Ns`. -/
theorem finiteHorizonValueV_mono_horizon (f : E × F → E) (hf : Continuous f)
    (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (X : NonemptyCompacts E) :
    finiteHorizonValueV f hf W γ α N₁ X ≤ finiteHorizonValueV f hf W γ α N₂ X := by
  rw [finiteHorizonValueV_def, finiteHorizonValueV_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hN))

/-- Monotonicity of `finiteHorizonValueW` with respect to the horizon `Ns`. -/
theorem finiteHorizonValueW_mono_horizon (f : E × F → E) (hf : Continuous f)
    (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (X : NonemptyCompacts E) :
    finiteHorizonValueW f hf W γ α N₁ X ≤ finiteHorizonValueW f hf W γ α N₂ X :=
  kruzhkovMap_mono (finiteHorizonValueV_mono_horizon f hf W γ α hN X)

/-- Upper bound `finiteHorizonValueV ≤ valueV` for every horizon `Ns`. -/
theorem finiteHorizonValueV_le_valueV (f : E × F → E) (hf : Continuous f)
    (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueV f hf W γ α Ns X ≤ valueV f hf W γ α X := by
  rw [finiteHorizonValueV_def, valueV_def]; exact sum_le_tsum (Finset.range (Ns + 1))

/-- Upper bound `finiteHorizonValueW ≤ valueW` for every horizon `Ns`. -/
theorem finiteHorizonValueW_le_valueW (f : E × F → E) (hf : Continuous f)
    (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueW f hf W γ α Ns X ≤ valueW f hf W γ α X := by
  have hW : valueW f hf W γ α X = kruzhkovMap (valueV f hf W γ α X) := by
    rw [valueW_def, valueVReal_def]; rfl
  rw [show finiteHorizonValueW f hf W γ α Ns X = kruzhkovMap (finiteHorizonValueV f hf W γ α Ns X)
    by rfl, hW]
  exact kruzhkovMap_mono (finiteHorizonValueV_le_valueV f hf W γ α Ns X)

/-- Exact convergence $\mathcal{V}_{N_s}(X) \to \mathcal{V}(X)$ as $N_s \to \infty$ for every
nonempty compact set `X`. -/
theorem tendsto_finiteHorizonValueV (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (X : NonemptyCompacts E) :
    Filter.Tendsto (fun Ns : ℕ ↦ finiteHorizonValueV f hf W γ α Ns X)
      Filter.atTop (𝓝 (valueV f hf W γ α X)) := by
  rw [valueV_def]; exact (ENNReal.tendsto_nat_tsum
    (fun k : ℕ ↦ stageCostPsi γ α (reachableSet f hf W X k))).comp (tendsto_add_atTop_nat 1)

/-- Exact convergence $\mathcal{W}_{N_s}(X) \to \mathcal{W}(X)$ in $\mathbb{R}$ as
$N_s \to \infty$ for every nonempty compact set `X`. -/
theorem tendsto_finiteHorizonValueW (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (X : NonemptyCompacts E) :
    Filter.Tendsto (fun Ns : ℕ ↦ finiteHorizonValueW f hf W γ α Ns X)
      Filter.atTop (𝓝 (valueW f hf W γ α X)) := by
  have hW : valueW f hf W γ α X = kruzhkovMap (valueV f hf W γ α X) := by
    rw [valueW_def, valueVReal_def]; rfl
  rw [hW]; exact (continuous_kruzhkovMap.tendsto (valueV f hf W γ α X)).comp
    (tendsto_finiteHorizonValueV f hf W γ α X)

end Topological

section MetricAndNormed

/-- Monotonicity of `finiteHorizonValueV` with respect to set inclusion. -/
theorem finiteHorizonValueV_mono_set {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) {A : Set E} {p : ℝ}
    (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α) (Ns : ℕ)
    {X Y : NonemptyCompacts E} (hXY : (X : Set E) ⊆ (Y : Set E)) :
    finiteHorizonValueV f hf W γ α Ns X ≤ finiteHorizonValueV f hf W γ α Ns Y := by
  rw [finiteHorizonValueV_def, finiteHorizonValueV_def]
  exact Finset.sum_le_sum fun k _ ↦ stageCostPsi_mono γ hα (reachableSet_mono f hf W hXY k)

/-- Monotonicity of `finiteHorizonValueW` with respect to set inclusion. -/
theorem finiteHorizonValueW_mono_set {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) {A : Set E} {p : ℝ}
    (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α) (Ns : ℕ)
    {X Y : NonemptyCompacts E} (hXY : (X : Set E) ⊆ (Y : Set E)) :
    finiteHorizonValueW f hf W γ α Ns X ≤ finiteHorizonValueW f hf W γ α Ns Y :=
  kruzhkovMap_mono (finiteHorizonValueV_mono_set f hf W γ hα Ns hXY)

/-- Agreement `(finiteHorizonValueV ...).toReal = finiteHorizonValueVReal ...` whenever all
reachable sets up to step `Ns` remain in `compactSubsets Xcal`. -/
theorem toReal_finiteHorizonValueV_of_forall_mem_compactSubsets {E F : Type*}
    [PseudoMetricSpace E] [TopologicalSpace F] {f : E × F → E} (hf : Continuous f)
    (W : NonemptyCompacts F) {Xcal A : Set E} {p : ℝ} {γ : E → ENNReal} {α : E → ℝ}
    (hγ : IsAdmissibleGamma Xcal γ) (hα : IsAdmissibleAlpha A p α) {Ns : ℕ}
    {X : NonemptyCompacts E}
    (hsafe : ∀ k ≤ Ns, reachableSet f hf W X k ∈ compactSubsets Xcal) :
    (finiteHorizonValueV f hf W γ α Ns X).toReal = finiteHorizonValueVReal f hf W γ α Ns X := by
  have hofReal : finiteHorizonValueV f hf W γ α Ns X =
      ENNReal.ofReal (finiteHorizonValueVReal f hf W γ α Ns X) := by
    rw [finiteHorizonValueV_def, finiteHorizonValueVReal_def, ENNReal.ofReal_sum_of_nonneg]
    · exact Finset.sum_congr rfl fun k hk ↦ stageCostPsi_eq_ofReal_of_mem_compactSubsets hγ α
        (hsafe k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    · exact fun k hk ↦ stageCostPsiReal_nonneg hγ hα
        (hsafe k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  rw [hofReal, ENNReal.toReal_ofReal]
  rw [finiteHorizonValueVReal_def]
  exact Finset.sum_nonneg fun k hk ↦
    stageCostPsiReal_nonneg hγ hα (hsafe k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- On `compactSubsets (safeRobustDOUA f W Xcal A)`, `(finiteHorizonValueV ...).toReal` agrees
with `finiteHorizonValueVReal` for every horizon `Ns`. -/
theorem toReal_finiteHorizonValueV_of_mem_compactSubsets_safeRobustDOUA {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F] {f : E × F → E}
    (hf : Continuous f) (W : NonemptyCompacts F) {Xcal : Set E} (hXopen : IsOpen Xcal)
    {A : NonemptyCompacts E} (hAX : A ∈ compactSubsets Xcal) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha (A : Set E) p α) (Ns : ℕ) {X : NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) :
    (finiteHorizonValueV f hf W γ α Ns X).toReal = finiteHorizonValueVReal f hf W γ α Ns X :=
  toReal_finiteHorizonValueV_of_forall_mem_compactSubsets hf W hγ hα fun k _ ↦
    compactSubsets_mono (safeRobustDOUA_subset_safeSet W.nonempty)
      (reachableSet_mem_compactSubsets_safeRobustDOUA hf W hXopen hAX hstab hX k)

/-- On `compactSubsets (safeRobustDOA f W Xcal A)` when `A` is a robust invariant set,
`(finiteHorizonValueV ...).toReal` agrees with `finiteHorizonValueVReal` for every `Ns`. -/
theorem toReal_finiteHorizonValueV_of_mem_compactSubsets_safeRobustDOA {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F] {f : E × F → E}
    (hf : Continuous f) (W : NonemptyCompacts F) {Xcal : Set E} (hXopen : IsOpen Xcal)
    {A : NonemptyCompacts E} (hA : IsRobustInvariantSet f (W : Set F) Xcal A) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha (A : Set E) p α) (Ns : ℕ) {X : NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOA f (W : Set F) Xcal (A : Set E))) :
    (finiteHorizonValueV f hf W γ α Ns X).toReal = finiteHorizonValueVReal f hf W γ α Ns X := by
  rw [safeRobustDOA_eq_safeRobustDOUA hf W hXopen hA hstab] at hX
  exact toReal_finiteHorizonValueV_of_mem_compactSubsets_safeRobustDOUA
    hf W hXopen hA.mem_compactSubsets hstab hγ hα Ns hX

/-- Convergence $\mathcal{V}_{N_s, \mathbb{R}}(X) \to \mathcal{V}_{\mathbb{R}}(X)$ in
$\mathbb{R}$ as $N_s \to \infty$ for every `X ∈ compactSubsets (safeRobustDOUA f W Xcal A)`. -/
theorem tendsto_finiteHorizonValueVReal {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] {f : E × F → E} (hf : Continuous f) (W : NonemptyCompacts F)
    {Xcal : Set E} (hXopen : IsOpen Xcal) {A : NonemptyCompacts E}
    (hAX : A ∈ compactSubsets Xcal) {p : ℝ}
    (hstab : IsUniformlyLocallyLpStable f (W : Set F) Xcal (A : Set E) p)
    {γ : E → ENNReal} {α : E → ℝ} (hγ : IsAdmissibleGamma Xcal γ)
    (hα : IsAdmissibleAlpha (A : Set E) p α) {X : NonemptyCompacts E}
    (hX : X ∈ compactSubsets (safeRobustDOUA f (W : Set F) Xcal (A : Set E))) :
    Filter.Tendsto (fun Ns : ℕ ↦ finiteHorizonValueVReal f hf W γ α Ns X)
      Filter.atTop (𝓝 (valueVReal f hf W γ α X)) := by
  rw [valueVReal_eq_tsum_stageCostPsiReal hf W hXopen hAX hstab hγ hα hX]
  exact (summable_stageCostPsiReal_of_mem_compactSubsets_safeRobustDOUA
    hf W hXopen hAX hstab hγ hα hX).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

end MetricAndNormed

end FiniteHorizonApproximation

/-! ### Approximate Reachable-Set Value Functions and Trajectory Sampling -/

section ApproximateAndSampledReachableSets

/-- Approximate finite-horizon value function
$\tilde{\mathcal{V}}_{N_s}(X) = \sum_{k=0}^{N_s} \Psi(\tilde{\mathcal{R}}(X, k))$ induced by a
family `Rtilde` of compact reachable-set approximations. -/
def approxValueV {E : Type*} [TopologicalSpace E]
    (Rtilde : NonemptyCompacts E → ℕ → NonemptyCompacts E)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) : ENNReal :=
  ∑ k ∈ Finset.range (Ns + 1), stageCostPsi γ α (Rtilde X k)

theorem approxValueV_def {E : Type*} [TopologicalSpace E]
    (Rtilde : NonemptyCompacts E → ℕ → NonemptyCompacts E)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    approxValueV Rtilde γ α Ns X =
      ∑ k ∈ Finset.range (Ns + 1), stageCostPsi γ α (Rtilde X k) := by rfl

/-- Kruzhkov-transformed approximate finite-horizon value function
$\tilde{\mathcal{W}}_{N_s}(X) = 1 - \exp(-\tilde{\mathcal{V}}_{N_s}(X))$ valued in $[0, 1]$. -/
def approxValueW {E : Type*} [TopologicalSpace E]
    (Rtilde : NonemptyCompacts E → ℕ → NonemptyCompacts E)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) : ℝ :=
  if approxValueV Rtilde γ α Ns X = ⊤ then 1
  else 1 - Real.exp (-(approxValueV Rtilde γ α Ns X).toReal)

theorem approxValueW_def {E : Type*} [TopologicalSpace E]
    (Rtilde : NonemptyCompacts E → ℕ → NonemptyCompacts E)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    approxValueW Rtilde γ α Ns X =
      if approxValueV Rtilde γ α Ns X = ⊤ then 1
      else 1 - Real.exp (-(approxValueV Rtilde γ α Ns X).toReal) := by rfl

/-- Nonnegativity `0 ≤ approxValueW Rtilde γ α Ns X`. -/
theorem approxValueW_nonneg {E : Type*} [TopologicalSpace E]
    (Rtilde : NonemptyCompacts E → ℕ → NonemptyCompacts E)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    0 ≤ approxValueW Rtilde γ α Ns X := kruzhkovMap_nonneg _

/-- Upper bound `approxValueW Rtilde γ α Ns X ≤ 1`. -/
theorem approxValueW_le_one {E : Type*} [TopologicalSpace E]
    (Rtilde : NonemptyCompacts E → ℕ → NonemptyCompacts E)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    approxValueW Rtilde γ α Ns X ≤ 1 := kruzhkovMap_le_one _

/-- When `Rtilde = reachableSet f hf W`, `approxValueV` equals `finiteHorizonValueV`. -/
@[simp] theorem approxValueV_eq_finiteHorizonValueV {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    approxValueV (reachableSet f hf W) γ α Ns X = finiteHorizonValueV f hf W γ α Ns X := by
  rw [approxValueV_def, finiteHorizonValueV_def]

/-- When `Rtilde = reachableSet f hf W`, `approxValueW` equals `finiteHorizonValueW`. -/
@[simp] theorem approxValueW_eq_finiteHorizonValueW {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (X : NonemptyCompacts E) :
    approxValueW (reachableSet f hf W) γ α Ns X = finiteHorizonValueW f hf W γ α Ns X := by
  rw [approxValueW_def, finiteHorizonValueW_def, approxValueV_eq_finiteHorizonValueV]

/-- Inner-approximation lower bound `approxValueV ≤ finiteHorizonValueV` when
`Rtilde X k ⊆ reachableSet f hf W X k` for all `k ≤ Ns`. -/
theorem approxValueV_le_finiteHorizonValueV_of_subset {E F : Type*} [PseudoMetricSpace E]
    [TopologicalSpace F] {f : E × F → E} (hf : Continuous f) (W : NonemptyCompacts F)
    {A : Set E} {p : ℝ} (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α)
    {Rtilde : NonemptyCompacts E → ℕ → NonemptyCompacts E} {Ns : ℕ} {X : NonemptyCompacts E}
    (hinner : ∀ k ≤ Ns, (Rtilde X k : Set E) ⊆ (reachableSet f hf W X k : Set E)) :
    approxValueV Rtilde γ α Ns X ≤ finiteHorizonValueV f hf W γ α Ns X := by
  rw [approxValueV_def, finiteHorizonValueV_def]
  exact Finset.sum_le_sum fun k hk ↦
    stageCostPsi_mono γ hα (hinner k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Inner-approximation lower bound `approxValueV ≤ valueV` when
`Rtilde X k ⊆ reachableSet f hf W X k` for all `k ≤ Ns`. -/
theorem approxValueV_le_valueV_of_subset {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F]
    {f : E × F → E} (hf : Continuous f) (W : NonemptyCompacts F) {A : Set E} {p : ℝ}
    (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α)
    {Rtilde : NonemptyCompacts E → ℕ → NonemptyCompacts E} {Ns : ℕ} {X : NonemptyCompacts E}
    (hinner : ∀ k ≤ Ns, (Rtilde X k : Set E) ⊆ (reachableSet f hf W X k : Set E)) :
    approxValueV Rtilde γ α Ns X ≤ valueV f hf W γ α X :=
  (approxValueV_le_finiteHorizonValueV_of_subset hf W γ hα hinner).trans
    (finiteHorizonValueV_le_valueV f hf W γ α Ns X)

/-- Inner-approximation lower bound `approxValueW ≤ finiteHorizonValueW` when
`Rtilde X k ⊆ reachableSet f hf W X k` for all `k ≤ Ns`. -/
theorem approxValueW_le_finiteHorizonValueW_of_subset {E F : Type*} [PseudoMetricSpace E]
    [TopologicalSpace F] {f : E × F → E} (hf : Continuous f) (W : NonemptyCompacts F)
    {A : Set E} {p : ℝ} (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α)
    {Rtilde : NonemptyCompacts E → ℕ → NonemptyCompacts E} {Ns : ℕ} {X : NonemptyCompacts E}
    (hinner : ∀ k ≤ Ns, (Rtilde X k : Set E) ⊆ (reachableSet f hf W X k : Set E)) :
    approxValueW Rtilde γ α Ns X ≤ finiteHorizonValueW f hf W γ α Ns X :=
  kruzhkovMap_mono (approxValueV_le_finiteHorizonValueV_of_subset hf W γ hα hinner)

/-- Inner-approximation lower bound `approxValueW ≤ valueW` when
`Rtilde X k ⊆ reachableSet f hf W X k` for all `k ≤ Ns`. -/
theorem approxValueW_le_valueW_of_subset {E F : Type*} [PseudoMetricSpace E] [TopologicalSpace F]
    {f : E × F → E} (hf : Continuous f) (W : NonemptyCompacts F) {A : Set E} {p : ℝ}
    (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α)
    {Rtilde : NonemptyCompacts E → ℕ → NonemptyCompacts E} {Ns : ℕ} {X : NonemptyCompacts E}
    (hinner : ∀ k ≤ Ns, (Rtilde X k : Set E) ⊆ (reachableSet f hf W X k : Set E)) :
    approxValueW Rtilde γ α Ns X ≤ valueW f hf W γ α X :=
  (approxValueW_le_finiteHorizonValueW_of_subset hf W γ hα hinner).trans
    (finiteHorizonValueW_le_valueW f hf W γ α Ns X)

/-- Outer-approximation upper bound `finiteHorizonValueV ≤ approxValueV` when
`reachableSet f hf W X k ⊆ Rtilde X k` for all `k ≤ Ns`. -/
theorem finiteHorizonValueV_le_approxValueV_of_subset {E F : Type*} [PseudoMetricSpace E]
    [TopologicalSpace F] {f : E × F → E} (hf : Continuous f) (W : NonemptyCompacts F)
    {A : Set E} {p : ℝ} (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α)
    {Rtilde : NonemptyCompacts E → ℕ → NonemptyCompacts E} {Ns : ℕ} {X : NonemptyCompacts E}
    (houter : ∀ k ≤ Ns, (reachableSet f hf W X k : Set E) ⊆ (Rtilde X k : Set E)) :
    finiteHorizonValueV f hf W γ α Ns X ≤ approxValueV Rtilde γ α Ns X := by
  rw [finiteHorizonValueV_def, approxValueV_def]
  exact Finset.sum_le_sum fun k hk ↦
    stageCostPsi_mono γ hα (houter k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Outer-approximation upper bound `finiteHorizonValueW ≤ approxValueW` when
`reachableSet f hf W X k ⊆ Rtilde X k` for all `k ≤ Ns`. -/
theorem finiteHorizonValueW_le_approxValueW_of_subset {E F : Type*} [PseudoMetricSpace E]
    [TopologicalSpace F] {f : E × F → E} (hf : Continuous f) (W : NonemptyCompacts F)
    {A : Set E} {p : ℝ} (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α)
    {Rtilde : NonemptyCompacts E → ℕ → NonemptyCompacts E} {Ns : ℕ} {X : NonemptyCompacts E}
    (houter : ∀ k ≤ Ns, (reachableSet f hf W X k : Set E) ⊆ (Rtilde X k : Set E)) :
    finiteHorizonValueW f hf W γ α Ns X ≤ approxValueW Rtilde γ α Ns X :=
  kruzhkovMap_mono (finiteHorizonValueV_le_approxValueV_of_subset hf W γ hα houter)

/-- Raw trajectory-sampled reachable set
$\tilde{\mathcal{R}}(\{x\}, k) = \bigcup_{j \in \iota} \{\varphi_x^{\pi^{(j)}}(k)\}$. -/
def sampledReachableSetRaw {E F ι : Type*} (f : E × F → E) (π : ι → ℕ → F) (x : E) (k : ℕ) :
    Set E := ⋃ j : ι, {trajectory f x (π j) k}

theorem sampledReachableSetRaw_def {E F ι : Type*} (f : E × F → E) (π : ι → ℕ → F) (x : E)
    (k : ℕ) : sampledReachableSetRaw f π x k = ⋃ j : ι, {trajectory f x (π j) k} := by rfl

@[simp, grind =] theorem mem_sampledReachableSetRaw {E F ι : Type*} {f : E × F → E}
    {π : ι → ℕ → F} {x y : E} {k : ℕ} :
    y ∈ sampledReachableSetRaw f π x k ↔ ∃ j : ι, y = trajectory f x (π j) k := by
  simp only [sampledReachableSetRaw_def, Set.mem_iUnion, Set.mem_singleton_iff]

/-- Compactness of `sampledReachableSetRaw` for any finite index type `ι`. -/
theorem isCompact_sampledReachableSetRaw {E F ι : Type*} [TopologicalSpace E] [Finite ι]
    (f : E × F → E) (π : ι → ℕ → F) (x : E) (k : ℕ) :
    IsCompact (sampledReachableSetRaw f π x k) :=
  (Set.finite_iUnion fun _ ↦ Set.finite_singleton _).isCompact

/-- Nonemptiness of `sampledReachableSetRaw` for any nonempty index type `ι`. -/
theorem nonempty_sampledReachableSetRaw {E F ι : Type*} [Nonempty ι] (f : E × F → E)
    (π : ι → ℕ → F) (x : E) (k : ℕ) : (sampledReachableSetRaw f π x k).Nonempty :=
  let ⟨j₀⟩ := ‹Nonempty ι›; ⟨trajectory f x (π j₀) k, mem_sampledReachableSetRaw.mpr ⟨j₀, rfl⟩⟩

/-- Trajectory-sampled reachable set $\tilde{\mathcal{R}}(\{x\}, k)$ packaged in
`NonemptyCompacts E`. -/
def sampledReachableSet {E F ι : Type*} [TopologicalSpace E] [Fintype ι] [Nonempty ι]
    (f : E × F → E) (π : ι → ℕ → F) (x : E) (k : ℕ) : NonemptyCompacts E where
  carrier := sampledReachableSetRaw f π x k
  isCompact' := isCompact_sampledReachableSetRaw f π x k
  nonempty' := nonempty_sampledReachableSetRaw f π x k

@[simp, grind =] theorem coe_sampledReachableSet {E F ι : Type*} [TopologicalSpace E] [Fintype ι]
    [Nonempty ι] (f : E × F → E) (π : ι → ℕ → F) (x : E) (k : ℕ) :
    ((sampledReachableSet f π x k : NonemptyCompacts E) : Set E) =
      sampledReachableSetRaw f π x k := by rfl

/-- At step `0`, `sampledReachableSet f π x 0 = singletonCompact x`. -/
@[simp] theorem sampledReachableSet_zero {E F ι : Type*} [TopologicalSpace E] [Fintype ι]
    [Nonempty ι] (f : E × F → E) (π : ι → ℕ → F) (x : E) :
    sampledReachableSet f π x 0 = singletonCompact x := by
  ext y; simp [coe_sampledReachableSet]

/-- Admissible disturbance realizations yield an inner approximation
`sampledReachableSet f π x k ⊆ reachableSet f hf W (singletonCompact x) k`. -/
theorem sampledReachableSet_subset_reachableSet {E F ι : Type*} [TopologicalSpace E]
    [TopologicalSpace F] [Fintype ι] [Nonempty ι] {f : E × F → E} (hf : Continuous f)
    (W : NonemptyCompacts F) {π : ι → ℕ → F}
    (hπ : ∀ j : ι, IsAdmissibleDisturbance (W : Set F) (π j)) (x : E) (k : ℕ) :
    (sampledReachableSet f π x k : Set E) ⊆
      (reachableSet f hf W (singletonCompact x) k : Set E) := by
  rintro y hy; obtain ⟨j, rfl⟩ := mem_sampledReachableSetRaw.mp hy
  rw [coe_reachableSet, coe_singletonCompact, mem_reachableSetRaw]
  exact ⟨x, Set.mem_singleton x, π j, hπ j, rfl⟩

/-- Trajectory-sampled finite-horizon value function on states `x : E`. -/
def sampledApproxValueV {E F ι : Type*} [TopologicalSpace E] [Fintype ι] [Nonempty ι]
    (f : E × F → E) (π : ι → ℕ → F) (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (x : E) : ENNReal :=
  ∑ k ∈ Finset.range (Ns + 1), stageCostPsi γ α (sampledReachableSet f π x k)

theorem sampledApproxValueV_def {E F ι : Type*} [TopologicalSpace E] [Fintype ι] [Nonempty ι]
    (f : E × F → E) (π : ι → ℕ → F) (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (x : E) :
    sampledApproxValueV f π γ α Ns x =
      ∑ k ∈ Finset.range (Ns + 1), stageCostPsi γ α (sampledReachableSet f π x k) := by rfl

/-- Trajectory-sampled Kruzhkov value function on states `x : E`. -/
def sampledApproxValueW {E F ι : Type*} [TopologicalSpace E] [Fintype ι] [Nonempty ι]
    (f : E × F → E) (π : ι → ℕ → F) (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (x : E) : ℝ :=
  if sampledApproxValueV f π γ α Ns x = ⊤ then 1
  else 1 - Real.exp (-(sampledApproxValueV f π γ α Ns x).toReal)

theorem sampledApproxValueW_def {E F ι : Type*} [TopologicalSpace E] [Fintype ι] [Nonempty ι]
    (f : E × F → E) (π : ι → ℕ → F) (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (x : E) :
    sampledApproxValueW f π γ α Ns x =
      if sampledApproxValueV f π γ α Ns x = ⊤ then 1
      else 1 - Real.exp (-(sampledApproxValueV f π γ α Ns x).toReal) := by rfl

/-- Specialization of `approxValueV` with `Rtilde := fun _ k ↦ sampledReachableSet f π x k`
agrees with `sampledApproxValueV`. -/
theorem approxValueV_sampledReachableSet {E F ι : Type*} [TopologicalSpace E] [Fintype ι]
    [Nonempty ι] (f : E × F → E) (π : ι → ℕ → F) (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ)
    (x : E) :
    approxValueV (fun _ k ↦ sampledReachableSet f π x k) γ α Ns (singletonCompact x) =
      sampledApproxValueV f π γ α Ns x := by
  rw [approxValueV_def, sampledApproxValueV_def]

/-- Specialization of `approxValueW` with `Rtilde := fun _ k ↦ sampledReachableSet f π x k`
agrees with `sampledApproxValueW`. -/
theorem approxValueW_sampledReachableSet {E F ι : Type*} [TopologicalSpace E] [Fintype ι]
    [Nonempty ι] (f : E × F → E) (π : ι → ℕ → F) (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ)
    (x : E) :
    approxValueW (fun _ k ↦ sampledReachableSet f π x k) γ α Ns (singletonCompact x) =
      sampledApproxValueW f π γ α Ns x := by
  rw [approxValueW_def, sampledApproxValueW_def, approxValueV_sampledReachableSet]

/-- Lower bound `sampledApproxValueV ≤ finiteHorizonValueV` under admissible disturbances. -/
theorem sampledApproxValueV_le_finiteHorizonValueV {E F ι : Type*} [PseudoMetricSpace E]
    [TopologicalSpace F] [Fintype ι] [Nonempty ι] {f : E × F → E} (hf : Continuous f)
    (W : NonemptyCompacts F) {A : Set E} {p : ℝ} (γ : E → ENNReal) {α : E → ℝ}
    (hα : IsAdmissibleAlpha A p α) {π : ι → ℕ → F}
    (hπ : ∀ j : ι, IsAdmissibleDisturbance (W : Set F) (π j)) (Ns : ℕ) (x : E) :
    sampledApproxValueV f π γ α Ns x ≤
      finiteHorizonValueV f hf W γ α Ns (singletonCompact x) := by
  rw [sampledApproxValueV_def, finiteHorizonValueV_def]
  exact Finset.sum_le_sum fun k _ ↦
    stageCostPsi_mono γ hα (sampledReachableSet_subset_reachableSet hf W hπ x k)

/-- Lower bound `sampledApproxValueV ≤ valueV` under admissible disturbances. -/
theorem sampledApproxValueV_le_valueV {E F ι : Type*} [PseudoMetricSpace E] [TopologicalSpace F]
    [Fintype ι] [Nonempty ι] {f : E × F → E} (hf : Continuous f) (W : NonemptyCompacts F)
    {A : Set E} {p : ℝ} (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α)
    {π : ι → ℕ → F} (hπ : ∀ j : ι, IsAdmissibleDisturbance (W : Set F) (π j)) (Ns : ℕ) (x : E) :
    sampledApproxValueV f π γ α Ns x ≤ valueV f hf W γ α (singletonCompact x) :=
  (sampledApproxValueV_le_finiteHorizonValueV hf W γ hα hπ Ns x).trans
    (finiteHorizonValueV_le_valueV f hf W γ α Ns (singletonCompact x))

/-- Lower bound `sampledApproxValueW ≤ finiteHorizonValueW` under admissible disturbances. -/
theorem sampledApproxValueW_le_finiteHorizonValueW {E F ι : Type*} [PseudoMetricSpace E]
    [TopologicalSpace F] [Fintype ι] [Nonempty ι] {f : E × F → E} (hf : Continuous f)
    (W : NonemptyCompacts F) {A : Set E} {p : ℝ} (γ : E → ENNReal) {α : E → ℝ}
    (hα : IsAdmissibleAlpha A p α) {π : ι → ℕ → F}
    (hπ : ∀ j : ι, IsAdmissibleDisturbance (W : Set F) (π j)) (Ns : ℕ) (x : E) :
    sampledApproxValueW f π γ α Ns x ≤
      finiteHorizonValueW f hf W γ α Ns (singletonCompact x) :=
  kruzhkovMap_mono (sampledApproxValueV_le_finiteHorizonValueV hf W γ hα hπ Ns x)

/-- Lower bound `sampledApproxValueW ≤ valueW` under admissible disturbances. -/
theorem sampledApproxValueW_le_valueW {E F ι : Type*} [PseudoMetricSpace E] [TopologicalSpace F]
    [Fintype ι] [Nonempty ι] {f : E × F → E} (hf : Continuous f) (W : NonemptyCompacts F)
    {A : Set E} {p : ℝ} (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α)
    {π : ι → ℕ → F} (hπ : ∀ j : ι, IsAdmissibleDisturbance (W : Set F) (π j)) (Ns : ℕ) (x : E) :
    sampledApproxValueW f π γ α Ns x ≤ valueW f hf W γ α (singletonCompact x) :=
  (sampledApproxValueW_le_finiteHorizonValueW hf W γ hα hπ Ns x).trans
    (finiteHorizonValueW_le_valueW f hf W γ α Ns (singletonCompact x))

/-- Under a singleton disturbance set `(W : Set F) = {w₀}`, `reachableSet f hf W {x} k` reduces
to the singleton trajectory point `singletonCompact (trajectory f x (fun _ ↦ w₀) k)`. -/
theorem reachableSet_singletonCompact_of_singleton_disturbance {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E) (hf : Continuous f)
    {W : NonemptyCompacts F} {w₀ : F} (hW : (W : Set F) = {w₀}) (x : E) (k : ℕ) :
    reachableSet f hf W (singletonCompact x) k =
      singletonCompact (trajectory f x (fun _ ↦ w₀) k) := by
  ext y
  rw [coe_reachableSet, coe_singletonCompact, coe_singletonCompact, mem_reachableSetRaw,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x', hx', π', hπ', rfl⟩
    rw [Set.mem_singleton_iff.mp hx', show π' = fun _ ↦ w₀ from funext fun m ↦
      Set.mem_singleton_iff.mp (hW ▸ (isAdmissibleDisturbance_def _ _).mp hπ' m)]
  · rintro rfl
    exact ⟨x, Set.mem_singleton x, fun _ ↦ w₀,
      (isAdmissibleDisturbance_def _ _).mpr fun _ ↦ hW ▸ Set.mem_singleton w₀, rfl⟩

/-- Exactness of trajectory-sampled reachable sets when `(W : Set F) = {w₀}` and
`∀ j k, π j k = w₀`. -/
theorem sampledReachableSet_eq_reachableSet_of_const_disturbance {E F ι : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [Fintype ι] [Nonempty ι] (f : E × F → E)
    (hf : Continuous f) {W : NonemptyCompacts F} {w₀ : F} (hW : (W : Set F) = {w₀})
    {π : ι → ℕ → F} (hπ : ∀ j k, π j k = w₀) (x : E) (k : ℕ) :
    sampledReachableSet f π x k = reachableSet f hf W (singletonCompact x) k := by
  rw [reachableSet_singletonCompact_of_singleton_disturbance f hf hW x k]
  ext y
  rw [coe_sampledReachableSet, coe_singletonCompact, mem_sampledReachableSetRaw,
    Set.mem_singleton_iff]
  have hfun : ∀ j : ι, π j = fun _ ↦ w₀ := fun j ↦ funext (hπ j)
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  exact ⟨fun ⟨j, hj⟩ ↦ by rwa [hfun j] at hj, fun hy ↦ ⟨j₀, by rwa [hfun j₀]⟩⟩

/-- Exactness of trajectory-sampled reachable sets for any family of `W`-admissible disturbances
when `(W : Set F) = {w₀}`. -/
theorem sampledReachableSet_eq_reachableSet_of_singleton_disturbance {E F ι : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [Fintype ι] [Nonempty ι] (f : E × F → E)
    (hf : Continuous f) {W : NonemptyCompacts F} {w₀ : F} (hW : (W : Set F) = {w₀})
    {π : ι → ℕ → F} (hπ : ∀ j : ι, IsAdmissibleDisturbance (W : Set F) (π j)) (x : E) (k : ℕ) :
    sampledReachableSet f π x k = reachableSet f hf W (singletonCompact x) k :=
  sampledReachableSet_eq_reachableSet_of_const_disturbance f hf hW
    (fun j m ↦ Set.mem_singleton_iff.mp (hW ▸ (isAdmissibleDisturbance_def _ _).mp (hπ j) m)) x k

/-- Exactness of `sampledApproxValueV` relative to `finiteHorizonValueV` under a singleton
disturbance `{w₀}`. -/
theorem sampledApproxValueV_eq_finiteHorizonValueV_of_const_disturbance {E F ι : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [Fintype ι] [Nonempty ι] (f : E × F → E)
    (hf : Continuous f) {W : NonemptyCompacts F} {w₀ : F} (hW : (W : Set F) = {w₀})
    {π : ι → ℕ → F} (hπ : ∀ j k, π j k = w₀) (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (x : E) :
    sampledApproxValueV f π γ α Ns x =
      finiteHorizonValueV f hf W γ α Ns (singletonCompact x) := by
  rw [sampledApproxValueV_def, finiteHorizonValueV_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [sampledReachableSet_eq_reachableSet_of_const_disturbance f hf hW hπ x k]

/-- Exactness of `sampledApproxValueW` relative to `finiteHorizonValueW` under a singleton
disturbance `{w₀}`. -/
theorem sampledApproxValueW_eq_finiteHorizonValueW_of_const_disturbance {E F ι : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [Fintype ι] [Nonempty ι] (f : E × F → E)
    (hf : Continuous f) {W : NonemptyCompacts F} {w₀ : F} (hW : (W : Set F) = {w₀})
    {π : ι → ℕ → F} (hπ : ∀ j k, π j k = w₀) (γ : E → ENNReal) (α : E → ℝ) (Ns : ℕ) (x : E) :
    sampledApproxValueW f π γ α Ns x =
      finiteHorizonValueW f hf W γ α Ns (singletonCompact x) := by
  rw [sampledApproxValueW_def, finiteHorizonValueW_def,
    sampledApproxValueV_eq_finiteHorizonValueV_of_const_disturbance f hf hW hπ γ α Ns x]

end ApproximateAndSampledReachableSets

/-! ### Set Embeddings, Concrete Realizations, and Conservative Outer Approximations -/

section SetEmbeddingsAndOuterApproximation

/-- Family $\mathcal{S} = \{\{x\} : x \in E\} \cup \{F(\{x\}) : x \in E\}$ of singletons and
one-step reachable sets from singletons. -/
def oneStepSetFamily {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) : Set (NonemptyCompacts E) :=
  Set.range singletonCompact ∪ Set.range (fun x : E ↦ setMap f hf W (singletonCompact x))

theorem oneStepSetFamily_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) :
    oneStepSetFamily f hf W = Set.range singletonCompact ∪
      Set.range (fun x : E ↦ setMap f hf W (singletonCompact x)) := by rfl

@[simp] theorem mem_oneStepSetFamily {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → E} {hf : Continuous f} {W : NonemptyCompacts F} {K : NonemptyCompacts E} :
    K ∈ oneStepSetFamily f hf W ↔
      (∃ x : E, singletonCompact x = K) ∨ (∃ x : E, setMap f hf W (singletonCompact x) = K) := by
  simp [oneStepSetFamily_def]

/-- Every singleton compact `singletonCompact x` belongs to `oneStepSetFamily f hf W`. -/
theorem singletonCompact_mem_oneStepSetFamily {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) (x : E) :
    singletonCompact x ∈ oneStepSetFamily f hf W := Or.inl ⟨x, rfl⟩

/-- Every one-step reachable set `setMap f hf W (singletonCompact x)` belongs to
`oneStepSetFamily f hf W`. -/
theorem setMap_singletonCompact_mem_oneStepSetFamily {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) (x : E) :
    setMap f hf W (singletonCompact x) ∈ oneStepSetFamily f hf W := Or.inr ⟨x, rfl⟩

/-- Structural injectivity condition on a set-representation map `T` over `oneStepSetFamily`. -/
def IsInjectiveSetEmbedding {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    {G : Type*} (T : NonemptyCompacts E → G) : Prop :=
  Set.InjOn T (oneStepSetFamily f hf W)

theorem isInjectiveSetEmbedding_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    {G : Type*} (T : NonemptyCompacts E → G) :
    IsInjectiveSetEmbedding f hf W T = Set.InjOn T (oneStepSetFamily f hf W) := by rfl

@[simp, grind =] theorem isInjectiveSetEmbedding_iff {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {f : E × F → E} {hf : Continuous f} {W : NonemptyCompacts F}
    {G : Type*} {T : NonemptyCompacts E → G} :
    IsInjectiveSetEmbedding f hf W T ↔ Set.InjOn T (oneStepSetFamily f hf W) := Iff.rfl

/-- When `(W : Set F) = {w₀}`, `setMap f hf W (singletonCompact x)` equals
`singletonCompact (f (x, w₀))`. -/
theorem setMap_singletonCompact_of_singleton_disturbance {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] (f : E × F → E) (hf : Continuous f) {W : NonemptyCompacts F} {w₀ : F}
    (hW : (W : Set F) = {w₀}) (x : E) :
    setMap f hf W (singletonCompact x) = singletonCompact (f (x, w₀)) := by
  ext z; simp [coe_setMap, hW]

/-- When `(W : Set F) = {w₀}`, `oneStepSetFamily f hf W = Set.range singletonCompact`. -/
theorem oneStepSetFamily_eq_range_singletonCompact_of_singleton_disturbance {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E) (hf : Continuous f)
    {W : NonemptyCompacts F} {w₀ : F} (hW : (W : Set F) = {w₀}) :
    oneStepSetFamily f hf W = Set.range singletonCompact := by
  rw [oneStepSetFamily_def, Set.union_eq_left]
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [setMap_singletonCompact_of_singleton_disturbance f hf hW x]
  exact ⟨f (x, w₀), rfl⟩

/-- Coordinatewise supremum map `K ↦ (sup_{x ∈ K} x_i)_i` on `NonemptyCompacts (Fin n → ℝ)`. -/
def coordSupMap {n : ℕ} (K : NonemptyCompacts (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ supOnCompact (fun x : Fin n → ℝ ↦ x i) K

theorem coordSupMap_def {n : ℕ} (K : NonemptyCompacts (Fin n → ℝ)) :
    coordSupMap K = fun i ↦ supOnCompact (fun x : Fin n → ℝ ↦ x i) K := by rfl

@[simp, grind =] theorem coordSupMap_apply {n : ℕ} (K : NonemptyCompacts (Fin n → ℝ))
    (i : Fin n) : coordSupMap K i = supOnCompact (fun x : Fin n → ℝ ↦ x i) K := by rfl

/-- On singletons `{x}`, `coordSupMap` returns `x`. -/
@[simp] theorem coordSupMap_singletonCompact {n : ℕ} (x : Fin n → ℝ) :
    coordSupMap (singletonCompact x) = x := by ext i; simp [coordSupMap_apply]

/-- Global Hausdorff continuity of `coordSupMap`. -/
@[continuity, fun_prop] theorem continuous_coordSupMap {n : ℕ} :
    Continuous (coordSupMap (n := n)) :=
  continuous_pi fun i ↦ continuous_supOnCompact (continuous_apply i)

/-- Under a singleton disturbance set `(W : Set F) = {w₀}`, `coordSupMap` satisfies
`IsInjectiveSetEmbedding`. -/
theorem isInjectiveSetEmbedding_coordSupMap_of_singleton_disturbance {n : ℕ} {F : Type*}
    [TopologicalSpace F] (f : (Fin n → ℝ) × F → (Fin n → ℝ)) (hf : Continuous f)
    {W : NonemptyCompacts F} {w₀ : F} (hW : (W : Set F) = {w₀}) :
    IsInjectiveSetEmbedding f hf W (coordSupMap (n := n)) := by
  rw [isInjectiveSetEmbedding_iff,
    oneStepSetFamily_eq_range_singletonCompact_of_singleton_disturbance f hf hW]
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hEq
  rw [coordSupMap_singletonCompact, coordSupMap_singletonCompact] at hEq; rw [hEq]

/-- Nonempty compact hyper-interval `[a, b]` in `Fin n → ℝ` for `a ≤ b`. -/
def hyperRectCompact {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) : NonemptyCompacts (Fin n → ℝ) where
  carrier := hyperRect a b
  isCompact' := isCompact_hyperRect a b
  nonempty' := nonempty_hyperRect_of_le hab

@[simp, grind =] theorem coe_hyperRectCompact {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    ((hyperRectCompact hab : NonemptyCompacts (Fin n → ℝ)) : Set (Fin n → ℝ)) =
      hyperRect a b := by rfl

/-- Every singleton compact `singletonCompact x` equals `hyperRectCompact (le_rfl : x ≤ x)`. -/
theorem singletonCompact_eq_hyperRectCompact {n : ℕ} (x : Fin n → ℝ) :
    singletonCompact x = hyperRectCompact (le_rfl : x ≤ x) := by
  ext y; simp [coe_hyperRectCompact, hyperRect_def]

/-- Center `(a + b) / 2` of a closed hyper-interval `[a, b]`. -/
def hyperRectCenter {n : ℕ} (a b : Fin n → ℝ) : Fin n → ℝ := fun i ↦ (a i + b i) / 2

theorem hyperRectCenter_def {n : ℕ} (a b : Fin n → ℝ) :
    hyperRectCenter a b = fun i ↦ (a i + b i) / 2 := by rfl

@[simp, grind =] theorem hyperRectCenter_apply {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    hyperRectCenter a b i = (a i + b i) / 2 := by rfl

/-- Radius `(b - a) / 2` of a closed hyper-interval `[a, b]`. -/
def hyperRectRadius {n : ℕ} (a b : Fin n → ℝ) : Fin n → ℝ := fun i ↦ (b i - a i) / 2

theorem hyperRectRadius_def {n : ℕ} (a b : Fin n → ℝ) :
    hyperRectRadius a b = fun i ↦ (b i - a i) / 2 := by rfl

@[simp, grind =] theorem hyperRectRadius_apply {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    hyperRectRadius a b i = (b i - a i) / 2 := by rfl

/-- Coordinatewise minimum vector `i ↦ -sup_{x ∈ K} (-x_i)` of `K : NonemptyCompacts (Fin n → ℝ)`.
-/
def compactBoxLower {n : ℕ} (K : NonemptyCompacts (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ -supOnCompact (fun x : Fin n → ℝ ↦ -x i) K

theorem compactBoxLower_def {n : ℕ} (K : NonemptyCompacts (Fin n → ℝ)) :
    compactBoxLower K = fun i ↦ -supOnCompact (fun x : Fin n → ℝ ↦ -x i) K := by rfl

@[simp, grind =] theorem compactBoxLower_apply {n : ℕ} (K : NonemptyCompacts (Fin n → ℝ))
    (i : Fin n) : compactBoxLower K i = -supOnCompact (fun x : Fin n → ℝ ↦ -x i) K := by rfl

/-- Coordinatewise maximum vector `i ↦ sup_{x ∈ K} x_i` of `K : NonemptyCompacts (Fin n → ℝ)`. -/
def compactBoxUpper {n : ℕ} (K : NonemptyCompacts (Fin n → ℝ)) : Fin n → ℝ :=
  fun i ↦ supOnCompact (fun x : Fin n → ℝ ↦ x i) K

theorem compactBoxUpper_def {n : ℕ} (K : NonemptyCompacts (Fin n → ℝ)) :
    compactBoxUpper K = fun i ↦ supOnCompact (fun x : Fin n → ℝ ↦ x i) K := by rfl

@[simp, grind =] theorem compactBoxUpper_apply {n : ℕ} (K : NonemptyCompacts (Fin n → ℝ))
    (i : Fin n) : compactBoxUpper K i = supOnCompact (fun x : Fin n → ℝ ↦ x i) K := by rfl

/-- Continuity of `compactBoxLower` with respect to the Hausdorff distance. -/
@[continuity, fun_prop] theorem continuous_compactBoxLower {n : ℕ} :
    Continuous (compactBoxLower (n := n)) :=
  continuous_pi fun i ↦ (continuous_supOnCompact (continuous_apply i).neg).neg

/-- Continuity of `compactBoxUpper` with respect to the Hausdorff distance. -/
@[continuity, fun_prop] theorem continuous_compactBoxUpper {n : ℕ} :
    Continuous (compactBoxUpper (n := n)) :=
  continuous_pi fun i ↦ continuous_supOnCompact (continuous_apply i)

/-- `compactBoxLower` recovers `a` on `hyperRectCompact hab`. -/
@[simp] theorem compactBoxLower_hyperRectCompact {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    compactBoxLower (hyperRectCompact hab) = a := by
  ext i; rw [compactBoxLower_apply]
  have hcont : ContinuousOn (fun x : Fin n → ℝ ↦ -x i)
      (hyperRectCompact hab : Set (Fin n → ℝ)) := (continuous_apply i).neg.continuousOn
  have ha_mem : a ∈ (hyperRectCompact hab : Set (Fin n → ℝ)) := by
    rw [coe_hyperRectCompact, mem_hyperRect]; exact ⟨le_rfl, hab⟩
  have hsup : supOnCompact (fun x : Fin n → ℝ ↦ -x i) (hyperRectCompact hab) = -a i := by
    refine le_antisymm ?_ (le_supOnCompact hcont ha_mem)
    rw [supOnCompact_le_iff hcont]; intro x hx
    rw [coe_hyperRectCompact, mem_hyperRect] at hx; exact neg_le_neg (hx.1 i)
  rw [hsup, neg_neg]

/-- `compactBoxUpper` recovers `b` on `hyperRectCompact hab`. -/
@[simp] theorem compactBoxUpper_hyperRectCompact {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    compactBoxUpper (hyperRectCompact hab) = b := by
  ext i; rw [compactBoxUpper_apply]
  have hcont : ContinuousOn (fun x : Fin n → ℝ ↦ x i)
      (hyperRectCompact hab : Set (Fin n → ℝ)) := (continuous_apply i).continuousOn
  have hb_mem : b ∈ (hyperRectCompact hab : Set (Fin n → ℝ)) := by
    rw [coe_hyperRectCompact, mem_hyperRect]; exact ⟨hab, le_rfl⟩
  refine le_antisymm ?_ (le_supOnCompact hcont hb_mem)
  rw [supOnCompact_le_iff hcont]; intro x hx
  rw [coe_hyperRectCompact, mem_hyperRect] at hx; exact hx.2 i

/-- Center-radius set embedding `K ↦ [center(K); radius(K)]` into `Fin (n + n) → ℝ`. -/
def hyperRectCenterRadiusEmbedding {n : ℕ} (K : NonemptyCompacts (Fin n → ℝ)) :
    Fin (n + n) → ℝ :=
  Fin.append (hyperRectCenter (compactBoxLower K) (compactBoxUpper K))
    (hyperRectRadius (compactBoxLower K) (compactBoxUpper K))

theorem hyperRectCenterRadiusEmbedding_def {n : ℕ} (K : NonemptyCompacts (Fin n → ℝ)) :
    hyperRectCenterRadiusEmbedding K =
      Fin.append (hyperRectCenter (compactBoxLower K) (compactBoxUpper K))
        (hyperRectRadius (compactBoxLower K) (compactBoxUpper K)) := by rfl

@[simp] theorem hyperRectCenterRadiusEmbedding_castAdd {n : ℕ}
    (K : NonemptyCompacts (Fin n → ℝ)) (i : Fin n) :
    hyperRectCenterRadiusEmbedding K (Fin.castAdd n i) =
      hyperRectCenter (compactBoxLower K) (compactBoxUpper K) i :=
  Fin.append_left _ _ i

@[simp] theorem hyperRectCenterRadiusEmbedding_addNat {n : ℕ}
    (K : NonemptyCompacts (Fin n → ℝ)) (i : Fin n) :
    hyperRectCenterRadiusEmbedding K (i.addNat n) =
      hyperRectRadius (compactBoxLower K) (compactBoxUpper K) i := by
  rw [← Fin.natAdd_eq_addNat]
  exact Fin.append_right _ _ i

theorem hyperRectCenterRadiusEmbedding_natAdd {n : ℕ}
    (K : NonemptyCompacts (Fin n → ℝ)) (i : Fin n) :
    hyperRectCenterRadiusEmbedding K (Fin.natAdd n i) =
      hyperRectRadius (compactBoxLower K) (compactBoxUpper K) i :=
  Fin.append_right _ _ i

/-- Global Hausdorff continuity of `hyperRectCenterRadiusEmbedding`. -/
@[continuity, fun_prop] theorem continuous_hyperRectCenterRadiusEmbedding {n : ℕ} :
    Continuous (hyperRectCenterRadiusEmbedding (n := n)) := by
  refine continuous_pi fun j ↦ Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp only [hyperRectCenterRadiusEmbedding_castAdd, hyperRectCenter_apply]
    exact (((continuous_apply i).comp continuous_compactBoxLower).add
      ((continuous_apply i).comp continuous_compactBoxUpper)).div_const 2
  · simp only [hyperRectCenterRadiusEmbedding_natAdd, hyperRectRadius_apply]
    exact (((continuous_apply i).comp continuous_compactBoxUpper).sub
      ((continuous_apply i).comp continuous_compactBoxLower)).div_const 2

private lemma eq_of_hyperRectCenterRadiusEmbedding_eq {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n → ℝ}
    (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂)
    (hEq : hyperRectCenterRadiusEmbedding (hyperRectCompact hab₁) =
      hyperRectCenterRadiusEmbedding (hyperRectCompact hab₂)) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hcomp : ∀ i : Fin n, a₁ i = a₂ i ∧ b₁ i = b₂ i := fun i ↦ by
    have hc := congrFun hEq (Fin.castAdd n i)
    have hr := congrFun hEq (Fin.natAdd n i)
    simp only [hyperRectCenterRadiusEmbedding_castAdd, hyperRectCenterRadiusEmbedding_natAdd,
      compactBoxLower_hyperRectCompact, compactBoxUpper_hyperRectCompact,
      hyperRectCenter_apply, hyperRectRadius_apply] at hc hr
    exact ⟨by linarith, by linarith⟩
  exact ⟨funext fun i ↦ (hcomp i).1, funext fun i ↦ (hcomp i).2⟩

/-- Injectivity of `hyperRectCenterRadiusEmbedding` on all compact hyper-intervals. -/
theorem injOn_hyperRectCenterRadiusEmbedding {n : ℕ} :
    Set.InjOn (hyperRectCenterRadiusEmbedding (n := n))
      {K | ∃ a b : Fin n → ℝ, ∃ hab : a ≤ b, K = hyperRectCompact hab} := by
  rintro _ ⟨a₁, b₁, hab₁, rfl⟩ _ ⟨a₂, b₂, hab₂, rfl⟩ hEq
  obtain ⟨ha, hb⟩ := eq_of_hyperRectCenterRadiusEmbedding_eq hab₁ hab₂ hEq
  subst ha hb; rfl

/-- Whenever every one-step reachable set `setMap f hf W (singletonCompact x)` is a compact
hyper-interval, `hyperRectCenterRadiusEmbedding` satisfies `IsInjectiveSetEmbedding`. -/
theorem isInjectiveSetEmbedding_hyperRectCenterRadiusEmbedding {n : ℕ} {F : Type*}
    [TopologicalSpace F] (f : (Fin n → ℝ) × F → (Fin n → ℝ)) (hf : Continuous f)
    (W : NonemptyCompacts F)
    (hbox : ∀ x : Fin n → ℝ, ∃ a b : Fin n → ℝ, ∃ hab : a ≤ b,
      setMap f hf W (singletonCompact x) = hyperRectCompact hab) :
    IsInjectiveSetEmbedding f hf W (hyperRectCenterRadiusEmbedding (n := n)) :=
  injOn_hyperRectCenterRadiusEmbedding.mono fun _ hK ↦
    hK.elim (fun ⟨x, hx⟩ ↦ hx ▸ ⟨x, x, le_rfl, singletonCompact_eq_hyperRectCompact x⟩)
      fun ⟨x, hx⟩ ↦ hx ▸ hbox x

/-- When `W = hyperRectCompact hw` is a hyper-interval and distinct disturbance coordinates act on
distinct dynamics coordinates via `f (x, w) i = g i x (w i)` with continuous `g i x`, every
`setMap f hf W (singletonCompact x)` is a compact hyper-interval. -/
theorem exists_hyperRectCompact_setMap_of_componentwise_disturbance {n : ℕ}
    {f : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)} (hf : Continuous f)
    {wLow wHigh : Fin n → ℝ} (hw : wLow ≤ wHigh) {g : Fin n → (Fin n → ℝ) → ℝ → ℝ}
    (hg_cont : ∀ i x, Continuous (g i x)) (hfg : ∀ x w i, f (x, w) i = g i x (w i))
    (x : Fin n → ℝ) :
    ∃ a b : Fin n → ℝ, ∃ hab : a ≤ b,
      setMap f hf (hyperRectCompact hw) (singletonCompact x) = hyperRectCompact hab := by
  let K : NonemptyCompacts (Fin n → ℝ) := setMap f hf (hyperRectCompact hw) (singletonCompact x)
  let a : Fin n → ℝ := compactBoxLower K
  let b : Fin n → ℝ := compactBoxUpper K
  obtain ⟨y₀, hy₀⟩ := K.nonempty
  have hab : a ≤ b := fun i ↦ by
    have hlow : -y₀ i ≤ supOnCompact (fun z : Fin n → ℝ ↦ -z i) K :=
      le_supOnCompact (X := K) (continuous_apply i).neg.continuousOn hy₀
    have hup : y₀ i ≤ supOnCompact (fun z : Fin n → ℝ ↦ z i) K :=
      le_supOnCompact (X := K) (continuous_apply i).continuousOn hy₀
    change -supOnCompact (fun z : Fin n → ℝ ↦ -z i) K ≤ supOnCompact (fun z : Fin n → ℝ ↦ z i) K
    linarith
  refine ⟨a, b, hab, ?_⟩
  ext y; rw [coe_hyperRectCompact, mem_hyperRect_iff_forall]
  constructor
  · intro hy i
    have hlow : -y i ≤ supOnCompact (fun z : Fin n → ℝ ↦ -z i) K :=
      le_supOnCompact (X := K) (continuous_apply i).neg.continuousOn hy
    have hup : y i ≤ supOnCompact (fun z : Fin n → ℝ ↦ z i) K :=
      le_supOnCompact (X := K) (continuous_apply i).continuousOn hy
    refine ⟨?_, by simpa only [b, compactBoxUpper_apply] using hup⟩
    change -supOnCompact (fun z : Fin n → ℝ ↦ -z i) K ≤ y i; linarith
  · intro hy
    have hex : ∀ i : Fin n, ∃ s ∈ Set.Icc (wLow i) (wHigh i), g i x s = y i := fun i ↦ by
      obtain ⟨z₁, hz₁, hz₁_eq⟩ :=
        exists_mem_eq_supOnCompact (X := K) (continuous_apply i).neg.continuousOn
      obtain ⟨z₂, hz₂, hz₂_eq⟩ :=
        exists_mem_eq_supOnCompact (X := K) (continuous_apply i).continuousOn
      obtain ⟨x₁, hx₁, w₁, hw₁, rfl⟩ := mem_setMap.mp hz₁
      obtain ⟨x₂, hx₂, w₂, hw₂, rfl⟩ := mem_setMap.mp hz₂
      rw [coe_singletonCompact, Set.mem_singleton_iff] at hx₁ hx₂
      rw [coe_hyperRectCompact, mem_hyperRect] at hw₁ hw₂
      have ha_eq : g i x (w₁ i) = a i := by
        rw [← hfg x w₁ i, ← hx₁]
        change f (x₁, w₁) i = -supOnCompact (fun z : Fin n → ℝ ↦ -z i) K
        have hz₁_eq' : -f (x₁, w₁) i = supOnCompact (fun z : Fin n → ℝ ↦ -z i) K := hz₁_eq
        linarith
      have hb_eq : g i x (w₂ i) = b i := by
        rw [← hfg x w₂ i, ← hx₂]
        change f (x₂, w₂) i = supOnCompact (fun z : Fin n → ℝ ↦ z i) K; exact hz₂_eq
      exact (isPreconnected_Icc.image (g i x) (hg_cont i x).continuousOn).Icc_subset
        ⟨w₁ i, ⟨hw₁.1 i, hw₁.2 i⟩, ha_eq⟩ ⟨w₂ i, ⟨hw₂.1 i, hw₂.2 i⟩, hb_eq⟩ (hy i)
    choose w hw_mem hw_eq using hex
    refine mem_setMap.mpr ⟨x, by simp, w, ?_, ?_⟩
    · rw [coe_hyperRectCompact, mem_hyperRect]
      exact ⟨fun i ↦ (hw_mem i).1, fun i ↦ (hw_mem i).2⟩
    · ext i; rw [hfg x w i, hw_eq i]

/-- Under a hyper-interval disturbance `W = hyperRectCompact hw` and componentwise disturbance
coupling, `hyperRectCenterRadiusEmbedding` satisfies `IsInjectiveSetEmbedding`. -/
theorem isInjectiveSetEmbedding_hyperRectCenterRadiusEmbedding_of_componentwise_disturbance
    {n : ℕ} {f : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)} (hf : Continuous f)
    {wLow wHigh : Fin n → ℝ} (hw : wLow ≤ wHigh) {g : Fin n → (Fin n → ℝ) → ℝ → ℝ}
    (hg_cont : ∀ i x, Continuous (g i x)) (hfg : ∀ x w i, f (x, w) i = g i x (w i)) :
    IsInjectiveSetEmbedding f hf (hyperRectCompact hw)
      (hyperRectCenterRadiusEmbedding (n := n)) :=
  isInjectiveSetEmbedding_hyperRectCenterRadiusEmbedding f hf (hyperRectCompact hw) fun x ↦
    exists_hyperRectCompact_setMap_of_componentwise_disturbance hf hw hg_cont hfg x

/-- Iterates `Ftilde^[k] X` of any monotone compact-set map `Ftilde` satisfying singleton
outer-inclusion `setMap f hf W {x} ⊆ Ftilde {x}` outer-bound `reachableSet f hf W X k`. -/
theorem reachableSet_subset_iterate_of_singleton_subset {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] {f : E × F → E} (hf : Continuous f) (W : NonemptyCompacts F)
    {Ftilde : NonemptyCompacts E → NonemptyCompacts E}
    (hmono : ∀ {X Y : NonemptyCompacts E},
      (X : Set E) ⊆ (Y : Set E) → (Ftilde X : Set E) ⊆ (Ftilde Y : Set E))
    (houter : ∀ x : E,
      (setMap f hf W (singletonCompact x) : Set E) ⊆ (Ftilde (singletonCompact x) : Set E))
    (X : NonemptyCompacts E) (k : ℕ) :
    (reachableSet f hf W X k : Set E) ⊆ ((Ftilde^[k] X : NonemptyCompacts E) : Set E) := by
  have hstep : ∀ Y : NonemptyCompacts E, (setMap f hf W Y : Set E) ⊆ (Ftilde Y : Set E) := by
    intro Y z hz; obtain ⟨x, hx, w, hw, rfl⟩ := mem_setMap.mp hz
    exact hmono (by simpa [coe_singletonCompact] using hx)
      (houter x (mem_setMap.mpr ⟨x, by simp, w, hw, rfl⟩))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [reachableSet_succ, Function.iterate_succ_apply']
    exact (setMap_mono f hf W ih).trans (hstep (Ftilde^[k] X))

/-- Singleton outer-inclusion `setMap f hf W {x} ⊆ setMap fTilde hfTilde WTilde {x}` implies
multi-step reachable-set outer-inclusion for all nonempty compact sets `X` and horizons `k`. -/
theorem reachableSet_subset_reachableSet_of_singleton_subset {E F F' : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace F']
    {f : E × F → E} (hf : Continuous f) (W : NonemptyCompacts F)
    {fTilde : E × F' → E} (hfTilde : Continuous fTilde) (WTilde : NonemptyCompacts F')
    (houter : ∀ x : E,
      (setMap f hf W (singletonCompact x) : Set E) ⊆
        (setMap fTilde hfTilde WTilde (singletonCompact x) : Set E))
    (X : NonemptyCompacts E) (k : ℕ) :
    (reachableSet f hf W X k : Set E) ⊆ (reachableSet fTilde hfTilde WTilde X k : Set E) := by
  have h := reachableSet_subset_iterate_of_singleton_subset hf W
    (fun hXY ↦ setMap_mono fTilde hfTilde WTilde hXY) houter X k
  simpa only [reachableSet_eq_iterate] using h

/-- Conservative outer-approximation inclusion for `safeRobustDOUA`:
`safeRobustDOUA fTilde WTilde Xcal B ⊆ safeRobustDOUA f W Xcal B`. -/
theorem safeRobustDOUA_subset_of_singleton_setMap_subset {E F F' : Type*}
    [PseudoMetricSpace E] [TopologicalSpace F] [TopologicalSpace F']
    {f : E × F → E} (hf : Continuous f) (W : NonemptyCompacts F)
    {fTilde : E × F' → E} (hfTilde : Continuous fTilde) (WTilde : NonemptyCompacts F')
    (houter : ∀ x : E,
      (setMap f hf W (singletonCompact x) : Set E) ⊆
        (setMap fTilde hfTilde WTilde (singletonCompact x) : Set E))
    (Xcal B : Set E) :
    safeRobustDOUA fTilde (WTilde : Set F') Xcal B ⊆ safeRobustDOUA f (W : Set F) Xcal B := by
  intro x hx; rw [mem_safeRobustDOUA] at hx ⊢; obtain ⟨hsafe, htend⟩ := hx
  have hsub : ∀ k : ℕ,
      reachableSetRaw f (W : Set F) {x} k ⊆ reachableSetRaw fTilde (WTilde : Set F') {x} k := by
    intro k; simpa only [coe_reachableSet, coe_singletonCompact] using
      reachableSet_subset_reachableSet_of_singleton_subset hf W hfTilde WTilde houter
        (singletonCompact x) k
  exact ⟨fun k ↦ (hsub k).trans (hsafe k),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ Metric.directedHausdorffDist_nonneg) fun k ↦ Metric.directedHausdorffDist_mono_left
        (isCompact_reachableSetRaw hfTilde WTilde.isCompact isCompact_singleton k).isBounded
        (hsub k)⟩

/-- Conservative outer-approximation inclusion for `safeRobustDOA`:
`safeRobustDOA fTilde WTilde Xcal B ⊆ safeRobustDOA f W Xcal B`. -/
theorem safeRobustDOA_subset_of_singleton_setMap_subset {E F F' : Type*}
    [PseudoMetricSpace E] [TopologicalSpace F] [TopologicalSpace F']
    {f : E × F → E} (hf : Continuous f) (W : NonemptyCompacts F)
    {fTilde : E × F' → E} (hfTilde : Continuous fTilde) (WTilde : NonemptyCompacts F')
    (houter : ∀ x : E,
      (setMap f hf W (singletonCompact x) : Set E) ⊆
        (setMap fTilde hfTilde WTilde (singletonCompact x) : Set E))
    (Xcal B : Set E) :
    safeRobustDOA fTilde (WTilde : Set F') Xcal B ⊆ safeRobustDOA f (W : Set F) Xcal B := by
  intro x hx; rw [mem_safeRobustDOA] at hx ⊢; intro π hπ
  have hex : ∀ k : ℕ, ∃ w' ∈ (WTilde : Set F'),
      fTilde (trajectory f x π k, w') = f (trajectory f x π k, π k) := fun k ↦ by
    have hmem : f (trajectory f x π k, π k) ∈
        (setMap f hf W (singletonCompact (trajectory f x π k)) : Set E) :=
      mem_setMap.mpr ⟨trajectory f x π k, by simp, π k,
        (isAdmissibleDisturbance_def _ _).mp hπ k, rfl⟩
    obtain ⟨y, hy, w', hw', hfw⟩ := mem_setMap.mp (houter (trajectory f x π k) hmem)
    rw [coe_singletonCompact, Set.mem_singleton_iff] at hy; rw [hy] at hfw; exact ⟨w', hw', hfw⟩
  choose π' hπ'_mem hπ'_eq using hex
  have htraj : ∀ k : ℕ, trajectory fTilde x π' k = trajectory f x π k := fun k ↦ by
    induction k with
    | zero => simp only [trajectory_zero]
    | succ k ih => rw [trajectory_succ, trajectory_succ, ih, hπ'_eq k]
  obtain ⟨hsafe, htend⟩ := hx π' ((isAdmissibleDisturbance_def _ _).mpr hπ'_mem)
  exact ⟨fun k ↦ htraj k ▸ hsafe k, htend.congr fun k ↦ by rw [htraj k]⟩

/-- Conservative outer-approximation upper bound `valueV f ≤ valueV fTilde`. -/
theorem valueV_le_of_singleton_setMap_subset {E F F' : Type*} [PseudoMetricSpace E]
    [TopologicalSpace F] [TopologicalSpace F'] {f : E × F → E} (hf : Continuous f)
    (W : NonemptyCompacts F) {fTilde : E × F' → E} (hfTilde : Continuous fTilde)
    (WTilde : NonemptyCompacts F')
    (houter : ∀ x : E,
      (setMap f hf W (singletonCompact x) : Set E) ⊆
        (setMap fTilde hfTilde WTilde (singletonCompact x) : Set E))
    {A : Set E} {p : ℝ} (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α)
    (X : NonemptyCompacts E) :
    valueV f hf W γ α X ≤ valueV fTilde hfTilde WTilde γ α X := by
  rw [valueV_def, valueV_def]
  exact tsum_le_tsum fun k ↦ stageCostPsi_mono γ hα
    (reachableSet_subset_reachableSet_of_singleton_subset hf W hfTilde WTilde houter X k)

/-- Conservative outer-approximation upper bound `valueW f ≤ valueW fTilde`. -/
theorem valueW_le_of_singleton_setMap_subset {E F F' : Type*} [PseudoMetricSpace E]
    [TopologicalSpace F] [TopologicalSpace F'] {f : E × F → E} (hf : Continuous f)
    (W : NonemptyCompacts F) {fTilde : E × F' → E} (hfTilde : Continuous fTilde)
    (WTilde : NonemptyCompacts F')
    (houter : ∀ x : E,
      (setMap f hf W (singletonCompact x) : Set E) ⊆
        (setMap fTilde hfTilde WTilde (singletonCompact x) : Set E))
    {A : Set E} {p : ℝ} (γ : E → ENNReal) {α : E → ℝ} (hα : IsAdmissibleAlpha A p α)
    (X : NonemptyCompacts E) :
    valueW f hf W γ α X ≤ valueW fTilde hfTilde WTilde γ α X := by
  have hW₁ : valueW f hf W γ α X = kruzhkovMap (valueV f hf W γ α X) := by
    rw [valueW_def, valueVReal_def]; rfl
  have hW₂ :
      valueW fTilde hfTilde WTilde γ α X = kruzhkovMap (valueV fTilde hfTilde WTilde γ α X) := by
    rw [valueW_def, valueVReal_def]; rfl
  rw [hW₁, hW₂]
  exact kruzhkovMap_mono (valueV_le_of_singleton_setMap_subset hf W hfTilde WTilde houter γ hα X)

end SetEmbeddingsAndOuterApproximation

/-! ### Physics-Informed Neural Network Loss Functional and Neural Lyapunov Candidate -/

section PinnLossAndNeuralCandidate

/-- Compact learning domain condition $\mathbb{X}_\ell \subset E$: `Xlearn` is compact, intersects
`Xcal`, and contains the target set `A`. -/
def IsLearningDomain {E : Type*} [TopologicalSpace E] (Xcal A Xlearn : Set E) : Prop :=
  IsCompact Xlearn ∧ (Xcal ∩ Xlearn).Nonempty ∧ A ⊆ Xlearn

theorem isLearningDomain_def {E : Type*} [TopologicalSpace E] (Xcal A Xlearn : Set E) :
    IsLearningDomain Xcal A Xlearn ↔
      IsCompact Xlearn ∧ (Xcal ∩ Xlearn).Nonempty ∧ A ⊆ Xlearn := Iff.rfl

/-- Any compact set `Xlearn` containing a nonempty compact robust invariant set `A` in `Xcal`
satisfies `IsLearningDomain Xcal A Xlearn`. -/
theorem isLearningDomain_of_isCompact_of_subset {E F : Type*} [TopologicalSpace E]
    {f : E × F → E} {W : Set F} {Xcal : Set E} {A : NonemptyCompacts E}
    (hA : IsRobustInvariantSet f W Xcal A) {Xlearn : Set E} (hcomp : IsCompact Xlearn)
    (hAXl : (A : Set E) ⊆ Xlearn) : IsLearningDomain Xcal (A : Set E) Xlearn :=
  let ⟨a₀, ha₀⟩ := A.nonempty
  ⟨hcomp, ⟨a₀, hA.subset_safeSet ha₀, hAXl ha₀⟩, hAXl⟩

/-- Pointwise squared data-driven residual
$J_{\mathrm{d}}(\{x\}) = (\tilde{\mathcal{W}}_{N_s}(\{x\}) -
\tilde{\omega}(\mathcal{T}(\{x\})))^2$. -/
def dataResidual {E : Type*} [TopologicalSpace E] (wApprox : NonemptyCompacts E → ℝ)
    {G : Type*} (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) (x : E) : ℝ :=
  (wApprox (singletonCompact x) - omegaTilde (T (singletonCompact x))) ^ 2

theorem dataResidual_def {E : Type*} [TopologicalSpace E] (wApprox : NonemptyCompacts E → ℝ)
    {G : Type*} (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) (x : E) :
    dataResidual wApprox T omegaTilde x =
      (wApprox (singletonCompact x) - omegaTilde (T (singletonCompact x))) ^ 2 := by rfl

/-- Nonnegativity `0 ≤ dataResidual wApprox T omegaTilde x`. -/
theorem dataResidual_nonneg {E : Type*} [TopologicalSpace E] (wApprox : NonemptyCompacts E → ℝ)
    {G : Type*} (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) (x : E) :
    0 ≤ dataResidual wApprox T omegaTilde x := sq_nonneg _

@[simp] theorem dataResidual_eq_zero_iff {E : Type*} [TopologicalSpace E]
    {wApprox : NonemptyCompacts E → ℝ} {G : Type*} {T : NonemptyCompacts E → G}
    {omegaTilde : G → ℝ} {x : E} :
    dataResidual wApprox T omegaTilde x = 0 ↔
      wApprox (singletonCompact x) = omegaTilde (T (singletonCompact x)) := by
  rw [dataResidual_def, sq_eq_zero_iff, sub_eq_zero]

/-- Pointwise squared physics-informed Bellman residual
$J_{\mathrm{pi}}(\{x\}) = (\tilde{\omega}(\mathcal{T}(\{x\})) -
\tilde{\omega}(\mathcal{T}(F(\{x\}))) -
\xi(\{x\})(1 - \tilde{\omega}(\mathcal{T}(F(\{x\})))))^2$. -/
def physicsResidual {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    {G : Type*} (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) (x : E) : ℝ :=
  (omegaTilde (T (singletonCompact x)) - omegaTilde (T (setMap f hf W (singletonCompact x))) -
    zubovXi γ α (singletonCompact x) *
      (1 - omegaTilde (T (setMap f hf W (singletonCompact x))))) ^ 2

theorem physicsResidual_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    {G : Type*} (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) (x : E) :
    physicsResidual f hf W γ α T omegaTilde x =
      (omegaTilde (T (singletonCompact x)) -
        omegaTilde (T (setMap f hf W (singletonCompact x))) -
        zubovXi γ α (singletonCompact x) *
          (1 - omegaTilde (T (setMap f hf W (singletonCompact x))))) ^ 2 := by rfl

/-- Nonnegativity `0 ≤ physicsResidual f hf W γ α T omegaTilde x`. -/
theorem physicsResidual_nonneg {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    {G : Type*} (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) (x : E) :
    0 ≤ physicsResidual f hf W γ α T omegaTilde x := sq_nonneg _

/-- Zero-residual characterization of `physicsResidual` as exact satisfaction of the first Zubov
equation at `{x}`. -/
theorem physicsResidual_eq_zero_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → E} {hf : Continuous f} {W : NonemptyCompacts F} {γ : E → ENNReal} {α : E → ℝ}
    {G : Type*} {T : NonemptyCompacts E → G} {omegaTilde : G → ℝ} {x : E} :
    physicsResidual f hf W γ α T omegaTilde x = 0 ↔
      omegaTilde (T (singletonCompact x)) -
          omegaTilde (T (setMap f hf W (singletonCompact x))) =
        zubovXi γ α (singletonCompact x) *
          (1 - omegaTilde (T (setMap f hf W (singletonCompact x)))) := by
  rw [physicsResidual_def, sq_eq_zero_iff, sub_eq_zero]

/-- Empirical data loss $\mathcal{L}_{\mathrm{d}}(\theta) =
\frac{1}{N_{\mathrm{d}}} \sum_{i=1}^{N_{\mathrm{d}}} J_{\mathrm{d}}(\{z_{\mathrm{d}}^{(i)}\})$. -/
def empiricalDataLoss {E : Type*} [TopologicalSpace E] (wApprox : NonemptyCompacts E → ℝ)
    {G : Type*} (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) {Nd : ℕ}
    (zd : Fin Nd → E) : ℝ :=
  (1 / (Nd : ℝ)) * ∑ i : Fin Nd, dataResidual wApprox T omegaTilde (zd i)

theorem empiricalDataLoss_def {E : Type*} [TopologicalSpace E] (wApprox : NonemptyCompacts E → ℝ)
    {G : Type*} (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) {Nd : ℕ} (zd : Fin Nd → E) :
    empiricalDataLoss wApprox T omegaTilde zd =
      (1 / (Nd : ℝ)) * ∑ i : Fin Nd, dataResidual wApprox T omegaTilde (zd i) := by rfl

/-- Nonnegativity of `empiricalDataLoss`. -/
theorem empiricalDataLoss_nonneg {E : Type*} [TopologicalSpace E]
    (wApprox : NonemptyCompacts E → ℝ) {G : Type*} (T : NonemptyCompacts E → G)
    (omegaTilde : G → ℝ) {Nd : ℕ} (zd : Fin Nd → E) :
    0 ≤ empiricalDataLoss wApprox T omegaTilde zd :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ dataResidual_nonneg _ _ _ (zd i))

/-- Empirical physics-informed loss $\mathcal{L}_{\mathrm{pi}}(\theta) =
\frac{1}{N_{\mathrm{pi}}} \sum_{i=1}^{N_{\mathrm{pi}}}
J_{\mathrm{pi}}(\{z_{\mathrm{pi}}^{(i)}\})$. -/
def empiricalPhysicsLoss {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    {G : Type*} (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) {Npi : ℕ}
    (zpi : Fin Npi → E) : ℝ :=
  (1 / (Npi : ℝ)) * ∑ i : Fin Npi, physicsResidual f hf W γ α T omegaTilde (zpi i)

theorem empiricalPhysicsLoss_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    {G : Type*} (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) {Npi : ℕ}
    (zpi : Fin Npi → E) :
    empiricalPhysicsLoss f hf W γ α T omegaTilde zpi =
      (1 / (Npi : ℝ)) * ∑ i : Fin Npi, physicsResidual f hf W γ α T omegaTilde (zpi i) := by rfl

/-- Nonnegativity of `empiricalPhysicsLoss`. -/
theorem empiricalPhysicsLoss_nonneg {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    {G : Type*} (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) {Npi : ℕ}
    (zpi : Fin Npi → E) :
    0 ≤ empiricalPhysicsLoss f hf W γ α T omegaTilde zpi :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ physicsResidual_nonneg f hf W γ α T omegaTilde (zpi i))

/-- Composite PINN training loss
$\mathcal{L}(\theta) = \lambda_{\mathrm{d}} \mathcal{L}_{\mathrm{d}}(\theta) +
\lambda_{\mathrm{pi}} \mathcal{L}_{\mathrm{pi}}(\theta)$. -/
def compositePinnLoss {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    (wApprox : NonemptyCompacts E → ℝ) {G : Type*} (T : NonemptyCompacts E → G)
    (omegaTilde : G → ℝ) (lamD lamPi : ℝ) {Nd Npi : ℕ} (zd : Fin Nd → E)
    (zpi : Fin Npi → E) : ℝ :=
  lamD * empiricalDataLoss wApprox T omegaTilde zd +
    lamPi * empiricalPhysicsLoss f hf W γ α T omegaTilde zpi

theorem compositePinnLoss_def {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    (wApprox : NonemptyCompacts E → ℝ) {G : Type*} (T : NonemptyCompacts E → G)
    (omegaTilde : G → ℝ) (lamD lamPi : ℝ) {Nd Npi : ℕ} (zd : Fin Nd → E)
    (zpi : Fin Npi → E) :
    compositePinnLoss f hf W γ α wApprox T omegaTilde lamD lamPi zd zpi =
      lamD * empiricalDataLoss wApprox T omegaTilde zd +
        lamPi * empiricalPhysicsLoss f hf W γ α T omegaTilde zpi := by rfl

/-- Nonnegativity of `compositePinnLoss` for `0 ≤ lamD` and `0 ≤ lamPi`. -/
theorem compositePinnLoss_nonneg {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    (wApprox : NonemptyCompacts E → ℝ) {G : Type*} (T : NonemptyCompacts E → G)
    (omegaTilde : G → ℝ) {lamD lamPi : ℝ} (hlamD : 0 ≤ lamD) (hlamPi : 0 ≤ lamPi)
    {Nd Npi : ℕ} (zd : Fin Nd → E) (zpi : Fin Npi → E) :
    0 ≤ compositePinnLoss f hf W γ α wApprox T omegaTilde lamD lamPi zd zpi :=
  add_nonneg (mul_nonneg hlamD (empiricalDataLoss_nonneg wApprox T omegaTilde zd))
    (mul_nonneg hlamPi (empiricalPhysicsLoss_nonneg f hf W γ α T omegaTilde zpi))

/-- For positive weights `0 < lamD`, `0 < lamPi` and nonempty collocation batches `[NeZero Nd]`,
`[NeZero Npi]`, `compositePinnLoss` vanishes iff all data and physics residuals vanish. -/
theorem compositePinnLoss_eq_zero_iff {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E × F → E} {hf : Continuous f} {W : NonemptyCompacts F} {γ : E → ENNReal} {α : E → ℝ}
    {wApprox : NonemptyCompacts E → ℝ} {G : Type*} {T : NonemptyCompacts E → G}
    {omegaTilde : G → ℝ} {lamD lamPi : ℝ} (hlamD : 0 < lamD) (hlamPi : 0 < lamPi)
    {Nd Npi : ℕ} [NeZero Nd] [NeZero Npi] {zd : Fin Nd → E} {zpi : Fin Npi → E} :
    compositePinnLoss f hf W γ α wApprox T omegaTilde lamD lamPi zd zpi = 0 ↔
      (∀ i : Fin Nd, dataResidual wApprox T omegaTilde (zd i) = 0) ∧
        (∀ j : Fin Npi, physicsResidual f hf W γ α T omegaTilde (zpi j) = 0) := by
  have hNd : (0 : ℝ) < (Nd : ℝ) := Nat.cast_pos.mpr (NeZero.pos Nd)
  have hNpi : (0 : ℝ) < (Npi : ℝ) := Nat.cast_pos.mpr (NeZero.pos Npi)
  rw [compositePinnLoss_def,
    add_eq_zero_iff_of_nonneg
      (mul_nonneg hlamD.le (empiricalDataLoss_nonneg wApprox T omegaTilde zd))
      (mul_nonneg hlamPi.le (empiricalPhysicsLoss_nonneg f hf W γ α T omegaTilde zpi)),
    mul_eq_zero, or_iff_right hlamD.ne', mul_eq_zero, or_iff_right hlamPi.ne',
    empiricalDataLoss_def, mul_eq_zero, or_iff_right (one_div_pos.mpr hNd).ne',
    empiricalPhysicsLoss_def, mul_eq_zero, or_iff_right (one_div_pos.mpr hNpi).ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ dataResidual_nonneg _ _ _ (zd i)),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ physicsResidual_nonneg _ _ _ _ _ _ _ (zpi j))]
  simp

/-- Exact Bellman consistency: any `omegaTilde : G → ℝ` matching `valueW` across
`oneStepSetFamily f hf W` achieves identically zero `physicsResidual` at every state `x : E`. -/
theorem physicsResidual_eq_zero_of_eq_valueW {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] (f : E × F → E) (hf : Continuous f) (W : NonemptyCompacts F)
    (γ : E → ENNReal) (α : E → ℝ) {G : Type*} (T : NonemptyCompacts E → G)
    {omegaTilde : G → ℝ}
    (hw : ∀ K ∈ oneStepSetFamily f hf W, omegaTilde (T K) = valueW f hf W γ α K) (x : E) :
    physicsResidual f hf W γ α T omegaTilde x = 0 := by
  rw [physicsResidual_eq_zero_iff,
    hw _ (singletonCompact_mem_oneStepSetFamily f hf W x),
    hw _ (setMap_singletonCompact_mem_oneStepSetFamily f hf W x)]
  exact valueW_sub_valueW_setMap f hf W γ α (singletonCompact x)

/-- Under `IsInjectiveSetEmbedding f hf W T`, there exists a ground-truth latent function
`omegaTilde : G → ℝ` realizing `valueW` on `oneStepSetFamily f hf W` with identically zero
`physicsResidual` everywhere on `E`. -/
theorem exists_omegaTilde_eq_valueW_and_physicsResidual_eq_zero {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : E × F → E) (hf : Continuous f)
    (W : NonemptyCompacts F) (γ : E → ENNReal) (α : E → ℝ)
    {G : Type*} {T : NonemptyCompacts E → G} (hT : IsInjectiveSetEmbedding f hf W T) :
    ∃ omegaTilde : G → ℝ,
      (∀ K ∈ oneStepSetFamily f hf W, omegaTilde (T K) = valueW f hf W γ α K) ∧
        (∀ x : E, physicsResidual f hf W γ α T omegaTilde x = 0) := by
  classical
  let omegaTilde : G → ℝ := fun g ↦
    if h : ∃ K ∈ oneStepSetFamily f hf W, T K = g then valueW f hf W γ α h.choose else 0
  have hw : ∀ K ∈ oneStepSetFamily f hf W, omegaTilde (T K) = valueW f hf W γ α K := by
    intro K hK; dsimp [omegaTilde]
    split_ifs with hex
    · obtain ⟨hKc, hTK⟩ := hex.choose_spec
      rw [(isInjectiveSetEmbedding_iff.mp hT) hKc hK hTK]
    · exact False.elim (hex ⟨K, hK, rfl⟩)
  exact ⟨omegaTilde, hw, physicsResidual_eq_zero_of_eq_valueW f hf W γ α T hw⟩

/-- State-space neural Lyapunov function candidate
$\omega_{\mathrm{nn},\theta}(x) = \tilde{\omega}_{\mathrm{nn},\theta}(\mathcal{T}(\{x\}))$. -/
def neuralLyapunovCandidate {E : Type*} [TopologicalSpace E] {G : Type*}
    (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) (x : E) : ℝ :=
  omegaTilde (T (singletonCompact x))

theorem neuralLyapunovCandidate_def {E : Type*} [TopologicalSpace E] {G : Type*}
    (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) :
    neuralLyapunovCandidate T omegaTilde =
      fun x : E ↦ omegaTilde (T (singletonCompact x)) := by rfl

@[simp, grind =] theorem neuralLyapunovCandidate_apply {E : Type*} [TopologicalSpace E]
    {G : Type*} (T : NonemptyCompacts E → G) (omegaTilde : G → ℝ) (x : E) :
    neuralLyapunovCandidate T omegaTilde x = omegaTilde (T (singletonCompact x)) := by rfl

/-- Continuity of `neuralLyapunovCandidate T omegaTilde` when `x ↦ T (singletonCompact x)` and
`omegaTilde` are continuous. -/
@[continuity, fun_prop]
theorem continuous_neuralLyapunovCandidate {E : Type*} [TopologicalSpace E]
    {G : Type*} [TopologicalSpace G] {T : NonemptyCompacts E → G} {omegaTilde : G → ℝ}
    (hT : Continuous (fun x : E ↦ T (singletonCompact x))) (hω : Continuous omegaTilde) :
    Continuous (neuralLyapunovCandidate T omegaTilde) := hω.comp hT

/-- Scalar-output neural Lyapunov candidate from `A : TauCeti.Neuromanifold.MLPSpec ℝ L`. -/
def feedforwardLyapunovCandidate {E : Type*} [TopologicalSpace E] {L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : A.width (Fin.last L) = 1)
    (T : NonemptyCompacts E → (Fin (A.width 0) → ℝ)) (θ : A.Parameters) (x : E) : ℝ :=
  A.realize θ (T (singletonCompact x)) ⟨0, hL ▸ Nat.zero_lt_one⟩

theorem feedforwardLyapunovCandidate_def {E : Type*} [TopologicalSpace E] {L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : A.width (Fin.last L) = 1)
    (T : NonemptyCompacts E → (Fin (A.width 0) → ℝ)) (θ : A.Parameters) :
    feedforwardLyapunovCandidate A hL T θ =
      fun x : E ↦ A.realize θ (T (singletonCompact x)) ⟨0, hL ▸ Nat.zero_lt_one⟩ := by rfl

@[simp, grind =] theorem feedforwardLyapunovCandidate_apply {E : Type*} [TopologicalSpace E]
    {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : A.width (Fin.last L) = 1)
    (T : NonemptyCompacts E → (Fin (A.width 0) → ℝ)) (θ : A.Parameters) (x : E) :
    feedforwardLyapunovCandidate A hL T θ x =
      A.realize θ (T (singletonCompact x)) ⟨0, hL ▸ Nat.zero_lt_one⟩ := by rfl

/-- `feedforwardLyapunovCandidate A hL T θ` as a `neuralLyapunovCandidate`. -/
theorem feedforwardLyapunovCandidate_eq_neuralLyapunovCandidate {E : Type*} [TopologicalSpace E]
    {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : A.width (Fin.last L) = 1)
    (T : NonemptyCompacts E → (Fin (A.width 0) → ℝ)) (θ : A.Parameters) :
    feedforwardLyapunovCandidate A hL T θ =
      neuralLyapunovCandidate T (fun z ↦ A.realize θ z ⟨0, hL ▸ Nat.zero_lt_one⟩) := by rfl

/-- Continuity of `feedforwardLyapunovCandidate A hL T θ` under continuous embedding and `A`. -/
@[continuity, fun_prop] theorem continuous_feedforwardLyapunovCandidate {E : Type*}
    [TopologicalSpace E] {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hL : A.width (Fin.last L) = 1) (T : NonemptyCompacts E → (Fin (A.width 0) → ℝ))
    (θ : A.Parameters) (hT : Continuous (fun x : E ↦ T (singletonCompact x)))
    (hA : ∀ j : Fin (L - 1), Continuous (A.activation j)) :
    Continuous (feedforwardLyapunovCandidate A hL T θ) :=
  ((continuous_apply (⟨0, hL ▸ Nat.zero_lt_one⟩ : Fin (A.width (Fin.last L)))).comp
    (continuous_realize A hA θ)).comp hT

/-- Global continuity of `feedforwardLyapunovCandidate A hL T θ` on a metric state space `E`. -/
theorem continuous_feedforwardLyapunovCandidate_of_continuous {E : Type*} [MetricSpace E]
    {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : A.width (Fin.last L) = 1)
    (T : NonemptyCompacts E → (Fin (A.width 0) → ℝ)) (θ : A.Parameters) (hT : Continuous T)
    (hA : ∀ j : Fin (L - 1), Continuous (A.activation j)) :
    Continuous (feedforwardLyapunovCandidate A hL T θ) :=
  continuous_feedforwardLyapunovCandidate A hL T θ (hT.comp continuous_singletonCompact) hA

end PinnLossAndNeuralCandidate

end Papers.arxiv_2603_03082

end
