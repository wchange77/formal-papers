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
public import PaperLib.Analysis.ODE.DampedHierarchy
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2511_19252.ConsensusModel

import PaperLib.Geometry.Euclidean.CayleyTransform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Indirect Z-Control Error Hierarchies, Compatibility Laws, and Unified Least-Squares Synthesis

Under standard Lean axioms, theory of indirect Z-control for high-order continuous-time
multi-agent consensus systems: recursive damped error hierarchies and polynomial-exponential
top-state evolution, zero-sum right-hand side compatibility across second- and third-order
position- and velocity-actuated designs, the stacked block matrix `indirectBlockMatrix` with its
Euclidean rigid-motion kernel and rank deficiency, and minimum-norm Moore–Penrose and Tikhonov
synthesis.

## Main declarations

- `instantConsensusError`, `agentDampedError`, `agentDampedError_eq_dampedBinomialOp`,
  `agentDampedError_eq_zero_iff_dampedBinomialOp_eq_zero`,
  `agentDampedError_eq_dampedError_topConsensusError`, `indirectZControl_hierarchy_consensus`,
  `eq_closedForm_of_secondOrder_consensusError`,
  `agentMean_eq_initial_of_secondOrder_consensusError`,
  `indirectHierarchy_index_shift_trajectory_counterexample`,
  `indirectHierarchy_index_shift_order2_counterexample`
- `posIndirectRHS`, `sum_posIndirectRHS_eq_zero`, `velIndirectRHS`, `velIndirectRHSPaper`,
  `velIndirectRHSPaper_sub_velIndirectRHS`, `sum_velIndirectRHS_eq_zero`,
  `sum_velIndirectRHSPaper_eq_zero`
- `indirectBlockAction`, `stackAgents`, `unstackAgents`, `norm_stackAgents_sq`,
  `indirectBlockEntry`, `indirectBlockMatrix`, `sum_indirectBlockEntry_mulVec`,
  `indirectBlockMatrix_toEuclideanLin_stackAgents`, `sum_indirectBlockEntry_row`,
  `sum_indirectBlockEntry_col`, `sum_eq_zero_of_indirectBlockAction_eq_neg`,
  `sum_unstackAgents_eq_zero_of_indirectBlockMatrix_eq_neg`,
  `indirectBlockAction_rigidMotion_eq_zero`, `stackAgents_rigidMotion_mem_ker_indirectBlockMatrix`,
  `stackAgents_rigidMotion_mem_ker_transpose_indirectBlockMatrix`, `finrank_rigidMotionDomain`,
  `rigidMotionStack_injective`, `rank_indirectBlockMatrix_add_le`, `rank_indirectBlockMatrix_le`,
  `finrank_ker_transpose_indirectBlockMatrix_ge`, `lt_finrank_ker_transpose_indirectBlockMatrix`,
  `rank_indirectBlockMatrix_sharp_fin3_euclidean2`,
  `one_le_rankBound_iff_ceil_le`, `zero_sum_not_sufficient_indirectBlockMatrix_witness`
- `indirectMinNormControl`, `existsUnique_indirectMinNormControl`,
  `indirectBlockMatrix_indirectMinNormControl_of_mem_range`,
  `exists_ne_indirectMinNormControl_isLeastSquaresSol`,
  `indirectTikhonovControl`, `tendsto_indirectTikhonovControl`,
  `indirectTikhonovControl_minimizes_and_norm_le`

## Source correspondence

Corresponds to `arXiv:2511.19252v1`, Section 3.1 (lines 508–544), Sections 4.2–4.3 Remarks 2–3 and
`\eqref{eq:R_iuno}`, `\eqref{eq:LB_block_zx}`, `\eqref{eq:R_idue}`, `\eqref{eq:R_itre}`, Section 5
(`\eqref{eq:LB-linear}`, `\eqref{eq:zero-sum-necessary}`, `\eqref{rank}`,
`\eqref{eq:baseline-stacked}`, `\eqref{eq:rank_geq_1}`), and Section 6 (lines 2384–2385).

## Formalization Notes

1. **Recursion index shift in Section 3.1 (lines 528–539, `arXiv:2511.19252v1`)**: `e_i^{[r]}` has
   differential order `r - 1`, while the order-`r` binomial ODE corresponds to `e_i^{[r+1]}(t) = 0`
   (`agentDampedError lam w r t i = 0`); separated by
   `indirectHierarchy_index_shift_trajectory_counterexample` and
   `indirectHierarchy_index_shift_order2_counterexample`.
2. **Sign of the triple-sum factor in Section 4.3 `\eqref{eq:dddotz}` and `\eqref{eq:R_itre}`
   (lines 1533 and 1584, `arXiv:2511.19252v1`)**: Substituting
   `\dot{z}_k = \sum_{\ell=1}^N a_{k\ell}(x)(z_\ell - z_k)` into `(a_{jk}(x) - a_{ik}(x))\dot{z}_k`
   yields `(z_\ell - z_k)` (`velIndirectRHS`) rather than `(z_k - z_\ell)` (`velIndirectRHSPaper`).
   Both have zero population sum under weight balance (`sum_velIndirectRHS_eq_zero`,
   `sum_velIndirectRHSPaper_eq_zero`); see `velIndirectRHSPaper_sub_velIndirectRHS`.
3. **Minimum-norm qualification for least-squares uniqueness in Section 5
   `\eqref{eq:baseline-stacked}` (lines 2307–2310, `arXiv:2511.19252v1`)**: Because
   `span{1_N ⊗ c} ⊆ ker(L_B)` has dimension `d ≥ 1` whenever `N ≥ 1` and `d ≥ 1`, unconstrained
   minimizers of `‖L_B U + R‖_2^2` are non-unique
   (`exists_ne_indirectMinNormControl_isLeastSquaresSol`); uniqueness holds for the minimum-norm
   least-squares solution `U⋆ = -L_B† R` (`existsUnique_indirectMinNormControl`), matching the
   paragraph heading "Minimum-norm solution".
-/

@[expose] public section

namespace Papers.arxiv_2511_19252

open Filter Set Topology
open scoped ContDiff InnerProductSpace Matrix

/-! ### 1. Recursive Indirect Z-Control Error Hierarchy and Second-Order Closed Forms -/

section IndirectErrorDefs
variable {ι E : Type*} [Fintype ι]

section AddCommGroup
variable [AddCommGroup E] [Module ℝ E]
/-- Instantaneous consensus error `w t i - agentMean (w t)` of agent `i` at time `t`. -/
noncomputable def instantConsensusError (w : ℝ → ι → E) (t : ℝ) (i : ι) : E :=
  w t i - agentMean (w t)
theorem instantConsensusError_def (w : ℝ → ι → E) (t : ℝ) (i : ι) :
    instantConsensusError w t i = w t i - agentMean (w t) := rfl
@[simp, grind =] theorem instantConsensusError_apply (w : ℝ → ι → E) (t : ℝ) (i : ι) :
    instantConsensusError w t i = w t i - agentMean (w t) := rfl
/-- When `agentMean (w t) = agentMean (w 0)`, `instantConsensusError` equals `topConsensusError`. -/
theorem instantConsensusError_eq_topConsensusError_of_agentMean_eq {w : ℝ → ι → E} {t : ℝ}
    (h : agentMean (w t) = agentMean (w 0)) (i : ι) :
    instantConsensusError w t i = topConsensusError w t i := by
  rw [instantConsensusError_apply, topConsensusError_apply, h]
end AddCommGroup

section NormedSpace
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma contDiff_instantConsensusError {m : WithTop ℕ∞} {w : ℝ → ι → E}
    (hw : ∀ j, ContDiff ℝ m (fun s ↦ w s j)) (i : ι) :
    ContDiff ℝ m (fun s ↦ instantConsensusError w s i) := by
  refine (hw i).sub ?_; simp_rw [agentMean_def]
  exact contDiff_const.smul (ContDiff.sum fun j _ ↦ hw j)
/-- Recursive damped consensus error hierarchy `(d/dt + lam)^m (w · i - agentMean (w ·))`, where
`m = 0` is `e_i^{[1]}`, `m = 1` is `e_i^{[2]}`, and general `m` is `e_i^{[m+1]}`. -/
noncomputable def agentDampedError (lam : ℝ) (w : ℝ → ι → E) (m : ℕ) (t : ℝ) (i : ι) : E :=
  ODE.dampedError lam (fun s ↦ instantConsensusError w s i) m t
theorem agentDampedError_def (lam : ℝ) (w : ℝ → ι → E) (m : ℕ) (t : ℝ) (i : ι) :
    agentDampedError lam w m t i =
      ODE.dampedError lam (fun s ↦ instantConsensusError w s i) m t := rfl
@[simp, grind =] theorem agentDampedError_zero (lam : ℝ) (w : ℝ → ι → E) (t : ℝ) (i : ι) :
    agentDampedError lam w 0 t i = w t i - agentMean (w t) := rfl
@[simp, grind =] theorem agentDampedError_succ (lam : ℝ) (w : ℝ → ι → E) (m : ℕ) (t : ℝ) (i : ι) :
    agentDampedError lam w (m + 1) t i =
      deriv (fun s ↦ agentDampedError lam w m s i) t + lam • agentDampedError lam w m t i := rfl
/-- First-order damped consensus error `e_i^{[2]}(t) = d/dt e_i^{[1]}(t) + lam • e_i^{[1]}(t)`. -/
theorem agentDampedError_one (lam : ℝ) (w : ℝ → ι → E) (t : ℝ) (i : ι) :
    agentDampedError lam w 1 t i =
      deriv (fun s ↦ instantConsensusError w s i) t + lam • instantConsensusError w t i := rfl
/-- Equivalence between `agentDampedError` and `ODE.dampedBinomialOp` on `C^m` error curves. -/
theorem agentDampedError_eq_dampedBinomialOp {lam : ℝ} {w : ℝ → ι → E} {m : ℕ} {i : ι}
    (he : ContDiff ℝ m (fun s ↦ instantConsensusError w s i)) (t : ℝ) :
    agentDampedError lam w m t i =
      ODE.dampedBinomialOp lam m (fun s ↦ instantConsensusError w s i) t :=
  ODE.dampedError_eq_dampedBinomialOp he t
/-- Equivalence between `agentDampedError` and `ODE.dampedBinomialOp` for `C^m` trajectories `w`. -/
theorem agentDampedError_eq_dampedBinomialOp_of_contDiff {lam : ℝ} {w : ℝ → ι → E} {m : ℕ}
    (hw : ∀ j, ContDiff ℝ m (fun s ↦ w s j)) (t : ℝ) (i : ι) :
    agentDampedError lam w m t i =
      ODE.dampedBinomialOp lam m (fun s ↦ instantConsensusError w s i) t :=
  agentDampedError_eq_dampedBinomialOp (contDiff_instantConsensusError hw i) t
/-- Vanishing of `agentDampedError` iff `ODE.dampedBinomialOp` vanishes on `C^m` error curves. -/
theorem agentDampedError_eq_zero_iff_dampedBinomialOp_eq_zero {lam : ℝ} {w : ℝ → ι → E} {m : ℕ}
    (he : ∀ i, ContDiff ℝ m (fun s ↦ instantConsensusError w s i)) :
    (∀ t i, agentDampedError lam w m t i = 0) ↔
      ∀ t i, ODE.dampedBinomialOp lam m (fun s ↦ instantConsensusError w s i) t = 0 :=
  ⟨fun h t i ↦ agentDampedError_eq_dampedBinomialOp (he i) t ▸ h t i,
    fun h t i ↦ (agentDampedError_eq_dampedBinomialOp (he i) t).trans (h t i)⟩
/-- Vanishing of `agentDampedError` iff `ODE.dampedBinomialOp` vanishes for `C^m` profiles `w`. -/
theorem agentDampedError_eq_zero_iff_dampedBinomialOp_eq_zero_of_contDiff
    {lam : ℝ} {w : ℝ → ι → E} {m : ℕ} (hw : ∀ i, ContDiff ℝ m (fun s ↦ w s i)) :
    (∀ t i, agentDampedError lam w m t i = 0) ↔
      ∀ t i, ODE.dampedBinomialOp lam m (fun s ↦ instantConsensusError w s i) t = 0 :=
  agentDampedError_eq_zero_iff_dampedBinomialOp_eq_zero (contDiff_instantConsensusError hw)
/-- Under mean conservation, `agentDampedError` equals `ODE.dampedError` on `topConsensusError`. -/
theorem agentDampedError_eq_dampedError_topConsensusError {lam : ℝ} {w : ℝ → ι → E}
    (hmean : ∀ s, agentMean (w s) = agentMean (w 0)) (m : ℕ) (t : ℝ) (i : ι) :
    agentDampedError lam w m t i = ODE.dampedError lam (fun s ↦ topConsensusError w s i) m t := by
  rw [agentDampedError_def, show (fun s ↦ instantConsensusError w s i) =
    fun s ↦ topConsensusError w s i from
      funext fun s ↦ instantConsensusError_eq_topConsensusError_of_agentMean_eq (hmean s) i]
/-- General order-`m` indirect Z-control consensus theorem: under weight-balanced interactions on a
nonempty finite agent set, `0 < lam`, `C^m` top-state regularity, and vanishing `m`-th damped error,
any indirectly controlled solution conserves the top-order mean, evolves by the degree-`< m`
polynomial-exponential jet, and achieves exponential consensus. -/
theorem indirectZControl_hierarchy_consensus [Nonempty ι] {k m : ℕ} {r : Fin k} {lam : ℝ}
    (hlam : 0 < lam) {A : (ι → E) → Matrix ι ι ℝ} {u : ℝ → ι → E}
    {x : Fin (k + 1) → ℝ → ι → E} (hx : IsIndirectControlledSol r A u x)
    (hbal : ∀ t, (A (x 0 t)).IsWeightBalanced)
    (hreg : ∀ i, ContDiff ℝ m (fun s ↦ x (Fin.last k) s i))
    (herr : ∀ t i, agentDampedError lam (x (Fin.last k)) m t i = 0) :
    (∀ t, agentMean (x (Fin.last k) t) = agentMean (x (Fin.last k) 0)) ∧
      (∀ t i, topConsensusError (x (Fin.last k)) t i =
        Real.exp (-lam * t) • ∑ j : Fin m, (t ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) •
          ODE.dampedError lam (fun s ↦ topConsensusError (x (Fin.last k)) s i) (j : ℕ) 0) ∧
      AchievesTopConsensus (x (Fin.last k)) ∧
      Tendsto (fun t ↦ consensusParam (x (Fin.last k) t)) atTop (𝓝 0) := by
  have hmean := agentMean_top_eq_initial_of_isIndirectControlledSol hx hbal
  have he_reg : ∀ i, ContDiff ℝ m (fun s ↦ topConsensusError (x (Fin.last k)) s i) :=
    fun i ↦ (hreg i).sub contDiff_const
  have he_zero : ∀ i t,
      ODE.dampedError lam (fun s ↦ topConsensusError (x (Fin.last k)) s i) m t = 0 :=
    fun i t ↦ agentDampedError_eq_dampedError_topConsensusError hmean m t i ▸ herr t i
  have hcons : AchievesTopConsensus (x (Fin.last k)) := fun i ↦ by
    have hnorm : Tendsto (fun t ↦ ‖topConsensusError (x (Fin.last k)) t i‖) atTop (𝓝 0) := by
      simpa using (ODE.tendsto_zero_of_dampedError_eq_zero hlam (he_reg i) (he_zero i)).norm
    exact hnorm.congr fun t ↦ by rw [topConsensusError_apply, hmean t]
  exact ⟨hmean, fun t i ↦ ODE.eq_exp_smul_sum_dampedError_zero (he_reg i) (he_zero i) t, hcons,
    (achievesTopConsensus_iff_tendsto_consensusParam (x (Fin.last k))).mp hcons⟩
/-- Closed-form trajectory formula for any `C²` multi-agent profile `w` satisfying the second-order
damped consensus differential equation relative to `agentMean (w 0)`. -/
theorem eq_closedForm_of_secondOrder_consensusError {lam : ℝ} {w : ℝ → ι → E}
    (hw : ∀ i, ContDiff ℝ 2 (fun s ↦ w s i))
    (hode : ∀ t i, iteratedDeriv 2 (fun s ↦ w s i) t + (2 * lam) • deriv (fun s ↦ w s i) t +
      (lam ^ 2) • (w t i - agentMean (w 0)) = 0) (t : ℝ) (i : ι) :
    w t i = agentMean (w 0) + Real.exp (-lam * t) • (w 0 i - agentMean (w 0) +
      t • (deriv (fun s ↦ w s i) 0 + lam • (w 0 i - agentMean (w 0)))) := by
  let e : ℝ → E := fun s ↦ w s i - agentMean (w 0)
  have he : ContDiff ℝ 2 e := (hw i).sub contDiff_const
  have hderiv : deriv e = deriv (fun s ↦ w s i) :=
    funext fun _ ↦ deriv_sub_const (f := fun r ↦ w r i) (agentMean (w 0))
  have hdamp : ∀ s, ODE.dampedError lam e 2 s = 0 := fun s ↦ by
    rw [ODE.dampedError_two he s, iteratedDeriv_succ', hderiv, ← iteratedDeriv_succ']
    exact hode s i
  have hsol := ODE.eq_exp_smul_of_dampedError_two_eq_zero he hdamp t
  dsimp only [e] at hsol; rw [congrFun hderiv 0] at hsol; exact eq_add_of_sub_eq' hsol
/-- Conservation of `agentMean (w t) = agentMean (w 0)` for any `C²` solution of the second-order
damped consensus ODE whose initial derivative satisfies a weight-balanced consensus sum. -/
theorem agentMean_eq_initial_of_secondOrder_consensusError [Nonempty ι] {lam : ℝ} {w : ℝ → ι → E}
    {A₀ : Matrix ι ι ℝ} (hw : ∀ i, ContDiff ℝ 2 (fun s ↦ w s i))
    (hode : ∀ t i, iteratedDeriv 2 (fun s ↦ w s i) t + (2 * lam) • deriv (fun s ↦ w s i) t +
      (lam ^ 2) • (w t i - agentMean (w 0)) = 0) (hbal : A₀.IsWeightBalanced)
    (hinit : ∀ i, deriv (fun s ↦ w s i) 0 = ∑ j, A₀ i j • (w 0 j - w 0 i)) (t : ℝ) :
    agentMean (w t) = agentMean (w 0) := by
  have hcf : w t = fun i ↦ agentMean (w 0) + Real.exp (-lam * t) • ((w 0 i - agentMean (w 0)) +
      t • (deriv (fun s ↦ w s i) 0 + lam • (w 0 i - agentMean (w 0)))) :=
    funext (eq_closedForm_of_secondOrder_consensusError hw hode t)
  have hdev : agentMean (fun i ↦ w 0 i - agentMean (w 0)) = 0 := by
    rw [agentMean_def, sum_sub_agentMean_eq_zero, smul_zero]
  have hder : agentMean (fun i ↦ deriv (fun s ↦ w s i) 0) = 0 := by
    rw [funext hinit]; exact agentMean_interaction_eq_zero_of_isWeightBalanced hbal (w 0)
  rw [hcf, agentMean_add, agentMean_const, agentMean_smul, agentMean_add, hdev, zero_add,
    agentMean_smul, agentMean_add, hder, zero_add, agentMean_smul, hdev,
    smul_zero, smul_zero, smul_zero, add_zero]
end NormedSpace
end IndirectErrorDefs

section HierarchyCounterexamples
/-- Full trajectory counterexample at `r = 1` on `Fin 3` and `EuclideanSpace ℝ (Fin 2)` separating
`ODE.dampedBinomialOp 3 1 = 0` (`e_i^{[2]} = 0`) from `agentDampedError 3 (x 1) 0 = 0`
(`e_i^{[1]} = 0`) under `Matrix.undirectedCycle3`. -/
theorem indirectHierarchy_index_shift_trajectory_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, 0]
    let A : (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun _ ↦ Matrix.undirectedCycle3
    let x : Fin 2 → ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![fun t i ↦ (-1 / 3 * Real.exp (-3 * t)) • v₀ i, fun t i ↦ Real.exp (-3 * t) • v₀ i]
    (∀ y, (A y).IsNonnegWeightMatrix ∧ (A y).IsSymm ∧
      (A y).IsWeightBalanced ∧ (A y).IsStronglyConnected) ∧
    IsIndirectControlledSol (0 : Fin 1) A 0 x ∧ 0 < consensusParam (x 1 0) ∧
    (∀ t i, ODE.dampedBinomialOp 3 1 (fun s ↦ instantConsensusError (x 1) s i) t = 0) ∧
    AchievesTopConsensus (x 1) ∧ agentDampedError 3 (x 1) 0 0 0 ≠ 0 := by
  intro e₀ v₀ A x
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  have hv₀_sum : ∑ j : Fin 3, v₀ j = 0 := by simp [v₀, Fin.sum_univ_three]
  have hv₀_int : ∀ i : Fin 3,
      ∑ j : Fin 3, Matrix.undirectedCycle3 i j • (v₀ j - v₀ i) = (-3 : ℝ) • v₀ i := fun i ↦ by
    have h1 : ∀ j : Fin 3, Matrix.undirectedCycle3 i j • (v₀ j - v₀ i) = v₀ j - v₀ i := fun j ↦ by
      by_cases hij : i = j; · subst hij; simp
      · simp [Matrix.undirectedCycle3_apply, hij]
    simp_rw [h1]; rw [Finset.sum_sub_distrib, hv₀_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, zero_sub, ← Nat.cast_smul_eq_nsmul ℝ, ← neg_smul]; norm_num
  have hA : ∀ y, (A y).IsNonnegWeightMatrix ∧ (A y).IsSymm ∧
      (A y).IsWeightBalanced ∧ (A y).IsStronglyConnected := fun _ ↦
    ⟨Matrix.undirectedCycle3_properties.1, Matrix.undirectedCycle3_properties.2.1,
      Matrix.undirectedCycle3_properties.2.2.1, Matrix.undirectedCycle3_properties.2.2.2.1⟩
  have hx_sol : IsIndirectControlledSol (0 : Fin 1) A 0 x := by
    refine ⟨fun t i ↦ ?_, fun l hl ↦ (hl (Subsingleton.elim l 0)).elim, fun t i ↦ ?_⟩
    · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-3 * s)) (-3 * Real.exp (-3 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp
      have hsc : HasDerivAt (fun s : ℝ ↦ -1 / 3 * Real.exp (-3 * s)) (Real.exp (-3 * t)) t := by
        convert hexp.const_mul (-1 / 3 : ℝ) using 1; ring
      simpa [x] using hsc.smul_const (v₀ i)
    · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-3 * s)) (-3 * Real.exp (-3 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-3 : ℝ)).exp
      have hrhs : (∑ j : Fin 3, A (x 0 t) i j • (x 1 t j - x 1 t i)) =
          (-3 * Real.exp (-3 * t)) • v₀ i := by
        calc ∑ j : Fin 3, Matrix.undirectedCycle3 i j •
              (Real.exp (-3 * t) • v₀ j - Real.exp (-3 * t) • v₀ i)
            = Real.exp (-3 * t) • ∑ j : Fin 3, Matrix.undirectedCycle3 i j • (v₀ j - v₀ i) := by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_sub, smul_comm]
          _ = (-3 * Real.exp (-3 * t)) • v₀ i := by rw [hv₀_int i, smul_smul, mul_comm]
      change HasDerivAt (fun s ↦ Real.exp (-3 * s) • v₀ i)
        (∑ j : Fin 3, A (x 0 t) i j • (x 1 t j - x 1 t i)) t
      rw [hrhs]; exact hexp.smul_const (v₀ i)
  have hmean_zero : ∀ t, agentMean (x 1 t) = 0 := fun t ↦ by
    change agentMean (fun j ↦ Real.exp (-3 * t) • v₀ j) = 0
    rw [agentMean_smul, agentMean_def, hv₀_sum, smul_zero, smul_zero]
  have herr_eq : ∀ i, (fun s ↦ instantConsensusError (x 1) s i) =
      fun s ↦ Real.exp (-3 * s) • ∑ k : Fin 1, (s ^ (k : ℕ)) • (![v₀ i] k) := fun i ↦ by
    ext s; rw [instantConsensusError_apply, hmean_zero s]; simp [x]
  have hbin : ∀ t i, ODE.dampedBinomialOp 3 1 (fun s ↦ instantConsensusError (x 1) s i) t = 0 :=
    fun t i ↦ herr_eq i ▸ ODE.dampedBinomialOp_exp_neg_mul_smul_poly_eq_zero 3 1 ![v₀ i] t
  have hdamp : ∀ t i, agentDampedError 3 (x 1) 1 t i = 0 := fun t i ↦ by
    rw [agentDampedError_eq_dampedBinomialOp
      (herr_eq i ▸ ODE.contDiff_exp_neg_mul_smul_poly 3 1 ![v₀ i]) t]; exact hbin t i
  have hhier := indirectZControl_hierarchy_consensus (by norm_num : (0 : ℝ) < 3) hx_sol
    (fun t ↦ (hA (x 0 t)).2.2.1)
    (fun _ ↦ ((contDiff_const.mul contDiff_id).exp).smul contDiff_const) hdamp
  have hdisp : 0 < consensusParam (x 1 0) :=
    lt_of_le_of_ne (consensusParam_nonneg _) fun h0 ↦ by
      have hall := (consensusParam_eq_zero_iff (x 1 0)).mp h0.symm
      have h02 : x 1 0 0 = x 1 0 2 := (hall 0).trans (hall 2).symm; simp [x, v₀, he₀_ne] at h02
  have hne0 : agentDampedError 3 (x 1) 0 0 0 ≠ 0 := by
    rw [agentDampedError_zero, hmean_zero 0, sub_zero]; simpa [x, v₀] using he₀_ne
  exact ⟨hA, hx_sol, hdisp, hbin, hhier.2.2.1, hne0⟩
/-- Second-order (`r = 2`) smooth zero-mean multi-agent profile counterexample on `Fin 3` and
`EuclideanSpace ℝ (Fin 2)` separating `ODE.dampedBinomialOp 1 2 = 0` (`e_i^{[3]} = 0`) from
`agentDampedError 1 w 1 = 0` (`e_i^{[2]} = 0`). -/
theorem indirectHierarchy_index_shift_order2_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, 0]
    let w : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun t i ↦ ((1 + t) * Real.exp (-t)) • v₀ i
    (∀ i, ContDiff ℝ ⊤ (fun s ↦ w s i)) ∧ (∀ t, agentMean (w t) = 0) ∧ 0 < consensusParam (w 0) ∧
    (∀ t i, ODE.dampedBinomialOp 1 2 (fun s ↦ instantConsensusError w s i) t = 0) ∧
    AchievesTopConsensus w ∧ agentDampedError 1 w 1 0 0 ≠ 0 := by
  intro e₀ v₀ w
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    simpa [e₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
  have hv₀_sum : ∑ j : Fin 3, v₀ j = 0 := by simp [v₀, Fin.sum_univ_three]
  have hw_mean : ∀ t, agentMean (w t) = 0 := fun t ↦ by
    change agentMean (fun j ↦ ((1 + t) * Real.exp (-t)) • v₀ j) = 0
    rw [agentMean_smul, agentMean_def, hv₀_sum, smul_zero, smul_zero]
  have hw_poly : ∀ i, (fun s ↦ w s i) =
      fun s ↦ Real.exp (-(1 : ℝ) * s) • ∑ k : Fin 2, (s ^ (k : ℕ)) • (![v₀ i, v₀ i] k) := fun i ↦ by
    ext s α; simp [w, Fin.sum_univ_two, smul_add, smul_smul]; ring
  have herr_eq : ∀ i, (fun s ↦ instantConsensusError w s i) = fun s ↦ w s i := fun i ↦ by
    ext s; simp [instantConsensusError_apply, hw_mean s]
  have hcons : AchievesTopConsensus w := fun i ↦ by
    have htend := hw_poly i ▸ ODE.tendsto_exp_neg_mul_smul_poly_atTop zero_lt_one 2 ![v₀ i, v₀ i]
    have hnorm : Tendsto (fun t ↦ ‖w t i‖) atTop (𝓝 0) := by simpa using htend.norm
    exact hnorm.congr fun t ↦ by simp [hw_mean t]
  have hdisp : 0 < consensusParam (w 0) :=
    lt_of_le_of_ne (consensusParam_nonneg _) fun h0 ↦ by
      have hall := (consensusParam_eq_zero_iff (w 0)).mp h0.symm
      have h02 : w 0 0 = w 0 2 := (hall 0).trans (hall 2).symm; simp [w, v₀, he₀_ne] at h02
  have hd1 : agentDampedError 1 w 1 0 0 = e₀ := by
    rw [agentDampedError_def, herr_eq 0, show (fun s ↦ w s 0) = fun s ↦ Real.exp (-(1 : ℝ) * s) •
        ∑ k : Fin 2, (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • (![e₀, e₀] k) by
      ext s α; simp [w, v₀, Fin.sum_univ_two, smul_add, smul_smul]; ring]
    simpa using ODE.dampedError_exp_neg_mul_smul_taylor_zero 1 ![e₀, e₀] 1
  exact ⟨fun i ↦ hw_poly i ▸ ODE.contDiff_exp_neg_mul_smul_poly 1 2 ![v₀ i, v₀ i], hw_mean, hdisp,
    fun t i ↦ by rw [herr_eq i, hw_poly i]
                 exact ODE.dampedBinomialOp_exp_neg_mul_smul_poly_eq_zero 1 2 ![v₀ i, v₀ i] t,
    hcons, hd1.symm ▸ he₀_ne⟩
end HierarchyCounterexamples

/-! ### 2. Abstract Indirect Right-Hand Sides and Zero-Sum Compatibility Laws -/

section CompatibilityRHS
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [Fintype ι] in
private lemma isSymm_pairInnerMul {b : Matrix ι ι ℝ} (hb : b.IsSymm) (x v : ι → E) :
    (Matrix.of fun i j ↦ b i j * ⟪x i - x j, v i - v j⟫_ℝ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, hb.apply i j]
  rw [show x j - x i = -(x i - x j) by abel, show v j - v i = -(v i - v j) by abel,
    inner_neg_left, inner_neg_right, neg_neg]
private lemma sum_mul_sub_eq_zero_of_isWeightBalanced {M : Matrix ι ι ℝ}
    (hM : M.IsWeightBalanced) (N : Matrix ι ι ℝ) (k : ι) :
    ∑ i, ∑ j, M i j * (N j k - N i k) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hleft : ∑ i, ∑ j, M i j * N j k = ∑ j, M.inWeight j * N j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, Matrix.inWeight_def]
  have hright : ∑ i, ∑ j, M i j * N i k = ∑ i, M.outWeight i * N i k :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, Matrix.outWeight_def]
  rw [hleft, hright, show ∑ j, M.inWeight j * N j k = ∑ i, M.outWeight i * N i k from
    Finset.sum_congr rfl fun j _ ↦ by rw [hM.outWeight_eq_inWeight j], sub_self]
private lemma sum_double_mul_sub_smul_eq_zero {M : Matrix ι ι ℝ} (hM : M.IsWeightBalanced)
    (N : Matrix ι ι ℝ) (q : ι → E) : ∑ i, ∑ j, ∑ k, (M i j * (N j k - N i k)) • q k = 0 := by
  have hswap : ∑ i, ∑ j, ∑ k, (M i j * (N j k - N i k)) • q k =
      ∑ k, (∑ i, ∑ j, M i j * (N j k - N i k)) • q k := by
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [Finset.sum_smul]
  rw [hswap]; exact Finset.sum_eq_zero fun k _ ↦ by
    rw [sum_mul_sub_eq_zero_of_isWeightBalanced hM N k, zero_smul]
private lemma sum_triple_mul_sub_smul_eq_zero {A : Matrix ι ι ℝ} (hA : A.IsWeightBalanced)
    (g : ι → ι → E) : ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • g k l = 0 := by
  have hswap : ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • g k l =
      ∑ k, ∑ l, (A k l * ∑ i, ∑ j, A i j * (A j k - A i k)) • g k l := by
    calc ∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • g k l
        = ∑ k, ∑ i, ∑ j, ∑ l, (A i j * A k l * (A j k - A i k)) • g k l := by
            conv_lhs => enter [2, i]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = ∑ k, ∑ l, ∑ i, ∑ j, (A i j * A k l * (A j k - A i k)) • g k l := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            conv_lhs => enter [2, i]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = ∑ k, ∑ l, (A k l * ∑ i, ∑ j, A i j * (A j k - A i k)) • g k l :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
              rw [Finset.mul_sum, Finset.sum_smul]; exact Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.mul_sum, Finset.sum_smul]
                exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ring
  rw [hswap]; exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by
    rw [sum_mul_sub_eq_zero_of_isWeightBalanced hA A k, mul_zero, zero_smul]
private lemma sum_outWeight_smul_eq_sum_smul {M : Matrix ι ι ℝ}
    (hM : M.IsWeightBalanced) (f : ι → E) :
    ∑ i, M.outWeight i • f i = ∑ i, ∑ j, M i j • f j := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_smul, ← Matrix.inWeight_def, hM.outWeight_eq_inWeight i]
private lemma sum_outWeight_mul_smul_eq {M : Matrix ι ι ℝ} (hM : M.IsWeightBalanced)
    (c : ι → ℝ) (z : ι → E) :
    ∑ i, (c i * M.outWeight i) • z i = ∑ i, ∑ j, (M i j * c j) • z j := by
  simpa only [mul_comm (c _), mul_smul] using sum_outWeight_smul_eq_sum_smul hM (fun j ↦ c j • z j)
/-- Right-hand side vector `posIndirectRHS lam A b x v w i` for second- and third-order position
actuation (`w = v` and `w = z`). -/
noncomputable def posIndirectRHS (lam : ℝ) (A b : Matrix ι ι ℝ) (x v w : ι → E) (i : ι) : E :=
  (∑ j, b i j • (inner ℝ (x i - x j) (v i - v j)) • (w j - w i)) +
    (∑ j, ∑ k, (A i j * (A j k - A i k)) • w k) + ((A.outWeight i) ^ 2) • w i -
    (∑ j, (A i j * A.outWeight j) • w j) + (2 * lam) • (∑ j, A i j • (w j - w i)) +
    (lam ^ 2) • (w i - agentMean w)
theorem posIndirectRHS_def (lam : ℝ) (A b : Matrix ι ι ℝ) (x v w : ι → E) (i : ι) :
    posIndirectRHS lam A b x v w i =
      (∑ j, b i j • (inner ℝ (x i - x j) (v i - v j)) • (w j - w i)) +
        (∑ j, ∑ k, (A i j * (A j k - A i k)) • w k) + ((A.outWeight i) ^ 2) • w i -
        (∑ j, (A i j * A.outWeight j) • w j) + (2 * lam) • (∑ j, A i j • (w j - w i)) +
        (lam ^ 2) • (w i - agentMean w) := rfl
/-- Zero-sum compatibility of `posIndirectRHS` under weight-balanced `A` and symmetric `b`. -/
theorem sum_posIndirectRHS_eq_zero [Nonempty ι] (lam : ℝ) {A b : Matrix ι ι ℝ}
    (hA : A.IsWeightBalanced) (hb : b.IsSymm) (x v w : ι → E) :
    ∑ i, posIndirectRHS lam A b x v w i = 0 := by
  have hdotA : (Matrix.of fun i j ↦ b i j * ⟪x i - x j, v i - v j⟫_ℝ).IsWeightBalanced :=
    (isSymm_pairInnerMul hb x v).isWeightBalanced
  have hS1 : ∑ i, ∑ j, b i j • ⟪x i - x j, v i - v j⟫_ℝ • (w j - w i) = 0 := by
    simpa [smul_smul] using sum_interaction_eq_zero_of_isWeightBalanced hdotA w
  have hS2 := sum_double_mul_sub_smul_eq_zero hA A w
  have hS3 : ∑ i, (A.outWeight i ^ 2) • w i = ∑ i, ∑ j, (A i j * A.outWeight j) • w j := by
    simpa [sq] using sum_outWeight_mul_smul_eq hA A.outWeight w
  have hS4 : ∑ i, (2 * lam) • ∑ j, A i j • (w j - w i) = 0 := by
    rw [← Finset.smul_sum, sum_interaction_eq_zero_of_isWeightBalanced hA w, smul_zero]
  have hS5 : ∑ i, (lam ^ 2) • (w i - agentMean w) = 0 := by
    rw [← Finset.smul_sum, sum_sub_agentMean_eq_zero, smul_zero]
  simp_rw [posIndirectRHS_def]
  repeat first | rw [Finset.sum_add_distrib] | rw [Finset.sum_sub_distrib]
  rw [hS1, hS2, hS3, hS4, hS5]; abel
/-- Exact third-order velocity-actuated indirect Z-control residual with `(z l - z k)`. -/
noncomputable def velIndirectRHS (lam : ℝ) (A b a20 : Matrix ι ι ℝ) (x v z : ι → E) (i : ι) : E :=
  let s : ι → ι → ℝ := fun p q ↦ inner ℝ (x p - x q) (v p - v q)
  let dotA : ι → ι → ℝ := fun p q ↦ b p q * s p q
  let dotR : ι → ℝ := fun m ↦ ∑ k, b m k * s m k
  (∑ j, a20 i j • (z j - z i)) + (2 : ℝ) • (∑ j, ∑ k, (dotA i j * (A j k - A i k)) • z k) +
    (2 * A.outWeight i * dotR i) • z i - (2 : ℝ) • (∑ j, (dotA i j * A.outWeight j) • z j) +
    (∑ j, ∑ k, (A i j * (dotA j k - dotA i k)) • z k) +
    (∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • (z l - z k)) -
    (∑ j, (A i j * dotR j) • z j) - (∑ j, ∑ k, (A i j * A j k * A.outWeight j) • (z k - z j)) +
    (A.outWeight i * dotR i) • z i + (∑ j, (A i j * (A.outWeight i) ^ 2) • (z j - z i)) +
    (3 * lam) • (∑ j, dotA i j • (z j - z i)) +
    (3 * lam) • (∑ j, ∑ k, (A i j * (A j k - A i k)) • z k) +
    (3 * lam * (A.outWeight i) ^ 2) • z i - (3 * lam) • (∑ j, (A i j * A.outWeight j) • z j) +
    (3 * lam ^ 2) • (∑ j, A i j • (z j - z i)) + (lam ^ 3) • (z i - agentMean z)
theorem velIndirectRHS_def (lam : ℝ) (A b a20 : Matrix ι ι ℝ) (x v z : ι → E) (i : ι) :
    velIndirectRHS lam A b a20 x v z i =
      let s : ι → ι → ℝ := fun p q ↦ inner ℝ (x p - x q) (v p - v q)
      let dotA : ι → ι → ℝ := fun p q ↦ b p q * s p q
      let dotR : ι → ℝ := fun m ↦ ∑ k, b m k * s m k
      (∑ j, a20 i j • (z j - z i)) + (2 : ℝ) • (∑ j, ∑ k, (dotA i j * (A j k - A i k)) • z k) +
        (2 * A.outWeight i * dotR i) • z i - (2 : ℝ) • (∑ j, (dotA i j * A.outWeight j) • z j) +
        (∑ j, ∑ k, (A i j * (dotA j k - dotA i k)) • z k) +
        (∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • (z l - z k)) -
        (∑ j, (A i j * dotR j) • z j) - (∑ j, ∑ k, (A i j * A j k * A.outWeight j) • (z k - z j)) +
        (A.outWeight i * dotR i) • z i + (∑ j, (A i j * (A.outWeight i) ^ 2) • (z j - z i)) +
        (3 * lam) • (∑ j, dotA i j • (z j - z i)) +
        (3 * lam) • (∑ j, ∑ k, (A i j * (A j k - A i k)) • z k) +
        (3 * lam * (A.outWeight i) ^ 2) • z i - (3 * lam) • (∑ j, (A i j * A.outWeight j) • z j) +
        (3 * lam ^ 2) • (∑ j, A i j • (z j - z i)) + (lam ^ 3) • (z i - agentMean z) := rfl
/-- Printed velocity-actuated right-hand side vector with `(z k - z l)` in the triple sum. -/
noncomputable def velIndirectRHSPaper (lam : ℝ) (A b a20 : Matrix ι ι ℝ)
    (x v z : ι → E) (i : ι) : E :=
  let s : ι → ι → ℝ := fun p q ↦ inner ℝ (x p - x q) (v p - v q)
  let dotA : ι → ι → ℝ := fun p q ↦ b p q * s p q
  let dotR : ι → ℝ := fun m ↦ ∑ k, b m k * s m k
  (∑ j, a20 i j • (z j - z i)) + (2 : ℝ) • (∑ j, ∑ k, (dotA i j * (A j k - A i k)) • z k) +
    (2 * A.outWeight i * dotR i) • z i - (2 : ℝ) • (∑ j, (dotA i j * A.outWeight j) • z j) +
    (∑ j, ∑ k, (A i j * (dotA j k - dotA i k)) • z k) +
    (∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • (z k - z l)) -
    (∑ j, (A i j * dotR j) • z j) - (∑ j, ∑ k, (A i j * A j k * A.outWeight j) • (z k - z j)) +
    (A.outWeight i * dotR i) • z i + (∑ j, (A i j * (A.outWeight i) ^ 2) • (z j - z i)) +
    (3 * lam) • (∑ j, dotA i j • (z j - z i)) +
    (3 * lam) • (∑ j, ∑ k, (A i j * (A j k - A i k)) • z k) +
    (3 * lam * (A.outWeight i) ^ 2) • z i - (3 * lam) • (∑ j, (A i j * A.outWeight j) • z j) +
    (3 * lam ^ 2) • (∑ j, A i j • (z j - z i)) + (lam ^ 3) • (z i - agentMean z)
theorem velIndirectRHSPaper_def (lam : ℝ) (A b a20 : Matrix ι ι ℝ) (x v z : ι → E) (i : ι) :
    velIndirectRHSPaper lam A b a20 x v z i =
      let s : ι → ι → ℝ := fun p q ↦ inner ℝ (x p - x q) (v p - v q)
      let dotA : ι → ι → ℝ := fun p q ↦ b p q * s p q
      let dotR : ι → ℝ := fun m ↦ ∑ k, b m k * s m k
      (∑ j, a20 i j • (z j - z i)) + (2 : ℝ) • (∑ j, ∑ k, (dotA i j * (A j k - A i k)) • z k) +
        (2 * A.outWeight i * dotR i) • z i - (2 : ℝ) • (∑ j, (dotA i j * A.outWeight j) • z j) +
        (∑ j, ∑ k, (A i j * (dotA j k - dotA i k)) • z k) +
        (∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • (z k - z l)) -
        (∑ j, (A i j * dotR j) • z j) - (∑ j, ∑ k, (A i j * A j k * A.outWeight j) • (z k - z j)) +
        (A.outWeight i * dotR i) • z i + (∑ j, (A i j * (A.outWeight i) ^ 2) • (z j - z i)) +
        (3 * lam) • (∑ j, dotA i j • (z j - z i)) +
        (3 * lam) • (∑ j, ∑ k, (A i j * (A j k - A i k)) • z k) +
        (3 * lam * (A.outWeight i) ^ 2) • z i - (3 * lam) • (∑ j, (A i j * A.outWeight j) • z j) +
        (3 * lam ^ 2) • (∑ j, A i j • (z j - z i)) + (lam ^ 3) • (z i - agentMean z) := rfl
/-- Exact difference between `velIndirectRHSPaper` and `velIndirectRHS`. -/
theorem velIndirectRHSPaper_sub_velIndirectRHS (lam : ℝ) (A b a20 : Matrix ι ι ℝ)
    (x v z : ι → E) (i : ι) :
    velIndirectRHSPaper lam A b a20 x v z i - velIndirectRHS lam A b a20 x v z i =
      (2 : ℝ) • ∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • (z k - z l) := by
  have hcancel : (∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • (z k - z l)) -
      (∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • (z l - z k)) =
      (2 : ℝ) • ∑ j, ∑ k, ∑ l, (A i j * A k l * (A j k - A i k)) • (z k - z l) := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
      rw [← smul_sub, show (z k - z l) - (z l - z k) = (2 : ℝ) • (z k - z l) by
        rw [two_smul]; abel, smul_comm]
  rw [velIndirectRHSPaper_def, velIndirectRHS_def]; dsimp only; rw [← hcancel]; abel
/-- Zero-sum compatibility of `velIndirectRHS` under weight-balanced `A` and symmetric `b`,
`a20`. -/
theorem sum_velIndirectRHS_eq_zero [Nonempty ι] (lam : ℝ) {A b a20 : Matrix ι ι ℝ}
    (hA : A.IsWeightBalanced) (hb : b.IsSymm) (ha20 : a20.IsSymm) (x v z : ι → E) :
    ∑ i, velIndirectRHS lam A b a20 x v z i = 0 := by
  let dotM : Matrix ι ι ℝ := Matrix.of fun p q ↦ b p q * ⟪x p - x q, v p - v q⟫_ℝ
  have hdotM_bal : dotM.IsWeightBalanced := (isSymm_pairInnerMul hb x v).isWeightBalanced
  have hT1 := sum_interaction_eq_zero_of_isWeightBalanced ha20.isWeightBalanced z
  have hT2 : ∑ i, (2 : ℝ) • ∑ j, ∑ k, ((b i j * ⟪x i - x j, v i - v j⟫_ℝ) *
      (A j k - A i k)) • z k = 0 := by
    rw [← Finset.smul_sum]
    exact smul_eq_zero_of_right _ (sum_double_mul_sub_smul_eq_zero hdotM_bal A z)
  have hT34 : ∑ i, (2 * A.outWeight i * ∑ k, b i k * ⟪x i - x k, v i - v k⟫_ℝ) • z i =
      ∑ i, (2 : ℝ) • ∑ j, ((b i j * ⟪x i - x j, v i - v j⟫_ℝ) * A.outWeight j) • z j := by
    refine (sum_outWeight_mul_smul_eq hdotM_bal (fun j ↦ 2 * A.outWeight j) z).trans ?_
    simp_rw [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [dotM, Matrix.of_apply]; congr 1; ring
  have hT5 : ∑ i, ∑ j, ∑ k, (A i j *
      (b j k * ⟪x j - x k, v j - v k⟫_ℝ - b i k * ⟪x i - x k, v i - v k⟫_ℝ)) • z k = 0 :=
    sum_double_mul_sub_smul_eq_zero hA dotM z
  have hT6 := sum_triple_mul_sub_smul_eq_zero hA (fun k l ↦ z l - z k)
  have hT97 : ∑ i, (A.outWeight i * ∑ k, b i k * ⟪x i - x k, v i - v k⟫_ℝ) • z i =
      ∑ i, ∑ j, (A i j * ∑ k, b j k * ⟪x j - x k, v j - v k⟫_ℝ) • z j := by
    simpa only [mul_comm (A.outWeight _)] using
      sum_outWeight_mul_smul_eq hA (fun m ↦ ∑ k, b m k * ⟪x m - x k, v m - v k⟫_ℝ) z
  have hT108 : ∑ i, ∑ j, (A i j * A.outWeight i ^ 2) • (z j - z i) =
      ∑ i, ∑ j, ∑ k, (A i j * A j k * A.outWeight j) • (z k - z j) := by
    refine Eq.trans ?_ ((sum_outWeight_smul_eq_sum_smul hA
      (fun j ↦ ∑ k, (A j k * A.outWeight j) • (z k - z j))).trans ?_)
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]; congr 1; ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_assoc]
  have hT11 : ∑ i, (3 * lam) • ∑ j, (b i j * ⟪x i - x j, v i - v j⟫_ℝ) • (z j - z i) = 0 := by
    rw [← Finset.smul_sum]
    exact smul_eq_zero_of_right _ (sum_interaction_eq_zero_of_isWeightBalanced hdotM_bal z)
  have hT12 : ∑ i, (3 * lam) • ∑ j, ∑ k, (A i j * (A j k - A i k)) • z k = 0 := by
    rw [← Finset.smul_sum, sum_double_mul_sub_smul_eq_zero hA A z, smul_zero]
  have hT1314 : ∑ i, (3 * lam * A.outWeight i ^ 2) • z i =
      ∑ i, (3 * lam) • ∑ j, (A i j * A.outWeight j) • z j := by
    refine Eq.trans ?_ ((sum_outWeight_mul_smul_eq hA (fun j ↦ 3 * lam * A.outWeight j) z).trans ?_)
    · exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring
    · simp_rw [Finset.smul_sum, smul_smul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by congr 1; ring
  have hT15 : ∑ i, (3 * lam ^ 2) • ∑ j, A i j • (z j - z i) = 0 := by
    rw [← Finset.smul_sum, sum_interaction_eq_zero_of_isWeightBalanced hA z, smul_zero]
  have hT16 : ∑ i, (lam ^ 3) • (z i - agentMean z) = 0 := by
    rw [← Finset.smul_sum, sum_sub_agentMean_eq_zero, smul_zero]
  simp_rw [velIndirectRHS_def]
  repeat first | rw [Finset.sum_add_distrib] | rw [Finset.sum_sub_distrib]
  rw [hT1, hT2, hT34, hT5, hT6, hT97, hT108, hT11, hT12, hT1314, hT15, hT16]; abel
/-- Zero-sum compatibility of `velIndirectRHSPaper` under weight-balanced `A` and symmetric `b`,
`a20`. -/
theorem sum_velIndirectRHSPaper_eq_zero [Nonempty ι] (lam : ℝ) {A b a20 : Matrix ι ι ℝ}
    (hA : A.IsWeightBalanced) (hb : b.IsSymm) (ha20 : a20.IsSymm) (x v z : ι → E) :
    ∑ i, velIndirectRHSPaper lam A b a20 x v z i = 0 := by
  have hdiff : ∑ i, (velIndirectRHSPaper lam A b a20 x v z i -
      velIndirectRHS lam A b a20 x v z i) = 0 := by
    simp_rw [velIndirectRHSPaper_sub_velIndirectRHS, ← Finset.smul_sum,
      sum_triple_mul_sub_smul_eq_zero hA (fun k l ↦ z k - z l), smul_zero]
  rwa [Finset.sum_sub_distrib, sum_velIndirectRHS_eq_zero lam hA hb ha20 x v z, sub_zero] at hdiff
end CompatibilityRHS

/-! ### 3. Stacked Block Matrix, Rigid-Motion Kernel, and Structural Rank Deficiency -/

section IndirectBlockAction
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Agentwise linear operator `indirectBlockAction b x w u i` for the indirect Z-control LHS. -/
def indirectBlockAction (b : Matrix ι ι ℝ) (x w u : ι → E) (i : ι) : E :=
  ∑ j, b i j • (inner ℝ (x i - x j) (u i - u j)) • (w j - w i)
theorem indirectBlockAction_def (b : Matrix ι ι ℝ) (x w u : ι → E) (i : ι) :
    indirectBlockAction b x w u i =
      ∑ j, b i j • (inner ℝ (x i - x j) (u i - u j)) • (w j - w i) := rfl
@[simp, grind =] theorem indirectBlockAction_apply (b : Matrix ι ι ℝ) (x w u : ι → E) (i : ι) :
    indirectBlockAction b x w u i =
      ∑ j, b i j • (inner ℝ (x i - x j) (u i - u j)) • (w j - w i) := rfl
/-- Evaluating `indirectBlockAction b x w` on a spatially constant control field `fun _ ↦ c`
yields `0` at every agent `i`. -/
theorem indirectBlockAction_const (b : Matrix ι ι ℝ) (x w : ι → E) (c : E) (i : ι) :
    indirectBlockAction b x w (fun _ ↦ c) i = 0 := by simp [indirectBlockAction_apply]
/-- Necessary zero-sum solvability condition: if `b.IsSymm` and `indirectBlockAction = -R`, then
`∑ i, R i = 0`. -/
theorem sum_eq_zero_of_indirectBlockAction_eq_neg {b : Matrix ι ι ℝ} (hb : b.IsSymm)
    {x w u R : ι → E} (hsol : ∀ i, indirectBlockAction b x w u i = -R i) : ∑ i, R i = 0 := by
  have hsum : ∑ i, indirectBlockAction b x w u i = 0 := by
    simpa [indirectBlockAction_apply, smul_smul] using
      sum_interaction_eq_zero_of_isWeightBalanced (isSymm_pairInnerMul hb x u).isWeightBalanced w
  simp_rw [hsol, Finset.sum_neg_distrib, neg_eq_zero] at hsum; exact hsum
end IndirectBlockAction

section Stacking
variable {ι : Type*} {d : ℕ}
/-- Stacks `ι`-indexed `ℝ^d` agent vectors into `EuclideanSpace ℝ (ι × Fin d)`. -/
def stackAgents (u : ι → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (ι × Fin d) :=
  WithLp.toLp 2 fun p : ι × Fin d ↦ (u p.1).ofLp p.2
theorem stackAgents_def (u : ι → EuclideanSpace ℝ (Fin d)) :
    stackAgents u = WithLp.toLp 2 fun p : ι × Fin d ↦ (u p.1).ofLp p.2 := rfl
/-- Unstacks `EuclideanSpace ℝ (ι × Fin d)` into an `ι`-indexed family in `ℝ^d`. -/
def unstackAgents (U : EuclideanSpace ℝ (ι × Fin d)) (i : ι) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun α : Fin d ↦ U.ofLp (i, α)
theorem unstackAgents_def (U : EuclideanSpace ℝ (ι × Fin d)) (i : ι) :
    unstackAgents U i = WithLp.toLp 2 fun α : Fin d ↦ U.ofLp (i, α) := rfl
@[simp, grind =] theorem ofLp_stackAgents_apply (u : ι → EuclideanSpace ℝ (Fin d)) (p : ι × Fin d) :
    (stackAgents u).ofLp p = (u p.1).ofLp p.2 := rfl
@[simp, grind =] theorem ofLp_unstackAgents_apply (U : EuclideanSpace ℝ (ι × Fin d))
    (i : ι) (α : Fin d) : (unstackAgents U i).ofLp α = U.ofLp (i, α) := rfl
@[simp, grind =] theorem unstackAgents_stackAgents (u : ι → EuclideanSpace ℝ (Fin d)) :
    unstackAgents (stackAgents u) = u := by ext i α; rfl
@[simp, grind =] theorem stackAgents_unstackAgents (U : EuclideanSpace ℝ (ι × Fin d)) :
    stackAgents (unstackAgents U) = U := by ext ⟨i, α⟩; rfl
@[simp] theorem stackAgents_zero : stackAgents (0 : ι → EuclideanSpace ℝ (Fin d)) = 0 := by
  ext ⟨i, α⟩; rfl
@[simp] theorem stackAgents_add (u v : ι → EuclideanSpace ℝ (Fin d)) :
    stackAgents (u + v) = stackAgents u + stackAgents v := by ext ⟨i, α⟩; rfl
@[simp] theorem stackAgents_neg (u : ι → EuclideanSpace ℝ (Fin d)) :
    stackAgents (-u) = -stackAgents u := by ext ⟨i, α⟩; rfl
@[simp] theorem stackAgents_sub (u v : ι → EuclideanSpace ℝ (Fin d)) :
    stackAgents (u - v) = stackAgents u - stackAgents v := by ext ⟨i, α⟩; rfl
@[simp] theorem stackAgents_smul (c : ℝ) (u : ι → EuclideanSpace ℝ (Fin d)) :
    stackAgents (c • u) = c • stackAgents u := by ext ⟨i, α⟩; rfl
@[simp] theorem unstackAgents_zero : unstackAgents (0 : EuclideanSpace ℝ (ι × Fin d)) = 0 := by
  ext i α; rfl
@[simp] theorem unstackAgents_add (U V : EuclideanSpace ℝ (ι × Fin d)) :
    unstackAgents (U + V) = unstackAgents U + unstackAgents V := by ext i α; rfl
@[simp] theorem unstackAgents_neg (U : EuclideanSpace ℝ (ι × Fin d)) :
    unstackAgents (-U) = -unstackAgents U := by ext i α; rfl
@[simp] theorem unstackAgents_smul (c : ℝ) (U : EuclideanSpace ℝ (ι × Fin d)) :
    unstackAgents (c • U) = c • unstackAgents U := by ext i α; rfl
/-- Squared Euclidean norm identity `‖stackAgents u‖ ^ 2 = ∑ i, ‖u i‖ ^ 2`. -/
theorem norm_stackAgents_sq [Fintype ι] (u : ι → EuclideanSpace ℝ (Fin d)) :
    ‖stackAgents u‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, ofLp_stackAgents_apply]
  exact Fintype.sum_prod_type _
end Stacking

section BlockMatrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
/-- `(i, j)`-th `d × d` block `(L_B)_{ij}` of the indirect Z-control matrix. -/
def indirectBlockEntry (b : Matrix ι ι ℝ) (x w : ι → EuclideanSpace ℝ (Fin d))
    (i j : ι) : Matrix (Fin d) (Fin d) ℝ :=
  if i = j then
    ∑ k ∈ Finset.univ.erase i, b i k • Matrix.vecMulVec (w k - w i).ofLp (x i - x k).ofLp
  else (-b i j) • Matrix.vecMulVec (w j - w i).ofLp (x i - x j).ofLp
theorem indirectBlockEntry_def (b : Matrix ι ι ℝ) (x w : ι → EuclideanSpace ℝ (Fin d))
    (i j : ι) : indirectBlockEntry b x w i j =
      if i = j then
        ∑ k ∈ Finset.univ.erase i, b i k • Matrix.vecMulVec (w k - w i).ofLp (x i - x k).ofLp
      else (-b i j) • Matrix.vecMulVec (w j - w i).ofLp (x i - x j).ofLp := rfl
@[simp] theorem indirectBlockEntry_diag (b : Matrix ι ι ℝ) (x w : ι → EuclideanSpace ℝ (Fin d))
    (i : ι) : indirectBlockEntry b x w i i =
      ∑ k ∈ Finset.univ.erase i, b i k • Matrix.vecMulVec (w k - w i).ofLp (x i - x k).ofLp := by
  simp [indirectBlockEntry_def]
theorem indirectBlockEntry_of_ne (b : Matrix ι ι ℝ) (x w : ι → EuclideanSpace ℝ (Fin d))
    {i j : ι} (hij : i ≠ j) : indirectBlockEntry b x w i j =
      (-b i j) • Matrix.vecMulVec (w j - w i).ofLp (x i - x j).ofLp := by
  simp [indirectBlockEntry_def, hij]
/-- Stacked `(ι × Fin d) × (ι × Fin d)` block matrix `L_B(x, w)` assembling `indirectBlockEntry`. -/
def indirectBlockMatrix (b : Matrix ι ι ℝ) (x w : ι → EuclideanSpace ℝ (Fin d)) :
    Matrix (ι × Fin d) (ι × Fin d) ℝ :=
  Matrix.of fun p q : ι × Fin d ↦ indirectBlockEntry b x w p.1 q.1 p.2 q.2
theorem indirectBlockMatrix_def (b : Matrix ι ι ℝ) (x w : ι → EuclideanSpace ℝ (Fin d)) :
    indirectBlockMatrix b x w =
      Matrix.of fun p q : ι × Fin d ↦ indirectBlockEntry b x w p.1 q.1 p.2 q.2 := rfl
@[simp, grind =] theorem indirectBlockMatrix_apply (b : Matrix ι ι ℝ)
    (x w : ι → EuclideanSpace ℝ (Fin d)) (p q : ι × Fin d) :
    indirectBlockMatrix b x w p q = indirectBlockEntry b x w p.1 q.1 p.2 q.2 := rfl
/-- Blockwise `mulVec` equivalence `∑ j, (L_B)_{ij} u_j = indirectBlockAction b x w u i`. -/
theorem sum_indirectBlockEntry_mulVec (b : Matrix ι ι ℝ) (x w u : ι → EuclideanSpace ℝ (Fin d))
    (i : ι) :
    ∑ j, indirectBlockEntry b x w i j *ᵥ (u j).ofLp = (indirectBlockAction b x w u i).ofLp := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), indirectBlockEntry_diag, Matrix.sum_mulVec]
  have hoff : ∑ j ∈ Finset.univ.erase i, indirectBlockEntry b x w i j *ᵥ (u j).ofLp =
      ∑ j ∈ Finset.univ.erase i,
        (-b i j) • (((x i - x j).ofLp ⬝ᵥ (u j).ofLp) • (w j - w i).ofLp) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [indirectBlockEntry_of_ne b x w (Finset.ne_of_mem_erase hj).symm, Matrix.smul_mulVec,
        Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  have hdiag : ∑ k ∈ Finset.univ.erase i,
        (b i k • Matrix.vecMulVec (w k - w i).ofLp (x i - x k).ofLp) *ᵥ (u i).ofLp =
      ∑ j ∈ Finset.univ.erase i, b i j • (((x i - x j).ofLp ⬝ᵥ (u i).ofLp) • (w j - w i).ofLp) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  rw [hdiag, hoff, ← Finset.sum_add_distrib]
  have hcomb : ∑ j ∈ Finset.univ.erase i,
        (b i j • (((x i - x j).ofLp ⬝ᵥ (u i).ofLp) • (w j - w i).ofLp) +
          (-b i j) • (((x i - x j).ofLp ⬝ᵥ (u j).ofLp) • (w j - w i).ofLp)) =
      ∑ j ∈ Finset.univ.erase i, b i j • (⟪x i - x j, u i - u j⟫_ℝ • (w j - w i).ofLp) :=
    Finset.sum_congr rfl fun j _ ↦ by
      have hinn : ⟪x i - x j, u i - u j⟫_ℝ = (x i - x j).ofLp ⬝ᵥ ((u i).ofLp - (u j).ofLp) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]; rfl
      rw [hinn, dotProduct_sub, neg_smul, ← sub_eq_add_neg, ← smul_sub, ← sub_smul]
  have herase_rhs : (indirectBlockAction b x w u i).ofLp =
      ∑ j ∈ Finset.univ.erase i, b i j • (⟪x i - x j, u i - u j⟫_ℝ • (w j - w i).ofLp) := by
    rw [indirectBlockAction_apply]
    change (∑ j, b i j • (⟪x i - x j, u i - u j⟫_ℝ • (w j - w i))).ofLp = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp
  rw [hcomb, herase_rhs]
/-- Stacked operator identity `(L_B).toEuclideanLin (stackAgents u) =
stackAgents (indirectBlockAction b x w u)`. -/
theorem indirectBlockMatrix_toEuclideanLin_stackAgents (b : Matrix ι ι ℝ)
    (x w u : ι → EuclideanSpace ℝ (Fin d)) :
    (indirectBlockMatrix b x w).toEuclideanLin (stackAgents u) =
      stackAgents (indirectBlockAction b x w u) := by
  ext ⟨i, α⟩
  have hcoord : ((indirectBlockMatrix b x w).toEuclideanLin (stackAgents u)).ofLp (i, α) =
      (∑ j : ι, indirectBlockEntry b x w i j *ᵥ (u j).ofLp) α := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, indirectBlockMatrix_apply,
      ofLp_stackAgents_apply, Finset.sum_apply]; exact Fintype.sum_prod_type _
  rw [hcoord, sum_indirectBlockEntry_mulVec, ofLp_stackAgents_apply]
/-- Every block row of `indirectBlockEntry b x w` sums to `0` unconditionally. -/
theorem sum_indirectBlockEntry_row (b : Matrix ι ι ℝ) (x w : ι → EuclideanSpace ℝ (Fin d))
    (i : ι) : ∑ j, indirectBlockEntry b x w i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), indirectBlockEntry_diag]
  have hoff : ∑ j ∈ Finset.univ.erase i, indirectBlockEntry b x w i j =
      -∑ j ∈ Finset.univ.erase i, b i j • Matrix.vecMulVec (w j - w i).ofLp (x i - x j).ofLp := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [indirectBlockEntry_of_ne b x w (Finset.ne_of_mem_erase hj).symm, neg_smul]
  rw [hoff, add_neg_cancel]
private lemma transpose_indirectBlockEntry {b : Matrix ι ι ℝ} (hb : b.IsSymm)
    (x w : ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    (indirectBlockEntry b x w j i)ᵀ = indirectBlockEntry b w x i j := by
  by_cases hij : i = j
  · subst hij; rw [indirectBlockEntry_diag, indirectBlockEntry_diag, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ext α β
    change b i k * (((w k).ofLp β - (w i).ofLp β) * ((x i).ofLp α - (x k).ofLp α)) =
      b i k * (((x k).ofLp α - (x i).ofLp α) * ((w i).ofLp β - (w k).ofLp β)); ring
  · rw [indirectBlockEntry_of_ne b x w (Ne.symm hij), indirectBlockEntry_of_ne b w x hij]; ext α β
    change -b j i * (((w i).ofLp β - (w j).ofLp β) * ((x j).ofLp α - (x i).ofLp α)) =
      -b i j * (((x j).ofLp α - (x i).ofLp α) * ((w i).ofLp β - (w j).ofLp β))
    rw [hb.apply j i]; ring
/-- Under symmetric `b`, `(indirectBlockMatrix b x w)ᵀ = indirectBlockMatrix b w x`. -/
theorem transpose_indirectBlockMatrix {b : Matrix ι ι ℝ} (hb : b.IsSymm)
    (x w : ι → EuclideanSpace ℝ (Fin d)) :
    (indirectBlockMatrix b x w)ᵀ = indirectBlockMatrix b w x := by
  ext ⟨i, α⟩ ⟨j, β⟩
  change (indirectBlockEntry b x w j i)ᵀ α β = indirectBlockEntry b w x i j α β
  rw [transpose_indirectBlockEntry hb]
/-- Under symmetric `b`, every block column of `indirectBlockEntry b x w` sums to `0`. -/
theorem sum_indirectBlockEntry_col {b : Matrix ι ι ℝ} (hb : b.IsSymm)
    (x w : ι → EuclideanSpace ℝ (Fin d)) (j : ι) : ∑ i, indirectBlockEntry b x w i j = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_zero, Matrix.transpose_sum]
  simp_rw [transpose_indirectBlockEntry hb]; exact sum_indirectBlockEntry_row b w x j
/-- Constant fields `stackAgents (fun _ ↦ c)` lie in `ker (indirectBlockMatrix b x w)`. -/
theorem stackAgents_const_mem_ker_indirectBlockMatrix (b : Matrix ι ι ℝ)
    (x w : ι → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    stackAgents (fun _ : ι ↦ c) ∈ LinearMap.ker (indirectBlockMatrix b x w).toEuclideanLin := by
  rw [LinearMap.mem_ker, indirectBlockMatrix_toEuclideanLin_stackAgents,
    show indirectBlockAction b x w (fun _ ↦ c) = 0 from funext (indirectBlockAction_const b x w c),
    stackAgents_zero]
/-- Under symmetric `b`, `stackAgents (fun _ ↦ c)` lies in `ker (indirectBlockMatrix b x w)ᵀ`. -/
theorem stackAgents_const_mem_ker_transpose_indirectBlockMatrix {b : Matrix ι ι ℝ} (hb : b.IsSymm)
    (x w : ι → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    stackAgents (fun _ : ι ↦ c) ∈ LinearMap.ker (indirectBlockMatrix b x w)ᵀ.toEuclideanLin := by
  rw [transpose_indirectBlockMatrix hb]; exact stackAgents_const_mem_ker_indirectBlockMatrix b w x c
/-- Necessary zero-sum solvability condition: if `b.IsSymm` and `L_B U = -R`, then
`∑ i, unstackAgents R i = 0`. -/
theorem sum_unstackAgents_eq_zero_of_indirectBlockMatrix_eq_neg {b : Matrix ι ι ℝ} (hb : b.IsSymm)
    {x w : ι → EuclideanSpace ℝ (Fin d)} {U R : EuclideanSpace ℝ (ι × Fin d)}
    (hsol : (indirectBlockMatrix b x w).toEuclideanLin U = -R) : ∑ i, unstackAgents R i = 0 := by
  rw [← stackAgents_unstackAgents U, indirectBlockMatrix_toEuclideanLin_stackAgents] at hsol
  have hunstack := congrArg unstackAgents hsol
  rw [unstackAgents_stackAgents, unstackAgents_neg] at hunstack
  exact sum_eq_zero_of_indirectBlockAction_eq_neg hb (congrFun hunstack)
/-- Necessary zero-sum solvability condition in `stackAgents` form. -/
theorem sum_eq_zero_of_indirectBlockMatrix_eq_neg_stackAgents {b : Matrix ι ι ℝ} (hb : b.IsSymm)
    {x w R : ι → EuclideanSpace ℝ (Fin d)} {U : EuclideanSpace ℝ (ι × Fin d)}
    (hsol : (indirectBlockMatrix b x w).toEuclideanLin U = -stackAgents R) : ∑ i, R i = 0 := by
  simpa using sum_unstackAgents_eq_zero_of_indirectBlockMatrix_eq_neg hb hsol
private lemma inner_self_toEuclideanLin_eq_zero_of_skew {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ωᵀ = -Ω) (y : EuclideanSpace ℝ (Fin d)) : ⟪y, Ω.toEuclideanLin y⟫_ℝ = 0 := by
  have hadj : ⟪y, Ω.toEuclideanLin y⟫_ℝ = -⟪y, Ω.toEuclideanLin y⟫_ℝ := by
    calc ⟪y, Ω.toEuclideanLin y⟫_ℝ
        = ⟪Ωᴴ.toEuclideanLin y, y⟫_ℝ := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = ⟪(-Ω).toEuclideanLin y, y⟫_ℝ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hΩ]
      _ = -⟪y, Ω.toEuclideanLin y⟫_ℝ := by
            rw [map_neg, LinearMap.neg_apply, inner_neg_left, real_inner_comm]
  linarith
omit [DecidableEq ι] in
/-- Every Euclidean rigid-motion Killing field `u i = c + Ω.toEuclideanLin (x i)` (`Ωᵀ = -Ω`) is
annihilated by `indirectBlockAction b x w`. -/
theorem indirectBlockAction_rigidMotion_eq_zero (b : Matrix ι ι ℝ)
    (x w : ι → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω) (i : ι) :
    indirectBlockAction b x w (fun j ↦ c + Ω.toEuclideanLin (x j)) i = 0 := by
  rw [indirectBlockAction_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [add_sub_add_left_eq_sub, ← map_sub, inner_self_toEuclideanLin_eq_zero_of_skew hΩ,
    zero_smul, smul_zero]
/-- Every stacked rigid-motion Killing field `stackAgents (fun i ↦ c + Ω (x i))` (`Ωᵀ = -Ω`) lies
in `ker (indirectBlockMatrix b x w)`. -/
theorem stackAgents_rigidMotion_mem_ker_indirectBlockMatrix (b : Matrix ι ι ℝ)
    (x w : ι → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω) :
    stackAgents (fun i ↦ c + Ω.toEuclideanLin (x i)) ∈
      LinearMap.ker (indirectBlockMatrix b x w).toEuclideanLin := by
  rw [LinearMap.mem_ker, indirectBlockMatrix_toEuclideanLin_stackAgents,
    show indirectBlockAction b x w (fun i ↦ c + Ω.toEuclideanLin (x i)) = 0 from
      funext (indirectBlockAction_rigidMotion_eq_zero b x w c hΩ),
    stackAgents_zero]
/-- Under symmetric `b`, `stackAgents (fun i ↦ c + Ω (w i))` (`Ωᵀ = -Ω`) lies in
`ker (indirectBlockMatrix b x w)ᵀ`. -/
theorem stackAgents_rigidMotion_mem_ker_transpose_indirectBlockMatrix {b : Matrix ι ι ℝ}
    (hb : b.IsSymm) (x w : ι → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ωᵀ = -Ω) :
    stackAgents (fun i ↦ c + Ω.toEuclideanLin (w i)) ∈
      LinearMap.ker (indirectBlockMatrix b x w)ᵀ.toEuclideanLin := by
  rw [transpose_indirectBlockMatrix hb]
  exact stackAgents_rigidMotion_mem_ker_indirectBlockMatrix b w x c hΩ
omit [Fintype ι] [DecidableEq ι] in
private noncomputable def rigidMotionStackLinearMap (x : ι → EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) × skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) →ₗ[ℝ]
      EuclideanSpace ℝ (ι × Fin d) where
  toFun p := stackAgents fun i ↦ p.1 + p.2.1.toEuclideanLin (x i)
  map_add' p q := by
    rw [← stackAgents_add]; refine congrArg stackAgents (funext fun i ↦ ?_)
    change p.1 + q.1 + (p.2.1 + q.2.1).toEuclideanLin (x i) =
      (p.1 + p.2.1.toEuclideanLin (x i)) + (q.1 + q.2.1.toEuclideanLin (x i))
    rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply]; abel
  map_smul' r p := by
    rw [RingHom.id_apply, ← stackAgents_smul]; refine congrArg stackAgents (funext fun i ↦ ?_)
    change r • p.1 + (r • p.2.1).toEuclideanLin (x i) = r • (p.1 + p.2.1.toEuclideanLin (x i))
    rw [map_smul Matrix.toEuclideanLin, LinearMap.smul_apply, smul_add]
omit [Fintype ι] [DecidableEq ι] in
/-- The parameter space `ℝ^d × so(d)` has dimension `d + d * (d - 1) / 2 = d * (d + 1) / 2`. -/
theorem finrank_rigidMotionDomain (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) =
      d * (d + 1) / 2 := by
  have _ : Module.Free ℝ (skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) :=
    Module.Free.of_equiv (Matrix.skewStrictUpperLinearEquiv (Fin d)).symm
  have _ : Module.Finite ℝ (skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) :=
    Module.Finite.equiv (Matrix.skewStrictUpperLinearEquiv (Fin d)).symm
  rw [Module.finrank_prod, finrank_euclideanSpace_fin,
    Matrix.finrank_skewAdjoint_matrix_fin_eq_choose]
  calc d + d.choose 2 = d.choose 1 + d.choose 2 := by rw [Nat.choose_one_right]
    _ = (d + 1).choose 2 := (Nat.choose_succ_succ d 1).symm
    _ = d * (d + 1) / 2 := by rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
omit [Fintype ι] [DecidableEq ι] in
private lemma rigidMotionStackLinearMap_injective {x : ι → EuclideanSpace ℝ (Fin d)}
    (hspan : ∃ i₀ : ι, Submodule.span ℝ (Set.range fun i : ι ↦ x i - x i₀) = ⊤) :
    Function.Injective (rigidMotionStackLinearMap x) := by
  rw [injective_iff_map_eq_zero]; rintro ⟨c, Ω, hΩ⟩ h0; obtain ⟨i₀, hi₀⟩ := hspan
  have hall : ∀ i : ι, c + Ω.toEuclideanLin (x i) = 0 := by
    have hu := congrArg unstackAgents h0
    dsimp only [rigidMotionStackLinearMap, LinearMap.coe_mk, AddHom.coe_mk] at hu
    rw [unstackAgents_stackAgents, unstackAgents_zero] at hu; exact congrFun hu
  have hker_top : LinearMap.ker Ω.toEuclideanLin = ⊤ := by
    rw [← top_le_iff, ← hi₀, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    calc Ω.toEuclideanLin (x i) - Ω.toEuclideanLin (x i₀)
        = (c + Ω.toEuclideanLin (x i)) - (c + Ω.toEuclideanLin (x i₀)) := by abel
      _ = 0 := by rw [hall i, hall i₀, sub_self]
  have hlin0 : Ω.toEuclideanLin = 0 := LinearMap.ker_eq_top.mp hker_top
  have hΩ0 : Ω = 0 := by
    ext α β; have hvec := congrFun (congrArg DFunLike.coe hlin0) (EuclideanSpace.single β 1)
    simpa [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single] using
      congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp α) hvec
  exact Prod.ext (by simpa [hΩ0] using hall i₀) (Subtype.ext hΩ0)
omit [Fintype ι] [DecidableEq ι] in
/-- When `∃ i₀, span ℝ {x i - x i₀} = ⊤`, the rigid-motion map
`(c, Ω) ↦ stackAgents (fun i ↦ c + Ω.toEuclideanLin (x i))` is injective on
`EuclideanSpace ℝ (Fin d) × {Ω : Matrix (Fin d) (Fin d) ℝ // Ωᵀ = -Ω}`. -/
theorem rigidMotionStack_injective {x : ι → EuclideanSpace ℝ (Fin d)}
    (hspan : ∃ i₀ : ι, Submodule.span ℝ (Set.range fun i : ι ↦ x i - x i₀) = ⊤) :
    Function.Injective
      (fun p : EuclideanSpace ℝ (Fin d) × {Ω : Matrix (Fin d) (Fin d) ℝ // Ωᵀ = -Ω} ↦
        stackAgents fun i ↦ p.1 + p.2.1.toEuclideanLin (x i)) := by
  rintro ⟨c₁, Ω₁, hΩ₁⟩ ⟨c₂, Ω₂, hΩ₂⟩ heq
  have hinj := rigidMotionStackLinearMap_injective hspan
    (a₁ := (c₁, ⟨Ω₁, Matrix.mem_skewAdjoint_matrix_iff.mpr hΩ₁⟩))
    (a₂ := (c₂, ⟨Ω₂, Matrix.mem_skewAdjoint_matrix_iff.mpr hΩ₂⟩)) heq
  exact Prod.ext (congrArg Prod.fst hinj) (Subtype.ext (congrArg (Subtype.val ∘ Prod.snd) hinj))
/-- Subtraction-free structural rank-deficiency bound
`Matrix.rank (indirectBlockMatrix b x w) + d * (d + 1) / 2 ≤ Fintype.card ι * d` whenever
`∃ i₀, span ℝ {x i - x i₀} = ⊤`. -/
theorem rank_indirectBlockMatrix_add_le (b : Matrix ι ι ℝ)
    {x : ι → EuclideanSpace ℝ (Fin d)} (w : ι → EuclideanSpace ℝ (Fin d))
    (hspan : ∃ i₀ : ι, Submodule.span ℝ (Set.range fun i : ι ↦ x i - x i₀) = ⊤) :
    (indirectBlockMatrix b x w).rank + d * (d + 1) / 2 ≤ Fintype.card ι * d := by
  have _ : Module.Finite ℝ (skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) :=
    Module.Finite.equiv (Matrix.skewStrictUpperLinearEquiv (Fin d)).symm
  have hrange_le : LinearMap.range (rigidMotionStackLinearMap x) ≤
      LinearMap.ker (indirectBlockMatrix b x w).toEuclideanLin := by
    rintro _ ⟨⟨c, Ω, hΩ⟩, rfl⟩
    exact stackAgents_rigidMotion_mem_ker_indirectBlockMatrix b x w c
      (Matrix.mem_skewAdjoint_matrix_iff.mp hΩ)
  have hker_ge : d * (d + 1) / 2 ≤
      Module.finrank ℝ (LinearMap.ker (indirectBlockMatrix b x w).toEuclideanLin) := by
    calc d * (d + 1) / 2
        = Module.finrank ℝ (LinearMap.range (rigidMotionStackLinearMap x)) := by
            rw [LinearMap.finrank_range_of_inj (rigidMotionStackLinearMap_injective hspan),
              finrank_rigidMotionDomain]
      _ ≤ Module.finrank ℝ (LinearMap.ker (indirectBlockMatrix b x w).toEuclideanLin) :=
          Submodule.finrank_mono hrange_le
  have hrn := LinearMap.finrank_range_add_finrank_ker (indirectBlockMatrix b x w).toEuclideanLin
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace, Fintype.card_prod,
    Fintype.card_fin] at hrn
  omega
/-- Structural rank upper bound `Matrix.rank (indirectBlockMatrix b x w) ≤
Fintype.card ι * d - d * (d + 1) / 2` whenever `∃ i₀, span ℝ {x i - x i₀} = ⊤`. -/
theorem rank_indirectBlockMatrix_le (b : Matrix ι ι ℝ)
    {x : ι → EuclideanSpace ℝ (Fin d)} (w : ι → EuclideanSpace ℝ (Fin d))
    (hspan : ∃ i₀ : ι, Submodule.span ℝ (Set.range fun i : ι ↦ x i - x i₀) = ⊤) :
    (indirectBlockMatrix b x w).rank ≤ Fintype.card ι * d - d * (d + 1) / 2 := by
  have h := rank_indirectBlockMatrix_add_le b w hspan; omega
/-- Under symmetric `b` and affine-spanning top states `w`, the left kernel `ker (L_Bᵀ)` has
dimension at least `d * (d + 1) / 2`. -/
theorem finrank_ker_transpose_indirectBlockMatrix_ge {b : Matrix ι ι ℝ} (hb : b.IsSymm)
    (x : ι → EuclideanSpace ℝ (Fin d)) {w : ι → EuclideanSpace ℝ (Fin d)}
    (hspan : ∃ i₀ : ι, Submodule.span ℝ (Set.range fun i : ι ↦ w i - w i₀) = ⊤) :
    d * (d + 1) / 2 ≤
      Module.finrank ℝ (LinearMap.ker (indirectBlockMatrix b x w)ᵀ.toEuclideanLin) := by
  have _ : Module.Finite ℝ (skewAdjoint (Matrix (Fin d) (Fin d) ℝ)) :=
    Module.Finite.equiv (Matrix.skewStrictUpperLinearEquiv (Fin d)).symm
  rw [transpose_indirectBlockMatrix hb]
  have hrange_le : LinearMap.range (rigidMotionStackLinearMap w) ≤
      LinearMap.ker (indirectBlockMatrix b w x).toEuclideanLin := by
    rintro _ ⟨⟨c, Ω, hΩ⟩, rfl⟩
    exact stackAgents_rigidMotion_mem_ker_indirectBlockMatrix b w x c
      (Matrix.mem_skewAdjoint_matrix_iff.mp hΩ)
  calc d * (d + 1) / 2
      = Module.finrank ℝ (LinearMap.range (rigidMotionStackLinearMap w)) := by
          rw [LinearMap.finrank_range_of_inj (rigidMotionStackLinearMap_injective hspan),
            finrank_rigidMotionDomain]
    _ ≤ Module.finrank ℝ (LinearMap.ker (indirectBlockMatrix b w x).toEuclideanLin) :=
        Submodule.finrank_mono hrange_le
/-- For `2 ≤ d`, symmetric `b`, and affine-spanning `w`, `ker (L_Bᵀ)` is strictly larger than the
`d`-dimensional translation subspace `span {1_N ⊗ c}`. -/
theorem lt_finrank_ker_transpose_indirectBlockMatrix {b : Matrix ι ι ℝ} (hb : b.IsSymm)
    (x : ι → EuclideanSpace ℝ (Fin d)) {w : ι → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d)
    (hspan : ∃ i₀ : ι, Submodule.span ℝ (Set.range fun i : ι ↦ w i - w i₀) = ⊤) :
    d < Module.finrank ℝ (LinearMap.ker (indirectBlockMatrix b x w)ᵀ.toEuclideanLin) := by
  have hlt : d < d * (d + 1) / 2 := by
    have hmul : 2 * (d + 1) ≤ d * (d + 1) := Nat.mul_le_mul_right (d + 1) hd
    omega
  exact lt_of_lt_of_le hlt (finrank_ker_transpose_indirectBlockMatrix_ge hb x hspan)
/-- Exact sharpness of the structural rank bound: on `Fin 3` in `EuclideanSpace ℝ (Fin 2)`
(`N = 3`, `d = 2`), there exist symmetric strictly-negative off-diagonal weights `b` and
affine-spanning configurations `x, w` attaining `rank(L_B) = 3 * 2 - 2 * (2 + 1) / 2 = 3`. -/
theorem rank_indirectBlockMatrix_sharp_fin3_euclidean2 :
    ∃ (b : Matrix (Fin 3) (Fin 3) ℝ) (x w : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      b.IsSymm ∧ (∀ i j, i ≠ j → b i j < 0) ∧
      (∃ i₀ : Fin 3, Submodule.span ℝ (Set.range fun i : Fin 3 ↦ x i - x i₀) = ⊤) ∧
      (indirectBlockMatrix b x w).rank = 3 * 2 - 2 * (2 + 1) / 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, e₀, e₁]
  let b : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ -((1 + ‖x i - x j‖ ^ 2) ^ 2)⁻¹
  have hb_symm : b.IsSymm := Matrix.ext fun i j ↦ by simp [b, norm_sub_rev]
  have hb_neg_pos : ∀ i j : Fin 3, 0 < -b i j := fun i j ↦ by
    simp only [b, Matrix.of_apply, neg_neg]; positivity
  have hb_neg : ∀ i j, i ≠ j → b i j < 0 := fun i j _ ↦ neg_pos.mp (hb_neg_pos i j)
  have hspan : ∃ i₀ : Fin 3, Submodule.span ℝ (Set.range fun i : Fin 3 ↦ x i - x i₀) = ⊤ := by
    refine ⟨0, eq_top_iff.mpr fun v _ ↦ ?_⟩
    have hv_eq : v = (v.ofLp 0) • e₀ + (v.ofLp 1) • e₁ := by ext α; fin_cases α <;> simp [e₀, e₁]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp [x]⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, by simp [x]⟩))
  have hker_le : LinearMap.ker (indirectBlockMatrix b x x).toEuclideanLin ≤
      LinearMap.range (rigidMotionStackLinearMap x) := by
    intro U hU
    let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := unstackAgents U
    have hact : indirectBlockAction b x x u = 0 := by
      have h0 : (indirectBlockMatrix b x x).toEuclideanLin (stackAgents u) = 0 := by
        simpa [u] using LinearMap.mem_ker.mp hU
      rw [indirectBlockMatrix_toEuclideanLin_stackAgents] at h0
      simpa using congrArg unstackAgents h0
    let S : ℝ :=
      ∑ i : Fin 3, ∑ j : Fin 3, b i j * ⟪x i - x j, u i - u j⟫_ℝ * ⟪u i, x j - x i⟫_ℝ
    have hS0 : S = 0 := by
      have h0 : ∑ i : Fin 3, ⟪u i, indirectBlockAction b x x u i⟫_ℝ = 0 := by
        rw [hact]; simp
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [indirectBlockAction_apply, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, inner_smul_right, mul_assoc]
    have hS_swap : S = ∑ i : Fin 3, ∑ j : Fin 3,
        b i j * ⟪x i - x j, u i - u j⟫_ℝ * ⟪u j, x i - x j⟫_ℝ := by
      dsimp only [S]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hb_symm.apply j i, show x j - x i = -(x i - x j) by abel,
        show u j - u i = -(u i - u j) by abel, inner_neg_left, inner_neg_right, neg_neg]
    have hsum_sq : ∑ i : Fin 3, ∑ j : Fin 3, (-b i j) * ⟪x i - x j, u i - u j⟫_ℝ ^ 2 = 0 := by
      have h2S : S + S = ∑ i : Fin 3, ∑ j : Fin 3, (-b i j) * ⟪x i - x j, u i - u j⟫_ℝ ^ 2 := by
        conv_lhs => rhs; rw [hS_swap]
        dsimp only [S]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hinn : ⟪u i, x j - x i⟫_ℝ + ⟪u j, x i - x j⟫_ℝ = -⟪x i - x j, u i - u j⟫_ℝ := by
          rw [show x j - x i = -(x i - x j) by abel, inner_neg_right,
            real_inner_comm (u i - u j) (x i - x j), inner_sub_left]
          ring
        calc b i j * ⟪x i - x j, u i - u j⟫_ℝ * ⟪u i, x j - x i⟫_ℝ +
              b i j * ⟪x i - x j, u i - u j⟫_ℝ * ⟪u j, x i - x j⟫_ℝ
            = b i j * ⟪x i - x j, u i - u j⟫_ℝ * (⟪u i, x j - x i⟫_ℝ + ⟪u j, x i - x j⟫_ℝ) := by
                ring
          _ = (-b i j) * ⟪x i - x j, u i - u j⟫_ℝ ^ 2 := by rw [hinn]; ring
      linarith
    have hpair_zero : ∀ i j : Fin 3, ⟪x i - x j, u i - u j⟫_ℝ = 0 := fun i j ↦ by
      have hterm_nn : ∀ p q : Fin 3, 0 ≤ (-b p q) * ⟪x p - x q, u p - u q⟫_ℝ ^ 2 := fun p q ↦
        mul_nonneg (hb_neg_pos p q).le (sq_nonneg _)
      have hrow0 : ∑ q : Fin 3, (-b i q) * ⟪x i - x q, u i - u q⟫_ℝ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
          Finset.sum_nonneg fun q _ ↦ hterm_nn p q).mp hsum_sq i (Finset.mem_univ i)
      have hij0 : (-b i j) * ⟪x i - x j, u i - u j⟫_ℝ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hterm_nn i q).mp hrow0 j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hij0).resolve_left (hb_neg_pos i j).ne')
    have h01 := hpair_zero 0 1
    have h02 := hpair_zero 0 2
    have h12 := hpair_zero 1 2
    simp [PiLp.inner_apply, Fin.sum_univ_two, x, e₀, e₁] at h01 h02 h12
    let c : EuclideanSpace ℝ (Fin 2) := u 0
    let rot : ℝ := (u 1).ofLp 1 - (u 0).ofLp 1
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -rot], ![rot, 0]]
    have hΩ_skew : Ωᵀ = -Ω := by ext α β; fin_cases α <;> fin_cases β <;> simp [Ω]
    refine ⟨(c, ⟨Ω, Matrix.mem_skewAdjoint_matrix_iff.mpr hΩ_skew⟩), ?_⟩
    ext ⟨i, α⟩
    change (c + Ω.toEuclideanLin (x i)).ofLp α = (u i).ofLp α
    fin_cases i <;> fin_cases α <;>
      simp [c, rot, Ω, x, e₀, e₁, Matrix.toLpLin_apply] <;>
      linarith
  have hker_le_three :
      Module.finrank ℝ (LinearMap.ker (indirectBlockMatrix b x x).toEuclideanLin) ≤ 3 := by
    calc Module.finrank ℝ (LinearMap.ker (indirectBlockMatrix b x x).toEuclideanLin)
        ≤ Module.finrank ℝ (LinearMap.range (rigidMotionStackLinearMap x)) :=
          Submodule.finrank_mono hker_le
      _ = 3 := by
          rw [LinearMap.finrank_range_of_inj (rigidMotionStackLinearMap_injective hspan),
            finrank_rigidMotionDomain]
  have hrn := LinearMap.finrank_range_add_finrank_ker (indirectBlockMatrix b x x).toEuclideanLin
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at hrn
  have hle : (indirectBlockMatrix b x x).rank ≤ 3 := by
    simpa using rank_indirectBlockMatrix_le b x hspan
  exact ⟨b, x, x, hb_symm, hb_neg, hspan, by omega⟩
/-- Threshold equivalence (`1 ≤ d`) for a positive rank upper bound:
`1 ≤ N * d - d * (d + 1) / 2 ↔ ⌈(d + 1) / 2 + 1 / d⌉ ≤ (N : ℤ)`. -/
theorem one_le_rankBound_iff_ceil_le {N d : ℕ} (hd : 1 ≤ d) :
    (1 : ℝ) ≤ (N : ℝ) * (d : ℝ) - ((d : ℝ) * ((d : ℝ) + 1)) / 2 ↔
      (⌈((d : ℝ) + 1) / 2 + 1 / (d : ℝ)⌉ : ℤ) ≤ (N : ℤ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (((d : ℝ) + 1) / 2 + 1 / (d : ℝ)) * (d : ℝ) = 1 + (d : ℝ) * ((d : ℝ) + 1) / 2 := by
    field_simp [hd_pos.ne']; ring
  rw [Int.ceil_le, Int.cast_natCast]
  exact ⟨fun h ↦ le_of_mul_le_mul_right (by linarith) hd_pos,
    fun h ↦ by linarith [mul_le_mul_of_nonneg_right h hd_pos.le]⟩
/-- Concrete planar (`d = 2`) four-agent (`ι = Fin 4`) witness showing that `∑ i, R i = 0` is
necessary but not sufficient for solvability of `L_B U = -stackAgents R`. -/
theorem zero_sum_not_sufficient_indirectBlockMatrix_witness :
    ∃ (b : Matrix (Fin 4) (Fin 4) ℝ) (x w R : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      b.IsSymm ∧ (∀ i j, i ≠ j → b i j < 0) ∧
      (∃ i₀ : Fin 4, Submodule.span ℝ (Set.range fun i : Fin 4 ↦ x i - x i₀) = ⊤) ∧
      ∑ i, R i = 0 ∧ R ≠ 0 ∧
      ¬ ∃ U : EuclideanSpace ℝ (Fin 4 × Fin 2),
        (indirectBlockMatrix b x w).toEuclideanLin U = -stackAgents R := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, e₁, 0]
  let w : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀, e₁, -e₁]
  let b : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ -((1 + ‖x i - x j‖ ^ 2) ^ 2)⁻¹
  let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![1, 0]]
  let R : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ Ω.toEuclideanLin (w i)
  have hb_symm : b.IsSymm := Matrix.ext fun i j ↦ by simp [b, norm_sub_rev]
  have hb_neg : ∀ i j, i ≠ j → b i j < 0 := fun i j _ ↦ by
    simp only [b, Matrix.of_apply, Left.neg_neg_iff]; positivity
  have hΩ_skew : Ωᵀ = -Ω := by ext α β; fin_cases α <;> fin_cases β <;> simp [Ω]
  have hspan : ∃ i₀ : Fin 4, Submodule.span ℝ (Set.range fun i : Fin 4 ↦ x i - x i₀) = ⊤ := by
    refine ⟨3, eq_top_iff.mpr fun v _ ↦ ?_⟩
    have hv_eq : v = (v.ofLp 0) • e₀ + (v.ofLp 1) • e₁ := by ext α; fin_cases α <;> simp [e₀, e₁]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp [x]⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, by simp [x]⟩))
  have hw_sum : ∑ i : Fin 4, w i = 0 := by simp [w, Fin.sum_univ_four]
  have hR_sum : ∑ i : Fin 4, R i = 0 := by simp only [R, ← map_sum, hw_sum, map_zero]
  have hR0 : (R 0).ofLp 1 = 1 := by simp [R, w, Ω, e₀, Matrix.toLpLin_apply, dotProduct]
  have hR_ne : R ≠ 0 := fun h0 ↦ by have hc : (R 0).ofLp 1 = 0 := by rw [h0]; rfl
                                    linarith
  have hstack_ne : stackAgents R ≠ 0 := fun h0 ↦
    hR_ne (Function.LeftInverse.injective unstackAgents_stackAgents (by simpa using h0))
  have hker : stackAgents R ∈ LinearMap.ker (indirectBlockMatrix b x w)ᵀ.toEuclideanLin := by
    simpa [R] using stackAgents_rigidMotion_mem_ker_transpose_indirectBlockMatrix hb_symm x w 0
      hΩ_skew
  refine ⟨b, x, w, R, hb_symm, hb_neg, hspan, hR_sum, hR_ne, fun ⟨U, hU⟩ ↦ hstack_ne ?_⟩
  have horth : ⟪stackAgents R, (indirectBlockMatrix b x w).toEuclideanLin U⟫_ℝ = 0 := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, LinearMap.mem_ker.mp hker, inner_zero_left]
  rwa [hU, inner_neg_right, real_inner_self_eq_norm_sq, neg_eq_zero, sq_eq_zero_iff,
    norm_eq_zero] at horth
end BlockMatrix

/-! ### 4. Unified Minimum-Norm Least-Squares Selection and Tikhonov Regularization -/

section UnifiedLeastSquares
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
/-- Canonical minimum-norm indirect Z-control vector
`U⋆ = -(indirectBlockMatrix b x w).pinv.toEuclideanLin (stackAgents R)`. -/
noncomputable def indirectMinNormControl (b : Matrix ι ι ℝ)
    (x w R : ι → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (ι × Fin d) :=
  -(indirectBlockMatrix b x w).pinv.toEuclideanLin (stackAgents R)
theorem indirectMinNormControl_def (b : Matrix ι ι ℝ)
    (x w R : ι → EuclideanSpace ℝ (Fin d)) : indirectMinNormControl b x w R =
      -(indirectBlockMatrix b x w).pinv.toEuclideanLin (stackAgents R) := rfl
private lemma indirectMinNormControl_eq_pinv_neg (b : Matrix ι ι ℝ)
    (x w R : ι → EuclideanSpace ℝ (Fin d)) : indirectMinNormControl b x w R =
      (indirectBlockMatrix b x w).pinv.toEuclideanLin (-stackAgents R) := by
  rw [indirectMinNormControl_def, map_neg]
/-- `indirectMinNormControl b x w R` is a least-squares minimizer for `(L_B, -stackAgents R)`. -/
theorem isLeastSquaresSol_indirectMinNormControl (b : Matrix ι ι ℝ)
    (x w R : ι → EuclideanSpace ℝ (Fin d)) :
    (indirectBlockMatrix b x w).IsLeastSquaresSol (-stackAgents R)
      (indirectMinNormControl b x w R) := by
  rw [indirectMinNormControl_eq_pinv_neg]
  exact Matrix.isLeastSquaresSol_pinv (indirectBlockMatrix b x w) (-stackAgents R)
/-- `indirectMinNormControl b x w R` globally minimizes `U ↦ ‖L_B U + stackAgents R‖ ^ 2`. -/
theorem norm_indirectBlockMatrix_add_sq_le (b : Matrix ι ι ℝ)
    (x w R : ι → EuclideanSpace ℝ (Fin d)) (U : EuclideanSpace ℝ (ι × Fin d)) :
    ‖(indirectBlockMatrix b x w).toEuclideanLin (indirectMinNormControl b x w R) +
        stackAgents R‖ ^ 2 ≤
      ‖(indirectBlockMatrix b x w).toEuclideanLin U + stackAgents R‖ ^ 2 := by
  simpa only [sub_neg_eq_add] using pow_le_pow_left₀ (norm_nonneg _)
    ((Matrix.isLeastSquaresSol_iff.mp (isLeastSquaresSol_indirectMinNormControl b x w R)) U) 2
/-- `indirectMinNormControl` has minimum norm among all least-squares minimizers. -/
theorem norm_indirectMinNormControl_le {b : Matrix ι ι ℝ}
    {x w R : ι → EuclideanSpace ℝ (Fin d)} {U : EuclideanSpace ℝ (ι × Fin d)}
    (hU : (indirectBlockMatrix b x w).IsLeastSquaresSol (-stackAgents R) U) :
    ‖indirectMinNormControl b x w R‖ ≤ ‖U‖ := by
  rw [indirectMinNormControl_eq_pinv_neg]; exact Matrix.norm_pinv_toEuclideanLin_le hU
/-- Existence and uniqueness of the minimum-norm least-squares control, attained at
`indirectMinNormControl b x w R`. -/
theorem existsUnique_indirectMinNormControl (b : Matrix ι ι ℝ)
    (x w R : ι → EuclideanSpace ℝ (Fin d)) :
    (indirectBlockMatrix b x w).IsLeastSquaresSol (-stackAgents R)
      (indirectMinNormControl b x w R) ∧
    (∀ V : EuclideanSpace ℝ (ι × Fin d),
      (indirectBlockMatrix b x w).IsLeastSquaresSol (-stackAgents R) V →
        ‖indirectMinNormControl b x w R‖ ≤ ‖V‖) ∧
    ∃! U : EuclideanSpace ℝ (ι × Fin d),
      (indirectBlockMatrix b x w).IsLeastSquaresSol (-stackAgents R) U ∧
        ∀ V : EuclideanSpace ℝ (ι × Fin d),
          (indirectBlockMatrix b x w).IsLeastSquaresSol (-stackAgents R) V → ‖U‖ ≤ ‖V‖ :=
  ⟨isLeastSquaresSol_indirectMinNormControl b x w R,
    fun _ hV ↦ norm_indirectMinNormControl_le hV,
    Matrix.existsUnique_isLeastSquaresSol_norm_eq (indirectBlockMatrix b x w) (-stackAgents R)⟩
/-- Whenever `-stackAgents R ∈ range L_B`, `indirectMinNormControl` solves `L_B U = -stackAgents R`
exactly. -/
theorem indirectBlockMatrix_indirectMinNormControl_of_mem_range {b : Matrix ι ι ℝ}
    {x w R : ι → EuclideanSpace ℝ (Fin d)}
    (hR : -stackAgents R ∈ LinearMap.range (indirectBlockMatrix b x w).toEuclideanLin) :
    (indirectBlockMatrix b x w).toEuclideanLin (indirectMinNormControl b x w R) =
      -stackAgents R := by
  obtain ⟨U₀, hU₀⟩ := hR
  exact (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
    (isLeastSquaresSol_indirectMinNormControl b x w R)).trans
    ((Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp
      (Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hU₀)).symm.trans hU₀)
/-- On any nonempty finite agent set with `0 < d`, unconstrained least-squares minimizers of
`L_B U ≈ -stackAgents R` are strictly non-unique. -/
theorem exists_ne_indirectMinNormControl_isLeastSquaresSol [Nonempty ι] (b : Matrix ι ι ℝ)
    (x w R : ι → EuclideanSpace ℝ (Fin d)) (hd : 0 < d) :
    ∃ U : EuclideanSpace ℝ (ι × Fin d),
      U ≠ indirectMinNormControl b x w R ∧
        (indirectBlockMatrix b x w).IsLeastSquaresSol (-stackAgents R) U := by
  let c : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let shift : EuclideanSpace ℝ (ι × Fin d) := stackAgents fun _ : ι ↦ c
  have hshift_ne : shift ≠ 0 := fun h0 ↦ by
    have hcoord : shift.ofLp (Classical.arbitrary ι, ⟨0, hd⟩) = 0 := by rw [h0]; rfl
    simp [shift, c] at hcoord
  have hshift_ker : (indirectBlockMatrix b x w).toEuclideanLin shift = 0 :=
    LinearMap.mem_ker.mp (stackAgents_const_mem_ker_indirectBlockMatrix b x w c)
  refine ⟨indirectMinNormControl b x w R + shift, fun heq ↦ hshift_ne (add_eq_left.mp heq), ?_⟩
  rw [Matrix.isLeastSquaresSol_iff]; intro V; rw [map_add, hshift_ker, add_zero]
  exact Matrix.isLeastSquaresSol_iff.mp (isLeastSquaresSol_indirectMinNormControl b x w R) V
/-- Tikhonov regularized indirect Z-control vector at damping parameter `α : ℝ`. -/
noncomputable def indirectTikhonovControl (α : ℝ) (b : Matrix ι ι ℝ)
    (x w R : ι → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (ι × Fin d) :=
  -((indirectBlockMatrix b x w).tikhonovMatrix α).toEuclideanLin (stackAgents R)
theorem indirectTikhonovControl_def (α : ℝ) (b : Matrix ι ι ℝ)
    (x w R : ι → EuclideanSpace ℝ (Fin d)) : indirectTikhonovControl α b x w R =
      -((indirectBlockMatrix b x w).tikhonovMatrix α).toEuclideanLin (stackAgents R) := rfl
/-- Zero-damping limit (`α → 0⁺`) of Tikhonov regularization for indirect Z-control: both
`-(L_B).tikhonovMatrix α → -(L_B).pinv` and `indirectTikhonovControl α b x w R →
indirectMinNormControl b x w R`. -/
theorem tendsto_indirectTikhonovControl (b : Matrix ι ι ℝ)
    (x w R : ι → EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun α : ℝ ↦ -(indirectBlockMatrix b x w).tikhonovMatrix α)
        (𝓝[>] 0) (𝓝 (-(indirectBlockMatrix b x w).pinv)) ∧
      Tendsto (fun α : ℝ ↦ indirectTikhonovControl α b x w R)
        (𝓝[>] 0) (𝓝 (indirectMinNormControl b x w R)) :=
  ⟨(Matrix.tendsto_tikhonovMatrix_nhdsWithin_zero (indirectBlockMatrix b x w)).neg,
    (Matrix.tendsto_tikhonovMatrix_toEuclideanLin_nhdsWithin_zero
      (indirectBlockMatrix b x w) (stackAgents R)).neg⟩
/-- For every positive damping parameter `α > 0`, `indirectTikhonovControl α b x w R` is the
unique global minimizer of the Tikhonov objective `U ↦ ‖L_B U + R‖^2 + α ‖U‖^2` and is biased
toward smaller Euclidean norm than `indirectMinNormControl b x w R`. -/
theorem indirectTikhonovControl_minimizes_and_norm_le {α : ℝ} (hα : 0 < α)
    (b : Matrix ι ι ℝ) (x w R : ι → EuclideanSpace ℝ (Fin d)) :
    IsLeast (Set.range ((indirectBlockMatrix b x w).tikhonovObjective (-stackAgents R) α))
      ((indirectBlockMatrix b x w).tikhonovObjective (-stackAgents R) α
        (indirectTikhonovControl α b x w R)) ∧
    (∀ U : EuclideanSpace ℝ (ι × Fin d),
      (indirectBlockMatrix b x w).tikhonovObjective (-stackAgents R) α U =
        (indirectBlockMatrix b x w).tikhonovObjective (-stackAgents R) α
          (indirectTikhonovControl α b x w R) ↔
        U = indirectTikhonovControl α b x w R) ∧
    ‖indirectTikhonovControl α b x w R‖ ≤ ‖indirectMinNormControl b x w R‖ := by
  have htikh : indirectTikhonovControl α b x w R =
      ((indirectBlockMatrix b x w).tikhonovMatrix α).toEuclideanLin (-stackAgents R) := by
    rw [indirectTikhonovControl_def, map_neg]
  rw [htikh, indirectMinNormControl_eq_pinv_neg]
  exact ⟨Matrix.isLeast_tikhonovObjective (indirectBlockMatrix b x w) (-stackAgents R) hα,
    fun U ↦ Matrix.tikhonovObjective_eq_iff (indirectBlockMatrix b x w) (-stackAgents R) hα U,
    Matrix.norm_tikhonovMatrix_toEuclideanLin_le_pinv (indirectBlockMatrix b x w)
      (-stackAgents R) hα⟩
end UnifiedLeastSquares

end Papers.arxiv_2511_19252
