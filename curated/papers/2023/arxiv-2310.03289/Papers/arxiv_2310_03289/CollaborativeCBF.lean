module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks A. Butler, Philip E. Paré,
   "Collaborative Safety-Critical Control for Dynamically Coupled Networked Systems",
   arXiv:2310.03289 (v1), https://arxiv.org/abs/2310.03289. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03289.NetworkedSystem
public import Papers.arxiv_2310_03289.HighOrderBarrier

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Node-Level Lie Derivatives and Collaborative Control Barrier Functions

Formalization of the mixed-relative-degree second-order Lie-derivative calculus and collaborative
control barrier functions (CCBFs) from Section 3 of Brooks A.
Butler and Philip E. Paré, *"Collaborative Safety-Critical Control for Dynamically Coupled Networked
Systems"* (`arXiv:2310.03289v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Node-level first and second-order Lie derivatives**:
   - `nodeLfH`, `nodeLgH`, `nodeHdot`, and trajectory time-derivative bridges.
   - Exact second-order decomposition `nodeHddot` into
     2-hop drift terms `nodeLfjLfiH`, neighbor actuation coupling coefficients `ccbfCouplingCoeff`
     ($a_{ij}$ in `\label{eq:a_ij}`), second-order self drift `nodeLfiSqH`, quadratic self
     actuation `nodeLgiSqHQuad`, mixed drift–actuation `nodeLfiLgiH` / `nodeLgiLfiH`, and input
     rate `⟪nodeLgH net i h_i x_i, u̇_i⟫_ℝ`, proved by
     `hasDerivWithinAt_nodeHdot_of_networkTrajectory`.
2. **One-sided Nagumo comparison principles**:
   - `nonneg_on_Icc_of_hasDerivWithinAt_ge_neg_below_zero`,
     `nonneg_of_hasDerivWithinAt_ge_neg_below_zero`, and
     `nonneg_of_hasDerivWithinAt_ge_neg_local_linear`.
3. **Collaborative Control Barrier Functions (CCBFs) and Theorem 1**:
   - Mixed-order residuals `ccbfPsi0`, `ccbfPsi1`, `ccbfPsi2`, grouped form
     `ccbfPsi2_eq_grouped` separating `ccbfCouplingCoeff` from
     `ccbfSelfCapability`.
   - Constraint sets `ccbfSet1`, `ccbfSet2`, `IsCCBF` (Definition 4),
     trajectory derivative `hasDerivWithinAt_ccbfPsi1_of_networkTrajectory`, forward invariance
     `ccbf_forward_invariant` and `ccbf_forward_invariant_along`, and
     initialization/selection counterexample `ccbf_init_psi1_counterexample`.

## Main declarations

* `nodeLfH`, `nodeLgH`, `nodeHdot`, `nodeDxiLfH`, `nodeDxjLfH`, `nodeLfiSqH`, `nodeLgiLfiH`,
  `nodeLfjLfiH`, `ccbfCouplingCoeff`, `nodeLfiLgiH`, `nodeLgiSqHQuad`, `nodeHddot`,
  `fderiv_nodeLfH_netVectorField`, `hasDerivWithinAt_nodeHdot_of_networkTrajectory`.
* `nonneg_on_Icc_of_hasDerivWithinAt_ge_neg_below_zero`,
  `nonneg_of_hasDerivWithinAt_ge_neg_below_zero`,
  `nonneg_of_hasDerivWithinAt_ge_neg_local_linear`,
  `exists_pos_local_linear_bound_of_locallyLipschitz`.
* `ccbfPsi0`, `ccbfPsi1`, `ccbfSelfCapability`, `ccbfPsi2`, `ccbfPsi2_eq_grouped`, `ccbfSet1`,
  `ccbfSet2`, `IsCCBF`, `hasDerivWithinAt_ccbfPsi1_of_networkTrajectory`,
  `ccbf_forward_invariant_along`, `ccbf_forward_invariant`, `ccbf_init_psi1_counterexample`.

## Source correspondence

* `main.tex` (`\label{sec:safe_w_local_control}`, lines 267–412):
  - `\label{eq:sec_der_h_i_control_aff}`:
    `nodeHddot`, `hasDerivWithinAt_nodeHdot_of_networkTrajectory`.
  - `\label{assume:u_dot_func_u}`: `LocallyLipschitz d_i` and `ODE.IsGlobalForwardODESol d_i`.
  - `\label{eq:MO_funcs}`, `\label{eq:MO_sets}`:
    `ccbfPsi0`, `ccbfPsi1`, `ccbfPsi2`, `ccbfPsi2_eq_grouped`, `ccbfCouplingCoeff`,
    `ccbfSelfCapability`, `ccbfSet1`, `ccbfSet2`.
  - Definition 4 & Theorem 1: `IsCCBF`, `ccbf_forward_invariant`,
    `ccbf_forward_invariant_along`, `ccbf_init_psi1_counterexample`.

## Formalization Notes

* Theorem 1: `ccbf_init_psi1_counterexample` exhibits a valid smooth 1-node
  CCBF trajectory starting in `ccbfSet1 ∩ ccbfSet2` with `0 ≤ ccbfPsi2` everywhere that exits
  `ccbfSet1`, documenting the unstated initialization condition `0 ≤ ccbfPsi1 ... 0` (and
  feedback-selection consistency).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2310_03289

/-! ## 1. Node-Level First and Second-Order Lie Derivatives -/

section NodeLieDerivatives

variable {n : ℕ} {N M : Fin n → ℕ}

/-- First-order drift Lie derivative $\mathcal{L}_{f_i} h_i(\mathbf{x}_i) =
\nabla h_i(x_i) \cdot f_i(\mathbf{x}_i)$ on `OneHopState net.graph N i`. -/
noncomputable def nodeLfH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) : ℝ :=
  fderiv ℝ h_i x_oh.fst (net.drift i x_oh)

theorem nodeLfH_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) :
    nodeLfH net i h_i x_oh = fderiv ℝ h_i x_oh.fst (net.drift i x_oh) := rfl

/-- On a full network state `x`, `nodeLfH net i h_i (oneHopProj net.graph N i x)` coincides
with `Dynamics.lieDeriv (netDrift net) (fun z ↦ h_i (z i)) x`. -/
theorem nodeLfH_oneHopProj_eq_lieDeriv (net : ControlAffineNetwork n N M) (i : Fin n)
    {h_i : NodeState N i → ℝ} {x : NetState N} (hh : DifferentiableAt ℝ h_i (x i)) :
    nodeLfH net i h_i (oneHopProj net.graph N i x) =
      Dynamics.lieDeriv (netDrift net) (fun z ↦ h_i (z i)) x :=
  (lieDeriv_netDrift_nodeBarrier net i hh).symm

/-- First-order actuation Lie derivative vector $\mathcal{L}_{g_i} h_i(x_i) \in \mathbb{R}^{M_i}$
(Riesz dual of $u_i \mapsto \nabla h_i(x_i) \cdot (g_i(x_i) u_i)$). -/
noncomputable def nodeLgH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) : NodeControl M i :=
  lieDerivVec (net.actuation i) h_i x_i

theorem nodeLgH_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) :
    nodeLgH net i h_i x_i = lieDerivVec (net.actuation i) h_i x_i := rfl

@[simp, grind =]
theorem inner_nodeLgH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) (u_i : NodeControl M i) :
    ⟪nodeLgH net i h_i x_i, u_i⟫_ℝ = fderiv ℝ h_i x_i (net.actuation i x_i u_i) :=
  inner_lieDerivVec_eq_fderiv (net.actuation i) h_i x_i u_i

/-- First-order barrier time derivative $\dot{h}_i(\mathbf{x}_i, u_i) =
\mathcal{L}_{f_i} h_i(\mathbf{x}_i) + \langle \mathcal{L}_{g_i} h_i(x_i), u_i \rangle$. -/
noncomputable def nodeHdot (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) (u_i : NodeControl M i) : ℝ :=
  nodeLfH net i h_i x_oh + ⟪nodeLgH net i h_i x_oh.fst, u_i⟫_ℝ

theorem nodeHdot_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) (u_i : NodeControl M i) :
    nodeHdot net i h_i x_oh u_i =
      nodeLfH net i h_i x_oh + ⟪nodeLgH net i h_i x_oh.fst, u_i⟫_ℝ := rfl

/-- `nodeHdot` equals the Fréchet derivative of `h_i` along `nodeVectorField`. -/
theorem nodeHdot_eq_fderiv (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) (u_i : NodeControl M i) :
    nodeHdot net i h_i x_oh u_i =
      fderiv ℝ h_i x_oh.fst (nodeVectorField net i x_oh u_i) := by
  simp [nodeHdot_def, nodeLfH_def, nodeVectorField_def, map_add]

/-- Along any node trajectory, `s ↦ h_i (x_i s)` has derivative `nodeHdot` within `T`. -/
theorem IsNodeTrajectoryOn.hasDerivWithinAt_nodeHdot
    {net : ControlAffineNetwork n N M} {i : Fin n} {T : Set ℝ}
    {x_i : ℝ → NodeState N i} {x_nb : ℝ → InNeighborState net.graph N i}
    {u_i : ℝ → NodeControl M i} (hx : IsNodeTrajectoryOn net i T x_i x_nb u_i)
    {h_i : NodeState N i → ℝ} {t : ℝ} (ht : t ∈ T)
    (hh : DifferentiableAt ℝ h_i (x_i t)) :
    HasDerivWithinAt (fun s ↦ h_i (x_i s))
      (nodeHdot net i h_i (oneHopPack (x_i t) (x_nb t)) (u_i t)) T t := by
  simpa only [nodeHdot_def, nodeLfH_def, nodeLgH_def, oneHopPack_fst] using
    hx.hasDerivWithinAt_barrier ht hh

/-- Along any network trajectory, `s ↦ h_i (x s i)` has derivative `nodeHdot` within `T`. -/
theorem IsNetworkTrajectoryOn.hasDerivWithinAt_nodeHdot
    {net : ControlAffineNetwork n N M} {T : Set ℝ}
    {x : ℝ → NetState N} {u : ℝ → NetControl M} (hx : IsNetworkTrajectoryOn net T x u)
    (i : Fin n) {h_i : NodeState N i → ℝ} {t : ℝ} (ht : t ∈ T)
    (hh : DifferentiableAt ℝ h_i (x t i)) :
    HasDerivWithinAt (fun s ↦ h_i (x s i))
      (nodeHdot net i h_i (oneHopProj net.graph N i (x t)) (u t i)) T t := by
  simpa only [oneHopProj_apply] using (hx.nodeTrajectoryOn i).hasDerivWithinAt_nodeHdot ht hh

/-! ### Coupled Second-Order Derivatives -/

/-- Directional derivative of `nodeLfH net i h_i` along a perturbation of `x_i` (`x_i` slot). -/
noncomputable def nodeDxiLfH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) :
    NodeState N i →L[ℝ] ℝ :=
  (fderiv ℝ (nodeLfH net i h_i) x_oh).comp (oneHopInl net.graph N i)

/-- Directional derivative of `nodeLfH net i h_i` along a perturbation of neighbor `j`'s state. -/
noncomputable def nodeDxjLfH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i)
    (j : inNeighbors net.graph i) : NodeState N j.1 →L[ℝ] ℝ :=
  (fderiv ℝ (nodeLfH net i h_i) x_oh).comp
    ((oneHopInr net.graph N i).comp (inNeighborStateSingle net.graph N i j))

/-- Second-order self-drift Lie derivative $\mathcal{L}_{f_i}^2 h_i(\mathbf{x}_i)$. -/
noncomputable def nodeLfiSqH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) : ℝ :=
  nodeDxiLfH net i h_i x_oh (net.drift i x_oh)

/-- Cross drift–actuation Lie derivative $\mathcal{L}_{g_i}\mathcal{L}_{f_i} h_i(\mathbf{x}_i)
\in \mathbb{R}^{M_i}$ (pairing with `u_i`). -/
noncomputable def nodeLgiLfiH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) : NodeControl M i :=
  (InnerProductSpace.toDual ℝ (NodeControl M i)).symm
    ((nodeDxiLfH net i h_i x_oh).comp (net.actuation i x_oh.fst))

/-- Neighbor–drift coupling term $\mathcal{L}_{f_j}\mathcal{L}_{f_i} h_i(\mathbf{x}_i^+)$
for `j : inNeighbors net.graph i`. -/
noncomputable def nodeLfjLfiH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_th : TwoHopState net.graph N i)
    (j : inNeighbors net.graph i) : ℝ :=
  nodeDxjLfH net i h_i (twoHopToOneHop net.graph N i x_th) j
    (net.drift j.1 (twoHopToNeighborOneHop net.graph N i j x_th))

/-- **Neighbor control coupling coefficient**
$a_{ij}(\mathbf{x}_i) = \mathcal{L}_{g_j}\mathcal{L}_{f_i} h_i(\mathbf{x}_i) \in \mathbb{R}^{M_j}$.
-/
noncomputable def ccbfCouplingCoeff (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i)
    (j : inNeighbors net.graph i) : NodeControl M j.1 :=
  (InnerProductSpace.toDual ℝ (NodeControl M j.1)).symm
    ((nodeDxjLfH net i h_i x_oh j).comp (net.actuation j.1 (x_oh.snd j)))

/-- Mixed actuation–drift derivative $\mathcal{L}_{f_i}\mathcal{L}_{g_i} h_i(\mathbf{x}_i)
\in \mathbb{R}^{M_i}$ obtained by differentiating `x_i ↦ nodeLgH net i h_i x_i` along `f_i`. -/
noncomputable def nodeLfiLgiH (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) : NodeControl M i :=
  fderiv ℝ (nodeLgH net i h_i) x_oh.fst (net.drift i x_oh)

/-- Quadratic self-actuation form $u_i^\top (\mathcal{L}_{g_i}^2 h_i(x_i)) u_i =
\langle D_{x_i}(\mathcal{L}_{g_i} h_i)(x_i)[g_i(x_i) u_i], u_i \rangle$. -/
noncomputable def nodeLgiSqHQuad (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) (u_i : NodeControl M i) : ℝ :=
  ⟪fderiv ℝ (nodeLgH net i h_i) x_i (net.actuation i x_i u_i), u_i⟫_ℝ

/-- Inner product of `ccbfCouplingCoeff net i h_i x_oh j` with neighbor control `u_j`. -/
theorem ccbfCouplingCoeff_inner (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i)
    (j : inNeighbors net.graph i) (u_j : NodeControl M j.1) :
    ⟪ccbfCouplingCoeff net i h_i x_oh j, u_j⟫_ℝ =
      nodeDxjLfH net i h_i x_oh j (net.actuation j.1 (x_oh.snd j) u_j) :=
  InnerProductSpace.toDual_symm_apply

/-- Inner product of `nodeLgiLfiH net i h_i x_oh` with self control `u_i`. -/
theorem nodeLgiLfiH_inner (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) (u_i : NodeControl M i) :
    ⟪nodeLgiLfiH net i h_i x_oh, u_i⟫_ℝ =
      nodeDxiLfH net i h_i x_oh (net.actuation i x_oh.fst u_i) :=
  InnerProductSpace.toDual_symm_apply

theorem nodeDxiLfH_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) :
    nodeDxiLfH net i h_i x_oh =
      (fderiv ℝ (nodeLfH net i h_i) x_oh).comp (oneHopInl net.graph N i) := rfl

theorem nodeDxjLfH_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i)
    (j : inNeighbors net.graph i) :
    nodeDxjLfH net i h_i x_oh j =
      (fderiv ℝ (nodeLfH net i h_i) x_oh).comp
        ((oneHopInr net.graph N i).comp (inNeighborStateSingle net.graph N i j)) := rfl

theorem nodeLfiSqH_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) :
    nodeLfiSqH net i h_i x_oh = nodeDxiLfH net i h_i x_oh (net.drift i x_oh) := rfl

theorem nodeLfjLfiH_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_th : TwoHopState net.graph N i)
    (j : inNeighbors net.graph i) :
    nodeLfjLfiH net i h_i x_th j =
      nodeDxjLfH net i h_i (twoHopToOneHop net.graph N i x_th) j
        (net.drift j.1 (twoHopToNeighborOneHop net.graph N i j x_th)) := rfl

theorem nodeLfiLgiH_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) :
    nodeLfiLgiH net i h_i x_oh = fderiv ℝ (nodeLgH net i h_i) x_oh.fst (net.drift i x_oh) := rfl

theorem nodeLgiSqHQuad_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) (u_i : NodeControl M i) :
    nodeLgiSqHQuad net i h_i x_i u_i =
      ⟪fderiv ℝ (nodeLgH net i h_i) x_i (net.actuation i x_i u_i), u_i⟫_ℝ := rfl

/-- Exact second-order time derivative
$\ddot{h}_i(\mathbf{x}_i^+, u_i, u_{\mathcal{N}_i^+}, \dot{u}_i)$ along coupled network dynamics. -/
noncomputable def nodeHddot (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_th : TwoHopState net.graph N i) (u_i : NodeControl M i)
    (u_nb : InNeighborControl net.graph M i) (u_i_dot : NodeControl M i) : ℝ :=
  (∑ j : inNeighbors net.graph i,
      (nodeLfjLfiH net i h_i x_th j +
        ⟪ccbfCouplingCoeff net i h_i (twoHopToOneHop net.graph N i x_th) j, u_nb j⟫_ℝ)) +
    nodeLfiSqH net i h_i (twoHopToOneHop net.graph N i x_th) +
    nodeLgiSqHQuad net i h_i (twoHopToOneHop net.graph N i x_th).fst u_i +
    ⟪nodeLgH net i h_i (twoHopToOneHop net.graph N i x_th).fst, u_i_dot⟫_ℝ +
    ⟪nodeLfiLgiH net i h_i (twoHopToOneHop net.graph N i x_th) +
      nodeLgiLfiH net i h_i (twoHopToOneHop net.graph N i x_th), u_i⟫_ℝ

private lemma oneHopProj_apply_eq_sum (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n)
    (v : NetState N) :
    oneHopProj G N i v =
      oneHopInl G N i (v i) +
        ∑ j : inNeighbors G i,
          oneHopInr G N i (inNeighborStateSingle G N i j (v j.1)) := by
  apply oneHopState_ext
  · have hsum_fst : (∑ j : inNeighbors G i,
        oneHopInr G N i (inNeighborStateSingle G N i j (v j.1))).fst = 0 := by
      simpa only [oneHopFst_apply, oneHopInr_apply, oneHopPack_fst, Finset.sum_const_zero] using
        map_sum (oneHopFst G N i)
          (fun j : inNeighbors G i ↦ oneHopInr G N i (inNeighborStateSingle G N i j (v j.1)))
          Finset.univ
    change (oneHopProj G N i v).fst = (oneHopInl G N i (v i)).fst +
      (∑ j : inNeighbors G i, oneHopInr G N i (inNeighborStateSingle G N i j (v j.1))).fst
    rw [hsum_fst, add_zero, oneHopProj_apply, oneHopPack_fst, oneHopInl_apply, oneHopPack_fst]
  · apply PiLp.ext; intro k
    have hsum : (∑ j : inNeighbors G i,
        inNeighborStateSingle G N i j (v j.1)) k = v k.1 := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk.symm]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    have hmap : (∑ j : inNeighbors G i,
        oneHopInr G N i (inNeighborStateSingle G N i j (v j.1))).snd =
        ∑ j : inNeighbors G i, inNeighborStateSingle G N i j (v j.1) := by
      simpa only [oneHopSnd_apply, oneHopInr_apply, oneHopPack_snd] using
        map_sum (oneHopSnd G N i)
          (fun j : inNeighbors G i ↦ oneHopInr G N i (inNeighborStateSingle G N i j (v j.1)))
          Finset.univ
    change v k.1 = ((oneHopInl G N i (v i)).snd +
      (∑ j : inNeighbors G i, oneHopInr G N i (inNeighborStateSingle G N i j (v j.1))).snd) k
    rw [PiLp.add_apply, oneHopInl_apply, oneHopPack_snd, PiLp.zero_apply, zero_add, hmap]
    exact hsum.symm

/-- Chain-rule decomposition of `fderiv ℝ (nodeLfH net i h_i) (oneHopProj net.graph N i x)`
applied to `oneHopProj net.graph N i (netVectorField net x u)` into self-node terms and
incoming-neighbor terms. -/
theorem fderiv_nodeLfH_netVectorField (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x : NetState N) (u : NetControl M) :
    fderiv ℝ (nodeLfH net i h_i) (oneHopProj net.graph N i x)
        (oneHopProj net.graph N i (netVectorField net x u)) =
      (∑ j : inNeighbors net.graph i,
        (nodeLfjLfiH net i h_i (twoHopProj net.graph N i x) j +
          ⟪ccbfCouplingCoeff net i h_i (oneHopProj net.graph N i x) j, u j.1⟫_ℝ)) +
      nodeLfiSqH net i h_i (oneHopProj net.graph N i x) +
      ⟪nodeLgiLfiH net i h_i (oneHopProj net.graph N i x), u i⟫_ℝ := by
  rw [oneHopProj_apply_eq_sum net.graph N i (netVectorField net x u), map_add, map_sum]
  have hself : fderiv ℝ (nodeLfH net i h_i) (oneHopProj net.graph N i x)
        (oneHopInl net.graph N i (netVectorField net x u i)) =
      nodeLfiSqH net i h_i (oneHopProj net.graph N i x) +
        ⟪nodeLgiLfiH net i h_i (oneHopProj net.graph N i x), u i⟫_ℝ := by
    rw [netVectorField_apply, nodeVectorField_def, oneHopProj_apply, oneHopPack_fst,
      map_add, ContinuousLinearMap.map_add]
    simp only [nodeLfiSqH, nodeDxiLfH, ContinuousLinearMap.comp_apply,
      nodeLgiLfiH_inner, oneHopPack_fst]
  have hnb : ∀ j : inNeighbors net.graph i,
      fderiv ℝ (nodeLfH net i h_i) (oneHopProj net.graph N i x)
          (oneHopInr net.graph N i
            (inNeighborStateSingle net.graph N i j (netVectorField net x u j.1))) =
        nodeLfjLfiH net i h_i (twoHopProj net.graph N i x) j +
          ⟪ccbfCouplingCoeff net i h_i (oneHopProj net.graph N i x) j, u j.1⟫_ℝ := fun j ↦ by
    rw [netVectorField_apply, nodeVectorField_def, map_add, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_add]
    simp only [nodeLfjLfiH, nodeDxjLfH, ContinuousLinearMap.comp_apply,
      ccbfCouplingCoeff_inner, oneHopProj_apply, oneHopPack_fst, oneHopPack_snd,
      inNeighborStateProj_apply, twoHopToOneHop_apply, twoHopToNeighborOneHop_apply,
      twoHopProj_fst, twoHopProj_snd]
  rw [hself]
  simp_rw [hnb]
  ring

/-- **Second-order trajectory differentiation**: along any full-network trajectory `(x, u)` on `T`
where `nodeLfH net i h_i` is differentiable at `oneHopProj net.graph N i (x t)`, `nodeLgH net i h_i`
is differentiable at `x t i`, and `s ↦ u s i` has derivative `u_i_dot` within `T` at `t`, the
first-order barrier derivative `s ↦ nodeHdot net i h_i (oneHopProj net.graph N i (x s)) (u s i)`
has derivative `nodeHddot net i h_i (twoHopProj net.graph N i (x t)) (u t i)
(inNeighborControlProj net.graph M i (u t)) u_i_dot` within `T` at `t`. -/
theorem hasDerivWithinAt_nodeHdot_of_networkTrajectory
    {net : ControlAffineNetwork n N M} {T : Set ℝ}
    {x : ℝ → NetState N} {u : ℝ → NetControl M} (hx : IsNetworkTrajectoryOn net T x u)
    (i : Fin n) {h_i : NodeState N i → ℝ} {t : ℝ} (ht : t ∈ T) {u_i_dot : NodeControl M i}
    (hLf_diff : DifferentiableAt ℝ (nodeLfH net i h_i) (oneHopProj net.graph N i (x t)))
    (hLg_diff : DifferentiableAt ℝ (nodeLgH net i h_i) (x t i))
    (hu_deriv : HasDerivWithinAt (fun s ↦ u s i) u_i_dot T t) :
    HasDerivWithinAt (fun s ↦ nodeHdot net i h_i (oneHopProj net.graph N i (x s)) (u s i))
      (nodeHddot net i h_i (twoHopProj net.graph N i (x t)) (u t i)
        (inNeighborControlProj net.graph M i (u t)) u_i_dot) T t := by
  have hx_deriv : HasDerivWithinAt x (netVectorField net (x t) (u t)) T t := (hx t ht).2
  have hxi_deriv : HasDerivWithinAt (fun s ↦ x s i) (netVectorField net (x t) (u t) i) T t :=
    (hasDerivWithinAt_netState_iff.mp hx_deriv) i
  have hoh_deriv : HasDerivWithinAt (fun s ↦ oneHopProj net.graph N i (x s))
      (oneHopProj net.graph N i (netVectorField net (x t) (u t))) T t :=
    (oneHopProj net.graph N i).hasFDerivAt.comp_hasDerivWithinAt t hx_deriv
  have hLf_deriv : HasDerivWithinAt (fun s ↦ nodeLfH net i h_i (oneHopProj net.graph N i (x s)))
      (fderiv ℝ (nodeLfH net i h_i) (oneHopProj net.graph N i (x t))
        (oneHopProj net.graph N i (netVectorField net (x t) (u t)))) T t := by
    simpa only [Function.comp_def] using hLf_diff.hasFDerivAt.comp_hasDerivWithinAt t hoh_deriv
  have hLg_deriv : HasDerivWithinAt (fun s ↦ nodeLgH net i h_i (x s i))
      (fderiv ℝ (nodeLgH net i h_i) (x t i) (netVectorField net (x t) (u t) i)) T t := by
    simpa only [Function.comp_def] using hLg_diff.hasFDerivAt.comp_hasDerivWithinAt t hxi_deriv
  have hinner_deriv : HasDerivWithinAt (fun s ↦ ⟪nodeLgH net i h_i (x s i), u s i⟫_ℝ)
      (⟪fderiv ℝ (nodeLgH net i h_i) (x t i) (netVectorField net (x t) (u t) i), u t i⟫_ℝ +
        ⟪nodeLgH net i h_i (x t i), u_i_dot⟫_ℝ) T t :=
    (hLg_deriv.inner ℝ hu_deriv).congr_deriv (add_comm _ _)
  have htot : HasDerivWithinAt
      (fun s ↦ nodeLfH net i h_i (oneHopProj net.graph N i (x s)) +
        ⟪nodeLgH net i h_i (x s i), u s i⟫_ℝ)
      (fderiv ℝ (nodeLfH net i h_i) (oneHopProj net.graph N i (x t))
          (oneHopProj net.graph N i (netVectorField net (x t) (u t))) +
        (⟪fderiv ℝ (nodeLgH net i h_i) (x t i) (netVectorField net (x t) (u t) i), u t i⟫_ℝ +
          ⟪nodeLgH net i h_i (x t i), u_i_dot⟫_ℝ)) T t := hLf_deriv.add hinner_deriv
  refine htot.congr_deriv ?_
  rw [fderiv_nodeLfH_netVectorField]
  have hact : ⟪fderiv ℝ (nodeLgH net i h_i) (x t i) (netVectorField net (x t) (u t) i), u t i⟫_ℝ =
      ⟪nodeLfiLgiH net i h_i (oneHopProj net.graph N i (x t)), u t i⟫_ℝ +
        nodeLgiSqHQuad net i h_i (x t i) (u t i) := by
    rw [netVectorField_apply, nodeVectorField_def, map_add, inner_add_left]
    rfl
  rw [hact]
  have hto : twoHopToOneHop net.graph N i (twoHopProj net.graph N i (x t)) =
      oneHopProj net.graph N i (x t) := by simp
  simp only [nodeHddot, hto, inNeighborControlProj_apply, inner_add_left, oneHopProj_apply,
    oneHopPack_fst]
  ring

end NodeLieDerivatives

/-! ## 2. High-Order Barrier Functions (HOBFs) and Lemma 1 -/

section HOBF

/-- **One-sided Nagumo / comparison theorem**: if `φ : ℝ → ℝ` is continuous on `[0, T]`, starts
nonnegative (`0 ≤ φ 0`), and whenever `s ∈ [0, T)` and `φ s < 0` there is a right derivative
`d` satisfying `c * φ s ≤ d` (equivalently `-d ≤ -c * (-φ s)`), then `0 ≤ φ t` on `[0, T]`. -/
theorem nonneg_on_Icc_of_hasDerivWithinAt_ge_neg_below_zero {φ : ℝ → ℝ} {T c : ℝ}
    (hφ_cont : ContinuousOn φ (Icc 0 T)) (h0 : 0 ≤ φ 0)
    (hφ_deriv : ∀ s ∈ Ico 0 T, φ s < 0 →
      ∃ d : ℝ, HasDerivWithinAt φ d (Ici s) s ∧ c * φ s ≤ d) :
    ∀ t ∈ Icc 0 T, 0 ≤ φ t := by
  intro t ht
  by_contra hneg
  have hlt : φ t < 0 := lt_of_not_ge hneg
  let A : Set ℝ := {s ∈ Icc 0 t | 0 ≤ φ s}
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, ht.1⟩, h0⟩
  have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hA_closed : IsClosed A :=
    (hφ_cont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  set s₀ : ℝ := sSup A
  have hs₀_mem : s₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by linarith [heq ▸ hs₀_mem.2]
  have hneg_Ioc : ∀ s ∈ Ioc s₀ t, φ s < 0 := fun s hs ↦ by
    by_contra hge
    have hsA : s ∈ A := ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hge⟩
    exact (not_le_of_gt hs.1) (le_csSup hA_bdd hsA)
  have hs₀_zero : φ s₀ = 0 := by
    refine le_antisymm ?_ hs₀_mem.2
    have hcont : ContinuousWithinAt φ (Ioc s₀ t) s₀ :=
      (hφ_cont s₀ ⟨hs₀_mem.1.1, hs₀_mem.1.2.trans ht.2⟩).mono
        fun s hs ↦ ⟨hs₀_mem.1.1.trans hs.1.le, hs.2.trans ht.2⟩
    have hne : (𝓝[Ioc s₀ t] s₀).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hs₀_lt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg_Ioc s hs).le)
  let s_mid : ℝ := (s₀ + t) / 2
  have hs₀_mid : s₀ < s_mid := by dsimp [s_mid]; linarith
  have hmid_t : s_mid < t := by dsimp [s_mid]; linarith
  have hbound_above : ∀ s₁ ∈ Ioo s₀ s_mid,
      -φ s_mid ≤ (-φ s₁) * Real.exp (c * (s_mid - s₁)) := fun s₁ hs₁ ↦ by
    classical
    have hsub : Icc s₁ s_mid ⊆ Ico 0 T := fun s hs ↦
      ⟨hs₀_mem.1.1.trans (hs₁.1.le.trans hs.1), (hs.2.trans_lt hmid_t).trans_le ht.2⟩
    have hneg_seg : ∀ s ∈ Ico s₁ s_mid, φ s < 0 := fun s hs ↦
      hneg_Ioc s ⟨hs₁.1.trans_le hs.1, hs.2.le.trans hmid_t.le⟩
    let V : ℝ → ℝ := fun s ↦ -φ s
    let V' : ℝ → ℝ := fun s ↦
      if hs : s ∈ Ico s₁ s_mid then
        -(Classical.choose (hφ_deriv s (hsub (Ico_subset_Icc_self hs)) (hneg_seg s hs)))
      else 0
    have hV_cont : ContinuousOn V (Icc s₁ s_mid) :=
      (hφ_cont.mono (Icc_subset_Icc (hs₀_mem.1.1.trans hs₁.1.le) (hmid_t.le.trans ht.2))).neg
    have hVd : ∀ s ∈ Ico s₁ s_mid, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦ by
      dsimp only [V, V']
      rw [dite_eq_left hs]
      exact (Classical.choose_spec
        (hφ_deriv s (hsub (Ico_subset_Icc_self hs)) (hneg_seg s hs))).1.neg
    have hVle : ∀ s ∈ Ico s₁ s_mid, V' s ≤ -(-c) * V s := fun s hs ↦ by
      dsimp only [V, V']
      rw [dite_eq_left hs]
      have hd := (Classical.choose_spec
        (hφ_deriv s (hsub (Ico_subset_Icc_self hs)) (hneg_seg s hs))).2
      linarith
    have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -c) hV_cont hVd hVle
      ⟨(hs₁.2).le, le_rfl⟩
    simpa only [V, neg_mul, neg_neg] using hcomp
  have hlim : Tendsto (fun s₁ ↦ (-φ s₁) * Real.exp (c * (s_mid - s₁)))
      (𝓝[Ioo s₀ s_mid] s₀) (𝓝 ((-φ s₀) * Real.exp (c * (s_mid - s₀)))) := by
    have hφ_lim : ContinuousWithinAt (fun s₁ ↦ -φ s₁) (Ioo s₀ s_mid) s₀ :=
      ((hφ_cont s₀ ⟨hs₀_mem.1.1, hs₀_mem.1.2.trans ht.2⟩).neg).mono
        fun s hs ↦ ⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le.trans (hmid_t.le.trans ht.2)⟩
    have hexp_lim : ContinuousWithinAt (fun s₁ ↦ Real.exp (c * (s_mid - s₁))) (Ioo s₀ s_mid) s₀ :=
      (Continuous.continuousAt (by fun_prop)).continuousWithinAt
    exact hφ_lim.mul hexp_lim
  rw [hs₀_zero, neg_zero, zero_mul] at hlim
  have hne : (𝓝[Ioo s₀ s_mid] s₀).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hs₀_mid]; infer_instance
  have hnonpos : -φ s_mid ≤ 0 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound_above)
  have hmid_neg : φ s_mid < 0 := hneg_Ioc s_mid ⟨hs₀_mid, hmid_t.le⟩
  linarith

/-- Global `[0, ∞)` one-sided Nagumo comparison: if `φ` is continuous on `[0, ∞)`, `0 ≤ φ 0`,
and `∀ s ≥ 0, φ s < 0 → ∃ d, HasDerivWithinAt φ d (Ici s) s ∧ c * φ s ≤ d`, then `0 ≤ φ t`
for all `t ≥ 0`. -/
theorem nonneg_of_hasDerivWithinAt_ge_neg_below_zero {φ : ℝ → ℝ} {c : ℝ}
    (hφ_cont : ContinuousOn φ (Ici 0)) (h0 : 0 ≤ φ 0)
    (hφ_deriv : ∀ s, 0 ≤ s → φ s < 0 →
      ∃ d : ℝ, HasDerivWithinAt φ d (Ici s) s ∧ c * φ s ≤ d) :
    ∀ t, 0 ≤ t → 0 ≤ φ t := fun t ht ↦
  nonneg_on_Icc_of_hasDerivWithinAt_ge_neg_below_zero (hφ_cont.mono Icc_subset_Ici_self) h0
    (fun s hs hneg ↦ hφ_deriv s hs.1 hneg) t ⟨ht, le_rfl⟩

/-- Local one-sided Nagumo comparison when the restoring rate `α` satisfies `α u ≤ L * (-u)`
(equivalently `L * u ≤ -α u`) on a negative neighborhood `(-δ, 0)` of `0`. -/
theorem nonneg_of_hasDerivWithinAt_ge_neg_local_linear {φ α : ℝ → ℝ} {δ L : ℝ}
    (hδ : 0 < δ) (hφ_cont : ContinuousOn φ (Ici 0)) (h0 : 0 ≤ φ 0)
    (hα_lin : ∀ u ∈ Ioo (-δ) 0, α u ≤ L * (-u))
    (hφ_deriv : ∀ s, 0 ≤ s → φ s ∈ Ioo (-δ) 0 →
      ∃ d : ℝ, HasDerivWithinAt φ d (Ici s) s ∧ -α (φ s) ≤ d) :
    ∀ t, 0 ≤ t → 0 ≤ φ t := by
  intro t ht
  by_contra hneg
  have hlt : φ t < 0 := lt_of_not_ge hneg
  let A : Set ℝ := {s ∈ Icc 0 t | 0 ≤ φ s}
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, ht⟩, h0⟩
  have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hA_closed : IsClosed A :=
    (hφ_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set s₀ : ℝ := sSup A
  have hs₀_mem : s₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by linarith [heq ▸ hs₀_mem.2]
  have hneg_Ioc : ∀ s ∈ Ioc s₀ t, φ s < 0 := fun s hs ↦ by
    by_contra hge
    exact (not_le_of_gt hs.1) (le_csSup hA_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hge⟩)
  have hs₀_zero : φ s₀ = 0 := by
    refine le_antisymm ?_ hs₀_mem.2
    have hcont : ContinuousWithinAt φ (Ioc s₀ t) s₀ :=
      (hφ_cont s₀ hs₀_mem.1.1).mono fun s hs ↦ hs₀_mem.1.1.trans hs.1.le
    have hne : (𝓝[Ioc s₀ t] s₀).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hs₀_lt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hneg_Ioc s hs).le)
  have hcont_at : ContinuousWithinAt φ (Icc s₀ t) s₀ :=
    (hφ_cont s₀ hs₀_mem.1.1).mono fun _ hs ↦ hs₀_mem.1.1.trans hs.1
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousWithinAt_iff.mp hcont_at δ hδ
  let t₁ : ℝ := min t (s₀ + η / 2)
  have hs₀_t₁ : s₀ < t₁ := lt_min hs₀_lt (by linarith)
  have ht₁_t : t₁ ≤ t := min_le_left _ _
  have hφ_in_band : ∀ s ∈ Ioc s₀ t₁, φ s ∈ Ioo (-δ) 0 := fun s hs ↦ by
    have hmem : s ∈ Icc s₀ t := ⟨hs.1.le, hs.2.trans ht₁_t⟩
    have hdist : dist s s₀ < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
      linarith [hs.2, min_le_right t (s₀ + η / 2)]
    have hfdist : dist (φ s) (φ s₀) < δ := hη_ball hmem hdist
    rw [hs₀_zero, Real.dist_eq, sub_zero, abs_lt] at hfdist
    exact ⟨hfdist.1, hneg_Ioc s ⟨hs.1, hs.2.trans ht₁_t⟩⟩
  let φ_shift : ℝ → ℝ := fun τ ↦ φ (s₀ + τ)
  have h_nonneg := nonneg_on_Icc_of_hasDerivWithinAt_ge_neg_below_zero
    (φ := φ_shift) (T := t₁ - s₀) (c := L)
    (hφ_cont.comp (continuous_const.add continuous_id).continuousOn
      fun τ hτ ↦ show 0 ≤ s₀ + τ by linarith [hs₀_mem.1.1, hτ.1])
    (by simp [φ_shift, hs₀_zero])
    (fun τ hτ hτ_neg ↦ by
      have hτ_pos : 0 < τ := lt_of_le_of_ne hτ.1 fun h0_eq ↦ by
        rw [← h0_eq] at hτ_neg; simp [φ_shift, hs₀_zero] at hτ_neg
      have hs_mem : s₀ + τ ∈ Ioc s₀ t₁ := ⟨by linarith, by linarith [hτ.2]⟩
      have hband := hφ_in_band (s₀ + τ) hs_mem
      obtain ⟨d, hd, hdge⟩ := hφ_deriv (s₀ + τ) (by linarith [hs₀_mem.1.1, hτ.1]) hband
      refine ⟨d, ?_, ?_⟩
      · have hshift : HasDerivAt (fun u : ℝ ↦ s₀ + u) 1 τ :=
          (hasDerivAt_id τ).const_add s₀
        have hcomp := hd.scomp τ hshift.hasDerivWithinAt
          (fun u (hu : u ∈ Ici τ) ↦ by
            have : τ ≤ u := hu
            change s₀ + τ ≤ s₀ + u
            linarith)
        simpa only [φ_shift, Function.comp_def, one_smul] using hcomp
      · have hlin := hα_lin (φ (s₀ + τ)) hband
        have hφ_eq : φ_shift τ = φ (s₀ + τ) := rfl
        linarith)
    (t₁ - s₀) ⟨sub_nonneg.mpr hs₀_t₁.le, le_rfl⟩
  have ht₁_neg : φ t₁ < 0 := hneg_Ioc t₁ ⟨hs₀_t₁, ht₁_t⟩
  simp [φ_shift] at h_nonneg
  linarith

/-- Every locally Lipschitz function `α : ℝ → ℝ` vanishing at `0` satisfies a local linear upper
bound `α u ≤ L * (-u)` on `(-δ, 0)` for some `δ > 0` and `L : ℝ`. -/
lemma exists_pos_local_linear_bound_of_locallyLipschitz {α : ℝ → ℝ}
    (hα_lip : LocallyLipschitz α) (hα0 : α 0 = 0) :
    ∃ (δ : ℝ) (L : ℝ), 0 < δ ∧ ∀ u ∈ Ioo (-δ) 0, α u ≤ L * (-u) := by
  obtain ⟨K, t, ht, hlip⟩ := hα_lip 0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨δ, (K : ℝ), hδ, fun u hu ↦ ?_⟩
  have hu_mem : u ∈ t := hball (by simpa [Real.dist_eq, abs_lt] using ⟨hu.1, hu.2.trans hδ⟩)
  have h0_mem : (0 : ℝ) ∈ t := mem_of_mem_nhds ht
  have hdist := hlip.dist_le_mul u hu_mem 0 h0_mem
  rw [hα0, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_neg hu.2] at hdist
  have hup := (abs_le.mp hdist).2
  exact hup

end HOBF

/-! ## 3. Collaborative Control Barrier Functions (CCBFs) and Theorem 1 -/

section CCBF

variable {n : ℕ} {N M : Fin n → ℕ}

/-- **Mixed-order residual $\psi_i^0(x_i) = h_i(x_i)$**. -/
def ccbfPsi0 {n : ℕ} {N : Fin n → ℕ} (i : Fin n) (h_i : NodeState N i → ℝ)
    (x_i : NodeState N i) : ℝ :=
  h_i x_i

theorem ccbfPsi0_def {n : ℕ} {N : Fin n → ℕ} (i : Fin n) (h_i : NodeState N i → ℝ)
    (x_i : NodeState N i) : ccbfPsi0 i h_i x_i = h_i x_i := rfl

/-- **Mixed-order residual $\psi_i^1(\mathbf{x}_i, u_i) = \dot{h}_i(\mathbf{x}_i, u_i) +
\eta_i(h_i(x_i))$**. -/
noncomputable def ccbfPsi1 (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ) (x_oh : OneHopState net.graph N i)
    (u_i : NodeControl M i) : ℝ :=
  nodeHdot net i h_i x_oh u_i + η_i (h_i x_oh.fst)

theorem ccbfPsi1_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ) (x_oh : OneHopState net.graph N i)
    (u_i : NodeControl M i) :
    ccbfPsi1 net i h_i η_i x_oh u_i = nodeHdot net i h_i x_oh u_i + η_i (h_i x_oh.fst) := rfl

/-- **Node-$i$ self-capability term $c_i(\mathbf{x}_i^+, u_i)$** collecting all terms in
$\psi_i^2$ independent of incoming neighbors' control inputs $u_{\mathcal{N}_i^+}$. -/
noncomputable def ccbfSelfCapability (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) (x_th : TwoHopState net.graph N i) (u_i : NodeControl M i) : ℝ :=
  (∑ j : inNeighbors net.graph i, nodeLfjLfiH net i h_i x_th j) +
    nodeLfiSqH net i h_i (twoHopToOneHop net.graph N i x_th) +
    nodeLgiSqHQuad net i h_i (twoHopToOneHop net.graph N i x_th).fst u_i +
    ⟪nodeLfiLgiH net i h_i (twoHopToOneHop net.graph N i x_th) +
      nodeLgiLfiH net i h_i (twoHopToOneHop net.graph N i x_th), u_i⟫_ℝ +
    ⟪nodeLgH net i h_i (twoHopToOneHop net.graph N i x_th).fst, d_i u_i⟫_ℝ +
    deriv η_i (h_i (twoHopToOneHop net.graph N i x_th).fst) *
      nodeHdot net i h_i (twoHopToOneHop net.graph N i x_th) u_i +
    κ_i (ccbfPsi1 net i h_i η_i (twoHopToOneHop net.graph N i x_th) u_i)

theorem ccbfSelfCapability_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) (x_th : TwoHopState net.graph N i) (u_i : NodeControl M i) :
    ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i =
      (∑ j : inNeighbors net.graph i, nodeLfjLfiH net i h_i x_th j) +
        nodeLfiSqH net i h_i (twoHopToOneHop net.graph N i x_th) +
        nodeLgiSqHQuad net i h_i (twoHopToOneHop net.graph N i x_th).fst u_i +
        ⟪nodeLfiLgiH net i h_i (twoHopToOneHop net.graph N i x_th) +
          nodeLgiLfiH net i h_i (twoHopToOneHop net.graph N i x_th), u_i⟫_ℝ +
        ⟪nodeLgH net i h_i (twoHopToOneHop net.graph N i x_th).fst, d_i u_i⟫_ℝ +
        deriv η_i (h_i (twoHopToOneHop net.graph N i x_th).fst) *
          nodeHdot net i h_i (twoHopToOneHop net.graph N i x_th) u_i +
        κ_i (ccbfPsi1 net i h_i η_i (twoHopToOneHop net.graph N i x_th) u_i) := rfl

/-- **Mixed-order residual $\psi_i^2(\mathbf{x}_i^+, u_i, u_{\mathcal{N}_i^+})$** under input
dynamics $\dot{u}_i = d_i(u_i)$. -/
noncomputable def ccbfPsi2 (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) (x_th : TwoHopState net.graph N i) (u_i : NodeControl M i)
    (u_nb : InNeighborControl net.graph M i) : ℝ :=
  nodeHddot net i h_i x_th u_i u_nb (d_i u_i) +
    deriv η_i (h_i (twoHopToOneHop net.graph N i x_th).fst) *
      nodeHdot net i h_i (twoHopToOneHop net.graph N i x_th) u_i +
    κ_i (ccbfPsi1 net i h_i η_i (twoHopToOneHop net.graph N i x_th) u_i)

/-- **Exact affine neighbor-control decomposition**:
$\psi_i^2(\mathbf{x}_i^+, u_i, u_{\mathcal{N}_i^+}) =
\sum_{j \in \mathcal{N}_i^+} \langle a_{ij}(\mathbf{x}_i), u_j \rangle +
c_i(\mathbf{x}_i^+, u_i)$. -/
theorem ccbfPsi2_eq_grouped (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) (x_th : TwoHopState net.graph N i) (u_i : NodeControl M i)
    (u_nb : InNeighborControl net.graph M i) :
    ccbfPsi2 net i h_i d_i η_i κ_i x_th u_i u_nb =
      (∑ j : inNeighbors net.graph i,
        ⟪ccbfCouplingCoeff net i h_i (twoHopToOneHop net.graph N i x_th) j, u_nb j⟫_ℝ) +
      ccbfSelfCapability net i h_i d_i η_i κ_i x_th u_i := by
  simp only [ccbfPsi2, ccbfSelfCapability, nodeHddot, Finset.sum_add_distrib]
  ring

/-- First-level CCBF constraint set $\mathcal{C}_i^1 = \{\mathbf{x}_i \mid \psi_i^0(x_i) \ge 0\}$.
-/
def ccbfSet1 (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ) :
    Set (OneHopState net.graph N i) :=
  {x_oh | 0 ≤ ccbfPsi0 i h_i x_oh.fst}

@[simp, grind =]
theorem mem_ccbfSet1_iff (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_oh : OneHopState net.graph N i) :
    x_oh ∈ ccbfSet1 net i h_i ↔ 0 ≤ h_i x_oh.fst := Iff.rfl

/-- Second-level CCBF constraint set
$\mathcal{C}_i^2 = \{\mathbf{x}_i \mid \exists u_i \in \mathcal{U}_i,\,
\psi_i^1(\mathbf{x}_i, u_i) \ge 0\}$. -/
def ccbfSet2 (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (η_i : ℝ → ℝ) (U_i : Set (NodeControl M i)) : Set (OneHopState net.graph N i) :=
  {x_oh | ∃ u_i ∈ U_i, 0 ≤ ccbfPsi1 net i h_i η_i x_oh u_i}

@[simp, grind =]
theorem mem_ccbfSet2_iff (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ) (U_i : Set (NodeControl M i))
    (x_oh : OneHopState net.graph N i) :
    x_oh ∈ ccbfSet2 net i h_i η_i U_i ↔ ∃ u_i ∈ U_i, 0 ≤ ccbfPsi1 net i h_i η_i x_oh u_i :=
  Iff.rfl

/-- **Collaborative Control Barrier Function (`IsCCBF`)**: under locally Lipschitz input-rate
dynamics `LocallyLipschitz d_i`, `h_i` is a CCBF for node `i` with admissible input sets
`U : ∀ k, Set (NodeControl M k)` and comparison functions `(η_i, κ_i)` if `h_i` is `C^2`,
`η_i, κ_i` are class-$\mathcal{K}$ with `η_i` differentiable on `ℝ`, and for every 2-hop state
`x_th` whose 1-hop projection lies in `ccbfSet1 net i h_i ∩ ccbfSet2 net i h_i η_i (U i)`, there
exist admissible controls `u_i ∈ U i` and `u_nb` (`∀ j, u_nb j ∈ U j.1`) satisfying
`0 ≤ ccbfPsi2 net i h_i d_i η_i κ_i x_th u_i u_nb`. -/
def IsCCBF (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (U : ∀ k : Fin n, Set (NodeControl M k)) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) : Prop :=
  LocallyLipschitz d_i ∧
    ContDiff ℝ 2 h_i ∧
    ODE.IsClassK η_i ∧
    Differentiable ℝ η_i ∧
    ODE.IsClassK κ_i ∧
    ∀ x_th : TwoHopState net.graph N i,
      twoHopToOneHop net.graph N i x_th ∈ ccbfSet1 net i h_i ∩ ccbfSet2 net i h_i η_i (U i) →
      ∃ u_i ∈ U i, ∃ u_nb : InNeighborControl net.graph M i,
        (∀ j, u_nb j ∈ U j.1) ∧ 0 ≤ ccbfPsi2 net i h_i d_i η_i κ_i x_th u_i u_nb

/-- Along any full-network trajectory `(x, u)` on `[0, ∞)` where `u_i` obeys $\dot{u}_i = d_i(u_i)$,
`s ↦ ccbfPsi1 net i h_i η_i (oneHopProj net.graph N i (x s)) (u s i)` has right derivative
`ccbfPsi2 ... - κ_i (ccbfPsi1 ...)` at every `t ≥ 0`. -/
theorem hasDerivWithinAt_ccbfPsi1_of_networkTrajectory
    {net : ControlAffineNetwork n N M} {x : ℝ → NetState N} {u : ℝ → NetControl M}
    (hx : IsNetworkTrajectoryOn net (Ici 0) x u) (i : Fin n)
    {h_i : NodeState N i → ℝ} {d_i : NodeControl M i → NodeControl M i}
    {η_i κ_i : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hh_diff : DifferentiableAt ℝ h_i (x t i))
    (hLf_diff : DifferentiableAt ℝ (nodeLfH net i h_i) (oneHopProj net.graph N i (x t)))
    (hLg_diff : DifferentiableAt ℝ (nodeLgH net i h_i) (x t i))
    (hη_diff : DifferentiableAt ℝ η_i (h_i (x t i)))
    (hu_deriv : HasDerivWithinAt (fun s ↦ u s i) (d_i (u t i)) (Ici t) t) :
    HasDerivWithinAt
      (fun s ↦ ccbfPsi1 net i h_i η_i (oneHopProj net.graph N i (x s)) (u s i))
      (ccbfPsi2 net i h_i d_i η_i κ_i (twoHopProj net.graph N i (x t)) (u t i)
        (inNeighborControlProj net.graph M i (u t)) -
        κ_i (ccbfPsi1 net i h_i η_i (oneHopProj net.graph N i (x t)) (u t i)))
      (Ici t) t := by
  have hx_sub : IsNetworkTrajectoryOn net (Ici t) x u :=
    fun s hs ↦ ⟨(hx s (ht.trans hs)).1, (hx s (ht.trans hs)).2.mono (Ici_subset_Ici.mpr ht)⟩
  have h1 := hasDerivWithinAt_nodeHdot_of_networkTrajectory hx_sub i (mem_Ici.mpr le_rfl)
    hLf_diff hLg_diff hu_deriv
  have h0 : HasDerivWithinAt (fun s ↦ h_i (x s i))
      (nodeHdot net i h_i (oneHopProj net.graph N i (x t)) (u t i)) (Ici t) t :=
    hx_sub.hasDerivWithinAt_nodeHdot i (mem_Ici.mpr le_rfl) hh_diff
  have hη_der : HasDerivWithinAt (fun s ↦ η_i (h_i (x s i)))
      (deriv η_i (h_i (x t i)) * nodeHdot net i h_i (oneHopProj net.graph N i (x t)) (u t i))
      (Ici t) t := by
    simpa only [Function.comp_def] using hη_diff.hasDerivAt.comp_hasDerivWithinAt t h0
  have hsum : HasDerivWithinAt
      (fun s ↦ nodeHdot net i h_i (oneHopProj net.graph N i (x s)) (u s i) + η_i (h_i (x s i)))
      (nodeHddot net i h_i (twoHopProj net.graph N i (x t)) (u t i)
          (inNeighborControlProj net.graph M i (u t)) (d_i (u t i)) +
        deriv η_i (h_i (x t i)) * nodeHdot net i h_i (oneHopProj net.graph N i (x t)) (u t i))
      (Ici t) t := h1.add hη_der
  refine hsum.congr_deriv ?_
  have hto : twoHopToOneHop net.graph N i (twoHopProj net.graph N i (x t)) =
      oneHopProj net.graph N i (x t) := by simp
  simp only [ccbfPsi2, ccbfPsi1_def, hto, oneHopProj_apply, oneHopPack_fst]
  ring

private lemma contDiff_nodeLfH {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} (hf : ContDiff ℝ 1 (net.drift i)) (hh : ContDiff ℝ 2 h_i) :
    ContDiff ℝ 1 (nodeLfH net i h_i) :=
  ((hh.fderiv_right (by norm_num)).comp (oneHopFst net.graph N i).contDiff).clm_apply hf

private lemma contDiff_nodeLgH {net : ControlAffineNetwork n N M} {i : Fin n}
    {h_i : NodeState N i → ℝ} (hg : ContDiff ℝ 1 (net.actuation i)) (hh : ContDiff ℝ 2 h_i) :
    ContDiff ℝ 1 (nodeLgH net i h_i) :=
  (InnerProductSpace.toDual ℝ (NodeControl M i)).symm.contDiff.comp
    ((hh.fderiv_right (by norm_num)).clm_comp hg)

/-- **Pointwise trajectory CCBF forward invariance**: along any admissible network trajectory
`(x, u)` on `[0, ∞)` where `u_i` obeys $\dot{u}_i = d_i(u_i)$, `h_i`, `nodeLfH`, `nodeLgH`, and
`η_i` are differentiable along the trajectory, `η_i` and `κ_i` satisfy local linear comparison
bounds on `(-δ, 0)`, `0 ≤ ccbfPsi2` holds on `[0, ∞)`, and `0 ≤ h_i (x 0 i)` and
`0 ≤ ccbfPsi1 ... (u 0 i)` hold at `t = 0`, the trajectory satisfies `0 ≤ ccbfPsi1`,
`0 ≤ h_i (x t i)`, and `oneHopProj net.graph N i (x t) ∈ ccbfSet1 ∩ ccbfSet2` for all `t ≥ 0`. -/
theorem ccbf_forward_invariant_along
    {net : ControlAffineNetwork n N M} {x : ℝ → NetState N} {u : ℝ → NetControl M}
    (hx : IsNetworkTrajectoryOn net (Ici 0) x u) (i : Fin n)
    {h_i : NodeState N i → ℝ} {U_i : Set (NodeControl M i)}
    {d_i : NodeControl M i → NodeControl M i} {η_i κ_i : ℝ → ℝ}
    {δ L_η L_κ : ℝ} (hδ : 0 < δ)
    (hη_lin : ∀ r ∈ Ioo (-δ) 0, η_i r ≤ L_η * (-r))
    (hκ_lin : ∀ r ∈ Ioo (-δ) 0, κ_i r ≤ L_κ * (-r))
    (hh_diff : ∀ s, 0 ≤ s → DifferentiableAt ℝ h_i (x s i))
    (hLf_diff : ∀ s, 0 ≤ s →
      DifferentiableAt ℝ (nodeLfH net i h_i) (oneHopProj net.graph N i (x s)))
    (hLg_diff : ∀ s, 0 ≤ s → DifferentiableAt ℝ (nodeLgH net i h_i) (x s i))
    (hη_diff : Differentiable ℝ η_i)
    (hu_mem : ∀ s, 0 ≤ s → u s i ∈ U_i)
    (hu_dyn : ODE.IsGlobalForwardODESol d_i U_i (u 0 i) (fun s ↦ u s i))
    (hpsi2_ge : ∀ s, 0 ≤ s →
      0 ≤ ccbfPsi2 net i h_i d_i η_i κ_i (twoHopProj net.graph N i (x s)) (u s i)
        (inNeighborControlProj net.graph M i (u s)))
    (hinit0 : 0 ≤ h_i (x 0 i))
    (hinit1 : 0 ≤ ccbfPsi1 net i h_i η_i (oneHopProj net.graph N i (x 0)) (u 0 i)) :
    ∀ t, 0 ≤ t →
      0 ≤ ccbfPsi1 net i h_i η_i (oneHopProj net.graph N i (x t)) (u t i) ∧
      0 ≤ h_i (x t i) ∧
      oneHopProj net.graph N i (x t) ∈ ccbfSet1 net i h_i ∩ ccbfSet2 net i h_i η_i U_i := by
  have hx_cont : ContinuousOn x (Ici 0) := fun s hs ↦ (hx s hs).2.continuousWithinAt
  have hoh_cont : ContinuousOn (fun s ↦ oneHopProj net.graph N i (x s)) (Ici 0) :=
    (oneHopProj net.graph N i).continuous.comp_continuousOn hx_cont
  have hxi_cont : ContinuousOn (fun s ↦ x s i) (Ici 0) :=
    (nodeStateProj N i).continuous.comp_continuousOn hx_cont
  have hu_cont : ContinuousOn (fun s ↦ u s i) (Ici 0) := hu_dyn.continuousOn
  have hpsi1_cont : ContinuousOn
      (fun s ↦ ccbfPsi1 net i h_i η_i (oneHopProj net.graph N i (x s)) (u s i)) (Ici 0) := by
    intro s hs
    have hLf_c : ContinuousWithinAt
        (fun τ ↦ nodeLfH net i h_i (oneHopProj net.graph N i (x τ))) (Ici 0) s :=
      (hLf_diff s hs).continuousAt.comp_continuousWithinAt (f := fun τ ↦ oneHopProj net.graph N i
        (x τ)) (hoh_cont s hs)
    have hLg_c : ContinuousWithinAt (fun τ ↦ nodeLgH net i h_i (x τ i)) (Ici 0) s :=
      (hLg_diff s hs).continuousAt.comp_continuousWithinAt (f := fun τ ↦ x τ i) (hxi_cont s hs)
    have hdot_c : ContinuousWithinAt
        (fun τ ↦ nodeHdot net i h_i (oneHopProj net.graph N i (x τ)) (u τ i)) (Ici 0) s := by
      have h_in : ContinuousWithinAt (fun τ ↦ ⟪nodeLgH net i h_i (x τ i), u τ i⟫_ℝ)
          (Ici 0) s := hLg_c.inner (hu_cont s hs)
      have h_sum : ContinuousWithinAt
          (fun τ ↦ nodeLfH net i h_i (oneHopProj net.graph N i (x τ)) +
            ⟪nodeLgH net i h_i (x τ i), u τ i⟫_ℝ) (Ici 0) s := hLf_c.add h_in
      simpa only [nodeHdot_def, oneHopProj_apply, oneHopPack_fst] using h_sum
    have hh_c : ContinuousWithinAt (fun τ ↦ h_i (x τ i)) (Ici 0) s :=
      (hh_diff s hs).continuousAt.comp_continuousWithinAt (f := fun τ ↦ x τ i) (hxi_cont s hs)
    have hη_c : ContinuousWithinAt (fun τ ↦ η_i (h_i (x τ i))) (Ici 0) s :=
      (hη_diff (h_i (x s i))).continuousAt.comp_continuousWithinAt (f := fun τ ↦ h_i (x τ i))
        hh_c
    exact hdot_c.add hη_c
  have hpsi1_nonneg : ∀ t, 0 ≤ t →
      0 ≤ ccbfPsi1 net i h_i η_i (oneHopProj net.graph N i (x t)) (u t i) :=
    nonneg_of_hasDerivWithinAt_ge_neg_local_linear hδ hpsi1_cont hinit1 hκ_lin
      fun s hs _ ↦
        ⟨ccbfPsi2 net i h_i d_i η_i κ_i (twoHopProj net.graph N i (x s)) (u s i)
            (inNeighborControlProj net.graph M i (u s)) -
            κ_i (ccbfPsi1 net i h_i η_i (oneHopProj net.graph N i (x s)) (u s i)),
          hasDerivWithinAt_ccbfPsi1_of_networkTrajectory hx i hs (hh_diff s hs)
            (hLf_diff s hs) (hLg_diff s hs) (hη_diff (h_i (x s i)))
            ((hu_dyn.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs)),
          by linarith [hpsi2_ge s hs]⟩
  have hh_cont : ContinuousOn (fun s ↦ h_i (x s i)) (Ici 0) := fun s hs ↦
    (hx.hasDerivWithinAt_nodeHdot i hs (hh_diff s hs)).continuousWithinAt
  have hh_nonneg : ∀ t, 0 ≤ t → 0 ≤ h_i (x t i) :=
    nonneg_of_hasDerivWithinAt_ge_neg_local_linear hδ hh_cont hinit0 hη_lin
      fun s hs _ ↦
        ⟨nodeHdot net i h_i (oneHopProj net.graph N i (x s)) (u s i),
          (hx.hasDerivWithinAt_nodeHdot i hs (hh_diff s hs)).mono (Ici_subset_Ici.mpr hs),
          by
            have h1 := hpsi1_nonneg s hs
            rw [ccbfPsi1_def] at h1
            have heq : (oneHopProj net.graph N i (x s)).fst = x s i := rfl
            rw [heq] at h1
            linarith⟩
  intro t ht
  refine ⟨hpsi1_nonneg t ht, hh_nonneg t ht, ?_, u t i, hu_mem t ht, hpsi1_nonneg t ht⟩
  simpa [mem_ccbfSet1_iff] using hh_nonneg t ht

/-- **CCBF Forward Invariance**: for $C^1$ node drift `net.drift i` and actuation
`net.actuation i`, $C^2$ barrier `h_i`, differentiable class-$\mathcal{K}$ gain `η_i`, and locally
Lipschitz class-$\mathcal{K}$ gain `κ_i`, any admissible network trajectory `(x, u)` on `[0, ∞)`
whose control `u s i ∈ U_i` solves $\dot{u}_i = d_i(u_i)$, satisfies `0 ≤ ccbfPsi2` on `[0, ∞)`,
and starts with `0 ≤ h_i (x 0 i)` and `0 ≤ ccbfPsi1 ... (u 0 i)` remains in
`ccbfSet1 net i h_i ∩ ccbfSet2 net i h_i η_i U_i` with `0 ≤ ccbfPsi1` and `0 ≤ h_i (x t i)` for
all `t ≥ 0`. -/
theorem ccbf_forward_invariant
    {net : ControlAffineNetwork n N M} {x : ℝ → NetState N} {u : ℝ → NetControl M}
    (hx : IsNetworkTrajectoryOn net (Ici 0) x u) (i : Fin n)
    {h_i : NodeState N i → ℝ} {U_i : Set (NodeControl M i)}
    {d_i : NodeControl M i → NodeControl M i} {η_i κ_i : ℝ → ℝ}
    (hf_reg : ContDiff ℝ 1 (net.drift i))
    (hg_reg : ContDiff ℝ 1 (net.actuation i))
    (hh_reg : ContDiff ℝ 2 h_i)
    (hη_classK : ODE.IsClassK η_i)
    (hη_diff : Differentiable ℝ η_i)
    (hκ_classK : ODE.IsClassK κ_i)
    (hκ_lip : LocallyLipschitz κ_i)
    (hu_mem : ∀ s, 0 ≤ s → u s i ∈ U_i)
    (hu_dyn : ODE.IsGlobalForwardODESol d_i U_i (u 0 i) (fun s ↦ u s i))
    (hpsi2_ge : ∀ s, 0 ≤ s →
      0 ≤ ccbfPsi2 net i h_i d_i η_i κ_i (twoHopProj net.graph N i (x s)) (u s i)
        (inNeighborControlProj net.graph M i (u s)))
    (hinit0 : 0 ≤ h_i (x 0 i))
    (hinit1 : 0 ≤ ccbfPsi1 net i h_i η_i (oneHopProj net.graph N i (x 0)) (u 0 i)) :
    ∀ t, 0 ≤ t →
      0 ≤ ccbfPsi1 net i h_i η_i (oneHopProj net.graph N i (x t)) (u t i) ∧
      0 ≤ h_i (x t i) ∧
      oneHopProj net.graph N i (x t) ∈ ccbfSet1 net i h_i ∩ ccbfSet2 net i h_i η_i U_i := by
  have hd_η : HasDerivAt η_i (deriv η_i 0) 0 := (hη_diff 0).hasDerivAt
  obtain ⟨δ_η, hδ_η, hball_η⟩ := Metric.mem_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO.mp hd_η).bound (zero_lt_one : (0 : ℝ) < 1))
  obtain ⟨δ_κ, L_κ, hδ_κ, hκ_bd⟩ :=
    exists_pos_local_linear_bound_of_locallyLipschitz hκ_lip hκ_classK.map_zero
  let δ := min δ_η δ_κ
  have hδ : 0 < δ := lt_min hδ_η hδ_κ
  have hη_bd : ∀ r ∈ Ioo (-δ) 0, η_i r ≤ (|deriv η_i 0| + 1) * (-r) := fun r hr ↦ by
    have hr_abs : |r| < δ_η :=
      abs_lt.mpr ⟨by linarith [hr.1, min_le_left δ_η δ_κ], hr.2.trans hδ_η⟩
    have hmz : ‖η_i r - η_i 0 - (r - 0) • deriv η_i 0‖ ≤ 1 * ‖r - 0‖ :=
      hball_η (by simpa [Metric.mem_ball, Real.dist_eq] using hr_abs)
    rw [sub_zero, hη_classK.map_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      one_mul] at hmz
    have h1 : |η_i r| ≤ (|deriv η_i 0| + 1) * |r| := by
      calc |η_i r| ≤ |η_i r - r * deriv η_i 0| + |r * deriv η_i 0| := by
              simpa [sub_add_cancel] using abs_add_le (η_i r - r * deriv η_i 0) (r * deriv η_i 0)
        _ ≤ |r| + |r| * |deriv η_i 0| := by rw [abs_mul]; linarith
        _ = (|deriv η_i 0| + 1) * |r| := by ring
    rw [abs_of_neg hr.2] at h1
    exact (le_abs_self (η_i r)).trans h1
  exact ccbf_forward_invariant_along hx i hδ hη_bd
    (fun r hr ↦ hκ_bd r ⟨by linarith [hr.1, min_le_right δ_η δ_κ], hr.2⟩)
    (fun s _ ↦ (hh_reg.differentiable (by norm_num)) (x s i))
    (fun s _ ↦ ((contDiff_nodeLfH hf_reg hh_reg).differentiable (by norm_num)) _)
    (fun s _ ↦ ((contDiff_nodeLgH hg_reg hh_reg).differentiable (by norm_num)) _)
    hη_diff hu_mem hu_dyn hpsi2_ge hinit0 hinit1

/-- **Initialization sharpness witness for CCBF forward invariance**: a smooth 1-node integrator
$\dot{x} = u$ with compact convex input constraint $\mathcal{U}_0 = [-2, 2]$, linear input
dynamics $\dot{u} = d(u) = 2(1 - u)$, barrier $h(x) = x$, and $\eta(r) = \kappa(r) = r$ is a
valid $C^\infty$ CCBF (`IsCCBF`), starts at $x(0) = 0 \in \mathcal{C}_0^1 \cap \mathcal{C}_0^2$,
and satisfies $\dot{x} = u \in \mathcal{U}_0$, $\dot{u} = d(u)$, and $\psi_0^2 \ge 0$ for ALL
$t \ge 0$, yet exits $\mathcal{C}_0^1 = [0, \infty)$ at $t = 1/2$ because $\psi_0^1(x(0), u(0))
= -1 < 0$. This shows that forward invariance requires initial alignment
$\psi_i^1(\mathbf{x}_i(0), u_i(0)) \ge 0$. -/
theorem ccbf_init_psi1_counterexample :
    ∃ (net : ControlAffineNetwork 1 (fun _ ↦ 1) (fun _ ↦ 1))
      (h : NodeState (fun _ : Fin 1 ↦ 1) 0 → ℝ)
      (U : ∀ k : Fin 1, Set (NodeControl (fun _ : Fin 1 ↦ 1) k))
      (d : NodeControl (fun _ : Fin 1 ↦ 1) 0 → NodeControl (fun _ : Fin 1 ↦ 1) 0)
      (η κ : ℝ → ℝ)
      (x : ℝ → NetState (fun _ : Fin 1 ↦ 1)) (u : ℝ → NetControl (fun _ : Fin 1 ↦ 1)),
      IsCCBF net 0 h U d η κ ∧
      oneHopProj net.graph (fun _ ↦ 1) 0 (x 0) ∈
        ccbfSet1 net 0 h ∩ ccbfSet2 net 0 h η (U 0) ∧
      IsNetworkTrajectoryOn net (Ici 0) x u ∧
      (∀ s, 0 ≤ s → u s 0 ∈ U 0) ∧
      (∀ s, 0 ≤ s → HasDerivWithinAt (fun τ ↦ u τ 0) (d (u s 0)) (Ici s) s) ∧
      (∀ s, 0 ≤ s →
        0 ≤ ccbfPsi2 net 0 h d η κ (twoHopProj net.graph (fun _ ↦ 1) 0 (x s)) (u s 0)
          (inNeighborControlProj net.graph (fun _ ↦ 1) 0 (u s))) ∧
      x (1 / 2) ∉ {z | oneHopProj net.graph (fun _ ↦ 1) 0 z ∈ ccbfSet1 net 0 h} := by
  let G : Digraph (Fin 1) := { Adj := fun _ _ ↦ False }
  let N : Fin 1 → ℕ := fun _ ↦ 1
  let M : Fin 1 → ℕ := fun _ ↦ 1
  let U : ∀ k : Fin 1, Set (NodeControl M k) := fun _ ↦ {w | w 0 ∈ Icc (-2 : ℝ) 2}
  let net : ControlAffineNetwork 1 N M :=
    { graph := G
      drift := fun _ _ ↦ 0
      actuation := fun _ _ ↦ ContinuousLinearMap.id ℝ _
      controlSet := U }
  let h : NodeState N 0 → ℝ := fun z ↦ z 0
  let d : NodeControl M 0 → NodeControl M 0 := fun w ↦ (2 : ℝ) • (WithLp.toLp 2 (fun _ ↦ 1) - w)
  let η : ℝ → ℝ := id
  let κ : ℝ → ℝ := id
  let x : ℝ → NetState N := fun t ↦
    WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ t + Real.exp (-2 * t) - 1))
  let u : ℝ → NetControl M := fun t ↦
    WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1 - 2 * Real.exp (-2 * t)))
  let e0 : NodeState N 0 →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1)).toContinuousLinearMap
  have hh_eq : h = e0 := by ext z; rfl
  have hh_diff : ∀ z, HasFDerivAt h e0 z := fun z ↦ by
    rw [hh_eq]; exact e0.hasFDerivAt
  have hLf0 : ∀ x_oh, nodeLfH net 0 h x_oh = 0 := fun x_oh ↦ by
    simp [nodeLfH_def, net]
  have hLg0 : ∀ x_i, nodeLgH net 0 h x_i = WithLp.toLp 2 (fun _ ↦ 1) := fun x_i ↦ by
    apply PiLp.ext; intro idx
    fin_cases idx
    have hinner := inner_nodeLgH net 0 h x_i (WithLp.toLp 2 (fun _ ↦ 1))
    rw [(hh_diff x_i).fderiv] at hinner
    have h1 : ⟪nodeLgH net 0 h x_i, WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))⟫_ℝ =
        nodeLgH net 0 h x_i 0 := by
      rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]
      simp
    have h2 : e0 (net.actuation 0 x_i (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))) = 1 := by
      simp [e0, net]
    change (nodeLgH net 0 h x_i) 0 = 1
    linarith
  have hccbf : IsCCBF net 0 h U d η κ := by
    refine ⟨?_, ?_, ODE.isClassK_id, differentiable_id, ODE.isClassK_id, fun x_th hx_th ↦ ?_⟩
    · have hlip : LipschitzWith 2 d := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro w₁ w₂
        have hsub : d w₁ - d w₂ = (-2 : ℝ) • (w₁ - w₂) := by
          simp only [d]; ext j; simp; ring
        rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonpos (by norm_num)]
        norm_num
      exact hlip.locallyLipschitz
    · rw [hh_eq]; exact e0.contDiff
    · refine ⟨WithLp.toLp 2 (fun _ ↦ 1), by simp only [U, mem_Icc]; norm_num,
        WithLp.toLp 2 (fun j : inNeighbors net.graph 0 ↦ WithLp.toLp 2 (fun _ ↦ (0 : ℝ))),
        fun j ↦ by simp only [U, mem_Icc]; norm_num, ?_⟩
      have h0 : 0 ≤ h (twoHopToOneHop net.graph N 0 x_th).fst := hx_th.1
      have hLfiSq : nodeLfiSqH net 0 h (twoHopToOneHop net.graph N 0 x_th) = 0 := by
        have hconst : nodeLfH net 0 h = fun _ ↦ 0 := funext hLf0
        simp [nodeLfiSqH, nodeDxiLfH, hconst]
      have hLgiSq : nodeLgiSqHQuad net 0 h (twoHopToOneHop net.graph N 0 x_th).fst
          (WithLp.toLp 2 (fun _ ↦ 1)) = 0 := by
        have hconst : nodeLgH net 0 h = fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1) := funext hLg0
        simp [nodeLgiSqHQuad, hconst]
      have hLfiLgi : nodeLfiLgiH net 0 h (twoHopToOneHop net.graph N 0 x_th) = 0 := by
        have hconst : nodeLgH net 0 h = fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1) := funext hLg0
        simp [nodeLfiLgiH, hconst]
      have hLgiLfi : nodeLgiLfiH net 0 h (twoHopToOneHop net.graph N 0 x_th) = 0 := by
        have hconst : nodeLfH net 0 h = fun _ ↦ 0 := funext hLf0
        simp [nodeLgiLfiH, nodeDxiLfH, hconst]
      have hnb_empty : IsEmpty (inNeighbors net.graph 0) :=
        ⟨fun j ↦ (mem_inNeighbors_iff.mp j.2).2⟩
      have hpsi1_val : ccbfPsi1 net 0 h η (twoHopToOneHop net.graph N 0 x_th)
          (WithLp.toLp 2 (fun _ ↦ 1)) = 1 + h (twoHopToOneHop net.graph N 0 x_th).fst := by
        rw [ccbfPsi1_def, nodeHdot_def, hLf0, hLg0, PiLp.inner_apply, Finset.univ_unique,
          Finset.sum_singleton]
        simp [η]
      have hdot_val : nodeHdot net 0 h (twoHopToOneHop net.graph N 0 x_th)
          (WithLp.toLp 2 (fun _ ↦ 1)) = 1 := by
        rw [nodeHdot_def, hLf0, hLg0, PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]
        simp
      have hd_zero : d (WithLp.toLp 2 (fun _ ↦ 1)) = 0 := by
        simp [d]
      rw [ccbfPsi2_eq_grouped, ccbfSelfCapability,
        Finset.sum_eq_zero (fun j _ ↦ (hnb_empty.false j).elim),
        Finset.sum_eq_zero (fun j _ ↦ (hnb_empty.false j).elim), hLfiSq, hLgiSq, hLfiLgi,
        hLgiLfi, hd_zero, hdot_val, hpsi1_val]
      simp [η, κ]
      have h0' : 0 ≤ h (WithLp.fst (WithLp.fst x_th)) := h0
      linarith
  refine ⟨net, h, U, d, η, κ, x, u, hccbf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [h, x], WithLp.toLp 2 (fun _ ↦ 0), ?_, ?_⟩
    · simp only [U, mem_Icc]; change -2 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 2; norm_num
    · rw [ccbfPsi1_def, nodeHdot_def, hLf0, hLg0, PiLp.inner_apply, Finset.univ_unique,
        Finset.sum_singleton]
      simp [h, x, η]
  · intro s hs
    have hs0 : 0 ≤ s := hs
    refine ⟨fun idx ↦ ?_, (hasDerivWithinAt_netState_iff).mpr fun idx ↦ ?_⟩
    · fin_cases idx
      simp only [net, U, mem_Icc, u]
      have hle : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hpos : 0 < Real.exp (-2 * s) := Real.exp_pos _
      change -2 ≤ 1 - 2 * Real.exp (-2 * s) ∧ 1 - 2 * Real.exp (-2 * s) ≤ 2
      constructor <;> linarith
    · fin_cases idx
      have hcoord : HasDerivAt (fun τ : ℝ ↦ τ + Real.exp (-2 * τ) - 1)
          (1 - 2 * Real.exp (-2 * s)) s := by
        have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-2 * τ)) (-2 * Real.exp (-2 * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2)).exp
        exact (((hasDerivAt_id s).add hexp).sub_const 1).congr_deriv (by ring)
      let c0 : NodeState N 0 := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
      have hvec : HasDerivAt (fun τ : ℝ ↦ x τ 0)
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 - 2 * Real.exp (-2 * s))) s := by
        have hmul : HasDerivAt (fun τ : ℝ ↦ (τ + Real.exp (-2 * τ) - 1) • c0)
            ((1 - 2 * Real.exp (-2 * s)) • c0) s := hcoord.smul_const c0
        have heq1 : (fun τ : ℝ ↦ (τ + Real.exp (-2 * τ) - 1) • c0) = fun τ ↦ x τ 0 := by
          funext τ; ext idx0; fin_cases idx0; simp [x, c0]
        have heq2 : ((1 - 2 * Real.exp (-2 * s)) • c0) =
            WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 - 2 * Real.exp (-2 * s)) := by
          ext idx0; fin_cases idx0; simp [c0]
        rwa [heq1, heq2] at hmul
      refine hvec.hasDerivWithinAt.congr_deriv ?_
      ext idx0
      fin_cases idx0
      change 1 - 2 * Real.exp (-2 * s) = (netVectorField net (x s) (u s) 0) 0
      simp [netVectorField_apply, nodeVectorField_def, net, u]
  · intro s hs
    simp only [U, mem_Icc]
    have hexp_le : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hexp_pos : 0 < Real.exp (-2 * s) := Real.exp_pos _
    change -2 ≤ 1 - 2 * Real.exp (-2 * s) ∧ 1 - 2 * Real.exp (-2 * s) ≤ 2
    constructor <;> linarith
  · intro s _
    have hcoord : HasDerivAt (fun τ : ℝ ↦ 1 - 2 * Real.exp (-2 * τ))
        (4 * Real.exp (-2 * s)) s := by
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-2 * τ)) (-2 * Real.exp (-2 * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-2)).exp
      exact ((hexp.const_mul 2).const_sub 1).congr_deriv (by ring)
    let c0 : NodeControl M 0 := WithLp.toLp 2 (fun _ : Fin 1 ↦ 1)
    have hvec : HasDerivAt (fun τ : ℝ ↦ u τ 0)
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ 4 * Real.exp (-2 * s))) s := by
      have hmul : HasDerivAt (fun τ : ℝ ↦ (1 - 2 * Real.exp (-2 * τ)) • c0)
          ((4 * Real.exp (-2 * s)) • c0) s := hcoord.smul_const c0
      have heq1 : (fun τ : ℝ ↦ (1 - 2 * Real.exp (-2 * τ)) • c0) = fun τ ↦ u τ 0 := by
        funext τ; ext idx0; fin_cases idx0; simp [u, c0]
      have heq2 : ((4 * Real.exp (-2 * s)) • c0) =
          WithLp.toLp 2 (fun _ : Fin 1 ↦ 4 * Real.exp (-2 * s)) := by
        ext idx0; fin_cases idx0; simp [c0]
      rwa [heq1, heq2] at hmul
    refine hvec.hasDerivWithinAt.congr_deriv ?_
    ext idx0
    fin_cases idx0
    simp [d, u]
    ring
  · intro s hs
    have hnb_empty : IsEmpty (inNeighbors net.graph 0) :=
      ⟨fun j ↦ (mem_inNeighbors_iff.mp j.2).2⟩
    have hLfiSq :
        nodeLfiSqH net 0 h (twoHopToOneHop net.graph N 0 (twoHopProj net.graph N 0 (x s))) =
        0 := by
      have hconst : nodeLfH net 0 h = fun _ ↦ 0 := funext hLf0
      simp [nodeLfiSqH, nodeDxiLfH, hconst]
    have hLgiSq : nodeLgiSqHQuad net 0 h
        (twoHopToOneHop net.graph N 0 (twoHopProj net.graph N 0 (x s))).fst (u s 0) = 0 := by
      have hconst : (nodeLgH net 0 h) = fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1) := funext hLg0
      simp [nodeLgiSqHQuad, hconst]
    have hLfiLgi : nodeLfiLgiH net 0 h
        (twoHopToOneHop net.graph N 0 (twoHopProj net.graph N 0 (x s))) = 0 := by
      have hconst : (nodeLgH net 0 h) = fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1) := funext hLg0
      simp [nodeLfiLgiH, hconst]
    have hLgiLfi : nodeLgiLfiH net 0 h
        (twoHopToOneHop net.graph N 0 (twoHopProj net.graph N 0 (x s))) = 0 := by
      have hconst : (nodeLfH net 0 h) = fun _ ↦ 0 := funext hLf0
      simp [nodeLgiLfiH, nodeDxiLfH, hconst]
    have hd_inner :
        ⟪nodeLgH net 0 h (twoHopToOneHop net.graph N 0 (twoHopProj net.graph N 0 (x s))).fst,
          d (u s 0)⟫_ℝ = 4 * Real.exp (-2 * s) := by
      rw [hLg0, PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]
      simp [d, u]; ring
    have hdot_val : nodeHdot net 0 h
        (twoHopToOneHop net.graph N 0 (twoHopProj net.graph N 0 (x s))) (u s 0) =
        1 - 2 * Real.exp (-2 * s) := by
      rw [nodeHdot_def, hLf0, hLg0, PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]
      simp [u]
    have hpsi1_val : ccbfPsi1 net 0 h η
        (twoHopToOneHop net.graph N 0 (twoHopProj net.graph N 0 (x s))) (u s 0) =
        s - Real.exp (-2 * s) := by
      rw [ccbfPsi1_def, hdot_val]
      simp [η, h, x]
      ring
    rw [ccbfPsi2_eq_grouped, ccbfSelfCapability,
      Finset.sum_eq_zero (fun j _ ↦ (hnb_empty.false j).elim),
      Finset.sum_eq_zero (fun j _ ↦ (hnb_empty.false j).elim),
      hLfiSq, hLgiSq, hLfiLgi, hLgiLfi, hd_inner, hdot_val, hpsi1_val]
    have hderiv_id : deriv η (h (WithLp.fst (twoHopToOneHop net.graph N 0
        (twoHopProj net.graph N 0 (x s))))) = 1 := by simp [η]
    rw [hderiv_id]
    simp only [κ, id_eq, zero_add, inner_zero_left]
    have hpos_e : 0 < Real.exp (-2 * s) := Real.exp_pos _
    have hs0 : 0 ≤ s := hs
    linarith
  · intro hmem
    have hval : 0 ≤ (1 / 2 : ℝ) + Real.exp (-2 * (1 / 2 : ℝ)) - 1 := by
      simpa [mem_ccbfSet1_iff, h, x] using hmem
    have hexp_lt : Real.exp (-1 : ℝ) < 1 / 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
      have hprod : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith
    have hneg_val : -2 * (1 / 2 : ℝ) = -1 := by norm_num
    rw [hneg_val] at hval
    linarith

end CCBF

end Papers.arxiv_2310_03289
