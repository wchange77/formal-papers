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

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Optimization.FeedbackLinearization.Basic
public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Networked Dynamic Systems, Neighborhoods, and Viability Domains

Formalization of Section 2 of Brooks A. Butler and Philip E. Paré,
*"Collaborative Safety-Critical Control for Dynamically Coupled Networked Systems"*
(`arXiv:2310.03289v1`), constructed over genuine Euclidean and Hilbert $L^2$ carriers under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **State and control spaces (`NodeState`, `NodeControl`, `NetState`, `NetControl`)**:
   per-node Euclidean spaces $\mathbb{R}^{N_i}$ and $\mathbb{R}^{M_i}$ and $L^2$-direct-sum
   network spaces, with continuous linear projections, single-node embeddings, coordinate updates,
   inner-product/norm-squared decompositions, and Fréchet/time derivative bridges.
2. **Network graph and neighborhoods (`inNeighbors`, `outNeighbors`, `allNeighbors`)**:
   directed neighborhoods $\mathcal{N}_i^+$, $\mathcal{N}_i^-$, and $\mathcal{N}_i$ on a digraph
   `G : Digraph (Fin n)`, self-exclusion, reciprocity duality, and edge-sum exchange.
3. **1-hop and 2-hop neighborhood carriers (`InNeighborState`, `OneHopState`, `TwoHopState`)**:
   Hilbert $L^2$ neighborhood state and control spaces with canonical continuous linear projections
   `inNeighborStateProj`, `oneHopProj`, `twoHopProj`, `twoHopToOneHop`, and
   `twoHopToNeighborOneHop`.
4. **Networked control-affine dynamics (`ControlAffineNetwork`, `netDrift`, `netActuation`,
   `netVectorField`)**: local and full-network control-affine ODEs, local Lipschitz propagation,
   and Lie-derivative / Riesz-dual bridges to `Dynamics.lieDeriv`.
5. **Safe sets, trajectories, and viability domains (`nodeSafeSet`, `networkSafeSet`,
   `IsNodeViabilityDomain`, `IsNetworkViabilityDomain`)**: trajectory projection equivalences,
   union closure, closed-loop bridges to `ODE.IsGlobalForwardODESol` / `ODE.IsForwardInvariantOn`,
   and a concrete coupled 2-node benchmark witness.

## Main declarations

* `NodeState`, `NodeControl`, `NetState`, `NetControl`, `nodeStateProj`, `nodeStateSingle`,
  `nodeControlProj`, `nodeControlSingle`, `updateNetState`, `updateNetControl`.
* `inNeighbors`, `outNeighbors`, `allNeighbors`, `mem_inNeighbors_iff_mem_outNeighbors`,
  `sum_inNeighbors_eq_sum_outNeighbors`.
* `InNeighborState`, `InNeighborControl`, `OneHopState`, `TwoHopNeighborStates`, `TwoHopState`,
  `inNeighborStateProj`, `inNeighborControlProj`, `oneHopProj`, `twoHopProj`, `twoHopToOneHop`,
  `twoHopToNeighborOneHop`.
* `ControlAffineNetwork`, `IsLocallyLipschitzNetwork`, `nodeVectorField`, `netDrift`,
  `netActuation`, `netVectorField`, `netControlSet`.
* `lieDerivMap`, `lieDerivVec`, `inner_lieDerivVec`.
* `nodeSafeSet`, `networkSafeSet`, `IsNetworkTrajectoryOn`, `IsNodeTrajectoryOn`,
  `IsNodeViabilityDomain`, `IsNetworkViabilityDomain`.
* `witnessGraph`, `witnessNet`, `witnessBarriers`, `witnessNetwork_isViabilityDomain`.

## Source correspondence

* `main.tex`:
  - `\label{sec:sub:networked_model}` (`lines 202–220`): `inNeighbors`, `outNeighbors`,
    `allNeighbors`, `NodeState`, `NodeControl`, `NetState`, `NetControl`, `InNeighborState`,
    `OneHopState`, `TwoHopState`.
  - `\label{eq:sys_dyn_net}` (`line 218`): `ControlAffineNetwork`, `nodeVectorField`,
    `IsLocallyLipschitzNetwork`.
  - `\label{sec:sub:safety_def}`,
    `\label{eq:safe_set_net_fullstate}` (`lines 222–236`): `nodeSafeSet`, `networkSafeSet`.
  - Definition 1 (`lines 240–243`): `IsNodeViabilityDomain`.
  - `\label{eq:full_sys_dyn_net}` (`lines 246–253`): `netDrift`, `netActuation`, `netVectorField`,
    `netControlSet`.
  - Definition 2 (`lines 254–256`): `IsNetworkViabilityDomain`.
  - `\label{sec:problem_statement}` (`lines 261–265`): `closedLoopNetField` and forward
    invariance bridges.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2310_03289

/-! ## 1. State and Control Spaces -/

section Spaces

/-- State space $\mathbb{R}^{N_i}$ for node `i : Fin n`. -/
abbrev NodeState {n : ℕ} (N : Fin n → ℕ) (i : Fin n) : Type :=
  EuclideanSpace ℝ (Fin (N i))

/-- Control space $\mathbb{R}^{M_i}$ for node `i : Fin n`. -/
abbrev NodeControl {n : ℕ} (M : Fin n → ℕ) (i : Fin n) : Type :=
  EuclideanSpace ℝ (Fin (M i))

/-- Full network state space $\mathbb{R}^N = \bigoplus_{i=1}^n \mathbb{R}^{N_i}$ with $L^2$
inner product. -/
abbrev NetState {n : ℕ} (N : Fin n → ℕ) : Type :=
  PiLp 2 (fun i : Fin n ↦ NodeState N i)

/-- Full network control space $\mathbb{R}^M = \bigoplus_{i=1}^n \mathbb{R}^{M_i}$ with $L^2$
inner product. -/
abbrev NetControl {n : ℕ} (M : Fin n → ℕ) : Type :=
  PiLp 2 (fun i : Fin n ↦ NodeControl M i)

/-- Bundle a family of continuous linear maps `f i : E →L[ℝ] β i` into `E →L[ℝ] PiLp 2 β`. -/
noncomputable def piLpMkCLM {E : Type*} {ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace ℝ (β i)]
    (f : ∀ i : ι, E →L[ℝ] β i) : E →L[ℝ] PiLp 2 β :=
  (PiLp.continuousLinearEquiv 2 ℝ β).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi f)

/-- Coordinate evaluation of `piLpMkCLM`. -/
@[simp]
theorem piLpMkCLM_apply {E : Type*} {ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace ℝ (β i)]
    (f : ∀ i : ι, E →L[ℝ] β i) (x : E) (i : ι) :
    piLpMkCLM f x i = f i x := by
  simp [piLpMkCLM]

/-- Embed a single coordinate into `PiLp 2 β` as a continuous linear map. -/
noncomputable def piLpSingleCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace ℝ (β i)]
    (i : ι) : β i →L[ℝ] PiLp 2 β :=
  LinearMap.mkContinuous
    ({ toFun := PiLp.single 2 i
       map_add' := fun a b ↦ by
         ext k; by_cases h : k = i
         · subst h; simp
         · simp [h]
       map_smul' := fun c a ↦ by
         ext k; by_cases h : k = i
         · subst h; simp
         · simp [h] } : β i →ₗ[ℝ] PiLp 2 β)
    1 (fun a ↦ by rw [one_mul]; exact (PiLp.norm_single 2 β i a).le)

@[simp]
theorem piLpSingleCLM_apply_same {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace ℝ (β i)]
    (i : ι) (a : β i) : piLpSingleCLM β i a i = a := by
  dsimp [piLpSingleCLM]; exact PiLp.single_eq_same 2 i a

@[simp]
theorem piLpSingleCLM_apply_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, NormedAddCommGroup (β i)] [∀ i, NormedSpace ℝ (β i)]
    {i j : ι} (hij : j ≠ i) (a : β i) : piLpSingleCLM β i a j = 0 := by
  dsimp [piLpSingleCLM]; exact PiLp.single_eq_of_ne 2 hij a

/-- Continuous linear projection from the full network state to node `i`'s state. -/
noncomputable def nodeStateProj {n : ℕ} (N : Fin n → ℕ) (i : Fin n) :
    NetState N →L[ℝ] NodeState N i :=
  PiLp.proj 2 (fun k ↦ NodeState N k) i

theorem nodeStateProj_def {n : ℕ} (N : Fin n → ℕ) (i : Fin n) :
    nodeStateProj N i = PiLp.proj 2 (fun k ↦ NodeState N k) i := rfl

@[simp, grind =]
theorem nodeStateProj_apply {n : ℕ} (N : Fin n → ℕ) (i : Fin n) (x : NetState N) :
    nodeStateProj N i x = x i := rfl

/-- Fréchet derivative of the `i`-th node state coordinate projection is `nodeStateProj N i`. -/
theorem hasFDerivAt_nodeStateProj {n : ℕ} (N : Fin n → ℕ) (i : Fin n) (x : NetState N) :
    HasFDerivAt (fun z : NetState N ↦ z i) (nodeStateProj N i) x :=
  (nodeStateProj N i).hasFDerivAt

/-- Continuous linear embedding of node `i`'s state into the full network state. -/
noncomputable def nodeStateSingle {n : ℕ} (N : Fin n → ℕ) (i : Fin n) :
    NodeState N i →L[ℝ] NetState N :=
  piLpSingleCLM (fun k ↦ NodeState N k) i

theorem nodeStateSingle_def {n : ℕ} (N : Fin n → ℕ) (i : Fin n) (a : NodeState N i) :
    nodeStateSingle N i a = PiLp.single 2 i a := rfl

@[simp, grind =]
theorem nodeStateSingle_apply_same {n : ℕ} (N : Fin n → ℕ) (i : Fin n) (a : NodeState N i) :
    nodeStateSingle N i a i = a := by simp [nodeStateSingle]

@[simp]
theorem nodeStateSingle_apply_ne {n : ℕ} (N : Fin n → ℕ) {i j : Fin n} (hij : j ≠ i)
    (a : NodeState N i) : nodeStateSingle N i a j = 0 := by simp [nodeStateSingle, hij]

@[simp]
theorem nodeStateProj_comp_nodeStateSingle_same {n : ℕ} (N : Fin n → ℕ) (i : Fin n) :
    (nodeStateProj N i).comp (nodeStateSingle N i) = ContinuousLinearMap.id ℝ (NodeState N i) := by
  ext a; simp

@[simp]
theorem nodeStateProj_comp_nodeStateSingle_ne {n : ℕ} (N : Fin n → ℕ) {i j : Fin n}
    (hij : j ≠ i) : (nodeStateProj N j).comp (nodeStateSingle N i) = 0 := by
  ext a; simp [hij]

/-- Continuous linear projection from the full network control to node `i`'s control. -/
noncomputable def nodeControlProj {n : ℕ} (M : Fin n → ℕ) (i : Fin n) :
    NetControl M →L[ℝ] NodeControl M i :=
  PiLp.proj 2 (fun k ↦ NodeControl M k) i

theorem nodeControlProj_def {n : ℕ} (M : Fin n → ℕ) (i : Fin n) :
    nodeControlProj M i = PiLp.proj 2 (fun k ↦ NodeControl M k) i := rfl

@[simp, grind =]
theorem nodeControlProj_apply {n : ℕ} (M : Fin n → ℕ) (i : Fin n) (u : NetControl M) :
    nodeControlProj M i u = u i := rfl

/-- Fréchet derivative of the `i`-th node control coordinate projection is `nodeControlProj M i`. -/
theorem hasFDerivAt_nodeControlProj {n : ℕ} (M : Fin n → ℕ) (i : Fin n) (u : NetControl M) :
    HasFDerivAt (fun v : NetControl M ↦ v i) (nodeControlProj M i) u :=
  (nodeControlProj M i).hasFDerivAt

/-- Continuous linear embedding of node `i`'s control into the full network control. -/
noncomputable def nodeControlSingle {n : ℕ} (M : Fin n → ℕ) (i : Fin n) :
    NodeControl M i →L[ℝ] NetControl M :=
  piLpSingleCLM (fun k ↦ NodeControl M k) i

theorem nodeControlSingle_def {n : ℕ} (M : Fin n → ℕ) (i : Fin n) (a : NodeControl M i) :
    nodeControlSingle M i a = PiLp.single 2 i a := rfl

@[simp, grind =]
theorem nodeControlSingle_apply_same {n : ℕ} (M : Fin n → ℕ) (i : Fin n) (a : NodeControl M i) :
    nodeControlSingle M i a i = a := by simp [nodeControlSingle]

@[simp]
theorem nodeControlSingle_apply_ne {n : ℕ} (M : Fin n → ℕ) {i j : Fin n} (hij : j ≠ i)
    (a : NodeControl M i) : nodeControlSingle M i a j = 0 := by simp [nodeControlSingle, hij]

@[simp]
theorem nodeControlProj_comp_nodeControlSingle_same {n : ℕ} (M : Fin n → ℕ) (i : Fin n) :
    (nodeControlProj M i).comp (nodeControlSingle M i) =
      ContinuousLinearMap.id ℝ (NodeControl M i) := by
  ext a; simp

@[simp]
theorem nodeControlProj_comp_nodeControlSingle_ne {n : ℕ} (M : Fin n → ℕ) {i j : Fin n}
    (hij : j ≠ i) : (nodeControlProj M j).comp (nodeControlSingle M i) = 0 := by
  ext a; simp [hij]

/-- Update the `i`-th node state coordinate of `x : NetState N` to `xi`. -/
def updateNetState {n : ℕ} {N : Fin n → ℕ} (x : NetState N) (i : Fin n)
    (xi : NodeState N i) : NetState N :=
  WithLp.toLp 2 (Function.update x.ofLp i xi)

theorem updateNetState_def {n : ℕ} {N : Fin n → ℕ} (x : NetState N) (i : Fin n)
    (xi : NodeState N i) : updateNetState x i xi = WithLp.toLp 2 (Function.update x.ofLp i xi) :=
  rfl

@[simp, grind =]
theorem updateNetState_apply_same {n : ℕ} {N : Fin n → ℕ} (x : NetState N) (i : Fin n)
    (xi : NodeState N i) : updateNetState x i xi i = xi := by simp [updateNetState]

@[simp]
theorem updateNetState_apply_ne {n : ℕ} {N : Fin n → ℕ} (x : NetState N) {i j : Fin n}
    (hij : j ≠ i) (xi : NodeState N i) : updateNetState x i xi j = x j := by
  simp [updateNetState, hij]

@[simp]
theorem updateNetState_self {n : ℕ} {N : Fin n → ℕ} (x : NetState N) (i : Fin n) :
    updateNetState x i (x i) = x := by
  ext j; by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Additive decomposition of `updateNetState x i xi` via `nodeStateSingle N i`. -/
theorem updateNetState_eq_add_sub {n : ℕ} {N : Fin n → ℕ} (x : NetState N) (i : Fin n)
    (xi : NodeState N i) : updateNetState x i xi = x + nodeStateSingle N i (xi - x i) := by
  ext j; by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Fréchet derivative of `fun xi ↦ updateNetState x i xi` is `nodeStateSingle N i`. -/
theorem hasFDerivAt_updateNetState {n : ℕ} {N : Fin n → ℕ} (x : NetState N) (i : Fin n)
    (xi : NodeState N i) : HasFDerivAt (updateNetState x i) (nodeStateSingle N i) xi := by
  have hfn : updateNetState x i =
      fun z ↦ (x - nodeStateSingle N i (x i)) + nodeStateSingle N i z := by
    ext z k; by_cases h : k = i
    · subst h; simp
    · simp [h]
  rw [hfn]
  convert (hasFDerivAt_const (x - nodeStateSingle N i (x i)) xi).add
    (nodeStateSingle N i).hasFDerivAt using 1
  exact (zero_add _).symm

/-- Update the `i`-th node control coordinate of `u : NetControl M` to `ui`. -/
def updateNetControl {n : ℕ} {M : Fin n → ℕ} (u : NetControl M) (i : Fin n)
    (ui : NodeControl M i) : NetControl M :=
  WithLp.toLp 2 (Function.update u.ofLp i ui)

theorem updateNetControl_def {n : ℕ} {M : Fin n → ℕ} (u : NetControl M) (i : Fin n)
    (ui : NodeControl M i) :
    updateNetControl u i ui = WithLp.toLp 2 (Function.update u.ofLp i ui) := rfl

@[simp, grind =]
theorem updateNetControl_apply_same {n : ℕ} {M : Fin n → ℕ} (u : NetControl M) (i : Fin n)
    (ui : NodeControl M i) : updateNetControl u i ui i = ui := by simp [updateNetControl]

@[simp]
theorem updateNetControl_apply_ne {n : ℕ} {M : Fin n → ℕ} (u : NetControl M) {i j : Fin n}
    (hij : j ≠ i) (ui : NodeControl M i) : updateNetControl u i ui j = u j := by
  simp [updateNetControl, hij]

@[simp]
theorem updateNetControl_self {n : ℕ} {M : Fin n → ℕ} (u : NetControl M) (i : Fin n) :
    updateNetControl u i (u i) = u := by
  ext j; by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Additive decomposition of `updateNetControl u i ui` via `nodeControlSingle M i`. -/
theorem updateNetControl_eq_add_sub {n : ℕ} {M : Fin n → ℕ} (u : NetControl M) (i : Fin n)
    (ui : NodeControl M i) : updateNetControl u i ui = u + nodeControlSingle M i (ui - u i) := by
  ext j; by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Fréchet derivative of `fun ui ↦ updateNetControl u i ui` is `nodeControlSingle M i`. -/
theorem hasFDerivAt_updateNetControl {n : ℕ} {M : Fin n → ℕ} (u : NetControl M) (i : Fin n)
    (ui : NodeControl M i) :
    HasFDerivAt (updateNetControl u i) (nodeControlSingle M i) ui := by
  have hfn : updateNetControl u i =
      fun z ↦ (u - nodeControlSingle M i (u i)) + nodeControlSingle M i z := by
    ext z k; by_cases h : k = i
    · subst h; simp
    · simp [h]
  rw [hfn]
  convert (hasFDerivAt_const (u - nodeControlSingle M i (u i)) ui).add
    (nodeControlSingle M i).hasFDerivAt using 1
  exact (zero_add _).symm

/-- Inner product on `NetState N` decomposes as the sum of node inner products. -/
theorem inner_netState_eq {n : ℕ} {N : Fin n → ℕ} (x y : NetState N) :
    ⟪x, y⟫_ℝ = ∑ i : Fin n, ⟪x i, y i⟫_ℝ := PiLp.inner_apply x y

/-- Squared $L^2$ norm on `NetState N` decomposes as the sum of squared node norms. -/
theorem norm_sq_netState_eq {n : ℕ} {N : Fin n → ℕ} (x : NetState N) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ x

/-- Inner product on `NetControl M` decomposes as the sum of node control inner products. -/
theorem inner_netControl_eq {n : ℕ} {M : Fin n → ℕ} (u v : NetControl M) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, ⟪u i, v i⟫_ℝ := PiLp.inner_apply u v

/-- Squared $L^2$ norm on `NetControl M` decomposes as the sum of squared node control norms. -/
theorem norm_sq_netControl_eq {n : ℕ} {M : Fin n → ℕ} (u : NetControl M) :
    ‖u‖ ^ 2 = ∑ i : Fin n, ‖u i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ u

/-- A curve `x : ℝ → NetState N` has derivative `d` within `T` at `t` if and only if each
coordinate curve `fun s ↦ x s i` has derivative `d i` within `T` at `t`. -/
theorem hasDerivWithinAt_netState_iff {n : ℕ} {N : Fin n → ℕ} {x : ℝ → NetState N}
    {d : NetState N} {T : Set ℝ} {t : ℝ} :
    HasDerivWithinAt x d T t ↔
      ∀ i : Fin n, HasDerivWithinAt (fun s ↦ x s i) (d i) T t := by
  refine ⟨fun hx i ↦ ?_, fun hcoord ↦ ?_⟩
  · exact (nodeStateProj N i).hasFDerivAt.comp_hasDerivWithinAt t hx
  · let e := PiLp.continuousLinearEquiv 2 ℝ (fun i : Fin n ↦ NodeState N i)
    have hpi : HasDerivWithinAt (fun s ↦ e (x s)) (e d) T t := hasDerivWithinAt_pi.mpr hcoord
    exact (e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hpi).congr
      (fun s _ ↦ (e.symm_apply_apply (x s)).symm) (e.symm_apply_apply (x t)).symm

/-- A curve `x : ℝ → NetState N` has derivative `d` at `t` if and only if each coordinate curve
`fun s ↦ x s i` has derivative `d i` at `t`. -/
theorem hasDerivAt_netState_iff {n : ℕ} {N : Fin n → ℕ} {x : ℝ → NetState N}
    {d : NetState N} {t : ℝ} :
    HasDerivAt x d t ↔ ∀ i : Fin n, HasDerivAt (fun s ↦ x s i) (d i) t := by
  simp only [← hasDerivWithinAt_univ, hasDerivWithinAt_netState_iff]

end Spaces

/-! ## 2. Network Graph and Neighborhoods -/

section GraphNeighborhoods

/-- Incoming neighbors $\mathcal{N}_i^+ = \{j \in [n] \setminus \{i\} : (i, j) \in \mathcal{E}\}$
whose states enter node `i`'s dynamics. -/
noncomputable def inNeighbors {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j ↦ j ≠ i ∧ G.Adj i j

/-- Outgoing neighbors $\mathcal{N}_i^- = \{j \in [n] \setminus \{i\} : (j, i) \in \mathcal{E}\}$
whose dynamics depend on node `i`'s state and control. -/
noncomputable def outNeighbors {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j ↦ j ≠ i ∧ G.Adj j i

/-- Complete neighbor set $\mathcal{N}_i = \mathcal{N}_i^+ \cup \mathcal{N}_i^-$ of node `i`. -/
noncomputable def allNeighbors {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) : Finset (Fin n) := by
  classical exact inNeighbors G i ∪ outNeighbors G i

theorem inNeighbors_def {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) :
    inNeighbors G i = by classical exact Finset.univ.filter fun j ↦ j ≠ i ∧ G.Adj i j := rfl

theorem outNeighbors_def {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) :
    outNeighbors G i = by classical exact Finset.univ.filter fun j ↦ j ≠ i ∧ G.Adj j i := rfl

theorem allNeighbors_def {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) :
    allNeighbors G i = by classical exact inNeighbors G i ∪ outNeighbors G i := rfl

@[simp, grind =]
theorem mem_inNeighbors_iff {n : ℕ} {G : Digraph (Fin n)} {i j : Fin n} :
    j ∈ inNeighbors G i ↔ j ≠ i ∧ G.Adj i j := by
  classical simp [inNeighbors]

@[simp, grind =]
theorem mem_outNeighbors_iff {n : ℕ} {G : Digraph (Fin n)} {i j : Fin n} :
    j ∈ outNeighbors G i ↔ j ≠ i ∧ G.Adj j i := by
  classical simp [outNeighbors]

@[simp, grind =]
theorem mem_allNeighbors_iff {n : ℕ} {G : Digraph (Fin n)} {i j : Fin n} :
    j ∈ allNeighbors G i ↔ j ∈ inNeighbors G i ∨ j ∈ outNeighbors G i := by
  classical simp [allNeighbors]

/-- No node belongs to its own incoming-neighbor set `inNeighbors G i`. -/
theorem self_notMem_inNeighbors {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) :
    i ∉ inNeighbors G i := by simp

/-- No node belongs to its own outgoing-neighbor set `outNeighbors G i`. -/
theorem self_notMem_outNeighbors {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) :
    i ∉ outNeighbors G i := by simp

/-- No node belongs to its own combined neighbor set `allNeighbors G i`. -/
theorem self_notMem_allNeighbors {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) :
    i ∉ allNeighbors G i := by simp

/-- **Reciprocity duality**: `j ∈ inNeighbors G i` if and only if `i ∈ outNeighbors G j`. -/
theorem mem_inNeighbors_iff_mem_outNeighbors {n : ℕ} {G : Digraph (Fin n)} {i j : Fin n} :
    j ∈ inNeighbors G i ↔ i ∈ outNeighbors G j := by
  simp [ne_comm]

@[simp]
theorem inNeighbors_reverse {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) :
    inNeighbors G.reverse i = outNeighbors G i := by ext j; simp

@[simp]
theorem outNeighbors_reverse {n : ℕ} (G : Digraph (Fin n)) (i : Fin n) :
    outNeighbors G.reverse i = inNeighbors G i := by ext j; simp

/-- Fubini sum-exchange over directed edges: summing over `i` and `j ∈ inNeighbors G i` equals
summing over `j` and `k ∈ outNeighbors G j`. -/
theorem sum_inNeighbors_eq_sum_outNeighbors {n : ℕ} {α : Type*} [AddCommMonoid α]
    (G : Digraph (Fin n)) (φ : Fin n → Fin n → α) :
    ∑ i : Fin n, ∑ j ∈ inNeighbors G i, φ i j =
      ∑ j : Fin n, ∑ k ∈ outNeighbors G j, φ k j := by
  classical
  have h1 : ∀ i : Fin n, ∑ j ∈ inNeighbors G i, φ i j =
      ∑ j : Fin n, if j ∈ inNeighbors G i then φ i j else 0 := fun i ↦ by
    nth_rw 1 [← Finset.univ_inter (inNeighbors G i)]
    rw [Finset.sum_ite_mem]
  have h2 : ∀ j : Fin n, ∑ k ∈ outNeighbors G j, φ k j =
      ∑ k : Fin n, if k ∈ outNeighbors G j then φ k j else 0 := fun j ↦ by
    nth_rw 1 [← Finset.univ_inter (outNeighbors G j)]
    rw [Finset.sum_ite_mem]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ne_comm]

end GraphNeighborhoods

/-! ## 3. Neighborhood State and Control Carriers -/

section NeighborhoodSpaces

/-- Combined state space $x_{\mathcal{N}_i^+} \in \mathbb{R}^{N_i^+}$ of incoming neighbors of
node `i`. -/
abbrev InNeighborState {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) : Type :=
  PiLp 2 (fun j : inNeighbors G i ↦ NodeState N j.1)

/-- Combined control space $u_{\mathcal{N}_i^+} \in \mathbb{R}^{M_i^+}$ of incoming neighbors of
node `i`. -/
abbrev InNeighborControl {n : ℕ} (G : Digraph (Fin n)) (M : Fin n → ℕ) (i : Fin n) : Type :=
  PiLp 2 (fun j : inNeighbors G i ↦ NodeControl M j.1)

/-- 1-hop neighborhood state space $\mathbf{x}_i = (x_i, x_{\mathcal{N}_i^+})$ for node `i`. -/
abbrev OneHopState {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) : Type :=
  WithLp 2 (NodeState N i × InNeighborState G N i)

/-- Combined incoming-neighbor states $(x_{\mathcal{N}_j^+})_{j \in \mathcal{N}_i^+}$ entering
the 2-hop neighborhood of node `i`. -/
abbrev TwoHopNeighborStates {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) : Type :=
  PiLp 2 (fun j : inNeighbors G i ↦ InNeighborState G N j.1)

/-- 2-hop neighborhood state space
$\mathbf{x}_i^+ = (x_i, x_{\mathcal{N}_i^+}, (x_{\mathcal{N}_j^+})_{j \in \mathcal{N}_i^+})$
for node `i`. -/
abbrev TwoHopState {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) : Type :=
  WithLp 2 (OneHopState G N i × TwoHopNeighborStates G N i)

/-- Pack a node state `xi` and incoming-neighbor state `xnb` into `OneHopState G N i`. -/
noncomputable def oneHopPack {n : ℕ} {G : Digraph (Fin n)} {N : Fin n → ℕ} {i : Fin n}
    (xi : NodeState N i) (xnb : InNeighborState G N i) : OneHopState G N i :=
  WithLp.toLp 2 (xi, xnb)

theorem oneHopPack_def {n : ℕ} {G : Digraph (Fin n)} {N : Fin n → ℕ} {i : Fin n}
    (xi : NodeState N i) (xnb : InNeighborState G N i) :
    oneHopPack xi xnb = WithLp.toLp 2 (xi, xnb) := rfl

@[simp, grind =]
theorem oneHopPack_fst {n : ℕ} {G : Digraph (Fin n)} {N : Fin n → ℕ} {i : Fin n}
    (xi : NodeState N i) (xnb : InNeighborState G N i) : (oneHopPack xi xnb).fst = xi := rfl

@[simp, grind =]
theorem oneHopPack_snd {n : ℕ} {G : Digraph (Fin n)} {N : Fin n → ℕ} {i : Fin n}
    (xi : NodeState N i) (xnb : InNeighborState G N i) : (oneHopPack xi xnb).snd = xnb := rfl

/-- Extensionality for `OneHopState G N i`. -/
@[scoped ext]
theorem oneHopState_ext {n : ℕ} {G : Digraph (Fin n)} {N : Fin n → ℕ} {i : Fin n}
    {z₁ z₂ : OneHopState G N i} (h1 : z₁.fst = z₂.fst) (h2 : z₁.snd = z₂.snd) : z₁ = z₂ :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Continuous linear equivalence between `NodeState N i × InNeighborState G N i` and
`OneHopState G N i`. -/
noncomputable def oneHopPackL {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) :
    (NodeState N i × InNeighborState G N i) ≃L[ℝ] OneHopState G N i :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (NodeState N i) (InNeighborState G N i)).symm

@[simp]
theorem oneHopPackL_apply {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n)
    (p : NodeState N i × InNeighborState G N i) :
    oneHopPackL G N i p = oneHopPack p.1 p.2 := rfl

/-- Continuous linear projection from `OneHopState G N i` onto node `i`'s state. -/
noncomputable def oneHopFst {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) :
    OneHopState G N i →L[ℝ] NodeState N i :=
  WithLp.fstL 2 ℝ (NodeState N i) (InNeighborState G N i)

/-- Continuous linear projection from `OneHopState G N i` onto the incoming-neighbor state. -/
noncomputable def oneHopSnd {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) :
    OneHopState G N i →L[ℝ] InNeighborState G N i :=
  WithLp.sndL 2 ℝ (NodeState N i) (InNeighborState G N i)

@[simp, grind =]
theorem oneHopFst_apply {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n)
    (z : OneHopState G N i) : oneHopFst G N i z = z.fst := rfl

@[simp, grind =]
theorem oneHopSnd_apply {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n)
    (z : OneHopState G N i) : oneHopSnd G N i z = z.snd := rfl

/-- Continuous linear inclusion of `NodeState N i` into the first slot of `OneHopState G N i`. -/
noncomputable def oneHopInl {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) :
    NodeState N i →L[ℝ] OneHopState G N i :=
  (oneHopPackL G N i).toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (NodeState N i) (InNeighborState G N i))

/-- Continuous linear inclusion of `InNeighborState G N i` into the second slot of
`OneHopState G N i`. -/
noncomputable def oneHopInr {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) :
    InNeighborState G N i →L[ℝ] OneHopState G N i :=
  (oneHopPackL G N i).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (NodeState N i) (InNeighborState G N i))

@[simp, grind =]
theorem oneHopInl_apply {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n)
    (xi : NodeState N i) : oneHopInl G N i xi = oneHopPack xi 0 := rfl

@[simp, grind =]
theorem oneHopInr_apply {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n)
    (xnb : InNeighborState G N i) : oneHopInr G N i xnb = oneHopPack 0 xnb := rfl

/-- Fréchet derivative of `fun xi ↦ oneHopPack xi xnb` is `oneHopInl G N i`. -/
theorem hasFDerivAt_oneHopPack_left {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n)
    (xnb : InNeighborState G N i) (xi : NodeState N i) :
    HasFDerivAt (fun z ↦ oneHopPack z xnb) (oneHopInl G N i) xi := by
  have hfn : (fun z ↦ oneHopPack z xnb) =
      (oneHopInl G N i : NodeState N i → OneHopState G N i) + fun _ ↦ oneHopInr G N i xnb := by
    ext z <;> simp
  rw [hfn]
  simpa using (oneHopInl G N i).hasFDerivAt.add (hasFDerivAt_const (oneHopInr G N i xnb) xi)

/-- Fréchet derivative of `fun xnb ↦ oneHopPack xi xnb` is `oneHopInr G N i`. -/
theorem hasFDerivAt_oneHopPack_right {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n)
    (xi : NodeState N i) (xnb : InNeighborState G N i) :
    HasFDerivAt (fun z ↦ oneHopPack xi z) (oneHopInr G N i) xnb := by
  have hfn : (fun z ↦ oneHopPack xi z) =
      (fun _ ↦ oneHopInl G N i xi) + (oneHopInr G N i : _ → OneHopState G N i) := by
    ext z <;> simp
  rw [hfn]
  simpa using (hasFDerivAt_const (oneHopInl G N i xi) xnb).add (oneHopInr G N i).hasFDerivAt

/-- Coordinate projection from `InNeighborState G N i` to neighbor `j : inNeighbors G i`. -/
noncomputable def inNeighborStateCoordProj {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ)
    (i : Fin n) (j : inNeighbors G i) : InNeighborState G N i →L[ℝ] NodeState N j.1 :=
  PiLp.proj 2 (fun k : inNeighbors G i ↦ NodeState N k.1) j

@[simp, grind =]
theorem inNeighborStateCoordProj_apply {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ)
    (i : Fin n) (j : inNeighbors G i) (xnb : InNeighborState G N i) :
    inNeighborStateCoordProj G N i j xnb = xnb j := rfl

/-- Single-neighbor embedding from `NodeState N j.1` into `InNeighborState G N i`. -/
noncomputable def inNeighborStateSingle {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ)
    (i : Fin n) (j : inNeighbors G i) : NodeState N j.1 →L[ℝ] InNeighborState G N i :=
  piLpSingleCLM (fun k : inNeighbors G i ↦ NodeState N k.1) j

@[simp, grind =]
theorem inNeighborStateSingle_apply_same {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ)
    (i : Fin n) (j : inNeighbors G i) (a : NodeState N j.1) :
    inNeighborStateSingle G N i j a j = a := by simp [inNeighborStateSingle]

@[simp]
theorem inNeighborStateSingle_apply_ne {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ)
    (i : Fin n) {j k : inNeighbors G i} (hkj : k ≠ j) (a : NodeState N j.1) :
    inNeighborStateSingle G N i j a k = 0 := by simp [inNeighborStateSingle, hkj]

/-- Coordinate projection from `InNeighborControl G M i` to neighbor `j : inNeighbors G i`. -/
noncomputable def inNeighborControlCoordProj {n : ℕ} (G : Digraph (Fin n)) (M : Fin n → ℕ)
    (i : Fin n) (j : inNeighbors G i) : InNeighborControl G M i →L[ℝ] NodeControl M j.1 :=
  PiLp.proj 2 (fun k : inNeighbors G i ↦ NodeControl M k.1) j

@[simp, grind =]
theorem inNeighborControlCoordProj_apply {n : ℕ} (G : Digraph (Fin n)) (M : Fin n → ℕ)
    (i : Fin n) (j : inNeighbors G i) (unb : InNeighborControl G M i) :
    inNeighborControlCoordProj G M i j unb = unb j := rfl

/-- Single-neighbor embedding from `NodeControl M j.1` into `InNeighborControl G M i`. -/
noncomputable def inNeighborControlSingle {n : ℕ} (G : Digraph (Fin n)) (M : Fin n → ℕ)
    (i : Fin n) (j : inNeighbors G i) : NodeControl M j.1 →L[ℝ] InNeighborControl G M i :=
  piLpSingleCLM (fun k : inNeighbors G i ↦ NodeControl M k.1) j

@[simp, grind =]
theorem inNeighborControlSingle_apply_same {n : ℕ} (G : Digraph (Fin n)) (M : Fin n → ℕ)
    (i : Fin n) (j : inNeighbors G i) (a : NodeControl M j.1) :
    inNeighborControlSingle G M i j a j = a := by simp [inNeighborControlSingle]

@[simp]
theorem inNeighborControlSingle_apply_ne {n : ℕ} (G : Digraph (Fin n)) (M : Fin n → ℕ)
    (i : Fin n) {j k : inNeighbors G i} (hkj : k ≠ j) (a : NodeControl M j.1) :
    inNeighborControlSingle G M i j a k = 0 := by simp [inNeighborControlSingle, hkj]

/-- Continuous linear restriction from `NetState N` to `InNeighborState G N i`. -/
noncomputable def inNeighborStateProj {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ)
    (i : Fin n) : NetState N →L[ℝ] InNeighborState G N i :=
  piLpMkCLM fun j : inNeighbors G i ↦ nodeStateProj N j.1

@[simp, grind =]
theorem inNeighborStateProj_apply {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ)
    (i : Fin n) (x : NetState N) (j : inNeighbors G i) :
    inNeighborStateProj G N i x j = x j.1 := by simp [inNeighborStateProj]

/-- Continuous linear restriction from `NetControl M` to `InNeighborControl G M i`. -/
noncomputable def inNeighborControlProj {n : ℕ} (G : Digraph (Fin n)) (M : Fin n → ℕ)
    (i : Fin n) : NetControl M →L[ℝ] InNeighborControl G M i :=
  piLpMkCLM fun j : inNeighbors G i ↦ nodeControlProj M j.1

@[simp, grind =]
theorem inNeighborControlProj_apply {n : ℕ} (G : Digraph (Fin n)) (M : Fin n → ℕ)
    (i : Fin n) (u : NetControl M) (j : inNeighbors G i) :
    inNeighborControlProj G M i u j = u j.1 := by simp [inNeighborControlProj]

/-- Continuous linear restriction from `NetState N` to the 1-hop neighborhood state
`OneHopState G N i`. -/
noncomputable def oneHopProj {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) :
    NetState N →L[ℝ] OneHopState G N i :=
  (oneHopPackL G N i).toContinuousLinearMap.comp
    ((nodeStateProj N i).prod (inNeighborStateProj G N i))

@[simp, grind =]
theorem oneHopProj_apply {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n)
    (x : NetState N) :
    oneHopProj G N i x = oneHopPack (x i) (inNeighborStateProj G N i x) := rfl

@[simp]
theorem oneHopFst_comp_oneHopProj {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) :
    (oneHopFst G N i).comp (oneHopProj G N i) = nodeStateProj N i := by
  ext x; rfl

@[simp]
theorem oneHopSnd_comp_oneHopProj {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) :
    (oneHopSnd G N i).comp (oneHopProj G N i) = inNeighborStateProj G N i := by
  ext x j; simp

/-- Restricting a node-$i$ perturbation via `oneHopProj G N i` hits only the first slot. -/
@[simp]
theorem oneHopProj_comp_nodeStateSingle_self {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ)
    (i : Fin n) : (oneHopProj G N i).comp (nodeStateSingle N i) = oneHopInl G N i := by
  apply ContinuousLinearMap.ext; intro a
  apply oneHopState_ext
  · simp
  · apply PiLp.ext; intro j
    have hne : j.1 ≠ i := (mem_inNeighbors_iff.mp j.2).1
    simp [hne]

/-- Restricting a neighbor-$j$ perturbation (`j : inNeighbors G i`) via `oneHopProj G N i` hits
only the `j`-th incoming-neighbor slot. -/
@[simp]
theorem oneHopProj_comp_nodeStateSingle_neighbor {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ)
    (i : Fin n) (j : inNeighbors G i) :
    (oneHopProj G N i).comp (nodeStateSingle N j.1) =
      (oneHopInr G N i).comp (inNeighborStateSingle G N i j) := by
  have hne : i ≠ j.1 := (mem_inNeighbors_iff.mp j.2).1.symm
  apply ContinuousLinearMap.ext; intro a
  apply oneHopState_ext
  · simp [hne]
  · apply PiLp.ext; intro k
    by_cases hkj : k = j
    · subst hkj; simp
    · have hkval : k.1 ≠ j.1 := fun h ↦ hkj (Subtype.ext h)
      simp [hkj, hkval]

/-- Restricting a non-1-hop perturbation (`k ≠ i` and `k ∉ inNeighbors G i`) via
`oneHopProj G N i` vanishes identically. -/
theorem oneHopProj_comp_nodeStateSingle_of_not_mem {n : ℕ} (G : Digraph (Fin n))
    (N : Fin n → ℕ) (i k : Fin n) (hki : k ≠ i) (hknb : k ∉ inNeighbors G i) :
    (oneHopProj G N i).comp (nodeStateSingle N k) = 0 := by
  apply ContinuousLinearMap.ext; intro a
  apply oneHopState_ext
  · simp [hki.symm]
  · apply PiLp.ext; intro j
    have hjk : j.1 ≠ k := fun h ↦ hknb (h ▸ j.2)
    simp [hjk]

/-- Continuous linear restriction from `NetState N` to the 2-hop neighborhood state
`TwoHopState G N i`. -/
noncomputable def twoHopProj {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) :
    NetState N →L[ℝ] TwoHopState G N i :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (OneHopState G N i)
    (TwoHopNeighborStates G N i)).symm.toContinuousLinearMap.comp
    ((oneHopProj G N i).prod (piLpMkCLM fun j : inNeighbors G i ↦
      inNeighborStateProj G N j.1))

@[simp, grind =]
theorem twoHopProj_fst {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n)
    (x : NetState N) : (twoHopProj G N i x).fst = oneHopProj G N i x := by
  simp [twoHopProj]

@[simp, grind =]
theorem twoHopProj_snd {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n)
    (x : NetState N) (j : inNeighbors G i) :
    (twoHopProj G N i x).snd j = inNeighborStateProj G N j.1 x := by
  simp [twoHopProj]

/-- Forgetful continuous linear projection from `TwoHopState G N i` to `OneHopState G N i`. -/
noncomputable def twoHopToOneHop {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n) :
    TwoHopState G N i →L[ℝ] OneHopState G N i :=
  WithLp.fstL 2 ℝ (OneHopState G N i) (TwoHopNeighborStates G N i)

@[simp, grind =]
theorem twoHopToOneHop_apply {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ) (i : Fin n)
    (z : TwoHopState G N i) : twoHopToOneHop G N i z = z.fst := rfl

@[simp]
theorem twoHopToOneHop_comp_twoHopProj {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ)
    (i : Fin n) : (twoHopToOneHop G N i).comp (twoHopProj G N i) = oneHopProj G N i := by
  apply ContinuousLinearMap.ext; intro x; simp

/-- Canonical continuous linear projection from `TwoHopState G N i` to the 1-hop state
`OneHopState G N j.1` of an incoming neighbor `j : inNeighbors G i`. -/
noncomputable def twoHopToNeighborOneHop {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ)
    (i : Fin n) (j : inNeighbors G i) : TwoHopState G N i →L[ℝ] OneHopState G N j.1 :=
  (oneHopPackL G N j.1).toContinuousLinearMap.comp
    (((inNeighborStateCoordProj G N i j).comp ((oneHopSnd G N i).comp (twoHopToOneHop G N i))).prod
      ((PiLp.proj 2 (fun k : inNeighbors G i ↦ InNeighborState G N k.1) j).comp
        (WithLp.sndL 2 ℝ (OneHopState G N i) (TwoHopNeighborStates G N i))))

@[simp, grind =]
theorem twoHopToNeighborOneHop_apply {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ)
    (i : Fin n) (j : inNeighbors G i) (z : TwoHopState G N i) :
    twoHopToNeighborOneHop G N i j z = oneHopPack (z.fst.snd j) (z.snd j) := rfl

@[simp]
theorem twoHopToNeighborOneHop_comp_twoHopProj {n : ℕ} (G : Digraph (Fin n)) (N : Fin n → ℕ)
    (i : Fin n) (j : inNeighbors G i) :
    (twoHopToNeighborOneHop G N i j).comp (twoHopProj G N i) = oneHopProj G N j.1 := by
  apply ContinuousLinearMap.ext; intro x
  apply oneHopState_ext
  · simp
  · apply PiLp.ext; intro k; simp

end NeighborhoodSpaces

/-! ## 4. Networked Control-Affine Dynamic System -/

section NetworkedDynamics

/-- Networked nonlinear time-invariant control-affine system
$\dot{x}_i = f_i(x_i, x_{\mathcal{N}_i^+}) + g_i(x_i) u_i$ with admissible control sets
`controlSet i` ($\mathcal{U}_i \subseteq \mathbb{R}^{M_i}$). -/
structure ControlAffineNetwork (n : ℕ) (N M : Fin n → ℕ) where
  /-- Directed coupling graph $\mathcal{G}$ of the network. -/
  graph : Digraph (Fin n)
  /-- Node-level control-free drift $f_i(x_i, x_{\mathcal{N}_i^+})$. -/
  drift : (i : Fin n) → OneHopState graph N i → NodeState N i
  /-- Node-level control actuation matrix $g_i(x_i) : \mathbb{R}^{M_i} \to \mathbb{R}^{N_i}$. -/
  actuation : (i : Fin n) → NodeState N i → (NodeControl M i →L[ℝ] NodeState N i)
  /-- Node-level admissible control constraint set $\mathcal{U}_i \subseteq \mathbb{R}^{M_i}$. -/
  controlSet : (i : Fin n) → Set (NodeControl M i)

/-- Local Lipschitz regularity of all node drift maps `f_i` and actuation maps `g_i`. -/
def IsLocallyLipschitzNetwork {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) : Prop :=
  (∀ i : Fin n, LocallyLipschitz (net.drift i)) ∧
    ∀ i : Fin n, LocallyLipschitz (net.actuation i)

theorem isLocallyLipschitzNetwork_def {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) :
    IsLocallyLipschitzNetwork net =
      ((∀ i : Fin n, LocallyLipschitz (net.drift i)) ∧
        ∀ i : Fin n, LocallyLipschitz (net.actuation i)) := rfl

@[simp, grind =]
theorem isLocallyLipschitzNetwork_iff {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) :
    IsLocallyLipschitzNetwork net ↔
      (∀ i : Fin n, LocallyLipschitz (net.drift i)) ∧
        ∀ i : Fin n, LocallyLipschitz (net.actuation i) := Iff.rfl

/-- Node-level control-affine vector field
$f_i(x_i, x_{\mathcal{N}_i^+}) + g_i(x_i) u_i$. -/
def nodeVectorField {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (i : Fin n) (xOneHop : OneHopState net.graph N i) (ui : NodeControl M i) :
    NodeState N i :=
  net.drift i xOneHop + net.actuation i xOneHop.fst ui

theorem nodeVectorField_def {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (i : Fin n) (xOneHop : OneHopState net.graph N i) (ui : NodeControl M i) :
    nodeVectorField net i xOneHop ui = net.drift i xOneHop + net.actuation i xOneHop.fst ui :=
  rfl

/-- Composed full-network drift vector field $f : \mathbb{R}^N \to \mathbb{R}^N$. -/
noncomputable def netDrift {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (x : NetState N) : NetState N :=
  WithLp.toLp 2 (fun i : Fin n ↦ net.drift i (oneHopProj net.graph N i x))

theorem netDrift_def {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (x : NetState N) :
    netDrift net x = WithLp.toLp 2 (fun i : Fin n ↦ net.drift i (oneHopProj net.graph N i x)) :=
  rfl

@[simp, grind =]
theorem netDrift_apply {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (x : NetState N) (i : Fin n) :
    netDrift net x i = net.drift i (oneHopProj net.graph N i x) := rfl

/-- Composed full-network actuation operator $g(x) : \mathbb{R}^M \to \mathbb{R}^N$. -/
noncomputable def netActuation {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (x : NetState N) : NetControl M →L[ℝ] NetState N :=
  piLpMkCLM fun i : Fin n ↦ (net.actuation i (x i)).comp (nodeControlProj M i)

@[simp, grind =]
theorem netActuation_apply {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (x : NetState N) (u : NetControl M) (i : Fin n) :
    netActuation net x u i = net.actuation i (x i) (u i) := by
  simp [netActuation]

/-- Composed full-network control-affine vector field $f(x) + g(x) u$. -/
noncomputable def netVectorField {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (x : NetState N) (u : NetControl M) : NetState N :=
  netDrift net x + netActuation net x u

theorem netVectorField_def {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (x : NetState N) (u : NetControl M) :
    netVectorField net x u = netDrift net x + netActuation net x u := rfl

@[simp, grind =]
theorem netVectorField_apply {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (x : NetState N) (u : NetControl M) (i : Fin n) :
    netVectorField net x u i = nodeVectorField net i (oneHopProj net.graph N i x) (u i) := by
  simp [netVectorField, nodeVectorField]

/-- Product control constraint set $\mathcal{U} = \mathcal{U}_1 \times \cdots \times
\mathcal{U}_n \subseteq \mathbb{R}^M$. -/
def netControlSet {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M) :
    Set (NetControl M) :=
  {u | ∀ i : Fin n, u i ∈ net.controlSet i}

theorem netControlSet_def {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M) :
    netControlSet net = {u | ∀ i : Fin n, u i ∈ net.controlSet i} := rfl

@[simp, grind =]
theorem mem_netControlSet_iff {n : ℕ} {N M : Fin n → ℕ} {net : ControlAffineNetwork n N M}
    {u : NetControl M} : u ∈ netControlSet net ↔ ∀ i : Fin n, u i ∈ net.controlSet i := Iff.rfl

private lemma locallyLipschitz_piLp {E : Type*} {ι : Type*} [PseudoMetricSpace E] [Fintype ι]
    {β : ι → Type*} [∀ i, NormedAddCommGroup (β i)] (f : ∀ i : ι, E → β i)
    (hf : ∀ i : ι, LocallyLipschitz (f i)) :
    LocallyLipschitz (fun x : E ↦ WithLp.toLp 2 (fun i ↦ f i x)) := by
  intro x₀
  choose K t hth using fun i : ι ↦ hf i x₀
  let Kmax : ℝ≥0 := Finset.univ.sup K
  have hKmax : ∀ i : ι, K i ≤ Kmax := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  let Ktot : ℝ≥0 := (Real.toNNReal (Real.sqrt (Fintype.card ι))) * Kmax
  refine ⟨Ktot, ⋂ i : ι, t i, Filter.iInter_mem.mpr fun i ↦ (hth i).1, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simp only [mem_iInter] at hx hy
  have hcoord : ∀ i : ι, dist (f i x) (f i y) ≤ (Kmax : ℝ) * dist x y := fun i ↦ by
    have hxy := (hth i).2.dist_le_mul x (hx i) y (hy i)
    exact hxy.trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hKmax i)) dist_nonneg)
  have hsq : dist (WithLp.toLp 2 fun i ↦ f i x) (WithLp.toLp 2 fun i ↦ f i y) ^ 2 ≤
      ((Ktot : ℝ) * dist x y) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2]
    have hsum : ∑ i : ι, dist (f i x) (f i y) ^ 2 ≤
        ∑ _i : ι, ((Kmax : ℝ) * dist x y) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (hcoord i) 2
    refine hsum.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Ktot, NNReal.coe_mul]
    have hsq_card :
        (Real.toNNReal (Real.sqrt (Fintype.card ι)) : ℝ) ^ 2 = (Fintype.card ι : ℝ) := by
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hrhs : ((Real.toNNReal (Real.sqrt (Fintype.card ι)) : ℝ) * (Kmax : ℝ) *
        dist x y) ^ 2 = (Fintype.card ι : ℝ) * ((Kmax : ℝ) * dist x y) ^ 2 := by
      rw [mul_assoc, mul_pow, mul_pow, hsq_card]
    exact hrhs.symm
  exact le_of_sq_le_sq hsq (mul_nonneg Ktot.coe_nonneg dist_nonneg)

/-- Local Lipschitz regularity of `ControlAffineNetwork` implies `LocallyLipschitz (netDrift net)`.
-/
theorem IsLocallyLipschitzNetwork.locallyLipschitz_netDrift {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} (h : IsLocallyLipschitzNetwork net) :
    LocallyLipschitz (netDrift net) :=
  locallyLipschitz_piLp _ fun i ↦
    (h.1 i).comp (oneHopProj net.graph N i).lipschitzWith.locallyLipschitz

/-- Local Lipschitz regularity of `ControlAffineNetwork` implies
`LocallyLipschitz (netActuation net)`. -/
theorem IsLocallyLipschitzNetwork.locallyLipschitz_netActuation {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} (h : IsLocallyLipschitzNetwork net) :
    LocallyLipschitz (netActuation net) := by
  intro x₀
  choose K t hth using fun i : Fin n ↦ h.2 i (x₀ i)
  let Kmax : ℝ≥0 := Finset.univ.sup K
  have hKmax : ∀ i : Fin n, K i ≤ Kmax := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  refine ⟨Kmax, ⋂ i : Fin n, (fun x : NetState N ↦ x i) ⁻¹' t i, ?_, ?_⟩
  · exact Filter.iInter_mem.mpr fun i ↦
      (nodeStateProj N i).continuous.continuousAt.preimage_mem_nhds (hth i).1
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simp only [mem_iInter, mem_preimage] at hx hy
    rw [dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg Kmax.coe_nonneg dist_nonneg) fun u ↦ ?_
    have hnorm_sq : ‖(netActuation net x - netActuation net y) u‖ ^ 2 ≤
        ((Kmax : ℝ) * dist x y * ‖u‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ i : Fin n,
          ‖(netActuation net x - netActuation net y) u i‖ ^ 2 ≤
            ((Kmax : ℝ) * dist x y) ^ 2 * ‖u i‖ ^ 2 := fun i ↦ by
        have hdiff : ((netActuation net x - netActuation net y) u i) =
            (net.actuation i (x i) - net.actuation i (y i)) (u i) := by simp
        rw [hdiff]
        have hop : ‖(net.actuation i (x i) - net.actuation i (y i)) (u i)‖ ≤
            (Kmax : ℝ) * dist x y * ‖u i‖ := by
          have h1 := ContinuousLinearMap.le_opNorm
            (net.actuation i (x i) - net.actuation i (y i)) (u i)
          have h2 : ‖net.actuation i (x i) - net.actuation i (y i)‖ ≤
              (K i : ℝ) * dist (x i) (y i) := by
            simpa [dist_eq_norm] using (hth i).2.dist_le_mul (x i) (hx i) (y i) (hy i)
          have h3 : dist (x i) (y i) ≤ dist x y := by
            simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) i
          have h4 : (K i : ℝ) * dist (x i) (y i) ≤ (Kmax : ℝ) * dist x y :=
            mul_le_mul (NNReal.coe_le_coe.mpr (hKmax i)) h3 dist_nonneg Kmax.coe_nonneg
          exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h4) (norm_nonneg _))
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hop 2
      calc ∑ i : Fin n, ‖(netActuation net x - netActuation net y) u i‖ ^ 2
          ≤ ∑ i : Fin n, ((Kmax : ℝ) * dist x y) ^ 2 * ‖u i‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = ((Kmax : ℝ) * dist x y) ^ 2 * ∑ i : Fin n, ‖u i‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = ((Kmax : ℝ) * dist x y) ^ 2 * ‖u‖ ^ 2 := by rw [← PiLp.norm_sq_eq_of_L2]
        _ = ((Kmax : ℝ) * dist x y * ‖u‖) ^ 2 := by ring
    exact le_of_sq_le_sq hnorm_sq (by positivity)

end NetworkedDynamics

/-! ## 5. Lie Derivatives and Riesz-Dual Bridges -/

section LieDerivatives

section LieDerivMap

variable {E U F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multi-input directional Lie derivative `L_G φ(x) : U →L[ℝ] F`, sending `u` to
`fderiv ℝ φ x (G x u)`. -/
noncomputable def lieDerivMap (G : E → (U →L[ℝ] E)) (φ : E → F) (x : E) : U →L[ℝ] F :=
  (fderiv ℝ φ x).comp (G x)

theorem lieDerivMap_def (G : E → (U →L[ℝ] E)) (φ : E → F) (x : E) :
    lieDerivMap G φ x = (fderiv ℝ φ x).comp (G x) := rfl

@[simp, grind =]
theorem lieDerivMap_apply (G : E → (U →L[ℝ] E)) (φ : E → F) (x : E) (u : U) :
    lieDerivMap G φ x u = Dynamics.lieDeriv (fun z ↦ G z u) φ x := rfl

end LieDerivMap

/-- Hilbert-space Riesz representative $\mathcal{L}_G \varphi(x) \in U$ of the scalar multi-input
Lie derivative `lieDerivMap G φ x : U →L[ℝ] ℝ`. -/
noncomputable def lieDerivVec {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (G : E → (U →L[ℝ] E)) (φ : E → ℝ) (x : E) : U :=
  (InnerProductSpace.toDual ℝ U).symm (lieDerivMap G φ x)

theorem lieDerivVec_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (G : E → (U →L[ℝ] E)) (φ : E → ℝ) (x : E) :
    lieDerivVec G φ x = (InnerProductSpace.toDual ℝ U).symm (lieDerivMap G φ x) := rfl

@[simp, grind =]
theorem inner_lieDerivVec {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (G : E → (U →L[ℝ] E)) (φ : E → ℝ) (x : E) (u : U) :
    ⟪lieDerivVec G φ x, u⟫_ℝ = lieDerivMap G φ x u :=
  InnerProductSpace.toDual_symm_apply

/-- Inner product of `lieDerivVec G φ x` with `u` equals `fderiv ℝ φ x (G x u)`. -/
theorem inner_lieDerivVec_eq_fderiv {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (G : E → (U →L[ℝ] E)) (φ : E → ℝ) (x : E) (u : U) :
    ⟪lieDerivVec G φ x, u⟫_ℝ = fderiv ℝ φ x (G x u) := by
  simp [lieDerivVec_def, lieDerivMap_def]

/-- Lie derivative of a node-level barrier `h_i ∘ nodeStateProj N i` along `netDrift net`
equals the node-level Fréchet derivative of `h_i` along `net.drift i (oneHopProj net.graph N i x)`.
-/
theorem lieDeriv_netDrift_nodeBarrier {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) (i : Fin n) {h_i : NodeState N i → ℝ}
    {x : NetState N} (hh : DifferentiableAt ℝ h_i (x i)) :
    Dynamics.lieDeriv (netDrift net) (fun z ↦ h_i (z i)) x =
      fderiv ℝ h_i (x i) (net.drift i (oneHopProj net.graph N i x)) := by
  have hcomp : HasFDerivAt (fun z : NetState N ↦ h_i (z i))
      ((fderiv ℝ h_i (x i)).comp (nodeStateProj N i)) x :=
    hh.hasFDerivAt.comp x (hasFDerivAt_nodeStateProj N i x)
  rw [Dynamics.lieDeriv_def, hcomp.fderiv]
  simp

/-- Actuation derivative of a node-level barrier `h_i` along `netActuation net x u` equals
`⟪lieDerivVec (net.actuation i) h_i (x i), u i⟫_ℝ`. -/
theorem fderiv_nodeBarrier_netActuation {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) (i : Fin n) {h_i : NodeState N i → ℝ}
    {x : NetState N} (hh : DifferentiableAt ℝ h_i (x i)) (u : NetControl M) :
    fderiv ℝ (fun z : NetState N ↦ h_i (z i)) x (netActuation net x u) =
      ⟪lieDerivVec (net.actuation i) h_i (x i), u i⟫_ℝ := by
  have hcomp : HasFDerivAt (fun z : NetState N ↦ h_i (z i))
      ((fderiv ℝ h_i (x i)).comp (nodeStateProj N i)) x :=
    hh.hasFDerivAt.comp x (hasFDerivAt_nodeStateProj N i x)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, nodeStateProj_apply, netActuation_apply,
    inner_lieDerivVec_eq_fderiv]

end LieDerivatives

/-! ## 6. Safe Sets, Trajectories, and Viability Domains -/

section SafeSetsAndViability

/-- Node-level safe set $\mathcal{C}_i = \{x_i \in \mathbb{R}^{N_i} : h_i(x_i) \ge 0\}$. -/
def nodeSafeSet {n : ℕ} {N : Fin n → ℕ} {i : Fin n} (h_i : NodeState N i → ℝ) :
    Set (NodeState N i) :=
  {x_i | 0 ≤ h_i x_i}

theorem nodeSafeSet_def {n : ℕ} {N : Fin n → ℕ} {i : Fin n} (h_i : NodeState N i → ℝ) :
    nodeSafeSet h_i = {x_i | 0 ≤ h_i x_i} := rfl

@[simp, grind =]
theorem mem_nodeSafeSet_iff {n : ℕ} {N : Fin n → ℕ} {i : Fin n} {h_i : NodeState N i → ℝ}
    {x_i : NodeState N i} : x_i ∈ nodeSafeSet h_i ↔ 0 ≤ h_i x_i := Iff.rfl

/-- `nodeSafeSet h_i` coincides with `ODE.barrierSafeSet` for the single inequality `-h_i ≤ 0`. -/
theorem nodeSafeSet_eq_barrierSafeSet {n : ℕ} {N : Fin n → ℕ} {i : Fin n}
    (h_i : NodeState N i → ℝ) :
    nodeSafeSet h_i = ODE.barrierSafeSet (fun (_ : Unit) x_i ↦ -h_i x_i)
      (fun (_ : Empty) _ ↦ 0) := by
  ext x_i; simp

/-- `nodeSafeSet h_i` is closed whenever `h_i` is continuous. -/
theorem isClosed_nodeSafeSet {n : ℕ} {N : Fin n → ℕ} {i : Fin n} {h_i : NodeState N i → ℝ}
    (hh : Continuous h_i) : IsClosed (nodeSafeSet h_i) :=
  isClosed_Ici.preimage hh

/-- Product network safe set $\mathcal{C} = \mathcal{C}_1 \times \cdots \times \mathcal{C}_n$. -/
def networkSafeSet {n : ℕ} {N : Fin n → ℕ} (h : (i : Fin n) → NodeState N i → ℝ) :
    Set (NetState N) :=
  {x | ∀ i : Fin n, x i ∈ nodeSafeSet (h i)}

theorem networkSafeSet_def {n : ℕ} {N : Fin n → ℕ} (h : (i : Fin n) → NodeState N i → ℝ) :
    networkSafeSet h = {x | ∀ i : Fin n, x i ∈ nodeSafeSet (h i)} := rfl

@[simp, grind =]
theorem mem_networkSafeSet_iff {n : ℕ} {N : Fin n → ℕ}
    {h : (i : Fin n) → NodeState N i → ℝ} {x : NetState N} :
    x ∈ networkSafeSet h ↔ ∀ i : Fin n, x i ∈ nodeSafeSet (h i) := Iff.rfl

/-- `networkSafeSet h` is closed whenever every node barrier `h i` is continuous. -/
theorem isClosed_networkSafeSet {n : ℕ} {N : Fin n → ℕ}
    {h : (i : Fin n) → NodeState N i → ℝ} (hh : ∀ i : Fin n, Continuous (h i)) :
    IsClosed (networkSafeSet h) := by
  have heq : networkSafeSet h = ⋂ i : Fin n, (fun x : NetState N ↦ x i) ⁻¹' nodeSafeSet (h i) := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    (isClosed_nodeSafeSet (hh i)).preimage (nodeStateProj N i).continuous

/-- Full-network controlled trajectory predicate on time horizon `T : Set ℝ`. -/
def IsNetworkTrajectoryOn {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (T : Set ℝ) (x : ℝ → NetState N) (u : ℝ → NetControl M) : Prop :=
  ∀ t ∈ T, u t ∈ netControlSet net ∧ HasDerivWithinAt x (netVectorField net (x t) (u t)) T t

theorem isNetworkTrajectoryOn_def {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) (T : Set ℝ) (x : ℝ → NetState N)
    (u : ℝ → NetControl M) :
    IsNetworkTrajectoryOn net T x u =
      (∀ t ∈ T, u t ∈ netControlSet net ∧
        HasDerivWithinAt x (netVectorField net (x t) (u t)) T t) := rfl

@[simp, grind =]
theorem isNetworkTrajectoryOn_iff {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} {T : Set ℝ} {x : ℝ → NetState N}
    {u : ℝ → NetControl M} :
    IsNetworkTrajectoryOn net T x u ↔
      ∀ t ∈ T, u t ∈ netControlSet net ∧
        HasDerivWithinAt x (netVectorField net (x t) (u t)) T t := Iff.rfl

/-- Node-level controlled trajectory predicate on time horizon `T : Set ℝ` driven by incoming
neighbor trajectory `x_nb`. -/
def IsNodeTrajectoryOn {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (i : Fin n) (T : Set ℝ) (x_i : ℝ → NodeState N i)
    (x_nb : ℝ → InNeighborState net.graph N i) (u_i : ℝ → NodeControl M i) : Prop :=
  ∀ t ∈ T, u_i t ∈ net.controlSet i ∧
    HasDerivWithinAt x_i (nodeVectorField net i (oneHopPack (x_i t) (x_nb t)) (u_i t)) T t

theorem isNodeTrajectoryOn_def {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) (i : Fin n) (T : Set ℝ)
    (x_i : ℝ → NodeState N i) (x_nb : ℝ → InNeighborState net.graph N i)
    (u_i : ℝ → NodeControl M i) :
    IsNodeTrajectoryOn net i T x_i x_nb u_i =
      (∀ t ∈ T, u_i t ∈ net.controlSet i ∧
        HasDerivWithinAt x_i (nodeVectorField net i (oneHopPack (x_i t) (x_nb t)) (u_i t)) T t) :=
  rfl

@[simp, grind =]
theorem isNodeTrajectoryOn_iff {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} {i : Fin n} {T : Set ℝ}
    {x_i : ℝ → NodeState N i} {x_nb : ℝ → InNeighborState net.graph N i}
    {u_i : ℝ → NodeControl M i} :
    IsNodeTrajectoryOn net i T x_i x_nb u_i ↔
      ∀ t ∈ T, u_i t ∈ net.controlSet i ∧
        HasDerivWithinAt x_i (nodeVectorField net i (oneHopPack (x_i t) (x_nb t)) (u_i t)) T t :=
  Iff.rfl

/-- **Exact trajectory projection theorem**: `(x, u)` is a full-network trajectory on `T` if and
only if for every node `i`, `fun t ↦ x t i` is a node trajectory with incoming neighbor signal
`fun t ↦ inNeighborStateProj net.graph N i (x t)` and control `fun t ↦ u t i`. -/
theorem isNetworkTrajectoryOn_iff_forall_nodeTrajectoryOn {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} {T : Set ℝ} {x : ℝ → NetState N}
    {u : ℝ → NetControl M} :
    IsNetworkTrajectoryOn net T x u ↔
      ∀ i : Fin n, IsNodeTrajectoryOn net i T (fun t ↦ x t i)
        (fun t ↦ inNeighborStateProj net.graph N i (x t)) (fun t ↦ u t i) := by
  simp only [isNetworkTrajectoryOn_iff, isNodeTrajectoryOn_iff, mem_netControlSet_iff,
    hasDerivWithinAt_netState_iff, netVectorField_apply, oneHopProj_apply]
  exact ⟨fun h i t ht ↦ ⟨(h t ht).1 i, (h t ht).2 i⟩,
    fun h t ht ↦ ⟨fun i ↦ (h i t ht).1, fun i ↦ (h i t ht).2⟩⟩

/-- Projection of a full-network trajectory onto node `i`'s trajectory. -/
theorem IsNetworkTrajectoryOn.nodeTrajectoryOn {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} {T : Set ℝ} {x : ℝ → NetState N}
    {u : ℝ → NetControl M} (hx : IsNetworkTrajectoryOn net T x u) (i : Fin n) :
    IsNodeTrajectoryOn net i T (fun t ↦ x t i)
      (fun t ↦ inNeighborStateProj net.graph N i (x t)) (fun t ↦ u t i) :=
  isNetworkTrajectoryOn_iff_forall_nodeTrajectoryOn.mp hx i

/-- Time-derivative of a node barrier `h_i` along any node trajectory. -/
theorem IsNodeTrajectoryOn.hasDerivWithinAt_barrier {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} {i : Fin n} {T : Set ℝ}
    {x_i : ℝ → NodeState N i} {x_nb : ℝ → InNeighborState net.graph N i}
    {u_i : ℝ → NodeControl M i} (hx : IsNodeTrajectoryOn net i T x_i x_nb u_i)
    {h_i : NodeState N i → ℝ} {t : ℝ} (ht : t ∈ T)
    (hh : DifferentiableAt ℝ h_i (x_i t)) :
    HasDerivWithinAt (fun s ↦ h_i (x_i s))
      (fderiv ℝ h_i (x_i t) (net.drift i (oneHopPack (x_i t) (x_nb t))) +
        ⟪lieDerivVec (net.actuation i) h_i (x_i t), u_i t⟫_ℝ) T t := by
  have hcomp := hh.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).2
  simpa only [Function.comp_def, nodeVectorField_def, oneHopPack_fst, map_add,
    inner_lieDerivVec_eq_fderiv] using hcomp

/-- **Node-level viability domain**: `S_i ⊆ nodeSafeSet h_i` such that for every `t₀ ∈ T` and
`x₀ ∈ S_i`, there exists a node trajectory `(x_i, u_i)` driven by `x_nb` passing through
`x_i t₀ = x₀` and staying in `S_i` for all `t ∈ T`. -/
def IsNodeViabilityDomain {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (i : Fin n) (h_i : NodeState N i → ℝ) (T : Set ℝ)
    (x_nb : ℝ → InNeighborState net.graph N i) (S_i : Set (NodeState N i)) : Prop :=
  S_i ⊆ nodeSafeSet h_i ∧
    ∀ t₀ ∈ T, ∀ x₀ ∈ S_i,
      ∃ (x_i : ℝ → NodeState N i) (u_i : ℝ → NodeControl M i),
        x_i t₀ = x₀ ∧ IsNodeTrajectoryOn net i T x_i x_nb u_i ∧ ∀ t ∈ T, x_i t ∈ S_i

theorem isNodeViabilityDomain_def {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (T : Set ℝ) (x_nb : ℝ → InNeighborState net.graph N i)
    (S_i : Set (NodeState N i)) :
    IsNodeViabilityDomain net i h_i T x_nb S_i =
      (S_i ⊆ nodeSafeSet h_i ∧
        ∀ t₀ ∈ T, ∀ x₀ ∈ S_i,
          ∃ (x_i : ℝ → NodeState N i) (u_i : ℝ → NodeControl M i),
            x_i t₀ = x₀ ∧ IsNodeTrajectoryOn net i T x_i x_nb u_i ∧ ∀ t ∈ T, x_i t ∈ S_i) :=
  rfl

@[simp, grind =]
theorem isNodeViabilityDomain_iff {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} {i : Fin n} {h_i : NodeState N i → ℝ}
    {T : Set ℝ} {x_nb : ℝ → InNeighborState net.graph N i}
    {S_i : Set (NodeState N i)} :
    IsNodeViabilityDomain net i h_i T x_nb S_i ↔
      S_i ⊆ nodeSafeSet h_i ∧
        ∀ t₀ ∈ T, ∀ x₀ ∈ S_i,
          ∃ (x_i : ℝ → NodeState N i) (u_i : ℝ → NodeControl M i),
            x_i t₀ = x₀ ∧ IsNodeTrajectoryOn net i T x_i x_nb u_i ∧ ∀ t ∈ T, x_i t ∈ S_i :=
  Iff.rfl

/-- **Network viability domain**: `S ⊆ networkSafeSet h` such that for every `t₀ ∈ T` and
`x₀ ∈ S`, there exists a network trajectory `(x, u)` passing through `x t₀ = x₀` and staying in
`S` for all `t ∈ T`. -/
def IsNetworkViabilityDomain {n : ℕ} {N M : Fin n → ℕ} (net : ControlAffineNetwork n N M)
    (h : (i : Fin n) → NodeState N i → ℝ) (T : Set ℝ) (S : Set (NetState N)) : Prop :=
  S ⊆ networkSafeSet h ∧
    ∀ t₀ ∈ T, ∀ x₀ ∈ S,
      ∃ (x : ℝ → NetState N) (u : ℝ → NetControl M),
        x t₀ = x₀ ∧ IsNetworkTrajectoryOn net T x u ∧ ∀ t ∈ T, x t ∈ S

theorem isNetworkViabilityDomain_def {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) (h : (i : Fin n) → NodeState N i → ℝ)
    (T : Set ℝ) (S : Set (NetState N)) :
    IsNetworkViabilityDomain net h T S =
      (S ⊆ networkSafeSet h ∧
        ∀ t₀ ∈ T, ∀ x₀ ∈ S,
          ∃ (x : ℝ → NetState N) (u : ℝ → NetControl M),
            x t₀ = x₀ ∧ IsNetworkTrajectoryOn net T x u ∧ ∀ t ∈ T, x t ∈ S) :=
  rfl

@[simp, grind =]
theorem isNetworkViabilityDomain_iff {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} {h : (i : Fin n) → NodeState N i → ℝ}
    {T : Set ℝ} {S : Set (NetState N)} :
    IsNetworkViabilityDomain net h T S ↔
      S ⊆ networkSafeSet h ∧
        ∀ t₀ ∈ T, ∀ x₀ ∈ S,
          ∃ (x : ℝ → NetState N) (u : ℝ → NetControl M),
            x t₀ = x₀ ∧ IsNetworkTrajectoryOn net T x u ∧ ∀ t ∈ T, x t ∈ S :=
  Iff.rfl

/-- Binary unions of node-level viability domains are node-level viability domains. -/
theorem isNodeViabilityDomain_union {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} {i : Fin n} {h_i : NodeState N i → ℝ}
    {T : Set ℝ} {x_nb : ℝ → InNeighborState net.graph N i}
    {S₁ S₂ : Set (NodeState N i)}
    (h₁ : IsNodeViabilityDomain net i h_i T x_nb S₁)
    (h₂ : IsNodeViabilityDomain net i h_i T x_nb S₂) :
    IsNodeViabilityDomain net i h_i T x_nb (S₁ ∪ S₂) := by
  refine ⟨union_subset h₁.1 h₂.1, fun t₀ ht₀ x₀ hx₀ ↦ ?_⟩
  rcases hx₀ with hx₀ | hx₀
  · obtain ⟨x_i, u_i, hinit, htraj, hstay⟩ := h₁.2 t₀ ht₀ x₀ hx₀
    exact ⟨x_i, u_i, hinit, htraj, fun t ht ↦ Or.inl (hstay t ht)⟩
  · obtain ⟨x_i, u_i, hinit, htraj, hstay⟩ := h₂.2 t₀ ht₀ x₀ hx₀
    exact ⟨x_i, u_i, hinit, htraj, fun t ht ↦ Or.inr (hstay t ht)⟩

/-- Binary unions of network viability domains are network viability domains. -/
theorem isNetworkViabilityDomain_union {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} {h : (i : Fin n) → NodeState N i → ℝ}
    {T : Set ℝ} {S₁ S₂ : Set (NetState N)}
    (h₁ : IsNetworkViabilityDomain net h T S₁)
    (h₂ : IsNetworkViabilityDomain net h T S₂) :
    IsNetworkViabilityDomain net h T (S₁ ∪ S₂) := by
  refine ⟨union_subset h₁.1 h₂.1, fun t₀ ht₀ x₀ hx₀ ↦ ?_⟩
  rcases hx₀ with hx₀ | hx₀
  · obtain ⟨x, u, hinit, htraj, hstay⟩ := h₁.2 t₀ ht₀ x₀ hx₀
    exact ⟨x, u, hinit, htraj, fun t ht ↦ Or.inl (hstay t ht)⟩
  · obtain ⟨x, u, hinit, htraj, hstay⟩ := h₂.2 t₀ ht₀ x₀ hx₀
    exact ⟨x, u, hinit, htraj, fun t ht ↦ Or.inr (hstay t ht)⟩

/-- Arbitrary unions of network viability domains are network viability domains. -/
theorem isNetworkViabilityDomain_iUnion {n : ℕ} {N M : Fin n → ℕ} {ι : Sort*}
    {net : ControlAffineNetwork n N M} {h : (i : Fin n) → NodeState N i → ℝ}
    {T : Set ℝ} {S : ι → Set (NetState N)}
    (hS : ∀ k : ι, IsNetworkViabilityDomain net h T (S k)) :
    IsNetworkViabilityDomain net h T (⋃ k : ι, S k) := by
  refine ⟨iUnion_subset fun k ↦ (hS k).1, fun t₀ ht₀ x₀ hx₀ ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx₀
  obtain ⟨x, u, hinit, htraj, hstay⟩ := (hS k).2 t₀ ht₀ x₀ hk
  exact ⟨x, u, hinit, htraj, fun t ht ↦ mem_iUnion.mpr ⟨k, hstay t ht⟩⟩

/-- Projecting a viable network trajectory inside a product set `{x | ∀ i, x i ∈ S_i i}` yields
a node-level viable trajectory for each node `i`. -/
theorem exists_nodeTrajectory_of_isNetworkViabilityDomain {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} {h : (i : Fin n) → NodeState N i → ℝ}
    {T : Set ℝ} {S_i : (i : Fin n) → Set (NodeState N i)}
    (hnet : IsNetworkViabilityDomain net h T {x | ∀ i : Fin n, x i ∈ S_i i})
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {x₀ : NetState N} (hx₀ : ∀ i : Fin n, x₀ i ∈ S_i i) :
    ∃ (x : ℝ → NetState N) (u : ℝ → NetControl M),
      x t₀ = x₀ ∧ (∀ t ∈ T, ∀ i : Fin n, x t i ∈ S_i i) ∧
        ∀ i : Fin n, IsNodeTrajectoryOn net i T (fun t ↦ x t i)
          (fun t ↦ inNeighborStateProj net.graph N i (x t)) (fun t ↦ u t i) := by
  obtain ⟨x, u, hinit, htraj, hstay⟩ := hnet.2 t₀ ht₀ x₀ hx₀
  exact ⟨x, u, hinit, hstay, fun i ↦ htraj.nodeTrajectoryOn i⟩

/-- Closed-loop autonomous vector field induced by a state-feedback law
`k : NetState N → NetControl M`. -/
noncomputable def closedLoopNetField {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) (k : NetState N → NetControl M) (x : NetState N) :
    NetState N :=
  netVectorField net x (k x)

theorem closedLoopNetField_def {n : ℕ} {N M : Fin n → ℕ}
    (net : ControlAffineNetwork n N M) (k : NetState N → NetControl M) (x : NetState N) :
    closedLoopNetField net k x = netVectorField net x (k x) := rfl

/-- Any `ODE.IsGlobalForwardODESol` of `closedLoopNetField net k` inside an admissible domain `Ω`
induces a controlled network trajectory on `[0, ∞)`. -/
theorem isNetworkTrajectoryOn_Ici_of_isGlobalForwardODESol {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} {k : NetState N → NetControl M}
    {Ω : Set (NetState N)} (hk : ∀ x ∈ Ω, k x ∈ netControlSet net)
    {x₀ : NetState N} {x : ℝ → NetState N}
    (hx : ODE.IsGlobalForwardODESol (closedLoopNetField net k) Ω x₀ x) :
    IsNetworkTrajectoryOn net (Ici 0) x (fun t ↦ k (x t)) :=
  fun t ht ↦ ⟨hk (x t) (hx.mem_domain ht), hx.hasDerivWithinAt ht⟩

/-- Forward invariance of `S ⊆ networkSafeSet h` under `closedLoopNetField net k` guarantees every
global forward solution starting in `S` remains in `networkSafeSet h` for all `t ≥ 0`. -/
theorem isForwardInvariantOn_networkSafeSet_of_subset {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} {h : (i : Fin n) → NodeState N i → ℝ}
    {k : NetState N → NetControl M} {Ω S : Set (NetState N)}
    (hsub : S ⊆ networkSafeSet h)
    (hinv : ODE.IsForwardInvariantOn (closedLoopNetField net k) Ω S) :
    ∀ x₀ ∈ S, ∀ x : ℝ → NetState N,
      ODE.IsGlobalForwardODESol (closedLoopNetField net k) Ω x₀ x →
        ∀ t, 0 ≤ t → x t ∈ networkSafeSet h :=
  fun x₀ hx₀ x hx t ht ↦ hsub (hinv x₀ hx₀ x hx t ht)

/-- Autonomous global two-sided trajectories preserving `S ⊆ networkSafeSet h` make `S` a
`IsNetworkViabilityDomain` on any time horizon `T : Set ℝ`. -/
theorem isNetworkViabilityDomain_of_closedLoop_global {n : ℕ} {N M : Fin n → ℕ}
    {net : ControlAffineNetwork n N M} {h : (i : Fin n) → NodeState N i → ℝ}
    {k : NetState N → NetControl M} {T : Set ℝ} {S : Set (NetState N)}
    (hsub : S ⊆ networkSafeSet h) (hk : ∀ x ∈ S, k x ∈ netControlSet net)
    (hsol : ∀ x₀ ∈ S, ∃ x : ℝ → NetState N, x 0 = x₀ ∧
      (∀ t : ℝ, HasDerivAt x (closedLoopNetField net k (x t)) t) ∧ ∀ t : ℝ, x t ∈ S) :
    IsNetworkViabilityDomain net h T S := by
  refine ⟨hsub, fun t₀ _ x₀ hx₀ ↦ ?_⟩
  obtain ⟨x, hx0, hderiv, hstay⟩ := hsol x₀ hx₀
  let y : ℝ → NetState N := fun t ↦ x (t - t₀)
  refine ⟨y, fun t ↦ k (y t), by simp [y, hx0], fun t _ ↦ ⟨hk (y t) (hstay _), ?_⟩,
    fun t _ ↦ hstay _⟩
  have hshift : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have h : HasDerivAt y (closedLoopNetField net k (y t)) t := by
    simpa only [y, Function.comp_def, one_smul] using (hderiv (t - t₀)).scomp t hshift
  exact h.hasDerivWithinAt

end SafeSetsAndViability

/-! ## 7. Concrete 2-Node Coupled Benchmark Witness -/

section NonVacuityWitness

/-- Bidirectional 2-node coupling digraph (`0 ↔ 1`, no self-loops). -/
def witnessGraph : Digraph (Fin 2) where
  Adj i j := i ≠ j

/-- Scalar state and control dimensions (`fun _ ↦ 1`) for the 2-node benchmark witness. -/
abbrev witnessDim : Fin 2 → ℕ := fun _ ↦ 1

/-- In `witnessGraph`, the opposite node `1 - i` belongs to `inNeighbors witnessGraph i`. -/
lemma witness_other_mem (i : Fin 2) : (1 - i) ∈ inNeighbors witnessGraph i := by
  fin_cases i <;> simp [witnessGraph]

/-- Continuous linear extraction of the opposite node's state `x_{1 - i}` in the 2-node witness. -/
noncomputable def witnessNeighborLinear (i : Fin 2) :
    InNeighborState witnessGraph witnessDim i →L[ℝ] NodeState witnessDim i :=
  inNeighborStateCoordProj witnessGraph witnessDim i ⟨1 - i, witness_other_mem i⟩

@[simp]
lemma witnessNeighborLinear_apply (i : Fin 2)
    (xnb : InNeighborState witnessGraph witnessDim i) :
    witnessNeighborLinear i xnb = xnb ⟨1 - i, witness_other_mem i⟩ := rfl

/-- Concrete 2-node coupled network with dynamics
$\dot{x}_i = -x_i + \frac{1}{2} x_{1-i} + u_i$ and control bounds $|u_i| \le 2$. -/
noncomputable def witnessNet : ControlAffineNetwork 2 witnessDim witnessDim where
  graph := witnessGraph
  drift i x_oh := -x_oh.fst + ((1 / 2 : ℝ) • witnessNeighborLinear i x_oh.snd)
  actuation i _ := ContinuousLinearMap.id ℝ (NodeState witnessDim i)
  controlSet i := {u_i : NodeControl witnessDim i | |u_i 0| ≤ 2}

/-- Smooth node-level barriers $h_i(x_i) = 1 - x_i(0)^2$ defining $[-1, 1]^2$. -/
def witnessBarriers (i : Fin 2) (x_i : NodeState witnessDim i) : ℝ :=
  1 - x_i 0 ^ 2

/-- The 2-node coupled benchmark network satisfies `IsLocallyLipschitzNetwork`. -/
theorem witnessNet_isLocallyLipschitz : IsLocallyLipschitzNetwork witnessNet := by
  refine ⟨fun i ↦ ?_, fun i ↦ LocallyLipschitz.const _⟩
  let L : OneHopState witnessGraph witnessDim i →L[ℝ] NodeState witnessDim i :=
    -(oneHopFst witnessGraph witnessDim i) +
      ((1 / 2 : ℝ) • (witnessNeighborLinear i).comp (oneHopSnd witnessGraph witnessDim i))
  have hL : witnessNet.drift i = L := by
    funext x_oh
    dsimp [witnessNet, L]
    rfl
  rw [hL]
  exact L.lipschitzWith.locallyLipschitz

/-- The 2-node safe set `networkSafeSet witnessBarriers` is a `IsNetworkViabilityDomain` on
`Set.univ`. -/
theorem witnessNetwork_isViabilityDomain :
    IsNetworkViabilityDomain witnessNet witnessBarriers Set.univ
      (networkSafeSet witnessBarriers) := by
  refine ⟨Subset.rfl, fun t₀ _ x₀ hx₀ ↦ ?_⟩
  let u₀ : NetControl witnessDim :=
    WithLp.toLp 2 fun i ↦
      x₀ i - ((1 / 2 : ℝ) • inNeighborStateProj witnessGraph witnessDim i x₀
        ⟨1 - i, witness_other_mem i⟩)
  have hu₀ : u₀ ∈ netControlSet witnessNet := fun i ↦ by
    have hi : |x₀ i 0| ≤ 1 := by
      have h0 : 0 ≤ 1 - x₀ i 0 ^ 2 := hx₀ i
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have ho : |x₀ (1 - i) 0| ≤ 1 := by
      have h0 : 0 ≤ 1 - x₀ (1 - i) 0 ^ 2 := hx₀ (1 - i)
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    change |x₀ i 0 - (1 / 2 : ℝ) * x₀ (1 - i) 0| ≤ 2
    calc |x₀ i 0 - (1 / 2 : ℝ) * x₀ (1 - i) 0|
        ≤ |x₀ i 0| + |(1 / 2 : ℝ) * x₀ (1 - i) 0| := abs_sub _ _
      _ = |x₀ i 0| + (1 / 2 : ℝ) * |x₀ (1 - i) 0| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 1 + (1 / 2 : ℝ) * 1 := by linarith
      _ ≤ 2 := by norm_num
  refine ⟨fun _ ↦ x₀, fun _ ↦ u₀, rfl, fun t _ ↦ ⟨hu₀, ?_⟩, fun _ _ ↦ hx₀⟩
  have hvec : netVectorField witnessNet x₀ u₀ = 0 := by
    ext i k
    change (-(x₀ i k) + (1 / 2 : ℝ) * x₀ (1 - i) k) +
      (x₀ i k - (1 / 2 : ℝ) * x₀ (1 - i) k) = 0
    ring
  rw [hvec]
  exact hasDerivWithinAt_const t Set.univ x₀

/-- For any constant safe neighbor trajectory `x_nb`, `nodeSafeSet (witnessBarriers i)` is a
`IsNodeViabilityDomain` on `Set.univ`. -/
theorem witnessNode_isViabilityDomain (i : Fin 2)
    (x_nb_const : InNeighborState witnessGraph witnessDim i)
    (hnb : |x_nb_const ⟨1 - i, witness_other_mem i⟩ 0| ≤ 1) :
    IsNodeViabilityDomain witnessNet i (witnessBarriers i) Set.univ
      (fun _ ↦ x_nb_const) (nodeSafeSet (witnessBarriers i)) := by
  refine ⟨Subset.rfl, fun t₀ _ x₀ hx₀ ↦ ?_⟩
  let u_i : NodeControl witnessDim i :=
    x₀ - ((1 / 2 : ℝ) • x_nb_const ⟨1 - i, witness_other_mem i⟩)
  have hu_i : u_i ∈ witnessNet.controlSet i := by
    have hi : |x₀ 0| ≤ 1 := by
      have h0 : 0 ≤ 1 - x₀ 0 ^ 2 := hx₀
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    change |x₀ 0 - (1 / 2 : ℝ) * x_nb_const ⟨1 - i, witness_other_mem i⟩ 0| ≤ 2
    calc |x₀ 0 - (1 / 2 : ℝ) * x_nb_const ⟨1 - i, witness_other_mem i⟩ 0|
        ≤ |x₀ 0| + |(1 / 2 : ℝ) * x_nb_const ⟨1 - i, witness_other_mem i⟩ 0| := abs_sub _ _
      _ = |x₀ 0| + (1 / 2 : ℝ) * |x_nb_const ⟨1 - i, witness_other_mem i⟩ 0| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 1 + (1 / 2 : ℝ) * 1 := by linarith
      _ ≤ 2 := by norm_num
  refine ⟨fun _ ↦ x₀, fun _ ↦ u_i, rfl, fun t _ ↦ ⟨hu_i, ?_⟩, fun _ _ ↦ hx₀⟩
  have hvec : nodeVectorField witnessNet i (oneHopPack x₀ x_nb_const) u_i = 0 := by
    ext k
    change (-(x₀ k) + (1 / 2 : ℝ) * x_nb_const ⟨1 - i, witness_other_mem i⟩ k) +
      (x₀ k - (1 / 2 : ℝ) * x_nb_const ⟨1 - i, witness_other_mem i⟩ k) = 0
    ring
  rw [hvec]
  exact hasDerivWithinAt_const t Set.univ x₀

/-- The 2-node benchmark safe set is nonempty and strictly contained in `NetState witnessDim`. -/
theorem witnessSafeSet_nonempty_and_ssubset :
    (networkSafeSet witnessBarriers).Nonempty ∧
      networkSafeSet witnessBarriers ⊂ Set.univ := by
  refine ⟨⟨0, fun i ↦ by simp [witnessBarriers]⟩, ssubset_univ_iff.mpr fun huniv ↦ ?_⟩
  let x_bad : NetState witnessDim :=
    WithLp.toLp 2 (fun _ : Fin 2 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)))
  have hmem : x_bad ∈ networkSafeSet witnessBarriers := by rw [huniv]; exact mem_univ _
  have h0 : 0 ≤ witnessBarriers 0 (x_bad 0) := hmem 0
  have hval : witnessBarriers 0 (x_bad 0) = -3 := by
    simp [witnessBarriers, x_bad]
    norm_num
  linarith

end NonVacuityWitness

end Papers.arxiv_2310_03289
