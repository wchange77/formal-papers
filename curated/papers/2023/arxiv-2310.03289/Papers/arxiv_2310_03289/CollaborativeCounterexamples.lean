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

public import Papers.arxiv_2310_03289.CollaborativeAlgorithms

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Theorem 2 Sharpness Witnesses on Admissible Controls and Greedy Star Trapping

Formalization of the two Theorem 2 statement-discrepancy
witnesses and the 3-node star network benchmark (`0 → 1 ← 2`) from Section 4 of Brooks A. Butler
and Philip E. Paré, *"Collaborative Safety-Critical
Control for Dynamically Coupled Networked Systems"* (`arXiv:2310.03289v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Unbounded admissible control set witness**: `thm2_unbounded_controlSet_counterexample`.
* **3-node star network benchmark & exact evaluation API**: `starCounterGraph`, `star_in_01`,
  `star_in_21`, `starCounterNet`, `starBarriers`, `starInitState`, `starNode1_eval`,
  `star_eval_all`, `star_maxCap_0`, `star_maxCap_1`, `star_maxCap_2`, `star_outCoeff_0`,
  `star_outCoeff_2`, `star_coord_leaf_ge`, `star_coord_leaf_gt`, `star_coord_mid`, `star_w_vals`.
* **Compact greedy trapping witness**: `thm2_compact_greedy_counterexample`.

## Source correspondence

* `main.tex` (`\label{sec:colab_safety}`, Theorem 2
  `\label{thm:colab_alg_convergence}`, lines 630–673).

## Formalization Notes

* **Theorem 2 (`\label{thm:colab_alg_convergence}`, lines 630–673) — Unbounded admissible set**:
  Assumption 2 omits compactness, so `max` in
  `\label{eq:max_cap}` fails on $\mathcal{U}_0 = [0, \infty)$
  (`thm2_unbounded_controlSet_counterexample`).
* **Theorem 2 (`\label{thm:colab_alg_convergence}`, lines 630–673) — Compact greedy trapping**:
  Even on compact convex sets $\mathcal{U}_i = [0, 1]$ with weak non-interference and a
  non-terminally-infeasible state, Algorithm 3 intersects $\mathcal{U}_i$ instead of the locally
  self-viable set, trapping node `0` of $0 \to 1 \leftarrow 2$ in $\overline{\mathcal{U}}_0 =
  [1/4, 1]$ with $\delta_0 = -3/8 < 0$ at every outer iteration $\tau + 1$ of
  `collabSafetyOuterLoop` (`thm2_compact_greedy_counterexample`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_03289

section Theorem2Counterexamples

private lemma scalarAffineNode_eval {n : ℕ} (net : ControlAffineNetwork n (fun _ ↦ 1) (fun _ ↦ 1))
    (i : Fin n) (h_i : NodeState (fun _ ↦ 1) i → ℝ) (c s : ℝ)
    (hh : ∀ z, h_i z = c + s * z 0) (hdrift : ∀ x_oh, net.drift i x_oh = 0)
    (hact : ∀ x_i, net.actuation i x_i = ContinuousLinearMap.id ℝ _)
    (hjdrift : ∀ j : inNeighbors net.graph i, ∀ z, net.drift j.1 z = 0) :
    (∀ x_oh u_i, ccbfPsi1 net i h_i id x_oh u_i = s * u_i 0 + (c + s * x_oh.fst 0)) ∧
    (∀ x_th u_i, ccbfSelfCapability net i h_i (fun _ ↦ 0) id id x_th u_i =
      2 * s * u_i 0 + (c + s * x_th.fst.fst 0)) := by
  let L : NodeState (fun _ ↦ 1) i →L[ℝ] ℝ :=
    s • (EuclideanSpace.proj (0 : Fin 1)).toContinuousLinearMap
  have hh_fderiv : ∀ z, fderiv ℝ h_i z = L := fun z ↦ by
    rw [show h_i = fun w ↦ c + L w from funext fun w ↦ by simp [L, hh]]
    exact (L.hasFDerivAt.const_add c).fderiv
  have hLf0 : nodeLfH net i h_i = fun _ ↦ 0 := funext fun _ ↦ by
    rw [nodeLfH_def, hdrift, map_zero]
  have hLg_val : nodeLgH net i h_i = fun _ ↦ WithLp.toLp 2 (fun _ ↦ s) := funext fun x_i ↦ by
    apply PiLp.ext; intro idx; fin_cases idx
    have hin := inner_nodeLgH net i h_i x_i (WithLp.toLp 2 (fun _ ↦ 1))
    rw [hh_fderiv, hact] at hin
    have h1 : ⟪nodeLgH net i h_i x_i, WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))⟫_ℝ =
        (nodeLgH net i h_i x_i) 0 := by
      rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]; simp
    have h2 : L (ContinuousLinearMap.id ℝ _ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))) = s := by
      simp [L]
    change (nodeLgH net i h_i x_i) 0 = s; linarith
  have hdot : ∀ x_oh u_i, nodeHdot net i h_i x_oh u_i = s * u_i 0 := fun x_oh u_i ↦ by
    rw [nodeHdot_def, hLf0, hLg_val, PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]
    simp [mul_comm]
  refine ⟨fun x_oh u_i ↦ by rw [ccbfPsi1_def, hdot, hh]; simp [add_left_comm],
    fun x_th u_i ↦ ?_⟩
  have hLfj : ∀ j : inNeighbors net.graph i, nodeLfjLfiH net i h_i x_th j = 0 := fun j ↦ by
    rw [nodeLfjLfiH_def, hjdrift j, map_zero]
  have hLfiSq : nodeLfiSqH net i h_i (twoHopToOneHop net.graph (fun _ ↦ 1) i x_th) = 0 := by
    rw [nodeLfiSqH_def, hdrift, map_zero]
  have hLgiSq : nodeLgiSqHQuad net i h_i
      (twoHopToOneHop net.graph (fun _ ↦ 1) i x_th).fst u_i = 0 := by
    rw [nodeLgiSqHQuad_def, hLg_val]; simp
  have hLfiLgi : nodeLfiLgiH net i h_i (twoHopToOneHop net.graph (fun _ ↦ 1) i x_th) = 0 := by
    rw [nodeLfiLgiH_def, hLg_val]; simp
  have hLgiLfi : nodeLgiLfiH net i h_i (twoHopToOneHop net.graph (fun _ ↦ 1) i x_th) = 0 := by
    apply PiLp.ext; intro idx; fin_cases idx
    have hin := nodeLgiLfiH_inner net i h_i (twoHopToOneHop net.graph (fun _ ↦ 1) i x_th)
      (WithLp.toLp 2 (fun _ ↦ 1))
    rw [nodeDxiLfH_def, hLf0] at hin
    have h1 : ⟪nodeLgiLfiH net i h_i (twoHopToOneHop net.graph (fun _ ↦ 1) i x_th),
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))⟫_ℝ =
        (nodeLgiLfiH net i h_i (twoHopToOneHop net.graph (fun _ ↦ 1) i x_th)) 0 := by
      rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]; simp
    have hfz : fderiv ℝ (fun _ : OneHopState net.graph (fun _ ↦ 1) i ↦ (0 : ℝ))
        (twoHopToOneHop net.graph (fun _ ↦ 1) i x_th) = 0 := fderiv_const_apply 0
    rw [hfz] at hin
    simp only [ContinuousLinearMap.zero_comp, zero_apply] at hin
    change (nodeLgiLfiH net i h_i (twoHopToOneHop net.graph (fun _ ↦ 1) i x_th)) 0 = 0
    linarith
  rw [ccbfSelfCapability_def, Finset.sum_eq_zero (fun j _ ↦ hLfj j), hLfiSq, hLgiSq, hLfiLgi,
    hLgiLfi, hdot, ccbfPsi1_def, hdot, hh]
  simp only [id_eq, twoHopToOneHop_apply]
  change 0 + 0 + 0 + ⟪(0 : NodeControl (fun _ ↦ 1) i) + 0, u_i⟫_ℝ +
    ⟪nodeLgH net i h_i x_th.fst.fst, 0⟫_ℝ +
    deriv id (c + s * x_th.fst.fst 0) * (s * u_i 0) + (s * u_i 0 + (c + s * x_th.fst.fst 0)) = _
  simp only [add_zero, inner_zero_left, inner_zero_right]
  have hdid : deriv id (c + s * x_th.fst.fst 0) = 1 := congrFun deriv_id'' _
  rw [hdid]; ring

/-- **Source erratum witness 1 (unbounded admissible control set)**: on a 1-node smooth
integrator $\dot{x}_0 = u_0$ with $\mathcal{U}_0 = [0, \infty)$ and $h_0(x_0) = x_0$ at $x_0 = 0$,
all standing hypotheses hold and the state is not terminally infeasible, yet `IsMaxCapability` is
uninhabited. -/
theorem thm2_unbounded_controlSet_counterexample :
    ∃ (net : ControlAffineNetwork 1 (fun _ ↦ 1) (fun _ ↦ 1))
      (h : (i : Fin 1) → NodeState (fun _ : Fin 1 ↦ 1) i → ℝ)
      (d : (i : Fin 1) → NodeControl (fun _ : Fin 1 ↦ 1) i → NodeControl (fun _ : Fin 1 ↦ 1) i)
      (η κ : (i : Fin 1) → ℝ → ℝ) (x : NetState (fun _ : Fin 1 ↦ 1)),
      IsLocallyLipschitzNetwork net ∧ (∀ i, LocallyLipschitz (d i)) ∧
      (∀ i, IsAdmissibleControlSet (net.controlSet i)) ∧
      (∀ i, IsWeaklyNonInterferingAt net h x i) ∧
      (∀ i, oneHopProj net.graph (fun _ ↦ 1) i x ∈
        ccbfSet1 net i (h i) ∩ ccbfSet2 net i (h i) (η i) (net.controlSet i)) ∧
      ¬ IsTerminallyInfeasibleState net h d η κ x ∧
      ¬ ∃ cbar : ℝ, IsMaxCapability net 0 (h 0) (d 0) (η 0) (κ 0)
        (twoHopProj net.graph (fun _ ↦ 1) 0 x) (net.controlSet 0) cbar := by
  let G : Digraph (Fin 1) := { Adj := fun _ _ ↦ False }
  let net : ControlAffineNetwork 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
    { graph := G, drift := fun _ _ ↦ 0, actuation := fun _ _ ↦ ContinuousLinearMap.id ℝ _,
      controlSet := fun _ ↦ {u | 0 ≤ u 0} }
  let h : (i : Fin 1) → NodeState (fun _ ↦ 1) i → ℝ := fun _ z ↦ z 0
  let d : (i : Fin 1) → NodeControl (fun _ ↦ 1) i → NodeControl (fun _ ↦ 1) i := fun _ _ ↦ 0
  let x : NetState (fun _ : Fin 1 ↦ 1) := 0
  have heval := scalarAffineNode_eval net 0 (h 0) 0 1 (fun z ↦ by simp [h])
    (fun _ ↦ rfl) (fun _ ↦ rfl) fun j ↦ (mem_inNeighbors_iff.mp j.2).2.elim
  refine ⟨net, h, d, (fun _ ↦ id), (fun _ ↦ id), x, ⟨fun _ ↦ LocallyLipschitz.const _,
    fun _ ↦ LocallyLipschitz.const _⟩, fun _ ↦ LocallyLipschitz.const _, fun _ ↦ ?_,
    fun _ ↦ ⟨0, fun k ↦ (mem_outNeighbors_iff.mp k.2).2.elim⟩, fun i ↦ ?_, ?_, ?_⟩
  · exact ⟨⟨0, show (0 : ℝ) ≤ (0 : NodeControl (fun _ ↦ 1) _) 0 from le_rfl⟩,
      fun u hu v hv a b ha hb _ ↦ add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv),
      isClosed_Ici.preimage (EuclideanSpace.proj 0).continuous⟩
  · rw [Fin.eq_zero i]
    refine ⟨by simp [h, x], 0, show (0 : ℝ) ≤ (0 : NodeControl (fun _ ↦ 1) 0) 0 from le_rfl, ?_⟩
    rw [show ((fun _ ↦ id) (0 : Fin 1)) = id from rfl]
    change 0 ≤ ccbfPsi1 net 0 (h 0) id (oneHopProj net.graph (fun _ ↦ 1) 0 x) 0
    rw [heval.1]; simp [x]
  · refine fun hterm ↦ hterm ⟨0, fun _ ↦
        show (0 : ℝ) ≤ ((0 : NetControl (fun _ ↦ 1)) _) 0 from le_rfl, fun i ↦ ?_⟩
    rw [Fin.eq_zero i, ccbfPsi2_eq_grouped]
    have hemp : (Finset.univ : Finset (inNeighbors net.graph 0)) = ∅ :=
      Finset.univ_eq_empty_iff.mpr ⟨fun j ↦ (mem_inNeighbors_iff.mp j.2).2⟩
    rw [hemp, Finset.sum_empty, zero_add, heval.2]
    change 0 ≤ 2 * 1 * (0 : ℝ) + (0 + 1 * (0 : ℝ)); norm_num
  · rintro ⟨cbar, hc⟩
    rw [isMaxCapability_iff] at hc
    let u_big : NodeControl (fun _ : Fin 1 ↦ 1) 0 := WithLp.toLp 2 fun _ ↦ max 1 (cbar + 1)
    have hmem : u_big ∈ net.controlSet 0 := by
      change (0 : ℝ) ≤ (WithLp.toLp 2 fun _ : Fin 1 ↦ max 1 (cbar + 1)) 0
      simp
    have hle := hc.2 u_big hmem
    rw [heval.2] at hle
    change 2 * 1 * max 1 (cbar + 1) + (0 + 1 * (0 : ℝ)) ≤ cbar at hle
    linarith [le_max_right (1 : ℝ) (cbar + 1), le_max_left (1 : ℝ) (cbar + 1)]

/-- Coupling digraph $0 \to 1 \leftarrow 2$ of the 3-node star benchmark. -/
def starCounterGraph : Digraph (Fin 3) where Adj i j := i = 1 ∧ (j = 0 ∨ j = 2)

/-- Adjacency characterization for `starCounterGraph`. -/
@[simp, grind =]
theorem starCounterGraph_adj (i j : Fin 3) :
    starCounterGraph.Adj i j ↔ i = 1 ∧ (j = 0 ∨ j = 2) := Iff.rfl

/-- Node `0` is an incoming neighbor of center node `1` in `starCounterGraph`. -/
lemma star_in_01 : (0 : Fin 3) ∈ inNeighbors starCounterGraph 1 := by
  simp

/-- Node `2` is an incoming neighbor of center node `1` in `starCounterGraph`. -/
lemma star_in_21 : (2 : Fin 3) ∈ inNeighbors starCounterGraph 1 := by
  simp

/-- Node `0` has no incoming neighbors in `starCounterGraph`. -/
@[simp]
theorem inNeighbors_starCounterGraph_zero : inNeighbors starCounterGraph 0 = ∅ := by
  ext j; simp

/-- Node `2` has no incoming neighbors in `starCounterGraph`. -/
@[simp]
theorem inNeighbors_starCounterGraph_two : inNeighbors starCounterGraph 2 = ∅ := by
  ext j; simp

/-- Incoming neighbors of node `1` in `starCounterGraph` are `0` and `2`. -/
theorem mem_inNeighbors_starCounterGraph_one (j : Fin 3) :
    j ∈ inNeighbors starCounterGraph 1 ↔ j = 0 ∨ j = 2 := by
  fin_cases j <;> simp

/-- Outgoing neighbor of node `0` in `starCounterGraph` is `1`. -/
theorem mem_outNeighbors_starCounterGraph_zero (k : Fin 3) :
    k ∈ outNeighbors starCounterGraph 0 ↔ k = 1 := by
  fin_cases k <;> simp

/-- Center node `1` has no outgoing neighbors in `starCounterGraph`. -/
@[simp]
theorem outNeighbors_starCounterGraph_one : outNeighbors starCounterGraph 1 = ∅ := by
  ext k; simp

/-- Outgoing neighbor of node `2` in `starCounterGraph` is `1`. -/
theorem mem_outNeighbors_starCounterGraph_two (k : Fin 3) :
    k ∈ outNeighbors starCounterGraph 2 ↔ k = 1 := by
  fin_cases k <;> simp

/-- 3-node star `ControlAffineNetwork` with $\mathcal{U}_i = [0, 1]$, $\dot{x}_0 = u_0$,
$\dot{x}_1 = x_0 + x_2 - 1$, $\dot{x}_2 = u_2$. -/
noncomputable def starCounterNet : ControlAffineNetwork 3 (fun _ ↦ 1) (fun _ ↦ 1) where
  graph := starCounterGraph
  drift i x_oh := match i with
    | 0 => 0
    | 1 =>
      WithLp.toLp 2 fun _ ↦ x_oh.snd ⟨0, star_in_01⟩ 0 + x_oh.snd ⟨2, star_in_21⟩ 0 - 1
    | 2 => 0
  actuation i _ := match i with
    | 0 => ContinuousLinearMap.id ℝ _
    | 1 => 0
    | 2 => ContinuousLinearMap.id ℝ _
  controlSet _ := {u | u 0 ∈ Icc (0 : ℝ) 1}

/-- Underlying digraph of `starCounterNet`. -/
theorem starCounterNet_graph : starCounterNet.graph = starCounterGraph := rfl

/-- Membership in `starCounterNet.controlSet i` is `[0, 1]`. -/
@[simp, grind =]
theorem mem_starCounterNet_controlSet_iff (i : Fin 3) (u : NodeControl (fun _ ↦ 1) i) :
    u ∈ starCounterNet.controlSet i ↔ u 0 ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Linear safety barriers for `starCounterNet`: $h_0 = \frac{1}{8} - x_0$, $h_1 = x_1$,
$h_2 = 2 - x_2$. -/
noncomputable def starBarriers (i : Fin 3) (z : NodeState (fun _ ↦ 1) i) : ℝ := match i with
  | 0 => 1 / 8 - z 0
  | 1 => z 0
  | 2 => 2 - z 0

/-- Initial state $x = (0, \frac{3}{2}, 0)$ for `starCounterNet`. -/
noncomputable def starInitState : NetState (n := 3) (fun _ ↦ 1) :=
  WithLp.toLp 2 fun i ↦ match i with
    | 0 => WithLp.toLp 2 fun _ ↦ 0
    | 1 => WithLp.toLp 2 fun _ ↦ 3 / 2
    | 2 => WithLp.toLp 2 fun _ ↦ 0

/-- Exact `ccbfPsi1`, `ccbfCouplingCoeff`, and `ccbfSelfCapability` formulas at center node `1`
of `starCounterNet`. -/
lemma starNode1_eval :
    (∀ x_oh : OneHopState starCounterNet.graph (fun _ ↦ 1) 1,
      ∀ u_1, ccbfPsi1 starCounterNet 1 (starBarriers 1) id x_oh u_1 =
        x_oh.snd ⟨0, star_in_01⟩ 0 + x_oh.snd ⟨2, star_in_21⟩ 0 - 1 + x_oh.fst 0) ∧
    (∀ x_th : TwoHopState starCounterNet.graph (fun _ ↦ 1) 1, ∀ u_1,
      (∀ j : inNeighbors starCounterNet.graph 1,
        ccbfCouplingCoeff starCounterNet 1 (starBarriers 1)
          (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1 x_th) j =
          WithLp.toLp 2 fun _ ↦ 1) ∧
      ccbfSelfCapability starCounterNet 1 (starBarriers 1) (fun _ ↦ 0) id id x_th u_1 =
        2 * (x_th.fst.snd ⟨0, star_in_01⟩ 0 + x_th.fst.snd ⟨2, star_in_21⟩ 0 - 1) +
          x_th.fst.fst 0) := by
  let e0 : NodeState (fun _ : Fin 3 ↦ 1) 1 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).toContinuousLinearMap
  have hh1 : fderiv ℝ (starBarriers 1) = fun _ ↦ e0 := funext fun _ ↦ by
    rw [show starBarriers 1 = e0 from funext fun _ ↦ rfl]; exact e0.hasFDerivAt.fderiv
  let p0 : OneHopState starCounterNet.graph (fun _ ↦ 1) 1 →L[ℝ] ℝ :=
    e0.comp ((inNeighborStateCoordProj starCounterNet.graph (fun _ ↦ 1) 1 ⟨0, star_in_01⟩).comp
      (oneHopSnd starCounterNet.graph (fun _ ↦ 1) 1))
  let p2 : OneHopState starCounterNet.graph (fun _ ↦ 1) 1 →L[ℝ] ℝ :=
    e0.comp ((inNeighborStateCoordProj starCounterNet.graph (fun _ ↦ 1) 1 ⟨2, star_in_21⟩).comp
      (oneHopSnd starCounterNet.graph (fun _ ↦ 1) 1))
  let L₁ : OneHopState starCounterNet.graph (fun _ ↦ 1) 1 →L[ℝ] ℝ := p0 + p2
  have hL₁_apply : ∀ z : OneHopState starCounterNet.graph (fun _ ↦ 1) 1,
      L₁ z = z.snd ⟨0, star_in_01⟩ 0 + z.snd ⟨2, star_in_21⟩ 0 := fun z ↦ rfl
  have hLf_eq : nodeLfH starCounterNet 1 (starBarriers 1) = fun z ↦ L₁ z - 1 := funext fun z ↦ by
    rw [nodeLfH_def, hh1, hL₁_apply]
    change (starCounterNet.drift 1 z) 0 = _
    simp [starCounterNet]
  have hLf_deriv : ∀ z, fderiv ℝ (nodeLfH starCounterNet 1 (starBarriers 1)) z = L₁ := fun _ ↦ by
    rw [hLf_eq]; exact (L₁.hasFDerivAt.sub_const 1).fderiv
  have hLg0 : nodeLgH starCounterNet 1 (starBarriers 1) = fun _ ↦ 0 := funext fun x_1 ↦ by
    apply PiLp.ext; intro idx; fin_cases idx
    have hin := inner_nodeLgH starCounterNet 1 (starBarriers 1) x_1 (WithLp.toLp 2 (fun _ ↦ 1))
    rw [show starCounterNet.actuation 1 x_1 = 0 from rfl, zero_apply, map_zero,
      PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton] at hin
    simp only [RCLike.inner_apply, conj_trivial, one_mul] at hin
    rw [show (default : Fin 1) = 0 from rfl] at hin
    change (nodeLgH starCounterNet 1 (starBarriers 1) x_1) 0 = 0
    exact hin
  have hdot : ∀ x_oh u_1, nodeHdot starCounterNet 1 (starBarriers 1) x_oh u_1 =
      x_oh.snd ⟨0, star_in_01⟩ 0 + x_oh.snd ⟨2, star_in_21⟩ 0 - 1 := fun x_oh _ ↦ by
    rw [nodeHdot_def, hLf_eq, hLg0, inner_zero_left, add_zero]; exact congrArg (· - 1) (hL₁_apply _)
  refine ⟨fun x_oh u_1 ↦ by rw [ccbfPsi1_def, hdot]; rfl, fun x_th u_1 ↦ ⟨fun j ↦ ?_, ?_⟩⟩
  · apply PiLp.ext; intro idx; fin_cases idx
    have hin := ccbfCouplingCoeff_inner starCounterNet 1 (starBarriers 1)
      (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1 x_th) j (WithLp.toLp 2 (fun _ ↦ 1))
    rw [nodeDxjLfH_def, hLf_deriv] at hin
    have h1 : ⟪ccbfCouplingCoeff starCounterNet 1 (starBarriers 1)
        (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1 x_th) j,
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))⟫_ℝ =
        (ccbfCouplingCoeff starCounterNet 1 (starBarriers 1)
          (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1 x_th) j) 0 := by
      rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]; simp
    have hj_cases : j = ⟨0, star_in_01⟩ ∨ j = ⟨2, star_in_21⟩ := by
      rcases j with ⟨j, hj⟩; fin_cases j <;> simp [starCounterNet, starCounterGraph] at hj ⊢
    change (ccbfCouplingCoeff starCounterNet 1 (starBarriers 1)
      (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1 x_th) j) 0 = 1
    rcases hj_cases with rfl | rfl
    · rw [show starCounterNet.actuation 0 _ = ContinuousLinearMap.id ℝ _ from rfl] at hin
      have hne : (⟨2, star_in_21⟩ : inNeighbors starCounterNet.graph 1) ≠ ⟨0, star_in_01⟩ := by
        intro heq; exact absurd (congrArg Subtype.val heq) (by decide)
      have hL : (L₁ ∘SL oneHopInr starCounterNet.graph (fun _ ↦ 1) 1 ∘SL inNeighborStateSingle
          starCounterNet.graph (fun _ ↦ 1) 1 ⟨0, star_in_01⟩)
          ((ContinuousLinearMap.id ℝ _) (WithLp.toLp 2 fun _ ↦ 1)) = 1 := by
        change L₁ (oneHopInr starCounterNet.graph (fun _ ↦ 1) 1 (inNeighborStateSingle
          starCounterNet.graph (fun _ ↦ 1) 1 ⟨0, star_in_01⟩ (WithLp.toLp 2 fun _ ↦ 1))) = 1
        rw [hL₁_apply]
        simp [inNeighborStateSingle_apply_ne _ _ _ hne]
      linarith
    · rw [show starCounterNet.actuation 2 _ = ContinuousLinearMap.id ℝ _ from rfl] at hin
      have hne : (⟨0, star_in_01⟩ : inNeighbors starCounterNet.graph 1) ≠ ⟨2, star_in_21⟩ := by
        intro heq; exact absurd (congrArg Subtype.val heq) (by decide)
      have hL : (L₁ ∘SL oneHopInr starCounterNet.graph (fun _ ↦ 1) 1 ∘SL inNeighborStateSingle
          starCounterNet.graph (fun _ ↦ 1) 1 ⟨2, star_in_21⟩)
          ((ContinuousLinearMap.id ℝ _) (WithLp.toLp 2 fun _ ↦ 1)) = 1 := by
        change L₁ (oneHopInr starCounterNet.graph (fun _ ↦ 1) 1 (inNeighborStateSingle
          starCounterNet.graph (fun _ ↦ 1) 1 ⟨2, star_in_21⟩ (WithLp.toLp 2 fun _ ↦ 1))) = 1
        rw [hL₁_apply]
        simp [inNeighborStateSingle_apply_ne _ _ _ hne]
      linarith
  · have hLfj : ∀ j : inNeighbors starCounterNet.graph 1,
        nodeLfjLfiH starCounterNet 1 (starBarriers 1) x_th j = 0 := fun ⟨j, hj⟩ ↦ by
      rw [nodeLfjLfiH_def, nodeDxjLfH_def, hLf_deriv]
      match j with
      | 0 =>
        have hd : starCounterNet.drift 0
            (twoHopToNeighborOneHop starCounterNet.graph (fun _ ↦ 1) 1 ⟨0, hj⟩ x_th) = 0 := rfl
        change (L₁ ∘SL oneHopInr starCounterNet.graph (fun _ ↦ 1) 1 ∘SL
          inNeighborStateSingle starCounterNet.graph (fun _ ↦ 1) 1 ⟨0, hj⟩)
          (starCounterNet.drift 0 _) = 0
        rw [hd, map_zero]
      | 1 => exfalso; simp [starCounterNet, starCounterGraph] at hj
      | 2 =>
        have hd : starCounterNet.drift 2
            (twoHopToNeighborOneHop starCounterNet.graph (fun _ ↦ 1) 1 ⟨2, hj⟩ x_th) = 0 := rfl
        change (L₁ ∘SL oneHopInr starCounterNet.graph (fun _ ↦ 1) 1 ∘SL
          inNeighborStateSingle starCounterNet.graph (fun _ ↦ 1) 1 ⟨2, hj⟩)
          (starCounterNet.drift 2 _) = 0
        rw [hd, map_zero]
    have hLfiSq : nodeLfiSqH starCounterNet 1 (starBarriers 1)
        (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1 x_th) = 0 := by
      rw [nodeLfiSqH_def, nodeDxiLfH_def, hLf_deriv, ContinuousLinearMap.comp_apply,
        oneHopInl_apply, hL₁_apply]
      simp
    have hLgiSq : nodeLgiSqHQuad starCounterNet 1 (starBarriers 1)
        (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1 x_th).fst u_1 = 0 := by
      rw [nodeLgiSqHQuad_def, hLg0]; simp
    have hLfiLgi : nodeLfiLgiH starCounterNet 1 (starBarriers 1)
        (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1 x_th) = 0 := by
      rw [nodeLfiLgiH_def, hLg0]; simp
    have hLgiLfi : nodeLgiLfiH starCounterNet 1 (starBarriers 1)
        (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1 x_th) = 0 := by
      apply PiLp.ext; intro idx; fin_cases idx
      have hin := nodeLgiLfiH_inner starCounterNet 1 (starBarriers 1)
        (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1 x_th) (WithLp.toLp 2 (fun _ ↦ 1))
      rw [nodeDxiLfH_def, hLf_deriv, show starCounterNet.actuation 1 _ = 0 from rfl, zero_apply,
        map_zero] at hin
      change ⟪nodeLgiLfiH starCounterNet 1 (starBarriers 1)
        (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1 x_th),
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))⟫_ℝ = 0 at hin
      rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton] at hin
      simp only [RCLike.inner_apply, conj_trivial, one_mul] at hin
      rw [show (default : Fin 1) = 0 from rfl] at hin
      change (nodeLgiLfiH starCounterNet 1 (starBarriers 1)
        (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1 x_th)) 0 = 0
      exact hin
    change ccbfSelfCapability starCounterNet 1 (starBarriers 1) (fun _ ↦ 0) id id x_th u_1 = _
    rw [ccbfSelfCapability_def, Finset.sum_eq_zero (fun j _ ↦ hLfj j), hLfiSq, hLgiSq, hLfiLgi,
      hLgiLfi, hLg0, inner_zero_left, ccbfPsi1_def, hdot]
    have hdid :
        deriv id (starBarriers 1 (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1 x_th).fst) =
        1 := congrFun deriv_id'' _
    rw [hdid]
    simp only [id_eq, inner_zero_left, twoHopToOneHop_apply, zero_add, add_zero, one_mul,
      starBarriers]
    ring

/-- Explicit self-capability formulas at `starInitState` for all three nodes of `starCounterNet`. -/
lemma star_eval_all :
    (∀ u_0, ccbfSelfCapability starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
      (twoHopProj starCounterGraph (fun _ ↦ 1) 0 starInitState) u_0 = 1 / 8 - 2 * u_0 0) ∧
    (∀ u_1, ccbfSelfCapability starCounterNet 1 (starBarriers 1) (fun _ ↦ 0) id id
      (twoHopProj starCounterGraph (fun _ ↦ 1) 1 starInitState) u_1 = -1 / 2) ∧
    (∀ u_2, ccbfSelfCapability starCounterNet 2 (starBarriers 2) (fun _ ↦ 0) id id
      (twoHopProj starCounterGraph (fun _ ↦ 1) 2 starInitState) u_2 = 2 - 2 * u_2 0) := by
  have h0 := scalarAffineNode_eval starCounterNet 0 (starBarriers 0) (1 / 8) (-1)
    (fun z ↦ by simp [starBarriers]; ring) (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun j ↦ by
      exfalso; have hj := (mem_inNeighbors_iff.mp j.2).2
      simp [starCounterNet, starCounterGraph] at hj
  have h2 := scalarAffineNode_eval starCounterNet 2 (starBarriers 2) 2 (-1)
    (fun z ↦ by simp [starBarriers]; ring) (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun j ↦ by
      exfalso; have hj := (mem_inNeighbors_iff.mp j.2).2
      simp [starCounterNet, starCounterGraph] at hj
  refine ⟨fun u_0 ↦ ?_, fun u_1 ↦ ?_, fun u_2 ↦ ?_⟩
  · change ccbfSelfCapability starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
      (twoHopProj starCounterNet.graph (fun _ ↦ 1) 0 starInitState) u_0 = _
    rw [h0.2]; simp [starInitState]; ring
  · change ccbfSelfCapability starCounterNet 1 (starBarriers 1) (fun _ ↦ 0) id id
      (twoHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState) u_1 = _
    rw [(starNode1_eval.2 _ u_1).2]; simp [starInitState]; norm_num
  · change ccbfSelfCapability starCounterNet 2 (starBarriers 2) (fun _ ↦ 0) id id
      (twoHopProj starCounterNet.graph (fun _ ↦ 1) 2 starInitState) u_2 = _
    rw [h2.2]; simp [starInitState]; ring

private lemma star_standing_hyps :
    IsLocallyLipschitzNetwork starCounterNet ∧
    (∀ i, IsAdmissibleControlSet (starCounterNet.controlSet i) ∧
      IsCompact (starCounterNet.controlSet i)) ∧
    (∀ i, IsWeaklyNonInterferingAt starCounterNet starBarriers starInitState i) ∧
    (∀ i, oneHopProj starCounterGraph (fun _ ↦ 1) i starInitState ∈
      ccbfSet1 starCounterNet i (starBarriers i) ∩
        ccbfSet2 starCounterNet i (starBarriers i) id (starCounterNet.controlSet i)) ∧
    ¬ IsTerminallyInfeasibleState starCounterNet starBarriers (fun _ _ ↦ 0) (fun _ ↦ id)
      (fun _ ↦ id) starInitState := by
  have h0 := scalarAffineNode_eval starCounterNet 0 (starBarriers 0) (1 / 8) (-1)
    (fun z ↦ by simp [starBarriers]; ring) (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun j ↦ by
      exfalso; have hj := (mem_inNeighbors_iff.mp j.2).2
      simp [starCounterNet, starCounterGraph] at hj
  have h2 := scalarAffineNode_eval starCounterNet 2 (starBarriers 2) 2 (-1)
    (fun z ↦ by simp [starBarriers]; ring) (fun _ ↦ rfl) (fun _ ↦ rfl)
    fun j ↦ by
      exfalso; have hj := (mem_inNeighbors_iff.mp j.2).2
      simp [starCounterNet, starCounterGraph] at hj
  have hcp : ∀ i : Fin 3, IsAdmissibleControlSet (starCounterNet.controlSet i) ∧
      IsCompact (starCounterNet.controlSet i) := fun i ↦ by
    let e0 : NodeControl (fun _ : Fin 3 ↦ 1) i →L[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 1)).toContinuousLinearMap
    have heq : starCounterNet.controlSet i = e0 ⁻¹' Icc 0 1 := by ext u; rfl
    refine ⟨⟨⟨0, by simp [starCounterNet]⟩, ?_, ?_⟩, ?_⟩
    · rw [heq]; exact (convex_Icc (0 : ℝ) 1).linear_preimage _
    · rw [heq]; exact isClosed_Icc.preimage e0.continuous
    · have hball : starCounterNet.controlSet i ⊆ Metric.closedBall 0 1 := fun u hu ↦ by
        simp only [Metric.mem_closedBall, dist_zero_right]
        have hu' : u 0 ∈ Icc (0 : ℝ) 1 := hu
        have hsq : ‖u‖ ^ 2 = u 0 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Finset.sum_singleton]; simp
        nlinarith [norm_nonneg u, hu'.1, hu'.2]
      exact (isCompact_closedBall 0 1).of_isClosed_subset
        (by rw [heq]; exact isClosed_Icc.preimage e0.continuous) hball
  refine ⟨⟨fun i ↦ ?_, fun i ↦ by fin_cases i <;> exact LocallyLipschitz.const _⟩, hcp,
    fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact LocallyLipschitz.const _
    · let e0 : NodeState (fun _ : Fin 3 ↦ 1) 0 →L[ℝ] ℝ :=
        (EuclideanSpace.proj (0 : Fin 1)).toContinuousLinearMap
      let e2 : NodeState (fun _ : Fin 3 ↦ 1) 2 →L[ℝ] ℝ :=
        (EuclideanSpace.proj (0 : Fin 1)).toContinuousLinearMap
      let D₁ : OneHopState starCounterNet.graph (fun _ : Fin 3 ↦ 1) 1 →L[ℝ]
          NodeState (fun _ : Fin 3 ↦ 1) 1 :=
        piLpMkCLM fun _ ↦
          e0.comp ((inNeighborStateCoordProj starCounterNet.graph (fun _ ↦ 1) 1
            ⟨0, star_in_01⟩).comp (oneHopSnd starCounterNet.graph (fun _ ↦ 1) 1)) +
          e2.comp ((inNeighborStateCoordProj starCounterNet.graph (fun _ ↦ 1) 1
            ⟨2, star_in_21⟩).comp (oneHopSnd starCounterNet.graph (fun _ ↦ 1) 1))
      have heq : starCounterNet.drift 1 = fun x_oh ↦ D₁ x_oh - WithLp.toLp 2 fun _ ↦ 1 := by
        funext x_oh; apply PiLp.ext; intro idx; fin_cases idx
        change ((WithLp.snd x_oh).ofLp ⟨0, star_in_01⟩).ofLp 0 +
          ((WithLp.snd x_oh).ofLp ⟨2, star_in_21⟩).ofLp 0 - 1 = (D₁ x_oh).ofLp 0 - 1
        have hd1 : (D₁ x_oh).ofLp 0 =
            ((WithLp.snd x_oh).ofLp ⟨0, star_in_01⟩).ofLp 0 +
            ((WithLp.snd x_oh).ofLp ⟨2, star_in_21⟩).ofLp 0 := by
          dsimp only [D₁]
          rw [piLpMkCLM_apply]
          simp [e0, e2]
        rw [hd1]
      change LocallyLipschitz (starCounterNet.drift 1)
      rw [heq]; exact D₁.lipschitzWith.locallyLipschitz.sub (LocallyLipschitz.const _)
    · exact LocallyLipschitz.const _
  · refine ⟨WithLp.toLp 2 fun _ ↦ 1, fun ⟨k, hk⟩ ↦ ?_⟩
    have hk1 : k = 1 := by simpa [starCounterGraph] using (mem_outNeighbors_iff.mp hk).2.1
    subst hk1
    have hcoeff := (starNode1_eval.2 (twoHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState)
      0).1 ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr hk⟩
    have h1 : outCouplingCoeff starCounterNet starBarriers starInitState i ⟨1, hk⟩ =
        WithLp.toLp 2 fun _ ↦ 1 := hcoeff
    rw [h1, PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]; simp
  · fin_cases i
    · refine ⟨?_, 0, by simp [starCounterNet], ?_⟩
      · change 0 ≤ starBarriers 0 (starInitState 0)
        simp [starBarriers, starInitState]
      · change 0 ≤ ccbfPsi1 starCounterNet 0 (starBarriers 0) id
          (oneHopProj starCounterNet.graph (fun _ ↦ 1) 0 starInitState) 0
        rw [h0.1]; simp [starInitState]
    · refine ⟨?_, 0, by simp [starCounterNet], ?_⟩
      · change 0 ≤ starBarriers 1 (starInitState 1)
        simp [starBarriers, starInitState]; norm_num
      · change 0 ≤ ccbfPsi1 starCounterNet 1 (starBarriers 1) id
          (oneHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState) 0
        rw [starNode1_eval.1]; simp [starInitState]; norm_num
    · refine ⟨?_, 0, by simp [starCounterNet], ?_⟩
      · change 0 ≤ starBarriers 2 (starInitState 2)
        simp [starBarriers, starInitState]
      · change 0 ≤ ccbfPsi1 starCounterNet 2 (starBarriers 2) id
          (oneHopProj starCounterNet.graph (fun _ ↦ 1) 2 starInitState) 0
        rw [h2.1]; simp [starInitState]
  · intro hterm
    let u_safe : NetControl (fun _ : Fin 3 ↦ 1) := WithLp.toLp 2 fun i ↦ match i with
      | 0 => 0 | 1 => 0 | 2 => WithLp.toLp 2 fun _ ↦ 1 / 2
    refine hterm ⟨u_safe, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simp [u_safe, starCounterNet]
      · simp [u_safe, starCounterNet]
      · simp [u_safe, starCounterNet]; norm_num
    rw [ccbfPsi2_eq_grouped]
    rcases i with ⟨i, hi⟩; interval_cases i
    · rw [Finset.sum_eq_zero (fun j _ ↦ by
        exfalso; have hj := (mem_inNeighbors_iff.mp j.2).2
        simp [starCounterNet, starCounterGraph] at hj), zero_add]
      change 0 ≤ ccbfSelfCapability starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
        (twoHopProj starCounterGraph (fun _ ↦ 1) 0 starInitState) (u_safe 0)
      rw [star_eval_all.1]; simp [u_safe]
    · have hfin : (Finset.univ : Finset (inNeighbors starCounterNet.graph 1)) =
          {⟨0, star_in_01⟩, ⟨2, star_in_21⟩} := by
        ext ⟨j, hj⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        fin_cases j <;> simp [starCounterNet, starCounterGraph] at hj ⊢
      have hc0 := (starNode1_eval.2
        (twoHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState) 0).1 ⟨0, star_in_01⟩
      have hc2 := (starNode1_eval.2
        (twoHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState) 0).1 ⟨2, star_in_21⟩
      change 0 ≤ (∑ j : inNeighbors starCounterNet.graph 1,
          ⟪ccbfCouplingCoeff starCounterNet 1 (starBarriers 1)
            (twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1
              (twoHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState)) j,
            inNeighborControlProj starCounterNet.graph (fun _ ↦ 1) 1 u_safe j⟫_ℝ) +
        ccbfSelfCapability starCounterNet 1 (starBarriers 1) (fun _ ↦ 0) id id
          (twoHopProj starCounterGraph (fun _ ↦ 1) 1 starInitState) (u_safe 1)
      rw [hfin, Finset.sum_pair (by intro h; exact absurd (congrArg Subtype.val h) (by decide)),
        hc0, hc2, star_eval_all.2.1]
      simp [inNeighborControlProj_apply, u_safe, PiLp.inner_apply, Finset.univ_unique]; norm_num
    · rw [Finset.sum_eq_zero (fun j _ ↦ by
        exfalso; have hj := (mem_inNeighbors_iff.mp j.2).2
        simp [starCounterNet, starCounterGraph] at hj), zero_add]
      change 0 ≤ ccbfSelfCapability starCounterNet 2 (starBarriers 2) (fun _ ↦ 0) id id
        (twoHopProj starCounterGraph (fun _ ↦ 1) 2 starInitState) (u_safe 2)
      rw [star_eval_all.2.2]; simp [u_safe]

/-- Maximum capability at node `0` of `starCounterNet` over `[a, b]` (`a ≤ b`). -/
lemma star_maxCap_0 {a b : ℝ} (hab : a ≤ b) :
    maxCapability starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
      (twoHopProj starCounterGraph (fun _ ↦ 1) 0 starInitState) {u | u 0 ∈ Icc a b} =
      1 / 8 - 2 * a := by
  change maxCapability starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
    (twoHopProj starCounterNet.graph (fun _ ↦ 1) 0 starInitState) {u | u 0 ∈ Icc a b} = _
  rw [maxCapability_def]
  refine IsGreatest.csSup_eq ⟨⟨WithLp.toLp 2 fun _ ↦ a,
    show (WithLp.toLp 2 fun _ : Fin 1 ↦ a) 0 ∈ Icc a b by simp [hab], ?_⟩,
    fun _ ⟨u, hu, he⟩ ↦ ?_⟩
  · change ccbfSelfCapability starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
      (twoHopProj starCounterGraph (fun _ ↦ 1) 0 starInitState) _ = _
    rw [star_eval_all.1]
  · rw [← he]; change ccbfSelfCapability starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
      (twoHopProj starCounterGraph (fun _ ↦ 1) 0 starInitState) u ≤ _
    rw [star_eval_all.1]; linarith [hu.1]

/-- Maximum capability at center node `1` of `starCounterNet` over any nonempty set `S`. -/
lemma star_maxCap_1 {S : Set (NodeControl (fun _ ↦ 1) 1)} (hS : S.Nonempty) :
    maxCapability starCounterNet 1 (starBarriers 1) (fun _ ↦ 0) id id
      (twoHopProj starCounterGraph (fun _ ↦ 1) 1 starInitState) S = -1 / 2 := by
  change maxCapability starCounterNet 1 (starBarriers 1) (fun _ ↦ 0) id id
    (twoHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState) S = _
  rw [maxCapability_def]; obtain ⟨u₀, hu₀⟩ := hS
  refine IsGreatest.csSup_eq ⟨⟨u₀, hu₀, ?_⟩, fun _ ⟨u, _, he⟩ ↦ ?_⟩
  · change ccbfSelfCapability starCounterNet 1 (starBarriers 1) (fun _ ↦ 0) id id
      (twoHopProj starCounterGraph (fun _ ↦ 1) 1 starInitState) u₀ = _
    exact star_eval_all.2.1 u₀
  · rw [← he]; change ccbfSelfCapability starCounterNet 1 (starBarriers 1) (fun _ ↦ 0) id id
      (twoHopProj starCounterGraph (fun _ ↦ 1) 1 starInitState) u ≤ _
    rw [star_eval_all.2.1]

/-- Maximum capability at node `2` of `starCounterNet` over `[a, b]` (`a ≤ b`). -/
lemma star_maxCap_2 {a b : ℝ} (hab : a ≤ b) :
    maxCapability starCounterNet 2 (starBarriers 2) (fun _ ↦ 0) id id
      (twoHopProj starCounterGraph (fun _ ↦ 1) 2 starInitState) {u | u 0 ∈ Icc a b} =
      2 - 2 * a := by
  change maxCapability starCounterNet 2 (starBarriers 2) (fun _ ↦ 0) id id
    (twoHopProj starCounterNet.graph (fun _ ↦ 1) 2 starInitState) {u | u 0 ∈ Icc a b} = _
  rw [maxCapability_def]
  refine IsGreatest.csSup_eq ⟨⟨WithLp.toLp 2 fun _ ↦ a,
    show (WithLp.toLp 2 fun _ : Fin 1 ↦ a) 0 ∈ Icc a b by simp [hab], ?_⟩,
    fun _ ⟨u, hu, he⟩ ↦ ?_⟩
  · change ccbfSelfCapability starCounterNet 2 (starBarriers 2) (fun _ ↦ 0) id id
      (twoHopProj starCounterGraph (fun _ ↦ 1) 2 starInitState) _ = _
    rw [star_eval_all.2.2]
  · rw [← he]; change ccbfSelfCapability starCounterNet 2 (starBarriers 2) (fun _ ↦ 0) id id
      (twoHopProj starCounterGraph (fun _ ↦ 1) 2 starInitState) u ≤ _
    rw [star_eval_all.2.2]; linarith [hu.1]

/-- Outgoing coupling vector at leaf node `0` of `starCounterNet` equals `1`. -/
lemma star_outCoeff_0 (k : outNeighbors starCounterGraph 0) :
    outCouplingCoeff starCounterNet starBarriers starInitState 0 k = WithLp.toLp 2 fun _ ↦ 1 := by
  rcases k with ⟨k, hk⟩
  have hk1 : k = 1 := by simpa [starCounterGraph] using (mem_outNeighbors_iff.mp hk).2.1
  subst hk1
  exact (starNode1_eval.2
    (twoHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState) 0).1
    ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr hk⟩

/-- Outgoing coupling vector at leaf node `2` of `starCounterNet` equals `1`. -/
lemma star_outCoeff_2 (k : outNeighbors starCounterGraph 2) :
    outCouplingCoeff starCounterNet starBarriers starInitState 2 k = WithLp.toLp 2 fun _ ↦ 1 := by
  rcases k with ⟨k, hk⟩
  have hk1 : k = 1 := by simpa [starCounterGraph] using (mem_outNeighbors_iff.mp hk).2.1
  subst hk1
  exact (starNode1_eval.2
    (twoHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState) 0).1
    ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr hk⟩

private lemma star_halfspace_leaf {i : Fin 3} (ha : ∀ k : outNeighbors starCounterGraph i,
      outCouplingCoeff starCounterNet starBarriers starInitState i k = WithLp.toLp 2 fun _ ↦ 1)
    (hk1 : (1 : Fin 3) ∈ outNeighbors starCounterGraph i) (r m : ℝ)
    (cbar_out delta_out : outNeighbors starCounterGraph i → ℝ)
    (hco : ∀ k, cbar_out k = r) (hdo : ∀ k, delta_out k = m) :
    allNeighborHalfspaces starCounterGraph i
      (outCouplingCoeff starCounterNet starBarriers starInitState i)
      (fun k ↦ cbar_out k + delta_out k) = {u | -(r + m) ≤ u 0} := by
  ext u
  change u ∈ allNeighborHalfspaces starCounterGraph i
      (fun k ↦ outCouplingCoeff starCounterNet starBarriers starInitState i k)
      (fun k ↦ cbar_out k + delta_out k) ↔ _
  rw [mem_allNeighborHalfspaces_iff]
  constructor
  · intro hu; have h1 := hu ⟨1, hk1⟩
    rw [ha, PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton, hco, hdo] at h1
    simp only [RCLike.inner_apply, conj_trivial, mul_one] at h1
    change 0 ≤ u 0 + (r + m) at h1
    change -(r + m) ≤ u 0
    linarith
  · intro hu k; rw [ha, PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton, hco, hdo]
    simp only [RCLike.inner_apply, conj_trivial, mul_one]
    have hu' : -(r + m) ≤ u 0 := hu
    change 0 ≤ u 0 + (r + m)
    linarith

/-- Exact `coordinateStep` evaluation at a leaf node when `a ≤ -(r + m) ≤ b` (feasible branch). -/
lemma star_coord_leaf_ge {i : Fin 3} (ha : ∀ k : outNeighbors starCounterGraph i,
      outCouplingCoeff starCounterNet starBarriers starInitState i k = WithLp.toLp 2 fun _ ↦ 1)
    (hk1 : (1 : Fin 3) ∈ outNeighbors starCounterGraph i)
    {a b r m : ℝ} (har : a ≤ -(r + m)) (hrb : -(r + m) ≤ b)
    (cbar_out delta_out : outNeighbors starCounterGraph i → ℝ)
    (hco : ∀ k, cbar_out k = r) (hdo : ∀ k, delta_out k = m) :
    coordinateStep {u : NodeControl (fun _ ↦ 1) i | u 0 ∈ Icc a b}
      (outCouplingCoeff starCounterNet starBarriers starInitState i) cbar_out delta_out =
      { controlSet := {u | u 0 ∈ Icc (-(r + m)) b},
        reqOut := fun _ ↦ r + m, adjOut := fun _ ↦ 0 } := by
  classical
  have hH := star_halfspace_leaf ha hk1 r m cbar_out delta_out hco hdo
  have hne : ({u : NodeControl (fun _ ↦ 1) i | u 0 ∈ Icc a b} ∩
      allNeighborHalfspaces starCounterGraph i
        (outCouplingCoeff starCounterNet starBarriers starInitState i)
        (fun k ↦ cbar_out k + delta_out k)).Nonempty := by
    rw [hH]
    exact ⟨WithLp.toLp 2 fun _ ↦ -(r + m),
      ⟨⟨by simpa using har, by simpa using hrb⟩, by simp⟩⟩
  change coordinateStep {u : NodeControl (fun _ ↦ 1) i | u 0 ∈ Icc a b}
      (fun k : outNeighbors starCounterGraph i ↦
        outCouplingCoeff starCounterNet starBarriers starInitState i k) cbar_out delta_out = _
  rw [coordinateStep_of_nonempty hne, hH]
  refine congrArg₂ (CoordinateOutcome.mk · · (fun _ ↦ 0)) ?_ ?_
  · ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_Icc]
    exact ⟨fun ⟨⟨_, hb⟩, hr⟩ ↦ ⟨hr, hb⟩, fun ⟨hr, hb⟩ ↦ ⟨⟨le_trans har hr, hb⟩, hr⟩⟩
  · funext k; rw [hco, hdo]

/-- Exact `coordinateStep` evaluation at a leaf node when `b < -(r + m)` (compromise branch). -/
lemma star_coord_leaf_gt {i : Fin 3} (ha : ∀ k : outNeighbors starCounterGraph i,
      outCouplingCoeff starCounterNet starBarriers starInitState i k = WithLp.toLp 2 fun _ ↦ 1)
    (hk1 : (1 : Fin 3) ∈ outNeighbors starCounterGraph i)
    {a b r m : ℝ} (hab : a ≤ b) (hbr : b < -(r + m))
    (cbar_out delta_out : outNeighbors starCounterGraph i → ℝ)
    (hco : ∀ k, cbar_out k = r) (hdo : ∀ k, delta_out k = m) :
    coordinateStep {u : NodeControl (fun _ ↦ 1) i | u 0 ∈ Icc a b}
      (outCouplingCoeff starCounterNet starBarriers starInitState i) cbar_out delta_out =
      { controlSet := {WithLp.toLp 2 fun _ ↦ b}
        reqOut := fun _ ↦ -b
        adjOut := fun _ ↦ -(b + r + m) } := by
  classical
  let U : Set (NodeControl (fun _ ↦ 1) i) := {u | u 0 ∈ Icc a b}
  let H := allNeighborHalfspaces starCounterGraph i
    (outCouplingCoeff starCounterNet starBarriers starInitState i)
    (fun k ↦ cbar_out k + delta_out k)
  have hH : H = {u | -(r + m) ≤ u 0} := star_halfspace_leaf ha hk1 r m cbar_out delta_out hco hdo
  have hdisj : ¬ (U ∩ H).Nonempty := by
    rw [hH]; rintro ⟨u, ⟨hu1, hu2⟩⟩; exact absurd hu2 (not_le_of_gt (lt_of_le_of_lt hu1.2 hbr))
  have hne : U.Nonempty := ⟨WithLp.toLp 2 fun _ ↦ b, ⟨hab, le_rfl⟩⟩
  have hcp : IsCompact U := by
    let K := (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm ''
      (Set.pi Set.univ fun _ : Fin 1 ↦ Icc a b)
    have hKcp : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.continuous
    have hKU : U = K := by
      ext u; simp only [U, K, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
        forall_true_left, Fin.forall_fin_one]
      exact ⟨fun h ↦ ⟨fun _ ↦ u 0, h, by ext j; fin_cases j; rfl⟩,
        fun ⟨f, hf, hfu⟩ ↦ by subst hfu; exact hf⟩
    rw [hKU]; exact hKcp
  have hspec := closestHullPoint_spec hne hcp (H := H)
  have hmem : closestHullPoint U H 0 ≤ b := hspec.1.2
  have htgt_mem : (WithLp.toLp 2 fun _ ↦ b) ∈ U := ⟨hab, le_rfl⟩
  have hH_ne : H.Nonempty := by rw [hH]; exact ⟨WithLp.toLp 2 fun _ ↦ -(r + m), by simp⟩
  have hinf_ub : Metric.infDist (WithLp.toLp 2 fun _ ↦ b) H ≤ -(r + m) - b := by
    refine (Metric.infDist_le_dist_of_mem (x := WithLp.toLp 2 fun _ ↦ b)
      (show (WithLp.toLp 2 fun _ ↦ -(r + m)) ∈ H by rw [hH]; simp)).trans_eq ?_
    rw [dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ b)) -
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ -(r + m)))‖ ^ 2 = (-(r + m) - b) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Finset.sum_singleton]; simp; ring
    nlinarith [norm_nonneg ((WithLp.toLp 2 (fun _ : Fin 1 ↦ b)) -
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ -(r + m)))), hbr]
  have hinf_lb : -(r + m) - closestHullPoint U H 0 ≤ Metric.infDist (closestHullPoint U H) H :=
    (Metric.le_infDist hH_ne).mpr fun v hv ↦ by
      rw [hH] at hv
      have hdv : v 0 - closestHullPoint U H 0 ≤ dist (closestHullPoint U H) v := by
        rw [dist_comm, dist_eq_norm]
        have hsq : (v 0 - closestHullPoint U H 0) ^ 2 = ‖v - closestHullPoint U H‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Finset.sum_singleton]; simp
        nlinarith [norm_nonneg (v - closestHullPoint U H), hbr, hmem, hv]
      change -(r + m) ≤ v 0 at hv
      linarith
  have hubar : closestHullPoint U H = WithLp.toLp 2 fun _ ↦ b := by
    have hle := (hspec.2 _ htgt_mem).trans hinf_ub
    ext idx; fin_cases idx
    change (closestHullPoint U H) 0 = b
    exact le_antisymm hmem (by linarith)
  change coordinateStep U (fun k : outNeighbors starCounterGraph i ↦
      outCouplingCoeff starCounterNet starBarriers starInitState i k) cbar_out delta_out = _
  rw [coordinateStep_of_not_nonempty hdisj]
  dsimp only
  have hadj : ∀ k : outNeighbors starCounterGraph i,
      coordAdjustment (outCouplingCoeff starCounterNet starBarriers starInitState i k)
        (cbar_out k) (delta_out k) (closestHullPoint U H) = -(b + r + m) := fun k ↦ by
    rw [hubar, coordAdjustment_def, ha, PiLp.inner_apply, Finset.univ_unique,
      Finset.sum_singleton, hco, hdo]
    simp only [RCLike.inner_apply, conj_trivial, mul_one]
    exact max_eq_right (by linarith)
  change CoordinateOutcome.mk {closestHullPoint U H}
    (fun k ↦ cbar_out k + delta_out k +
      coordAdjustment (outCouplingCoeff starCounterNet starBarriers starInitState i k)
        (cbar_out k) (delta_out k) (closestHullPoint U H))
    (fun k ↦
      coordAdjustment (outCouplingCoeff starCounterNet starBarriers starInitState i k)
        (cbar_out k) (delta_out k) (closestHullPoint U H)) = _
  rw [hubar]
  congr 1
  · funext k; rw [← hubar, hadj k, hco, hdo]; ring
  · funext k; rw [← hubar]; exact hadj k

/-- Exact `coordinateStep` evaluation at center node `1` (which has no outgoing neighbors). -/
lemma star_coord_mid {U1 : Set (NodeControl (fun _ ↦ 1) 1)} (hne : U1.Nonempty)
    (cbar_out delta_out : outNeighbors starCounterGraph 1 → ℝ) :
    coordinateStep U1 (outCouplingCoeff starCounterNet starBarriers starInitState 1)
      cbar_out delta_out =
      { controlSet := U1
        reqOut := fun k ↦ False.elim (by
          have hk := (mem_outNeighbors_iff.mp k.2).2
          have hk1 : k.1 = 1 := by simpa [starCounterGraph] using hk.1
          exact (mem_outNeighbors_iff.mp k.2).1 hk1)
        adjOut := fun _ ↦ 0 } := by
  classical
  have hempty : IsEmpty (outNeighbors starCounterGraph 1) :=
    ⟨fun k ↦ by
      have hk := (mem_outNeighbors_iff.mp k.2).2
      have hk1 : k.1 = 1 := by simpa [starCounterGraph] using hk.1
      exact (mem_outNeighbors_iff.mp k.2).1 hk1⟩
  have hH : allNeighborHalfspaces starCounterGraph 1
      (outCouplingCoeff starCounterNet starBarriers starInitState 1)
      (fun k ↦ cbar_out k + delta_out k) = Set.univ := by
    ext u
    change u ∈ allNeighborHalfspaces starCounterGraph 1
        (fun k ↦ outCouplingCoeff starCounterNet starBarriers starInitState 1 k)
        (fun k ↦ cbar_out k + delta_out k) ↔ _
    rw [mem_allNeighborHalfspaces_iff]
    simp only [Set.mem_univ, iff_true]
    intro k; exact (hempty.false k).elim
  have hne' : (U1 ∩ allNeighborHalfspaces starCounterGraph 1
      (outCouplingCoeff starCounterNet starBarriers starInitState 1)
      (fun k ↦ cbar_out k + delta_out k)).Nonempty := by
    rw [hH, Set.inter_univ]; exact hne
  change coordinateStep U1 (fun k : outNeighbors starCounterGraph 1 ↦
      outCouplingCoeff starCounterNet starBarriers starInitState 1 k) cbar_out delta_out = _
  rw [coordinateStep_of_nonempty hne', hH, Set.inter_univ]
  exact congrArg (CoordinateOutcome.mk U1 · (fun _ ↦ 0)) (funext fun k ↦ (hempty.false k).elim)

/-- Coupling $\ell^1$ responsibility weights at `starInitState` on `starCounterNet`:
`w 1 0 = 1`, `w 1 2 = 1`, and their sum over `inNeighbors starCounterGraph 1` equals `2`. -/
lemma star_w_vals (w : ∀ i, inNeighbors starCounterGraph i → ℝ)
    (hw : w = fun i ↦ couplingL1Weight starCounterNet i (starBarriers i)
      (oneHopProj starCounterGraph (fun _ ↦ 1) i starInitState)) :
    w 1 ⟨0, star_in_01⟩ = 1 ∧ w 1 ⟨2, star_in_21⟩ = 1 ∧
      ∑ l : inNeighbors starCounterGraph 1, w 1 l = 2 := by
  have hw0 : w 1 ⟨0, star_in_01⟩ = 1 := by
    have hc := (starNode1_eval.2 (twoHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState)
      0).1 ⟨0, star_in_01⟩
    subst hw
    change l1NormVec (ccbfCouplingCoeff starCounterNet 1 (starBarriers 1)
      (oneHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState) ⟨0, star_in_01⟩) = 1
    rw [show oneHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState =
      twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1
        (twoHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState) from rfl, hc, l1NormVec_def]
    simp
  have hw2 : w 1 ⟨2, star_in_21⟩ = 1 := by
    have hc := (starNode1_eval.2 (twoHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState)
      0).1 ⟨2, star_in_21⟩
    subst hw
    change l1NormVec (ccbfCouplingCoeff starCounterNet 1 (starBarriers 1)
      (oneHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState) ⟨2, star_in_21⟩) = 1
    rw [show oneHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState =
      twoHopToOneHop starCounterNet.graph (fun _ ↦ 1) 1
        (twoHopProj starCounterNet.graph (fun _ ↦ 1) 1 starInitState) from rfl, hc, l1NormVec_def]
    simp
  have hfin : (Finset.univ : Finset (inNeighbors starCounterGraph 1)) =
      {⟨0, star_in_01⟩, ⟨2, star_in_21⟩} := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    fin_cases j <;> simp [starCounterGraph] at hj ⊢
  refine ⟨hw0, hw2, ?_⟩
  rw [hfin, Finset.sum_pair (by intro h; exact absurd (congrArg Subtype.val h) (by decide)),
    hw0, hw2]; norm_num

/-- **Compact greedy source-node trapping witness**: on `starCounterNet` at `starInitState`, all
control sets $\mathcal{U}_i = [0, 1]$ are compact and convex, coupling vectors are weakly
non-interfering, the initial state lies in $\mathcal{C}_i^1 \cap \mathcal{C}_i^2$, and the state is
not terminally infeasible; yet for every inner fuel `K + 1` and outer fuel `τ + 1`, the guarded
outer loop `collabSafetyOuterLoop` keeps node `0` locked in $\overline{\mathcal{U}}_0 = [1/4, 1]$
with $\delta_0 = -3/8 < 0$ and never halts safe. -/
theorem thm2_compact_greedy_counterexample (K τ : ℕ) :
    IsLocallyLipschitzNetwork starCounterNet ∧
    (∀ i, IsAdmissibleControlSet (starCounterNet.controlSet i) ∧
      IsCompact (starCounterNet.controlSet i)) ∧
    (∀ i, IsWeaklyNonInterferingAt starCounterNet starBarriers starInitState i) ∧
    (∀ i, oneHopProj starCounterGraph (fun _ ↦ 1) i starInitState ∈
      ccbfSet1 starCounterNet i (starBarriers i) ∩
        ccbfSet2 starCounterNet i (starBarriers i) id (starCounterNet.controlSet i)) ∧
    ¬ IsTerminallyInfeasibleState starCounterNet starBarriers (fun _ _ ↦ 0) (fun _ ↦ id)
      (fun _ ↦ id) starInitState ∧
    let w := fun i ↦ couplingL1Weight starCounterNet i (starBarriers i)
      (oneHopProj starCounterGraph (fun _ ↦ 1) i starInitState)
    let st := collabSafetyOuterLoop starCounterNet starBarriers (fun _ _ ↦ 0) (fun _ ↦ id)
      (fun _ ↦ id) starInitState starCounterNet.controlSet w (K + 1) (τ + 1)
      (initCollabNetworkState starCounterNet)
    st.deltas 0 = -3 / 8 ∧ st.deltas 0 < 0 ∧
      st.controlSets 0 = {u | u 0 ∈ Icc (1 / 4 : ℝ) 1} ∧
      ∀ u_0 ∈ st.controlSets 0, ∀ u_nb : InNeighborControl starCounterGraph (fun _ ↦ 1) 0,
        ccbfPsi2 starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
          (twoHopProj starCounterGraph (fun _ ↦ 1) 0 starInitState) u_0 u_nb < 0 := by
  refine ⟨star_standing_hyps.1, star_standing_hyps.2.1, star_standing_hyps.2.2.1,
    star_standing_hyps.2.2.2.1, star_standing_hyps.2.2.2.2, ?_⟩
  intro w st
  obtain ⟨hw0, hw2, hsum_w⟩ := star_w_vals w rfl
  let step := collabSafetyStep starCounterNet starBarriers (fun _ _ ↦ 0) (fun _ ↦ id) (fun _ ↦ id)
    starInitState starCounterNet.controlSet w (K + 1)
  have hk01 : (1 : Fin 3) ∈ outNeighbors starCounterGraph 0 := by simp [starCounterGraph]
  have hk21 : (1 : Fin 3) ∈ outNeighbors starCounterGraph 2 := by simp [starCounterGraph]
  have hinv : ∀ m : ℕ,
      let sm := step^[m + 1] (initCollabNetworkState starCounterNet)
      sm.controlSets 0 = {u | u 0 ∈ Icc (1 / 4 : ℝ) 1} ∧
      sm.controlSets 1 = {u | u 0 ∈ Icc (0 : ℝ) 1} ∧
      sm.controlSets 2 = {u | u 0 ∈ Icc (1 / 4 : ℝ) 1} ∧
      sm.reqIn 1 ⟨0, star_in_01⟩ = -1 / 4 ∧ sm.reqIn 1 ⟨2, star_in_21⟩ = -1 / 4 ∧
      (∀ k, sm.reqOut 0 k = -1 / 4) ∧ (∀ k, sm.reqOut 2 k = -1 / 4) ∧
      sm.deltas 0 = -3 / 8 := by
    intro m
    induction m with
    | zero =>
      classical
      let cbar0 : Fin 3 → ℝ := fun i ↦ maxCapability starCounterNet i (starBarriers i)
        (fun _ ↦ 0) id id (twoHopProj starCounterNet.graph (fun _ ↦ 1) i starInitState)
        ((initCollabNetworkState starCounterNet).controlSets i)
      have hc1 : cbar0 1 = -1 / 2 :=
        star_maxCap_1 ⟨0, by simp⟩
      let st0' : CollabNetworkState starCounterNet.graph (fun _ ↦ 1) :=
        { initCollabNetworkState starCounterNet with
          constrainedIn := fun _ ↦ ∅, iterCount := fun _ ↦ 1 }
      have hu : Finset.univ.filter (fun l : inNeighbors starCounterNet.graph 1 ↦
          l.1 ∉ st0'.constrainedIn 1) = Finset.univ := by ext l; simp [st0']
      have hw0' : w 1 ⟨0, star_in_01⟩ = 1 := hw0
      have hw2' : w 1 ⟨2, star_in_21⟩ = 1 := hw2
      have hmsg0 : collabDeltaMsg st0' cbar0 w 1 ⟨0, star_in_01⟩ = -1 / 4 := by
        rw [collabDeltaMsg_of_notMem (by simp [st0']), hu, responsibilityShare_def,
          responsibilityDeficit_def, hc1]
        simp only [st0', initCollabNetworkState_reqIn, Finset.sum_const_zero, sub_zero,
          Finset.univ_eq_attach]
        rw [show (∑ x ∈ (inNeighbors starCounterNet.graph 1).attach, w 1 ↑x) =
          ∑ l : inNeighbors starCounterGraph 1, w 1 l from rfl, hsum_w, hw0']
        norm_num
      have hmsg2 : collabDeltaMsg st0' cbar0 w 1 ⟨2, star_in_21⟩ = -1 / 4 := by
        rw [collabDeltaMsg_of_notMem (by simp [st0']), hu, responsibilityShare_def,
          responsibilityDeficit_def, hc1]
        simp only [st0', initCollabNetworkState_reqIn, Finset.sum_const_zero, sub_zero,
          Finset.univ_eq_attach]
        rw [show (∑ x ∈ (inNeighbors starCounterNet.graph 1).attach, w 1 ↑x) =
          ∑ l : inNeighbors starCounterGraph 1, w 1 l from rfl, hsum_w, hw2']
        norm_num
      have hcoord0 : coordinateStep (starCounterNet.controlSet 0)
          (outCouplingCoeff starCounterNet starBarriers starInitState 0) (st0'.reqOut 0)
          (fun k : outNeighbors starCounterNet.graph 0 ↦ collabDeltaMsg st0' cbar0 w k.1
            ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩) =
          { controlSet := {u | u 0 ∈ Icc (1 / 4 : ℝ) 1},
            reqOut := fun _ ↦ -1 / 4, adjOut := fun _ ↦ 0 } := by
        have heq := star_coord_leaf_ge star_outCoeff_0 hk01 (a := 0) (b := 1) (r := 0)
          (m := -1 / 4) (by norm_num) (by norm_num) (st0'.reqOut 0)
          (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
            ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)
          (fun _ ↦ rfl)
          (fun ⟨k, hk⟩ ↦ by
            have hk1 : k = 1 := by simpa [starCounterGraph] using (mem_outNeighbors_iff.mp hk).2.1
            subst hk1; exact hmsg0)
        refine heq.trans ?_
        congr 1
        · ext u; simp only [Set.mem_ofPred_eq, mem_Icc]; norm_num
        · funext _; norm_num
      have hcoord2 : coordinateStep (starCounterNet.controlSet 2)
          (outCouplingCoeff starCounterNet starBarriers starInitState 2) (st0'.reqOut 2)
          (fun k : outNeighbors starCounterNet.graph 2 ↦ collabDeltaMsg st0' cbar0 w k.1
            ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩) =
          { controlSet := {u | u 0 ∈ Icc (1 / 4 : ℝ) 1},
            reqOut := fun _ ↦ -1 / 4, adjOut := fun _ ↦ 0 } := by
        have heq := star_coord_leaf_ge star_outCoeff_2 hk21 (a := 0) (b := 1) (r := 0)
          (m := -1 / 4) (by norm_num) (by norm_num) (st0'.reqOut 2)
          (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
            ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)
          (fun _ ↦ rfl)
          (fun ⟨k, hk⟩ ↦ by
            have hk1 : k = 1 := by simpa [starCounterGraph] using (mem_outNeighbors_iff.mp hk).2.1
            subst hk1; exact hmsg2)
        refine heq.trans ?_
        congr 1
        · ext u; simp only [Set.mem_ofPred_eq, mem_Icc]; norm_num
        · funext _; norm_num
      have hcoord1 := star_coord_mid (U1 := starCounterNet.controlSet 1)
        ⟨0, by simp [starCounterNet]⟩ (st0'.reqOut 1)
        (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
          ⟨1, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)
      have hnoAdj : collabRoundNoAdj starCounterNet.controlSet
          (outCouplingCoeff starCounterNet starBarriers starInitState) cbar0 w st0' := by
        intro i k; fin_cases i
        · change (coordinateStep (starCounterNet.controlSet 0)
            (outCouplingCoeff starCounterNet starBarriers starInitState 0) (st0'.reqOut 0)
            (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
              ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).adjOut _ = 0
          rw [hcoord0]
        · exfalso; have hk := (mem_outNeighbors_iff.mp k.2).2
          have hk1 : k.1 = 1 := by simpa [starCounterNet, starCounterGraph] using hk.1
          exact (mem_outNeighbors_iff.mp k.2).1 hk1
        · change (coordinateStep (starCounterNet.controlSet 2)
            (outCouplingCoeff starCounterNet starBarriers starInitState 2) (st0'.reqOut 2)
            (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
              ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).adjOut _ = 0
          rw [hcoord2]
      rw [Function.iterate_one]
      dsimp only [step]
      rw [collabSafetyStep_def]
      dsimp only
      have hcb0 : (fun i ↦ maxCapability starCounterNet i (starBarriers i) (fun _ ↦ 0) id id
          (twoHopProj starCounterNet.graph (fun _ ↦ 1) i starInitState)
          ((initCollabNetworkState starCounterNet).controlSets i)) = cbar0 := rfl
      have hst0' : CollabNetworkState.mk
          (initCollabNetworkState starCounterNet).controlSets
          (initCollabNetworkState starCounterNet).reqIn
          (initCollabNetworkState starCounterNet).reqOut
          (fun _ ↦ ∅)
          (initCollabNetworkState starCounterNet).deltas
          (fun i ↦ (initCollabNetworkState starCounterNet).iterCount i + 1) = st0' := rfl
      rw [hcb0, hst0', collaborateLoop_succ_pos (Or.inl hnoAdj)]
      have hcs0_eq : (collaborateRound starCounterNet.controlSet
          (outCouplingCoeff starCounterNet starBarriers starInitState) cbar0 w st0').controlSets 0 =
          {u | u 0 ∈ Icc (1 / 4 : ℝ) 1} := by
        change (coordinateStep (starCounterNet.controlSet 0)
          (outCouplingCoeff starCounterNet starBarriers starInitState 0) (st0'.reqOut 0)
          (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
            ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).controlSet = _
        rw [hcoord0]
      refine ⟨hcs0_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change (coordinateStep (starCounterNet.controlSet 1)
          (outCouplingCoeff starCounterNet starBarriers starInitState 1) (st0'.reqOut 1)
          (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
            ⟨1, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).controlSet = _
        exact (congrArg CoordinateOutcome.controlSet hcoord1).trans rfl
      · change (coordinateStep (starCounterNet.controlSet 2)
          (outCouplingCoeff starCounterNet starBarriers starInitState 2) (st0'.reqOut 2)
          (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
            ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).controlSet = _
        rw [hcoord2]
      · change st0'.reqIn 1 ⟨0, star_in_01⟩ + collabDeltaMsg st0' cbar0 w 1 ⟨0, star_in_01⟩ +
          (coordinateStep (starCounterNet.controlSet 0)
            (outCouplingCoeff starCounterNet starBarriers starInitState 0) (st0'.reqOut 0)
            (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
              ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).adjOut
            ⟨1, mem_inNeighbors_iff_mem_outNeighbors.mp star_in_01⟩ = -1 / 4
        rw [hcoord0, hmsg0]; simp [st0']
      · change st0'.reqIn 1 ⟨2, star_in_21⟩ + collabDeltaMsg st0' cbar0 w 1 ⟨2, star_in_21⟩ +
          (coordinateStep (starCounterNet.controlSet 2)
            (outCouplingCoeff starCounterNet starBarriers starInitState 2) (st0'.reqOut 2)
            (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
              ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).adjOut
            ⟨1, mem_inNeighbors_iff_mem_outNeighbors.mp star_in_21⟩ = -1 / 4
        rw [hcoord2, hmsg2]; simp [st0']
      · intro k
        change (coordinateStep (starCounterNet.controlSet 0)
          (outCouplingCoeff starCounterNet starBarriers starInitState 0) (st0'.reqOut 0)
          (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
            ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).reqOut k = -1 / 4
        rw [hcoord0]
      · intro k
        change (coordinateStep (starCounterNet.controlSet 2)
          (outCouplingCoeff starCounterNet starBarriers starInitState 2) (st0'.reqOut 2)
          (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
            ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).reqOut k = -1 / 4
        rw [hcoord2]
      · change responsibilityDeficit 0 (maxCapability starCounterNet 0 (starBarriers 0)
          (fun _ ↦ 0) id id (twoHopProj starCounterGraph (fun _ ↦ 1) 0 starInitState)
          ((collaborateRound starCounterNet.controlSet
            (outCouplingCoeff starCounterNet starBarriers starInitState) cbar0 w st0').controlSets
            0)) _ = -3 / 8
        rw [hcs0_eq, responsibilityDeficit_def, star_maxCap_0 (by norm_num),
          Finset.sum_eq_zero (fun j _ ↦ by
            exfalso; have hj := (mem_inNeighbors_iff.mp j.2).2
            simp [starCounterNet, starCounterGraph] at hj)]
        norm_num
    | succ m ih =>
      classical
      rcases ih with ⟨h0s, h1s, h2s, hr0, hr2, ho0, ho2, _⟩
      let sm := step^[m + 1] (initCollabNetworkState starCounterNet)
      rw [Function.iterate_succ_apply' step (m + 1) _]
      let cbarm : Fin 3 → ℝ := fun i ↦ maxCapability starCounterNet i (starBarriers i)
        (fun _ ↦ 0) id id (twoHopProj starCounterNet.graph (fun _ ↦ 1) i starInitState)
        (sm.controlSets i)
      have hcb1 : cbarm 1 = -1 / 2 := by dsimp [cbarm]; rw [h1s]; exact star_maxCap_1 ⟨0, by simp⟩
      have hdel1 : responsibilityDeficit 1 (cbarm 1) (sm.reqIn 1) = 0 := by
        rw [responsibilityDeficit_def, hcb1]
        have hfin : (Finset.univ : Finset (inNeighbors starCounterNet.graph 1)) =
            {⟨0, star_in_01⟩, ⟨2, star_in_21⟩} := by
          ext ⟨j, hj⟩
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          fin_cases j <;> simp [starCounterNet, starCounterGraph] at hj ⊢
        rw [hfin, Finset.sum_pair (by intro h; exact absurd (congrArg Subtype.val h) (by decide)),
          hr0, hr2]; norm_num
      let sm' : CollabNetworkState starCounterNet.graph (fun _ ↦ 1) :=
        { sm with constrainedIn := fun _ ↦ ∅, iterCount := fun i ↦ sm.iterCount i + 1 }
      have hmsg_zero : ∀ j : inNeighbors starCounterNet.graph 1,
          collabDeltaMsg sm' cbarm w 1 j = 0 := fun j ↦ by
        by_cases hj : j.1 ∈ sm'.constrainedIn 1
        · exact collabDeltaMsg_of_mem hj
        · rw [collabDeltaMsg_of_notMem hj]
          have h0 : responsibilityDeficit 1 (cbarm 1) (sm.reqIn 1) = 0 := hdel1
          change responsibilityShare _ (responsibilityDeficit 1 (cbarm 1) (sm.reqIn 1)) (w 1) j = 0
          rw [h0, responsibilityShare_def]; simp
      have hcoord0 : coordinateStep (starCounterNet.controlSet 0)
          (outCouplingCoeff starCounterNet starBarriers starInitState 0) (sm'.reqOut 0)
          (fun k : outNeighbors starCounterNet.graph 0 ↦ collabDeltaMsg sm' cbarm w k.1
            ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩) =
          { controlSet := {u | u 0 ∈ Icc (1 / 4 : ℝ) 1},
            reqOut := fun _ ↦ -1 / 4, adjOut := fun _ ↦ 0 } := by
        have heq := star_coord_leaf_ge star_outCoeff_0 hk01 (a := 0) (b := 1) (r := -1 / 4)
          (m := 0) (by norm_num) (by norm_num) (sm'.reqOut 0)
          (fun k ↦ collabDeltaMsg sm' cbarm w k.1
            ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)
          (fun k ↦ ho0 k) (fun ⟨k, hk⟩ ↦ by
            have hk1 : k = 1 := by simpa [starCounterGraph] using (mem_outNeighbors_iff.mp hk).2.1
            subst hk1; exact hmsg_zero _)
        refine heq.trans ?_
        congr 1
        · ext u; simp only [Set.mem_ofPred_eq, mem_Icc]; norm_num
        · funext _; norm_num
      have hcoord2 : coordinateStep (starCounterNet.controlSet 2)
          (outCouplingCoeff starCounterNet starBarriers starInitState 2) (sm'.reqOut 2)
          (fun k : outNeighbors starCounterNet.graph 2 ↦ collabDeltaMsg sm' cbarm w k.1
            ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩) =
          { controlSet := {u | u 0 ∈ Icc (1 / 4 : ℝ) 1},
            reqOut := fun _ ↦ -1 / 4, adjOut := fun _ ↦ 0 } := by
        have heq := star_coord_leaf_ge star_outCoeff_2 hk21 (a := 0) (b := 1) (r := -1 / 4)
          (m := 0) (by norm_num) (by norm_num) (sm'.reqOut 2)
          (fun k ↦ collabDeltaMsg sm' cbarm w k.1
            ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)
          (fun k ↦ ho2 k) (fun ⟨k, hk⟩ ↦ by
            have hk1 : k = 1 := by simpa [starCounterGraph] using (mem_outNeighbors_iff.mp hk).2.1
            subst hk1; exact hmsg_zero _)
        refine heq.trans ?_
        congr 1
        · ext u; simp only [Set.mem_ofPred_eq, mem_Icc]; norm_num
        · funext _; norm_num
      have hcoord1 := star_coord_mid (U1 := starCounterNet.controlSet 1)
        ⟨0, by simp [starCounterNet]⟩ (sm'.reqOut 1)
        (fun k ↦ collabDeltaMsg sm' cbarm w k.1
          ⟨1, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)
      have hnoAdj : collabRoundNoAdj starCounterNet.controlSet
          (outCouplingCoeff starCounterNet starBarriers starInitState) cbarm w sm' := by
        intro i k; fin_cases i
        · change (coordinateStep (starCounterNet.controlSet 0)
            (outCouplingCoeff starCounterNet starBarriers starInitState 0) (sm'.reqOut 0)
            (fun k ↦ collabDeltaMsg sm' cbarm w k.1
              ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).adjOut _ = 0
          rw [hcoord0]
        · exfalso; have hk := (mem_outNeighbors_iff.mp k.2).2
          have hk1 : k.1 = 1 := by simpa [starCounterNet, starCounterGraph] using hk.1
          exact (mem_outNeighbors_iff.mp k.2).1 hk1
        · change (coordinateStep (starCounterNet.controlSet 2)
            (outCouplingCoeff starCounterNet starBarriers starInitState 2) (sm'.reqOut 2)
            (fun k ↦ collabDeltaMsg sm' cbarm w k.1
              ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).adjOut _ = 0
          rw [hcoord2]
      have hloop : collaborateLoop starCounterNet.controlSet
          (outCouplingCoeff starCounterNet starBarriers starInitState) cbarm w (K + 1) sm' =
          collaborateRound starCounterNet.controlSet
            (outCouplingCoeff starCounterNet starBarriers starInitState) cbarm w sm' :=
        collaborateLoop_succ_pos (Or.inl hnoAdj)
      dsimp only [step]
      rw [collabSafetyStep_def]
      dsimp only
      have hcbm : (fun i ↦ maxCapability starCounterNet i (starBarriers i) (fun _ ↦ 0) id id
          (twoHopProj starCounterNet.graph (fun _ ↦ 1) i starInitState)
          (sm.controlSets i)) = cbarm := rfl
      have hsm' : CollabNetworkState.mk sm.controlSets sm.reqIn sm.reqOut (fun _ ↦ ∅)
          sm.deltas (fun i ↦ sm.iterCount i + 1) = sm' := rfl
      rw [hcbm, hsm', hloop]
      have hcs0_eq : (collaborateRound starCounterNet.controlSet
          (outCouplingCoeff starCounterNet starBarriers starInitState) cbarm w sm').controlSets 0 =
          {u | u 0 ∈ Icc (1 / 4 : ℝ) 1} := by
        change (coordinateStep (starCounterNet.controlSet 0)
          (outCouplingCoeff starCounterNet starBarriers starInitState 0) (sm'.reqOut 0)
          (fun k ↦ collabDeltaMsg sm' cbarm w k.1
            ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).controlSet = _
        rw [hcoord0]
      refine ⟨hcs0_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change (coordinateStep (starCounterNet.controlSet 1)
          (outCouplingCoeff starCounterNet starBarriers starInitState 1) (sm'.reqOut 1)
          (fun k ↦ collabDeltaMsg sm' cbarm w k.1
            ⟨1, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).controlSet = _
        exact (congrArg CoordinateOutcome.controlSet hcoord1).trans rfl
      · change (coordinateStep (starCounterNet.controlSet 2)
          (outCouplingCoeff starCounterNet starBarriers starInitState 2) (sm'.reqOut 2)
          (fun k ↦ collabDeltaMsg sm' cbarm w k.1
            ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).controlSet = _
        rw [hcoord2]
      · change sm'.reqIn 1 ⟨0, star_in_01⟩ + collabDeltaMsg sm' cbarm w 1 ⟨0, star_in_01⟩ +
          (coordinateStep (starCounterNet.controlSet 0)
            (outCouplingCoeff starCounterNet starBarriers starInitState 0) (sm'.reqOut 0)
            (fun k ↦ collabDeltaMsg sm' cbarm w k.1
              ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).adjOut
            ⟨1, mem_inNeighbors_iff_mem_outNeighbors.mp star_in_01⟩ = -1 / 4
        rw [hcoord0, hmsg_zero]
        change sm.reqIn 1 ⟨0, star_in_01⟩ + 0 + 0 = -1 / 4; rw [hr0]; norm_num
      · change sm'.reqIn 1 ⟨2, star_in_21⟩ + collabDeltaMsg sm' cbarm w 1 ⟨2, star_in_21⟩ +
          (coordinateStep (starCounterNet.controlSet 2)
            (outCouplingCoeff starCounterNet starBarriers starInitState 2) (sm'.reqOut 2)
            (fun k ↦ collabDeltaMsg sm' cbarm w k.1
              ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).adjOut
            ⟨1, mem_inNeighbors_iff_mem_outNeighbors.mp star_in_21⟩ = -1 / 4
        rw [hcoord2, hmsg_zero]
        change sm.reqIn 1 ⟨2, star_in_21⟩ + 0 + 0 = -1 / 4; rw [hr2]; norm_num
      · intro k
        change (coordinateStep (starCounterNet.controlSet 0)
          (outCouplingCoeff starCounterNet starBarriers starInitState 0) (sm'.reqOut 0)
          (fun k ↦ collabDeltaMsg sm' cbarm w k.1
            ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).reqOut k = -1 / 4
        rw [hcoord0]
      · intro k
        change (coordinateStep (starCounterNet.controlSet 2)
          (outCouplingCoeff starCounterNet starBarriers starInitState 2) (sm'.reqOut 2)
          (fun k ↦ collabDeltaMsg sm' cbarm w k.1
            ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).reqOut k = -1 / 4
        rw [hcoord2]
      · change responsibilityDeficit 0 (maxCapability starCounterNet 0 (starBarriers 0)
          (fun _ ↦ 0) id id (twoHopProj starCounterGraph (fun _ ↦ 1) 0 starInitState)
          ((collaborateRound starCounterNet.controlSet
            (outCouplingCoeff starCounterNet starBarriers starInitState) cbarm w sm').controlSets
            0)) _ = -3 / 8
        rw [hcs0_eq, responsibilityDeficit_def, star_maxCap_0 (by norm_num),
          Finset.sum_eq_zero (fun j _ ↦ by
            exfalso; have hj := (mem_inNeighbors_iff.mp j.2).2
            simp [starCounterNet, starCounterGraph] at hj)]
        norm_num
  have hloop_eq_iter : ∀ r m : ℕ,
      collabSafetyOuterLoop starCounterNet starBarriers (fun _ _ ↦ 0) (fun _ ↦ id)
        (fun _ ↦ id) starInitState starCounterNet.controlSet w (K + 1) r
        (step^[m] (initCollabNetworkState starCounterNet)) =
      step^[m + r] (initCollabNetworkState starCounterNet) := by
    intro r
    induction r with
    | zero => intro m; simp
    | succ r ihr =>
      intro m
      have hstep_m : step (step^[m] (initCollabNetworkState starCounterNet)) =
          step^[m + 1] (initCollabNetworkState starCounterNet) :=
        (Function.iterate_succ_apply' step m _).symm
      have hneg_m : ¬ ∀ i : Fin 3, 0 ≤
          (step (step^[m] (initCollabNetworkState starCounterNet))).deltas i := by
        intro hnonneg
        have hd0 : (step^[m + 1] (initCollabNetworkState starCounterNet)).deltas 0 = -3 / 8 :=
          (hinv m).2.2.2.2.2.2.2
        have h0 := hnonneg 0
        rw [hstep_m, hd0] at h0
        linarith
      rw [collabSafetyOuterLoop_succ_neg hneg_m]
      change collabSafetyOuterLoop starCounterNet starBarriers (fun _ _ ↦ 0) (fun _ ↦ id)
          (fun _ ↦ id) starInitState starCounterNet.controlSet w (K + 1) r
          (step (step^[m] (initCollabNetworkState starCounterNet))) = _
      rw [hstep_m, ihr (m + 1)]
      exact congrArg (fun k ↦ step^[k] (initCollabNetworkState starCounterNet)) (by omega)
  have hst_eq : st = step^[τ + 1] (initCollabNetworkState starCounterNet) := by
    simpa only [st, Function.iterate_zero_apply, zero_add] using hloop_eq_iter (τ + 1) 0
  have hcur := hinv τ
  have hdelta0 : st.deltas 0 = -3 / 8 := by rw [hst_eq]; exact hcur.2.2.2.2.2.2.2
  have hset0 : st.controlSets 0 = {u | u 0 ∈ Icc (1 / 4 : ℝ) 1} := by rw [hst_eq]; exact hcur.1
  refine ⟨hdelta0, by linarith, hset0, fun u_0 hu_0 u_nb ↦ ?_⟩
  let u_nb' : InNeighborControl starCounterNet.graph (fun _ ↦ 1) 0 :=
    WithLp.toLp 2 fun j ↦ u_nb.ofLp ⟨j.1, j.2⟩
  change ccbfPsi2 starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
    (twoHopProj starCounterNet.graph (fun _ ↦ 1) 0 starInitState) u_0 u_nb' < 0
  rw [ccbfPsi2_eq_grouped, Finset.sum_eq_zero (fun j _ ↦ by
    exfalso; have hj := (mem_inNeighbors_iff.mp j.2).2
    simp [starCounterNet, starCounterGraph] at hj), zero_add]
  change ccbfSelfCapability starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
    (twoHopProj starCounterGraph (fun _ ↦ 1) 0 starInitState) u_0 < 0
  rw [star_eval_all.1, hset0] at *; linarith [hu_0.1]

end Theorem2Counterexamples

end Papers.arxiv_2310_03289
