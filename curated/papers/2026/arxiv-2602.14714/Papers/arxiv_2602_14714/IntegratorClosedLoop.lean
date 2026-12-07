module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Navid Noroozi, "Distributed Multi-Step Model Predictive Control for Consensus",
arXiv:2602.14714 (v1), https://arxiv.org/abs/2602.14714. Original paper copyright (c) 2026 Navid
Noroozi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2602_14714.LinearIntegrators

/-!
# Closed-Loop Lexicographic Trajectories and Unconditional Consensus for Linear Integrators

This module constructs closed-loop distributed multi-step MPC trajectories and unconditional
asymptotic consensus guarantees for the three linear dynamical models in Section 8 of
*Distributed Multi-Step Model Predictive Control for Consensus*
(Navid Noroozi, `arXiv:2602.14714`), using standard Lean axioms:

1. **General discrete-time LTI agents (Corollary 1)**: recursive
   existence of primary-optimal (Algorithm 2) and feasible lexicographic DMPC trajectories from
   arbitrary feasible initial states under controllability and steering-slack conditions
   `(L1)`–`(L2)`.
2. **Single-integrator dynamics (Corollary 2)**:
   recursive existence of primary-optimal and feasible lexicographic DMPC trajectories from
   arbitrary initial states for $M \ge \max\{1, \lceil V(z_0) / u_{\min} \rceil\}$, the
   explicit continuous one-step primary-optimal selection map `singleIntegratorPrimaryMap` when
   $M = 1$ and $R = I$, unconditional asymptotic consensus for $M = 1$ primary-optimal DMPC, and
   unconditional asymptotic consensus for the barycenter-steering DMPC trajectory for any
   $M \ge \max\{1, \lceil V(z_0) / u_{\min} \rceil\}$.
3. **Double-integrator dynamics (Corollary 3)**:
   velocity-bounded terminal sets `doubleIntegratorBoundedVelTerminalSet` and their compactness,
   recursive existence of velocity-bounded lexicographic DMPC trajectories under the repaired
   horizon $M \ge \max\{2, \lceil 2 v_{\max} / u_{\min} \rceil +
   2 \lceil \sqrt{(V_r(0) + \frac{M_1 + 1}{2} v_{\max}) / u_{\min}} \rceil\}$, and unconditional
   asymptotic position consensus for the three-phase rest-to-rest barycenter-steering trajectory.

## Main declarations

- **General LTI closed-loop producers and consensus (`namespace Dynamics`)**:
  `exists_lti_lexicographicDMPCTrajectory_primaryOptimal`,
  `exists_lti_lexicographicDMPCTrajectory_feasible`,
  `lti_lexicographicDMPC_achievesAsymptoticConsensus_uniform`,
  `lti_lexicographicDMPC_achievesAsymptoticConsensus_continuous`.
- **Single-integrator closed-loop producers and consensus (`namespace Dynamics`)**:
  `exists_singleIntegrator_lexicographicDMPCTrajectory_primaryOptimal`,
  `exists_singleIntegrator_lexicographicDMPCTrajectory_feasible`, `singleIntegratorPrimaryMap`,
  `continuous_singleIntegratorPrimaryMap`, `singleIntegratorPrimaryMap_mem_intrinsicInterior`,
  `isOCPPrimaryOptimal_singleIntegrator_M1`,
  `primaryOptimalTerminalSet_singleIntegrator_M1_eq_singleton`,
  `singleIntegrator_primaryOptimal_M1_achievesAsymptoticConsensus`,
  `singleIntegrator_barycenter_achievesAsymptoticConsensus`,
  `singleIntegrator_lexicographicDMPC_achievesAsymptoticConsensus_uniform`,
  `singleIntegrator_lexicographicDMPC_achievesAsymptoticConsensus_continuous`.
- **Double-integrator closed-loop producers and consensus (`namespace Dynamics`)**:
  `IsDoubleIntegratorBoundedVelOCPFeasible`, `doubleIntegratorBoundedVelTerminalSet`,
  `isCompact_doubleIntegratorFeasibleTerminalSet`,
  `isCompact_doubleIntegratorBoundedVelTerminalSet`,
  `exists_doubleIntegrator_lexicographicDMPCTrajectory`,
  `doubleIntegrator_restToRest_achievesAsymptoticConsensus`,
  `doubleIntegrator_lexicographicDMPC_achievesAsymptoticConsensus_uniform`,
  `doubleIntegrator_lexicographicDMPC_achievesAsymptoticConsensus_continuous`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2602_14714

namespace Dynamics

private lemma continuous_localBarycenter_pt {ℓ d : ℕ} (H : _root_.Digraph (Fin ℓ)) (i : Fin ℓ) :
    Continuous (fun x : AgentState ℓ d ↦ localBarycenter H x i) := by
  let _ := Classical.decRel H.Adj
  have heq : (fun x : AgentState ℓ d ↦ localBarycenter H x i) =
      fun x ↦ ((H.closedInNeighbors i).card : ℝ)⁻¹ • ∑ k ∈ H.closedInNeighbors i, x k :=
    funext fun x ↦ localBarycenter_def H x i
  rw [heq]
  refine (continuous_const (y := ((H.closedInNeighbors i).card : ℝ)⁻¹)).smul ?_
  have hsum : ∀ s : Finset (Fin ℓ), Continuous (fun x : AgentState ℓ d ↦ ∑ k ∈ s, x k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (PiLp.continuous_apply 2 _ a).add ih
  exact hsum (H.closedInNeighbors i)

private lemma isClosed_globalHull_subset {ℓ d : ℕ} (z₀ : AgentState ℓ d) :
    IsClosed {x : AgentState ℓ d | globalHull x ⊆ globalHull z₀} := by
  have heq : {x : AgentState ℓ d | globalHull x ⊆ globalHull z₀} =
      ⋂ i : Fin ℓ, {x : AgentState ℓ d | x i ∈ globalHull z₀} := by
    ext x; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h i ↦ h (subset_convexHull ℝ _ ⟨i, rfl⟩), fun h ↦ ?_⟩
    rw [globalHull_def]
    exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) (convex_convexHull ℝ _)
  rw [heq]
  exact isClosed_iInter fun i ↦
    (isCompact_globalHull z₀).isClosed.preimage (PiLp.continuous_apply 2 _ i)

private lemma achievesAsymptoticConsensus_of_continuous_on_closed {ℓ d B : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B)
    {K : Set (AgentState ℓ d)} (hK : IsClosed K) (z₀ : AgentState ℓ d) (hz₀K : z₀ ∈ K)
    {Φ : _root_.Digraph (Fin ℓ) → AgentState ℓ d → AgentState ℓ d}
    (hcont : ∀ H, Continuous (Φ H)) (hhull : ∀ H x i, Φ H x i ∈ localHull H x i)
    (hK_inv : ∀ H x, x ∈ K → Φ H x ∈ K)
    (hri : ∀ H x i, x ∈ K → (localHull H x i).Nontrivial →
      Φ H x i ∈ intrinsicInterior ℝ (localHull H x i))
    {z : ℕ → AgentState ℓ d} (hz0 : z 0 = z₀) (hz : ∀ j, z (j + 1) = Φ (G j) (z j)) :
    (∀ j, z j ∈ K) ∧ AchievesAsymptoticConsensus z := by
  have hzK : ∀ j, z j ∈ K := fun j ↦ by
    induction j with
    | zero => rw [hz0]; exact hz₀K
    | succ j ih => rw [hz j]; exact hK_inv (G j) (z j) ih
  let t : AgentState ℓ d → ℝ := fun x ↦ Metric.infDist x K / (1 + Metric.infDist x K)
  have ht_cont : Continuous t := (Metric.continuous_infDist_pt K).div
    (continuous_const.add (Metric.continuous_infDist_pt K))
    fun x ↦ by linarith [Metric.infDist_nonneg (x := x) (s := K)]
  have ht_nn : ∀ x, 0 ≤ t x := fun x ↦
    div_nonneg Metric.infDist_nonneg (by linarith [Metric.infDist_nonneg (x := x) (s := K)])
  have ht_lt1 : ∀ x, t x < 1 := fun x ↦
    (div_lt_one (by linarith [Metric.infDist_nonneg (x := x) (s := K)])).2 (by linarith)
  have ht_zero : ∀ x, x ∈ K → t x = 0 := fun x hx ↦ by
    dsimp only [t]; rw [(hK.mem_iff_infDist_zero ⟨z₀, hz₀K⟩).1 hx, zero_div]
  let Ψ : _root_.Digraph (Fin ℓ) → AgentState ℓ d → AgentState ℓ d := fun H x ↦
    WithLp.toLp 2 fun i ↦ (1 - t x) • Φ H x i + t x • localBarycenter H x i
  have hΨ_cont : ∀ H, Continuous (Ψ H) := fun H ↦
    (PiLp.continuous_toLp 2 _).comp (continuous_pi_iff.2 fun i ↦
      ((continuous_const.sub ht_cont).smul ((PiLp.continuous_apply 2 _ i).comp (hcont H))).add
        (ht_cont.smul (continuous_localBarycenter_pt H i)))
  have hΨ_hull : ∀ H x i, Ψ H x i ∈ localHull H x i := fun H x i ↦
    (convex_localHull H x i) (hhull H x i) (localBarycenter_mem_localHull H x i)
      (sub_nonneg.2 (ht_lt1 x).le) (ht_nn x) (sub_add_cancel 1 (t x))
  have hΨ_ri : ∀ H x i, (localHull H x i).Nontrivial →
      Ψ H x i ∈ intrinsicInterior ℝ (localHull H x i) := fun H x i hnt ↦ by
    by_cases hxK : x ∈ K
    · have hEq : Ψ H x i = Φ H x i := by simp [Ψ, ht_zero x hxK]
      rw [hEq]; exact hri H x i hxK hnt
    · have hd_pos : 0 < Metric.infDist x K :=
        lt_of_le_of_ne Metric.infDist_nonneg fun h ↦
          hxK ((hK.mem_iff_infDist_zero ⟨z₀, hz₀K⟩).2 h.symm)
      have htx_pos : 0 < t x := div_pos hd_pos (by linarith)
      have hseg : Ψ H x i ∈ openSegment ℝ (localBarycenter H x i) (Φ H x i) :=
        ⟨t x, 1 - t x, htx_pos, sub_pos.2 (ht_lt1 x), by ring,
          by dsimp only [Ψ]; rw [add_comm]⟩
      exact Convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        (convex_localHull H x i) (localBarycenter_mem_intrinsicInterior_localHull H x i)
        (subset_intrinsicClosure (hhull H x i)) hseg
  have hz_Ψ : ∀ j, z (j + 1) = Ψ (G j) (z j) := fun j ↦ by
    rw [hz j]; ext i; simp [Ψ, ht_zero (z j) (hzK j)]
  exact ⟨hzK, achievesAsymptoticConsensus_of_continuous_strictConvexity hℓ hG
    hΨ_cont hΨ_hull hΨ_ri hz_Ψ⟩

/-! ## 1. General Discrete-Time LTI Closed-Loop Lexicographic Producers -/

section LTIClosedLoop

variable {ℓ d m : ℕ}

private lemma continuous_ltiDynamics (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) :
    Continuous (Function.uncurry (ltiDynamics A B)) := by
  have heq : Function.uncurry (ltiDynamics A B) =
      fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
        Matrix.toEuclideanLin A p.1 + Matrix.toEuclideanLin B p.2 :=
    funext fun p ↦ ltiDynamics_def A B p.1 p.2
  rw [heq]
  exact ((LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanLin A)).comp continuous_fst).add
    ((LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanLin B)).comp continuous_snd)

/-- Primary-optimal LTI closed-loop existence: under controllability and steering slack, starting
from any feasible `(z₀, u₀)`, recursive lexicographic selection on `primaryOptimalTerminalSet`
produces a globally feasible, primary-optimal lexicographic DMPC trajectory `(z, u, u_prev)`. -/
theorem exists_lti_lexicographicDMPCTrajectory_primaryOptimal
    {G : ℕ → _root_.Digraph (Fin ℓ)} {A : Fin ℓ → Matrix (Fin d) (Fin d) ℝ}
    {B : Fin ℓ → Matrix (Fin d) (Fin m) ℝ} {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))} {Q : Fin ℓ → Matrix (Fin d) (Fin d) ℝ}
    {R : Fin ℓ → Matrix (Fin m) (Fin m) ℝ} {α : Fin ℓ → ℝ → ℝ} {M : ℕ} {r_u : Fin ℓ → ℝ}
    (hd : 0 < d) (hX : ∀ i, IsClosed (X i)) (hU : ∀ i, IsCompact (U i))
    (hrank : ∀ i, (Matrix.controllabilityBlockMatrix (A i) (B i) M).rank = d)
    (hr_u : ∀ i, 0 < r_u i) (z₀ : AgentState ℓ d) (u₀ : Fin ℓ → EuclideanSpace ℝ (Fin m))
    (hz₀X : ∀ i, z₀ i ∈ X i)
    (hsl : ∀ j x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, SatisfiesLTISteeringSlack (A i) (B i) (X i) (U i) M (x i)
        (localBarycenter (G j) x i) (localHull (G j) x i)
        (Matrix.minSingularValue (Matrix.controllabilityBlockMatrix (A i) (B i) M) * r_u i))
    (hα : ∀ i r, 0 ≤ r → 0 ≤ α i r) :
    ∃ (z : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin m))
      (u_prev : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin m)),
      z 0 = z₀ ∧ u_prev 0 = u₀ ∧
      (∀ j i, u_prev (j + 1) i =
        if h : 0 < M then u j i ⟨M - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else u_prev j i) ∧
      (∀ j, globalHull (z j) ⊆ globalHull z₀) ∧
      IsDMPCFeasibleTrajectory G (fun i ↦ ltiDynamics (A i) (B i)) X U α M z u ∧
      (∀ j i, IsOCPPrimaryOptimal (ltiDynamics (A i) (B i)) (X i) (U i) (Q i) (R i) (α i) M
        (z j i) (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i) (u j i)) ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        primaryOptimalTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (Q i) (R i) (α i) M
          (z j i) (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i)) :=
  exists_lexicographicDMPCTrajectory_primaryOptimal
    hX hU (fun i ↦ continuous_ltiDynamics (A i) (B i)) z₀ u₀ hz₀X fun j x hx_hull hx_X i ↦
      ⟨localBarycenter (G j) x i, (lti_isOCPFeasible_of_slack (G j) x i hd (hrank i) (hr_u i)
        (hsl j x hx_hull hx_X i) (hα i _ (norm_nonneg _))).2⟩

/-- Feasible-set LTI closed-loop existence: under controllability and steering slack, starting from
any feasible `z₀`, recursive lexicographic selection on `feasibleTerminalSet` produces a globally
feasible lexicographic DMPC trajectory `(z, u)` satisfying `SatisfiesMoreauStrictConvexity`. -/
theorem exists_lti_lexicographicDMPCTrajectory_feasible
    {G : ℕ → _root_.Digraph (Fin ℓ)} {A : Fin ℓ → Matrix (Fin d) (Fin d) ℝ}
    {B : Fin ℓ → Matrix (Fin d) (Fin m) ℝ} {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))} {α : Fin ℓ → ℝ → ℝ} {M : ℕ} {r_u : Fin ℓ → ℝ}
    (hd : 0 < d) (hX : ∀ i, IsClosed (X i)) (hU : ∀ i, IsCompact (U i))
    (hrank : ∀ i, (Matrix.controllabilityBlockMatrix (A i) (B i) M).rank = d)
    (hr_u : ∀ i, 0 < r_u i) (z₀ : AgentState ℓ d) (hz₀X : ∀ i, z₀ i ∈ X i)
    (hsl : ∀ j x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, SatisfiesLTISteeringSlack (A i) (B i) (X i) (U i) M (x i)
        (localBarycenter (G j) x i) (localHull (G j) x i)
        (Matrix.minSingularValue (Matrix.controllabilityBlockMatrix (A i) (B i) M) * r_u i))
    (hα : ∀ i r, 0 ≤ r → 0 ≤ α i r) :
    ∃ (z : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin m)),
      z 0 = z₀ ∧ (∀ j, globalHull (z j) ⊆ globalHull z₀) ∧
      IsDMPCFeasibleTrajectory G (fun i ↦ ltiDynamics (A i) (B i)) X U α M z u ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        feasibleTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (α i) M
          (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)) ∧
      SatisfiesMoreauStrictConvexity G z := by
  obtain ⟨z, u, hz0, hhull, htraj, hlex⟩ :=
    exists_lexicographicDMPCTrajectory_feasible
      hX hU (fun i ↦ continuous_ltiDynamics (A i) (B i)) z₀ hz₀X fun j x hx_hull hx_X i ↦
        ⟨localBarycenter (G j) x i, (lti_isOCPFeasible_of_slack (G j) x i hd (hrank i) (hr_u i)
          (hsl j x hx_hull hx_X i) (hα i _ (norm_nonneg _))).2⟩
  have hzX : ∀ j i, z j i ∈ X i := fun j i ↦ by
    cases j with
    | zero => rw [hz0]; exact hz₀X i
    | succ j => rw [(htraj j i).2]; exact (htraj j i).1.2.1.1
  have hri : ∀ j i, SatisfiesRIExistence (localHull (G j) (z j) i)
      (feasibleTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (α i) M
        (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)) :=
    fun j i ↦ lti_satisfiesRIExistence_feasible_of_slack (G j) (z j) i hd (hrank i) (hr_u i)
      (hsl j (z j) (hhull j) (hzX j) i) (hα i _ (norm_nonneg _))
  exact ⟨z, u, hz0, hhull, htraj, hlex,
    satisfiesMoreauStrictConvexity_of_lexicographicDMPC hlex hri⟩

/-- End-to-end LTI lexicographic DMPC asymptotic consensus under uniform positive
convex-combination weights from any feasible initial state `z₀`. -/
theorem lti_lexicographicDMPC_achievesAsymptoticConsensus_uniform {B_conn : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    {A : Fin ℓ → Matrix (Fin d) (Fin d) ℝ} {B : Fin ℓ → Matrix (Fin d) (Fin m) ℝ}
    {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))} {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))}
    {α : Fin ℓ → ℝ → ℝ} {M : ℕ} {r_u : Fin ℓ → ℝ}
    (hd : 0 < d) (hX : ∀ i, IsClosed (X i)) (hU : ∀ i, IsCompact (U i))
    (hrank : ∀ i, (Matrix.controllabilityBlockMatrix (A i) (B i) M).rank = d)
    (hr_u : ∀ i, 0 < r_u i) (z₀ : AgentState ℓ d) (hz₀X : ∀ i, z₀ i ∈ X i)
    (hsl : ∀ j x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, SatisfiesLTISteeringSlack (A i) (B i) (X i) (U i) M (x i)
        (localBarycenter (G j) x i) (localHull (G j) x i)
        (Matrix.minSingularValue (Matrix.controllabilityBlockMatrix (A i) (B i) M) * r_u i))
    (hα : ∀ i r, 0 ≤ r → 0 ≤ α i r) {μ : ℝ} (hμ : 0 < μ)
    (hw : ∀ j x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i ξ, IsLexicographicSelection (localHull (G j) x i)
        (feasibleTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (α i) M (x i)
          (localBarycenter (G j) x i) (localHull (G j) x i)) ξ →
        let _ := Classical.decRel (G j).Adj
        ∃ w : Fin ℓ → ℝ, (∀ k ∈ (G j).closedInNeighbors i, μ ≤ w k) ∧
          (∑ k ∈ (G j).closedInNeighbors i, w k = 1) ∧
          ξ = ∑ k ∈ (G j).closedInNeighbors i, w k • x k) :
    ∃ (z : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin m)),
      z 0 = z₀ ∧ (∀ j, globalHull (z j) ⊆ globalHull z₀) ∧
      IsDMPCFeasibleTrajectory G (fun i ↦ ltiDynamics (A i) (B i)) X U α M z u ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        feasibleTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (α i) M
          (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)) ∧
      SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z := by
  obtain ⟨z, u, hz0, hhull, htraj, hlex, hM_sc⟩ :=
    exists_lti_lexicographicDMPCTrajectory_feasible hd hX hU hrank hr_u z₀ hz₀X hsl hα
  have hzX : ∀ j i, z j i ∈ X i := fun j i ↦ by
    cases j with
    | zero => rw [hz0]; exact hz₀X i
    | succ j => rw [(htraj j i).2]; exact (htraj j i).1.2.1.1
  exact ⟨z, u, hz0, hhull, htraj, hlex, hM_sc,
    achievesAsymptoticConsensus_of_uniformMoreauStrictConvexity hℓ hG
      ⟨hμ, hM_sc.1, fun j i ↦ hw j (z j) (hhull j) (hzX j) i (z (j + 1) i) (hlex j i).2⟩⟩

/-- End-to-end LTI lexicographic DMPC asymptotic consensus under a continuous graph-dependent
selection law `Φ` from any feasible initial state `z₀`. -/
theorem lti_lexicographicDMPC_achievesAsymptoticConsensus_continuous {B_conn : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    {A : Fin ℓ → Matrix (Fin d) (Fin d) ℝ} {B : Fin ℓ → Matrix (Fin d) (Fin m) ℝ}
    {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))} {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))}
    {α : Fin ℓ → ℝ → ℝ} {M : ℕ} {r_u : Fin ℓ → ℝ}
    (hd : 0 < d) (hX : ∀ i, IsClosed (X i))
    (hrank : ∀ i, (Matrix.controllabilityBlockMatrix (A i) (B i) M).rank = d)
    (hr_u : ∀ i, 0 < r_u i) (z₀ : AgentState ℓ d) (hz₀X : ∀ i, z₀ i ∈ X i)
    (hsl : ∀ H x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, SatisfiesLTISteeringSlack (A i) (B i) (X i) (U i) M (x i)
        (localBarycenter H x i) (localHull H x i)
        (Matrix.minSingularValue (Matrix.controllabilityBlockMatrix (A i) (B i) M) * r_u i))
    (hα : ∀ i r, 0 ≤ r → 0 ≤ α i r)
    {Φ : _root_.Digraph (Fin ℓ) → AgentState ℓ d → AgentState ℓ d}
    (hcont : ∀ H, Continuous (Φ H)) (hhull_Φ : ∀ H x i, Φ H x i ∈ localHull H x i)
    (hsel : ∀ H x, globalHull x ⊆ globalHull z₀ → (∀ i, x i ∈ X i) →
      ∀ i, IsLexicographicSelection (localHull H x i)
        (feasibleTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (α i) M (x i)
          (localBarycenter H x i) (localHull H x i)) (Φ H x i)) :
    ∃ (z : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin m)),
      z 0 = z₀ ∧ (∀ j, z (j + 1) = Φ (G j) (z j)) ∧ (∀ j, globalHull (z j) ⊆ globalHull z₀) ∧
      IsDMPCFeasibleTrajectory G (fun i ↦ ltiDynamics (A i) (B i)) X U α M z u ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        feasibleTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (α i) M
          (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)) ∧
      SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z := by
  let K : Set (AgentState ℓ d) := {x | globalHull x ⊆ globalHull z₀ ∧ ∀ i, x i ∈ X i}
  have hK : IsClosed K := by
    have heq : K = {x | globalHull x ⊆ globalHull z₀} ∩ ⋂ i : Fin ℓ, {x | x i ∈ X i} := by
      ext x; simp [K]
    rw [heq]
    exact (isClosed_globalHull_subset z₀).inter
      (isClosed_iInter fun i ↦ (hX i).preimage (PiLp.continuous_apply 2 _ i))
  obtain ⟨z, hz0, hz_step⟩ :
      ∃ z : ℕ → AgentState ℓ d, z 0 = z₀ ∧ ∀ j, z (j + 1) = Φ (G j) (z j) :=
    ⟨updateTrajectory (fun j x ↦ Φ (G j) x) 0 z₀,
      updateTrajectory_zero _ 0 z₀, fun j ↦ by rw [updateTrajectory_succ, zero_add]⟩
  have hK_inv : ∀ H x, x ∈ K → Φ H x ∈ K := fun H x hx ↦
    ⟨(globalHull_subset_of_forall_mem_localHull H (hhull_Φ H x)).trans hx.1,
      fun i ↦ feasibleTerminalSet_subset_state _ _ _ _ _ _ _ _ (hsel H x hx.1 hx.2 i).1⟩
  have hri_K : ∀ H x i, x ∈ K → (localHull H x i).Nontrivial →
      Φ H x i ∈ intrinsicInterior ℝ (localHull H x i) := fun H x i hx hnt ↦
    lexicographicSelection_feasible_mem_intrinsicInterior hnt
      (lti_satisfiesRIExistence_feasible_of_slack H x i hd (hrank i) (hr_u i)
        (hsl H x hx.1 hx.2 i) (hα i _ (norm_nonneg _)))
      (hsel H x hx.1 hx.2 i)
  obtain ⟨hzK, hcons⟩ := achievesAsymptoticConsensus_of_continuous_on_closed hℓ hG hK z₀
    ⟨Subset.rfl, hz₀X⟩ hcont hhull_Φ hK_inv hri_K hz0 hz_step
  have hlex : IsLexicographicDMPCTrajectory G z (fun j i ↦
      feasibleTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (α i) M
        (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)) := fun j i ↦
    ⟨feasibleTerminalSet_subset_hull _ _ _ _ _ _ _ _,
      hz_step j ▸ hsel (G j) (z j) (hzK j).1 (hzK j).2 i⟩
  have hu_ex : ∀ j i, ∃ v : Fin M → EuclideanSpace ℝ (Fin m),
      IsOCPFeasible (ltiDynamics (A i) (B i)) (X i) (U i) (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i) v ∧
      agentRollout (ltiDynamics (A i) (B i)) (z j i) (extendControl v) M = z (j + 1) i :=
    fun j i ↦ mem_feasibleTerminalSet_iff.1 (hlex j i).2.1
  refine ⟨z, fun j i ↦ Classical.choose (hu_ex j i), hz0, hz_step, fun j ↦ (hzK j).1,
    fun j i ↦ ⟨(Classical.choose_spec (hu_ex j i)).1, (Classical.choose_spec (hu_ex j i)).2.symm⟩,
    hlex, ⟨fun j i ↦ hz_step j ▸ hhull_Φ (G j) (z j) i,
      fun j i hnt ↦ hz_step j ▸ hri_K (G j) (z j) i (hzK j) hnt⟩, hcons⟩

end LTIClosedLoop

/-! ## 2. Single-Integrator Closed-Loop Producers and Unconditional Consensus -/

section SingleIntegratorClosedLoop

variable {ℓ d : ℕ}

private lemma continuous_singleIntegratorDynamics :
    Continuous (Function.uncurry (singleIntegratorDynamics (d := d))) := by
  have heq : Function.uncurry (singleIntegratorDynamics (d := d)) =
      fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2 :=
    funext fun p ↦ singleIntegratorDynamics_def p.1 p.2
  rw [heq]
  exact continuous_add

private lemma isCompact_norm_le (r : ℝ) :
    IsCompact {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ r} := by
  have heq : {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ r} = Metric.closedBall 0 r := by
    ext v; simp [Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact isCompact_closedBall 0 r

private lemma disagreementDiam_le_of_globalHull_subset {z x : AgentState ℓ d}
    (h : globalHull x ⊆ globalHull z) : disagreementDiam x ≤ disagreementDiam z :=
  Metric.diam_mono h (isCompact_globalHull z).isBounded

/-- Primary-optimal single-integrator closed-loop existence: from arbitrary `(z₀, u₀)` and
`M ≥ singleIntegratorHorizon z₀ u_min`, recursive lexicographic selection on
`primaryOptimalTerminalSet` produces a globally feasible, primary-optimal trajectory
`(z, u, u_prev)` with nonincreasing diameter and automatic `SatisfiesRIExistence` on
`feasibleTerminalSet`. -/
theorem exists_singleIntegrator_lexicographicDMPCTrajectory_primaryOptimal
    {G : ℕ → _root_.Digraph (Fin ℓ)} {u_max : Fin ℓ → ℝ}
    {Q R : Fin ℓ → Matrix (Fin d) (Fin d) ℝ} {α : Fin ℓ → ℝ → ℝ} {M : ℕ}
    (z₀ : AgentState ℓ d) (u₀ : Fin ℓ → EuclideanSpace ℝ (Fin d))
    {u_min : ℝ} (hu_min : 0 < u_min) (hu_le : ∀ i, u_min ≤ u_max i)
    (hM : singleIntegratorHorizon z₀ u_min ≤ M) (hα : ∀ i r, 0 ≤ r → 0 ≤ α i r) :
    ∃ (z : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin d))
      (u_prev : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin d)),
      z 0 = z₀ ∧ u_prev 0 = u₀ ∧
      (∀ j i, u_prev (j + 1) i =
        if h : 0 < M then u j i ⟨M - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else u_prev j i) ∧
      (∀ j, disagreementDiam (z j) ≤ disagreementDiam z₀) ∧
      IsDMPCFeasibleTrajectory G (fun _ ↦ singleIntegratorDynamics) (fun _ ↦ Set.univ)
        (fun i ↦ {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i}) α M z u ∧
      (∀ j i, IsOCPPrimaryOptimal singleIntegratorDynamics Set.univ
        {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (Q i) (R i) (α i) M
        (z j i) (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i) (u j i)) ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        primaryOptimalTerminalSet singleIntegratorDynamics Set.univ
          {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (Q i) (R i) (α i) M
          (z j i) (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i)) ∧
      (∀ j i, SatisfiesRIExistence (localHull (G j) (z j) i)
        (feasibleTerminalSet singleIntegratorDynamics Set.univ
          {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (α i) M
          (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i))) := by
  obtain ⟨z, u, u_prev, hz0, hu0, huprev, hhull, htraj, hopt, hlex⟩ :=
    exists_lexicographicDMPCTrajectory_primaryOptimal
      (fun _ ↦ isClosed_univ) (fun i ↦ isCompact_norm_le (u_max i))
      (fun _ ↦ continuous_singleIntegratorDynamics) z₀ u₀ (fun _ ↦ trivial)
      fun j x hx_hull _ i ↦ ⟨localBarycenter (G j) x i,
        (singleIntegrator_isOCPFeasible_step (G j) z₀ x i hu_min (hu_le i) hM
          (disagreementDiam_le_of_globalHull_subset hx_hull) (hα i _ (norm_nonneg _))).2⟩
  have hdiam : ∀ j, disagreementDiam (z j) ≤ disagreementDiam z₀ :=
    fun j ↦ disagreementDiam_le_of_globalHull_subset (hhull j)
  exact ⟨z, u, u_prev, hz0, hu0, huprev, hdiam, htraj, hopt, hlex, fun j i ↦
    singleIntegrator_satisfiesRIExistence_feasible (G j) z₀ (z j) i hu_min (hu_le i) hM
      (hdiam j) (hα i _ (norm_nonneg _))⟩

/-- Feasible-set single-integrator closed-loop existence: from arbitrary `z₀` and
`M ≥ singleIntegratorHorizon z₀ u_min`, recursive lexicographic selection on `feasibleTerminalSet`
produces a globally feasible trajectory `(z, u)` satisfying `SatisfiesMoreauStrictConvexity`. -/
theorem exists_singleIntegrator_lexicographicDMPCTrajectory_feasible
    {G : ℕ → _root_.Digraph (Fin ℓ)} {u_max : Fin ℓ → ℝ} {α : Fin ℓ → ℝ → ℝ} {M : ℕ}
    (z₀ : AgentState ℓ d) {u_min : ℝ} (hu_min : 0 < u_min) (hu_le : ∀ i, u_min ≤ u_max i)
    (hM : singleIntegratorHorizon z₀ u_min ≤ M) (hα : ∀ i r, 0 ≤ r → 0 ≤ α i r) :
    ∃ (z : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin d)),
      z 0 = z₀ ∧ (∀ j, disagreementDiam (z j) ≤ disagreementDiam z₀) ∧
      IsDMPCFeasibleTrajectory G (fun _ ↦ singleIntegratorDynamics) (fun _ ↦ Set.univ)
        (fun i ↦ {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i}) α M z u ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        feasibleTerminalSet singleIntegratorDynamics Set.univ
          {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (α i) M
          (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)) ∧
      SatisfiesMoreauStrictConvexity G z := by
  obtain ⟨z, u, hz0, hhull, htraj, hlex⟩ :=
    exists_lexicographicDMPCTrajectory_feasible
      (fun _ ↦ isClosed_univ) (fun i ↦ isCompact_norm_le (u_max i))
      (fun _ ↦ continuous_singleIntegratorDynamics) z₀ (fun _ ↦ trivial)
      fun j x hx_hull _ i ↦ ⟨localBarycenter (G j) x i,
        (singleIntegrator_isOCPFeasible_step (G j) z₀ x i hu_min (hu_le i) hM
          (disagreementDiam_le_of_globalHull_subset hx_hull) (hα i _ (norm_nonneg _))).2⟩
  have hdiam : ∀ j, disagreementDiam (z j) ≤ disagreementDiam z₀ :=
    fun j ↦ disagreementDiam_le_of_globalHull_subset (hhull j)
  exact ⟨z, u, hz0, hdiam, htraj, hlex,
    satisfiesMoreauStrictConvexity_of_lexicographicDMPC hlex fun j i ↦
      singleIntegrator_satisfiesRIExistence_feasible (G j) z₀ (z j) i hu_min (hu_le i) hM
        (hdiam j) (hα i _ (norm_nonneg _))⟩

/-- Explicit one-step primary-optimal terminal state map for single-integrators with horizon
`M = 1`, `R = I`, and `u_prev = 0`, shrinking each agent radially toward its local barycenter
to distance `α_i(‖x_i - zbar_i‖)`. -/
@[expose] noncomputable def singleIntegratorPrimaryMap {ℓ d : ℕ} (α : Fin ℓ → ℝ → ℝ)
    (H : _root_.Digraph (Fin ℓ)) (x : AgentState ℓ d) : AgentState ℓ d :=
  WithLp.toLp 2 fun i ↦
    let zbar := localBarycenter H x i
    let r := ‖x i - zbar‖
    if r = 0 then zbar else zbar + (α i r / r) • (x i - zbar)
theorem singleIntegratorPrimaryMap_def {ℓ d : ℕ} (α : Fin ℓ → ℝ → ℝ)
    (H : _root_.Digraph (Fin ℓ)) (x : AgentState ℓ d) :
    singleIntegratorPrimaryMap α H x =
      WithLp.toLp 2 fun i ↦
        let zbar := localBarycenter H x i
        let r := ‖x i - zbar‖
        if r = 0 then zbar else zbar + (α i r / r) • (x i - zbar) := rfl
@[simp] theorem singleIntegratorPrimaryMap_apply {ℓ d : ℕ} (α : Fin ℓ → ℝ → ℝ)
    (H : _root_.Digraph (Fin ℓ)) (x : AgentState ℓ d) (i : Fin ℓ) :
    singleIntegratorPrimaryMap α H x i =
      let zbar := localBarycenter H x i
      let r := ‖x i - zbar‖
      if r = 0 then zbar else zbar + (α i r / r) • (x i - zbar) := rfl

private lemma singleIntegratorPrimaryMap_apply_eq_add {α : Fin ℓ → ℝ → ℝ}
    (H : _root_.Digraph (Fin ℓ)) (x : AgentState ℓ d) (i : Fin ℓ) :
    singleIntegratorPrimaryMap α H x i =
      x i + (if ‖x i - localBarycenter H x i‖ = 0 then 0
        else ((‖x i - localBarycenter H x i‖ - α i ‖x i - localBarycenter H x i‖) /
          ‖x i - localBarycenter H x i‖) • (localBarycenter H x i - x i)) := by
  rw [singleIntegratorPrimaryMap_apply]
  dsimp only
  set zbar := localBarycenter H x i
  set r := ‖x i - zbar‖
  split_ifs with hr
  · have hxi : x i = zbar := sub_eq_zero.1 (norm_eq_zero.1 hr)
    rw [hxi, add_zero]
  · have hsub : zbar - x i = -(x i - zbar) := by abel
    rw [hsub, smul_neg, sub_div, div_self hr, sub_smul, one_smul]
    abel

/-- For strict contraction functions `α_i ∈ K_∞` (`α_i(r) < r` for `r > 0`), the explicit
single-integrator primary-optimal map `singleIntegratorPrimaryMap α H` is continuous. -/
theorem continuous_singleIntegratorPrimaryMap (d : ℕ) {α : Fin ℓ → ℝ → ℝ}
    (hα : ∀ i, ODE.IsClassKInf (α i) ∧ ∀ r > 0, α i r < r) (H : _root_.Digraph (Fin ℓ)) :
    Continuous (singleIntegratorPrimaryMap (d := d) α H) := by
  have hcont_i : ∀ i : Fin ℓ, Continuous (fun y : AgentState ℓ d ↦
      singleIntegratorPrimaryMap α H y i) := by
    intro i
    rw [continuous_iff_continuousAt]
    intro x
    simp_rw [singleIntegratorPrimaryMap_apply_eq_add H _ i]
    refine (PiLp.continuous_apply 2 _ i).continuousAt.add ?_
    let d_vec : AgentState ℓ d → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ y i - localBarycenter H y i
    let r : AgentState ℓ d → ℝ := fun y ↦ ‖d_vec y‖
    have hd_cont : Continuous d_vec :=
      (PiLp.continuous_apply 2 _ i).sub (continuous_localBarycenter_pt H i)
    have hr_cont : Continuous r := hd_cont.norm
    have hα_cont : Continuous (fun y ↦ α i (r y)) :=
      (hα i).1.isClassK.continuousOn.comp_continuous hr_cont fun _ ↦ norm_nonneg _
    by_cases hrx : r x = 0
    · rw [ContinuousAt, ite_eq_left_iff.mpr fun h ↦ absurd hrx h]
      have hbound : ∀ y,
          ‖if r y = 0 then (0 : EuclideanSpace ℝ (Fin d))
            else ((r y - α i (r y)) / r y) • (localBarycenter H y i - y i)‖ ≤ r y := by
        intro y
        split_ifs with hry
        · simp [r]
        · have hry_pos : 0 < r y := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hry)
          have hα_nn : 0 ≤ α i (r y) := (hα i).1.isClassK.nonneg hry_pos.le
          have hα_lt : α i (r y) < r y := (hα i).2 (r y) hry_pos
          have hratio_nn : 0 ≤ (r y - α i (r y)) / r y :=
            div_nonneg (sub_nonneg.2 hα_lt.le) hry_pos.le
          have hnorm_rev : ‖localBarycenter H y i - y i‖ = r y := norm_sub_rev _ _
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hratio_nn, hnorm_rev,
            div_mul_cancel₀ _ hry]
          linarith
      have hr_tend : Tendsto r (𝓝 x) (𝓝 0) := by
        simpa only [hrx] using hr_cont.tendsto x
      exact tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hr_tend)
    · have hopen : {y : AgentState ℓ d | r y ≠ 0} ∈ 𝓝 x :=
        (isOpen_ne.preimage hr_cont).mem_nhds hrx
      have hcont_rhs : ContinuousAt
          (fun y ↦ ((r y - α i (r y)) / r y) • (localBarycenter H y i - y i)) x :=
        (((hr_cont.sub hα_cont).continuousAt.div hr_cont.continuousAt hrx).smul
          ((continuous_localBarycenter_pt H i).sub
            (PiLp.continuous_apply 2 _ i)).continuousAt)
      exact hcont_rhs.congr (Filter.eventuallyEq_of_mem hopen fun y hy ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h hy).symm)
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi_iff.2 hcont_i)

/-- For strict contraction functions `α_i ∈ K_∞` (`α_i(r) < r` for `r > 0`),
`singleIntegratorPrimaryMap α H x i` always belongs to the intrinsic interior of the local
convex hull `localHull H x i`. -/
theorem singleIntegratorPrimaryMap_mem_intrinsicInterior {α : Fin ℓ → ℝ → ℝ}
    (hα : ∀ i, ODE.IsClassKInf (α i) ∧ ∀ r > 0, α i r < r)
    (H : _root_.Digraph (Fin ℓ)) (x : AgentState ℓ d) (i : Fin ℓ) :
    singleIntegratorPrimaryMap α H x i ∈ intrinsicInterior ℝ (localHull H x i) := by
  let _ := Classical.decRel H.Adj
  rw [singleIntegratorPrimaryMap_apply]
  dsimp only
  set zbar := localBarycenter H x i
  set r := ‖x i - zbar‖
  split_ifs with hr
  · exact localBarycenter_mem_intrinsicInterior_localHull H x i
  · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    have hα_nn : 0 ≤ α i r := (hα i).1.isClassK.nonneg hr_pos.le
    have hα_lt : α i r < r := (hα i).2 r hr_pos
    set t : ℝ := α i r / r
    have ht_nn : 0 ≤ t := div_nonneg hα_nn hr_pos.le
    have ht_lt1 : t < 1 := (div_lt_one hr_pos).2 hα_lt
    let S := H.closedInNeighbors i
    have hSne : S.Nonempty := H.closedInNeighbors_nonempty i
    have hc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hSne)
    let w : Fin ℓ → ℝ := fun k ↦ (1 - t) * (S.card : ℝ)⁻¹ + if k = i then t else 0
    have hw_pos : ∀ k ∈ S, 0 < w k := fun k _ ↦ by
      have h1 : 0 < (1 - t) * (S.card : ℝ)⁻¹ := mul_pos (sub_pos.2 ht_lt1) (inv_pos.2 hc_pos)
      have h2 : 0 ≤ if k = i then t else 0 := by split_ifs <;> [exact ht_nn; exact le_rfl]
      linarith
    have hw_sum : ∑ k ∈ S, w k = 1 := by
      simp only [w, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ((H.mem_closedInNeighbors_iff i i).2 (Or.inl rfl)) h]
      calc (S.card : ℝ) * ((1 - t) * (S.card : ℝ)⁻¹) + t
          = (1 - t) * ((S.card : ℝ) * (S.card : ℝ)⁻¹) + t := by ring
        _ = (1 - t) * 1 + t := by rw [mul_inv_cancel₀ hc_pos.ne']
        _ = 1 := by ring
    have hcomb : ∑ k ∈ S, w k • x k = zbar + t • (x i - zbar) := by
      simp only [w, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
        ite_smul, zero_smul, Finset.sum_ite_eq']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ((H.mem_closedInNeighbors_iff i i).2 (Or.inl rfl)) h]
      have hzbar_eq : ((S.card : ℝ)⁻¹ • ∑ k ∈ S, x k) = zbar := (localBarycenter_def H x i).symm
      rw [hzbar_eq, sub_smul, one_smul, smul_sub]
      abel
    rw [← hcomb, localHull_def]
    exact posWeight_convexComb_mem_intrinsicInterior hSne (fun k ↦ x k) w hw_pos hw_sum

private lemma ocpCost_singleIntegrator_M1 (Q : Matrix (Fin d) (Fin d) ℝ)
    (x₀ zbar : EuclideanSpace ℝ (Fin d)) (u : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    ocpCost singleIntegratorDynamics Q 1 1 x₀ zbar 0 u =
      Matrix.quadNormSq Q (x₀ - zbar) + ‖u 0‖ ^ 2 := by
  rw [ocpCost_def, Fin.sum_univ_one]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, agentRollout_zero, sub_zero]
  congr 1
  rw [Matrix.quadNormSq_def, Matrix.one_mulVec, PiLp.norm_sq_eq_of_L2, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma rollout_singleIntegrator_M1 (x₀ : EuclideanSpace ℝ (Fin d))
    (u : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    agentRollout singleIntegratorDynamics x₀ (extendControl u) 1 = x₀ + u 0 := by
  simp [agentRollout_succ, agentRollout_zero, singleIntegratorDynamics_def, extendControl_of_lt]

private lemma norm_singleIntegratorPrimaryMap_sub_self {α : Fin ℓ → ℝ → ℝ}
    (hα : ∀ i, ODE.IsClassKInf (α i) ∧ ∀ r > 0, α i r < r)
    (H : _root_.Digraph (Fin ℓ)) (x : AgentState ℓ d) (i : Fin ℓ) :
    ‖singleIntegratorPrimaryMap α H x i - x i‖ =
      ‖x i - localBarycenter H x i‖ - α i ‖x i - localBarycenter H x i‖ := by
  rw [singleIntegratorPrimaryMap_apply]
  dsimp only
  set zbar := localBarycenter H x i
  set r := ‖x i - zbar‖
  split_ifs with hr
  · have hxi : x i = zbar := sub_eq_zero.1 (norm_eq_zero.1 hr)
    rw [hxi, sub_self, norm_zero, hr, (hα i).1.isClassK.map_zero, sub_zero]
  · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
    have hα_lt : α i r < r := (hα i).2 r hr_pos
    have hvec : zbar + (α i r / r) • (x i - zbar) - x i =
        (-((r - α i r) / r)) • (x i - zbar) := by
      calc zbar + (α i r / r) • (x i - zbar) - x i
          = ((α i r / r) - 1) • (x i - zbar) := by rw [sub_smul, one_smul]; abel
        _ = (-((r - α i r) / r)) • (x i - zbar) := by
            congr 1; field_simp [hr]; ring
    rw [hvec, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (neg_nonpos.2 (div_nonneg (sub_nonneg.2 hα_lt.le) hr_pos.le)),
      neg_neg, div_mul_cancel₀ _ hr]

/-- For `M = 1`, `R = I`, and `u_prev = 0`, the single-step input
`fun _ : Fin 1 ↦ singleIntegratorPrimaryMap α H x i - x i` is primary-optimal for agent `i`'s
single-integrator local OCP whenever `disagreementDiam x ≤ u_max`. -/
theorem isOCPPrimaryOptimal_singleIntegrator_M1 {α : Fin ℓ → ℝ → ℝ}
    (hα : ∀ i, ODE.IsClassKInf (α i) ∧ ∀ r > 0, α i r < r)
    (H : _root_.Digraph (Fin ℓ)) (x : AgentState ℓ d) (i : Fin ℓ)
    {u_max : ℝ} (hdiam : disagreementDiam x ≤ u_max) (Q : Matrix (Fin d) (Fin d) ℝ) :
    IsOCPPrimaryOptimal singleIntegratorDynamics Set.univ
      {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max} Q 1 (α i) 1
      (x i) (localBarycenter H x i) 0 (localHull H x i)
      (fun _ : Fin 1 ↦ singleIntegratorPrimaryMap α H x i - x i) := by
  set zbar := localBarycenter H x i; set r := ‖x i - zbar‖; set ξ :=
    singleIntegratorPrimaryMap α H x i
  let u : Fin 1 → EuclideanSpace ℝ (Fin d) := fun _ ↦ ξ - x i
  have hu_norm : ‖u 0‖ = r - α i r := norm_singleIntegratorPrimaryMap_sub_self hα H x i
  have hξ_dist : ‖ξ - zbar‖ ≤ α i r := by
    dsimp only [ξ]; rw [singleIntegratorPrimaryMap_apply]; dsimp only
    split_ifs with hr
    · rw [sub_self, norm_zero]; exact (hα i).1.isClassK.nonneg (norm_nonneg _)
    · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
      have hα_nn : 0 ≤ α i r := (hα i).1.isClassK.nonneg hr_pos.le
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hα_nn hr_pos.le), div_mul_cancel₀ _ hr]
  have hfeas : IsOCPFeasible singleIntegratorDynamics Set.univ
      {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max} (α i) 1 (x i) zbar (localHull H x i) u := by
    refine ⟨fun k ↦ ⟨trivial, ?_⟩, ⟨trivial, ?_⟩, ?_⟩
    · fin_cases k
      calc ‖u 0‖ = r - α i r := hu_norm
        _ ≤ r := sub_le_self _ ((hα i).1.isClassK.nonneg (norm_nonneg _))
        _ = ‖zbar - x i‖ := norm_sub_rev _ _
        _ ≤ disagreementDiam x := norm_localBarycenter_sub_self_le_disagreementDiam H x i
        _ ≤ u_max := hdiam
    · rw [rollout_singleIntegrator_M1, show x i + u 0 = ξ from add_sub_cancel _ _]
      exact intrinsicInterior_subset (singleIntegratorPrimaryMap_mem_intrinsicInterior hα H x i)
    · rw [rollout_singleIntegrator_M1, show x i + u 0 = ξ from add_sub_cancel _ _]; exact hξ_dist
  refine ⟨hfeas, fun u' hu' ↦ ?_⟩
  rw [ocpCost_singleIntegrator_M1, ocpCost_singleIntegrator_M1]
  refine add_le_add_right ?_ _
  have htri : r ≤ ‖(x i + u' 0) - zbar‖ + ‖u' 0‖ := by
    calc r = ‖((x i + u' 0) - zbar) + (-u' 0)‖ := by dsimp only [r]; congr 1; abel
      _ ≤ ‖(x i + u' 0) - zbar‖ + ‖-u' 0‖ := norm_add_le _ _
      _ = ‖(x i + u' 0) - zbar‖ + ‖u' 0‖ := by rw [norm_neg]
  have hterm' : ‖(x i + u' 0) - zbar‖ ≤ α i r := by
    simpa only [rollout_singleIntegrator_M1] using hu'.2.2
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2

/-- For `M = 1`, `R = I`, and `u_prev = 0`, the single-integrator primary-optimal terminal set
collapses to the singleton `{singleIntegratorPrimaryMap α H x i}` whenever
`disagreementDiam x ≤ u_max`. -/
theorem primaryOptimalTerminalSet_singleIntegrator_M1_eq_singleton {α : Fin ℓ → ℝ → ℝ}
    (hα : ∀ i, ODE.IsClassKInf (α i) ∧ ∀ r > 0, α i r < r)
    (H : _root_.Digraph (Fin ℓ)) (x : AgentState ℓ d) (i : Fin ℓ)
    {u_max : ℝ} (hdiam : disagreementDiam x ≤ u_max) (Q : Matrix (Fin d) (Fin d) ℝ) :
    primaryOptimalTerminalSet singleIntegratorDynamics Set.univ
      {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max} Q 1 (α i) 1
      (x i) (localBarycenter H x i) 0 (localHull H x i) =
      {singleIntegratorPrimaryMap α H x i} := by
  set zbar := localBarycenter H x i
  set r := ‖x i - zbar‖
  set ξ := singleIntegratorPrimaryMap α H x i
  have hopt_star := isOCPPrimaryOptimal_singleIntegrator_M1 hα H x i hdiam Q
  have hξ_sub : ‖ξ - x i‖ = r - α i r :=
    norm_singleIntegratorPrimaryMap_sub_self hα H x i
  ext η; simp only [mem_primaryOptimalTerminalSet_iff, mem_singleton_iff]
  constructor
  · rintro ⟨u', ⟨hfeas', hopt'⟩, rfl⟩
    have hcost_le := hopt' _ hopt_star.1
    rw [ocpCost_singleIntegrator_M1, ocpCost_singleIntegrator_M1] at hcost_le
    have hsq_le : ‖u' 0‖ ^ 2 ≤ ‖ξ - x i‖ ^ 2 := le_of_add_le_add_left hcost_le
    have hnorm_le : ‖u' 0‖ ≤ ‖ξ - x i‖ := by nlinarith [norm_nonneg (u' 0), norm_nonneg (ξ - x i)]
    rw [rollout_singleIntegrator_M1]
    by_cases hr : r = 0
    · have hxi : x i = zbar := sub_eq_zero.1 (norm_eq_zero.1 hr)
      have hξ_eq : ξ = zbar := by
        dsimp only [ξ]; rw [singleIntegratorPrimaryMap_apply]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hr h
      have hu'_zero : u' 0 = 0 := by
        rw [hξ_eq, hxi, sub_self, norm_zero] at hnorm_le; exact norm_le_zero_iff.1 hnorm_le
      rw [hu'_zero, add_zero, hxi, hξ_eq]
    · have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
      have hα_nn : 0 ≤ α i r := (hα i).1.isClassK.nonneg hr_pos.le
      have hα_lt : α i r < r := (hα i).2 r hr_pos
      have hξ_eq : ξ = zbar + (α i r / r) • (x i - zbar) := by
        dsimp only [ξ]; rw [singleIntegratorPrimaryMap_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hr
      let a : EuclideanSpace ℝ (Fin d) := (x i + u' 0) - zbar
      let b : EuclideanSpace ℝ (Fin d) := -u' 0
      have hab : a + b = x i - zbar := by dsimp only [a, b]; abel
      have ha_le : ‖a‖ ≤ α i r := by simpa only [a, rollout_singleIntegrator_M1] using hfeas'.2.2
      have hb_le : ‖b‖ ≤ r - α i r := by rw [norm_neg]; exact hnorm_le.trans_eq hξ_sub
      have ha2 : ‖a‖ ^ 2 ≤ (α i r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha_le 2
      have hb2 : ‖b‖ ^ 2 ≤ (r - α i r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb_le 2
      have hinner : 2 * α i r * (r - α i r) ≤ 2 * inner ℝ a b := by
        have hexp : r ^ 2 = ‖a‖ ^ 2 + 2 * inner ℝ a b + ‖b‖ ^ 2 := by
          rw [show r ^ 2 = ‖a + b‖ ^ 2 by rw [hab], norm_add_sq_real]
        nlinarith
      have hcomb_zero : ‖(r - α i r) • a - (α i r) • b‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hα_lt.le),
          abs_of_nonneg hα_nn]
        have hprod_nn : 0 ≤ α i r * (r - α i r) := mul_nonneg hα_nn (sub_nonneg.2 hα_lt.le)
        have h1 := mul_le_mul_of_nonneg_left ha2 (sq_nonneg (r - α i r))
        have h2 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg (α i r))
        have h3 : 2 * (α i r * (r - α i r)) ^ 2 ≤
            2 * ((r - α i r) * (α i r * inner ℝ a b)) := by nlinarith
        linarith
      have hcomb_eq : (r - α i r) • a = (α i r) • b :=
        sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hcomb_zero (sq_nonneg _))))
      have hra : r • a = (α i r) • (x i - zbar) := by
        calc r • a = (r - α i r) • a + (α i r) • a := by rw [← add_smul, sub_add_cancel]
          _ = (α i r) • b + (α i r) • a := by rw [hcomb_eq]
          _ = (α i r) • (a + b) := by rw [smul_add, add_comm]
          _ = (α i r) • (x i - zbar) := by rw [hab]
      have ha_eq : a = (α i r / r) • (x i - zbar) := by
        calc a = (r⁻¹ * r) • a := by rw [inv_mul_cancel₀ hr, one_smul]
          _ = r⁻¹ • (r • a) := mul_smul _ _ _
          _ = r⁻¹ • ((α i r) • (x i - zbar)) := by rw [hra]
          _ = (α i r / r) • (x i - zbar) := by rw [smul_smul, div_eq_inv_mul]
      calc x i + u' 0 = zbar + a := by dsimp only [a]; abel
        _ = ξ := by rw [ha_eq, hξ_eq]
  · rintro rfl
    exact ⟨fun _ ↦ ξ -
      x i, hopt_star, by rw [rollout_singleIntegrator_M1]; exact add_sub_cancel _ _⟩

/-- Unconditional `M = 1` primary-optimal single-integrator consensus: for a nonempty jointly
spanning-tree connected network (`0 < ℓ`), when `disagreementDiam z₀ ≤ u_min ≤ u_max i`
(`0 < u_min`), `singleIntegratorHorizon z₀ u_min = 1`, and for `M = 1`, `R = I`, `u_prev = 0`,
and strict `α_i ∈ K_∞`, the unique primary-optimal closed-loop trajectory `(z, u)` is globally
feasible, satisfies `SatisfiesRIExistence` and `SatisfiesMoreauStrictConvexity`, and achieves
asymptotic consensus. -/
theorem singleIntegrator_primaryOptimal_M1_achievesAsymptoticConsensus {B_conn : ℕ}
    (hℓ : 0 < ℓ) {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    (z₀ : AgentState ℓ d) (Q : Fin ℓ → Matrix (Fin d) (Fin d) ℝ)
    {α : Fin ℓ → ℝ → ℝ} (hα : ∀ i, ODE.IsClassKInf (α i) ∧ ∀ r > 0, α i r < r)
    {u_min : ℝ} (hu_min : 0 < u_min) {u_max : Fin ℓ → ℝ} (hu_le : ∀ i, u_min ≤ u_max i)
    (hdiam : disagreementDiam z₀ ≤ u_min) :
    singleIntegratorHorizon z₀ u_min = 1 ∧
    ∃ (z : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin 1 → EuclideanSpace ℝ (Fin d)),
      z 0 = z₀ ∧
      IsDMPCFeasibleTrajectory G (fun _ ↦ singleIntegratorDynamics) (fun _ ↦ Set.univ)
        (fun i ↦ {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i}) α 1 z u ∧
      (∀ j i, IsOCPPrimaryOptimal singleIntegratorDynamics Set.univ
        {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (Q i) 1 (α i) 1
        (z j i) (localBarycenter (G j) (z j) i) 0 (localHull (G j) (z j) i) (u j i)) ∧
      (∀ j i, SatisfiesRIExistence (localHull (G j) (z j) i)
        (primaryOptimalTerminalSet singleIntegratorDynamics Set.univ
          {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (Q i) 1 (α i) 1
          (z j i) (localBarycenter (G j) (z j) i) 0 (localHull (G j) (z j) i))) ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        primaryOptimalTerminalSet singleIntegratorDynamics Set.univ
          {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (Q i) 1 (α i) 1
          (z j i) (localBarycenter (G j) (z j) i) 0 (localHull (G j) (z j) i)) ∧
      SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z := by
  have hhor : singleIntegratorHorizon z₀ u_min = 1 := by
    rw [singleIntegratorHorizon_def]
    exact max_eq_left (Nat.ceil_le.2 (by exact_mod_cast (div_le_one hu_min).2 hdiam))
  let Φ : _root_.Digraph (Fin ℓ) → AgentState ℓ d → AgentState ℓ d := singleIntegratorPrimaryMap α
  have hhull : ∀ H x i, Φ H x i ∈ localHull H x i :=
    fun H x i ↦ intrinsicInterior_subset (singleIntegratorPrimaryMap_mem_intrinsicInterior hα H x i)
  have hri_Φ : ∀ H x i, (localHull H x i).Nontrivial →
      Φ H x i ∈ intrinsicInterior ℝ (localHull H x i) :=
    fun H x i _ ↦ singleIntegratorPrimaryMap_mem_intrinsicInterior hα H x i
  obtain ⟨z, hz0, hz_step⟩ :
      ∃ z : ℕ → AgentState ℓ d, z 0 = z₀ ∧ ∀ j, z (j + 1) = Φ (G j) (z j) :=
    ⟨updateTrajectory (fun k x ↦ Φ (G k) x) 0 z₀,
      updateTrajectory_zero _ 0 z₀, fun j ↦ by rw [updateTrajectory_succ, zero_add]⟩
  have hdiam_le : ∀ j, disagreementDiam (z j) ≤ u_min := fun j ↦ by
    have hanti : Antitone (fun k ↦ disagreementDiam (z k)) :=
      antitone_nat_of_succ_le fun k ↦ disagreementDiam_le_of_forall_mem_localHull (G k) fun i ↦ by
        rw [hz_step k]; exact hhull (G k) (z k) i
    exact (hanti (Nat.zero_le j)).trans (by simpa only [hz0] using hdiam)
  have hopt : ∀ j i, IsOCPPrimaryOptimal singleIntegratorDynamics Set.univ
      {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (Q i) 1 (α i) 1
      (z j i) (localBarycenter (G j) (z j) i) 0 (localHull (G j) (z j) i)
      (fun _ ↦ Φ (G j) (z j) i - z j i) :=
    fun j i ↦ isOCPPrimaryOptimal_singleIntegrator_M1 hα (G j) (z j) i
      ((hdiam_le j).trans (hu_le i)) (Q i)
  have hprim_eq : ∀ j i, primaryOptimalTerminalSet singleIntegratorDynamics Set.univ
      {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (Q i) 1 (α i) 1
      (z j i) (localBarycenter (G j) (z j) i) 0 (localHull (G j) (z j) i) =
      {z (j + 1) i} := fun j i ↦ by
    rw [primaryOptimalTerminalSet_singleIntegrator_M1_eq_singleton hα (G j) (z j) i
      ((hdiam_le j).trans (hu_le i)) (Q i), hz_step j]
  refine ⟨hhor, z, fun j i _ ↦ Φ (G j) (z j) i - z j i, hz0,
    fun j i ↦ ⟨(hopt j i).1, by rw [rollout_singleIntegrator_M1, hz_step j]; exact
      (add_sub_cancel (z j i) (Φ (G j) (z j) i)).symm⟩, hopt,
    fun j i hnt ↦ by rw [hprim_eq j i]; exact
      ⟨z (j + 1) i, mem_singleton _, hz_step j ▸ hri_Φ (G j) (z j) i hnt⟩,
    fun j i ↦ ⟨primaryOptimalTerminalSet_subset_hull _ _ _ _ _ _ _ _ _ _ _, by
      dsimp only; rw [isLexicographicSelection_iff, hprim_eq j i]
      exact ⟨mem_singleton _, fun η hη ↦ by rw [mem_singleton_iff.1 hη]⟩⟩,
    ⟨fun j i ↦ hz_step j ▸ hhull (G j) (z j) i,
      fun j i hnt ↦ hz_step j ▸ hri_Φ (G j) (z j) i hnt⟩,
    achievesAsymptoticConsensus_of_continuous_strictConvexity hℓ hG
      (continuous_singleIntegratorPrimaryMap d hα) hhull hri_Φ hz_step⟩

/-- Barycenter-steering single-integrator consensus: for a nonempty jointly spanning-tree connected
network (`0 < ℓ`) and any `M ≥ singleIntegratorHorizon z₀ u_min`, steering each agent to its local
barycenter produces a globally feasible trajectory `(z, u)` satisfying
`SatisfiesUniformMoreauStrictConvexity` and `AchievesAsymptoticConsensus`. -/
theorem singleIntegrator_barycenter_achievesAsymptoticConsensus {B_conn : ℕ}
    (hℓ : 0 < ℓ) {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    (z₀ : AgentState ℓ d) {u_min : ℝ} (hu_min : 0 < u_min) {u_max : Fin ℓ → ℝ}
    (hu_le : ∀ i, u_min ≤ u_max i) {M : ℕ} (hM : singleIntegratorHorizon z₀ u_min ≤ M)
    {α : Fin ℓ → ℝ → ℝ} (hα : ∀ i r, 0 ≤ r → 0 ≤ α i r) :
    ∃ (z : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin d)),
      z 0 = z₀ ∧ IsDMPCFeasibleTrajectory G (fun _ ↦ singleIntegratorDynamics) (fun _ ↦ Set.univ)
        (fun i ↦ {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i}) α M z u ∧
      SatisfiesUniformMoreauStrictConvexity G z (ℓ : ℝ)⁻¹ ∧ AchievesAsymptoticConsensus z := by
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans hM)
  obtain ⟨z, hz0, hz_step, hU, hcons⟩ :
      ∃ z : ℕ → AgentState ℓ d, z 0 = z₀ ∧ (∀ j, z (j + 1) = barycenterUpdate G j (z j)) ∧
        SatisfiesUniformMoreauStrictConvexity G z (ℓ : ℝ)⁻¹ ∧ AchievesAsymptoticConsensus z :=
    ⟨updateTrajectory (barycenterUpdate G) 0 z₀, updateTrajectory_zero (barycenterUpdate G) 0 z₀,
      fun j ↦ by rw [updateTrajectory_succ, zero_add],
      satisfiesUniformMoreauStrictConvexity_barycenterUpdate hℓ G z₀,
      barycenterUpdate_achievesAsymptoticConsensus hℓ hG z₀⟩
  have hanti := disagreementDiam_antitone_of_satisfiesHullInclusion hU.2.1
  refine ⟨z, fun j i ↦ singleIntegratorSteering M (z j i) (localBarycenter (G j) (z j) i),
    hz0, fun j i ↦ ⟨?_, ?_⟩, hU, hcons⟩
  · exact (singleIntegrator_isOCPFeasible_step (G j) z₀ (z j) i hu_min (hu_le i) hM
      (hz0 ▸ hanti (Nat.zero_le j)) (hα i _ (norm_nonneg _))).1
  · rw [singleIntegratorSteering_rollout_M hM_pos, hz_step j, barycenterUpdate_apply]

/-- End-to-end single-integrator lexicographic DMPC asymptotic consensus under uniform positive
convex-combination weights from any initial state `z₀`. -/
theorem singleIntegrator_lexicographicDMPC_achievesAsymptoticConsensus_uniform {B_conn : ℕ}
    (hℓ : 0 < ℓ) {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    {u_max : Fin ℓ → ℝ} {α : Fin ℓ → ℝ → ℝ} {M : ℕ} (z₀ : AgentState ℓ d) {u_min : ℝ}
    (hu_min : 0 < u_min) (hu_le : ∀ i, u_min ≤ u_max i)
    (hM : singleIntegratorHorizon z₀ u_min ≤ M) (hα : ∀ i r, 0 ≤ r → 0 ≤ α i r)
    {μ : ℝ} (hμ : 0 < μ)
    (hw : ∀ j x, disagreementDiam x ≤ disagreementDiam z₀ →
      ∀ i ξ, IsLexicographicSelection (localHull (G j) x i)
        (feasibleTerminalSet singleIntegratorDynamics Set.univ
          {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (α i) M (x i)
          (localBarycenter (G j) x i) (localHull (G j) x i)) ξ →
        let _ := Classical.decRel (G j).Adj
        ∃ w : Fin ℓ → ℝ, (∀ k ∈ (G j).closedInNeighbors i, μ ≤ w k) ∧
          (∑ k ∈ (G j).closedInNeighbors i, w k = 1) ∧
          ξ = ∑ k ∈ (G j).closedInNeighbors i, w k • x k) :
    ∃ (z : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin d)),
      z 0 = z₀ ∧ (∀ j, disagreementDiam (z j) ≤ disagreementDiam z₀) ∧
      IsDMPCFeasibleTrajectory G (fun _ ↦ singleIntegratorDynamics) (fun _ ↦ Set.univ)
        (fun i ↦ {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i}) α M z u ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        feasibleTerminalSet singleIntegratorDynamics Set.univ
          {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (α i) M
          (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)) ∧
      SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z := by
  obtain ⟨z, u, hz0, hdiam, htraj, hlex, hM_sc⟩ :=
    exists_singleIntegrator_lexicographicDMPCTrajectory_feasible z₀ hu_min hu_le hM hα
  exact ⟨z, u, hz0, hdiam, htraj, hlex, hM_sc,
    achievesAsymptoticConsensus_of_uniformMoreauStrictConvexity hℓ hG
      ⟨hμ, hM_sc.1, fun j i ↦ hw j (z j) (hdiam j) i (z (j + 1) i) (hlex j i).2⟩⟩

/-- End-to-end single-integrator lexicographic DMPC asymptotic consensus under a continuous
graph-dependent selection law `Φ` from any initial state `z₀`. -/
theorem singleIntegrator_lexicographicDMPC_achievesAsymptoticConsensus_continuous {B_conn : ℕ}
    (hℓ : 0 < ℓ) {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    {u_max : Fin ℓ → ℝ} {α : Fin ℓ → ℝ → ℝ} {M : ℕ} (z₀ : AgentState ℓ d) {u_min : ℝ}
    (hu_min : 0 < u_min) (hu_le : ∀ i, u_min ≤ u_max i)
    (hM : singleIntegratorHorizon z₀ u_min ≤ M) (hα : ∀ i r, 0 ≤ r → 0 ≤ α i r)
    {Φ : _root_.Digraph (Fin ℓ) → AgentState ℓ d → AgentState ℓ d}
    (hcont : ∀ H, Continuous (Φ H)) (hhull_Φ : ∀ H x i, Φ H x i ∈ localHull H x i)
    (hsel : ∀ H x, globalHull x ⊆ globalHull z₀ →
      ∀ i, IsLexicographicSelection (localHull H x i)
        (feasibleTerminalSet singleIntegratorDynamics Set.univ
          {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (α i) M (x i)
          (localBarycenter H x i) (localHull H x i)) (Φ H x i)) :
    ∃ (z : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin d)),
      z 0 = z₀ ∧ (∀ j, z (j + 1) = Φ (G j) (z j)) ∧
      (∀ j, disagreementDiam (z j) ≤ disagreementDiam z₀) ∧
      IsDMPCFeasibleTrajectory G (fun _ ↦ singleIntegratorDynamics) (fun _ ↦ Set.univ)
        (fun i ↦ {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i}) α M z u ∧
      IsLexicographicDMPCTrajectory G z (fun j i ↦
        feasibleTerminalSet singleIntegratorDynamics Set.univ
          {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (α i) M
          (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)) ∧
      SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z := by
  let K : Set (AgentState ℓ d) := {x | globalHull x ⊆ globalHull z₀}
  obtain ⟨z, hz0, hz_step⟩ :
      ∃ z : ℕ → AgentState ℓ d, z 0 = z₀ ∧ ∀ j, z (j + 1) = Φ (G j) (z j) :=
    ⟨updateTrajectory (fun j x ↦ Φ (G j) x) 0 z₀,
      updateTrajectory_zero _ 0 z₀, fun j ↦ by rw [updateTrajectory_succ, zero_add]⟩
  have hK_inv : ∀ H x, x ∈ K → Φ H x ∈ K := fun H x hx ↦
    (globalHull_subset_of_forall_mem_localHull H (hhull_Φ H x)).trans hx
  have hri_K : ∀ H x i, x ∈ K → (localHull H x i).Nontrivial →
      Φ H x i ∈ intrinsicInterior ℝ (localHull H x i) := fun H x i hx hnt ↦
    lexicographicSelection_feasible_mem_intrinsicInterior hnt
      (singleIntegrator_satisfiesRIExistence_feasible H z₀ x i hu_min (hu_le i) hM
        (disagreementDiam_le_of_globalHull_subset hx) (hα i _ (norm_nonneg _)))
      (hsel H x hx i)
  obtain ⟨hzK, hcons⟩ := achievesAsymptoticConsensus_of_continuous_on_closed hℓ hG
    (isClosed_globalHull_subset z₀) z₀ Subset.rfl hcont hhull_Φ hK_inv hri_K hz0 hz_step
  have hlex : IsLexicographicDMPCTrajectory G z (fun j i ↦
      feasibleTerminalSet singleIntegratorDynamics Set.univ
        {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (α i) M
        (z j i) (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)) := fun j i ↦
    ⟨feasibleTerminalSet_subset_hull _ _ _ _ _ _ _ _,
      hz_step j ▸ hsel (G j) (z j) (hzK j) i⟩
  have hu_ex : ∀ j i, ∃ v : Fin M → EuclideanSpace ℝ (Fin d),
      IsOCPFeasible singleIntegratorDynamics Set.univ
        {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i} (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i) v ∧
      agentRollout singleIntegratorDynamics (z j i) (extendControl v) M = z (j + 1) i :=
    fun j i ↦ mem_feasibleTerminalSet_iff.1 (hlex j i).2.1
  refine ⟨z, fun j i ↦ Classical.choose (hu_ex j i), hz0, hz_step,
    fun j ↦ disagreementDiam_le_of_globalHull_subset (hzK j),
    fun j i ↦ ⟨(Classical.choose_spec (hu_ex j i)).1, (Classical.choose_spec (hu_ex j i)).2.symm⟩,
    hlex, ⟨fun j i ↦ hz_step j ▸ hhull_Φ (G j) (z j) i,
      fun j i hnt ↦ hz_step j ▸ hri_K (G j) (z j) i (hzK j) hnt⟩, hcons⟩

end SingleIntegratorClosedLoop

/-! ## 3. Double-Integrator Closed-Loop Producers and Unconditional Consensus -/

section DoubleIntegratorClosedLoop

variable {ℓ d : ℕ}

/-- Velocity-bounded position-OCP feasibility predicate for a double-integrator agent:
position-OCP feasibility together with the terminal velocity bound `‖v(M)‖ ≤ v_max`. -/
@[expose] def IsDoubleIntegratorBoundedVelOCPFeasible (u_max v_max : ℝ) (α : ℝ → ℝ) (M : ℕ)
    (r_init v_init rbar : EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) (u : Fin M → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsDoubleIntegratorPositionOCPFeasible u_max α M r_init v_init rbar C u ∧
    ‖(doubleIntegratorRollout r_init v_init (extendControl u) M).2‖ ≤ v_max
theorem isDoubleIntegratorBoundedVelOCPFeasible_def (u_max v_max : ℝ) (α : ℝ → ℝ) (M : ℕ)
    (r_init v_init rbar : EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) (u : Fin M → EuclideanSpace ℝ (Fin d)) :
    IsDoubleIntegratorBoundedVelOCPFeasible u_max v_max α M r_init v_init rbar C u =
      (IsDoubleIntegratorPositionOCPFeasible u_max α M r_init v_init rbar C u ∧
        ‖(doubleIntegratorRollout r_init v_init (extendControl u) M).2‖ ≤ v_max) := rfl
@[simp] theorem isDoubleIntegratorBoundedVelOCPFeasible_iff {u_max v_max : ℝ} {α : ℝ → ℝ}
    {M : ℕ} {r_init v_init rbar : EuclideanSpace ℝ (Fin d)}
    {C : Set (EuclideanSpace ℝ (Fin d))} {u : Fin M → EuclideanSpace ℝ (Fin d)} :
    IsDoubleIntegratorBoundedVelOCPFeasible u_max v_max α M r_init v_init rbar C u ↔
      IsDoubleIntegratorPositionOCPFeasible u_max α M r_init v_init rbar C u ∧
        ‖(doubleIntegratorRollout r_init v_init (extendControl u) M).2‖ ≤ v_max := Iff.rfl

/-- Terminal position set induced by velocity-bounded double-integrator position-OCP controls. -/
@[expose] def doubleIntegratorBoundedVelTerminalSet (u_max v_max : ℝ) (α : ℝ → ℝ) (M : ℕ)
    (r_init v_init rbar : EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∃ u : Fin M → EuclideanSpace ℝ (Fin d),
    IsDoubleIntegratorBoundedVelOCPFeasible u_max v_max α M r_init v_init rbar C u ∧
    (doubleIntegratorRollout r_init v_init (extendControl u) M).1 = ξ}
theorem doubleIntegratorBoundedVelTerminalSet_def (u_max v_max : ℝ) (α : ℝ → ℝ) (M : ℕ)
    (r_init v_init rbar : EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    doubleIntegratorBoundedVelTerminalSet u_max v_max α M r_init v_init rbar C =
      {ξ | ∃ u : Fin M → EuclideanSpace ℝ (Fin d),
        IsDoubleIntegratorBoundedVelOCPFeasible u_max v_max α M r_init v_init rbar C u ∧
        (doubleIntegratorRollout r_init v_init (extendControl u) M).1 = ξ} := rfl
@[simp] theorem mem_doubleIntegratorBoundedVelTerminalSet_iff {u_max v_max : ℝ} {α : ℝ → ℝ}
    {M : ℕ} {r_init v_init rbar : EuclideanSpace ℝ (Fin d)}
    {C : Set (EuclideanSpace ℝ (Fin d))} {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ doubleIntegratorBoundedVelTerminalSet u_max v_max α M r_init v_init rbar C ↔
      ∃ u : Fin M → EuclideanSpace ℝ (Fin d),
        IsDoubleIntegratorBoundedVelOCPFeasible u_max v_max α M r_init v_init rbar C u ∧
        (doubleIntegratorRollout r_init v_init (extendControl u) M).1 = ξ := Iff.rfl

private lemma doubleIntegratorBoundedVelTerminalSet_subset_hull (u_max v_max : ℝ)
    (α : ℝ → ℝ) (M : ℕ) (r_init v_init rbar : EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    doubleIntegratorBoundedVelTerminalSet u_max v_max α M r_init v_init rbar C ⊆ C := by
  rintro ξ ⟨u, hu, rfl⟩; exact hu.1.2.1

private lemma continuous_extendControl_eval' {m M : ℕ} (k : ℕ) :
    Continuous (fun u : Fin M → EuclideanSpace ℝ (Fin m) ↦ extendControl u k) := by
  by_cases hk : k < M
  · simpa only [extendControl_of_lt _ hk] using continuous_apply (⟨k, hk⟩ : Fin M)
  · simpa only [extendControl_of_ge _ (not_lt.1 hk)] using continuous_const

private lemma continuous_doubleIntegratorRollout {M : ℕ}
    (r_init v_init : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Continuous (fun u : Fin M → EuclideanSpace ℝ (Fin d) ↦
      doubleIntegratorRollout r_init v_init (extendControl u) k) := by
  induction k with
  | zero => simpa only [doubleIntegratorRollout_zero] using continuous_const
  | succ k ih =>
    have heq : (fun u : Fin M → EuclideanSpace ℝ (Fin d) ↦
        doubleIntegratorRollout r_init v_init (extendControl u) (k + 1)) =
        fun u ↦ ((doubleIntegratorRollout r_init v_init (extendControl u) k).1 +
          (doubleIntegratorRollout r_init v_init (extendControl u) k).2,
          (doubleIntegratorRollout r_init v_init (extendControl u) k).2 +
            extendControl u k) :=
      funext fun u ↦ by
        rw [doubleIntegratorRollout_succ, doubleIntegratorDynamics_def]
    rw [heq]
    exact (ih.fst.add ih.snd).prodMk (ih.snd.add (continuous_extendControl_eval' k))

private lemma isCompact_doubleIntegratorPosFeasibleSet {u_max : ℝ} {α : ℝ → ℝ} {M : ℕ}
    {r_init v_init rbar : EuclideanSpace ℝ (Fin d)}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsClosed C) :
    IsCompact {u : Fin M → EuclideanSpace ℝ (Fin d) |
      IsDoubleIntegratorPositionOCPFeasible u_max α M r_init v_init rbar C u} := by
  let F : Set (Fin M → EuclideanSpace ℝ (Fin d)) :=
    {u | IsDoubleIntegratorPositionOCPFeasible u_max α M r_init v_init rbar C u}
  have hpi : IsCompact (Set.univ.pi fun _ : Fin M ↦
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) u_max) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 u_max
  have hsub : F ⊆ Set.univ.pi fun _ : Fin M ↦
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) u_max := fun u hu k _ ↦ by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu.1 k
  have hroll_cont := continuous_doubleIntegratorRollout (M := M) r_init v_init M
  have hclosed : IsClosed F := by
    have heq : F = (⋂ k : Fin M, {u | ‖u k‖ ≤ u_max}) ∩
        {u | (doubleIntegratorRollout r_init v_init (extendControl u) M).1 ∈ C} ∩
        {u | ‖(doubleIntegratorRollout r_init v_init (extendControl u) M).1 - rbar‖ ≤
          α ‖r_init - rbar‖} := by
      ext u; simp only [F, mem_ofPred_eq, isDoubleIntegratorPositionOCPFeasible_iff,
        mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [heq]
    exact ((isClosed_iInter fun k : Fin M ↦
        isClosed_le (continuous_apply k).norm continuous_const).inter
      (hC.preimage hroll_cont.fst)).inter
      (isClosed_le (hroll_cont.fst.sub continuous_const).norm continuous_const)
  exact hpi.of_isClosed_subset hclosed hsub

/-- When `C` is closed, the double-integrator feasible terminal position set
`doubleIntegratorFeasibleTerminalSet` is compact. -/
theorem isCompact_doubleIntegratorFeasibleTerminalSet {u_max : ℝ} {α : ℝ → ℝ} {M : ℕ}
    {r_init v_init rbar : EuclideanSpace ℝ (Fin d)}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsClosed C) :
    IsCompact (doubleIntegratorFeasibleTerminalSet u_max α M r_init v_init rbar C) := by
  have himg : doubleIntegratorFeasibleTerminalSet u_max α M r_init v_init rbar C =
      (fun u : Fin M → EuclideanSpace ℝ (Fin d) ↦
        (doubleIntegratorRollout r_init v_init (extendControl u) M).1) ''
        {u | IsDoubleIntegratorPositionOCPFeasible u_max α M r_init v_init rbar C u} := by
    ext ξ; simp only [mem_doubleIntegratorFeasibleTerminalSet_iff, mem_image, mem_ofPred_eq]
  rw [himg]
  exact (isCompact_doubleIntegratorPosFeasibleSet hC).image
    (continuous_doubleIntegratorRollout (M := M) r_init v_init M).fst

/-- When `C` is closed, the velocity-bounded double-integrator terminal position set
`doubleIntegratorBoundedVelTerminalSet` is compact. -/
theorem isCompact_doubleIntegratorBoundedVelTerminalSet {u_max v_max : ℝ} {α : ℝ → ℝ} {M : ℕ}
    {r_init v_init rbar : EuclideanSpace ℝ (Fin d)}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsClosed C) :
    IsCompact (doubleIntegratorBoundedVelTerminalSet u_max v_max α M r_init v_init rbar C) := by
  have hroll_cont := continuous_doubleIntegratorRollout (M := M) r_init v_init M
  have hF_comp : IsCompact {u : Fin M → EuclideanSpace ℝ (Fin d) |
      IsDoubleIntegratorBoundedVelOCPFeasible u_max v_max α M r_init v_init rbar C u} := by
    have heq : {u : Fin M → EuclideanSpace ℝ (Fin d) |
        IsDoubleIntegratorBoundedVelOCPFeasible u_max v_max α M r_init v_init rbar C u} =
        {u | IsDoubleIntegratorPositionOCPFeasible u_max α M r_init v_init rbar C u} ∩
        {u | ‖(doubleIntegratorRollout r_init v_init (extendControl u) M).2‖ ≤ v_max} := by
      ext u; simp only [mem_ofPred_eq, isDoubleIntegratorBoundedVelOCPFeasible_iff, mem_inter_iff]
    rw [heq]
    exact (isCompact_doubleIntegratorPosFeasibleSet hC).inter_right
      (isClosed_le hroll_cont.snd.norm continuous_const)
  have himg : doubleIntegratorBoundedVelTerminalSet u_max v_max α M r_init v_init rbar C =
      (fun u : Fin M → EuclideanSpace ℝ (Fin d) ↦
        (doubleIntegratorRollout r_init v_init (extendControl u) M).1) ''
        {u | IsDoubleIntegratorBoundedVelOCPFeasible u_max v_max α M r_init v_init rbar C u} := by
    ext ξ; simp only [mem_doubleIntegratorBoundedVelTerminalSet_iff, mem_image, mem_ofPred_eq]
  rw [himg]
  exact hF_comp.image hroll_cont.fst

/-- Double-integrator closed-loop existence: from any initial `(r₀, v₀)` with `‖v₀ i‖ ≤ v_max`
and horizon `M ≥ doubleIntegratorRestHorizon r₀ v_max u_min`, recursive lexicographic selection on
`doubleIntegratorBoundedVelTerminalSet` constructs a globally feasible trajectory `(r, v, u)`
preserving `‖v j i‖ ≤ v_max` and `disagreementDiam (r j) ≤ disagreementDiam r₀` and satisfying
`SatisfiesMoreauStrictConvexity`. -/
theorem exists_doubleIntegrator_lexicographicDMPCTrajectory
    {G : ℕ → _root_.Digraph (Fin ℓ)} (r₀ v₀ : AgentState ℓ d)
    {v_max u_min : ℝ} (hv_nonneg : 0 ≤ v_max) (hv₀ : ∀ i, ‖v₀ i‖ ≤ v_max)
    (hu_min : 0 < u_min) {u_max : Fin ℓ → ℝ} (hu_le : ∀ i, u_min ≤ u_max i)
    {M : ℕ} (hM : doubleIntegratorRestHorizon r₀ v_max u_min ≤ M)
    {α : Fin ℓ → ℝ → ℝ} (hα : ∀ i r, 0 ≤ r → 0 ≤ α i r) :
    ∃ (r v : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin d)),
      r 0 = r₀ ∧ v 0 = v₀ ∧ (∀ j i, ‖v j i‖ ≤ v_max) ∧
      (∀ j, disagreementDiam (r j) ≤ disagreementDiam r₀) ∧
      (∀ j i, IsDoubleIntegratorPositionOCPFeasible (u_max i) (α i) M (r j i) (v j i)
          (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i) (u j i) ∧
        (r (j + 1) i, v (j + 1) i) =
          doubleIntegratorRollout (r j i) (v j i) (extendControl (u j i)) M) ∧
      IsLexicographicDMPCTrajectory G r (fun j i ↦
        doubleIntegratorBoundedVelTerminalSet (u_max i) v_max (α i) M (r j i) (v j i)
          (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i)) ∧
      SatisfiesMoreauStrictConvexity G r := by
  let Inv : AgentState ℓ d × AgentState ℓ d → Prop :=
    fun p ↦ globalHull p.1 ⊆ globalHull r₀ ∧ ∀ i, ‖p.2 i‖ ≤ v_max
  let State := {p : AgentState ℓ d × AgentState ℓ d // Inv p}
  let cand : ℕ → State → Fin ℓ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j s i ↦ doubleIntegratorBoundedVelTerminalSet (u_max i) v_max (α i) M
      (s.1.1 i) (s.1.2 i) (localBarycenter (G j) s.1.1 i) (localHull (G j) s.1.1 i)
  have hbary_mem : ∀ (j : ℕ) (s : State) (i : Fin ℓ),
      localBarycenter (G j) s.1.1 i ∈ cand j s i := fun j s i ↦ by
    obtain ⟨hfeas, hend⟩ := doubleIntegrator_restToRest_step_endpoint
      (G j) r₀ s.1.1 s.1.2 i hv_nonneg (s.2.2 i) hu_min (hu_le i) hM
      (disagreementDiam_le_of_globalHull_subset s.2.1) (hα i _ (norm_nonneg _))
    refine ⟨_, ⟨hfeas, ?_⟩, congrArg Prod.fst hend⟩
    rw [hend, norm_zero]; exact hv_nonneg
  have hex : ∀ (j : ℕ) (s : State) (i : Fin ℓ),
      ∃ ξ, IsLexicographicSelection (localHull (G j) s.1.1 i) (cand j s i) ξ := fun j s i ↦
    exists_lexicographicSelection_of_isCompact
      (isCompact_doubleIntegratorBoundedVelTerminalSet (isCompact_localHull (G j) s.1.1 i).isClosed)
      ⟨localBarycenter (G j) s.1.1 i, hbary_mem j s i⟩
  let ξ_of : ∀ (j : ℕ) (s : State) (i : Fin ℓ), EuclideanSpace ℝ (Fin d) :=
    fun j s i ↦ Classical.choose (hex j s i)
  have hξ_of : ∀ (j : ℕ) (s : State) (i : Fin ℓ),
      IsLexicographicSelection (localHull (G j) s.1.1 i) (cand j s i) (ξ_of j s i) :=
    fun j s i ↦ Classical.choose_spec (hex j s i)
  have hu_ex : ∀ (j : ℕ) (s : State) (i : Fin ℓ),
      ∃ u_step : Fin M → EuclideanSpace ℝ (Fin d),
        IsDoubleIntegratorBoundedVelOCPFeasible (u_max i) v_max (α i) M
          (s.1.1 i) (s.1.2 i) (localBarycenter (G j) s.1.1 i) (localHull (G j) s.1.1 i) u_step ∧
        (doubleIntegratorRollout (s.1.1 i) (s.1.2 i) (extendControl u_step) M).1 = ξ_of j s i :=
    fun j s i ↦ mem_doubleIntegratorBoundedVelTerminalSet_iff.1 (hξ_of j s i).1
  let u_of : ∀ (j : ℕ) (s : State) (i : Fin ℓ), Fin M → EuclideanSpace ℝ (Fin d) :=
    fun j s i ↦ Classical.choose (hu_ex j s i)
  have hu_of : ∀ (j : ℕ) (s : State) (i : Fin ℓ),
      IsDoubleIntegratorBoundedVelOCPFeasible (u_max i) v_max (α i) M
        (s.1.1 i) (s.1.2 i) (localBarycenter (G j) s.1.1 i) (localHull (G j) s.1.1 i)
        (u_of j s i) ∧
      (doubleIntegratorRollout (s.1.1 i) (s.1.2 i) (extendControl (u_of j s i)) M).1 =
        ξ_of j s i := fun j s i ↦ Classical.choose_spec (hu_ex j s i)
  let step : ℕ → State → State := fun j s ↦
    let r' : AgentState ℓ d := WithLp.toLp 2 (ξ_of j s)
    let v' : AgentState ℓ d := WithLp.toLp 2 fun i ↦
      (doubleIntegratorRollout (s.1.1 i) (s.1.2 i) (extendControl (u_of j s i)) M).2
    have hr'_hull : globalHull r' ⊆ globalHull r₀ :=
      (globalHull_subset_of_forall_mem_localHull (G j) fun i ↦
        doubleIntegratorBoundedVelTerminalSet_subset_hull _ _ _ _ _ _ _ _ (hξ_of j s i).1).trans
        s.2.1
    ⟨(r', v'), ⟨hr'_hull, fun i ↦ (hu_of j s i).1.2⟩⟩
  let seq : ℕ → State := Nat.rec ⟨(r₀, v₀), ⟨Subset.rfl, hv₀⟩⟩ step
  let r : ℕ → AgentState ℓ d := fun j ↦ (seq j).1.1
  let v : ℕ → AgentState ℓ d := fun j ↦ (seq j).1.2
  let u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin d) := fun j ↦ u_of j (seq j)
  have hlex : IsLexicographicDMPCTrajectory G r (fun j i ↦
      doubleIntegratorBoundedVelTerminalSet (u_max i) v_max (α i) M (r j i) (v j i)
        (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i)) := fun j i ↦
    ⟨doubleIntegratorBoundedVelTerminalSet_subset_hull _ _ _ _ _ _ _ _, hξ_of j (seq j) i⟩
  have hri : ∀ j i, SatisfiesRIExistence (localHull (G j) (r j) i)
      (doubleIntegratorBoundedVelTerminalSet (u_max i) v_max (α i) M (r j i) (v j i)
        (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i)) := fun j i _ ↦
    ⟨localBarycenter (G j) (r j) i, hbary_mem j (seq j) i,
      localBarycenter_mem_intrinsicInterior_localHull (G j) (r j) i⟩
  refine ⟨r, v, u, rfl, rfl, fun j i ↦ (seq j).2.2 i,
    fun j ↦ disagreementDiam_le_of_globalHull_subset (seq j).2.1, fun j i ↦ ?_, hlex,
    satisfiesMoreauStrictConvexity_of_lexicographicDMPC hlex hri⟩
  exact ⟨(hu_of j (seq j) i).1.1, Prod.ext (hu_of j (seq j) i).2.symm rfl⟩

/-- Rest-to-rest barycenter consensus for double-integrators: for a nonempty jointly spanning-tree
connected network (`0 < ℓ`), starting from any `(r₀, v₀)` with `‖v₀ i‖ ≤ v_max` and horizon
`M ≥ doubleIntegratorRestHorizon r₀ v_max u_min`, steering each agent to
`(localBarycenter (G j) (r j) i, 0)` yields a globally feasible trajectory `(r, v, u)` satisfying
`SatisfiesUniformMoreauStrictConvexity` and `AchievesAsymptoticConsensus r`. -/
theorem doubleIntegrator_restToRest_achievesAsymptoticConsensus {B_conn : ℕ}
    (hℓ : 0 < ℓ) {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    (r₀ v₀ : AgentState ℓ d)
    {v_max u_min : ℝ} (hv_nonneg : 0 ≤ v_max) (hv₀ : ∀ i, ‖v₀ i‖ ≤ v_max)
    (hu_min : 0 < u_min) {u_max : Fin ℓ → ℝ} (hu_le : ∀ i, u_min ≤ u_max i)
    {M : ℕ} (hM : doubleIntegratorRestHorizon r₀ v_max u_min ≤ M)
    {α : Fin ℓ → ℝ → ℝ} (hα : ∀ i r, 0 ≤ r → 0 ≤ α i r) :
    ∃ (r v : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin d)),
      r 0 = r₀ ∧ v 0 = v₀ ∧ (∀ j i, v (j + 1) i = 0) ∧
      (∀ j i, IsDoubleIntegratorPositionOCPFeasible (u_max i) (α i) M (r j i) (v j i)
          (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i) (u j i) ∧
        (r (j + 1) i, v (j + 1) i) =
          doubleIntegratorRollout (r j i) (v j i) (extendControl (u j i)) M) ∧
      SatisfiesUniformMoreauStrictConvexity G r (ℓ : ℝ)⁻¹ ∧ AchievesAsymptoticConsensus r := by
  let M₁ := ⌈2 * v_max / u_min⌉₊
  let M₂ := ⌈Real.sqrt ((disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min)⌉₊
  obtain ⟨r, hr0, hr_step, hU, hcons⟩ :
      ∃ r : ℕ → AgentState ℓ d, r 0 = r₀ ∧ (∀ j, r (j + 1) = barycenterUpdate G j (r j)) ∧
        SatisfiesUniformMoreauStrictConvexity G r (ℓ : ℝ)⁻¹ ∧ AchievesAsymptoticConsensus r :=
    ⟨updateTrajectory (barycenterUpdate G) 0 r₀, updateTrajectory_zero (barycenterUpdate G) 0 r₀,
      fun j ↦ by rw [updateTrajectory_succ, zero_add],
      satisfiesUniformMoreauStrictConvexity_barycenterUpdate hℓ G r₀,
      barycenterUpdate_achievesAsymptoticConsensus hℓ hG r₀⟩
  obtain ⟨v, hv0, hv_succ⟩ :
      ∃ v : ℕ → AgentState ℓ d, v 0 = v₀ ∧ ∀ j, v (j + 1) = 0 :=
    ⟨fun j ↦ match j with | 0 => v₀ | _ + 1 => 0, rfl, fun _ ↦ rfl⟩
  have hanti := disagreementDiam_antitone_of_satisfiesHullInclusion hU.2.1
  have hv_bound : ∀ j i, ‖v j i‖ ≤ v_max := fun j i ↦ by
    cases j with
    | zero => rw [hv0]; exact hv₀ i
    | succ j => rw [hv_succ j]; simp [hv_nonneg]
  refine ⟨r, v, fun j i ↦ doubleIntegratorRestToRest M₁ M₂ M (r j i) (v j i)
      (localBarycenter (G j) (r j) i), hr0, hv0, fun j i ↦ by rw [hv_succ j]; rfl,
    fun j i ↦ ?_, hU, hcons⟩
  obtain ⟨hfeas, hend⟩ := doubleIntegrator_restToRest_step_endpoint (G j) r₀ (r j) (v j) i
    hv_nonneg (hv_bound j i) hu_min (hu_le i) hM (hr0 ▸ hanti (Nat.zero_le j))
    (hα i _ (norm_nonneg _))
  refine ⟨hfeas, ?_⟩
  rw [hend, hr_step j, barycenterUpdate_apply, hv_succ j]; rfl

/-- End-to-end double-integrator lexicographic DMPC asymptotic consensus under uniform positive
convex-combination weights from any initial `(r₀, v₀)` with `‖v₀ i‖ ≤ v_max`. -/
theorem doubleIntegrator_lexicographicDMPC_achievesAsymptoticConsensus_uniform {B_conn : ℕ}
    (hℓ : 0 < ℓ) {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    (r₀ v₀ : AgentState ℓ d)
    {v_max u_min : ℝ} (hv_nonneg : 0 ≤ v_max) (hv₀ : ∀ i, ‖v₀ i‖ ≤ v_max)
    (hu_min : 0 < u_min) {u_max : Fin ℓ → ℝ} (hu_le : ∀ i, u_min ≤ u_max i)
    {M : ℕ} (hM : doubleIntegratorRestHorizon r₀ v_max u_min ≤ M)
    {α : Fin ℓ → ℝ → ℝ} (hα : ∀ i r, 0 ≤ r → 0 ≤ α i r) {μ : ℝ} (hμ : 0 < μ)
    (hw : ∀ j x (w_vel : AgentState ℓ d), disagreementDiam x ≤ disagreementDiam r₀ →
      (∀ i, ‖w_vel i‖ ≤ v_max) →
      ∀ i ξ, IsLexicographicSelection (localHull (G j) x i)
        (doubleIntegratorBoundedVelTerminalSet (u_max i) v_max (α i) M (x i) (w_vel i)
          (localBarycenter (G j) x i) (localHull (G j) x i)) ξ →
        let _ := Classical.decRel (G j).Adj
        ∃ c : Fin ℓ → ℝ, (∀ k ∈ (G j).closedInNeighbors i, μ ≤ c k) ∧
          (∑ k ∈ (G j).closedInNeighbors i, c k = 1) ∧
          ξ = ∑ k ∈ (G j).closedInNeighbors i, c k • x k) :
    ∃ (r v : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin d)),
      r 0 = r₀ ∧ v 0 = v₀ ∧ (∀ j i, ‖v j i‖ ≤ v_max) ∧
      (∀ j, disagreementDiam (r j) ≤ disagreementDiam r₀) ∧
      (∀ j i, IsDoubleIntegratorPositionOCPFeasible (u_max i) (α i) M (r j i) (v j i)
          (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i) (u j i) ∧
        (r (j + 1) i, v (j + 1) i) =
          doubleIntegratorRollout (r j i) (v j i) (extendControl (u j i)) M) ∧
      IsLexicographicDMPCTrajectory G r (fun j i ↦
        doubleIntegratorBoundedVelTerminalSet (u_max i) v_max (α i) M (r j i) (v j i)
          (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i)) ∧
      SatisfiesMoreauStrictConvexity G r ∧ AchievesAsymptoticConsensus r := by
  obtain ⟨r, v, u, hr0, hv0, hv_bound, hdiam, htraj, hlex, hM_sc⟩ :=
    exists_doubleIntegrator_lexicographicDMPCTrajectory r₀ v₀ hv_nonneg hv₀ hu_min hu_le hM hα
  exact ⟨r, v, u, hr0, hv0, hv_bound, hdiam, htraj, hlex, hM_sc,
    achievesAsymptoticConsensus_of_uniformMoreauStrictConvexity hℓ hG
      ⟨hμ, hM_sc.1, fun j i ↦ hw j (r j) (v j) (hdiam j) (hv_bound j) i (r (j + 1) i)
        (hlex j i).2⟩⟩

/-- End-to-end double-integrator lexicographic DMPC asymptotic consensus under a continuous
graph-dependent position selection law `Φ` from any initial `(r₀, v₀)` with `‖v₀ i‖ ≤ v_max`. -/
theorem doubleIntegrator_lexicographicDMPC_achievesAsymptoticConsensus_continuous {B_conn : ℕ}
    (hℓ : 0 < ℓ) {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    (r₀ v₀ : AgentState ℓ d)
    {v_max u_min : ℝ} (hv_nonneg : 0 ≤ v_max) (hv₀ : ∀ i, ‖v₀ i‖ ≤ v_max)
    (hu_min : 0 < u_min) {u_max : Fin ℓ → ℝ} (hu_le : ∀ i, u_min ≤ u_max i)
    {M : ℕ} (hM : doubleIntegratorRestHorizon r₀ v_max u_min ≤ M)
    {α : Fin ℓ → ℝ → ℝ} (hα : ∀ i r, 0 ≤ r → 0 ≤ α i r)
    {Φ : _root_.Digraph (Fin ℓ) → AgentState ℓ d → AgentState ℓ d}
    (hcont : ∀ H, Continuous (Φ H)) (hhull_Φ : ∀ H x i, Φ H x i ∈ localHull H x i)
    (hsel : ∀ H x (w_vel : AgentState ℓ d), globalHull x ⊆ globalHull r₀ →
      (∀ i, ‖w_vel i‖ ≤ v_max) →
      ∀ i, IsLexicographicSelection (localHull H x i)
        (doubleIntegratorBoundedVelTerminalSet (u_max i) v_max (α i) M (x i) (w_vel i)
          (localBarycenter H x i) (localHull H x i)) (Φ H x i)) :
    ∃ (r v : ℕ → AgentState ℓ d) (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin d)),
      r 0 = r₀ ∧ v 0 = v₀ ∧ (∀ j, r (j + 1) = Φ (G j) (r j)) ∧ (∀ j i, ‖v j i‖ ≤ v_max) ∧
      (∀ j, disagreementDiam (r j) ≤ disagreementDiam r₀) ∧
      (∀ j i, IsDoubleIntegratorPositionOCPFeasible (u_max i) (α i) M (r j i) (v j i)
          (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i) (u j i) ∧
        (r (j + 1) i, v (j + 1) i) =
          doubleIntegratorRollout (r j i) (v j i) (extendControl (u j i)) M) ∧
      IsLexicographicDMPCTrajectory G r (fun j i ↦
        doubleIntegratorBoundedVelTerminalSet (u_max i) v_max (α i) M (r j i) (v j i)
          (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i)) ∧
      SatisfiesMoreauStrictConvexity G r ∧ AchievesAsymptoticConsensus r := by
  let K : Set (AgentState ℓ d) := {x | globalHull x ⊆ globalHull r₀}
  obtain ⟨r, hr0, hr_step⟩ :
      ∃ r : ℕ → AgentState ℓ d, r 0 = r₀ ∧ ∀ j, r (j + 1) = Φ (G j) (r j) :=
    ⟨updateTrajectory (fun j x ↦ Φ (G j) x) 0 r₀,
      updateTrajectory_zero _ 0 r₀, fun j ↦ by rw [updateTrajectory_succ, zero_add]⟩
  have hK_inv : ∀ H x, x ∈ K → Φ H x ∈ K := fun H x hx ↦
    (globalHull_subset_of_forall_mem_localHull H (hhull_Φ H x)).trans hx
  have hri_K : ∀ H x i, x ∈ K → (localHull H x i).Nontrivial →
      Φ H x i ∈ intrinsicInterior ℝ (localHull H x i) := fun H x i hx hnt ↦ by
    have hri0 : SatisfiesRIExistence (localHull H x i)
        (doubleIntegratorBoundedVelTerminalSet (u_max i) v_max (α i) M (x i) 0
          (localBarycenter H x i) (localHull H x i)) := fun _ ↦ by
      obtain ⟨hfeas, hend⟩ := doubleIntegrator_restToRest_step_endpoint H r₀ x 0 i hv_nonneg
        (by simp [hv_nonneg]) hu_min (hu_le i) hM (disagreementDiam_le_of_globalHull_subset hx)
        (hα i _ (norm_nonneg _))
      have h0 : (0 : AgentState ℓ d) i = 0 := rfl
      simp only [h0] at hfeas hend
      exact ⟨localBarycenter H x i,
        ⟨_, ⟨hfeas, by rw [hend]; simpa only [norm_zero] using hv_nonneg⟩, congrArg Prod.fst hend⟩,
        localBarycenter_mem_intrinsicInterior_localHull H x i⟩
    exact lexicographicSelection_mem_intrinsicInterior (isCompact_localHull H x i) hnt
      (doubleIntegratorBoundedVelTerminalSet_subset_hull _ _ _ _ _ _ _ _) hri0
      (hsel H x 0 hx (fun _ ↦ by simp [hv_nonneg]) i)
  obtain ⟨hrK, hcons⟩ := achievesAsymptoticConsensus_of_continuous_on_closed hℓ hG
    (isClosed_globalHull_subset r₀) r₀ Subset.rfl hcont hhull_Φ hK_inv hri_K hr0 hr_step
  let VState := {w : AgentState ℓ d // ∀ i, ‖w i‖ ≤ v_max}
  have hu_ex : ∀ (j : ℕ) (s : VState) (i : Fin ℓ),
      ∃ u_step : Fin M → EuclideanSpace ℝ (Fin d),
        IsDoubleIntegratorBoundedVelOCPFeasible (u_max i) v_max (α i) M (r j i) (s.1 i)
          (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i) u_step ∧
        (doubleIntegratorRollout (r j i) (s.1 i) (extendControl u_step) M).1 = r (j + 1) i :=
    fun j s i ↦ mem_doubleIntegratorBoundedVelTerminalSet_iff.1
      (hr_step j ▸ (hsel (G j) (r j) s.1 (hrK j) s.2 i).1)
  let u_of : ∀ (j : ℕ) (s : VState) (i : Fin ℓ), Fin M → EuclideanSpace ℝ (Fin d) :=
    fun j s i ↦ Classical.choose (hu_ex j s i)
  have hu_of : ∀ (j : ℕ) (s : VState) (i : Fin ℓ),
      IsDoubleIntegratorBoundedVelOCPFeasible (u_max i) v_max (α i) M (r j i) (s.1 i)
        (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i) (u_of j s i) ∧
      (doubleIntegratorRollout (r j i) (s.1 i) (extendControl (u_of j s i)) M).1 =
        r (j + 1) i := fun j s i ↦ Classical.choose_spec (hu_ex j s i)
  let vseq : ℕ → VState := Nat.rec ⟨v₀, hv₀⟩ fun j s ↦
    ⟨WithLp.toLp 2 fun i ↦ (doubleIntegratorRollout (r j i) (s.1 i)
      (extendControl (u_of j s i)) M).2, fun i ↦ (hu_of j s i).1.2⟩
  refine ⟨r, fun j ↦ (vseq j).1, fun j ↦ u_of j (vseq j), hr0, rfl, hr_step,
    fun j i ↦ (vseq j).2 i, fun j ↦ disagreementDiam_le_of_globalHull_subset (hrK j),
    fun j i ↦ ⟨(hu_of j (vseq j) i).1.1, Prod.ext (hu_of j (vseq j) i).2.symm rfl⟩,
    fun j i ↦ ⟨doubleIntegratorBoundedVelTerminalSet_subset_hull _ _ _ _ _ _ _ _,
      hr_step j ▸ hsel (G j) (r j) (vseq j).1 (hrK j) (vseq j).2 i⟩,
    ⟨fun j i ↦ hr_step j ▸ hhull_Φ (G j) (r j) i,
      fun j i hnt ↦ hr_step j ▸ hri_K (G j) (r j) i (hrK j) hnt⟩, hcons⟩

end DoubleIntegratorClosedLoop

end Dynamics

end Papers.arxiv_2602_14714
