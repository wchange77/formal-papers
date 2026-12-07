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

public import Papers.arxiv_2310_03289.CollaborativeCounterexamples
public import Papers.arxiv_2310_03289.NetworkedSIS

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Repaired Star Convergence and Networked SIS Collaborative Safety Synthesis

Formalization of the multi-round repaired 3-node star convergence theorem for Section 4
(`\label{sec:colab_safety}`, Theorem 2 `\label{thm:colab_alg_convergence}`) and the direct
Section 5-to-Section 4 bridges connecting the networked SIS epidemic model (`NetworkedSIS`) to
`IsAdmissibleControlSet`, `IsWeaklyNonInterferingAt`, `IsTerminallyInfeasibleState`,
`collabSafetyStep` / `collabSafetyOuterLoop`, and
`decentralized_collab_forward_invariant` (Corollary 1) from Brooks A. Butler and Philip E. Paré,
*"Collaborative Safety-Critical Control for Dynamically Coupled Networked Systems"*
(`arXiv:2310.03289v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* **Repaired multi-round star convergence**: `thm2_repaired_star_converges`.
* **Networked SIS Section 4–5 bridges (`main.tex` lines 748–759)**:
  - `sis_isAdmissibleControlSet`: `0 ≤ sis.ubar i` implies `IsAdmissibleControlSet` and compactness
    of `(sisToNetwork sis).controlSet i`.
  - `sis_isWeaklyNonInterferingAt_iff` and `sis_isWeaklyNonInterferingAt_of_safe_pos`: exact
    characterization and interior safe-set verification of `IsWeaklyNonInterferingAt` on
    `sisToNetwork sis`.
  - `sis_ccbfSelfCapability_eq` and `sis_continuousOn_ccbfSelfCapability`: quadratic polynomial
    evaluation and continuity of `ccbfSelfCapability` on `sisToNetwork sis`.
  - `sisBenchmark3_init_not_terminallyInfeasible` and `sisBenchmark3_init_collabSafety_oneStep`:
    at `sisBenchInit = (0.04, 0.01, 0.02)`, `sisBenchmark3` is not terminally infeasible and
    `collabSafetyStep` converges in 1 outer step to nonempty closed convex constrained control sets
    with nonnegative responsibility deficits `0 ≤ deltas i` and a jointly safe control profile.
  - `sis_decentralized_collab_forward_invariant`: specialization of Corollary 1
    (`decentralized_collab_forward_invariant_along`) to `sisToNetwork sis`, proving forward
    invariance of `sisNodeSafeSet sis i` and `ccbfSet1 ∩ ccbfSet2` under decentralized collaborative
    safety filtering from initial filter feasibility at `t = 0`.
  - `sisBenchmark3_equilibrium_trajectory_witness`: concrete 3-node trajectory witness on
    `sisBenchmark3` instantiating both `sis_ccbf_forward_invariant` and
    `sis_decentralized_collab_forward_invariant`.

## Source correspondence

* `main.tex`:
  - Section 4 (`\label{sec:colab_safety}`, Theorem 2 `\label{thm:colab_alg_convergence}`,
    lines 630–673): `thm2_repaired_star_converges`.
  - Section 5 (`\label{sec:applications}`, lines 748–759): `sis_isAdmissibleControlSet`,
    `sis_isWeaklyNonInterferingAt_iff`, `sis_isWeaklyNonInterferingAt_of_safe_pos`,
    `sisBenchmark3_init_not_terminallyInfeasible`, `sisBenchmark3_init_collabSafety_oneStep`,
    `sis_decentralized_collab_forward_invariant`, `sisBenchmark3_equilibrium_trajectory_witness`.

## Formalization Notes

* On `starCounterNet`, Algorithm 3 (`\label{alg:coordinate}`, line 560) traps source node `0` in an
  unsafe interval unless source nodes (`inNeighbors = ∅`) filter to locally self-viable controls;
  `thm2_repaired_star_converges` proves convergence of `collabSafetyOuterLoop` under that source
  filter (`README.md#formalization-notes` §4).
* In Section 5 (`lines 749–753`), strict weak non-interference on $[0, 1]^n$ requires interior
  positivity $x_i > 0$ and $x_k < 1$ (`sis_isWeaklyNonInterferingAt_iff`;
  `README.md#formalization-notes` §5.3), and
  Corollary 1 specialization uses initial filter feasibility at `t = 0`
  (`README.md#formalization-notes` §2).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_03289

/-! ## 1. Repaired Multi-Round 3-Node Star Convergence -/

section RepairedStarConvergence

/-- **Repaired 3-node star convergence**: filtering source nodes (`inNeighbors = ∅`) to locally
self-viable controls `U_self 0 = [0, 1/16]` on `starCounterNet` causes the guarded outer loop
`collabSafetyOuterLoop` (for any inner fuel `K + 2` and outer fuel `τ + 1`) to halt with
`0 ≤ deltas i` at all nodes, returning safe nonempty control sets `{1/16}`, `[0, 1]`, and
`[7/16, 1]`. -/
theorem thm2_repaired_star_converges (K τ : ℕ) :
    let w := fun i ↦ couplingL1Weight starCounterNet i (starBarriers i)
      (oneHopProj starCounterGraph (fun _ ↦ 1) i starInitState)
    let U_self : ∀ i : Fin 3, Set (NodeControl (fun _ ↦ 1) i) := fun i ↦
      {u_i ∈ starCounterNet.controlSet i |
        inNeighbors starCounterGraph i = ∅ →
          0 ≤ ccbfSelfCapability starCounterNet i (starBarriers i) (fun _ ↦ 0) id id
            (twoHopProj starCounterGraph (fun _ ↦ 1) i starInitState) u_i}
    let st := collabSafetyOuterLoop starCounterNet starBarriers (fun _ _ ↦ 0) (fun _ ↦ id)
      (fun _ ↦ id) starInitState U_self w (K + 2) (τ + 1)
      { initCollabNetworkState starCounterNet with controlSets := U_self }
    (∀ i : Fin 3, 0 ≤ st.deltas i) ∧
    (∀ i : Fin 3, st.controlSets i ⊆ starCounterNet.controlSet i ∧ (st.controlSets i).Nonempty) ∧
    ∃ u : NetControl (fun _ ↦ 1), (∀ i : Fin 3, u i ∈ st.controlSets i) ∧
      ∀ i : Fin 3, 0 ≤ ccbfPsi2 starCounterNet i (starBarriers i) (fun _ ↦ 0) id id
        (twoHopProj starCounterGraph (fun _ ↦ 1) i starInitState) (u i)
        (inNeighborControlProj starCounterGraph (fun _ ↦ 1) i u) := by
  classical
  intro w U_self st
  obtain ⟨hw0, hw2, hsum_w⟩ := star_w_vals w rfl
  have hk01 : (1 : Fin 3) ∈ outNeighbors starCounterGraph 0 := by simp
  have hk21 : (1 : Fin 3) ∈ outNeighbors starCounterGraph 2 := by simp
  have hU0 : U_self 0 = {u | u 0 ∈ Icc (0 : ℝ) (1 / 16)} := by
    ext u
    have hmem : u ∈ starCounterNet.controlSet 0 ↔ u 0 ∈ Icc (0 : ℝ) 1 := Iff.rfl
    have hnb : inNeighbors starCounterGraph 0 = ∅ := inNeighbors_starCounterGraph_zero
    change (u ∈ starCounterNet.controlSet 0 ∧ (inNeighbors starCounterGraph 0 = ∅ →
      0 ≤ ccbfSelfCapability starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
        (twoHopProj starCounterGraph (fun _ ↦ 1) 0 starInitState) u)) ↔
      u 0 ∈ Icc (0 : ℝ) (1 / 16)
    rw [hmem, star_eval_all.1, mem_Icc, mem_Icc]
    exact ⟨fun ⟨⟨hu0, _⟩, hs⟩ ↦ ⟨hu0, by linarith [hs hnb]⟩,
      fun ⟨hu0, hu16⟩ ↦ ⟨⟨hu0, by linarith⟩, fun _ ↦ by linarith⟩⟩
  have hU1 : U_self 1 = {u | u 0 ∈ Icc (0 : ℝ) 1} := by
    ext u
    simp only [U_self, Set.mem_ofPred_eq, mem_starCounterNet_controlSet_iff, mem_Icc]
    have hne : inNeighbors starCounterGraph 1 ≠ ∅ := fun h ↦ by
      have := star_in_01; rw [h] at this; simp at this
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h0 ↦ (hne h0).elim⟩⟩
  have hU2 : U_self 2 = {u | u 0 ∈ Icc (0 : ℝ) 1} := by
    ext u
    have hmem : u ∈ starCounterNet.controlSet 2 ↔ u 0 ∈ Icc (0 : ℝ) 1 := Iff.rfl
    change (u ∈ starCounterNet.controlSet 2 ∧ (inNeighbors starCounterGraph 2 = ∅ →
      0 ≤ ccbfSelfCapability starCounterNet 2 (starBarriers 2) (fun _ ↦ 0) id id
        (twoHopProj starCounterGraph (fun _ ↦ 1) 2 starInitState) u)) ↔
      u 0 ∈ Icc (0 : ℝ) 1
    rw [hmem, star_eval_all.2.2]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ by linarith [h.2]⟩⟩
  let st0 : CollabNetworkState starCounterNet.graph (fun _ ↦ 1) :=
    { initCollabNetworkState starCounterNet with controlSets := U_self }
  let step := collabSafetyStep starCounterNet starBarriers (fun _ _ ↦ 0) (fun _ ↦ id) (fun _ ↦ id)
    starInitState U_self w (K + 2)
  have hst1 : let s1 := step st0
      s1.controlSets 0 = {u | u 0 ∈ Icc (1 / 16 : ℝ) (1 / 16)} ∧
      s1.controlSets 1 = {u | u 0 ∈ Icc (0 : ℝ) 1} ∧
      s1.controlSets 2 = {u | u 0 ∈ Icc (7 / 16 : ℝ) 1} ∧
      s1.reqIn 1 ⟨0, star_in_01⟩ = -1 / 16 ∧ s1.reqIn 1 ⟨2, star_in_21⟩ = -7 / 16 ∧
      (∀ i : Fin 3, 0 ≤ s1.deltas i) := by
    let cbar0 : Fin 3 → ℝ := fun i ↦ maxCapability starCounterNet i (starBarriers i)
      (fun _ ↦ 0) id id (twoHopProj starCounterGraph (fun _ ↦ 1) i starInitState)
      (st0.controlSets i)
    have hc1 : cbar0 1 = -1 / 2 := star_maxCap_1 ⟨0, by dsimp [st0]; rw [hU1]; simp⟩
    let st0' : CollabNetworkState starCounterNet.graph (fun _ ↦ 1) :=
      { st0 with constrainedIn := fun _ ↦ ∅, iterCount := fun i ↦ st0.iterCount i + 1 }
    have hu0' : Finset.univ.filter (fun l : inNeighbors starCounterNet.graph 1 ↦
        l.1 ∉ st0'.constrainedIn 1) = Finset.univ := by
      ext l; simp [st0']
    have hw0' : w 1 ⟨0, star_in_01⟩ = 1 := hw0
    have hw2' : w 1 ⟨2, star_in_21⟩ = 1 := hw2
    have hmsg10 : collabDeltaMsg st0' cbar0 w 1 ⟨0, star_in_01⟩ = -1 / 4 := by
      rw [collabDeltaMsg_of_notMem (by simp [st0']), hu0', responsibilityShare_def,
        responsibilityDeficit_def, hc1]
      simp only [st0', st0, initCollabNetworkState_reqIn, Finset.sum_const_zero, sub_zero,
        Finset.univ_eq_attach]
      rw [show (∑ x ∈ (inNeighbors starCounterNet.graph 1).attach, w 1 ↑x) =
        ∑ l : inNeighbors starCounterGraph 1, w 1 l from rfl, hsum_w, hw0']
      norm_num
    have hmsg12 : collabDeltaMsg st0' cbar0 w 1 ⟨2, star_in_21⟩ = -1 / 4 := by
      rw [collabDeltaMsg_of_notMem (by simp [st0']), hu0', responsibilityShare_def,
        responsibilityDeficit_def, hc1]
      simp only [st0', st0, initCollabNetworkState_reqIn, Finset.sum_const_zero, sub_zero,
        Finset.univ_eq_attach]
      rw [show (∑ x ∈ (inNeighbors starCounterNet.graph 1).attach, w 1 ↑x) =
        ∑ l : inNeighbors starCounterGraph 1, w 1 l from rfl, hsum_w, hw2']
      norm_num
    have hmsg10_k : ∀ k : outNeighbors starCounterGraph 0,
        collabDeltaMsg st0' cbar0 w k.1 ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩ =
          -1 / 4 := fun ⟨k, hk⟩ ↦ by
      have hk1 : k = 1 := mem_outNeighbors_starCounterGraph_zero k |>.mp hk
      subst hk1; exact hmsg10
    have hmsg12_k : ∀ k : outNeighbors starCounterGraph 2,
        collabDeltaMsg st0' cbar0 w k.1 ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩ =
          -1 / 4 := fun ⟨k, hk⟩ ↦ by
      have hk1 : k = 1 := mem_outNeighbors_starCounterGraph_two k |>.mp hk
      subst hk1; exact hmsg12
    have hc1_0 : coordinateStep (U_self 0) (outCouplingCoeff starCounterNet starBarriers
        starInitState 0) (st0'.reqOut 0) (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
          ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩) =
        { controlSet := {WithLp.toLp 2 fun _ ↦ (1 / 16 : ℝ)}
          reqOut := fun _ ↦ -1 / 16, adjOut := fun _ ↦ 3 / 16 } := by
      have heq := star_coord_leaf_gt star_outCoeff_0 hk01 (a := 0) (b := 1 / 16) (r := 0)
        (m := -1 / 4) (by norm_num) (by norm_num) (st0'.reqOut 0)
        (fun k ↦ collabDeltaMsg st0' cbar0 w k.1 ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)
        (fun _ ↦ rfl) hmsg10_k
      rw [hU0]; exact heq.trans (by congr 1 <;> funext _ <;> norm_num)
    have hc1_2 : coordinateStep (U_self 2) (outCouplingCoeff starCounterNet starBarriers
        starInitState 2) (st0'.reqOut 2) (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
          ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩) =
        { controlSet := {u | u 0 ∈ Icc (1 / 4 : ℝ) 1}
          reqOut := fun _ ↦ -1 / 4, adjOut := fun _ ↦ 0 } := by
      have heq := star_coord_leaf_ge star_outCoeff_2 hk21 (a := 0) (b := 1) (r := 0)
        (m := -1 / 4) (by norm_num) (by norm_num) (st0'.reqOut 2)
        (fun k ↦ collabDeltaMsg st0' cbar0 w k.1 ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)
        (fun _ ↦ rfl) hmsg12_k
      rw [hU2]; exact heq.trans (by
        congr 1
        · ext u; simp only [Set.mem_ofPred_eq, mem_Icc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
        · funext _; norm_num)
    have hnoAdj1 : ¬ collabRoundNoAdj U_self
        (outCouplingCoeff starCounterNet starBarriers starInitState) cbar0 w st0' := fun h ↦ by
      have := h 0 ⟨1, hk01⟩
      rw [collaborateRoundCoord_def, hc1_0] at this; norm_num at this
    let r1 := collaborateRound U_self
      (outCouplingCoeff starCounterNet starBarriers starInitState) cbar0 w st0'
    have hr1_c : r1.constrainedIn 1 = {0} := by
      ext j
      change j ∈ st0'.constrainedIn 1 ∪ Finset.image Subtype.val
          (Finset.univ.filter fun l : inNeighbors starCounterNet.graph 1 ↦
            0 < (collaborateRoundCoord U_self (outCouplingCoeff starCounterNet starBarriers
              starInitState) cbar0 w st0' l.1).adjOut
              ⟨1, mem_inNeighbors_iff_mem_outNeighbors.mp l.2⟩) ↔ j ∈ ({0} : Finset (Fin 3))
      rw [show st0'.constrainedIn 1 = ∅ from rfl, Finset.empty_union]
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨⟨l, hl_lt⟩, hl_in⟩, hlt, rfl⟩
        rw [collaborateRoundCoord_def] at hlt
        interval_cases l
        · rfl
        · exfalso; rw [starCounterNet_graph] at hl_in; simp at hl_in
        · change 0 < (coordinateStep (U_self 2) (outCouplingCoeff starCounterNet starBarriers
            starInitState 2) (st0'.reqOut 2) (fun k ↦ collabDeltaMsg st0' cbar0 w k.1
              ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).adjOut _ at hlt
          rw [hc1_2] at hlt; linarith
      · rintro rfl; refine ⟨⟨0, star_in_01⟩, ?_, rfl⟩
        rw [collaborateRoundCoord_def, hc1_0]; norm_num
    have hnot_all : ¬ (∀ i : Fin 3, ∀ j : inNeighbors starCounterGraph i,
        j.1 ∈ r1.constrainedIn i) := fun h ↦ by
      have := h 1 ⟨2, star_in_21⟩; rw [hr1_c] at this; simp at this
    have hm10 : collabDeltaMsg st0' cbar0 w 1 ⟨0, star_in_01⟩ = -1 / 4 := hmsg10
    have hm12 : collabDeltaMsg st0' cbar0 w 1 ⟨2, star_in_21⟩ = -1 / 4 := hmsg12
    have hr1_in0 : r1.reqIn 1 ⟨0, star_in_01⟩ = -1 / 16 := by
      change (collaborateRound U_self _ cbar0 w st0').reqIn 1 ⟨0, star_in_01⟩ = -1 / 16
      rw [collaborateRound_reqIn, collaborateRoundCoord_def, hc1_0, hm10]
      simp [st0', st0]; norm_num
    have hr1_in2 : r1.reqIn 1 ⟨2, star_in_21⟩ = -1 / 4 := by
      change (collaborateRound U_self _ cbar0 w st0').reqIn 1 ⟨2, star_in_21⟩ = -1 / 4
      rw [collaborateRound_reqIn, collaborateRoundCoord_def, hc1_2, hm12]
      simp [st0', st0]
    have hr1_o0 : ∀ k, r1.reqOut 0 k = -1 / 16 := fun k ↦ by
      change (collaborateRound U_self _ cbar0 w st0').reqOut 0 k = -1 / 16
      rw [collaborateRound_reqOut, collaborateRoundCoord_def, hc1_0]
    have hr1_o2 : ∀ k, r1.reqOut 2 k = -1 / 4 := fun k ↦ by
      change (collaborateRound U_self _ cbar0 w st0').reqOut 2 k = -1 / 4
      rw [collaborateRound_reqOut, collaborateRoundCoord_def, hc1_2]
    have hunconst1 : Finset.univ.filter (fun l : inNeighbors starCounterNet.graph 1 ↦
        l.1 ∉ r1.constrainedIn 1) = {⟨2, star_in_21⟩} := by
      ext ⟨⟨l, hl_lt⟩, hl⟩; rw [hr1_c]
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
      interval_cases l
      · exact ⟨fun h ↦ (h rfl).elim,
          fun h ↦ absurd (show (0 : Fin 3) = 2 from congrArg Subtype.val h) (by decide)⟩
      · exfalso; rw [starCounterNet_graph] at hl; simp at hl
      · exact ⟨fun _ ↦ Subtype.ext rfl,
          fun _ h ↦ absurd (show (2 : Fin 3) = 0 from h) (by decide)⟩
    have hfin1 : (Finset.univ : Finset (inNeighbors starCounterNet.graph 1)) =
        {⟨0, star_in_01⟩, ⟨2, star_in_21⟩} := by
      ext ⟨⟨j, hj_lt⟩, hj⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      interval_cases j
      · exact Or.inl (Subtype.ext rfl)
      · exfalso; rw [starCounterNet_graph] at hj; simp at hj
      · exact Or.inr (Subtype.ext rfl)
    have hdel1 : responsibilityDeficit 1 (cbar0 1) (r1.reqIn 1) = -3 / 16 := by
      rw [responsibilityDeficit_def, hc1, hfin1,
        Finset.sum_pair (by intro h; exact absurd (congrArg Subtype.val h) (by decide)),
        hr1_in0, hr1_in2]; norm_num
    have hmsg20 : collabDeltaMsg r1 cbar0 w 1 ⟨0, star_in_01⟩ = 0 :=
      collabDeltaMsg_of_mem (by rw [hr1_c]; simp)
    have hmsg22 : collabDeltaMsg r1 cbar0 w 1 ⟨2, star_in_21⟩ = -3 / 16 := by
      have hnot2 : (2 : Fin 3) ∉ r1.constrainedIn 1 := by rw [hr1_c]; decide
      have hw2' : w 1 ⟨2, star_in_21⟩ = 1 := hw2
      rw [collabDeltaMsg_of_notMem hnot2, hdel1, hunconst1, responsibilityShare_def,
        Finset.sum_singleton, hw2']
      norm_num
    have hmsg20_k : ∀ k : outNeighbors starCounterGraph 0,
        collabDeltaMsg r1 cbar0 w k.1 ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩ = 0 :=
      fun ⟨k, hk⟩ ↦ by
        have hk1 : k = 1 := mem_outNeighbors_starCounterGraph_zero k |>.mp hk
        subst hk1; exact hmsg20
    have hmsg22_k : ∀ k : outNeighbors starCounterGraph 2,
        collabDeltaMsg r1 cbar0 w k.1 ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩ =
          -3 / 16 := fun ⟨k, hk⟩ ↦ by
      have hk1 : k = 1 := mem_outNeighbors_starCounterGraph_two k |>.mp hk
      subst hk1; exact hmsg22
    have hc2_0 : coordinateStep (U_self 0) (outCouplingCoeff starCounterNet starBarriers
        starInitState 0) (r1.reqOut 0) (fun k ↦ collabDeltaMsg r1 cbar0 w k.1
          ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩) =
        { controlSet := {u | u 0 ∈ Icc (1 / 16 : ℝ) (1 / 16)}
          reqOut := fun _ ↦ -1 / 16, adjOut := fun _ ↦ 0 } := by
      have heq := star_coord_leaf_ge star_outCoeff_0 hk01 (a := 0) (b := 1 / 16)
        (r := -1 / 16) (m := 0) (by norm_num) (by norm_num) (r1.reqOut 0) _ hr1_o0 hmsg20_k
      rw [hU0]; exact heq.trans (by
        congr 1
        · ext u; simp only [Set.mem_ofPred_eq, mem_Icc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
        · funext _; norm_num)
    have hc2_2 : coordinateStep (U_self 2) (outCouplingCoeff starCounterNet starBarriers
        starInitState 2) (r1.reqOut 2) (fun k ↦ collabDeltaMsg r1 cbar0 w k.1
          ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩) =
        { controlSet := {u | u 0 ∈ Icc (7 / 16 : ℝ) 1}
          reqOut := fun _ ↦ -7 / 16, adjOut := fun _ ↦ 0 } := by
      have heq := star_coord_leaf_ge star_outCoeff_2 hk21 (a := 0) (b := 1)
        (r := -1 / 4) (m := -3 / 16) (by norm_num) (by norm_num) (r1.reqOut 2) _ hr1_o2 hmsg22_k
      rw [hU2]; exact heq.trans (by
        congr 1
        · ext u; simp only [Set.mem_ofPred_eq, mem_Icc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩
        · funext _; norm_num)
    have hnoAdj2 : collabRoundNoAdj U_self
        (outCouplingCoeff starCounterNet starBarriers starInitState) cbar0 w r1 := by
      intro ⟨i, hi⟩ k; interval_cases i
      · change (collaborateRoundCoord U_self _ cbar0 w r1 0).adjOut k = 0
        rw [collaborateRoundCoord_def, hc2_0]
      · exfalso; rcases k with ⟨k, hk⟩; rw [starCounterNet_graph] at hk; simp at hk
      · change (collaborateRoundCoord U_self _ cbar0 w r1 2).adjOut k = 0
        rw [collaborateRoundCoord_def, hc2_2]
    have hloop : collaborateLoop U_self
        (outCouplingCoeff starCounterNet starBarriers starInitState) cbar0 w (K + 2) st0' =
        collaborateRound U_self
          (outCouplingCoeff starCounterNet starBarriers starInitState) cbar0 w r1 :=
      (collaborateLoop_succ_neg (not_or.mpr ⟨hnoAdj1, hnot_all⟩)).trans
        (collaborateLoop_succ_pos (Or.inl hnoAdj2))
    let r2 := collaborateRound U_self
      (outCouplingCoeff starCounterNet starBarriers starInitState) cbar0 w r1
    have hstep_eq : step st0 =
        { r2 with
          deltas := fun i ↦ responsibilityDeficit i
            (maxCapability starCounterNet i (starBarriers i) (fun _ ↦ 0) id id
              (twoHopProj starCounterNet.graph (fun _ ↦ 1) i starInitState) (r2.controlSets i))
            (r2.reqIn i) } := by
      dsimp only [step]
      rw [collabSafetyStep_def]
      exact congrArg (fun r : CollabNetworkState starCounterNet.graph (fun _ ↦ 1) ↦
          CollabNetworkState.mk r.controlSets r.reqIn r.reqOut r.constrainedIn
            (fun i ↦ responsibilityDeficit i
              (maxCapability starCounterNet i (starBarriers i) (fun _ ↦ 0) id id
                (twoHopProj starCounterNet.graph (fun _ ↦ 1) i starInitState) (r.controlSets i))
              (r.reqIn i)) r.iterCount)
        (by rw [show (fun i ↦ maxCapability starCounterNet i (starBarriers i) (fun _ ↦ 0) id id
          (twoHopProj starCounterNet.graph (fun _ ↦ 1) i starInitState) (st0.controlSets i)) =
          cbar0 from rfl,
          show CollabNetworkState.mk st0.controlSets st0.reqIn st0.reqOut (fun _ ↦ ∅)
            st0.deltas (fun i ↦ st0.iterCount i + 1) = st0' from rfl]; exact hloop)
    have hs1_c0 : r2.controlSets 0 = {u | u 0 ∈ Icc (1 / 16 : ℝ) (1 / 16)} := by
      change (coordinateStep (U_self 0) (outCouplingCoeff starCounterNet starBarriers
        starInitState 0) (r1.reqOut 0) (fun k ↦ collabDeltaMsg r1 cbar0 w k.1
          ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).controlSet = _
      rw [hc2_0]
    have hs1_c1 : r2.controlSets 1 = {u | u 0 ∈ Icc (0 : ℝ) 1} := by
      change (coordinateStep (U_self 1) (outCouplingCoeff starCounterNet starBarriers
        starInitState 1) (r1.reqOut 1) (fun k ↦ collabDeltaMsg r1 cbar0 w k.1
          ⟨1, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).controlSet = _
      exact (congrArg CoordinateOutcome.controlSet (star_coord_mid (U1 := U_self 1)
        ⟨0, by rw [hU1]; simp⟩ (r1.reqOut 1) _)).trans hU1
    have hs1_c2 : r2.controlSets 2 = {u | u 0 ∈ Icc (7 / 16 : ℝ) 1} := by
      change (coordinateStep (U_self 2) (outCouplingCoeff starCounterNet starBarriers
        starInitState 2) (r1.reqOut 2) (fun k ↦ collabDeltaMsg r1 cbar0 w k.1
          ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).controlSet = _
      rw [hc2_2]
    have hm20 : collabDeltaMsg r1 cbar0 w 1 ⟨0, star_in_01⟩ = 0 := hmsg20
    have hm22 : collabDeltaMsg r1 cbar0 w 1 ⟨2, star_in_21⟩ = -3 / 16 := hmsg22
    have hs1_i0 : r2.reqIn 1 ⟨0, star_in_01⟩ = -1 / 16 := by
      change r1.reqIn 1 ⟨0, star_in_01⟩ + collabDeltaMsg r1 cbar0 w 1 ⟨0, star_in_01⟩ +
        (coordinateStep (U_self 0) (outCouplingCoeff starCounterNet starBarriers starInitState 0)
          (r1.reqOut 0) (fun k ↦ collabDeltaMsg r1 cbar0 w k.1
            ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).adjOut
          ⟨1, mem_inNeighbors_iff_mem_outNeighbors.mp star_in_01⟩ = -1 / 16
      rw [hc2_0, hr1_in0, hm20]; norm_num
    have hs1_i2 : r2.reqIn 1 ⟨2, star_in_21⟩ = -7 / 16 := by
      change r1.reqIn 1 ⟨2, star_in_21⟩ + collabDeltaMsg r1 cbar0 w 1 ⟨2, star_in_21⟩ +
        (coordinateStep (U_self 2) (outCouplingCoeff starCounterNet starBarriers starInitState 2)
          (r1.reqOut 2) (fun k ↦ collabDeltaMsg r1 cbar0 w k.1
            ⟨2, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).adjOut
          ⟨1, mem_inNeighbors_iff_mem_outNeighbors.mp star_in_21⟩ = -7 / 16
      rw [hc2_2, hr1_in2, hm22]; norm_num
    have hcb1_0 : maxCapability starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
        (twoHopProj starCounterGraph (fun _ ↦ 1) 0 starInitState) (r2.controlSets 0) = 0 := by
      rw [hs1_c0, star_maxCap_0 (by norm_num)]; norm_num
    have hcb1_1 : maxCapability starCounterNet 1 (starBarriers 1) (fun _ ↦ 0) id id
        (twoHopProj starCounterGraph (fun _ ↦ 1) 1 starInitState) (r2.controlSets 1) =
        -1 / 2 := by
      rw [hs1_c1]; exact star_maxCap_1 ⟨0, by simp⟩
    have hcb1_2 : maxCapability starCounterNet 2 (starBarriers 2) (fun _ ↦ 0) id id
        (twoHopProj starCounterGraph (fun _ ↦ 1) 2 starInitState) (r2.controlSets 2) =
        9 / 8 := by
      rw [hs1_c2, star_maxCap_2 (by norm_num)]; norm_num
    dsimp only
    rw [hstep_eq]
    refine ⟨hs1_c0, hs1_c1, hs1_c2, hs1_i0, hs1_i2, fun i ↦ ?_⟩
    rcases i with ⟨i, hi⟩; interval_cases i
    · change 0 ≤ responsibilityDeficit 0
        (maxCapability starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
          (twoHopProj starCounterGraph (fun _ ↦ 1) 0 starInitState) (r2.controlSets 0)) _
      rw [responsibilityDeficit_def, hcb1_0, Finset.sum_eq_zero (fun ⟨j, hj⟩ _ ↦ by
        exfalso; rw [starCounterNet_graph] at hj; simp at hj), sub_zero]
    · change 0 ≤ responsibilityDeficit 1
        (maxCapability starCounterNet 1 (starBarriers 1) (fun _ ↦ 0) id id
          (twoHopProj starCounterGraph (fun _ ↦ 1) 1 starInitState) (r2.controlSets 1))
        (r2.reqIn 1)
      rw [responsibilityDeficit_def, hcb1_1, hfin1,
        Finset.sum_pair (by intro h; exact absurd (congrArg Subtype.val h) (by decide)),
        hs1_i0, hs1_i2]; norm_num
    · change 0 ≤ responsibilityDeficit 2
        (maxCapability starCounterNet 2 (starBarriers 2) (fun _ ↦ 0) id id
          (twoHopProj starCounterGraph (fun _ ↦ 1) 2 starInitState) (r2.controlSets 2)) _
      rw [responsibilityDeficit_def, hcb1_2, Finset.sum_eq_zero (fun ⟨j, hj⟩ _ ↦ by
        exfalso; rw [starCounterNet_graph] at hj; simp at hj)]
      norm_num
  rcases hst1 with ⟨hs1_0, hs1_1, hs1_2, _, _, hs1_del⟩
  have hst_eq : st = step st0 := collabSafetyOuterLoop_succ_pos hs1_del
  rw [hst_eq]
  have hfin1 : (Finset.univ : Finset (inNeighbors starCounterNet.graph 1)) =
      {⟨0, star_in_01⟩, ⟨2, star_in_21⟩} := by
    ext ⟨⟨j, hj_lt⟩, hj⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    interval_cases j
    · exact Or.inl (Subtype.ext rfl)
    · exfalso; rw [starCounterNet_graph] at hj; simp at hj
    · exact Or.inr (Subtype.ext rfl)
  refine ⟨hs1_del, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · change (step st0).controlSets 0 ⊆ starCounterNet.controlSet 0 ∧
        ((step st0).controlSets 0).Nonempty
      rw [hs1_0]
      refine ⟨fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        ⟨WithLp.toLp 2 fun _ ↦ (1 / 16 : ℝ), by simp⟩⟩
    · change (step st0).controlSets 1 ⊆ starCounterNet.controlSet 1 ∧
        ((step st0).controlSets 1).Nonempty
      rw [hs1_1]
      exact ⟨fun u hu ↦ hu, ⟨0, by simp⟩⟩
    · change (step st0).controlSets 2 ⊆ starCounterNet.controlSet 2 ∧
        ((step st0).controlSets 2).Nonempty
      rw [hs1_2]
      refine ⟨fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        ⟨WithLp.toLp 2 fun _ ↦ (7 / 16 : ℝ), by simp; norm_num⟩⟩
  · let u_safe : NetControl (fun _ : Fin 3 ↦ 1) := WithLp.toLp 2 fun i ↦ match i with
      | 0 => WithLp.toLp 2 fun _ ↦ 1 / 16
      | 1 => 0
      | 2 => WithLp.toLp 2 fun _ ↦ 7 / 16
    refine ⟨u_safe, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · change u_safe 0 ∈ (step st0).controlSets 0; rw [hs1_0]; simp [u_safe]
      · change u_safe 1 ∈ (step st0).controlSets 1; rw [hs1_1]; simp [u_safe]
      · change u_safe 2 ∈ (step st0).controlSets 2; rw [hs1_2]; simp [u_safe]; norm_num
    · change 0 ≤ ccbfPsi2 starCounterNet i (starBarriers i) (fun _ ↦ 0) id id
        (twoHopProj starCounterNet.graph (fun _ ↦ 1) i starInitState) (u_safe i)
        (inNeighborControlProj starCounterNet.graph (fun _ ↦ 1) i u_safe)
      rw [ccbfPsi2_eq_grouped]
      rcases i with ⟨i, hi⟩; interval_cases i
      · rw [Finset.sum_eq_zero (fun ⟨j, hj⟩ _ ↦ by
          exfalso; rw [starCounterNet_graph] at hj; simp at hj), zero_add]
        change 0 ≤ ccbfSelfCapability starCounterNet 0 (starBarriers 0) (fun _ ↦ 0) id id
          (twoHopProj starCounterGraph (fun _ ↦ 1) 0 starInitState) (u_safe 0)
        rw [star_eval_all.1]; simp [u_safe]; norm_num
      · have hc0 := (starNode1_eval.2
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
        rw [hfin1, Finset.sum_pair (by intro h; exact absurd (congrArg Subtype.val h) (by decide)),
          hc0, hc2, star_eval_all.2.1]
        simp [inNeighborControlProj_apply, u_safe, PiLp.inner_apply, Finset.univ_unique]; norm_num
      · rw [Finset.sum_eq_zero (fun ⟨j, hj⟩ _ ↦ by
          exfalso; rw [starCounterNet_graph] at hj; simp at hj), zero_add]
        change 0 ≤ ccbfSelfCapability starCounterNet 2 (starBarriers 2) (fun _ ↦ 0) id id
          (twoHopProj starCounterGraph (fun _ ↦ 1) 2 starInitState) (u_safe 2)
        rw [star_eval_all.2.2]; simp [u_safe]; norm_num

end RepairedStarConvergence

/-! ## 2. Section 5-to-Section 4 Synthesis on Networked SIS Epidemics -/

section SISCollaborativeBridges

/-- Whenever `0 ≤ sis.ubar i`, the SIS healing-boost set `(sisToNetwork sis).controlSet i =
[0, \bar{u}_i]` is admissible (`IsAdmissibleControlSet`) and compact. -/
theorem sis_isAdmissibleControlSet {n : ℕ} (sis : NetworkedSIS n) {i : Fin n}
    (hu : 0 ≤ sis.ubar i) :
    IsAdmissibleControlSet ((sisToNetwork sis).controlSet i) ∧
      IsCompact ((sisToNetwork sis).controlSet i) := by
  obtain ⟨hne, hcvx, hcl, hcp⟩ := sisControlSet_nonempty_convex_closed_compact sis hu
  exact ⟨⟨hne, hcvx, hcl⟩, hcp⟩

/-- Exact characterization of `IsWeaklyNonInterferingAt` on `sisToNetwork sis` for `x ∈ sisCube n`
when `outNeighbors (sisGraph sis) i` is nonempty. -/
theorem sis_isWeaklyNonInterferingAt_iff {n : ℕ} (sis : NetworkedSIS n)
    {x : NetState (sisDim n)} (hx : x ∈ sisCube n) (i : Fin n)
    (hne : (outNeighbors (sisGraph sis) i).Nonempty) :
    IsWeaklyNonInterferingAt (sisToNetwork sis) (sisBarrier sis) x i ↔
      0 < sisCoord (x i) ∧ ∀ k : outNeighbors (sisGraph sis) i, sisCoord (x k.1) < 1 := by
  rw [isWeaklyNonInterferingAt_iff]
  exact sis_weaklyNonInterfering_iff sis hx i hne

/-- At any safe state `x ∈ sisNetSafeSet sis` with `0 < sisCoord (x i)` and thresholds
`sis.xbar k < 1`, `sisToNetwork sis` satisfies `IsWeaklyNonInterferingAt`. -/
theorem sis_isWeaklyNonInterferingAt_of_safe_pos {n : ℕ} (sis : NetworkedSIS n)
    (hxbar_lt : ∀ k : Fin n, sis.xbar k < 1) {x : NetState (sisDim n)}
    (hx : x ∈ sisNetSafeSet sis) (i : Fin n) (hxi_pos : 0 < sisCoord (x i)) :
    IsWeaklyNonInterferingAt (sisToNetwork sis) (sisBarrier sis) x i := by
  rw [isWeaklyNonInterferingAt_iff]
  exact sis_weaklyNonInterfering_of_safe_pos sis hxbar_lt hx i hxi_pos

/-- Explicit quadratic polynomial evaluation of `ccbfSelfCapability` on `sisToNetwork sis` for
nonnegative coupling matrix `sis.β`, linear gains `(fun z ↦ η * z)`, `(fun z ↦ κ * z)`, and zero
input dynamics `d_i = 0`. -/
theorem sis_ccbfSelfCapability_eq {n : ℕ} (sis : NetworkedSIS n)
    (hβ : ∀ a b, 0 ≤ sis.β a b) (i : Fin n) (η κ : ℝ)
    (x : NetState (sisDim n)) (u_i : NodeControl (sisDim n) i) :
    ccbfSelfCapability (sisToNetwork sis) i (sisBarrier sis i) (fun _ ↦ 0)
        (fun z ↦ η * z) (fun z ↦ κ * z)
        (twoHopProj (sisGraph sis) (sisDim n) i x) u_i =
      -(1 - sisCoord (x i)) *
          ((∑ j : Fin n, sis.β i j * sisDriftCoord sis x j) -
            sis.β i i * sisDriftCoord sis x i) +
        (sis.γ i - (1 - 2 * sisCoord (x i)) * sis.β i i +
          ((∑ j : Fin n, sis.β i j * sisCoord (x j)) -
            sis.β i i * sisCoord (x i))) * sisDriftCoord sis x i -
        sisCoord (x i) * sisCoord u_i ^ 2 +
        (sisDriftCoord sis x i +
          ((1 - 2 * sisCoord (x i)) * sis.β i i - sis.γ i -
            ((∑ j : Fin n, sis.β i j * sisCoord (x j)) -
              sis.β i i * sisCoord (x i))) * sisCoord (x i)) * sisCoord u_i +
        η * (-sisDriftCoord sis x i + sisCoord (x i) * sisCoord u_i) +
        κ * (-sisDriftCoord sis x i + sisCoord (x i) * sisCoord u_i +
          η * (sis.xbar i - sisCoord (x i))) := by
  classical
  let u : NetControl (sisDim n) := WithLp.toLp 2 fun j ↦ if h : j = i then h ▸ u_i else 0
  have hui : u i = u_i := by simp [u]
  have hunb : inNeighborControlProj (sisGraph sis) (sisDim n) i u = 0 := by
    ext j k
    have hj_ne : j.1 ≠ i := (mem_inNeighbors_iff.mp j.2).1
    simp [inNeighborControlProj_apply, u, hj_ne]
  have hpsi2 := sis_ccbfPsi2_full_of_nonneg sis hβ i η κ x u
  change ccbfPsi2 (sisToNetwork sis) i (sisBarrier sis i) (fun _ ↦ 0) (fun z ↦ η * z)
      (fun z ↦ κ * z) (twoHopProj (sisToNetwork sis).graph (sisDim n) i x) (u i)
      (inNeighborControlProj (sisToNetwork sis).graph (sisDim n) i u) = _ at hpsi2
  rw [ccbfPsi2_eq_grouped] at hpsi2
  change (∑ j : inNeighbors (sisGraph sis) i,
        ⟪ccbfCouplingCoeff (sisToNetwork sis) i (sisBarrier sis i)
          (twoHopToOneHop (sisGraph sis) (sisDim n) i
            (twoHopProj (sisGraph sis) (sisDim n) i x)) j,
          inNeighborControlProj (sisGraph sis) (sisDim n) i u j⟫_ℝ) +
      ccbfSelfCapability (sisToNetwork sis) i (sisBarrier sis i) (fun _ ↦ 0) (fun z ↦ η * z)
        (fun z ↦ κ * z) (twoHopProj (sisGraph sis) (sisDim n) i x) (u i) = _ at hpsi2
  rw [hunb, hui] at hpsi2
  simp only [PiLp.zero_apply, inner_zero_right, Finset.sum_const_zero, zero_add] at hpsi2
  have hsum_u : (∑ j : Fin n, sis.β i j * (sisCoord (x j) * sisCoord (u j))) -
      sis.β i i * (sisCoord (x i) * sisCoord u_i) = 0 := by
    have hsingle : ∑ j : Fin n, sis.β i j * (sisCoord (x j) * sisCoord (u j)) =
        sis.β i i * (sisCoord (x i) * sisCoord u_i) := by
      rw [Finset.sum_eq_single i]
      · rw [hui]
      · intro j _ hji; simp [u, hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    linarith
  rw [hsum_u, mul_zero, zero_add] at hpsi2
  exact hpsi2

/-- `ccbfSelfCapability` on `sisToNetwork sis` is continuous on every control subset when
`d_i = 0` and `0 ≤ sis.β`. -/
theorem sis_continuousOn_ccbfSelfCapability {n : ℕ} (sis : NetworkedSIS n)
    (hβ : ∀ a b, 0 ≤ sis.β a b) (i : Fin n) (η κ : ℝ)
    (x : NetState (sisDim n)) (S : Set (NodeControl (sisDim n) i)) :
    ContinuousOn (fun u_i ↦ ccbfSelfCapability (sisToNetwork sis) i (sisBarrier sis i)
      (fun _ ↦ 0) (fun z ↦ η * z) (fun z ↦ κ * z)
      (twoHopProj (sisGraph sis) (sisDim n) i x) u_i) S := by
  have heq : (fun u_i ↦ ccbfSelfCapability (sisToNetwork sis) i (sisBarrier sis i)
      (fun _ ↦ 0) (fun z ↦ η * z) (fun z ↦ κ * z)
      (twoHopProj (sisGraph sis) (sisDim n) i x) u_i) =
      fun u_i : NodeControl (sisDim n) i ↦
        -(1 - sisCoord (x i)) *
            ((∑ j : Fin n, sis.β i j * sisDriftCoord sis x j) -
              sis.β i i * sisDriftCoord sis x i) +
          (sis.γ i - (1 - 2 * sisCoord (x i)) * sis.β i i +
            ((∑ j : Fin n, sis.β i j * sisCoord (x j)) -
              sis.β i i * sisCoord (x i))) * sisDriftCoord sis x i -
          sisCoord (x i) * (u_i 0) ^ 2 +
          (sisDriftCoord sis x i +
            ((1 - 2 * sisCoord (x i)) * sis.β i i - sis.γ i -
              ((∑ j : Fin n, sis.β i j * sisCoord (x j)) -
                sis.β i i * sisCoord (x i))) * sisCoord (x i)) * (u_i 0) +
          η * (-sisDriftCoord sis x i + sisCoord (x i) * (u_i 0)) +
          κ * (-sisDriftCoord sis x i + sisCoord (x i) * (u_i 0) +
            η * (sis.xbar i - sisCoord (x i))) :=
    funext fun u_i ↦ sis_ccbfSelfCapability_eq sis hβ i η κ x u_i
  rw [heq]
  have hproj : Continuous (fun u_i : NodeControl (sisDim n) i ↦ u_i 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous
  fun_prop

/-- At the benchmark initial condition `sisBenchInit = (0.04, 0.01, 0.02)` with gains
`η = 1`, `κ = 10`, `sisBenchmark3` is not in a terminally infeasible state
(`¬ IsTerminallyInfeasibleState`). -/
theorem sisBenchmark3_init_not_terminallyInfeasible :
    ¬ IsTerminallyInfeasibleState (sisToNetwork sisBenchmark3) (sisBarrier sisBenchmark3)
      (fun _ _ ↦ 0) (fun _ z ↦ 1 * z) (fun _ z ↦ 10 * z) sisBenchInit := by
  intro hterm
  refine hterm ⟨sisCtrl3 0 0 0,
    fun i ↦ by fin_cases i <;> simp [mem_sisControlSet_iff] <;> norm_num,
    fun i ↦ ?_⟩
  have hpos : 0 < ccbfPsi2 (sisToNetwork sisBenchmark3) i (sisBarrier sisBenchmark3 i) 0
      (fun z ↦ 1 * z) (fun z ↦ 10 * z)
      (twoHopProj (sisGraph sisBenchmark3) (sisDim 3) i sisBenchInit) (sisCtrl3 0 0 0 i)
      (inNeighborControlProj (sisGraph sisBenchmark3) (sisDim 3) i (sisCtrl3 0 0 0)) := by
    rw [sis_ccbfPsi2_full_of_nonneg sisBenchmark3 sisBenchmark3_β_nonneg i]
    fin_cases i <;>
      simp [sisDriftCoord_def, Fin.sum_univ_three] <;> norm_num
  exact hpos.le

/-- **One-step `collabSafetyStep` convergence on the 3-node SIS benchmark**: at
`sisBenchInit = (0.04, 0.01, 0.02)` with `η = 1`, `κ = 10`, and $\ell^1$ coupling responsibility
weights `couplingL1Weight`, `collabSafetyStep` halts in 1 step for any inner fuel `K + 1`,
producing nonempty closed convex constrained control sets `st1.controlSets i ⊆ [0, 0.75]`,
nonnegative deficits `0 ≤ st1.deltas i`, and a jointly safe control profile `u` satisfying
`0 ≤ ccbfPsi2` at all 3 nodes. -/
theorem sisBenchmark3_init_collabSafety_oneStep (K : ℕ) :
    let net := sisToNetwork sisBenchmark3
    let h := sisBarrier sisBenchmark3
    let d : (i : Fin 3) → NodeControl (sisDim 3) i → NodeControl (sisDim 3) i := fun _ _ ↦ 0
    let η : (i : Fin 3) → ℝ → ℝ := fun _ z ↦ 1 * z
    let κ : (i : Fin 3) → ℝ → ℝ := fun _ z ↦ 10 * z
    let w := fun i ↦ couplingL1Weight net i (h i)
      (oneHopProj net.graph (sisDim 3) i sisBenchInit)
    let st1 := collabSafetyStep net h d η κ sisBenchInit net.controlSet w (K + 1)
      (initCollabNetworkState net)
    (∀ i : Fin 3, st1.controlSets i ⊆ net.controlSet i ∧ (st1.controlSets i).Nonempty ∧
      IsClosed (st1.controlSets i) ∧ Convex ℝ (st1.controlSets i)) ∧
    (∀ i : Fin 3, 0 ≤ st1.deltas i) ∧
    ∃ u : NetControl (sisDim 3), (∀ i : Fin 3, u i ∈ st1.controlSets i) ∧
      ∀ i : Fin 3, 0 ≤ ccbfPsi2 net i (h i) (d i) (η i) (κ i)
        (twoHopProj net.graph (sisDim 3) i sisBenchInit) (u i)
        (inNeighborControlProj net.graph (sisDim 3) i u) := by
  classical
  intro net h d η κ w st1
  have hcp : ∀ i : Fin 3, (net.controlSet i).Nonempty ∧ IsCompact (net.controlSet i) ∧
      Convex ℝ (net.controlSet i) := fun i ↦ by
    obtain ⟨hne, hcvx, _, hcmp⟩ := sisControlSet_nonempty_convex_closed_compact sisBenchmark3
      (i := i) (by fin_cases i <;> simp <;> norm_num)
    exact ⟨hne, hcmp, hcvx⟩
  have hcont : ∀ i : Fin 3, ContinuousOn (fun u_i ↦ ccbfSelfCapability net i (h i) (d i) (η i)
      (κ i) (twoHopProj net.graph (sisDim 3) i sisBenchInit) u_i) (net.controlSet i) := fun i ↦
    sis_continuousOn_ccbfSelfCapability sisBenchmark3 sisBenchmark3_β_nonneg i 1 10
      sisBenchInit (net.controlSet i)
  have hw_pos : ∀ i : Fin 3, ∀ j : inNeighbors net.graph i, 0 < w i j := fun i j ↦ by
    dsimp only [w, net, h]
    rw [couplingL1Weight_def, l1NormVec_pos_iff]
    intro hzero
    have hcoord : sisCoord (ccbfCouplingCoeff (sisToNetwork sisBenchmark3) i
        (sisBarrier sisBenchmark3 i)
        (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i sisBenchInit) ⟨j.1, j.2⟩) = 0 :=
      (congrArg sisCoord hzero).trans sisCoord_zero
    have hval := sisCoord_ccbfCouplingCoeff sisBenchmark3 i
      (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i sisBenchInit) ⟨j.1, j.2⟩
    rw [sisCoord_oneHopProj_fst, sisCoord_oneHopProj_snd] at hval
    have heq : (1 - sisCoord (sisBenchInit i)) * sisBenchmark3.β i j.1 *
        sisCoord (sisBenchInit j.1) = 0 := hval.symm.trans hcoord
    have hj_pos : 0 < sisBenchmark3.β i j.1 :=
      ((mem_inNeighbors_sisGraph_iff sisBenchmark3 i j.1).mp j.2).2
    have h1mx : 0 < 1 - sisCoord (sisBenchInit i) := by
      fin_cases i <;> simp <;> norm_num
    have hxj : 0 < sisCoord (sisBenchInit j.1) := by
      rcases j with ⟨j, _⟩; fin_cases j <;> simp
    linarith [mul_pos (mul_pos h1mx hj_pos) hxj]
  have hw : ∀ i : Fin 3, (inNeighbors net.graph i).Nonempty →
      ∑ l : inNeighbors net.graph i, w i l ≠ 0 := fun i ⟨j₀, hj₀⟩ ↦
    (Finset.sum_pos (fun l _ ↦ hw_pos i l) ⟨⟨j₀, hj₀⟩, Finset.mem_univ _⟩).ne'
  have hcap0_pos : ∀ i : Fin 3, 0 < ccbfSelfCapability net i (h i) (d i) (η i) (κ i)
      (twoHopProj net.graph (sisDim 3) i sisBenchInit) 0 := fun i ↦ by
    change 0 < ccbfSelfCapability (sisToNetwork sisBenchmark3) i (sisBarrier sisBenchmark3 i)
      (fun _ ↦ 0) (fun z ↦ 1 * z) (fun z ↦ 10 * z)
      (twoHopProj (sisGraph sisBenchmark3) (sisDim 3) i sisBenchInit) 0
    rw [sis_ccbfSelfCapability_eq sisBenchmark3 sisBenchmark3_β_nonneg i 1 10 sisBenchInit 0]
    fin_cases i <;>
      simp [sisDriftCoord_def, Fin.sum_univ_three] <;> norm_num
  have hcbar0_nonneg : ∀ i : Fin 3, 0 ≤ maxCapability net i (h i) (d i) (η i) (κ i)
      (twoHopProj net.graph (sisDim 3) i sisBenchInit) (net.controlSet i) := fun i ↦ by
    have h0mem : (0 : NodeControl (sisDim 3) i) ∈ net.controlSet i := by
      fin_cases i <;> simp [net, mem_sisControlSet_iff] <;> norm_num
    have hmax := isMaxCapability_maxCapability (hcp i).1 (hcp i).2.1 (hcont i)
    rw [isMaxCapability_iff] at hmax
    linarith [hcap0_pos i, hmax.2 0 h0mem]
  let st0 := initCollabNetworkState net
  let cbar0 : Fin 3 → ℝ := fun i ↦ maxCapability net i (h i) (d i) (η i) (κ i)
    (twoHopProj net.graph (sisDim 3) i sisBenchInit) (net.controlSet i)
  have hmsg_nonneg : ∀ (k : Fin 3) (j : inNeighbors net.graph k),
      0 ≤ collabDeltaMsg st0 cbar0 w k j := fun k j ↦ by
    rw [collabDeltaMsg_of_notMem (by simp [st0])]
    simp only [st0, initCollabNetworkState_constrainedIn, Finset.notMem_empty, not_false_eq_true,
      responsibilityDeficit_def, initCollabNetworkState_reqIn, Finset.sum_const_zero, sub_zero,
      responsibilityShare_def]
    exact div_nonneg (mul_nonneg (hcbar0_nonneg k) (le_of_lt (hw_pos k j)))
      (Finset.sum_nonneg fun l _ ↦ le_of_lt (hw_pos k l))
  have hHi_eq : ∀ i : Fin 3, net.controlSet i ∩ allNeighborHalfspaces net.graph i
      (outCouplingCoeff net h sisBenchInit i) (fun k ↦ collabDeltaMsg st0 cbar0 w k.1
        ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩) = net.controlSet i := fun i ↦
    Set.inter_eq_left.mpr fun u_i hu_i ↦ mem_allNeighborHalfspaces_iff.mpr fun k ↦ by
      have ha_nonneg : 0 ≤ sisCoord (outCouplingCoeff net h sisBenchInit i k) := by
        dsimp only [net, h]
        rw [outCouplingCoeff_def]
        have hval := sisCoord_ccbfCouplingCoeff sisBenchmark3 k.1
          (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) k.1 sisBenchInit)
          ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩
        rw [sisCoord_oneHopProj_fst, sisCoord_oneHopProj_snd] at hval
        have h1 : 0 ≤ 1 - sisCoord (sisBenchInit k.1) := by
          rcases k with ⟨k, _⟩; fin_cases k <;> simp <;> norm_num
        have h2 : 0 ≤ sisBenchmark3.β k.1 i := sisBenchmark3_β_nonneg k.1 i
        have h3 : 0 ≤ sisCoord (sisBenchInit i) := by
          fin_cases i <;> simp
        have hprod : 0 ≤ (1 - sisCoord (sisBenchInit k.1)) * sisBenchmark3.β k.1 i *
            sisCoord (sisBenchInit i) := mul_nonneg (mul_nonneg h1 h2) h3
        exact hval.symm ▸ hprod
      have hu_nonneg : 0 ≤ sisCoord u_i := hu_i.1
      rw [inner_euclidean_fin_one]
      exact add_nonneg (mul_nonneg ha_nonneg hu_nonneg) (hmsg_nonneg k.1 _)
  have hfeas : ∀ i : Fin 3, (net.controlSet i ∩ allNeighborHalfspaces net.graph i
      (outCouplingCoeff net h sisBenchInit i) (fun k ↦ collabDeltaMsg st0 cbar0 w k.1
        ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).Nonempty := fun i ↦ by
    rw [hHi_eq i]; exact (hcp i).1
  have hcap_keep : ∀ i : Fin 3,
      let Hi := allNeighborHalfspaces net.graph i (outCouplingCoeff net h sisBenchInit i)
        (fun k ↦ collabDeltaMsg st0 cbar0 w k.1
          ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)
      let c1 := maxCapability net i (h i) (d i) (η i) (κ i)
        (twoHopProj net.graph (sisDim 3) i sisBenchInit) (net.controlSet i ∩ Hi)
      ((inNeighbors net.graph i).Nonempty → cbar0 i ≤ c1) ∧
      (inNeighbors net.graph i = ∅ → 0 ≤ c1) := fun i ↦ by
    dsimp only; rw [hHi_eq i]
    exact ⟨fun _ ↦ le_rfl, fun _ ↦ hcbar0_nonneg i⟩
  exact collabSafety_oneStep_converges_of_feasible hcp hcont hw hfeas hcap_keep K

/-- **Decentralized collaborative safety filter forward invariance on networked SIS epidemics**:
under closed convex constrained sets `Ubar_i s ⊆ (sisToNetwork sis).controlSet i`, collaborative
viability `(Ubar_i s, Ubar_nb s)`, closed-loop filter selection
`u s i = decentralizedSafeControl ...`, positive linear gains `0 < η`, `0 < κ`, initial state
`x 0 ∈ sisNodeSafeSet sis i`, and initial filter feasibility at `t = 0` only, the filter remains
feasible and optimal (`IsDecentralizedSafeControl`) and the trajectory stays inside
`sisNodeSafeSet sis i` and `ccbfSet1 ∩ ccbfSet2` for all `t ≥ 0`. -/
theorem sis_decentralized_collab_forward_invariant {n : ℕ} (sis : NetworkedSIS n)
    (hγ : ∀ k, 0 ≤ sis.γ k) (hβ : ∀ a b, 0 ≤ sis.β a b)
    {x : ℝ → NetState (sisDim n)} {u : ℝ → NetControl (sisDim n)}
    (hx : IsNetworkTrajectoryOn (sisToNetwork sis) (Ici 0) x u) (i : Fin n)
    {d_i : NodeControl (sisDim n) i → NodeControl (sisDim n) i}
    {η κ : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    {Ubar_i : ℝ → Set (NodeControl (sisDim n) i)}
    {Ubar_nb : ℝ → ∀ j : inNeighbors (sisGraph sis) i, Set (NodeControl (sisDim n) j.1)}
    (u_nom : OneHopState (sisGraph sis) (sisDim n) i → NodeControl (sisDim n) i)
    (hU_sub : ∀ s, 0 ≤ s → Ubar_i s ⊆ (sisToNetwork sis).controlSet i)
    (hU_closed : ∀ s, 0 ≤ s → IsClosed (Ubar_i s))
    (hU_convex : ∀ s, 0 ≤ s → Convex ℝ (Ubar_i s))
    (hviable : ∀ s, 0 ≤ s →
      IsCollabViableForNode (sisToNetwork sis) i (sisBarrier sis i) d_i
        (fun z ↦ η * z) (fun z ↦ κ * z) (twoHopProj (sisGraph sis) (sisDim n) i (x s))
        (Ubar_i s) (Ubar_nb s))
    (hu_eq : ∀ s, 0 ≤ s →
      u s i = decentralizedSafeControl (sisToNetwork sis) i (sisBarrier sis i) (fun z ↦ η * z)
        (Ubar_i s) u_nom (oneHopProj (sisGraph sis) (sisDim n) i (x s)))
    (hnb_mem : ∀ s, 0 ≤ s → ∀ j : inNeighbors (sisGraph sis) i, u s j.1 ∈ Ubar_nb s j)
    (hu_dyn : ODE.IsGlobalForwardODESol d_i ((sisToNetwork sis).controlSet i) (u 0 i)
      (fun s ↦ u s i))
    (hinit : x 0 ∈ sisNodeSafeSet sis i)
    (hinit_feas : (decentralizedSafeSet (sisToNetwork sis) i (sisBarrier sis i) (fun z ↦ η * z)
      (Ubar_i 0) (oneHopProj (sisGraph sis) (sisDim n) i (x 0))).Nonempty) :
    ∀ t, 0 ≤ t →
      (decentralizedSafeSet (sisToNetwork sis) i (sisBarrier sis i) (fun z ↦ η * z)
        (Ubar_i t) (oneHopProj (sisGraph sis) (sisDim n) i (x t))).Nonempty ∧
      IsDecentralizedSafeControl (sisToNetwork sis) i (sisBarrier sis i) (fun z ↦ η * z)
        (Ubar_i t) u_nom (oneHopProj (sisGraph sis) (sisDim n) i (x t)) (u t i) ∧
      x t ∈ sisNodeSafeSet sis i ∧
      oneHopProj (sisGraph sis) (sisDim n) i (x t) ∈
        ccbfSet1 (sisToNetwork sis) i (sisBarrier sis i) ∩
          ccbfSet2 (sisToNetwork sis) i (sisBarrier sis i) (fun z ↦ η * z)
            ((sisToNetwork sis).controlSet i) := by
  have hdec := decentralized_collab_forward_invariant_along hx i u_nom (δ := 1) (L_η := η)
    (L_κ := κ) one_pos (fun r hr ↦ by nlinarith [hr.2]) (fun r hr ↦ by nlinarith [hr.2])
    (fun s _ ↦ (contDiff_sisBarrier sis i).differentiable (by simp) (x s i))
    (fun s _ ↦ differentiableAt_sisNodeLfH sis i _)
    (fun s _ ↦ (differentiable_sisNodeLgH sis i) _) (differentiable_id.const_mul η)
    hU_sub hU_closed hU_convex hviable hu_eq hnb_mem hu_dyn hinit.2 hinit_feas
  have hcube := sisCube_forwardInvariant sis hγ hβ hx hinit.1
  intro t ht
  obtain ⟨hne, hfilt, _, h0, hset⟩ := hdec t ht
  exact ⟨hne, hfilt, ⟨hcube t ht, h0⟩, hset⟩

/-- **Concrete 3-node trajectory witness on `sisBenchmark3`**: the positive endemic equilibrium
trajectory $x(t) \equiv (0.05, 0.05, 0.05) \in (0, 1)^3$ under healing boost
$u(t) \equiv (0.65, 0.65, 0.65)$ with constrained sets $\overline{\mathcal{U}}_k = [0.65, 0.66]$,
zero input dynamics $d_i = 0$, nominal control $u_{\mathrm{nom}} \equiv 0.65$, and gains
$\eta = 1$, $\kappa = 10$ simultaneously satisfies every hypothesis and conclusion of both
`sis_ccbf_forward_invariant` and `sis_decentralized_collab_forward_invariant` at all 3 nodes. -/
theorem sisBenchmark3_equilibrium_trajectory_witness :
    let net := sisToNetwork sisBenchmark3
    let x : ℝ → NetState (sisDim 3) := fun _ ↦ sisState3 (1 / 20) (1 / 20) (1 / 20)
    let u : ℝ → NetControl (sisDim 3) := fun _ ↦ sisCtrl3 (13 / 20) (13 / 20) (13 / 20)
    let Ubar : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ {v | sisCoord v ∈ Icc (13 / 20 : ℝ) (33 / 50)}
    IsNetworkTrajectoryOn net (Ici 0) x u ∧
    (∀ i : Fin 3, ∀ s, 0 ≤ s →
      IsCollabViableForNode net i (sisBarrier sisBenchmark3 i) 0
        (fun z ↦ 1 * z) (fun z ↦ 10 * z) (twoHopProj (sisGraph sisBenchmark3) (sisDim 3) i (x s))
        (Ubar i) (fun j ↦ Ubar j.1)) ∧
    (∀ i : Fin 3, ∀ t, 0 ≤ t →
      (decentralizedSafeSet net i (sisBarrier sisBenchmark3 i) (fun z ↦ 1 * z)
        (Ubar i) (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i (x t))).Nonempty ∧
      IsDecentralizedSafeControl net i (sisBarrier sisBenchmark3 i) (fun z ↦ 1 * z)
        (Ubar i) (fun _ ↦ sisVec (13 / 20))
        (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i (x t)) (u t i) ∧
      x t ∈ sisNodeSafeSet sisBenchmark3 i ∧
      oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i (x t) ∈
        ccbfSet1 net i (sisBarrier sisBenchmark3 i) ∩
          ccbfSet2 net i (sisBarrier sisBenchmark3 i) (fun z ↦ 1 * z) (net.controlSet i)) := by
  intro net x u Ubar
  have hγ : ∀ k, 0 ≤ sisBenchmark3.γ k := fun k ↦ (sisBenchmark3_params_valid.1 k).le
  have hβ : ∀ a b, 0 ≤ sisBenchmark3.β a b := sisBenchmark3_β_nonneg
  have hu_adm : ∀ k : Fin 3, sisCtrl3 (13 / 20) (13 / 20) (13 / 20) k ∈ net.controlSet k :=
    fun k ↦ by fin_cases k <;> simp only [net, mem_sisControlSet_iff, sisCoord_sisCtrl3,
      sisBenchmark3_ubar, mem_Icc] <;> norm_num
  have hx_traj : IsNetworkTrajectoryOn net (Ici 0) x u := by
    intro s _
    refine ⟨hu_adm, (hasDerivWithinAt_netState_iff).mpr fun i ↦ ?_⟩
    have hv0 : netVectorField net (x s) (u s) i = 0 := by
      apply PiLp.ext; intro idx; fin_cases idx
      have hc := sisVectorField_coord sisBenchmark3 hβ (x s) (u s) i
      have hcz : sisCoord (netVectorField net (x s) (u s) i) = 0 := by
        dsimp only [net]; rw [hc]
        fin_cases i <;>
          simp [x, u, Fin.sum_univ_three] <;> norm_num
      exact hcz
    rw [hv0]
    exact hasDerivWithinAt_const s (Ici 0) (sisState3 (1 / 20) (1 / 20) (1 / 20) i)
  have hU_sub : ∀ i : Fin 3, Ubar i ⊆ net.controlSet i := fun i v hv ↦ by
    have h1 : 13 / 20 ≤ sisCoord v := hv.1
    have h2 : sisCoord v ≤ 33 / 50 := hv.2
    fin_cases i <;> simp only [net, mem_sisControlSet_iff, sisBenchmark3_ubar, mem_Icc] <;>
      exact ⟨by linarith, by linarith⟩
  have hU_closed : ∀ i : Fin 3, IsClosed (Ubar i) := fun _ ↦
    isClosed_Icc.preimage sisCoordL.continuous
  have hU_convex : ∀ i : Fin 3, Convex ℝ (Ubar i) := fun _ ↦
    (convex_Icc (13 / 20) (33 / 50)).linear_preimage sisCoordL.toLinearMap
  have hU_ne : ∀ i : Fin 3, (Ubar i).Nonempty := fun _ ↦
    ⟨sisVec (13 / 20), by simp [Ubar]; norm_num⟩
  have hviable : ∀ i : Fin 3, ∀ s, 0 ≤ s →
      IsCollabViableForNode net i (sisBarrier sisBenchmark3 i) 0
        (fun z ↦ 1 * z) (fun z ↦ 10 * z) (twoHopProj (sisGraph sisBenchmark3) (sisDim 3) i (x s))
        (Ubar i) (fun j ↦ Ubar j.1) := by
    intro i s _
    refine ⟨hU_ne i, fun j ↦ hU_ne j.1, fun v_i hv_i v_nb hv_nb ↦ ?_⟩
    classical
    let w : NetControl (sisDim 3) :=
      WithLp.toLp 2 fun k ↦ if hk : k = i then hk ▸ v_i
        else if hmem : k ∈ inNeighbors (sisGraph sisBenchmark3) i then v_nb ⟨k, hmem⟩
        else sisVec (13 / 20)
    have hwi : w i = v_i := by simp [w]
    have hwnb : inNeighborControlProj (sisGraph sisBenchmark3) (sisDim 3) i w = v_nb := by
      ext ⟨j, hj⟩ idx
      have hj_ne : j ≠ i := (mem_inNeighbors_iff.mp hj).1
      simp only [inNeighborControlProj_apply, w, hj_ne, hj, ↓reduceDIte]; rfl
    have hw_bounds : ∀ k : Fin 3, sisCoord (w k) ∈ Icc (13 / 20 : ℝ) (33 / 50) := fun k ↦ by
      by_cases hki : k = i
      · subst hki; rw [hwi]; exact hv_i
      · have hmem : k ∈ inNeighbors (sisGraph sisBenchmark3) i := sisBenchmark3_inNeighbor_mem hki
        have hw_k : w k = v_nb ⟨k, hmem⟩ := by
          simp only [w, hki, hmem, ↓reduceDIte]
        rw [hw_k]; exact hv_nb ⟨k, hmem⟩
    rw [← hwi, ← hwnb]
    dsimp only [net]
    rw [sis_ccbfPsi2_full_of_nonneg sisBenchmark3 hβ i 1 10 (x s) w]
    have hd0 : ∀ k : Fin 3, sisDriftCoord sisBenchmark3 (x s) k = 13 / 400 := fun k ↦ by
      fin_cases k <;> simp [sisDriftCoord_def, x, Fin.sum_univ_three] <;> norm_num
    simp_rw [hd0]
    obtain ⟨hw0_lo, hw0_hi⟩ := hw_bounds 0
    obtain ⟨hw1_lo, hw1_hi⟩ := hw_bounds 1
    obtain ⟨hw2_lo, hw2_hi⟩ := hw_bounds 2
    fin_cases i
    · change 0 ≤ (1 - sisCoord (x s 0)) * ((∑ j : Fin 3, sisBenchmark3.β 0 j *
          (sisCoord (x s j) * sisCoord (w j))) - sisBenchmark3.β 0 0 *
          (sisCoord (x s 0) * sisCoord (w 0))) + _
      simp only [x, Fin.sum_univ_three, sisCoord_sisState3, sisBenchmark3_γ, sisBenchmark3_β,
        sisBenchmark3_xbar]
      norm_num; nlinarith [show sisCoord (w ⟨0, by decide⟩) = sisCoord (w 0) from rfl]
    · change 0 ≤ (1 - sisCoord (x s 1)) * ((∑ j : Fin 3, sisBenchmark3.β 1 j *
          (sisCoord (x s j) * sisCoord (w j))) - sisBenchmark3.β 1 1 *
          (sisCoord (x s 1) * sisCoord (w 1))) + _
      simp only [x, Fin.sum_univ_three, sisCoord_sisState3, sisBenchmark3_γ, sisBenchmark3_β,
        sisBenchmark3_xbar]
      norm_num; nlinarith [show sisCoord (w ⟨1, by decide⟩) = sisCoord (w 1) from rfl]
    · change 0 ≤ (1 - sisCoord (x s 2)) * ((∑ j : Fin 3, sisBenchmark3.β 2 j *
          (sisCoord (x s j) * sisCoord (w j))) - sisBenchmark3.β 2 2 *
          (sisCoord (x s 2) * sisCoord (w 2))) + _
      simp only [x, Fin.sum_univ_three, sisCoord_sisState3, sisBenchmark3_γ, sisBenchmark3_β,
        sisBenchmark3_xbar]
      norm_num; nlinarith [show sisCoord (w ⟨2, by decide⟩) = sisCoord (w 2) from rfl]
  have hpsi1_pos : ∀ i : Fin 3, ∀ s : ℝ,
      0 < ccbfPsi1 net i (sisBarrier sisBenchmark3 i) (fun z ↦ 1 * z)
        (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i (x s)) (sisVec (13 / 20)) := fun i s ↦ by
    dsimp only [net]
    rw [sis_ccbfPsi1, sisDriftScalar_oneHopProj sisBenchmark3 hβ i (x s), sisCoord_oneHopProj_fst]
    fin_cases i <;> simp [x, Fin.sum_univ_three] <;> norm_num
  have hnom_mem : ∀ i : Fin 3, ∀ s : ℝ,
      sisVec (13 / 20) ∈ decentralizedSafeSet net i (sisBarrier sisBenchmark3 i) (fun z ↦ 1 * z)
        (Ubar i) (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i (x s)) := fun i s ↦
    ⟨by simp [Ubar]; norm_num, (hpsi1_pos i s).le⟩
  have hu_val : ∀ i : Fin 3, ∀ s : ℝ, u s i = sisVec (13 / 20) := fun i s ↦ by
    rw [← sisVec_sisCoord (u s i)]
    congr 1
    fin_cases i <;> simp [u]
  have hu_eq : ∀ i : Fin 3, ∀ s, 0 ≤ s →
      u s i = decentralizedSafeControl net i (sisBarrier sisBenchmark3 i) (fun z ↦ 1 * z)
        (Ubar i) (fun _ ↦ sisVec (13 / 20))
        (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i (x s)) := by
    intro i s _
    have hfilt := isDecentralizedSafeControl_decentralizedSafeControl net i
      (sisBarrier sisBenchmark3 i) (fun z ↦ 1 * z) (hU_closed i) (hU_convex i)
      (fun _ ↦ sisVec (13 / 20)) (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i (x s))
      ⟨sisVec (13 / 20), hnom_mem i s⟩
    have hle := hfilt.2 (sisVec (13 / 20)) (hnom_mem i s)
    rw [sub_self, norm_zero, zero_pow two_ne_zero] at hle
    have hnorm0 : ‖decentralizedSafeControl net i (sisBarrier sisBenchmark3 i) (fun z ↦ 1 * z)
        (Ubar i) (fun _ ↦ sisVec (13 / 20))
        (oneHopProj (sisGraph sisBenchmark3) (sisDim 3) i (x s)) - sisVec (13 / 20)‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have heq := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    exact (hu_val i s).trans heq.symm
  have hu_dyn : ∀ i : Fin 3,
      ODE.IsGlobalForwardODESol (0 : NodeControl (sisDim 3) i → NodeControl (sisDim 3) i)
        (net.controlSet i) (u 0 i) (fun s ↦ u s i) := fun i ↦
    ODE.isGlobalForwardODESol_iff.mpr
      ⟨rfl, fun _ _ ↦ hu_adm i, fun s _ ↦ hasDerivWithinAt_const s (Ici 0) (u 0 i)⟩
  have hinit_safe : ∀ i : Fin 3, x 0 ∈ sisNodeSafeSet sisBenchmark3 i := fun i ↦
    ⟨fun k ↦ by fin_cases k <;> simp only [x, sisCoord_sisState3, mem_Icc] <;> norm_num,
      by rw [sisBarrier_def]; fin_cases i <;>
        simp only [x, sisCoord_sisState3, sisBenchmark3_xbar] <;> norm_num⟩
  have hu_in_Ubar : ∀ k : Fin 3, ∀ s : ℝ, u s k ∈ Ubar k := fun k _ ↦ by
    fin_cases k <;> simp [Ubar, u] <;> norm_num
  have hccbf_inst : ∀ i : Fin 3, ∀ t, 0 ≤ t → x t ∈ sisNodeSafeSet sisBenchmark3 i := fun i ↦ by
    have hres := sis_ccbf_forward_invariant sisBenchmark3 hγ hβ hx_traj i (d_i := 0)
      one_pos (by norm_num : (0 : ℝ) < 10) (fun _ _ ↦ hu_adm i) (hu_dyn i)
      (fun s hs ↦ (hviable i s hs).2.2 (u s i) (hu_in_Ubar i s)
        (inNeighborControlProj (sisGraph sisBenchmark3) (sisDim 3) i (u s))
        (fun ⟨j, hj⟩ ↦ by
          have hj' : inNeighborControlProj (sisGraph sisBenchmark3) (sisDim 3) i (u s) ⟨j, hj⟩ =
              u s j := inNeighborControlProj_apply (sisGraph sisBenchmark3) (sisDim 3) i (u s)
                ⟨j, hj⟩
          exact hj'.symm ▸ hu_in_Ubar j s))
      (hinit_safe i).1 (hinit_safe i).2
      (by rw [hu_val i 0]; exact (hpsi1_pos i 0).le)
    exact fun t ht ↦ (hres t ht).1
  refine ⟨hx_traj, hviable, fun i t ht ↦ ?_⟩
  have _ := hccbf_inst i t ht
  exact sis_decentralized_collab_forward_invariant sisBenchmark3 hγ hβ hx_traj i (d_i := 0)
    one_pos (by norm_num : (0 : ℝ) < 10) (Ubar_i := fun _ ↦ Ubar i)
    (Ubar_nb := fun _ j ↦ Ubar j.1) (fun _ ↦ sisVec (13 / 20))
    (fun _ _ ↦ hU_sub i) (fun _ _ ↦ hU_closed i) (fun _ _ ↦ hU_convex i)
    (hviable i) (hu_eq i)
    (fun s _ j ↦ hu_in_Ubar j.1 s)
    (hu_dyn i) (hinit_safe i) ⟨sisVec (13 / 20), hnom_mem i 0⟩ t ht

end SISCollaborativeBridges

end Papers.arxiv_2310_03289
