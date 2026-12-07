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

public import Papers.arxiv_2310_03289.CollaborativeGeometry

/-!
# Distributed Collaboration Algorithms, Soundness, and Decentralized Safety Filtering

Formalization of Algorithms 1–3, halted-state soundness and one-round feasible convergence for
Theorem 2, and the decentralized collaborative safety filter and Corollary 1 from Section 4 of
Brooks A. Butler and Philip E. Paré, *"Collaborative Safety-Critical Control for Dynamically Coupled
Networked Systems"* (`arXiv:2310.03289v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* **Algorithms 1–3**: `CoordinateOutcome`, `coordinateStep`, `coordinateStep_props`,
  `coordinateStep_reqOut_eq`, `CollabNetworkState`, `initCollabNetworkState`, `IsSyncedReq`,
  `collabDeltaMsg`, `collabLiteralDelta`, `collabLiteralDelta_ne_msg_of_mem`,
  `collaborateRoundCoord`, `collaborateRound`, `collaborateRound_isSyncedReq`, `collabRoundNoAdj`,
  `collaborateLoop`, `collaborateLoop_isSyncedReq`, `collaborateLoop_succ_props`,
  `collabSafetyStep`, `collabSafetyOuterLoop`, `collabSafetyOuterIterate`.
* **Halted soundness & feasible convergence**:
  `collabSafety_sound_of_halted`, `collabSafety_oneStep_converges_of_feasible`.
* **Decentralized collaborative safety filter & Corollary 1**:
  `decentralizedSafeSet`, `isClosed_decentralizedSafeSet`, `convex_decentralizedSafeSet`,
  `IsDecentralizedSafeControl`, `existsUnique_isDecentralizedSafeControl`,
  `decentralizedSafeControl`, `decentralizedSafeControl_mem_of_nonempty`,
  `isDecentralizedSafeControl_decentralizedSafeControl`,
  `IsCollabViableForNode`, `decentralized_collab_forward_invariant_along`,
  `decentralized_collab_forward_invariant`.

## Source correspondence

* `main.tex` (`\label{sec:colab_safety}`, lines 484–576, 630–673,
  696–713):
  - Algorithm 3 `\label{alg:coordinate}` (`lines 541–576`): `CoordinateOutcome`, `coordinateStep`,
    `coordinateStep_props`.
  - Algorithm 2 `\label{alg:colaborate}` (`lines 511–539`): `collabDeltaMsg`, `collabLiteralDelta`,
    `collaborateRound`, `collaborateLoop`, `collaborateRound_isSyncedReq`.
  - Algorithm 1 `\label{alg:colab_safety}` (`lines 492–508`): `CollabNetworkState`,
    `initCollabNetworkState`, `collabSafetyStep`, `collabSafetyOuterLoop`,
    `collabSafetyOuterIterate`.
  - Theorem 2 `\label{thm:colab_alg_convergence}` (`lines 630–673`):
    `collabSafety_sound_of_halted`, `collabSafety_oneStep_converges_of_feasible` (multi-round
    counterexamples and 3-node star convergence appear in `CollaborativeCounterexamples` and
    `CollaborativeConvergence`).
  - Decentralized QP `\label{eq:indpedendent_control}` and Corollary 1 (`lines 696–713`):
    `decentralizedSafeSet`, `IsDecentralizedSafeControl`, `decentralizedSafeControl`,
    `IsCollabViableForNode`, `decentralized_collab_forward_invariant_along`,
    `decentralized_collab_forward_invariant`.

## Formalization Notes

* **Algorithm 2 (`\label{alg:colaborate}`, lines 524–531) — Constrained-neighbor update mismatch**:
  Line 524 computes $\delta_{ij}$ for all $j \in \mathcal{N}_i^+$ while line 525 sends only to
  $j \in \mathcal{N}_i^+ \setminus \overline{\mathcal{N}}_i^+$ (`collabLiteralDelta_ne_msg_of_mem`);
  zeroing $\delta_{ij}$ on $\overline{\mathcal{N}}_i^+$ preserves reciprocity
  (`collaborateRound_isSyncedReq`).
* **Corollary 1 (lines 704–713) — Implicit viability and initialization conditions**:
  Forward invariance under `\label{eq:indpedendent_control}` requires collaborative viability on
  $\overline{\mathcal{U}}_i \times \prod_j \overline{\mathcal{U}}_j$, regularity, ODE input
  dynamics, comparison bounds, and initial filter feasibility at $t = 0$
  (`decentralized_collab_forward_invariant`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_03289

/-! ## 1. Distributed Collaboration Algorithms, Soundness, and Feasible Convergence -/

section CollaborationAlgorithms

variable {n : ℕ} {N M : Fin n → ℕ}

/-- Output of the node-level request coordination subroutine. -/
structure CoordinateOutcome {n : ℕ} (G : Digraph (Fin n)) (M : Fin n → ℕ) (i : Fin n) where
  /-- Updated local control set $\overline{\mathcal{U}}_i$. -/
  controlSet : Set (NodeControl M i)
  /-- Updated outgoing request levels $\bar{c}_{ki}$ for $k \in \mathcal{N}_i^-$. -/
  reqOut : outNeighbors G i → ℝ
  /-- Requested compromise adjustments $\varepsilon_{ki} \ge 0$ for $k \in \mathcal{N}_i^-$. -/
  adjOut : outNeighbors G i → ℝ

/-- Node-level coordination: intersects `U_i` with `allNeighborHalfspaces` when nonempty, else
picks a `closestHullPoint` and computes `coordAdjustment`. -/
noncomputable def coordinateStep {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ} {i : Fin n}
    (U_i : Set (NodeControl M i)) (a_out : outNeighbors G i → NodeControl M i)
    (cbar_out delta_out : outNeighbors G i → ℝ) : CoordinateOutcome G M i := by
  classical
  let reqNew : outNeighbors G i → ℝ := fun k ↦ cbar_out k + delta_out k
  let H := allNeighborHalfspaces G i a_out reqNew
  exact if (U_i ∩ H).Nonempty then
    { controlSet := U_i ∩ H, reqOut := reqNew, adjOut := fun _ ↦ 0 }
  else
    let ubar := closestHullPoint U_i H
    let eps : outNeighbors G i → ℝ :=
      fun k ↦ coordAdjustment (a_out k) (cbar_out k) (delta_out k) ubar
    { controlSet := {ubar}, reqOut := fun k ↦ reqNew k + eps k, adjOut := eps }

/-- Feasible branch of `coordinateStep`: when `U_i ∩ allNeighborHalfspaces` is nonempty,
`coordinateStep` intersects `U_i` with the halfspaces and emits zero adjustments. -/
theorem coordinateStep_of_nonempty {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ} {i : Fin n}
    {U_i : Set (NodeControl M i)} {a_out : outNeighbors G i → NodeControl M i}
    {cbar_out delta_out : outNeighbors G i → ℝ}
    (h : (U_i ∩ allNeighborHalfspaces G i a_out (fun k ↦ cbar_out k + delta_out k)).Nonempty) :
    coordinateStep U_i a_out cbar_out delta_out =
      { controlSet := U_i ∩ allNeighborHalfspaces G i a_out (fun k ↦ cbar_out k + delta_out k)
        reqOut := fun k ↦ cbar_out k + delta_out k
        adjOut := fun _ ↦ 0 } := by
  classical
  dsimp only [coordinateStep]
  simp only [h, ↓reduceIte]

/-- Compromise branch of `coordinateStep`: when `U_i ∩ allNeighborHalfspaces` is empty,
`coordinateStep` returns `{closestHullPoint U_i H}` and `coordAdjustment`. -/
theorem coordinateStep_of_not_nonempty {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ} {i : Fin n}
    {U_i : Set (NodeControl M i)} {a_out : outNeighbors G i → NodeControl M i}
    {cbar_out delta_out : outNeighbors G i → ℝ}
    (h : ¬ (U_i ∩ allNeighborHalfspaces G i a_out (fun k ↦ cbar_out k + delta_out k)).Nonempty) :
    let H := allNeighborHalfspaces G i a_out (fun k ↦ cbar_out k + delta_out k)
    let ubar := closestHullPoint U_i H
    let eps : outNeighbors G i → ℝ :=
      fun k ↦ coordAdjustment (a_out k) (cbar_out k) (delta_out k) ubar
    coordinateStep U_i a_out cbar_out delta_out =
      { controlSet := {ubar}
        reqOut := fun k ↦ cbar_out k + delta_out k + eps k
        adjOut := eps } := by
  classical
  dsimp only [coordinateStep]
  simp only [h, ↓reduceIte]

/-- `coordinateStep` returns a nonempty closed convex subset of `U_i` (when `U_i` is compact and
convex) satisfying all updated outgoing-neighbor halfspace constraints. -/
theorem coordinateStep_props {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ} {i : Fin n}
    {U_i : Set (NodeControl M i)} (hne : U_i.Nonempty) (hcp : IsCompact U_i) (hcvx : Convex ℝ U_i)
    (a_out : outNeighbors G i → NodeControl M i) (cbar_out delta_out : outNeighbors G i → ℝ) :
    let out := coordinateStep U_i a_out cbar_out delta_out
    out.controlSet ⊆ U_i ∧ out.controlSet.Nonempty ∧ IsClosed out.controlSet ∧
      Convex ℝ out.controlSet ∧
      (∀ u_i ∈ out.controlSet, u_i ∈ allNeighborHalfspaces G i a_out out.reqOut) ∧
      (∀ k, 0 ≤ out.adjOut k) ∧
      (∀ k, out.reqOut k = cbar_out k + delta_out k + out.adjOut k) := by
  classical
  dsimp only [coordinateStep]
  split_ifs with h
  · exact ⟨Set.inter_subset_left, h, hcp.isClosed.inter (isClosed_allNeighborHalfspaces _ _ _ _),
      hcvx.inter (convex_allNeighborHalfspaces _ _ _ _), fun _ hu ↦ hu.2,
      fun _ ↦ le_rfl, fun _ ↦ by simp⟩
  · refine ⟨Set.singleton_subset_iff.mpr (closestHullPoint_mem hne hcp), Set.singleton_nonempty _,
      isClosed_singleton, convex_singleton _, fun u hu ↦ ?_,
      fun _ ↦ coordAdjustment_nonneg _ _ _ _, fun _ ↦ rfl⟩
    rw [Set.mem_singleton_iff.mp hu, mem_allNeighborHalfspaces_iff]
    exact fun k ↦ mem_neighborRequestHalfspace_after_coordAdjustment _ _ _ _

/-- Outgoing request update identity for `coordinateStep`. -/
theorem coordinateStep_reqOut_eq {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ} {i : Fin n}
    (U_i : Set (NodeControl M i)) (a_out : outNeighbors G i → NodeControl M i)
    (cbar_out delta_out : outNeighbors G i → ℝ) (k : outNeighbors G i) :
    (coordinateStep U_i a_out cbar_out delta_out).reqOut k =
      cbar_out k + delta_out k + (coordinateStep U_i a_out cbar_out delta_out).adjOut k := by
  classical
  dsimp only [coordinateStep]; split_ifs <;> simp

/-- Network-wide state of the distributed collaborative safety algorithm. -/
structure CollabNetworkState {n : ℕ} (G : Digraph (Fin n)) (M : Fin n → ℕ) where
  /-- Current constrained control sets $\overline{\mathcal{U}}_i$. -/
  controlSets : ∀ i : Fin n, Set (NodeControl M i)
  /-- Incoming responsibility shares $\bar{c}_{ij}$ for $j \in \mathcal{N}_i^+$. -/
  reqIn : ∀ i : Fin n, inNeighbors G i → ℝ
  /-- Outgoing responsibility shares $\bar{c}_{ki}$ for $k \in \mathcal{N}_i^-$. -/
  reqOut : ∀ i : Fin n, outNeighbors G i → ℝ
  /-- Currently constrained incoming neighbors $\overline{\mathcal{N}}_i^+$. -/
  constrainedIn : ∀ _ : Fin n, Finset (Fin n)
  /-- Node-level responsibility deficits $\delta_i$. -/
  deltas : Fin n → ℝ
  /-- Outer algorithm iteration counters $\tau_i$. -/
  iterCount : Fin n → ℕ

/-- Initial state before the first iteration of collaborative safety negotiation. -/
def initCollabNetworkState (net : ControlAffineNetwork n N M) :
    CollabNetworkState net.graph M where
  controlSets := net.controlSet
  reqIn := fun _ _ ↦ 0
  reqOut := fun _ _ ↦ 0
  constrainedIn := fun _ ↦ ∅
  deltas := fun _ ↦ 0
  iterCount := fun _ ↦ 0

@[simp, grind =]
theorem initCollabNetworkState_controlSets (net : ControlAffineNetwork n N M) :
    (initCollabNetworkState net).controlSets = net.controlSet := rfl

@[simp, grind =]
theorem initCollabNetworkState_reqIn (net : ControlAffineNetwork n N M) (i : Fin n)
    (j : inNeighbors net.graph i) : (initCollabNetworkState net).reqIn i j = 0 := rfl

@[simp, grind =]
theorem initCollabNetworkState_reqOut (net : ControlAffineNetwork n N M) (i : Fin n)
    (k : outNeighbors net.graph i) : (initCollabNetworkState net).reqOut i k = 0 := rfl

@[simp, grind =]
theorem initCollabNetworkState_constrainedIn (net : ControlAffineNetwork n N M) (i : Fin n) :
    (initCollabNetworkState net).constrainedIn i = ∅ := rfl

@[simp, grind =]
theorem initCollabNetworkState_deltas (net : ControlAffineNetwork n N M) (i : Fin n) :
    (initCollabNetworkState net).deltas i = 0 := rfl

@[simp, grind =]
theorem initCollabNetworkState_iterCount (net : ControlAffineNetwork n N M) (i : Fin n) :
    (initCollabNetworkState net).iterCount i = 0 := rfl

/-- Reciprocity synchronization invariant between incoming and outgoing request tables. -/
def IsSyncedReq {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (st : CollabNetworkState G M) : Prop :=
  ∀ (i : Fin n) (j : inNeighbors G i),
    st.reqIn i j = st.reqOut j.1 ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mp j.2⟩

/-- Consistent communicated request increment $\delta_{ij}$: zero for constrained neighbors
`j ∈ st.constrainedIn i`, and weighted share of `responsibilityDeficit` over unconstrained
incoming neighbors otherwise. -/
noncomputable def collabDeltaMsg {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (st : CollabNetworkState G M) (cbar : Fin n → ℝ)
    (w : ∀ i : Fin n, inNeighbors G i → ℝ) (i : Fin n) (j : inNeighbors G i) : ℝ := by
  classical
  let delta_i := responsibilityDeficit i (cbar i) (st.reqIn i)
  let unconst := Finset.univ.filter fun l : inNeighbors G i ↦ l.1 ∉ st.constrainedIn i
  exact if j.1 ∈ st.constrainedIn i then 0 else responsibilityShare unconst delta_i (w i) j

/-- For a constrained incoming neighbor `j.1 ∈ st.constrainedIn i`, `collabDeltaMsg` is zero. -/
theorem collabDeltaMsg_of_mem {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    {st : CollabNetworkState G M} {cbar : Fin n → ℝ}
    {w : ∀ i : Fin n, inNeighbors G i → ℝ} {i : Fin n} {j : inNeighbors G i}
    (hj : j.1 ∈ st.constrainedIn i) :
    collabDeltaMsg st cbar w i j = 0 := by
  classical
  simp [collabDeltaMsg, hj]

/-- For an unconstrained incoming neighbor `j.1 ∉ st.constrainedIn i`, `collabDeltaMsg` equals
`responsibilityShare` over unconstrained incoming neighbors. -/
theorem collabDeltaMsg_of_notMem {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    {st : CollabNetworkState G M} {cbar : Fin n → ℝ}
    {w : ∀ i : Fin n, inNeighbors G i → ℝ} {i : Fin n} {j : inNeighbors G i}
    (hj : j.1 ∉ st.constrainedIn i) :
    collabDeltaMsg st cbar w i j =
      responsibilityShare
        (Finset.univ.filter fun l : inNeighbors G i ↦ l.1 ∉ st.constrainedIn i)
        (responsibilityDeficit i (cbar i) (st.reqIn i)) (w i) j := by
  classical
  simp [collabDeltaMsg, hj]

/-- Updating only `iterCount` leaves `collabDeltaMsg` unchanged. -/
@[simp]
theorem collabDeltaMsg_with_iterCount {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (st : CollabNetworkState G M) (iter' : Fin n → ℕ) (cbar : Fin n → ℝ)
    (w : ∀ i : Fin n, inNeighbors G i → ℝ) (i : Fin n) (j : inNeighbors G i) :
    collabDeltaMsg { st with iterCount := iter' } cbar w i j = collabDeltaMsg st cbar w i j := rfl

/-- Literal request increment formula without the constrained-neighbor zero guard. -/
noncomputable def collabLiteralDelta {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (st : CollabNetworkState G M) (cbar : Fin n → ℝ)
    (w : ∀ i : Fin n, inNeighbors G i → ℝ) (i : Fin n) (j : inNeighbors G i) : ℝ := by
  classical
  let delta_i := responsibilityDeficit i (cbar i) (st.reqIn i)
  let unconst := Finset.univ.filter fun l : inNeighbors G i ↦ l.1 ∉ st.constrainedIn i
  exact responsibilityShare unconst delta_i (w i) j

/-- Discrepancy witness between `collabLiteralDelta` and `collabDeltaMsg` when `j` is constrained
with nonzero weight and nonzero deficit. -/
theorem collabLiteralDelta_ne_msg_of_mem {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    {st : CollabNetworkState G M} {cbar : Fin n → ℝ}
    {w : ∀ i : Fin n, inNeighbors G i → ℝ} {i : Fin n} {j : inNeighbors G i}
    (hj : j.1 ∈ st.constrainedIn i) (hdelta : responsibilityDeficit i (cbar i) (st.reqIn i) ≠ 0)
    (hwj : w i j ≠ 0)
    (hw_sum : ∑ l ∈ (Finset.univ.filter fun l : inNeighbors G i ↦ l.1 ∉ st.constrainedIn i),
      w i l ≠ 0) :
    collabLiteralDelta st cbar w i j ≠ collabDeltaMsg st cbar w i j := by
  classical
  simp only [collabLiteralDelta, collabDeltaMsg, hj, ↓reduceIte, responsibilityShare_def]
  exact div_ne_zero (mul_ne_zero hdelta hwj) hw_sum

/-- Node-level coordination outcome produced during one synchronous collaboration round. -/
noncomputable def collaborateRoundCoord {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i)
    (cbar : Fin n → ℝ) (w : ∀ i : Fin n, inNeighbors G i → ℝ)
    (st : CollabNetworkState G M) (i : Fin n) : CoordinateOutcome G M i :=
  coordinateStep (U_base i) (a_out i) (st.reqOut i)
    fun k ↦ collabDeltaMsg st cbar w k.1 ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩

/-- Definitional unfolding of `collaborateRoundCoord`. -/
theorem collaborateRoundCoord_def {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i)
    (cbar : Fin n → ℝ) (w : ∀ i : Fin n, inNeighbors G i → ℝ)
    (st : CollabNetworkState G M) (i : Fin n) :
    collaborateRoundCoord U_base a_out cbar w st i =
      coordinateStep (U_base i) (a_out i) (st.reqOut i)
        fun k ↦ collabDeltaMsg st cbar w k.1
          ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩ := rfl

/-- One synchronous round of the inner collaboration loop across all network nodes. -/
noncomputable def collaborateRound {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i)
    (cbar : Fin n → ℝ) (w : ∀ i : Fin n, inNeighbors G i → ℝ)
    (st : CollabNetworkState G M) : CollabNetworkState G M := by
  classical
  let coord := collaborateRoundCoord U_base a_out cbar w st
  let epsIn : ∀ i : Fin n, inNeighbors G i → ℝ :=
    fun i j ↦ (coord j.1).adjOut ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mp j.2⟩
  exact
    { controlSets := fun i ↦ (coord i).controlSet
      reqIn := fun i j ↦ st.reqIn i j + collabDeltaMsg st cbar w i j + epsIn i j
      reqOut := fun i ↦ (coord i).reqOut
      constrainedIn := fun i ↦ st.constrainedIn i ∪
        (Finset.univ.filter fun j : inNeighbors G i ↦ 0 < epsIn i j).image Subtype.val
      deltas := fun i ↦ responsibilityDeficit i (cbar i) (st.reqIn i)
      iterCount := st.iterCount }

@[simp, grind =]
theorem collaborateRound_controlSets {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i)
    (cbar : Fin n → ℝ) (w : ∀ i : Fin n, inNeighbors G i → ℝ)
    (st : CollabNetworkState G M) (i : Fin n) :
    (collaborateRound U_base a_out cbar w st).controlSets i =
      (collaborateRoundCoord U_base a_out cbar w st i).controlSet := rfl

@[simp, grind =]
theorem collaborateRound_reqIn {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i)
    (cbar : Fin n → ℝ) (w : ∀ i : Fin n, inNeighbors G i → ℝ)
    (st : CollabNetworkState G M) (i : Fin n) (j : inNeighbors G i) :
    (collaborateRound U_base a_out cbar w st).reqIn i j =
      st.reqIn i j + collabDeltaMsg st cbar w i j +
        (collaborateRoundCoord U_base a_out cbar w st j.1).adjOut
          ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mp j.2⟩ := rfl

@[simp, grind =]
theorem collaborateRound_reqOut {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i)
    (cbar : Fin n → ℝ) (w : ∀ i : Fin n, inNeighbors G i → ℝ)
    (st : CollabNetworkState G M) (i : Fin n) :
    (collaborateRound U_base a_out cbar w st).reqOut i =
      (collaborateRoundCoord U_base a_out cbar w st i).reqOut := rfl

/-- Constrained-neighbor set update identity for `collaborateRound`. -/
theorem collaborateRound_constrainedIn {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i)
    (cbar : Fin n → ℝ) (w : ∀ i : Fin n, inNeighbors G i → ℝ)
    (st : CollabNetworkState G M) (i : Fin n) :
    let epsIn : inNeighbors G i → ℝ := fun j ↦
      (collaborateRoundCoord U_base a_out cbar w st j.1).adjOut
        ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mp j.2⟩
    (collaborateRound U_base a_out cbar w st).constrainedIn i =
      st.constrainedIn i ∪
        (@Finset.filter (inNeighbors G i) (fun j ↦ 0 < epsIn j) (Classical.decPred _)
          Finset.univ).image Subtype.val := rfl

/-- `collaborateRound` preserves `IsSyncedReq`. -/
theorem collaborateRound_isSyncedReq {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    {U_base : ∀ i : Fin n, Set (NodeControl M i)}
    {a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i}
    {cbar : Fin n → ℝ} {w : ∀ i : Fin n, inNeighbors G i → ℝ}
    {st : CollabNetworkState G M} (hs : IsSyncedReq st) :
    IsSyncedReq (collaborateRound U_base a_out cbar w st) := by
  intro i j; classical
  have hreq := hs i j
  change st.reqIn i j + collabDeltaMsg st cbar w i j +
      (collaborateRoundCoord U_base a_out cbar w st j.1).adjOut
        ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mp j.2⟩ =
    (collaborateRoundCoord U_base a_out cbar w st j.1).reqOut
      ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mp j.2⟩
  rw [collaborateRoundCoord, coordinateStep_reqOut_eq, hreq]

/-- Predicate expressing that no compromise adjustments occur during one round. -/
def collabRoundNoAdj {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i)
    (cbar : Fin n → ℝ) (w : ∀ i : Fin n, inNeighbors G i → ℝ)
    (st : CollabNetworkState G M) : Prop :=
  ∀ (i : Fin n) (k : outNeighbors G i),
    (collaborateRoundCoord U_base a_out cbar w st i).adjOut k = 0

/-- Bounded-round execution of the inner collaboration repeat-until loop. -/
noncomputable def collaborateLoop {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i)
    (cbar : Fin n → ℝ) (w : ∀ i : Fin n, inNeighbors G i → ℝ) :
    ℕ → CollabNetworkState G M → CollabNetworkState G M
  | 0, st => st
  | K + 1, st => by
    classical
    let st' := collaborateRound U_base a_out cbar w st
    exact if collabRoundNoAdj U_base a_out cbar w st ∨
        ∀ i : Fin n, ∀ j : inNeighbors G i, j.1 ∈ st'.constrainedIn i then st'
      else collaborateLoop U_base a_out cbar w K st'

/-- Halting unfolding of `collaborateLoop` when either no adjustment occurs or all incoming
neighbors are constrained. -/
theorem collaborateLoop_succ_pos {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    {U_base : ∀ i : Fin n, Set (NodeControl M i)}
    {a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i}
    {cbar : Fin n → ℝ} {w : ∀ i : Fin n, inNeighbors G i → ℝ}
    {K : ℕ} {st : CollabNetworkState G M}
    (h : collabRoundNoAdj U_base a_out cbar w st ∨
      ∀ i : Fin n, ∀ j : inNeighbors G i,
        j.1 ∈ (collaborateRound U_base a_out cbar w st).constrainedIn i) :
    collaborateLoop U_base a_out cbar w (K + 1) st =
      collaborateRound U_base a_out cbar w st := by
  classical
  dsimp only [collaborateLoop]
  simp only [h, ↓reduceIte]

/-- Continuation unfolding of `collaborateLoop` when an adjustment occurs and an unconstrained
incoming neighbor remains. -/
theorem collaborateLoop_succ_neg {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    {U_base : ∀ i : Fin n, Set (NodeControl M i)}
    {a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i}
    {cbar : Fin n → ℝ} {w : ∀ i : Fin n, inNeighbors G i → ℝ}
    {K : ℕ} {st : CollabNetworkState G M}
    (h : ¬ (collabRoundNoAdj U_base a_out cbar w st ∨
      ∀ i : Fin n, ∀ j : inNeighbors G i,
        j.1 ∈ (collaborateRound U_base a_out cbar w st).constrainedIn i)) :
    collaborateLoop U_base a_out cbar w (K + 1) st =
      collaborateLoop U_base a_out cbar w K (collaborateRound U_base a_out cbar w st) := by
  classical
  dsimp only [collaborateLoop]
  simp only [h, ↓reduceIte]

/-- `collaborateLoop` preserves `IsSyncedReq`. -/
theorem collaborateLoop_isSyncedReq {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i)
    (cbar : Fin n → ℝ) (w : ∀ i : Fin n, inNeighbors G i → ℝ) :
    ∀ (K : ℕ) (st : CollabNetworkState G M), IsSyncedReq st →
      IsSyncedReq (collaborateLoop U_base a_out cbar w K st)
  | 0, _, hs => hs
  | K + 1, st, hs => by
    classical
    dsimp only [collaborateLoop]; split_ifs
    · exact collaborateRound_isSyncedReq hs
    · exact collaborateLoop_isSyncedReq U_base a_out cbar w K _ (collaborateRound_isSyncedReq hs)

private lemma collaborateRound_succ_props {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    {U_base : ∀ i : Fin n, Set (NodeControl M i)}
    (hcp : ∀ i : Fin n, (U_base i).Nonempty ∧ IsCompact (U_base i) ∧ Convex ℝ (U_base i))
    (a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i)
    (cbar : Fin n → ℝ) (w : ∀ i : Fin n, inNeighbors G i → ℝ)
    (st : CollabNetworkState G M) (i : Fin n) :
    let st' := collaborateRound U_base a_out cbar w st
    st'.controlSets i ⊆ U_base i ∧ (st'.controlSets i).Nonempty ∧
    IsClosed (st'.controlSets i) ∧ Convex ℝ (st'.controlSets i) ∧
    ∀ u_i ∈ st'.controlSets i, u_i ∈ allNeighborHalfspaces G i (a_out i) (st'.reqOut i) := by
  have hpr := coordinateStep_props (hcp i).1 (hcp i).2.1 (hcp i).2.2 (a_out i) (st.reqOut i)
    fun k ↦ collabDeltaMsg st cbar w k.1 ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩
  exact ⟨hpr.1, hpr.2.1, hpr.2.2.1, hpr.2.2.2.1, hpr.2.2.2.2.1⟩

/-- For any positive fuel `K + 1`, `collaborateLoop` outputs nonempty closed convex subsets of
`U_base i` satisfying all updated halfspace constraints. -/
theorem collaborateLoop_succ_props {n : ℕ} {G : Digraph (Fin n)} {M : Fin n → ℕ}
    {U_base : ∀ i : Fin n, Set (NodeControl M i)}
    (hcp : ∀ i : Fin n, (U_base i).Nonempty ∧ IsCompact (U_base i) ∧ Convex ℝ (U_base i))
    (a_out : ∀ i : Fin n, outNeighbors G i → NodeControl M i)
    (cbar : Fin n → ℝ) (w : ∀ i : Fin n, inNeighbors G i → ℝ) :
    ∀ (K : ℕ) (st : CollabNetworkState G M) (i : Fin n),
      let st' := collaborateLoop U_base a_out cbar w (K + 1) st
      st'.controlSets i ⊆ U_base i ∧ (st'.controlSets i).Nonempty ∧
      IsClosed (st'.controlSets i) ∧ Convex ℝ (st'.controlSets i) ∧
      ∀ u_i ∈ st'.controlSets i, u_i ∈ allNeighborHalfspaces G i (a_out i) (st'.reqOut i) := by
  intro K
  induction K with
  | zero =>
    intro st i; classical
    dsimp only [collaborateLoop]; split_ifs <;>
      exact collaborateRound_succ_props hcp a_out cbar w st i
  | succ K ih =>
    intro st i; classical
    rw [collaborateLoop]
    split_ifs
    · exact collaborateRound_succ_props hcp a_out cbar w st i
    · exact ih _ i

/-- One outer iteration of the collaborative safety algorithm: resets `constrainedIn` to `∅`,
increments `iterCount`, executes `collaborateLoop`, and records post-collaboration responsibility
deficits against the updated maximum capabilities on `st2.controlSets`. -/
noncomputable def collabSafetyStep (net : ControlAffineNetwork n N M)
    (h : (i : Fin n) → NodeState N i → ℝ)
    (d : (i : Fin n) → NodeControl M i → NodeControl M i)
    (η κ : (i : Fin n) → ℝ → ℝ) (x : NetState N)
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (w : ∀ i : Fin n, inNeighbors net.graph i → ℝ)
    (innerFuel : ℕ) (st : CollabNetworkState net.graph M) : CollabNetworkState net.graph M :=
  let cbar : Fin n → ℝ := fun i ↦
    maxCapability net i (h i) (d i) (η i) (κ i) (twoHopProj net.graph N i x) (st.controlSets i)
  let st1 : CollabNetworkState net.graph M :=
    { st with constrainedIn := fun _ ↦ ∅, iterCount := fun i ↦ st.iterCount i + 1 }
  let st2 := collaborateLoop U_base (outCouplingCoeff net h x) cbar w innerFuel st1
  { st2 with
    deltas := fun i ↦ responsibilityDeficit i
      (maxCapability net i (h i) (d i) (η i) (κ i) (twoHopProj net.graph N i x)
        (st2.controlSets i))
      (st2.reqIn i) }

/-- Definitional unfolding of `collabSafetyStep`. -/
theorem collabSafetyStep_def (net : ControlAffineNetwork n N M)
    (h : (i : Fin n) → NodeState N i → ℝ)
    (d : (i : Fin n) → NodeControl M i → NodeControl M i)
    (η κ : (i : Fin n) → ℝ → ℝ) (x : NetState N)
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (w : ∀ i : Fin n, inNeighbors net.graph i → ℝ)
    (innerFuel : ℕ) (st : CollabNetworkState net.graph M) :
    collabSafetyStep net h d η κ x U_base w innerFuel st =
      let cbar : Fin n → ℝ := fun i ↦
        maxCapability net i (h i) (d i) (η i) (κ i) (twoHopProj net.graph N i x)
          (st.controlSets i)
      let st1 : CollabNetworkState net.graph M :=
        { st with constrainedIn := fun _ ↦ ∅, iterCount := fun i ↦ st.iterCount i + 1 }
      let st2 := collaborateLoop U_base (outCouplingCoeff net h x) cbar w innerFuel st1
      { st2 with
        deltas := fun i ↦ responsibilityDeficit i
          (maxCapability net i (h i) (d i) (η i) (κ i) (twoHopProj net.graph N i x)
            (st2.controlSets i))
          (st2.reqIn i) } := rfl

/-- Guarded outer `repeat ... until ∀ i, 0 ≤ deltas i` loop of the collaborative safety algorithm
with outer fuel `τ`. -/
noncomputable def collabSafetyOuterLoop (net : ControlAffineNetwork n N M)
    (h : (i : Fin n) → NodeState N i → ℝ)
    (d : (i : Fin n) → NodeControl M i → NodeControl M i)
    (η κ : (i : Fin n) → ℝ → ℝ) (x : NetState N)
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (w : ∀ i : Fin n, inNeighbors net.graph i → ℝ)
    (innerFuel : ℕ) : ℕ → CollabNetworkState net.graph M → CollabNetworkState net.graph M
  | 0, st => st
  | τ + 1, st => by
      classical
      let st' := collabSafetyStep net h d η κ x U_base w innerFuel st
      exact if ∀ i : Fin n, 0 ≤ st'.deltas i then st'
        else collabSafetyOuterLoop net h d η κ x U_base w innerFuel τ st'

@[simp]
theorem collabSafetyOuterLoop_zero (net : ControlAffineNetwork n N M)
    (h : (i : Fin n) → NodeState N i → ℝ)
    (d : (i : Fin n) → NodeControl M i → NodeControl M i)
    (η κ : (i : Fin n) → ℝ → ℝ) (x : NetState N)
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (w : ∀ i : Fin n, inNeighbors net.graph i → ℝ)
    (innerFuel : ℕ) (st : CollabNetworkState net.graph M) :
    collabSafetyOuterLoop net h d η κ x U_base w innerFuel 0 st = st := rfl

/-- When one outer step achieves `∀ i, 0 ≤ st'.deltas i`, `collabSafetyOuterLoop` halts
immediately and returns `st'`. -/
theorem collabSafetyOuterLoop_succ_pos {net : ControlAffineNetwork n N M}
    {h : (i : Fin n) → NodeState N i → ℝ}
    {d : (i : Fin n) → NodeControl M i → NodeControl M i}
    {η κ : (i : Fin n) → ℝ → ℝ} {x : NetState N}
    {U_base : ∀ i : Fin n, Set (NodeControl M i)}
    {w : ∀ i : Fin n, inNeighbors net.graph i → ℝ}
    {innerFuel τ : ℕ} {st : CollabNetworkState net.graph M}
    (hhalt : ∀ i : Fin n, 0 ≤ (collabSafetyStep net h d η κ x U_base w innerFuel st).deltas i) :
    collabSafetyOuterLoop net h d η κ x U_base w innerFuel (τ + 1) st =
      collabSafetyStep net h d η κ x U_base w innerFuel st := by
  classical
  dsimp only [collabSafetyOuterLoop]
  split_ifs
  rfl

/-- When one outer step leaves a negative deficit `¬ ∀ i, 0 ≤ st'.deltas i`,
`collabSafetyOuterLoop` continues to the next outer iteration. -/
theorem collabSafetyOuterLoop_succ_neg {net : ControlAffineNetwork n N M}
    {h : (i : Fin n) → NodeState N i → ℝ}
    {d : (i : Fin n) → NodeControl M i → NodeControl M i}
    {η κ : (i : Fin n) → ℝ → ℝ} {x : NetState N}
    {U_base : ∀ i : Fin n, Set (NodeControl M i)}
    {w : ∀ i : Fin n, inNeighbors net.graph i → ℝ}
    {innerFuel τ : ℕ} {st : CollabNetworkState net.graph M}
    (hcont : ¬ ∀ i : Fin n, 0 ≤ (collabSafetyStep net h d η κ x U_base w innerFuel st).deltas i) :
    collabSafetyOuterLoop net h d η κ x U_base w innerFuel (τ + 1) st =
      collabSafetyOuterLoop net h d η κ x U_base w innerFuel τ
        (collabSafetyStep net h d η κ x U_base w innerFuel st) := by
  classical
  dsimp only [collabSafetyOuterLoop]
  split_ifs
  rfl

/-- Unguarded `τ`-fold outer iteration of `collabSafetyStep`. -/
noncomputable def collabSafetyOuterIterate (net : ControlAffineNetwork n N M)
    (h : (i : Fin n) → NodeState N i → ℝ)
    (d : (i : Fin n) → NodeControl M i → NodeControl M i)
    (η κ : (i : Fin n) → ℝ → ℝ) (x : NetState N)
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (w : ∀ i : Fin n, inNeighbors net.graph i → ℝ)
    (innerFuel τ : ℕ) (st : CollabNetworkState net.graph M) : CollabNetworkState net.graph M :=
  (collabSafetyStep net h d η κ x U_base w innerFuel)^[τ] st

/-- Definitional unfolding of `collabSafetyOuterIterate`. -/
theorem collabSafetyOuterIterate_def (net : ControlAffineNetwork n N M)
    (h : (i : Fin n) → NodeState N i → ℝ)
    (d : (i : Fin n) → NodeControl M i → NodeControl M i)
    (η κ : (i : Fin n) → ℝ → ℝ) (x : NetState N)
    (U_base : ∀ i : Fin n, Set (NodeControl M i))
    (w : ∀ i : Fin n, inNeighbors net.graph i → ℝ)
    (innerFuel τ : ℕ) (st : CollabNetworkState net.graph M) :
    collabSafetyOuterIterate net h d η κ x U_base w innerFuel τ st =
      (collabSafetyStep net h d η κ x U_base w innerFuel)^[τ] st := rfl

/-- Universal soundness of any halted collaborative safety state. -/
theorem collabSafety_sound_of_halted {net : ControlAffineNetwork n N M}
    {h : (i : Fin n) → NodeState N i → ℝ}
    {d : (i : Fin n) → NodeControl M i → NodeControl M i}
    {η κ : (i : Fin n) → ℝ → ℝ} {x : NetState N}
    {st : CollabNetworkState net.graph M} {cbar : Fin n → ℝ}
    (hSync : IsSyncedReq st)
    (hHalf : ∀ (i : Fin n) (u_i : NodeControl M i), u_i ∈ st.controlSets i →
      u_i ∈ allNeighborHalfspaces net.graph i (outCouplingCoeff net h x i) (st.reqOut i))
    (hMax : ∀ i : Fin n, IsMaxCapability net i (h i) (d i) (η i) (κ i)
      (twoHopProj net.graph N i x) (st.controlSets i) (cbar i))
    (hDelta : ∀ i : Fin n, 0 ≤ responsibilityDeficit i (cbar i) (st.reqIn i)) :
    ∃ u : NetControl M, (∀ i : Fin n, u i ∈ st.controlSets i) ∧
      ∀ i : Fin n, 0 ≤ ccbfPsi2 net i (h i) (d i) (η i) (κ i)
        (twoHopProj net.graph N i x) (u i) (inNeighborControlProj net.graph M i u) := by
  classical
  choose u_star hu_mem hu_eq _ using fun i : Fin n ↦ exists_attainer_of_isMaxCapability (hMax i)
  refine ⟨WithLp.toLp 2 u_star, fun i ↦ hu_mem i, fun i ↦ ?_⟩
  refine ccbfPsi2_nonneg_of_responsibility_partition (cbar_i := ∑ j : inNeighbors net.graph i,
      st.reqIn i j) ?_ rfl fun j ↦ ?_
  · have hdel := hDelta i; rw [responsibilityDeficit_def] at hdel
    have hsi : (WithLp.toLp 2 u_star : NetControl M) i = u_star i := rfl
    rw [hsi, hu_eq i]; linarith
  · have hin_eq : (inNeighborControlProj net.graph M i (WithLp.toLp 2 u_star)) j = u_star j.1 :=
      inNeighborControlProj_apply (G := net.graph) (M := M) (i := i) (WithLp.toLp 2 u_star) j
    have hj_half := (mem_allNeighborHalfspaces_iff.mp (hHalf j.1 (u_star j.1) (hu_mem j.1)))
      ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mp j.2⟩
    have ha_eq : ccbfCouplingCoeff net i (h i)
        (twoHopToOneHop net.graph N i (twoHopProj net.graph N i x)) j =
        outCouplingCoeff net h x j.1 ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mp j.2⟩ := by
      simp [outCouplingCoeff_def]
    rw [ha_eq, hin_eq, hSync i j]
    exact hj_half

/-- One-round convergence under feasible initial weighted requests: when `net.controlSet i` meets
every initial request halfspace and post-intersection capability stays sufficient,
`collabSafetyStep` halts in 1 step with `0 ≤ st1.deltas i` and nonempty closed convex sets
containing a jointly safe profile. -/
theorem collabSafety_oneStep_converges_of_feasible
    {net : ControlAffineNetwork n N M} {h : (i : Fin n) → NodeState N i → ℝ}
    {d : (i : Fin n) → NodeControl M i → NodeControl M i}
    {η κ : (i : Fin n) → ℝ → ℝ} {x : NetState N}
    {w : ∀ i : Fin n, inNeighbors net.graph i → ℝ}
    (hcp : ∀ i : Fin n, (net.controlSet i).Nonempty ∧ IsCompact (net.controlSet i) ∧
      Convex ℝ (net.controlSet i))
    (hcont : ∀ i : Fin n, ContinuousOn (fun u_i ↦ ccbfSelfCapability net i (h i) (d i) (η i) (κ i)
      (twoHopProj net.graph N i x) u_i) (net.controlSet i))
    (hw : ∀ i : Fin n, (inNeighbors net.graph i).Nonempty →
      ∑ l : inNeighbors net.graph i, w i l ≠ 0)
    (hfeas : let st0 := initCollabNetworkState net
      let cbar0 : Fin n → ℝ := fun i ↦ maxCapability net i (h i) (d i) (η i) (κ i)
        (twoHopProj net.graph N i x) (net.controlSet i)
      ∀ i : Fin n, (net.controlSet i ∩ allNeighborHalfspaces net.graph i
        (outCouplingCoeff net h x i) (fun k ↦ collabDeltaMsg st0 cbar0 w k.1
          ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).Nonempty)
    (hcap_keep : let st0 := initCollabNetworkState net
      let cbar0 : Fin n → ℝ := fun i ↦ maxCapability net i (h i) (d i) (η i) (κ i)
        (twoHopProj net.graph N i x) (net.controlSet i)
      ∀ i : Fin n,
        let Hi := allNeighborHalfspaces net.graph i (outCouplingCoeff net h x i)
          (fun k ↦ collabDeltaMsg st0 cbar0 w k.1
            ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)
        let c1 := maxCapability net i (h i) (d i) (η i) (κ i) (twoHopProj net.graph N i x)
          (net.controlSet i ∩ Hi)
        ((inNeighbors net.graph i).Nonempty → cbar0 i ≤ c1) ∧
        (inNeighbors net.graph i = ∅ → 0 ≤ c1))
    (innerFuel : ℕ) :
    let st1 := collabSafetyStep net h d η κ x net.controlSet w (innerFuel + 1)
      (initCollabNetworkState net)
    (∀ i : Fin n, st1.controlSets i ⊆ net.controlSet i ∧ (st1.controlSets i).Nonempty ∧
      IsClosed (st1.controlSets i) ∧ Convex ℝ (st1.controlSets i)) ∧
    (∀ i : Fin n, 0 ≤ st1.deltas i) ∧
    ∃ u : NetControl M, (∀ i : Fin n, u i ∈ st1.controlSets i) ∧
      ∀ i : Fin n, 0 ≤ ccbfPsi2 net i (h i) (d i) (η i) (κ i)
        (twoHopProj net.graph N i x) (u i) (inNeighborControlProj net.graph M i u) := by
  classical
  let st0 := initCollabNetworkState net
  let cbar0 : Fin n → ℝ := fun i ↦ maxCapability net i (h i) (d i) (η i) (κ i)
    (twoHopProj net.graph N i x) (net.controlSet i)
  let st0' : CollabNetworkState net.graph M :=
    { st0 with constrainedIn := fun _ ↦ ∅, iterCount := fun i ↦ st0.iterCount i + 1 }
  have hnoAdj : collabRoundNoAdj net.controlSet (outCouplingCoeff net h x) cbar0 w st0' := by
    intro i _
    dsimp only [collaborateRoundCoord, coordinateStep]
    have hne_i : (net.controlSet i ∩ allNeighborHalfspaces net.graph i (outCouplingCoeff net h x i)
        (fun k ↦ st0'.reqOut i k + collabDeltaMsg st0' cbar0 w k.1
          ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).Nonempty := by
      simpa [st0', st0, initCollabNetworkState, collabDeltaMsg] using hfeas i
    split_ifs with h
    · simp
    · exact absurd hne_i h
  have hloop_eq : collaborateLoop net.controlSet (outCouplingCoeff net h x) cbar0 w
      (innerFuel + 1) st0' = collaborateRound net.controlSet (outCouplingCoeff net h x)
      cbar0 w st0' := by
    dsimp only [collaborateLoop]; split_ifs with h
    · rfl
    · exact absurd (Or.inl hnoAdj) h
  let st1 := collabSafetyStep net h d η κ x net.controlSet w (innerFuel + 1) st0
  have hst1_cs : ∀ i : Fin n, st1.controlSets i = net.controlSet i ∩ allNeighborHalfspaces
      net.graph i (outCouplingCoeff net h x i) (fun k ↦ collabDeltaMsg st0 cbar0 w k.1
        ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩) := fun i ↦ by
    change (collaborateLoop net.controlSet (outCouplingCoeff net h x) cbar0 w
      (innerFuel + 1) st0').controlSets i = _
    rw [hloop_eq]
    dsimp only [collaborateRound, collaborateRoundCoord, coordinateStep]
    have hne_i : (net.controlSet i ∩ allNeighborHalfspaces net.graph i (outCouplingCoeff net h x i)
        (fun k ↦ st0'.reqOut i k + collabDeltaMsg st0' cbar0 w k.1
          ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩)).Nonempty := by
      simpa [st0', st0, initCollabNetworkState, collabDeltaMsg] using hfeas i
    split_ifs with h
    · simp [st0', st0, initCollabNetworkState, collabDeltaMsg]
    · exact absurd hne_i h
  have hst1_req : ∀ i j, st1.reqIn i j = collabDeltaMsg st0 cbar0 w i j := fun i j ↦ by
    change (collaborateLoop net.controlSet (outCouplingCoeff net h x) cbar0 w
      (innerFuel + 1) st0').reqIn i j = _
    rw [hloop_eq]
    dsimp only [collaborateRound]
    have heps : (collaborateRoundCoord net.controlSet (outCouplingCoeff net h x) cbar0 w st0'
        j.1).adjOut ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mp j.2⟩ = 0 := hnoAdj j.1 _
    rw [heps]; simp [st0', st0, initCollabNetworkState, collabDeltaMsg]
  have hprops : ∀ i : Fin n, st1.controlSets i ⊆ net.controlSet i ∧ (st1.controlSets i).Nonempty ∧
      IsClosed (st1.controlSets i) ∧ Convex ℝ (st1.controlSets i) ∧
      ∀ u_i ∈ st1.controlSets i, u_i ∈ allNeighborHalfspaces net.graph i
        (outCouplingCoeff net h x i) (st1.reqOut i) := fun i ↦
    collaborateLoop_succ_props hcp (outCouplingCoeff net h x) cbar0 w innerFuel st0' i
  have hdelta_nonneg : ∀ i : Fin n, 0 ≤ responsibilityDeficit i (maxCapability net i (h i) (d i)
      (η i) (κ i) (twoHopProj net.graph N i x) (st1.controlSets i)) (st1.reqIn i) := by
    intro i
    rw [responsibilityDeficit_def, hst1_cs i]
    have hsum_eq : ∑ j : inNeighbors net.graph i, st1.reqIn i j =
        ∑ j : inNeighbors net.graph i, collabDeltaMsg st0 cbar0 w i j :=
      Finset.sum_congr rfl fun j _ ↦ hst1_req i j
    rw [hsum_eq]
    by_cases hne_nb : (inNeighbors net.graph i).Nonempty
    · have hsum_share :
          ∑ j : inNeighbors net.graph i, collabDeltaMsg st0 cbar0 w i j = cbar0 i := by
        simp only [collabDeltaMsg, st0, initCollabNetworkState, Finset.notMem_empty,
          ↓reduceIte, responsibilityDeficit_def, Finset.sum_const_zero, sub_zero]
        have hu' : (Finset.univ.filter fun _ : inNeighbors net.graph i ↦ ¬ False) =
            Finset.univ := by ext l; simp
        rw [hu']; exact sum_responsibilityShare_eq (cbar0 i) (hw i hne_nb)
      rw [hsum_share]; linarith [(hcap_keep i).1 hne_nb]
    · have hemp : inNeighbors net.graph i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne_nb
      have hzero : ∑ j : inNeighbors net.graph i, collabDeltaMsg st0 cbar0 w i j = 0 :=
        Finset.sum_eq_zero fun j _ ↦
          absurd j.2 (Finset.eq_empty_iff_forall_notMem.mp hemp j.1)
      rw [hzero, sub_zero]; exact (hcap_keep i).2 hemp
  have hst1_deltas : ∀ i : Fin n, 0 ≤ st1.deltas i := fun i ↦ hdelta_nonneg i
  refine ⟨fun i ↦ ⟨(hprops i).1, (hprops i).2.1, (hprops i).2.2.1, (hprops i).2.2.2.1⟩,
    hst1_deltas, ?_⟩
  have hsync1 : IsSyncedReq st1 := by
    change IsSyncedReq (collaborateLoop net.controlSet (outCouplingCoeff net h x) cbar0 w
      (innerFuel + 1) st0')
    exact collaborateLoop_isSyncedReq _ _ _ _ (innerFuel + 1) _ fun _ _ ↦ rfl
  have hmax1 : ∀ i : Fin n, IsMaxCapability net i (h i) (d i) (η i) (κ i)
      (twoHopProj net.graph N i x) (st1.controlSets i)
      (maxCapability net i (h i) (d i) (η i) (κ i) (twoHopProj net.graph N i x)
        (st1.controlSets i)) := fun i ↦
    isMaxCapability_maxCapability (hprops i).2.1
      ((hcp i).2.1.of_isClosed_subset (hprops i).2.2.1 (hprops i).1)
      ((hcont i).mono (hprops i).1)
  exact collabSafety_sound_of_halted hsync1 (fun i ↦ (hprops i).2.2.2.2) hmax1 hdelta_nonneg

end CollaborationAlgorithms

/-! ## 2. Decentralized Collaborative Safety Filter and Corollary 1 -/

section DecentralizedSafetyFilter

variable {n : ℕ} {N M : Fin n → ℕ}

/-- Decentralized constrained safe control set $\{u_i \in \overline{\mathcal{U}}_i \mid
0 \le \psi_i^1(\mathbf{x}_i, u_i)\}$. -/
def decentralizedSafeSet (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ) (Ubar_i : Set (NodeControl M i))
    (x_oh : OneHopState net.graph N i) : Set (NodeControl M i) :=
  {u_i ∈ Ubar_i | 0 ≤ ccbfPsi1 net i h_i η_i x_oh u_i}

/-- Membership characterization for `decentralizedSafeSet`. -/
@[simp, grind =]
theorem mem_decentralizedSafeSet_iff (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ) (Ubar_i : Set (NodeControl M i))
    (x_oh : OneHopState net.graph N i) (u_i : NodeControl M i) :
    u_i ∈ decentralizedSafeSet net i h_i η_i Ubar_i x_oh ↔
      u_i ∈ Ubar_i ∧ 0 ≤ ccbfPsi1 net i h_i η_i x_oh u_i := Iff.rfl

/-- `decentralizedSafeSet` is closed whenever `Ubar_i` is closed. -/
theorem isClosed_decentralizedSafeSet (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ) {Ubar_i : Set (NodeControl M i)}
    (hcl : IsClosed Ubar_i) (x_oh : OneHopState net.graph N i) :
    IsClosed (decentralizedSafeSet net i h_i η_i Ubar_i x_oh) :=
  hcl.inter (isClosed_Ici.preimage (Continuous.add
    (Continuous.add continuous_const
      (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id))
    continuous_const))

/-- `decentralizedSafeSet` is convex whenever `Ubar_i` is convex. -/
theorem convex_decentralizedSafeSet (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ) {Ubar_i : Set (NodeControl M i)}
    (hcvx : Convex ℝ Ubar_i) (x_oh : OneHopState net.graph N i) :
    Convex ℝ (decentralizedSafeSet net i h_i η_i Ubar_i x_oh) := by
  intro u hu v hv a b ha hb hab
  refine ⟨hcvx hu.1 hv.1 ha hb hab, ?_⟩
  have h1 := hu.2; have h2 := hv.2
  simp only [ccbfPsi1_def, nodeHdot_def, inner_add_right, inner_smul_right] at h1 h2 ⊢
  have hsum : (a + b) * (nodeLfH net i h_i x_oh + η_i (h_i x_oh.fst)) =
      nodeLfH net i h_i x_oh + η_i (h_i x_oh.fst) := by rw [hab, one_mul]
  nlinarith [mul_nonneg ha h1, mul_nonneg hb h2]

/-- Minimizer predicate for the decentralized collaborative safety filter over `Ubar_i` subject to
`0 ≤ ccbfPsi1`. -/
def IsDecentralizedSafeControl (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ) (Ubar_i : Set (NodeControl M i))
    (u_nom : OneHopState net.graph N i → NodeControl M i)
    (x_oh : OneHopState net.graph N i) (u_i : NodeControl M i) : Prop :=
  u_i ∈ decentralizedSafeSet net i h_i η_i Ubar_i x_oh ∧
    ∀ v_i ∈ decentralizedSafeSet net i h_i η_i Ubar_i x_oh,
      ‖u_i - u_nom x_oh‖ ^ 2 ≤ ‖v_i - u_nom x_oh‖ ^ 2

/-- Unique existence of the decentralized safety filter control when `decentralizedSafeSet` is
nonempty and `Ubar_i` is closed and convex. -/
theorem existsUnique_isDecentralizedSafeControl (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ) {Ubar_i : Set (NodeControl M i)}
    (hcl : IsClosed Ubar_i) (hcvx : Convex ℝ Ubar_i)
    (u_nom : OneHopState net.graph N i → NodeControl M i) (x_oh : OneHopState net.graph N i)
    (hne : (decentralizedSafeSet net i h_i η_i Ubar_i x_oh).Nonempty) :
    ∃! u_i : NodeControl M i,
      IsDecentralizedSafeControl net i h_i η_i Ubar_i u_nom x_oh u_i := by
  obtain ⟨u_i, hu, huniq⟩ := VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex
    hne (isClosed_decentralizedSafeSet net i h_i η_i hcl x_oh)
    (convex_decentralizedSafeSet net i h_i η_i hcvx x_oh) (u_nom x_oh)
  rw [VariationalAnalysis.mem_nearestPts_iff] at hu
  refine ⟨u_i, ⟨hu.1, fun v hv ↦ ?_⟩, fun v hv ↦ huniq v (VariationalAnalysis.mem_nearestPts_iff.mpr
    ⟨hv.1, fun w hw ↦ le_of_sq_le_sq (by simpa [dist_eq_norm, norm_sub_rev] using hv.2 w hw)
      dist_nonneg⟩)⟩
  simpa [dist_eq_norm, norm_sub_rev] using pow_le_pow_left₀ dist_nonneg (hu.2 v hv) 2

/-- Selector for the unique decentralized safety filter control `u_i^*(\mathbf{x}_i)`, falling back
to an element of `Ubar_i` when `Ubar_i` is nonempty. -/
noncomputable def decentralizedSafeControl (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ) (Ubar_i : Set (NodeControl M i))
    (u_nom : OneHopState net.graph N i → NodeControl M i)
    (x_oh : OneHopState net.graph N i) : NodeControl M i := by
  classical
  exact if hne : (decentralizedSafeSet net i h_i η_i Ubar_i x_oh).Nonempty ∧
      IsClosed Ubar_i ∧ Convex ℝ Ubar_i then
    Classical.choose (existsUnique_isDecentralizedSafeControl net i h_i η_i
      hne.2.1 hne.2.2 u_nom x_oh hne.1).exists
  else if hU : Ubar_i.Nonempty then hU.some
  else u_nom x_oh

/-- `decentralizedSafeControl` always belongs to `Ubar_i` whenever `Ubar_i` is nonempty, without
presupposing nonemptiness of `decentralizedSafeSet`. -/
theorem decentralizedSafeControl_mem_of_nonempty
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ)
    {Ubar_i : Set (NodeControl M i)} (hU : Ubar_i.Nonempty)
    (u_nom : OneHopState net.graph N i → NodeControl M i) (x_oh : OneHopState net.graph N i) :
    decentralizedSafeControl net i h_i η_i Ubar_i u_nom x_oh ∈ Ubar_i := by
  classical
  dsimp only [decentralizedSafeControl]
  split_ifs with hne
  · exact (Classical.choose_spec (existsUnique_isDecentralizedSafeControl net i h_i η_i
      hne.2.1 hne.2.2 u_nom x_oh hne.1).exists).1.1
  · exact hU.some_mem

/-- `decentralizedSafeControl` satisfies `IsDecentralizedSafeControl` whenever `Ubar_i` is closed,
convex, and `decentralizedSafeSet` is nonempty. -/
theorem isDecentralizedSafeControl_decentralizedSafeControl
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ)
    {Ubar_i : Set (NodeControl M i)} (hcl : IsClosed Ubar_i) (hcvx : Convex ℝ Ubar_i)
    (u_nom : OneHopState net.graph N i → NodeControl M i) (x_oh : OneHopState net.graph N i)
    (hne : (decentralizedSafeSet net i h_i η_i Ubar_i x_oh).Nonempty) :
    IsDecentralizedSafeControl net i h_i η_i Ubar_i u_nom x_oh
      (decentralizedSafeControl net i h_i η_i Ubar_i u_nom x_oh) := by
  classical
  have hcond : (decentralizedSafeSet net i h_i η_i Ubar_i x_oh).Nonempty ∧
      IsClosed Ubar_i ∧ Convex ℝ Ubar_i := ⟨hne, hcl, hcvx⟩
  dsimp only [decentralizedSafeControl]
  split_ifs
  exact Classical.choose_spec (existsUnique_isDecentralizedSafeControl net i h_i η_i
    hcl hcvx u_nom x_oh hne).exists

/-- Collaborative viability at node `i`: `Ubar_i` and `Ubar_nb` are nonempty and every product
choice `(u_i, u_nb) ∈ Ubar_i × ∏_j Ubar_nb j` makes `0 ≤ ccbfPsi2`. -/
def IsCollabViableForNode (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d_i : NodeControl M i → NodeControl M i)
    (η_i κ_i : ℝ → ℝ) (x_th : TwoHopState net.graph N i)
    (Ubar_i : Set (NodeControl M i))
    (Ubar_nb : ∀ j : inNeighbors net.graph i, Set (NodeControl M j.1)) : Prop :=
  Ubar_i.Nonempty ∧ (∀ j, (Ubar_nb j).Nonempty) ∧
    ∀ u_i ∈ Ubar_i, ∀ u_nb : InNeighborControl net.graph M i, (∀ j, u_nb j ∈ Ubar_nb j) →
      0 ≤ ccbfPsi2 net i h_i d_i η_i κ_i x_th u_i u_nb

/-- **Pointwise trajectory forward invariance under decentralized collaborative safety filtering**:
assuming filter feasibility only at `t = 0` (`(decentralizedSafeSet ... (x 0)).Nonempty`),
closed convex constrained sets `Ubar_i s ⊆ net.controlSet i`, collaborative viability
`IsCollabViableForNode` on `(Ubar_i s) × ∏_j (Ubar_nb s j)`, `u s i = decentralizedSafeControl ...`,
neighbor inputs in `Ubar_nb s`, ODE input dynamics, and initial `0 ≤ h_i (x 0 i)`, the filter
remains feasible (`(decentralizedSafeSet ... (x t)).Nonempty` and `IsDecentralizedSafeControl ...`)
and the trajectory stays inside $\mathcal{C}_i^1 \cap \mathcal{C}_i^2$ for all `t ≥ 0`. -/
theorem decentralized_collab_forward_invariant_along
    {net : ControlAffineNetwork n N M} {x : ℝ → NetState N} {u : ℝ → NetControl M}
    (hx : IsNetworkTrajectoryOn net (Ici 0) x u) (i : Fin n)
    {h_i : NodeState N i → ℝ} {d_i : NodeControl M i → NodeControl M i}
    {η_i κ_i : ℝ → ℝ}
    {Ubar_i : ℝ → Set (NodeControl M i)}
    {Ubar_nb : ℝ → ∀ j : inNeighbors net.graph i, Set (NodeControl M j.1)}
    (u_nom : OneHopState net.graph N i → NodeControl M i)
    {δ L_η L_κ : ℝ} (hδ : 0 < δ)
    (hη_lin : ∀ r ∈ Ioo (-δ) 0, η_i r ≤ L_η * (-r))
    (hκ_lin : ∀ r ∈ Ioo (-δ) 0, κ_i r ≤ L_κ * (-r))
    (hh_diff : ∀ s, 0 ≤ s → DifferentiableAt ℝ h_i (x s i))
    (hLf_diff : ∀ s, 0 ≤ s →
      DifferentiableAt ℝ (nodeLfH net i h_i) (oneHopProj net.graph N i (x s)))
    (hLg_diff : ∀ s, 0 ≤ s → DifferentiableAt ℝ (nodeLgH net i h_i) (x s i))
    (hη_diff : Differentiable ℝ η_i)
    (hU_sub : ∀ s, 0 ≤ s → Ubar_i s ⊆ net.controlSet i)
    (hU_closed : ∀ s, 0 ≤ s → IsClosed (Ubar_i s))
    (hU_convex : ∀ s, 0 ≤ s → Convex ℝ (Ubar_i s))
    (hviable : ∀ s, 0 ≤ s →
      IsCollabViableForNode net i h_i d_i η_i κ_i (twoHopProj net.graph N i (x s))
        (Ubar_i s) (Ubar_nb s))
    (hu_eq : ∀ s, 0 ≤ s →
      u s i = decentralizedSafeControl net i h_i η_i (Ubar_i s) u_nom
        (oneHopProj net.graph N i (x s)))
    (hnb_mem : ∀ s, 0 ≤ s → ∀ j : inNeighbors net.graph i, u s j.1 ∈ Ubar_nb s j)
    (hu_dyn : ODE.IsGlobalForwardODESol d_i (net.controlSet i) (u 0 i) (fun s ↦ u s i))
    (hinit0 : 0 ≤ h_i (x 0 i))
    (hinit_feas : (decentralizedSafeSet net i h_i η_i (Ubar_i 0)
      (oneHopProj net.graph N i (x 0))).Nonempty) :
    ∀ t, 0 ≤ t →
      (decentralizedSafeSet net i h_i η_i (Ubar_i t) (oneHopProj net.graph N i (x t))).Nonempty ∧
      IsDecentralizedSafeControl net i h_i η_i (Ubar_i t) u_nom
        (oneHopProj net.graph N i (x t)) (u t i) ∧
      0 ≤ ccbfPsi1 net i h_i η_i (oneHopProj net.graph N i (x t)) (u t i) ∧
      0 ≤ h_i (x t i) ∧
      oneHopProj net.graph N i (x t) ∈
        ccbfSet1 net i h_i ∩ ccbfSet2 net i h_i η_i (net.controlSet i) := by
  have hu_in_Ubar : ∀ s, 0 ≤ s → u s i ∈ Ubar_i s := fun s hs ↦ by
    rw [hu_eq s hs]
    exact decentralizedSafeControl_mem_of_nonempty net i h_i η_i (hviable s hs).1 u_nom _
  have hu0_filt : IsDecentralizedSafeControl net i h_i η_i (Ubar_i 0) u_nom
      (oneHopProj net.graph N i (x 0)) (u 0 i) := by
    rw [hu_eq 0 le_rfl]
    exact isDecentralizedSafeControl_decentralizedSafeControl net i h_i η_i
      (hU_closed 0 le_rfl) (hU_convex 0 le_rfl) u_nom _ hinit_feas
  have hccbf := ccbf_forward_invariant_along hx i hδ hη_lin hκ_lin hh_diff hLf_diff hLg_diff
    hη_diff (fun s hs ↦ hU_sub s hs (hu_in_Ubar s hs)) hu_dyn
    (fun s hs ↦ (hviable s hs).2.2 (u s i) (hu_in_Ubar s hs)
      (inNeighborControlProj net.graph M i (u s)) fun j ↦ by
        simpa [inNeighborControlProj_apply] using hnb_mem s hs j)
    hinit0 hu0_filt.1.2
  intro t ht
  obtain ⟨hpsi1, hh, hset⟩ := hccbf t ht
  have hne_t : (decentralizedSafeSet net i h_i η_i (Ubar_i t)
      (oneHopProj net.graph N i (x t))).Nonempty := ⟨u t i, hu_in_Ubar t ht, hpsi1⟩
  have hfilt_t : IsDecentralizedSafeControl net i h_i η_i (Ubar_i t) u_nom
      (oneHopProj net.graph N i (x t)) (u t i) := by
    rw [hu_eq t ht]
    exact isDecentralizedSafeControl_decentralizedSafeControl net i h_i η_i
      (hU_closed t ht) (hU_convex t ht) u_nom _ hne_t
  exact ⟨hne_t, hfilt_t, hpsi1, hh, hset⟩

/-- **Forward invariance under decentralized collaborative safety filtering**: for $C^1$ node drift
`net.drift i` and actuation `net.actuation i`, $C^2$ barrier `h_i`, differentiable
class-$\mathcal{K}$ gain `η_i`, locally Lipschitz class-$\mathcal{K}$ gain `κ_i`, closed convex
constrained sets `Ubar_i s ⊆ net.controlSet i`, collaborative viability `IsCollabViableForNode` on
`(Ubar_i s) × ∏_j (Ubar_nb s j)`, closed-loop filter selection
`u s i = decentralizedSafeControl ...`, neighbor inputs in `Ubar_nb s`, ODE input dynamics, initial
safety `0 ≤ h_i (x 0 i)`, and initial filter feasibility
`(decentralizedSafeSet ... (Ubar_i 0) (oneHopProj ... (x 0))).Nonempty` at `t = 0` only, the
decentralized filter remains feasible and optimal (`IsDecentralizedSafeControl`) and the trajectory
stays inside $\mathcal{C}_i^1 \cap \mathcal{C}_i^2$ for all `t ≥ 0`. -/
theorem decentralized_collab_forward_invariant
    {net : ControlAffineNetwork n N M} {x : ℝ → NetState N} {u : ℝ → NetControl M}
    (hx : IsNetworkTrajectoryOn net (Ici 0) x u) (i : Fin n)
    {h_i : NodeState N i → ℝ} {d_i : NodeControl M i → NodeControl M i}
    {η_i κ_i : ℝ → ℝ}
    {Ubar_i : ℝ → Set (NodeControl M i)}
    {Ubar_nb : ℝ → ∀ j : inNeighbors net.graph i, Set (NodeControl M j.1)}
    (u_nom : OneHopState net.graph N i → NodeControl M i)
    (hf_reg : ContDiff ℝ 1 (net.drift i))
    (hg_reg : ContDiff ℝ 1 (net.actuation i))
    (hh_reg : ContDiff ℝ 2 h_i)
    (hη_classK : ODE.IsClassK η_i)
    (hη_diff : Differentiable ℝ η_i)
    (hκ_classK : ODE.IsClassK κ_i)
    (hκ_lip : LocallyLipschitz κ_i)
    (hU_sub : ∀ s, 0 ≤ s → Ubar_i s ⊆ net.controlSet i)
    (hU_closed : ∀ s, 0 ≤ s → IsClosed (Ubar_i s))
    (hU_convex : ∀ s, 0 ≤ s → Convex ℝ (Ubar_i s))
    (hviable : ∀ s, 0 ≤ s →
      IsCollabViableForNode net i h_i d_i η_i κ_i (twoHopProj net.graph N i (x s))
        (Ubar_i s) (Ubar_nb s))
    (hu_eq : ∀ s, 0 ≤ s →
      u s i = decentralizedSafeControl net i h_i η_i (Ubar_i s) u_nom
        (oneHopProj net.graph N i (x s)))
    (hnb_mem : ∀ s, 0 ≤ s → ∀ j : inNeighbors net.graph i, u s j.1 ∈ Ubar_nb s j)
    (hu_dyn : ODE.IsGlobalForwardODESol d_i (net.controlSet i) (u 0 i) (fun s ↦ u s i))
    (hinit0 : 0 ≤ h_i (x 0 i))
    (hinit_feas : (decentralizedSafeSet net i h_i η_i (Ubar_i 0)
      (oneHopProj net.graph N i (x 0))).Nonempty) :
    ∀ t, 0 ≤ t →
      (decentralizedSafeSet net i h_i η_i (Ubar_i t) (oneHopProj net.graph N i (x t))).Nonempty ∧
      IsDecentralizedSafeControl net i h_i η_i (Ubar_i t) u_nom
        (oneHopProj net.graph N i (x t)) (u t i) ∧
      0 ≤ ccbfPsi1 net i h_i η_i (oneHopProj net.graph N i (x t)) (u t i) ∧
      0 ≤ h_i (x t i) ∧
      oneHopProj net.graph N i (x t) ∈
        ccbfSet1 net i h_i ∩ ccbfSet2 net i h_i η_i (net.controlSet i) := by
  have hu_in_Ubar : ∀ s, 0 ≤ s → u s i ∈ Ubar_i s := fun s hs ↦ by
    rw [hu_eq s hs]
    exact decentralizedSafeControl_mem_of_nonempty net i h_i η_i (hviable s hs).1 u_nom _
  have hu0_filt : IsDecentralizedSafeControl net i h_i η_i (Ubar_i 0) u_nom
      (oneHopProj net.graph N i (x 0)) (u 0 i) := by
    rw [hu_eq 0 le_rfl]
    exact isDecentralizedSafeControl_decentralizedSafeControl net i h_i η_i
      (hU_closed 0 le_rfl) (hU_convex 0 le_rfl) u_nom _ hinit_feas
  have hccbf := ccbf_forward_invariant hx i hf_reg hg_reg hh_reg hη_classK hη_diff hκ_classK
    hκ_lip (fun s hs ↦ hU_sub s hs (hu_in_Ubar s hs)) hu_dyn
    (fun s hs ↦ (hviable s hs).2.2 (u s i) (hu_in_Ubar s hs)
      (inNeighborControlProj net.graph M i (u s)) fun j ↦ by
        simpa [inNeighborControlProj_apply] using hnb_mem s hs j)
    hinit0 hu0_filt.1.2
  intro t ht
  obtain ⟨hpsi1, hh, hset⟩ := hccbf t ht
  have hne_t : (decentralizedSafeSet net i h_i η_i (Ubar_i t)
      (oneHopProj net.graph N i (x t))).Nonempty := ⟨u t i, hu_in_Ubar t ht, hpsi1⟩
  have hfilt_t : IsDecentralizedSafeControl net i h_i η_i (Ubar_i t) u_nom
      (oneHopProj net.graph N i (x t)) (u t i) := by
    rw [hu_eq t ht]
    exact isDecentralizedSafeControl_decentralizedSafeControl net i h_i η_i
      (hU_closed t ht) (hU_convex t ht) u_nom _ hne_t
  exact ⟨hne_t, hfilt_t, hpsi1, hh, hset⟩

end DecentralizedSafetyFilter

end Papers.arxiv_2310_03289
