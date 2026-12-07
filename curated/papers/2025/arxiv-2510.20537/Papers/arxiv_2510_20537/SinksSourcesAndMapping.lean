module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Path-Based Conditions for the Identifiability of Non-additive Nonlinear Networks with Full
   Measurements", arXiv:2510.20537, https://arxiv.org/abs/2510.20537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2510_20537.Model

import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.Linarith

/-!
# Sources, Sinks, and Surjective-Differential Open Mapping (`arXiv:2510.20537`, Section 4.1)

This module formalizes Section 4.1 Lemma 1 and Lemma 2 under standard Lean axioms:

- `source_unexcited_not_identifiable`,
  `source_unexcited_not_identifiable_of_validEdgeDependence`,
  `source_unexcited_not_identifiable_of_weaklyConnected`, and
  `source_unexcited_not_identifiable_of_weaklyConnected_validEdgeDependence`: an unexcited source
  node renders every out-neighbor's node function non-identifiable in $\mathcal{F}^A$ (even under
  Assumption 1), and in a weakly connected DAG with at least two vertices any unexcited source has
  an out-neighbor rendering both the node and network unidentifiable.
- `sink_excitation_unnecessary` and `isIdentifiableNetworkAt_sdiff_sink_iff`: exciting a sink node
  does not change `measuredFunctionSet` or network identifiability.
- `source_measurement_unnecessary`, `measuredFunctionSet_eq_iff_ne_source`, and
  `measuredFunctionSet_eq_iff_ne_source_of_eq`: a source node's measured function is constant, so
  under known/matching source dynamics full-measurement agreement reduces to non-source nodes.
- `range_contains_nhds_of_surjective_fderiv`: Lemma 2 (Theorem 2.35 of Laczkovich–Sós), showing
  that a $C^1$ map with surjective Fréchet derivative at an interior point maps any superset
  containing that interior point to a neighborhood of the image.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2510_20537

section Lemma1And2

variable {V : Type*}

private def sourcePerturbDynamics {V : Type*} [DecidableEq V] {G : Digraph V}
    {d : DelayConfig G} (Φ : NodeDynamics G d) {s j : V} (hs : G.IsSource s) (hsj : G.Adj s j)
    (a : ℝ) : NodeDynamics G d :=
  fun v x ↦
    if hv : v = j then
      Φ v x + a * (x (hv ▸ (⟨⟨s, hsj⟩, ⟨0, Nat.succ_pos _⟩⟩ : NodeInputIdx G d j)) -
        Φ s fun idx ↦ False.elim (hs idx.1.1 idx.1.2))
    else Φ v x

private theorem source_unexcited_perturbed [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G}
    {Ne : Set V} [DecidablePred (· ∈ Ne)]
    {s j : V} (hs : G.IsSource s) (hsNe : s ∉ Ne) (hsj : G.Adj s j)
    {Φ : NodeDynamics G d} (hΦ : IsAnalyticNodeDynamics Φ)
    (a : ℝ) (ha : a ≠ 0) :
    let idx0 : NodeInputIdx G d j := ⟨⟨s, hsj⟩, ⟨0, Nat.succ_pos _⟩⟩
    let Φ' := sourcePerturbDynamics Φ hs hsj a
    IsAnalyticNodeDynamics Φ' ∧
      measuredFunctionSet hG Φ Ne = measuredFunctionSet hG Φ' Ne ∧
      Φ j ≠ Φ' j ∧
      (∀ v ≠ j, Φ' v = Φ v) ∧
      (∀ (x : NodeInputSpace G d j) (idx : NodeInputIdx G d j),
        fderiv ℝ (Φ' j) x (Pi.single idx 1) =
          fderiv ℝ (Φ j) x (Pi.single idx 1) + if idx = idx0 then a else 0) := by
  classical
  intro idx0 Φ'
  let c : ℝ := Φ s (fun idx ↦ False.elim (hs idx.1.1 idx.1.2))
  have hΦ'_an : IsAnalyticNodeDynamics Φ' := by
    intro v x _
    by_cases hv : v = j
    · subst hv
      have hfun : Φ' v = fun y ↦ Φ v y + a * (y idx0 - c) := by
        funext y
        simp [Φ', sourcePerturbDynamics, idx0, c]
      rw [hfun]
      exact (hΦ v x (Set.mem_univ _)).add
        (analyticAt_const.mul
          (((ContinuousLinearMap.proj (R := ℝ) idx0).analyticAt x).sub analyticAt_const))
    · have hfun : Φ' v = Φ v := by
        funext y
        simp [Φ', sourcePerturbDynamics, hv]
      rw [hfun]
      exact hΦ v x (Set.mem_univ _)
  have hs_out : ∀ (u : ExcitationSignal V) (k : ℤ),
      nodeOutput hG Φ (restrictExcitation Ne u) s k = c := by
    intro u k
    rw [nodeOutput_of_isSource hG Φ _ hs k]
    simp [restrictExcitation_of_notMem u hsNe, c]
  have hout_eq : ∀ (u : ExcitationSignal V) (v : V) (k : ℤ),
      nodeOutput hG Φ (restrictExcitation Ne u) v k =
        nodeOutput hG Φ' (restrictExcitation Ne u) v k := by
    intro u v
    induction v using (wf_adj_of_isAcyclic hG).induction with
    | h v ih =>
      intro k
      rw [nodeOutput_eq, nodeOutput_eq]
      congr 1
      have harg : (fun idx : NodeInputIdx G d v ↦
          nodeOutput hG Φ (restrictExcitation Ne u) idx.1.1 (k - idx.2.1)) =
          (fun idx : NodeInputIdx G d v ↦
          nodeOutput hG Φ' (restrictExcitation Ne u) idx.1.1 (k - idx.2.1)) := by
        funext idx
        exact ih idx.1.1 idx.1.2 (k - idx.2.1)
      rw [← harg]
      by_cases hv : v = j
      · subst hv
        simp only [Φ', sourcePerturbDynamics, dite_true]
        rw [hs_out u (k - ((0 : ℕ) : ℤ)), sub_self, mul_zero, add_zero]
      · simp [Φ', sourcePerturbDynamics, hv]
  have hF_eq : measuredFunctionSet hG Φ Ne = measuredFunctionSet hG Φ' Ne := by
    funext v u k
    change measuredFunction hG Φ Ne v u k = measuredFunction hG Φ' Ne v u k
    have h1 := nodeOutput_restrictExcitation_eq hG Φ Ne v u k
    have h2 := nodeOutput_restrictExcitation_eq hG Φ' Ne v u k
    have h3 := hout_eq u v k
    linarith
  have hne : Φ j ≠ Φ' j := by
    intro heq
    have hval := congrFun heq (Pi.single idx0 (c + 1))
    simp only [Φ', sourcePerturbDynamics, dite_true, idx0, c, Pi.single_eq_same,
      add_sub_cancel_left, mul_one] at hval
    exact ha (by linarith)
  have hne_v : ∀ v ≠ j, Φ' v = Φ v := by
    intro v hv
    funext y
    simp [Φ', sourcePerturbDynamics, hv]
  have hfderiv_j : ∀ (x : NodeInputSpace G d j) (idx : NodeInputIdx G d j),
      fderiv ℝ (Φ' j) x (Pi.single idx 1) =
        fderiv ℝ (Φ j) x (Pi.single idx 1) + if idx = idx0 then a else 0 := by
    intro x idx
    have hfun : Φ' j = fun y ↦ Φ j y + a * (y idx0 - c) := by
      funext y
      simp [Φ', sourcePerturbDynamics, idx0, c]
    have hdiff_Φ : HasFDerivAt (Φ j) (fderiv ℝ (Φ j) x) x :=
      (hΦ j x (Set.mem_univ _)).differentiableAt.hasFDerivAt
    let proj : NodeInputSpace G d j →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) idx0
    have hdiff_sub : HasFDerivAt (fun y : NodeInputSpace G d j ↦ y idx0 - c) (proj - 0) x :=
      proj.hasFDerivAt.fun_sub (hasFDerivAt_const c x)
    rw [sub_zero] at hdiff_sub
    have hdiff_lin : HasFDerivAt (fun y : NodeInputSpace G d j ↦ a * (y idx0 - c)) (a • proj) x :=
      hdiff_sub.const_mul a
    have hdiff := hdiff_Φ.fun_add hdiff_lin
    rw [hfun, hdiff.fderiv]
    simp only [add_apply, smul_apply, proj,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    by_cases hidx : idx = idx0
    · subst hidx
      simp [Pi.single_eq_same]
    · simp [hidx]
  exact ⟨hΦ'_an, hF_eq, hne, hne_v, hfderiv_j⟩

/-- **Lemma 1, Part 1:**
If a source node `s` is not excited (`s ∉ Ne`), then for any out-neighbor `j` of `s`
(`G.Adj s j`), the node function `Φ_j` is NOT identifiable in $\mathcal{F}^A$ (for every analytic
`Φ`, there exists a distinct analytic `Φ'` with the exact same measured functions `F(N^e)`). -/
theorem source_unexcited_not_identifiable [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G}
    {Ne : Set V} [DecidablePred (· ∈ Ne)]
    {s j : V} (hs : G.IsSource s) (hsNe : s ∉ Ne) (hsj : G.Adj s j)
    {Φ : NodeDynamics G d} (hΦ : IsAnalyticNodeDynamics Φ) :
    ¬ IsIdentifiableNodeAt hG {Ψ | IsAnalyticNodeDynamics Ψ} Ne j Φ := by
  classical
  intro hident
  obtain ⟨hΦ'_an, hF_eq, hne, _, _⟩ :=
    source_unexcited_perturbed hG hs hsNe hsj hΦ 1 one_ne_zero
  exact hne (hident _ hΦ'_an hF_eq)

/-- **Lemma 1, Part 1 (`\label{lemma:sinks_sources}`, preserving Assumption 1):**
If a source node `s` is not excited (`s ∉ Ne`), then for any out-neighbor `j` of `s`
(`G.Adj s j`), any analytic dynamics `Φ` satisfying Assumption 1 (`IsValidEdgeDependence Φ`) is
still NOT identifiable even when competitors `Φ'` are restricted to `{Ψ | IsAnalyticNodeDynamics Ψ
∧ IsValidEdgeDependence Ψ}`. -/
theorem source_unexcited_not_identifiable_of_validEdgeDependence [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G}
    {Ne : Set V} [DecidablePred (· ∈ Ne)]
    {s j : V} (hs : G.IsSource s) (hsNe : s ∉ Ne) (hsj : G.Adj s j)
    {Φ : NodeDynamics G d} (hΦ : IsAnalyticNodeDynamics Φ)
    (hΦ_dep : IsValidEdgeDependence Φ) :
    ¬ IsIdentifiableNodeAt hG
        {Ψ | IsAnalyticNodeDynamics Ψ ∧ IsValidEdgeDependence Ψ} Ne j Φ := by
  intro hident
  obtain ⟨p₀, x₀, hp₀⟩ := hΦ_dep j s hsj
  let idx_p₀ : NodeInputIdx G d j := ⟨⟨s, hsj⟩, p₀⟩
  let a : ℝ := if fderiv ℝ (Φ j) x₀ (Pi.single idx_p₀ 1) + 1 = 0 then 2 else 1
  have ha : a ≠ 0 := by
    dsimp [a]
    split_ifs <;> norm_num
  let Φ' : NodeDynamics G d := sourcePerturbDynamics Φ hs hsj a
  obtain ⟨hΦ'_an, hF_eq, hne, hne_v, hfderiv_j⟩ :=
    source_unexcited_perturbed hG hs hsNe hsj hΦ a ha
  have hΦ'_dep : IsValidEdgeDependence Φ' := by
    intro v w hwv
    by_cases hv : v = j
    · subst hv
      by_cases hw : w = s
      · subst hw
        refine ⟨p₀, x₀, ?_⟩
        change fderiv ℝ (sourcePerturbDynamics Φ hs hsj a v) x₀
            (Pi.single ⟨⟨w, hwv⟩, p₀⟩ 1) ≠ 0
        have hidx_eq : (⟨⟨w, hwv⟩, p₀⟩ : NodeInputIdx G d v) = idx_p₀ := rfl
        rw [hfderiv_j x₀ ⟨⟨w, hwv⟩, p₀⟩, hidx_eq]
        by_cases hp : p₀ = ⟨0, Nat.succ_pos _⟩
        · have heq : idx_p₀ = ⟨⟨w, hsj⟩, ⟨0, Nat.succ_pos _⟩⟩ := by
            dsimp [idx_p₀]; subst hp; rfl
          rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]
          dsimp [a]
          split_ifs with hzero
          · exact fun h ↦ by linarith
          · exact hzero
        · have hne_idx : idx_p₀ ≠ ⟨⟨w, hsj⟩, ⟨0, Nat.succ_pos _⟩⟩ := fun h ↦
            hp (eq_of_heq (Sigma.ext_iff.mp h).2)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_idx, add_zero]
          exact hp₀
      · obtain ⟨p, x, hpx⟩ := hΦ_dep v w hwv
        have hidx_ne : (⟨⟨w, hwv⟩, p⟩ : NodeInputIdx G d v) ≠
            ⟨⟨s, hsj⟩, ⟨0, Nat.succ_pos _⟩⟩ := fun h ↦
          hw (congrArg (fun idx : NodeInputIdx G d v ↦ idx.1.1) h)
        refine ⟨p, x, ?_⟩
        change fderiv ℝ (sourcePerturbDynamics Φ hs hsj a v) x (Pi.single ⟨⟨w, hwv⟩, p⟩ 1) ≠ 0
        rw [hfderiv_j x ⟨⟨w, hwv⟩, p⟩, ite_eq_right_iff.mpr fun h ↦ absurd h hidx_ne, add_zero]
        exact hpx
    · obtain ⟨p, x, hpx⟩ := hΦ_dep v w hwv
      refine ⟨p, x, ?_⟩
      change fderiv ℝ (sourcePerturbDynamics Φ hs hsj a v) x (Pi.single ⟨⟨w, hwv⟩, p⟩ 1) ≠ 0
      rw [hne_v v hv]
      exact hpx
  exact hne (hident Φ' ⟨hΦ'_an, hΦ'_dep⟩ hF_eq)

/-- Out-neighbor extraction for a source in a weakly connected graph with at least two vertices:
every source `s` admits an out-neighbor `j` (`G.Adj s j`). -/
private theorem exists_adj_of_isSource_of_weaklyConnected [Fintype V] {G : Digraph V}
    (hconn : IsWeaklyConnected G) (hcard : 1 < Fintype.card V)
    {s : V} (hs : G.IsSource s) :
    ∃ j : V, G.Adj s j := by
  have hother : ∃ v : V, v ≠ s := by
    by_contra h
    push Not at h
    have hsub : Subsingleton V := ⟨fun x y ↦ (h x).trans (h y).symm⟩
    have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨v, hvs⟩ := hother
  obtain ⟨w⟩ := hconn.preconnected s v
  cases w with
  | nil => exact absurd rfl hvs
  | @cons _ j _ hadj _ =>
    rcases hadj.2 with h1 | h2
    · exact ⟨j, h1⟩
    · exact False.elim (hs j h2)

/-- **Lemma 1, Part 1 (`\label{lemma:sinks_sources}`, weakly connected form):**
In a weakly connected DAG `G` with `1 < Fintype.card V`, if a source node `s` is not excited
(`s ∉ Ne`), then `s` has an out-neighbor `j` (`G.Adj s j`) whose node function `Φ_j` is NOT
identifiable in $\mathcal{F}^A$ (and hence the network `Φ` is not identifiable). -/
theorem source_unexcited_not_identifiable_of_weaklyConnected [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (hconn : IsWeaklyConnected G)
    (hcard : 1 < Fintype.card V) {d : DelayConfig G}
    {Ne : Set V} [DecidablePred (· ∈ Ne)]
    {s : V} (hs : G.IsSource s) (hsNe : s ∉ Ne)
    {Φ : NodeDynamics G d} (hΦ : IsAnalyticNodeDynamics Φ) :
    ∃ j : V, G.Adj s j ∧
      ¬ IsIdentifiableNodeAt hG {Ψ | IsAnalyticNodeDynamics Ψ} Ne j Φ ∧
      ¬ IsIdentifiableNetworkAt hG {Ψ | IsAnalyticNodeDynamics Ψ} Ne Φ := by
  obtain ⟨j, hsj⟩ := exists_adj_of_isSource_of_weaklyConnected hconn hcard hs
  have hnode := source_unexcited_not_identifiable hG hs hsNe hsj hΦ
  exact ⟨j, hsj, hnode, fun hnet ↦ hnode ((isIdentifiableNetworkAt_iff_forall hG).mp hnet j)⟩

/-- **Lemma 1, Part 1 (`\label{lemma:sinks_sources}`, weakly connected form with Assumption 1):**
In a weakly connected DAG `G` with `1 < Fintype.card V`, if a source node `s` is not excited
(`s ∉ Ne`), then `s` has an out-neighbor `j` (`G.Adj s j`) whose node function `Φ_j` (and hence
the network `Φ`) is NOT identifiable within
`{Ψ | IsAnalyticNodeDynamics Ψ ∧ IsValidEdgeDependence Ψ}`
whenever `Φ` satisfies Assumption 1 (`IsValidEdgeDependence Φ`). -/
theorem source_unexcited_not_identifiable_of_weaklyConnected_validEdgeDependence
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (hconn : IsWeaklyConnected G) (hcard : 1 < Fintype.card V)
    {d : DelayConfig G} {Ne : Set V} [DecidablePred (· ∈ Ne)]
    {s : V} (hs : G.IsSource s) (hsNe : s ∉ Ne)
    {Φ : NodeDynamics G d} (hΦ : IsAnalyticNodeDynamics Φ)
    (hΦ_dep : IsValidEdgeDependence Φ) :
    ∃ j : V, G.Adj s j ∧
      ¬ IsIdentifiableNodeAt hG
          {Ψ | IsAnalyticNodeDynamics Ψ ∧ IsValidEdgeDependence Ψ} Ne j Φ ∧
      ¬ IsIdentifiableNetworkAt hG
          {Ψ | IsAnalyticNodeDynamics Ψ ∧ IsValidEdgeDependence Ψ} Ne Φ := by
  obtain ⟨j, hsj⟩ := exists_adj_of_isSource_of_weaklyConnected hconn hcard hs
  have hnode := source_unexcited_not_identifiable_of_validEdgeDependence hG hs hsNe hsj hΦ hΦ_dep
  exact ⟨j, hsj, hnode, fun hnet ↦ hnode ((isIdentifiableNetworkAt_iff_forall hG).mp hnet j)⟩

/-- **Lemma 1, Part 2:**
Excitation of a sink node `ℓ` (`∀ v, ¬ G.Adj ℓ v`) is never necessary for identifiability:
adding or removing `ℓ` from the excited set `Ne` leaves `measuredFunctionSet` unchanged
(so identifiability with `Ne ∪ {ℓ}` is equivalent to identifiability with `Ne \ {ℓ}`). -/
theorem sink_excitation_unnecessary [Finite V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G}
    {Ne : Set V} [DecidablePred (· ∈ Ne)]
    {ℓ : V} (hℓ : G.IsSink ℓ)
    [DecidablePred (· ∈ Ne \ {ℓ})]
    (Φ : NodeDynamics G d) :
    measuredFunctionSet hG Φ Ne = measuredFunctionSet hG Φ (Ne \ {ℓ}) := by
  have hout : ∀ (u : ExcitationSignal V) (v : V), v ≠ ℓ → ∀ (k : ℤ),
      nodeOutput hG Φ (restrictExcitation Ne u) v k =
        nodeOutput hG Φ (restrictExcitation (Ne \ {ℓ}) u) v k := by
    intro u v
    induction v using (wf_adj_of_isAcyclic hG).induction with
    | h v ih =>
      intro hv k
      rw [nodeOutput_eq, nodeOutput_eq]
      have hu : restrictExcitation Ne u v (k - 1) =
          restrictExcitation (Ne \ {ℓ}) u v (k - 1) := by
        simp [restrictExcitation_apply, hv]
      rw [hu]
      congr 1
      congr 1
      funext idx
      have hne : idx.1.1 ≠ ℓ := fun h ↦ hℓ v (h ▸ idx.1.2)
      exact ih idx.1.1 idx.1.2 hne (k - idx.2.1)
  funext v u k
  simp only [measuredFunctionSet_apply, measuredFunction_def]
  congr 1
  funext idx
  have hne : idx.1.1 ≠ ℓ := fun h ↦ hℓ v (h ▸ idx.1.2)
  exact hout u idx.1.1 hne (k - idx.2.1)

/-- Corollary of Lemma 1, Part 2: identifiability of a network with sink `ℓ` excited is
equivalent to identifiability with sink `ℓ` unexcited. -/
theorem isIdentifiableNetworkAt_sdiff_sink_iff [Finite V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G}
    (C : Set (NodeDynamics G d)) {Ne : Set V} [DecidablePred (· ∈ Ne)]
    {ℓ : V} (hℓ : G.IsSink ℓ) [DecidablePred (· ∈ Ne \ {ℓ})]
    (Φ : NodeDynamics G d) :
    IsIdentifiableNetworkAt hG C Ne Φ ↔ IsIdentifiableNetworkAt hG C (Ne \ {ℓ}) Φ := by
  rw [isIdentifiableNetworkAt_def, isIdentifiableNetworkAt_def]
  constructor <;> intro h Φ' hΦ' hF
  · apply h Φ' hΦ'
    rw [sink_excitation_unnecessary hG hℓ Φ, sink_excitation_unnecessary hG hℓ Φ']
    exact hF
  · apply h Φ' hΦ'
    rw [← sink_excitation_unnecessary hG hℓ Φ, ← sink_excitation_unnecessary hG hℓ Φ']
    exact hF

/-- **Lemma 1, Part 3:**
For a source node `s` (`G.IsSource s`), its measured function `F_s(u)(k)` is a constant
`Φ s emptyIn` completely independent of the excitation signal `u`, the time `k`, and the dynamics
of all other nodes; when `Φ s = 0` (`y_s^k = u_s^{k-1}` as in the proof of Lemma 1), `F_s = 0` and
measuring only non-source nodes gives the exact same identifiability constraints on `{i | i ≠ s}`
as full measurement. -/
theorem source_measurement_unnecessary [Finite V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G}
    {Ne : Set V} [DecidablePred (· ∈ Ne)]
    {s : V} (hs : G.IsSource s) (Φ : NodeDynamics G d)
    (u : ExcitationSignal V) (k : ℤ) :
    measuredFunction hG Φ Ne s u k =
      Φ s (fun idx ↦ False.elim (hs idx.1.1 idx.1.2)) := by
  rw [measuredFunction_def]
  congr 1
  funext idx
  exact False.elim (hs idx.1.1 idx.1.2)

/-- Corollary of Lemma 1, Part 3: when source `s` has known zero dynamics (`Φ s = 0` on the class
`C`), full-measurement agreement `F(N^e) = F'(N^e)` is equivalent to measurement agreement on
`V \ {s}` alone (`∀ v ≠ s, F_v = F'_v`). -/
theorem measuredFunctionSet_eq_iff_ne_source [Finite V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G}
    {Ne : Set V} [DecidablePred (· ∈ Ne)]
    {s : V} (hs : G.IsSource s) {Φ Φ' : NodeDynamics G d}
    (hΦs : Φ s (fun idx ↦ False.elim (hs idx.1.1 idx.1.2)) = 0)
    (hΦ's : Φ' s (fun idx ↦ False.elim (hs idx.1.1 idx.1.2)) = 0) :
    measuredFunctionSet hG Φ Ne = measuredFunctionSet hG Φ' Ne ↔
      ∀ v ≠ s, measuredFunction hG Φ Ne v = measuredFunction hG Φ' Ne v := by
  constructor
  · intro h v _
    exact congrFun h v
  · intro h
    funext v u k
    by_cases hv : v = s
    · subst hv
      change measuredFunction hG Φ Ne v u k = measuredFunction hG Φ' Ne v u k
      rw [source_measurement_unnecessary hG hs Φ u k,
        source_measurement_unnecessary hG hs Φ' u k, hΦs, hΦ's]
    · exact congrFun (congrFun (h v hv) u) k

/-- Generalization of `measuredFunctionSet_eq_iff_ne_source`: when source `s` has equal
constant values `Φ s emptyIn = Φ' s emptyIn`, full-measurement agreement `F(N^e) = F'(N^e)` is
equivalent to measurement agreement on `V \ {s}` alone (`∀ v ≠ s, F_v = F'_v`). -/
theorem measuredFunctionSet_eq_iff_ne_source_of_eq [Finite V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G}
    {Ne : Set V} [DecidablePred (· ∈ Ne)]
    {s : V} (hs : G.IsSource s) {Φ Φ' : NodeDynamics G d}
    (hΦs : Φ s (fun idx ↦ False.elim (hs idx.1.1 idx.1.2)) =
      Φ' s (fun idx ↦ False.elim (hs idx.1.1 idx.1.2))) :
    measuredFunctionSet hG Φ Ne = measuredFunctionSet hG Φ' Ne ↔
      ∀ v ≠ s, measuredFunction hG Φ Ne v = measuredFunction hG Φ' Ne v := by
  constructor
  · intro h v _
    exact congrFun h v
  · intro h
    funext v u k
    by_cases hv : v = s
    · subst hv
      change measuredFunction hG Φ Ne v u k = measuredFunction hG Φ' Ne v u k
      rw [source_measurement_unnecessary hG hs Φ u k,
        source_measurement_unnecessary hG hs Φ' u k, hΦs]
    · exact congrFun (congrFun (h v hv) u) k

/-- **Lemma 2 (`\label{lemma:mapping}`, Theorem 2.35 of Laczkovich–Sós):**
Let $H \subseteq \mathbb{R}^p$ and $f : \mathbb{R}^p \to \mathbb{R}^q$. If $f$ is continuously
differentiable ($C^1$) at $a \in \mathrm{int}\,H$ and the derivative $f'(a) : \mathbb{R}^p \to
\mathbb{R}^q$ is surjective, then $f(H)$ contains a neighborhood of $f(a)$. -/
theorem range_contains_nhds_of_surjective_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {H : Set E} {f : E → F} {a : E}
    (ha : a ∈ interior H)
    (hf : ContDiffAt ℝ 1 f a)
    (hsurj : Function.Surjective (fderiv ℝ f a)) :
    f '' H ∈ 𝓝 (f a) := by
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f a) a :=
    hf.hasStrictFDerivAt_fderiv (by simp)
  have hrange : (fderiv ℝ f a).range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hmap : Filter.map f (𝓝 a) = 𝓝 (f a) := hstrict.map_nhds_eq_of_surj hrange
  have hH_nhds : H ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp ha
  rw [← hmap]
  exact Filter.image_mem_map hH_nhds

end Lemma1And2

end Papers.arxiv_2510_20537
