module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alkida Balliu, Janne H. Korhonen, Fabian
   Kuhn, Henrik Lievonen, Dennis Olivetti, Shreyas Pai, Ami Paz, Joel Rybicki, Stefan Schmid,
   Jan Studený, Jukka Suomela, Jara Uitto, "Sinkless Orientation Made Simple", arXiv:2108.02655,
   https://arxiv.org/abs/2108.02655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2108_02655.Clustering
public import Papers.arxiv_2108_02655.Defs
public import Papers.arxiv_2108_02655.InterCluster
public import Papers.arxiv_2108_02655.SlocalComposition

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2108_02655.GlobalOrient

/-!
# $O(\log \log n)$ Upper Bound for Sinkless Orientation in SLOCAL (Section 3.2, Theorem 2)

This module completes the formalization of Section 3.2 (`main.tex:318-372`) and Theorem 2
(``, `main.tex:126-128`) of Alkida Balliu et al., *Sinkless Orientation
Made Simple* (`arXiv:2108.02655`).

Step 3 (`intraClusterStep`, locality `4T + 1`) orients intra-cluster edges consistently across
every cluster `C_c` without creating sinks of degree `≥ 3`:
1. If `C_c` has an outgoing inter-cluster edge (in particular, for every high-degree cluster by
   Step 2), orient `G[C_c]` toward the minimum-ID vertex with an outgoing inter-cluster edge.
2. Otherwise, if `C_c` contains a vertex of global degree `≤ 2`, orient `G[C_c]` toward the
   minimum-ID such vertex.
3. Otherwise, `C_c` is a low-degree cluster with minimum degree `≥ 3`, so by Lemma 4
   (`low_degree_cluster_cycle_or_degree_le_two`) `G[C_c]` contains a cycle; orient that cycle
   consistently and all remaining edges of `G[C_c]` toward it.

Composing Steps 1a, 1b, 2, and 3 via Lemma 5 (`slocalCompose`) produces a single-step
deterministic `SLOCAL` algorithm `sinklessSlocalAlgorithm` of locality
`22 * clusterParam n + 6 = O(log log n)`.

## Main definitions

- `Papers.arxiv_2108_02655.intraClusterStep`: Step 3 (`SLOCAL` locality `4 * clusterParam n + 1`).
- `Papers.arxiv_2108_02655.sinklessSlocalAlgorithm`: complete single-step `SLOCAL` algorithm
  solving sinkless orientation with locality `22 * clusterParam n + 6`.

## Main results

- `Papers.arxiv_2108_02655.intraClusterStep_valid`: correctness of Step 3 given any valid
  clustering and valid inter-cluster orientation.
- `Papers.arxiv_2108_02655.sinklessSlocalAlgorithm_solves`: `sinklessSlocalAlgorithm` solves
  sinkless orientation on all finite graphs under every adversarial processing order.
- `Papers.arxiv_2108_02655.slocal_upper_bound_explicit`: explicit bound
  `sinklessSlocalAlgorithm.locality n ≤ 144 * Real.log (Real.log n)` for all `n ≥ 16`.
- `Papers.arxiv_2108_02655.slocal_upper_bound`: **Theorem 2** (``,
  `main.tex:126-128, 368-372`), $O(\log \log n)$ upper bound in deterministic `SLOCAL`.
-/

public section

namespace Papers.arxiv_2108_02655

open SimpleGraph

/-! ### Step 3: Intra-cluster orientation (`locality = 4T + 1`) -/

/-- Induced simple graph on a finite set of vertex IDs from an adjacency predicate. -/
private def clusterGraph (C_ids : Finset ℕ) (adjOnC : ℕ → ℕ → Prop) :
    SimpleGraph (C_ids : Set ℕ) where
  Adj a b := a.val ≠ b.val ∧ adjOnC a.val b.val ∧ adjOnC b.val a.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Canonical intra-cluster orientation determined purely by the cluster's ID set, induced
adjacency relation, global degrees, and set of vertices with outgoing inter-cluster edges. -/
private noncomputable def orientClusterData (C_ids : Finset ℕ) (adjOnC : ℕ → ℕ → Prop)
    (degG : ℕ → ℕ) (outVerts : Finset ℕ) (uId wId : ℕ) : EdgeDir := by
  classical
  let H := clusterGraph C_ids adjOnC
  exact
    if hu : uId ∈ C_ids then
      let outInC := outVerts.filter fun a => a ∈ C_ids
      if h1 : outInC.Nonempty then
        let r := outInC.min' h1
        have hr : r ∈ C_ids := (Finset.mem_filter.1 (Finset.min'_mem outInC h1)).2
        orientTowardRoot H Subtype.val ⟨r, hr⟩ ⟨uId, hu⟩ wId
      else
        let lowDeg := C_ids.filter fun a => degG a ≤ 2
        if h2 : lowDeg.Nonempty then
          let r := lowDeg.min' h2
          have hr : r ∈ C_ids := (Finset.mem_filter.1 (Finset.min'_mem lowDeg h2)).1
          orientTowardRoot H Subtype.val ⟨r, hr⟩ ⟨uId, hu⟩ wId
        else if h3 : ¬ H.IsAcyclic then
          let hex := SimpleGraph.not_isAcyclic_iff_exists_isCycle.1 h3
          orientTowardCycle H Subtype.val hex.choose_spec.choose ⟨uId, hu⟩ wId
        else
          if wId < uId then .out else .in
    else .in

/-- Step 3 (`SLOCAL` locality `4 * clusterParam n + 1`, pure `LOCAL`): combine the inter-cluster
orientation from Step 2 with the canonical intra-cluster orientation on each cluster. -/
noncomputable def intraClusterStep :
    SlocalAlgorithm (Unit × (ℕ × (ℕ → Option EdgeDir))) (ℕ → EdgeDir) (ℕ → EdgeDir) where
  locality n := 4 * clusterParam n + 1
  step view := by
    classical
    let uId := view.centerId
    let T := clusterParam view.graphOrder
    let cId := ((view.nodeInput uId).map fun p => p.2.1).getD uId
    let C_ids := view.ballIds.filter fun xId =>
      view.toGraph.edist uId xId ≤ (4 * T : ℕ) ∧
        ((view.nodeInput xId).map fun p => p.2.1) = some cId
    let adjOnC : ℕ → ℕ → Prop := fun a b => a ∈ C_ids ∧ b ∈ C_ids ∧ view.toGraph.Adj a b
    let degG : ℕ → ℕ := fun a =>
      if a ∈ C_ids then (view.ballIds.filter fun y => view.toGraph.Adj a y).card else 0
    let outVerts := C_ids.filter fun a =>
      ∃ y ∈ view.ballIds, view.toGraph.Adj a y ∧
        ((view.nodeInput y).map fun p => p.2.1) ≠ some cId ∧
        ((view.nodeInput a).bind fun p => p.2.2 y) = some .out
    exact fun wId =>
      if wId ∈ C_ids then
        orientClusterData C_ids adjOnC degG outVerts uId wId
      else
        ((view.nodeInput uId).bind fun p => p.2.2 wId).getD .in
  output o := o

theorem intraClusterStep_locality (n : ℕ) :
    intraClusterStep.locality n = 4 * clusterParam n + 1 := by
  simp [intraClusterStep]

/-- Correctness of Step 3: given any valid clustering and valid inter-cluster orientation,
`intraClusterStep` produces a valid sinkless orientation of `G`. -/
theorem intraClusterStep_valid {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (hid : Function.Injective id) {center : V → ℕ} {interDir : V → ℕ → Option EdgeDir}
    (hC : IsValidClustering G id (clusterParam (Fintype.card V)) center)
    (hInter : IsValidInterClusterOrient G id center interDir)
    (π : Fin (Fintype.card V) ≃ V) :
    IsLocalSinklessOrientation G id
      (intraClusterStep.run G id (fun v => ((), (center v, interDir v))) π) := by
  classical
  set T := clusterParam (Fintype.card V)
  set inp : V → Unit × (ℕ × (ℕ → Option EdgeDir)) := fun v => ((), (center v, interDir v))
  set out := intraClusterStep.run G id inp π
  -- Canonical cluster-level data depending ONLY on the cluster ID `cId`
  let C_V (cId : ℕ) : Finset V := Finset.univ.filter fun x => center x = cId
  let canonIds (cId : ℕ) : Finset ℕ := (C_V cId).image id
  let canonAdj (cId : ℕ) : ℕ → ℕ → Prop := fun a b =>
    ∃ x y : V, id x = a ∧ id y = b ∧ x ∈ C_V cId ∧ y ∈ C_V cId ∧ G.Adj x y
  let canonDeg (cId : ℕ) : ℕ → ℕ := fun a =>
    if h : ∃ x ∈ C_V cId, id x = a then G.degree h.choose else 0
  let canonOut (cId : ℕ) : Finset ℕ :=
    ((C_V cId).filter fun x =>
      ∃ y : V, G.Adj x y ∧ center y ≠ cId ∧ interDir x (id y) = some .out).image id
  have hout_eval : ∀ (u : V) (wId : ℕ),
      out u wId =
        if wId ∈ canonIds (center u) then
          orientClusterData (canonIds (center u)) (canonAdj (center u)) (canonDeg (center u))
            (canonOut (center u)) (id u) wId
        else
          (interDir u wId).getD .in := by
    intro u wId
    set mem := intraClusterStep.memAt G id inp π (π.symm u).val
    set view := mkSlocalView G id inp mem (4 * T + 1) u
    have hrun_u : out u = intraClusterStep.step view := by
      simp only [out, intraClusterStep.run_eq, intraClusterStep.finalState_eq,
        intraClusterStep_locality, T, view, mem]
      rfl
    have hord : view.graphOrder = Fintype.card V := mkSlocalView_graphOrder ..
    have hcid : view.centerId = id u := mkSlocalView_centerId ..
    have hc_u : ((view.nodeInput (id u)).map fun p => p.2.1).getD (id u) = center u := by
      rw [mkSlocalView_nodeInput_id hid inp mem _ (by simp)]
      simp [inp]
    have hids_eq :
        (view.ballIds.filter fun xId =>
          view.toGraph.edist (id u) xId ≤ (4 * T : ℕ) ∧
            ((view.nodeInput xId).map fun p => p.2.1) = some (center u)) =
          canonIds (center u) := by
      ext xId
      simp only [Finset.mem_filter, canonIds, C_V, Finset.mem_image, Finset.mem_univ, true_and,
        view, mkSlocalView_ballIds, mem_ballFinset]
      have hr : 0 + 4 * T ≤ 4 * T + 1 := by omega
      have hu0 : G.edist u u ≤ (0 : ℕ) := by simp
      rw [mkSlocalView_toGraph_edist_le_iff hid inp mem hr hu0 xId]
      constructor
      · rintro ⟨⟨x, hux, rfl⟩, ⟨x', hx', _⟩, hcx⟩
        rw [mkSlocalView_nodeInput_id hid inp mem _ hux] at hcx
        simp only [inp, Option.map_some, Option.some.injEq] at hcx
        exact ⟨x, hcx, rfl⟩
      · rintro ⟨x, hcx, rfl⟩
        have hux4 : G.edist u x ≤ (4 * T : ℕ) := hC.edist_le_four_mul hid hcx.symm
        have hux5 : G.edist u x ≤ (4 * T + 1 : ℕ) := hux4.trans (Nat.cast_le.mpr (by omega))
        refine ⟨⟨x, hux5, rfl⟩, ⟨x, rfl, hux4⟩, ?_⟩
        rw [mkSlocalView_nodeInput_id hid inp mem _ hux5]
        simp [inp, hcx]
    have hadj_eq :
        (fun a b => a ∈ canonIds (center u) ∧ b ∈ canonIds (center u) ∧ view.toGraph.Adj a b) =
          canonAdj (center u) := by
      funext a b
      apply propext
      simp only [canonIds, C_V, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        canonAdj]
      constructor
      · rintro ⟨⟨x, hcx, rfl⟩, ⟨y, hcy, rfl⟩, hadj⟩
        have hux : G.edist u x ≤ (4 * T + 1 : ℕ) :=
          (hC.edist_le_four_mul hid hcx.symm).trans (Nat.cast_le.mpr (by omega))
        have huy : G.edist u y ≤ (4 * T + 1 : ℕ) :=
          (hC.edist_le_four_mul hid hcy.symm).trans (Nat.cast_le.mpr (by omega))
        rw [mkSlocalView_toGraph_adj_id hid inp mem _ hux huy] at hadj
        exact ⟨x, y, rfl, rfl, hcx, hcy, hadj⟩
      · rintro ⟨x, y, rfl, rfl, hcx, hcy, hadj⟩
        have hux : G.edist u x ≤ (4 * T + 1 : ℕ) :=
          (hC.edist_le_four_mul hid hcx.symm).trans (Nat.cast_le.mpr (by omega))
        have huy : G.edist u y ≤ (4 * T + 1 : ℕ) :=
          (hC.edist_le_four_mul hid hcy.symm).trans (Nat.cast_le.mpr (by omega))
        exact ⟨⟨x, hcx, rfl⟩, ⟨y, hcy, rfl⟩,
          (mkSlocalView_toGraph_adj_id hid inp mem _ hux huy).2 hadj⟩
    have hdeg_eq :
        (fun a => if a ∈ canonIds (center u) then
            (view.ballIds.filter fun y => view.toGraph.Adj a y).card else 0) =
          canonDeg (center u) := by
      funext a
      by_cases ha : a ∈ canonIds (center u)
      · have hex : ∃ x ∈ C_V (center u), id x = a := by
          simpa [canonIds, Finset.mem_image] using ha
        simp only [ha, ↓reduceIte, canonDeg, hex, ↓reduceDIte]
        set x := hex.choose
        have hxC : center x = center u := (Finset.mem_filter.1 hex.choose_spec.1).2
        have hxa : id x = a := hex.choose_spec.2
        have hux4 : G.edist u x ≤ (4 * T : ℕ) := hC.edist_le_four_mul hid hxC.symm
        have hux5 : G.edist u x ≤ (4 * T + 1 : ℕ) := hux4.trans (Nat.cast_le.mpr (by omega))
        rw [← G.card_neighborFinset_eq_degree x, ← hxa]
        symm
        refine Finset.card_bij (fun y _ => id y) ?_ ?_ ?_
        · intro y hy
          have hxy : G.Adj x y := (G.mem_neighborFinset x y).1 hy
          have huy : G.edist u y ≤ (4 * T + 1 : ℕ) := by
            calc G.edist u y
                ≤ G.edist u x + G.edist x y := G.edist_triangle
              _ ≤ ((4 * T : ℕ) : ℕ∞) + 1 :=
                  add_le_add hux4 (by rw [G.edist_eq_one_iff_adj.2 hxy])
              _ = ((4 * T + 1 : ℕ) : ℕ∞) := by norm_cast
          refine Finset.mem_filter.2 ⟨?_,
            (mkSlocalView_toGraph_adj_id hid inp mem _ hux5 huy).2 hxy⟩
          rw [mkSlocalView_ballIds]
          exact Finset.mem_image_of_mem id (mem_ballFinset.2 huy)
        · intro y₁ _ y₂ _ h
          exact hid h
        · intro yId hyId
          obtain ⟨hy_ball, hadj⟩ := Finset.mem_filter.1 hyId
          rw [mkSlocalView_ballIds, Finset.mem_image] at hy_ball
          obtain ⟨y, hyb, rfl⟩ := hy_ball
          have hxy : G.Adj x y :=
            (mkSlocalView_toGraph_adj_id hid inp mem _ hux5 (mem_ballFinset.1 hyb)).1 hadj
          exact ⟨y, (G.mem_neighborFinset x y).2 hxy, rfl⟩
      · have hnex : ¬ ∃ x ∈ C_V (center u), id x = a := by
          simpa [canonIds, Finset.mem_image] using ha
        simp only [ha, ↓reduceIte, canonDeg, hnex, ↓reduceDIte]
    have hout_eq :
        ((canonIds (center u)).filter fun a =>
          ∃ y ∈ view.ballIds, view.toGraph.Adj a y ∧
            ((view.nodeInput y).map fun p => p.2.1) ≠ some (center u) ∧
            ((view.nodeInput a).bind fun p => p.2.2 y) = some .out) =
          canonOut (center u) := by
      ext a
      simp only [Finset.mem_filter, canonOut, canonIds, C_V, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨x, hcx, rfl⟩, yId, hy_ball, hadj, hcy, hout_xy⟩
        have hux4 : G.edist u x ≤ (4 * T : ℕ) := hC.edist_le_four_mul hid hcx.symm
        have hux5 : G.edist u x ≤ (4 * T + 1 : ℕ) := hux4.trans (Nat.cast_le.mpr (by omega))
        rw [mkSlocalView_ballIds, Finset.mem_image] at hy_ball
        obtain ⟨y, hyb, rfl⟩ := hy_ball
        have huy5 : G.edist u y ≤ (4 * T + 1 : ℕ) := mem_ballFinset.1 hyb
        rw [mkSlocalView_toGraph_adj_id hid inp mem _ hux5 huy5] at hadj
        rw [mkSlocalView_nodeInput_id hid inp mem _ huy5] at hcy
        rw [mkSlocalView_nodeInput_id hid inp mem _ hux5] at hout_xy
        simp only [inp, Option.map_some, ne_eq, Option.some.injEq, Option.bind_some] at hcy hout_xy
        exact ⟨x, ⟨hcx, y, hadj, hcy, hout_xy⟩, rfl⟩
      · rintro ⟨x, ⟨hcx, y, hadj, hcy, hout_xy⟩, rfl⟩
        have hux4 : G.edist u x ≤ (4 * T : ℕ) := hC.edist_le_four_mul hid hcx.symm
        have hux5 : G.edist u x ≤ (4 * T + 1 : ℕ) := hux4.trans (Nat.cast_le.mpr (by omega))
        have huy5 : G.edist u y ≤ (4 * T + 1 : ℕ) := by
          calc G.edist u y
              ≤ G.edist u x + G.edist x y := G.edist_triangle
            _ ≤ ((4 * T : ℕ) : ℕ∞) + 1 :=
                add_le_add hux4 (by rw [G.edist_eq_one_iff_adj.2 hadj])
            _ = ((4 * T + 1 : ℕ) : ℕ∞) := by norm_cast
        refine ⟨⟨x, hcx, rfl⟩, id y, ?_,
          (mkSlocalView_toGraph_adj_id hid inp mem _ hux5 huy5).2 hadj, ?_, ?_⟩
        · rw [mkSlocalView_ballIds]; exact Finset.mem_image_of_mem id (mem_ballFinset.2 huy5)
        · rw [mkSlocalView_nodeInput_id hid inp mem _ huy5]; simp [inp, hcy]
        · rw [mkSlocalView_nodeInput_id hid inp mem _ hux5]; simp [inp, hout_xy]
    have hbind_u : ((view.nodeInput (id u)).bind fun p => p.2.2 wId) = interDir u wId := by
      rw [mkSlocalView_nodeInput_id hid inp mem _ (by simp)]
      rfl
    rw [hrun_u]
    change (let uId := view.centerId; let T' := clusterParam view.graphOrder;
      let cId := ((view.nodeInput uId).map fun p => p.2.1).getD uId;
      let C_ids := view.ballIds.filter fun xId =>
        view.toGraph.edist uId xId ≤ (4 * T' : ℕ) ∧
          ((view.nodeInput xId).map fun p => p.2.1) = some cId;
      let adjOnC := fun a b => a ∈ C_ids ∧ b ∈ C_ids ∧ view.toGraph.Adj a b;
      let degG := fun a =>
        if a ∈ C_ids then (view.ballIds.filter fun y => view.toGraph.Adj a y).card else 0;
      let outVerts := C_ids.filter fun a =>
        ∃ y ∈ view.ballIds, view.toGraph.Adj a y ∧
          ((view.nodeInput y).map fun p => p.2.1) ≠ some cId ∧
          ((view.nodeInput a).bind fun p => p.2.2 y) = some .out;
      if wId ∈ C_ids then orientClusterData C_ids adjOnC degG outVerts uId wId
      else ((view.nodeInput uId).bind fun p => p.2.2 wId).getD .in) = _
    simp only [hord, hcid, hc_u, T, hids_eq, hadj_eq, hdeg_eq, hout_eq, hbind_u]
  -- Helper: canonical induced graph `H cId` on `canonIds cId`
  let H_of (cId : ℕ) : SimpleGraph (canonIds cId : Set ℕ) :=
    clusterGraph (canonIds cId) (canonAdj cId)
  have hH_adj : ∀ (cId : ℕ) (x y : V) (hx : x ∈ C_V cId) (hy : y ∈ C_V cId),
      (H_of cId).Adj ⟨id x, Finset.mem_image_of_mem id hx⟩ ⟨id y, Finset.mem_image_of_mem id hy⟩ ↔
        G.Adj x y := by
    intro cId x y hx hy
    constructor
    · rintro ⟨_, ⟨x', y', hx', hy', _, _, hadj⟩, _⟩
      rwa [← hid hx', ← hid hy']
    · intro hadj
      exact ⟨fun h => hadj.ne (hid h), ⟨x, y, rfl, rfl, hx, hy, hadj⟩,
        ⟨y, x, rfl, rfl, hy, hx, hadj.symm⟩⟩
  have hH_iso : ∀ cId : ℕ, G.induce (C_V cId : Set V) ≃g H_of cId := fun cId =>
    { toFun := fun x => ⟨id x.val, Finset.mem_image_of_mem id x.2⟩
      invFun := fun a =>
        let hex : ∃ x ∈ C_V cId, id x = a.val := Finset.mem_image.1 a.2
        ⟨hex.choose, hex.choose_spec.1⟩
      left_inv := fun x => by
        apply Subtype.ext
        have hex : ∃ y ∈ C_V cId, id y = id x.val := ⟨x.val, x.2, rfl⟩
        exact hid hex.choose_spec.2
      right_inv := fun a => by
        apply Subtype.ext
        have hex : ∃ x ∈ C_V cId, id x = a.val := Finset.mem_image.1 a.2
        exact hex.choose_spec.2
      map_rel_iff' := fun {x y} => hH_adj cId x.val y.val x.2 y.2 }
  rw [isLocalSinklessOrientation_iff]
  refine ⟨(isLocalOrientation_iff G id out).2 ?_, ?_⟩
  · -- Consistency on every edge `G.Adj u w`
    intro u w huw
    rw [hout_eval u (id w), hout_eval w (id u)]
    by_cases hsame : center u = center w
    · have hu_in : id u ∈ canonIds (center u) :=
        Finset.mem_image_of_mem id (Finset.mem_filter.2 ⟨Finset.mem_univ u, rfl⟩)
      have hw_in : id w ∈ canonIds (center u) :=
        Finset.mem_image_of_mem id (Finset.mem_filter.2 ⟨Finset.mem_univ w, hsame.symm⟩)
      rw [← hsame]
      simp only [hu_in, hw_in, ↓reduceIte]
      have hadjH : (H_of (center u)).Adj ⟨id u, hu_in⟩ ⟨id w, hw_in⟩ :=
        (hH_adj (center u) u w (Finset.mem_filter.2 ⟨Finset.mem_univ u, rfl⟩)
          (Finset.mem_filter.2 ⟨Finset.mem_univ w, hsame.symm⟩)).2 huw
      dsimp only [orientClusterData]
      simp only [hu_in, hw_in, ↓reduceDIte]
      let outInC := (canonOut (center u)).filter fun a => a ∈ canonIds (center u)
      by_cases h1 : outInC.Nonempty
      · simp only [outInC, h1, ↓reduceDIte]
        exact (isLocalOrientation_iff _ _ _).1
          (orientTowardRoot_isLocalOrientation (H_of (center u)) Subtype.val_injective _)
          ⟨id u, hu_in⟩ ⟨id w, hw_in⟩ hadjH
      · simp only [outInC, h1, ↓reduceDIte]
        let lowDeg := (canonIds (center u)).filter fun a => canonDeg (center u) a ≤ 2
        by_cases h2 : lowDeg.Nonempty
        · simp only [lowDeg, h2, ↓reduceDIte]
          exact (isLocalOrientation_iff _ _ _).1
            (orientTowardRoot_isLocalOrientation (H_of (center u)) Subtype.val_injective _)
            ⟨id u, hu_in⟩ ⟨id w, hw_in⟩ hadjH
        · simp only [lowDeg, h2, ↓reduceDIte]
          by_cases h3 : ¬ (H_of (center u)).IsAcyclic
          · simp only [H_of, h3]
            let hex := SimpleGraph.not_isAcyclic_iff_exists_isCycle.1 h3
            exact (isLocalOrientation_iff _ _ _).1
              (orientTowardCycle_isLocalOrientation (H_of (center u)) Subtype.val_injective
                hex.choose_spec.choose_spec)
              ⟨id u, hu_in⟩ ⟨id w, hw_in⟩ hadjH
          · simp only [H_of, h3, ↓reduceDIte]
            have hne : id u ≠ id w := fun h => huw.ne (hid h)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · simp [hlt, not_lt.2 hlt.le]
            · simp [hgt, not_lt.2 hgt.le]
    · have hw_not : id w ∉ canonIds (center u) := by
        simp only [canonIds, C_V, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨x, hcx, heq⟩
        exact hsame (hcx.symm.trans (congrArg center (hid heq)))
      have hu_not : id u ∉ canonIds (center w) := by
        simp only [canonIds, C_V, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨x, hcx, heq⟩
        exact hsame ((congrArg center (hid heq)).symm.trans hcx)
      simp only [hw_not, hu_not, ↓reduceIte]
      obtain ⟨d, hd1, hd2⟩ := hInter.consistent u w huw hsame
      rw [hd1, hd2]
      simp
  · -- Sinklessness for every vertex `u` with `3 ≤ G.degree u`
    intro u hdeg_u
    obtain ⟨c, hcu, hcc, _⟩ := hC.exists_center u
    set cId := center u
    have huC : u ∈ C_V cId := Finset.mem_filter.2 ⟨Finset.mem_univ u, rfl⟩
    have hu_in : id u ∈ canonIds cId := Finset.mem_image_of_mem id huC
    have hH_conn : (H_of cId).Connected := by
      have hconn_ind : (G.induce {w : V | center w = id c}).Connected :=
        hC.cluster_connected hid hcc
      have hset_eq : (C_V cId : Set V) = {w : V | center w = id c} := by
        ext w; simp [C_V, cId, hcu]
      have hconn_CV : (G.induce (C_V cId : Set V)).Connected := hset_eq ▸ hconn_ind
      exact (hH_iso cId).connected_iff.1 hconn_CV
    let outInC := (canonOut cId).filter fun a => a ∈ canonIds cId
    by_cases h1 : outInC.Nonempty
    · let r := outInC.min' h1
      have hr_mem : r ∈ outInC := Finset.min'_mem outInC h1
      have hr_out : r ∈ canonOut cId := (Finset.mem_filter.1 hr_mem).1
      have hr_in : r ∈ canonIds cId := (Finset.mem_filter.1 hr_mem).2
      by_cases hur : id u = r
      · simp only [canonOut, Finset.mem_image, Finset.mem_filter] at hr_out
        obtain ⟨x, ⟨_, y, hxy, hcy, hout_xy⟩, hxr⟩ := hr_out
        have hux : u = x := hid (hur.trans hxr.symm)
        subst hux
        have hy_not : id y ∉ canonIds cId := by
          simp only [canonIds, C_V, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨z, hcz, heq⟩
          exact hcy ((congrArg center (hid heq)).symm.trans hcz)
        refine ⟨y, hxy, ?_⟩
        rw [hout_eval u (id y)]
        simp [cId, hy_not, hout_xy]
      · have hne : (⟨id u, hu_in⟩ : (canonIds cId : Set ℕ)) ≠ ⟨r, hr_in⟩ :=
          fun h => hur (congrArg Subtype.val h)
        obtain ⟨wSub, hadjH, houtH⟩ := orientTowardRoot_exists_out hH_conn Subtype.val_injective
          ⟨r, hr_in⟩ ⟨id u, hu_in⟩ hne
        obtain ⟨w, hwC, hwid⟩ := Finset.mem_image.1 wSub.2
        have huw : G.Adj u w := by
          apply (hH_adj cId u w huC hwC).1
          convert hadjH using 1
          exact Subtype.ext hwid
        refine ⟨w, huw, ?_⟩
        rw [hout_eval u (id w)]
        have hw_in : id w ∈ canonIds cId := Finset.mem_image_of_mem id hwC
        simp only [cId, hw_in, ↓reduceIte, orientClusterData, hu_in, ↓reduceDIte, h1, outInC]
        rw [hwid]
        exact houtH
    · let lowDeg := (canonIds cId).filter fun a => canonDeg cId a ≤ 2
      by_cases h2 : lowDeg.Nonempty
      · let r := lowDeg.min' h2
        have hr_mem : r ∈ lowDeg := Finset.min'_mem lowDeg h2
        obtain ⟨hr_in, hr_deg⟩ := Finset.mem_filter.1 hr_mem
        have hur : id u ≠ r := by
          intro heq
          have hex : ∃ x ∈ C_V cId, id x = r := by simpa [canonIds, Finset.mem_image] using hr_in
          simp only [canonDeg, hex, ↓reduceDIte] at hr_deg
          have hux : hex.choose = u := hid (hex.choose_spec.2.trans heq.symm)
          rw [hux] at hr_deg
          omega
        have hne : (⟨id u, hu_in⟩ : (canonIds cId : Set ℕ)) ≠ ⟨r, hr_in⟩ :=
          fun h => hur (congrArg Subtype.val h)
        obtain ⟨wSub, hadjH, houtH⟩ := orientTowardRoot_exists_out hH_conn Subtype.val_injective
          ⟨r, hr_in⟩ ⟨id u, hu_in⟩ hne
        obtain ⟨w, hwC, hwid⟩ := Finset.mem_image.1 wSub.2
        have huw : G.Adj u w := by
          apply (hH_adj cId u w huC hwC).1
          convert hadjH using 1
          exact Subtype.ext hwid
        refine ⟨w, huw, ?_⟩
        rw [hout_eval u (id w)]
        have hw_in : id w ∈ canonIds cId := Finset.mem_image_of_mem id hwC
        simp only [cId, hw_in, ↓reduceIte, orientClusterData, hu_in, ↓reduceDIte, h1, h2,
          outInC, lowDeg]
        rw [hwid]
        exact houtH
      · -- Neither outgoing inter-cluster edge nor degree ≤ 2 vertex: Lemma 4 yields a cycle!
        have hlow_edge : interClusterEdgeCount G (C_V cId) < degreeBound (Fintype.card V) := by
          by_contra hge
          push Not at hge
          have hCV_eq : C_V cId = Finset.univ.filter fun x => center x = id c := by
            ext x; simp [C_V, cId, hcu]
          rw [hCV_eq] at hge
          obtain ⟨x, y, hcx, hcy, hxy, hout_xy⟩ := hInter.high_degree_out c hcc hge
          have hx_in : id x ∈ canonIds cId :=
            Finset.mem_image_of_mem id (Finset.mem_filter.2 ⟨Finset.mem_univ x, hcx.trans hcu.symm⟩)
          have hx_out : id x ∈ canonOut cId := by
            refine Finset.mem_image_of_mem id (Finset.mem_filter.2 ?_)
            exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ x, hcx.trans hcu.symm⟩,
              y, hxy, fun h => hcy (h.trans hcu), hout_xy⟩
          exact h1 ⟨id x, Finset.mem_filter.2 ⟨hx_out, hx_in⟩⟩
        have hcC : c ∈ C_V cId := Finset.mem_filter.2 ⟨Finset.mem_univ c, hcc.trans hcu.symm⟩
        have hballC : ∀ z : V, G.edist c z ≤ T → z ∈ C_V cId := fun z hz =>
          Finset.mem_filter.2 ⟨Finset.mem_univ z, (hC.ball_subset c z hcc hz).trans hcu.symm⟩
        have hnot_deg2 : ¬ ∃ w ∈ C_V cId, G.degree w ≤ 2 := by
          rintro ⟨w, hwC, hdw⟩
          have hw_in : id w ∈ canonIds cId := Finset.mem_image_of_mem id hwC
          have hex : ∃ x ∈ C_V cId, id x = id w := ⟨w, hwC, rfl⟩
          have hdeg_w : canonDeg cId (id w) = G.degree w := by
            simp only [canonDeg, hex, ↓reduceDIte]
            rw [hid hex.choose_spec.2]
          exact h2 ⟨id w, Finset.mem_filter.2 ⟨hw_in, hdeg_w ▸ hdw⟩⟩
        have hnot_acyc_ind : ¬ (G.induce (C_V cId : Set V)).IsAcyclic :=
          (low_degree_cluster_cycle_or_degree_le_two G hcC hballC hlow_edge).resolve_right hnot_deg2
        have h3 : ¬ (H_of cId).IsAcyclic := by
          intro hacycH
          apply hnot_acyc_ind
          intro a p hp
          exact hacycH (p.map (hH_iso cId).toHom)
            (hp.map fun _ _ h => (hH_iso cId).injective h)
        let hex := SimpleGraph.not_isAcyclic_iff_exists_isCycle.1 h3
        obtain ⟨wSub, hadjH, houtH⟩ := orientTowardCycle_exists_out hH_conn Subtype.val_injective
          hex.choose_spec.choose_spec ⟨id u, hu_in⟩
        obtain ⟨w, hwC, hwid⟩ := Finset.mem_image.1 wSub.2
        have huw : G.Adj u w := by
          apply (hH_adj cId u w huC hwC).1
          convert hadjH using 1
          exact Subtype.ext hwid
        refine ⟨w, huw, ?_⟩
        rw [hout_eval u (id w)]
        have hw_in : id w ∈ canonIds cId := Finset.mem_image_of_mem id hwC
        simp only [cId, hw_in, ↓reduceIte, orientClusterData, hu_in, ↓reduceDIte, h1, h2,
          outInC, lowDeg]
        dsimp only [H_of, cId] at h3
        simp only [h3]
        rw [hwid]
        exact houtH

/-! ### Complete single-step `SLOCAL` algorithm and Theorem 2 (`main.tex:126-128, 368-372`) -/

/-- Composition of Step 1 (`clusteringAlgorithm`) and Step 2 (`interClusterStep`), with locality
`14 * clusterParam n + 4`. -/
private noncomputable def step12Algorithm :=
  slocalCompose clusteringAlgorithm interClusterStep

/-- State type of the complete single-step `SLOCAL` sinkless orientation algorithm. -/
abbrev SinklessSlocalState : Type :=
  (ℕ → EdgeDir) ×
    (ℕ → Option ((ℕ × (ℕ → Option EdgeDir)) × (ℕ → Option (ℕ × (ℕ → Option Bool)))))

/-- Complete deterministic single-step `SLOCAL` algorithm solving sinkless orientation on all finite
graphs with locality `22 * clusterParam n + 6 = O(log log n)` (`main.tex:126-128, 368-372`). -/
noncomputable def sinklessSlocalAlgorithm :
    SlocalAlgorithm Unit SinklessSlocalState (ℕ → EdgeDir) :=
  slocalCompose step12Algorithm intraClusterStep

theorem sinklessSlocalAlgorithm_locality (n : ℕ) :
    sinklessSlocalAlgorithm.locality n = 22 * clusterParam n + 6 := by
  rw [sinklessSlocalAlgorithm, slocalCompose_locality, step12Algorithm, slocalCompose_locality,
    clusteringAlgorithm_locality, interClusterStep_locality, intraClusterStep_locality]
  omega

/-- `sinklessSlocalAlgorithm` solves sinkless orientation on all finite graphs under every
injective vertex ID assignment and adversarial processing order. -/
theorem sinklessSlocalAlgorithm_solves : SolvesSinklessSlocal sinklessSlocalAlgorithm := by
  rw [solvesSinklessSlocal_iff]
  intro V _ G id hid π
  have h12 : ∀ π12 : Fin (Fintype.card V) ≃ V,
      IsValidClustering G id (clusterParam (Fintype.card V))
        (fun v => (step12Algorithm.run G id (fun _ => ()) π12 v).1) ∧
      IsValidInterClusterOrient G id
        (fun v => (step12Algorithm.run G id (fun _ => ()) π12 v).1)
        (fun v => (step12Algorithm.run G id (fun _ => ()) π12 v).2) := by
    intro π12
    refine slocalCompose_solves clusteringAlgorithm interClusterStep G id hid (fun _ => ())
      (IsValidClustering G id (clusterParam (Fintype.card V)))
      (fun out => IsValidClustering G id (clusterParam (Fintype.card V)) (fun v => (out v).1) ∧
        IsValidInterClusterOrient G id (fun v => (out v).1) (fun v => (out v).2))
      (fun π1 => clusteringAlgorithm_valid G id hid π1)
      (fun center hC π2 => by
        obtain ⟨hfst, hvalid⟩ := interClusterStep_valid G id hid hC π2
        have hfeq : (fun v => (interClusterStep.run G id (fun v => ((), center v)) π2 v).1) =
            center := funext hfst
        rw [hfeq]
        exact ⟨hC, hvalid⟩)
      π12
  exact slocalCompose_solves step12Algorithm intraClusterStep G id hid (fun _ => ())
    (fun out => IsValidClustering G id (clusterParam (Fintype.card V)) (fun v => (out v).1) ∧
      IsValidInterClusterOrient G id (fun v => (out v).1) (fun v => (out v).2))
    (IsLocalSinklessOrientation G id)
    h12
    (fun out ⟨hC, hInter⟩ π3 => intraClusterStep_valid G id hid hC hInter π3)
    π

/-- Explicit upper bound on the locality of `sinklessSlocalAlgorithm`:
for all `n ≥ 16`, `sinklessSlocalAlgorithm.locality n ≤ 144 * Real.log (Real.log n)`. -/
theorem slocal_upper_bound_explicit {n : ℕ} (hn : 16 ≤ n) :
    (sinklessSlocalAlgorithm.locality n : ℝ) ≤ 144 * Real.log (Real.log n) := by
  rw [sinklessSlocalAlgorithm_locality]
  set T := clusterParam n
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlog_n_ge4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) hn
  have hpow_le_n : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlog_n_r : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h1 : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast hpow_le_n
    have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) h1
    simpa [Real.log_pow] using h2
  have hlogn_ge2 : (2 : ℝ) ≤ Real.log n := by
    have h4 : (4 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog_n_ge4
    nlinarith
  have hll_ge : (1 / 2 : ℝ) ≤ Real.log (Real.log n) := by
    calc (1 / 2 : ℝ)
        ≤ Real.log 2 := hlog2_ge
      _ ≤ Real.log (Real.log n) := Real.log_le_log (by norm_num) hlogn_ge2
  have hT_ge3 : 3 ≤ T := clusterParam_ge_three hn
  have h2Tm1_le : 2 ^ (T - 1) ≤ Nat.log 2 n := two_pow_clusterParam_sub_one_le_nat_log hn
  have h2Tm2_le : ((2 : ℝ) ^ (T - 2)) ≤ Real.log n := by
    have hpow : 2 ^ (T - 1) = 2 * 2 ^ (T - 2) := by
      have hexp : T - 1 = (T - 2) + 1 := by omega
      rw [hexp, pow_succ, mul_comm]
    have hnat : 2 * 2 ^ (T - 2) ≤ Nat.log 2 n := hpow ▸ h2Tm1_le
    have hreal : (2 : ℝ) * ((2 : ℝ) ^ (T - 2)) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hTm2_le : ((T - 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Real.log n) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (T - 2)) h2Tm2_le
    simpa [Real.log_pow] using h1
  have hT_cast : ((T - 2 : ℕ) : ℝ) = (T : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [hT_cast] at hTm2_le
  have hT_bound : (T : ℝ) ≤ 2 * Real.log (Real.log n) + 2 := by nlinarith
  push_cast
  linarith

/-- **Theorem 2 (``, `main.tex:126-128, 368-372`)**:
The locality of the sinkless orientation problem in the deterministic `SLOCAL` model is
`O(log log n)`. -/
theorem slocal_upper_bound :
    ∃ (S : Type) (A : SlocalAlgorithm Unit S (ℕ → EdgeDir)),
      SolvesSinklessSlocal A ∧
      Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => (A.locality n : ℝ))
        (fun n : ℕ => Real.log (Real.log n)) := by
  refine ⟨SinklessSlocalState, sinklessSlocalAlgorithm, sinklessSlocalAlgorithm_solves, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨144, Filter.eventually_atTop.2 ⟨16, fun n hn => ?_⟩⟩
  have hbound := slocal_upper_bound_explicit hn
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlog_n_ge4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) hn
  have hpow_le_n : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlogn_ge2 : (2 : ℝ) ≤ Real.log n := by
    have h1 : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast hpow_le_n
    have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h4 : (4 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog_n_ge4
    nlinarith
  have hll_nn : 0 ≤ Real.log (Real.log n) :=
    Real.log_nonneg (by linarith)
  have hloc_nn : (0 : ℝ) ≤ (sinklessSlocalAlgorithm.locality n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hloc_nn, Real.norm_of_nonneg hll_nn]
  exact hbound

/-! ### Non-degenerate joint-hypothesis witnesses -/

/-- Non-degenerate witness verifying that `sinklessSlocalAlgorithm` produces an explicit valid
sinkless orientation on `K_4 = ⊤ : SimpleGraph (Fin 4)` (every vertex has degree `3`). -/
theorem sinklessSlocalAlgorithm_witness_K4 :
    let G : SimpleGraph (Fin 4) := ⊤
    let id : Fin 4 → ℕ := fun i => i.val + 1
    let π : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := Fin.castOrderIso (Fintype.card_fin 4) |>.toEquiv
    (∀ v : Fin 4, 3 ≤ G.degree v) ∧
    IsLocalSinklessOrientation G id (sinklessSlocalAlgorithm.run G id (fun _ => ()) π) := by
  refine ⟨fun v => ?_, ?_⟩
  · have hdeg : (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      fin_cases v <;> decide
    omega
  · exact (solvesSinklessSlocal_iff sinklessSlocalAlgorithm).1 sinklessSlocalAlgorithm_solves
      ⊤ (fun i : Fin 4 => i.val + 1) (fun a b h => Fin.ext (Nat.succ.inj h)) _

/-- Non-degenerate witness for Lemma 4 (`low_degree_cluster_cycle_or_degree_le_two`) on `K_4`:
the full vertex cluster has `0 < degreeBound 4 = 3` inter-cluster edges, contains `B(0, T)`, and
every vertex has degree `3`, confirming that the induced subgraph contains a cycle. -/
theorem low_degree_cluster_witness_K4 :
    let G : SimpleGraph (Fin 4) := ⊤
    let C : Finset (Fin 4) := Finset.univ
    (0 : Fin 4) ∈ C ∧
    (∀ u : Fin 4, G.edist 0 u ≤ clusterParam (Fintype.card (Fin 4)) → u ∈ C) ∧
    interClusterEdgeCount G C < degreeBound (Fintype.card (Fin 4)) ∧
    (∀ w ∈ C, 3 ≤ G.degree w) ∧
    ¬ (G.induce (C : Set (Fin 4))).IsAcyclic := by
  have h0 : interClusterEdgeCount (⊤ : SimpleGraph (Fin 4)) Finset.univ = 0 := by
    rw [interClusterEdgeCount_eq_sum_outside]
    simp
  have hdeg3 : ∀ w : Fin 4, 3 ≤ (⊤ : SimpleGraph (Fin 4)).degree w := fun w => by
    have hdeg : (⊤ : SimpleGraph (Fin 4)).degree w = 3 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      fin_cases w <;> decide
    omega
  have hlow : interClusterEdgeCount (⊤ : SimpleGraph (Fin 4)) Finset.univ <
      degreeBound (Fintype.card (Fin 4)) := by
    rw [h0]
    exact degreeBound_pos _
  have hcyc :
      ¬ ((⊤ : SimpleGraph (Fin 4)).induce
        ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))).IsAcyclic := by
    rcases low_degree_cluster_cycle_or_degree_le_two (⊤ : SimpleGraph (Fin 4)) (v := 0)
      (C := Finset.univ) (Finset.mem_univ 0) (fun u _ => Finset.mem_univ u) hlow
      with h | ⟨w, _, hle⟩
    · exact h
    · have := hdeg3 w; omega
  exact ⟨Finset.mem_univ 0, fun u _ => Finset.mem_univ u, hlow, fun w _ => hdeg3 w, hcyc⟩

/-- A deterministic `LOCAL` algorithm of locality `n` that reconstructs each vertex's connected
component from its radius-`n` view and applies `globalSinklessOrient`. -/
noncomputable def globalLocalAlgorithm : LocalAlgorithm (ℕ → EdgeDir) where
  locality n := n
  decide view := by
    classical
    let H : SimpleGraph (view.ballIds : Set ℕ) :=
      { Adj := fun a b => a.val ≠ b.val ∧ s(a.val, b.val) ∈ view.incEdges
        symm := ⟨fun _ _ h => ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    exact if h : view.centerId ∈ view.ballIds then
      globalSinklessOrient H Subtype.val_injective ⟨view.centerId, h⟩
    else
      fun _ => .in

/-- Non-vacuity witness for Theorems 1 and 3: `globalLocalAlgorithm` solves sinkless orientation in
the deterministic `LOCAL` model (and hence in supported `LOCAL` via `toSupported`) for every ID
range `idBound`. -/
theorem globalLocalAlgorithm_solves (idBound : ℕ → ℕ) :
    SolvesSinklessLocal globalLocalAlgorithm idBound := by
  rw [solvesSinklessLocal_iff]
  intro n G id hid
  classical
  have hid_inj : Function.Injective id := ((hasValidIds_iff id (idBound n)).1 hid).1
  have hreach_ball : ∀ u x : Fin n, x ∈ ballFinset G u n ↔ G.Reachable u x := by
    intro u x
    rw [mem_ballFinset]
    constructor
    · intro hle
      have hne : G.edist u x ≠ ⊤ := (hle.trans_lt (ENat.natCast_lt_top n)).ne
      obtain ⟨p, _⟩ := G.exists_walk_of_edist_ne_top hne
      exact ⟨p⟩
    · rintro ⟨p⟩
      let q := p.bypass
      have hnd : q.support.Nodup := p.bypass_isPath.support_nodup
      have hle : q.support.length ≤ Fintype.card (Fin n) := hnd.length_le_card
      have hsupp : q.support.length = q.length + 1 := Walk.length_support q
      have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
      exact (G.edist_le q).trans (Nat.cast_le.mpr (by omega))
  have hball_eq : ∀ {u v : Fin n}, G.Adj u v → ballFinset G u n = ballFinset G v n := by
    intro u v huv
    ext x
    rw [hreach_ball u x, hreach_ball v x]
    exact ⟨fun h => huv.symm.reachable.trans h, fun h => huv.reachable.trans h⟩
  have hedge_eq : ∀ {u v : Fin n}, G.Adj u v → incBallEdges G u n = incBallEdges G v n := by
    intro u v huv
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_incBallEdges_mk]
      have hx : G.edist u x ≤ n ↔ G.edist v x ≤ n := by
        simpa [mem_ballFinset] using Finset.ext_iff.1 (hball_eq huv) x
      have hy : G.edist u y ≤ n ↔ G.edist v y ≤ n := by
        simpa [mem_ballFinset] using Finset.ext_iff.1 (hball_eq huv) y
      simp [hx, hy]
  let mkH (ballIds : Finset ℕ) (incEdges : Finset (Sym2 ℕ)) : SimpleGraph (ballIds : Set ℕ) :=
    { Adj := fun a b => a.val ≠ b.val ∧ s(a.val, b.val) ∈ incEdges
      symm := ⟨fun _ _ h => ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hrun_eval : ∀ u : Fin n,
      let v := mkLocalView G id n u
      let hu : id u ∈ v.ballIds := by
        rw [mkLocalView_ballIds]; exact Finset.mem_image_of_mem id (self_mem_ballFinset G u n)
      globalLocalAlgorithm.run G id u =
        globalSinklessOrient (mkH v.ballIds v.incEdges) Subtype.val_injective ⟨id u, hu⟩ := by
    intro u
    rw [LocalAlgorithm.run_eq]
    have hloc : globalLocalAlgorithm.locality (Fintype.card (Fin n)) = n := by
      simp [globalLocalAlgorithm]
    rw [hloc]
    set v := mkLocalView G id n u
    have hcid : v.centerId = id u := mkLocalView_centerId G id n u
    have hu : v.centerId ∈ v.ballIds := by
      rw [hcid, mkLocalView_ballIds]
      exact Finset.mem_image_of_mem id (self_mem_ballFinset G u n)
    change (if h : v.centerId ∈ v.ballIds then
      globalSinklessOrient (mkH v.ballIds v.incEdges) Subtype.val_injective ⟨v.centerId, h⟩
      else fun _ => .in) = _
    simp only [hu, ↓reduceDIte]
    congr 1
    exact Subtype.ext hcid
  have hH_adj : ∀ (u x y : Fin n) (hx : x ∈ ballFinset G u n) (hy : y ∈ ballFinset G u n),
      (mkH (mkLocalView G id n u).ballIds (mkLocalView G id n u).incEdges).Adj
        ⟨id x, by rw [mkLocalView_ballIds]; exact Finset.mem_image_of_mem id hx⟩
        ⟨id y, by rw [mkLocalView_ballIds]; exact Finset.mem_image_of_mem id hy⟩ ↔
        G.Adj x y := by
    intro u x y hx hy
    change id x ≠ id y ∧ s(id x, id y) ∈ (mkLocalView G id n u).incEdges ↔ G.Adj x y
    rw [mkLocalView_incEdges, Finset.mem_image]
    constructor
    · rintro ⟨_, e, he, hmap⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_incBallEdges_mk] at he
        have hsym : s(id a, id b) = s(id x, id y) := hmap
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← hid_inj h1, ← hid_inj h2]; exact he.1
        · rw [← hid_inj h1, ← hid_inj h2]; exact he.1.symm
    · intro hxy
      refine ⟨fun h => hxy.ne (hid_inj h), s(x, y), ?_, rfl⟩
      rw [mem_incBallEdges_mk]
      exact ⟨hxy, Or.inl (mem_ballFinset.1 hx)⟩
  rw [isLocalSinklessOrientation_iff]
  refine ⟨(isLocalOrientation_iff G id _).2 ?_, ?_⟩
  · intro u w huw
    rw [hrun_eval u, hrun_eval w]
    have hids : (mkLocalView G id n u).ballIds = (mkLocalView G id n w).ballIds := by
      rw [mkLocalView_ballIds, mkLocalView_ballIds, hball_eq huw]
    have hedges : (mkLocalView G id n u).incEdges = (mkLocalView G id n w).incEdges := by
      rw [mkLocalView_incEdges, mkLocalView_incEdges, hedge_eq huw]
    have hvalid := (isLocalOrientation_iff _ _ _).1
      ((isLocalSinklessOrientation_iff _ _ _).1
        (globalSinklessOrient_valid
          (mkH (mkLocalView G id n u).ballIds (mkLocalView G id n u).incEdges)
          Subtype.val_injective)).1
    have hu_b : u ∈ ballFinset G u n := self_mem_ballFinset G u n
    have hw_b : w ∈ ballFinset G u n := (hreach_ball u w).2 huw.reachable
    have hadj := (hH_adj u u w hu_b hw_b).2 huw
    have hdir := hvalid _ _ hadj
    change _ = (globalSinklessOrient (mkH (mkLocalView G id n w).ballIds
      (mkLocalView G id n w).incEdges) Subtype.val_injective _ (id u)).flip
    rw [hdir]
    congr 1
    have hcongr : ∀ (B₁ B₂ : Finset ℕ) (E₁ E₂ : Finset (Sym2 ℕ)) (_ : B₁ = B₂) (_ : E₁ = E₂)
        (a₁ : (B₁ : Set ℕ)) (a₂ : (B₂ : Set ℕ)) (_ : a₁.val = a₂.val),
        globalSinklessOrient (mkH B₁ E₁) Subtype.val_injective a₁ (id u) =
          globalSinklessOrient (mkH B₂ E₂) Subtype.val_injective a₂ (id u) := by
      rintro B _ E _ rfl rfl ⟨a, ha₁⟩ ⟨_, ha₂⟩ rfl
      rfl
    exact hcongr _ _ _ _ hids hedges _ _ rfl
  · intro u hdeg
    rw [hrun_eval u]
    set B := (mkLocalView G id n u).ballIds
    set E := (mkLocalView G id n u).incEdges
    have hu_b : u ∈ ballFinset G u n := self_mem_ballFinset G u n
    have hu_in : id u ∈ B := by
      rw [show B = (ballFinset G u n).image id from mkLocalView_ballIds G id n u]
      exact Finset.mem_image_of_mem id hu_b
    have hdegH : (mkH B E).degree ⟨id u, hu_in⟩ = G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      symm
      refine Finset.card_bij (fun w hw => ⟨id w, ?_⟩) ?_ ?_ ?_
      · rw [show B = (ballFinset G u n).image id from mkLocalView_ballIds G id n u]
        exact Finset.mem_image_of_mem id
          ((hreach_ball u w).2 ((G.mem_neighborFinset u w).1 hw).reachable)
      · intro w hw
        have huw : G.Adj u w := (G.mem_neighborFinset u w).1 hw
        rw [SimpleGraph.mem_neighborFinset]
        exact (hH_adj u u w hu_b ((hreach_ball u w).2 huw.reachable)).2 huw
      · intro w₁ _ w₂ _ h
        exact hid_inj (congrArg Subtype.val h)
      · intro a ha
        have ha_mem : a.val ∈ (ballFinset G u n).image id :=
          (Finset.ext_iff.1 (mkLocalView_ballIds G id n u) a.val).1 a.2
        obtain ⟨w, hw_b, hwid⟩ := Finset.mem_image.1 ha_mem
        have hadjH : (mkH B E).Adj ⟨id u, hu_in⟩ a := (SimpleGraph.mem_neighborFinset ..).1 ha
        have hadjH' : (mkH B E).Adj ⟨id u, hu_in⟩
            ⟨id w, by rw [show B = (ballFinset G u n).image id from mkLocalView_ballIds G id n u]
                      exact Finset.mem_image_of_mem id hw_b⟩ := by
          convert hadjH using 1
          exact Subtype.ext hwid
        have huw : G.Adj u w := (hH_adj u u w hu_b hw_b).1 hadjH'
        exact ⟨w, (G.mem_neighborFinset u w).2 huw, Subtype.ext hwid⟩
    have hvalid := ((isLocalSinklessOrientation_iff (mkH B E) Subtype.val _).1
      (globalSinklessOrient_valid (mkH B E) Subtype.val_injective)).2
    obtain ⟨wSub, hadjH, houtH⟩ := hvalid ⟨id u, hu_in⟩ (by omega)
    have hw_mem : wSub.val ∈ (ballFinset G u n).image id :=
      (Finset.ext_iff.1 (mkLocalView_ballIds G id n u) wSub.val).1 wSub.2
    obtain ⟨w, hw_b, hwid⟩ := Finset.mem_image.1 hw_mem
    have hadjH' : (mkH B E).Adj ⟨id u, hu_in⟩
        ⟨id w, by rw [show B = (ballFinset G u n).image id from mkLocalView_ballIds G id n u]
                  exact Finset.mem_image_of_mem id hw_b⟩ := by
      convert hadjH using 1
      exact Subtype.ext hwid
    refine ⟨w, (hH_adj u u w hu_b hw_b).1 hadjH', ?_⟩
    rw [hwid]
    exact houtH

end Papers.arxiv_2108_02655
