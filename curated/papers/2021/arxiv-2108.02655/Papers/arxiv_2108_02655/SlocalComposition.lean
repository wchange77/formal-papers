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

public import Papers.arxiv_2108_02655.Defs

import Mathlib.Data.Finset.Sort

/-!
# Composability of Deterministic SLOCAL Algorithms (Section 3.2, Lemma 5)

This module formalizes Lemma 5 (``, `main.tex:350-366`) of
Alkida Balliu et al., *Sinkless Orientation Made Simple* (`arXiv:2108.02655`): given two
deterministic `SLOCAL` algorithms `A` (locality `T_A`) and `B` (locality `T_B`, depending on the
output of `A`), there exists a single-step `SLOCAL` algorithm `slocalCompose A B` of locality
`T_A + 2 * T_B` whose execution under any processing order `π` agrees identically with running `B`
in order `π` on the output of `A` under a valid processing order `π_A`.

## Main definitions

- `Papers.arxiv_2108_02655.slocalCompose`: single-step composition of two `SLOCAL` algorithms
  with locality `fun n => A.locality n + 2 * B.locality n`.

## Main results

- `Papers.arxiv_2108_02655.slocalCompose_locality`: exact locality formula
  `(slocalCompose A B).locality n = A.locality n + 2 * B.locality n`.
- `Papers.arxiv_2108_02655.slocalCompose_equiv`: Lemma 5 (``),
  simulation equivalence producing an exact global processing order `π_A` for `A`.
- `Papers.arxiv_2108_02655.slocalCompose_solves`: corollary showing that if `A` always produces a
  valid intermediate labeling `P` and `B` solves target problem `Q` given `P`, then
  `slocalCompose A B` solves `Q` unconditionally.
-/

public section

namespace Papers.arxiv_2108_02655

open SimpleGraph

/-! ### Composition construction -/

/-- Look up whether any previously processed vertex in `view.ballIds` has cached an `A`-state for
vertex ID `k`. -/
private noncomputable def lookupViewCache {I S₁ S₂ : Type*}
    (view : SlocalView I (S₂ × (ℕ → Option S₁))) (k : ℕ) : Option S₁ := by
  classical
  exact
    if h : ∃ wId ∈ view.ballIds, ∃ p, view.nodeState wId = some p ∧ (p.2 k).isSome then
      h.choose_spec.2.choose.2 k
    else none

/-- Reconstruct the radius-`tA` `SlocalView` of node `uId` for algorithm `A` from the larger view
`view` and the current combined `A`-state cache `cache`. -/
private noncomputable def subViewA {I S₁ S₂ : Type*}
    (view : SlocalView I (S₂ × (ℕ → Option S₁))) (tA : ℕ) (cache : ℕ → Option S₁) (uId : ℕ) :
    SlocalView I S₁ := by
  classical
  exact
    { graphOrder := view.graphOrder
      centerId := uId
      ballIds := view.ballIds.filter fun x => view.toGraph.edist uId x ≤ tA
      ballEdges := view.ballEdges.filter fun e => ∀ x ∈ e, view.toGraph.edist uId x ≤ tA
      nodeInput := fun x => if view.toGraph.edist uId x ≤ tA then view.nodeInput x else none
      nodeState := fun x => if view.toGraph.edist uId x ≤ tA then cache x else none }

/-- Sequentially simulate `A` on all uncached nodes in `uList`, returning the updated total cache
and the local cache entries newly computed at the current node. -/
private noncomputable def simFoldA {I S₁ O₁ S₂ : Type*} (A : SlocalAlgorithm I S₁ O₁)
    (view : SlocalView I (S₂ × (ℕ → Option S₁))) (tA : ℕ) :
    List ℕ → (ℕ → Option S₁) × (ℕ → Option S₁) → (ℕ → Option S₁) × (ℕ → Option S₁)
  | [], acc => acc
  | uId :: rest, (tot, loc) =>
    match tot uId with
    | some _ => simFoldA A view tA rest (tot, loc)
    | none =>
      let sA := A.step (subViewA view tA tot uId)
      let tot' := fun k => if k = uId then some sA else tot k
      let loc' := fun k => if k = uId then some sA else loc k
      simFoldA A view tA rest (tot', loc')

/-- Reconstruct the radius-`tB` `SlocalView` of `view.centerId` for algorithm `B` using the
completed `A`-state map `totFinal`. -/
private noncomputable def subViewB {I S₁ O₁ S₂ : Type*} (A : SlocalAlgorithm I S₁ O₁)
    (view : SlocalView I (S₂ × (ℕ → Option S₁))) (tB : ℕ) (totFinal : ℕ → Option S₁) :
    SlocalView (I × O₁) S₂ := by
  classical
  exact
    { graphOrder := view.graphOrder
      centerId := view.centerId
      ballIds := view.ballIds.filter fun x => view.toGraph.edist view.centerId x ≤ tB
      ballEdges := view.ballEdges.filter fun e => ∀ x ∈ e, view.toGraph.edist view.centerId x ≤ tB
      nodeInput := fun x =>
        if view.toGraph.edist view.centerId x ≤ tB then
          match view.nodeInput x, totFinal x with
          | some i, some sA => some (i, A.output sA)
          | _, _ => none
        else none
      nodeState := fun x =>
        if view.toGraph.edist view.centerId x ≤ tB then
          (view.nodeState x).map Prod.fst
        else none }

/-- Compose two deterministic `SLOCAL` algorithms `A` and `B`, where `B` receives the original
input paired with the output of `A`. The composed algorithm has locality `T_A + 2 * T_B`
(`main.tex:350-366`). -/
noncomputable def slocalCompose {I S₁ O₁ S₂ O₂ : Type*}
    (A : SlocalAlgorithm I S₁ O₁) (B : SlocalAlgorithm (I × O₁) S₂ O₂) :
    SlocalAlgorithm I (S₂ × (ℕ → Option S₁)) O₂ where
  locality n := A.locality n + 2 * B.locality n
  step view := by
    classical
    let tA := A.locality view.graphOrder
    let tB := B.locality view.graphOrder
    let uList :=
      (view.ballIds.filter fun uId => view.toGraph.edist view.centerId uId ≤ tB).sort (· ≤ ·)
    let res := simFoldA A view tA uList (lookupViewCache view, fun _ => none)
    let sB := B.step (subViewB A view tB res.1)
    exact (sB, res.2)
  output p := B.output p.1

theorem slocalCompose_locality {I S₁ O₁ S₂ O₂ : Type*}
    (A : SlocalAlgorithm I S₁ O₁) (B : SlocalAlgorithm (I × O₁) S₂ O₂) (n : ℕ) :
    (slocalCompose A B).locality n = A.locality n + 2 * B.locality n := by
  simp [slocalCompose]

/-! ### Helper lemmas for the simulation proof -/

private lemma lookupViewCache_eq_none {I S₁ S₂ : Type*}
    {view : SlocalView I (S₂ × (ℕ → Option S₁))} {k : ℕ}
    (hnone : ∀ wId ∈ view.ballIds, ∀ p, view.nodeState wId = some p → p.2 k = none) :
    lookupViewCache view k = none := by
  classical
  have hnex : ¬ ∃ wId ∈ view.ballIds, ∃ p, view.nodeState wId = some p ∧ (p.2 k).isSome := by
    rintro ⟨wId, hw, p, hst, hsome⟩
    rw [hnone wId hw p hst] at hsome
    simp at hsome
  simp only [lookupViewCache, hnex, ↓reduceDIte]

private lemma lookupViewCache_eq_some {I S₁ S₂ : Type*}
    {view : SlocalView I (S₂ × (ℕ → Option S₁))} {k : ℕ} {s : S₁}
    (hex : ∃ wId ∈ view.ballIds, ∃ p, view.nodeState wId = some p ∧ p.2 k = some s)
    (huniq : ∀ wId ∈ view.ballIds, ∀ p s',
      view.nodeState wId = some p → p.2 k = some s' → s' = s) :
    lookupViewCache view k = some s := by
  classical
  have hex' : ∃ wId ∈ view.ballIds, ∃ p, view.nodeState wId = some p ∧ (p.2 k).isSome := by
    obtain ⟨wId, hw, p, hst, hs⟩ := hex
    exact ⟨wId, hw, p, hst, by simp [hs]⟩
  simp only [lookupViewCache, hex', ↓reduceDIte]
  have hw := hex'.choose_spec.1
  have hp := hex'.choose_spec.2.choose_spec.1
  have hsome := hex'.choose_spec.2.choose_spec.2
  cases hval : hex'.choose_spec.2.choose.2 k with
  | none =>
    rw [hval] at hsome
    simp at hsome
  | some s' => exact congrArg some (huniq _ hw _ s' hp hval)

private lemma subViewA_eq_mkSlocalView {V I S₁ S₂ : Type*} [Fintype V]
    {G : SimpleGraph V} {id : V → ℕ} (hid : Function.Injective id)
    (inp : V → I) (memC : V → Option (S₂ × (ℕ → Option S₁))) (memA : V → Option S₁)
    {tA tB : ℕ} {v u : V} (hvu : G.edist v u ≤ tB)
    (cache : ℕ → Option S₁)
    (hcache : ∀ x : V, G.edist u x ≤ tA → cache (id x) = memA x) :
    subViewA (mkSlocalView G id inp memC (tA + 2 * tB) v) tA cache (id u) =
      mkSlocalView G id inp memA tA u := by
  classical
  set view := mkSlocalView G id inp memC (tA + 2 * tB) v
  have hr : tB + tA ≤ tA + 2 * tB := by omega
  have hedist_iff : ∀ k : ℕ, view.toGraph.edist (id u) k ≤ tA ↔
      ∃ x : V, id x = k ∧ G.edist u x ≤ tA :=
    fun k => mkSlocalView_toGraph_edist_le_iff hid inp memC hr hvu k
  ext x
  · simp [subViewA, view, mkSlocalView_graphOrder]
  · simp [subViewA, mkSlocalView_centerId]
  · simp only [subViewA, view, Finset.mem_filter, mkSlocalView_ballIds, Finset.mem_image,
      mem_ballFinset, hedist_iff]
    constructor
    · rintro ⟨_, x', rfl, hux⟩
      exact ⟨x', hux, rfl⟩
    · rintro ⟨x', hux, rfl⟩
      have hvx : G.edist v x' ≤ (tA + 2 * tB : ℕ) := by
        calc G.edist v x'
            ≤ G.edist v u + G.edist u x' := G.edist_triangle
          _ ≤ (tB : ℕ∞) + (tA : ℕ∞) := add_le_add hvu hux
          _ = ((tB + tA : ℕ) : ℕ∞) := by norm_cast
          _ ≤ ((tA + 2 * tB : ℕ) : ℕ∞) := Nat.cast_le.mpr hr
      exact ⟨⟨x', hvx, rfl⟩, x', rfl, hux⟩
  · induction x using Sym2.ind with
    | _ a b =>
      simp only [subViewA, view, Finset.mem_filter, mkSlocalView_ballEdges, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, hmap⟩, hball⟩
        induction e using Sym2.ind with
        | _ w₁ w₂ =>
          rw [mem_ballEdgesFinset_mk] at he
          change s(id w₁, id w₂) = s(a, b) at hmap
          have h1 : view.toGraph.edist (id u) (id w₁) ≤ tA := by
            have hmem : id w₁ ∈ s(a, b) := by rw [← hmap]; exact Sym2.mem_mk_left _ _
            exact hball (id w₁) hmem
          have h2 : view.toGraph.edist (id u) (id w₂) ≤ tA := by
            have hmem : id w₂ ∈ s(a, b) := by rw [← hmap]; exact Sym2.mem_mk_right _ _
            exact hball (id w₂) hmem
          obtain ⟨w₁', hw₁', hd₁⟩ := (hedist_iff (id w₁)).1 h1
          obtain ⟨w₂', hw₂', hd₂⟩ := (hedist_iff (id w₂)).1 h2
          rw [hid hw₁'] at hd₁
          rw [hid hw₂'] at hd₂
          exact ⟨s(w₁, w₂), mem_ballEdgesFinset_mk.2 ⟨he.1, hd₁, hd₂⟩, hmap⟩
      · rintro ⟨e, he, hmap⟩
        induction e using Sym2.ind with
        | _ w₁ w₂ =>
          rw [mem_ballEdgesFinset_mk] at he
          change s(id w₁, id w₂) = s(a, b) at hmap
          have hv1 : G.edist v w₁ ≤ (tA + 2 * tB : ℕ) := by
            calc G.edist v w₁
                ≤ G.edist v u + G.edist u w₁ := G.edist_triangle
              _ ≤ (tB : ℕ∞) + (tA : ℕ∞) := add_le_add hvu he.2.1
              _ = ((tB + tA : ℕ) : ℕ∞) := by norm_cast
              _ ≤ ((tA + 2 * tB : ℕ) : ℕ∞) := Nat.cast_le.mpr hr
          have hv2 : G.edist v w₂ ≤ (tA + 2 * tB : ℕ) := by
            calc G.edist v w₂
                ≤ G.edist v u + G.edist u w₂ := G.edist_triangle
              _ ≤ (tB : ℕ∞) + (tA : ℕ∞) := add_le_add hvu he.2.2
              _ = ((tB + tA : ℕ) : ℕ∞) := by norm_cast
              _ ≤ ((tA + 2 * tB : ℕ) : ℕ∞) := Nat.cast_le.mpr hr
          refine ⟨⟨s(w₁, w₂), mem_ballEdgesFinset_mk.2 ⟨he.1, hv1, hv2⟩, hmap⟩, fun z hz => ?_⟩
          rw [← hmap, Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact (hedist_iff (id w₁)).2 ⟨w₁, rfl, he.2.1⟩
          · exact (hedist_iff (id w₂)).2 ⟨w₂, rfl, he.2.2⟩
  · dsimp only [subViewA]
    by_cases hx : view.toGraph.edist (id u) x ≤ tA
    · simp only [hx, ↓reduceIte]
      obtain ⟨w, rfl, hdw⟩ := (hedist_iff x).1 hx
      have hvw : G.edist v w ≤ (tA + 2 * tB : ℕ) := by
        calc G.edist v w
            ≤ G.edist v u + G.edist u w := G.edist_triangle
          _ ≤ (tB : ℕ∞) + (tA : ℕ∞) := add_le_add hvu hdw
          _ = ((tB + tA : ℕ) : ℕ∞) := by norm_cast
          _ ≤ ((tA + 2 * tB : ℕ) : ℕ∞) := Nat.cast_le.mpr hr
      rw [mkSlocalView_nodeInput_id hid inp memC (tA + 2 * tB) hvw,
        mkSlocalView_nodeInput_id hid inp memA tA hdw]
    · simp only [hx, ↓reduceIte]
      have hnot : x ∉ (mkSlocalView G id inp memA tA u).ballIds := by
        rw [mkSlocalView_ballIds, Finset.mem_image]
        rintro ⟨w, hw, rfl⟩
        exact hx ((hedist_iff (id w)).2 ⟨w, rfl, mem_ballFinset.1 hw⟩)
      rw [mkSlocalView_nodeInput_of_not_mem inp memA tA hnot]
  · dsimp only [subViewA]
    by_cases hx : view.toGraph.edist (id u) x ≤ tA
    · simp only [hx, ↓reduceIte]
      obtain ⟨w, rfl, hdw⟩ := (hedist_iff x).1 hx
      rw [hcache w hdw, mkSlocalView_nodeState_id hid inp memA tA hdw]
    · simp only [hx, ↓reduceIte]
      have hnot : x ∉ (mkSlocalView G id inp memA tA u).ballIds := by
        rw [mkSlocalView_ballIds, Finset.mem_image]
        rintro ⟨w, hw, rfl⟩
        exact hx ((hedist_iff (id w)).2 ⟨w, rfl, mem_ballFinset.1 hw⟩)
      rw [mkSlocalView_nodeState_of_not_mem inp memA tA hnot]

private lemma subViewB_eq_mkSlocalView {V I S₁ O₁ S₂ : Type*} [Fintype V]
    {G : SimpleGraph V} {id : V → ℕ} (hid : Function.Injective id)
    (A : SlocalAlgorithm I S₁ O₁) (inp : V → I) (stateA : V → S₁)
    (memC : V → Option (S₂ × (ℕ → Option S₁))) (memB : V → Option S₂)
    {tA tB : ℕ} {v : V} (totFinal : ℕ → Option S₁)
    (htot : ∀ u : V, G.edist v u ≤ tB → totFinal (id u) = some (stateA u))
    (hmem : ∀ u : V, G.edist v u ≤ tB → (memC u).map Prod.fst = memB u) :
    subViewB A (mkSlocalView G id inp memC (tA + 2 * tB) v) tB totFinal =
      mkSlocalView G id (fun u => (inp u, A.output (stateA u))) memB tB v := by
  classical
  set view := mkSlocalView G id inp memC (tA + 2 * tB) v
  have hr : 0 + tB ≤ tA + 2 * tB := by omega
  have hv0 : G.edist v v ≤ (0 : ℕ) := by simp
  have hedist_iff : ∀ k : ℕ, view.toGraph.edist view.centerId k ≤ tB ↔
      ∃ x : V, id x = k ∧ G.edist v x ≤ tB := by
    intro k
    rw [mkSlocalView_centerId]
    exact mkSlocalView_toGraph_edist_le_iff hid inp memC hr hv0 k
  ext x
  · simp [subViewB, view, mkSlocalView_graphOrder]
  · simp [subViewB, view, mkSlocalView_centerId]
  · simp only [subViewB, view, Finset.mem_filter, mkSlocalView_ballIds, Finset.mem_image,
      mem_ballFinset, hedist_iff]
    constructor
    · rintro ⟨_, x', rfl, hvx⟩
      exact ⟨x', hvx, rfl⟩
    · rintro ⟨x', hvx, rfl⟩
      have hvx' : G.edist v x' ≤ (tA + 2 * tB : ℕ) :=
        hvx.trans (Nat.cast_le.mpr (by omega))
      exact ⟨⟨x', hvx', rfl⟩, x', rfl, hvx⟩
  · induction x using Sym2.ind with
    | _ a b =>
      simp only [subViewB, view, Finset.mem_filter, mkSlocalView_ballEdges, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, he, hmap⟩, hball⟩
        induction e using Sym2.ind with
        | _ w₁ w₂ =>
          rw [mem_ballEdgesFinset_mk] at he
          change s(id w₁, id w₂) = s(a, b) at hmap
          have h1 : view.toGraph.edist view.centerId (id w₁) ≤ tB :=
            hball (id w₁) (by rw [← hmap]; exact Sym2.mem_mk_left _ _)
          have h2 : view.toGraph.edist view.centerId (id w₂) ≤ tB :=
            hball (id w₂) (by rw [← hmap]; exact Sym2.mem_mk_right _ _)
          obtain ⟨w₁', hw₁', hd₁⟩ := (hedist_iff (id w₁)).1 h1
          obtain ⟨w₂', hw₂', hd₂⟩ := (hedist_iff (id w₂)).1 h2
          rw [hid hw₁'] at hd₁
          rw [hid hw₂'] at hd₂
          exact ⟨s(w₁, w₂), mem_ballEdgesFinset_mk.2 ⟨he.1, hd₁, hd₂⟩, hmap⟩
      · rintro ⟨e, he, hmap⟩
        induction e using Sym2.ind with
        | _ w₁ w₂ =>
          rw [mem_ballEdgesFinset_mk] at he
          change s(id w₁, id w₂) = s(a, b) at hmap
          have hv1 : G.edist v w₁ ≤ (tA + 2 * tB : ℕ) :=
            he.2.1.trans (Nat.cast_le.mpr (by omega))
          have hv2 : G.edist v w₂ ≤ (tA + 2 * tB : ℕ) :=
            he.2.2.trans (Nat.cast_le.mpr (by omega))
          refine ⟨⟨s(w₁, w₂), mem_ballEdgesFinset_mk.2 ⟨he.1, hv1, hv2⟩, hmap⟩, fun z hz => ?_⟩
          rw [← hmap, Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact (hedist_iff (id w₁)).2 ⟨w₁, rfl, he.2.1⟩
          · exact (hedist_iff (id w₂)).2 ⟨w₂, rfl, he.2.2⟩
  · dsimp only [subViewB]
    by_cases hx : view.toGraph.edist view.centerId x ≤ tB
    · simp only [hx, ↓reduceIte]
      obtain ⟨w, rfl, hdw⟩ := (hedist_iff x).1 hx
      have hdw' : G.edist v w ≤ (tA + 2 * tB : ℕ) := hdw.trans (Nat.cast_le.mpr (by omega))
      rw [mkSlocalView_nodeInput_id hid inp memC (tA + 2 * tB) hdw', htot w hdw,
        mkSlocalView_nodeInput_id hid (fun u => (inp u, A.output (stateA u))) memB tB hdw]
    · simp only [hx, ↓reduceIte]
      have hnot :
          x ∉ (mkSlocalView G id (fun u => (inp u, A.output (stateA u))) memB tB v).ballIds := by
        rw [mkSlocalView_ballIds, Finset.mem_image]
        rintro ⟨w, hw, rfl⟩
        exact hx ((hedist_iff (id w)).2 ⟨w, rfl, mem_ballFinset.1 hw⟩)
      rw [mkSlocalView_nodeInput_of_not_mem _ memB tB hnot]
  · dsimp only [subViewB]
    by_cases hx : view.toGraph.edist view.centerId x ≤ tB
    · simp only [hx, ↓reduceIte]
      obtain ⟨w, rfl, hdw⟩ := (hedist_iff x).1 hx
      have hdw' : G.edist v w ≤ (tA + 2 * tB : ℕ) := hdw.trans (Nat.cast_le.mpr (by omega))
      rw [mkSlocalView_nodeState_id hid inp memC (tA + 2 * tB) hdw', hmem w hdw,
        mkSlocalView_nodeState_id hid (fun u => (inp u, A.output (stateA u))) memB tB hdw]
    · simp only [hx, ↓reduceIte]
      have hnot :
          x ∉ (mkSlocalView G id (fun u => (inp u, A.output (stateA u))) memB tB v).ballIds := by
        rw [mkSlocalView_ballIds, Finset.mem_image]
        rintro ⟨w, hw, rfl⟩
        exact hx ((hedist_iff (id w)).2 ⟨w, rfl, mem_ballFinset.1 hw⟩)
      rw [mkSlocalView_nodeState_of_not_mem _ memB tB hnot]

/-- Build the exact list of vertices in `ballFinset G v tB`, ordered by increasing `id`. -/
private noncomputable def ballVertsSorted {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (id : V → ℕ) (tB : ℕ) (v : V) : List V := by
  classical
  exact (((ballFinset G v tB).image id).sort (· ≤ ·)).map (Function.invFun id)

private lemma ballVertsSorted_map_id {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {id : V → ℕ} (hid : Function.Injective id) (tB : ℕ) (v : V) :
    (ballVertsSorted G id tB v).map id = ((ballFinset G v tB).image id).sort (· ≤ ·) := by
  classical
  simp only [ballVertsSorted, List.map_map]
  rw [List.map_congr_left (g := _root_.id) fun k hk => ?_, List.map_id]
  rw [Finset.mem_sort, Finset.mem_image] at hk
  obtain ⟨u, _, rfl⟩ := hk
  exact congrArg id (Function.leftInverse_invFun hid u)

private lemma ballVertsSorted_nodup {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {id : V → ℕ} (hid : Function.Injective id) (tB : ℕ) (v : V) :
    (ballVertsSorted G id tB v).Nodup := by
  have hmap : ((ballVertsSorted G id tB v).map id).Nodup := by
    rw [ballVertsSorted_map_id hid]
    exact Finset.sort_nodup _ (· ≤ ·)
  exact List.Nodup.of_map id hmap

private lemma mem_ballVertsSorted {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {id : V → ℕ} (hid : Function.Injective id) (tB : ℕ) (v u : V) :
    u ∈ ballVertsSorted G id tB v ↔ G.edist v u ≤ tB := by
  classical
  constructor
  · intro hu
    have hmem : id u ∈ (ballVertsSorted G id tB v).map id := List.mem_map_of_mem hu
    rw [ballVertsSorted_map_id hid, Finset.mem_sort, Finset.mem_image] at hmem
    obtain ⟨w, hw, heq⟩ := hmem
    rw [← hid heq]
    exact mem_ballFinset.1 hw
  · intro hdu
    have hmem : id u ∈ ((ballFinset G v tB).image id).sort (· ≤ ·) := by
      rw [Finset.mem_sort]
      exact Finset.mem_image_of_mem id (mem_ballFinset.2 hdu)
    have hinv : Function.invFun id (id u) = u := Function.leftInverse_invFun hid u
    rw [← hinv]
    exact List.mem_map_of_mem hmem

/-- Chronological list of vertices whose `A`-state has been computed after processing the first `k`
nodes in processing order `π`. -/
private noncomputable def simOrderAt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (id : V → ℕ) (tB : ℕ) (π : Fin (Fintype.card V) ≃ V) : ℕ → List V
  | 0 => []
  | k + 1 =>
    if hk : k < Fintype.card V then
      let prev := simOrderAt G id tB π k
      let v := π ⟨k, hk⟩
      prev ++ (ballVertsSorted G id tB v).filter fun u => decide (u ∉ prev)
    else
      simOrderAt G id tB π k

private lemma simOrderAt_nodup {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id) (tB : ℕ)
    (π : Fin (Fintype.card V) ≃ V) (k : ℕ) :
    (simOrderAt G id tB π k).Nodup := by
  induction k with
  | zero => simp [simOrderAt]
  | succ k ih =>
    simp only [simOrderAt]
    split_ifs with hk
    · rw [List.nodup_append]
      refine ⟨ih, (ballVertsSorted_nodup hid tB _).filter _, fun x hx y hy => ?_⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hy
      rintro rfl
      exact hy.2 hx
    · exact ih

private lemma simOrderAt_prefix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (id : V → ℕ) (tB : ℕ) (π : Fin (Fintype.card V) ≃ V) {k m : ℕ}
    (hkm : k ≤ m) :
    simOrderAt G id tB π k <+: simOrderAt G id tB π m := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this
    exact List.prefix_rfl
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; exact List.prefix_rfl
    · have hkm' : k ≤ m := by omega
      refine (ih hkm').trans ?_
      simp only [simOrderAt]
      split_ifs with hm
      · exact List.prefix_append _ _
      · exact List.prefix_rfl

private lemma mem_simOrderAt_card {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id) (tB : ℕ)
    (π : Fin (Fintype.card V) ≃ V) (v : V) :
    v ∈ simOrderAt G id tB π (Fintype.card V) := by
  have hk : (π.symm v).val < Fintype.card V := (π.symm v).isLt
  have hmem_succ : v ∈ simOrderAt G id tB π ((π.symm v).val + 1) := by
    simp only [simOrderAt, hk, ↓reduceDIte, List.mem_append, List.mem_filter, decide_eq_true_eq]
    by_cases hp : v ∈ simOrderAt G id tB π (π.symm v).val
    · exact Or.inl hp
    · right
      refine ⟨?_, hp⟩
      have hv_eq : π ⟨(π.symm v).val, hk⟩ = v := by simp
      rw [hv_eq, mem_ballVertsSorted hid]
      simp
  exact (simOrderAt_prefix G id tB π (by omega : (π.symm v).val + 1 ≤ Fintype.card V)).subset
    hmem_succ

private lemma simOrderAt_card_length {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id) (tB : ℕ)
    (π : Fin (Fintype.card V) ≃ V) :
    (simOrderAt G id tB π (Fintype.card V)).length = Fintype.card V := by
  have hnd := simOrderAt_nodup G hid tB π (Fintype.card V)
  have htoFinset : (simOrderAt G id tB π (Fintype.card V)).toFinset = Finset.univ := by
    ext v
    simp [mem_simOrderAt_card G hid tB π v]
  rw [← List.toFinset_card_of_nodup hnd, htoFinset, Finset.card_univ]

/-- Turn the full chronological list `simOrderAt G id tB π (Fintype.card V)` into a permutation
`Fin (Fintype.card V) ≃ V`. -/
private noncomputable def buildOrderA {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id) (tB : ℕ)
    (π : Fin (Fintype.card V) ≃ V) : Fin (Fintype.card V) ≃ V :=
  let L := simOrderAt G id tB π (Fintype.card V)
  have hlen : L.length = Fintype.card V := simOrderAt_card_length G hid tB π
  have hnd : L.Nodup := simOrderAt_nodup G hid tB π (Fintype.card V)
  Equiv.ofBijective (fun i : Fin (Fintype.card V) => L[i.val]'(by omega)) <| by
    refine ⟨fun i j hij => ?_, fun v => ?_⟩
    · have := (List.Nodup.getElem_inj_iff hnd).1 hij
      exact Fin.ext this
    · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 (mem_simOrderAt_card G hid tB π v)
      exact ⟨⟨idx, hlen ▸ hidx⟩, hget⟩

private lemma buildOrderA_apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id) (tB : ℕ)
    (π : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    buildOrderA G hid tB π i =
      (simOrderAt G id tB π (Fintype.card V))[i.val]'(by
        rw [simOrderAt_card_length G hid tB π]; exact i.isLt) :=
  rfl

private lemma buildOrderA_prefix_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id) (tB : ℕ)
    (π : Fin (Fintype.card V) ≃ V) {pre : List V}
    (hpre : pre <+: simOrderAt G id tB π (Fintype.card V)) (x : V) :
    ((buildOrderA G hid tB π).symm x).val < pre.length ↔ x ∈ pre := by
  set L := simOrderAt G id tB π (Fintype.card V)
  set πA := buildOrderA G hid tB π
  have hlen : L.length = Fintype.card V := simOrderAt_card_length G hid tB π
  have hnd : L.Nodup := simOrderAt_nodup G hid tB π (Fintype.card V)
  obtain ⟨suf, hsuf⟩ := hpre
  have hget : L[(πA.symm x).val]'(by omega) = x :=
    (buildOrderA_apply G hid tB π (πA.symm x)).symm.trans (πA.apply_symm_apply x)
  constructor
  · intro hlt
    have hpre_get : pre[(πA.symm x).val]'hlt = x := by
      have h1 : (pre ++ suf)[(πA.symm x).val]'(by rw [hsuf]; omega) = pre[(πA.symm x).val]'hlt :=
        List.getElem_append_left hlt
      have hget' : (pre ++ suf)[(πA.symm x).val]'(by rw [hsuf]; omega) = x := by
        simpa [hsuf] using hget
      exact h1.symm.trans hget'
    rw [← hpre_get]
    exact List.getElem_mem hlt
  · intro hx
    obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.1 hx
    have hidx_L : idx < L.length := by rw [← hsuf, List.length_append]; omega
    have hget_idx : L[idx]'hidx_L = x := by
      have h1 : (pre ++ suf)[idx]'(by rw [hsuf]; exact hidx_L) = pre[idx]'hidx :=
        List.getElem_append_left hidx
      simpa [hsuf] using h1.trans hidx_eq
    have heq_idx : (πA.symm x).val = idx :=
      (List.Nodup.getElem_inj_iff hnd).1 (hget.trans hget_idx.symm)
    omega

private lemma buildOrderA_next_idx {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id) (tB : ℕ)
    (π : Fin (Fintype.card V) ≃ V) {pre : List V} {u : V}
    (hpre : pre ++ [u] <+: simOrderAt G id tB π (Fintype.card V)) :
    ((buildOrderA G hid tB π).symm u).val = pre.length := by
  set L := simOrderAt G id tB π (Fintype.card V)
  set πA := buildOrderA G hid tB π
  have hlen : L.length = Fintype.card V := simOrderAt_card_length G hid tB π
  have hnd : L.Nodup := simOrderAt_nodup G hid tB π (Fintype.card V)
  obtain ⟨suf, hsuf⟩ := hpre
  have hlt_L : pre.length < L.length := by
    rw [← hsuf, List.length_append, List.length_append]
    simp
    omega
  have hget_pre : L[pre.length]'hlt_L = u := by
    have h1 : ((pre ++ [u]) ++ suf)[pre.length]'(by rw [hsuf]; exact hlt_L) =
        (pre ++ [u])[pre.length]'(by simp) :=
      List.getElem_append_left (by simp)
    have h2 : (pre ++ [u])[pre.length]'(by simp) = u := by simp
    simpa [hsuf] using h1.trans h2
  have hget_u : L[(πA.symm u).val]'(by omega) = u :=
    (buildOrderA_apply G hid tB π (πA.symm u)).symm.trans (πA.apply_symm_apply u)
  exact (List.Nodup.getElem_inj_iff hnd).1 (hget_u.trans hget_pre.symm)

/-- Entries already recorded in `loc` (and matching `tot`) are preserved throughout `simFoldA`. -/
private lemma simFoldA_preserves {I S₁ O₁ S₂ : Type*} (A : SlocalAlgorithm I S₁ O₁)
    (view : SlocalView I (S₂ × (ℕ → Option S₁))) (tA : ℕ) :
    ∀ (l : List ℕ) (tot loc : ℕ → Option S₁),
      (∀ k s, loc k = some s → tot k = some s) →
      ∀ k s, loc k = some s → (simFoldA A view tA l (tot, loc)).2 k = some s
  | [], _, _, _, _, _, hk => hk
  | a :: as, tot, loc, hsub, k, s, hk => by
    dsimp only [simFoldA]
    cases ht : tot a with
    | some _ => exact simFoldA_preserves A view tA as tot loc hsub k s hk
    | none =>
      have hne : k ≠ a := by
        rintro rfl
        have := hsub k s hk
        rw [ht] at this
        cases this
      refine simFoldA_preserves A view tA as _ _ ?_ k s (by simp [hne, hk])
      intro m sm hm
      split_ifs at hm ⊢ with hma
      · exact hm
      · exact hsub m sm hm

/-- Step-by-step invariant for `simFoldA` along a suffix `rem` of `ballVertsSorted G id tB v`. -/
private lemma simFoldA_invariant {V I S₁ O₁ S₂ : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {id : V → ℕ} (hid : Function.Injective id)
    (A : SlocalAlgorithm I S₁ O₁) (inp : V → I)
    (π : Fin (Fintype.card V) ≃ V) (tB : ℕ) (v : V)
    (memC : V → Option (S₂ × (ℕ → Option S₁)))
    (rem : List V) (hrem_ball : ∀ u ∈ rem, G.edist v u ≤ tB) (hrem_nd : rem.Nodup)
    (pre : List V)
    (hpre_pref : pre ++ rem.filter (fun u => decide (u ∉ pre)) <+:
      simOrderAt G id tB π (Fintype.card V))
    (tot loc : ℕ → Option S₁)
    (hloc_sub : ∀ k s, loc k = some s → tot k = some s)
    (htot : ∀ x : V, G.edist v x ≤ (A.locality (Fintype.card V) + tB : ℕ) →
      tot (id x) = A.memAt G id inp (buildOrderA G hid tB π) pre.length x)
    (hloc_dom : ∀ k s, loc k = some s →
      ∃ x : V, id x = k ∧ G.edist v x ≤ tB ∧ x ∈ pre ∧
        s = A.finalState G id inp (buildOrderA G hid tB π) x) :
    let tA := A.locality (Fintype.card V)
    let view := mkSlocalView G id inp memC (tA + 2 * tB) v
    let res := simFoldA A view tA (rem.map id) (tot, loc)
    let post := pre ++ rem.filter (fun u => decide (u ∉ pre))
    (∀ x : V, G.edist v x ≤ (tA + tB : ℕ) →
      res.1 (id x) = A.memAt G id inp (buildOrderA G hid tB π) post.length x) ∧
    (∀ x : V, x ∈ rem → x ∉ pre →
      res.2 (id x) = some (A.finalState G id inp (buildOrderA G hid tB π) x)) ∧
    (∀ k s, res.2 k = some s →
      (loc k = some s) ∨
        ∃ x : V, id x = k ∧ x ∈ rem ∧ x ∉ pre ∧
          s = A.finalState G id inp (buildOrderA G hid tB π) x) := by
  set tA := A.locality (Fintype.card V)
  set πA := buildOrderA G hid tB π
  set view := mkSlocalView G id inp memC (tA + 2 * tB) v
  induction rem generalizing pre tot loc with
  | nil =>
    refine ⟨fun x hx => by simpa [simFoldA] using htot x hx, fun x hx => by simp at hx,
      fun k s h => Or.inl h⟩
  | cons u rest ih =>
    have hvu : G.edist v u ≤ tB := hrem_ball u (List.mem_cons_self ..)
    have hrest_ball : ∀ w ∈ rest, G.edist v w ≤ tB :=
      fun w hw => hrem_ball w (List.mem_cons_of_mem u hw)
    have hnd_pair := List.nodup_cons.1 hrem_nd
    have hu_not_rest : u ∉ rest := hnd_pair.1
    have hrest_nd : rest.Nodup := hnd_pair.2
    have hvu_ab : G.edist v u ≤ (tA + tB : ℕ) := hvu.trans (Nat.cast_le.mpr (by omega))
    have hpre_pref' : pre <+: simOrderAt G id tB π (Fintype.card V) :=
      (List.prefix_append pre _).trans hpre_pref
    have htot_u : tot (id u) = A.memAt G id inp πA pre.length u := htot u hvu_ab
    by_cases hu_in : u ∈ pre
    · have hidx_lt : (πA.symm u).val < pre.length :=
        (buildOrderA_prefix_iff G hid tB π hpre_pref' u).2 hu_in
      have htot_some : tot (id u) = some (A.finalState G id inp πA u) := by
        rw [htot_u, A.memAt_eq_some_finalState G id inp πA hidx_lt]
      have hfilt_eq : (u :: rest).filter (fun w => decide (w ∉ pre)) =
          rest.filter (fun w => decide (w ∉ pre)) := by
        simp [hu_in]
      have hpref_rest : pre ++ rest.filter (fun w => decide (w ∉ pre)) <+:
          simOrderAt G id tB π (Fintype.card V) := by
        rwa [← hfilt_eq]
      obtain ⟨h1, h2, h3⟩ :=
        ih hrest_ball hrest_nd pre hpref_rest tot loc hloc_sub hloc_dom htot
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [List.map_cons, simFoldA, htot_some, hfilt_eq]
        exact h1 x hx
      · intro x hx hx_not
        have hx_rest : x ∈ rest := by
          rcases List.mem_cons.1 hx with rfl | hr
          · exact absurd hu_in hx_not
          · exact hr
        simpa [simFoldA, htot_some] using h2 x hx_rest hx_not
      · intro k s hs
        simp only [List.map_cons, simFoldA, htot_some] at hs
        rcases h3 k s hs with hloc_s | ⟨x, hxk, hxr, hxnp, hxs⟩
        · exact Or.inl hloc_s
        · exact Or.inr ⟨x, hxk, List.mem_cons_of_mem u hxr, hxnp, hxs⟩
    · have hidx_ge : pre.length ≤ (πA.symm u).val :=
        le_of_not_gt fun hlt => hu_in ((buildOrderA_prefix_iff G hid tB π hpre_pref' u).1 hlt)
      have htot_none : tot (id u) = none := by
        rw [htot_u, A.memAt_eq_none_of_le G id inp πA hidx_ge]
      have hfilt_eq : (u :: rest).filter (fun w => decide (w ∉ pre)) =
          u :: rest.filter (fun w => decide (w ∉ pre)) := by
        simp [hu_in]
      have hfilt_rest_eq : rest.filter (fun w => decide (w ∉ pre)) =
          rest.filter (fun w => decide (w ∉ pre ++ [u])) := by
        refine List.filter_congr fun w hw => ?_
        have hwu : w ≠ u := fun h => hu_not_rest (h ▸ hw)
        simp [hwu]
      have hpost_eq : pre ++ (u :: rest).filter (fun w => decide (w ∉ pre)) =
          (pre ++ [u]) ++ rest.filter (fun w => decide (w ∉ pre ++ [u])) := by
        rw [hfilt_eq, hfilt_rest_eq, List.append_assoc, List.singleton_append]
      have hpref_next : (pre ++ [u]) ++ rest.filter (fun w => decide (w ∉ pre ++ [u])) <+:
          simOrderAt G id tB π (Fintype.card V) := by
        rwa [← hpost_eq]
      have hpref_u : pre ++ [u] <+: simOrderAt G id tB π (Fintype.card V) :=
        (List.prefix_append (pre ++ [u]) _).trans hpref_next
      have hidx_eq : (πA.symm u).val = pre.length :=
        buildOrderA_next_idx G hid tB π hpref_u
      have hview_eq : subViewA view tA tot (id u) =
          mkSlocalView G id inp (A.memAt G id inp πA (πA.symm u).val) tA u := by
        rw [hidx_eq]
        refine subViewA_eq_mkSlocalView hid inp memC (A.memAt G id inp πA pre.length) hvu tot ?_
        intro x hux
        have hvx : G.edist v x ≤ (tA + tB : ℕ) := by
          calc G.edist v x
              ≤ G.edist v u + G.edist u x := G.edist_triangle
            _ ≤ (tB : ℕ∞) + (tA : ℕ∞) := add_le_add hvu hux
            _ = ((tA + tB : ℕ) : ℕ∞) := by norm_cast; omega
        exact htot x hvx
      let sA := A.step (subViewA view tA tot (id u))
      have hsA_eq : sA = A.finalState G id inp πA u := by
        dsimp only [sA]
        rw [hview_eq, ← A.finalState_eq]
      let tot' := fun k => if k = id u then some sA else tot k
      let loc' := fun k => if k = id u then some sA else loc k
      have htot' : ∀ x : V, G.edist v x ≤ (tA + tB : ℕ) →
          tot' (id x) = A.memAt G id inp πA (pre ++ [u]).length x := by
        intro x hx
        have hlen_succ : (pre ++ [u]).length = pre.length + 1 := by simp
        rw [hlen_succ]
        dsimp only [tot']
        by_cases hxu : x = u
        · subst hxu
          simp only [↓reduceIte, hsA_eq]
          rw [A.memAt_eq_some_finalState G id inp πA (by omega)]
        · have hid_ne : id x ≠ id u := fun h => hxu (hid h)
          simp only [hid_ne, ↓reduceIte]
          rw [htot x hx]
          by_cases hxp : x ∈ pre
          · have hlt : (πA.symm x).val < pre.length :=
              (buildOrderA_prefix_iff G hid tB π hpre_pref' x).2 hxp
            rw [A.memAt_eq_some_finalState G id inp πA hlt,
              A.memAt_eq_some_finalState G id inp πA (by omega)]
          · have hxp' : x ∉ pre ++ [u] := by simp [hxp, hxu]
            have hge1 : pre.length ≤ (πA.symm x).val :=
              le_of_not_gt fun hlt => hxp ((buildOrderA_prefix_iff G hid tB π hpre_pref' x).1 hlt)
            have hge2 : pre.length + 1 ≤ (πA.symm x).val := by
              have := le_of_not_gt fun hlt =>
                hxp' ((buildOrderA_prefix_iff G hid tB π hpref_u x).1 hlt)
              simpa using this
            rw [A.memAt_eq_none_of_le G id inp πA hge1, A.memAt_eq_none_of_le G id inp πA hge2]
      have hloc'_dom : ∀ k s, loc' k = some s →
          ∃ x : V, id x = k ∧ G.edist v x ≤ tB ∧ x ∈ pre ++ [u] ∧
            s = A.finalState G id inp πA x := by
        intro k s hk
        dsimp only [loc'] at hk
        split_ifs at hk with hku
        · cases hk
          exact ⟨u, hku.symm, hvu, by simp, hsA_eq⟩
        · obtain ⟨x, hxk, hvx, hxp, hxs⟩ := hloc_dom k s hk
          exact ⟨x, hxk, hvx, List.mem_append_left [u] hxp, hxs⟩
      have hloc'_sub : ∀ k s, loc' k = some s → tot' k = some s := by
        intro k s hk
        dsimp only [loc', tot'] at hk ⊢
        split_ifs at hk ⊢ with hku
        · exact hk
        · exact hloc_sub k s hk
      obtain ⟨h1, h2, h3⟩ :=
        ih hrest_ball hrest_nd (pre ++ [u]) hpref_next tot' loc' hloc'_sub hloc'_dom htot'
      have hres_eq : simFoldA A view tA ((u :: rest).map id) (tot, loc) =
          simFoldA A view tA (rest.map id) (tot', loc') := by
        simp [simFoldA, htot_none, tot', loc', sA]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [hres_eq, hpost_eq]
        exact h1 x hx
      · intro x hx hx_not
        rw [hres_eq]
        rcases List.mem_cons.1 hx with rfl | hx_rest
        · rw [← hsA_eq]
          exact simFoldA_preserves A view tA (rest.map id) tot' loc' hloc'_sub (id x) sA
            (by simp [loc'])
        · have hx_not' : x ∉ pre ++ [u] := by
            simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨hx_not, fun h => hu_not_rest (h ▸ hx_rest)⟩
          exact h2 x hx_rest hx_not'
      · intro k s hs
        rw [hres_eq] at hs
        rcases h3 k s hs with hloc'_s | ⟨x, hxk, hxr, hxnp, hxs⟩
        · dsimp only [loc'] at hloc'_s
          split_ifs at hloc'_s with hku
          · cases hloc'_s
            exact Or.inr ⟨u, hku.symm, List.mem_cons_self .., hu_in, hsA_eq⟩
          · exact Or.inl hloc'_s
        · exact Or.inr ⟨x, hxk, List.mem_cons_of_mem u hxr,
            fun h => hxnp (List.mem_append_left [u] h), hxs⟩

/-! ### Main simulation equivalence (Lemma 5) -/

/-- **Lemma 5 (``, `main.tex:350-366`)**:
For every finite graph `G`, injective ID assignment `id`, input labeling `inp`, and adversarial
processing order `π`, there exists a valid processing order `π_A` for `A` such that running
`slocalCompose A B` in order `π` produces the exact same output at every node as running `B` in
order `π` on the outputs produced by `A` in order `π_A`. -/
theorem slocalCompose_equiv {V I S₁ O₁ S₂ O₂ : Type*} [Fintype V]
    (A : SlocalAlgorithm I S₁ O₁) (B : SlocalAlgorithm (I × O₁) S₂ O₂)
    (G : SimpleGraph V) (id : V → ℕ) (hid : Function.Injective id)
    (inp : V → I) (π : Fin (Fintype.card V) ≃ V) :
    ∃ πA : Fin (Fintype.card V) ≃ V,
      (slocalCompose A B).run G id inp π =
        B.run G id (fun v => (inp v, A.run G id inp πA v)) π := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · refine ⟨π, ?_⟩
    funext v
    exact isEmptyElim v
  set tA := A.locality (Fintype.card V)
  set tB := B.locality (Fintype.card V)
  set C := slocalCompose A B
  set πA := buildOrderA G hid tB π
  let inpB : V → I × O₁ := fun v => (inp v, A.run G id inp πA v)
  have hinv : ∀ k : ℕ, k ≤ Fintype.card V →
      (∀ (w : V) (p : S₂ × (ℕ → Option S₁)) (m : ℕ) (sA : S₁),
        C.memAt G id inp π k w = some p → p.2 m = some sA →
          ∃ x : V, id x = m ∧ G.edist w x ≤ tB ∧ x ∈ simOrderAt G id tB π k ∧
            sA = A.finalState G id inp πA x) ∧
      (∀ x : V, x ∈ simOrderAt G id tB π k →
        ∃ w : V, (π.symm w).val < k ∧ G.edist w x ≤ tB ∧
          ∃ p : S₂ × (ℕ → Option S₁),
            C.memAt G id inp π k w = some p ∧ p.2 (id x) = some (A.finalState G id inp πA x)) ∧
      (∀ w : V, (C.memAt G id inp π k w).map Prod.fst = B.memAt G id inpB π k w) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun w p m sA h => ?_, fun x hx => ?_, fun w => ?_⟩
      · rw [C.memAt_zero] at h; cases h
      · simp [simOrderAt] at hx
      · rw [C.memAt_zero, B.memAt_zero]; rfl
    | succ k ih =>
      intro hk_le
      have hk : k < Fintype.card V := by omega
      obtain ⟨hdom, hcomp, hBmem⟩ := ih (by omega)
      set v := π ⟨k, hk⟩
      set mC := C.memAt G id inp π k
      set view := mkSlocalView G id inp mC (tA + 2 * tB) v
      have hlocC : C.locality (Fintype.card V) = tA + 2 * tB := slocalCompose_locality A B _
      have hview_eq : mkSlocalView G id inp mC (C.locality (Fintype.card V)) v = view := by
        rw [hlocC]
      have hlookup : ∀ x : V, G.edist v x ≤ (tA + tB : ℕ) →
          lookupViewCache view (id x) =
            A.memAt G id inp πA (simOrderAt G id tB π k).length x := by
        intro x hvx
        have hpref_k : simOrderAt G id tB π k <+: simOrderAt G id tB π (Fintype.card V) :=
          simOrderAt_prefix G id tB π (by omega)
        by_cases hx_in : x ∈ simOrderAt G id tB π k
        · obtain ⟨w, hw_lt, hwx, p, hmw, hp_x⟩ := hcomp x hx_in
          have hvw : G.edist v w ≤ (tA + 2 * tB : ℕ) := by
            calc G.edist v w
                ≤ G.edist v x + G.edist x w := G.edist_triangle
              _ ≤ ((tA + tB : ℕ) : ℕ∞) + (tB : ℕ∞) :=
                  add_le_add hvx (by rwa [SimpleGraph.edist_comm])
              _ = ((tA + 2 * tB : ℕ) : ℕ∞) := by norm_cast; omega
          have hw_ball : id w ∈ view.ballIds := by
            rw [mkSlocalView_ballIds]
            exact Finset.mem_image_of_mem id (mem_ballFinset.2 hvw)
          have hw_st : view.nodeState (id w) = some p := by
            rw [mkSlocalView_nodeState_id hid inp mC (tA + 2 * tB) hvw]
            exact hmw
          have hlt_idx : (πA.symm x).val < (simOrderAt G id tB π k).length :=
            (buildOrderA_prefix_iff G hid tB π hpref_k x).2 hx_in
          rw [A.memAt_eq_some_finalState G id inp πA hlt_idx]
          refine lookupViewCache_eq_some ⟨id w, hw_ball, p, hw_st, hp_x⟩ ?_
          intro wId hwId p' s' hst' hp'
          rw [mkSlocalView_ballIds, Finset.mem_image] at hwId
          obtain ⟨w', hw'b, rfl⟩ := hwId
          rw [mkSlocalView_nodeState_id hid inp mC (tA + 2 * tB) (mem_ballFinset.1 hw'b)] at hst'
          obtain ⟨x', hx'id, _, _, hs'⟩ := hdom w' p' (id x) s' hst' hp'
          rw [hid hx'id] at hs'
          exact hs'
        · have hge_idx : (simOrderAt G id tB π k).length ≤ (πA.symm x).val :=
            le_of_not_gt fun hlt => hx_in ((buildOrderA_prefix_iff G hid tB π hpref_k x).1 hlt)
          rw [A.memAt_eq_none_of_le G id inp πA hge_idx]
          refine lookupViewCache_eq_none fun wId hwId p hst => ?_
          rw [mkSlocalView_ballIds, Finset.mem_image] at hwId
          obtain ⟨w', hw'b, rfl⟩ := hwId
          rw [mkSlocalView_nodeState_id hid inp mC (tA + 2 * tB) (mem_ballFinset.1 hw'b)] at hst
          cases hp : p.2 (id x) with
          | none => rfl
          | some s' =>
            obtain ⟨x', hx'id, _, hx'_in, _⟩ := hdom w' p (id x) s' hst hp
            rw [hid hx'id] at hx'_in
            exact absurd hx'_in hx_in
      have huList_eq :
          (view.ballIds.filter fun uId => view.toGraph.edist view.centerId uId ≤ tB).sort (· ≤ ·) =
            (ballVertsSorted G id tB v).map id := by
        rw [ballVertsSorted_map_id hid]
        congr 1
        ext uId
        simp only [view, Finset.mem_filter, mkSlocalView_ballIds, Finset.mem_image, mem_ballFinset,
          mkSlocalView_centerId]
        have hr : 0 + tB ≤ tA + 2 * tB := by omega
        have hv0 : G.edist v v ≤ (0 : ℕ) := by simp
        rw [mkSlocalView_toGraph_edist_le_iff hid inp mC hr hv0 uId]
        constructor
        · rintro ⟨_, u, rfl, hdu⟩
          exact ⟨u, hdu, rfl⟩
        · rintro ⟨u, hdu, rfl⟩
          exact ⟨⟨u, hdu.trans (Nat.cast_le.mpr (by omega)), rfl⟩, u, rfl, hdu⟩
      have hord_succ : simOrderAt G id tB π (k + 1) =
          simOrderAt G id tB π k ++
            (ballVertsSorted G id tB v).filter (fun u => decide (u ∉ simOrderAt G id tB π k)) := by
        simp [simOrderAt, hk, v]
      have hpref_succ : simOrderAt G id tB π k ++
          (ballVertsSorted G id tB v).filter (fun u => decide (u ∉ simOrderAt G id tB π k)) <+:
          simOrderAt G id tB π (Fintype.card V) := by
        rw [← hord_succ]
        exact simOrderAt_prefix G id tB π hk_le
      obtain ⟨hres1, hres2, hres3⟩ := simFoldA_invariant G hid A inp π tB v mC
        (ballVertsSorted G id tB v)
        (fun u hu => (mem_ballVertsSorted hid tB v u).1 hu)
        (ballVertsSorted_nodup hid tB v)
        (simOrderAt G id tB π k) hpref_succ
        (lookupViewCache view) (fun _ => none) (fun _ _ h => by cases h) hlookup
        (fun _ _ h => by cases h)
      set res := simFoldA A view tA ((ballVertsSorted G id tB v).map id)
        (lookupViewCache view, fun _ => none)
      have hstepC : C.step view = (B.step (subViewB A view tB res.1), res.2) := by
        dsimp only [C, slocalCompose]
        have hord_eq : view.graphOrder = Fintype.card V := mkSlocalView_graphOrder ..
        simp only [hord_eq, tA, tB, huList_eq, res]
      have hBview : subViewB A view tB res.1 =
          mkSlocalView G id inpB (B.memAt G id inpB π k) tB v := by
        have hinpB_eq : inpB = fun u => (inp u, A.output (A.finalState G id inp πA u)) :=
          funext fun u => by simp [inpB, A.run_eq]
        rw [hinpB_eq]
        refine subViewB_eq_mkSlocalView hid A inp (A.finalState G id inp πA) mC
          (B.memAt G id _ π k) res.1 ?_ ?_
        · intro u hvu
          have hvu_ab : G.edist v u ≤ (tA + tB : ℕ) := hvu.trans (Nat.cast_le.mpr (by omega))
          rw [hres1 u hvu_ab]
          have hu_in : u ∈ simOrderAt G id tB π (k + 1) := by
            rw [hord_succ, List.mem_append, List.mem_filter]
            by_cases hprev : u ∈ simOrderAt G id tB π k
            · exact Or.inl hprev
            · exact Or.inr ⟨(mem_ballVertsSorted hid tB v u).2 hvu, by simp [hprev]⟩
          have hlt : (πA.symm u).val < (simOrderAt G id tB π (k + 1)).length :=
            (buildOrderA_prefix_iff G hid tB π (simOrderAt_prefix G id tB π hk_le) u).2 hu_in
          rw [← hord_succ, A.memAt_eq_some_finalState G id inp πA hlt]
        · intro u _
          rw [← hinpB_eq]
          exact hBmem u
      have hstepB_eq : B.step (subViewB A view tB res.1) =
          B.step (mkSlocalView G id inpB (B.memAt G id inpB π k)
            (B.locality (Fintype.card V)) v) := by
        rw [hBview]
      have hmemC_succ : ∀ w : V, C.memAt G id inp π (k + 1) w =
          if w = v then some (B.step (subViewB A view tB res.1), res.2) else mC w := by
        intro w
        rw [C.memAt_succ_of_lt G id inp π hk w, hview_eq, hstepC]
      refine ⟨?_, ?_, ?_⟩
      · intro w p m sA hmw hp_m
        rw [hmemC_succ w] at hmw
        split_ifs at hmw with hwv
        · subst hwv
          cases hmw
          rcases hres3 m sA hp_m with hnone | ⟨x, hxm, hxr, hxnp, hxs⟩
          · cases hnone
          · have hxv : G.edist v x ≤ tB := (mem_ballVertsSorted hid tB v x).1 hxr
            have hx_in : x ∈ simOrderAt G id tB π (k + 1) := by
              rw [hord_succ, List.mem_append, List.mem_filter]
              exact Or.inr ⟨hxr, by simp [hxnp]⟩
            exact ⟨x, hxm, hxv, hx_in, hxs⟩
        · obtain ⟨x, hxm, hwx, hx_in, hxs⟩ := hdom w p m sA hmw hp_m
          exact ⟨x, hxm, hwx, (simOrderAt_prefix G id tB π (Nat.le_succ k)).subset hx_in, hxs⟩
      · intro x hx
        rw [hord_succ, List.mem_append, List.mem_filter] at hx
        rcases hx with hx_prev | ⟨hx_ball, hx_not⟩
        · obtain ⟨w, hw_lt, hwx, p, hmw, hp_x⟩ := hcomp x hx_prev
          have hw_ne_v : w ≠ v := by
            intro heq
            have := congrArg (fun z => (π.symm z).val) heq
            simp only [v, Equiv.symm_apply_apply] at this
            omega
          refine ⟨w, by omega, hwx, p, ?_, hp_x⟩
          rw [hmemC_succ w]
          simp only [hw_ne_v, ↓reduceIte]
          exact hmw
        · simp only [decide_eq_true_eq] at hx_not
          refine ⟨v, by simp [v], (mem_ballVertsSorted hid tB v x).1 hx_ball,
            (B.step (subViewB A view tB res.1), res.2),
            by rw [hmemC_succ v]; simp only [↓reduceIte], ?_⟩
          exact hres2 x hx_ball hx_not
      · intro w
        rw [hmemC_succ w, B.memAt_succ_of_lt G id inpB π hk w]
        split_ifs with hwv
        · simp only [Option.map_some, hstepB_eq, v]
        · exact hBmem w
  refine ⟨πA, ?_⟩
  funext v
  have hBcard := (hinv (Fintype.card V) le_rfl).2.2 v
  rw [C.memAt_card_eq_some_finalState, B.memAt_card_eq_some_finalState] at hBcard
  simp only [Option.map_some, Option.some.injEq] at hBcard
  rw [C.run_eq, B.run_eq]
  change B.output (C.finalState G id inp π v).1 = B.output (B.finalState G id inpB π v)
  rw [hBcard]

/-- Problem-level corollary of Lemma 5 (``, `main.tex:350-354`):
if `A` always produces outputs satisfying specification `P`, and `B` produces outputs satisfying
`Q` whenever its second input satisfies `P`, then `slocalCompose A B` unconditionally solves `Q`
with locality `A.locality + 2 * B.locality`. -/
theorem slocalCompose_solves {V I S₁ O₁ S₂ O₂ : Type*} [Fintype V]
    (A : SlocalAlgorithm I S₁ O₁) (B : SlocalAlgorithm (I × O₁) S₂ O₂)
    (G : SimpleGraph V) (id : V → ℕ) (hid : Function.Injective id) (inp : V → I)
    (P : (V → O₁) → Prop) (Q : (V → O₂) → Prop)
    (hA : ∀ πA : Fin (Fintype.card V) ≃ V, P (A.run G id inp πA))
    (hB : ∀ (outA : V → O₁), P outA →
      ∀ πB : Fin (Fintype.card V) ≃ V, Q (B.run G id (fun v => (inp v, outA v)) πB))
    (π : Fin (Fintype.card V) ≃ V) :
    Q ((slocalCompose A B).run G id inp π) := by
  obtain ⟨πA, heq⟩ := slocalCompose_equiv A B G id hid inp π
  rw [heq]
  exact hB (A.run G id inp πA) (hA πA) π

end Papers.arxiv_2108_02655
