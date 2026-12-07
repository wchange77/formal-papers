module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Kumar, Mohammad Hossein
   Moghaddam, Andreas Wolfgang, Tommy Svensson, "Path Assignment in Mesh Networks at the Edge of
   Wireless Networks", arXiv:2411.10228 (v1), https://arxiv.org/abs/2411.10228v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10228.MeshNetwork

/-!
# DFS Exploration Tree Construction and Example 1 (Figures 3–4)

This module formalizes the depth-first search (DFS) exploration tree construction from Section III
(`lines 367–439`), Example 1, Figure 3, and Figure 4 of Kumar, Moghaddam, Wolfgang, and Svensson,
*Path Assignment in Mesh Networks at the Edge of Wireless Networks* (`arXiv:2411.10228v1`):

- `SearchTree.nodePaths` and `SearchTree.pruneToCore`: root-to-leaf node sequences and valid-path
  pruning (Section III-C, line 558: "the trees contain only valid paths").
- `MeshTopology.buildRawExplorationTree` and `MeshTopology.buildValidExplorationTree`: general DFS
  exploration tree builder from any mesh topology `M`, neighbor order `nbrOrder`, hop bound `hmax`,
  and user `u`.
- `MeshTopology.buildValidExplorationTree_complete` and
  `MeshTopology.buildValidExplorationTree_sound`: exact soundness and completeness correspondence
  between the root-to-leaf branches of `buildValidExplorationTree` and
  `MeshTopology.IsValidCorePath`.
- Concrete Example 1 / Figures 3–4 trees (`fig3StepA`–`fig3StepE`, `fig4TreeT0`) and the machine-
  checked theorem `buildValidExplorationTree_fig1_u0` proving that running the general DFS builder
  on `fig1Mesh` produces Figure 4's tree `fig4TreeT0` verbatim.

## Main declarations

- `Papers.arxiv_2411_10228.SearchTree.nodePaths`
- `Papers.arxiv_2411_10228.SearchTree.pruneToCore`
- `Papers.arxiv_2411_10228.MeshTopology.buildValidExplorationTree`
- `Papers.arxiv_2411_10228.MeshTopology.buildValidExplorationTree_complete`
- `Papers.arxiv_2411_10228.MeshTopology.buildValidExplorationTree_sound`
- `Papers.arxiv_2411_10228.fig4TreeT0`
- `Papers.arxiv_2411_10228.buildValidExplorationTree_fig1_u0`
-/

public section

namespace Papers.arxiv_2411_10228

open Finset

/-! ### Root-to-Leaf Node Sequences and Valid-Path Pruning -/

namespace SearchTree

variable {α : Type*}

/-- Auxiliary traversal for `SearchTree.nodePaths`. -/
@[expose] def nodePathsList : List (SearchTree α) → List (List α)
  | [] => []
  | t :: ts => nodePaths t ++ nodePathsList ts
where
  /-- All root-to-leaf vertex sequences `[v₀, v₁, ..., v_k]` of a rooted exploration tree. -/
  nodePaths : SearchTree α → List (List α)
    | node a [] => [[a]]
    | node a (c :: cs) => (nodePathsList (c :: cs)).map (a :: ·)

export nodePathsList (nodePaths)

private lemma nodePathsList_eq_flatMap (ts : List (SearchTree α)) :
    nodePathsList ts = ts.flatMap nodePaths := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [nodePathsList, ih]

@[simp]
theorem nodePaths_leaf (a : α) : (node a []).nodePaths = [[a]] := by
  rfl

@[simp]
theorem nodePaths_cons (a : α) (c : SearchTree α) (cs : List (SearchTree α)) :
    (node a (c :: cs)).nodePaths = ((c :: cs).flatMap nodePaths).map (a :: ·) := by
  change (nodePathsList (c :: cs)).map (a :: ·) = _
  rw [nodePathsList_eq_flatMap]

/-- Auxiliary traversal for `SearchTree.pruneToCore`. -/
@[expose] def pruneToCoreList (isCore : α → Bool) :
    List (SearchTree α) → List (SearchTree α)
  | [] => []
  | t :: ts =>
    match pruneToCore isCore t with
    | none => pruneToCoreList isCore ts
    | some t' => t' :: pruneToCoreList isCore ts
where
  /-- Prune a raw DFS exploration tree so that every remaining root-to-leaf branch ends at a
  node satisfying `isCore` (Section III-C, line 558: "the trees contain only valid paths"). -/
  pruneToCore (isCore : α → Bool) : SearchTree α → Option (SearchTree α)
    | node a [] => if isCore a then some (node a []) else none
    | node a (c :: cs) =>
      match pruneToCoreList isCore (c :: cs) with
      | [] => none
      | k :: ks => some (node a (k :: ks))

export pruneToCoreList (pruneToCore)

private lemma pruneToCoreList_eq_filterMap (isCore : α → Bool) (ts : List (SearchTree α)) :
    pruneToCoreList isCore ts = ts.filterMap (pruneToCore isCore) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [pruneToCoreList, List.filterMap_cons]
    cases pruneToCore isCore t <;> simp [ih]

/-- Boolean test checking whether a root-to-leaf vertex sequence ends at a node satisfying
`isCore`. -/
def endsWithCore (isCore : α → Bool) (p : List α) : Bool :=
  match p.getLast? with
  | some x => isCore x
  | none => false

theorem endsWithCore_singleton (isCore : α → Bool) (a : α) :
    endsWithCore isCore [a] = isCore a := by
  rfl

theorem endsWithCore_cons (isCore : α → Bool) (a : α) {q : List α} (hq : q ≠ []) :
    endsWithCore isCore (a :: q) = endsWithCore isCore q := by
  cases q with
  | nil => exact absurd rfl hq
  | cons b bs =>
    unfold endsWithCore
    rw [List.getLast?_cons_cons]

theorem nodePaths_ne_nil_of_mem {T : SearchTree α} {p : List α} (hp : p ∈ T.nodePaths) :
    p ≠ [] := by
  cases T with
  | node a cs =>
    cases cs with
    | nil =>
      simp only [nodePaths_leaf, List.mem_singleton] at hp
      subst hp
      simp
    | cons c cs' =>
      simp only [nodePaths_cons, List.mem_map] at hp
      rcases hp with ⟨q, _, rfl⟩
      simp

/-- Exact characterization of `pruneToCore` on root-to-leaf node paths: pruning retains precisely
the branches whose leaf satisfies `isCore`. -/
theorem pruneToCore_nodePaths (isCore : α → Bool) (T : SearchTree α) :
    match T.pruneToCore isCore with
    | none => T.nodePaths.filter (endsWithCore isCore) = []
    | some T' => T'.nodePaths = T.nodePaths.filter (endsWithCore isCore) := by
  induction T using SearchTree.recOn' with
  | node a cs ih =>
    cases cs with
    | nil =>
      change (match (if isCore a then some (node a []) else none) with
        | none => _ | some T' => _)
      cases h : isCore a
      · simp [endsWithCore_singleton, h]
      · simp [endsWithCore_singleton, h]
    | cons c cs' =>
      have hflat :
          ((c :: cs').filterMap (pruneToCore isCore)).flatMap nodePaths =
            ((c :: cs').flatMap nodePaths).filter (endsWithCore isCore) := by
        have hstep : ∀ (ts : List (SearchTree α)),
            (∀ t ∈ ts, match t.pruneToCore isCore with
              | none => t.nodePaths.filter (endsWithCore isCore) = []
              | some t' => t'.nodePaths = t.nodePaths.filter (endsWithCore isCore)) →
            (ts.filterMap (pruneToCore isCore)).flatMap nodePaths =
              (ts.flatMap nodePaths).filter (endsWithCore isCore) := by
          intro ts hts
          induction ts with
          | nil => simp
          | cons t ts' ihts =>
            have ht := hts t (List.mem_cons_self ..)
            have hrest := ihts (fun u hu ↦ hts u (List.mem_cons_of_mem t hu))
            simp only [List.filterMap_cons, List.flatMap_cons, List.filter_append]
            cases hp : t.pruneToCore isCore with
            | none =>
              rw [hp] at ht
              simp [ht, hrest]
            | some t' =>
              rw [hp] at ht
              simp [ht, hrest]
        exact hstep (c :: cs') ih
      have hmap_filter :
          (((c :: cs').flatMap nodePaths).map (a :: ·)).filter (endsWithCore isCore) =
            (((c :: cs').flatMap nodePaths).filter (endsWithCore isCore)).map (a :: ·) := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro q hq
        rw [List.mem_flatMap] at hq
        rcases hq with ⟨t, _, htq⟩
        exact endsWithCore_cons isCore a (nodePaths_ne_nil_of_mem htq)
      change (match (match pruneToCoreList isCore (c :: cs') with
        | [] => none | k :: ks => some (node a (k :: ks))) with
        | none => _ | some T' => _)
      rw [pruneToCoreList_eq_filterMap]
      cases hkeep : (c :: cs').filterMap (pruneToCore isCore) with
      | nil =>
        rw [hkeep] at hflat
        simp only [List.flatMap_nil] at hflat
        dsimp only
        rw [nodePaths_cons, hmap_filter, ← hflat, List.map_nil]
      | cons k ks =>
        rw [hkeep] at hflat
        dsimp only
        rw [nodePaths_cons, nodePaths_cons, hmap_filter, ← hflat]

end SearchTree

/-! ### Section III: General DFS Exploration Tree Builder, Soundness, and Completeness -/

namespace MeshTopology

variable {B U : ℕ} (M : MeshTopology B U)

/-- Raw depth-first exploration tree from node `curr` with remaining hop budget `fuel` and
already-visited ancestor list `visited` (Section III, lines 367–381): stops upon reaching a core
base station or exhausting `fuel`, exploring only unvisited base-station neighbors. -/
@[expose] def buildRawExplorationTree [DecidableRel M.graph.Adj]
    (nbrOrder : Fin (B + U) → List (Fin (B + U)))
    (fuel : ℕ) (visited : List (Fin (B + U))) (curr : Fin (B + U)) :
    SearchTree (Fin (B + U)) :=
  match fuel with
  | 0 => .node curr []
  | fuel' + 1 =>
    if M.isCoreNodeBool curr then .node curr []
    else
      let nexts := (nbrOrder curr).filter fun w ↦
        decide (M.graph.Adj curr w) && decide (w.val < B) && decide (w ∉ visited)
      .node curr (nexts.map fun w ↦
        buildRawExplorationTree nbrOrder fuel' (w :: visited) w)

/-- Valid-path DFS exploration tree $T_u$ for user $u \in [U]$ with maximum hop count $h_{\max}$
(Section III, lines 367–381 & Section III-C, line 558): constructed by depth-first exploration from
`userNode u` and pruned so every root-to-leaf branch reaches a core base station. -/
@[expose] def buildValidExplorationTree [DecidableRel M.graph.Adj]
    (nbrOrder : Fin (B + U) → List (Fin (B + U))) (hmax : ℕ) (u : Fin U) :
    Option (SearchTree (Fin (B + U))) :=
  (M.buildRawExplorationTree nbrOrder hmax [userNode u] (userNode u)).pruneToCore
    M.isCoreNodeBool

private lemma buildRawExplorationTree_complete_aux [DecidableRel M.graph.Adj]
    (nbrOrder : Fin (B + U) → List (Fin (B + U)))
    (hnbr : ∀ v w, M.graph.Adj v w → w ∈ nbrOrder v) :
    ∀ (fuel : ℕ) (visited : List (Fin (B + U))) {curr dst : Fin (B + U)}
      (p : M.graph.Walk curr dst),
      p.IsPath →
      p.length ≤ fuel →
      M.IsCoreNode dst →
      (∀ v ∈ p.support.tail, isBSNode v ∧ v ∉ visited) →
      (∀ v ∈ p.support.dropLast, ¬ M.IsCoreNode v) →
      p.support ∈ (M.buildRawExplorationTree nbrOrder fuel visited curr).nodePaths := by
  intro fuel
  induction fuel with
  | zero =>
    intro visited curr dst p _ hlen _ _ _
    have hzero : p.length = 0 := by omega
    cases p with
    | nil => simp [buildRawExplorationTree]
    | cons _ _ => simp at hzero
  | succ fuel' ih =>
    intro visited curr dst p hp hlen hdst htail hdrop
    cases p with
    | nil =>
      have hcore : M.isCoreNodeBool curr = true :=
        (M.isCoreNodeBool_eq_true_iff curr).mpr hdst
      simp [buildRawExplorationTree, hcore]
    | @cons _ b _ hab p' =>
      have hnotcore : M.isCoreNodeBool curr = false := by
        cases hc : M.isCoreNodeBool curr with
        | false => rfl
        | true =>
          exfalso
          have hmem : curr ∈ (SimpleGraph.Walk.cons hab p').support.dropLast := by
            rw [SimpleGraph.Walk.support_cons,
              List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil p')]
            exact List.mem_cons_self ..
          exact hdrop curr hmem ((M.isCoreNodeBool_eq_true_iff curr).mp hc)
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      have hb_mem_tail : b ∈ (SimpleGraph.Walk.cons hab p').support.tail := by
        simp [SimpleGraph.Walk.support_cons]
      have hb_bs : isBSNode b := (htail b hb_mem_tail).1
      have hb_notvis : b ∉ visited := (htail b hb_mem_tail).2
      have hb_next : b ∈ (nbrOrder curr).filter (fun w ↦
          decide (M.graph.Adj curr w) && decide (w.val < B) && decide (w ∉ visited)) := by
        rw [List.mem_filter]
        refine ⟨hnbr curr b hab, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨hab, hb_bs⟩, hb_notvis⟩
      have hrec : p'.support ∈
          (M.buildRawExplorationTree nbrOrder fuel' (b :: visited) b).nodePaths := by
        apply ih (b :: visited) p' hp.1 (by simp at hlen; omega) hdst
        · intro v hv
          have hv_in : v ∈ (SimpleGraph.Walk.cons hab p').support.tail := by
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact List.mem_of_mem_tail hv
          refine ⟨(htail v hv_in).1, ?_⟩
          simp only [List.mem_cons, not_or]
          refine ⟨?_, (htail v hv_in).2⟩
          intro hvb
          subst hvb
          have hnodup : p'.support.Nodup := hp.1.support_nodup
          cases p' with
          | nil => simp at hv
          | cons _ _ =>
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.tail_cons] at hnodup hv
            exact hnodup.1 hv
        · intro v hv
          apply hdrop v
          simp only [SimpleGraph.Walk.support_cons]
          have hne : p'.support ≠ [] := SimpleGraph.Walk.support_ne_nil p'
          rw [List.dropLast_cons_of_ne_nil hne]
          exact List.mem_cons_of_mem curr hv
      simp only [buildRawExplorationTree, hnotcore, Bool.false_eq_true, ↓reduceIte]
      set nexts := (nbrOrder curr).filter fun w ↦
        decide (M.graph.Adj curr w) && decide (w.val < B) && decide (w ∉ visited)
      cases hnexts : nexts with
      | nil =>
        rw [hnexts] at hb_next
        simp at hb_next
      | cons n ns =>
        simp only [List.map_cons, SearchTree.nodePaths_cons, List.mem_map, List.mem_flatMap]
        refine ⟨p'.support, ⟨M.buildRawExplorationTree nbrOrder fuel' (b :: visited) b, ?_, hrec⟩,
          by simp [SimpleGraph.Walk.support_cons]⟩
        rw [hnexts, List.mem_cons] at hb_next
        rcases hb_next with rfl | hb_ns
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb_ns, rfl⟩)

/-- Completeness of DFS exploration tree construction (Section III): every valid backhaul path
`p` satisfying `M.IsValidCorePath hmax p` appears as a root-to-leaf node sequence in
`M.buildValidExplorationTree nbrOrder hmax u` whenever `nbrOrder` covers all graph neighbors. -/
theorem buildValidExplorationTree_complete [DecidableRel M.graph.Adj]
    (nbrOrder : Fin (B + U) → List (Fin (B + U)))
    (hnbr : ∀ v w, M.graph.Adj v w → w ∈ nbrOrder v)
    {hmax : ℕ} {u : Fin U} {c : Fin B}
    {p : M.graph.Walk (userNode u) (bsNode c)}
    (hp : M.IsValidCorePath hmax p) :
    ∃ T, M.buildValidExplorationTree nbrOrder hmax u = some T ∧ p.support ∈ T.nodePaths := by
  rcases hp with ⟨⟨hc, hisPath, _, hlen⟩, hbs, hdrop⟩
  have hraw : p.support ∈
      (M.buildRawExplorationTree nbrOrder hmax [userNode u] (userNode u)).nodePaths := by
    apply M.buildRawExplorationTree_complete_aux nbrOrder hnbr hmax [userNode u] p hisPath hlen
      ((M.isCoreNode_bsNode_iff c).mpr hc)
    · intro v hv
      refine ⟨hbs v hv, ?_⟩
      simp only [List.mem_singleton]
      intro hvu
      subst hvu
      exact not_isBSNode_userNode u (hbs (userNode u) hv)
    · exact hdrop
  have hend : SearchTree.endsWithCore M.isCoreNodeBool p.support = true := by
    unfold SearchTree.endsWithCore
    rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil p)]
    simp only [SimpleGraph.Walk.getLast_support]
    exact (M.isCoreNodeBool_eq_true_iff (bsNode c)).mpr ((M.isCoreNode_bsNode_iff c).mpr hc)
  have hmem_filt : p.support ∈
      (M.buildRawExplorationTree nbrOrder hmax [userNode u] (userNode u)).nodePaths.filter
        (SearchTree.endsWithCore M.isCoreNodeBool) :=
    List.mem_filter.mpr ⟨hraw, hend⟩
  have hprune := SearchTree.pruneToCore_nodePaths M.isCoreNodeBool
    (M.buildRawExplorationTree nbrOrder hmax [userNode u] (userNode u))
  unfold buildValidExplorationTree
  cases hres : (M.buildRawExplorationTree nbrOrder hmax [userNode u] (userNode u)).pruneToCore
      M.isCoreNodeBool with
  | none =>
    rw [hres] at hprune
    rw [hprune] at hmem_filt
    simp at hmem_filt
  | some T =>
    rw [hres] at hprune
    exact ⟨T, rfl, hprune.symm ▸ hmem_filt⟩

private lemma buildRawExplorationTree_sound_aux [DecidableRel M.graph.Adj]
    (nbrOrder : Fin (B + U) → List (Fin (B + U))) :
    ∀ (fuel : ℕ) (visited : List (Fin (B + U))) (curr : Fin (B + U))
      {nodes : List (Fin (B + U))},
      curr ∈ visited →
      nodes ∈ (M.buildRawExplorationTree nbrOrder fuel visited curr).nodePaths →
      SearchTree.endsWithCore M.isCoreNodeBool nodes = true →
      ∃ (dst : Fin (B + U)) (p : M.graph.Walk curr dst),
        p.support = nodes ∧ p.IsPath ∧ p.length ≤ fuel ∧ M.IsCoreNode dst ∧
          (∀ v ∈ p.support.tail, isBSNode v ∧ v ∉ visited) ∧
          (∀ v ∈ p.support.dropLast, ¬ M.IsCoreNode v) := by
  intro fuel
  induction fuel with
  | zero =>
    intro visited curr nodes _ hmem hend
    simp only [buildRawExplorationTree, SearchTree.nodePaths_leaf, List.mem_singleton] at hmem
    subst hmem
    rw [SearchTree.endsWithCore_singleton] at hend
    refine ⟨curr, SimpleGraph.Walk.nil, rfl, SimpleGraph.Walk.IsPath.nil, Nat.le_refl 0,
      (M.isCoreNodeBool_eq_true_iff curr).mp hend, by simp, by simp⟩
  | succ fuel' ih =>
    intro visited curr nodes hcurr hmem hend
    simp only [buildRawExplorationTree] at hmem
    cases hcore : M.isCoreNodeBool curr with
    | true =>
      simp only [hcore, ↓reduceIte, SearchTree.nodePaths_leaf, List.mem_singleton] at hmem
      subst hmem
      refine ⟨curr, SimpleGraph.Walk.nil, rfl, SimpleGraph.Walk.IsPath.nil, Nat.zero_le _,
        (M.isCoreNodeBool_eq_true_iff curr).mp hcore, by simp, by simp⟩
    | false =>
      simp only [hcore, Bool.false_eq_true, ↓reduceIte] at hmem
      set nexts := (nbrOrder curr).filter fun w ↦
        decide (M.graph.Adj curr w) && decide (w.val < B) && decide (w ∉ visited)
      cases hnexts : nexts with
      | nil =>
        rw [hnexts] at hmem
        simp only [List.map_nil, SearchTree.nodePaths_leaf, List.mem_singleton] at hmem
        subst hmem
        rw [SearchTree.endsWithCore_singleton, hcore] at hend
        exact Bool.noConfusion hend
      | cons n ns =>
        rw [hnexts] at hmem
        simp only [List.map_cons, SearchTree.nodePaths_cons, List.mem_map, List.mem_flatMap] at hmem
        rcases hmem with ⟨q, ⟨t, ht, hq⟩, rfl⟩
        have ht' : ∃ w ∈ nexts, M.buildRawExplorationTree nbrOrder fuel' (w :: visited) w = t := by
          rw [List.mem_cons] at ht
          rcases ht with rfl | ht_tail
          · exact ⟨n, hnexts ▸ List.mem_cons_self .., rfl⟩
          · rcases List.mem_map.mp ht_tail with ⟨w, hw, rfl⟩
            exact ⟨w, hnexts ▸ List.mem_cons_of_mem n hw, rfl⟩
        rcases ht' with ⟨w, hw, rfl⟩
        have hw_filt := (List.mem_filter.mp hw).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw_filt
        rcases hw_filt with ⟨⟨hadj, hwbs⟩, hwnotvis⟩
        have hqne : q ≠ [] := SearchTree.nodePaths_ne_nil_of_mem hq
        have hendq : SearchTree.endsWithCore M.isCoreNodeBool q = true := by
          rwa [SearchTree.endsWithCore_cons M.isCoreNodeBool curr hqne] at hend
        rcases ih (w :: visited) w (List.mem_cons_self ..) hq hendq with
          ⟨dst, p', hsup', hpath', hlen', hdst', htail', hdrop'⟩
        refine ⟨dst, SimpleGraph.Walk.cons hadj p', by simp [SimpleGraph.Walk.support_cons, hsup'],
          ?_, by simp; omega, hdst', ?_, ?_⟩
        · rw [SimpleGraph.Walk.cons_isPath_iff]
          refine ⟨hpath', fun hcurr_in ↦ ?_⟩
          cases p' with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hcurr_in
            subst hcurr_in
            exact hwnotvis hcurr
          | cons _ _ =>
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hcurr_in
            rcases hcurr_in with rfl | htail_mem
            · exact hwnotvis hcurr
            · exact (htail' curr (by simpa [SimpleGraph.Walk.support_cons] using htail_mem)).2
                (List.mem_cons_of_mem w hcurr)
        · intro v hv
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hv
          cases p' with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
            subst hv
            exact ⟨hwbs, hwnotvis⟩
          | cons _ _ =>
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
            rcases hv with rfl | hv'
            · exact ⟨hwbs, hwnotvis⟩
            · have hv'' := htail' v (by simpa [SimpleGraph.Walk.support_cons] using hv')
              exact ⟨hv''.1, fun hvis ↦ hv''.2 (List.mem_cons_of_mem w hvis)⟩
        · intro v hv
          simp only [SimpleGraph.Walk.support_cons] at hv
          rw [List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil p')] at hv
          simp only [List.mem_cons] at hv
          rcases hv with rfl | hv'
          · intro hcm
            have hct := (M.isCoreNodeBool_eq_true_iff v).mpr hcm
            rw [hcore] at hct
            exact Bool.noConfusion hct
          · exact hdrop' v hv'

/-- Soundness of DFS exploration tree construction (Section III): every root-to-leaf node sequence
in `M.buildValidExplorationTree nbrOrder hmax u = some T` is the vertex support of a genuine valid
backhaul path `p` satisfying `M.IsValidCorePath hmax p`. -/
theorem buildValidExplorationTree_sound [DecidableRel M.graph.Adj]
    (nbrOrder : Fin (B + U) → List (Fin (B + U)))
    {hmax : ℕ} {u : Fin U} {T : SearchTree (Fin (B + U))}
    (hT : M.buildValidExplorationTree nbrOrder hmax u = some T)
    {nodes : List (Fin (B + U))} (hnodes : nodes ∈ T.nodePaths) :
    ∃ (c : Fin B) (p : M.graph.Walk (userNode u) (bsNode c)),
      p.support = nodes ∧ M.IsValidCorePath hmax p := by
  have hprune := SearchTree.pruneToCore_nodePaths M.isCoreNodeBool
    (M.buildRawExplorationTree nbrOrder hmax [userNode u] (userNode u))
  unfold buildValidExplorationTree at hT
  rw [hT] at hprune
  rw [hprune, List.mem_filter] at hnodes
  rcases M.buildRawExplorationTree_sound_aux nbrOrder hmax [userNode u] (userNode u)
      (List.mem_cons_self ..) hnodes.1 hnodes.2 with
    ⟨dst, p, hsup, hpath, hlen, hdst, htail, hdrop⟩
  rcases hdst with ⟨c, hc, rfl⟩
  refine ⟨c, p, hsup, ⟨⟨hc, hpath, M.one_le_length_walk_user_to_bs p, hlen⟩,
    fun v hv ↦ (htail v hv).1, hdrop⟩⟩

end MeshTopology

/-! ### Concrete Exploration Trees of Example 1 (Figures 3 and 4) -/

/-- Step (a) of Figure 3: starting at root user $u_0 = n_7$
and exploring neighbor $n_0$. -/
@[expose] def fig3StepA : SearchTree (Fin 9) :=
  .node 7 [.node 0 []]

/-- Step (b) of Figure 3: extending the branch from $n_0$ to neighbor $n_3$. -/
@[expose] def fig3StepB : SearchTree (Fin 9) :=
  .node 7 [.node 0 [.node 3 []]]

/-- Step (c) of Figure 3: reaching core base station $n_6$ to complete the branch
$n_7 \to n_0 \to n_3 \to n_6$ and backtracking to $n_3$. -/
@[expose] def fig3StepC : SearchTree (Fin 9) :=
  .node 7 [.node 0 [.node 3 [.node 6 []]]]

/-- Step (d) of Figure 3: after backtracking to $n_3$, exploring unvisited neighbor $n_4$. -/
@[expose] def fig3StepD : SearchTree (Fin 9) :=
  .node 7 [.node 0 [.node 3 [.node 6 [], .node 4 []]]]

/-- Step (e) of Figure 3: reaching core base station $n_2$ from $n_4$ to complete the branch
$n_7 \to n_0 \to n_3 \to n_4 \to n_2$ and backtracking to $n_4$. -/
@[expose] def fig3StepE : SearchTree (Fin 9) :=
  .node 7 [.node 0 [.node 3 [.node 6 [], .node 4 [.node 2 []]]]]

/-- Neighbor exploration ordering on Figure 1 matching the left-to-right DFS traversal shown in
Example 1 and Figures 3–4. -/
@[expose] def fig1NbrOrder : Fin 9 → List (Fin 9)
  | 0 => [3, 1, 7, 8]
  | 1 => [2, 0]
  | 2 => [1, 4, 8]
  | 3 => [0, 6, 4, 5]
  | 4 => [2, 6, 3]
  | 5 => [6, 3, 7]
  | 6 => [3, 4, 5]
  | 7 => [0, 5]
  | 8 => [0, 2]

/-- `fig1NbrOrder` lists the exact graph neighbors of every node in Figure 1 without duplicates. -/
theorem fig1NbrOrder_mem_iff (v w : Fin 9) :
    w ∈ fig1NbrOrder v ↔ fig1Mesh.graph.Adj v w := by
  fin_cases v <;> fin_cases w <;> decide

theorem fig1NbrOrder_nodup (v : Fin 9) : (fig1NbrOrder v).Nodup := by
  fin_cases v <;> decide

/-- The complete exploration tree $T_0$ rooted at user $u_0 = n_7$ for the mesh network of Figure 1,
as depicted in Figure 4 (`\label{fig:Ex_tree}`,
`Figures/ExampleTree.pdf`) and described in Example 1.
(In the printed PDF of Figure 4, the non-core base station $n_1$ along the 5-hop branch
$n_7 \to n_5 \to n_3 \to n_0 \to n_1 \to n_2$ is visually misprinted with the label `$n_2$`.) -/
@[expose] def fig4TreeT0 : SearchTree (Fin 9) :=
  .node 7
    [ .node 0
        [ .node 3
            [ .node 6 []
            , .node 4 [.node 2 [], .node 6 []]
            , .node 5 [.node 6 []] ]
        , .node 1 [.node 2 []] ]
    , .node 5
        [ .node 6 []
        , .node 3
            [ .node 0 [.node 1 [.node 2 []]]
            , .node 6 []
            , .node 4 [.node 2 [], .node 6 []] ] ] ]

/-- Running our general DFS exploration tree builder `buildValidExplorationTree` on `fig1Mesh` for
user $u_0 = n_7$ with hop bound $5$ produces Figure 4's tree `fig4TreeT0` identically. -/
theorem buildValidExplorationTree_fig1_u0 :
    fig1Mesh.buildValidExplorationTree fig1NbrOrder 5 0 = some fig4TreeT0 := by
  decide

@[simp]
theorem fig4TreeT0_rootLabel :
    fig4TreeT0.rootLabel = userNode (B := 7) (U := 2) 0 := by
  rfl

/-- The immediate child subtrees of the root $n_7$ in $T_0$ correspond to its neighbors
$\mathcal{N}_7 = \{n_0, n_5\}$ from Example 1. -/
theorem fig4TreeT0_childRoots :
    (fig4TreeT0.children.map SearchTree.rootLabel).toFinset =
      fig1Mesh.nodeNeighbors (userNode 0) := by
  rw [MeshTopology.nodeNeighbors_eq_neighborFinset]
  decide

/-- Every leaf of the exploration tree $T_0$ in Figure 4 is one of the two core base stations
$n_2$ or $n_6$ in `fig1Mesh`. -/
theorem fig4TreeT0_leaves_are_core :
    ∀ l ∈ fig4TreeT0.leafLabels, l = bsNode (U := 2) 2 ∨ l = bsNode (U := 2) 6 := by
  simp only [fig4TreeT0, SearchTree.leafLabels_cons, SearchTree.leafLabels_leaf,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false]
  decide

/-- Exact counts on Figure 4's exploration tree $T_0$: $v = 21$ vertices, $e = 20$ edges, and
$N_0 = 10$ valid root-to-leaf branches (with zero spurious root self-loops). -/
theorem fig4TreeT0_counts :
    fig4TreeT0.vertexCount = 21 ∧ fig4TreeT0.edgeCount = 20 ∧ fig4TreeT0.branchCount = 10 := by
  simp only [fig4TreeT0, SearchTree.vertexCount_node, SearchTree.edgeCount_node,
    SearchTree.branchCount_def, SearchTree.rootBranches_node, SearchTree.subtreeBranches_cons,
    SearchTree.subtreeBranches_leaf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append]
  decide

end Papers.arxiv_2411_10228
