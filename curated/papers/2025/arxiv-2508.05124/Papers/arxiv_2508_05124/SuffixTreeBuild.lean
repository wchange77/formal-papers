module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Text Indexing and Pattern
   Matching with Ephemeral Edits", arXiv:2508.05124, https://arxiv.org/abs/2508.05124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05124.SuffixTreeCore

/-!
# Linear-Time Monotone-Stack Suffix Tree Construction (`buildSTNodes`)

Proves `STBuildInv` step preservation and post-flush `STFinalInv` for the Kasai-style linear-time
monotone-stack suffix tree builder over `(shift1SA T sa, shift1LCP lcp)`.

## Main definitions

* `buildSTLoop`, `buildSTNodes`: deterministic `O(n)`-step monotone-stack suffix tree builder.
* `STFinalInv`: post-flush finalized suffix tree invariant (exact intervals, parent boundaries,
  `(saLo, strDepth)` injectivity, leaf and `lcpNode` completeness).

## Main results

* `buildSTNodes_spec`: constructs `≤ 2 * n + 3` nodes satisfying `STFinalInv` in `≤ 24 * n + 32`
  deterministic steps.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Algorithms.Lean.SuffixArray

private def buildSTLoop (n : ℕ) (sa' lcp' : Array ℕ) (r : ℕ)
    (nodes : Array STNode) (stk : List ℕ) (lcpNode : Array ℕ) :
    CostM (Array STNode × List ℕ × Array ℕ) :=
  if r ≤ n then
    let pos := sa'.getD r 0
    let depth := n + 1 - pos
    let lcpVal := lcp'.getD r 0
    (popStackLoop r lcpVal nodes stk none).bind fun (nodes1, stk1, lastPop) =>
      let top := stk1.headD 0
      let topNd := nodes1.getD top ⟨0, 0, 0, 0, 0, 0⟩
      if topNd.strDepth = lcpVal then
        let lcpNode1 := lcpNode.setIfInBounds r top
        let leafIdx := nodes1.size
        let leafNd : STNode :=
          { strDepth := depth, saLo := r, saHi := r, repPos := pos, parent := top, slink := 0 }
        let nodes2 := nodes1.push leafNd
        (buildSTLoop n sa' lcp' (r + 1) nodes2 (leafIdx :: stk1) lcpNode1).bind fun out =>
          CostM.charge 6 out
      else
        match lastPop with
        | some lp =>
          let lpNd := nodes1.getD lp ⟨0, 0, 0, 0, 0, 0⟩
          let wIdx := nodes1.size
          let wNd : STNode :=
            { strDepth := lcpVal, saLo := lpNd.saLo, saHi := n,
              repPos := lpNd.repPos, parent := top, slink := 0 }
          let nodes2 := (nodes1.push wNd).setIfInBounds lp { lpNd with parent := wIdx }
          let lcpNode1 := lcpNode.setIfInBounds r wIdx
          let leafIdx := nodes2.size
          let leafNd : STNode :=
            { strDepth := depth, saLo := r, saHi := r, repPos := pos, parent := wIdx, slink := 0 }
          let nodes3 := nodes2.push leafNd
          (buildSTLoop n sa' lcp' (r + 1) nodes3 (leafIdx :: wIdx :: stk1) lcpNode1).bind fun out =>
            CostM.charge 9 out
        | none =>
          let lcpNode1 := lcpNode.setIfInBounds r top
          let leafIdx := nodes1.size
          let leafNd : STNode :=
            { strDepth := depth, saLo := r, saHi := r, repPos := pos, parent := top, slink := 0 }
          let nodes2 := nodes1.push leafNd
          (buildSTLoop n sa' lcp' (r + 1) nodes2 (leafIdx :: stk1) lcpNode1).bind fun out =>
            CostM.charge 6 out
  else
    CostM.charge 1 (nodes, stk, lcpNode)
termination_by n + 1 - r


/-- Build explicit suffix-tree nodes and `lcpNode` table from `(sa', lcp')` in `O(n)` steps. -/
def buildSTNodes (n : ℕ) (sa' lcp' : Array ℕ) : CostM (Array STNode × Array ℕ) :=
  let root : STNode :=
    { strDepth := 0, saLo := 0, saHi := n, repPos := sa'.getD 0 0, parent := 0, slink := 0 }
  (CostM.replicate (n + 1) 0).bind fun lcpNode0 =>
    (buildSTLoop n sa' lcp' 0 #[root] [0] lcpNode0).bind fun (nodes1, stk1, lcpNode1) =>
      (flushStackLoop n nodes1 stk1).bind fun nodes2 =>
        CostM.charge 3 (nodes2, lcpNode1)


private theorem shift1LCP_getD_one {T sa lcp : Array ℕ}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hlcp : lcp.toList = lcpArray T.toList sa.toList) (hpos : 0 < T.size) :
    (shift1LCP lcp).getD 1 0 = 0 := by
  have hlcp_sz : lcp.size = T.size := by
    have := congrArg List.length hlcp
    rw [Array.length_toList, length_lcpArray, hsa.length_eq, Array.length_toList] at this
    exact this
  rw [Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by simp [shift1LCP_eq_append, hlcp_sz]; omega), Option.getD_some]
  have h1 : (shift1LCP lcp)[1]'(by simp [shift1LCP_eq_append, hlcp_sz]; omega) =
      lcp.toList[0]'(by simpa [hlcp_sz] using hpos) := by simp [shift1LCP_eq_append]
  rw [h1, List.getElem_of_eq hlcp _, getElem_lcpArray_zero]

private theorem popped_pos_r {T sa lcp : Array ℕ} {r : ℕ} {nodes : Array STNode}
    {lcpNode : Array ℕ} {stk popped stk1 : List ℕ}
    (hinv : STBuildInv T sa lcp r nodes stk lcpNode)
    (hstk_eq : stk = popped ++ stk1)
    (hpop_gt : ∀ u ∈ popped, (shift1LCP lcp).getD r 0 <
      (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).strDepth) :
    popped ≠ [] → 0 < r := by
  intro hneP; by_contra h0
  have hr0 : r = 0 := by omega
  have hstk0 := hinv.stk_head_zero hr0
  rw [hstk0] at hstk_eq
  cases popped with
  | nil => exact hneP rfl
  | cons x xs =>
    have hx0 : x = 0 := by have := congrArg List.head? hstk_eq; simpa using this.symm
    subst hx0
    have := hpop_gt 0 List.mem_cons_self; have := hinv.root_spec.1; omega

private theorem popped_parent_cases {T sa lcp : Array ℕ} {r : ℕ} {nodes : Array STNode}
    {lcpNode : Array ℕ} {stk popped stk1 : List ℕ}
    (hinv : STBuildInv T sa lcp r nodes stk lcpNode)
    (hne1 : stk1 ≠ []) (hstk_eq : stk = popped ++ stk1) :
    ∀ u (hu : u ∈ popped),
      let p := (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).parent
      p ∈ popped ∨ (u = popped.getLast (List.ne_nil_of_mem hu) ∧ p = stk1.head hne1) := by
  intro u hu
  have hch := hinv.stk_chain; rw [hstk_eq] at hch
  have hneP : popped ≠ [] := List.ne_nil_of_mem hu
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
  by_cases hlast_i : i + 1 < popped.length
  · left
    have hrel := stChain_iff_getElem.mp (stChain_append.mp hch).1 i hlast_i
    rw [hrel.1]; exact List.getElem_mem hlast_i
  · right
    have hi_eq : i = popped.length - 1 := by omega
    have hget_last : popped[i]'hi = popped.getLast hneP := by
      rw [List.getLast_eq_getElem]; congr 1
    refine ⟨hget_last, ?_⟩
    have hbridge := (stChain_append.mp hch).2.2 (popped.getLast hneP)
      (List.getLast?_eq_some_getLast hneP) (stk1.head hne1) (List.head?_eq_some_head hne1)
    rw [hget_last]; exact hbridge.1

private theorem nodes1_getD_of_upd {r : ℕ} {nodes nodes1 : Array STNode} {popped : List ℕ}
    (hsz : nodes1.size = nodes.size)
    (hupd : ∀ u (hu : u < nodes.size), nodes1[u]'(hsz.symm ▸ hu) =
      if u ∈ popped then { nodes[u]'hu with saHi := r - 1 } else nodes[u]'hu) :
    (∀ u (hu : u < nodes.size),
      (nodes1[u]'(hsz.symm ▸ hu)).strDepth = (nodes[u]'hu).strDepth ∧
      (nodes1[u]'(hsz.symm ▸ hu)).saLo = (nodes[u]'hu).saLo ∧
      (nodes1[u]'(hsz.symm ▸ hu)).repPos = (nodes[u]'hu).repPos ∧
      (nodes1[u]'(hsz.symm ▸ hu)).parent = (nodes[u]'hu).parent ∧
      (nodes1[u]'(hsz.symm ▸ hu)).slink = (nodes[u]'hu).slink) ∧
    (∀ u < nodes.size,
      (nodes1.getD u ⟨0, 0, 0, 0, 0, 0⟩).strDepth = (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).strDepth ∧
      (nodes1.getD u ⟨0, 0, 0, 0, 0, 0⟩).saLo = (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).saLo ∧
      (nodes1.getD u ⟨0, 0, 0, 0, 0, 0⟩).repPos = (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).repPos ∧
      (nodes1.getD u ⟨0, 0, 0, 0, 0, 0⟩).parent = (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).parent ∧
      (nodes1.getD u ⟨0, 0, 0, 0, 0, 0⟩).slink = (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).slink) :=
  ⟨fun u hu => by rw [hupd u hu]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩,
   fun u hu => by
     rw [stArray_getD_eq_getElem nodes1 (hsz.symm ▸ hu), stArray_getD_eq_getElem nodes hu,
       hupd u hu]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem stk1_chain_of_pop {T sa lcp : Array ℕ} {r : ℕ} {nodes nodes1 : Array STNode}
    {lcpNode : Array ℕ} {stk popped stk1 : List ℕ}
    (hinv : STBuildInv T sa lcp r nodes stk lcpNode) (hstk_eq : stk = popped ++ stk1)
    (hget : ∀ u < nodes.size,
      (nodes1.getD u ⟨0, 0, 0, 0, 0, 0⟩).strDepth = (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).strDepth ∧
      (nodes1.getD u ⟨0, 0, 0, 0, 0, 0⟩).saLo = (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).saLo ∧
      (nodes1.getD u ⟨0, 0, 0, 0, 0, 0⟩).repPos = (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).repPos ∧
      (nodes1.getD u ⟨0, 0, 0, 0, 0, 0⟩).parent = (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).parent ∧
      (nodes1.getD u ⟨0, 0, 0, 0, 0, 0⟩).slink = (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).slink) :
    STChain (fun a b =>
      (nodes1.getD a ⟨0, 0, 0, 0, 0, 0⟩).parent = b ∧
      (nodes1.getD b ⟨0, 0, 0, 0, 0, 0⟩).strDepth <
        (nodes1.getD a ⟨0, 0, 0, 0, 0, 0⟩).strDepth) stk1 := by
  have hch0 := (stChain_append.mp (hstk_eq ▸ hinv.stk_chain)).2.1
  exact stChain_imp_of_mem hch0 fun {a b} ha hb hab => by
    have ha_lt := hinv.stk_lt a (hstk_eq ▸ List.mem_append_right _ ha)
    have hb_lt := hinv.stk_lt b (hstk_eq ▸ List.mem_append_right _ hb)
    rw [(hget a ha_lt).2.2.2.1, (hget b hb_lt).1, (hget a ha_lt).1]; exact hab

private theorem stk1_dep_le_head {nodes nodes1 : Array STNode} {stk1 : List ℕ}
    (hne1 : stk1 ≠ []) (htop_lt : stk1.head hne1 < nodes.size)
    (hget : ∀ u < nodes.size,
      (nodes1.getD u ⟨0, 0, 0, 0, 0, 0⟩).strDepth = (nodes.getD u ⟨0, 0, 0, 0, 0, 0⟩).strDepth)
    (hch : STChain (fun a b =>
      (nodes1.getD a ⟨0, 0, 0, 0, 0, 0⟩).parent = b ∧
      (nodes1.getD b ⟨0, 0, 0, 0, 0, 0⟩).strDepth <
        (nodes1.getD a ⟨0, 0, 0, 0, 0, 0⟩).strDepth) stk1) :
    ∀ u (hu : u < nodes.size), u ∈ stk1 →
      (nodes[u]'hu).strDepth ≤ (nodes[stk1.head hne1]'htop_lt).strDepth := by
  intro u hu hu1
  rcases eq_or_ne u (stk1.head hne1) with rfl | hne
  · exact le_rfl
  · obtain ⟨y, ys, hsk⟩ := List.exists_cons_of_ne_nil hne1
    have hy : y = stk1.head hne1 := by simp [hsk]
    subst hy; have hu_ys := (List.mem_cons.mp (hsk ▸ hu1)).resolve_left hne
    have hlt := chain'_strict_head_not_parent hch hsk hu_ys
    rw [hget u hu, hget _ htop_lt, stArray_getD_eq_getElem nodes hu,
      stArray_getD_eq_getElem nodes htop_lt] at hlt
    exact le_of_lt hlt

private theorem buildSTLoop_step_eq {T sa lcp : Array ℕ}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hlcp : lcp.toList = lcpArray T.toList sa.toList)
    {r : ℕ} (hr : r ≤ T.size)
    {nodes : Array STNode} {stk : List ℕ} {lcpNode : Array ℕ}
    (hinv : STBuildInv T sa lcp r nodes stk lcpNode)
    (heq_top : ((popStackLoop r ((shift1LCP lcp).getD r 0) nodes stk none).val.1.getD
      ((popStackLoop r ((shift1LCP lcp).getD r 0) nodes stk none).val.2.1.headD 0)
      ⟨0, 0, 0, 0, 0, 0⟩).strDepth = (shift1LCP lcp).getD r 0) :
    let popRes := popStackLoop r ((shift1LCP lcp).getD r 0) nodes stk none
    let nodes1 := popRes.val.1
    let stk1 := popRes.val.2.1
    let top := stk1.headD 0
    let pos := (shift1SA T sa).getD r 0
    let depth := T.size + 1 - pos
    let lcpNode1 := lcpNode.setIfInBounds r top
    let leafIdx := nodes1.size
    let leafNd : STNode :=
      { strDepth := depth, saLo := r, saHi := r, repPos := pos, parent := top, slink := 0 }
    let nodes2 := nodes1.push leafNd
    STBuildInv T sa lcp (r + 1) nodes2 (leafIdx :: stk1) lcpNode1 ∧
    popRes.cost + 6 + 4 * (leafIdx :: stk1).length ≤ 15 + 4 * stk.length := by
  dsimp only
  set n := T.size
  set sa' := shift1SA T sa
  set lcp' := shift1LCP lcp
  set pos := sa'.getD r 0
  set depth := n + 1 - pos
  set lcpVal := lcp'.getD r 0
  obtain ⟨popped, hne1, hsz1, hstk_eq, hpop_cost, hlast1, htop1_le, hpop_gt, hupd1,
    _, _⟩ :=
    popStackLoop_spec r lcpVal stk nodes none hinv.stk_ne hinv.stk_nodup hinv.stk_last
      hinv.stk_lt hinv.stk_chain hinv.root_spec.1
  set popRes := popStackLoop r lcpVal nodes stk none
  set nodes1 := popRes.val.1
  set stk1 := popRes.val.2.1
  have hpos_le : pos ≤ n := sa'_getD_le_size hsa hr
  have hlcp_lt_depth : lcpVal < depth := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have hl0 : lcpVal = 0 := by dsimp only [lcpVal, lcp']; simp [shift1LCP_eq_append]
      omega
    · exact (lcp'_lt_leaf_depth hsa hlcp hrpos hr).2
  have htop_eq : stk1.headD 0 = stk1.head hne1 := by
    obtain ⟨hd, tl, hsk⟩ := List.exists_cons_of_ne_nil hne1
    simp [hsk]
  have htop_mem1 : stk1.head hne1 ∈ stk1 := List.head_mem hne1
  have htop_mem : stk1.head hne1 ∈ stk := hstk_eq ▸ List.mem_append_right _ htop_mem1
  have htop_lt : stk1.head hne1 < nodes.size := hinv.stk_lt _ htop_mem
  have hstk1_nd : stk1.Nodup := (List.nodup_append.mp (hstk_eq ▸ hinv.stk_nodup)).2.1
  have hpop_disj : ∀ x ∈ popped, x ∉ stk1 := fun x hx hxs =>
    (List.nodup_append.mp (hstk_eq ▸ hinv.stk_nodup)).2.2 x hx x hxs rfl
  have hstk1_notp : ∀ x ∈ stk1, x ∉ popped := fun x hx hp => hpop_disj x hp hx
  obtain ⟨hnodes1_eq, hnodes1_getD⟩ := nodes1_getD_of_upd hsz1 hupd1
  have hstk1_chain := stk1_chain_of_pop hinv hstk_eq hnodes1_getD
  have hzero_in_stk1 : 0 ∈ stk1 := hlast1 ▸ List.getLast_mem hne1
  have hzero_notp : 0 ∉ popped := hstk1_notp 0 hzero_in_stk1
  have hpop_pos_r : popped ≠ [] → 0 < r := popped_pos_r hinv hstk_eq hpop_gt
  have hpop_parent_cases := popped_parent_cases hinv hne1 hstk_eq
  have hlen_stk : stk.length = popped.length + stk1.length := by rw [hstk_eq, List.length_append]
  rw [htop_eq] at heq_top ⊢
  set top := stk1.head hne1
  have hstk1_dep_le : ∀ u (hu : u < nodes.size), u ∈ stk1 →
      (nodes[u]'hu).strDepth ≤ (nodes[top]'htop_lt).strDepth :=
    stk1_dep_le_head hne1 htop_lt (fun u hu => (hnodes1_getD u hu).1) hstk1_chain
  set topNd := nodes1.getD top ⟨0, 0, 0, 0, 0, 0⟩
  have htop_dep_eq : topNd.strDepth = (nodes[top]'htop_lt).strDepth := by
    dsimp only [topNd]; rw [(hnodes1_getD top htop_lt).1, stArray_getD_eq_getElem nodes htop_lt]
  have htop_lcp : (nodes[top]'htop_lt).strDepth = lcpVal := by
    rw [← htop_dep_eq]; exact heq_top
  have hcore_top := hinv.node_core top htop_lt
  set lcpNode1 := lcpNode.setIfInBounds r top
  set leafIdx := nodes1.size
  set leafNd : STNode :=
    { strDepth := depth, saLo := r, saHi := r, repPos := pos, parent := top, slink := 0 }
  set nodes2 := nodes1.push leafNd
  have hsz2 : nodes2.size = nodes.size + 1 := by
    dsimp only [nodes2]; rw [Array.size_push]; exact congrArg (· + 1) hsz1
  have hleaf_eq : leafIdx = nodes.size := hsz1
  have hleaf_not1 : leafIdx ∉ stk1 := fun hm => by
    have := hinv.stk_lt leafIdx (hstk_eq ▸ List.mem_append_right _ hm); omega
  have hget2_lt : ∀ u (hu : u < nodes.size),
      nodes2[u]'(by omega) = nodes1[u]'(by omega) := fun u hu => by
    dsimp only [nodes2]; rw [Array.getElem_push_lt (by omega)]
  have hget2_leaf : nodes2[leafIdx]'(by omega) = leafNd := by
    dsimp only [nodes2, leafIdx]; exact Array.getElem_push_eq
  have hgetD2_lt : ∀ u (hu : u < nodes.size),
      nodes2.getD u ⟨0, 0, 0, 0, 0, 0⟩ = nodes1.getD u ⟨0, 0, 0, 0, 0, 0⟩ := fun u hu => by
    rw [stArray_getD_eq_getElem nodes2 (by omega), stArray_getD_eq_getElem nodes1 (by omega),
      hget2_lt u hu]
  have hmem_stk2 : ∀ u (hu : u < nodes.size), u ∈ leafIdx :: stk1 ↔ u ∈ stk1 := fun u hu => by
    simp [show u ≠ leafIdx by omega]
  refine ⟨?_, by simp only [List.length_cons]; omega⟩
  refine
    { nodes_pos := by omega
      nodes_le := by have := hinv.nodes_le; omega
      lcpNode_sz := by simp [lcpNode1, hinv.lcpNode_sz]
      stk_ne := List.cons_ne_nil _ _
      stk_nodup := List.nodup_cons.mpr ⟨hleaf_not1, hstk1_nd⟩
      stk_last := by rw [List.getLast_cons hne1]; exact hlast1
      stk_lt := fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu1
        · omega
        · have := hinv.stk_lt u (hstk_eq ▸ List.mem_append_right _ hu1); omega
      stk_chain := by
        obtain ⟨y, ys, hsk⟩ := List.exists_cons_of_ne_nil hne1
        have hy : y = top := by simp [top, hsk]
        subst hy
        rw [hsk, stChain_cons_cons]
        refine ⟨?_, ?_⟩
        · rw [stArray_getD_eq_getElem nodes2 (by omega), hget2_leaf, hgetD2_lt top htop_lt]
          exact ⟨rfl, by dsimp only [leafNd]; rw [heq_top]; exact hlcp_lt_depth⟩
        · exact stChain_imp_of_mem (hsk ▸ hstk1_chain) fun {a b} ha hb hab => by
            have ha_lt := hinv.stk_lt a (hstk_eq ▸ List.mem_append_right _ (hsk ▸ ha))
            have hb_lt := hinv.stk_lt b (hstk_eq ▸ List.mem_append_right _ (hsk ▸ hb))
            rw [hgetD2_lt a ha_lt, hgetD2_lt b hb_lt]; exact hab
      root_spec := by
        rw [hgetD2_lt 0 hinv.nodes_pos, stArray_getD_eq_getElem nodes1 (by omega),
          hupd1 0 hinv.nodes_pos]
        simp only [hzero_notp, ↓reduceIte]
        rw [← stArray_getD_eq_getElem nodes hinv.nodes_pos]
        exact hinv.root_spec
      stk_head_zero := fun h => by omega
      stk_head_pos := fun _ => by
        simp only [List.head_cons, Nat.add_sub_cancel]
        rw [stArray_getD_eq_getElem nodes2 (by omega), hget2_leaf]
        exact ⟨rfl, rfl⟩
      stk_tail_lo := fun u hu => by
        simp only [List.tail_cons] at hu
        have hu_stk : u ∈ stk := hstk_eq ▸ List.mem_append_right _ hu
        have hu_lt := hinv.stk_lt u hu_stk
        rw [hgetD2_lt u hu_lt, (hnodes1_getD u hu_lt).2.1, stArray_getD_eq_getElem nodes hu_lt]
        rcases Nat.eq_zero_or_pos r with rfl | hrp
        · left; have := hinv.stk_head_zero rfl; rw [this] at hu_stk; simpa using hu_stk
        · right
          have hc := (hinv.node_core u hu_lt).2.2.2.2.2.2.2.2.1 hrp
          simp only [hu_stk, ↓reduceIte] at hc; omega
      node_core := fun u hu => ?_
      inj_lo_dep := fun u₁ u₂ h₁ h₂ hlo hdep => ?_
      leaves_exist := fun t ht => ?_
      lcpNode_spec := fun k hk1 hkr => ?_ }
  · -- `node_core` (direct attach)
    by_cases hul : u = leafIdx
    · subst hul
      rw [hget2_leaf]; dsimp only [leafNd]
      have hleaf_in : leafIdx ∈ leafIdx :: stk1 := List.mem_cons_self
      rw [hgetD2_lt top htop_lt]
      have htop_saLo_le : (nodes[top]'htop_lt).saLo ≤ r := by
        rcases Nat.eq_zero_or_pos r with rfl | hrp
        · have := hcore_top.2.2.2.2.2.2.2.1 rfl; omega
        · have := (hcore_top.2.2.2.2.2.2.2.2.1 hrp).1
          simp only [htop_mem, ↓reduceIte] at this; omega
      have htop_saLo_eq : (nodes1.getD top ⟨0, 0, 0, 0, 0, 0⟩).saLo =
          (nodes[top]'htop_lt).saLo := by
        rw [(hnodes1_getD top htop_lt).2.1, stArray_getD_eq_getElem nodes htop_lt]
      have hpos_depth : pos + depth = T.size + 1 := Nat.add_sub_of_le (Nat.le_succ_of_le hpos_le)
      refine ⟨hr, rfl, le_of_eq hpos_depth, by omega, rfl,
        fun _ => by rw [heq_top]; exact hlcp_lt_depth,
        fun _ => hlcp_lt_depth, fun h => by omega,
        fun _ => by
          simp only [hleaf_in, ↓reduceIte, Nat.add_sub_cancel]
          exact ⟨le_rfl, Nat.lt_succ_self r, fun k h1 h2 => by omega,
            fun _ => Or.inl hpos_depth, fun h => by omega⟩,
        fun h => absurd hleaf_in h,
        fun _ _ => ⟨by omega,
          fun h => absurd htop_mem1 (by simpa [hmem_stk2 top htop_lt] using h),
          fun _ => by exact heq_top.symm,
          fun h => absurd hleaf_in h⟩⟩
    · have hu_lt : u < nodes.size := by omega
      rw [hget2_lt u hu_lt]
      have hcore := hinv.node_core u hu_lt
      have h1eq := hnodes1_eq u hu_lt
      have hpar_lt : (nodes[u]'hu_lt).parent < nodes.size := hcore.2.2.2.1
      have hpar_eq : (nodes1[u]'(by omega)).parent = (nodes[u]'hu_lt).parent := h1eq.2.2.2.1
      have hpar_get : nodes2.getD (nodes1[u]'(by omega)).parent ⟨0, 0, 0, 0, 0, 0⟩ =
          nodes1.getD (nodes[u]'hu_lt).parent ⟨0, 0, 0, 0, 0, 0⟩ := by
        rw [hpar_eq, hgetD2_lt _ hpar_lt]
      refine ⟨by rw [h1eq.2.1]; exact hcore.1,
        by rw [h1eq.2.2.1, h1eq.2.1]; exact hcore.2.1,
        by rw [h1eq.2.2.1, h1eq.1]; exact hcore.2.2.1,
        by omega, by rw [h1eq.2.2.2.2]; exact hcore.2.2.2.2.1,
        fun hu0 => by
          rw [hpar_get, (hnodes1_getD _ hpar_lt).1, h1eq.1]
          exact hcore.2.2.2.2.2.1 hu0,
        fun hlo => by
          rw [h1eq.2.1, h1eq.1]; exact hcore.2.2.2.2.2.2.1 (by rwa [h1eq.2.1] at hlo),
        fun h => by omega,
        fun _ => ?_, fun hunot => ?_, fun hu0 _ => ?_⟩
      · simp only [Nat.add_sub_cancel]
        by_cases hu1 : u ∈ stk1
        · have hu_stk : u ∈ stk := hstk_eq ▸ List.mem_append_right _ hu1
          have hu_in2 : u ∈ leafIdx :: stk1 := List.mem_cons_of_mem _ hu1
          simp only [hu_in2, ↓reduceIte]
          rw [h1eq.2.1, h1eq.1, h1eq.2.2.1]
          have hu_dep_le : (nodes[u]'hu_lt).strDepth ≤ lcpVal := by
            have := hstk1_dep_le u hu_lt hu1; omega
          rcases Nat.eq_zero_or_pos r with rfl | hrp
          · have hlo0 := hcore.2.2.2.2.2.2.2.1 rfl
            have hu0 : u = 0 := by
              have := hinv.stk_head_zero rfl; rw [this] at hu_stk; simpa using hu_stk
            exact ⟨by omega, by omega, fun k h1 h2 => by omega,
              fun _ => Or.inr hu0, fun h => by omega⟩
          · have hc := hcore.2.2.2.2.2.2.2.2.1 hrp
            simp only [hu_stk, ↓reduceIte] at hc
            refine ⟨by omega, by omega, fun k hk1 hk2 => ?_, fun h => by omega, fun hlt_lo => ?_⟩
            · by_cases hkr : k = r
              · subst hkr; exact hu_dep_le
              · exact hc.2.2.1 k hk1 (by omega)
            · rcases eq_or_lt_of_le hc.1 with heq_lo | hlt_prev
              · rcases eq_or_ne u top with rfl | hne_top
                · exact ⟨r, by omega, le_rfl, htop_lcp.symm⟩
                · have hu0 : u = 0 := by
                    have hu_tail : u ∈ stk.tail := by
                      obtain ⟨hd, tl, hsk⟩ := List.exists_cons_of_ne_nil hinv.stk_ne
                      have hhd_eq : stk.head hinv.stk_ne = hd := by simp [hsk]
                      have huhd : u ≠ hd := fun e => by
                        subst e
                        have h1 := hinv.stk_head_pos hrp
                        dsimp only at h1; rw [hhd_eq, stArray_getD_eq_getElem nodes hu_lt] at h1
                        have hlt1 : lcpVal < T.size + 1 - (shift1SA T sa).getD (r - 1) 0 :=
                          (lcp'_lt_leaf_depth hsa hlcp hrp hr).1
                        omega
                      rw [hsk]; simp only [List.tail_cons]
                      exact (List.mem_cons.mp (hsk ▸ hu_stk)).resolve_left huhd
                    rcases hinv.stk_tail_lo u hu_tail with h0 | hlt_t
                    · exact h0
                    · rw [stArray_getD_eq_getElem nodes hu_lt] at hlt_t; omega
                  subst hu0
                  have hrt_lo : (nodes[0]'hu_lt).saLo = 0 := by
                    rw [← stArray_getD_eq_getElem nodes hu_lt]; exact hinv.root_spec.2.1
                  have hr1 : r = 1 := by omega
                  have hl1 : (shift1LCP lcp).getD 1 0 = 0 :=
                    shift1LCP_getD_one hsa hlcp (by omega)
                  exact ⟨1, by omega, by omega, by
                    have := hinv.root_spec.1
                    rw [stArray_getD_eq_getElem nodes hu_lt] at this; omega⟩
              · obtain ⟨k, hk1, hk2, hkeq⟩ := hc.2.2.2.2 hlt_prev
                exact ⟨k, hk1, by omega, hkeq⟩
        · have hu_not2 : u ∉ leafIdx :: stk1 := by rwa [hmem_stk2 u hu_lt]
          simp only [hu_not2, ↓reduceIte]
          rw [hupd1 u hu_lt]
          by_cases hup : u ∈ popped
          · simp only [hup, ↓reduceIte]
            have hrp : 0 < r := hpop_pos_r (List.ne_nil_of_mem hup)
            have hu_stk : u ∈ stk := hstk_eq ▸ List.mem_append_left _ hup
            have hc := hcore.2.2.2.2.2.2.2.2.1 hrp
            simp only [hu_stk, ↓reduceIte] at hc
            exact ⟨hc.1, by omega, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
          · simp only [hup, ↓reduceIte]
            have hu_not_stk : u ∉ stk := fun hm =>
              (List.mem_append.mp (hstk_eq ▸ hm)).elim hup hu1
            have hrp : 0 < r := (hcore.2.2.2.2.2.2.2.2.2.1 hu_not_stk).2.1
            have hc := hcore.2.2.2.2.2.2.2.2.1 hrp
            simp only [hu_not_stk, ↓reduceIte] at hc
            exact ⟨hc.1, by omega, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
      · have hu1 : u ∉ stk1 := by rwa [hmem_stk2 u hu_lt] at hunot
        rw [hupd1 u hu_lt]
        by_cases hup : u ∈ popped
        · simp only [hup, ↓reduceIte]
          have hrp : 0 < r := hpop_pos_r (List.ne_nil_of_mem hup)
          have hu0 : u ≠ 0 := fun e => hzero_notp (e ▸ hup)
          have hgt_u : lcpVal < (nodes[u]'hu_lt).strDepth := by
            have := hpop_gt u hup; rwa [stArray_getD_eq_getElem nodes hu_lt] at this
          exact ⟨hu0, Nat.succ_pos _, by omega,
            by simp only [Nat.sub_add_cancel hrp]; exact hgt_u⟩
        · simp only [hup, ↓reduceIte]
          have hu_not_stk : u ∉ stk := fun hm =>
            (List.mem_append.mp (hstk_eq ▸ hm)).elim hup hu1
          have hc := hcore.2.2.2.2.2.2.2.2.2.1 hu_not_stk
          exact ⟨hc.1, Nat.succ_pos _, by omega, hc.2.2.2⟩
      · have hrp : 0 < r := by
          by_contra h0; have hr0 : r = 0 := by omega
          have hns := hinv.nodes_le; omega
        have hp := hcore.2.2.2.2.2.2.2.2.2.2 hu0 hrp
        rw [hpar_get]
        have hpar_eq1 := hnodes1_getD _ hpar_lt
        refine ⟨by rw [hpar_eq1.2.1, h1eq.2.1]; exact hp.1,
          fun hpnot2 => ?_,
          fun hlt_lo => by
            rw [hpar_eq1.2.1, h1eq.2.1] at hlt_lo
            rw [h1eq.2.1, hpar_eq1.1]; exact hp.2.2.1 hlt_lo,
          fun hunot2 hcase => ?_⟩
        · have hpnot1 : (nodes[u]'hu_lt).parent ∉ stk1 := by
            rw [hpar_eq, hmem_stk2 _ hpar_lt] at hpnot2; exact hpnot2
          by_cases hpp : (nodes[u]'hu_lt).parent ∈ popped
          · have hu_not1 : u ∉ stk1 := by
              intro hu1
              have hu_stk : u ∈ stk := hstk_eq ▸ List.mem_append_right _ hu1
              have hu_dep := hstk1_dep_le u hu_lt hu1
              have hp_gt := hpop_gt _ hpp
              have hlt_d := hcore.2.2.2.2.2.1 hu0
              omega
            refine ⟨by rwa [hmem_stk2 u hu_lt], ?_⟩
            rw [hupd1 u hu_lt, stArray_getD_eq_getElem nodes1 (by omega), hupd1 _ hpar_lt]
            simp only [hpp, ↓reduceIte]
            by_cases hup : u ∈ popped
            · simp [hup]
            · simp only [hup, ↓reduceIte]
              have hu_not_stk : u ∉ stk := fun hm =>
                (List.mem_append.mp (hstk_eq ▸ hm)).elim hup hu_not1
              have := (hcore.2.2.2.2.2.2.2.2.2.1 hu_not_stk).2.2.1
              omega
          · have hp_not_stk : (nodes[u]'hu_lt).parent ∉ stk := fun hm =>
              (List.mem_append.mp (hstk_eq ▸ hm)).elim hpp hpnot1
            obtain ⟨hu_not_stk, hhi_le⟩ := hp.2.1 hp_not_stk
            have hup : u ∉ popped := fun hm => hu_not_stk (hstk_eq ▸ List.mem_append_left _ hm)
            have hu1 : u ∉ stk1 := fun hm => hu_not_stk (hstk_eq ▸ List.mem_append_right _ hm)
            refine ⟨by rwa [hmem_stk2 u hu_lt], ?_⟩
            rw [hupd1 u hu_lt, stArray_getD_eq_getElem nodes1 (by omega), hupd1 _ hpar_lt]
            simp only [hup, hpp, ↓reduceIte]
            rwa [stArray_getD_eq_getElem nodes hpar_lt] at hhi_le
        · have hu1 : u ∉ stk1 := by rwa [hmem_stk2 u hu_lt] at hunot2
          rw [hupd1 u hu_lt, hpar_eq1.1]
          by_cases hup : u ∈ popped
          · simp only [hup, ↓reduceIte, Nat.sub_add_cancel hrp]
            rcases hpop_parent_cases u hup with hpp | ⟨_, hptop⟩
            · exfalso
              rw [stArray_getD_eq_getElem nodes hu_lt] at hpp
              rcases hcase with hp2 | hlt_hi
              · rw [hpar_eq, hmem_stk2 _ hpar_lt] at hp2
                exact hpop_disj _ hpp hp2
              · rw [hupd1 u hu_lt, stArray_getD_eq_getElem nodes1 (by omega),
                  hupd1 _ hpar_lt] at hlt_hi
                simp only [hup, hpp, ↓reduceIte] at hlt_hi
                omega
            · rw [stArray_getD_eq_getElem nodes hu_lt] at hptop
              rw [hptop]; dsimp only [topNd] at heq_top
              rw [← (hnodes1_getD top htop_lt).1]; exact heq_top.symm
          · simp only [hup, ↓reduceIte]
            have hu_not_stk : u ∉ stk := fun hm =>
              (List.mem_append.mp (hstk_eq ▸ hm)).elim hup hu1
            apply hp.2.2.2 hu_not_stk
            rcases hcase with hp2 | hlt_hi
            · rw [hpar_eq, hmem_stk2 _ hpar_lt] at hp2
              exact Or.inl (hstk_eq ▸ List.mem_append_right _ hp2)
            · by_cases hp_stk : (nodes[u]'hu_lt).parent ∈ stk
              · exact Or.inl hp_stk
              · right
                have hpp : (nodes[u]'hu_lt).parent ∉ popped := fun hm =>
                  hp_stk (hstk_eq ▸ List.mem_append_left _ hm)
                rw [hupd1 u hu_lt, stArray_getD_eq_getElem nodes1 (by omega),
                  hupd1 _ hpar_lt] at hlt_hi
                simp only [hup, hpp, ↓reduceIte] at hlt_hi
                rwa [stArray_getD_eq_getElem nodes hpar_lt]
  · -- `inj_lo_dep` (direct attach)
    have hno_leaf : ∀ u (hu : u < nodes.size),
        (nodes[u]'hu).saLo = r → (nodes[u]'hu).strDepth = depth → False := by
      intro u hu hlo_u hdep_u; rcases Nat.eq_zero_or_pos r with rfl | hrp
      · have hns := hinv.nodes_le; have hu0 : u = 0 := by omega
        subst hu0; have := hinv.root_spec.1; rw [stArray_getD_eq_getElem nodes hu] at this; omega
      · have hc := (hinv.node_core u hu).2.2.2.2.2.2.2.2.1 hrp; omega
    by_cases h1l : u₁ = leafIdx <;> by_cases h2l : u₂ = leafIdx
    · omega
    · subst h1l; have hu2 : u₂ < nodes.size := by omega
      rw [hget2_leaf, hget2_lt u₂ hu2, (hnodes1_eq u₂ hu2).2.1] at hlo
      rw [hget2_leaf, hget2_lt u₂ hu2, (hnodes1_eq u₂ hu2).1] at hdep
      exact False.elim (hno_leaf u₂ hu2 hlo.symm hdep.symm)
    · subst h2l; have hu1 : u₁ < nodes.size := by omega
      rw [hget2_leaf, hget2_lt u₁ hu1, (hnodes1_eq u₁ hu1).2.1] at hlo
      rw [hget2_leaf, hget2_lt u₁ hu1, (hnodes1_eq u₁ hu1).1] at hdep
      exact False.elim (hno_leaf u₁ hu1 hlo hdep)
    · have hu1 : u₁ < nodes.size := by omega
      have hu2 : u₂ < nodes.size := by omega
      rw [hget2_lt u₁ hu1, hget2_lt u₂ hu2, (hnodes1_eq u₁ hu1).2.1,
        (hnodes1_eq u₂ hu2).2.1] at hlo
      rw [hget2_lt u₁ hu1, hget2_lt u₂ hu2, (hnodes1_eq u₁ hu1).1,
        (hnodes1_eq u₂ hu2).1] at hdep
      exact hinv.inj_lo_dep u₁ u₂ hu1 hu2 hlo hdep
  · -- `leaves_exist` (direct attach)
    by_cases htr : t = r
    · subst htr
      refine ⟨leafIdx, by omega, ?_, ?_, ?_⟩
      · rw [hget2_leaf]
      · simp
      · rw [hget2_leaf]
    · obtain ⟨u, hu, hlo, hhi, hdep⟩ := hinv.leaves_exist t (by omega)
      refine ⟨u, by omega, ?_, ?_, ?_⟩
      · rw [hget2_lt u hu, (hnodes1_eq u hu).2.1]; exact hlo
      · rw [hget2_lt u hu, hupd1 u hu]
        have hrp : 0 < r := by omega
        by_cases hu1 : u ∈ stk1
        · exfalso
          have hu_stk : u ∈ stk := hstk_eq ▸ List.mem_append_right _ hu1
          simp only [hu_stk, ↓reduceIte] at hhi
          have hdep_le := hstk1_dep_le u hu hu1
          have hlt1 : lcpVal < T.size + 1 - (shift1SA T sa).getD (r - 1) 0 :=
            (lcp'_lt_leaf_depth hsa hlcp hrp hr).1
          rw [← hhi] at hdep
          omega
        · have hunot2 : u ∉ leafIdx :: stk1 := by rwa [hmem_stk2 u hu]
          simp only [hunot2, ↓reduceIte]
          by_cases hup : u ∈ popped
          · have hu_stk : u ∈ stk := hstk_eq ▸ List.mem_append_left _ hup
            simp only [hu_stk, ↓reduceIte] at hhi
            simp only [hup, ↓reduceIte]; exact hhi
          · have hu_not_stk : u ∉ stk := fun hm =>
              (List.mem_append.mp (hstk_eq ▸ hm)).elim hup hu1
            simp only [hu_not_stk, ↓reduceIte] at hhi
            simp only [hup, ↓reduceIte]; exact hhi
      · rw [hget2_lt u hu, (hnodes1_eq u hu).1]; exact hdep
  · -- `lcpNode_spec` (direct attach)
    dsimp only [lcpNode1]
    rw [array_getD_setIfInBounds lcpNode r top 0 (by rw [hinv.lcpNode_sz]; omega) k]
    by_cases hkr' : k = r
    · subst hkr'
      simp only [↓reduceIte]
      refine ⟨by omega, ?_, ?_, fun h => absurd (List.mem_cons_of_mem _ htop_mem1) h⟩
      · rw [hget2_lt top htop_lt, (hnodes1_eq top htop_lt).1]
        dsimp only [topNd] at heq_top; omega
      · rw [hget2_lt top htop_lt, (hnodes1_eq top htop_lt).2.1]
        have hc := hcore_top.2.2.2.2.2.2.2.2.1 (by omega)
        simp only [htop_mem, ↓reduceIte] at hc; exact hc.1
    · simp only [show r ≠ k by omega, ↓reduceIte]
      obtain ⟨hu, hdep, hlo, hhi⟩ := hinv.lcpNode_spec k hk1 (by omega)
      set u := lcpNode.getD k 0
      refine ⟨by omega, ?_, ?_, fun hunot2 => ?_⟩
      · rw [hget2_lt u hu, (hnodes1_eq u hu).1]; exact hdep
      · rw [hget2_lt u hu, (hnodes1_eq u hu).2.1]; exact hlo
      · have hu1 : u ∉ stk1 := by rwa [hmem_stk2 u hu] at hunot2
        rw [hget2_lt u hu, hupd1 u hu]
        by_cases hup : u ∈ popped
        · simp only [hup, ↓reduceIte]; omega
        · simp only [hup, ↓reduceIte]
          exact hhi (fun hm => (List.mem_append.mp (hstk_eq ▸ hm)).elim hup hu1)

private theorem buildSTLoop_step_lt {T sa lcp : Array ℕ}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hlcp : lcp.toList = lcpArray T.toList sa.toList)
    {r : ℕ} (hr : r ≤ T.size)
    {nodes : Array STNode} {stk : List ℕ} {lcpNode : Array ℕ}
    (hinv : STBuildInv T sa lcp r nodes stk lcpNode)
    (hne_top : ((popStackLoop r ((shift1LCP lcp).getD r 0) nodes stk none).val.1.getD
      ((popStackLoop r ((shift1LCP lcp).getD r 0) nodes stk none).val.2.1.headD 0)
      ⟨0, 0, 0, 0, 0, 0⟩).strDepth ≠ (shift1LCP lcp).getD r 0) :
    let n := T.size
    let sa' := shift1SA T sa
    let lcp' := shift1LCP lcp
    let pos := sa'.getD r 0
    let depth := n + 1 - pos
    let lcpVal := lcp'.getD r 0
    let popRes := popStackLoop r lcpVal nodes stk none
    let nodes1 := popRes.val.1
    let stk1 := popRes.val.2.1
    let lastPop := popRes.val.2.2
    let top := stk1.headD 0
    match lastPop with
    | some lp =>
      let lpNd := nodes1.getD lp ⟨0, 0, 0, 0, 0, 0⟩
      let wIdx := nodes1.size
      let wNd : STNode :=
        { strDepth := lcpVal, saLo := lpNd.saLo, saHi := n,
          repPos := lpNd.repPos, parent := top, slink := 0 }
      let nodes2 := (nodes1.push wNd).setIfInBounds lp { lpNd with parent := wIdx }
      let lcpNode1 := lcpNode.setIfInBounds r wIdx
      let leafIdx := nodes2.size
      let leafNd : STNode :=
        { strDepth := depth, saLo := r, saHi := r, repPos := pos, parent := wIdx, slink := 0 }
      let nodes3 := nodes2.push leafNd
      STBuildInv T sa lcp (r + 1) nodes3 (leafIdx :: wIdx :: stk1) lcpNode1 ∧
      popRes.cost + 9 + 4 * (leafIdx :: wIdx :: stk1).length ≤ 19 + 4 * stk.length
    | none => False := by
  dsimp only
  set n := T.size
  set sa' := shift1SA T sa
  set lcp' := shift1LCP lcp
  set pos := sa'.getD r 0
  set depth := n + 1 - pos
  set lcpVal := lcp'.getD r 0
  obtain ⟨popped, hne1, hsz1, hstk_eq, hpop_cost, hlast1, htop1_le, hpop_gt, hupd1,
    _, hlp_ne⟩ :=
    popStackLoop_spec r lcpVal stk nodes none hinv.stk_ne hinv.stk_nodup hinv.stk_last
      hinv.stk_lt hinv.stk_chain hinv.root_spec.1
  set popRes := popStackLoop r lcpVal nodes stk none
  set nodes1 := popRes.val.1
  set stk1 := popRes.val.2.1
  set lastPop := popRes.val.2.2
  have hpos_le : pos ≤ n := sa'_getD_le_size hsa hr
  have hlcp_lt_depth : lcpVal < depth := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have hl0 : lcpVal = 0 := by dsimp only [lcpVal, lcp']; simp [shift1LCP_eq_append]
      omega
    · exact (lcp'_lt_leaf_depth hsa hlcp hrpos hr).2
  have htop_eq : stk1.headD 0 = stk1.head hne1 := by
    obtain ⟨hd, tl, hsk⟩ := List.exists_cons_of_ne_nil hne1
    simp [hsk]
  have htop_mem1 : stk1.head hne1 ∈ stk1 := List.head_mem hne1
  have htop_mem : stk1.head hne1 ∈ stk := hstk_eq ▸ List.mem_append_right _ htop_mem1
  have htop_lt : stk1.head hne1 < nodes.size := hinv.stk_lt _ htop_mem
  have hstk1_nd : stk1.Nodup := (List.nodup_append.mp (hstk_eq ▸ hinv.stk_nodup)).2.1
  have hpop_disj : ∀ x ∈ popped, x ∉ stk1 := fun x hx hxs =>
    (List.nodup_append.mp (hstk_eq ▸ hinv.stk_nodup)).2.2 x hx x hxs rfl
  have hstk1_notp : ∀ x ∈ stk1, x ∉ popped := fun x hx hp => hpop_disj x hp hx
  obtain ⟨hnodes1_eq, hnodes1_getD⟩ := nodes1_getD_of_upd hsz1 hupd1
  have hstk1_chain := stk1_chain_of_pop hinv hstk_eq hnodes1_getD
  have hzero_in_stk1 : 0 ∈ stk1 := hlast1 ▸ List.getLast_mem hne1
  have hzero_notp : 0 ∉ popped := hstk1_notp 0 hzero_in_stk1
  have hpop_pos_r : popped ≠ [] → 0 < r := popped_pos_r hinv hstk_eq hpop_gt
  have hpop_parent_cases := popped_parent_cases hinv hne1 hstk_eq
  have hlen_stk : stk.length = popped.length + stk1.length := by rw [hstk_eq, List.length_append]
  rw [htop_eq] at hne_top ⊢
  set top := stk1.head hne1
  have hstk1_dep_le : ∀ u (hu : u < nodes.size), u ∈ stk1 →
      (nodes[u]'hu).strDepth ≤ (nodes[top]'htop_lt).strDepth :=
    stk1_dep_le_head hne1 htop_lt (fun u hu => (hnodes1_getD u hu).1) hstk1_chain
  set topNd := nodes1.getD top ⟨0, 0, 0, 0, 0, 0⟩
  have htop_dep_eq : topNd.strDepth = (nodes[top]'htop_lt).strDepth := by
    dsimp only [topNd]; rw [(hnodes1_getD top htop_lt).1, stArray_getD_eq_getElem nodes htop_lt]
  have hcore_top := hinv.node_core top htop_lt
  have htop_lt_lcp : topNd.strDepth < lcpVal := lt_of_le_of_ne htop1_le hne_top
  have htop_dep_lt : (nodes[top]'htop_lt).strDepth < lcpVal := by
    rw [← htop_dep_eq]; exact htop_lt_lcp
  have hpop_ne : popped ≠ [] := by
    intro hemp
    have hstk1_eq : stk = stk1 := by rw [hstk_eq, hemp, List.nil_append]
    rcases Nat.eq_zero_or_pos r with rfl | hrp
    · have hl0 : lcpVal = 0 := by dsimp only [lcpVal, lcp']; simp [shift1LCP_eq_append]
      omega
    · have hhd := hinv.stk_head_pos hrp
      have hhd_eq : stk.head hinv.stk_ne = top := by congr 1
      dsimp only at hhd
      rw [hhd_eq, ← (hnodes1_getD top htop_lt).1] at hhd
      have hlt1 : lcpVal < T.size + 1 - (shift1SA T sa).getD (r - 1) 0 :=
        (lcp'_lt_leaf_depth hsa hlcp hrp hr).1
      dsimp only [topNd] at htop_lt_lcp; omega
  obtain ⟨hlp_eq, hlp_par⟩ := hlp_ne hpop_ne
  set lp := popped.getLast hpop_ne
  have hlp_memP : lp ∈ popped := List.getLast_mem hpop_ne
  have hlp_mem : lp ∈ stk := hstk_eq ▸ List.mem_append_left _ hlp_memP
  have hlp_lt : lp < nodes.size := hinv.stk_lt lp hlp_mem
  have hlp_not1 : lp ∉ stk1 := hpop_disj lp hlp_memP
  have hlp_ne0 : lp ≠ 0 := fun e => hzero_notp (e ▸ hlp_memP)
  have hrp : 0 < r := hpop_pos_r hpop_ne
  have hlp_gt : lcpVal < (nodes[lp]'hlp_lt).strDepth := by
    have := hpop_gt lp hlp_memP; rwa [stArray_getD_eq_getElem nodes hlp_lt] at this
  have hcore_lp := hinv.node_core lp hlp_lt
  have hlp_par0 : (nodes[lp]'hlp_lt).parent = top := by
    rw [(hnodes1_getD lp hlp_lt).2.2.2.1, stArray_getD_eq_getElem nodes hlp_lt] at hlp_par
    exact hlp_par
  rw [hlp_eq]
  dsimp only
  set lpNd := nodes1.getD lp ⟨0, 0, 0, 0, 0, 0⟩
  set wIdx := nodes1.size
  set wNd : STNode :=
    { strDepth := lcpVal, saLo := lpNd.saLo, saHi := n,
      repPos := lpNd.repPos, parent := top, slink := 0 }
  set nodes2 := (nodes1.push wNd).setIfInBounds lp { lpNd with parent := wIdx }
  set lcpNode1 := lcpNode.setIfInBounds r wIdx
  set leafIdx := nodes2.size
  set leafNd : STNode :=
    { strDepth := depth, saLo := r, saHi := r, repPos := pos, parent := wIdx, slink := 0 }
  set nodes3 := nodes2.push leafNd
  have hw_eq : wIdx = nodes.size := hsz1
  have hsz2 : nodes2.size = nodes.size + 1 := by
    dsimp only [nodes2]; rw [Array.size_setIfInBounds, Array.size_push]
    exact congrArg (· + 1) hsz1
  have hleaf_eq : leafIdx = nodes.size + 1 := hsz2
  have hsz3 : nodes3.size = nodes.size + 2 := by
    dsimp only [nodes3]; rw [Array.size_push]; exact congrArg (· + 1) hsz2
  have hlpNd_eq : lpNd = { nodes[lp]'hlp_lt with saHi := r - 1 } := by
    dsimp only [lpNd]
    rw [stArray_getD_eq_getElem nodes1 (by omega), hupd1 lp hlp_lt]
    simp [hlp_memP]
  have hget3_other : ∀ u (hu : u < nodes.size), u ≠ lp →
      nodes3[u]'(by omega) = nodes1[u]'(by omega) := fun u hu hne => by
    dsimp only [nodes3, nodes2]
    rw [Array.getElem_push_lt (by rw [Array.size_setIfInBounds, Array.size_push]; omega),
      Array.getElem_setIfInBounds_ne (by rw [Array.size_push]; omega) (Ne.symm hne),
      Array.getElem_push_lt (by omega)]
  have hget3_lp : nodes3[lp]'(by omega) = { lpNd with parent := wIdx } := by
    dsimp only [nodes3, nodes2]
    rw [Array.getElem_push_lt (by rw [Array.size_setIfInBounds, Array.size_push]; omega),
      Array.getElem_setIfInBounds_self (by rw [Array.size_setIfInBounds, Array.size_push]; omega)]
  have hget3_w : nodes3[wIdx]'(by omega) = wNd := by
    dsimp only [nodes3, nodes2]
    rw [Array.getElem_push_lt (by rw [Array.size_setIfInBounds, Array.size_push]; omega),
      Array.getElem_setIfInBounds_ne (by rw [Array.size_push]; omega) (by omega)]
    exact Array.getElem_push_eq
  have hget3_leaf : nodes3[leafIdx]'(by omega) = leafNd := by
    dsimp only [nodes3, leafIdx]; exact Array.getElem_push_eq
  have hgetD3_other : ∀ u (hu : u < nodes.size), u ≠ lp →
      nodes3.getD u ⟨0, 0, 0, 0, 0, 0⟩ = nodes1.getD u ⟨0, 0, 0, 0, 0, 0⟩ := fun u hu hne => by
    rw [stArray_getD_eq_getElem nodes3 (by omega), stArray_getD_eq_getElem nodes1 (by omega),
      hget3_other u hu hne]
  have htop_ne_lp : top ≠ lp := fun e => hlp_not1 (e ▸ htop_mem1)
  have hmem_stk3 : ∀ u (hu : u < nodes.size), u ∈ leafIdx :: wIdx :: stk1 ↔ u ∈ stk1 :=
    fun u hu => by simp [show u ≠ leafIdx by omega, show u ≠ wIdx by omega]
  have hw_not1 : wIdx ∉ stk1 := fun hm => by
    have := hinv.stk_lt wIdx (hstk_eq ▸ List.mem_append_right _ hm); omega
  have hleaf_not_w1 : leafIdx ∉ wIdx :: stk1 := fun hm => by
    rcases List.mem_cons.mp hm with h | h
    · omega
    · have := hinv.stk_lt leafIdx (hstk_eq ▸ List.mem_append_right _ h); omega
  have hlp_hc := hcore_lp.2.2.2.2.2.2.2.2.1 hrp
  simp only [hlp_mem, ↓reduceIte] at hlp_hc
  have hlp_hp := hcore_lp.2.2.2.2.2.2.2.2.2.2 hlp_ne0 hrp
  rw [hlp_par0, stArray_getD_eq_getElem nodes htop_lt] at hlp_hp
  refine ⟨?_, by simp only [List.length_cons]; omega⟩
  refine
    { nodes_pos := by omega
      nodes_le := by have := hinv.nodes_le; omega
      lcpNode_sz := by simp [lcpNode1, hinv.lcpNode_sz]
      stk_ne := List.cons_ne_nil _ _
      stk_nodup := List.nodup_cons.mpr ⟨hleaf_not_w1, List.nodup_cons.mpr ⟨hw_not1, hstk1_nd⟩⟩
      stk_last := by
        rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hne1]; exact hlast1
      stk_lt := fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · omega
        · rcases List.mem_cons.mp hu' with rfl | hu1
          · omega
          · have := hinv.stk_lt u (hstk_eq ▸ List.mem_append_right _ hu1); omega
      stk_chain := by
        obtain ⟨y, ys, hsk⟩ := List.exists_cons_of_ne_nil hne1
        have hy : y = top := by simp [top, hsk]
        subst hy
        rw [hsk, stChain_cons_cons, stChain_cons_cons]
        refine ⟨?_, ?_, ?_⟩
        · rw [stArray_getD_eq_getElem nodes3 (by omega), hget3_leaf,
            stArray_getD_eq_getElem nodes3 (by omega), hget3_w]
          exact ⟨rfl, hlcp_lt_depth⟩
        · rw [stArray_getD_eq_getElem nodes3 (by omega), hget3_w,
            hgetD3_other top htop_lt htop_ne_lp]
          exact ⟨rfl, htop_lt_lcp⟩
        · exact stChain_imp_of_mem (hsk ▸ hstk1_chain) fun {a b} ha hb hab => by
            have ha_lt := hinv.stk_lt a (hstk_eq ▸ List.mem_append_right _ (hsk ▸ ha))
            have hb_lt := hinv.stk_lt b (hstk_eq ▸ List.mem_append_right _ (hsk ▸ hb))
            have ha_ne : a ≠ lp := fun e => hlp_not1 (e ▸ (hsk ▸ ha))
            have hb_ne : b ≠ lp := fun e => hlp_not1 (e ▸ (hsk ▸ hb))
            rw [hgetD3_other a ha_lt ha_ne, hgetD3_other b hb_lt hb_ne]; exact hab
      root_spec := by
        rw [hgetD3_other 0 hinv.nodes_pos hlp_ne0.symm,
          stArray_getD_eq_getElem nodes1 (by omega), hupd1 0 hinv.nodes_pos]
        simp only [hzero_notp, ↓reduceIte]
        rw [← stArray_getD_eq_getElem nodes hinv.nodes_pos]
        exact hinv.root_spec
      stk_head_zero := fun h => by omega
      stk_head_pos := fun _ => by
        simp only [List.head_cons, Nat.add_sub_cancel]
        rw [stArray_getD_eq_getElem nodes3 (by omega), hget3_leaf]
        exact ⟨rfl, rfl⟩
      stk_tail_lo := fun u hu => by
        simp only [List.tail_cons] at hu
        rcases List.mem_cons.mp hu with rfl | hu1
        · right
          rw [stArray_getD_eq_getElem nodes3 (by omega), hget3_w]
          dsimp only [wNd]; rw [hlpNd_eq]; dsimp only; have := hlp_hc.1; omega
        · right
          have hu_stk : u ∈ stk := hstk_eq ▸ List.mem_append_right _ hu1
          have hu_lt := hinv.stk_lt u hu_stk
          have hu_ne : u ≠ lp := fun e => hlp_not1 (e ▸ hu1)
          rw [hgetD3_other u hu_lt hu_ne, (hnodes1_getD u hu_lt).2.1,
            stArray_getD_eq_getElem nodes hu_lt]
          have hc := (hinv.node_core u hu_lt).2.2.2.2.2.2.2.2.1 hrp
          simp only [hu_stk, ↓reduceIte] at hc; omega
      node_core := fun u hu => ?_
      inj_lo_dep := fun u₁ u₂ h₁ h₂ hlo hdep => ?_
      leaves_exist := fun t ht => ?_
      lcpNode_spec := fun k hk1 hkr => ?_ }
  · -- `node_core` (split `wIdx` + `leafIdx`)
    by_cases hul : u = leafIdx
    · subst hul
      rw [hget3_leaf]; dsimp only [leafNd]
      have hleaf_in : leafIdx ∈ leafIdx :: wIdx :: stk1 := List.mem_cons_self
      rw [stArray_getD_eq_getElem nodes3 (by omega), hget3_w]
      dsimp only [wNd]; rw [hlpNd_eq]
      have hpos_depth : pos + depth = T.size + 1 := Nat.add_sub_of_le (Nat.le_succ_of_le hpos_le)
      refine ⟨hr, rfl, le_of_eq hpos_depth, by omega, rfl, fun _ => hlcp_lt_depth,
        fun _ => hlcp_lt_depth, fun h => by omega,
        fun _ => by
          simp only [hleaf_in, ↓reduceIte, Nat.add_sub_cancel]
          exact ⟨le_rfl, Nat.lt_succ_self r, fun k h1 h2 => by omega,
            fun _ => Or.inl hpos_depth, fun h => by omega⟩,
        fun h => absurd hleaf_in h,
        fun _ _ => ⟨by dsimp only; have := hlp_hc.1; omega,
          fun h => absurd (List.mem_cons_of_mem _ List.mem_cons_self) h,
          fun _ => rfl, fun h => absurd hleaf_in h⟩⟩
    · by_cases huw : u = wIdx
      · subst huw
        rw [hget3_w]; dsimp only [wNd]
        have hw_in : wIdx ∈ leafIdx :: wIdx :: stk1 :=
          List.mem_cons_of_mem _ List.mem_cons_self
        rw [hgetD3_other top htop_lt htop_ne_lp, hlpNd_eq]
        dsimp only
        have htop_saLo_eq : (nodes1.getD top ⟨0, 0, 0, 0, 0, 0⟩).saLo =
            (nodes[top]'htop_lt).saLo := by
          rw [(hnodes1_getD top htop_lt).2.1, stArray_getD_eq_getElem nodes htop_lt]
        refine ⟨hcore_lp.1, hcore_lp.2.1, by have := hcore_lp.2.2.1; omega, by omega, rfl,
          fun _ => htop_lt_lcp,
          fun hlo => by
            by_cases heq_t : (nodes[top]'htop_lt).saLo < (nodes[lp]'hlp_lt).saLo
            · have := hlp_hp.2.2.1 heq_t; omega
            · have hts : (nodes[top]'htop_lt).saLo = (nodes[lp]'hlp_lt).saLo := by omega
              have := hcore_top.2.2.2.2.2.2.1 (by omega)
              rw [hts] at this; omega,
          fun h => by omega,
          fun _ => by
            simp only [hw_in, ↓reduceIte, Nat.add_sub_cancel]
            exact ⟨by omega, Nat.lt_succ_self r,
              fun k hk1 hk2 => by
                by_cases hkr : k = r
                · subst hkr; exact le_rfl
                · have := hlp_hc.2.2.1 k hk1 (by omega); omega,
              fun h => by omega,
              fun _ => ⟨r, by omega, le_rfl, rfl⟩⟩,
          fun h => absurd hw_in h,
          fun _ _ => ⟨by rw [htop_saLo_eq]; exact hlp_hp.1,
            fun h => absurd (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htop_mem1)) h,
            fun hlt_lo => by
              rw [htop_saLo_eq] at hlt_lo
              rw [(hnodes1_getD top htop_lt).1, stArray_getD_eq_getElem nodes htop_lt]
              exact hlp_hp.2.2.1 hlt_lo,
            fun h => absurd hw_in h⟩⟩
      · have hu_lt : u < nodes.size := by omega
        have hcore := hinv.node_core u hu_lt
        have h1eq := hnodes1_eq u hu_lt
        by_cases hulp : u = lp
        · subst hulp
          rw [hget3_lp, hlpNd_eq]
          dsimp only
          have hlp_not3 : lp ∉ leafIdx :: wIdx :: stk1 := by
            rw [hmem_stk3 lp hlp_lt]; exact hlp_not1
          simp only [hlp_not3, ↓reduceIte]
          rw [stArray_getD_eq_getElem nodes3 (by omega), hget3_w]
          dsimp only [wNd]; rw [hlpNd_eq]
          dsimp only
          refine ⟨hcore_lp.1, hcore_lp.2.1, hcore_lp.2.2.1, by omega, hcore_lp.2.2.2.2.1,
            fun _ => hlp_gt, hcore_lp.2.2.2.2.2.2.1, fun h => by omega,
            fun _ => ⟨hlp_hc.1, by omega, hlp_hc.2.2.1, hlp_hc.2.2.2.1, hlp_hc.2.2.2.2⟩,
            fun _ => ⟨hlp_ne0, Nat.succ_pos _, by omega,
              by simp only [Nat.sub_add_cancel hrp]; exact hlp_gt⟩,
            fun _ _ => ⟨le_rfl,
              fun h => absurd (List.mem_cons_of_mem _ List.mem_cons_self) h,
              fun h => by omega,
              fun _ _ => by simp only [Nat.sub_add_cancel hrp]; rfl⟩⟩
        · -- `u < nodes.size, u ≠ lp`
          rw [hget3_other u hu_lt hulp]
          have hpar_lt : (nodes[u]'hu_lt).parent < nodes.size := hcore.2.2.2.1
          have hpar_eq : (nodes1[u]'(by omega)).parent = (nodes[u]'hu_lt).parent := h1eq.2.2.2.1
          have hpar_get : ∀ p, p < nodes.size →
              (nodes3.getD p ⟨0, 0, 0, 0, 0, 0⟩).strDepth =
                (nodes.getD p ⟨0, 0, 0, 0, 0, 0⟩).strDepth ∧
              (nodes3.getD p ⟨0, 0, 0, 0, 0, 0⟩).saLo = (nodes.getD p ⟨0, 0, 0, 0, 0, 0⟩).saLo ∧
              (nodes3.getD p ⟨0, 0, 0, 0, 0, 0⟩).saHi =
                (nodes1.getD p ⟨0, 0, 0, 0, 0, 0⟩).saHi := by
            intro p hp_lt
            by_cases hplp : p = lp
            · subst hplp
              rw [stArray_getD_eq_getElem nodes3 (by omega), hget3_lp, hlpNd_eq,
                stArray_getD_eq_getElem nodes hlp_lt, stArray_getD_eq_getElem nodes1 (by omega),
                hupd1 lp hlp_lt]
              simp [hlp_memP]
            · rw [hgetD3_other p hp_lt hplp]
              exact ⟨(hnodes1_getD p hp_lt).1, (hnodes1_getD p hp_lt).2.1, rfl⟩
          have hpg := hpar_get _ hpar_lt
          refine ⟨by rw [h1eq.2.1]; exact hcore.1,
            by rw [h1eq.2.2.1, h1eq.2.1]; exact hcore.2.1,
            by rw [h1eq.2.2.1, h1eq.1]; exact hcore.2.2.1,
            by omega, by rw [h1eq.2.2.2.2]; exact hcore.2.2.2.2.1,
            fun hu0 => by rw [hpar_eq, hpg.1, h1eq.1]; exact hcore.2.2.2.2.2.1 hu0,
            fun hlo => by
              rw [h1eq.2.1, h1eq.1]; exact hcore.2.2.2.2.2.2.1 (by rwa [h1eq.2.1] at hlo),
            fun h => by omega,
            fun _ => ?_, fun hunot => ?_, fun hu0 _ => ?_⟩
          · simp only [Nat.add_sub_cancel]
            by_cases hu1 : u ∈ stk1
            · have hu_stk : u ∈ stk := hstk_eq ▸ List.mem_append_right _ hu1
              have hu_in3 : u ∈ leafIdx :: wIdx :: stk1 := by
                rw [hmem_stk3 u hu_lt]; exact hu1
              simp only [hu_in3, ↓reduceIte]
              rw [h1eq.2.1, h1eq.1, h1eq.2.2.1]
              have hu_dep_lt : (nodes[u]'hu_lt).strDepth < lcpVal := by
                have := hstk1_dep_le u hu_lt hu1; omega
              have hc := hcore.2.2.2.2.2.2.2.2.1 hrp
              simp only [hu_stk, ↓reduceIte] at hc
              refine ⟨by omega, by omega, fun k hk1 hk2 => ?_, fun h => by omega, fun _ => ?_⟩
              · by_cases hkr : k = r
                · subst hkr; exact le_of_lt hu_dep_lt
                · exact hc.2.2.1 k hk1 (Nat.le_pred_of_lt (Nat.lt_of_le_of_ne hk2 hkr))
              · rcases eq_or_lt_of_le hc.1 with heq_lo | hlt_prev
                · have hu_tail : u ∈ stk.tail := by
                    obtain ⟨hd, tl, hsk⟩ := List.exists_cons_of_ne_nil hinv.stk_ne
                    have hhd_eq : stk.head hinv.stk_ne = hd := by simp [hsk]
                    have huhd : u ≠ hd := fun e => by
                      subst e
                      have h1 := hinv.stk_head_pos hrp
                      dsimp only at h1; rw [hhd_eq, stArray_getD_eq_getElem nodes hu_lt] at h1
                      have hlt1 : lcpVal < T.size + 1 - (shift1SA T sa).getD (r - 1) 0 :=
                        (lcp'_lt_leaf_depth hsa hlcp hrp hr).1
                      omega
                    rw [hsk]; simp only [List.tail_cons]
                    exact (List.mem_cons.mp (hsk ▸ hu_stk)).resolve_left huhd
                  rcases hinv.stk_tail_lo u hu_tail with h0 | hlt_t
                  · subst h0
                    have hrt_lo : (nodes[0]'hu_lt).saLo = 0 := by
                      rw [← stArray_getD_eq_getElem nodes hu_lt]; exact hinv.root_spec.2.1
                    have hr1 : r = 1 :=
                      Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp (heq_lo.symm.trans hrt_lo)) hrp
                    have hl1 : (shift1LCP lcp).getD 1 0 = 0 :=
                      shift1LCP_getD_one hsa hlcp (by omega)
                    have := hinv.root_spec.1; rw [stArray_getD_eq_getElem nodes hu_lt] at this
                    exact ⟨1, by rw [hrt_lo]; exact Nat.zero_lt_one, by rw [hr1], by rw [hl1, this]⟩
                  · rw [stArray_getD_eq_getElem nodes hu_lt] at hlt_t
                    exact absurd (Nat.lt_sub_of_add_lt hlt_t) (by rw [heq_lo]; exact lt_irrefl _)
                · obtain ⟨k, hk1, hk2, hkeq⟩ := hc.2.2.2.2 hlt_prev
                  exact ⟨k, hk1, by omega, hkeq⟩
            · have hu_not3 : u ∉ leafIdx :: wIdx :: stk1 := by rwa [hmem_stk3 u hu_lt]
              simp only [hu_not3, ↓reduceIte]
              rw [hupd1 u hu_lt]
              by_cases hup : u ∈ popped
              · simp only [hup, ↓reduceIte]
                have hu_stk : u ∈ stk := hstk_eq ▸ List.mem_append_left _ hup
                have hc := hcore.2.2.2.2.2.2.2.2.1 hrp
                simp only [hu_stk, ↓reduceIte] at hc
                exact ⟨hc.1, by omega, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
              · simp only [hup, ↓reduceIte]
                have hu_not_stk : u ∉ stk := fun hm =>
                  (List.mem_append.mp (hstk_eq ▸ hm)).elim hup hu1
                have hc := hcore.2.2.2.2.2.2.2.2.1 hrp
                simp only [hu_not_stk, ↓reduceIte] at hc
                exact ⟨hc.1, by omega, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
          · have hu1 : u ∉ stk1 := by rwa [hmem_stk3 u hu_lt] at hunot
            rw [hupd1 u hu_lt]
            by_cases hup : u ∈ popped
            · simp only [hup, ↓reduceIte]
              have hu0 : u ≠ 0 := fun e => hzero_notp (e ▸ hup)
              have hgt_u : lcpVal < (nodes[u]'hu_lt).strDepth := by
                have := hpop_gt u hup; rwa [stArray_getD_eq_getElem nodes hu_lt] at this
              exact ⟨hu0, Nat.succ_pos _, by omega,
                by simp only [Nat.sub_add_cancel hrp]; exact hgt_u⟩
            · simp only [hup, ↓reduceIte]
              have hu_not_stk : u ∉ stk := fun hm =>
                (List.mem_append.mp (hstk_eq ▸ hm)).elim hup hu1
              have hc := hcore.2.2.2.2.2.2.2.2.2.1 hu_not_stk
              exact ⟨hc.1, Nat.succ_pos _, by omega, hc.2.2.2⟩
          · have hp := hcore.2.2.2.2.2.2.2.2.2.2 hu0 hrp
            refine ⟨by rw [hpar_eq, hpg.2.1, h1eq.2.1]; exact hp.1,
              fun hpnot3 => ?_,
              fun hlt_lo => by
                rw [hpar_eq, hpg.2.1, h1eq.2.1] at hlt_lo
                rw [h1eq.2.1, hpar_eq, hpg.1]; exact hp.2.2.1 hlt_lo,
              fun hunot3 hcase => ?_⟩
            · have hpnot1 : (nodes[u]'hu_lt).parent ∉ stk1 := by
                rw [hpar_eq, hmem_stk3 _ hpar_lt] at hpnot3; exact hpnot3
              by_cases hpp : (nodes[u]'hu_lt).parent ∈ popped
              · have hu_not1 : u ∉ stk1 := fun hu1 => by
                  have hu_dep := hstk1_dep_le u hu_lt hu1
                  have hp_gt := hpop_gt _ hpp
                  have hlt_d := hcore.2.2.2.2.2.1 hu0; omega
                refine ⟨by rwa [hmem_stk3 u hu_lt], ?_⟩
                rw [hpar_eq, hpg.2.2, hupd1 u hu_lt, stArray_getD_eq_getElem nodes1 (by omega),
                  hupd1 _ hpar_lt]
                simp only [hpp, ↓reduceIte]
                by_cases hup : u ∈ popped
                · simp [hup]
                · simp only [hup, ↓reduceIte]
                  have hu_not_stk : u ∉ stk := fun hm =>
                    (List.mem_append.mp (hstk_eq ▸ hm)).elim hup hu_not1
                  exact Nat.le_pred_of_lt
                    (Nat.lt_of_succ_lt (hcore.2.2.2.2.2.2.2.2.2.1 hu_not_stk).2.2.1)
              · have hp_not_stk : (nodes[u]'hu_lt).parent ∉ stk := fun hm =>
                  (List.mem_append.mp (hstk_eq ▸ hm)).elim hpp hpnot1
                obtain ⟨hu_not_stk, hhi_le⟩ := hp.2.1 hp_not_stk
                have hup : u ∉ popped := fun hm =>
                  hu_not_stk (hstk_eq ▸ List.mem_append_left _ hm)
                have hu1 : u ∉ stk1 := fun hm =>
                  hu_not_stk (hstk_eq ▸ List.mem_append_right _ hm)
                refine ⟨by rwa [hmem_stk3 u hu_lt], ?_⟩
                rw [hpar_eq, hpg.2.2, hupd1 u hu_lt, stArray_getD_eq_getElem nodes1 (by omega),
                  hupd1 _ hpar_lt]
                simp only [hup, hpp, ↓reduceIte]
                rwa [stArray_getD_eq_getElem nodes hpar_lt] at hhi_le
            · have hu1 : u ∉ stk1 := by rwa [hmem_stk3 u hu_lt] at hunot3
              rw [hpar_eq, hpg.1, hupd1 u hu_lt]
              by_cases hup : u ∈ popped
              · exfalso
                rcases hpop_parent_cases u hup with hpp | ⟨hlast_u, _⟩
                · rw [stArray_getD_eq_getElem nodes hu_lt] at hpp
                  rcases hcase with hp3 | hlt_hi
                  · rw [hpar_eq, hmem_stk3 _ hpar_lt] at hp3
                    exact hpop_disj _ hpp hp3
                  · rw [hpar_eq, hpg.2.2, hupd1 u hu_lt,
                      stArray_getD_eq_getElem nodes1 (by omega), hupd1 _ hpar_lt] at hlt_hi
                    simp only [hup, hpp, ↓reduceIte] at hlt_hi; omega
                · exact hulp hlast_u
              · simp only [hup, ↓reduceIte]
                have hu_not_stk : u ∉ stk := fun hm =>
                  (List.mem_append.mp (hstk_eq ▸ hm)).elim hup hu1
                apply hp.2.2.2 hu_not_stk
                rcases hcase with hp3 | hlt_hi
                · rw [hpar_eq, hmem_stk3 _ hpar_lt] at hp3
                  exact Or.inl (hstk_eq ▸ List.mem_append_right _ hp3)
                · by_cases hp_stk : (nodes[u]'hu_lt).parent ∈ stk
                  · exact Or.inl hp_stk
                  · right
                    have hpp : (nodes[u]'hu_lt).parent ∉ popped := fun hm =>
                      hp_stk (hstk_eq ▸ List.mem_append_left _ hm)
                    rw [hpar_eq, hpg.2.2, hupd1 u hu_lt,
                      stArray_getD_eq_getElem nodes1 (by omega), hupd1 _ hpar_lt] at hlt_hi
                    simp only [hup, hpp, ↓reduceIte] at hlt_hi
                    rwa [stArray_getD_eq_getElem nodes hpar_lt]
  · -- `inj_lo_dep` (split `wIdx` + `leafIdx`)
    have hlo_lt_r : ∀ u (hu : u < nodes.size), (nodes[u]'hu).saLo < r := fun u hu => by
      have hc := (hinv.node_core u hu).2.2.2.2.2.2.2.2.1 hrp; omega
    have hnode3_lo_dep : ∀ u (hu : u < nodes.size),
        (nodes3[u]'(by omega)).saLo = (nodes[u]'hu).saLo ∧
        (nodes3[u]'(by omega)).strDepth = (nodes[u]'hu).strDepth := fun u hu => by
      by_cases hulp : u = lp
      · subst hulp; rw [hget3_lp, hlpNd_eq]; exact ⟨rfl, rfl⟩
      · rw [hget3_other u hu hulp]; exact ⟨(hnodes1_eq u hu).2.1, (hnodes1_eq u hu).1⟩
    have hno_match_w : ∀ u (hu : u < nodes.size),
        (nodes[u]'hu).saLo = (nodes[lp]'hlp_lt).saLo →
        (nodes[u]'hu).strDepth = lcpVal → False := by
      intro u hu hlo_u hdep_u
      by_cases hu_stk : u ∈ stk
      · rcases List.mem_append.mp (hstk_eq ▸ hu_stk) with hup | hu1
        · have := hpop_gt u hup; rw [stArray_getD_eq_getElem nodes hu] at this; omega
        · have := hstk1_dep_le u hu hu1; omega
      · have hc_closed := (hinv.node_core u hu).2.2.2.2.2.2.2.2.2.1 hu_stk
        have hc_lo := (hinv.node_core u hu).2.2.2.2.2.2.2.2.1 hrp
        simp only [hu_stk, ↓reduceIte] at hc_lo
        have hge := hlp_hc.2.2.1 ((nodes[u]'hu).saHi + 1) (by omega) (by omega)
        omega
    by_cases h1l : u₁ = leafIdx <;> by_cases h2l : u₂ = leafIdx
    · omega
    · subst h1l
      rw [hget3_leaf] at hlo
      by_cases h2w : u₂ = wIdx
      · subst h2w; rw [hget3_w] at hlo; dsimp only [leafNd, wNd] at hlo
        rw [hlpNd_eq] at hlo; dsimp only at hlo
        exact absurd hlo.symm (ne_of_lt (hlo_lt_r lp hlp_lt))
      · have hu2 : u₂ < nodes.size := by omega
        rw [(hnode3_lo_dep u₂ hu2).1] at hlo; dsimp only [leafNd] at hlo
        exact absurd hlo.symm (ne_of_lt (hlo_lt_r u₂ hu2))
    · subst h2l
      rw [hget3_leaf] at hlo
      by_cases h1w : u₁ = wIdx
      · subst h1w; rw [hget3_w] at hlo; dsimp only [leafNd, wNd] at hlo
        rw [hlpNd_eq] at hlo; dsimp only at hlo
        exact absurd hlo (ne_of_lt (hlo_lt_r lp hlp_lt))
      · have hu1 : u₁ < nodes.size := by omega
        rw [(hnode3_lo_dep u₁ hu1).1] at hlo; dsimp only [leafNd] at hlo
        exact absurd hlo (ne_of_lt (hlo_lt_r u₁ hu1))
    · by_cases h1w : u₁ = wIdx <;> by_cases h2w : u₂ = wIdx
      · omega
      · subst h1w
        have hu2 : u₂ < nodes.size := by omega
        rw [hget3_w, (hnode3_lo_dep u₂ hu2).1] at hlo
        rw [hget3_w, (hnode3_lo_dep u₂ hu2).2] at hdep
        dsimp only [wNd] at hlo hdep; rw [hlpNd_eq] at hlo
        exact False.elim (hno_match_w u₂ hu2 hlo.symm hdep.symm)
      · subst h2w
        have hu1 : u₁ < nodes.size := by omega
        rw [hget3_w, (hnode3_lo_dep u₁ hu1).1] at hlo
        rw [hget3_w, (hnode3_lo_dep u₁ hu1).2] at hdep
        dsimp only [wNd] at hlo hdep; rw [hlpNd_eq] at hlo
        exact False.elim (hno_match_w u₁ hu1 hlo hdep)
      · have hu1 : u₁ < nodes.size := by omega
        have hu2 : u₂ < nodes.size := by omega
        rw [(hnode3_lo_dep u₁ hu1).1, (hnode3_lo_dep u₂ hu2).1] at hlo
        rw [(hnode3_lo_dep u₁ hu1).2, (hnode3_lo_dep u₂ hu2).2] at hdep
        exact hinv.inj_lo_dep u₁ u₂ hu1 hu2 hlo hdep
  · -- `leaves_exist` (split `wIdx` + `leafIdx`)
    by_cases htr : t = r
    · subst htr
      refine ⟨leafIdx, by omega, ?_, ?_, ?_⟩
      · rw [hget3_leaf]
      · simp
      · rw [hget3_leaf]
    · obtain ⟨u, hu, hlo, hhi, hdep⟩ := hinv.leaves_exist t (by omega)
      have hu_not1 : u ∉ stk1 := fun hu1 => by
        have hu_stk : u ∈ stk := hstk_eq ▸ List.mem_append_right _ hu1
        simp only [hu_stk, ↓reduceIte] at hhi
        have hdep_le := hstk1_dep_le u hu hu1
        have hlt1 : lcpVal < T.size + 1 - (shift1SA T sa).getD (r - 1) 0 :=
          (lcp'_lt_leaf_depth hsa hlcp hrp hr).1
        rw [← hhi] at hdep; omega
      have hunot3 : u ∉ leafIdx :: wIdx :: stk1 := by rwa [hmem_stk3 u hu]
      refine ⟨u, by omega, ?_, ?_, ?_⟩
      · by_cases hulp : u = lp
        · subst hulp; rw [hget3_lp, hlpNd_eq]; exact hlo
        · rw [hget3_other u hu hulp, (hnodes1_eq u hu).2.1]; exact hlo
      · simp only [hunot3, ↓reduceIte]
        by_cases hulp : u = lp
        · subst hulp; rw [hget3_lp, hlpNd_eq]; simp only [hlp_mem, ↓reduceIte] at hhi; exact hhi
        · rw [hget3_other u hu hulp, hupd1 u hu]
          by_cases hup : u ∈ popped
          · have hu_stk : u ∈ stk := hstk_eq ▸ List.mem_append_left _ hup
            simp only [hu_stk, ↓reduceIte] at hhi; simp only [hup, ↓reduceIte]; exact hhi
          · have hu_not_stk : u ∉ stk := fun hm =>
              (List.mem_append.mp (hstk_eq ▸ hm)).elim hup hu_not1
            simp only [hu_not_stk, ↓reduceIte] at hhi; simp only [hup, ↓reduceIte]; exact hhi
      · by_cases hulp : u = lp
        · subst hulp; rw [hget3_lp, hlpNd_eq]; exact hdep
        · rw [hget3_other u hu hulp, (hnodes1_eq u hu).1]; exact hdep
  · -- `lcpNode_spec` (split `wIdx` + `leafIdx`)
    dsimp only [lcpNode1]
    rw [array_getD_setIfInBounds lcpNode r wIdx 0 (by rw [hinv.lcpNode_sz]; omega) k]
    by_cases hkr' : k = r
    · subst hkr'; simp only [↓reduceIte]
      refine ⟨by omega, by rw [hget3_w],
        by rw [hget3_w]; dsimp only [wNd]; rw [hlpNd_eq]; exact hlp_hc.1,
        fun h => absurd (List.mem_cons_of_mem _ List.mem_cons_self) h⟩
    · simp only [show r ≠ k by omega, ↓reduceIte]
      obtain ⟨hu, hdep, hlo, hhi⟩ := hinv.lcpNode_spec k hk1 (by omega)
      set u := lcpNode.getD k 0
      refine ⟨by omega, ?_, ?_, fun hunot3 => ?_⟩
      · by_cases hulp : u = lp
        · simp only [hulp, hget3_lp, hlpNd_eq]
          rw [← stArray_getD_eq_getElem nodes hlp_lt (d := ⟨0, 0, 0, 0, 0, 0⟩), ← hulp,
            stArray_getD_eq_getElem nodes hu]
          exact hdep
        · rw [hget3_other u hu hulp, (hnodes1_eq u hu).1]; exact hdep
      · by_cases hulp : u = lp
        · simp only [hulp, hget3_lp, hlpNd_eq]
          rw [← stArray_getD_eq_getElem nodes hlp_lt (d := ⟨0, 0, 0, 0, 0, 0⟩), ← hulp,
            stArray_getD_eq_getElem nodes hu]
          exact hlo
        · rw [hget3_other u hu hulp, (hnodes1_eq u hu).2.1]; exact hlo
      · have hu1 : u ∉ stk1 := by rwa [hmem_stk3 u hu] at hunot3
        by_cases hulp : u = lp
        · simp only [hulp, hget3_lp, hlpNd_eq]; omega
        · rw [hget3_other u hu hulp, hupd1 u hu]
          by_cases hup : u ∈ popped
          · simp only [hup, ↓reduceIte]; omega
          · simp only [hup, ↓reduceIte]
            exact hhi (fun hm => (List.mem_append.mp (hstk_eq ▸ hm)).elim hup hu1)

private theorem buildSTLoop_spec {T sa lcp : Array ℕ}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hlcp : lcp.toList = lcpArray T.toList sa.toList) :
    ∀ r nodes stk lcpNode, r ≤ T.size + 1 →
      STBuildInv T sa lcp r nodes stk lcpNode →
      let res := buildSTLoop T.size (shift1SA T sa) (shift1LCP lcp) r nodes stk lcpNode
      STBuildInv T sa lcp (T.size + 1) res.val.1 res.val.2.1 res.val.2.2 ∧
      res.cost + 4 * res.val.2.1.length ≤
        19 * (T.size + 1 - r) + 4 * stk.length + 1 := by
  intro r
  induction hrem : T.size + 1 - r generalizing r with
  | zero =>
    intro nodes stk lcpNode hr hinv
    have hreq : r = T.size + 1 := by omega
    subst hreq
    unfold buildSTLoop
    have hnot : ¬ T.size + 1 ≤ T.size := by omega
    simp only [hnot, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hinv, by omega⟩
  | succ rem ih =>
    intro nodes stk lcpNode hr hinv
    have hr_le : r ≤ T.size := by omega
    unfold buildSTLoop
    simp only [hr_le, ↓reduceIte, CostM.val_bind, CostM.cost_bind]
    set popRes := popStackLoop r ((shift1LCP lcp).getD r 0) nodes stk none
    set nodes1 := popRes.val.1
    set stk1 := popRes.val.2.1
    set lastPop := popRes.val.2.2
    set top := stk1.headD 0
    set topNd := nodes1.getD top ⟨0, 0, 0, 0, 0, 0⟩
    by_cases heq : topNd.strDepth = (shift1LCP lcp).getD r 0
    · simp only [heq, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      obtain ⟨hinv', hpc⟩ := buildSTLoop_step_eq hsa hlcp hr_le hinv heq
      obtain ⟨hres_inv, hres_cost⟩ := ih (r + 1) (by omega) _ _ _ (by omega) hinv'
      refine ⟨hres_inv, ?_⟩
      dsimp only [popRes, nodes1, stk1, lastPop, top, topNd] at hpc hres_cost ⊢
      omega
    · simp only [heq, ↓reduceIte]
      have hstep := buildSTLoop_step_lt hsa hlcp hr_le hinv heq
      dsimp only at hstep
      change match lastPop with | some lp => _ | none => False at hstep
      cases hlp : lastPop with
      | none => rw [hlp] at hstep; exact False.elim hstep
      | some lp =>
        rw [hlp] at hstep
        simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
        obtain ⟨hinv', hpc⟩ := hstep
        obtain ⟨hres_inv, hres_cost⟩ := ih (r + 1) (by omega) _ _ _ (by omega) hinv'
        refine ⟨hres_inv, ?_⟩
        dsimp only [popRes, nodes1, stk1, lastPop, top, topNd] at hpc hres_cost ⊢
        omega

/-- Post-flush finalized suffix tree invariant (all nodes closed with exact `[saLo, saHi]`). -/
structure STFinalInv (T sa lcp : Array ℕ)
    (nodes : Array STNode) (lcpNode : Array ℕ) : Prop where
  nodes_pos : 0 < nodes.size
  nodes_le : nodes.size ≤ 2 * T.size + 3
  lcpNode_sz : lcpNode.size = T.size + 1
  root_spec :
    let rt := nodes.getD 0 ⟨0, 0, 0, 0, 0, 0⟩
    rt.strDepth = 0 ∧ rt.saLo = 0 ∧ rt.saHi = T.size ∧ rt.repPos = (shift1SA T sa).getD 0 0 ∧
    rt.parent = 0 ∧ rt.slink = 0
  node_core : ∀ u (hu : u < nodes.size),
    let nd := nodes[u]'hu
    nd.saLo ≤ nd.saHi ∧ nd.saHi ≤ T.size ∧
    nd.repPos = (shift1SA T sa).getD nd.saLo 0 ∧
    nd.repPos + nd.strDepth ≤ T.size + 1 ∧
    nd.parent < nodes.size ∧
    nd.slink = 0 ∧
    (u ≠ 0 → (nodes.getD nd.parent ⟨0, 0, 0, 0, 0, 0⟩).strDepth < nd.strDepth) ∧
    (0 < nd.saLo → (shift1LCP lcp).getD nd.saLo 0 < nd.strDepth) ∧
    (nd.saHi < T.size → (shift1LCP lcp).getD (nd.saHi + 1) 0 < nd.strDepth) ∧
    (∀ k, nd.saLo < k → k ≤ nd.saHi → nd.strDepth ≤ (shift1LCP lcp).getD k 0) ∧
    (nd.saLo = nd.saHi → nd.repPos + nd.strDepth = T.size + 1 ∨ u = 0) ∧
    (nd.saLo < nd.saHi → ∃ k, nd.saLo < k ∧ k ≤ nd.saHi ∧ (shift1LCP lcp).getD k 0 = nd.strDepth) ∧
    (u ≠ 0 →
      let pnd := nodes.getD nd.parent ⟨0, 0, 0, 0, 0, 0⟩
      pnd.saLo ≤ nd.saLo ∧ nd.saHi ≤ pnd.saHi ∧
      (pnd.saLo < nd.saLo → (shift1LCP lcp).getD nd.saLo 0 = pnd.strDepth) ∧
      (nd.saHi < pnd.saHi → (shift1LCP lcp).getD (nd.saHi + 1) 0 = pnd.strDepth))
  inj_lo_dep : ∀ u₁ u₂ (h₁ : u₁ < nodes.size) (h₂ : u₂ < nodes.size),
    (nodes[u₁]'h₁).saLo = (nodes[u₂]'h₂).saLo →
    (nodes[u₁]'h₁).strDepth = (nodes[u₂]'h₂).strDepth → u₁ = u₂
  leaves_exist : ∀ t, t ≤ T.size → ∃ u, ∃ (hu : u < nodes.size),
    (nodes[u]'hu).saLo = t ∧ (nodes[u]'hu).saHi = t ∧
    (nodes[u]'hu).strDepth = T.size + 1 - (shift1SA T sa).getD t 0
  lcpNode_spec : ∀ k, 1 ≤ k → k ≤ T.size →
    let u := lcpNode.getD k 0
    ∃ hu : u < nodes.size,
      let nd := nodes[u]'hu
      nd.strDepth = (shift1LCP lcp).getD k 0 ∧
      nd.saLo ≤ k - 1 ∧ k ≤ nd.saHi

theorem buildSTNodes_spec {T sa lcp : Array ℕ}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hlcp : lcp.toList = lcpArray T.toList sa.toList) :
    let res := buildSTNodes T.size (shift1SA T sa) (shift1LCP lcp)
    STFinalInv T sa lcp res.val.1 res.val.2 ∧
    res.cost ≤ 24 * T.size + 32 := by
  unfold buildSTNodes
  simp only [CostM.val_replicate, CostM.cost_replicate, CostM.val_bind, CostM.val_charge,
    CostM.cost_bind, CostM.cost_charge]
  let root : STNode :=
    { strDepth := 0, saLo := 0, saHi := T.size, repPos := (shift1SA T sa).getD 0 0,
      parent := 0, slink := 0 }
  have hinit : STBuildInv T sa lcp 0 #[root] [0] (Array.replicate (T.size + 1) 0) :=
    { nodes_pos := by simp
      nodes_le := by simp
      lcpNode_sz := Array.size_replicate
      stk_ne := List.cons_ne_nil _ _
      stk_nodup := List.nodup_singleton 0
      stk_last := rfl
      stk_lt := fun u hu => by
        simp only [List.mem_singleton] at hu; subst hu; simp
      stk_chain := stChain_singleton 0
      root_spec := ⟨rfl, rfl, rfl, rfl, rfl⟩
      stk_head_zero := fun _ => rfl
      stk_head_pos := fun h => by omega
      stk_tail_lo := fun u hu => by cases hu
      node_core := fun u hu => by
        have hu0 : u = 0 := by
          simp only [List.size_toArray, List.length_cons, List.length_nil, zero_add,
            Order.lt_one_iff] at hu; exact hu
        subst hu0
        refine ⟨Nat.zero_le _, rfl, ?_, by simp [root], rfl, fun h => absurd rfl h,
          fun h => by dsimp only [root] at h; simp at h, fun _ => rfl, fun h => by omega,
          fun h => absurd List.mem_cons_self h, fun h => absurd rfl h⟩
        have := sa'_getD_le_size hsa (Nat.zero_le T.size)
        dsimp only [root]; simp only [Array.getElem_singleton]; omega
      inj_lo_dep := fun u₁ u₂ h₁ h₂ _ _ => by simp at h₁ h₂; omega
      leaves_exist := fun _ h => by omega
      lcpNode_spec := fun _ _ h => by omega }
  obtain ⟨hinv1, hcost1⟩ :=
    buildSTLoop_spec hsa hlcp 0 #[root] [0] (Array.replicate (T.size + 1) 0)
      (Nat.zero_le _) hinit
  set bRes := buildSTLoop T.size (shift1SA T sa) (shift1LCP lcp) 0 #[root] [0]
    (Array.replicate (T.size + 1) 0)
  obtain ⟨hsz2, hcost2, hupd2⟩ := flushStackLoop_spec T.size bRes.val.2.1 bRes.val.1
    hinv1.stk_nodup hinv1.stk_lt
  set nodes2 := (flushStackLoop T.size bRes.val.1 bRes.val.2.1).val
  have hnodes2_eq : ∀ u (hu : u < bRes.val.1.size),
      (nodes2[u]'(by omega)).strDepth = (bRes.val.1[u]'hu).strDepth ∧
      (nodes2[u]'(by omega)).saLo = (bRes.val.1[u]'hu).saLo ∧
      (nodes2[u]'(by omega)).repPos = (bRes.val.1[u]'hu).repPos ∧
      (nodes2[u]'(by omega)).parent = (bRes.val.1[u]'hu).parent ∧
      (nodes2[u]'(by omega)).slink = (bRes.val.1[u]'hu).slink ∧
      (nodes2[u]'(by omega)).saHi =
        if u ∈ bRes.val.2.1 then T.size else (bRes.val.1[u]'hu).saHi := by
    intro u hu; rw [hupd2 u hu]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hgetD2 : ∀ u (hu : u < bRes.val.1.size),
      (nodes2.getD u ⟨0, 0, 0, 0, 0, 0⟩).strDepth =
        (bRes.val.1.getD u ⟨0, 0, 0, 0, 0, 0⟩).strDepth ∧
      (nodes2.getD u ⟨0, 0, 0, 0, 0, 0⟩).saLo = (bRes.val.1.getD u ⟨0, 0, 0, 0, 0, 0⟩).saLo ∧
      (nodes2.getD u ⟨0, 0, 0, 0, 0, 0⟩).saHi =
        if u ∈ bRes.val.2.1 then T.size else (bRes.val.1.getD u ⟨0, 0, 0, 0, 0, 0⟩).saHi := by
    intro u hu
    rw [stArray_getD_eq_getElem nodes2 (by omega), stArray_getD_eq_getElem bRes.val.1 hu]
    have h := hnodes2_eq u hu
    exact ⟨h.1, h.2.1, h.2.2.2.2.2⟩
  refine ⟨?_, ?_⟩
  · refine
    { nodes_pos := by have := hinv1.nodes_pos; omega
      nodes_le := by have := hinv1.nodes_le; omega
      lcpNode_sz := hinv1.lcpNode_sz
      root_spec := by
        have h0in : 0 ∈ bRes.val.2.1 := hinv1.stk_last ▸ List.getLast_mem hinv1.stk_ne
        have h0 := hnodes2_eq 0 hinv1.nodes_pos
        rw [stArray_getD_eq_getElem nodes2 (by have := hinv1.nodes_pos; omega)]
        have hrt := hinv1.root_spec
        rw [stArray_getD_eq_getElem bRes.val.1 hinv1.nodes_pos] at hrt
        exact ⟨by rw [h0.1]; exact hrt.1, by rw [h0.2.1]; exact hrt.2.1,
          by rw [h0.2.2.2.2.2]; simp [h0in], by rw [h0.2.2.1]; exact hrt.2.2.1,
          by rw [h0.2.2.2.1]; exact hrt.2.2.2.1, by rw [h0.2.2.2.2.1]; exact hrt.2.2.2.2⟩
      node_core := fun u hu => by
        have hu1 : u < bRes.val.1.size := by omega
        have hcore := hinv1.node_core u hu1
        have h2 := hnodes2_eq u hu1
        have hpar_lt : (bRes.val.1[u]'hu1).parent < bRes.val.1.size := hcore.2.2.2.1
        have hpg := hgetD2 _ hpar_lt
        have hc := hcore.2.2.2.2.2.2.2.2.1 (Nat.succ_pos _)
        simp only [Nat.add_sub_cancel] at hc
        refine ⟨by rw [h2.2.1, h2.2.2.2.2.2]; exact hc.1,
          by rw [h2.2.2.2.2.2]; omega,
          by rw [h2.2.2.1, h2.2.1]; exact hcore.2.1,
          by rw [h2.2.2.1, h2.1]; exact hcore.2.2.1,
          by rw [h2.2.2.2.1]; omega,
          by rw [h2.2.2.2.2.1]; exact hcore.2.2.2.2.1,
          fun hu0 => by rw [h2.2.2.2.1, hpg.1, h2.1]; exact hcore.2.2.2.2.2.1 hu0,
          fun hlo => by
            rw [h2.2.1, h2.1]; exact hcore.2.2.2.2.2.2.1 (by rwa [h2.2.1] at hlo),
          fun hhi_lt => by
            rw [h2.2.2.2.2.2] at hhi_lt
            by_cases hus : u ∈ bRes.val.2.1
            · simp [hus] at hhi_lt
            · simp only [hus, ↓reduceIte] at hhi_lt
              rw [h2.2.2.2.2.2, h2.1]; simp only [hus, ↓reduceIte]
              exact (hcore.2.2.2.2.2.2.2.2.2.1 hus).2.2.2,
          fun k hk1 hk2 => by
            rw [h2.2.1] at hk1; rw [h2.2.2.2.2.2] at hk2; rw [h2.1]; exact hc.2.2.1 k hk1 hk2,
          fun heq => by
            rw [h2.2.1, h2.2.2.2.2.2] at heq; rw [h2.2.2.1, h2.1]; exact hc.2.2.2.1 heq,
          fun hlt => by
            rw [h2.2.1, h2.2.2.2.2.2] at hlt; rw [h2.2.1, h2.2.2.2.2.2, h2.1]
            exact hc.2.2.2.2 hlt,
          fun hu0 => by
            have hp := hcore.2.2.2.2.2.2.2.2.2.2 hu0 (Nat.succ_pos _)
            rw [h2.2.2.2.1]
            refine ⟨by rw [hpg.2.1, h2.2.1]; exact hp.1,
              by
                rw [h2.2.2.2.2.2, hpg.2.2]
                by_cases hps : (bRes.val.1[u]'hu1).parent ∈ bRes.val.2.1
                · simp only [hps, ↓reduceIte]; omega
                · obtain ⟨hus, hle⟩ := hp.2.1 hps
                  simp only [hps, hus, ↓reduceIte]; exact hle,
              fun hlt_lo => by
                rw [hpg.2.1, h2.2.1] at hlt_lo
                rw [h2.2.1, hpg.1]; exact hp.2.2.1 hlt_lo,
              fun hlt_hi => by
                rw [h2.2.2.2.2.2, hpg.2.2] at hlt_hi
                by_cases hus : u ∈ bRes.val.2.1
                · simp only [hus, ↓reduceIte] at hlt_hi
                  by_cases hps : (bRes.val.1[u]'hu1).parent ∈ bRes.val.2.1
                  · simp [hps] at hlt_hi
                  · exact absurd hus (hp.2.1 hps).1
                · simp only [hus, ↓reduceIte] at hlt_hi
                  rw [h2.2.2.2.2.2, hpg.1]; simp only [hus, ↓reduceIte]
                  apply hp.2.2.2 hus
                  by_cases hps : (bRes.val.1[u]'hu1).parent ∈ bRes.val.2.1
                  · exact Or.inl hps
                  · simp only [hps, ↓reduceIte] at hlt_hi; exact Or.inr hlt_hi⟩⟩
      inj_lo_dep := fun u₁ u₂ h₁ h₂ hlo hdep => by
        have hu1 : u₁ < bRes.val.1.size := by omega
        have hu2 : u₂ < bRes.val.1.size := by omega
        rw [(hnodes2_eq u₁ hu1).2.1, (hnodes2_eq u₂ hu2).2.1] at hlo
        rw [(hnodes2_eq u₁ hu1).1, (hnodes2_eq u₂ hu2).1] at hdep
        exact hinv1.inj_lo_dep u₁ u₂ hu1 hu2 hlo hdep
      leaves_exist := fun t ht => by
        obtain ⟨u, hu, hlo, hhi, hdep⟩ := hinv1.leaves_exist t (by omega)
        simp only [Nat.add_sub_cancel] at hhi
        exact ⟨u, by omega, by rw [(hnodes2_eq u hu).2.1]; exact hlo,
          by rw [(hnodes2_eq u hu).2.2.2.2.2]; exact hhi,
          by rw [(hnodes2_eq u hu).1]; exact hdep⟩
      lcpNode_spec := fun k hk1 hk => by
        obtain ⟨hu, hdep, hlo, hhi⟩ := hinv1.lcpNode_spec k hk1 (by omega)
        set u := bRes.val.2.2.getD k 0
        refine ⟨by omega, by rw [(hnodes2_eq u hu).1]; exact hdep,
          by rw [(hnodes2_eq u hu).2.1]; exact hlo, ?_⟩
        rw [(hnodes2_eq u hu).2.2.2.2.2]
        by_cases hus : u ∈ bRes.val.2.1
        · simp [hus, hk]
        · simp only [hus, ↓reduceIte]; exact hhi hus }
  · simp only [List.length_singleton, Nat.sub_zero] at hcost1
    change T.size + 1 + 1 + (bRes.cost + ((flushStackLoop T.size bRes.val.1 bRes.val.2.1).cost + 3))
      ≤ 24 * T.size + 32
    have hsum := Nat.add_le_add hcost1 hcost2
    omega

end Papers.arxiv_2508_05124
