module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Navarro, Francisco Olivares,
   "Optimal-Time Contextual Pattern Matching in Compressed Space", arXiv:2606.31030,
   https://arxiv.org/abs/2606.31030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31030.CDAWGGrammar

/-!
# CDAWG Path Grammar Telescoping and Exact Blind Search

This module proves that the `≤ m + 1` grammar nodes recorded along any root-to-locus right-edge
path in `CDAWG(S)` expand to the exact concatenated edge labels (`path_grammar_eval`), defines
deterministic blind search `blindSearch`, and proves `blindSearch_spec`: `P` occurs in `S` if and
only if blind search succeeds and the grammar-extracted length-`m` prefix equals `P`, yielding
either the unique occurrence (when landing at `sink`) or the exact locus `(u, h)` (when `u ≠ sink`).

## Main definitions

* `Papers.arxiv_2606_31030.CDAWGGrammar.tailStart`, `tailAfter`, `pathGrammarNodes`:
  telescoping grammar nodes associated with a right-edge path.
* `Papers.arxiv_2606_31030.CDAWGGrammar.findRightEdge`, `blindSearch`: deterministic blind
  search on `CDAWG(S)`.

## Main results

* `Papers.arxiv_2606_31030.CDAWGGrammar.path_grammar_eval`: exact grammar-path expansion.
* `Papers.arxiv_2606_31030.CDAWGGrammar.blindSearch_spec`: exact locus and occurrence
  characterization for `blindSearch`.
-/

public section

namespace Papers.arxiv_2606_31030.CDAWGGrammar

open Finset
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings

/-! ## Section 1: Path grammar telescoping -/

/-- Starting grammar node `tailStart(e) = xtailId(e.dst, idx(e))` for the first edge of a
blind-search path (`e.src = root`). -/
def tailStart (S : List ℕ) (sentinel : ℕ) (e : RightEdge (numNodes S sentinel)) :
    Fin (grammarSize S sentinel) :=
  xtailId S sentinel e.dst ((inRightEdges S sentinel e.dst).idxOf e)

/-- Continuation grammar node `tailAfter(e) = xtailId(e.dst, idx(e) + 1)` (or `0` if `e` is the
last incoming right-edge of `e.dst`) for every subsequent edge of a blind-search path. -/
def tailAfter (S : List ℕ) (sentinel : ℕ) (e : RightEdge (numNodes S sentinel)) :
    Fin (grammarSize S sentinel) :=
  let es := inRightEdges S sentinel e.dst
  let j := es.idxOf e
  if j + 1 < es.length then xtailId S sentinel e.dst (j + 1)
  else ⟨0, grammarSize_pos S sentinel⟩

private theorem minlen_le_edgeMinLen {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) {v : Fin (numNodes S sentinel)} (hvr : v ≠ rootNode S sentinel)
    {j : ℕ} (hj : j < (inRightEdges S sentinel v).length) :
    minlen S sentinel v ≤ edgeMinLen S sentinel ((inRightEdges S sentinel v)[j]'hj) := by
  set es := inRightEdges S sentinel v
  have hpart := inRightEdges_partition hno hpos hvr
  have hstep : ∀ d (hd : j + d < es.length),
      edgeMinLen S sentinel (es[j + d]'hd) ≤ edgeMinLen S sentinel (es[j]'hj) := by
    intro d
    induction d with
    | zero => intro _; exact le_refl _
    | succ d ihd =>
      intro hd
      have hprev := ihd (by omega)
      have hg := hpart.2.2.2 (j + d) hd
      change edgeMinLen S sentinel (es[j + d]'(by omega)) =
        edgeMaxLen S sentinel (es[j + d + 1]'hd) + 1 at hg
      have he_in' : es[j + d + 1]'hd ∈ inRightEdges S sentinel v := List.getElem_mem hd
      obtain ⟨hall', _⟩ := mem_inRightEdges_iff.mp he_in'
      obtain ⟨u', hns', c', _, heq'⟩ := mem_allRightEdges_iff.mp hall'
      have hlo' : edgeMinLen S sentinel (es[j + d + 1]'hd) ≤
          edgeMaxLen S sentinel (es[j + d + 1]'hd) := by
        rw [edgeMinLen_eq, edgeMaxLen_eq, heq', mkRightEdge_src]
        by_cases hsr' : u' = rootNode S sentinel
        · rw [hsr', minlen_root, nodeLabel_root hno hpos]; simp
        · have := (minlen_spec hno hpos hsr' hns').2.1; omega
      have hidx_jd : j + (d + 1) = j + d + 1 := by omega
      simp only [hidx_jd]
      omega
  have hlast := hstep (es.length - 1 - j) (by omega)
  have hidx : j + (es.length - 1 - j) = es.length - 1 := by omega
  simp only [hidx] at hlast
  have hl_eq := hpart.2.2.1
  change edgeMinLen S sentinel (es[es.length - 1]'(by omega)) = minlen S sentinel v at hl_eq
  change minlen S sentinel v ≤ edgeMinLen S sentinel (es[j]'hj)
  omega

theorem eval_tailStart_append_slink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) {e : RightEdge (numNodes S sentinel)}
    (he : e ∈ allRightEdges S sentinel) (hsr : e.src = rootNode S sentinel) :
    (cdawgSLP hno hpos).eval (tailStart S sentinel e) ++
      nodeLabel S sentinel (slink S sentinel e.dst) = e.label := by
  have hdst_nr : e.dst ≠ rootNode S sentinel := (edge_src_lt_dst hno hpos he).1
  have he_in : e ∈ inRightEdges S sentinel e.dst := mem_inRightEdges_iff.mpr ⟨he, rfl⟩
  set es := inRightEdges S sentinel e.dst
  set j := es.idxOf e
  have hj : j < es.length := List.idxOf_lt_length_iff.mpr he_in
  have hget : es[j]'hj = e := List.getElem_idxOf hj
  unfold tailStart
  rw [cdawgSLP_eval_xtailId hno hpos hdst_nr hj]
  simp only [show (inRightEdges S sentinel e.dst)[j]'hj = e from hget]
  have hsl := slink_spec hno hpos hdst_nr
  rw [hsl.2.1]
  have hsuf := inRightEdge_suffix hno he_in
  rw [hsr, nodeLabel_root hno hpos, List.nil_append] at hsuf
  have hmax : edgeMaxLen S sentinel e = e.label.length := by
    rw [edgeMaxLen_eq, hsr, nodeLabel_root hno hpos]; simp
  have hmin_le : minlen S sentinel e.dst ≤ e.label.length := by
    have hge := minlen_le_edgeMinLen hno hpos hdst_nr hj
    rw [show (inRightEdges S sentinel e.dst)[j]'hj = e from hget] at hge
    have hlo : edgeMinLen S sentinel e = e.label.length := by
      rw [edgeMinLen_eq, hsr, minlen_root]; simp
    omega
  have hmin_pos : 1 ≤ minlen S sentinel e.dst := by
    by_cases hvs : e.dst = sinkNode S sentinel
    · rw [hvs, minlen_sink hno hpos]
    · exact (minlen_spec hno hpos hdst_nr hvs).1
  have hlen_le : e.label.length ≤ (nodeLabel S sentinel e.dst).length := hsuf.length_le
  rw [hmax, suf_eq_drop]
  have hdrop_eq : (nodeLabel S sentinel e.dst).drop
      ((nodeLabel S sentinel e.dst).length - (minlen S sentinel e.dst - 1)) =
      ((nodeLabel S sentinel e.dst).drop
        ((nodeLabel S sentinel e.dst).length - e.label.length)).drop
        (e.label.length - minlen S sentinel e.dst + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hdrop_eq, List.take_append_drop]
  exact suf_eq_of_isSuffix hsuf

theorem eval_tailAfter_append_slink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) {e : RightEdge (numNodes S sentinel)}
    (he : e ∈ allRightEdges S sentinel) (hsr : e.src ≠ rootNode S sentinel) :
    (cdawgSLP hno hpos).eval (tailAfter S sentinel e) ++
      nodeLabel S sentinel (slink S sentinel e.dst) =
      nodeLabel S sentinel (slink S sentinel e.src) ++ e.label := by
  have hdst_nr : e.dst ≠ rootNode S sentinel := (edge_src_lt_dst hno hpos he).1
  have he_in : e ∈ inRightEdges S sentinel e.dst := mem_inRightEdges_iff.mpr ⟨he, rfl⟩
  set es := inRightEdges S sentinel e.dst
  set j := es.idxOf e
  have hj : j < es.length := List.idxOf_lt_length_iff.mpr he_in
  have hget : es[j]'hj = e := List.getElem_idxOf hj
  have hpart := inRightEdges_partition hno hpos hdst_nr
  have hsuf := inRightEdge_suffix hno he_in
  have hsl_src := slink_spec hno hpos hsr
  have hsl_dst := slink_spec hno hpos hdst_nr
  have hsrc_ns : e.src ≠ sinkNode S sentinel := by
    obtain ⟨u, hns, _, _, heq⟩ := mem_allRightEdges_iff.mp he
    rw [heq, mkRightEdge_src]; exact hns
  have hms_src := minlen_spec hno hpos hsr hsrc_ns
  have hmin_dst_pos : 1 ≤ minlen S sentinel e.dst := by
    by_cases hvs : e.dst = sinkNode S sentinel
    · rw [hvs, minlen_sink hno hpos]
    · exact (minlen_spec hno hpos hdst_nr hvs).1
  have htarget : suf (nodeLabel S sentinel e.dst) (edgeMinLen S sentinel e - 1) =
      nodeLabel S sentinel (slink S sentinel e.src) ++ e.label := by
    have hsuf' : (nodeLabel S sentinel (slink S sentinel e.src) ++ e.label) <:+
        nodeLabel S sentinel e.dst := by
      refine List.IsSuffix.trans ?_ hsuf
      rw [hsl_src.2.1]
      obtain ⟨p, hp⟩ := suf_isSuffix (nodeLabel S sentinel e.src) (minlen S sentinel e.src - 1)
      exact ⟨p, by rw [← List.append_assoc, hp]⟩
    have hlen' : (nodeLabel S sentinel (slink S sentinel e.src) ++ e.label).length =
        edgeMinLen S sentinel e - 1 := by
      rw [List.length_append, hsl_src.2.2.1, edgeMinLen_eq]; omega
    rw [← hlen']; exact suf_eq_of_isSuffix hsuf'
  rw [← htarget]
  unfold tailAfter; dsimp only
  by_cases hj1 : j + 1 < es.length
  · rw [ite_eq_left hj1, cdawgSLP_eval_xtailId hno hpos hdst_nr hj1]
    have hgap := hpart.2.2.2 j hj1
    change edgeMinLen S sentinel (es[j]'hj) =
      edgeMaxLen S sentinel (es[j + 1]'hj1) + 1 at hgap
    rw [hget] at hgap
    have hmax_next : edgeMaxLen S sentinel (es[j + 1]'hj1) = edgeMinLen S sentinel e - 1 := by omega
    rw [show (inRightEdges S sentinel e.dst)[j + 1]'hj1 = es[j + 1]'hj1 from rfl, hmax_next]
    rw [hsl_dst.2.1]
    have hmin_le : minlen S sentinel e.dst ≤ edgeMinLen S sentinel e - 1 := by
      have hge := minlen_le_edgeMinLen hno hpos hdst_nr hj1
      change minlen S sentinel e.dst ≤ edgeMinLen S sentinel (es[j + 1]'hj1) at hge
      have he1_all := (mem_inRightEdges_iff.mp (List.getElem_mem hj1)).1
      obtain ⟨u1, hns1, c1, _, heq1⟩ := mem_allRightEdges_iff.mp he1_all
      have hlo1 : edgeMinLen S sentinel (es[j + 1]'hj1) ≤
          edgeMaxLen S sentinel (es[j + 1]'hj1) := by
        rw [edgeMinLen_eq, edgeMaxLen_eq, heq1, mkRightEdge_src]
        by_cases hsr1 : u1 = rootNode S sentinel
        · rw [hsr1, minlen_root, nodeLabel_root hno hpos]; simp
        · have := (minlen_spec hno hpos hsr1 hns1).2.1; omega
      omega
    have hle_dst : edgeMinLen S sentinel e - 1 ≤ (nodeLabel S sentinel e.dst).length := by
      have := hsuf.length_le; rw [List.length_append] at this; rw [edgeMinLen_eq]; omega
    simp only [suf_eq_drop]
    have hdrop_eq : (nodeLabel S sentinel e.dst).drop
        ((nodeLabel S sentinel e.dst).length - (minlen S sentinel e.dst - 1)) =
        ((nodeLabel S sentinel e.dst).drop
          ((nodeLabel S sentinel e.dst).length - (edgeMinLen S sentinel e - 1))).drop
          (edgeMinLen S sentinel e - 1 - minlen S sentinel e.dst + 1) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hdrop_eq, List.take_append_drop]
  · rw [ite_eq_right hj1]
    have hroot0 : (⟨0, grammarSize_pos S sentinel⟩ : Fin (grammarSize S sentinel)) =
        (cdawgSLP hno hpos).leftTree.root :=
      Fin.ext ((cdawgSLP hno hpos).root_eq_zero).symm
    have hroot_eval : (cdawgSLP hno hpos).eval ⟨0, grammarSize_pos S sentinel⟩ = [] := by
      rw [hroot0]; exact (cdawgSLP hno hpos).eval_root
    rw [hroot_eval, List.nil_append, hsl_dst.2.1]
    have hj_last : j = es.length - 1 := by omega
    have hl_eq := hpart.2.2.1
    change edgeMinLen S sentinel (es[es.length - 1]'(by omega)) =
      minlen S sentinel e.dst at hl_eq
    have he_last : es[j]'hj = es[es.length - 1]'(by omega) :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hj_last, List.getElem?_eq_getElem])
    have hmin_eq : edgeMinLen S sentinel e = minlen S sentinel e.dst := by
      calc edgeMinLen S sentinel e
          = edgeMinLen S sentinel (es[j]'hj) := by rw [hget]
        _ = edgeMinLen S sentinel (es[es.length - 1]'(by omega)) := by rw [he_last]
        _ = minlen S sentinel e.dst := hl_eq
    rw [hmin_eq]

/-- Sequence of grammar nodes whose concatenated expansions spell the exact concatenated edge labels
along a non-empty right-edge path `edges` starting at `root`. -/
def pathGrammarNodes (S : List ℕ) (sentinel : ℕ)
    (edges : List (RightEdge (numNodes S sentinel))) : List (Fin (grammarSize S sentinel)) :=
  match edges with
  | [] => []
  | e₁ :: rest =>
    let lastDst := (e₁ :: rest).getLast (List.cons_ne_nil _ _) |>.dst
    tailStart S sentinel e₁ :: rest.map (tailAfter S sentinel) ++
      [lId S sentinel (slink S sentinel lastDst)]

/-- Unfolding equation for `pathGrammarNodes` on a non-empty path. -/
theorem pathGrammarNodes_cons (S : List ℕ) (sentinel : ℕ)
    (e₁ : RightEdge (numNodes S sentinel)) (rest : List (RightEdge (numNodes S sentinel))) :
    pathGrammarNodes S sentinel (e₁ :: rest) =
      tailStart S sentinel e₁ :: rest.map (tailAfter S sentinel) ++
        [lId S sentinel (slink S sentinel ((e₁ :: rest).getLast (List.cons_ne_nil _ _)).dst)] := by
  unfold pathGrammarNodes; rfl

/-- Valid non-empty right-edge path in `CDAWG(S)` starting at `root`. -/
@[expose] def IsRightPath (S : List ℕ) (sentinel : ℕ)
    (edges : List (RightEdge (numNodes S sentinel))) : Prop :=
  edges ≠ [] ∧
  (∀ e ∈ edges, e ∈ allRightEdges S sentinel) ∧
  (∀ h : 0 < edges.length, (edges[0]'h).src = rootNode S sentinel) ∧
  (∀ i (hi : i + 1 < edges.length), (edges[i + 1]'hi).src = (edges[i]'(by omega)).dst)

/-- **Path grammar telescoping theorem**: for every valid right-edge path `edges` from `root`,
the `edges.length + 1` grammar nodes `pathGrammarNodes S sentinel edges` expand to the EXACT
concatenated edge labels `(edges.map RightEdge.label).flatten`. -/
theorem path_grammar_eval {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (hpos : 0 < S.length)
    {edges : List (RightEdge (numNodes S sentinel))} (hp : IsRightPath S sentinel edges) :
    ((pathGrammarNodes S sentinel edges).map (cdawgSLP hno hpos).eval).flatten =
      (edges.map RightEdge.label).flatten := by
  obtain ⟨hne, hall, hstart, hchain⟩ := hp
  cases edges with
  | nil => exact absurd rfl hne
  | cons e₁ rest =>
    have he1_all : e₁ ∈ allRightEdges S sentinel := hall e₁ (by simp)
    have he1_src : e₁.src = rootNode S sentinel := hstart (by simp)
    have haux : ∀ rs : List (RightEdge (numNodes S sentinel)),
        (∀ e ∈ rs, e ∈ allRightEdges S sentinel) →
        (∀ i (hi : i + 1 < (e₁ :: rs).length),
          ((e₁ :: rs)[i + 1]'hi).src = ((e₁ :: rs)[i]'(by omega)).dst) →
        ((tailStart S sentinel e₁ :: rs.map (tailAfter S sentinel)).map
            (cdawgSLP hno hpos).eval).flatten ++
          nodeLabel S sentinel (slink S sentinel ((e₁ :: rs).getLast (List.cons_ne_nil _ _)).dst) =
        ((e₁ :: rs).map RightEdge.label).flatten := by
      intro rs
      induction rs using List.reverseRecOn with
      | nil =>
        intro _ _
        simp only [List.map_nil, List.map_cons, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.getLast_singleton]
        exact eval_tailStart_append_slink hno hpos he1_all he1_src
      | append_singleton rs e_last ih =>
        intro hall_r hch_r
        have hih := ih (fun e he => hall_r e (by simp [he])) (fun i hi => by
          have hi' : i + 1 < (e₁ :: (rs ++ [e_last])).length := by simp at hi ⊢; omega
          have h := hch_r i hi'
          have h1 : (e₁ :: (rs ++ [e_last]))[i + 1]'hi' = (e₁ :: rs)[i + 1]'hi := by
            simp only [List.getElem_cons_succ]
            exact List.getElem_append_left (by simp at hi; omega)
          have h2 : (e₁ :: (rs ++ [e_last]))[i]'(by omega) = (e₁ :: rs)[i]'(by omega) := by
            cases i with
            | zero => rfl
            | succ i' =>
              simp only [List.getElem_cons_succ]
              exact List.getElem_append_left (by simp at hi; omega)
          rw [h1, h2] at h; exact h)
        have he_last_all : e_last ∈ allRightEdges S sentinel := hall_r e_last (by simp)
        have hprev_eq : e_last.src = ((e₁ :: rs).getLast (List.cons_ne_nil _ _)).dst := by
          have hi : rs.length + 1 < (e₁ :: (rs ++ [e_last])).length := by simp
          have h := hch_r rs.length hi
          have h1 : (e₁ :: (rs ++ [e_last]))[rs.length + 1]'hi = e_last := by
            simp [List.getElem_append_right]
          have h2 : (e₁ :: (rs ++ [e_last]))[rs.length]'(by omega) =
              (e₁ :: rs).getLast (List.cons_ne_nil _ _) := by
            rw [List.getLast_eq_getElem]
            cases rs with
            | nil => rfl
            | cons r rs' =>
              simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ]
              exact List.getElem_append_left (by simp)
          rw [h1, h2] at h; exact h
        have hprev_nr : e_last.src ≠ rootNode S sentinel := by
          rw [hprev_eq]
          have hmem : (e₁ :: rs).getLast (List.cons_ne_nil _ _) ∈ e₁ :: rs :=
            List.getLast_mem _
          have hall_p : (e₁ :: rs).getLast (List.cons_ne_nil _ _) ∈ allRightEdges S sentinel := by
            rcases List.mem_cons.mp hmem with h1 | hmr
            · rw [h1]; exact he1_all
            · exact hall_r _ (by simp [hmr])
          exact (edge_src_lt_dst hno hpos hall_p).1
        have hstep := eval_tailAfter_append_slink hno hpos he_last_all hprev_nr
        rw [hprev_eq] at hstep
        have hlast_eq : (e₁ :: (rs ++ [e_last])).getLast (List.cons_ne_nil _ _) = e_last := by
          simp
        rw [hlast_eq]
        simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_append, List.flatten_nil, List.append_nil, List.append_assoc]
        rw [hstep]
        simp only [List.map_cons, List.flatten_cons] at hih
        rw [← List.append_assoc, ← List.append_assoc, hih, List.append_assoc]
    unfold pathGrammarNodes
    simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
    rw [cdawgSLP_eval_lId hno hpos]
    exact haux rest (fun e he => hall e (by simp [he])) hchain

/-! ## Section 2: Deterministic blind search and locus specification -/

/-- Outgoing right-edge lookup from `u` by first symbol `c`. -/
def findRightEdge (S : List ℕ) (sentinel : ℕ) (u : Fin (numNodes S sentinel)) (c : ℕ) :
    Option (RightEdge (numNodes S sentinel)) :=
  (rightEdgesFrom S sentinel u).find? (fun e => decide (e.label.head? = some c))

theorem findRightEdge_eq_some_iff {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {u : Fin (numNodes S sentinel)} {c : ℕ} {e : RightEdge (numNodes S sentinel)} :
    findRightEdge S sentinel u c = some e ↔
      u ≠ sinkNode S sentinel ∧ c ∈ rightExts S sentinel (nodeLabel S sentinel u) ∧
        e = mkRightEdge S sentinel u c := by
  unfold findRightEdge
  constructor
  · intro hf
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [decide_eq_true_eq] at hpred
    obtain ⟨hns, c', hc', rfl⟩ := mem_rightEdgesFrom_iff.mp hmem
    have hsp := mkRightEdge_spec hno hns hc'
    have hhead : (mkRightEdge S sentinel u c').label.head? = some c' := by
      rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hsp.2.1), Option.some.injEq,
        List.head_eq_getElem_zero]
      exact hsp.2.2.1
    rw [hhead, Option.some.injEq] at hpred
    subst hpred
    exact ⟨hns, hc', rfl⟩
  · rintro ⟨hns, hc, rfl⟩
    have hmem : mkRightEdge S sentinel u c ∈ rightEdgesFrom S sentinel u :=
      mem_rightEdgesFrom_iff.mpr ⟨hns, c, hc, rfl⟩
    have hsp := mkRightEdge_spec hno hns hc
    have hhead : (mkRightEdge S sentinel u c).label.head? = some c := by
      rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hsp.2.1), Option.some.injEq,
        List.head_eq_getElem_zero]
      exact hsp.2.2.1
    have hsome : ((rightEdgesFrom S sentinel u).find?
        (fun e => decide (e.label.head? = some c))).isSome := by
      rw [List.find?_isSome]
      exact ⟨mkRightEdge S sentinel u c, hmem, by simp [hhead]⟩
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hsome
    have hmem' := List.mem_of_find?_eq_some he'
    have hpred' := List.find?_some he'
    simp only [decide_eq_true_eq] at hpred'
    obtain ⟨_, c', hc', rfl⟩ := mem_rightEdgesFrom_iff.mp hmem'
    have hsp' := mkRightEdge_spec hno hns hc'
    have hhead' : (mkRightEdge S sentinel u c').label.head? = some c' := by
      rw [List.head?_eq_some_head (List.ne_nil_of_length_pos hsp'.2.1), Option.some.injEq,
        List.head_eq_getElem_zero]
      exact hsp'.2.2.1
    rw [hhead', Option.some.injEq] at hpred'
    subst hpred'
    exact he'

/-- Fuel-bounded blind-search walk on `CDAWG(S)` for pattern `P`. -/
def blindSearchAux (S : List ℕ) (sentinel : ℕ) (P : List ℕ) :
    ℕ → Fin (numNodes S sentinel) → ℕ → List (RightEdge (numNodes S sentinel)) →
      Option (Fin (numNodes S sentinel) × ℕ × List (RightEdge (numNodes S sentinel)))
  | 0, u, h, acc => if P.length ≤ h then some (u, h, acc.reverse) else none
  | fuel + 1, u, h, acc =>
    if hh : h < P.length then
      match findRightEdge S sentinel u (P[h]'hh) with
      | none => none
      | some e => blindSearchAux S sentinel P fuel e.dst (h + e.label.length) (e :: acc)
    else some (u, h, acc.reverse)

/-- Deterministic blind search for pattern `P` in `CDAWG(S)`, returning `some (u, h, edges)` when
a right-edge path from `root` covers length `h ≥ P.length`. -/
def blindSearch (S : List ℕ) (sentinel : ℕ) (P : List ℕ) :
    Option (Fin (numNodes S sentinel) × ℕ × List (RightEdge (numNodes S sentinel))) :=
  blindSearchAux S sentinel P (P.length + 1) (rootNode S sentinel) 0 []

/-- Unfolding equation for `blindSearch` in terms of `blindSearchAux`. -/
theorem blindSearch_eq_aux (S : List ℕ) (sentinel : ℕ) (P : List ℕ) :
    blindSearch S sentinel P =
      blindSearchAux S sentinel P (P.length + 1) (rootNode S sentinel) 0 [] := by
  unfold blindSearch; rfl

/-- Step equation for `blindSearchAux` when `h < P.length`. -/
theorem blindSearchAux_succ_of_lt (S : List ℕ) (sentinel : ℕ) (P : List ℕ)
    (fuel : ℕ) (u : Fin (numNodes S sentinel)) {h : ℕ} (hh : h < P.length)
    (acc : List (RightEdge (numNodes S sentinel))) :
    blindSearchAux S sentinel P (fuel + 1) u h acc =
      match findRightEdge S sentinel u (P[h]'hh) with
      | none => none
      | some e => blindSearchAux S sentinel P fuel e.dst (h + e.label.length) (e :: acc) := by
  conv_lhs => unfold blindSearchAux
  rw [dite_eq_left hh]
  rfl

/-- Termination equation for `blindSearchAux` when `P.length ≤ h`. -/
theorem blindSearchAux_of_ge_public (S : List ℕ) (sentinel : ℕ) (P : List ℕ)
    (fuel : ℕ) (u : Fin (numNodes S sentinel)) {h : ℕ}
    (acc : List (RightEdge (numNodes S sentinel))) (hle : P.length ≤ h) :
    blindSearchAux S sentinel P fuel u h acc = some (u, h, acc.reverse) := by
  cases fuel with
  | zero => unfold blindSearchAux; rw [ite_eq_left hle]
  | succ f => unfold blindSearchAux; rw [dite_eq_right (by omega)]

private theorem endPos_append_eq_of_endPos_eq {S : List ℕ} {sentinel : ℕ}
    {a b : List ℕ} (hab : endPos S a = endPos S b) :
    ∀ t : List ℕ, sentinel ∉ t → endPos S (a ++ t) = endPos S (b ++ t) := by
  intro t
  induction t using List.reverseRecOn with
  | nil => intro _; simpa using hab
  | append_singleton t c ih =>
    intro hnt
    have hc : c ≠ sentinel := fun h => hnt (by simp [h])
    have hih := ih (fun h => hnt (by simp [h]))
    rw [← List.append_assoc, ← List.append_assoc]
    ext x
    simp only [mem_endPos, occursPos_append_singleton hc, Finset.mem_filter,
      List.length_append, List.length_singleton]
    constructor
    · rintro ⟨i, ⟨hi, hre⟩, rfl⟩
      have he1 : i + (a ++ t).length ∈ endPos S (b ++ t) := by
        rw [← hih]; exact mem_endPos.mpr ⟨i, hi, rfl⟩
      obtain ⟨j, hj, hje⟩ := mem_endPos.mp he1
      simp only [List.length_append] at hje
      exact ⟨j, ⟨hj, by rwa [hje]⟩, by omega⟩
    · rintro ⟨j, ⟨hj, hre⟩, rfl⟩
      have he1 : j + (b ++ t).length ∈ endPos S (a ++ t) := by
        rw [hih]; exact mem_endPos.mpr ⟨j, hj, rfl⟩
      obtain ⟨i, hi, hie⟩ := mem_endPos.mp he1
      simp only [List.length_append] at hie
      exact ⟨i, ⟨hi, by rwa [hie]⟩, by omega⟩

private theorem occursPos_eq_image_of_endPos_eq {S u v : List ℕ}
    (hle : u.length ≤ v.length) (hend : endPos S u = endPos S v) :
    occursPos S u = (occursPos S v).image (fun j => j + (v.length - u.length)) := by
  ext i
  simp only [Finset.mem_image]
  constructor
  · intro hi
    have h1 : i + u.length ∈ endPos S v := by rw [← hend]; exact mem_endPos.mpr ⟨i, hi, rfl⟩
    obtain ⟨j, hj, hje⟩ := mem_endPos.mp h1
    exact ⟨j, hj, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    have h1 : j + v.length ∈ endPos S u := by rw [hend]; exact mem_endPos.mpr ⟨j, hj, rfl⟩
    obtain ⟨i', hi', hi'e⟩ := mem_endPos.mp h1
    have : i' = j + (v.length - u.length) := by omega
    rwa [← this]

private theorem blindSearchAux_of_ge {S P : List ℕ} {sentinel : ℕ}
    (fuel : ℕ) (u : Fin (numNodes S sentinel)) {h : ℕ}
    (acc : List (RightEdge (numNodes S sentinel))) (hle : P.length ≤ h) :
    blindSearchAux S sentinel P fuel u h acc = some (u, h, acc.reverse) := by
  cases fuel with
  | zero => unfold blindSearchAux; rw [ite_eq_left hle]
  | succ f => unfold blindSearchAux; rw [dite_eq_right (by omega)]

private theorem blindSearchAux_sink_of_lt {S P : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {fuel : ℕ} (hf : 1 ≤ fuel) {h : ℕ} (hlt : h < P.length)
    (acc : List (RightEdge (numNodes S sentinel))) :
    blindSearchAux S sentinel P fuel (sinkNode S sentinel) h acc = none := by
  cases fuel with
  | zero => omega
  | succ f =>
    unfold blindSearchAux; rw [dite_eq_left hlt]
    have hnone : findRightEdge S sentinel (sinkNode S sentinel) (P[h]'hlt) = none := by
      cases hq : findRightEdge S sentinel (sinkNode S sentinel) (P[h]'hlt) with
      | none => rfl
      | some e => exact absurd rfl (findRightEdge_eq_some_iff hno |>.mp hq).1
    rw [hnone]

private theorem blindSearchAux_inv {S P : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hPpos : 0 < P.length) (hPno : sentinel ∉ P) :
    ∀ fuel u h acc,
      h < P.length →
      P.length ≤ h + fuel →
      u ≠ sinkNode S sentinel →
      let W := (acc.reverse.map RightEdge.label).flatten
      W.length = h ∧
      (∀ e ∈ acc, e ∈ allRightEdges S sentinel) ∧
      (acc = [] → u = rootNode S sentinel ∧ h = 0) ∧
      (∀ hne : acc ≠ [],
        (∀ h0 : 0 < acc.reverse.length, (acc.reverse[0]'h0).src = rootNode S sentinel) ∧
        (∀ i (hi : i + 1 < acc.reverse.length),
          (acc.reverse[i + 1]'hi).src = (acc.reverse[i]'(by omega)).dst) ∧
        (acc.reverse.getLast (by simp [hne])).dst = u) ∧
      W <:+ nodeLabel S sentinel u ∧
      endPos S W = endPos S (nodeLabel S sentinel u) ∧
      acc.length ≤ h ∧
      (∀ i ∈ occursPos S P, i ∈ occursPos S W ∧ W = P.take h) →
      match blindSearchAux S sentinel P fuel u h acc with
      | none => occursPos S P = ∅
      | some (u_end, h_end, edges) =>
        IsRightPath S sentinel edges ∧
        edges.length ≤ P.length ∧
        (edges.map RightEdge.label).flatten.length = h_end ∧
        P.length ≤ h_end ∧
        ∃ hne : edges ≠ [],
          (edges.getLast hne).dst = u_end ∧
          (let W_end := (edges.map RightEdge.label).flatten
           if W_end.take P.length = P then
             if u_end = sinkNode S sentinel then
               let eLast := edges.getLast hne
               let hPrev := h_end - eLast.label.length
               hPrev < P.length ∧
               hPrev ≤ (nodeLabel S sentinel eLast.src).length ∧
               occursPos S P =
                 {eLast.occPos + ((nodeLabel S sentinel eLast.src).length - hPrev)}
             else
               h_end ≤ (nodeLabel S sentinel u_end).length ∧
               W_end = suf (nodeLabel S sentinel u_end) h_end ∧
               P <+: W_end ∧
               occursPos S P = occursPos S W_end ∧
               endPos S W_end = endPos S (nodeLabel S sentinel u_end) ∧
               occursPos S P = (occursPos S (nodeLabel S sentinel u_end)).image
                 (fun j => j + ((nodeLabel S sentinel u_end).length - h_end))
           else occursPos S P = ∅) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hlt hfuel; omega
  | succ fuel ih =>
    intro u h acc hlt hfuel huns
    dsimp only
    intro hinv
    obtain ⟨hWlen, hall, hnil, hcons, hWsuf, hWend, hlen_acc, hPinv⟩ := hinv
    set W := (acc.reverse.map RightEdge.label).flatten
    set c := P[h]'hlt
    have hc_ne_s : c ≠ sentinel := fun hcs => hPno (hcs ▸ List.getElem_mem hlt)
    unfold blindSearchAux; rw [dite_eq_left hlt]
    cases hfind : findRightEdge S sentinel u c with
    | none =>
      dsimp only
      ext i; simp only [Finset.notMem_empty, iff_false]
      intro hiP
      have ⟨hiW, _⟩ := hPinv i hiP
      have ⟨hleP, hsubP⟩ := mem_occursPos.mp hiP
      have hre : rightExtChar S sentinel (i + W.length) = c := by
        rw [hWlen, rightExtChar_of_lt (by omega)]
        have hg := congrArg (fun l => l[h]?) hsubP
        rw [List.getElem?_eq_getElem (by rw [sub_length hleP]; exact hlt),
          List.getElem?_eq_getElem hlt, Option.some.injEq, sub_getElem hleP hlt] at hg
        exact hg
      have hc_extW : c ∈ rightExts S sentinel W := Finset.mem_image.mpr ⟨i, hiW, hre⟩
      have hc_extU : c ∈ rightExts S sentinel (nodeLabel S sentinel u) := by
        rw [rightExts_eq_endPos_image, ← hWend, ← rightExts_eq_endPos_image]; exact hc_extW
      have hsome := (findRightEdge_eq_some_iff hno).mpr ⟨huns, hc_extU, rfl⟩
      rw [hfind] at hsome; exact absurd hsome (by simp)
    | some e =>
      dsimp only
      obtain ⟨_, hc_ext, rfl⟩ := (findRightEdge_eq_some_iff hno).mp hfind
      set e := mkRightEdge S sentinel u c
      have he_sp := mkRightEdge_spec hno huns hc_ext
      have he_src : e.src = u := mkRightEdge_src S sentinel u c
      have he_all : e ∈ allRightEdges S sentinel :=
        mem_allRightEdges_iff.mpr ⟨u, huns, c, hc_ext, rfl⟩
      have he_pos : 0 < e.label.length := he_sp.2.1
      set h' := h + e.label.length
      set acc' := e :: acc
      have hW'_eq : (acc'.reverse.map RightEdge.label).flatten = W ++ e.label := by
        simp [acc', W]
      have hW'_len : (acc'.reverse.map RightEdge.label).flatten.length = h' := by
        rw [hW'_eq, List.length_append, hWlen]
      have hacc'_ne : acc'.reverse ≠ [] := by simp [acc']
      have hlast'_eq : acc'.reverse.getLast hacc'_ne = e := by
        simp [acc']
      have hpath' : IsRightPath S sentinel acc'.reverse := by
        refine ⟨hacc'_ne, fun x hx => ?_, ?_, ?_⟩
        · rw [List.mem_reverse, List.mem_cons] at hx
          rcases hx with rfl | hxa
          · exact he_all
          · exact hall x hxa
        · intro h0
          cases acc with
          | nil => simp [acc', he_src, (hnil rfl).1]
          | cons a as =>
            have hrev : acc'.reverse = (a :: as).reverse ++ [e] := List.reverse_cons
            simp only [hrev]
            rw [List.getElem_append_left (by simp : 0 < (a :: as).reverse.length)]
            exact (hcons (List.cons_ne_nil _ _)).1 (by simp)
        · intro i hi
          cases acc with
          | nil => simp [acc'] at hi
          | cons a as =>
            have hrev : acc'.reverse = (a :: as).reverse ++ [e] := List.reverse_cons
            simp only [hrev, List.length_append, List.length_singleton] at hi
            by_cases hi2 : i + 1 < (a :: as).reverse.length
            · simp only [hrev]
              rw [List.getElem_append_left hi2, List.getElem_append_left (by omega)]
              exact (hcons (List.cons_ne_nil _ _)).2.1 i hi2
            · have hi_eq : i = (a :: as).reverse.length - 1 := by omega
              simp only [hrev]
              rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
              have h0i : i + 1 - (a :: as).reverse.length = 0 := by omega
              simp only [h0i, List.getElem_singleton, he_src]
              have hgl := (hcons (List.cons_ne_nil _ _)).2.2
              rw [List.getLast_eq_getElem] at hgl
              simpa [hi_eq] using hgl.symm
      -- Any occurrence `i ∈ occursPos S P` satisfies `i ∈ occursPos S (W ++ [c])`
      have hocc_Wc : ∀ i ∈ occursPos S P, i ∈ occursPos S (W ++ [c]) := by
        intro i hiP
        have ⟨hiW, _⟩ := hPinv i hiP
        have ⟨hleP, hsubP⟩ := mem_occursPos.mp hiP
        rw [occursPos_append_singleton hc_ne_s, Finset.mem_filter]
        refine ⟨hiW, ?_⟩
        rw [hWlen, rightExtChar_of_lt (by omega)]
        have hg := congrArg (fun l => l[h]?) hsubP
        rw [List.getElem?_eq_getElem (by rw [sub_length hleP]; exact hlt),
          List.getElem?_eq_getElem hlt, Option.some.injEq, sub_getElem hleP hlt] at hg
        exact hg
      by_cases hed : e.dst = sinkNode S sentinel
      · have hl := he_sp.2.2.2.1 hed
        have hW_le_u : h ≤ (nodeLabel S sentinel u).length := by rw [← hWlen]; exact hWsuf.length_le
        -- Every `i ∈ occursPos S P` MUST equal `p₀ = e.occPos + (|ℓ(u)| - h)`
        set p₀ := e.occPos + ((nodeLabel S sentinel u).length - h)
        have huniq : ∀ i ∈ occursPos S P, i = p₀ := by
          intro i hiP
          have hiWc := hocc_Wc i hiP
          rw [occursPos_append_singleton hc_ne_s, Finset.mem_filter] at hiWc
          have he_i : i + W.length ∈ endPos S (nodeLabel S sentinel u) := by
            rw [← hWend]; exact mem_endPos.mpr ⟨i, hiWc.1, rfl⟩
          obtain ⟨j, hj, hje⟩ := mem_endPos.mp he_i
          have hj_eq : j = e.occPos := hl.2.2.1 j hj (by rw [hje]; exact hiWc.2)
          omega
        -- Also `S.drop p₀ ++ [sentinel] = W ++ e.label`
        have hdrop_p0 : S.drop p₀ ++ [sentinel] = W ++ e.label := by
          obtain ⟨hle_occ, hsub_occ⟩ := mem_occursPos.mp hl.1
          have hW_eq : W = (nodeLabel S sentinel u).drop ((nodeLabel S sentinel u).length - h) := by
            rw [← hWlen]; exact (suf_eq_of_isSuffix hWsuf).symm
          have h1 : S.drop p₀ =
              (S.drop p₀).take h ++ S.drop (p₀ + h) := by
            conv_lhs => rw [← List.take_append_drop h (S.drop p₀)]
            rw [List.drop_drop, Nat.add_comm]
          have h2 : (S.drop p₀).take h = W := by
            set L := (nodeLabel S sentinel u).length
            have hW_eq' : W = (sub S e.occPos L).drop (L - h) := by
              rw [hsub_occ]; exact hW_eq
            rw [hW_eq', sub_eq_drop_take]
            rw [List.drop_take, List.drop_drop]
            have ha : e.occPos + (L - h) = p₀ := rfl
            have hb : L - (L - h) = h := by omega
            rw [ha, hb]
          have h3 : p₀ + h = e.occPos + (nodeLabel S sentinel u).length := by omega
          rw [h1, h2, h3, List.append_assoc, ← hl.2.2.2.1]
        by_cases hlt' : h' < P.length
        · rw [hed, blindSearchAux_sink_of_lt hno (by omega) hlt' acc']
          ext i; simp only [Finset.notMem_empty, iff_false]
          intro hiP
          have hi_eq := huniq i hiP
          have hleP := (mem_occursPos.mp hiP).1
          have hlen_l : e.occPos + (nodeLabel S sentinel u).length + e.label.length =
              S.length + 1 := hl.2.2.2.2
          omega
        · have hge' : P.length ≤ h' := by omega
          rw [blindSearchAux_of_ge fuel e.dst acc' hge']
          refine ⟨hpath', by simp [acc']; omega, hW'_len, hge', hacc'_ne,
            by rw [hlast'_eq], ?_⟩
          rw [hW'_eq]
          by_cases htake : (W ++ e.label).take P.length = P
          · rw [ite_eq_left htake, ite_eq_left hed]
            rw [hlast'_eq, he_src]
            have hprev_eq : h' - e.label.length = h := by omega
            refine ⟨by omega, by omega, ?_⟩
            ext i; simp only [Finset.mem_singleton]
            constructor
            · exact fun hi => (huniq i hi).trans (by rw [hprev_eq])
            · intro hi; rw [hi, hprev_eq]
              have hlen_drop : (S.drop p₀).length + 1 = h' := by
                have := congrArg List.length hdrop_p0
                simp only [List.length_append, List.length_singleton, hWlen] at this; omega
              have hle_p0 : p₀ + P.length ≤ S.length := by
                have hlen_d : (S.drop p₀).length = S.length - p₀ := List.length_drop
                have hp0_le : p₀ ≤ S.length := by
                  have h1 : e.occPos + (nodeLabel S sentinel u).length ≤ S.length :=
                    (mem_occursPos.mp hl.1).1
                  omega
                by_contra hgt
                have hlen_eq : h' = P.length := by omega
                have hlast_s : (W ++ e.label)[P.length - 1]? = some sentinel := by
                  rw [← hdrop_p0, List.getElem?_append_right (by omega),
                    show P.length - 1 - (S.drop p₀).length = 0 by omega]; rfl
                have hP_s : P[P.length - 1]? = some sentinel := by
                  have h := congrArg (fun l => l[P.length - 1]?) htake.symm
                  rw [h, List.getElem?_take_of_lt (by omega)]; exact hlast_s
                exact hPno (List.mem_of_getElem? hP_s)
              rw [mem_occursPos]; refine ⟨hle_p0, ?_⟩
              rw [sub_eq_drop_take]
              rw [← List.take_append_of_le_length (by rw [List.length_drop]; omega)
                  (l₂ := [sentinel]), hdrop_p0, htake]
          · rw [ite_eq_right htake]
            ext i; simp only [Finset.notMem_empty, iff_false]
            intro hiP
            have hi_eq := huniq i hiP
            have ⟨hleP, hsubP⟩ := mem_occursPos.mp hiP
            rw [hi_eq] at hleP hsubP
            have htk : (W ++ e.label).take P.length = P := by
              rw [← hdrop_p0, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
              exact hsubP
            exact htake htk
      · -- `e.dst ≠ sink`
        have h2 := he_sp.2.2.2.2 hed
        have hW'_suf : W ++ e.label <:+ nodeLabel S sentinel e.dst := by
          refine List.IsSuffix.trans ?_ h2.2.2.2.1
          obtain ⟨p, hp⟩ := hWsuf
          exact ⟨p, by rw [← List.append_assoc, hp]⟩
        have hW'_end : endPos S (W ++ e.label) = endPos S (nodeLabel S sentinel e.dst) := by
          rw [← h2.2.2.2.2.1]
          exact endPos_append_eq_of_endPos_eq hWend e.label h2.2.1
        have hW'_occ : occursPos S (W ++ e.label) = occursPos S (W ++ [c]) := by
          have hend_c : endPos S (W ++ [c]) = endPos S (nodeLabel S sentinel u ++ [c]) :=
            endPos_append_eq_of_endPos_eq (sentinel := sentinel) hWend [c] (by simp [hc_ne_s.symm])
          have hle_u : W.length ≤ (nodeLabel S sentinel u).length := hWsuf.length_le
          have h1 := occursPos_eq_image_of_endPos_eq (u := W ++ e.label)
            (v := nodeLabel S sentinel u ++ e.label) (by simp; omega)
            (endPos_append_eq_of_endPos_eq hWend e.label h2.2.1)
          have h2' := occursPos_eq_image_of_endPos_eq (u := W ++ [c])
            (v := nodeLabel S sentinel u ++ [c]) (by simp; omega) hend_c
          rw [h1, h2', h2.2.2.2.2.2.1]
          refine Finset.image_congr fun j _ => ?_
          simp only [List.length_append, List.length_singleton]; omega
        by_cases hlt' : h' < P.length
        · have hPinv' : ∀ i ∈ occursPos S P,
              i ∈ occursPos S (W ++ e.label) ∧ W ++ e.label = P.take h' := by
            intro i hiP
            have hiW' : i ∈ occursPos S (W ++ e.label) := by rw [hW'_occ]; exact hocc_Wc i hiP
            refine ⟨hiW', ?_⟩
            have ⟨hleP, hsubP⟩ := mem_occursPos.mp hiP
            have ⟨hleW', hsubW'⟩ := mem_occursPos.mp hiW'
            have hlen_w : (W ++ e.label).length = h' := by rw [List.length_append, hWlen]
            rw [← hsubW', ← hsubP, hlen_w, sub_eq_drop_take, sub_eq_drop_take]
            rw [List.take_take, Nat.min_eq_left (by omega)]
          have hcons' : acc' ≠ [] →
              (∀ h0 : 0 < acc'.reverse.length, (acc'.reverse[0]'h0).src = rootNode S sentinel) ∧
              (∀ i (hi : i + 1 < acc'.reverse.length),
                (acc'.reverse[i + 1]'hi).src = (acc'.reverse[i]'(by omega)).dst) ∧
              (acc'.reverse.getLast (by simp [*])).dst = e.dst := fun _ =>
            ⟨hpath'.2.2.1, hpath'.2.2.2, by rw [hlast'_eq]⟩
          exact ih e.dst h' acc' hlt' (by omega) hed
            ⟨hW'_len, fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hxa
                · exact he_all
                · exact hall x hxa,
              fun h => absurd h (List.cons_ne_nil _ _), hcons',
              by rw [hW'_eq]; exact hW'_suf,
              by rw [hW'_eq]; exact hW'_end,
              by simp [acc']; omega,
              by rw [hW'_eq]; exact hPinv'⟩
        · have hge' : P.length ≤ h' := by omega
          rw [blindSearchAux_of_ge fuel e.dst acc' hge']
          refine ⟨hpath', by simp [acc']; omega, hW'_len, hge', hacc'_ne,
            by rw [hlast'_eq], ?_⟩
          rw [hW'_eq]
          by_cases htake : (W ++ e.label).take P.length = P
          · rw [ite_eq_left htake, ite_eq_right hed]
            have hlen_w : (W ++ e.label).length = h' := by rw [List.length_append, hWlen]
            have hle_u' : h' ≤ (nodeLabel S sentinel e.dst).length := by
              rw [← hlen_w]; exact hW'_suf.length_le
            have hpref : P <+: W ++ e.label :=
              ⟨(W ++ e.label).drop P.length, by
                simpa [htake] using List.take_append_drop P.length (W ++ e.label)⟩
            have hocc_eq : occursPos S P = occursPos S (W ++ e.label) := by
              apply Finset.Subset.antisymm
              · intro i hiP; rw [hW'_occ]; exact hocc_Wc i hiP
              · intro i hiW'
                obtain ⟨t, ht⟩ := hpref
                rw [← ht, occursPos_append_right] at hiW'
                exact (Finset.mem_filter.mp hiW').1
            have himg := occursPos_eq_image_of_endPos_eq hW'_suf.length_le hW'_end
            rw [hlen_w] at himg
            refine ⟨hle_u', ?_, hpref, hocc_eq, hW'_end, hocc_eq.trans himg⟩
            rw [← hlen_w]; exact (suf_eq_of_isSuffix hW'_suf).symm
          · rw [ite_eq_right htake]
            ext i; simp only [Finset.notMem_empty, iff_false]
            intro hiP
            have hiW' : i ∈ occursPos S (W ++ e.label) := by rw [hW'_occ]; exact hocc_Wc i hiP
            have ⟨hleP, hsubP⟩ := mem_occursPos.mp hiP
            have ⟨hleW', hsubW'⟩ := mem_occursPos.mp hiW'
            have htk : (W ++ e.label).take P.length = P := by
              conv_lhs => rw [← hsubW']
              rw [sub_eq_drop_take]
              rw [sub_eq_drop_take] at hsubP
              rw [List.take_take, Nat.min_eq_left (by rw [List.length_append, hWlen]; omega)]
              exact hsubP
            exact htake htk

/-- **Main blind-search specification** (`main.tex:387-410`): for any sentinel-free non-empty
body `S` and non-empty pattern `P` (`sentinel ∉ P`), `blindSearch S sentinel P` visits `≤ P.length`
right-edges and determines whether `P` occurs in `S`, returning either the unique occurrence (when
landing at `sink`) or the exact non-sink locus `(u, h)` with `occursPos S P` shifted from
`occursPos S (ℓ(u))`. -/
theorem blindSearch_spec {S P : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) (hPpos : 0 < P.length) (hPno : sentinel ∉ P) :
    match blindSearch S sentinel P with
    | none => occursPos S P = ∅
    | some (u_end, h_end, edges) =>
      IsRightPath S sentinel edges ∧
      edges.length ≤ P.length ∧
      (edges.map RightEdge.label).flatten.length = h_end ∧
      P.length ≤ h_end ∧
      ∃ hne : edges ≠ [],
        (edges.getLast hne).dst = u_end ∧
        (let W_end := (edges.map RightEdge.label).flatten
         if W_end.take P.length = P then
           if u_end = sinkNode S sentinel then
             let eLast := edges.getLast hne
             let hPrev := h_end - eLast.label.length
             hPrev < P.length ∧
             hPrev ≤ (nodeLabel S sentinel eLast.src).length ∧
             occursPos S P =
               {eLast.occPos + ((nodeLabel S sentinel eLast.src).length - hPrev)}
           else
             h_end ≤ (nodeLabel S sentinel u_end).length ∧
             W_end = suf (nodeLabel S sentinel u_end) h_end ∧
             P <+: W_end ∧
             occursPos S P = occursPos S W_end ∧
             endPos S W_end = endPos S (nodeLabel S sentinel u_end) ∧
             occursPos S P = (occursPos S (nodeLabel S sentinel u_end)).image
               (fun j => j + ((nodeLabel S sentinel u_end).length - h_end))
         else occursPos S P = ∅) := by
  unfold blindSearch
  refine blindSearchAux_inv hno hPpos hPno (P.length + 1) (rootNode S sentinel) 0 []
    hPpos (by omega) (rootNode_ne_sinkNode hno hpos) ?_
  refine ⟨by simp, by simp, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h,
    by simp [nodeLabel_root hno hpos], by simp [nodeLabel_root hno hpos], by simp,
    fun i hi => ?_⟩
  have ⟨hle, _⟩ := mem_occursPos.mp hi
  exact ⟨mem_occursPos.mpr ⟨by simp; omega, by simp [sub_zero]⟩, by simp⟩

end Papers.arxiv_2606_31030.CDAWGGrammar
