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

public import Papers.arxiv_2606_31030.SCDAWG
public import Papers.arxiv_2606_31030.RootedTree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Belazzougui–Cunial CDAWG Grammar, Left-Child Tree, and Blind Search

This module constructs the `O(e_T)`-size binary straight-line program (SLP) induced by `CDAWG(T)`
(Belazzougui and Cunial, 2017; used in Section 3.2 of `arXiv:2606.31030`), its left-child
`RootedTree` for `O(1)`-per-character prefix extraction via Level Ancestor queries, and proves the
exact correctness of blind search + grammar verification for pattern locus finding.

## Main definitions

* `Papers.arxiv_2606_31030.CDAWGGrammar.minlen`, `slink`: minimum right-equivalence length and
  suffix link of every non-root CDAWG node.
* `Papers.arxiv_2606_31030.CDAWGGrammar.inRightEdges`: incoming right-edges of a non-root node
  sorted by decreasing maximum length, partitioning `[minlen(v), |ℓ(v)|]`.
* `Papers.arxiv_2606_31030.CDAWGGrammar.Grammar`: binary non-empty SLP of size `≤ 3 * e_T + 1`
  with left-child `RootedTree` and `evalFrom` prefix-extraction semantics.
* `Papers.arxiv_2606_31030.CDAWGGrammar.blindSearch`: deterministic blind search on `CDAWG(T)`.

## Main results

* `Papers.arxiv_2606_31030.CDAWGGrammar.inRightEdges_partition`: contiguous partition of
  `[minlen(v), |ℓ(v)|]` by incoming right-edges.
* `Papers.arxiv_2606_31030.CDAWGGrammar.path_grammar_eval`: the `≤ m + 1` grammar nodes recorded
  along a blind-search path spell out the exact concatenated edge labels.
* `Papers.arxiv_2606_31030.CDAWGGrammar.blindSearch_spec`: `P` occurs in `T` iff blind search
  succeeds and the grammar-extracted length-`m` prefix equals `P`.
-/

public section

namespace Papers.arxiv_2606_31030.CDAWGGrammar

open Finset
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings

/-! ## Section 1: Suffix-tree equivalence classes, `minlen`, and `slink` -/

section MinlenSlink

variable (S : List ℕ) (sentinel : ℕ)

/-- Suffix of `w` of length `k` (when `k ≤ w.length`). -/
@[expose] def suf (w : List ℕ) (k : ℕ) : List ℕ := w.drop (w.length - k)

theorem suf_eq_drop (w : List ℕ) (k : ℕ) : suf w k = w.drop (w.length - k) := rfl

theorem suf_length {w : List ℕ} {k : ℕ} (hk : k ≤ w.length) : (suf w k).length = k := by
  unfold suf; rw [List.length_drop]; omega

theorem suf_isSuffix (w : List ℕ) (k : ℕ) : suf w k <:+ w := by
  unfold suf; exact List.drop_suffix _ _

theorem suf_self (w : List ℕ) : suf w w.length = w := by
  simp [suf]

theorem suf_zero (w : List ℕ) : suf w 0 = [] := by
  simp [suf]

theorem suf_eq_of_isSuffix {u w : List ℕ} (h : u <:+ w) : suf w u.length = u := by
  obtain ⟨p, hp⟩ := h
  unfold suf
  have hlen : w.length = p.length + u.length := by rw [← hp, List.length_append]
  rw [← hp]
  have hsub : (p ++ u).length - u.length = p.length := by rw [List.length_append]; omega
  rw [hsub, List.drop_left]

theorem suf_drop_prefix {w : List ℕ} {k₁ k₂ : ℕ} (h1 : k₁ ≤ k₂) (h2 : k₂ ≤ w.length) :
    suf w k₁ <:+ suf w k₂ := by
  unfold suf
  have : w.drop (w.length - k₁) = (w.drop (w.length - k₂)).drop (k₂ - k₁) := by
    rw [List.drop_drop]; congr 1; omega
  rw [this]; exact List.drop_suffix _ _

theorem endPos_subset_of_isSuffix {S u v : List ℕ} (h : u <:+ v) :
    endPos S v ⊆ endPos S u := by
  obtain ⟨p, rfl⟩ := h
  intro e he
  obtain ⟨i, hi, rfl⟩ := mem_endPos.mp he
  have ⟨hle, hsub⟩ := mem_occursPos.mp hi
  rw [List.length_append] at hle hsub ⊢
  refine mem_endPos.mpr ⟨i + p.length, ?_, by omega⟩
  rw [mem_occursPos]; refine ⟨by omega, ?_⟩
  have hdrop := congrArg (List.drop p.length) hsub
  rw [← sub_append (by omega : i + (p.length + u.length) ≤ S.length),
    List.drop_left' (sub_length (by omega)), List.drop_left] at hdrop
  exact hdrop

/-- Minimum length `k ∈ [1, |ℓ(v)|]` of a suffix of `ℓ(v)` sharing `endPos` with `ℓ(v)`
(`0` for `root`, `1` for `sink`). -/
def minlen (v : Fin (numNodes S sentinel)) : ℕ :=
  if v = rootNode S sentinel then 0
  else if v = sinkNode S sentinel then 1
  else
    let w := nodeLabel S sentinel v
    match ((List.range w.length).map (· + 1)).filter
      (fun k => decide (endPos S (suf w k) = endPos S w)) with
    | k :: _ => k
    | [] => w.length

theorem minlen_root : minlen S sentinel (rootNode S sentinel) = 0 := by
  unfold minlen; simp

theorem minlen_sink {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (hpos : 0 < S.length) :
    minlen S sentinel (sinkNode S sentinel) = 1 := by
  have hne : sinkNode S sentinel ≠ rootNode S sentinel := (rootNode_ne_sinkNode hno hpos).symm
  unfold minlen; simp [hne]

theorem minlen_spec {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (hpos : 0 < S.length)
    {v : Fin (numNodes S sentinel)} (hvr : v ≠ rootNode S sentinel)
    (hvs : v ≠ sinkNode S sentinel) :
    let w := nodeLabel S sentinel v
    1 ≤ minlen S sentinel v ∧
    minlen S sentinel v ≤ w.length ∧
    endPos S (suf w (minlen S sentinel v)) = endPos S w ∧
    (∀ k, 1 ≤ k → k < minlen S sentinel v → endPos S (suf w k) ≠ endPos S w) := by
  dsimp only
  set w := nodeLabel S sentinel v
  have hw_ne : w ≠ [] := by
    intro hw0
    have hroot : nodeLabel S sentinel (rootNode S sentinel) = [] := nodeLabel_root hno hpos
    exact hvr (nodeLabel_injective_nonSink hvs (rootNode_ne_sinkNode hno hpos)
      (hw0.trans hroot.symm))
  have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw_ne
  set L := ((List.range w.length).map (· + 1)).filter
    (fun k => decide (endPos S (suf w k) = endPos S w))
  have hml : minlen S sentinel v = L.head?.getD w.length := by
    unfold minlen
    rw [ite_eq_right hvr, ite_eq_right hvs]
    change (match L with | k :: _ => k | [] => w.length) = L.head?.getD w.length
    cases L <;> rfl
  have hwl_mem : w.length ∈ L := by
    simp only [L, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
    exact ⟨⟨w.length - 1, by omega, by omega⟩, by rw [suf_self]⟩
  have hsorted : L.Pairwise (· < ·) := by
    refine List.Pairwise.filter _ ?_
    exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun hab => by omega)
  rw [hml]
  cases hL : L with
  | nil => rw [hL] at hwl_mem; exact absurd hwl_mem (by simp)
  | cons k ks =>
    simp only [List.head?_cons, Option.getD_some]
    have hk_mem : k ∈ L := by rw [hL]; simp
    simp only [L, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hk_mem
    obtain ⟨⟨a, ha, rfl⟩, hend⟩ := hk_mem
    refine ⟨by omega, by omega, hend, fun k' hk1 hklt hkeq => ?_⟩
    have hk'_mem : k' ∈ L := by
      simp only [L, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
      exact ⟨⟨k' - 1, by omega, by omega⟩, hkeq⟩
    rw [hL, List.mem_cons] at hk'_mem
    rcases hk'_mem with rfl | hks
    · omega
    · rw [hL, List.pairwise_cons] at hsorted
      have := hsorted.1 k' hks; omega

theorem endPos_suf_eq_of_ge_minlen {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) {v : Fin (numNodes S sentinel)} (hvs : v ≠ sinkNode S sentinel)
    {k : ℕ} (hlo : minlen S sentinel v ≤ k) (hhi : k ≤ (nodeLabel S sentinel v).length) :
    endPos S (suf (nodeLabel S sentinel v) k) = endPos S (nodeLabel S sentinel v) := by
  by_cases hvr : v = rootNode S sentinel
  · subst hvr; rw [nodeLabel_root hno hpos] at hhi ⊢
    have hk0 : k = 0 := by simp at hhi; omega
    subst hk0; simp [suf]
  · have hsp := minlen_spec hno hpos hvr hvs
    apply Finset.Subset.antisymm
    · rw [← hsp.2.2.1]; exact endPos_subset_of_isSuffix (suf_drop_prefix hlo hhi)
    · exact endPos_subset_of_isSuffix (suf_isSuffix _ _)

/-- Suffix link `slink(v)` of a CDAWG node `v`: the unique non-sink node whose label is the suffix
of `ℓ(v)` of length `minlen(v) - 1` (`root` when `v = root`, `v = sink`, or `minlen(v) = 1`). -/
def slink (v : Fin (numNodes S sentinel)) : Fin (numNodes S sentinel) :=
  if v = rootNode S sentinel ∨ v = sinkNode S sentinel ∨ minlen S sentinel v ≤ 1 then
    rootNode S sentinel
  else
    nodeOfMaximal S sentinel (suf (nodeLabel S sentinel v) (minlen S sentinel v - 1))

theorem slink_spec {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S) (hpos : 0 < S.length)
    {v : Fin (numNodes S sentinel)} (hvr : v ≠ rootNode S sentinel) :
    slink S sentinel v ≠ sinkNode S sentinel ∧
    nodeLabel S sentinel (slink S sentinel v) =
      suf (nodeLabel S sentinel v) (minlen S sentinel v - 1) ∧
    (nodeLabel S sentinel (slink S sentinel v)).length = minlen S sentinel v - 1 ∧
    (nodeLabel S sentinel (slink S sentinel v)).length < (nodeLabel S sentinel v).length := by
  have hr_ns : rootNode S sentinel ≠ sinkNode S sentinel := rootNode_ne_sinkNode hno hpos
  by_cases hvs : v = sinkNode S sentinel
  · subst hvs
    have hm1 := minlen_sink hno hpos
    have hsl : slink S sentinel (sinkNode S sentinel) = rootNode S sentinel := by
      unfold slink; simp
    rw [hsl, nodeLabel_root hno hpos, nodeLabel_sink, hm1]
    exact ⟨hr_ns, by simp [suf], by simp, by simp⟩
  · have hsp := minlen_spec hno hpos hvr hvs
    set w := nodeLabel S sentinel v
    by_cases hm1 : minlen S sentinel v ≤ 1
    · have hm_eq : minlen S sentinel v = 1 := by omega
      have hsl : slink S sentinel v = rootNode S sentinel := by
        unfold slink; simp [hm1]
      rw [hsl, nodeLabel_root hno hpos, hm_eq]
      have hwl : 1 ≤ w.length := le_trans hsp.1 hsp.2.1
      exact ⟨hr_ns, by simp [suf], by simp, by simp; omega⟩
    · have hm_ge2 : 2 ≤ minlen S sentinel v := by omega
      set w' := suf w (minlen S sentinel v - 1)
      have hw'_len : w'.length = minlen S sentinel v - 1 := suf_length (by omega)
      set wmin := suf w (minlen S sentinel v)
      have hwmin_len : wmin.length = minlen S sentinel v := suf_length hsp.2.1
      have hwmin_rm : IsRightMaximal S sentinel wmin := by
        rw [isRightMaximal_iff]
        rw [rightExts_eq_endPos_image, hsp.2.2.1, ← rightExts_eq_endPos_image]
        exact (nodeLabel_isMaximal hvs).1
      have hw'_rm : IsRightMaximal S sentinel w' := by
        rw [isRightMaximal_iff]
        rw [rightExts_eq_endPos_image]
        have hsub : endPos S wmin ⊆ endPos S w' :=
          endPos_subset_of_isSuffix (suf_drop_prefix (by omega) hsp.2.1)
        calc 2 ≤ (rightExts S sentinel wmin).card := hwmin_rm
          _ = ((endPos S wmin).image (rightExtChar S sentinel)).card := by
              rw [rightExts_eq_endPos_image]
          _ ≤ ((endPos S w').image (rightExtChar S sentinel)).card :=
              Finset.card_le_card (Finset.image_subset_image hsub)
      have hw'_lm : IsLeftMaximal S sentinel w' := by
        by_contra hnlm
        have h2 := card_occursPos_ge_two_of_rightMax hw'_rm
        have hne_le : (leftExts S sentinel w').Nonempty :=
          (Finset.card_pos.mp (by omega : 0 < (occursPos S w').card)).image _
        have hcard1 : (leftExts S sentinel w').card = 1 := by
          rw [isLeftMaximal_iff] at hnlm
          have := Finset.card_pos.mpr hne_le; omega
        obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard1
        have ⟨_, hend_c0⟩ := unique_leftExt_cons hno h2 hc₀
        have hwmin_cons : ∃ c, wmin = c :: w' := by
          unfold wmin w' suf
          have hlt : w.length - minlen S sentinel v < w.length := by omega
          refine ⟨w[w.length - minlen S sentinel v]'hlt, ?_⟩
          rw [List.drop_eq_getElem_cons hlt]
          congr 2; omega
        obtain ⟨c, hc_eq⟩ := hwmin_cons
        have hc_mem : c ∈ leftExts S sentinel w' := by
          have hpos_wm : 0 < (occursPos S wmin).card := by
            have := card_occursPos_ge_two_of_rightMax hwmin_rm; omega
          obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos_wm
          have ⟨hle, hsub⟩ := mem_occursPos.mp hi
          rw [hc_eq] at hle hsub
          have hi_end : i + (c :: w').length ∈ endPos S (c :: w') :=
            mem_endPos.mpr ⟨i, by rw [hc_eq] at hi; exact hi, rfl⟩
          have hc_ne_s : c ≠ sentinel := by
            intro hcs
            have hmem_s : sentinel ∈ c :: w' := by simp [hcs]
            rw [← hsub] at hmem_s
            exact hno (List.mem_of_mem_drop (List.mem_of_mem_take hmem_s))
          rw [occursPos_cons hc_ne_s] at hi_end
          obtain ⟨he', hlc⟩ := Finset.mem_filter.mp hi_end
          obtain ⟨j, hj, hje⟩ := mem_endPos.mp he'
          have hidx : j + w'.length - w'.length = j := by omega
          rw [← hje, hidx] at hlc
          exact Finset.mem_image.mpr ⟨j, hj, hlc⟩
        rw [hc₀, Finset.mem_singleton] at hc_mem
        subst hc_mem
        have hbad : endPos S w' = endPos S w := by
          rw [← hend_c0, ← hc_eq, hsp.2.2.1]
        exact hsp.2.2.2 (minlen S sentinel v - 1) (by omega) (by omega) hbad
      have hm' : IsMaximal S sentinel w' := ⟨hw'_rm, hw'_lm⟩
      have hsl : slink S sentinel v = nodeOfMaximal S sentinel w' := by
        unfold slink; rw [ite_eq_right (by omega)]
      rw [hsl, nodeLabel_nodeOfMaximal hm']
      exact ⟨nodeOfMaximal_ne_sink hm', rfl, hw'_len, by omega⟩

end MinlenSlink

/-! ## Section 2: Incoming right-edges and the contiguous length partition -/

section IncomingPartition

variable (S : List ℕ) (sentinel : ℕ)

/-- Maximum suffix length covered by right-edge `e`: `|ℓ(e.src)| + |e.label|`. -/
@[expose] def edgeMaxLen (e : RightEdge (numNodes S sentinel)) : ℕ :=
  (nodeLabel S sentinel e.src).length + e.label.length

theorem edgeMaxLen_eq (e : RightEdge (numNodes S sentinel)) :
    edgeMaxLen S sentinel e = (nodeLabel S sentinel e.src).length + e.label.length := rfl

/-- Minimum suffix length covered by right-edge `e`: `minlen(e.src) + |e.label|`. -/
@[expose] def edgeMinLen (e : RightEdge (numNodes S sentinel)) : ℕ :=
  minlen S sentinel e.src + e.label.length

theorem edgeMinLen_eq (e : RightEdge (numNodes S sentinel)) :
    edgeMinLen S sentinel e = minlen S sentinel e.src + e.label.length := rfl

/-- Incoming right-edges of node `v`, sorted by decreasing `edgeMaxLen`. -/
def inRightEdges (v : Fin (numNodes S sentinel)) : List (RightEdge (numNodes S sentinel)) :=
  ((allRightEdges S sentinel).filter (fun e => decide (e.dst = v))).mergeSort
    (fun e₁ e₂ => decide (edgeMaxLen S sentinel e₂ ≤ edgeMaxLen S sentinel e₁))

theorem inRightEdges_nodup {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (v : Fin (numNodes S sentinel)) : (inRightEdges S sentinel v).Nodup := by
  unfold inRightEdges
  exact ((List.mergeSort_perm _ _).nodup_iff).mpr ((allRightEdges_nodup hno).filter _)

theorem mem_inRightEdges_iff {S : List ℕ} {sentinel : ℕ} {v : Fin (numNodes S sentinel)}
    {e : RightEdge (numNodes S sentinel)} :
    e ∈ inRightEdges S sentinel v ↔ e ∈ allRightEdges S sentinel ∧ e.dst = v := by
  unfold inRightEdges
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_filter, decide_eq_true_eq]

/-- Every right-edge `e ∈ inRightEdges v` spells a suffix of `ℓ(v)` of length `edgeMaxLen e`. -/
theorem inRightEdge_suffix {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {v : Fin (numNodes S sentinel)} {e : RightEdge (numNodes S sentinel)}
    (he : e ∈ inRightEdges S sentinel v) :
    (nodeLabel S sentinel e.src ++ e.label) <:+ nodeLabel S sentinel v := by
  obtain ⟨hall, hdst⟩ := mem_inRightEdges_iff.mp he
  obtain ⟨u, hns, c, hc, rfl⟩ := mem_allRightEdges_iff.mp hall
  have hsp := mkRightEdge_spec hno hns hc
  rw [mkRightEdge_src]
  subst hdst
  by_cases hs : (mkRightEdge S sentinel u c).dst = sinkNode S sentinel
  · rw [hs, nodeLabel_sink]
    have hl := hsp.2.2.2.1 hs
    obtain ⟨hle, hsub⟩ := mem_occursPos.mp hl.1
    rw [hl.2.2.2.1]
    refine ⟨S.take (mkRightEdge S sentinel u c).occPos, ?_⟩
    rw [← List.append_assoc, ← List.append_assoc]
    congr 1
    have h1 : S.take (mkRightEdge S sentinel u c).occPos ++ nodeLabel S sentinel u =
        S.take ((mkRightEdge S sentinel u c).occPos + (nodeLabel S sentinel u).length) := by
      conv_lhs => rw [← hsub]
      rw [sub_eq_drop_take]
      rw [List.take_add]
    rw [h1, List.take_append_drop]
  · exact (hsp.2.2.2.2 hs).2.2.2.1

/-- **Unique covering lemma**: for any non-root node `v` and any length
`k ∈ [minlen(v), |ℓ(v)|]`, there is a unique incoming right-edge `e ∈ inRightEdges v` with
`edgeMinLen e ≤ k ≤ edgeMaxLen e`. -/
theorem existsUnique_inRightEdge_of_len {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) {v : Fin (numNodes S sentinel)} (hvr : v ≠ rootNode S sentinel)
    {k : ℕ} (hlo : minlen S sentinel v ≤ k) (hhi : k ≤ (nodeLabel S sentinel v).length) :
    ∃! e, e ∈ inRightEdges S sentinel v ∧
      edgeMinLen S sentinel e ≤ k ∧ k ≤ edgeMaxLen S sentinel e := by
  have hk_pos : 1 ≤ k := by
    by_cases hvs : v = sinkNode S sentinel
    · subst hvs; rw [minlen_sink hno hpos] at hlo; omega
    · have := (minlen_spec hno hpos hvr hvs).1; omega
  set z := suf (nodeLabel S sentinel v) k
  have hz_len : z.length = k := suf_length hhi
  -- Longest proper prefix of `z` that is right-maximal
  set preLens := (List.range k).filter (fun l => decide (IsRightMaximal S sentinel (z.take l)))
  have h0_mem : 0 ∈ preLens := by
    simp only [preLens, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, (isMaximal_nil hno hpos).1⟩
  have hpre_ne : preLens ≠ [] := List.ne_nil_of_mem h0_mem
  set l := preLens.getLast hpre_ne
  have hl_mem : l ∈ preLens := List.getLast_mem hpre_ne
  have hl_spec : l < k ∧ IsRightMaximal S sentinel (z.take l) := by
    simpa [preLens] using hl_mem
  have hl_max : ∀ l', l < l' → l' < k → ¬ IsRightMaximal S sentinel (z.take l') := by
    intro l' hgt hlt hrm
    have hl'_mem : l' ∈ preLens := by
      simp only [preLens, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨hlt, hrm⟩
    have hsorted : preLens.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    have hle_last : ∀ x ∈ preLens, x ≤ l := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      have hlast_eq : l = preLens[preLens.length - 1]'(by omega) := List.getLast_eq_getElem hpre_ne
      rw [hlast_eq]
      by_cases heq : i = preLens.length - 1
      · subst heq; exact le_refl _
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hsorted) i (preLens.length - 1) hi (by omega)
          (by omega))
    have := hle_last l' hl'_mem; omega
  set uStr := z.take l
  have huStr_len : uStr.length = l := by simp [uStr, hz_len]; omega
  set c := z[l]'(by omega)
  set s := z.drop l
  have hs_len : s.length = k - l := by simp [s, hz_len]
  have hz_split : uStr ++ s = z := List.take_append_drop l z
  have huM_isMax : IsMaximal S sentinel (leftClosure S sentinel uStr) :=
    leftClosure_isMaximal_of_rightMax hno hl_spec.2
  have huL_sp := leftClosure_spec hno (card_occursPos_ge_two_of_rightMax hl_spec.2)
  set u := nodeOfMaximal S sentinel (leftClosure S sentinel uStr)
  have hu_ns : u ≠ sinkNode S sentinel := nodeOfMaximal_ne_sink huM_isMax
  have hu_lbl : nodeLabel S sentinel u = leftClosure S sentinel uStr :=
    nodeLabel_nodeOfMaximal huM_isMax
  have hu_min_le : minlen S sentinel u ≤ l := by
    by_cases hur : u = rootNode S sentinel
    · rw [hur, minlen_root]; omega
    · have hms := minlen_spec hno hpos hur hu_ns
      by_contra hgt
      have hlt : l < minlen S sentinel u := by omega
      have hl_pos : 1 ≤ l := by
        by_contra hl0; have hlz : l = 0 := by omega
        have huStr_nil : uStr = [] := by simp [uStr, hlz]
        have hu_nil : leftClosure S sentinel uStr = [] := by
          have := leftClosure_eq_of_endPos_eq (isMaximal_nil hno hpos).2 huM_isMax.2
          have h1 : endPos S (leftClosure S sentinel uStr) = endPos S [] := by
            rw [← huStr_nil]; exact huL_sp.2.1
          exact (this h1.symm).symm
        rw [hu_nil] at hu_lbl
        have hroot := nodeLabel_root hno hpos
        exact hur (nodeLabel_injective_nonSink hu_ns (rootNode_ne_sinkNode hno hpos)
          (hu_lbl.trans hroot.symm))
      have hsuf_eq : suf (nodeLabel S sentinel u) l = uStr := by
        rw [hu_lbl, ← huStr_len]; exact suf_eq_of_isSuffix huL_sp.1
      exact hms.2.2.2 l hl_pos hlt (by rw [hsuf_eq, hu_lbl]; exact huL_sp.2.1.symm)
  have hu_le_len : l ≤ (nodeLabel S sentinel u).length := by
    rw [hu_lbl, ← huStr_len]; exact huL_sp.1.length_le
  -- Show `c ∈ rightExts S sentinel (nodeLabel S sentinel u)` and `mkRightEdge S sentinel u c` works
  have hc_ext_uStr : c ∈ rightExts S sentinel uStr := by
    by_cases hvs : v = sinkNode S sentinel
    · subst hvs
      have hk_le : k ≤ S.length + 1 := by
        rw [nodeLabel_sink, List.length_append, List.length_singleton] at hhi; exact hhi
      have hz_suf : z = S.drop (S.length + 1 - k) ++ [sentinel] := by
        unfold z suf; rw [nodeLabel_sink, List.length_append, List.length_singleton]
        rw [List.drop_append_of_le_length (by omega)]
      have hocc_uStr : S.length + 1 - k ∈ occursPos S uStr := by
        rw [mem_occursPos]; refine ⟨by omega, ?_⟩
        unfold uStr; rw [hz_suf, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        rw [sub_eq_drop_take, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
      refine Finset.mem_image.mpr ⟨S.length + 1 - k, hocc_uStr, ?_⟩
      rw [huStr_len]
      rw [rightExtChar_eq_dite]; unfold c; simp only [hz_suf]
      by_cases hlt : S.length + 1 - k + l < S.length
      · rw [dite_eq_left hlt, List.getElem_append_left (by rw [List.length_drop]; omega),
          List.getElem_drop]
      · rw [dite_eq_right hlt, List.getElem_append_right (by rw [List.length_drop]; omega)]
        simp
    · have hz_end : endPos S z = endPos S (nodeLabel S sentinel v) :=
        endPos_suf_eq_of_ge_minlen hno hpos hvs hlo hhi
      have hz_ne : (occursPos S z).Nonempty := by
        have h2 := card_occursPos_ge_two_of_rightMax (nodeLabel_isMaximal hvs).1
        rw [← card_endPos, ← hz_end, card_endPos] at h2
        exact Finset.card_pos.mp (by omega)
      obtain ⟨p, hp⟩ := hz_ne
      have ⟨hle, hsub⟩ := mem_occursPos.mp hp
      have hp_u : p ∈ occursPos S uStr := by
        rw [mem_occursPos]; refine ⟨by omega, ?_⟩
        have ht := congrArg (List.take l) hsub
        rw [sub_eq_drop_take] at ht; rw [sub_eq_drop_take]
        rw [List.take_take, Nat.min_eq_left (by omega)] at ht
        rw [huStr_len]; exact ht
      refine Finset.mem_image.mpr ⟨p, hp_u, ?_⟩
      rw [huStr_len, rightExtChar_of_lt (by omega)]
      have hget := congrArg (fun a => a[l]?) hsub
      rw [List.getElem?_eq_getElem (by rw [sub_length hle]; omega),
        List.getElem?_eq_getElem (by omega), Option.some.injEq, sub_getElem hle (by omega)] at hget
      exact hget
  have hc_ext_u : c ∈ rightExts S sentinel (nodeLabel S sentinel u) := by
    rw [rightExts_eq_endPos_image, hu_lbl, huL_sp.2.1, ← rightExts_eq_endPos_image]
    exact hc_ext_uStr
  set e₀ := mkRightEdge S sentinel u c
  have he0_sp := mkRightEdge_spec hno hu_ns hc_ext_u
  -- Helper: any string `uStr ++ [c]` has `occursPos` matching `ℓ(u) ++ [c]` shifted by `|ℓ(u)| - l`
  have hshift_end : ∀ t : List ℕ, sentinel ∉ t →
      endPos S (nodeLabel S sentinel u ++ t) = endPos S (uStr ++ t) := by
    intro t
    induction t using List.reverseRecOn with
    | nil => intro _; simpa [hu_lbl] using huL_sp.2.1
    | append_singleton t a ih =>
      intro hnt
      have ha : a ≠ sentinel := fun h => hnt (by simp [h])
      have hnt' : sentinel ∉ t := fun h => hnt (by simp [h])
      have hih := ih hnt'
      rw [← List.append_assoc, ← List.append_assoc]
      ext x
      simp only [mem_endPos, occursPos_append_singleton ha, Finset.mem_filter,
        List.length_append, List.length_singleton]
      constructor
      · rintro ⟨i, ⟨hi, hre⟩, rfl⟩
        have he1 : i + (nodeLabel S sentinel u ++ t).length ∈ endPos S (uStr ++ t) := by
          rw [← hih]; exact mem_endPos.mpr ⟨i, hi, rfl⟩
        obtain ⟨j, hj, hje⟩ := mem_endPos.mp he1
        simp only [List.length_append] at hje
        exact ⟨j, ⟨hj, by rwa [hje]⟩, by omega⟩
      · rintro ⟨j, ⟨hj, hre⟩, rfl⟩
        have he1 : j + (uStr ++ t).length ∈ endPos S (nodeLabel S sentinel u ++ t) := by
          rw [hih]; exact mem_endPos.mpr ⟨j, hj, rfl⟩
        obtain ⟨i, hi, hie⟩ := mem_endPos.mp he1
        simp only [List.length_append] at hie
        exact ⟨i, ⟨hi, by rwa [hie]⟩, by omega⟩
  -- Prove `e₀.dst = v` and `e₀.label = s`
  have he0_eq : e₀.dst = v ∧ e₀.label = s := by
    by_cases hvs : v = sinkNode S sentinel
    · subst hvs
      have hk_le : k ≤ S.length + 1 := by
        rw [nodeLabel_sink, List.length_append, List.length_singleton] at hhi; exact hhi
      have hz_suf : z = S.drop (S.length + 1 - k) ++ [sentinel] := by
        unfold z suf; rw [nodeLabel_sink, List.length_append, List.length_singleton]
        rw [List.drop_append_of_le_length (by omega)]
      have hdst_s : e₀.dst = sinkNode S sentinel := by
        by_contra hns_d
        have h2 := he0_sp.2.2.2.2 hns_d
        have hc_ne_s : c ≠ sentinel := h2.1
        have hcard2 : 2 ≤ (occursPos S (uStr ++ [c])).card := by
          have h1 : 2 ≤ (occursPos S (nodeLabel S sentinel u ++ e₀.label)).card := by
            have := card_occursPos_ge_two_of_rightMax (nodeLabel_isMaximal hns_d).1
            rw [← card_endPos, ← h2.2.2.2.2.1, card_endPos] at this; exact this
          rw [h2.2.2.2.2.2.1] at h1
          rw [← card_endPos, ← hshift_end [c] (by simp [hc_ne_s.symm]), card_endPos]
          exact h1
        have hrc := rightClosure_spec hno hcard2
        set r := rightClosure S sentinel (uStr ++ [c])
        have hocc_p : S.length + 1 - k ∈ occursPos S r := by
          rw [hrc.2.1, occursPos_append_singleton hc_ne_s, Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [mem_occursPos]; refine ⟨by omega, ?_⟩
            unfold uStr
            rw [hz_suf, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
            rw [sub_eq_drop_take, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
          · rw [huStr_len, rightExtChar_eq_dite]; unfold c; simp only [hz_suf]
            have hlt : S.length + 1 - k + l < S.length := by
              by_contra hge
              have hceq : c = (S.drop (S.length + 1 - k) ++ [sentinel])[l]'(by
                  simp [List.length_drop]; omega) := by unfold c; simp only [hz_suf]
              have hsent : (S.drop (S.length + 1 - k) ++ [sentinel])[l]'(by
                  simp [List.length_drop]; omega) = sentinel := by
                rw [List.getElem_append_right (by rw [List.length_drop]; omega)]; simp
              exact hc_ne_s (hceq.trans hsent)
            rw [dite_eq_left hlt, List.getElem_append_left (by rw [List.length_drop]; omega),
              List.getElem_drop]
        have ⟨hle_r, hsub_r⟩ := mem_occursPos.mp hocc_p
        have hr_le : r.length < k := by omega
        have hr_take : z.take r.length = r := by
          rw [hz_suf, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
          exact hsub_r
        have hlen_gt : l < r.length := by have := hrc.1.length_le; simp [huStr_len] at this; omega
        exact hl_max r.length hlen_gt hr_le (by rw [hr_take]; exact hrc.2.2)
      refine ⟨hdst_s, ?_⟩
      have hl := he0_sp.2.2.2.1 hdst_s
      have hp_end : e₀.occPos + (nodeLabel S sentinel u).length = S.length + 1 - k + l := by
        have h1 : S.length + 1 - k + l ∈ endPos S (nodeLabel S sentinel u) := by
          rw [hu_lbl, huL_sp.2.1]
          refine mem_endPos.mpr ⟨S.length + 1 - k, ?_, by rw [huStr_len]⟩
          rw [mem_occursPos]; refine ⟨by omega, ?_⟩
          unfold uStr; rw [hz_suf, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
          rw [sub_eq_drop_take, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
        obtain ⟨j, hj, hje⟩ := mem_endPos.mp h1
        have hj_ext : rightExtChar S sentinel (j + (nodeLabel S sentinel u).length) = c := by
          rw [hje, rightExtChar_eq_dite]; unfold c; simp only [hz_suf]
          by_cases hlt : S.length + 1 - k + l < S.length
          · rw [dite_eq_left hlt, List.getElem_append_left (by rw [List.length_drop]; omega),
              List.getElem_drop]
          · rw [dite_eq_right hlt, List.getElem_append_right (by rw [List.length_drop]; omega)]
            simp
        have hj_eq : j = e₀.occPos := hl.2.2.1 j hj hj_ext
        rw [← hj_eq]; exact hje
      rw [hl.2.2.2.1, hp_end]; unfold s; rw [hz_suf, List.drop_append_of_le_length (by
        rw [List.length_drop]; omega), List.drop_drop]
    · -- `v ≠ sink`: `z` is right-maximal and `leftClosure z = ℓ(v)`
      have hz_end : endPos S z = endPos S (nodeLabel S sentinel v) :=
        endPos_suf_eq_of_ge_minlen hno hpos hvs hlo hhi
      have hz_rm : IsRightMaximal S sentinel z := by
        rw [isRightMaximal_iff, rightExts_eq_endPos_image, hz_end, ← rightExts_eq_endPos_image]
        exact (nodeLabel_isMaximal hvs).1
      have hc_ne_s : c ≠ sentinel := by
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (by
          have := card_occursPos_ge_two_of_rightMax hz_rm; omega : 0 < (occursPos S z).card)
        have ⟨_, hsub⟩ := mem_occursPos.mp hq
        have hc_mem : c ∈ z := List.getElem_mem (by omega)
        rw [← hsub] at hc_mem
        intro hcs; rw [hcs] at hc_mem
        exact hno (List.mem_of_mem_drop (List.mem_of_mem_take hc_mem))
      have hcard_z : 2 ≤ (occursPos S z).card := card_occursPos_ge_two_of_rightMax hz_rm
      have hpref_uc : uStr ++ [c] <+: z := by
        refine ⟨z.drop (l + 1), ?_⟩
        rw [List.append_assoc, List.singleton_append]
        have h1 : c :: z.drop (l + 1) = z.drop l := (List.drop_eq_getElem_cons (by omega)).symm
        rw [h1]; exact List.take_append_drop l z
      have hocc_sub : occursPos S z ⊆ occursPos S (uStr ++ [c]) := by
        obtain ⟨t, ht⟩ := hpref_uc
        intro i hi; rw [← ht, occursPos_append_right] at hi; exact (Finset.mem_filter.mp hi).1
      have hcard_uc : 2 ≤ (occursPos S (uStr ++ [c])).card :=
        le_trans hcard_z (Finset.card_le_card hocc_sub)
      have hcard_luc : 2 ≤ (occursPos S (nodeLabel S sentinel u ++ [c])).card := by
        rw [← card_endPos, hshift_end [c] (by simp [hc_ne_s.symm]), card_endPos]; exact hcard_uc
      have hdst_ns : e₀.dst ≠ sinkNode S sentinel := by
        intro hds
        have hl_s := he0_sp.2.2.2.1 hds
        have hle1 : (occursPos S (nodeLabel S sentinel u ++ [c])).card ≤ 1 := by
          rw [occursPos_append_singleton hc_ne_s]
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          rw [Finset.mem_filter] at ha hb
          exact (hl_s.2.2.1 a ha.1 ha.2).trans (hl_s.2.2.1 b hb.1 hb.2).symm
        omega
      have h2 := he0_sp.2.2.2.2 hdst_ns
      -- Show `rightClosure(uStr ++ [c]) = z`
      have hrc_uStr : rightClosure S sentinel (uStr ++ [c]) = z := by
        have hrc := rightClosure_spec hno hcard_uc
        set r := rightClosure S sentinel (uStr ++ [c])
        have hocc_rz : occursPos S z ⊆ occursPos S r := by rw [hrc.2.1]; exact hocc_sub
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (occursPos S z).card)
        have hqr : q ∈ occursPos S r := hocc_rz hq
        have hlen_le : r.length ≤ k := by
          by_contra hgt
          have hz_take : r.take k = z := by
            have ⟨hle_z, hsub_z⟩ := mem_occursPos.mp hq
            have ⟨hle_r, hsub_r⟩ := mem_occursPos.mp hqr
            rw [← hsub_r, ← hsub_z, sub_eq_drop_take, sub_eq_drop_take]
            rw [List.take_take, Nat.min_eq_left (by omega), hz_len]
          -- `r` has `z` as proper prefix, contradicting `z` right-maximal since
          -- `occursPos r = occursPos (uStr ++ [c]) ⊇ occursPos z`
          have hsub_eq : occursPos S r ⊆ occursPos S z := by
            intro i hi
            have ⟨hle_r, hsub_r⟩ := mem_occursPos.mp hi
            rw [mem_occursPos]; refine ⟨by omega, ?_⟩
            have ht := congrArg (List.take k) hsub_r
            rw [hz_take, sub_eq_drop_take] at ht; rw [sub_eq_drop_take]
            rw [List.take_take, Nat.min_eq_left (by omega)] at ht
            rw [hz_len]; exact ht
          have heq_occ : occursPos S z = occursPos S r := Finset.Subset.antisymm hocc_rz hsub_eq
          have heq_zr := rightClosure_eq_of_occursPos_eq hz_rm hrc.2.2 heq_occ
          have hlen_zr := congrArg List.length heq_zr
          omega
        have hr_eq_take : z.take r.length = r := by
          have ⟨hle_z, hsub_z⟩ := mem_occursPos.mp hq
          have ⟨hle_r, hsub_r⟩ := mem_occursPos.mp hqr
          conv_lhs => rw [← hsub_z]
          conv_rhs => rw [← hsub_r]
          rw [sub_eq_drop_take, sub_eq_drop_take]
          rw [List.take_take, Nat.min_eq_left (by rw [hz_len]; omega)]
        by_cases hlt : r.length < k
        · have hgt_l : l < r.length := by have := hrc.1.length_le; simp [huStr_len] at this; omega
          exact absurd (by rw [hr_eq_take]; exact hrc.2.2) (hl_max r.length hgt_l hlt)
        · have hlen_eq : r.length = k := by omega
          rw [← hr_eq_take, hlen_eq, ← hz_len, List.take_length]
      -- Now `e₀.label = s`: both `ℓ(u) ++ e₀.label` and `ℓ(u) ++ s` are right-maximal, same occs
      have hs_not_sent : sentinel ∉ s := by
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (occursPos S z).card)
        have ⟨_, hsub⟩ := mem_occursPos.mp hq
        intro hm; have : sentinel ∈ z := by rw [← hz_split]; exact List.mem_append_right uStr hm
        rw [← hsub] at this; exact hno (List.mem_of_mem_drop (List.mem_of_mem_take this))
      have he0_lbl : e₀.label = s := by
        have hrc_u := rightClosure_spec hno hcard_luc
        have h1_rm : IsRightMaximal S sentinel (nodeLabel S sentinel u ++ e₀.label) := by
          rw [isRightMaximal_iff]
          rw [rightExts_eq_endPos_image, h2.2.2.2.2.1, ← rightExts_eq_endPos_image]
          exact (nodeLabel_isMaximal hdst_ns).1
        have h2_rm : IsRightMaximal S sentinel (nodeLabel S sentinel u ++ s) := by
          rw [isRightMaximal_iff]
          rw [rightExts_eq_endPos_image, hshift_end s hs_not_sent, hz_split,
            ← rightExts_eq_endPos_image]
          exact hz_rm
        have hocc_eq : occursPos S (nodeLabel S sentinel u ++ e₀.label) =
            occursPos S (nodeLabel S sentinel u ++ s) := by
          rw [h2.2.2.2.2.2.1]
          apply Finset.Subset.antisymm
          · intro i hi
            have he_i : i + (nodeLabel S sentinel u ++ [c]).length ∈ endPos S (uStr ++ [c]) := by
              rw [← hshift_end [c] (by simp [hc_ne_s.symm])]; exact mem_endPos.mpr ⟨i, hi, rfl⟩
            obtain ⟨j, hj, hje⟩ := mem_endPos.mp he_i
            have hj_z : j ∈ occursPos S z := by
              rw [← hrc_uStr, (rightClosure_spec hno hcard_uc).2.1]; exact hj
            have he_z : j + z.length ∈ endPos S (nodeLabel S sentinel u ++ s) := by
              rw [hshift_end s hs_not_sent, hz_split]; exact mem_endPos.mpr ⟨j, hj_z, rfl⟩
            obtain ⟨i', hi', hi'e⟩ := mem_endPos.mp he_z
            have hi_eq : i' = i := by
              simp only [List.length_append, List.length_singleton,
                huStr_len, hz_len, hs_len] at hje hi'e
              omega
            rwa [← hi_eq]
          · intro i hi
            have ⟨hle, hsub⟩ := mem_occursPos.mp hi
            rw [occursPos_append_singleton hc_ne_s, Finset.mem_filter]
            rw [occursPos_append_right] at hi
            obtain ⟨hi_u, hle_s, hsub_s⟩ := Finset.mem_filter.mp hi
            refine ⟨hi_u, ?_⟩
            rw [rightExtChar_of_lt (by omega)]
            have h0 := congrArg (fun a => a[0]?) hsub_s
            rw [List.getElem?_eq_getElem (by rw [sub_length hle_s]; omega),
              List.getElem?_eq_getElem (by omega), Option.some.injEq,
              sub_getElem hle_s (by omega)] at h0
            have hs0 : s[0]'(by omega) = c := by simp [s, c]
            simpa [hs0] using h0
        have heq_cat := rightClosure_eq_of_occursPos_eq h1_rm h2_rm hocc_eq
        exact List.append_cancel_left heq_cat
      refine ⟨?_, he0_lbl⟩
      have hend_eq :
          endPos S (nodeLabel S sentinel e₀.dst) = endPos S (nodeLabel S sentinel v) := by
        rw [← h2.2.2.2.2.1, he0_lbl, hshift_end s hs_not_sent, hz_split, hz_end]
      exact nodeLabel_injective_nonSink hdst_ns hvs
        (leftClosure_eq_of_endPos_eq (nodeLabel_isMaximal hdst_ns).2 (nodeLabel_isMaximal hvs).2
          hend_eq)
  -- Existence proved! Now prove uniqueness.
  have he0_src : e₀.src = u := mkRightEdge_src S sentinel u c
  refine ⟨e₀, ⟨mem_inRightEdges_iff.mpr ⟨mem_allRightEdges_iff.mpr ⟨u, hu_ns, c, hc_ext_u, rfl⟩,
      he0_eq.1⟩, by unfold edgeMinLen; rw [he0_src, he0_eq.2, hs_len]; omega,
      by unfold edgeMaxLen; rw [he0_src, he0_eq.2, hs_len]; omega⟩, ?_⟩
  intro e' ⟨he'_in, he'_lo, he'_hi⟩
  obtain ⟨he'_all, he'_dst⟩ := mem_inRightEdges_iff.mp he'_in
  obtain ⟨u', hu'_ns, c', hc', rfl⟩ := mem_allRightEdges_iff.mp he'_all
  set e' := mkRightEdge S sentinel u' c'
  have he'_src : e'.src = u' := mkRightEdge_src S sentinel u' c'
  have he'_sp := mkRightEdge_spec hno hu'_ns hc'
  have he'_suf : (nodeLabel S sentinel u' ++ e'.label) <:+ nodeLabel S sentinel v := by
    have := inRightEdge_suffix hno he'_in; rwa [he'_src] at this
  set l' := k - e'.label.length
  have hel_le : e'.label.length ≤ k := by unfold edgeMinLen at he'_lo; omega
  have hel_pos : 0 < e'.label.length := he'_sp.2.1
  have hl'_lt : l' < k := by omega
  have hl'_min : minlen S sentinel u' ≤ l' := by
    unfold edgeMinLen at he'_lo; rw [he'_src] at he'_lo; omega
  have hl'_max : l' ≤ (nodeLabel S sentinel u').length := by
    unfold edgeMaxLen at he'_hi; rw [he'_src] at he'_hi; omega
  have hz_eq' : suf (nodeLabel S sentinel u') l' ++ e'.label = z := by
    have h1 : (suf (nodeLabel S sentinel u') l' ++ e'.label) <:+ nodeLabel S sentinel v := by
      refine List.IsSuffix.trans ?_ he'_suf
      obtain ⟨p, hp⟩ := suf_isSuffix (nodeLabel S sentinel u') l'
      exact ⟨p, by rw [← List.append_assoc, hp]⟩
    have hlen1 : (suf (nodeLabel S sentinel u') l' ++ e'.label).length = k := by
      rw [List.length_append, suf_length hl'_max]; omega
    have h2 := suf_eq_of_isSuffix h1
    rw [hlen1] at h2; exact h2.symm
  have hu'_take : z.take l' = suf (nodeLabel S sentinel u') l' := by
    rw [← hz_eq', List.take_left' (suf_length hl'_max)]
  have hu'_rm : IsRightMaximal S sentinel (z.take l') := by
    rw [hu'_take, isRightMaximal_iff]
    rw [rightExts_eq_endPos_image, endPos_suf_eq_of_ge_minlen hno hpos hu'_ns hl'_min hl'_max,
      ← rightExts_eq_endPos_image]
    exact (nodeLabel_isMaximal hu'_ns).1
  have hl'_le : l' ≤ l := by
    by_contra hgt; exact hl_max l' (by omega) hl'_lt hu'_rm
  have hl'_ge : l ≤ l' := by
    by_contra hlt
    -- `l' < l < k`: `z.take l` strictly extends `z.take l' ++ [c']` inside `e'.label`
    have hc'_eq : z[l']'(by omega) = c' := by
      have hg := congrArg (fun a => a[l']?) hz_eq'
      rw [List.getElem?_append_right (by rw [suf_length hl'_max]),
        suf_length hl'_max, Nat.sub_self, List.getElem?_eq_getElem he'_sp.2.1,
        List.getElem?_eq_getElem (by omega : l' < z.length), Option.some.injEq,
        he'_sp.2.2.1] at hg
      exact hg.symm
    by_cases hvs' : e'.dst = sinkNode S sentinel
    · have hl_leaf := he'_sp.2.2.2.1 hvs'
      have h2 := card_occursPos_ge_two_of_rightMax hl_spec.2
      have hpref : z.take l' ++ [c'] <+: uStr := by
        refine ⟨uStr.drop (l' + 1), ?_⟩
        rw [List.append_assoc, List.singleton_append]
        have htake : z.take l' = uStr.take l' := by
          unfold uStr; rw [List.take_take, Nat.min_eq_left (by omega)]
        have hg : uStr[l']'(by omega) = c' := by
          unfold uStr; rw [List.getElem_take]; exact hc'_eq
        rw [htake, ← hg, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
      obtain ⟨t, ht⟩ := hpref
      have hocc_sub : occursPos S uStr ⊆ occursPos S (z.take l' ++ [c']) := by
        intro i hi; rw [← ht, occursPos_append_right] at hi; exact (Finset.mem_filter.mp hi).1
      have hcard_sub : 2 ≤ (occursPos S (z.take l' ++ [c'])).card :=
        le_trans h2 (Finset.card_le_card hocc_sub)
      have hc'_ns : c' ≠ sentinel := by
        obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (occursPos S (z.take l' ++ [c'])).card)
        have ⟨_, hsub⟩ := mem_occursPos.mp hq
        intro hcs
        have hm : sentinel ∈ z.take l' ++ [c'] := by simp [hcs]
        rw [← hsub] at hm; exact hno (List.mem_of_mem_drop (List.mem_of_mem_take hm))
      have hend_u' := endPos_suf_eq_of_ge_minlen hno hpos hu'_ns hl'_min hl'_max
      rw [← hu'_take] at hend_u'
      obtain ⟨i₁, hi1, i₂, hi2, hne12⟩ := Finset.one_lt_card.mp (by omega :
        1 < (occursPos S (z.take l' ++ [c'])).card)
      rw [occursPos_append_singleton hc'_ns, Finset.mem_filter] at hi1 hi2
      have he1 : i₁ + (z.take l').length ∈ endPos S (nodeLabel S sentinel u') := by
        rw [← hend_u']; exact mem_endPos.mpr ⟨i₁, hi1.1, rfl⟩
      have he2 : i₂ + (z.take l').length ∈ endPos S (nodeLabel S sentinel u') := by
        rw [← hend_u']; exact mem_endPos.mpr ⟨i₂, hi2.1, rfl⟩
      obtain ⟨j₁, hj1, hj1e⟩ := mem_endPos.mp he1
      obtain ⟨j₂, hj2, hj2e⟩ := mem_endPos.mp he2
      have h1 := hl_leaf.2.2.1 j₁ hj1 (by rw [hj1e]; exact hi1.2)
      have h2' := hl_leaf.2.2.1 j₂ hj2 (by rw [hj2e]; exact hi2.2)
      omega
    · have h2 := he'_sp.2.2.2.2 hvs'
      -- `uStr` is right-maximal, has `z.take l' ++ [c']` as prefix, and is a proper prefix of `z`,
      -- while `occursPos (ℓ(u') ++ e'.label) = occursPos (ℓ(u') ++ [c'])`!
      have hc'_ns : c' ≠ sentinel := h2.1
      have hpref : z.take l' ++ [c'] <+: uStr := by
        refine ⟨uStr.drop (l' + 1), ?_⟩
        rw [List.append_assoc, List.singleton_append]
        have htake : z.take l' = uStr.take l' := by
          unfold uStr; rw [List.take_take, Nat.min_eq_left (by omega)]
        have hg : uStr[l']'(by omega) = c' := by
          unfold uStr; rw [List.getElem_take]; exact hc'_eq
        rw [htake, ← hg, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
      -- Every occurrence of `uStr` gives an occurrence of `z.take l' ++ [c']`, hence of
      -- `ℓ(u') ++ [c']` = `ℓ(u') ++ e'.label`, so `uStr` has only 1 right-extension!
      have hend_u' := endPos_suf_eq_of_ge_minlen hno hpos hu'_ns hl'_min hl'_max
      rw [← hu'_take] at hend_u'
      have hall_c : ∀ i ∈ occursPos S uStr, rightExtChar S sentinel (i + uStr.length) = c := by
        intro i hi
        obtain ⟨t, ht⟩ := hpref
        have hi_uc : i ∈ occursPos S (z.take l' ++ [c']) := by
          rw [← ht, occursPos_append_right] at hi; exact (Finset.mem_filter.mp hi).1
        rw [occursPos_append_singleton hc'_ns, Finset.mem_filter] at hi_uc
        have he1 : i + (z.take l').length ∈ endPos S (nodeLabel S sentinel u') := by
          rw [← hend_u']; exact mem_endPos.mpr ⟨i, hi_uc.1, rfl⟩
        obtain ⟨j, hj, hje⟩ := mem_endPos.mp he1
        have hj_c : j ∈ occursPos S (nodeLabel S sentinel u' ++ [c']) := by
          rw [occursPos_append_singleton hc'_ns, Finset.mem_filter]
          exact ⟨hj, by rw [hje]; exact hi_uc.2⟩
        rw [← h2.2.2.2.2.2.1] at hj_c
        have ⟨hle_j, hsub_j⟩ := mem_occursPos.mp hj_c
        change j + (nodeLabel S sentinel u' ++ e'.label).length ≤ S.length at hle_j
        change sub S j (nodeLabel S sentinel u' ++ e'.label).length =
          nodeLabel S sentinel u' ++ e'.label at hsub_j
        rw [List.length_append] at hle_j hsub_j
        have hidx_lt : (nodeLabel S sentinel u').length + (l - l') <
            (nodeLabel S sentinel u').length + e'.label.length := by omega
        have hlt_S : i + uStr.length < S.length := by
          have : (z.take l').length = l' := by simp [hz_len]; omega
          have := hl_spec.1; omega
        rw [rightExtChar_of_lt hlt_S]
        have hget := congrArg (fun a => a[(nodeLabel S sentinel u').length + (l - l')]?) hsub_j
        rw [List.getElem?_eq_getElem (by rw [sub_length hle_j]; exact hidx_lt),
          List.getElem?_eq_getElem (by rw [List.length_append]; exact hidx_lt),
          Option.some.injEq, sub_getElem hle_j hidx_lt,
          List.getElem_append_right (by omega)] at hget
        have hsub1 : (nodeLabel S sentinel u').length + (l - l') -
            (nodeLabel S sentinel u').length = l - l' := by omega
        have hsub2 : j + ((nodeLabel S sentinel u').length + (l - l')) = i + uStr.length := by
          have : (z.take l').length = l' := by simp [hz_len]; omega
          omega
        have hel_l : e'.label[l - l']'(by omega) = c := by
          have hg := congrArg (fun a => a[l]?) hz_eq'
          rw [List.getElem?_append_right (by rw [suf_length hl'_max]; omega),
            suf_length hl'_max, List.getElem?_eq_getElem (by omega : l - l' < e'.label.length),
            List.getElem?_eq_getElem (by omega : l < z.length), Option.some.injEq] at hg
          exact hg
        simp only [hsub1, hsub2, hel_l] at hget
        exact hget
      have hsub_1 : rightExts S sentinel uStr ⊆ {c} := by
        intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_singleton.mpr (hall_c i hi)
      have hle1 : (rightExts S sentinel uStr).card ≤ 1 :=
        le_trans (Finset.card_le_card hsub_1) (by simp)
      have := hl_spec.2; rw [isRightMaximal_iff] at this; omega
  have hl_eq : l' = l := by omega
  have hu'_lbl_eq : nodeLabel S sentinel u' = nodeLabel S sentinel u := by
    have hend' : endPos S (nodeLabel S sentinel u') = endPos S uStr := by
      have := endPos_suf_eq_of_ge_minlen hno hpos hu'_ns hl'_min hl'_max
      rw [← hu'_take, hl_eq] at this; exact this.symm
    have hend_u : endPos S (nodeLabel S sentinel u) = endPos S uStr := by
      rw [hu_lbl]; exact huL_sp.2.1
    exact leftClosure_eq_of_endPos_eq (nodeLabel_isMaximal hu'_ns).2 (nodeLabel_isMaximal hu_ns).2
      (hend'.trans hend_u.symm)
  have hu'_eq : u' = u := nodeLabel_injective_nonSink hu'_ns hu_ns hu'_lbl_eq
  have hc'_eq : c' = c := by
    have hg := congrArg (fun a => a[l]?) hz_eq'
    rw [List.getElem?_append_right (by rw [suf_length hl'_max]; omega),
      suf_length hl'_max, hl_eq, Nat.sub_self, List.getElem?_eq_getElem he'_sp.2.1,
      List.getElem?_eq_getElem (by omega : l < z.length), Option.some.injEq,
      he'_sp.2.2.1] at hg
    exact hg
  subst hu'_eq; subst hc'_eq; rfl

/-- **Contiguous decreasing partition theorem**: `inRightEdges v` is non-empty for every non-root
node `v`, starts at `edgeMaxLen = |ℓ(v)|`, ends at `edgeMinLen = minlen(v)`, and satisfies
`edgeMinLen e_j = edgeMaxLen e_{j+1} + 1` for every consecutive pair. -/
theorem inRightEdges_partition {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    (hpos : 0 < S.length) {v : Fin (numNodes S sentinel)} (hvr : v ≠ rootNode S sentinel) :
    let es := inRightEdges S sentinel v
    0 < es.length ∧
    edgeMaxLen S sentinel (es[0]'(by
      have hne : es ≠ [] := by
        intro hemp
        have hk : minlen S sentinel v ≤ (nodeLabel S sentinel v).length := by
          by_cases hvs : v = sinkNode S sentinel
          · subst hvs; rw [minlen_sink hno hpos, nodeLabel_sink]; simp
          · exact (minlen_spec hno hpos hvr hvs).2.1
        obtain ⟨e, he, _⟩ := existsUnique_inRightEdge_of_len hno hpos hvr (le_refl _) hk
        have he' : e ∈ es := he.1
        rw [hemp] at he'; simp at he'
      exact List.length_pos_of_ne_nil hne)) = (nodeLabel S sentinel v).length ∧
    edgeMinLen S sentinel (es[es.length - 1]'(by
      have hne : es ≠ [] := by
        intro hemp
        have hk : minlen S sentinel v ≤ (nodeLabel S sentinel v).length := by
          by_cases hvs : v = sinkNode S sentinel
          · subst hvs; rw [minlen_sink hno hpos, nodeLabel_sink]; simp
          · exact (minlen_spec hno hpos hvr hvs).2.1
        obtain ⟨e, he, _⟩ := existsUnique_inRightEdge_of_len hno hpos hvr (le_refl _) hk
        have he' : e ∈ es := he.1
        rw [hemp] at he'; simp at he'
      have := List.length_pos_of_ne_nil hne; omega)) = minlen S sentinel v ∧
    (∀ j (hj : j + 1 < es.length),
      edgeMinLen S sentinel (es[j]'(by omega)) =
        edgeMaxLen S sentinel (es[j + 1]'hj) + 1) := by
  dsimp only
  set es := inRightEdges S sentinel v
  have hmin_le_max : minlen S sentinel v ≤ (nodeLabel S sentinel v).length := by
    by_cases hvs : v = sinkNode S sentinel
    · subst hvs; rw [minlen_sink hno hpos, nodeLabel_sink]; simp
    · exact (minlen_spec hno hpos hvr hvs).2.1
  have hne : es ≠ [] := by
    intro hemp
    obtain ⟨e, he, _⟩ := existsUnique_inRightEdge_of_len hno hpos hvr (le_refl _) hmin_le_max
    have he' : e ∈ es := he.1
    rw [hemp] at he'; simp at he'
  have hpos_es : 0 < es.length := List.length_pos_of_ne_nil hne
  have hsorted :
      es.Pairwise (fun e₁ e₂ => edgeMaxLen S sentinel e₂ ≤ edgeMaxLen S sentinel e₁) := by
    have hp := List.pairwise_mergeSort
      (le := fun e₁ e₂ => decide (edgeMaxLen S sentinel e₂ ≤ edgeMaxLen S sentinel e₁))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      ((allRightEdges S sentinel).filter (fun e => decide (e.dst = v)))
    exact hp.imp (by intro a b h; simpa using h)
  have hnd : es.Nodup := inRightEdges_nodup hno v
  -- Each edge `e ∈ es` has `minlen v ≤ edgeMinLen e ≤ edgeMaxLen e ≤ |ℓ(v)|`
  have hbounds : ∀ e ∈ es, minlen S sentinel v ≤ edgeMinLen S sentinel e ∧
      edgeMinLen S sentinel e ≤ edgeMaxLen S sentinel e ∧
      edgeMaxLen S sentinel e ≤ (nodeLabel S sentinel v).length := by
    intro e he
    have hsuf := inRightEdge_suffix hno he
    have hhi : edgeMaxLen S sentinel e ≤ (nodeLabel S sentinel v).length := by
      unfold edgeMaxLen; have := hsuf.length_le; simpa using this
    obtain ⟨hall, _⟩ := mem_inRightEdges_iff.mp he
    obtain ⟨u, hns, c, hc, rfl⟩ := mem_allRightEdges_iff.mp hall
    have hsrc : (mkRightEdge S sentinel u c).src = u := mkRightEdge_src S sentinel u c
    have hlo_le : edgeMinLen S sentinel (mkRightEdge S sentinel u c) ≤
        edgeMaxLen S sentinel (mkRightEdge S sentinel u c) := by
      unfold edgeMinLen edgeMaxLen; rw [hsrc]
      by_cases hsr : u = rootNode S sentinel
      · rw [hsr, minlen_root, nodeLabel_root hno hpos]; simp
      · have := (minlen_spec hno hpos hsr hns).2.1; omega
    have hge_min : minlen S sentinel v ≤ edgeMinLen S sentinel (mkRightEdge S sentinel u c) := by
      by_cases hvs : v = sinkNode S sentinel
      · subst hvs; rw [minlen_sink hno hpos]
        have := mkRightEdge_label_pos hno u c
        unfold edgeMinLen; omega
      · have hsp := minlen_spec hno hpos hvr hvs
        by_contra hlt
        have hpos_l := mkRightEdge_label_pos hno u c
        have hpos_m : 1 ≤ edgeMinLen S sentinel (mkRightEdge S sentinel u c) := by
          unfold edgeMinLen; omega
        have h1 : suf (nodeLabel S sentinel v) (edgeMinLen S sentinel
            (mkRightEdge S sentinel u c)) =
            suf (nodeLabel S sentinel u) (minlen S sentinel u) ++
              (mkRightEdge S sentinel u c).label := by
          have hsuf' : (suf (nodeLabel S sentinel u) (minlen S sentinel u) ++
              (mkRightEdge S sentinel u c).label) <:+ nodeLabel S sentinel v := by
            rw [hsrc] at hsuf
            refine List.IsSuffix.trans ?_ hsuf
            obtain ⟨p, hp⟩ := suf_isSuffix (nodeLabel S sentinel u) (minlen S sentinel u)
            exact ⟨p, by rw [← List.append_assoc, hp]⟩
          have hlen' : (suf (nodeLabel S sentinel u) (minlen S sentinel u) ++
              (mkRightEdge S sentinel u c).label).length =
              edgeMinLen S sentinel (mkRightEdge S sentinel u c) := by
            rw [List.length_append,
              suf_length (by unfold edgeMinLen edgeMaxLen at hlo_le; rw [hsrc] at hlo_le; omega)]
            unfold edgeMinLen; rw [hsrc]
          rw [← hlen']; exact suf_eq_of_isSuffix hsuf'
        have he_sp := mkRightEdge_spec hno hns hc
        have hdst_eq : (mkRightEdge S sentinel u c).dst = v := (mem_inRightEdges_iff.mp he).2
        have h2 := he_sp.2.2.2.2 (hdst_eq ▸ hvs)
        rw [hdst_eq] at h2
        -- `endPos` of `suf(ℓ(u), minlen) ++ e.label` equals `endPos(ℓ(v))`!
        have hend_eq : endPos S (suf (nodeLabel S sentinel u) (minlen S sentinel u) ++
            (mkRightEdge S sentinel u c).label) = endPos S (nodeLabel S sentinel v) := by
          rw [← h2.2.2.2.2.1]
          have hsh : ∀ t : List ℕ, sentinel ∉ t →
              endPos S (nodeLabel S sentinel u ++ t) =
              endPos S (suf (nodeLabel S sentinel u) (minlen S sentinel u) ++ t) := by
            intro t
            induction t using List.reverseRecOn with
            | nil =>
              intro _; simp only [List.append_nil]
              exact (endPos_suf_eq_of_ge_minlen hno hpos hns (le_refl _)
                (by unfold edgeMinLen edgeMaxLen at hlo_le; rw [hsrc] at hlo_le; omega)).symm
            | append_singleton t a ih =>
              intro hnt
              have ha : a ≠ sentinel := fun h => hnt (by simp [h])
              have hih := ih (fun h => hnt (by simp [h]))
              rw [← List.append_assoc, ← List.append_assoc]
              ext x; simp only [mem_endPos, occursPos_append_singleton ha, Finset.mem_filter,
                List.length_append, List.length_singleton]
              constructor
              · rintro ⟨i, ⟨hi, hre⟩, rfl⟩
                have := hih ▸ mem_endPos.mpr ⟨i, hi, rfl⟩
                obtain ⟨j, hj, hje⟩ := mem_endPos.mp this
                simp only [List.length_append] at hje
                exact ⟨j, ⟨hj, by rwa [hje]⟩, by omega⟩
              · rintro ⟨j, ⟨hj, hre⟩, rfl⟩
                have := hih.symm ▸ mem_endPos.mpr ⟨j, hj, rfl⟩
                obtain ⟨i, hi, hie⟩ := mem_endPos.mp this
                simp only [List.length_append] at hie
                exact ⟨i, ⟨hi, by rwa [hie]⟩, by omega⟩
          exact (hsh _ h2.2.1).symm
        exact hsp.2.2.2 _ hpos_m (by omega) (by rw [h1]; exact hend_eq)
    exact ⟨hge_min, hlo_le, hhi⟩
  -- Intervals of distinct edges in `es` are disjoint: `j < j'` gives `edgeMaxLen < edgeMinLen`
  have hdisj : ∀ j₁ j₂ (h1 : j₁ < es.length) (h2 : j₂ < es.length), j₁ < j₂ →
      edgeMaxLen S sentinel (es[j₂]'h2) < edgeMinLen S sentinel (es[j₁]'h1) := by
    intro j₁ j₂ h1 h2 hlt
    have hge := (List.pairwise_iff_getElem.mp hsorted) j₁ j₂ h1 h2 hlt
    have hne_e : es[j₁]'h1 ≠ es[j₂]'h2 := fun heq => by
      have := (hnd.getElem_inj_iff (i := j₁) (j := j₂) (hi := h1) (hj := h2)).mp heq
      omega
    have hb1 := hbounds _ (List.getElem_mem h1)
    have hb2 := hbounds _ (List.getElem_mem h2)
    by_contra hle
    have hmem_k := existsUnique_inRightEdge_of_len hno hpos hvr
      (k := edgeMaxLen S sentinel (es[j₂]'h2)) (by omega) hb2.2.2
    have heq1 := hmem_k.unique ⟨List.getElem_mem h1, by omega, hge⟩
      ⟨List.getElem_mem h2, hb2.2.1, le_refl _⟩
    exact hne_e heq1
  change 0 < es.length ∧ edgeMaxLen S sentinel (es[0]'hpos_es) = (nodeLabel S sentinel v).length ∧
    edgeMinLen S sentinel (es[es.length - 1]'(by omega)) = minlen S sentinel v ∧
    ∀ j (hj : j + 1 < es.length),
      edgeMinLen S sentinel (es[j]'(by omega)) = edgeMaxLen S sentinel (es[j + 1]'hj) + 1
  refine ⟨hpos_es, ?_, ?_, ?_⟩
  · -- `edgeMaxLen es[0] = |ℓ(v)|`
    obtain ⟨e, ⟨he_in, _, he_hi⟩, _⟩ :=
      existsUnique_inRightEdge_of_len hno hpos hvr hmin_le_max (le_refl _)
    change e ∈ es at he_in
    rw [List.mem_iff_getElem] at he_in
    obtain ⟨j, hj, rfl⟩ := he_in
    have hb0 := hbounds _ (List.getElem_mem hpos_es)
    by_cases hj0 : j = 0
    · subst hj0; omega
    · have := hdisj 0 j hpos_es hj (by omega); omega
  · -- `edgeMinLen es[last] = minlen v`
    obtain ⟨e, ⟨he_in, he_lo, _⟩, _⟩ :=
      existsUnique_inRightEdge_of_len hno hpos hvr (le_refl _) hmin_le_max
    change e ∈ es at he_in
    rw [List.mem_iff_getElem] at he_in
    obtain ⟨j, hj, rfl⟩ := he_in
    have hbl := hbounds _ (List.getElem_mem (by omega : es.length - 1 < es.length))
    by_cases hjl : j = es.length - 1
    · subst hjl; omega
    · have := hdisj j (es.length - 1) hj (by omega) (by omega); omega
  · -- `edgeMinLen es[j] = edgeMaxLen es[j+1] + 1`
    intro j hj
    have hlt := hdisj j (j + 1) (by omega) hj (by omega)
    have hbj := hbounds _ (List.getElem_mem (by omega : j < es.length))
    have hbj1 := hbounds _ (List.getElem_mem hj)
    by_contra hne_gap
    have hmid_gt : edgeMaxLen S sentinel (es[j + 1]'hj) <
        edgeMinLen S sentinel (es[j]'(by omega)) - 1 := by
      omega
    set kmid := edgeMinLen S sentinel (es[j]'(by omega)) - 1
    obtain ⟨e, ⟨he_in, he_lo, he_hi⟩, _⟩ := existsUnique_inRightEdge_of_len hno hpos hvr
      (k := kmid) (by omega) (by omega)
    change e ∈ es at he_in
    rw [List.mem_iff_getElem] at he_in
    obtain ⟨r, hr, rfl⟩ := he_in
    by_cases hrj : r ≤ j
    · by_cases heq : r = j
      · subst heq; omega
      · have := hdisj r j hr (by omega) (by omega); omega
    · by_cases heq : r = j + 1
      · subst heq; omega
      · have := hdisj (j + 1) r hj hr (by omega); omega

end IncomingPartition

theorem inRightEdges_length_le (S : List ℕ) (sentinel : ℕ) (v : Fin (numNodes S sentinel)) :
    (inRightEdges S sentinel v).length ≤ eRight S sentinel := by
  unfold inRightEdges
  rw [← allRightEdges_length, List.length_mergeSort]
  exact List.length_filter_le _ _

end Papers.arxiv_2606_31030.CDAWGGrammar
