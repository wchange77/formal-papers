module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Köppl, Gregory Kucherov, "Smallest
   suffixient set maintenance in near-real-time", arXiv:2604.27548,
   https://arxiv.org/abs/2604.27548. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27548.WeinerAlgo
public import Papers.arxiv_2604_27548.LeftToRightMaint

/-!
# Left-to-Right Maintenance Helpers (Section 4.2.2)

This module collects the combinatorial, Euler-tour, and leftmost-SSS bit-flip helper lemmas used
by `LeftToRightAlgo` to verify **Theorem 13** (`main.tex` lines 667–669):

* `O(1)` recovery of the unique `Σ`-W-link letter `y` of `ν` (`witnessSigmaWLink`),
* `O(1)` newest-leaf parent tracking (`isSTChild_weiner_none`, `isSTChild_weiner_some`),
* 1-color `PUnit.{u + 1}` fringe-coloring query characterizations (`hasTwoSigmaWLinks_iff_fringeD`,
  `opB_eq_euler_lca_punit`),
* exact Finset and bit-flip updates for `sreFinset (w ++ [x])` and `leftmostSSS (w ++ [x])`
  across Lemma 10(a)–(d) and Lemma 11 (`leftmostSSS_append_a`, `leftmostSSS_append_b_two`,
  `leftmostSSS_append_b_one`).
-/

namespace Papers.arxiv_2604_27548

public section

section LeftToRightHelpers

universe u

variable {α : Type u} [DecidableEq α]

/-! ### Base cases (`w = []` and `w = [x]`) and newest-leaf parent tracking -/

theorem sreFinset_nil_eq_empty : sreFinset ([] : List α) = ∅ := by
  ext p; simp only [mem_sreFinset_iff, Finset.notMem_empty, iff_false]
  intro h; have := (isRightExtension_iff.mp (isSRE_iff.mp h).1).2.length_le; simp at this

theorem leftmostSSS_nil_eq_empty : leftmostSSS ([] : List α) = ∅ := by
  ext j; simp only [mem_leftmostSSS_iff, sreFinset_nil_eq_empty, Finset.notMem_empty, false_and,
    exists_false]

theorem sreFinset_singleton_eq_empty_ltr (x : α) : sreFinset [x] = ∅ := by
  ext p; simp only [mem_sreFinset_iff, Finset.notMem_empty, iff_false]
  exact (lem_lefttoright_nil x).2 p

theorem leftmostSSS_singleton_eq_empty (x : α) : leftmostSSS [x] = ∅ := by
  ext j; simp only [mem_leftmostSSS_iff, sreFinset_singleton_eq_empty_ltr, Finset.notMem_empty,
    false_and, exists_false]

omit [DecidableEq α] in
theorem not_hasTwoSigmaWLinks_nil (sent : α) (u : List α) :
    ¬ HasTwoSigmaWLinks ([] : List α) sent u := by
  intro h2
  obtain ⟨c₁, _, _, h1, _⟩ := hasTwoSigmaWLinks_iff.mp h2
  obtain ⟨hc1, hwl1⟩ := hasSigmaWLink_iff.mp h1
  have hinf := (hasWLink_iff.mp hwl1).2
  rw [revSent_eq, List.reverse_nil, List.nil_append] at hinf
  exact hc1 (List.mem_singleton.mp (hinf.subset List.mem_cons_self))

omit [DecidableEq α] in
theorem not_hasTwoSigmaWLinks_singleton {sent x : α} (u : List α) :
    ¬ HasTwoSigmaWLinks [x] sent u := by
  intro h2
  obtain ⟨c₁, c₂, hne, h1, h2'⟩ := hasTwoSigmaWLinks_iff.mp h2
  obtain ⟨hc1, hwl1⟩ := hasSigmaWLink_iff.mp h1
  obtain ⟨hc2, hwl2⟩ := hasSigmaWLink_iff.mp h2'
  have hi1 := (hasWLink_iff.mp hwl1).2
  have hi2 := (hasWLink_iff.mp hwl2).2
  rw [revSent_eq] at hi1 hi2
  have hm1 : c₁ ∈ [x, sent] := hi1.subset List.mem_cons_self
  have hm2 : c₂ ∈ [x, sent] := hi2.subset List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
  exact hne ((hm1.resolve_right hc1).trans (hm2.resolve_right hc2).symm)

omit [DecidableEq α] in
theorem isExplicitColorCover_empty_nil (sent : α) :
    IsExplicitColorCover ([] : List α) sent (∅ : Set (List α)) :=
  isExplicitColorCover_iff.mpr
    ⟨fun _ hd => (Set.notMem_empty _ hd).elim,
     fun u _ hu2 => (not_hasTwoSigmaWLinks_nil sent u hu2).elim⟩

omit [DecidableEq α] in
theorem isExplicitColorCover_empty_singleton (sent x : α) :
    IsExplicitColorCover [x] sent (∅ : Set (List α)) :=
  isExplicitColorCover_iff.mpr
    ⟨fun _ hd => (Set.notMem_empty _ hd).elim,
     fun u _ hu2 => (not_hasTwoSigmaWLinks_singleton u hu2).elim⟩

omit [DecidableEq α] in
/-- After a Weiner step with `x ∉ w`, the parent of the new leaf `x :: w` is the root `[]`. -/
theorem isSTChild_weiner_none {w : List α} {x : α} (hnot : x ∉ w) :
    IsSTChild (x :: w) [] (x :: w) := by
  refine isSTChild_iff.mpr ⟨isSTNode_nil (x :: w),
    isSTNode_of_suffix (List.cons_ne_nil x w) (List.suffix_refl (x :: w)),
    List.nil_prefix, (List.cons_ne_nil x w).symm, fun z hz _ hzxw => ?_⟩
  rcases (weiner_step_isSTNode_of_not_mem_iff hnot).mp hz with hz_old | rfl
  · cases z with
    | nil => exact Or.inl rfl
    | cons hd tl =>
      exfalso
      have hhd : hd = x := (List.cons_prefix_cons.mp hzxw).1
      subst hhd
      exact hnot (hz_old.isInfix.subset List.mem_cons_self)
  · exact Or.inr rfl

omit [DecidableEq α] in
/-- After a Weiner step with lowest W-link ancestor `a`, the parent of the new leaf `x :: w` is
`x :: a`. -/
theorem isSTChild_weiner_some {w a : List α} {sent x : α} (hw : HasUniqueSentinel w sent)
    (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a) :
    IsSTChild (x :: w) (x :: a) (x :: w) := by
  have hxa_node : IsSTNode (x :: w) (x :: a) :=
    (weiner_step_isSTNode_iff hw hx ha).mpr (Or.inr (Or.inr rfl))
  have hxw_node : IsSTNode (x :: w) (x :: w) :=
    isSTNode_of_suffix (List.cons_ne_nil x w) (List.suffix_refl (x :: w))
  have hxa_pref : (x :: a) <+: (x :: w) :=
    List.cons_prefix_cons.mpr ⟨rfl, (isLowestWLinkAncestor_iff.mp ha).2.1⟩
  have hne : x :: a ≠ x :: w := fun h => by
    have := congrArg List.length h
    have hlt := (ha.longest_prefix hw).1
    simp only [List.length_cons] at this; omega
  refine isSTChild_iff.mpr ⟨hxa_node, hxw_node, hxa_pref, hne, fun z hz hxaz hzxw => ?_⟩
  rcases (weiner_step_isSTNode_iff hw hx ha).mp hz with hz_old | rfl | rfl
  · cases z with
    | nil => simp at hxaz
    | cons hd tl =>
      have hhd : hd = x := (List.cons_prefix_cons.mp hzxw).1
      subst hhd
      have htl_w : tl <+: w := (List.cons_prefix_cons.mp hzxw).2
      have htl_a : tl <+: a := (ha.longest_prefix hw).2 tl htl_w hz_old.isInfix
      have ha_tl : a <+: tl := (List.cons_prefix_cons.mp hxaz).2
      have heq : tl = a := by
        obtain ⟨r1, hr1⟩ := htl_a
        obtain ⟨r2, hr2⟩ := ha_tl
        have hlen1 := congrArg List.length hr1
        have hlen2 := congrArg List.length hr2
        simp only [List.length_append] at hlen1 hlen2
        have hr1_nil : r1 = [] := List.eq_nil_of_length_eq_zero (by omega)
        simpa [hr1_nil] using hr1
      exact Or.inl (by rw [heq])
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [DecidableEq α] in
theorem isSTChild_revSent_singleton {sent x : α} (hx : x ≠ sent) :
    IsSTChild (revSent [x] sent) [] (revSent [x] sent) := by
  have h := isSTChild_weiner_none (w := [sent]) (x := x) (by simp [hx])
  simpa [revSent_eq] using h

/-! ### Testing `HasSigmaWLink w sent ν x` via Operation (A) -/

omit [DecidableEq α] in
theorem weinerLowestWLinkAnc_eq_some_nu_iff {w ν : List α} {sent x : α}
    (hsent : sent ∉ w) (hx : x ≠ sent)
    (hpar : IsSTChild (revSent w sent) ν (revSent w sent)) :
    weinerLowestWLinkAnc (revSent w sent) x = some ν ↔ HasSigmaWLink w sent ν x := by
  have hw := hasUniqueSentinel_revSent hsent
  rw [weinerLowestWLinkAnc_eq_some_iff hw]
  constructor
  · intro ha
    exact hasSigmaWLink_iff.mpr ⟨hx, (isLowestWLinkAncestor_iff.mp ha).2.2.1⟩
  · intro hνx
    have hwl : HasWLink (revSent w sent) ν x := (hasSigmaWLink_iff.mp hνx).2
    have hxin : x ∈ revSent w sent := (hasWLink_iff.mp hwl).2.subset List.mem_cons_self
    obtain ⟨a, ha, _⟩ := exists_unique_isLowestWLinkAncestor hw hxin
    have hνa : ν <+: a :=
      (isLowestWLinkAncestor_iff.mp ha).2.2.2 ν (isSTChild_iff.mp hpar).1
        (isSTChild_iff.mp hpar).2.2.1 hwl
    have ha_ne_r : a ≠ revSent w sent := by
      have ha_node := (isLowestWLinkAncestor_iff.mp ha).1
      exact (lem_SREreversed_i hw ha_node).mp ⟨x, (isLowestWLinkAncestor_iff.mp ha).2.2.1⟩
    have ha_eq : a = ν := by
      rcases (isSTChild_iff.mp hpar).2.2.2.2 a (isLowestWLinkAncestor_iff.mp ha).1 hνa
        (isLowestWLinkAncestor_iff.mp ha).2.1 with h | h
      · exact h
      · exact absurd h ha_ne_r
    exact ha_eq ▸ ha

/-! ### `O(1)` recovery of a `Σ`-W-link letter `y` of `ν` -/

/-- `O(1)` recovery of a character `y ≠ sent` with `HasSigmaWLink w sent ν y` from `w`, `ν`, and
`dν = rightmostStartDist (revSent w sent) ν`. When `¬ HasTwoSigmaWLinks w sent ν`, this `y` is the
unique `Σ`-W-link letter of `ν`. -/
@[expose] def witnessSigmaWLink (w ν : List α) (dν : ℕ) (sent : α) : α :=
  if ν = [] then w.getD 0 sent else w.getD (dν + 1) sent

theorem witnessSigmaWLink_spec {w ν : List α} {sent : α} (hsent : sent ∉ w) (hw_ne : w ≠ [])
    (hpar : IsSTChild (revSent w sent) ν (revSent w sent)) :
    HasSigmaWLink w sent ν
      (witnessSigmaWLink w ν (rightmostStartDist (revSent w sent) ν) sent) := by
  have hw := hasUniqueSentinel_revSent hsent
  have hν_node : IsSTNode (revSent w sent) ν := (isSTChild_iff.mp hpar).1
  have hν_r : ν <+: revSent w sent := (isSTChild_iff.mp hpar).2.2.1
  have hν_ne_r : ν ≠ revSent w sent := (isSTChild_iff.mp hpar).2.2.2.1
  by_cases hν_nil : ν = []
  · subst hν_nil
    simp only [witnessSigmaWLink, ↓reduceIte]
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw_ne
    have hget : w.getD 0 sent = w[0]'hpos := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    rw [hget]
    have hm : w[0]'hpos ∈ w := List.getElem_mem hpos
    refine hasSigmaWLink_iff.mpr ⟨fun heq => hsent (heq ▸ hm), hasWLink_iff.mpr ⟨hν_node, ?_⟩⟩
    have hm_r : w[0]'hpos ∈ revSent w sent := by
      rw [revSent_eq]; exact List.mem_append_left _ (List.mem_reverse.mpr hm)
    obtain ⟨l, r', hlr⟩ := List.mem_iff_append.mp hm_r
    exact ⟨l, r', by simpa using hlr.symm⟩
  · simp only [witnessSigmaWLink, hν_nil, ↓reduceIte]
    have hν_rm : IsRightMaximal (revSent w sent) ν := by
      rcases isSTNode_iff.mp hν_node with rfl | hrm | ⟨hne, hsuf⟩
      · exact absurd rfl hν_nil
      · exact hrm
      · exfalso
        have hsent_in_ν : sent ∈ ν := by
          obtain ⟨p, hp⟩ := hsuf
          have hgl := congrArg List.getLast? hp
          rw [List.getLast?_append_of_ne_nil p hne, (hasUniqueSentinel_iff.mp hw).1] at hgl
          exact List.mem_of_getLast? hgl
        obtain ⟨q, hq⟩ := hν_r
        have hq_ne : q ≠ [] := fun heq => hν_ne_r (by simpa [heq] using hq)
        have hdl := congrArg List.dropLast hq
        rw [List.dropLast_append_of_ne_nil hq_ne] at hdl
        have hsent_dl : sent ∈ (revSent w sent).dropLast := by
          rw [← hdl]; exact List.mem_append_left _ hsent_in_ν
        exact (hasUniqueSentinel_iff.mp hw).2 hsent_dl
    have hν_not_sent : sent ∉ ν := by
      intro hm
      obtain ⟨q, hq⟩ := hν_r
      have hq_ne : q ≠ [] := fun heq => hν_ne_r (by simpa [heq] using hq)
      have hdl := congrArg List.dropLast hq
      rw [List.dropLast_append_of_ne_nil hq_ne] at hdl
      exact (hasUniqueSentinel_iff.mp hw).2 (hdl ▸ List.mem_append_left _ hm)
    obtain ⟨j, hj, hj_occ, hj_max⟩ := rightmostStartPos?_eq_some hν_node.isInfix
    have hj_pos : 1 ≤ j := by
      obtain ⟨c₁, c₂, hne, h1, h2⟩ := isRightMaximal_iff.mp hν_rm
      obtain ⟨l₁, r₁, hr₁⟩ := h1
      obtain ⟨l₂, r₂, hr₂⟩ := h2
      have hocc1 : OccursStartingAt ν (revSent w sent) l₁.length := by
        refine occursStartingAt_iff.mpr ⟨?_, ⟨c₁ :: r₁, ?_⟩⟩
        · have := congrArg List.length hr₁
          simp only [List.length_append, List.length_singleton] at this; omega
        · rw [← hr₁, List.append_assoc, List.drop_left]; simp
      have hocc2 : OccursStartingAt ν (revSent w sent) l₂.length := by
        refine occursStartingAt_iff.mpr ⟨?_, ⟨c₂ :: r₂, ?_⟩⟩
        · have := congrArg List.length hr₂
          simp only [List.length_append, List.length_singleton] at this; omega
        · rw [← hr₂, List.append_assoc, List.drop_left]; simp
      have hne_len : l₁.length ≠ l₂.length := by
        intro heq
        have hd1 : (revSent w sent).drop l₁.length = ν ++ (c₁ :: r₁) := by
          rw [← hr₁, List.append_assoc, List.drop_left]; simp
        have hd2 : (revSent w sent).drop l₂.length = ν ++ (c₂ :: r₂) := by
          rw [← hr₂, List.append_assoc, List.drop_left]; simp
        rw [heq, hd2] at hd1
        exact hne (List.cons.inj (List.append_cancel_left hd1)).1.symm
      have hle1 := hj_max l₁.length hocc1
      have hle2 := hj_max l₂.length hocc2
      omega
    have hj_lt : j < w.length := by
      obtain ⟨hb, r', hr'⟩ := occursStartingAt_iff.mp hj_occ
      have hν_pos : 0 < ν.length := List.length_pos_of_ne_nil hν_nil
      have hrlen : (revSent w sent).length = w.length + 1 := by
        rw [revSent_eq, List.length_append, List.length_reverse, List.length_singleton]
      by_contra hge
      have hj_eq : j + ν.length = w.length + 1 := by omega
      have hr'_nil : r' = [] := by
        have := congrArg List.length hr'
        simp only [List.length_drop, List.length_append, hrlen] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [hr'_nil, List.append_nil] at hr'
      have hgl := congrArg List.getLast? hr'
      have hdrop_ne : (revSent w sent).drop j ≠ [] := by rw [← hr']; exact hν_nil
      rw [List.getLast?_eq_some_getLast hdrop_ne, List.getLast_drop hdrop_ne] at hgl
      have hgl_r : (revSent w sent).getLast hw.ne_nil = sent := by
        have h1 := (hasUniqueSentinel_iff.mp hw).1
        rw [List.getLast?_eq_some_getLast hw.ne_nil] at h1
        exact Option.some.inj h1
      rw [hgl_r] at hgl
      exact hν_not_sent (List.mem_of_getLast? hgl)
    have hdist : rightmostStartDist (revSent w sent) ν = w.length - 1 - j := by
      rw [rightmostStartDist_of_eq_some hj, revSent_eq, List.length_append, List.length_reverse,
        List.length_singleton]
      omega
    have hidx_lt : rightmostStartDist (revSent w sent) ν + 1 < w.length := by omega
    have hget : w.getD (rightmostStartDist (revSent w sent) ν + 1) sent =
        w[w.length - j]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      congr 1; omega
    rw [hget]
    set y := w[w.length - j]'(by omega)
    have hy_ne : y ≠ sent := fun heq => hsent (heq ▸ List.getElem_mem (by omega))
    have hy_eq_r : (revSent w sent)[j - 1]'(by
        rw [revSent_eq, List.length_append, List.length_reverse, List.length_singleton]; omega) =
        y := by
      have hlt_rev : j - 1 < w.reverse.length := by rw [List.length_reverse]; omega
      have h1 : (w.reverse ++ [sent])[j - 1]'(by rw [List.length_append]; omega) =
          w.reverse[j - 1]'hlt_rev := List.getElem_append_left hlt_rev
      have h2 : w.reverse[j - 1]'hlt_rev = w[w.length - 1 - (j - 1)]'(by omega) :=
        List.getElem_reverse hlt_rev
      have h3 : w.length - 1 - (j - 1) = w.length - j := by omega
      simpa [revSent_eq, h3] using h1.trans h2
    refine hasSigmaWLink_iff.mpr ⟨hy_ne, hasWLink_iff.mpr ⟨hν_node, ?_⟩⟩
    obtain ⟨_, r', hr'⟩ := occursStartingAt_iff.mp hj_occ
    have hlt_jm1 : j - 1 < (revSent w sent).length := by
      rw [revSent_eq, List.length_append, List.length_reverse, List.length_singleton]; omega
    have hdrop_jm1 : (revSent w sent).drop (j - 1) = y :: (revSent w sent).drop j := by
      have hsucc : j - 1 + 1 = j := by omega
      rw [← hy_eq_r, ← List.cons_getElem_drop_succ (h := hlt_jm1), hsucc]
    refine ⟨(revSent w sent).take (j - 1), r', ?_⟩
    calc (revSent w sent).take (j - 1) ++ (y :: ν) ++ r'
        = (revSent w sent).take (j - 1) ++ (y :: (ν ++ r')) := by simp [List.append_assoc]
      _ = (revSent w sent).take (j - 1) ++ (revSent w sent).drop (j - 1) := by
          rw [hr', ← hdrop_jm1]
      _ = revSent w sent := List.take_append_drop (j - 1) (revSent w sent)

theorem witnessSigmaWLink_unique {w ν : List α} {sent : α} (hsent : sent ∉ w) (hw_ne : w ≠ [])
    (hpar : IsSTChild (revSent w sent) ν (revSent w sent))
    (hnot2 : ¬ HasTwoSigmaWLinks w sent ν) :
    HasUniqueSigmaWLink w sent ν
      (witnessSigmaWLink w ν (rightmostStartDist (revSent w sent) ν) sent) := by
  have hy := witnessSigmaWLink_spec hsent hw_ne hpar
  refine hasUniqueSigmaWLink_iff.mpr ⟨hy, fun z hz => ?_⟩
  by_contra hne
  exact hnot2 (hasTwoSigmaWLinks_iff.mpr ⟨z, _, hne, hz, hy⟩)

/-! ### 1-color `PUnit.{u + 1}` fringe queries and Operation (B) -/

theorem hasTwoSigmaWLinks_iff_fringeD {w ν : List α} {t : RTree (List α)} {sent : α}
    {exp : List α → PUnit.{u + 1} → Bool}
    (ht : IsSuffixTreeRTree (revSent w sent) t)
    (hcov : IsExplicitColorCover w sent {u | exp u PUnit.unit = true})
    (hν_node : IsSTNode (revSent w sent) ν) :
    HasTwoSigmaWLinks w sent ν ↔
      exp ν PUnit.unit = true ∨
      ∃ d, RTree.eulerSuccAt t.eulerTour exp (RTree.entryIdx t ν) PUnit.unit = some d ∧
        RTree.entryIdx t ν ≤ RTree.entryIdx t d ∧
        RTree.entryIdx t d ≤ RTree.exitIdx t ν := by
  have hν_mem : ν ∈ t.nodes := (ht.mem_nodes_iff ν).mpr hν_node
  constructor
  · intro hν2
    by_cases hexp_ν : exp ν PUnit.unit = true
    · exact Or.inl hexp_ν
    · right
      obtain ⟨d₀, hd₀_exp, hνd₀⟩ := (isExplicitColorCover_iff.mp hcov).2 ν hν_node hν2
      have hd₀_node : IsSTNode (revSent w sent) d₀ :=
        ((isExplicitColorCover_iff.mp hcov).1 d₀ hd₀_exp).1
      have hd₀_mem : d₀ ∈ t.nodes := (ht.mem_nodes_iff d₀).mpr hd₀_node
      have hne : ν ≠ d₀ := fun heq => hexp_ν (heq ▸ hd₀_exp)
      have hanc : t.IsAncestor ν d₀ := (ht.isAncestor_iff ν d₀).mpr ⟨hν_node, hd₀_node, hνd₀⟩
      have hiv := (RTree.isAncestor_iff_euler_interval ht.nodup hν_mem hd₀_mem).mp hanc
      have hlt_en : RTree.entryIdx t ν < RTree.entryIdx t d₀ := by
        rcases Nat.lt_or_eq_of_le hiv.1 with h | h
        · exact h
        · exfalso
          have h1 := RTree.getElem_entryIdx ht.nodup hν_mem
          have h2 := RTree.getElem_entryIdx ht.nodup hd₀_mem
          have h3 : (ν, false) = (d₀, false) := by rw [← h1, ← h2]; congr 1
          exact hne (Prod.mk.inj h3).1
      have hd₀_lt : RTree.entryIdx t d₀ < t.eulerTour.length :=
        lt_trans (RTree.entryIdx_lt_exitIdx ht.nodup hd₀_mem).1
          (RTree.entryIdx_lt_exitIdx ht.nodup hd₀_mem).2
      have hget_d₀ := RTree.getElem_entryIdx ht.nodup hd₀_mem
      have hne_succ :
          RTree.eulerSuccAt t.eulerTour exp (RTree.entryIdx t ν) PUnit.unit ≠ none := by
        intro hnone
        have hfa := (RTree.eulerSuccAt_eq_none_iff ..).mp hnone (RTree.entryIdx t d₀) hd₀_lt hlt_en
        rw [hget_d₀] at hfa
        exact Bool.false_ne_true (hfa.symm.trans hd₀_exp)
      obtain ⟨d, hd_eq⟩ := Option.ne_none_iff_exists'.mp hne_succ
      obtain ⟨j, hj, hlt_j, hj_exp, rfl, hj_min⟩ := (RTree.eulerSuccAt_eq_some_iff ..).mp hd_eq
      have hj_le_d₀ : j ≤ RTree.entryIdx t d₀ :=
        hj_min (RTree.entryIdx t d₀) hd₀_lt hlt_en (by rw [hget_d₀]; exact hd₀_exp)
      have hj_le_exit : j ≤ RTree.exitIdx t ν :=
        hj_le_d₀.trans ((RTree.entryIdx_lt_exitIdx ht.nodup hd₀_mem).1.le.trans hiv.2)
      have hanc_d : t.IsAncestor ν (t.eulerTour[j]'hj).1 :=
        (RTree.isAncestor_getElem_eulerTour_iff ht.nodup hν_mem hj).mpr ⟨hlt_j.le, hj_le_exit⟩
      have hd_mem : (t.eulerTour[j]'hj).1 ∈ t.nodes :=
        (ht.mem_nodes_iff _).mpr ((ht.isAncestor_iff _ _).mp hanc_d).2.1
      have hiv_d := (RTree.isAncestor_iff_euler_interval ht.nodup hν_mem hd_mem).mp hanc_d
      exact ⟨(t.eulerTour[j]'hj).1, hd_eq, hiv_d.1,
        (RTree.entryIdx_lt_exitIdx ht.nodup hd_mem).1.le.trans hiv_d.2⟩
  · rintro (hexp_ν | ⟨d, hd_eq, hle1, hle2⟩)
    · exact ((isExplicitColorCover_iff.mp hcov).1 ν hexp_ν).2
    · obtain ⟨j, hj, _, hj_exp, rfl, _⟩ := (RTree.eulerSuccAt_eq_some_iff ..).mp hd_eq
      have hd_cov := (isExplicitColorCover_iff.mp hcov).1 _ hj_exp
      have hd_mem : (t.eulerTour[j]'hj).1 ∈ t.nodes := (ht.mem_nodes_iff _).mpr hd_cov.1
      have hget_en := RTree.getElem_entryIdx ht.nodup hd_mem
      have hen_lt : RTree.entryIdx t (t.eulerTour[j]'hj).1 < t.eulerTour.length :=
        lt_trans (RTree.entryIdx_lt_exitIdx ht.nodup hd_mem).1
          (RTree.entryIdx_lt_exitIdx ht.nodup hd_mem).2
      have hanc : t.IsAncestor ν (t.eulerTour[j]'hj).1 := by
        have h := (RTree.isAncestor_getElem_eulerTour_iff ht.nodup hν_mem hen_lt).mpr ⟨hle1, hle2⟩
        rwa [hget_en] at h
      exact hasTwoSigmaWLinks_of_ancestor hd_cov.2 hν_node ((ht.isAncestor_iff _ _).mp hanc).2.2

/-- Universe-polymorphic `PUnit.{u + 1}` form of Operation (B)
(`IsSuffixTreeRTree.opB_eq_euler_lca`): when `¬ HasTwoSigmaWLinks w sent ν`, a single 1-color
`lowestAncOpt` query at `ν` returns `some μ` iff `μ` is the unique Operation (B) target ancestor
of `ν`. -/
theorem opB_eq_euler_lca_punit {w ν μ : List α} {t : RTree (List α)} {sent : α}
    {exp : List α → PUnit.{u + 1} → Bool}
    (hsent : sent ∉ w) (hw_ne : w ≠ []) (ht : IsSuffixTreeRTree (revSent w sent) t)
    (hpar : IsSTChild (revSent w sent) ν (revSent w sent))
    (hcov : IsExplicitColorCover w sent {u | exp u PUnit.unit = true})
    (hν_not2 : ¬ HasTwoSigmaWLinks w sent ν) :
    (∃ ch y, IsOpBTarget w sent ν μ ch y) ↔
      RTree.lowestAncOpt t ν
        (RTree.eulerPred t exp ν PUnit.unit) (RTree.eulerSucc t exp ν PUnit.unit) = some μ := by
  have hop := ht.opB_eq_euler_lca (μ := μ) hsent hw_ne hpar hcov hν_not2
  dsimp only at hop
  let exp0 : List α → Unit → Bool :=
    fun u _ => by classical exact decide (u ∈ {u | exp u PUnit.unit = true})
  have hexp_eq : ∀ u, exp u PUnit.unit = exp0 u () := by
    intro u
    classical
    change exp u PUnit.unit = decide (exp u PUnit.unit = true)
    cases exp u PUnit.unit <;> rfl
  have hpred : RTree.eulerPred t exp ν PUnit.unit = RTree.eulerPred t exp0 ν () := by
    rw [RTree.eulerPred_eq_eulerPredAt, RTree.eulerPred_eq_eulerPredAt]
    cases h1 : RTree.eulerPredAt t.eulerTour exp (RTree.entryIdx t ν) PUnit.unit with
    | none =>
      symm; rw [RTree.eulerPredAt_eq_none_iff]
      intro i hi hlt
      rw [← hexp_eq]
      exact (RTree.eulerPredAt_eq_none_iff ..).mp h1 i hi hlt
    | some v =>
      symm; rw [RTree.eulerPredAt_eq_some_iff]
      obtain ⟨i, hi, hlt, hex, hv, hmax⟩ := (RTree.eulerPredAt_eq_some_iff ..).mp h1
      exact ⟨i, hi, hlt, by rwa [← hexp_eq], hv,
        fun j hj hjl hjx => hmax j hj hjl (by rwa [hexp_eq])⟩
  have hsucc : RTree.eulerSucc t exp ν PUnit.unit = RTree.eulerSucc t exp0 ν () := by
    rw [RTree.eulerSucc_eq_eulerSuccAt, RTree.eulerSucc_eq_eulerSuccAt]
    cases h1 : RTree.eulerSuccAt t.eulerTour exp (RTree.exitIdx t ν) PUnit.unit with
    | none =>
      symm; rw [RTree.eulerSuccAt_eq_none_iff]
      intro i hi hlt
      rw [← hexp_eq]
      exact (RTree.eulerSuccAt_eq_none_iff ..).mp h1 i hi hlt
    | some v =>
      symm; rw [RTree.eulerSuccAt_eq_some_iff]
      obtain ⟨i, hi, hlt, hex, hv, hmin⟩ := (RTree.eulerSuccAt_eq_some_iff ..).mp h1
      exact ⟨i, hi, hlt, by rwa [← hexp_eq], hv,
        fun j hj hjl hjx => hmin j hj hjl (by rwa [hexp_eq])⟩
  have h0 : exp0 = fun u _ =>
      @decide (u ∈ {u | exp u PUnit.unit = true}) (Classical.propDecidable _) := by
    funext u _
    dsimp only [exp0]
    congr 1
  rw [hpred, hsucc, h0]
  exact hop

omit [DecidableEq α] in
theorem opB_unique_letter {w ν μ ch : List α} {sent y y' : α}
    (htarget : IsOpBTarget w sent ν μ ch y')
    (huniq : HasUniqueSigmaWLink w sent ν y) : y' = y := by
  obtain ⟨_, _, hch, hch_ν, hch_uniq⟩ := isOpBTarget_iff.mp htarget
  have hch_y : HasSigmaWLink w sent ch y :=
    hasSigmaWLink_of_ancestor (hasUniqueSigmaWLink_iff.mp huniq).1 (isSTChild_iff.mp hch).2.1 hch_ν
  exact ((hasUniqueSigmaWLink_iff.mp hch_uniq).2 y hch_y).symm

/-! ### Leftmost end-position invariance and exact bit-flip updates -/

theorem leftmostEndPos?_append_eq {w s : List α} {x : α} (hs : s ≠ []) (hinf : s <:+: w) :
    leftmostEndPos? (w ++ [x]) s = leftmostEndPos? w s := by
  have hinf' : s <:+: (w ++ [x]) := hinf.trans (List.prefix_append w [x]).isInfix
  obtain ⟨i, hi, hi_occ, hi_min⟩ := leftmostEndPos?_eq_some hs hinf
  obtain ⟨j, hj, hj_occ, hj_min⟩ := leftmostEndPos?_eq_some hs hinf'
  have hi_occ' : OccursEndingAt s (w ++ [x]) i := by
    obtain ⟨hlt, hsuf⟩ := occursEndingAt_iff.mp hi_occ
    refine occursEndingAt_iff.mpr ⟨by simp; omega, ?_⟩
    rw [List.take_append_of_le_length (by omega)]
    exact hsuf
  have hle1 : j ≤ i := hj_min i hi_occ'
  have hle2 : i ≤ j := by
    have hj_lt : j < w.length := by have := hi_occ.lt_length; omega
    obtain ⟨_, hsuf⟩ := occursEndingAt_iff.mp hj_occ
    rw [List.take_append_of_le_length (by omega)] at hsuf
    exact hi_min j (occursEndingAt_iff.mpr ⟨hj_lt, hsuf⟩)
  rw [hi, hj, le_antisymm hle1 hle2]

theorem leftmostEndPos?_append_new_x {w ν : List α} {sent x : α}
    (hsent : sent ∉ w) (hx : x ≠ sent)
    (hpar : IsSTChild (revSent w sent) ν (revSent w sent))
    (hν_not_x : ¬ HasSigmaWLink w sent ν x) :
    leftmostEndPos? (w ++ [x]) (ν.reverse ++ [x]) = some w.length := by
  have hw := hasUniqueSentinel_revSent hsent
  have hν_r : ν <+: revSent w sent := (isSTChild_iff.mp hpar).2.2.1
  have hν_ne_r : ν ≠ revSent w sent := (isSTChild_iff.mp hpar).2.2.2.1
  have hν_wrev : ν <+: w.reverse := by
    obtain ⟨q, hq⟩ := hν_r
    have hq_ne : q ≠ [] := fun heq => hν_ne_r (by simpa [heq] using hq)
    have hdl := congrArg List.dropLast hq
    rw [List.dropLast_append_of_ne_nil hq_ne, revSent_eq, List.dropLast_concat] at hdl
    exact ⟨q.dropLast, hdl⟩
  have hνrev_suf : ν.reverse <:+ w := List.reverse_prefix.mp (by simpa using hν_wrev)
  have hocc_end : OccursEndingAt (ν.reverse ++ [x]) (w ++ [x]) w.length := by
    refine occursEndingAt_iff.mpr ⟨by simp, ?_⟩
    have htake : (w ++ [x]).take (w.length + 1) = w ++ [x] := by
      rw [List.take_of_length_le]; simp
    rw [htake]
    obtain ⟨p, hp⟩ := hνrev_suf
    exact ⟨p, by rw [← hp, List.append_assoc]⟩
  have hnot_w : ¬ (ν.reverse ++ [x]) <:+: w := by
    intro hinf_w
    have hrev_inf : (x :: ν) <:+: w.reverse := by
      have := List.reverse_infix.mpr hinf_w
      simpa using this
    have hrev_r : (x :: ν) <:+: revSent w sent := by
      rw [revSent_eq]; exact hrev_inf.trans (List.prefix_append w.reverse [sent]).isInfix
    exact hν_not_x (hasSigmaWLink_iff.mpr
      ⟨hx, hasWLink_iff.mpr ⟨(isSTChild_iff.mp hpar).1, hrev_r⟩⟩)
  have hinf' : (ν.reverse ++ [x]) <:+: (w ++ [x]) := by
    obtain ⟨p, hp⟩ := (occursEndingAt_iff.mp hocc_end).2
    have htake : (w ++ [x]).take (w.length + 1) = w ++ [x] := by
      rw [List.take_of_length_le]; simp
    rw [htake] at hp
    exact ⟨p, [], by simpa using hp⟩
  obtain ⟨i, hi, hi_occ, hi_min⟩ := leftmostEndPos?_eq_some (by simp) hinf'
  have hle : i ≤ w.length := hi_min w.length hocc_end
  have hge : w.length ≤ i := by
    by_contra hlt
    obtain ⟨_, hsuf⟩ := occursEndingAt_iff.mp hi_occ
    rw [List.take_append_of_le_length (by omega)] at hsuf
    exact hnot_w (hsuf.isInfix.trans (List.take_prefix (i + 1) w).isInfix)
  rw [hi, le_antisymm hle hge]

theorem leftmostEndPos?_injOn_sre (w : List α) :
    Set.InjOn (fun p : List α × α => (leftmostEndPos? w (p.1 ++ [p.2])).getD 0) (sreFinset w) := by
  intro p₁ hp₁ p₂ hp₂ heq
  have h1 := mem_sreFinset_iff.mp hp₁
  have h2 := mem_sreFinset_iff.mp hp₂
  obtain ⟨i₁, hi₁, ho₁, _⟩ :=
    leftmostEndPos?_eq_some (by simp) (isRightExtension_iff.mp (isSRE_iff.mp h1).1).2
  obtain ⟨i₂, hi₂, ho₂, _⟩ :=
    leftmostEndPos?_eq_some (by simp) (isRightExtension_iff.mp (isSRE_iff.mp h2).1).2
  dsimp only at heq
  rw [hi₁, hi₂, Option.getD_some, Option.getD_some] at heq
  exact sre_occursEndingAt_inj h1 h2 ho₁ (heq ▸ ho₂)

theorem leftmostSSS_append_a {w ν : List α} {sent x : α} (hsent : sent ∉ w)
    (hx : x ≠ sent) (hpar : IsSTChild (revSent w sent) ν (revSent w sent))
    (hνx : HasSigmaWLink w sent ν x) :
    sreFinset (w ++ [x]) = sreFinset w ∧ leftmostSSS (w ++ [x]) = leftmostSSS w := by
  have hsres : sreFinset (w ++ [x]) = sreFinset w := by
    ext p; simp only [mem_sreFinset_iff]; exact lem_lefttoright_a hsent hx hpar hνx p
  refine ⟨hsres, ?_⟩
  ext j
  simp only [mem_leftmostSSS_iff, hsres]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp hp)).1).2
    exact ⟨p, hp, (leftmostEndPos?_append_eq (by simp) hinf).symm ▸ rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp hp)).1).2
    exact ⟨p, hp, leftmostEndPos?_append_eq (by simp) hinf ▸ rfl⟩

/-- Exact Finset and bit-flip update when `¬ HasSigmaWLink w sent ν x` and
`HasTwoSigmaWLinks w sent ν` (only `(ν.reverse, x)` is inserted, and `(a.reverse, x)` is erased
if `a? = some a` and `(a.reverse, x) ∈ sreFinset w`). -/
theorem leftmostSSS_append_b_two {w ν : List α} {sent x : α} (hsent : sent ∉ w) (hw_ne : w ≠ [])
    (hx : x ≠ sent) (hpar : IsSTChild (revSent w sent) ν (revSent w sent))
    (hν_not_x : ¬ HasSigmaWLink w sent ν x) (hν2 : HasTwoSigmaWLinks w sent ν) :
    let a? := weinerLowestWLinkAnc (revSent w sent) x
    let S₁ := match a? with | none => sreFinset w | some a => (sreFinset w).erase (a.reverse, x)
    let B₁ := match a? with
      | none => leftmostSSS w
      | some a => if (a.reverse, x) ∈ sreFinset w then
          (leftmostSSS w).erase ((leftmostEndPos? w (a.reverse ++ [x])).getD 0)
        else leftmostSSS w
    sreFinset (w ++ [x]) = insert (ν.reverse, x) S₁ ∧
    (∀ a, a? = some a → (a.reverse, x) ∈ sreFinset w →
      (leftmostEndPos? w (a.reverse ++ [x])).getD 0 ∈ leftmostSSS w) ∧
    w.length ∉ B₁ ∧
    leftmostSSS (w ++ [x]) = insert w.length B₁ := by
  have hw := hasUniqueSentinel_revSent hsent
  have hcomp := lem_lefttoright_complete hsent hw_ne hx hpar hν_not_x
  have hno_uniq : ∀ y, ¬ HasUniqueSigmaWLink w sent ν y := fun y hy => by
    obtain ⟨c₁, c₂, hne, h1, h2⟩ := hasTwoSigmaWLinks_iff.mp hν2
    exact hne (((hasUniqueSigmaWLink_iff.mp hy).2 c₁ h1).trans
      ((hasUniqueSigmaWLink_iff.mp hy).2 c₂ h2).symm)
  have hno_opB : ∀ μ ch y, ¬ IsOpBTarget w sent ν μ ch y := by
    intro μ ch y htarget
    obtain ⟨_, _, hch, hch_ν, huniq⟩ := isOpBTarget_iff.mp htarget
    obtain ⟨c₁, c₂, hne, h1, h2⟩ := hasTwoSigmaWLinks_iff.mp hν2
    have hch1 := hasSigmaWLink_of_ancestor h1 (isSTChild_iff.mp hch).2.1 hch_ν
    have hch2 := hasSigmaWLink_of_ancestor h2 (isSTChild_iff.mp hch).2.1 hch_ν
    exact hne (((hasUniqueSigmaWLink_iff.mp huniq).2 c₁ hch1).trans
      ((hasUniqueSigmaWLink_iff.mp huniq).2 c₂ hch2).symm)
  set a? := weinerLowestWLinkAnc (revSent w sent) x
  have halpha_iff : ∀ u c, (c = x ∧ IsLowestWLinkAncestor (revSent w sent) x u.reverse) ↔
      ∃ a, a? = some a ∧ (u, c) = (a.reverse, x) := by
    intro u c
    constructor
    · rintro ⟨hcx, ha⟩
      subst hcx
      exact ⟨u.reverse, (weinerLowestWLinkAnc_eq_some_iff hw).mpr ha, by simp⟩
    · rintro ⟨a, ha?, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [List.reverse_reverse]
      exact ⟨rfl, weinerRep_lowest_of_some ha?⟩
  let S₁ := match a? with | none => sreFinset w | some a => (sreFinset w).erase (a.reverse, x)
  have hS1_eq : sreFinset (w ++ [x]) = insert (ν.reverse, x) S₁ := by
    ext ⟨u, c⟩
    simp only [mem_sreFinset_iff, hcomp, Finset.mem_insert]
    have h1 : ∀ y, ¬ (u = ν.reverse ∧ HasUniqueSigmaWLink w sent ν y) := fun y h => hno_uniq y h.2
    have h2 : ¬ ∃ ch, IsOpBTarget w sent ν u.reverse ch c := fun ⟨ch, ht⟩ => hno_opB _ ch c ht
    cases ha? : a? with
    | none =>
      have hna : ¬ (c = x ∧ IsLowestWLinkAncestor (revSent w sent) x u.reverse) := by
        rw [halpha_iff]; rintro ⟨a, h, _⟩; rw [ha?] at h; cases h
      simp only [S₁, ha?, mem_sreFinset_iff, h1 c, h2, hna, not_false_eq_true, and_true,
        false_or]
    | some a =>
      have hiffa : (c = x ∧ IsLowestWLinkAncestor (revSent w sent) x u.reverse) ↔
          (u, c) = (a.reverse, x) := by
        rw [halpha_iff]; simp [ha?]
      simp only [S₁, ha?, Finset.mem_erase, mem_sreFinset_iff, h1 c, h2, hiffa, not_false_eq_true,
        and_true, false_or]
      tauto
  let B₁ := match a? with
    | none => leftmostSSS w
    | some a => if (a.reverse, x) ∈ sreFinset w then
        (leftmostSSS w).erase ((leftmostEndPos? w (a.reverse ++ [x])).getD 0)
      else leftmostSSS w
  have hB1_img : B₁ = S₁.image (fun p => (leftmostEndPos? w (p.1 ++ [p.2])).getD 0) := by
    cases ha? : a? with
    | none =>
      ext j; simp only [B₁, S₁, ha?, mem_leftmostSSS_iff, Finset.mem_image]
    | some a =>
      dsimp only [B₁, S₁]
      rw [ha?]
      dsimp only
      by_cases hmem : (a.reverse, x) ∈ sreFinset w
      · simp only [hmem, ↓reduceIte]
        ext j
        simp only [Finset.mem_erase, mem_leftmostSSS_iff, Finset.mem_image]
        constructor
        · rintro ⟨hne, p, hp, rfl⟩
          exact ⟨p, ⟨fun heq => hne (by rw [heq]), hp⟩, rfl⟩
        · rintro ⟨p, ⟨hpne, hp⟩, rfl⟩
          exact ⟨fun heq => hpne (leftmostEndPos?_injOn_sre w hp hmem heq), p, hp, rfl⟩
      · simp only [hmem, ↓reduceIte, Finset.erase_eq_of_notMem hmem]
        ext j; simp only [mem_leftmostSSS_iff, Finset.mem_image]
  have hS1_sub : S₁ ⊆ sreFinset w := by
    cases ha? : a? with
    | none => simp [S₁, ha?]
    | some a => simp [S₁, ha?, Finset.erase_subset]
  have hB1_img' : B₁ = S₁.image (fun p => (leftmostEndPos? (w ++ [x]) (p.1 ++ [p.2])).getD 0) := by
    rw [hB1_img]
    refine Finset.image_congr fun p hp => ?_
    have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp (hS1_sub hp))).1).2
    rw [leftmostEndPos?_append_eq (by simp) hinf]
  have hnot_len : w.length ∉ B₁ := by
    rw [hB1_img]
    intro hm
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hm
    have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp (hS1_sub hp))).1).2
    obtain ⟨i, hi, ho, _⟩ := leftmostEndPos?_eq_some (by simp) hinf
    rw [hi, Option.getD_some] at hpeq
    have := ho.lt_length; omega
  have hpos_x := leftmostEndPos?_append_new_x hsent hx hpar hν_not_x
  refine ⟨hS1_eq, fun a _ hmem => mem_leftmostSSS_iff.mpr ⟨(a.reverse, x), hmem, rfl⟩,
    hnot_len, ?_⟩
  change leftmostSSS (w ++ [x]) = insert w.length B₁
  rw [hB1_img']
  ext j
  simp only [mem_leftmostSSS_iff, hS1_eq, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨p, rfl | hp, rfl⟩
    · left; rw [hpos_x, Option.getD_some]
    · right; exact ⟨p, hp, rfl⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact ⟨(ν.reverse, x), Or.inl rfl, by rw [hpos_x, Option.getD_some]⟩
    · exact ⟨p, Or.inr hp, rfl⟩

/-- Exact Finset and bit-flip update when `¬ HasSigmaWLink w sent ν x` and
`HasUniqueSigmaWLink w sent ν y` (both `(ν.reverse, y)` and `(ν.reverse, x)` are inserted, and
optional `(a.reverse, x)` and `(μ.reverse, y)` are erased via strict `flipBit`s). -/
theorem leftmostSSS_append_b_one {w ν : List α} {sent x y : α} (hsent : sent ∉ w) (hw_ne : w ≠ [])
    (hx : x ≠ sent) (hpar : IsSTChild (revSent w sent) ν (revSent w sent))
    (hν_not_x : ¬ HasSigmaWLink w sent ν x) (huniq : HasUniqueSigmaWLink w sent ν y)
    {μ? : Option (List α)}
    (hμ? : ∀ μ, (∃ ch y', IsOpBTarget w sent ν μ ch y') ↔ μ? = some μ) :
    let a? := weinerLowestWLinkAnc (revSent w sent) x
    let S₁ := a?.elim (sreFinset w) (fun a => (sreFinset w).erase (a.reverse, x))
    let S₂ := μ?.elim S₁ (fun μ => S₁.erase (μ.reverse, y))
    let posY := (leftmostEndPos? w (ν.reverse ++ [y])).getD 0
    let B₁ := a?.elim (leftmostSSS w) (fun a =>
      if (a.reverse, x) ∈ sreFinset w then
        (leftmostSSS w).erase ((leftmostEndPos? w (a.reverse ++ [x])).getD 0)
      else leftmostSSS w)
    let B₂ := μ?.elim B₁ (fun μ =>
      if (μ.reverse, y) ∈ sreFinset w then
        B₁.erase ((leftmostEndPos? w (μ.reverse ++ [y])).getD 0)
      else B₁)
    sreFinset (w ++ [x]) = insert (ν.reverse, x) (insert (ν.reverse, y) S₂) ∧
    (∀ a, a? = some a → (a.reverse, x) ∈ sreFinset w →
      (leftmostEndPos? w (a.reverse ++ [x])).getD 0 ∈ leftmostSSS w) ∧
    (∀ μ, μ? = some μ → (μ.reverse, y) ∈ sreFinset w →
      (leftmostEndPos? w (μ.reverse ++ [y])).getD 0 ∈ B₁) ∧
    posY ∉ B₂ ∧ w.length ∉ insert posY B₂ ∧
    leftmostSSS (w ++ [x]) = insert w.length (insert posY B₂) := by
  have hw := hasUniqueSentinel_revSent hsent
  have hcomp := lem_lefttoright_complete hsent hw_ne hx hpar hν_not_x
  have hclauses := lem_lefttoright_clauses hsent hw_ne hx hpar hν_not_x
  have hyx : y ≠ x := fun heq => hν_not_x (heq ▸ (hasUniqueSigmaWLink_iff.mp huniq).1)
  have hy_inf_w : (ν.reverse ++ [y]) <:+: w := by
    have hwl := (hasSigmaWLink_iff.mp (hasUniqueSigmaWLink_iff.mp huniq).1).2
    have hinf_r : (y :: ν) <:+: revSent w sent := (hasWLink_iff.mp hwl).2
    have hny_sent : sent ∉ (y :: ν) := by
      simp only [List.mem_cons, not_or]
      refine ⟨(hasSigmaWLink_iff.mp (hasUniqueSigmaWLink_iff.mp huniq).1).1.symm, fun hm => ?_⟩
      obtain ⟨q, hq⟩ := (isSTChild_iff.mp hpar).2.2.1
      have hq_ne : q ≠ [] := fun heq => (isSTChild_iff.mp hpar).2.2.2.1 (by simpa [heq] using hq)
      have hdl := congrArg List.dropLast hq
      rw [List.dropLast_append_of_ne_nil hq_ne] at hdl
      exact (hasUniqueSentinel_iff.mp hw).2 (hdl ▸ List.mem_append_left _ hm)
    obtain ⟨l, r', hlr⟩ := hinf_r
    cases r' with
    | nil =>
      exfalso
      rw [List.append_nil] at hlr
      have hgl := congrArg List.getLast? hlr
      rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil y ν),
        (hasUniqueSentinel_iff.mp hw).1] at hgl
      exact hny_sent (List.mem_of_getLast? hgl)
    | cons b r'' =>
      have hdl := congrArg List.dropLast hlr
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b r''), revSent_eq,
        List.dropLast_concat] at hdl
      have hinf_rev : (y :: ν) <:+: w.reverse := ⟨l, (b :: r'').dropLast, hdl⟩
      have h := List.reverse_infix.mpr hinf_rev
      simpa using h
  set a? := weinerLowestWLinkAnc (revSent w sent) x
  have halpha_iff : ∀ u c, (c = x ∧ IsLowestWLinkAncestor (revSent w sent) x u.reverse) ↔
      ∃ a, a? = some a ∧ (u, c) = (a.reverse, x) := by
    intro u c
    constructor
    · rintro ⟨hcx, ha⟩
      subst hcx
      exact ⟨u.reverse, (weinerLowestWLinkAnc_eq_some_iff hw).mpr ha, by simp⟩
    · rintro ⟨a, ha?, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [List.reverse_reverse]
      exact ⟨rfl, weinerRep_lowest_of_some ha?⟩
  have hopB_iff : ∀ u c, (∃ ch, IsOpBTarget w sent ν u.reverse ch c) ↔
      ∃ μ, μ? = some μ ∧ (u, c) = (μ.reverse, y) := by
    intro u c
    constructor
    · rintro ⟨ch, ht⟩
      have hcy : c = y := opB_unique_letter ht huniq
      subst hcy
      exact ⟨u.reverse, (hμ? u.reverse).mp ⟨ch, c, ht⟩, by simp⟩
    · rintro ⟨μ, hμ, heq⟩
      obtain ⟨hu_eq, hc_eq⟩ := Prod.mk.inj heq
      rw [hu_eq, hc_eq, List.reverse_reverse]
      obtain ⟨ch, y', ht⟩ := (hμ? μ).mpr hμ
      have hy' : y' = y := opB_unique_letter ht huniq
      exact ⟨ch, hy' ▸ ht⟩
  let S₁ := a?.elim (sreFinset w) (fun a => (sreFinset w).erase (a.reverse, x))
  let S₂ := μ?.elim S₁ (fun μ => S₁.erase (μ.reverse, y))
  have hS2_eq : sreFinset (w ++ [x]) = insert (ν.reverse, x) (insert (ν.reverse, y) S₂) := by
    ext ⟨u, c⟩
    simp only [mem_sreFinset_iff, hcomp, Finset.mem_insert]
    have huniq_c : (u = ν.reverse ∧ HasUniqueSigmaWLink w sent ν c) ↔ (u, c) = (ν.reverse, y) := by
      constructor
      · rintro ⟨rfl, hc⟩
        exact Prod.ext rfl ((hasUniqueSigmaWLink_iff.mp huniq).2 c
          (hasUniqueSigmaWLink_iff.mp hc).1)
      · intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨rfl, huniq⟩
    rw [huniq_c, halpha_iff, hopB_iff]
    cases ha? : a? <;> cases hμ : μ? <;>
    · simp only [S₂, S₁, ha?, hμ, Option.elim_none, Option.elim_some, Finset.mem_erase,
        mem_sreFinset_iff, Option.some.injEq, reduceCtorEq, false_and, exists_false,
        exists_eq_left', not_false_eq_true, and_true]
      first | done | tauto
  let B₁ := a?.elim (leftmostSSS w) (fun a =>
    if (a.reverse, x) ∈ sreFinset w then
      (leftmostSSS w).erase ((leftmostEndPos? w (a.reverse ++ [x])).getD 0)
    else leftmostSSS w)
  let B₂ := μ?.elim B₁ (fun μ =>
    if (μ.reverse, y) ∈ sreFinset w then
      B₁.erase ((leftmostEndPos? w (μ.reverse ++ [y])).getD 0)
    else B₁)
  have hB1_img : B₁ = S₁.image (fun p => (leftmostEndPos? w (p.1 ++ [p.2])).getD 0) := by
    cases ha? : a? with
    | none =>
      ext j; simp only [B₁, S₁, ha?, Option.elim_none, mem_leftmostSSS_iff, Finset.mem_image]
    | some a =>
      dsimp only [B₁, S₁]; rw [ha?]; simp only [Option.elim_some]
      by_cases hmem : (a.reverse, x) ∈ sreFinset w
      · simp only [hmem, ↓reduceIte]
        ext j; simp only [Finset.mem_erase, mem_leftmostSSS_iff, Finset.mem_image]
        constructor
        · rintro ⟨hne, p, hp, rfl⟩; exact ⟨p, ⟨fun heq => hne (by rw [heq]), hp⟩, rfl⟩
        · rintro ⟨p, ⟨hpne, hp⟩, rfl⟩
          exact ⟨fun heq => hpne (leftmostEndPos?_injOn_sre w hp hmem heq), p, hp, rfl⟩
      · simp only [hmem, ↓reduceIte, Finset.erase_eq_of_notMem hmem]
        ext j; simp only [mem_leftmostSSS_iff, Finset.mem_image]
  have hS1_sub : S₁ ⊆ sreFinset w := by
    cases ha? : a? with
    | none => simp [S₁, ha?]
    | some a => simp [S₁, ha?, Finset.erase_subset]
  have hS2_sub : S₂ ⊆ sreFinset w := by
    cases hμ : μ? with
    | none => simpa [S₂, hμ] using hS1_sub
    | some μ =>
      dsimp only [S₂]; rw [hμ]; simp only [Option.elim_some]
      exact (Finset.erase_subset _ _).trans hS1_sub
  have hμ_in_S1 : ∀ μ : List α, (μ.reverse, y) ∈ sreFinset w → (μ.reverse, y) ∈ S₁ := by
    intro μ hmem
    cases ha? : a? with
    | none => simpa [S₁, ha?] using hmem
    | some a =>
      dsimp only [S₁]; rw [ha?]; simp only [Option.elim_some]
      exact Finset.mem_erase.mpr ⟨fun h => hyx (Prod.mk.inj h).2, hmem⟩
  have hB2_img : B₂ = S₂.image (fun p => (leftmostEndPos? w (p.1 ++ [p.2])).getD 0) := by
    cases hμ : μ? with
    | none => simpa [B₂, S₂, hμ] using hB1_img
    | some μ =>
      dsimp only [B₂, S₂]; rw [hμ]; simp only [Option.elim_some]
      by_cases hmem : (μ.reverse, y) ∈ sreFinset w
      · simp only [hmem, ↓reduceIte, hB1_img]
        ext j; simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, p, hp, rfl⟩; exact ⟨p, ⟨fun heq => hne (by rw [heq]), hp⟩, rfl⟩
        · rintro ⟨p, ⟨hpne, hp⟩, rfl⟩
          exact ⟨fun heq => hpne (leftmostEndPos?_injOn_sre w (hS1_sub hp) hmem heq), p, hp, rfl⟩
      · have hnot_S1 : (μ.reverse, y) ∉ S₁ := fun h => hmem (hS1_sub h)
        simp only [hmem, ↓reduceIte, Finset.erase_eq_of_notMem hnot_S1, hB1_img]
  have hB2_img' : B₂ = S₂.image (fun p => (leftmostEndPos? (w ++ [x]) (p.1 ++ [p.2])).getD 0) := by
    rw [hB2_img]
    refine Finset.image_congr fun p hp => ?_
    have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp (hS2_sub hp))).1).2
    rw [leftmostEndPos?_append_eq (by simp) hinf]
  let posY := (leftmostEndPos? w (ν.reverse ++ [y])).getD 0
  have hposY_eq : posY = (leftmostEndPos? (w ++ [x]) (ν.reverse ++ [y])).getD 0 := by
    dsimp only [posY]; rw [leftmostEndPos?_append_eq (by simp) hy_inf_w]
  have hposY_lt : posY < w.length := by
    obtain ⟨i, hi, ho, _⟩ := leftmostEndPos?_eq_some (by simp) hy_inf_w
    dsimp only [posY]; rw [hi, Option.getD_some]; exact ho.lt_length
  have hposY_not_B2 : posY ∉ B₂ := by
    rw [hB2_img']
    intro hm
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hm
    have hp_wx : p ∈ sreFinset (w ++ [x]) := by
      rw [hS2_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
    have hny_wx : (ν.reverse, y) ∈ sreFinset (w ++ [x]) := by
      rw [hS2_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hp_eq := leftmostEndPos?_injOn_sre (w ++ [x]) hp_wx hny_wx (hpeq.trans hposY_eq)
    exact (hclauses.2.1 y huniq).1 (mem_sreFinset_iff.mp (hp_eq ▸ hS2_sub hp))
  have hlen_not_ins : w.length ∉ insert posY B₂ := by
    simp only [Finset.mem_insert, not_or]
    refine ⟨by omega, ?_⟩
    rw [hB2_img]
    intro hm
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hm
    have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp (hS2_sub hp))).1).2
    obtain ⟨i, hi, ho, _⟩ := leftmostEndPos?_eq_some (by simp) hinf
    rw [hi, Option.getD_some] at hpeq
    have := ho.lt_length; omega
  have hpos_x := leftmostEndPos?_append_new_x hsent hx hpar hν_not_x
  refine ⟨hS2_eq, fun a _ hmem => mem_leftmostSSS_iff.mpr ⟨(a.reverse, x), hmem, rfl⟩,
    fun μ _ hmem => by
      change (leftmostEndPos? w (μ.reverse ++ [y])).getD 0 ∈ B₁
      rw [hB1_img]; exact Finset.mem_image_of_mem _ (hμ_in_S1 μ hmem),
    hposY_not_B2, hlen_not_ins, ?_⟩
  change leftmostSSS (w ++ [x]) = insert w.length (insert posY B₂)
  rw [hB2_img']
  ext j
  simp only [mem_leftmostSSS_iff, hS2_eq, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨p, rfl | rfl | hp, rfl⟩
    · left; rw [hpos_x, Option.getD_some]
    · right; left; exact hposY_eq.symm
    · right; right; exact ⟨p, hp, rfl⟩
  · rintro (rfl | rfl | ⟨p, hp, rfl⟩)
    · exact ⟨(ν.reverse, x), Or.inl rfl, by rw [hpos_x, Option.getD_some]⟩
    · exact ⟨(ν.reverse, y), Or.inr (Or.inl rfl), hposY_eq.symm⟩
    · exact ⟨p, Or.inr (Or.inr hp), rfl⟩

end LeftToRightHelpers

end

end Papers.arxiv_2604_27548
