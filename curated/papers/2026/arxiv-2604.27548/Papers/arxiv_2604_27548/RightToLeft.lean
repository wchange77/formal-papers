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

public import Papers.arxiv_2604_27548.SuffixTree
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Right-to-Left Online SRE and SSS Maintenance (Section 4.1)

This module formalizes Section 4.1 of Köppl and Kucherov, *Smallest suffixient set maintenance in
near-real-time* (`arXiv:2604.27548`, `main.tex` lines 399–485):
the characterization of supermaximal right-extensions (SREs) in Weiner's suffix tree `ST(w)`
(Lemma 6, `lem:SREedges`), the exact incremental update of `S_r(w)` under prepending a character
`w ↦ x :: w` in both the hard and soft W-link cases (Lemma 7, `lem:righttoleft`, plus the first
occurrence `x ∉ w` and base `w = [sent]` cases, completeness, and exact cardinality bounds), and
the maintenance of the canonical rightmost smallest suffixient set (SSS) via end-distance
coordinates in a left-growable bitvector.

## Main definitions

* `Papers.arxiv_2604_27548.rightmostEndDist`: distance from the right end of `w` to the
  rightmost end position of a substring `s` (`w.length - 1 - rightmostEndPos`, matching the
  decrementing end-distance coordinates of `main.tex` line 469).
* `Papers.arxiv_2604_27548.rightmostSSSDists`: the finset of rightmost end-distances of all
  SREs in `S_r(w)`, representing the `1`-bits of the left-growable bitvector (`main.tex` line 477).

## Main results

* `lem_SREedges`: **Lemma 6** (`lem:SREedges`, `main.tex` lines 407–414), characterizing SREs as
  descending edges of explicit nodes in `ST(w)` not shadowed by any hard W-link (with the
  `2 ≤ w.length` requirement for the root `u = []`, plus `lem_SREedges_singleton_counterexample`
  showing why `w = [sent]` is excluded).
* `lem_righttoleft_hard`, `lem_righttoleft_soft`, `lem_righttoleft_not_mem`,
  `lem_righttoleft_singleton`: **Lemma 7** (`lem:righttoleft`, `main.tex` lines 436–466) together
  with exact set equalities for `sreSet (x :: w)` and `sreFinset (x :: w)` in all cases.
* `sreFinset_cons_hard`, `sreFinset_cons_soft`, `chi_cons_bounds`: exact finset updates and
  cardinality change bounds for `χ(x :: w)` (`main.tex` line 466).
* `rightmostEndDist_cons_eq`, `rightmostEndDist_leaf`, `rightmostEndDist_of_isClosestDescendant`,
  `rightmostSSSDists_hard_update`, `rightmostSSSDists_soft_update`: invariance and exact
  bit-flip maintenance of `rightmostSSS` (`main.tex` lines 468–480).
-/

public section

namespace Papers.arxiv_2604_27548

universe u

variable {α : Type u}

/-! ## Helper lemmas on right-maximality, sentinels, and suffix tree nodes -/

private theorem singleton_infix_iff {c : α} {w : List α} : [c] <:+: w ↔ c ∈ w := by
  constructor
  · intro h; exact h.subset List.mem_cons_self
  · intro h; obtain ⟨l, r, rfl⟩ := List.append_of_mem h; exact ⟨l, r, by simp⟩

private theorem isRightMaximal_of_suffix {w u v : List α} (huv : u <:+ v)
    (hv : IsRightMaximal w v) : IsRightMaximal w u := by
  obtain ⟨c₁, c₂, hne, h1, h2⟩ := isRightMaximal_iff.mp hv
  obtain ⟨p, rfl⟩ := huv
  refine isRightMaximal_iff.mpr ⟨c₁, c₂, hne, ?_, ?_⟩
  · have : (u ++ [c₁]) <:+: (p ++ u ++ [c₁]) := by
      rw [List.append_assoc]
      exact (List.suffix_append p (u ++ [c₁])).isInfix
    exact this.trans h1
  · have : (u ++ [c₂]) <:+: (p ++ u ++ [c₂]) := by
      rw [List.append_assoc]
      exact (List.suffix_append p (u ++ [c₂])).isInfix
    exact this.trans h2

private theorem isRightMaximal_of_isSTNode_ne_nil_of_hasDescendingEdge {w u : List α} {sent c : α}
    (hw : HasUniqueSentinel w sent) (hu : u ≠ []) (h : HasDescendingEdge w u c) :
    IsRightMaximal w u := by
  obtain ⟨hu_node, huc⟩ := hasDescendingEdge_iff.mp h
  rcases isSTNode_iff.mp hu_node with rfl | hrm | ⟨_, hsuf⟩
  · exact absurd rfl hu
  · exact hrm
  · exact absurd huc (hw.not_infix_append_of_suffix hu hsuf)

private theorem infix_tail_of_cons_infix_cons {w s : List α} {x c : α}
    (h : (c :: s) <:+: (x :: w)) : s <:+: w := by
  obtain ⟨p, q, hpq⟩ := h
  have hlen : p ++ [c] ≠ [] := by simp
  have h1 : x :: w = (p ++ [c]) ++ (s ++ q) := by
    simpa [List.append_assoc] using hpq.symm
  cases hp : p ++ [c] with
  | nil => exact absurd hp hlen
  | cons hd tl =>
    rw [hp, List.cons_append] at h1
    have htail := (List.cons.inj h1).2
    exact ⟨tl, q, by simpa [List.append_assoc] using htail.symm⟩

private theorem prefix_of_infix_cons_of_not_infix {w s : List α} {x : α}
    (h1 : s <:+: (x :: w)) (h2 : ¬ s <:+: w) : s <+: (x :: w) := by
  obtain ⟨p, q, hpq⟩ := h1
  cases p with
  | nil => exact ⟨q, by simpa using hpq⟩
  | cons hd tl =>
    exfalso
    rw [List.cons_append, List.cons_append] at hpq
    have htail := (List.cons.inj hpq).2
    exact h2 ⟨tl, q, htail⟩

private theorem list_prefix_eq_of_length_eq {a b : List α} (h : a <+: b)
    (hl : a.length = b.length) : a = b := by
  obtain ⟨r, rfl⟩ := h
  rw [List.length_append] at hl
  have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [hr]

private theorem prefix_of_two_prefixes_le {a b c : List α} (ha : a <+: c) (hb : b <+: c)
    (hle : a.length ≤ b.length) : a <+: b := by
  obtain ⟨r₁, hr₁⟩ := ha
  obtain ⟨r₂, hr₂⟩ := hb
  have htake : c.take b.length = b := by rw [← hr₂, List.take_left]
  have htake_a : b.take a.length = a := by
    rw [← htake, List.take_take, Nat.min_eq_left hle, ← hr₁, List.take_left]
  refine ⟨b.drop a.length, ?_⟩
  have h := List.take_append_drop a.length b
  rwa [htake_a] at h

private theorem not_isRightMaximal_cons_of_prefix_gt {w a u : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) (ha : IsLowestWLinkAncestor w x a)
    (hu_pref : u <+: (x :: w)) (hlen : (x :: a).length < u.length) :
    ¬ IsRightMaximal (x :: w) u := by
  intro hrm
  obtain ⟨c₁, c₂, hne, h1, h2⟩ := isRightMaximal_iff.mp hrm
  have hnot_inf : ¬ u <:+: w := by
    intro hinf
    cases u with
    | nil => simp at hlen
    | cons hd tl =>
      have hhd : hd = x := by
        obtain ⟨r, hr⟩ := hu_pref
        rw [List.cons_append] at hr
        exact (List.cons.inj hr).1
      subst hhd
      have htl_pref : tl <+: w := by
        obtain ⟨r, hr⟩ := hu_pref
        rw [List.cons_append] at hr
        exact ⟨r, (List.cons.inj hr).2⟩
      have hpa : tl <+: a := (ha.longest_prefix hw).2 tl htl_pref hinf
      have hle := hpa.length_le
      simp only [List.length_cons] at hlen
      omega
  have h1_pref : (u ++ [c₁]) <+: (x :: w) :=
    prefix_of_infix_cons_of_not_infix h1
      (fun hi => hnot_inf ((List.prefix_append u [c₁]).isInfix.trans hi))
  have h2_pref : (u ++ [c₂]) <+: (x :: w) :=
    prefix_of_infix_cons_of_not_infix h2
      (fun hi => hnot_inf ((List.prefix_append u [c₂]).isInfix.trans hi))
  obtain ⟨r₁, hr₁⟩ := h1_pref
  obtain ⟨r₂, hr₂⟩ := h2_pref
  have heq : u ++ ([c₁] ++ r₁) = u ++ ([c₂] ++ r₂) := by
    rw [← List.append_assoc, ← List.append_assoc, hr₁, hr₂]
  exact hne (List.cons.inj (List.append_cancel_left heq)).1

private theorem eq_gamma_and_y_of_new_rightExt {w a u : List α} {sent x y c : α}
    (hw : HasUniqueSentinel w sent) (ha : IsLowestWLinkAncestor w x a)
    (hy : (a ++ [y]) <+: w) (hrm : IsRightMaximal (x :: w) u)
    (huc_new : (u ++ [c]) <:+: (x :: w)) (huc_not : ¬ (u ++ [c]) <:+: w) :
    u = x :: a ∧ c = y := by
  have huc_pref : (u ++ [c]) <+: (x :: w) := prefix_of_infix_cons_of_not_infix huc_new huc_not
  have hu_pref : u <+: (x :: w) := (List.prefix_append u [c]).trans huc_pref
  have hlen_le : u.length ≤ (x :: a).length := by
    by_contra hgt
    exact not_isRightMaximal_cons_of_prefix_gt hw ha hu_pref (by omega) hrm
  have hga_pref : (x :: a) <+: (x :: w) := by
    obtain ⟨r, hr⟩ := (isLowestWLinkAncestor_iff.mp ha).2.1
    exact ⟨r, by simpa [List.cons_append] using congrArg (List.cons x) hr⟩
  have hga_inf : (x :: a) <:+: w := (hasWLink_iff.mp (isLowestWLinkAncestor_iff.mp ha).2.2.1).2
  have hu_len_eq : u.length = (x :: a).length := by
    by_contra hne
    have hlt : (u ++ [c]).length ≤ (x :: a).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have huc_ga : (u ++ [c]) <+: (x :: a) := prefix_of_two_prefixes_le huc_pref hga_pref hlt
    exact huc_not (huc_ga.isInfix.trans hga_inf)
  have hu_eq : u = x :: a :=
    list_prefix_eq_of_length_eq (prefix_of_two_prefixes_le hu_pref hga_pref hlen_le) hu_len_eq
  subst hu_eq
  have hgay_pref : ((x :: a) ++ [y]) <+: (x :: w) := by
    obtain ⟨r, hr⟩ := hy
    exact ⟨r, by simpa [List.cons_append, List.append_assoc] using congrArg (List.cons x) hr⟩
  obtain ⟨r₁, hr₁⟩ := huc_pref
  obtain ⟨r₂, hr₂⟩ := hgay_pref
  have heq : (x :: a) ++ ([c] ++ r₁) = (x :: a) ++ ([y] ++ r₂) := by
    rw [← List.append_assoc, ← List.append_assoc, hr₁, hr₂]
  exact ⟨rfl, (List.cons.inj (List.append_cancel_left heq)).1⟩

private theorem unique_next_char_of_forced {w s : List α} {z : α}
    (hforced : ∀ i, OccursStartingAt s w i → OccursStartingAt (s ++ [z]) w i)
    {c : α} (hc : (s ++ [c]) <:+: w) : c = z := by
  obtain ⟨i, hi⟩ := exists_occursStartingAt_iff_infix.mpr hc
  obtain ⟨hb, rc, hrc⟩ := occursStartingAt_iff.mp hi
  have his : OccursStartingAt s w i :=
    occursStartingAt_iff.mpr
      ⟨by simp only [List.length_append, List.length_singleton] at hb; omega,
        (List.prefix_append s [c]).trans ⟨rc, hrc⟩⟩
  obtain ⟨_, rz, hrz⟩ := occursStartingAt_iff.mp (hforced i his)
  have heq : s ++ ([c] ++ rc) = s ++ ([z] ++ rz) := by
    rw [← List.append_assoc, ← List.append_assoc, hrc, hrz]
  exact (List.cons.inj (List.append_cancel_left heq)).1

/-! ## Lemma 6 (`lem:SREedges`, `main.tex` lines 407–414) -/

/-- **Lemma 6** (`lem:SREedges`, `main.tex` lines 407–414):
For a string `w` of length `≥ 2` ending with a unique sentinel `sent` and a pair `(u, x)`,
`(u, x)` is a supermaximal right-extension iff (i) `u` is an explicit node of `ST(w)`,
(ii) `u` has a descending `x`-edge, and (iii) no hard W-link target `z :: u` of `u` has a
descending `x`-edge. -/
theorem lem_SREedges {w u : List α} {sent x : α} (hw : HasUniqueSentinel w sent)
    (hlen : 2 ≤ w.length) :
    IsSRE w (u, x) ↔
      IsSTNode w u ∧ HasDescendingEdge w u x ∧
      ∀ z : α, HasHardWLink w u z → ¬ HasDescendingEdge w (z :: u) x := by
  constructor
  · intro hsre
    obtain ⟨hrext, hno⟩ := isSRE_iff.mp hsre
    obtain ⟨hrm, hux⟩ := isRightExtension_iff.mp hrext
    have hu_node : IsSTNode w u := isSTNode_of_isRightMaximal hrm
    refine ⟨hu_node, hasDescendingEdge_iff.mpr ⟨hu_node, hux⟩, fun z _ hdesc => ?_⟩
    have hzu_rm : IsRightMaximal w (z :: u) :=
      isRightMaximal_of_isSTNode_ne_nil_of_hasDescendingEdge hw (List.cons_ne_nil z u) hdesc
    exact hno z (isRightExtension_iff.mpr ⟨hzu_rm, (hasDescendingEdge_iff.mp hdesc).2⟩)
  · rintro ⟨hu_node, hdesc, hno⟩
    have hu_rm : IsRightMaximal w u := hdesc.isRightMaximal hw hlen
    have hrext : IsRightExtension w (u, x) :=
      isRightExtension_iff.mpr ⟨hu_rm, (hasDescendingEdge_iff.mp hdesc).2⟩
    refine isSRE_iff.mpr ⟨hrext, fun z hz_rext => ?_⟩
    obtain ⟨hzu_rm, hzux⟩ := isRightExtension_iff.mp hz_rext
    have hzu_node : IsSTNode w (z :: u) := isSTNode_of_isRightMaximal hzu_rm
    exact hno z (hasHardWLink_iff.mpr ⟨hu_node, hzu_node⟩)
      (hasDescendingEdge_iff.mpr ⟨hzu_node, hzux⟩)

/-- For nonempty `u ≠ []`, Lemma 6 holds without requiring `2 ≤ w.length`. -/
theorem lem_SREedges_ne_nil {w u : List α} {sent x : α} (hw : HasUniqueSentinel w sent)
    (hu : u ≠ []) :
    IsSRE w (u, x) ↔
      IsSTNode w u ∧ HasDescendingEdge w u x ∧
      ∀ z : α, HasHardWLink w u z → ¬ HasDescendingEdge w (z :: u) x := by
  constructor
  · intro hsre
    obtain ⟨hrext, hno⟩ := isSRE_iff.mp hsre
    obtain ⟨hrm, hux⟩ := isRightExtension_iff.mp hrext
    have hu_node : IsSTNode w u := isSTNode_of_isRightMaximal hrm
    refine ⟨hu_node, hasDescendingEdge_iff.mpr ⟨hu_node, hux⟩, fun z _ hdesc => ?_⟩
    have hzu_rm : IsRightMaximal w (z :: u) :=
      isRightMaximal_of_isSTNode_ne_nil_of_hasDescendingEdge hw (List.cons_ne_nil z u) hdesc
    exact hno z (isRightExtension_iff.mpr ⟨hzu_rm, (hasDescendingEdge_iff.mp hdesc).2⟩)
  · rintro ⟨hu_node, hdesc, hno⟩
    have hu_rm : IsRightMaximal w u :=
      isRightMaximal_of_isSTNode_ne_nil_of_hasDescendingEdge hw hu hdesc
    have hrext : IsRightExtension w (u, x) :=
      isRightExtension_iff.mpr ⟨hu_rm, (hasDescendingEdge_iff.mp hdesc).2⟩
    refine isSRE_iff.mpr ⟨hrext, fun z hz_rext => ?_⟩
    obtain ⟨hzu_rm, hzux⟩ := isRightExtension_iff.mp hz_rext
    have hzu_node : IsSTNode w (z :: u) := isSTNode_of_isRightMaximal hzu_rm
    exact hno z (hasHardWLink_iff.mpr ⟨hu_node, hzu_node⟩)
      (hasDescendingEdge_iff.mpr ⟨hzu_node, hzux⟩)

/-- Counterexample showing why `2 ≤ w.length` is needed in Lemma 6 at the root `u = []`:
when `w = [sent]` has length 1, the root `[]` satisfies conditions (i)–(iii) for `([], sent)`
yet `([], sent)` is not an SRE because `[]` is not right-maximal in `[sent]`. -/
theorem lem_SREedges_singleton_counterexample (sent : α) :
    HasUniqueSentinel [sent] sent ∧
    IsSTNode [sent] [] ∧
    HasDescendingEdge [sent] [] sent ∧
    (∀ z : α, HasHardWLink [sent] [] z → ¬ HasDescendingEdge [sent] [z] sent) ∧
    ¬ IsSRE [sent] ([], sent) := by
  have hw : HasUniqueSentinel [sent] sent :=
    hasUniqueSentinel_iff.mpr ⟨rfl, by simp⟩
  refine ⟨hw, isSTNode_nil [sent],
    hasDescendingEdge_iff.mpr ⟨isSTNode_nil [sent], List.infix_refl [sent]⟩, ?_, ?_⟩
  · intro z _ hdesc
    have hinf := (hasDescendingEdge_iff.mp hdesc).2
    have hlen := hinf.length_le
    simp at hlen
  · intro hsre
    obtain ⟨c₁, c₂, hne, h1, h2⟩ := isRightMaximal_iff.mp (isRightExtension_iff.mp
      (isSRE_iff.mp hsre).1).1
    have hc1 : c₁ = sent := by simpa using h1
    have hc2 : c₂ = sent := by simpa using h2
    exact hne (hc1.trans hc2.symm)

/-! ## Lemma 7 (`lem:righttoleft`, `main.tex` lines 436–466) and completeness -/

/-- The prefix `a` of `w` with `IsLowestWLinkAncestor w x a` has a unique next character `y` in `w`
such that `a ++ [y] <+: w`. -/
theorem exists_next_char_of_isLowestWLinkAncestor {w a : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) (ha : IsLowestWLinkAncestor w x a) :
    ∃ y : α, (a ++ [y]) <+: w := by
  have haw : a <+: w := (isLowestWLinkAncestor_iff.mp ha).2.1
  have hane : a ≠ w :=
    (lem_SREreversed_i hw (isLowestWLinkAncestor_iff.mp ha).1).mp
      ⟨x, (isLowestWLinkAncestor_iff.mp ha).2.2.1⟩
  obtain ⟨r, hr⟩ := haw
  cases r with
  | nil => exact absurd (by simpa using hr) hane
  | cons y r' => exact ⟨y, r', by simpa [List.append_assoc] using hr⟩

/-- **Lemma 7(a) + exact completeness** (`lem:righttoleft`, `main.tex` lines 438–439):
When `W_x(a)` is hard (`γ = x :: a` is already an explicit node of `ST(w)`), prepending `x` to `w`
inserts the single new SRE `(x :: a, y)` and deletes `(a, y)` (if it was an SRE in `w`), leaving
all other SREs unchanged. -/
theorem lem_righttoleft_hard {w a : List α} {sent x y : α} (hw : HasUniqueSentinel w sent)
    (hlen : 2 ≤ w.length) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a)
    (hy : (a ++ [y]) <+: w) (hhard : HasHardWLink w a x) :
    ¬ IsSRE w (x :: a, y) ∧
    IsSRE (x :: w) (x :: a, y) ∧
    ¬ IsSRE (x :: w) (a, y) ∧
    ∀ p : List α × α,
      IsSRE (x :: w) p ↔ p = (x :: a, y) ∨ (IsSRE w p ∧ p ≠ (a, y)) := by
  have hga_not_y : ¬ ((x :: a) ++ [y]) <:+: w := ha.not_infix_next hw hy
  have hgay_pref : ((x :: a) ++ [y]) <+: (x :: w) := by
    obtain ⟨r, hr⟩ := hy
    exact ⟨r, by simpa [List.cons_append, List.append_assoc] using congrArg (List.cons x) hr⟩
  have hga_node : IsSTNode w (x :: a) := (hasHardWLink_iff.mp hhard).2
  have hga_rm_w : IsRightMaximal w (x :: a) := by
    rcases isSTNode_iff.mp hga_node with hnil | hrm | ⟨_, hsuf⟩
    · cases hnil
    · exact hrm
    · exfalso
      have ha_suf : a <:+ w := (List.suffix_cons x a).trans hsuf
      by_cases ha_nil : a = []
      · subst ha_nil
        obtain ⟨p, hp⟩ := hsuf
        have h1 : (p ++ [x]).getLast? = some x := by simp
        rw [hp, (hasUniqueSentinel_iff.mp hw).1] at h1
        exact hx (Option.some.inj h1).symm
      · exact hw.not_infix_append_of_suffix ha_nil ha_suf hy.isInfix
  have hrm_iff : ∀ u, IsRightMaximal (x :: w) u ↔ IsRightMaximal w u := by
    intro u
    rw [weiner_step_isRightMaximal_iff hw hx ha]
    constructor
    · rintro (h | rfl)
      · exact h
      · exact hga_rm_w
    · exact Or.inl
  have hga_rm_xw : IsRightMaximal (x :: w) (x :: a) := (hrm_iff (x :: a)).mpr hga_rm_w
  have ha_rm_w : IsRightMaximal w a :=
    (hasDescendingEdge_iff.mpr ⟨(isLowestWLinkAncestor_iff.mp ha).1, hy.isInfix⟩).isRightMaximal
      hw hlen
  have hnot_old : ¬ IsSRE w (x :: a, y) := fun hsre =>
    hga_not_y (isRightExtension_iff.mp (isSRE_iff.mp hsre).1).2
  have hnew : IsSRE (x :: w) (x :: a, y) := by
    refine isSRE_iff.mpr
      ⟨isRightExtension_iff.mpr ⟨hga_rm_xw, hgay_pref.isInfix⟩, fun c hcext => ?_⟩
    exact hga_not_y (infix_tail_of_cons_infix_cons (isRightExtension_iff.mp hcext).2)
  have hdel : ¬ IsSRE (x :: w) (a, y) := fun hsre =>
    (isSRE_iff.mp hsre).2 x (isRightExtension_iff.mpr ⟨hga_rm_xw, hgay_pref.isInfix⟩)
  refine ⟨hnot_old, hnew, hdel, fun ⟨u, c⟩ => ?_⟩
  constructor
  · intro hsre
    by_cases huc_w : (u ++ [c]) <:+: w
    · right
      have hne_ay : (u, c) ≠ (a, y) := fun heq => hdel (heq ▸ hsre)
      refine ⟨?_, hne_ay⟩
      have hu_rm_w : IsRightMaximal w u :=
        (hrm_iff u).mp (isRightExtension_iff.mp (isSRE_iff.mp hsre).1).1
      refine isSRE_iff.mpr ⟨isRightExtension_iff.mpr ⟨hu_rm_w, huc_w⟩, fun z hz => ?_⟩
      obtain ⟨hz_rm, hz_inf⟩ := isRightExtension_iff.mp hz
      exact (isSRE_iff.mp hsre).2 z
        (isRightExtension_iff.mpr
          ⟨(hrm_iff _).mpr hz_rm, hz_inf.trans (List.suffix_cons x w).isInfix⟩)
    · left
      obtain ⟨rfl, rfl⟩ := eq_gamma_and_y_of_new_rightExt hw ha hy
        (isRightExtension_iff.mp (isSRE_iff.mp hsre).1).1
        (isRightExtension_iff.mp (isSRE_iff.mp hsre).1).2 huc_w
      rfl
  · rintro (h | ⟨hsre_w, hne_ay⟩)
    · rwa [h]
    · obtain ⟨hrext_w, _⟩ := isSRE_iff.mp hsre_w
      obtain ⟨hu_rm_w, huc_w⟩ := isRightExtension_iff.mp hrext_w
      have hrext_xw : IsRightExtension (x :: w) (u, c) :=
        isRightExtension_iff.mpr ⟨(hrm_iff u).mpr hu_rm_w,
          huc_w.trans (List.suffix_cons x w).isInfix⟩
      refine isSRE_iff_no_proper_suffix_rext.mpr ⟨hrext_xw, fun v huv hne hv_ext => ?_⟩
      obtain ⟨hv_rm_xw, hvc_xw⟩ := isRightExtension_iff.mp hv_ext
      by_cases hvc_w : (v ++ [c]) <:+: w
      · exact (isSRE_iff_no_proper_suffix_rext.mp hsre_w).2 v huv hne
          (isRightExtension_iff.mpr ⟨(hrm_iff v).mp hv_rm_xw, hvc_w⟩)
      · obtain ⟨rfl, rfl⟩ := eq_gamma_and_y_of_new_rightExt hw ha hy hv_rm_xw hvc_xw hvc_w
        have hua : u <:+ a := by
          obtain ⟨p, hp⟩ := huv
          cases p with
          | nil => exact absurd (by simpa using hp.symm) hne
          | cons hd tl =>
            rw [List.cons_append] at hp
            exact ⟨tl, (List.cons.inj hp).2⟩
        have hu_eq_a : u = a := by
          by_contra hu_ne_a
          exact (isSRE_iff_no_proper_suffix_rext.mp hsre_w).2 a hua (Ne.symm hu_ne_a)
            (isRightExtension_iff.mpr ⟨ha_rm_w, hy.isInfix⟩)
        exact hne_ay (by rw [hu_eq_a])

/-- **Lemma 7(b) + exact completeness** (`lem:righttoleft`, `main.tex` lines 440–441):
When `W_x(a)` is soft (`γ = x :: a` is a newly created explicit split node in `ST(x :: w)`), there
is a unique character `z ≠ y` following every occurrence of `x :: a` in `w`. Prepending `x` to `w`
inserts the two new SREs `(x :: a, y)` and `(x :: a, z)` and deletes `(a, y)` and `(a, z)` (if they
were SREs in `w`), leaving all other SREs unchanged. -/
theorem lem_righttoleft_soft {w a : List α} {sent x y : α} (hw : HasUniqueSentinel w sent)
    (hlen : 2 ≤ w.length) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a)
    (hy : (a ++ [y]) <+: w) (hsoft : HasSoftWLink w a x) :
    ∃ z : α, z ≠ y ∧ ((x :: a) ++ [z]) <:+: w ∧
      (∀ c : α, ((x :: a) ++ [c]) <:+: w → c = z) ∧
      ¬ IsSRE w (x :: a, y) ∧ ¬ IsSRE w (x :: a, z) ∧
      IsSRE (x :: w) (x :: a, y) ∧ IsSRE (x :: w) (x :: a, z) ∧
      ¬ IsSRE (x :: w) (a, y) ∧ ¬ IsSRE (x :: w) (a, z) ∧
      ∀ p : List α × α,
        IsSRE (x :: w) p ↔
          p = (x :: a, y) ∨ p = (x :: a, z) ∨ (IsSRE w p ∧ p ≠ (a, y) ∧ p ≠ (a, z)) := by
  have hga_inf : (x :: a) <:+: w := (hasWLink_iff.mp (hasSoftWLink_iff.mp hsoft).1).2
  have hga_not_node : ¬ IsSTNode w (x :: a) := (hasSoftWLink_iff.mp hsoft).2
  have hga_not_rm : ¬ IsRightMaximal w (x :: a) := fun hrm =>
    hga_not_node (isSTNode_of_isRightMaximal hrm)
  obtain ⟨z, hgaz_inf, hforced⟩ := exists_forced_next_of_not_isSTNode hga_inf hga_not_node
  have hz_uniq : ∀ c : α, ((x :: a) ++ [c]) <:+: w → c = z :=
    fun c hc => unique_next_char_of_forced hforced hc
  have hga_not_y : ¬ ((x :: a) ++ [y]) <:+: w := ha.not_infix_next hw hy
  have hzy : z ≠ y := fun heq => hga_not_y (heq ▸ hgaz_inf)
  have hgay_pref : ((x :: a) ++ [y]) <+: (x :: w) := by
    obtain ⟨r, hr⟩ := hy
    exact ⟨r, by simpa [List.cons_append, List.append_assoc] using congrArg (List.cons x) hr⟩
  have hga_rm_xw : IsRightMaximal (x :: w) (x :: a) :=
    (weiner_step_isRightMaximal_iff hw hx ha).mpr (Or.inr rfl)
  have ha_rm_w : IsRightMaximal w a :=
    (hasDescendingEdge_iff.mpr ⟨(isLowestWLinkAncestor_iff.mp ha).1, hy.isInfix⟩).isRightMaximal
      hw hlen
  have haz_inf : (a ++ [z]) <:+: w := by
    have : (a ++ [z]) <:+: ((x :: a) ++ [z]) := by
      simpa [List.cons_append] using (List.suffix_cons x (a ++ [z])).isInfix
    exact this.trans hgaz_inf
  have hnot_old_y : ¬ IsSRE w (x :: a, y) := fun hsre =>
    hga_not_rm (isRightExtension_iff.mp (isSRE_iff.mp hsre).1).1
  have hnot_old_z : ¬ IsSRE w (x :: a, z) := fun hsre =>
    hga_not_rm (isRightExtension_iff.mp (isSRE_iff.mp hsre).1).1
  have hno_ga_super_rm : ∀ v, (x :: a) <:+ v → v ≠ x :: a → ¬ IsRightMaximal (x :: w) v := by
    intro v hv hne hv_rm
    rcases (weiner_step_isRightMaximal_iff hw hx ha).mp hv_rm with hv_rm_w | rfl
    · exact hga_not_rm (isRightMaximal_of_suffix hv hv_rm_w)
    · exact hne rfl
  have hnew_y : IsSRE (x :: w) (x :: a, y) := by
    refine isSRE_iff_no_proper_suffix_rext.mpr
      ⟨isRightExtension_iff.mpr ⟨hga_rm_xw, hgay_pref.isInfix⟩, fun v hv hne hv_ext => ?_⟩
    exact hno_ga_super_rm v hv hne (isRightExtension_iff.mp hv_ext).1
  have hnew_z : IsSRE (x :: w) (x :: a, z) := by
    refine isSRE_iff_no_proper_suffix_rext.mpr
      ⟨isRightExtension_iff.mpr ⟨hga_rm_xw, hgaz_inf.trans (List.suffix_cons x w).isInfix⟩,
        fun v hv hne hv_ext => ?_⟩
    exact hno_ga_super_rm v hv hne (isRightExtension_iff.mp hv_ext).1
  have hdel_y : ¬ IsSRE (x :: w) (a, y) := fun hsre =>
    (isSRE_iff.mp hsre).2 x (isRightExtension_iff.mpr ⟨hga_rm_xw, hgay_pref.isInfix⟩)
  have hdel_z : ¬ IsSRE (x :: w) (a, z) := fun hsre =>
    (isSRE_iff.mp hsre).2 x
      (isRightExtension_iff.mpr ⟨hga_rm_xw, hgaz_inf.trans (List.suffix_cons x w).isInfix⟩)
  refine ⟨z, hzy, hgaz_inf, hz_uniq, hnot_old_y, hnot_old_z, hnew_y, hnew_z, hdel_y, hdel_z,
    fun ⟨u, c⟩ => ?_⟩
  constructor
  · intro hsre
    obtain ⟨hrext, _⟩ := isSRE_iff.mp hsre
    obtain ⟨hu_rm_xw, huc_xw⟩ := isRightExtension_iff.mp hrext
    by_cases hu_ga : u = x :: a
    · subst hu_ga
      by_cases huc_w : ((x :: a) ++ [c]) <:+: w
      · right; left
        rw [hz_uniq c huc_w]
      · left
        obtain ⟨_, rfl⟩ := eq_gamma_and_y_of_new_rightExt hw ha hy hu_rm_xw huc_xw huc_w
        rfl
    · have hu_rm_w : IsRightMaximal w u :=
        ((weiner_step_isRightMaximal_iff hw hx ha).mp hu_rm_xw).resolve_right hu_ga
      by_cases huc_w : (u ++ [c]) <:+: w
      · right; right
        have hne_ay : (u, c) ≠ (a, y) := fun heq => hdel_y (heq ▸ hsre)
        have hne_az : (u, c) ≠ (a, z) := fun heq => hdel_z (heq ▸ hsre)
        refine ⟨?_, hne_ay, hne_az⟩
        refine isSRE_iff.mpr ⟨isRightExtension_iff.mpr ⟨hu_rm_w, huc_w⟩, fun t ht => ?_⟩
        obtain ⟨ht_rm, ht_inf⟩ := isRightExtension_iff.mp ht
        exact (isSRE_iff.mp hsre).2 t
          (isRightExtension_iff.mpr
            ⟨(weiner_step_isRightMaximal_iff hw hx ha).mpr (Or.inl ht_rm),
              ht_inf.trans (List.suffix_cons x w).isInfix⟩)
      · exfalso
        obtain ⟨rfl, _⟩ := eq_gamma_and_y_of_new_rightExt hw ha hy hu_rm_xw huc_xw huc_w
        exact hu_ga rfl
  · rintro (h | h | ⟨hsre_w, hne_ay, hne_az⟩)
    · rwa [h]
    · rwa [h]
    · obtain ⟨hrext_w, _⟩ := isSRE_iff.mp hsre_w
      obtain ⟨hu_rm_w, huc_w⟩ := isRightExtension_iff.mp hrext_w
      have hrext_xw : IsRightExtension (x :: w) (u, c) :=
        isRightExtension_iff.mpr
          ⟨(weiner_step_isRightMaximal_iff hw hx ha).mpr (Or.inl hu_rm_w),
            huc_w.trans (List.suffix_cons x w).isInfix⟩
      refine isSRE_iff_no_proper_suffix_rext.mpr ⟨hrext_xw, fun v huv hne hv_ext => ?_⟩
      obtain ⟨hv_rm_xw, hvc_xw⟩ := isRightExtension_iff.mp hv_ext
      by_cases hv_ga : v = x :: a
      · subst hv_ga
        have hua : u <:+ a := by
          obtain ⟨p, hp⟩ := huv
          cases p with
          | nil => exact absurd (by simpa using hp.symm) hne
          | cons hd tl =>
            rw [List.cons_append] at hp
            exact ⟨tl, (List.cons.inj hp).2⟩
        by_cases hc_w : ((x :: a) ++ [c]) <:+: w
        · have hcz : c = z := hz_uniq c hc_w
          subst hcz
          have hu_eq_a : u = a := by
            by_contra hu_ne_a
            exact (isSRE_iff_no_proper_suffix_rext.mp hsre_w).2 a hua (Ne.symm hu_ne_a)
              (isRightExtension_iff.mpr ⟨ha_rm_w, haz_inf⟩)
          exact hne_az (by rw [hu_eq_a])
        · obtain ⟨_, rfl⟩ := eq_gamma_and_y_of_new_rightExt hw ha hy hv_rm_xw hvc_xw hc_w
          have hu_eq_a : u = a := by
            by_contra hu_ne_a
            exact (isSRE_iff_no_proper_suffix_rext.mp hsre_w).2 a hua (Ne.symm hu_ne_a)
              (isRightExtension_iff.mpr ⟨ha_rm_w, hy.isInfix⟩)
          exact hne_ay (by rw [hu_eq_a])
      · have hv_rm_w : IsRightMaximal w v :=
          ((weiner_step_isRightMaximal_iff hw hx ha).mp hv_rm_xw).resolve_right hv_ga
        by_cases hvc_w : (v ++ [c]) <:+: w
        · exact (isSRE_iff_no_proper_suffix_rext.mp hsre_w).2 v huv hne
            (isRightExtension_iff.mpr ⟨hv_rm_w, hvc_w⟩)
        · obtain ⟨rfl, _⟩ := eq_gamma_and_y_of_new_rightExt hw ha hy hv_rm_xw hvc_xw hvc_w
          exact hv_ga rfl

/-- First-occurrence right-to-left update: when `2 ≤ w.length` and `x ∉ w` (`x ≠ sent`),
prepending `x` to `w` adds the single new SRE `([], x)` and deletes nothing. -/
theorem lem_righttoleft_not_mem {w : List α} {sent x : α} (hw : HasUniqueSentinel w sent)
    (hlen : 2 ≤ w.length) (hx : x ≠ sent) (hnot : x ∉ w) :
    ¬ IsSRE w ([], x) ∧
    IsSRE (x :: w) ([], x) ∧
    ∀ p : List α × α, IsSRE (x :: w) p ↔ p = ([], x) ∨ IsSRE w p := by
  have hxw : HasUniqueSentinel (x :: w) sent := hw.cons hx
  have hrm_iff : ∀ u, IsRightMaximal (x :: w) u ↔ IsRightMaximal w u := by
    intro u
    by_cases hu : u = []
    · subst hu
      exact ⟨fun _ => hw.isRightMaximal_nil hlen,
        fun _ => hxw.isRightMaximal_nil (by simp; omega)⟩
    · exact isRightMaximal_cons_of_not_mem hnot hu
  have hnot_old : ¬ IsSRE w ([], x) := fun hsre =>
    hnot (singleton_infix_iff.mp (by simpa using (isRightExtension_iff.mp (isSRE_iff.mp hsre).1).2))
  have hnew : IsSRE (x :: w) ([], x) := by
    refine isSRE_iff.mpr ⟨isRightExtension_iff.mpr
      ⟨hxw.isRightMaximal_nil (by simp; omega),
        by simpa using singleton_infix_iff.mpr List.mem_cons_self⟩, fun z hz => ?_⟩
    have hinf : [z, x] <:+: (x :: w) := (isRightExtension_iff.mp hz).2
    have hx_w : [x] <:+: w := infix_tail_of_cons_infix_cons hinf
    exact hnot (singleton_infix_iff.mp hx_w)
  refine ⟨hnot_old, hnew, fun ⟨u, c⟩ => ?_⟩
  constructor
  · intro hsre
    obtain ⟨hrext, hno⟩ := isSRE_iff.mp hsre
    obtain ⟨hu_rm_xw, huc_xw⟩ := isRightExtension_iff.mp hrext
    have hu_rm_w : IsRightMaximal w u := (hrm_iff u).mp hu_rm_xw
    by_cases huc_w : (u ++ [c]) <:+: w
    · right
      refine isSRE_iff.mpr ⟨isRightExtension_iff.mpr ⟨hu_rm_w, huc_w⟩, fun z hz => ?_⟩
      obtain ⟨hz_rm, hz_inf⟩ := isRightExtension_iff.mp hz
      exact hno z (isRightExtension_iff.mpr
        ⟨(hrm_iff _).mpr hz_rm, hz_inf.trans (List.suffix_cons x w).isInfix⟩)
    · left
      have huc_pref : (u ++ [c]) <+: (x :: w) := prefix_of_infix_cons_of_not_infix huc_xw huc_w
      cases u with
      | nil =>
        obtain ⟨r, hr⟩ := huc_pref
        simp only [List.nil_append, List.cons_append] at hr
        exact Prod.ext rfl (List.cons.inj hr).1
      | cons hd tl =>
        exfalso
        obtain ⟨r, hr⟩ := huc_pref
        simp only [List.cons_append] at hr
        have hhd : hd = x := (List.cons.inj hr).1
        subst hhd
        exact hnot (hu_rm_w.isInfix.subset List.mem_cons_self)
  · rintro (h | hsre_w)
    · rwa [h]
    · obtain ⟨hrext_w, hno_w⟩ := isSRE_iff.mp hsre_w
      obtain ⟨hu_rm_w, huc_w⟩ := isRightExtension_iff.mp hrext_w
      refine isSRE_iff.mpr ⟨isRightExtension_iff.mpr
        ⟨(hrm_iff u).mpr hu_rm_w, huc_w.trans (List.suffix_cons x w).isInfix⟩, fun z hz => ?_⟩
      obtain ⟨hz_rm_xw, hz_inf_xw⟩ := isRightExtension_iff.mp hz
      have hz_rm_w : IsRightMaximal w (z :: u) := (hrm_iff (z :: u)).mp hz_rm_xw
      have hzu_not_x : z ≠ x := fun heq => hnot (hz_rm_w.isInfix.subset (by simp [heq]))
      have hz_inf_w : ((z :: u) ++ [c]) <:+: w := by
        by_contra hnot_w
        have hpref := prefix_of_infix_cons_of_not_infix hz_inf_xw hnot_w
        obtain ⟨r, hr⟩ := hpref
        simp only [List.cons_append] at hr
        exact hzu_not_x (List.cons.inj hr).1
      exact hno_w z (isRightExtension_iff.mpr ⟨hz_rm_w, hz_inf_w⟩)

private theorem not_isRightMaximal_pair_of_ne_nil {x sent : α} {u : List α} (hu : u ≠ []) :
    ¬ IsRightMaximal [x, sent] u := by
  intro hrm
  obtain ⟨c₁, c₂, hne, h1, h2⟩ := isRightMaximal_iff.mp hrm
  have hlen1 := h1.length_le
  have hlen2 := h2.length_le
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen1 hlen2
  have hpos := List.length_pos_of_ne_nil hu
  have hulen : u.length = 1 := by omega
  obtain ⟨l₁, r₁, hr₁⟩ := h1
  obtain ⟨l₂, r₂, hr₂⟩ := h2
  have hl1 : l₁ = [] ∧ r₁ = [] := by
    have := congrArg List.length hr₁
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
  have hl2 : l₂ = [] ∧ r₂ = [] := by
    have := congrArg List.length hr₂
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
  rw [hl1.1, hl1.2, List.nil_append, List.append_nil] at hr₁
  rw [hl2.1, hl2.2, List.nil_append, List.append_nil] at hr₂
  exact hne (List.cons.inj (List.append_cancel_left (hr₁.trans hr₂.symm))).1

/-- Base step starting from the terminal sentinel `[sent]`: prepending `x ≠ sent` produces the
two-element SRE set `{([], x), ([], sent)}` (from `∅`). -/
theorem lem_righttoleft_singleton {sent x : α} (hx : x ≠ sent) :
    (∀ p, ¬ IsSRE [sent] p) ∧
    ∀ p, IsSRE [x, sent] p ↔ p = ([], x) ∨ p = ([], sent) := by
  have h1 : ∀ p, ¬ IsSRE [sent] p := by
    intro ⟨u, c⟩ hsre
    obtain ⟨c₁, c₂, hne, h1, h2⟩ := isRightMaximal_iff.mp (isRightExtension_iff.mp
      (isSRE_iff.mp hsre).1).1
    have hu_nil : u = [] := by
      have := h1.length_le
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hu_nil
    have hc1 : c₁ = sent := by simpa using h1
    have hc2 : c₂ = sent := by simpa using h2
    exact hne (hc1.trans hc2.symm)
  refine ⟨h1, fun ⟨u, c⟩ => ?_⟩
  have hrm_nil : IsRightMaximal [x, sent] [] := by
    refine isRightMaximal_iff.mpr ⟨x, sent, hx, ?_, ?_⟩
    · simpa using singleton_infix_iff.mpr (by simp : x ∈ [x, sent])
    · simpa using singleton_infix_iff.mpr (by simp : sent ∈ [x, sent])
  constructor
  · intro hsre
    obtain ⟨hrm, huc⟩ := isRightExtension_iff.mp (isSRE_iff.mp hsre).1
    have hu_nil : u = [] := by
      by_contra hu_ne
      exact not_isRightMaximal_pair_of_ne_nil hu_ne hrm
    subst hu_nil
    have hcmem : c ∈ [x, sent] := singleton_infix_iff.mp (by simpa using huc)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcmem
    rcases hcmem with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · cases h
      refine isSRE_iff.mpr ⟨isRightExtension_iff.mpr
        ⟨hrm_nil, by simpa using singleton_infix_iff.mpr (by simp : x ∈ [x, sent])⟩,
        fun z hz => not_isRightMaximal_pair_of_ne_nil (List.cons_ne_nil z [])
          (isRightExtension_iff.mp hz).1⟩
    · cases h
      refine isSRE_iff.mpr ⟨isRightExtension_iff.mpr
        ⟨hrm_nil, by simpa using singleton_infix_iff.mpr (by simp : sent ∈ [x, sent])⟩,
        fun z hz => not_isRightMaximal_pair_of_ne_nil (List.cons_ne_nil z [])
          (isRightExtension_iff.mp hz).1⟩

/-! ## Finset updates, cardinality bounds, and rightmost end-distance maintenance -/

section Decidable

variable [DecidableEq α]

/-- Finset form of Lemma 7(a) and exact cardinality change (`main.tex` line 466):
in the hard W-link case, `S_r(x :: w)` adds `(x :: a, y)` and erases `(a, y)`, so
`χ(w) ≤ χ(x :: w) ≤ χ(w) + 1`. -/
theorem sreFinset_cons_hard {w a : List α} {sent x y : α} (hw : HasUniqueSentinel w sent)
    (hlen : 2 ≤ w.length) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a)
    (hy : (a ++ [y]) <+: w) (hhard : HasHardWLink w a x) :
    sreFinset (x :: w) = insert (x :: a, y) ((sreFinset w).erase (a, y)) ∧
    chi w ≤ chi (x :: w) ∧ chi (x :: w) ≤ chi w + 1 := by
  obtain ⟨hnot_old, _, _, hiff⟩ := lem_righttoleft_hard hw hlen hx ha hy hhard
  have hset : sreFinset (x :: w) = insert (x :: a, y) ((sreFinset w).erase (a, y)) := by
    ext p
    simp only [mem_sreFinset_iff, Finset.mem_insert, Finset.mem_erase, hiff]
    tauto
  have hnot_er : (x :: a, y) ∉ (sreFinset w).erase (a, y) := fun h =>
    hnot_old (mem_sreFinset_iff.mp (Finset.mem_of_mem_erase h))
  have hcard : chi (x :: w) = ((sreFinset w).erase (a, y)).card + 1 := by
    rw [chi_eq_card, hset, Finset.card_insert_of_notMem hnot_er]
  refine ⟨hset, ?_, ?_⟩
  · by_cases hmem : (a, y) ∈ sreFinset w
    · have := Finset.card_erase_add_one hmem
      rw [chi_eq_card, hcard]; omega
    · rw [Finset.erase_eq_of_notMem hmem] at hcard
      rw [chi_eq_card, hcard]; omega
  · have hle : ((sreFinset w).erase (a, y)).card ≤ (sreFinset w).card := Finset.card_erase_le
    rw [hcard, chi_eq_card]; omega

/-- Finset form of Lemma 7(b) and exact cardinality change (`main.tex` line 466):
in the soft W-link case, `S_r(x :: w)` adds `(x :: a, y)` and `(x :: a, z)` and erases `(a, y)` and
`(a, z)`, so `χ(w) ≤ χ(x :: w) ≤ χ(w) + 2`. -/
theorem sreFinset_cons_soft {w a : List α} {sent x y : α} (hw : HasUniqueSentinel w sent)
    (hlen : 2 ≤ w.length) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a)
    (hy : (a ++ [y]) <+: w) (hsoft : HasSoftWLink w a x) :
    ∃ z : α, z ≠ y ∧ ((x :: a) ++ [z]) <:+: w ∧
      sreFinset (x :: w) =
        insert (x :: a, y) (insert (x :: a, z) (((sreFinset w).erase (a, y)).erase (a, z))) ∧
      chi w ≤ chi (x :: w) ∧ chi (x :: w) ≤ chi w + 2 := by
  obtain ⟨z, hzy, hgaz, _, hnot_y, hnot_z, _, _, _, _, hiff⟩ :=
    lem_righttoleft_soft hw hlen hx ha hy hsoft
  let E := ((sreFinset w).erase (a, y)).erase (a, z)
  have hset : sreFinset (x :: w) = insert (x :: a, y) (insert (x :: a, z) E) := by
    ext p
    simp only [E, mem_sreFinset_iff, Finset.mem_insert, Finset.mem_erase, hiff]
    tauto
  have hnot_zE : (x :: a, z) ∉ E := fun h =>
    hnot_z (mem_sreFinset_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
  have hnot_yE : (x :: a, y) ∉ insert (x :: a, z) E := by
    simp only [Finset.mem_insert, Prod.mk.injEq, not_or]
    refine ⟨fun h => hzy h.2.symm, fun h =>
      hnot_y (mem_sreFinset_iff.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))⟩
  have hcard : chi (x :: w) = E.card + 2 := by
    rw [chi_eq_card, hset, Finset.card_insert_of_notMem hnot_yE,
      Finset.card_insert_of_notMem hnot_zE]
  have hE_le : E.card ≤ (sreFinset w).card :=
    (Finset.card_erase_le).trans Finset.card_erase_le
  have hE_ge : (sreFinset w).card ≤ E.card + 2 := by
    have h1 : ((sreFinset w).erase (a, y)).card ≤ E.card + 1 := by
      by_cases hz : (a, z) ∈ (sreFinset w).erase (a, y)
      · have h := Finset.card_erase_add_one hz
        change E.card + 1 = ((sreFinset w).erase (a, y)).card at h
        omega
      · have h : E = (sreFinset w).erase (a, y) := Finset.erase_eq_of_notMem hz
        rw [h]; omega
    have h2 : (sreFinset w).card ≤ ((sreFinset w).erase (a, y)).card + 1 := by
      by_cases hy' : (a, y) ∈ sreFinset w
      · have := Finset.card_erase_add_one hy'; omega
      · rw [Finset.erase_eq_of_notMem hy']; omega
    omega
  exact ⟨z, hzy, hgaz, hset, by rw [hcard, chi_eq_card]; omega, by rw [hcard, chi_eq_card]; omega⟩

/-- General right-to-left cardinality bound (`main.tex` line 466): prepending any non-sentinel
character `x` to a sentinel-terminated string `w` satisfies `χ(w) ≤ χ(x :: w) ≤ χ(w) + 2`. -/
theorem chi_cons_bounds {w : List α} {sent x : α} (hw : HasUniqueSentinel w sent) (hx : x ≠ sent) :
    chi w ≤ chi (x :: w) ∧ chi (x :: w) ≤ chi w + 2 := by
  by_cases hlen : 2 ≤ w.length
  · by_cases hxin : x ∈ w
    · obtain ⟨a, ha, _⟩ := exists_unique_isLowestWLinkAncestor hw hxin
      obtain ⟨y, hy⟩ := exists_next_char_of_isLowestWLinkAncestor hw ha
      by_cases hhard : IsSTNode w (x :: a)
      · have h := sreFinset_cons_hard hw hlen hx ha hy
          (hasHardWLink_iff.mpr ⟨(isLowestWLinkAncestor_iff.mp ha).1, hhard⟩)
        omega
      · obtain ⟨_, _, _, _, h1, h2⟩ := sreFinset_cons_soft hw hlen hx ha hy
          (hasSoftWLink_iff.mpr ⟨(isLowestWLinkAncestor_iff.mp ha).2.2.1, hhard⟩)
        exact ⟨h1, h2⟩
    · obtain ⟨hnot_old, _, hiff⟩ := lem_righttoleft_not_mem hw hlen hx hxin
      have hset : sreFinset (x :: w) = insert ([], x) (sreFinset w) := by
        ext p; simp [mem_sreFinset_iff, hiff]
      have hcard : chi (x :: w) = chi w + 1 := by
        rw [chi_eq_card, chi_eq_card, hset,
          Finset.card_insert_of_notMem (by rwa [mem_sreFinset_iff])]
      omega
  · have hw1 : w.length = 1 := by
      have := List.length_pos_of_ne_nil hw.ne_nil
      omega
    have hw_eq : w = [sent] := by
      cases w with
      | nil => simp at hw1
      | cons hd tl =>
        simp only [List.length_cons] at hw1
        have htl : tl = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst htl
        have hlast := (hasUniqueSentinel_iff.mp hw).1
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        simp [hlast]
    subst hw_eq
    obtain ⟨h1, h2⟩ := lem_righttoleft_singleton hx
    have h0 : sreFinset [sent] = ∅ := by
      ext p; simp [mem_sreFinset_iff, h1]
    have h2set : sreFinset [x, sent] = {([], x), ([], sent)} := by
      ext p; simp [mem_sreFinset_iff, h2]
    have hcard0 : chi [sent] = 0 := by rw [chi_eq_card, h0]; simp
    have hcard2 : chi [x, sent] = 2 := by
      rw [chi_eq_card, h2set, Finset.card_pair]
      intro heq; exact hx (Prod.mk.inj heq).2
    omega

/-! ## Rightmost end-distance maintenance (`main.tex` lines 468–480) -/

/-- Distance from the right end of `w` to the rightmost occurrence end position of `s`
(`w.length - 1 - rightmostEndPos`, matching the decrementing end-distance coordinates of
`main.tex` line 469). Returns `0` when `s` does not occur in `w`. -/
def rightmostEndDist (w s : List α) : ℕ :=
  match rightmostEndPos? w s with
  | some i => w.length - 1 - i
  | none => 0

/-- The finset of rightmost end-distances of all SREs of `w`, modeling the `1`-bit positions of the
left-growable bitvector (`main.tex` line 477). -/
def rightmostSSSDists (w : List α) : Finset ℕ :=
  (sreFinset w).image (fun p => rightmostEndDist w (p.1 ++ [p.2]))

/-- Explicit image characterization of `rightmostSSSDists w`. -/
theorem rightmostSSSDists_eq_image (w : List α) :
    rightmostSSSDists w = (sreFinset w).image (fun p => rightmostEndDist w (p.1 ++ [p.2])) := by
  rfl

/-- Characterization of `rightmostEndDist w s` for a nonempty substring `s <:+: w`. -/
theorem rightmostEndDist_eq_sub {w s : List α} (hs : s ≠ []) (hinf : s <:+: w) :
    ∃ i, rightmostEndPos? w s = some i ∧ OccursEndingAt s w i ∧
      (∀ j, OccursEndingAt s w j → j ≤ i) ∧
      rightmostEndDist w s = w.length - 1 - i := by
  obtain ⟨i, hi, hocc, hmax⟩ := rightmostEndPos?_eq_some hs hinf
  exact ⟨i, hi, hocc, hmax, by simp [rightmostEndDist, hi]⟩

/-- Translating `rightmostSSSDists w` back to `0`-indexed positions recovers `rightmostSSS w`
exactly (`main.tex` line 476). -/
theorem rightmostSSS_eq_image_rightmostSSSDists (w : List α) :
    rightmostSSS w = (rightmostSSSDists w).image (fun d => w.length - 1 - d) := by
  ext j
  simp only [mem_rightmostSSS_iff, rightmostSSSDists, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hsre := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp hp)).1).2
    obtain ⟨i, hi, hocc, _, hdist⟩ := rightmostEndDist_eq_sub (by simp) hsre
    refine ⟨rightmostEndDist w (p.1 ++ [p.2]), ⟨p, hp, rfl⟩, ?_⟩
    have hi_lt : i < w.length := hocc.lt_length
    simp only [hi, Option.getD_some, hdist]
    omega
  · rintro ⟨d, ⟨p, hp, rfl⟩, rfl⟩
    have hsre := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp hp)).1).2
    obtain ⟨i, hi, hocc, _, hdist⟩ := rightmostEndDist_eq_sub (by simp) hsre
    refine ⟨p, hp, ?_⟩
    have hi_lt : i < w.length := hocc.lt_length
    simp only [hi, Option.getD_some, hdist]
    omega

/-- Distinct SREs have distinct rightmost end-distances (Cenzato–Olivares–Prezza Lemma 1,
`main.tex` line 474). -/
theorem rightmostEndDist_injOn_sre (w : List α) :
    Set.InjOn (fun p : List α × α => rightmostEndDist w (p.1 ++ [p.2])) (sreFinset w) := by
  intro p₁ hp₁ p₂ hp₂ heq
  have h1 := mem_sreFinset_iff.mp hp₁
  have h2 := mem_sreFinset_iff.mp hp₂
  have hinf1 := (isRightExtension_iff.mp (isSRE_iff.mp h1).1).2
  have hinf2 := (isRightExtension_iff.mp (isSRE_iff.mp h2).1).2
  obtain ⟨i₁, _, ho₁, _, hd₁⟩ := rightmostEndDist_eq_sub (by simp) hinf1
  obtain ⟨i₂, _, ho₂, _, hd₂⟩ := rightmostEndDist_eq_sub (by simp) hinf2
  have hlt1 := ho₁.lt_length
  have hlt2 := ho₂.lt_length
  dsimp only at heq
  rw [hd₁, hd₂] at heq
  have hi : i₁ = i₂ := by omega
  exact sre_occursEndingAt_inj h1 h2 ho₁ (hi ▸ ho₂)

/-- The number of `1`-bits in `rightmostSSSDists w` equals `χ(w)` (`main.tex` line 480). -/
theorem card_rightmostSSSDists (w : List α) : (rightmostSSSDists w).card = chi w := by
  rw [rightmostSSSDists, chi_eq_card]
  exact Finset.card_image_of_injOn (rightmostEndDist_injOn_sre w)

/-- **Invariance of rightmost end-distances** (`main.tex` line 469): for any nonempty substring `s`
of `w`, prepending `x` shifts its rightmost end position by `+1` and leaves `rightmostEndDist`
unchanged. -/
theorem rightmostEndDist_cons_eq {w s : List α} {x : α} (hs : s ≠ []) (hinf : s <:+: w) :
    rightmostEndDist (x :: w) s = rightmostEndDist w s := by
  obtain ⟨i, hi, hocc, hmax, hdist⟩ := rightmostEndDist_eq_sub hs hinf
  have hinf_xw : s <:+: (x :: w) := hinf.trans (List.suffix_cons x w).isInfix
  obtain ⟨j, hj, hjocc, hjmax, hdist_xw⟩ := rightmostEndDist_eq_sub hs hinf_xw
  have hi_shift : OccursEndingAt s (x :: w) (i + 1) := by
    obtain ⟨hlt, hsuf⟩ := occursEndingAt_iff.mp hocc
    refine occursEndingAt_iff.mpr ⟨by simp; omega, ?_⟩
    rw [List.take_succ_cons]
    exact hsuf.trans (List.suffix_cons x _)
  have hle1 : i + 1 ≤ j := hjmax (i + 1) hi_shift
  have hle2 : j ≤ i + 1 := by
    have hj_pos : 0 < j := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨hk_lt, hsuf_k⟩ := occursEndingAt_iff.mp hjocc
    rw [List.take_succ_cons] at hsuf_k
    obtain ⟨p, hp⟩ := hsuf_k
    cases p with
    | nil =>
      have hlen_s : s.length = k + 2 := by
        have := congrArg List.length hp
        simp only [List.nil_append, List.length_cons, List.length_take] at this
        simp only [List.length_cons] at hk_lt
        omega
      have hi_ge : s.length ≤ i + 1 := by
        have := (occursEndingAt_iff.mp hocc).2.length_le
        rw [List.length_take] at this
        have := hocc.lt_length
        omega
      omega
    | cons hd tl =>
      rw [List.cons_append] at hp
      have hocc_k : OccursEndingAt s w k :=
        occursEndingAt_iff.mpr
          ⟨by simp only [List.length_cons] at hk_lt; omega, ⟨tl, (List.cons.inj hp).2⟩⟩
      have := hmax k hocc_k
      omega
  have hjeq : j = i + 1 := le_antisymm hle2 hle1
  rw [hdist_xw, hdist, hjeq, List.length_cons]
  omega

/-- **Leaf base value** (`main.tex` line 470): every nonempty suffix `s <:+ w` (leaf of `ST(w)`)
has `rightmostEndDist w s = 0`. -/
theorem rightmostEndDist_leaf {w s : List α} {sent : α} (hw : HasUniqueSentinel w sent)
    (hs : s ≠ []) (hsuf : s <:+ w) : rightmostEndDist w s = 0 := by
  obtain ⟨i, _, hocc, hmax, hdist⟩ := rightmostEndDist_eq_sub hs hsuf.isInfix
  have hocc_end : OccursEndingAt s w (w.length - 1) := by
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw.ne_nil
    refine occursEndingAt_iff.mpr ⟨by omega, ?_⟩
    have htake : w.take (w.length - 1 + 1) = w := by
      have : w.length - 1 + 1 = w.length := by omega
      rw [this, List.take_length]
    rwa [htake]
  have hle1 : w.length - 1 ≤ i := hmax (w.length - 1) hocc_end
  have hle2 : i < w.length := hocc.lt_length
  rw [hdist]
  omega

/-- **Relative end-distance formula for split nodes and SRE edges** (`main.tex` lines 472, 475):
for any nonempty `s` with closest explicit descendant `β` in `ST(w)`,
`rightmostEndDist w s = rightmostEndDist w β + (β.length - s.length)`. -/
theorem rightmostEndDist_of_isClosestDescendant {w s β : List α} (hs : s ≠ [])
    (hcd : IsClosestDescendant w s β) :
    rightmostEndDist w s = rightmostEndDist w β + (β.length - s.length) := by
  obtain ⟨hβ_node, hsβ, _, hocc_iff⟩ := isClosestDescendant_iff.mp hcd
  have hβ_ne : β ≠ [] := by
    intro hnil
    have hle := hsβ.length_le
    simp only [hnil, List.length_nil] at hle
    exact hs (List.eq_nil_of_length_eq_zero (by omega))
  have hs_inf : s <:+: w := hsβ.isInfix.trans hβ_node.isInfix
  have hβ_inf : β <:+: w := hβ_node.isInfix
  obtain ⟨is, _, hos, hmaxs, hds⟩ := rightmostEndDist_eq_sub hs hs_inf
  obtain ⟨iβ, _, hoβ, hmaxβ, hdβ⟩ := rightmostEndDist_eq_sub hβ_ne hβ_inf
  have hs_pos : 0 < s.length := List.length_pos_of_ne_nil hs
  have hlen_le : s.length ≤ β.length := hsβ.length_le
  have h1 : is + (β.length - s.length) ≤ iβ := by
    obtain ⟨hs_len, hstart_s⟩ := (occursEndingAt_iff_occursStartingAt hs).mp hos
    have hstart_β : OccursStartingAt β w (is + 1 - s.length) := (hocc_iff _).mp hstart_s
    have ho_β' : OccursEndingAt β w (is + (β.length - s.length)) := by
      rw [occursEndingAt_iff_occursStartingAt hβ_ne]
      have heq1 : is + (β.length - s.length) + 1 - β.length = is + 1 - s.length := by omega
      refine ⟨by omega, ?_⟩
      rwa [heq1]
    exact hmaxβ _ ho_β'
  have h2 : iβ ≤ is + (β.length - s.length) := by
    obtain ⟨hβ_len, hstart_β⟩ := (occursEndingAt_iff_occursStartingAt hβ_ne).mp hoβ
    have hstart_s : OccursStartingAt s w (iβ + 1 - β.length) := (hocc_iff _).mpr hstart_β
    have ho_s' : OccursEndingAt s w (iβ - (β.length - s.length)) := by
      rw [occursEndingAt_iff_occursStartingAt hs]
      have heq1 : iβ - (β.length - s.length) + 1 - s.length = iβ + 1 - β.length := by omega
      refine ⟨by omega, ?_⟩
      rwa [heq1]
    have := hmaxs _ ho_s'
    omega
  have hi_eq : iβ = is + (β.length - s.length) := le_antisymm h2 h1
  have hlt_β := hoβ.lt_length
  rw [hds, hdβ, hi_eq]
  omega

/-- **Bit-flip maintenance of `rightmostSSSDists` (hard W-link case)** (`main.tex` lines 476–480):
deleting the bit for `(a, y)` (when present) and then inserting the bit for `(x :: a, y)` is exact
and strict (`mem` before erase, `not_mem` before insert), maintaining `rightmostSSSDists (x :: w)`.
-/
theorem rightmostSSSDists_hard_update {w a : List α} {sent x y : α} (hw : HasUniqueSentinel w sent)
    (hlen : 2 ≤ w.length) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a)
    (hy : (a ++ [y]) <+: w) (hhard : HasHardWLink w a x) :
    let dNew := rightmostEndDist (x :: w) ((x :: a) ++ [y])
    let dOld := rightmostEndDist w (a ++ [y])
    let B₁ := if (a, y) ∈ sreFinset w then (rightmostSSSDists w).erase dOld
      else rightmostSSSDists w
    ((a, y) ∈ sreFinset w → dOld ∈ rightmostSSSDists w) ∧
    dNew ∉ B₁ ∧
    rightmostSSSDists (x :: w) = insert dNew B₁ := by
  obtain ⟨hset, _, _⟩ := sreFinset_cons_hard hw hlen hx ha hy hhard
  have hinv : ∀ p ∈ (sreFinset w).erase (a, y),
      rightmostEndDist (x :: w) (p.1 ++ [p.2]) = rightmostEndDist w (p.1 ++ [p.2]) := by
    intro p hp
    have hinf := (isRightExtension_iff.mp
      (isSRE_iff.mp (mem_sreFinset_iff.mp (Finset.mem_of_mem_erase hp))).1).2
    exact rightmostEndDist_cons_eq (by simp) hinf
  let dNew := rightmostEndDist (x :: w) ((x :: a) ++ [y])
  let dOld := rightmostEndDist w (a ++ [y])
  let B₁ := if (a, y) ∈ sreFinset w then (rightmostSSSDists w).erase dOld else rightmostSSSDists w
  have hB1_eq :
      B₁ = ((sreFinset w).erase (a, y)).image (fun p => rightmostEndDist w (p.1 ++ [p.2])) := by
    by_cases hmem : (a, y) ∈ sreFinset w
    · simp only [B₁, hmem, ↓reduceIte, rightmostSSSDists, dOld]
      ext d
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, p, hp, rfl⟩
        exact ⟨p, ⟨fun hp_eq => hne (by rw [hp_eq]), hp⟩, rfl⟩
      · rintro ⟨p, ⟨hp_ne, hp⟩, rfl⟩
        exact ⟨fun heq => hp_ne (rightmostEndDist_injOn_sre w hp hmem heq), p, hp, rfl⟩
    · simp only [B₁, hmem, ↓reduceIte, rightmostSSSDists]
      rw [Finset.erase_eq_of_notMem hmem]
  have hB1_xw : B₁ =
      ((sreFinset w).erase (a, y)).image (fun p => rightmostEndDist (x :: w) (p.1 ++ [p.2])) := by
    rw [hB1_eq]
    exact Finset.image_congr fun p hp => (hinv p hp).symm
  refine ⟨fun hmem => Finset.mem_image_of_mem _ hmem, ?_, ?_⟩
  · change dNew ∉ B₁
    rw [hB1_xw]
    intro hmem_img
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem_img
    have hp_xw : p ∈ sreFinset (x :: w) := by rw [hset]; exact Finset.mem_insert_of_mem hp
    have hnew_xw : (x :: a, y) ∈ sreFinset (x :: w) := by
      rw [hset]; exact Finset.mem_insert_self _ _
    have hp_eq : p = (x :: a, y) := rightmostEndDist_injOn_sre (x :: w) hp_xw hnew_xw hpeq
    have hnot_old := (lem_righttoleft_hard hw hlen hx ha hy hhard).1
    exact hnot_old (mem_sreFinset_iff.mp (hp_eq ▸ Finset.mem_of_mem_erase hp))
  · change rightmostSSSDists (x :: w) = insert dNew B₁
    rw [rightmostSSSDists, hset, Finset.image_insert, ← hB1_xw]

/-- **Bit-flip maintenance of `rightmostSSSDists` (soft W-link case)** (`main.tex` lines 476–480):
deleting the bits for `(a, y)` and `(a, z)` (when present) and then inserting the distinct bits for
`(x :: a, y)` and `(x :: a, z)` is exact and strict, maintaining `rightmostSSSDists (x :: w)`. -/
theorem rightmostSSSDists_soft_update {w a : List α} {sent x y : α} (hw : HasUniqueSentinel w sent)
    (hlen : 2 ≤ w.length) (hx : x ≠ sent) (ha : IsLowestWLinkAncestor w x a)
    (hy : (a ++ [y]) <+: w) (hsoft : HasSoftWLink w a x) :
    ∃ z : α, z ≠ y ∧ ((x :: a) ++ [z]) <:+: w ∧
      let dNewY := rightmostEndDist (x :: w) ((x :: a) ++ [y])
      let dNewZ := rightmostEndDist (x :: w) ((x :: a) ++ [z])
      let dOldY := rightmostEndDist w (a ++ [y])
      let dOldZ := rightmostEndDist w (a ++ [z])
      let B₁ := if (a, y) ∈ sreFinset w then (rightmostSSSDists w).erase dOldY
        else rightmostSSSDists w
      let B₂ := if (a, z) ∈ sreFinset w then B₁.erase dOldZ else B₁
      dNewY ≠ dNewZ ∧ dNewY ∉ B₂ ∧ dNewZ ∉ B₂ ∧
      rightmostSSSDists (x :: w) = insert dNewY (insert dNewZ B₂) := by
  obtain ⟨z, hzy, hgaz, hset, _, _⟩ := sreFinset_cons_soft hw hlen hx ha hy hsoft
  obtain ⟨z', _, _, hz'_uniq, hnot_y, hnot_z, _, _, _, _, _⟩ :=
    lem_righttoleft_soft hw hlen hx ha hy hsoft
  have hzz' : z = z' := hz'_uniq z hgaz
  subst hzz'
  let E := ((sreFinset w).erase (a, y)).erase (a, z)
  let dNewY := rightmostEndDist (x :: w) ((x :: a) ++ [y])
  let dNewZ := rightmostEndDist (x :: w) ((x :: a) ++ [z])
  let dOldY := rightmostEndDist w (a ++ [y])
  let dOldZ := rightmostEndDist w (a ++ [z])
  let B₁ := if (a, y) ∈ sreFinset w then (rightmostSSSDists w).erase dOldY
    else rightmostSSSDists w
  let B₂ := if (a, z) ∈ sreFinset w then B₁.erase dOldZ else B₁
  have hB1_eq :
      B₁ = ((sreFinset w).erase (a, y)).image (fun p => rightmostEndDist w (p.1 ++ [p.2])) := by
    by_cases hmem : (a, y) ∈ sreFinset w
    · simp only [B₁, hmem, ↓reduceIte, rightmostSSSDists, dOldY]
      ext d
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, p, hp, rfl⟩
        exact ⟨p, ⟨fun hp_eq => hne (by rw [hp_eq]), hp⟩, rfl⟩
      · rintro ⟨p, ⟨hp_ne, hp⟩, rfl⟩
        exact ⟨fun heq => hp_ne (rightmostEndDist_injOn_sre w hp hmem heq), p, hp, rfl⟩
    · simp only [B₁, hmem, ↓reduceIte, rightmostSSSDists]
      rw [Finset.erase_eq_of_notMem hmem]
  have hB2_eq : B₂ = E.image (fun p => rightmostEndDist w (p.1 ++ [p.2])) := by
    by_cases hmem : (a, z) ∈ sreFinset w
    · simp only [B₂, hmem, ↓reduceIte, hB1_eq, dOldZ, E]
      ext d
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, p, hp, rfl⟩
        exact ⟨p, ⟨fun hp_eq => hne (by rw [hp_eq]), hp⟩, rfl⟩
      · rintro ⟨p, ⟨hp_ne, hp⟩, rfl⟩
        exact ⟨fun heq => hp_ne (rightmostEndDist_injOn_sre w hp.2 hmem heq), p, hp, rfl⟩
    · simp only [B₂, hmem, ↓reduceIte, hB1_eq, E]
      have hnot1 : (a, z) ∉ (sreFinset w).erase (a, y) := fun h =>
        hmem (Finset.mem_of_mem_erase h)
      rw [Finset.erase_eq_of_notMem hnot1]
  have hB2_xw : B₂ = E.image (fun p => rightmostEndDist (x :: w) (p.1 ++ [p.2])) := by
    rw [hB2_eq]
    refine Finset.image_congr fun p hp => ?_
    have hinf := (isRightExtension_iff.mp
      (isSRE_iff.mp (mem_sreFinset_iff.mp
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))).1).2
    exact (rightmostEndDist_cons_eq (by simp) hinf).symm
  have hnewY_mem : (x :: a, y) ∈ sreFinset (x :: w) := by
    rw [hset]; exact Finset.mem_insert_self _ _
  have hnewZ_mem : (x :: a, z) ∈ sreFinset (x :: w) := by
    rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  refine ⟨z, hzy, hgaz, ?_, ?_, ?_, ?_⟩
  · intro heq
    have hpair := rightmostEndDist_injOn_sre (x :: w) hnewY_mem hnewZ_mem heq
    exact hzy (Prod.mk.inj hpair).2.symm
  · change dNewY ∉ B₂
    rw [hB2_xw]
    intro hmem
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem
    have hp_xw : p ∈ sreFinset (x :: w) := by
      rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
    have hpeq' := rightmostEndDist_injOn_sre (x :: w) hp_xw hnewY_mem hpeq
    exact hnot_y (mem_sreFinset_iff.mp
      (hpeq' ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
  · change dNewZ ∉ B₂
    rw [hB2_xw]
    intro hmem
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem
    have hp_xw : p ∈ sreFinset (x :: w) := by
      rw [hset]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
    have hpeq' := rightmostEndDist_injOn_sre (x :: w) hp_xw hnewZ_mem hpeq
    exact hnot_z (mem_sreFinset_iff.mp
      (hpeq' ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
  · change rightmostSSSDists (x :: w) = insert dNewY (insert dNewZ B₂)
    rw [rightmostSSSDists, hset, Finset.image_insert, Finset.image_insert, ← hB2_xw]

end Decidable

end Papers.arxiv_2604_27548
