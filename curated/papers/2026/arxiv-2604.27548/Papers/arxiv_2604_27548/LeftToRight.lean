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
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Left-to-Right Online SRE Modifications (Section 4.2.1)

This module formalizes Section 4.2.1 of Köppl and Kucherov, *Smallest suffixient set maintenance
in near-real-time* (`arXiv:2604.27548`, `main.tex` lines 517–618):
maintaining the suffix tree `ST(revSent w sent)` of the reversed string `w.reverse ++ [sent]`
under appending a letter `w ↦ w ++ [x]`, characterizing SREs of `w` in `ST(revSent w sent)`
(Lemma 9, `lem:SRElefttoright`), and proving the exact incremental SRE updates and completeness
(Lemma 10, `lem:lefttoright`, and Lemma 11). Section 4.2.2 (cardinality bounds, Lemma 12,
Operation (B), and leftmost SSS maintenance) lives in `LeftToRightMaint.lean`.

## Main definitions

* `Papers.arxiv_2604_27548.revSent`: sentinel-terminated reversal `w.reverse ++ [sent]`.
* `Papers.arxiv_2604_27548.HasSigmaWLink`, `HasTwoSigmaWLinks`, `HasUniqueSigmaWLink`:
  non-sentinel (`Σ`-labeled) W-links in `ST(revSent w sent)`.
* `Papers.arxiv_2604_27548.IsOpBTarget`: the unique Operation (B) target `(μ, ch, y)`.

## Main results

* `lem_SRElefttoright`: **Lemma 9** (`lem:SRElefttoright`, `main.tex` lines 532–537).
* `hasSigmaWLink_append_iff_of_isSTNode`: exact W-link evolution on existing nodes of
  `ST(revSent w sent)` under `w ↦ w ++ [x]`.
* `lem_lefttoright_a`, `lem_lefttoright_complete`, `lem_lefttoright_clauses`,
  `lem_lefttoright_nil`: **Lemma 10** (`lem:lefttoright`, `main.tex` lines 573–586) and
  **Lemma 11** (`main.tex` lines 599–615).
-/

public section

namespace Papers.arxiv_2604_27548

universe u

variable {α : Type u}

/-! ## Reversed sentinel string and `Σ`-labeled W-links -/

/-- The sentinel-terminated reversed string `w^R · sent` indexed by Weiner's algorithm in the
left-to-right framework (`main.tex` line 525). -/
def revSent (w : List α) (sent : α) : List α :=
  w.reverse ++ [sent]

theorem revSent_eq (w : List α) (sent : α) : revSent w sent = w.reverse ++ [sent] := by
  rfl

theorem hasUniqueSentinel_revSent {w : List α} {sent : α} (hsent : sent ∉ w) :
    HasUniqueSentinel (revSent w sent) sent := by
  rw [revSent_eq]
  exact hasUniqueSentinel_append_singleton (by simpa using hsent)

theorem revSent_append_singleton (w : List α) (x sent : α) :
    revSent (w ++ [x]) sent = x :: revSent w sent := by
  simp [revSent]

/-- Node `u` of `ST(revSent w sent)` has a defined non-sentinel (`Σ`-labeled) `x`-link. -/
def HasSigmaWLink (w : List α) (sent : α) (u : List α) (x : α) : Prop :=
  x ≠ sent ∧ HasWLink (revSent w sent) u x

theorem hasSigmaWLink_iff {w u : List α} {sent x : α} :
    HasSigmaWLink w sent u x ↔ x ≠ sent ∧ HasWLink (revSent w sent) u x :=
  Iff.rfl

/-- Node `u` of `ST(revSent w sent)` has at least two distinct `Σ`-labeled W-links. -/
def HasTwoSigmaWLinks (w : List α) (sent : α) (u : List α) : Prop :=
  ∃ x y : α, x ≠ y ∧ HasSigmaWLink w sent u x ∧ HasSigmaWLink w sent u y

theorem hasTwoSigmaWLinks_iff {w u : List α} {sent : α} :
    HasTwoSigmaWLinks w sent u ↔
      ∃ x y : α, x ≠ y ∧ HasSigmaWLink w sent u x ∧ HasSigmaWLink w sent u y :=
  Iff.rfl

/-- `x` is the unique `Σ`-labeled W-link of node `u` in `ST(revSent w sent)`. -/
def HasUniqueSigmaWLink (w : List α) (sent : α) (u : List α) (x : α) : Prop :=
  HasSigmaWLink w sent u x ∧ ∀ z : α, HasSigmaWLink w sent u z → z = x

theorem hasUniqueSigmaWLink_iff {w u : List α} {sent x : α} :
    HasUniqueSigmaWLink w sent u x ↔
      HasSigmaWLink w sent u x ∧ ∀ z : α, HasSigmaWLink w sent u z → z = x :=
  Iff.rfl

private theorem infix_revSent_iff_of_not_mem {w s : List α} {sent : α} (hs : sent ∉ s) :
    s <:+: revSent w sent ↔ s <:+: w.reverse := by
  rw [revSent_eq]
  constructor
  · intro h
    obtain ⟨l, r, hlr⟩ := h
    cases r with
    | nil =>
      rw [List.append_nil] at hlr
      cases s with
      | nil => exact List.nil_infix
      | cons a t =>
        exfalso
        have hgl := congrArg List.getLast? hlr
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a t), List.getLast?_concat] at hgl
        exact hs (List.mem_of_getLast? hgl)
    | cons b r' =>
      have hdrop : (l ++ s ++ (b :: r')).dropLast = (w.reverse ++ [sent]).dropLast :=
        congrArg List.dropLast hlr
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b r'), List.dropLast_concat] at hdrop
      exact ⟨l, (b :: r').dropLast, hdrop⟩
  · intro h
    exact h.trans (List.prefix_append w.reverse [sent]).isInfix

theorem not_mem_sent_of_hasTwoSigmaWLinks {w u : List α} {sent : α}
    (hsent : sent ∉ w) (h2 : HasTwoSigmaWLinks w sent u) : sent ∉ u := by
  intro hmem
  have hw := hasUniqueSentinel_revSent hsent
  obtain ⟨x, y, hxy, hx, hy⟩ := hasTwoSigmaWLinks_iff.mp h2
  have hx_inf : (x :: u) <:+: revSent w sent := (hasWLink_iff.mp (hasSigmaWLink_iff.mp hx).2).2
  have hy_inf : (y :: u) <:+: revSent w sent := (hasWLink_iff.mp (hasSigmaWLink_iff.mp hy).2).2
  have hx_suf : (x :: u) <:+ revSent w sent := hw.suffix_of_sent_mem hx_inf (by simp [hmem])
  have hy_suf : (y :: u) <:+ revSent w sent := hw.suffix_of_sent_mem hy_inf (by simp [hmem])
  have h1 : (x :: u).length = (y :: u).length := by simp
  rcases List.suffix_or_suffix_of_suffix hx_suf hy_suf with h | h
  · obtain ⟨p, hp⟩ := h
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hp; rw [List.length_append] at this; omega)
    rw [hp0, List.nil_append] at hp
    exact hxy (List.cons.inj hp).1
  · obtain ⟨p, hp⟩ := h
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hp; rw [List.length_append] at this; omega)
    rw [hp0, List.nil_append] at hp
    exact hxy (List.cons.inj hp).1.symm

theorem hasSigmaWLink_of_ancestor {w u v : List α} {sent x : α}
    (hv : HasSigmaWLink w sent v x) (hu : IsSTNode (revSent w sent) u) (huv : u <+: v) :
    HasSigmaWLink w sent u x :=
  hasSigmaWLink_iff.mpr
    ⟨(hasSigmaWLink_iff.mp hv).1, lem_SREreversed_ii (hasSigmaWLink_iff.mp hv).2 hu huv⟩

theorem hasTwoSigmaWLinks_of_ancestor {w u v : List α} {sent : α}
    (hv : HasTwoSigmaWLinks w sent v) (hu : IsSTNode (revSent w sent) u) (huv : u <+: v) :
    HasTwoSigmaWLinks w sent u := by
  obtain ⟨x, y, hxy, hx, hy⟩ := hasTwoSigmaWLinks_iff.mp hv
  exact hasTwoSigmaWLinks_iff.mpr
    ⟨x, y, hxy, hasSigmaWLink_of_ancestor hx hu huv, hasSigmaWLink_of_ancestor hy hu huv⟩

theorem exists_hasSigmaWLink_of_ne_revSent {w u : List α} {sent : α}
    (hsent : sent ∉ w) (hw_ne : w ≠ []) (hu : IsSTNode (revSent w sent) u)
    (hne : u ≠ revSent w sent) : ∃ c : α, HasSigmaWLink w sent u c := by
  have hsent_r := hasUniqueSentinel_revSent hsent
  by_cases hu_nil : u = []
  · subst hu_nil
    cases w with
    | nil => exact absurd rfl hw_ne
    | cons a t =>
      have ha_ne : a ≠ sent := fun heq => hsent (heq ▸ List.mem_cons_self)
      refine ⟨a, hasSigmaWLink_iff.mpr ⟨ha_ne, hasWLink_iff.mpr ⟨isSTNode_nil _, ?_⟩⟩⟩
      have ha_mem : a ∈ revSent (a :: t) sent := by simp [revSent]
      obtain ⟨l, r, hlr⟩ := List.append_of_mem ha_mem
      exact ⟨l, r, by simpa using hlr.symm⟩
  · obtain ⟨c, hc⟩ := (lem_SREreversed_i hsent_r hu).mpr hne
    refine ⟨c, hasSigmaWLink_iff.mpr ⟨?_, hc⟩⟩
    intro hcs
    subst c
    have hinf : (sent :: u) <:+: revSent w sent := (hasWLink_iff.mp hc).2
    have hsuf : (sent :: u) <:+ revSent w sent :=
      hsent_r.suffix_of_sent_mem hinf List.mem_cons_self
    obtain ⟨p, hp⟩ := hsuf
    have hdl : (revSent w sent).dropLast = p ++ (sent :: u).dropLast := by
      rw [← hp, List.dropLast_append_of_ne_nil (List.cons_ne_nil sent u)]
    have hsent_mem : sent ∈ (sent :: u).dropLast := by
      rw [List.dropLast_cons_of_ne_nil hu_nil]
      exact List.mem_cons_self
    exact (hasUniqueSentinel_iff.mp hsent_r).2
      (by rw [hdl]; exact List.mem_append_right p hsent_mem)

private theorem exists_hasSigmaWLink_iff_ne_revSent {w u : List α} {sent : α}
    (hsent : sent ∉ w) (hw_ne : w ≠ []) (hu : IsSTNode (revSent w sent) u) :
    (∃ c : α, HasSigmaWLink w sent u c) ↔ u ≠ revSent w sent := by
  constructor
  · rintro ⟨c, hc⟩
    exact (lem_SREreversed_i (hasUniqueSentinel_revSent hsent) hu).mp
      ⟨c, (hasSigmaWLink_iff.mp hc).2⟩
  · exact exists_hasSigmaWLink_of_ne_revSent hsent hw_ne hu

private theorem list_prefix_eq_of_length_eq {a b : List α} (h : a <+: b)
    (hl : a.length = b.length) : a = b := by
  obtain ⟨r, rfl⟩ := h
  rw [List.length_append] at hl
  have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [hr]

private theorem list_prefix_antisymm {a b : List α} (h1 : a <+: b) (h2 : b <+: a) : a = b :=
  list_prefix_eq_of_length_eq h1 (le_antisymm h1.length_le h2.length_le)

/-! ## Lemma 9 (`lem:SRElefttoright`, `main.tex` lines 532–537) -/

/-- **Lemma 9** (`lem:SRElefttoright`, `main.tex` lines 532–537):
For `w` with fresh sentinel `sent ∉ w` and `x ≠ sent`, `(u, x)` is an SRE of `w` iff
(i) `u.reverse` is an explicit node of `ST(revSent w sent)` having a `Σ`-labeled `x`-link and at
least one other `Σ`-labeled W-link, and (ii) every child `β` of `u.reverse` in `ST(revSent w sent)`
either has no `Σ`-labeled `x`-link or has `x` as its sole `Σ`-labeled W-link. -/
theorem lem_SRElefttoright {w u : List α} {sent x : α} (hsent : sent ∉ w) (hx : x ≠ sent) :
    IsSRE w (u, x) ↔
      IsSTNode (revSent w sent) u.reverse ∧
      HasSigmaWLink w sent u.reverse x ∧
      HasTwoSigmaWLinks w sent u.reverse ∧
      ∀ β : List α, IsSTChild (revSent w sent) u.reverse β →
        ¬ HasSigmaWLink w sent β x ∨ HasUniqueSigmaWLink w sent β x := by
  have hw := hasUniqueSentinel_revSent hsent
  constructor
  · intro hsre
    obtain ⟨hrext, hno⟩ := isSRE_iff.mp hsre
    obtain ⟨hrm, hux_w⟩ := isRightExtension_iff.mp hrext
    obtain ⟨c₁, c₂, hcne, huc1, huc2⟩ := isRightMaximal_iff.mp hrm
    have hu_not_sent : sent ∉ u := fun hm => hsent (hrm.isInfix.subset hm)
    have hux_rev : (x :: u.reverse) <:+: revSent w sent := by
      have h1 : (u ++ [x]).reverse <:+: w.reverse := List.reverse_infix.mpr hux_w
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at h1
      exact h1.trans (List.prefix_append w.reverse [sent]).isInfix
    obtain ⟨y, hyx, huy_w⟩ : ∃ y, y ≠ x ∧ (u ++ [y]) <:+: w := by
      by_cases h1 : c₁ = x
      · exact ⟨c₂, fun h => hcne (h1.trans h.symm), huc2⟩
      · exact ⟨c₁, h1, huc1⟩
    have hy_not_sent : y ≠ sent := fun heq => hsent (huy_w.subset (by simp [heq]))
    have huy_rev : (y :: u.reverse) <:+: revSent w sent := by
      have h1 : (u ++ [y]).reverse <:+: w.reverse := List.reverse_infix.mpr huy_w
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at h1
      exact h1.trans (List.prefix_append w.reverse [sent]).isInfix
    have hu_node : IsSTNode (revSent w sent) u.reverse := by
      by_contra hnot_node
      have hu_inf : u.reverse <:+: revSent w sent :=
        (List.reverse_infix.mpr hrm.isInfix).trans (List.prefix_append w.reverse [sent]).isInfix
      obtain ⟨z, huz_inf, hforced⟩ := exists_forced_next_of_not_isSTNode hu_inf hnot_node
      have hz_ne_sent : z ≠ sent := by
        intro hzs
        subst z
        obtain ⟨ix, hix⟩ := exists_occursStartingAt_iff_infix.mpr hux_rev
        obtain ⟨iy, hiy⟩ := exists_occursStartingAt_iff_infix.mpr huy_rev
        obtain ⟨hix_b, rx, hrx⟩ := occursStartingAt_iff.mp hix
        obtain ⟨hiy_b, ry, hry⟩ := occursStartingAt_iff.mp hiy
        have hix1 : OccursStartingAt u.reverse (revSent w sent) (ix + 1) := by
          refine occursStartingAt_iff.mpr
            ⟨by simp only [List.length_cons] at hix_b; omega, ⟨rx, ?_⟩⟩
          have hd : (revSent w sent).drop (ix + 1) = ((revSent w sent).drop ix).tail :=
            List.tail_drop.symm
          rw [hd, ← hrx]; rfl
        have hiy1 : OccursStartingAt u.reverse (revSent w sent) (iy + 1) := by
          refine occursStartingAt_iff.mpr
            ⟨by simp only [List.length_cons] at hiy_b; omega, ⟨ry, ?_⟩⟩
          have hd : (revSent w sent).drop (iy + 1) = ((revSent w sent).drop iy).tail :=
            List.tail_drop.symm
          rw [hd, ← hry]; rfl
        have hfx := hforced (ix + 1) hix1
        have hfy := hforced (iy + 1) hiy1
        have heq_pos : ∀ k, OccursStartingAt (u.reverse ++ [sent]) (revSent w sent) k →
            k + u.reverse.length = (revSent w sent).length - 1 := by
          intro k hk
          obtain ⟨hkb, rk, hrk⟩ := occursStartingAt_iff.mp hk
          have hlt : k + u.reverse.length < (revSent w sent).length := by
            simp only [List.length_append, List.length_singleton] at hkb; omega
          have hget : (revSent w sent)[k + u.reverse.length]'hlt = sent := by
            have h1 : ((revSent w sent).drop k)[u.reverse.length]'(by
              rw [List.length_drop]; omega) = (revSent w sent)[k + u.reverse.length]'hlt := by
              simp
            rw [← h1]
            have h2 : (u.reverse ++ ([sent] ++ rk))[u.reverse.length]'(by
              rw [← List.append_assoc, hrk, List.length_drop]; omega) = sent := by
              rw [List.getElem_append_right le_rfl]
              simp
            have h3 : (List.drop k (revSent w sent))[u.reverse.length]'(by
              rw [List.length_drop]; omega) =
              (u.reverse ++ ([sent] ++ rk))[u.reverse.length]'(by
                rw [← List.append_assoc, hrk, List.length_drop]; omega) := by
              congr 1
              rw [← hrk, List.append_assoc]
            exact h3.trans h2
          by_contra hne_last
          exact hw.getElem_ne_of_lt (by omega) hget
        have hix_eq : ix = iy := by
          have := heq_pos _ hfx
          have := heq_pos _ hfy
          omega
        subst hix_eq
        rw [← hry] at hrx
        exact hyx (List.cons.inj hrx).1.symm
      -- So every occurrence of `u.reverse` in `revSent` is followed by `z ≠ sent`.
      have hzx_rev : (x :: (u.reverse ++ [z])) <:+: revSent w sent := by
        obtain ⟨ix, hix⟩ := exists_occursStartingAt_iff_infix.mpr hux_rev
        obtain ⟨hix_b, rx, hrx⟩ := occursStartingAt_iff.mp hix
        have hix1 : OccursStartingAt u.reverse (revSent w sent) (ix + 1) := by
          refine occursStartingAt_iff.mpr
            ⟨by simp only [List.length_cons] at hix_b; omega, ⟨rx, ?_⟩⟩
          have hd : (revSent w sent).drop (ix + 1) = ((revSent w sent).drop ix).tail :=
            List.tail_drop.symm
          rw [hd, ← hrx]; rfl
        obtain ⟨hf_b, rz, hrz⟩ := occursStartingAt_iff.mp (hforced (ix + 1) hix1)
        apply exists_occursStartingAt_iff_infix.mp
        refine ⟨ix, occursStartingAt_iff.mpr
          ⟨by simp only [List.length_cons, List.length_append] at hf_b ⊢; omega,
            ⟨rz, ?_⟩⟩⟩
        have hcons : (revSent w sent).drop ix =
            (revSent w sent)[ix]'(by simp only [List.length_cons] at hix_b; omega) ::
            (revSent w sent).drop (ix + 1) :=
          List.drop_eq_getElem_cons _
        have hget_x : (revSent w sent)[ix]'(by simp only [List.length_cons] at hix_b; omega) =
          x := by
          have h0 : ((revSent w sent).drop ix)[0]'(by
            rw [List.length_drop]; simp only [List.length_cons] at hix_b; omega) =
            (revSent w sent)[ix]'(by simp only [List.length_cons] at hix_b; omega) := by simp
          rw [← h0]; simp [← hrx]
        rw [hcons, hget_x, ← hrz, List.cons_append]
      have hzy_rev : (y :: (u.reverse ++ [z])) <:+: revSent w sent := by
        obtain ⟨iy, hiy⟩ := exists_occursStartingAt_iff_infix.mpr huy_rev
        obtain ⟨hiy_b, ry, hry⟩ := occursStartingAt_iff.mp hiy
        have hiy1 : OccursStartingAt u.reverse (revSent w sent) (iy + 1) := by
          refine occursStartingAt_iff.mpr
            ⟨by simp only [List.length_cons] at hiy_b; omega, ⟨ry, ?_⟩⟩
          have hd : (revSent w sent).drop (iy + 1) = ((revSent w sent).drop iy).tail :=
            List.tail_drop.symm
          rw [hd, ← hry]; rfl
        obtain ⟨hf_b, rz, hrz⟩ := occursStartingAt_iff.mp (hforced (iy + 1) hiy1)
        apply exists_occursStartingAt_iff_infix.mp
        refine ⟨iy, occursStartingAt_iff.mpr
          ⟨by simp only [List.length_cons, List.length_append] at hf_b ⊢; omega,
            ⟨rz, ?_⟩⟩⟩
        have hcons : (revSent w sent).drop iy =
            (revSent w sent)[iy]'(by simp only [List.length_cons] at hiy_b; omega) ::
            (revSent w sent).drop (iy + 1) :=
          List.drop_eq_getElem_cons _
        have hget_y : (revSent w sent)[iy]'(by simp only [List.length_cons] at hiy_b; omega) =
          y := by
          have h0 : ((revSent w sent).drop iy)[0]'(by
            rw [List.length_drop]; simp only [List.length_cons] at hiy_b; omega) =
            (revSent w sent)[iy]'(by simp only [List.length_cons] at hiy_b; omega) := by simp
          rw [← h0]; simp [← hry]
        rw [hcons, hget_y, ← hrz, List.cons_append]
      have hzx_w : ((z :: u) ++ [x]) <:+: w := by
        have h1 : (x :: (u.reverse ++ [z])) <:+: w.reverse :=
          (infix_revSent_iff_of_not_mem (by simp [hx.symm, hu_not_sent,
            hz_ne_sent.symm])).mp hzx_rev
        have h2 := List.reverse_infix.mpr h1
        simpa [List.reverse_append] using h2
      have hzy_w : ((z :: u) ++ [y]) <:+: w := by
        have h1 : (y :: (u.reverse ++ [z])) <:+: w.reverse :=
          (infix_revSent_iff_of_not_mem (by simp [hy_not_sent.symm, hu_not_sent,
            hz_ne_sent.symm])).mp
            hzy_rev
        have h2 := List.reverse_infix.mpr h1
        simpa [List.reverse_append] using h2
      exact hno z (isRightExtension_iff.mpr
        ⟨isRightMaximal_iff.mpr ⟨x, y, hyx.symm, hzx_w, hzy_w⟩, hzx_w⟩)
    have hx_link : HasSigmaWLink w sent u.reverse x :=
      hasSigmaWLink_iff.mpr ⟨hx, hasWLink_iff.mpr ⟨hu_node, hux_rev⟩⟩
    have hy_link : HasSigmaWLink w sent u.reverse y :=
      hasSigmaWLink_iff.mpr ⟨hy_not_sent, hasWLink_iff.mpr ⟨hu_node, huy_rev⟩⟩
    refine ⟨hu_node, hx_link, hasTwoSigmaWLinks_iff.mpr ⟨x, y, hyx.symm, hx_link, hy_link⟩, ?_⟩
    intro β hchild
    by_cases hβx : HasSigmaWLink w sent β x
    · right
      refine hasUniqueSigmaWLink_iff.mpr ⟨hβx, fun z hβz => ?_⟩
      by_contra hzx
      have hβ2 : HasTwoSigmaWLinks w sent β :=
        hasTwoSigmaWLinks_iff.mpr ⟨x, z, fun h => hzx h.symm, hβx, hβz⟩
      have hβ_not_sent : sent ∉ β := not_mem_sent_of_hasTwoSigmaWLinks hsent hβ2
      obtain ⟨c, huc_β, _⟩ := hchild.exists_edge_char hw
      have hc_not_sent : c ≠ sent := fun heq => hβ_not_sent (huc_β.subset (by simp [heq]))
      have hz_not_sent : z ≠ sent := (hasSigmaWLink_iff.mp hβz).1
      have hxβ_w : (x :: (u.reverse ++ [c])) <:+: w.reverse := by
        have h1 : (x :: (u.reverse ++ [c])) <:+: (x :: β) :=
          (List.cons_prefix_cons.mpr ⟨rfl, huc_β⟩).isInfix
        exact (infix_revSent_iff_of_not_mem (by simp [hx.symm, hu_not_sent, hc_not_sent.symm])).mp
          (h1.trans (hasWLink_iff.mp (hasSigmaWLink_iff.mp hβx).2).2)
      have hzβ_w : (z :: (u.reverse ++ [c])) <:+: w.reverse := by
        have h1 : (z :: (u.reverse ++ [c])) <:+: (z :: β) :=
          (List.cons_prefix_cons.mpr ⟨rfl, huc_β⟩).isInfix
        exact (infix_revSent_iff_of_not_mem
          (by simp [hz_not_sent.symm, hu_not_sent, hc_not_sent.symm])).mp
          (h1.trans (hasWLink_iff.mp (hasSigmaWLink_iff.mp hβz).2).2)
      have hcx_w : ((c :: u) ++ [x]) <:+: w := by
        have h2 := List.reverse_infix.mpr hxβ_w
        simpa [List.reverse_append] using h2
      have hcz_w : ((c :: u) ++ [z]) <:+: w := by
        have h2 := List.reverse_infix.mpr hzβ_w
        simpa [List.reverse_append] using h2
      exact hno c (isRightExtension_iff.mpr
        ⟨isRightMaximal_iff.mpr ⟨x, z, fun h => hzx h.symm, hcx_w, hcz_w⟩, hcx_w⟩)
    · exact Or.inl hβx
  · rintro ⟨hu_node, hux_link, h2, hchildren⟩
    have hu_not_sent : sent ∉ u.reverse := not_mem_sent_of_hasTwoSigmaWLinks hsent h2
    obtain ⟨c₁, c₂, hcne, hc1, hc2⟩ := hasTwoSigmaWLinks_iff.mp h2
    have hux_w : (u ++ [x]) <:+: w := by
      have h1 : (x :: u.reverse) <:+: w.reverse :=
        (infix_revSent_iff_of_not_mem (by simp [hx.symm, hu_not_sent])).mp
          (hasWLink_iff.mp (hasSigmaWLink_iff.mp hux_link).2).2
      have h2 := List.reverse_infix.mpr h1
      simpa using h2
    have huc1_w : (u ++ [c₁]) <:+: w := by
      have h1 : (c₁ :: u.reverse) <:+: w.reverse :=
        (infix_revSent_iff_of_not_mem
          (by simp [(hasSigmaWLink_iff.mp hc1).1.symm, hu_not_sent])).mp
          (hasWLink_iff.mp (hasSigmaWLink_iff.mp hc1).2).2
      have h2 := List.reverse_infix.mpr h1
      simpa using h2
    have huc2_w : (u ++ [c₂]) <:+: w := by
      have h1 : (c₂ :: u.reverse) <:+: w.reverse :=
        (infix_revSent_iff_of_not_mem
          (by simp [(hasSigmaWLink_iff.mp hc2).1.symm, hu_not_sent])).mp
          (hasWLink_iff.mp (hasSigmaWLink_iff.mp hc2).2).2
      have h2 := List.reverse_infix.mpr h1
      simpa using h2
    refine isSRE_iff.mpr ⟨isRightExtension_iff.mpr
      ⟨isRightMaximal_iff.mpr ⟨c₁, c₂, hcne, huc1_w, huc2_w⟩, hux_w⟩, fun c hcext => ?_⟩
    obtain ⟨hc_rm, hcx_w⟩ := isRightExtension_iff.mp hcext
    obtain ⟨d₁, d₂, hdne, hd1, hd2⟩ := isRightMaximal_iff.mp hc_rm
    obtain ⟨z, hzx, hcz_w⟩ : ∃ z, z ≠ x ∧ ((c :: u) ++ [z]) <:+: w := by
      by_cases h1 : d₁ = x
      · exact ⟨d₂, fun h => hdne (h1.trans h.symm), hd2⟩
      · exact ⟨d₁, h1, hd1⟩
    have hz_ne_sent : z ≠ sent := fun heq => hsent (hcz_w.subset (by simp [heq]))
    have hcx_rev : (x :: (u.reverse ++ [c])) <:+: revSent w sent := by
      have h1 : ((c :: u) ++ [x]).reverse <:+: w.reverse := List.reverse_infix.mpr hcx_w
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at h1
      exact h1.trans (List.prefix_append w.reverse [sent]).isInfix
    have hcz_rev : (z :: (u.reverse ++ [c])) <:+: revSent w sent := by
      have h1 : ((c :: u) ++ [z]).reverse <:+: w.reverse := List.reverse_infix.mpr hcz_w
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append] at h1
      exact h1.trans (List.prefix_append w.reverse [sent]).isInfix
    have huc_inf : (u.reverse ++ [c]) <:+: revSent w sent :=
      (List.suffix_cons x _).isInfix.trans hcx_rev
    obtain ⟨β, hcd, _⟩ := exists_unique_isClosestDescendant hw huc_inf
    have hchild : IsSTChild (revSent w sent) u.reverse β := hcd.isSTChild_of_append hu_node
    have hβ_node : IsSTNode (revSent w sent) β := (isClosestDescendant_iff.mp hcd).1
    have hβx : HasSigmaWLink w sent β x :=
      hasSigmaWLink_iff.mpr ⟨hx, hasWLink_iff.mpr ⟨hβ_node, hcd.cons_infix_iff.mp hcx_rev⟩⟩
    have hβz : HasSigmaWLink w sent β z :=
      hasSigmaWLink_iff.mpr ⟨hz_ne_sent, hasWLink_iff.mpr ⟨hβ_node, hcd.cons_infix_iff.mp hcz_rev⟩⟩
    rcases hchildren β hchild with hno_x | huniq
    · exact hno_x hβx
    · exact hzx ((hasUniqueSigmaWLink_iff.mp huniq).2 z hβz)

/-! ## Structural transport of W-links and children under `w ↦ w ++ [x]` -/

/-- For any existing explicit node `v` of `ST(revSent w sent)`, appending `x ≠ sent` to `w`
adds a `Σ`-labeled `c`-link to `v` iff `c = x` and `v <+: revSent w sent`. -/
theorem hasSigmaWLink_append_iff_of_isSTNode {w v : List α} {sent x c : α}
    (hsent : sent ∉ w) (hx : x ≠ sent) (hv : IsSTNode (revSent w sent) v) :
    HasSigmaWLink (w ++ [x]) sent v c ↔
      HasSigmaWLink w sent v c ∨ (c = x ∧ v <+: revSent w sent) := by
  have hw := hasUniqueSentinel_revSent hsent
  have hxw := hw.cons hx
  have hv_new : IsSTNode (x :: revSent w sent) v := by
    by_cases hxin : x ∈ revSent w sent
    · obtain ⟨a, ha, _⟩ := exists_unique_isLowestWLinkAncestor hw hxin
      exact (weiner_step_isSTNode_iff hw hx ha).mpr (Or.inl hv)
    · exact (weiner_step_isSTNode_of_not_mem_iff hxin).mpr (Or.inl hv)
  rw [hasSigmaWLink_iff, hasSigmaWLink_iff, revSent_append_singleton, hasWLink_iff, hasWLink_iff]
  constructor
  · rintro ⟨hc_ne, _, hcv⟩
    by_cases hcv_old : (c :: v) <:+: revSent w sent
    · exact Or.inl ⟨hc_ne, hv, hcv_old⟩
    · right
      obtain ⟨l, r, hlr⟩ := hcv
      cases l with
      | nil =>
        rw [List.nil_append, List.cons_append] at hlr
        obtain ⟨rfl, htail⟩ := List.cons.inj hlr
        exact ⟨rfl, ⟨r, htail⟩⟩
      | cons hd tl =>
        exfalso
        rw [List.cons_append, List.cons_append] at hlr
        exact hcv_old ⟨tl, r, (List.cons.inj hlr).2⟩
  · rintro (⟨hc_ne, _, hcv⟩ | ⟨hcx, hpref⟩)
    · exact ⟨hc_ne, hv_new, hcv.trans (List.suffix_cons x _).isInfix⟩
    · subst hcx
      refine ⟨hx, hv_new, ?_⟩
      obtain ⟨r, hr⟩ := hpref
      exact ⟨[], r, by simpa [List.cons_append] using congrArg (List.cons c) hr⟩

/-- Any newly created explicit node (`x :: revSent w sent` or split node `x :: a`) can never
satisfy the SRE conditions of Lemma 9 in `ST(revSent (w ++ [x]) sent)`. -/
private theorem not_isSRE_append_of_not_old_node {w u : List α} {sent x c : α}
    (hsent : sent ∉ w) (hx : x ≠ sent) (hc : c ≠ sent)
    (hnot_old : ¬ IsSTNode (revSent w sent) u) : ¬ IsSRE (w ++ [x]) (u.reverse, c) := by
  have hw := hasUniqueSentinel_revSent hsent
  have hsent' : sent ∉ w ++ [x] := by simp [hsent, hx.symm]
  intro hsre
  have hlem := (lem_SRElefttoright hsent' hc).mp hsre
  rw [List.reverse_reverse] at hlem
  obtain ⟨hu_new, huc, hu2, hch⟩ := hlem
  rw [revSent_append_singleton] at hu_new
  by_cases hxin : x ∈ revSent w sent
  · obtain ⟨a, ha, _⟩ := exists_unique_isLowestWLinkAncestor hw hxin
    rcases (weiner_step_isSTNode_iff hw hx ha).mp hu_new with hold | rfl | rfl
    · exact hnot_old hold
    · have huc' := (hasSigmaWLink_iff.mp huc).2
      rw [revSent_append_singleton] at huc'
      exact (lem_SREreversed_i (hw.cons hx) hu_new).mp ⟨c, huc'⟩ rfl
    · have hga_inf : (x :: a) <:+: revSent w sent :=
        (hasWLink_iff.mp (isLowestWLinkAncestor_iff.mp ha).2.2.1).2
      obtain ⟨β, hcd, _⟩ := exists_unique_isClosestDescendant hw hga_inf
      have hβ_old : IsSTNode (revSent w sent) β := (isClosestDescendant_iff.mp hcd).1
      have hga_β : (x :: a) <+: β := (isClosestDescendant_iff.mp hcd).2.1
      have hne_ga_β : x :: a ≠ β := fun heq => hnot_old (heq ▸ hβ_old)
      have hβ_new : IsSTNode (x :: revSent w sent) β :=
        (weiner_step_isSTNode_iff hw hx ha).mpr (Or.inl hβ_old)
      have hchild : IsSTChild (x :: revSent w sent) (x :: a) β := by
        refine isSTChild_iff.mpr ⟨hu_new, hβ_new, hga_β, hne_ga_β, fun t ht hgat htβ => ?_⟩
        rcases (weiner_step_isSTNode_iff hw hx ha).mp ht with ht_old | rfl | rfl
        · right
          exact list_prefix_antisymm htβ ((isClosestDescendant_iff.mp hcd).2.2.1 t ht_old hgat)
        · exfalso
          have h1 := htβ.length_le
          have h2 := hβ_old.isInfix.length_le
          simp only [List.length_cons] at h1
          omega
        · exact Or.inl rfl
      rw [← revSent_append_singleton] at hchild
      obtain ⟨d₁, d₂, hdne, hd1, hd2⟩ := hasTwoSigmaWLinks_iff.mp hu2
      have hβ_wlink : ∀ z, HasSigmaWLink (w ++ [x]) sent (x :: a) z →
          HasSigmaWLink (w ++ [x]) sent β z := by
        intro z hz
        obtain ⟨hz_ne, hzw⟩ := hasSigmaWLink_iff.mp hz
        rw [revSent_append_singleton] at hzw
        exact hasSigmaWLink_iff.mpr ⟨hz_ne, by
          rw [revSent_append_singleton]
          exact (weiner_step_split_hasWLink_iff hw hx ha hcd).mp hzw⟩
      rcases hch β hchild with hno_c | huniq_c
      · exact hno_c (hβ_wlink c huc)
      · have h1 := (hasUniqueSigmaWLink_iff.mp huniq_c).2 d₁ (hβ_wlink d₁ hd1)
        have h2 := (hasUniqueSigmaWLink_iff.mp huniq_c).2 d₂ (hβ_wlink d₂ hd2)
        exact hdne (h1.trans h2.symm)
  · rcases (weiner_step_isSTNode_of_not_mem_iff hxin).mp hu_new with hold | rfl
    · exact hnot_old hold
    · have huc' := (hasSigmaWLink_iff.mp huc).2
      rw [revSent_append_singleton] at huc'
      exact (lem_SREreversed_i (hw.cons hx) hu_new).mp ⟨c, huc'⟩ rfl

/-- Key child-quantifier transport lemma: for any existing node `u` of `ST(revSent w sent)`,
condition (ii) of Lemma 9 over children of `u` in `ST(revSent (w ++ [x]) sent)` is equivalent to
the same condition quantified over the OLD children of `u` in `ST(revSent w sent)`. -/
private theorem child_cond_append_iff {w u : List α} {sent x c : α} (hsent : sent ∉ w)
    (hx : x ≠ sent) (hu : IsSTNode (revSent w sent) u) :
    (∀ β, IsSTChild (revSent (w ++ [x]) sent) u β →
      ¬ HasSigmaWLink (w ++ [x]) sent β c ∨ HasUniqueSigmaWLink (w ++ [x]) sent β c) ↔
    (∀ β, IsSTChild (revSent w sent) u β →
      ¬ HasSigmaWLink (w ++ [x]) sent β c ∨ HasUniqueSigmaWLink (w ++ [x]) sent β c) := by
  have hw := hasUniqueSentinel_revSent hsent
  have hxw := hw.cons hx
  have hleaf_no : ∀ z, ¬ HasSigmaWLink (w ++ [x]) sent (x :: revSent w sent) z := by
    intro z hz
    have hzw := (hasSigmaWLink_iff.mp hz).2
    rw [revSent_append_singleton] at hzw
    exact (lem_SREreversed_i hxw (hasWLink_iff.mp hzw).1).mp ⟨z, hzw⟩ rfl
  have hP_leaf : ¬ HasSigmaWLink (w ++ [x]) sent (x :: revSent w sent) c ∨
      HasUniqueSigmaWLink (w ++ [x]) sent (x :: revSent w sent) c :=
    Or.inl (hleaf_no c)
  by_cases hxin : x ∈ revSent w sent
  · obtain ⟨a, ha, _⟩ := exists_unique_isLowestWLinkAncestor hw hxin
    have hu_new : IsSTNode (x :: revSent w sent) u :=
      (weiner_step_isSTNode_iff hw hx ha).mpr (Or.inl hu)
    by_cases hga_old : IsSTNode (revSent w sent) (x :: a)
    · constructor
      · intro hnew β hch
        obtain ⟨_, hβ_old, huβ, hne, hmin⟩ := isSTChild_iff.mp hch
        apply hnew β
        rw [revSent_append_singleton]
        refine isSTChild_iff.mpr ⟨hu_new, (weiner_step_isSTNode_iff hw hx ha).mpr (Or.inl hβ_old),
          huβ, hne, fun t ht hut htβ => ?_⟩
        rcases (weiner_step_isSTNode_iff hw hx ha).mp ht with ht_old | rfl | rfl
        · exact hmin t ht_old hut htβ
        · exfalso
          have h1 := htβ.length_le; have h2 := hβ_old.isInfix.length_le
          simp only [List.length_cons] at h1; omega
        · exact hmin (x :: a) hga_old hut htβ
      · intro hold β hch
        rw [revSent_append_singleton] at hch
        obtain ⟨_, hβ_new, huβ, hne, hmin⟩ := isSTChild_iff.mp hch
        rcases (weiner_step_isSTNode_iff hw hx ha).mp hβ_new with hβ_old | rfl | rfl
        · exact hold β (isSTChild_iff.mpr ⟨hu, hβ_old, huβ, hne, fun t ht hut htβ =>
            hmin t ((weiner_step_isSTNode_iff hw hx ha).mpr (Or.inl ht)) hut htβ⟩)
        · exact hP_leaf
        · exact hold (x :: a) (isSTChild_iff.mpr ⟨hu, hga_old, huβ, hne, fun t ht hut htβ =>
            hmin t ((weiner_step_isSTNode_iff hw hx ha).mpr (Or.inl ht)) hut htβ⟩)
    · have hga_inf : (x :: a) <:+: revSent w sent :=
        (hasWLink_iff.mp (isLowestWLinkAncestor_iff.mp ha).2.2.1).2
      obtain ⟨β₀, hcd, _⟩ := exists_unique_isClosestDescendant hw hga_inf
      have hβ₀_old : IsSTNode (revSent w sent) β₀ := (isClosestDescendant_iff.mp hcd).1
      have hga_β₀ : (x :: a) <+: β₀ := (isClosestDescendant_iff.mp hcd).2.1
      have hga_new : IsSTNode (x :: revSent w sent) (x :: a) :=
        (weiner_step_isSTNode_iff hw hx ha).mpr (Or.inr (Or.inr rfl))
      have hwl_eq : ∀ z, HasSigmaWLink (w ++ [x]) sent (x :: a) z ↔
          HasSigmaWLink (w ++ [x]) sent β₀ z := by
        intro z
        rw [hasSigmaWLink_iff, hasSigmaWLink_iff, revSent_append_singleton,
          weiner_step_split_hasWLink_iff hw hx ha hcd]
      have hP_eq :
          (¬ HasSigmaWLink (w ++ [x]) sent (x :: a) c ∨
            HasUniqueSigmaWLink (w ++ [x]) sent (x :: a) c) ↔
          (¬ HasSigmaWLink (w ++ [x]) sent β₀ c ∨
            HasUniqueSigmaWLink (w ++ [x]) sent β₀ c) := by
        simp only [hasUniqueSigmaWLink_iff, hwl_eq]
      constructor
      · intro hnew β hch
        obtain ⟨_, hβ_old, huβ, hne, hmin⟩ := isSTChild_iff.mp hch
        by_cases hsplit : u <+: (x :: a) ∧ (x :: a) <+: β
        · have hβ_eq : β = β₀ := by
            have h1 := (isClosestDescendant_iff.mp hcd).2.2.1 β hβ_old hsplit.2
            rcases hmin β₀ hβ₀_old (hsplit.1.trans hga_β₀) h1 with hβ₀u | hβ₀β
            · exfalso
              have := list_prefix_antisymm hsplit.1 (hga_β₀.trans (hβ₀u ▸ List.prefix_refl u))
              exact hga_old (this ▸ hu)
            · exact hβ₀β.symm
          subst hβ_eq
          have hch_ga : IsSTChild (revSent (w ++ [x]) sent) u (x :: a) := by
            rw [revSent_append_singleton]
            refine isSTChild_iff.mpr
              ⟨hu_new, hga_new, hsplit.1, fun heq => hga_old (heq ▸ hu), fun t ht hut htga => ?_⟩
            rcases (weiner_step_isSTNode_iff hw hx ha).mp ht with ht_old | rfl | rfl
            · rcases hmin t ht_old hut (htga.trans hga_β₀) with rfl | rfl
              · exact Or.inl rfl
              · exfalso
                exact hga_old (list_prefix_antisymm hga_β₀ htga ▸ hβ₀_old)
            · exfalso
              have h1 := htga.length_le; have h2 := hga_inf.length_le
              simp only [List.length_cons] at h1 h2; omega
            · exact Or.inr rfl
          exact hP_eq.mp (hnew (x :: a) hch_ga)
        · apply hnew β
          rw [revSent_append_singleton]
          refine isSTChild_iff.mpr ⟨hu_new, (weiner_step_isSTNode_iff hw hx ha).mpr (Or.inl hβ_old),
            huβ, hne, fun t ht hut htβ => ?_⟩
          rcases (weiner_step_isSTNode_iff hw hx ha).mp ht with ht_old | rfl | rfl
          · exact hmin t ht_old hut htβ
          · exfalso
            have h1 := htβ.length_le; have h2 := hβ_old.isInfix.length_le
            simp only [List.length_cons] at h1; omega
          · exact absurd ⟨hut, htβ⟩ hsplit
      · intro hold β hch
        rw [revSent_append_singleton] at hch
        obtain ⟨_, hβ_new, huβ, hne, hmin⟩ := isSTChild_iff.mp hch
        rcases (weiner_step_isSTNode_iff hw hx ha).mp hβ_new with hβ_old | rfl | rfl
        · exact hold β (isSTChild_iff.mpr ⟨hu, hβ_old, huβ, hne, fun t ht hut htβ =>
            hmin t ((weiner_step_isSTNode_iff hw hx ha).mpr (Or.inl ht)) hut htβ⟩)
        · exact hP_leaf
        · have hch_old : IsSTChild (revSent w sent) u β₀ := by
            refine isSTChild_iff.mpr ⟨hu, hβ₀_old, huβ.trans hga_β₀,
              fun heq => hga_old (list_prefix_antisymm huβ (heq ▸ hga_β₀) ▸ hu),
              fun t ht hut htβ₀ => ?_⟩
            rcases List.prefix_or_prefix_of_prefix htβ₀ hga_β₀ with ht_ga | hga_t
            · rcases hmin t ((weiner_step_isSTNode_iff hw hx ha).mpr (Or.inl ht)) hut ht_ga with
                rfl | rfl
              · exact Or.inl rfl
              · exact absurd ht hga_old
            · exact Or.inr
                (list_prefix_antisymm htβ₀ ((isClosestDescendant_iff.mp hcd).2.2.1 t ht hga_t))
          exact hP_eq.mpr (hold β₀ hch_old)
  · have hu_new : IsSTNode (x :: revSent w sent) u :=
      (weiner_step_isSTNode_of_not_mem_iff hxin).mpr (Or.inl hu)
    constructor
    · intro hnew β hch
      obtain ⟨_, hβ_old, huβ, hne, hmin⟩ := isSTChild_iff.mp hch
      apply hnew β
      rw [revSent_append_singleton]
      refine isSTChild_iff.mpr
        ⟨hu_new, (weiner_step_isSTNode_of_not_mem_iff hxin).mpr (Or.inl hβ_old),
          huβ, hne, fun t ht hut htβ => ?_⟩
      rcases (weiner_step_isSTNode_of_not_mem_iff hxin).mp ht with ht_old | rfl
      · exact hmin t ht_old hut htβ
      · exfalso
        have h1 := htβ.length_le; have h2 := hβ_old.isInfix.length_le
        simp only [List.length_cons] at h1; omega
    · intro hold β hch
      rw [revSent_append_singleton] at hch
      obtain ⟨_, hβ_new, huβ, hne, hmin⟩ := isSTChild_iff.mp hch
      rcases (weiner_step_isSTNode_of_not_mem_iff hxin).mp hβ_new with hβ_old | rfl
      · exact hold β (isSTChild_iff.mpr ⟨hu, hβ_old, huβ, hne, fun t ht hut htβ =>
          hmin t ((weiner_step_isSTNode_of_not_mem_iff hxin).mpr (Or.inl ht)) hut htβ⟩)
      · exact hP_leaf

/-- Every proper ancestor `u` of `w` in `ST(w)` has a unique child `β` on the path to `w`. -/
theorem exists_unique_child_prefix_of_proper_prefix {w u : List α} {sent : α}
    (hw : HasUniqueSentinel w sent) (hu : IsSTNode w u) (huw : u <+: w) (hne : u ≠ w) :
    ∃ β : List α, IsSTChild w u β ∧ β <+: w ∧
      ∀ β' : List α, IsSTChild w u β' → β' <+: w → β' = β := by
  obtain ⟨r, hr⟩ := huw
  cases r with
  | nil => exact absurd (by simpa using hr) hne
  | cons c r' =>
    have huc : (u ++ [c]) <+: w := ⟨r', by simpa [List.append_assoc] using hr⟩
    obtain ⟨β, hcd, _⟩ := exists_unique_isClosestDescendant hw huc.isInfix
    have hch : IsSTChild w u β := hcd.isSTChild_of_append hu
    have hβw : β <+: w :=
      (isClosestDescendant_iff.mp hcd).2.2.1 w
        (isSTNode_of_suffix hw.ne_nil (List.suffix_refl w)) huc
    refine ⟨β, hch, hβw, fun β' hch' hβ'w => ?_⟩
    obtain ⟨_, hβ'_node, huβ', hne', hmin'⟩ := isSTChild_iff.mp hch'
    obtain ⟨_, hβ_node, huβ, hneβ, hmin⟩ := isSTChild_iff.mp hch
    rcases List.prefix_or_prefix_of_prefix hβw hβ'w with h1 | h2
    · rcases hmin' β hβ_node huβ h1 with rfl | h
      · exact absurd rfl hneβ
      · exact h.symm
    · rcases hmin β' hβ'_node huβ' h2 with rfl | h
      · exact absurd rfl hne'
      · exact h

/-- If `ν` is the parent of `w` in `ST(w)`, every proper explicit prefix of `w` is a prefix of `ν`.
-/
theorem prefix_of_stParent_of_proper_prefix {w ν u : List α} (hpar : IsSTChild w ν w)
    (hu : IsSTNode w u) (huw : u <+: w) (hne : u ≠ w) : u <+: ν := by
  obtain ⟨_, _, hνw, _, hmin⟩ := isSTChild_iff.mp hpar
  rcases List.prefix_or_prefix_of_prefix huw hνw with h | h
  · exact h
  · rcases hmin u hu h huw with rfl | rfl
    · exact List.prefix_refl u
    · exact absurd rfl hne

/-! ## Lemma 10 (`lem:lefttoright`, `main.tex` lines 573–586) and Lemma 11 (`main.tex` 599–618) -/

/-- **Lemma 10(a)** (`lem:lefttoright`, `main.tex` line 575):
If the parent `ν` of the leaf `λ = revSent w sent` already has an `x`-link (`ν = α`), then
appending `x` to `w` does not change the set of SREs at all. -/
theorem lem_lefttoright_a {w ν : List α} {sent x : α} (hsent : sent ∉ w) (hx : x ≠ sent)
    (hpar : IsSTChild (revSent w sent) ν (revSent w sent)) (hνx : HasSigmaWLink w sent ν x) :
    ∀ p : List α × α, IsSRE (w ++ [x]) p ↔ IsSRE w p := by
  have hw := hasUniqueSentinel_revSent hsent
  have hsent' : sent ∉ w ++ [x] := by simp [hsent, hx.symm]
  intro ⟨u, c⟩
  by_cases hc : c = sent
  · subst hc
    constructor
    · intro h; exact absurd ((isRightExtension_iff.mp (isSRE_iff.mp h).1).2.subset (by simp)) hsent'
    · intro h; exact absurd ((isRightExtension_iff.mp (isSRE_iff.mp h).1).2.subset (by simp)) hsent
  · rw [lem_SRElefttoright hsent' hc, lem_SRElefttoright hsent hc]
    by_cases hu_old : IsSTNode (revSent w sent) u.reverse
    · have hwl_same : ∀ v, IsSTNode (revSent w sent) v → v ≠ revSent w sent →
          ∀ z, HasSigmaWLink (w ++ [x]) sent v z ↔ HasSigmaWLink w sent v z := by
        intro v hv hne z
        rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx hv]
        constructor
        · rintro (h | ⟨rfl, hvr⟩)
          · exact h
          · exact hasSigmaWLink_of_ancestor hνx hv
              (prefix_of_stParent_of_proper_prefix hpar hv hvr hne)
        · exact Or.inl
      have hu_new : IsSTNode (revSent (w ++ [x]) sent) u.reverse := by
        rw [revSent_append_singleton]
        have hxin : x ∈ revSent w sent :=
          (hasWLink_iff.mp (hasSigmaWLink_iff.mp hνx).2).2.subset List.mem_cons_self
        obtain ⟨a, ha, _⟩ := exists_unique_isLowestWLinkAncestor hw hxin
        exact (weiner_step_isSTNode_iff hw hx ha).mpr (Or.inl hu_old)
      by_cases hu_leaf : u.reverse = revSent w sent
      · constructor
        · rintro ⟨_, _, h2, _⟩
          obtain ⟨d₁, d₂, hdne, hd1, hd2⟩ := hasTwoSigmaWLinks_iff.mp h2
          rw [hu_leaf, hasSigmaWLink_append_iff_of_isSTNode hsent hx
            (isSTNode_of_suffix hw.ne_nil (List.suffix_refl _))] at hd1 hd2
          have hleaf_no : ∀ z, ¬ HasSigmaWLink w sent (revSent w sent) z := fun z hz =>
            (lem_SREreversed_i hw (hasWLink_iff.mp (hasSigmaWLink_iff.mp hz).2).1).mp
              ⟨z, (hasSigmaWLink_iff.mp hz).2⟩ rfl
          rcases hd1 with h | ⟨rfl, _⟩
          · exact absurd h (hleaf_no d₁)
          · rcases hd2 with h | ⟨rfl, _⟩
            · exact absurd h (hleaf_no d₂)
            · exact absurd rfl hdne
        · rintro ⟨_, hx_l, _, _⟩
          rw [hu_leaf] at hx_l
          exact absurd rfl
            ((lem_SREreversed_i hw (hasWLink_iff.mp (hasSigmaWLink_iff.mp hx_l).2).1).mp
              ⟨c, (hasSigmaWLink_iff.mp hx_l).2⟩)
      · rw [child_cond_append_iff hsent hx hu_old]
        have htwo_eq : HasTwoSigmaWLinks (w ++ [x]) sent u.reverse ↔
            HasTwoSigmaWLinks w sent u.reverse := by
          simp only [hasTwoSigmaWLinks_iff, hwl_same u.reverse hu_old hu_leaf]
        have hch_eq :
            (∀ β, IsSTChild (revSent w sent) u.reverse β →
              ¬ HasSigmaWLink (w ++ [x]) sent β c ∨ HasUniqueSigmaWLink (w ++ [x]) sent β c) ↔
            (∀ β, IsSTChild (revSent w sent) u.reverse β →
              ¬ HasSigmaWLink w sent β c ∨ HasUniqueSigmaWLink w sent β c) := by
          refine forall_congr' fun β => imp_congr_right fun hch => ?_
          by_cases hβ_leaf : β = revSent w sent
          · subst hβ_leaf
            have hleaf_old : ∀ z, ¬ HasSigmaWLink w sent (revSent w sent) z := fun z hz =>
              (lem_SREreversed_i hw (hasWLink_iff.mp (hasSigmaWLink_iff.mp hz).2).1).mp
                ⟨z, (hasSigmaWLink_iff.mp hz).2⟩ rfl
            have hleaf_new : ∀ z, HasSigmaWLink (w ++ [x]) sent (revSent w sent) z ↔ z = x := by
              intro z
              rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx
                (isSTNode_of_suffix hw.ne_nil (List.suffix_refl _))]
              simp [hleaf_old]
            constructor
            · intro _; exact Or.inl (hleaf_old c)
            · intro _
              by_cases hcx : c = x
              · subst hcx
                exact Or.inr (hasUniqueSigmaWLink_iff.mpr
                  ⟨(hleaf_new c).mpr rfl, fun z hz => (hleaf_new z).mp hz⟩)
              · exact Or.inl (by rw [hleaf_new]; exact hcx)
          · have hβ_old := (isSTChild_iff.mp hch).2.1
            simp only [hasUniqueSigmaWLink_iff, hwl_same β hβ_old hβ_leaf]
        simp only [hu_new, hu_old, true_and, hwl_same u.reverse hu_old hu_leaf, htwo_eq, hch_eq]
    · constructor
      · intro h
        have hsre : IsSRE (w ++ [x]) (u, c) := (lem_SRElefttoright hsent' hc).mpr h
        have hnot := not_isSRE_append_of_not_old_node hsent hx hc hu_old
        rw [List.reverse_reverse] at hnot
        exact absurd hsre hnot
      · rintro ⟨h, _⟩; exact absurd h hu_old

/-- `μ` is the unique lowest proper ancestor of `ν` with `≥ 2` `Σ`-W-links whose child `ch` on the
path to `λ` has a single `Σ`-W-link `y` (`main.tex` lines 583, 631). -/
def IsOpBTarget (w : List α) (sent : α) (ν μ ch : List α) (y : α) : Prop :=
  IsSTNode (revSent w sent) μ ∧ HasTwoSigmaWLinks w sent μ ∧
    IsSTChild (revSent w sent) μ ch ∧ ch <+: ν ∧ HasUniqueSigmaWLink w sent ch y

theorem isOpBTarget_iff {w ν μ ch : List α} {sent y : α} :
    IsOpBTarget w sent ν μ ch y ↔
      IsSTNode (revSent w sent) μ ∧ HasTwoSigmaWLinks w sent μ ∧
        IsSTChild (revSent w sent) μ ch ∧ ch <+: ν ∧ HasUniqueSigmaWLink w sent ch y :=
  Iff.rfl

/-- Uniqueness of the Operation (B) target `(μ, ch, y)`: whenever `IsOpBTarget w sent ν μ₁ ch₁ y₁`
and `IsOpBTarget w sent ν μ₂ ch₂ y₂`, we have `μ₁ = μ₂`, `ch₁ = ch₂`, and `y₁ = y₂`. -/
theorem IsOpBTarget.unique {w ν μ₁ ch₁ μ₂ ch₂ : List α} {sent y₁ y₂ : α}
    (hsent : sent ∉ w) (hpar : IsSTChild (revSent w sent) ν (revSent w sent))
    (h1 : IsOpBTarget w sent ν μ₁ ch₁ y₁) (h2 : IsOpBTarget w sent ν μ₂ ch₂ y₂) :
    μ₁ = μ₂ ∧ ch₁ = ch₂ ∧ y₁ = y₂ := by
  obtain ⟨hμ1, h2_1, hch1, hch1_ν, hu1⟩ := isOpBTarget_iff.mp h1
  obtain ⟨hμ2, h2_2, hch2, hch2_ν, hu2⟩ := isOpBTarget_iff.mp h2
  have hμ1_ν : μ₁ <+: ν := (isSTChild_iff.mp hch1).2.2.1.trans hch1_ν
  have hμ2_ν : μ₂ <+: ν := (isSTChild_iff.mp hch2).2.2.1.trans hch2_ν
  have hμ_eq : μ₁ = μ₂ := by
    rcases List.prefix_or_prefix_of_prefix hμ1_ν hμ2_ν with h12 | h21
    · by_cases heq : μ₁ = μ₂
      · exact heq
      · exfalso
        have hch1_μ2 : ch₁ <+: μ₂ := by
          rcases List.prefix_or_prefix_of_prefix hch1_ν hμ2_ν with h | h
          · exact h
          · rcases (isSTChild_iff.mp hch1).2.2.2.2 μ₂ hμ2 h12 h with rfl | rfl
            · exact absurd rfl heq
            · exact List.prefix_refl _
        have hch1_2 := hasTwoSigmaWLinks_of_ancestor h2_2 (isSTChild_iff.mp hch1).2.1 hch1_μ2
        obtain ⟨a, b, hab, ha, hb⟩ := hasTwoSigmaWLinks_iff.mp hch1_2
        exact hab (((hasUniqueSigmaWLink_iff.mp hu1).2 a ha).trans
          ((hasUniqueSigmaWLink_iff.mp hu1).2 b hb).symm)
    · by_cases heq : μ₁ = μ₂
      · exact heq
      · exfalso
        have hch2_μ1 : ch₂ <+: μ₁ := by
          rcases List.prefix_or_prefix_of_prefix hch2_ν hμ1_ν with h | h
          · exact h
          · rcases (isSTChild_iff.mp hch2).2.2.2.2 μ₁ hμ1 h21 h with rfl | rfl
            · exact absurd rfl heq
            · exact List.prefix_refl _
        have hch2_2 := hasTwoSigmaWLinks_of_ancestor h2_1 (isSTChild_iff.mp hch2).2.1 hch2_μ1
        obtain ⟨a, b, hab, ha, hb⟩ := hasTwoSigmaWLinks_iff.mp hch2_2
        exact hab (((hasUniqueSigmaWLink_iff.mp hu2).2 a ha).trans
          ((hasUniqueSigmaWLink_iff.mp hu2).2 b hb).symm)
  subst hμ_eq
  have hν_r := (isSTChild_iff.mp hpar).2.2.1
  have hμ_ne_r : μ₁ ≠ revSent w sent := by
    intro heq
    have h2' := hμ1_ν.length_le
    have hν_lt : ν.length < (revSent w sent).length := by
      rcases Nat.lt_or_eq_of_le hν_r.length_le with h | h
      · exact h
      · exact absurd (list_prefix_eq_of_length_eq hν_r h) (isSTChild_iff.mp hpar).2.2.2.1
    rw [heq] at h2'
    omega
  obtain ⟨β, _, _, hβ_uniq⟩ :=
    exists_unique_child_prefix_of_proper_prefix (hasUniqueSentinel_revSent hsent) hμ1
      (hμ1_ν.trans hν_r) hμ_ne_r
  have hch_eq : ch₁ = ch₂ :=
    (hβ_uniq ch₁ hch1 (hch1_ν.trans hν_r)).trans (hβ_uniq ch₂ hch2 (hch2_ν.trans hν_r)).symm
  subst hch_eq
  exact ⟨rfl, rfl, (hasUniqueSigmaWLink_iff.mp hu2).2 y₁ (hasUniqueSigmaWLink_iff.mp hu1).1⟩

/-- **Lemma 10(b)–(d) and Lemma 11 (exact completeness)** (`lem:lefttoright`,
`main.tex` lines 579–615):
When `w ≠ []`, `sent ∉ w`, `x ≠ sent`, and the parent `ν` of `λ = revSent w sent` does NOT have an
`x`-link (`ν ≠ α`, covering both `x ∈ w` with `ν ≠ α` and `x ∉ w`):
1. `(ν.reverse, x)` is a new SRE of `w ++ [x]`.
2. If `ν` had a unique `Σ`-W-link `y`, then `(ν.reverse, y)` is also a new SRE of `w ++ [x]`.
3. If `α` is the lowest `x`-link ancestor of `λ` (when `x ∈ w`), `(α.reverse, x)` is NOT an SRE
   of `w ++ [x]`.
4. If `(μ, ch, y)` satisfies `IsOpBTarget w sent ν μ ch y`, then `(μ.reverse, y)` is NOT an SRE of
   `w ++ [x]`.
5. **Completeness (Lemma 11)**: these are the ONLY additions and deletions to `S_r(w)`! -/
theorem lem_lefttoright_complete {w ν : List α} {sent x : α} (hsent : sent ∉ w) (hw_ne : w ≠ [])
    (hx : x ≠ sent) (hpar : IsSTChild (revSent w sent) ν (revSent w sent))
    (hν_not_x : ¬ HasSigmaWLink w sent ν x) :
    ∀ p : List α × α,
      IsSRE (w ++ [x]) p ↔
        (p = (ν.reverse, x)) ∨
        (p.1 = ν.reverse ∧ HasUniqueSigmaWLink w sent ν p.2) ∨
        (IsSRE w p ∧
          ¬ (p.2 = x ∧ IsLowestWLinkAncestor (revSent w sent) x p.1.reverse) ∧
          ¬ (∃ ch, IsOpBTarget w sent ν p.1.reverse ch p.2)) := by
  have hw := hasUniqueSentinel_revSent hsent
  have hsent' : sent ∉ w ++ [x] := by simp [hsent, hx.symm]
  have hν_old : IsSTNode (revSent w sent) ν := (isSTChild_iff.mp hpar).1
  have hν_r : ν <+: revSent w sent := (isSTChild_iff.mp hpar).2.2.1
  have hν_ne_r : ν ≠ revSent w sent := (isSTChild_iff.mp hpar).2.2.2.1
  have hν_has_wl : ∃ y₀, HasSigmaWLink w sent ν y₀ :=
    exists_hasSigmaWLink_of_ne_revSent hsent hw_ne hν_old hν_ne_r
  have hleaf_old : ∀ z, ¬ HasSigmaWLink w sent (revSent w sent) z := fun z hz =>
    (lem_SREreversed_i hw (hasWLink_iff.mp (hasSigmaWLink_iff.mp hz).2).1).mp
      ⟨z, (hasSigmaWLink_iff.mp hz).2⟩ rfl
  have hleaf_new : ∀ z, HasSigmaWLink (w ++ [x]) sent (revSent w sent) z ↔ z = x := by
    intro z
    rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx
      (isSTNode_of_suffix hw.ne_nil (List.suffix_refl _))]
    simp [hleaf_old]
  have hold_to_new : ∀ u, IsSTNode (revSent w sent) u → IsSTNode (revSent (w ++ [x]) sent) u := by
    intro u hu
    rw [revSent_append_singleton]
    by_cases hxin : x ∈ revSent w sent
    · obtain ⟨a, ha, _⟩ := exists_unique_isLowestWLinkAncestor hw hxin
      exact (weiner_step_isSTNode_iff hw hx ha).mpr (Or.inl hu)
    · exact (weiner_step_isSTNode_of_not_mem_iff hxin).mpr (Or.inl hu)
  -- Helper: `HasSigmaWLink w sent u x` with `u <+: ν` and child `β₀` of `u` on path to `r` having
  -- `¬ HasSigmaWLink w sent β₀ x` characterizes `IsLowestWLinkAncestor (revSent w sent) x u`!
  have halpha_char : ∀ u β₀, IsSTNode (revSent w sent) u → u <+: revSent w sent →
      IsSTChild (revSent w sent) u β₀ → β₀ <+: revSent w sent →
      (HasSigmaWLink w sent u x ∧ ¬ HasSigmaWLink w sent β₀ x ↔
        IsLowestWLinkAncestor (revSent w sent) x u) := by
    intro u β₀ hu hur hch hβ₀r
    constructor
    · rintro ⟨hux, hβ₀_not⟩
      refine isLowestWLinkAncestor_iff.mpr ⟨hu, hur, (hasSigmaWLink_iff.mp hux).2,
        fun b hb hbr hbx => ?_⟩
      rcases List.prefix_or_prefix_of_prefix hbr hur with h | h
      · exact h
      · by_cases hbu : b = u
        · exact hbu ▸ List.prefix_refl u
        · exfalso
          have hβ₀_b : β₀ <+: b := by
            rcases List.prefix_or_prefix_of_prefix hβ₀r hbr with h1 | h2
            · exact h1
            · rcases (isSTChild_iff.mp hch).2.2.2.2 b hb h h2 with rfl | rfl
              · exact absurd rfl hbu
              · exact List.prefix_refl _
          exact hβ₀_not (hasSigmaWLink_of_ancestor
            (hasSigmaWLink_iff.mpr ⟨hx, hbx⟩) (isSTChild_iff.mp hch).2.1 hβ₀_b)
    · intro ha
      have hux : HasSigmaWLink w sent u x :=
        hasSigmaWLink_iff.mpr ⟨hx, (isLowestWLinkAncestor_iff.mp ha).2.2.1⟩
      refine ⟨hux, fun hβ₀x => ?_⟩
      have hβ₀_u : β₀ <+: u :=
        (isLowestWLinkAncestor_iff.mp ha).2.2.2 β₀ (isSTChild_iff.mp hch).2.1 hβ₀r
          (hasSigmaWLink_iff.mp hβ₀x).2
      exact (isSTChild_iff.mp hch).2.2.2.1
        (list_prefix_antisymm (isSTChild_iff.mp hch).2.2.1 hβ₀_u)
  -- Helper: `(ν.reverse, x)` IS a new SRE.
  have hnew_νx : IsSRE (w ++ [x]) (ν.reverse, x) := by
    rw [lem_SRElefttoright hsent' hx, List.reverse_reverse, child_cond_append_iff hsent hx hν_old]
    have hνx_new : HasSigmaWLink (w ++ [x]) sent ν x :=
      (hasSigmaWLink_append_iff_of_isSTNode hsent hx hν_old).mpr (Or.inr ⟨rfl, hν_r⟩)
    obtain ⟨y₀, hy₀⟩ := hν_has_wl
    have hy₀_ne : y₀ ≠ x := fun heq => hν_not_x (heq ▸ hy₀)
    have hy₀_new : HasSigmaWLink (w ++ [x]) sent ν y₀ :=
      (hasSigmaWLink_append_iff_of_isSTNode hsent hx hν_old).mpr (Or.inl hy₀)
    refine ⟨hold_to_new ν hν_old, hνx_new,
      hasTwoSigmaWLinks_iff.mpr ⟨x, y₀, hy₀_ne.symm, hνx_new, hy₀_new⟩, fun β hch => ?_⟩
    by_cases hβr : β = revSent w sent
    · subst hβr
      exact Or.inr (hasUniqueSigmaWLink_iff.mpr
        ⟨(hleaf_new x).mpr rfl, fun z hz => (hleaf_new z).mp hz⟩)
    · left
      rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx (isSTChild_iff.mp hch).2.1]
      rintro (hβx | ⟨_, hβ_pref⟩)
      · exact hν_not_x (hasSigmaWLink_of_ancestor hβx hν_old (isSTChild_iff.mp hch).2.2.1)
      · rcases (isSTChild_iff.mp hpar).2.2.2.2 β (isSTChild_iff.mp hch).2.1
          (isSTChild_iff.mp hch).2.2.1 hβ_pref with h1 | h2
        · exact (isSTChild_iff.mp hch).2.2.2.1 h1.symm
        · exact hβr h2
  -- Helper: if `HasUniqueSigmaWLink w sent ν y`, then `(ν.reverse, y)` IS a new SRE.
  have hnew_νy : ∀ y, HasUniqueSigmaWLink w sent ν y → IsSRE (w ++ [x]) (ν.reverse, y) := by
    intro y hy_uniq
    have hy_old : HasSigmaWLink w sent ν y := (hasUniqueSigmaWLink_iff.mp hy_uniq).1
    have hy_ne_sent : y ≠ sent := (hasSigmaWLink_iff.mp hy_old).1
    have hyx : y ≠ x := fun heq => hν_not_x (heq ▸ hy_old)
    rw [lem_SRElefttoright hsent' hy_ne_sent, List.reverse_reverse,
      child_cond_append_iff hsent hx hν_old]
    have hνx_new : HasSigmaWLink (w ++ [x]) sent ν x :=
      (hasSigmaWLink_append_iff_of_isSTNode hsent hx hν_old).mpr (Or.inr ⟨rfl, hν_r⟩)
    have hνy_new : HasSigmaWLink (w ++ [x]) sent ν y :=
      (hasSigmaWLink_append_iff_of_isSTNode hsent hx hν_old).mpr (Or.inl hy_old)
    refine ⟨hold_to_new ν hν_old, hνy_new,
      hasTwoSigmaWLinks_iff.mpr ⟨y, x, hyx, hνy_new, hνx_new⟩, fun β hch => ?_⟩
    by_cases hβr : β = revSent w sent
    · subst hβr; left; rw [hleaf_new]; exact hyx
    · have hβ_not_pref : ¬ β <+: revSent w sent := by
        intro hβ_pref
        rcases (isSTChild_iff.mp hpar).2.2.2.2 β (isSTChild_iff.mp hch).2.1
          (isSTChild_iff.mp hch).2.2.1 hβ_pref with h1 | h2
        · exact (isSTChild_iff.mp hch).2.2.2.1 h1.symm
        · exact hβr h2
      by_cases hβy : HasSigmaWLink (w ++ [x]) sent β y
      · right
        refine hasUniqueSigmaWLink_iff.mpr ⟨hβy, fun z hβz => ?_⟩
        rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx (isSTChild_iff.mp hch).2.1] at hβz
        rcases hβz with hβz_old | ⟨_, hβp⟩
        · exact (hasUniqueSigmaWLink_iff.mp hy_uniq).2 z
            (hasSigmaWLink_of_ancestor hβz_old hν_old (isSTChild_iff.mp hch).2.2.1)
        · exact absurd hβp hβ_not_pref
      · exact Or.inl hβy
  -- Main equivalence for `p = (u, c)`!
  intro ⟨u, c⟩
  by_cases hc : c = sent
  · subst hc
    constructor
    · intro h; exact absurd ((isRightExtension_iff.mp (isSRE_iff.mp h).1).2.subset (by simp)) hsent'
    · rintro (h | ⟨_, hu_s⟩ | ⟨h, _⟩)
      · exact absurd (Prod.mk.inj h).2.symm hx
      · exact absurd rfl (hasSigmaWLink_iff.mp (hasUniqueSigmaWLink_iff.mp hu_s).1).1
      · exact absurd ((isRightExtension_iff.mp (isSRE_iff.mp h).1).2.subset (by simp)) hsent
  · by_cases hu_old : IsSTNode (revSent w sent) u.reverse
    · rw [lem_SRElefttoright hsent' hc, lem_SRElefttoright hsent hc,
        child_cond_append_iff hsent hx hu_old]
      set v := u.reverse with hv_def
      have hv_rev : u = v.reverse := by rw [hv_def, List.reverse_reverse]
      by_cases hv_r : v <+: revSent w sent
      · by_cases hv_leaf : v = revSent w sent
        · -- `v = revSent w sent` (leaf): has at most 1 W-link before and after, never an SRE!
          have hno_new : ¬ HasTwoSigmaWLinks (w ++ [x]) sent v := by
            intro h2
            obtain ⟨d₁, d₂, hdne, hd1, hd2⟩ := hasTwoSigmaWLinks_iff.mp h2
            rw [hv_leaf] at hd1 hd2
            exact hdne (((hleaf_new d₁).mp hd1).trans ((hleaf_new d₂).mp hd2).symm)
          have hno_old : ¬ HasTwoSigmaWLinks w sent v := by
            intro h2
            obtain ⟨d₁, _, _, hd1, _⟩ := hasTwoSigmaWLinks_iff.mp h2
            rw [hv_leaf] at hd1
            exact hleaf_old d₁ hd1
          have hne_ν : u ≠ ν.reverse :=
            fun heq => hν_ne_r (by rw [← hv_leaf, hv_def, heq, List.reverse_reverse])
          constructor
          · rintro ⟨_, _, h2, _⟩; exact absurd h2 hno_new
          · rintro (h | ⟨h, _⟩ | ⟨⟨_, _, h2, _⟩, _⟩)
            · exact absurd (Prod.mk.inj h).1 hne_ν
            · exact absurd h hne_ν
            · exact absurd h2 hno_old
        · by_cases hv_ν : v = ν
          · -- `v = ν`!
            have hu_eq : u = ν.reverse := by rw [hv_rev, hv_ν]
            have hnot_alpha : ¬ IsLowestWLinkAncestor (revSent w sent) x v := by
              intro ha
              rw [hv_ν] at ha
              exact hν_not_x (hasSigmaWLink_iff.mpr ⟨hx, (isLowestWLinkAncestor_iff.mp ha).2.2.1⟩)
            have hnot_opB : ¬ ∃ ch, IsOpBTarget w sent ν v ch c := by
              rintro ⟨ch, htarget⟩
              obtain ⟨_, _, hch, hch_ν, _⟩ := isOpBTarget_iff.mp htarget
              rw [hv_ν] at hch
              exact (isSTChild_iff.mp hch).2.2.2.1
                (list_prefix_antisymm (isSTChild_iff.mp hch).2.2.1 hch_ν)
            constructor
            · intro hnew
              by_cases hcx : c = x
              · subst hcx; left; exact Prod.ext hu_eq rfl
              · by_cases hν2 : HasTwoSigmaWLinks w sent ν
                · right; right
                  refine ⟨⟨hu_old, ?_, hv_ν ▸ hν2, ?_⟩, fun h => hcx h.1, hnot_opB⟩
                  · have hvc := hnew.2.1
                    rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx hu_old] at hvc
                    exact hvc.resolve_right (fun h => hcx h.1)
                  · intro β hch
                    by_cases hβr : β = revSent w sent
                    · subst hβr; exact Or.inl (hleaf_old c)
                    · have hβ_not_pref : ¬ β <+: revSent w sent := by
                        intro hβp
                        rw [hv_ν] at hch
                        rcases (isSTChild_iff.mp hpar).2.2.2.2 β (isSTChild_iff.mp hch).2.1
                          (isSTChild_iff.mp hch).2.2.1 hβp with h1 | h2
                        · exact (isSTChild_iff.mp hch).2.2.2.1 h1.symm
                        · exact hβr h2
                      have hβ_wl : ∀ z, HasSigmaWLink (w ++ [x]) sent β z ↔
                        HasSigmaWLink w sent β z := by
                        intro z
                        rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx
                          (isSTChild_iff.mp hch).2.1]
                        simp [hβ_not_pref]
                      have h1 := hnew.2.2.2 β hch
                      simpa only [hasUniqueSigmaWLink_iff, hβ_wl] using h1
                · right; left
                  refine ⟨hu_eq, hasUniqueSigmaWLink_iff.mpr ⟨?_, fun z hz => ?_⟩⟩
                  · have hvc := hnew.2.1
                    rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx hu_old, hv_ν] at hvc
                    exact hvc.resolve_right (fun h => hcx h.1)
                  · by_contra hzc
                    have hvc := hnew.2.1
                    rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx hu_old, hv_ν] at hvc
                    exact hν2 (hasTwoSigmaWLinks_iff.mpr
                      ⟨z, c, hzc, hz, hvc.resolve_right (fun h => hcx h.1)⟩)
            · rintro (h | ⟨_, huniq⟩ | ⟨hold, _, _⟩)
              · cases h
                have hh := (lem_SRElefttoright hsent' hx).mp hnew_νx
                rw [List.reverse_reverse, child_cond_append_iff hsent hx hν_old] at hh
                simpa only [hv_def, List.reverse_reverse] using hh
              · have h := (lem_SRElefttoright hsent' hc).mp (hnew_νy c huniq)
                rw [List.reverse_reverse, child_cond_append_iff hsent hx hν_old] at h
                simpa only [hv_ν] using h
              · obtain ⟨_, hvc_old, hv2_old, hch_old⟩ := hold
                have hcx : c ≠ x := fun heq => hν_not_x (heq ▸ hv_ν ▸ hvc_old)
                refine ⟨hold_to_new v hu_old,
                  (hasSigmaWLink_append_iff_of_isSTNode hsent hx hu_old).mpr (Or.inl hvc_old),
                  ?_, fun β hch => ?_⟩
                · obtain ⟨d₁, d₂, hdne, hd1, hd2⟩ := hasTwoSigmaWLinks_iff.mp hv2_old
                  exact hasTwoSigmaWLinks_iff.mpr ⟨d₁, d₂, hdne,
                    (hasSigmaWLink_append_iff_of_isSTNode hsent hx hu_old).mpr (Or.inl hd1),
                    (hasSigmaWLink_append_iff_of_isSTNode hsent hx hu_old).mpr (Or.inl hd2)⟩
                · by_cases hβr : β = revSent w sent
                  · subst hβr; left; rw [hleaf_new]; exact hcx
                  · have hβ_not_pref : ¬ β <+: revSent w sent := by
                      intro hβp
                      rw [hv_ν] at hch
                      rcases (isSTChild_iff.mp hpar).2.2.2.2 β (isSTChild_iff.mp hch).2.1
                        (isSTChild_iff.mp hch).2.2.1 hβp with h1 | h2
                      · exact (isSTChild_iff.mp hch).2.2.2.1 h1.symm
                      · exact hβr h2
                    have hβ_wl : ∀ z, HasSigmaWLink (w ++ [x]) sent β z ↔
                      HasSigmaWLink w sent β z := by
                      intro z
                      rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx (isSTChild_iff.mp hch).2.1]
                      simp [hβ_not_pref]
                    simpa only [hasUniqueSigmaWLink_iff, hβ_wl] using hch_old β hch
          · -- `v <+: ν` with `v ≠ ν` (proper ancestor of `ν` on the path to `r`).
            have hne_uν : u ≠ ν.reverse :=
              fun heq => hv_ν (by rw [hv_def, heq, List.reverse_reverse])
            obtain ⟨β₀, hch₀, hβ₀r, hβ₀_uniq⟩ :=
              exists_unique_child_prefix_of_proper_prefix hw hu_old hv_r hv_leaf
            have hβ₀_old : IsSTNode (revSent w sent) β₀ := (isSTChild_iff.mp hch₀).2.1
            have hβ₀_ne_r : β₀ ≠ revSent w sent := by
              intro hβ₀_eq
              have h1 := prefix_of_stParent_of_proper_prefix hpar hu_old hv_r hv_leaf
              rcases (isSTChild_iff.mp hch₀).2.2.2.2 ν hν_old h1 (hβ₀_eq ▸ hν_r) with h | h
              · exact hv_ν h.symm
              · exact hν_ne_r (h.trans hβ₀_eq)
            have hβ₀_ν : β₀ <+: ν :=
              prefix_of_stParent_of_proper_prefix hpar hβ₀_old hβ₀r hβ₀_ne_r
            have hβ₀_has_wl : ∃ y₀, HasSigmaWLink w sent β₀ y₀ :=
              exists_hasSigmaWLink_of_ne_revSent hsent hw_ne hβ₀_old hβ₀_ne_r
            -- For every other child `β ≠ β₀` of `v`, `¬ β <+: r`, so its W-links are unchanged.
            have hother_wl : ∀ β, IsSTChild (revSent w sent) v β → β ≠ β₀ →
                ∀ z, HasSigmaWLink (w ++ [x]) sent β z ↔ HasSigmaWLink w sent β z := by
              intro β hch hneβ z
              have hnotp : ¬ β <+: revSent w sent := fun hp => hneβ (hβ₀_uniq β hch hp)
              rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx (isSTChild_iff.mp hch).2.1]
              simp [hnotp]
            by_cases hβ₀x : HasSigmaWLink w sent β₀ x
            · -- `β₀` already had `x`, so `v` also already had `x`: NOTHING changes at `v`!
              have hvx : HasSigmaWLink w sent v x :=
                hasSigmaWLink_of_ancestor hβ₀x hu_old (isSTChild_iff.mp hch₀).2.2.1
              have hnot_alpha : ¬ IsLowestWLinkAncestor (revSent w sent) x v := by
                rw [← halpha_char v β₀ hu_old hv_r hch₀ hβ₀r]
                exact fun h => h.2 hβ₀x
              have hnot_opB : ¬ ∃ ch, IsOpBTarget w sent ν v ch c := by
                rintro ⟨ch, htarget⟩
                obtain ⟨_, _, hch, hch_ν, huniq⟩ := isOpBTarget_iff.mp htarget
                have hcheq : ch = β₀ := hβ₀_uniq ch hch (hch_ν.trans hν_r)
                subst ch
                have hν_wl_le : ∀ z, HasSigmaWLink w sent ν z → HasSigmaWLink w sent β₀ z :=
                  fun z hz => hasSigmaWLink_of_ancestor hz hβ₀_old hβ₀_ν
                obtain ⟨y₀, hy₀⟩ := hν_has_wl
                have hy₀_ne_x : y₀ ≠ x := fun heq => hν_not_x (heq ▸ hy₀)
                have h1 := (hasUniqueSigmaWLink_iff.mp huniq).2 x hβ₀x
                have h2 := (hasUniqueSigmaWLink_iff.mp huniq).2 y₀ (hν_wl_le y₀ hy₀)
                exact hy₀_ne_x (h2.trans h1.symm)
              have hvwl : ∀ z, HasSigmaWLink (w ++ [x]) sent v z ↔ HasSigmaWLink w sent v z := by
                intro z
                rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx hu_old]
                exact ⟨fun h => h.elim id (fun h => h.1 ▸ hvx), Or.inl⟩
              have hβ₀wl : ∀ z, HasSigmaWLink (w ++ [x]) sent β₀ z ↔ HasSigmaWLink w sent β₀ z := by
                intro z
                rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx hβ₀_old]
                exact ⟨fun h => h.elim id (fun h => h.1 ▸ hβ₀x), Or.inl⟩
              have hch_wl : ∀ β, IsSTChild (revSent w sent) v β →
                  ∀ z, HasSigmaWLink (w ++ [x]) sent β z ↔ HasSigmaWLink w sent β z := by
                intro β hch z
                by_cases heq : β = β₀
                · subst heq; exact hβ₀wl z
                · exact hother_wl β hch heq z
              have hsame :
                  (IsSTNode (revSent (w ++ [x]) sent) v ∧ HasSigmaWLink (w ++ [x]) sent v c ∧
                    HasTwoSigmaWLinks (w ++ [x]) sent v ∧
                    ∀ β, IsSTChild (revSent w sent) v β →
                      ¬ HasSigmaWLink (w ++ [x]) sent β c ∨
                        HasUniqueSigmaWLink (w ++ [x]) sent β c) ↔
                  (IsSTNode (revSent w sent) v ∧ HasSigmaWLink w sent v c ∧
                    HasTwoSigmaWLinks w sent v ∧
                    ∀ β, IsSTChild (revSent w sent) v β →
                      ¬ HasSigmaWLink w sent β c ∨ HasUniqueSigmaWLink w sent β c) := by
                simp only [hold_to_new v hu_old, hu_old, true_and, hvwl, hasTwoSigmaWLinks_iff]
                refine and_congr_right fun _ => and_congr_right fun _ =>
                  forall_congr' fun β => imp_congr_right fun hch => ?_
                simp only [hasUniqueSigmaWLink_iff, hch_wl β hch]
              rw [hsame]
              constructor
              · intro h; exact Or.inr (Or.inr ⟨h, fun ha => hnot_alpha ha.2, hnot_opB⟩)
              · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
                · exact absurd (Prod.mk.inj h).1 hne_uν
                · exact absurd h hne_uν
                · exact h
            · -- `¬ HasSigmaWLink w sent β₀ x`: `β₀` gains `x` AND already has `y₀ ≠ x`!
              obtain ⟨y₀, hy₀⟩ := hβ₀_has_wl
              have hy₀_ne_x : y₀ ≠ x := fun heq => hβ₀x (heq ▸ hy₀)
              have hβ₀x_new : HasSigmaWLink (w ++ [x]) sent β₀ x :=
                (hasSigmaWLink_append_iff_of_isSTNode hsent hx hβ₀_old).mpr (Or.inr ⟨rfl, hβ₀r⟩)
              have hβ₀y₀_new : HasSigmaWLink (w ++ [x]) sent β₀ y₀ :=
                (hasSigmaWLink_append_iff_of_isSTNode hsent hx hβ₀_old).mpr (Or.inl hy₀)
              constructor
              · intro hnew
                right; right
                -- `c` cannot be `x` (else `β₀` has both `x` and `y₀ ≠ x`), nor any W-link of `β₀`
                -- (else `β₀` has both `c` and `x ≠ c`).
                have hcx : c ≠ x := by
                  intro hce
                  subst hce
                  rcases hnew.2.2.2 β₀ hch₀ with hno | huniq
                  · exact hno hβ₀x_new
                  · exact hy₀_ne_x ((hasUniqueSigmaWLink_iff.mp huniq).2 y₀ hβ₀y₀_new)
                have hβ₀_not_c : ¬ HasSigmaWLink w sent β₀ c := by
                  intro hβ₀c
                  have hβ₀c_new : HasSigmaWLink (w ++ [x]) sent β₀ c :=
                    (hasSigmaWLink_append_iff_of_isSTNode hsent hx hβ₀_old).mpr (Or.inl hβ₀c)
                  rcases hnew.2.2.2 β₀ hch₀ with hno | huniq
                  · exact hno hβ₀c_new
                  · exact hcx ((hasUniqueSigmaWLink_iff.mp huniq).2 x hβ₀x_new).symm
                have hvc_old : HasSigmaWLink w sent v c := by
                  have h1 := hnew.2.1
                  rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx hu_old] at h1
                  exact h1.resolve_right (fun h => hcx h.1)
                have hvy₀_old : HasSigmaWLink w sent v y₀ :=
                  hasSigmaWLink_of_ancestor hy₀ hu_old (isSTChild_iff.mp hch₀).2.2.1
                have hcy₀ : c ≠ y₀ := fun heq => hβ₀_not_c (heq ▸ hy₀)
                have hv2_old : HasTwoSigmaWLinks w sent v :=
                  hasTwoSigmaWLinks_iff.mpr ⟨c, y₀, hcy₀, hvc_old, hvy₀_old⟩
                refine ⟨⟨hu_old, hvc_old, hv2_old, fun β hch => ?_⟩, fun h => hcx h.1, ?_⟩
                · by_cases heq : β = β₀
                  · subst heq; exact Or.inl hβ₀_not_c
                  · simpa only [hasUniqueSigmaWLink_iff, hother_wl β hch heq] using hnew.2.2.2 β hch
                · rintro ⟨ch, htarget⟩
                  obtain ⟨_, _, hch, hch_ν, huniq⟩ := isOpBTarget_iff.mp htarget
                  have hcheq : ch = β₀ := hβ₀_uniq ch hch (hch_ν.trans hν_r)
                  subst hcheq
                  exact hβ₀_not_c (hasUniqueSigmaWLink_iff.mp huniq).1
              · rintro (h | ⟨h, _⟩ | ⟨hold, hnot_alpha, hnot_opB⟩)
                · exact absurd (Prod.mk.inj h).1 hne_uν
                · exact absurd h hne_uν
                · obtain ⟨_, hvc_old, hv2_old, hch_old⟩ := hold
                  have hcx : c ≠ x := by
                    intro hce
                    subst hce
                    exact hnot_alpha ⟨rfl, (halpha_char v β₀ hu_old hv_r hch₀ hβ₀r).mp ⟨hvc_old,
                      hβ₀x⟩⟩
                  have hβ₀_not_c : ¬ HasSigmaWLink w sent β₀ c := by
                    intro hβ₀c
                    rcases hch_old β₀ hch₀ with hno | huniq
                    · exact hno hβ₀c
                    · exact hnot_opB ⟨β₀, isOpBTarget_iff.mpr ⟨hu_old, hv2_old, hch₀, hβ₀_ν, huniq⟩⟩
                  refine ⟨hold_to_new v hu_old,
                    (hasSigmaWLink_append_iff_of_isSTNode hsent hx hu_old).mpr (Or.inl hvc_old),
                    ?_, fun β hch => ?_⟩
                  · obtain ⟨d₁, d₂, hdne, hd1, hd2⟩ := hasTwoSigmaWLinks_iff.mp hv2_old
                    exact hasTwoSigmaWLinks_iff.mpr ⟨d₁, d₂, hdne,
                      (hasSigmaWLink_append_iff_of_isSTNode hsent hx hu_old).mpr (Or.inl hd1),
                      (hasSigmaWLink_append_iff_of_isSTNode hsent hx hu_old).mpr (Or.inl hd2)⟩
                  · by_cases heq : β = β₀
                    · subst heq
                      left
                      rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx hβ₀_old]
                      rintro (h | ⟨h, _⟩)
                      · exact hβ₀_not_c h
                      · exact hcx h
                    · simpa only [hasUniqueSigmaWLink_iff, hother_wl β hch heq] using hch_old β hch
      · -- `¬ v <+: revSent w sent`: neither `v` nor any child `β` of `v` is a prefix of `r`!
        have hne_uν : u ≠ ν.reverse := fun heq =>
          hv_r (by rw [hv_def, heq, List.reverse_reverse]; exact hν_r)
        have hnot_alpha : ¬ IsLowestWLinkAncestor (revSent w sent) x v := fun ha =>
          hv_r (isLowestWLinkAncestor_iff.mp ha).2.1
        have hnot_opB : ¬ ∃ ch, IsOpBTarget w sent ν v ch c := by
          rintro ⟨ch, htarget⟩
          obtain ⟨_, _, hch, hch_ν, _⟩ := isOpBTarget_iff.mp htarget
          exact hv_r ((isSTChild_iff.mp hch).2.2.1.trans (hch_ν.trans hν_r))
        have hvwl : ∀ z, HasSigmaWLink (w ++ [x]) sent v z ↔ HasSigmaWLink w sent v z := by
          intro z
          rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx hu_old]
          simp [hv_r]
        have hch_wl : ∀ β, IsSTChild (revSent w sent) v β →
            ∀ z, HasSigmaWLink (w ++ [x]) sent β z ↔ HasSigmaWLink w sent β z := by
          intro β hch z
          have hβ_not_r : ¬ β <+: revSent w sent := fun hβr =>
            hv_r ((isSTChild_iff.mp hch).2.2.1.trans hβr)
          rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx (isSTChild_iff.mp hch).2.1]
          simp [hβ_not_r]
        have hsame :
            (IsSTNode (revSent (w ++ [x]) sent) v ∧ HasSigmaWLink (w ++ [x]) sent v c ∧
              HasTwoSigmaWLinks (w ++ [x]) sent v ∧
              ∀ β, IsSTChild (revSent w sent) v β →
                ¬ HasSigmaWLink (w ++ [x]) sent β c ∨ HasUniqueSigmaWLink (w ++ [x]) sent β c) ↔
            (IsSTNode (revSent w sent) v ∧ HasSigmaWLink w sent v c ∧
              HasTwoSigmaWLinks w sent v ∧
              ∀ β, IsSTChild (revSent w sent) v β →
                ¬ HasSigmaWLink w sent β c ∨ HasUniqueSigmaWLink w sent β c) := by
          simp only [hold_to_new v hu_old, hu_old, true_and, hvwl, hasTwoSigmaWLinks_iff]
          refine and_congr_right fun _ => and_congr_right fun _ =>
            forall_congr' fun β => imp_congr_right fun hch => ?_
          simp only [hasUniqueSigmaWLink_iff, hch_wl β hch]
        rw [hsame]
        constructor
        · intro h; exact Or.inr (Or.inr ⟨h, fun ha => hnot_alpha ha.2, hnot_opB⟩)
        · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
          · exact absurd (Prod.mk.inj h).1 hne_uν
          · exact absurd h hne_uν
          · exact h
    · -- `¬ IsSTNode (revSent w sent) u.reverse`: never an SRE before or after!
      have hne_uν : u ≠ ν.reverse := fun heq =>
        hu_old (by rw [heq, List.reverse_reverse]; exact hν_old)
      constructor
      · intro hsre
        have hnot := not_isSRE_append_of_not_old_node hsent hx hc hu_old
        rw [List.reverse_reverse] at hnot
        exact absurd hsre hnot
      · rintro (h | ⟨h, _⟩ | ⟨hsre, _⟩)
        · exact absurd (Prod.mk.inj h).1 hne_uν
        · exact absurd h hne_uν
        · exact absurd ((lem_SRElefttoright hsent hc).mp hsre).1 hu_old

/-- **Lemma 10(b)–(d) explicit individual clauses** (`lem:lefttoright`,
`main.tex` lines 579–584). -/
theorem lem_lefttoright_clauses {w ν : List α} {sent x : α} (hsent : sent ∉ w) (hw_ne : w ≠ [])
    (hx : x ≠ sent) (hpar : IsSTChild (revSent w sent) ν (revSent w sent))
    (hν_not_x : ¬ HasSigmaWLink w sent ν x) :
    (¬ IsSRE w (ν.reverse, x) ∧ IsSRE (w ++ [x]) (ν.reverse, x)) ∧
    (∀ y, HasUniqueSigmaWLink w sent ν y →
      ¬ IsSRE w (ν.reverse, y) ∧ IsSRE (w ++ [x]) (ν.reverse, y)) ∧
    (∀ a, IsLowestWLinkAncestor (revSent w sent) x a → ¬ IsSRE (w ++ [x]) (a.reverse, x)) ∧
    (∀ μ ch y, IsOpBTarget w sent ν μ ch y → ¬ IsSRE (w ++ [x]) (μ.reverse, y)) := by
  have hcomp := lem_lefttoright_complete hsent hw_ne hx hpar hν_not_x
  have hsent' : sent ∉ w ++ [x] := by simp [hsent, hx.symm]
  have hν_old : IsSTNode (revSent w sent) ν := (isSTChild_iff.mp hpar).1
  refine ⟨⟨?_, (hcomp (ν.reverse, x)).mpr (Or.inl rfl)⟩, ?_, ?_, ?_⟩
  · intro hsre
    have h := (lem_SRElefttoright hsent hx).mp hsre
    rw [List.reverse_reverse] at h
    exact hν_not_x h.2.1
  · intro y hy
    have hy_ne : y ≠ sent := (hasSigmaWLink_iff.mp (hasUniqueSigmaWLink_iff.mp hy).1).1
    refine ⟨?_, (hcomp (ν.reverse, y)).mpr (Or.inr (Or.inl ⟨rfl, hy⟩))⟩
    intro hsre
    have h := (lem_SRElefttoright hsent hy_ne).mp hsre
    rw [List.reverse_reverse] at h
    obtain ⟨d₁, d₂, hdne, hd1, hd2⟩ := hasTwoSigmaWLinks_iff.mp h.2.2.1
    exact hdne (((hasUniqueSigmaWLink_iff.mp hy).2 d₁ hd1).trans
      ((hasUniqueSigmaWLink_iff.mp hy).2 d₂ hd2).symm)
  · intro a ha hsre
    rcases (hcomp (a.reverse, x)).mp hsre with heq | ⟨heq, huniq⟩ | ⟨_, hno_a, _⟩
    · have haν : a = ν := by
        have := congrArg List.reverse (Prod.mk.inj heq).1
        simpa using this
      subst haν
      exact hν_not_x (hasSigmaWLink_iff.mpr ⟨hx, (isLowestWLinkAncestor_iff.mp ha).2.2.1⟩)
    · exact hν_not_x (hasUniqueSigmaWLink_iff.mp huniq).1
    · exact hno_a ⟨rfl, by simpa using ha⟩
  · intro μ ch y htarget hsre
    obtain ⟨hμ_old, hμ2, hch, hch_ν, huniq⟩ := isOpBTarget_iff.mp htarget
    have hμ_ne_ν : μ ≠ ν := fun heq => by
      subst heq
      exact (isSTChild_iff.mp hch).2.2.2.1
        (list_prefix_antisymm (isSTChild_iff.mp hch).2.2.1 hch_ν)
    rcases (hcomp (μ.reverse, y)).mp hsre with heq | ⟨heq, _⟩ | ⟨_, _, hno_opB⟩
    · have := congrArg List.reverse (Prod.mk.inj heq).1
      exact hμ_ne_ν (by simpa using this)
    · have := congrArg List.reverse heq
      exact hμ_ne_ν (by simpa using this)
    · exact hno_opB ⟨ch, by simpa using htarget⟩

/-- Base case `w = []`: `S_r([]) = ∅` and `S_r([x]) = ∅`. -/
theorem lem_lefttoright_nil (x : α) :
    (∀ p, ¬ IsSRE ([] : List α) p) ∧ (∀ p, ¬ IsSRE [x] p) := by
  refine ⟨fun ⟨u, c⟩ h => ?_, fun ⟨u, c⟩ h => ?_⟩
  · have hlen := (isRightExtension_iff.mp (isSRE_iff.mp h).1).2.length_le
    simp at hlen
  · obtain ⟨c₁, c₂, hne, h1, h2⟩ :=
      isRightMaximal_iff.mp (isRightExtension_iff.mp (isSRE_iff.mp h).1).1
    have hu_nil : u = [] := by
      have := h1.length_le
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hu_nil
    have hc1 : c₁ = x := by simpa using h1
    have hc2 : c₂ = x := by simpa using h2
    exact hne (hc1.trans hc2.symm)

end Papers.arxiv_2604_27548
