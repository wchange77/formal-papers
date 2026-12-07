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

public import Papers.arxiv_2604_27548.LeftToRight
public import Papers.arxiv_2604_27548.SuffixTreeEuler
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Left-to-Right Maintenance: Cardinality Bounds, Lemma 12, Operation (B), and Leftmost SSS

This module formalizes Section 4.2.2 of Köppl and Kucherov, *Smallest suffixient set maintenance
in near-real-time* (`arXiv:2604.27548`, `main.tex` lines 618–669):
the cardinality bound `χ(w) ≤ χ(w ++ [x]) ≤ χ(w) + 2` (Cenzato et al. Lemma 2), the explicit
coloring cover invariant `D ⊆ M` for Operation (B), the concrete counterexample and sharp repair
for Lemma 12 (`lem:explicitmark`), Operation (B) via 1-color Euler tour and Lemma 2, and the
invariant start-distance maintenance of the canonical leftmost SSS (`leftmostSSS`).

## Main definitions

* `Papers.arxiv_2604_27548.IsExplicitColorCover`: explicit coloring invariant `D ⊆ M` for
  Operation (B) (`main.tex` line 643).
* `Papers.arxiv_2604_27548.rightmostStartDist`: start-distance coordinate in `ST(revSent w sent)`
  whose value at `W_c(u.reverse)` equals the `0`-indexed leftmost end position of `u ++ [c]` in `w`.

## Main results

* `chi_append_bounds`: `χ(w) ≤ χ(w ++ [x]) ≤ χ(w) + 2` (`main.tex` line 618).
* `lem_explicitmark_unguarded_counterexample` and `lem_explicitmark`: concrete counterexample to
  the unguarded literal statement of **Lemma 12** (`lem:explicitmark`, `main.tex` line 651) when
  `ν = α` has a single W-link, together with the repaired theorem guarding explicit coloring by
  `¬ HasSigmaWLink w sent ν x` (equivalently `ν ≠ α`).
* `opB_eq_euler_lca`: Operation (B) (`main.tex` lines 631–657) via 1-color Euler tour + Lemma 2.
* `rightmostStartDist_cons_eq`, `rightmostStartDist_of_isClosestDescendant`,
  `rightmostStartDist_new_leaf`, `leftmostEndPos?_eq_rightmostStartDist_target`,
  `card_leftmostSSS`: leftmost SSS maintenance via hard/soft W-link targets (`main.tex` 659–665).
-/

public section

namespace Papers.arxiv_2604_27548

universe u

variable {α : Type u}

private theorem list_prefix_eq_of_length_eq' {a b : List α} (h : a <+: b)
    (hl : a.length = b.length) : a = b := by
  obtain ⟨r, rfl⟩ := h
  rw [List.length_append] at hl
  have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [hr]

private theorem list_prefix_antisymm' {a b : List α} (h1 : a <+: b) (h2 : b <+: a) : a = b :=
  list_prefix_eq_of_length_eq' h1 (le_antisymm h1.length_le h2.length_le)

/-! ## Finset cardinality bounds (`main.tex` line 618, Cenzato et al. Lemma 2) -/

section DecidableCardinality

variable [DecidableEq α]

/-- **Left-to-right cardinality bound** (`main.tex` line 618): appending any character `x` to `w`
satisfies `χ(w) ≤ χ(w ++ [x]) ≤ χ(w) + 2` (for any fresh sentinel `sent ∉ w`, `x ≠ sent`). -/
theorem chi_append_bounds {w : List α} {sent x : α} (hsent : sent ∉ w) (hx : x ≠ sent) :
    chi w ≤ chi (w ++ [x]) ∧ chi (w ++ [x]) ≤ chi w + 2 := by
  by_cases hw_nil : w = []
  · subst hw_nil
    obtain ⟨h0, h1⟩ := lem_lefttoright_nil x
    have hs0 : sreFinset ([] : List α) = ∅ := by ext p; simp [mem_sreFinset_iff, h0]
    have hs1 : sreFinset [x] = ∅ := by ext p; simp [mem_sreFinset_iff, h1]
    rw [List.nil_append, chi_eq_card, chi_eq_card, hs0, hs1]; simp
  · have hw := hasUniqueSentinel_revSent hsent
    have hr_ne_nil : revSent w sent ≠ [] := hw.ne_nil
    have hr_node : IsSTNode (revSent w sent) (revSent w sent) :=
      isSTNode_of_suffix hr_ne_nil (List.suffix_refl _)
    obtain ⟨ν, hpar, _⟩ := exists_unique_stParent hr_node hr_ne_nil
    by_cases hνx : HasSigmaWLink w sent ν x
    · have hset : sreFinset (w ++ [x]) = sreFinset w := by
        ext p
        simp only [mem_sreFinset_iff, lem_lefttoright_a hsent hx hpar hνx]
      rw [chi_eq_card, chi_eq_card, hset]; omega
    · have hcomp := lem_lefttoright_complete hsent hw_nil hx hpar hνx
      have hclauses := lem_lefttoright_clauses hsent hw_nil hx hpar hνx
      classical
      have hdel_α_card : ∀ S : Finset (List α × α),
          (∀ p ∈ S, p.2 = x ∧ IsLowestWLinkAncestor (revSent w sent) x p.1.reverse) →
          S.card ≤ 1 := by
        intro S hS
        rw [Finset.card_le_one]
        intro p₁ hp₁ p₂ hp₂
        obtain ⟨h1c, h1a⟩ := hS p₁ hp₁
        obtain ⟨h2c, h2a⟩ := hS p₂ hp₂
        have hxin : x ∈ revSent w sent :=
          (hasWLink_iff.mp (isLowestWLinkAncestor_iff.mp h1a).2.2.1).2.subset List.mem_cons_self
        obtain ⟨a, _, ha_uniq⟩ := exists_unique_isLowestWLinkAncestor hw hxin
        have heq1 : p₁.1.reverse = a := ha_uniq _ h1a
        have heq2 : p₂.1.reverse = a := ha_uniq _ h2a
        exact Prod.ext (by have := congrArg List.reverse (heq1.trans heq2.symm); simpa using this)
          (h1c.trans h2c.symm)
      have hdel_μ_card : ∀ S : Finset (List α × α),
          (∀ p ∈ S, ∃ ch, IsOpBTarget w sent ν p.1.reverse ch p.2) → S.card ≤ 1 := by
        intro S hS
        rw [Finset.card_le_one]
        intro p₁ hp₁ p₂ hp₂
        obtain ⟨ch₁, h1⟩ := hS p₁ hp₁
        obtain ⟨ch₂, h2⟩ := hS p₂ hp₂
        obtain ⟨hμ, _, hy⟩ := IsOpBTarget.unique hsent hpar h1 h2
        exact Prod.ext (by have := congrArg List.reverse hμ; simpa using this) hy
      let Delα := (sreFinset w).filter (fun p =>
        p.2 = x ∧ IsLowestWLinkAncestor (revSent w sent) x p.1.reverse)
      let Delμ := (sreFinset w).filter (fun p =>
        ∃ ch, IsOpBTarget w sent ν p.1.reverse ch p.2)
      let Surv := (sreFinset w) \ (Delα ∪ Delμ)
      have hDelα_le : Delα.card ≤ 1 :=
        hdel_α_card Delα fun p hp => (Finset.mem_filter.mp hp).2
      have hDelμ_le : Delμ.card ≤ 1 :=
        hdel_μ_card Delμ fun p hp => (Finset.mem_filter.mp hp).2
      have hSurv_sub : Surv ⊆ sreFinset w := Finset.sdiff_subset
      have hSurv_add : (sreFinset w).card ≤ Surv.card + Delα.card + Delμ.card := by
        have h1 : sreFinset w ⊆ Surv ∪ (Delα ∪ Delμ) := by
          intro p hp
          by_cases h : p ∈ Delα ∪ Delμ
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_union_le Surv (Delα ∪ Delμ)
        have h4 := Finset.card_union_le Delα Delμ
        omega
      by_cases hν_uniq : ∃ y, HasUniqueSigmaWLink w sent ν y
      · obtain ⟨y, hy⟩ := hν_uniq
        have hyx : y ≠ x := fun heq => hνx (heq ▸ (hasUniqueSigmaWLink_iff.mp hy).1)
        have hset : sreFinset (w ++ [x]) = insert (ν.reverse, x) (insert (ν.reverse, y) Surv) := by
          ext p
          simp only [Surv, Delα, Delμ, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union,
            Finset.mem_filter, mem_sreFinset_iff, hcomp]
          constructor
          · rintro (rfl | ⟨h1, hu2⟩ | ⟨hsre, hna, hnm⟩)
            · exact Or.inl rfl
            · right; left
              have hpeq : p.2 = y :=
                (hasUniqueSigmaWLink_iff.mp hy).2 p.2 (hasUniqueSigmaWLink_iff.mp hu2).1
              exact Prod.ext h1 hpeq
            · right; right; exact ⟨hsre, by tauto⟩
          · rintro (rfl | rfl | ⟨hsre, hnot⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨rfl, hy⟩)
            · exact Or.inr (Or.inr ⟨hsre, fun h => hnot (Or.inl ⟨hsre, h⟩),
                fun h => hnot (Or.inr ⟨hsre, h⟩)⟩)
        have hnot_y : (ν.reverse, y) ∉ Surv := fun h =>
          (hclauses.2.1 y hy).1 (mem_sreFinset_iff.mp (hSurv_sub h))
        have hnot_x : (ν.reverse, x) ∉ insert (ν.reverse, y) Surv := by
          simp only [Finset.mem_insert, Prod.mk.injEq, not_or]
          exact ⟨fun h => hyx h.2.symm, fun h => hclauses.1.1 (mem_sreFinset_iff.mp (hSurv_sub h))⟩
        have hcard : chi (w ++ [x]) = Surv.card + 2 := by
          rw [chi_eq_card, hset, Finset.card_insert_of_notMem hnot_x,
            Finset.card_insert_of_notMem hnot_y]
        have hSurv_le : Surv.card ≤ (sreFinset w).card := Finset.card_le_card hSurv_sub
        rw [hcard, chi_eq_card]
        omega
      · have hDelμ_empty : Delμ = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨ch, htarget⟩ := (Finset.mem_filter.mp hp).2
          obtain ⟨_, _, hch, hch_ν, huniq⟩ := isOpBTarget_iff.mp htarget
          obtain ⟨y₀, hy₀⟩ := exists_hasSigmaWLink_of_ne_revSent hsent hw_nil
            (isSTChild_iff.mp hpar).1 (isSTChild_iff.mp hpar).2.2.2.1
          apply hν_uniq
          refine ⟨y₀, hasUniqueSigmaWLink_iff.mpr ⟨hy₀, fun z hz => ?_⟩⟩
          have h1 := (hasUniqueSigmaWLink_iff.mp huniq).2 y₀
            (hasSigmaWLink_of_ancestor hy₀ (isSTChild_iff.mp hch).2.1 hch_ν)
          have h2 := (hasUniqueSigmaWLink_iff.mp huniq).2 z
            (hasSigmaWLink_of_ancestor hz (isSTChild_iff.mp hch).2.1 hch_ν)
          exact h2.trans h1.symm
        have hset : sreFinset (w ++ [x]) = insert (ν.reverse, x) Surv := by
          ext p
          simp only [Surv, Delα, Delμ, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union,
            Finset.mem_filter, mem_sreFinset_iff, hcomp]
          constructor
          · rintro (rfl | ⟨_, hu2⟩ | ⟨hsre, hna, hnm⟩)
            · exact Or.inl rfl
            · exact absurd ⟨p.2, hu2⟩ hν_uniq
            · right; exact ⟨hsre, by tauto⟩
          · rintro (rfl | ⟨hsre, hnot⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hsre, fun h => hnot (Or.inl ⟨hsre, h⟩),
                fun h => hnot (Or.inr ⟨hsre, h⟩)⟩)
        have hnot_x : (ν.reverse, x) ∉ Surv := fun h =>
          hclauses.1.1 (mem_sreFinset_iff.mp (hSurv_sub h))
        have hcard : chi (w ++ [x]) = Surv.card + 1 := by
          rw [chi_eq_card, hset, Finset.card_insert_of_notMem hnot_x]
        have hSurv_le : Surv.card ≤ (sreFinset w).card := Finset.card_le_card hSurv_sub
        have hDelμ0 : Delμ.card = 0 := by rw [hDelμ_empty]; simp
        rw [hcard, chi_eq_card]
        omega

end DecidableCardinality

/-! ## Lemma 12 (`lem:explicitmark`, `main.tex` lines 641–657): Counterexample, Repair, and Op (B)
-/

/-- Explicit coloring cover invariant (`main.tex` line 643): `D ⊆ M` (every explicitly colored node
belongs to `M`, i.e., is an explicit node of `ST(revSent w sent)` with `≥ 2` `Σ`-W-links), and
every node `u ∈ M` has a descendant `d ∈ D` (`u <+: d`). -/
def IsExplicitColorCover (w : List α) (sent : α) (D : Set (List α)) : Prop :=
  (∀ d ∈ D, IsSTNode (revSent w sent) d ∧ HasTwoSigmaWLinks w sent d) ∧
  (∀ u : List α, IsSTNode (revSent w sent) u → HasTwoSigmaWLinks w sent u →
    ∃ d ∈ D, u <+: d)

theorem isExplicitColorCover_iff {w : List α} {sent : α} {D : Set (List α)} :
    IsExplicitColorCover w sent D ↔
      (∀ d ∈ D, IsSTNode (revSent w sent) d ∧ HasTwoSigmaWLinks w sent d) ∧
      (∀ u : List α, IsSTNode (revSent w sent) u → HasTwoSigmaWLinks w sent u →
        ∃ d ∈ D, u <+: d) :=
  Iff.rfl

private theorem eq_nil_of_hasTwoSigmaWLinks_baa {u : List Char}
    (h2 : HasTwoSigmaWLinks ['b', 'a', 'a'] '$' u) : u = [] := by
  obtain ⟨c₁, c₂, hne, h1, h2'⟩ := hasTwoSigmaWLinks_iff.mp h2
  have hi1 : (c₁ :: u) <:+: ['a', 'a', 'b', '$'] := by
    have := (hasWLink_iff.mp (hasSigmaWLink_iff.mp h1).2).2
    simpa [revSent_eq] using this
  have hi2 : (c₂ :: u) <:+: ['a', 'a', 'b', '$'] := by
    have := (hasWLink_iff.mp (hasSigmaWLink_iff.mp h2').2).2
    simpa [revSent_eq] using this
  cases u with
  | nil => rfl
  | cons hd tl =>
    exfalso
    -- Every nonempty substring `hd :: tl` of `['a', 'a', 'b', '$']` with a left extension is
    -- preceded by at most one character in `['a', 'a', 'b', '$']`!
    have hprev : ∀ c : Char, (c :: hd :: tl) <:+: ['a', 'a', 'b', '$'] →
        c = 'a' ∧ (hd = 'a' ∨ hd = 'b') := by
      intro c hc
      obtain ⟨l, r, hlr⟩ := hc
      cases l with
      | nil =>
        simp only [List.nil_append, List.cons_append] at hlr
        have h1' := (List.cons.inj hlr).1
        have h2'' := (List.cons.inj (List.cons.inj hlr).2).1
        exact ⟨h1', Or.inl h2''⟩
      | cons e1 l1 =>
        cases l1 with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hlr
          have h1' := (List.cons.inj (List.cons.inj hlr).2).1
          have h2'' := (List.cons.inj (List.cons.inj (List.cons.inj hlr).2).2).1
          exact ⟨h1', Or.inr h2''⟩
        | cons e2 l2 =>
          cases l2 with
          | nil =>
            simp only [List.cons_append, List.nil_append] at hlr
            have hhd := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hlr).2).2).2).1
            -- Then `hd = '$'` so `'$' ∈ hd :: tl`, contradicting `sent ∉ hd :: tl`? Wait:
            -- `c` would be `'b'`, `hd = '$'`, `tl = []`! Check that `'b' :: ['$']` occurs only
            -- once!
            -- Better: handle `l2 = []` directly in `c₁ = c₂`!
            have htl : tl = [] := by
              have := congrArg List.length hlr
              simp only [List.length_cons, List.length_append, List.length_nil] at this
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst htl
            have hns := not_mem_sent_of_hasTwoSigmaWLinks (by decide : '$' ∉ ['b', 'a', 'a']) h2
            simp [hhd] at hns
          | cons e3 l3 =>
            have := congrArg List.length hlr; simp at this; omega
    exact hne ((hprev c₁ hi1).1.trans (hprev c₂ hi2).1.symm)

/-- **Counterexample to the unguarded literal statement of Lemma 12** (`lem:explicitmark`,
`main.tex` line 651): on `w = ['b', 'a', 'a']`, `sent = '$'`, `x = 'a'`, the set `D = {[]}` is a
valid explicit color cover of `M(w, '$')`, and the immediate parent of `λ = ['a', 'a', 'b', '$']`
is `ν = ['a']` (which equals `α` and has only the single W-link `'a'`). Unconditionally inserting
`ν = ['a']` into `D` produces `insert ['a'] {[]}`, which violates `IsExplicitColorCover (w ++ [x])`
because `['a']` still has only one `Σ`-W-link in `w ++ ['a'] = ['b', 'a', 'a', 'a']`. -/
theorem lem_explicitmark_unguarded_counterexample :
    let w : List Char := ['b', 'a', 'a']
    let sent : Char := '$'
    let x : Char := 'a'
    let D : Set (List Char) := {[]}
    sent ∉ w ∧ x ≠ sent ∧
    IsExplicitColorCover w sent D ∧
    IsSTChild (revSent w sent) ['a'] (revSent w sent) ∧
    ['a'] ∉ D ∧
    ¬ IsExplicitColorCover (w ++ [x]) sent (insert ['a'] D) := by
  let w : List Char := ['b', 'a', 'a']
  let sent : Char := '$'
  let x : Char := 'a'
  let D : Set (List Char) := {[]}
  have hsent : sent ∉ w := by decide
  have hx : x ≠ sent := by decide
  have hr : revSent w sent = ['a', 'a', 'b', '$'] := by rw [revSent_eq]; rfl
  have hr' : revSent (w ++ [x]) sent = ['a', 'a', 'a', 'b', '$'] := by rw [revSent_eq]; rfl
  have ha_rm : IsRightMaximal ['a', 'a', 'b', '$'] ['a'] :=
    isRightMaximal_iff.mpr ⟨'a', 'b', by decide, ⟨[], ['b', '$'], rfl⟩, ⟨['a'], ['$'], rfl⟩⟩
  have ha_node : IsSTNode ['a', 'a', 'b', '$'] ['a'] := isSTNode_of_isRightMaximal ha_rm
  have hleaf_node : IsSTNode ['a', 'a', 'b', '$'] ['a', 'a', 'b', '$'] :=
    isSTNode_of_suffix (by decide) (List.suffix_refl _)
  have hcov : IsExplicitColorCover w sent D := by
    refine isExplicitColorCover_iff.mpr ⟨?_, ?_⟩
    · rintro d rfl
      refine ⟨isSTNode_nil _, hasTwoSigmaWLinks_iff.mpr ⟨'a', 'b', by decide,
        hasSigmaWLink_iff.mpr ⟨by decide,
          hasWLink_iff.mpr ⟨isSTNode_nil _, ⟨[], ['a', 'b', '$'], hr.symm⟩⟩⟩,
        hasSigmaWLink_iff.mpr ⟨by decide,
          hasWLink_iff.mpr ⟨isSTNode_nil _, ⟨['a', 'a'], ['$'], hr.symm⟩⟩⟩⟩⟩
    · intro u _ hu2
      have hu_nil : u = [] := eq_nil_of_hasTwoSigmaWLinks_baa hu2
      subst hu_nil
      exact ⟨[], rfl, List.prefix_refl []⟩
  have hpar : IsSTChild (revSent w sent) ['a'] (revSent w sent) := by
    rw [hr]
    refine isSTChild_iff.mpr ⟨ha_node, hleaf_node, ⟨['a', 'b', '$'], rfl⟩, by decide,
      fun t ht hat htr => ?_⟩
    obtain ⟨p, hp⟩ := hat
    obtain ⟨q, hq⟩ := htr
    rw [← hp, List.append_assoc] at hq
    have hlen : p.length + q.length = 3 := by
      have := congrArg List.length hq; simp at this; omega
    cases p with
    | nil => left; simpa using hp.symm
    | cons c1 p1 =>
      cases p1 with
      | nil =>
        have hc1 : c1 = 'a' := by
          simp only [List.cons_append, List.nil_append] at hq
          exact (List.cons.inj (List.cons.inj hq).2).1
        subst hc1
        exfalso
        have ht_eq : t = ['a', 'a'] := by simpa using hp.symm
        subst ht_eq
        rcases isSTNode_iff.mp ht with hnil | hrm | ⟨_, hsuf⟩
        · cases hnil
        · obtain ⟨d₁, d₂, hdne, h1, h2⟩ := isRightMaximal_iff.mp hrm
          have huniq : ∀ d : Char, ['a', 'a', d] <:+: ['a', 'a', 'b', '$'] → d = 'b' := by
            intro d hd
            obtain ⟨l, r, hlr⟩ := hd
            cases l with
            | nil =>
              simp only [List.nil_append, List.cons_append] at hlr
              exact (List.cons.inj (List.cons.inj (List.cons.inj hlr).2).2).1
            | cons e l1 =>
              cases l1 with
              | nil =>
                simp only [List.cons_append, List.nil_append] at hlr
                have := (List.cons.inj (List.cons.inj (List.cons.inj hlr).2).2).1
                exact absurd this (by decide)
              | cons e2 l2 =>
                have := congrArg List.length hlr; simp at this; omega
          exact hdne ((huniq d₁ h1).trans (huniq d₂ h2).symm)
        · obtain ⟨s, hs⟩ := hsuf
          have hlast := congrArg List.getLast? hs
          simp at hlast
      | cons c2 p2 =>
        cases p2 with
        | nil =>
          have h12 : c1 = 'a' ∧ c2 = 'b' := by
            simp only [List.cons_append, List.nil_append] at hq
            exact ⟨(List.cons.inj (List.cons.inj hq).2).1,
              (List.cons.inj (List.cons.inj (List.cons.inj hq).2).2).1⟩
          exfalso
          have ht_eq : t = ['a', 'a', 'b'] := by simp [← hp, h12.1, h12.2]
          subst ht_eq
          rcases isSTNode_iff.mp ht with hnil | hrm | ⟨_, hsuf⟩
          · cases hnil
          · obtain ⟨d₁, d₂, hdne, h1, h2⟩ := isRightMaximal_iff.mp hrm
            have huniq : ∀ d : Char, ['a', 'a', 'b', d] <:+: ['a', 'a', 'b', '$'] → d = '$' := by
              intro d hd
              obtain ⟨l, r, hlr⟩ := hd
              cases l with
              | nil =>
                simp only [List.nil_append, List.cons_append] at hlr
                exact (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hlr).2).2).2).1
              | cons e l1 =>
                have := congrArg List.length hlr; simp at this; omega
            exact hdne ((huniq d₁ h1).trans (huniq d₂ h2).symm)
          · obtain ⟨s, hs⟩ := hsuf
            have hlast := congrArg List.getLast? hs
            simp at hlast
        | cons c3 p3 =>
          have hp3 : p3 = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
          have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
          subst hp3; subst hq0
          right
          rw [← hp]; simpa using hq
  refine ⟨hsent, hx, hcov, hpar, by simp, ?_⟩
  intro hbad
  have h2 := ((isExplicitColorCover_iff.mp hbad).1 ['a'] (Set.mem_insert _ _)).2
  obtain ⟨d₁, d₂, hdne, hd1, hd2⟩ := hasTwoSigmaWLinks_iff.mp h2
  have honly_a : ∀ d : Char, HasSigmaWLink (w ++ [x]) sent ['a'] d → d = 'a' := by
    intro d hd
    have hinf : [d, 'a'] <:+: ['a', 'a', 'a', 'b', '$'] := by
      have := (hasWLink_iff.mp (hasSigmaWLink_iff.mp hd).2).2
      simpa [hr'] using this
    obtain ⟨l, r, hlr⟩ := hinf
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons_append] at hlr
      exact (List.cons.inj hlr).1
    | cons e1 l1 =>
      cases l1 with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hlr
        exact (List.cons.inj (List.cons.inj hlr).2).1
      | cons e2 l2 =>
        cases l2 with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hlr
          have := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hlr).2).2).2).1
          exact absurd this (by decide)
        | cons e3 l3 =>
          cases l3 with
          | nil =>
            simp only [List.cons_append, List.nil_append] at hlr
            have hbad2 := (List.cons.inj
              (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hlr).2).2).2).2).1
            exact absurd hbad2 (by decide)
          | cons e4 l4 =>
            have := congrArg List.length hlr; simp at this; omega
  exact hdne ((honly_a d₁ hd1).trans (honly_a d₂ hd2).symm)

/-- **Repaired Lemma 12** (`lem:explicitmark`, `main.tex` lines 650–653):
Explicitly coloring the immediate parent `ν` of `λ` iff `ν` did not already have an `x`-link
(`¬ HasSigmaWLink w sent ν x`, equivalently `ν ≠ α`) preserves the explicit coloring invariant
`IsExplicitColorCover`. -/
theorem lem_explicitmark {w ν : List α} {sent x : α} {D : Set (List α)}
    (hsent : sent ∉ w) (hw_ne : w ≠ []) (hx : x ≠ sent)
    (hpar : IsSTChild (revSent w sent) ν (revSent w sent))
    (hcov : IsExplicitColorCover w sent D) :
    let D' := by classical exact if ¬ HasSigmaWLink w sent ν x then insert ν D else D
    IsExplicitColorCover (w ++ [x]) sent D' := by
  classical
  have hw := hasUniqueSentinel_revSent hsent
  have hxw := hw.cons hx
  have hν_old : IsSTNode (revSent w sent) ν := (isSTChild_iff.mp hpar).1
  have hν_r : ν <+: revSent w sent := (isSTChild_iff.mp hpar).2.2.1
  have hν_ne_r : ν ≠ revSent w sent := (isSTChild_iff.mp hpar).2.2.2.1
  have hold_to_new : ∀ u, IsSTNode (revSent w sent) u → IsSTNode (revSent (w ++ [x]) sent) u := by
    intro u hu
    rw [revSent_append_singleton]
    by_cases hxin : x ∈ revSent w sent
    · obtain ⟨a, ha, _⟩ := exists_unique_isLowestWLinkAncestor hw hxin
      exact (weiner_step_isSTNode_iff hw hx ha).mpr (Or.inl hu)
    · exact (weiner_step_isSTNode_of_not_mem_iff hxin).mpr (Or.inl hu)
  have hmono2 : ∀ u, IsSTNode (revSent w sent) u → HasTwoSigmaWLinks w sent u →
      HasTwoSigmaWLinks (w ++ [x]) sent u := by
    intro u hu h2
    obtain ⟨c₁, c₂, hne, h1, h2'⟩ := hasTwoSigmaWLinks_iff.mp h2
    exact hasTwoSigmaWLinks_iff.mpr ⟨c₁, c₂, hne,
      (hasSigmaWLink_append_iff_of_isSTNode hsent hx hu).mpr (Or.inl h1),
      (hasSigmaWLink_append_iff_of_isSTNode hsent hx hu).mpr (Or.inl h2')⟩
  have hleaf_no2 : ¬ HasTwoSigmaWLinks (w ++ [x]) sent (revSent w sent) := by
    intro h2
    obtain ⟨c₁, c₂, hne, h1, h2'⟩ := hasTwoSigmaWLinks_iff.mp h2
    have hleaf_old : ∀ z, ¬ HasSigmaWLink w sent (revSent w sent) z := fun z hz =>
      (lem_SREreversed_i hw (hasWLink_iff.mp (hasSigmaWLink_iff.mp hz).2).1).mp
        ⟨z, (hasSigmaWLink_iff.mp hz).2⟩ rfl
    rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx
      (isSTNode_of_suffix hw.ne_nil (List.suffix_refl _))] at h1 h2'
    rcases h1 with h | ⟨rfl, _⟩
    · exact hleaf_old c₁ h
    · rcases h2' with h | ⟨rfl, _⟩
      · exact hleaf_old c₂ h
      · exact hne rfl
  have hnewleaf_no2 : ¬ HasTwoSigmaWLinks (w ++ [x]) sent (x :: revSent w sent) := by
    intro h2
    obtain ⟨c₁, _, _, h1, _⟩ := hasTwoSigmaWLinks_iff.mp h2
    have hw1 := (hasSigmaWLink_iff.mp h1).2
    rw [revSent_append_singleton] at hw1
    exact (lem_SREreversed_i hxw (hasWLink_iff.mp hw1).1).mp ⟨c₁, hw1⟩ rfl
  have hcover_old : ∀ (D' : Set (List α)), D ⊆ D' →
      (¬ HasSigmaWLink w sent ν x → ν ∈ D') →
      ∀ u, IsSTNode (revSent w sent) u → HasTwoSigmaWLinks (w ++ [x]) sent u →
        ∃ d ∈ D', u <+: d := by
    intro D' hsub hνD' u hu hu2
    by_cases hu2_old : HasTwoSigmaWLinks w sent u
    · obtain ⟨d, hd, hud⟩ := (isExplicitColorCover_iff.mp hcov).2 u hu hu2_old
      exact ⟨d, hsub hd, hud⟩
    · have hu_ne_r : u ≠ revSent w sent := fun heq => hleaf_no2 (heq ▸ hu2)
      obtain ⟨c₁, c₂, hne, h1, h2'⟩ := hasTwoSigmaWLinks_iff.mp hu2
      rw [hasSigmaWLink_append_iff_of_isSTNode hsent hx hu] at h1 h2'
      have hur : u <+: revSent w sent := by
        rcases h1 with h1_old | ⟨_, h⟩
        · rcases h2' with h2_old | ⟨_, h⟩
          · exact absurd (hasTwoSigmaWLinks_iff.mpr ⟨c₁, c₂, hne, h1_old, h2_old⟩) hu2_old
          · exact h
        · exact h
      have huν : u <+: ν := prefix_of_stParent_of_proper_prefix hpar hu hur hu_ne_r
      by_cases hνx : HasSigmaWLink w sent ν x
      · exfalso
        have hux : HasSigmaWLink w sent u x := hasSigmaWLink_of_ancestor hνx hu huν
        have h1_old : HasSigmaWLink w sent u c₁ := h1.elim id (fun h => h.1 ▸ hux)
        have h2_old : HasSigmaWLink w sent u c₂ := h2'.elim id (fun h => h.1 ▸ hux)
        exact hu2_old (hasTwoSigmaWLinks_iff.mpr ⟨c₁, c₂, hne, h1_old, h2_old⟩)
      · exact ⟨ν, hνD' hνx, huν⟩
  have hcover_all : ∀ (D' : Set (List α)), D ⊆ D' →
      (¬ HasSigmaWLink w sent ν x → ν ∈ D') →
      ∀ u, IsSTNode (revSent (w ++ [x]) sent) u → HasTwoSigmaWLinks (w ++ [x]) sent u →
        ∃ d ∈ D', u <+: d := by
    intro D' hsub hνD' u hu_new hu2
    rw [revSent_append_singleton] at hu_new
    by_cases hxin : x ∈ revSent w sent
    · obtain ⟨a, ha, _⟩ := exists_unique_isLowestWLinkAncestor hw hxin
      rcases (weiner_step_isSTNode_iff hw hx ha).mp hu_new with hu_old | rfl | rfl
      · exact hcover_old D' hsub hνD' u hu_old hu2
      · exact absurd hu2 hnewleaf_no2
      · by_cases hga_old : IsSTNode (revSent w sent) (x :: a)
        · exact hcover_old D' hsub hνD' (x :: a) hga_old hu2
        · have hga_inf : (x :: a) <:+: revSent w sent :=
            (hasWLink_iff.mp (isLowestWLinkAncestor_iff.mp ha).2.2.1).2
          obtain ⟨β, hcd, _⟩ := exists_unique_isClosestDescendant hw hga_inf
          have hβ2 : HasTwoSigmaWLinks (w ++ [x]) sent β := by
            obtain ⟨c₁, c₂, hne, h1, h2'⟩ := hasTwoSigmaWLinks_iff.mp hu2
            refine hasTwoSigmaWLinks_iff.mpr ⟨c₁, c₂, hne, ?_, ?_⟩
            · obtain ⟨hc1, hw1⟩ := hasSigmaWLink_iff.mp h1
              rw [revSent_append_singleton] at hw1
              exact hasSigmaWLink_iff.mpr ⟨hc1, by
                rw [revSent_append_singleton]
                exact (weiner_step_split_hasWLink_iff hw hx ha hcd).mp hw1⟩
            · obtain ⟨hc2, hw2⟩ := hasSigmaWLink_iff.mp h2'
              rw [revSent_append_singleton] at hw2
              exact hasSigmaWLink_iff.mpr ⟨hc2, by
                rw [revSent_append_singleton]
                exact (weiner_step_split_hasWLink_iff hw hx ha hcd).mp hw2⟩
          obtain ⟨d, hd, hβd⟩ := hcover_old D' hsub hνD' β (isClosestDescendant_iff.mp hcd).1 hβ2
          exact ⟨d, hd, (isClosestDescendant_iff.mp hcd).2.1.trans hβd⟩
    · rcases (weiner_step_isSTNode_of_not_mem_iff hxin).mp hu_new with hu_old | rfl
      · exact hcover_old D' hsub hνD' u hu_old hu2
      · exact absurd hu2 hnewleaf_no2
  by_cases hνx : HasSigmaWLink w sent ν x
  · dsimp only
    simp only [hνx, not_true_eq_false, ↓reduceIte]
    refine isExplicitColorCover_iff.mpr ⟨fun d hd => ?_,
      hcover_all D (Set.Subset.refl D) (fun h => absurd hνx h)⟩
    obtain ⟨hd_old, hd2⟩ := (isExplicitColorCover_iff.mp hcov).1 d hd
    exact ⟨hold_to_new d hd_old, hmono2 d hd_old hd2⟩
  · dsimp only
    simp only [hνx, not_false_eq_true, ↓reduceIte]
    refine isExplicitColorCover_iff.mpr ⟨fun d hd => ?_,
      hcover_all (insert ν D) (Set.subset_insert ν D) (fun _ => Set.mem_insert ν D)⟩
    rcases Set.mem_insert_iff.mp hd with hd_eq | hdD
    · subst d
      obtain ⟨y₀, hy₀⟩ := exists_hasSigmaWLink_of_ne_revSent hsent hw_ne hν_old hν_ne_r
      have hy₀_ne : y₀ ≠ x := fun heq => hνx (heq ▸ hy₀)
      refine ⟨hold_to_new ν hν_old, hasTwoSigmaWLinks_iff.mpr ⟨x, y₀, hy₀_ne.symm,
        (hasSigmaWLink_append_iff_of_isSTNode hsent hx hν_old).mpr (Or.inr ⟨rfl, hν_r⟩),
        (hasSigmaWLink_append_iff_of_isSTNode hsent hx hν_old).mpr (Or.inl hy₀)⟩⟩
    · obtain ⟨hd_old, hd2⟩ := (isExplicitColorCover_iff.mp hcov).1 d hdD
      exact ⟨hold_to_new d hd_old, hmono2 d hd_old hd2⟩

/-- **Operation (B) via 1-color Euler tour + Lemma 2** (`main.tex` lines 631–657):
Given an explicit color cover `D` of `M(w, sent)`, when `ν` has only one `Σ`-W-link
(`¬ HasTwoSigmaWLinks w sent ν`), a single 1-color `lowestAncOpt` query (`eulerPred` + `eulerSucc`
+ `lca`) on `ST(revSent w sent)` at `ν` returns `some μ` iff `μ` is the unique Operation (B) target
ancestor of `ν`. -/
theorem opB_eq_euler_lca [DecidableEq α] {w ν μ : List α} {sent : α} {D : Set (List α)}
    (hsent : sent ∉ w) (hw_ne : w ≠ [])
    (hpar : IsSTChild (revSent w sent) ν (revSent w sent))
    (hcov : IsExplicitColorCover w sent D) (hν_not2 : ¬ HasTwoSigmaWLinks w sent ν) :
    (∃ ch y, IsOpBTarget w sent ν μ ch y) ↔
      let T := RTree.suffixTreeRTree (revSent w sent)
      let exp : List α → Unit → Bool := fun u _ => by classical exact decide (u ∈ D)
      RTree.lowestAncOpt T ν
        (RTree.eulerPred T exp ν ()) (RTree.eulerSucc T exp ν ()) = some μ := by
  classical
  have hw := hasUniqueSentinel_revSent hsent
  let T := RTree.suffixTreeRTree (revSent w sent)
  let exp : List α → Unit → Bool := fun u _ => decide (u ∈ D)
  have hcol_iff : ∀ u,
      RTree.IsColored (RTree.suffixTreeRTree (revSent w sent)) (fun v c => exp v c = true) u () ↔
      IsSTNode (revSent w sent) u ∧ HasTwoSigmaWLinks w sent u := by
    intro u
    rw [RTree.isColored_iff]
    constructor
    · rintro ⟨d, hud, hd⟩
      have hdD : d ∈ D := of_decide_eq_true hd
      obtain ⟨hu_node, _, hud_pref⟩ := (RTree.suffixTreeRTree_isAncestor_iff hw).mp hud
      exact ⟨hu_node,
        hasTwoSigmaWLinks_of_ancestor ((isExplicitColorCover_iff.mp hcov).1 d hdD).2
          hu_node hud_pref⟩
    · rintro ⟨hu_node, hu2⟩
      obtain ⟨d, hdD, hud_pref⟩ := (isExplicitColorCover_iff.mp hcov).2 u hu_node hu2
      have hd_node := ((isExplicitColorCover_iff.mp hcov).1 d hdD).1
      exact ⟨d, (RTree.suffixTreeRTree_isAncestor_iff hw).mpr ⟨hu_node, hd_node, hud_pref⟩,
        decide_eq_true hdD⟩
  have hν_node : IsSTNode (revSent w sent) ν := (isSTChild_iff.mp hpar).1
  have hν_r : ν <+: revSent w sent := (isSTChild_iff.mp hpar).2.2.1
  have hν_mem : ν ∈ T.nodes := (RTree.mem_suffixTreeRTree_nodes_iff hw).mpr hν_node
  have hnot_ν : ¬ RTree.IsColored T (fun v c => exp v c = true) ν () := by
    rw [hcol_iff]; exact fun h => hν_not2 h.2
  rw [← RTree.lem_KN (RTree.suffixTreeRTree_nodup hw) exp hν_mem hnot_ν,
    RTree.isLowestColoredAncestor_iff]
  simp only [RTree.suffixTreeRTree_isAncestor_iff hw, hcol_iff, hν_node, true_and]
  constructor
  · rintro ⟨ch, y, htarget⟩
    obtain ⟨hμ_node, hμ2, hch, hch_ν, huniq⟩ := isOpBTarget_iff.mp htarget
    have hμ_ν : μ <+: ν := (isSTChild_iff.mp hch).2.2.1.trans hch_ν
    refine ⟨⟨hμ_node, hμ_ν⟩, ⟨hμ_node, hμ2⟩, fun b ⟨hb_node, hb_ν⟩ ⟨_, hb2⟩ => ?_⟩
    refine ⟨hb_node, hμ_node, ?_⟩
    rcases List.prefix_or_prefix_of_prefix hb_ν hμ_ν with h | h
    · exact h
    · by_cases hbe : b = μ
      · exact hbe ▸ List.prefix_refl μ
      · exfalso
        have hch_b : ch <+: b := by
          rcases List.prefix_or_prefix_of_prefix hch_ν hb_ν with h1 | h2
          · exact h1
          · rcases (isSTChild_iff.mp hch).2.2.2.2 b hb_node h h2 with rfl | rfl
            · exact absurd rfl hbe
            · exact List.prefix_refl _
        have hch2 := hasTwoSigmaWLinks_of_ancestor hb2 (isSTChild_iff.mp hch).2.1 hch_b
        obtain ⟨a, d, had, ha, hd⟩ := hasTwoSigmaWLinks_iff.mp hch2
        exact had (((hasUniqueSigmaWLink_iff.mp huniq).2 a ha).trans
          ((hasUniqueSigmaWLink_iff.mp huniq).2 d hd).symm)
  · rintro ⟨⟨hμ_node, hμ_ν⟩, ⟨_, hμ2⟩, hmax⟩
    have hμ_ne_ν : μ ≠ ν := fun heq => hν_not2 (heq ▸ hμ2)
    have hμ_r : μ <+: revSent w sent := hμ_ν.trans hν_r
    have hμ_ne_r : μ ≠ revSent w sent := fun heq => by
      have h1 := hμ_ν.length_le
      have h2 := hν_r.length_le
      have hlt : ν.length < (revSent w sent).length := by
        rcases Nat.lt_or_eq_of_le h2 with h | h
        · exact h
        · exact absurd (list_prefix_eq_of_length_eq' hν_r h) (isSTChild_iff.mp hpar).2.2.2.1
      rw [heq] at h1; omega
    obtain ⟨ch, hch, hch_r, _⟩ :=
      exists_unique_child_prefix_of_proper_prefix hw hμ_node hμ_r hμ_ne_r
    have hch_node : IsSTNode (revSent w sent) ch := (isSTChild_iff.mp hch).2.1
    have hch_ne_r : ch ≠ revSent w sent := by
      intro hcheq
      rcases (isSTChild_iff.mp hch).2.2.2.2 ν hν_node hμ_ν (hcheq ▸ hν_r) with h | h
      · exact hμ_ne_ν h.symm
      · exact (isSTChild_iff.mp hpar).2.2.2.1 (h.trans hcheq)
    have hch_ν : ch <+: ν := prefix_of_stParent_of_proper_prefix hpar hch_node hch_r hch_ne_r
    obtain ⟨y, hy⟩ := exists_hasSigmaWLink_of_ne_revSent hsent hw_ne hch_node hch_ne_r
    have hch_not2 : ¬ HasTwoSigmaWLinks w sent ch := by
      intro hch2
      have hch_μ : ch <+: μ := (hmax ch ⟨hch_node, hch_ν⟩ ⟨hch_node, hch2⟩).2.2
      exact (isSTChild_iff.mp hch).2.2.2.1
        (list_prefix_antisymm' (isSTChild_iff.mp hch).2.2.1 hch_μ)
    have huniq : HasUniqueSigmaWLink w sent ch y :=
      hasUniqueSigmaWLink_iff.mpr ⟨hy, fun z hz => by
        by_contra hzy
        exact hch_not2 (hasTwoSigmaWLinks_iff.mpr ⟨z, y, hzy, hz, hy⟩)⟩
    exact ⟨ch, y, isOpBTarget_iff.mpr ⟨hμ_node, hμ2, hch, hch_ν, huniq⟩⟩

/-! ## Leftmost end-position maintenance (`main.tex` lines 659–665) -/

section LeftmostPositions

variable [DecidableEq α]

/-- Start-distance coordinate stored at each node `s` of `ST(revSent w sent)`:
`r.length - 2 - rightmostStartPos? r s`. For any nonempty `s` occurring in `w`, its value at
`s.reverse` in `revSent w sent` equals the `0`-indexed leftmost end position of `s` in `w`
(`main.tex` lines 660–664). -/
def rightmostStartDist (r s : List α) : ℕ :=
  match rightmostStartPos? r s with
  | some j => r.length - 2 - j
  | none => 0

/-- Evaluation of `rightmostStartDist r s` when `rightmostStartPos? r s = some j`. -/
theorem rightmostStartDist_of_eq_some {r s : List α} {j : ℕ}
    (hj : rightmostStartPos? r s = some j) :
    rightmostStartDist r s = r.length - 2 - j := by
  simp [rightmostStartDist, hj]

/-- **Invariance of `rightmostStartDist`** (`main.tex` line 660): for any substring `s` already
occurring in `r = revSent w sent`, prepending `x` to `r` shifts its rightmost start position by
`+1` and leaves `rightmostStartDist` unchanged. -/
theorem rightmostStartDist_cons_eq {r s : List α} {x : α} (hinf : s <:+: r) :
    rightmostStartDist (x :: r) s = rightmostStartDist r s := by
  obtain ⟨j, hj, hj_occ, hj_max⟩ := rightmostStartPos?_eq_some hinf
  have hinf' : s <:+: (x :: r) := hinf.trans (List.suffix_cons x r).isInfix
  obtain ⟨k, hk, hk_occ, hk_max⟩ := rightmostStartPos?_eq_some hinf'
  have hj_shift : OccursStartingAt s (x :: r) (j + 1) := by
    obtain ⟨hb, hp⟩ := occursStartingAt_iff.mp hj_occ
    exact occursStartingAt_iff.mpr ⟨by simp only [List.length_cons]; omega, by simpa using hp⟩
  have hle1 : j + 1 ≤ k := hk_max (j + 1) hj_shift
  have hle2 : k ≤ j + 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨hb, hp⟩ := occursStartingAt_iff.mp hk_occ
    have hm_occ : OccursStartingAt s r m :=
      occursStartingAt_iff.mpr ⟨by simp only [List.length_cons] at hb; omega, by simpa using hp⟩
    have := hj_max m hm_occ
    omega
  have hkeq : k = j + 1 := le_antisymm hle2 hle1
  simp only [rightmostStartDist, hj, hk, hkeq, List.length_cons]
  omega

/-- **Split-node & soft W-link invariance** (`main.tex` lines 660–664): any substring `s` and its
closest explicit descendant `t` in `ST(r)` have identical `rightmostStartDist` (no offset needed).
-/
theorem rightmostStartDist_of_isClosestDescendant {r s t : List α}
    (hcd : IsClosestDescendant r s t) :
    rightmostStartDist r s = rightmostStartDist r t := by
  obtain ⟨ht_node, hs_t, _, hocc_iff⟩ := isClosestDescendant_iff.mp hcd
  have hs_inf : s <:+: r := hs_t.isInfix.trans ht_node.isInfix
  obtain ⟨js, hjs, hjs_occ, hjs_max⟩ := rightmostStartPos?_eq_some hs_inf
  obtain ⟨jt, hjt, hjt_occ, hjt_max⟩ := rightmostStartPos?_eq_some ht_node.isInfix
  have h1 : js ≤ jt := hjt_max js ((hocc_iff js).mp hjs_occ)
  have h2 : jt ≤ js := hjs_max jt ((hocc_iff jt).mpr hjt_occ)
  have heq : js = jt := le_antisymm h1 h2
  simp [rightmostStartDist, hjs, hjt, heq]

/-- **New leaf base value**: the newly created leaf `x :: revSent w sent` (representing `w ++ [x]`)
has `rightmostStartDist` equal to `w.length`, the `0`-indexed position of the newly appended
character `x`. -/
theorem rightmostStartDist_new_leaf (w : List α) (sent x : α) :
    rightmostStartDist (x :: revSent w sent) (x :: revSent w sent) = w.length := by
  obtain ⟨j, hj, hj_occ, _⟩ :=
    rightmostStartPos?_eq_some (List.infix_refl (x :: revSent w sent))
  have hj0 : j = 0 := by
    have := (occursStartingAt_iff.mp hj_occ).1
    omega
  rw [rightmostStartDist, hj, hj0, revSent_eq]
  simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil]
  omega

/-- **Leftmost end position from W-link target** (`main.tex` lines 661–664, noting the L661 typo
`label(ν) · x` where `x · label(ν)` is meant): for any `u` and `c` with `(u ++ [c]) <:+: w` and
`sent ∉ w`, if `t = W_c(u.reverse)` (`IsWLinkTarget (revSent w sent) u.reverse c t`), then the
`0`-indexed leftmost end position of `u ++ [c]` in `w` equals `rightmostStartDist (revSent w sent)
t`. (If `W_c(u.reverse)` is soft, `RTree.suffixTree_softWLink_eq_eulerSucc` recovers `t` via one
`eulerSuccAt` query on hard W-links.) -/
theorem leftmostEndPos?_eq_rightmostStartDist_target {w u t : List α} {sent c : α}
    (hsent : sent ∉ w) (hinf : (u ++ [c]) <:+: w)
    (ht : IsWLinkTarget (revSent w sent) u.reverse c t) :
    leftmostEndPos? w (u ++ [c]) = some (rightmostStartDist (revSent w sent) t) := by
  have hcd : IsClosestDescendant (revSent w sent) (c :: u.reverse) t :=
    (isWLinkTarget_iff.mp ht).2
  rw [← rightmostStartDist_of_isClosestDescendant hcd]
  obtain ⟨i, j, hi, hj, hij⟩ :=
    leftmostEndPos?_add_rightmostStartPos?_reverse (by simp : u ++ [c] ≠ []) hinf
  have hrev_eq : (u ++ [c]).reverse = c :: u.reverse := by simp
  rw [hrev_eq] at hj
  have hs_not_sent : sent ∉ (c :: u.reverse) := by
    intro hm
    have hm' : sent ∈ u ++ [c] := by
      have := List.mem_reverse.mpr hm
      simpa using this
    exact hsent (hinf.subset hm')
  have hocc_iff : ∀ k, OccursStartingAt (c :: u.reverse) (revSent w sent) k ↔
      OccursStartingAt (c :: u.reverse) w.reverse k := by
    intro k
    rw [revSent_eq, occursStartingAt_iff, occursStartingAt_iff]
    constructor
    · rintro ⟨hb, r, hr⟩
      cases r with
      | nil =>
        exfalso
        rw [List.append_nil] at hr
        have hgl := congrArg List.getLast? hr
        have hne_d : (w.reverse ++ [sent]).drop k ≠ [] := by rw [← hr]; exact List.cons_ne_nil c _
        have h1 : ((w.reverse ++ [sent]).drop k).getLast? = some sent := by
          rw [List.getLast?_eq_some_getLast hne_d, List.getLast_drop hne_d,
            List.getLast_append_singleton]
        rw [h1] at hgl
        have hmem_last : sent ∈ c :: u.reverse := List.mem_of_getLast? hgl
        exact hs_not_sent hmem_last
      | cons b r' =>
        have hdrop_len : k + (c :: u.reverse).length ≤ w.reverse.length := by
          have := congrArg List.length hr
          simp only [List.length_drop, List.length_append, List.length_cons,
            List.length_nil] at this hb ⊢
          omega
        refine ⟨hdrop_len, ?_⟩
        have hdl := congrArg List.dropLast hr
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b r')] at hdl
        have hdrop_dl : ((w.reverse ++ [sent]).drop k).dropLast = w.reverse.drop k := by
          rw [List.drop_append_of_le_length (by omega), List.dropLast_concat]
        rw [hdrop_dl] at hdl
        exact ⟨(b :: r').dropLast, hdl⟩
    · rintro ⟨hb, r, hr⟩
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
        ⟨r ++ [sent], ?_⟩⟩
      rw [List.drop_append_of_le_length (by omega), ← hr, List.append_assoc]
  have hinf_rev : (c :: u.reverse) <:+: w.reverse := by
    have h1 := List.reverse_infix.mpr hinf
    simpa using h1
  have hinf_r : (c :: u.reverse) <:+: revSent w sent := by
    rw [revSent_eq]
    exact hinf_rev.trans (List.prefix_append w.reverse [sent]).isInfix
  obtain ⟨jr, hjr, hjr_occ, hjr_max⟩ := rightmostStartPos?_eq_some hinf_r
  obtain ⟨jw, hjw, hjw_occ, hjw_max⟩ := rightmostStartPos?_eq_some hinf_rev
  have hjeq1 : j = jw := Option.some.inj (hj.symm.trans hjw)
  have hjeq2 : jr = jw := le_antisymm
    (hjw_max jr ((hocc_iff jr).mp hjr_occ))
    (hjr_max jw ((hocc_iff jw).mpr hjw_occ))
  have hi_eq : i = (revSent w sent).length - 2 - jr := by
    rw [revSent_eq, List.length_append, List.length_reverse, List.length_singleton]
    omega
  rw [hi, rightmostStartDist, hjr]
  dsimp only
  rw [← hi_eq]

/-- Distinct SREs have distinct leftmost end positions, so `(leftmostSSS w).card = χ(w)`
(`main.tex` line 659). -/
theorem card_leftmostSSS (w : List α) : (leftmostSSS w).card = chi w :=
  (isSSS_leftmostSSS w).card_eq_chi

end LeftmostPositions

end Papers.arxiv_2604_27548
