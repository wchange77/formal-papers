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

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith

/-!
# Supermaximal Right-Extensions and Smallest Suffixient Sets

This module formalizes Section 2 of Köppl and Kucherov, *Smallest suffixient set maintenance in
near-real-time* (`arXiv:2604.27548`, `main.tex` lines 115–158):
right-maximal substrings, right extensions `E_r(w)`, supermaximal right-extensions (SREs)
`S_r(w)`, smallest suffixient sets (SSSs), the injectivity of SRE end positions
(Cenzato–Olivares–Prezza Lemma 1), rightmost and leftmost SSS constructions, and Example 1
(`ex:suffixient_example`).

All strings are represented canonically as `List α`, with `0`-indexed positions
`i ∈ {0, ..., w.length - 1}`.

## Main definitions

* `Papers.arxiv_2604_27548.IsRightMaximal`: right-maximal substrings of `w`.
* `Papers.arxiv_2604_27548.IsRightExtension`, `rightExtensions`: right extensions `E_r(w)`.
* `Papers.arxiv_2604_27548.IsSRE`, `sreSet`, `sreFinset`, `chi`: supermaximal right-extensions
  `S_r(w)` and the repetitiveness measure `χ(w) = |S_r(w)|`.
* `Papers.arxiv_2604_27548.OccursEndingAt`, `OccursStartingAt`, `endPositions`, `startPositions`,
  `rightmostEndPos?`, `leftmostEndPos?`, `rightmostStartPos?`: exact occurrence predicates and
  extremal positions.
* `Papers.arxiv_2604_27548.IsSuffixientSet`, `IsSSS`, `rightmostSSS`, `leftmostSSS`: suffixient
  sets and smallest suffixient sets.

## Main results

* `isSRE_iff_no_proper_suffix_rext` and `sreSet_unique_minimal_cover`: equivalence of the two
  definitions of `S_r(w)` and uniqueness of the minimal suffix-covering subset of `E_r(w)`.
* `sre_occursEndingAt_inj`: distinct SREs cannot end at the same text position.
* `isSSS_iff_exists_choice`, `IsSSS.card_eq_chi`, `isSSS_rightmostSSS`, `isSSS_leftmostSSS`:
  exact characterization of SSSs via SRE end positions and optimality of `χ(w)`.
* `example1_w_sreFinset`, `example1_w_unique_isSSS`, `example1_v_sreFinset`,
  `example1_v_allSSS_card`: full verification of Example 1 (`ex:suffixient_example`).
-/

public section

namespace Papers.arxiv_2604_27548

universe u

variable {α : Type u}

/-! ## Right-maximal substrings, right extensions, and supermaximal right-extensions -/

/-- A substring `u` of `w` is *right-maximal* if there exist two distinct letters `x ≠ y` such
that both `u ++ [x]` and `u ++ [y]` occur as substrings of `w`. -/
def IsRightMaximal (w u : List α) : Prop :=
  ∃ x y : α, x ≠ y ∧ (u ++ [x]) <:+: w ∧ (u ++ [y]) <:+: w

/-- A pair `(u, x)` is a *right extension* of `w` (`(u, x) ∈ E_r(w)`) if `u` is right-maximal in
`w` and `u ++ [x]` is a substring of `w`. -/
def IsRightExtension (w : List α) (p : List α × α) : Prop :=
  IsRightMaximal w p.1 ∧ (p.1 ++ [p.2]) <:+: w

/-- The set `E_r(w)` of all right extensions of `w`. -/
def rightExtensions (w : List α) : Set (List α × α) :=
  { p | IsRightExtension w p }

/-- A pair `(u, x)` is a *supermaximal right-extension* (SRE) of `w` (`(u, x) ∈ S_r(w)`) if it is
a right extension of `w` and `(z :: u, x)` is not a right extension of `w` for any `z`. -/
def IsSRE (w : List α) (p : List α × α) : Prop :=
  IsRightExtension w p ∧ ∀ z : α, ¬ IsRightExtension w (z :: p.1, p.2)

/-- The set `S_r(w)` of all supermaximal right-extensions of `w`. -/
def sreSet (w : List α) : Set (List α × α) :=
  { p | IsSRE w p }

/-- Characterization of `IsRightMaximal w u`. -/
theorem isRightMaximal_iff {w u : List α} :
    IsRightMaximal w u ↔ ∃ x y : α, x ≠ y ∧ (u ++ [x]) <:+: w ∧ (u ++ [y]) <:+: w :=
  Iff.rfl

/-- Characterization of `IsRightExtension w p`. -/
theorem isRightExtension_iff {w : List α} {p : List α × α} :
    IsRightExtension w p ↔ IsRightMaximal w p.1 ∧ (p.1 ++ [p.2]) <:+: w :=
  Iff.rfl

/-- Characterization of `IsSRE w p`. -/
theorem isSRE_iff {w : List α} {p : List α × α} :
    IsSRE w p ↔ IsRightExtension w p ∧ ∀ z : α, ¬ IsRightExtension w (z :: p.1, p.2) :=
  Iff.rfl

theorem mem_rightExtensions_iff {w : List α} {p : List α × α} :
    p ∈ rightExtensions w ↔ IsRightExtension w p :=
  Iff.rfl

theorem mem_sreSet_iff {w : List α} {p : List α × α} :
    p ∈ sreSet w ↔ IsSRE w p :=
  Iff.rfl

/-- Every right-maximal substring of `w` is a substring of `w`. -/
theorem IsRightMaximal.isInfix {w u : List α} (h : IsRightMaximal w u) : u <:+: w := by
  obtain ⟨x, _, _, hux, _⟩ := h
  exact (List.prefix_append u [x]).isInfix.trans hux

/-- Right-maximality is downward closed under taking suffixes: if `v` is right-maximal and
`u <:+ v`, then `u` is right-maximal. -/
theorem IsRightMaximal.of_suffix {w u v : List α} (hv : IsRightMaximal w v) (huv : u <:+ v) :
    IsRightMaximal w u := by
  obtain ⟨x, y, hxy, hvx, hvy⟩ := hv
  obtain ⟨s, rfl⟩ := huv
  refine ⟨x, y, hxy, ?_, ?_⟩
  · have hsub : (u ++ [x]) <:+: (s ++ u ++ [x]) := by
      rw [List.append_assoc]
      exact (List.suffix_append s (u ++ [x])).isInfix
    exact hsub.trans hvx
  · have hsub : (u ++ [y]) <:+: (s ++ u ++ [y]) := by
      rw [List.append_assoc]
      exact (List.suffix_append s (u ++ [y])).isInfix
    exact hsub.trans hvy

/-- Right extensions are downward closed under taking suffixes of the left component. -/
theorem IsRightExtension.of_suffix {w u v : List α} {x : α} (hv : IsRightExtension w (v, x))
    (huv : u <:+ v) : IsRightExtension w (u, x) := by
  refine ⟨hv.1.of_suffix huv, ?_⟩
  obtain ⟨s, rfl⟩ := huv
  have hsub : (u ++ [x]) <:+: (s ++ u ++ [x]) := by
    rw [List.append_assoc]
    exact (List.suffix_append s (u ++ [x])).isInfix
  exact hsub.trans hv.2

/-- A right-maximal substring has length strictly less than `w.length`. -/
theorem IsRightMaximal.length_lt {w u : List α} (h : IsRightMaximal w u) :
    u.length < w.length := by
  obtain ⟨x, _, _, hux, _⟩ := h
  have hle := hux.length_le
  simp only [List.length_append, List.length_singleton] at hle
  omega

/-- A right extension `(u, x)` satisfies `u.length + 1 ≤ w.length`. -/
theorem IsRightExtension.length_lt {w : List α} {p : List α × α} (h : IsRightExtension w p) :
    p.1.length < w.length :=
  h.1.length_lt

/-- Equivalent characterization of SREs: `(u, x)` is a SRE iff `(u, x) ∈ E_r(w)` and no strictly
longer `v` having `u` as a suffix satisfies `(v, x) ∈ E_r(w)`. -/
theorem isSRE_iff_no_proper_suffix_rext {w : List α} {p : List α × α} :
    IsSRE w p ↔
      IsRightExtension w p ∧ ∀ v : List α, p.1 <:+ v → v ≠ p.1 → ¬ IsRightExtension w (v, p.2) := by
  constructor
  · rintro ⟨hp, hno⟩
    refine ⟨hp, fun v huv hne hv => ?_⟩
    obtain ⟨s, rfl⟩ := huv
    have hs : s ≠ [] := by
      rintro rfl
      exact hne rfl
    have hcons : (s.getLast hs :: p.1) <:+ (s ++ p.1) := by
      have hlast : s.dropLast ++ [s.getLast hs] = s := List.dropLast_append_getLast hs
      conv_rhs => rw [← hlast]
      rw [List.append_assoc, List.singleton_append]
      exact List.suffix_append _ _
    exact hno (s.getLast hs) (hv.of_suffix hcons)
  · rintro ⟨hp, hno⟩
    refine ⟨hp, fun z hz => hno (z :: p.1) (List.suffix_cons z p.1) ?_ hz⟩
    intro heq
    have := congrArg List.length heq
    simp at this

/-- For distinct SREs `(u, x)` and `(v, x)` with the same extension letter, neither `u` is a
suffix of `v` nor `v` is a suffix of `u`. -/
theorem IsSRE.not_suffix_of_ne {w u v : List α} {x : α} (hu : IsSRE w (u, x))
    (hv : IsSRE w (v, x)) (hne : u ≠ v) : ¬ u <:+ v := fun huv =>
  (isSRE_iff_no_proper_suffix_rext.mp hu).2 v huv hne.symm hv.1

/-- Every right extension `(u, x)` of `w` has a supermaximal right extension `(v, x)` with
`u <:+ v`. -/
theorem exists_sre_suffix_of_isRightExtension {w : List α} {p : List α × α}
    (hp : IsRightExtension w p) : ∃ v : List α, p.1 <:+ v ∧ IsSRE w (v, p.2) := by
  classical
  suffices h : ∀ k u, w.length - u.length ≤ k → IsRightExtension w (u, p.2) →
      ∃ v, u <:+ v ∧ IsSRE w (v, p.2) from
    h (w.length - p.1.length) p.1 le_rfl hp
  intro k
  induction k with
  | zero =>
    intro u hle hu
    have hlt : u.length < w.length := hu.1.length_lt
    omega
  | succ k ih =>
    intro u hle hu
    by_cases hex : ∃ z : α, IsRightExtension w (z :: u, p.2)
    · obtain ⟨z, hz⟩ := hex
      have hsub : w.length - (z :: u).length ≤ k := by
        simp only [List.length_cons]
        have hlt : u.length < w.length := hu.1.length_lt
        omega
      obtain ⟨v, hzv, hv⟩ := ih (z :: u) hsub hz
      exact ⟨v, (List.suffix_cons z u).trans hzv, hv⟩
    · push Not at hex
      exact ⟨u, List.suffix_refl u, hu, hex⟩

/-- A subset `S ⊆ E_r(w)` is a *suffix cover* of `E_r(w)` if every right extension `(u, x)` has
some `(v, x) ∈ S` with `u <:+ v`. -/
def IsSuffixCover (w : List α) (S : Set (List α × α)) : Prop :=
  S ⊆ rightExtensions w ∧ ∀ p ∈ rightExtensions w, ∃ v : List α, (v, p.2) ∈ S ∧ p.1 <:+ v

/-- `S_r(w)` is a suffix cover of `E_r(w)`. -/
theorem isSuffixCover_sreSet (w : List α) : IsSuffixCover w (sreSet w) := by
  refine ⟨fun p hp => hp.1, fun p hp => ?_⟩
  obtain ⟨v, huv, hv⟩ := exists_sre_suffix_of_isRightExtension hp
  exact ⟨v, hv, huv⟩

/-- Every suffix cover of `E_r(w)` contains `S_r(w)`. -/
theorem sreSet_subset_of_isSuffixCover {w : List α} {S : Set (List α × α)}
    (hS : IsSuffixCover w S) : sreSet w ⊆ S := by
  intro ⟨u, x⟩ hux
  obtain ⟨v, hvS, huv⟩ := hS.2 (u, x) hux.1
  by_cases heq : v = u
  · rwa [← heq]
  · exfalso
    exact (isSRE_iff_no_proper_suffix_rext.mp hux).2 v huv heq (hS.1 hvS)

/-- `S_r(w)` is the unique minimal suffix cover of `E_r(w)` (Section 2, lines 123–132). -/
theorem sreSet_unique_minimal_cover {w : List α} {S : Set (List α × α)} :
    (IsSuffixCover w S ∧ ∀ S', IsSuffixCover w S' → S' ⊆ S → S' = S) ↔ S = sreSet w := by
  constructor
  · rintro ⟨hS, hmin⟩
    exact (hmin (sreSet w) (isSuffixCover_sreSet w) (sreSet_subset_of_isSuffixCover hS)).symm
  · rintro rfl
    refine ⟨isSuffixCover_sreSet w, fun S' hS' hsub => ?_⟩
    exact Set.Subset.antisymm hsub (sreSet_subset_of_isSuffixCover hS')

/-! ## Occurrences, suffixient sets, and smallest suffixient sets -/

/-- String `s` has an occurrence in `w` ending at `0`-indexed position `i` (`0 ≤ i < w.length`). -/
def OccursEndingAt (s w : List α) (i : ℕ) : Prop :=
  i < w.length ∧ s <:+ w.take (i + 1)

/-- String `s` has an occurrence in `w` starting at `0`-indexed position `i`. -/
def OccursStartingAt (s w : List α) (i : ℕ) : Prop :=
  i + s.length ≤ w.length ∧ s <+: w.drop i

/-- Characterization of `OccursEndingAt s w i`. -/
theorem occursEndingAt_iff {s w : List α} {i : ℕ} :
    OccursEndingAt s w i ↔ i < w.length ∧ s <:+ w.take (i + 1) :=
  Iff.rfl

/-- Characterization of `OccursStartingAt s w i`. -/
theorem occursStartingAt_iff {s w : List α} {i : ℕ} :
    OccursStartingAt s w i ↔ i + s.length ≤ w.length ∧ s <+: w.drop i :=
  Iff.rfl

/-- `OccursEndingAt s w i` is decidable when `[DecidableEq α]`. -/
instance instDecidableOccursEndingAt [DecidableEq α] (s w : List α) (i : ℕ) :
    Decidable (OccursEndingAt s w i) :=
  inferInstanceAs (Decidable (i < w.length ∧ s <:+ w.take (i + 1)))

/-- `OccursStartingAt s w i` is decidable when `[DecidableEq α]`. -/
instance instDecidableOccursStartingAt [DecidableEq α] (s w : List α) (i : ℕ) :
    Decidable (OccursStartingAt s w i) :=
  inferInstanceAs (Decidable (i + s.length ≤ w.length ∧ s <+: w.drop i))

/-- Equivalence between `OccursEndingAt` and `OccursStartingAt` for nonempty substrings. -/
theorem occursEndingAt_iff_occursStartingAt {s w : List α} {i : ℕ} (hs : s ≠ []) :
    OccursEndingAt s w i ↔ s.length ≤ i + 1 ∧ OccursStartingAt s w (i + 1 - s.length) := by
  constructor
  · rintro ⟨hi, hsuf⟩
    have hlen : s.length ≤ i + 1 := by
      have := hsuf.length_le
      rw [List.length_take] at this
      omega
    refine ⟨hlen, ⟨by omega, ?_⟩⟩
    obtain ⟨t, ht⟩ := hsuf
    have htlen : t.length = i + 1 - s.length := by
      have := congrArg List.length ht
      rw [List.length_append, List.length_take] at this
      omega
    have hdrop : w.drop (i + 1 - s.length) = s ++ w.drop (i + 1) := by
      have hw : w = w.take (i + 1) ++ w.drop (i + 1) := (List.take_append_drop (i + 1) w).symm
      calc w.drop (i + 1 - s.length)
          = (w.take (i + 1) ++ w.drop (i + 1)).drop t.length := by rw [← hw, htlen]
        _ = (t ++ s ++ w.drop (i + 1)).drop t.length := by rw [ht]
        _ = (t ++ (s ++ w.drop (i + 1))).drop t.length := by rw [List.append_assoc]
        _ = s ++ w.drop (i + 1) := List.drop_left
    rw [hdrop]
    exact List.prefix_append s _
  · rintro ⟨hlen, hbound, hpref⟩
    have hpos : 0 < s.length := List.length_pos_of_ne_nil hs
    have hi : i < w.length := by omega
    refine ⟨hi, ?_⟩
    obtain ⟨r, hr⟩ := hpref
    have htake : w.take (i + 1) = w.take (i + 1 - s.length) ++ s := by
      have h1 : w = w.take (i + 1 - s.length) ++ w.drop (i + 1 - s.length) :=
        (List.take_append_drop _ w).symm
      have h2 : (w.take (i + 1 - s.length)).length = i + 1 - s.length := by
        rw [List.length_take]
        omega
      calc w.take (i + 1)
          = (w.take (i + 1 - s.length) ++ w.drop (i + 1 - s.length)).take (i + 1) := by rw [← h1]
        _ = (w.take (i + 1 - s.length) ++ (s ++ r)).take (i + 1) := by rw [← hr]
        _ = (w.take (i + 1 - s.length) ++ s ++ r).take (i + 1) := by rw [List.append_assoc]
        _ = w.take (i + 1 - s.length) ++ s := by
            rw [List.take_append_of_le_length (by rw [List.length_append, h2]; omega)]
            exact List.take_of_length_le (by rw [List.length_append, h2]; omega)
    rw [htake]
    exact List.suffix_append _ s

/-- A nonempty string `s` is a substring of `w` iff it occurs ending at some position `i`. -/
theorem exists_occursEndingAt_iff_infix {s w : List α} (hs : s ≠ []) :
    (∃ i, OccursEndingAt s w i) ↔ s <:+: w := by
  constructor
  · rintro ⟨i, _, hsuf⟩
    exact hsuf.isInfix.trans (List.take_prefix (i + 1) w).isInfix
  · rintro ⟨l, r, hlr⟩
    have hspos : 0 < s.length := List.length_pos_of_ne_nil hs
    refine ⟨l.length + s.length - 1, ?_, ?_⟩
    · have := congrArg List.length hlr
      simp only [List.length_append] at this
      omega
    · have heq : l.length + s.length - 1 + 1 = l.length + s.length := by omega
      rw [heq, ← hlr]
      have htake : (l ++ s ++ r).take (l.length + s.length) = l ++ s := by
        rw [List.take_append_of_le_length (by simp)]
        exact List.take_of_length_le (by simp)
      rw [htake]
      exact List.suffix_append l s

/-- A string `s` is a substring of `w` iff it occurs starting at some position `i`. -/
theorem exists_occursStartingAt_iff_infix {s w : List α} :
    (∃ i, OccursStartingAt s w i) ↔ s <:+: w := by
  constructor
  · rintro ⟨i, _, hpref⟩
    exact hpref.isInfix.trans (List.drop_suffix i w).isInfix
  · rintro ⟨l, r, hlr⟩
    refine ⟨l.length, ?_, ?_⟩
    · have := congrArg List.length hlr
      simp only [List.length_append] at this
      omega
    · rw [← hlr, List.append_assoc, List.drop_left]
      exact List.prefix_append s r

/-- An occurrence of `s` ending at position `i` in `w` corresponds to an occurrence of `s.reverse`
starting at position `w.length - 1 - i` in `w.reverse`. -/
theorem occursEndingAt_iff_occursStartingAt_reverse {s w : List α} {i : ℕ} (hi : i < w.length) :
    OccursEndingAt s w i ↔ OccursStartingAt s.reverse w.reverse (w.length - 1 - i) := by
  constructor
  · rintro ⟨_, hsuf⟩
    have hlen : s.length ≤ i + 1 := by
      have := hsuf.length_le
      rw [List.length_take] at this
      omega
    refine ⟨by rw [List.length_reverse, List.length_reverse]; omega, ?_⟩
    have hrev : s.reverse <+: (w.take (i + 1)).reverse :=
      List.reverse_prefix.mpr (by simpa using hsuf)
    have hdrop : w.reverse.drop (w.length - 1 - i) = (w.take (i + 1)).reverse := by
      rw [List.reverse_take]
      congr 1
      omega
    rwa [hdrop]
  · rintro ⟨hbound, hpref⟩
    refine ⟨hi, ?_⟩
    have hdrop : w.reverse.drop (w.length - 1 - i) = (w.take (i + 1)).reverse := by
      rw [List.reverse_take]
      congr 1
      omega
    rw [hdrop] at hpref
    simpa [List.reverse_prefix] using hpref

/-- If `s` occurs ending at position `i` of `w`, then `i < w.length`. -/
theorem OccursEndingAt.lt_length {s w : List α} {i : ℕ} (h : OccursEndingAt s w i) :
    i < w.length :=
  h.1

/-- If `u ++ [x]` occurs ending at position `i` of `w`, then `w[i] = x`. -/
theorem OccursEndingAt.getElem_eq {u w : List α} {x : α} {i : ℕ}
    (h : OccursEndingAt (u ++ [x]) w i) : w[i]'(h.lt_length) = x := by
  obtain ⟨hi, t, ht⟩ := h
  have hlen : (t ++ u).length = i := by
    have h1 := congrArg List.length ht
    simp only [List.length_append, List.length_singleton, List.length_take] at h1
    rw [List.length_append]
    omega
  have h1 : (w.take (i + 1))[i]'(by rw [List.length_take]; omega) = w[i]'hi :=
    List.getElem_take
  rw [← h1]
  have h2 : (t ++ (u ++ [x]))[i]'(by rw [ht, List.length_take]; omega) = x := by
    have h4 : ((t ++ u) ++ [x])[i]'(by rw [List.length_append, hlen]; simp) = x := by
      rw [List.getElem_append_right (by omega)]
      simp [hlen]
    have h5 : (t ++ (u ++ [x]))[i]'(by rw [ht, List.length_take]; omega) =
        ((t ++ u) ++ [x])[i]'(by rw [List.length_append, hlen]; simp) := by
      congr 1
      exact (List.append_assoc t u [x]).symm
    exact h5.trans h4
  simpa [ht] using h2

/-- If `s₁` and `s₂` both occur ending at the same position `i` of `w`, then one is a suffix of
the other. -/
theorem OccursEndingAt.suffix_or_suffix {s₁ s₂ w : List α} {i : ℕ}
    (h₁ : OccursEndingAt s₁ w i) (h₂ : OccursEndingAt s₂ w i) :
    s₁ <:+ s₂ ∨ s₂ <:+ s₁ :=
  List.suffix_or_suffix_of_suffix h₁.2 h₂.2

/-- **Cenzato–Olivares–Prezza Lemma 1** (`main.tex` lines 137, 474): distinct supermaximal
right-extensions cannot share an occurrence end position in `w`. -/
theorem sre_occursEndingAt_inj {w : List α} {p₁ p₂ : List α × α} {i : ℕ}
    (h₁ : IsSRE w p₁) (h₂ : IsSRE w p₂)
    (ho₁ : OccursEndingAt (p₁.1 ++ [p₁.2]) w i) (ho₂ : OccursEndingAt (p₂.1 ++ [p₂.2]) w i) :
    p₁ = p₂ := by
  rcases p₁ with ⟨u₁, x₁⟩
  rcases p₂ with ⟨u₂, x₂⟩
  have hx : x₁ = x₂ := ho₁.getElem_eq.symm.trans ho₂.getElem_eq
  subst hx
  have hss : (u₁ ++ [x₁]) <:+ (u₂ ++ [x₁]) ∨ (u₂ ++ [x₁]) <:+ (u₁ ++ [x₁]) :=
    ho₁.suffix_or_suffix ho₂
  rcases hss with h12 | h21
  · have hu : u₁ <:+ u₂ := by
      obtain ⟨t, ht⟩ := h12
      rw [← List.append_assoc] at ht
      exact ⟨t, List.append_inj_left' ht rfl⟩
    by_cases heq : u₁ = u₂
    · simp [heq]
    · exact absurd hu (h₁.not_suffix_of_ne h₂ heq)
  · have hu : u₂ <:+ u₁ := by
      obtain ⟨t, ht⟩ := h21
      rw [← List.append_assoc] at ht
      exact ⟨t, List.append_inj_left' ht rfl⟩
    by_cases heq : u₂ = u₁
    · simp [heq]
    · exact absurd hu (h₂.not_suffix_of_ne h₁ heq)

/-- A finset `P` of `0`-indexed positions in `w` is a *suffixient set* if every right extension
`(u, x) ∈ E_r(w)` has an occurrence of `u ++ [x]` ending at some position in `P`. -/
def IsSuffixientSet (w : List α) (P : Finset ℕ) : Prop :=
  (∀ i ∈ P, i < w.length) ∧ ∀ p : List α × α, IsRightExtension w p →
    ∃ i ∈ P, OccursEndingAt (p.1 ++ [p.2]) w i

/-- A finset `P` is a *smallest suffixient set* (SSS) of `w` if it is a suffixient set of minimum
cardinality. -/
def IsSSS (w : List α) (P : Finset ℕ) : Prop :=
  IsSuffixientSet w P ∧ ∀ Q : Finset ℕ, IsSuffixientSet w Q → P.card ≤ Q.card

/-- Characterization of `IsSuffixientSet w P`. -/
theorem isSuffixientSet_iff {w : List α} {P : Finset ℕ} :
    IsSuffixientSet w P ↔
      (∀ i ∈ P, i < w.length) ∧ ∀ p : List α × α, IsRightExtension w p →
        ∃ i ∈ P, OccursEndingAt (p.1 ++ [p.2]) w i :=
  Iff.rfl

/-- Characterization of `IsSSS w P`. -/
theorem isSSS_iff {w : List α} {P : Finset ℕ} :
    IsSSS w P ↔ IsSuffixientSet w P ∧ ∀ Q : Finset ℕ, IsSuffixientSet w Q → P.card ≤ Q.card :=
  Iff.rfl

/-! ## Finite decidable sets of substrings, SREs, and extremal positions -/

section Decidable

variable [DecidableEq α]

/-- The finite list of all substrings (infixes) of `w`. -/
def allInfixes (w : List α) : Finset (List α) :=
  (w.tails.flatMap List.inits).toFinset

/-- Membership in `allInfixes w` is equivalent to `u <:+: w`. -/
theorem mem_allInfixes_iff {w u : List α} : u ∈ allInfixes w ↔ u <:+: w := by
  simp only [allInfixes, List.mem_toFinset, List.mem_flatMap, List.mem_tails, List.mem_inits]
  constructor
  · rintro ⟨t, ht, hu⟩
    exact hu.isInfix.trans ht.isInfix
  · rintro ⟨l, r, rfl⟩
    refine ⟨u ++ r, ?_, List.prefix_append u r⟩
    rw [List.append_assoc]
    exact List.suffix_append l (u ++ r)

/-- All letters occurring in `w` as a finset. -/
def alphabetFinset (w : List α) : Finset α :=
  w.toFinset

/-- Decidability of `IsRightMaximal w u`. -/
theorem isRightMaximal_iff_mem_alphabet {w u : List α} :
    IsRightMaximal w u ↔
      ∃ x ∈ alphabetFinset w, ∃ y ∈ alphabetFinset w,
        x ≠ y ∧ (u ++ [x]) <:+: w ∧ (u ++ [y]) <:+: w := by
  constructor
  · rintro ⟨x, y, hxy, hux, huy⟩
    have hx : x ∈ alphabetFinset w := by
      simp only [alphabetFinset, List.mem_toFinset]
      exact hux.subset (by simp)
    have hy : y ∈ alphabetFinset w := by
      simp only [alphabetFinset, List.mem_toFinset]
      exact huy.subset (by simp)
    exact ⟨x, hx, y, hy, hxy, hux, huy⟩
  · rintro ⟨x, _, y, _, hxy, hux, huy⟩
    exact ⟨x, y, hxy, hux, huy⟩

instance instDecidableIsRightMaximal (w u : List α) : Decidable (IsRightMaximal w u) :=
  decidable_of_iff _ isRightMaximal_iff_mem_alphabet.symm

instance instDecidableIsRightExtension (w : List α) (p : List α × α) :
    Decidable (IsRightExtension w p) :=
  inferInstanceAs (Decidable (IsRightMaximal w p.1 ∧ (p.1 ++ [p.2]) <:+: w))

/-- Decidability of `IsSRE w p`. -/
theorem isSRE_iff_forall_alphabet {w : List α} {p : List α × α} :
    IsSRE w p ↔
      IsRightExtension w p ∧ ∀ z ∈ alphabetFinset w, ¬ IsRightExtension w (z :: p.1, p.2) := by
  constructor
  · rintro ⟨hp, hno⟩
    exact ⟨hp, fun z _ => hno z⟩
  · rintro ⟨hp, hno⟩
    refine ⟨hp, fun z hz => hno z ?_ hz⟩
    simp only [alphabetFinset, List.mem_toFinset]
    exact hz.2.subset (by simp)

instance instDecidableIsSRE (w : List α) (p : List α × α) : Decidable (IsSRE w p) :=
  decidable_of_iff _ isSRE_iff_forall_alphabet.symm

/-- The finite set of all right extensions `E_r(w)`. -/
def rightExtFinset (w : List α) : Finset (List α × α) :=
  ((allInfixes w) ×ˢ (alphabetFinset w)).filter (fun p => IsRightExtension w p)

theorem mem_rightExtFinset_iff {w : List α} {p : List α × α} :
    p ∈ rightExtFinset w ↔ IsRightExtension w p := by
  simp only [rightExtFinset, Finset.mem_filter, Finset.mem_product, mem_allInfixes_iff,
    alphabetFinset, List.mem_toFinset, and_iff_right_iff_imp]
  intro hp
  exact ⟨hp.1.isInfix, hp.2.subset (by simp)⟩

/-- The finite set of all supermaximal right-extensions `S_r(w)`. -/
def sreFinset (w : List α) : Finset (List α × α) :=
  (rightExtFinset w).filter (fun p => IsSRE w p)

theorem mem_sreFinset_iff {w : List α} {p : List α × α} :
    p ∈ sreFinset w ↔ IsSRE w p := by
  simp only [sreFinset, Finset.mem_filter, mem_rightExtFinset_iff, and_iff_right_iff_imp]
  exact fun h => h.1

/-- The smallest suffixient set size `χ(w) = |S_r(w)|`. -/
def chi (w : List α) : ℕ :=
  (sreFinset w).card

theorem chi_eq_card (w : List α) : chi w = (sreFinset w).card := by
  rfl

/-- The finset of all `0`-indexed occurrence end positions of `s` in `w`. -/
def endPositions (w s : List α) : Finset ℕ :=
  (Finset.range w.length).filter (fun i => OccursEndingAt s w i)

theorem mem_endPositions_iff {w s : List α} {i : ℕ} :
    i ∈ endPositions w s ↔ OccursEndingAt s w i := by
  simp only [endPositions, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact fun h => h.1

theorem endPositions_nonempty_iff {w s : List α} (hs : s ≠ []) :
    (endPositions w s).Nonempty ↔ s <:+: w := by
  rw [Finset.Nonempty, ← exists_occursEndingAt_iff_infix hs]
  simp [mem_endPositions_iff]

/-- The finset of all `0`-indexed occurrence start positions of `s` in `w`. -/
def startPositions (w s : List α) : Finset ℕ :=
  (Finset.range (w.length + 1)).filter (fun i => OccursStartingAt s w i)

theorem mem_startPositions_iff {w s : List α} {i : ℕ} :
    i ∈ startPositions w s ↔ OccursStartingAt s w i := by
  simp only [startPositions, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  have := h.1
  omega

theorem startPositions_nonempty_iff {w s : List α} :
    (startPositions w s).Nonempty ↔ s <:+: w := by
  rw [Finset.Nonempty, ← exists_occursStartingAt_iff_infix]
  simp [mem_startPositions_iff]

/-- The rightmost `0`-indexed end position of `s` in `w`, or `none` if `s` has no occurrence. -/
def rightmostEndPos? (w s : List α) : Option ℕ :=
  if h : (endPositions w s).Nonempty then some ((endPositions w s).max' h) else none

/-- The leftmost `0`-indexed end position of `s` in `w`, or `none` if `s` has no occurrence. -/
def leftmostEndPos? (w s : List α) : Option ℕ :=
  if h : (endPositions w s).Nonempty then some ((endPositions w s).min' h) else none

/-- The rightmost `0`-indexed start position of `s` in `w`, or `none` if `s` has no occurrence. -/
def rightmostStartPos? (w s : List α) : Option ℕ :=
  if h : (startPositions w s).Nonempty then some ((startPositions w s).max' h) else none

/-- For every nonempty substring `s` of `w`, `rightmostEndPos? w s` is `some i` where `i` is the
maximum end position of an occurrence of `s` in `w`. -/
theorem rightmostEndPos?_eq_some {w s : List α} (hs : s ≠ []) (hinf : s <:+: w) :
    ∃ i, rightmostEndPos? w s = some i ∧ OccursEndingAt s w i ∧
      ∀ j, OccursEndingAt s w j → j ≤ i := by
  have hne : (endPositions w s).Nonempty := (endPositions_nonempty_iff hs).mpr hinf
  refine ⟨(endPositions w s).max' hne, ?_, ?_, ?_⟩
  · simp [rightmostEndPos?, hne]
  · exact mem_endPositions_iff.mp (Finset.max'_mem _ hne)
  · intro j hj
    exact Finset.le_max' _ j (mem_endPositions_iff.mpr hj)

/-- For every nonempty substring `s` of `w`, `leftmostEndPos? w s` is `some i` where `i` is the
minimum end position of an occurrence of `s` in `w`. -/
theorem leftmostEndPos?_eq_some {w s : List α} (hs : s ≠ []) (hinf : s <:+: w) :
    ∃ i, leftmostEndPos? w s = some i ∧ OccursEndingAt s w i ∧
      ∀ j, OccursEndingAt s w j → i ≤ j := by
  have hne : (endPositions w s).Nonempty := (endPositions_nonempty_iff hs).mpr hinf
  refine ⟨(endPositions w s).min' hne, ?_, ?_, ?_⟩
  · simp [leftmostEndPos?, hne]
  · exact mem_endPositions_iff.mp (Finset.min'_mem _ hne)
  · intro j hj
    exact Finset.min'_le _ j (mem_endPositions_iff.mpr hj)

/-- For every substring `s` of `w`, `rightmostStartPos? w s` is `some i` where `i` is the maximum
start position of an occurrence of `s` in `w`. -/
theorem rightmostStartPos?_eq_some {w s : List α} (hinf : s <:+: w) :
    ∃ i, rightmostStartPos? w s = some i ∧ OccursStartingAt s w i ∧
      ∀ j, OccursStartingAt s w j → j ≤ i := by
  have hne : (startPositions w s).Nonempty := startPositions_nonempty_iff.mpr hinf
  refine ⟨(startPositions w s).max' hne, ?_, ?_, ?_⟩
  · simp [rightmostStartPos?, hne]
  · exact mem_startPositions_iff.mp (Finset.max'_mem _ hne)
  · intro j hj
    exact Finset.le_max' _ j (mem_startPositions_iff.mpr hj)

/-- Leftmost end position in `w` and rightmost start position in `w.reverse` sum to `w.length - 1`.
-/
theorem leftmostEndPos?_add_rightmostStartPos?_reverse {w s : List α} (hs : s ≠ [])
    (hinf : s <:+: w) :
    ∃ i j, leftmostEndPos? w s = some i ∧ rightmostStartPos? w.reverse s.reverse = some j ∧
      i + j = w.length - 1 := by
  obtain ⟨i, hi_eq, hi_occ, hi_min⟩ := leftmostEndPos?_eq_some hs hinf
  have hinf_rev : s.reverse <:+: w.reverse := List.reverse_infix.mpr hinf
  obtain ⟨j, hj_eq, hj_occ, hj_max⟩ := rightmostStartPos?_eq_some hinf_rev
  refine ⟨i, j, hi_eq, hj_eq, ?_⟩
  have h1 : w.length - 1 - i ≤ j :=
    hj_max _ ((occursEndingAt_iff_occursStartingAt_reverse hi_occ.1).mp hi_occ)
  have hj_lt : j < w.length := by
    have hspos : 0 < s.length := List.length_pos_of_ne_nil hs
    have := hj_occ.1
    simp only [List.length_reverse] at this
    omega
  have h2 : i ≤ w.length - 1 - j := by
    apply hi_min
    have hidx : w.length - 1 - (w.length - 1 - j) = j := by omega
    rw [occursEndingAt_iff_occursStartingAt_reverse (by omega), hidx]
    exact hj_occ
  have := hi_occ.1
  omega

/-- Every suffixient set of `w` has cardinality at least `χ(w) = |S_r(w)|`. -/
theorem chi_le_card_of_isSuffixientSet {w : List α} {P : Finset ℕ} (hP : IsSuffixientSet w P) :
    chi w ≤ P.card := by
  classical
  have hmap : ∀ p ∈ sreFinset w, ∃ i ∈ P, OccursEndingAt (p.1 ++ [p.2]) w i := fun p hp =>
    hP.2 p (mem_sreFinset_iff.mp hp).1
  choose f hfP hfocc using hmap
  have hinj : Set.InjOn (fun p => if h : p ∈ sreFinset w then f p h else 0) (sreFinset w) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ sreFinset w := hp₁
    have hp₂' : p₂ ∈ sreFinset w := hp₂
    simp only [hp₁', hp₂', ↓reduceDIte] at heq
    exact sre_occursEndingAt_inj (mem_sreFinset_iff.mp hp₁') (mem_sreFinset_iff.mp hp₂')
      (hfocc p₁ hp₁') (heq ▸ hfocc p₂ hp₂')
  have hsub : (sreFinset w).image (fun p => if h : p ∈ sreFinset w then f p h else 0) ⊆ P := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    simp only [hp, ↓reduceDIte]
    exact hfP p hp
  calc chi w = (sreFinset w).card := rfl
    _ = ((sreFinset w).image (fun p => if h : p ∈ sreFinset w then f p h else 0)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.card := Finset.card_le_card hsub

/-- Any choice of one occurrence end position per SRE yields a suffixient set of size `χ(w)`. -/
theorem isSuffixientSet_of_sre_choice {w : List α} {f : List α × α → ℕ}
    (hf : ∀ p ∈ sreFinset w, OccursEndingAt (p.1 ++ [p.2]) w (f p)) :
    IsSuffixientSet w ((sreFinset w).image f) ∧ ((sreFinset w).image f).card = chi w := by
  constructor
  · refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact (hf p hp).1
    · intro p hp
      obtain ⟨v, huv, hv⟩ := exists_sre_suffix_of_isRightExtension hp
      have hvm : (v, p.2) ∈ sreFinset w := mem_sreFinset_iff.mpr hv
      refine ⟨f (v, p.2), Finset.mem_image_of_mem f hvm, ?_⟩
      have hocc := hf (v, p.2) hvm
      refine ⟨hocc.1, ?_⟩
      obtain ⟨s, rfl⟩ := huv
      have hsuf : (p.1 ++ [p.2]) <:+ (s ++ p.1 ++ [p.2]) := by
        rw [List.append_assoc]
        exact List.suffix_append s (p.1 ++ [p.2])
      exact hsuf.trans hocc.2
  · apply Finset.card_image_of_injOn
    intro p₁ hp₁ p₂ hp₂ heq
    exact sre_occursEndingAt_inj (mem_sreFinset_iff.mp hp₁) (mem_sreFinset_iff.mp hp₂)
      (hf p₁ hp₁) (heq ▸ hf p₂ hp₂)

/-- The canonical rightmost SSS: the set of rightmost occurrence end positions of all SREs. -/
def rightmostSSS (w : List α) : Finset ℕ :=
  (sreFinset w).image (fun p => (rightmostEndPos? w (p.1 ++ [p.2])).getD 0)

theorem mem_rightmostSSS_iff {w : List α} {j : ℕ} :
    j ∈ rightmostSSS w ↔
      ∃ p ∈ sreFinset w, (rightmostEndPos? w (p.1 ++ [p.2])).getD 0 = j := by
  simp [rightmostSSS]

/-- The canonical leftmost SSS: the set of leftmost occurrence end positions of all SREs. -/
def leftmostSSS (w : List α) : Finset ℕ :=
  (sreFinset w).image (fun p => (leftmostEndPos? w (p.1 ++ [p.2])).getD 0)

theorem mem_leftmostSSS_iff {w : List α} {j : ℕ} :
    j ∈ leftmostSSS w ↔
      ∃ p ∈ sreFinset w, (leftmostEndPos? w (p.1 ++ [p.2])).getD 0 = j := by
  simp [leftmostSSS]

/-- The rightmost SSS is a smallest suffixient set of `w` (`main.tex` line 476). -/
theorem isSSS_rightmostSSS (w : List α) : IsSSS w (rightmostSSS w) := by
  have hf : ∀ p ∈ sreFinset w,
      OccursEndingAt (p.1 ++ [p.2]) w ((rightmostEndPos? w (p.1 ++ [p.2])).getD 0) := by
    intro p hp
    have hsre := mem_sreFinset_iff.mp hp
    obtain ⟨i, hi, hocc, _⟩ := rightmostEndPos?_eq_some (by simp) hsre.1.2
    simpa [hi] using hocc
  obtain ⟨hsuf, hcard⟩ := isSuffixientSet_of_sre_choice hf
  exact ⟨hsuf, fun Q hQ => hcard.trans_le (chi_le_card_of_isSuffixientSet hQ)⟩

/-- The leftmost SSS is a smallest suffixient set of `w` (`main.tex` line 659). -/
theorem isSSS_leftmostSSS (w : List α) : IsSSS w (leftmostSSS w) := by
  have hf : ∀ p ∈ sreFinset w,
      OccursEndingAt (p.1 ++ [p.2]) w ((leftmostEndPos? w (p.1 ++ [p.2])).getD 0) := by
    intro p hp
    have hsre := mem_sreFinset_iff.mp hp
    obtain ⟨i, hi, hocc, _⟩ := leftmostEndPos?_eq_some (by simp) hsre.1.2
    simpa [hi] using hocc
  obtain ⟨hsuf, hcard⟩ := isSuffixientSet_of_sre_choice hf
  exact ⟨hsuf, fun Q hQ => hcard.trans_le (chi_le_card_of_isSuffixientSet hQ)⟩

/-- Every smallest suffixient set of `w` has cardinality `χ(w) = |S_r(w)|`. -/
theorem IsSSS.card_eq_chi {w : List α} {P : Finset ℕ} (hP : IsSSS w P) :
    P.card = chi w := by
  have h1 : chi w ≤ P.card := chi_le_card_of_isSuffixientSet hP.1
  have h2 : P.card ≤ (rightmostSSS w).card := hP.2 _ (isSSS_rightmostSSS w).1
  have hf : ∀ p ∈ sreFinset w,
      OccursEndingAt (p.1 ++ [p.2]) w ((rightmostEndPos? w (p.1 ++ [p.2])).getD 0) := by
    intro p hp
    obtain ⟨i, hi, hocc, _⟩ := rightmostEndPos?_eq_some (by simp) (mem_sreFinset_iff.mp hp).1.2
    simpa [hi] using hocc
  have h3 : (rightmostSSS w).card = chi w := (isSuffixientSet_of_sre_choice hf).2
  omega

/-- Exact characterization of smallest suffixient sets (`main.tex` lines 136–140): `P` is an SSS
of `w` iff `P` is the image of `S_r(w)` under some choice of occurrence end positions. -/
theorem isSSS_iff_exists_choice {w : List α} {P : Finset ℕ} :
    IsSSS w P ↔
      ∃ f : List α × α → ℕ,
        (∀ p ∈ sreFinset w, OccursEndingAt (p.1 ++ [p.2]) w (f p)) ∧
        P = (sreFinset w).image f := by
  classical
  constructor
  · intro hP
    have hmap : ∀ p ∈ sreFinset w, ∃ i ∈ P, OccursEndingAt (p.1 ++ [p.2]) w i := fun p hp =>
      hP.1.2 p (mem_sreFinset_iff.mp hp).1
    choose g hgP hgocc using hmap
    let f : List α × α → ℕ := fun p => if h : p ∈ sreFinset w then g p h else 0
    have hf : ∀ p ∈ sreFinset w, OccursEndingAt (p.1 ++ [p.2]) w (f p) := by
      intro p hp
      simp only [f, hp, ↓reduceDIte]
      exact hgocc p hp
    have hsub : (sreFinset w).image f ⊆ P := by
      intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      simp only [f, hp, ↓reduceDIte]
      exact hgP p hp
    have hcard : ((sreFinset w).image f).card = P.card := by
      rw [(isSuffixientSet_of_sre_choice hf).2, hP.card_eq_chi]
    exact ⟨f, hf, (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨hsuf, hcard⟩ := isSuffixientSet_of_sre_choice hf
    exact ⟨hsuf, fun Q hQ => hcard.trans_le (chi_le_card_of_isSuffixientSet hQ)⟩

/-- Decidability of `IsSuffixientSet w P`. -/
theorem isSuffixientSet_iff_finset {w : List α} {P : Finset ℕ} :
    IsSuffixientSet w P ↔
      (∀ i ∈ P, i < w.length) ∧
      ∀ p ∈ rightExtFinset w, ∃ i ∈ P, OccursEndingAt (p.1 ++ [p.2]) w i := by
  simp only [IsSuffixientSet, mem_rightExtFinset_iff]

instance instDecidableIsSuffixientSet (w : List α) (P : Finset ℕ) :
    Decidable (IsSuffixientSet w P) :=
  decidable_of_iff _ isSuffixientSet_iff_finset.symm

/-- Decidability of `IsSSS w P`: a suffixient set is an SSS iff its cardinality equals `χ(w)`. -/
theorem isSSS_iff_isSuffixientSet_and_card {w : List α} {P : Finset ℕ} :
    IsSSS w P ↔ IsSuffixientSet w P ∧ P.card = chi w := by
  constructor
  · intro h
    exact ⟨h.1, h.card_eq_chi⟩
  · rintro ⟨hsuf, hcard⟩
    exact ⟨hsuf, fun Q hQ => hcard.le.trans (chi_le_card_of_isSuffixientSet hQ)⟩

instance instDecidableIsSSS (w : List α) (P : Finset ℕ) : Decidable (IsSSS w P) :=
  decidable_of_iff _ isSSS_iff_isSuffixientSet_and_card.symm

end Decidable

/-- Prepending a fresh symbol `sent ∉ w` does not alter right-maximality of nonempty strings. -/
theorem isRightMaximal_cons_of_not_mem {w u : List α} {sent : α} (hsent : sent ∉ w)
    (hu : u ≠ []) : IsRightMaximal (sent :: w) u ↔ IsRightMaximal w u := by
  constructor
  · rintro ⟨x, y, hxy, hux, huy⟩
    have hsub : ∀ c, (u ++ [c]) <:+: (sent :: w) →
        (u ++ [c]) <:+: w ∨ (u ++ [c]) <+: (sent :: w) := by
      intro c hc
      obtain ⟨l, r, hlr⟩ := hc
      cases l with
      | nil => exact Or.inr ⟨r, by simpa using hlr⟩
      | cons a l' =>
        simp only [List.cons_append] at hlr
        exact Or.inl ⟨l', r, (List.cons.inj hlr).2⟩
    have hnotboth : ¬ ((u ++ [x]) <+: (sent :: w) ∧ (u ++ [y]) <+: (sent :: w)) := by
      rintro ⟨⟨rx, hrx⟩, ⟨ry, hry⟩⟩
      have heq : (u ++ [x]) ++ rx = (u ++ [y]) ++ ry := hrx.trans hry.symm
      rw [List.append_assoc, List.append_assoc] at heq
      have hxy' := List.append_cancel_left heq
      exact hxy (List.cons.inj hxy').1
    have hsent_of_pref : ∀ c, (u ++ [c]) <+: (sent :: w) → sent ∈ u := by
      intro c ⟨r, hr⟩
      cases u with
      | nil => exact absurd rfl hu
      | cons a u' =>
        simp only [List.cons_append] at hr
        have ha : a = sent := (List.cons.inj hr).1
        simp [ha]
    rcases hsub x hux with hx_w | hx_p
    · rcases hsub y huy with hy_w | hy_p
      · exact ⟨x, y, hxy, hx_w, hy_w⟩
      · have hsu : sent ∈ u := hsent_of_pref y hy_p
        exact absurd (hx_w.subset (List.mem_append_left [x] hsu)) hsent
    · rcases hsub y huy with hy_w | hy_p
      · have hsu : sent ∈ u := hsent_of_pref x hx_p
        exact absurd (hy_w.subset (List.mem_append_left [y] hsu)) hsent
      · exact absurd ⟨hx_p, hy_p⟩ hnotboth
  · rintro ⟨x, y, hxy, hux, huy⟩
    exact ⟨x, y, hxy, hux.trans (List.suffix_cons sent w).isInfix,
      huy.trans (List.suffix_cons sent w).isInfix⟩

/-! ## Example 1 (`ex:suffixient_example`, `main.tex` lines 142–145) -/

/-- First example string `w = aabaababa$` from Example 1 (`ex:suffixient_example`). -/
def example1W : List Char :=
  ['a', 'a', 'b', 'a', 'a', 'b', 'a', 'b', 'a', '$']

/-- Second example string `v = aabaabaab$` from Example 1 (`ex:suffixient_example`). -/
def example1V : List Char :=
  ['a', 'a', 'b', 'a', 'a', 'b', 'a', 'a', 'b', '$']

/-- The finset of all smallest suffixient sets of a string `w`. -/
def allSSSs [DecidableEq α] (w : List α) : Finset (Finset ℕ) :=
  (Finset.range w.length).powerset.filter (fun P => IsSSS w P)

theorem mem_allSSSs_iff [DecidableEq α] {w : List α} {P : Finset ℕ} :
    P ∈ allSSSs w ↔ IsSSS w P := by
  simp only [allSSSs, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro hP i hi
  exact Finset.mem_range.mpr (hP.1.1 i hi)

private def infixBool [DecidableEq α] (u w : List α) : Bool :=
  w.tails.any (fun t => u.isPrefixOf t)

private theorem infixBool_eq_true_iff [DecidableEq α] {u w : List α} :
    infixBool u w = true ↔ u <:+: w := by
  simp only [infixBool, List.any_eq_true, List.mem_tails, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t, ht, hu⟩
    exact hu.isInfix.trans ht.isInfix
  · rintro ⟨l, r, rfl⟩
    refine ⟨u ++ r, ?_, List.prefix_append u r⟩
    rw [List.append_assoc]
    exact List.suffix_append l (u ++ r)

private def rightMaxWith [DecidableEq α] (alph : List α) (w u : List α) : Bool :=
  alph.any (fun x => alph.any (fun y =>
    !(decide (x = y)) && infixBool (u ++ [x]) w && infixBool (u ++ [y]) w))

private theorem rightMaxWith_eq_true_iff [DecidableEq α] {alph w u : List α}
    (halph : ∀ c, c ∈ alph ↔ c ∈ w) :
    rightMaxWith alph w u = true ↔ IsRightMaximal w u := by
  simp only [rightMaxWith, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, infixBool_eq_true_iff, halph]
  rw [isRightMaximal_iff_mem_alphabet]
  simp only [alphabetFinset, List.mem_toFinset, and_assoc]

private def sreListWith [DecidableEq α] (alph : List α) (w : List α) : List (List α × α) :=
  let infs := (w.tails.flatMap List.inits).eraseDups
  let rm := infs.filter (rightMaxWith alph w)
  let rext := (rm.flatMap (fun u => alph.map (fun x => (u, x)))).filter
    (fun p => infixBool (p.1 ++ [p.2]) w)
  rext.filter (fun p => alph.all (fun z => !(rext.any (fun q => decide (q = (z :: p.1, p.2))))))

private theorem toFinset_sreListWith [DecidableEq α] {alph w : List α}
    (halph : ∀ c, c ∈ alph ↔ c ∈ w) :
    (sreListWith alph w).toFinset = sreFinset w := by
  let rext :=
    (((w.tails.flatMap List.inits).eraseDups.filter (rightMaxWith alph w)).flatMap
      (fun u => alph.map (fun x => (u, x)))).filter
      (fun p => infixBool (p.1 ++ [p.2]) w)
  have hmem_rext : ∀ p, p ∈ rext ↔ IsRightExtension w p := by
    rintro ⟨u, x⟩
    simp only [rext, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_eraseDups,
      List.mem_tails, List.mem_inits, rightMaxWith_eq_true_iff halph, infixBool_eq_true_iff,
      halph]
    constructor
    · rintro ⟨⟨v, ⟨_, hrm⟩, y, _, heq⟩, hux⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hrm, hux⟩
    · intro h
      refine ⟨⟨u, ⟨?_, h.1⟩, x, h.2.subset (by simp), rfl⟩, h.2⟩
      obtain ⟨l, r, hlr⟩ := h.1.isInfix
      refine ⟨u ++ r, ?_, List.prefix_append u r⟩
      rw [← hlr, List.append_assoc]
      exact List.suffix_append l (u ++ r)
  ext ⟨u, x⟩
  have hmem_sre : (u, x) ∈ sreListWith alph w ↔
      (u, x) ∈ rext ∧ ∀ z ∈ alph, ¬ (z :: u, x) ∈ rext := by
    change (u, x) ∈ rext.filter
      (fun p => alph.all (fun z => !(rext.any (fun q => decide (q = (z :: p.1, p.2)))))) ↔ _
    rw [List.mem_filter]
    refine and_congr_right fun _ => ?_
    simp only [List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    refine forall₂_congr fun z _ => ?_
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
    exact ⟨fun h hm => h _ hm rfl, fun h q hq heq => h (heq ▸ hq)⟩
  rw [List.mem_toFinset, hmem_sre, hmem_rext, mem_sreFinset_iff, isSRE_iff_forall_alphabet]
  simp only [alphabetFinset, List.mem_toFinset]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h z hz
    exact (hmem_rext _).not.mp (h z ((halph z).mpr hz))
  · intro h z hz
    exact (hmem_rext _).not.mpr (h z ((halph z).mp hz))

private def endPosList [DecidableEq α] (w s : List α) : List ℕ :=
  (List.range w.length).filter (fun i => s.isSuffixOf (w.take (i + 1)))

private theorem toFinset_endPosList [DecidableEq α] (w s : List α) :
    (endPosList w s).toFinset = endPositions w s := by
  ext i
  simp only [endPosList, List.mem_toFinset, List.mem_filter, List.mem_range,
    List.isSuffixOf_iff_suffix, mem_endPositions_iff, OccursEndingAt]

/-- Example 1 (`ex:suffixient_example`): `S_r(aabaababa$) = {(aaba, a), (aaba, b), (aba, $)}`. -/
theorem example1_w_sreFinset :
    sreFinset example1W =
      {(['a', 'a', 'b', 'a'], 'a'), (['a', 'a', 'b', 'a'], 'b'), (['a', 'b', 'a'], '$')} := by
  have halph : ∀ c : Char, c ∈ ['a', 'b', '$'] ↔ c ∈ example1W := by
    intro c
    simp only [example1W, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  rw [← toFinset_sreListWith halph]
  have h : sreListWith ['a', 'b', '$'] example1W =
      [(['a', 'a', 'b', 'a'], 'a'), (['a', 'a', 'b', 'a'], 'b'), (['a', 'b', 'a'], '$')] := rfl
  rw [h]
  simp

private theorem example1W_endPos_a :
    endPositions example1W (['a', 'a', 'b', 'a'] ++ ['a']) = {4} := by
  rw [← toFinset_endPosList]
  have h : endPosList example1W (['a', 'a', 'b', 'a'] ++ ['a']) = [4] := rfl
  rw [h]; simp

private theorem example1W_endPos_b :
    endPositions example1W (['a', 'a', 'b', 'a'] ++ ['b']) = {7} := by
  rw [← toFinset_endPosList]
  have h : endPosList example1W (['a', 'a', 'b', 'a'] ++ ['b']) = [7] := rfl
  rw [h]; simp

private theorem example1W_endPos_d :
    endPositions example1W (['a', 'b', 'a'] ++ ['$']) = {9} := by
  rw [← toFinset_endPosList]
  have h : endPosList example1W (['a', 'b', 'a'] ++ ['$']) = [9] := rfl
  rw [h]; simp

private theorem example1W_choice_eq (f : List Char × Char → ℕ)
    (hf : ∀ p ∈ sreFinset example1W, OccursEndingAt (p.1 ++ [p.2]) example1W (f p)) :
    (sreFinset example1W).image f = {4, 7, 9} := by
  rw [example1_w_sreFinset] at hf ⊢
  have h1 : f (['a', 'a', 'b', 'a'], 'a') = 4 := by
    have hm := mem_endPositions_iff.mpr
      (hf _ (Finset.mem_insert_self _ _))
    dsimp only at hm
    rwa [example1W_endPos_a, Finset.mem_singleton] at hm
  have h2 : f (['a', 'a', 'b', 'a'], 'b') = 7 := by
    have hm := mem_endPositions_iff.mpr
      (hf _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    dsimp only at hm
    rwa [example1W_endPos_b, Finset.mem_singleton] at hm
  have h3 : f (['a', 'b', 'a'], '$') = 9 := by
    have hm := mem_endPositions_iff.mpr
      (hf _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    dsimp only at hm
    rwa [example1W_endPos_d, Finset.mem_singleton] at hm
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, h1, h2, h3]

/-- Example 1 (`ex:suffixient_example`): `aabaababa$` has the unique SSS `{4, 7, 9}`
(`{5, 8, 10}` in `1`-based indexing). -/
theorem example1_w_unique_isSSS (P : Finset ℕ) :
    IsSSS example1W P ↔ P = {4, 7, 9} := by
  rw [isSSS_iff_exists_choice]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact example1W_choice_eq f hf
  · rintro rfl
    let g : List Char × Char → ℕ := fun p => if p.2 = 'a' then 4 else if p.2 = 'b' then 7 else 9
    refine ⟨g, ?_, ?_⟩
    · rw [example1_w_sreFinset]
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp1
      · exact mem_endPositions_iff.mp
          (by rw [example1W_endPos_a]; exact Finset.mem_singleton_self 4)
      · rcases Finset.mem_insert.mp hp1 with rfl | hp2
        · exact mem_endPositions_iff.mp
            (by rw [example1W_endPos_b]; exact Finset.mem_singleton_self 7)
        · rw [Finset.mem_singleton] at hp2
          subst hp2
          exact mem_endPositions_iff.mp
            (by rw [example1W_endPos_d]; exact Finset.mem_singleton_self 9)
    · have hg1 : g (['a', 'a', 'b', 'a'], 'a') = 4 := rfl
      have hg2 : g (['a', 'a', 'b', 'a'], 'b') = 7 := rfl
      have hg3 : g (['a', 'b', 'a'], '$') = 9 := rfl
      rw [example1_w_sreFinset, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
        hg1, hg2, hg3]

/-- Example 1 (`ex:suffixient_example`):
`S_r(aabaabaab$) = {(a, a), (a, b), (aabaab, a), (aabaab, $)}`. -/
theorem example1_v_sreFinset :
    sreFinset example1V =
      {(['a'], 'a'), (['a'], 'b'),
       (['a', 'a', 'b', 'a', 'a', 'b'], 'a'), (['a', 'a', 'b', 'a', 'a', 'b'], '$')} := by
  have halph : ∀ c : Char, c ∈ ['a', 'b', '$'] ↔ c ∈ example1V := by
    intro c
    simp only [example1V, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  rw [← toFinset_sreListWith halph]
  have h : sreListWith ['a', 'b', '$'] example1V =
      [(['a'], 'a'), (['a'], 'b'),
       (['a', 'a', 'b', 'a', 'a', 'b'], 'a'), (['a', 'a', 'b', 'a', 'a', 'b'], '$')] := rfl
  rw [h]
  simp

private theorem example1V_endPos_aa :
    endPositions example1V (['a'] ++ ['a']) = {1, 4, 7} := by
  rw [← toFinset_endPosList]
  have h : endPosList example1V (['a'] ++ ['a']) = [1, 4, 7] := rfl
  rw [h]; simp

private theorem example1V_endPos_ab :
    endPositions example1V (['a'] ++ ['b']) = {2, 5, 8} := by
  rw [← toFinset_endPosList]
  have h : endPosList example1V (['a'] ++ ['b']) = [2, 5, 8] := rfl
  rw [h]; simp

private theorem example1V_endPos_long_a :
    endPositions example1V (['a', 'a', 'b', 'a', 'a', 'b'] ++ ['a']) = {6} := by
  rw [← toFinset_endPosList]
  have h : endPosList example1V (['a', 'a', 'b', 'a', 'a', 'b'] ++ ['a']) = [6] := rfl
  rw [h]; simp

private theorem example1V_endPos_long_d :
    endPositions example1V (['a', 'a', 'b', 'a', 'a', 'b'] ++ ['$']) = {9} := by
  rw [← toFinset_endPosList]
  have h : endPosList example1V (['a', 'a', 'b', 'a', 'a', 'b'] ++ ['$']) = [9] := rfl
  rw [h]; simp

private def example1V_s9 : Finset (Finset ℕ) :=
  (({1, 4, 7} : Finset ℕ) ×ˢ ({2, 5, 8} : Finset ℕ)).image (fun p => {p.1, p.2, 6, 9})

private theorem example1V_s9_props :
    example1V_s9.card = 9 ∧ ({1, 2, 6, 9} : Finset ℕ) ∈ example1V_s9 ∧
    ({1, 5, 6, 9} : Finset ℕ) ∈ example1V_s9 := by
  decide

private theorem example1V_choice_mem (f : List Char × Char → ℕ)
    (hf : ∀ p ∈ sreFinset example1V, OccursEndingAt (p.1 ++ [p.2]) example1V (f p)) :
    (sreFinset example1V).image f ∈ example1V_s9 := by
  rw [example1_v_sreFinset] at hf ⊢
  have h1 : f (['a'], 'a') ∈ ({1, 4, 7} : Finset ℕ) := by
    have hm := mem_endPositions_iff.mpr (hf _ (Finset.mem_insert_self _ _))
    dsimp only at hm
    rwa [example1V_endPos_aa] at hm
  have h2 : f (['a'], 'b') ∈ ({2, 5, 8} : Finset ℕ) := by
    have hm := mem_endPositions_iff.mpr
      (hf _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    dsimp only at hm
    rwa [example1V_endPos_ab] at hm
  have h3 : f (['a', 'a', 'b', 'a', 'a', 'b'], 'a') = 6 := by
    have hm := mem_endPositions_iff.mpr
      (hf _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    dsimp only at hm
    rwa [example1V_endPos_long_a, Finset.mem_singleton] at hm
  have h4 : f (['a', 'a', 'b', 'a', 'a', 'b'], '$') = 9 := by
    have hm := mem_endPositions_iff.mpr
      (hf _ (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    dsimp only at hm
    rwa [example1V_endPos_long_d, Finset.mem_singleton] at hm
  refine Finset.mem_image.mpr ⟨(f (['a'], 'a'), f (['a'], 'b')),
    Finset.mem_product.mpr ⟨h1, h2⟩, ?_⟩
  rw [Finset.image_insert, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
    h3, h4]

private theorem example1V_isSSS_of_mem_s9 {P : Finset ℕ} (hP : P ∈ example1V_s9) :
    IsSSS example1V P := by
  rw [isSSS_iff_exists_choice]
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  dsimp only at hi hj ⊢
  let f : List Char × Char → ℕ := fun p =>
    match p.1.length, p.2 with
    | 1, 'a' => i
    | 1, 'b' => j
    | _, 'a' => 6
    | _, _ => 9
  refine ⟨f, ?_, ?_⟩
  · rw [example1_v_sreFinset]
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp1
    · exact mem_endPositions_iff.mp (by dsimp only [f]; rw [example1V_endPos_aa]; exact hi)
    · rcases Finset.mem_insert.mp hp1 with rfl | hp2
      · exact mem_endPositions_iff.mp (by dsimp only [f]; rw [example1V_endPos_ab]; exact hj)
      · rcases Finset.mem_insert.mp hp2 with rfl | hp3
        · exact mem_endPositions_iff.mp
            (by dsimp only [f]; rw [example1V_endPos_long_a]; exact Finset.mem_singleton_self 6)
        · rw [Finset.mem_singleton] at hp3
          subst hp3
          exact mem_endPositions_iff.mp
            (by dsimp only [f]; rw [example1V_endPos_long_d]; exact Finset.mem_singleton_self 9)
  · have hf1 : f (['a'], 'a') = i := rfl
    have hf2 : f (['a'], 'b') = j := rfl
    have hf3 : f (['a', 'a', 'b', 'a', 'a', 'b'], 'a') = 6 := rfl
    have hf4 : f (['a', 'a', 'b', 'a', 'a', 'b'], '$') = 9 := rfl
    rw [example1_v_sreFinset, Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_singleton, hf1, hf2, hf3, hf4]

/-- Example 1 (`ex:suffixient_example`): `aabaabaab$` has exactly `9` smallest suffixient sets,
including `{1, 2, 6, 9}` (`{2, 3, 7, 10}` in `1`-based indexing) and `{1, 5, 6, 9}`
(`{2, 6, 7, 10}` in `1`-based indexing). -/
theorem example1_v_allSSS_card :
    (allSSSs example1V).card = 9 ∧
    IsSSS example1V {1, 2, 6, 9} ∧
    IsSSS example1V {1, 5, 6, 9} := by
  have hall : allSSSs example1V = example1V_s9 := by
    ext P
    rw [mem_allSSSs_iff]
    constructor
    · intro hP
      obtain ⟨f, hf, rfl⟩ := isSSS_iff_exists_choice.mp hP
      exact example1V_choice_mem f hf
    · exact example1V_isSSS_of_mem_s9
  obtain ⟨hcard, hm1, hm2⟩ := example1V_s9_props
  exact ⟨by rw [hall, hcard], mem_allSSSs_iff.mp (by rw [hall]; exact hm1),
    mem_allSSSs_iff.mp (by rw [hall]; exact hm2)⟩

end Papers.arxiv_2604_27548
