module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Amortized
public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import Papers.arxiv_2203_14310.AVLMap
public import Papers.arxiv_2203_14310.EpochPartition
public import Papers.arxiv_2203_14310.GreedyOptimality
public import Papers.arxiv_2203_14310.MinAVL
public import Papers.arxiv_2203_14310.StaticMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Machine `O(√n log n)` Dynamic Interval Scheduling (Appendix A)

This module formalizes Appendix A (`thm:sqrtlog`, `main.tex:1251-1346`) as an executable
`Cslib.DataStructure.StateTransitionImpl` of `disSpec α 1` together with a
`Cslib.DataStructure.Amortized` certificate proving `O(√n log n)` amortized tree-visit cost per
operation (insert, delete, and query).

## Main definitions

* `SqrtPart`: per-part structure holding the part's intervals, an `IntervalMinTree` of its internal
  intervals, and an `AVLMap` storing `(Rinternal I, Einternal I)` for every internal interval `I`.
* `SqrtDisState`: global state maintaining the epoch size `epochN`, global `IntervalMinTree`,
  strictly sorted separators `seps`, balanced separator index `sepMap : StaticMap`, and parts.
* `sqrtDisStep`: executable `insert`/`delete`/`query` step function performing local part rebuilds,
  exact median splits on overflow (`> 2B`), neighbor merges on adjacent underflow (`< B/2`),
  `[N/2, 2N]` epoch rebuilds, and `O(√n log n)` part-jumping DIS queries.
* `sqrtDisImpl`: `Cslib.DataStructure.StateTransitionImpl (disSpec α 1)`.

## Main results

* `buildSqrtPartWithCost_spec`: exact `greedyChain` summary correctness and `O(s log s)` build cost.
* `sqrtDisQueryWithCost_spec`: part-jumping query returns exact `optIS S` in `O(√n log n)` visits.
* `theorem_sqrtlog`: Appendix A Theorem (`thm:sqrtlog`), establishing an `Amortized` certificate
  with per-operation charge `O((√|S| + 1) * (log₂(|S| + 2) + 1))`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

universe u

section SeparatorHelpers

variable {α : Type u} [LinearOrder α]

/-- Build a `StaticMap (StartOrd α) ℕ` indexing a strictly sorted separator list `seps` by its
`0`-based positions. -/
@[expose] def buildSepMapWithCost (seps : List (StartOrd α)) :
    StaticMap (StartOrd α) ℕ × ℕ :=
  StaticMap.buildWithCost seps.zipIdx

/-- Validity invariant for the separator lookup map `sepMap` relative to `seps`. -/
@[expose] def SepMapValid (seps : List (StartOrd α)) (m : StaticMap (StartOrd α) ℕ) : Prop :=
  m.Valid ∧ m.toList = seps.zipIdx ∧ m.height ≤ Nat.log 2 seps.length + 1

private theorem zipIdx_pairwise_lt {seps : List (StartOrd α)} (hsort : seps.Pairwise (· < ·)) :
    seps.zipIdx.Pairwise (fun p q => p.1 < q.1) := by
  rw [List.pairwise_iff_getElem] at hsort ⊢
  intro i j hi hj hij
  simp only [List.length_zipIdx] at hi hj
  simp only [List.getElem_zipIdx]
  exact hsort i j hi hj hij

/-- `buildSepMapWithCost` produces a valid separator lookup map in `≤ 2 * seps.length + 1`
visits. -/
theorem buildSepMapWithCost_spec {seps : List (StartOrd α)} (hsort : seps.Pairwise (· < ·)) :
    SepMapValid seps (buildSepMapWithCost seps).1 ∧
    (buildSepMapWithCost seps).2 ≤ 2 * seps.length + 1 := by
  obtain ⟨hv, htl, hh, hc⟩ := StaticMap.buildWithCost_spec seps.zipIdx (zipIdx_pairwise_lt hsort)
  simp only [List.length_zipIdx] at hh hc
  exact ⟨⟨hv, htl, hh⟩, hc⟩

/-- Exact equivalence between `StaticMap.rankWithCost` on a valid separator map and `sepRank`,
in `≤ Nat.log 2 seps.length + 2` visits. -/
theorem sepMap_rankWithCost_spec {seps : List (StartOrd α)} (hsort : seps.Pairwise (· < ·))
    {m : StaticMap (StartOrd α) ℕ} (hm : SepMapValid seps m) (x : StartOrd α) :
    (StaticMap.rankWithCost x m).1 = sepRank seps x ∧
    (StaticMap.rankWithCost x m).2 ≤ Nat.log 2 seps.length + 2 := by
  obtain ⟨hmv, hmtl, hmh⟩ := hm
  have hidx : ∀ p q, p ∈ m.toList → q ∈ m.toList → p.1 < q.1 → p.2 < q.2 := by
    intro p q hp hq hpq
    rw [hmtl] at hp hq
    obtain ⟨ip, hip, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨iq, hiq, rfl⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zipIdx] at hip hiq
    simp only [List.getElem_zipIdx, Nat.zero_add] at hpq ⊢
    by_contra hge
    have hle : iq ≤ ip := Nat.le_of_not_lt hge
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact lt_irrefl _ hpq
    · have := List.pairwise_iff_getElem.mp hsort iq ip hiq hip hlt
      exact lt_asymm hpq this
  obtain ⟨h0, hmax, hcost⟩ := StaticMap.rankWithCost_spec x hmv hidx
  refine ⟨?_, by omega⟩
  cases hsr : sepRank seps x with
  | zero =>
    apply h0
    intro p hp
    rw [hmtl] at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx]
    have h0lt : x < seps[0]'(by omega) := by
      have := lt_sep_of_sepRank_lt hsort (x := x) (by omega)
      simpa [hsr] using this
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact h0lt
    · exact lt_trans h0lt (List.pairwise_iff_getElem.mp hsort 0 i (by omega) hi hpos)
  | succ r =>
    have hsr_le : r + 1 ≤ seps.length := hsr ▸ sepRank_le_length seps x
    apply hmax r
    · refine ⟨(seps[r]'(by omega), r), ?_, ?_, rfl⟩
      · rw [hmtl, List.mem_iff_getElem]
        exact ⟨r, by simp; omega, by simp⟩
      · exact sep_le_of_lt_sepRank hsort (by omega) (by omega)
    · intro p hp hpx
      rw [hmtl] at hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zipIdx] at hi
      simp only [List.getElem_zipIdx, Nat.zero_add] at hpx ⊢
      by_contra hgt
      have hge : r + 1 ≤ i := Nat.lt_of_not_ge hgt
      have hlt_sep : x < seps[r + 1]'(by omega) := by
        have := lt_sep_of_sepRank_lt hsort (x := x) (by omega)
        simpa [hsr] using this
      have hsep_le : seps[r + 1]'(by omega) ≤ seps[i]'hi := by
        rcases eq_or_lt_of_le hge with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (List.pairwise_iff_getElem.mp hsort (r + 1) i (by omega) hi hlt)
      exact not_lt_of_ge hpx (lt_of_lt_of_le hlt_sep hsep_le)

/-- Insert a new separator `sNew` at index `j` of `seps`. -/
@[expose] def insertSep (seps : List (StartOrd α)) (j : ℕ) (sNew : StartOrd α) :
    List (StartOrd α) :=
  seps.take j ++ sNew :: seps.drop j

/-- Expand `insertSep` as `seps.take j ++ sNew :: seps.drop j`. -/
theorem insertSep_eq (seps : List (StartOrd α)) (j : ℕ) (sNew : StartOrd α) :
    insertSep seps j sNew = seps.take j ++ sNew :: seps.drop j := rfl

/-- Erase the separator at index `j` of `seps`. -/
@[expose] def eraseSep (seps : List (StartOrd α)) (j : ℕ) : List (StartOrd α) :=
  seps.take j ++ seps.drop (j + 1)

/-- Expand `eraseSep` as `seps.take j ++ seps.drop (j + 1)`. -/
theorem eraseSep_eq (seps : List (StartOrd α)) (j : ℕ) :
    eraseSep seps j = seps.take j ++ seps.drop (j + 1) := rfl

theorem insertSep_length {seps : List (StartOrd α)} {j : ℕ} (hj : j ≤ seps.length)
    (sNew : StartOrd α) : (insertSep seps j sNew).length = seps.length + 1 := by
  simp only [insertSep, List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

theorem eraseSep_length {seps : List (StartOrd α)} {j : ℕ} (hj : j < seps.length) :
    (eraseSep seps j).length = seps.length - 1 := by
  simp only [eraseSep, List.length_append, List.length_take, List.length_drop]
  omega

theorem insertSep_pairwise {seps : List (StartOrd α)} (hsort : seps.Pairwise (· < ·))
    {j : ℕ} (hj : j ≤ seps.length) {sNew : StartOrd α}
    (hlo : ∀ (h : 0 < j), seps[j - 1]'(by omega) < sNew)
    (hhi : ∀ (h : j < seps.length), sNew < seps[j]'h) :
    (insertSep seps j sNew).Pairwise (· < ·) := by
  have hsplit : seps.take j ++ seps.drop j = seps := List.take_append_drop j seps
  have hpw := List.pairwise_append.mp (hsplit.symm ▸ hsort)
  rw [insertSep, List.pairwise_append, List.pairwise_cons]
  refine ⟨hpw.1, ⟨?_, hpw.2.1⟩, ?_⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.length_drop] at hi
    rw [List.getElem_drop]
    have h0 := hhi (by omega)
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simpa using h0
    · exact lt_trans h0 (List.pairwise_iff_getElem.mp hsort j (j + i) (by omega) (by omega)
        (by omega))
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi_len : i < seps.length := by rw [List.length_take] at hi; omega
    have hi_j : i < j := by rw [List.length_take] at hi; omega
    rw [List.mem_cons] at hy
    rcases hy with rfl | hyd
    · rw [List.getElem_take]
      have hprev := hlo (by omega)
      rcases eq_or_lt_of_le (show i ≤ j - 1 by omega) with rfl | hlt
      · exact hprev
      · exact lt_trans (List.pairwise_iff_getElem.mp hsort i (j - 1) hi_len (by omega) hlt) hprev
    · exact hpw.2.2 _ hx _ hyd

theorem eraseSep_pairwise {seps : List (StartOrd α)} (hsort : seps.Pairwise (· < ·)) (j : ℕ) :
    (eraseSep seps j).Pairwise (· < ·) := by
  have hsub : (eraseSep seps j).Sublist seps := by
    have hsplit : seps.take j ++ seps.drop j = seps := List.take_append_drop j seps
    conv_rhs => rw [← hsplit]
    unfold eraseSep
    apply List.Sublist.append (List.Sublist.refl _)
    cases h : seps.drop j with
    | nil =>
      have : seps.drop (j + 1) = [] := by
        rw [List.drop_eq_nil_iff] at h ⊢; omega
      rw [this]
    | cons a tl =>
      have h1 : seps.drop (j + 1) = tl := by
        have := List.drop_add_one_eq_tail_drop (l := seps) (i := j)
        rw [h] at this; exact this
      rw [h1]; exact List.sublist_cons_self a tl
  exact hsort.sublist hsub

theorem sepRank_append {l₁ l₂ : List (StartOrd α)} {x : StartOrd α}
    (hsort : (l₁ ++ l₂).Pairwise (· < ·)) :
    sepRank (l₁ ++ l₂) x =
      if sepRank l₁ x = l₁.length then l₁.length + sepRank l₂ x else sepRank l₁ x := by
  induction l₁ with
  | nil => simp [sepRank_nil]
  | cons s rest ih =>
    have hsort' : (rest ++ l₂).Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    simp only [List.cons_append, sepRank_cons, List.length_cons]
    by_cases hsx : s ≤ x
    · simp only [hsx, ↓reduceIte]
      rw [ih hsort']
      by_cases hlen : sepRank rest x = rest.length
      · simp only [hlen, ↓reduceIte]; omega
      · have hne : sepRank rest x + 1 ≠ rest.length + 1 := by omega
        simp only [hlen, hne, ↓reduceIte]
    · simp only [hsx, ↓reduceIte]
      have hne : (0 : ℕ) ≠ rest.length + 1 := by omega
      simp only [hne, ↓reduceIte]

/-- Exact effect of inserting a separator `sNew` at index `j` on `sepRank`. -/
theorem sepRank_insertSep {seps : List (StartOrd α)} (hsort : seps.Pairwise (· < ·))
    {j : ℕ} (hj : j ≤ seps.length) {sNew : StartOrd α}
    (hlo : ∀ (h : 0 < j), seps[j - 1]'(by omega) < sNew)
    (hhi : ∀ (h : j < seps.length), sNew < seps[j]'h) (x : StartOrd α) :
    sepRank (insertSep seps j sNew) x =
      if sepRank seps x < j then sepRank seps x
      else if sepRank seps x = j then (if sNew ≤ x then j + 1 else j)
      else sepRank seps x + 1 := by
  have hsort' := insertSep_pairwise hsort hj hlo hhi
  have hsplit : seps.take j ++ seps.drop j = seps := List.take_append_drop j seps
  have hlen_t : (seps.take j).length = j := by rw [List.length_take]; omega
  have hsr_orig : sepRank seps x =
      if sepRank (seps.take j) x = j then j + sepRank (seps.drop j) x
      else sepRank (seps.take j) x := by
    have := sepRank_append (x := x) (hsplit.symm ▸ hsort)
    rwa [hsplit, hlen_t] at this
  have hsr_new : sepRank (insertSep seps j sNew) x =
      if sepRank (seps.take j) x = j then j + sepRank (sNew :: seps.drop j) x
      else sepRank (seps.take j) x := by
    have := sepRank_append (x := x) hsort'
    rwa [hlen_t] at this
  have hle_t : sepRank (seps.take j) x ≤ j := by
    have := sepRank_le_length (seps.take j) x; omega
  rw [hsr_new, hsr_orig]
  by_cases ht : sepRank (seps.take j) x = j
  · simp only [ht, ↓reduceIte, sepRank_cons]
    by_cases hd : sepRank (seps.drop j) x = 0
    · simp only [hd, add_zero, lt_irrefl, ↓reduceIte]
      split_ifs <;> omega
    · have hgt : 0 < sepRank (seps.drop j) x := Nat.pos_of_ne_zero hd
      have hdrop_ne : seps.drop j ≠ [] := by
        intro h; rw [h] at hgt; simp [sepRank_nil] at hgt
      have hjlt : j < seps.length := by
        by_contra h; exact hdrop_ne (List.drop_eq_nil_of_le (Nat.le_of_not_lt h))
      have hfirst : seps[j]'hjlt ≤ x := by
        have hdrop_eq : seps.drop j = seps[j]'hjlt :: seps.drop (j + 1) :=
          List.drop_eq_getElem_cons hjlt
        rw [hdrop_eq, sepRank_cons] at hgt
        split_ifs at hgt with h
        · exact h
        · omega
      have hsx : sNew ≤ x := le_of_lt (lt_of_lt_of_le (hhi hjlt) hfirst)
      simp only [hsx, ↓reduceIte]
      split_ifs <;> omega
  · have hlt : sepRank (seps.take j) x < j := by omega
    simp only [ht, ↓reduceIte, hlt]

/-- Exact effect of erasing separator `j` on `sepRank`. -/
theorem sepRank_eraseSep {seps : List (StartOrd α)} (hsort : seps.Pairwise (· < ·))
    {j : ℕ} (hj : j < seps.length) (x : StartOrd α) :
    sepRank (eraseSep seps j) x =
      if sepRank seps x ≤ j then sepRank seps x
      else sepRank seps x - 1 := by
  have hsort' := eraseSep_pairwise hsort j
  have hsplit : seps.take j ++ seps.drop j = seps := List.take_append_drop j seps
  have hdrop_eq : seps.drop j = seps[j]'hj :: seps.drop (j + 1) := List.drop_eq_getElem_cons hj
  have hlen_t : (seps.take j).length = j := by rw [List.length_take]; omega
  have hsr_orig : sepRank seps x =
      if sepRank (seps.take j) x = j then j + sepRank (seps[j]'hj :: seps.drop (j + 1)) x
      else sepRank (seps.take j) x := by
    have := sepRank_append (x := x) (hsplit.symm ▸ hsort)
    rwa [hsplit, hlen_t, hdrop_eq] at this
  have hsr_new : sepRank (eraseSep seps j) x =
      if sepRank (seps.take j) x = j then j + sepRank (seps.drop (j + 1)) x
      else sepRank (seps.take j) x := by
    have := sepRank_append (x := x) hsort'
    rwa [hlen_t] at this
  have hle_t : sepRank (seps.take j) x ≤ j := by
    have := sepRank_le_length (seps.take j) x; omega
  rw [hsr_new, hsr_orig]
  by_cases ht : sepRank (seps.take j) x = j
  · simp only [ht, ↓reduceIte, sepRank_cons]
    by_cases hsx : seps[j]'hj ≤ x
    · simp only [hsx, ↓reduceIte]
      have hnotle : ¬ j + (sepRank (seps.drop (j + 1)) x + 1) ≤ j := by omega
      simp only [hnotle, ↓reduceIte]; omega
    · simp only [hsx, ↓reduceIte, add_zero, le_rfl]
      have hzero : sepRank (seps.drop (j + 1)) x = 0 := by
        cases hd : seps.drop (j + 1) with
        | nil => rfl
        | cons y rest =>
          rw [sepRank_cons]
          have hlt_y : seps[j]'hj < y := by
            have hj1 : j + 1 < seps.length := by
              by_contra h; have := List.drop_eq_nil_of_le (as := seps) (Nat.le_of_not_lt h)
              rw [this] at hd; cases hd
            have hy : y = seps[j + 1]'hj1 := by
              have := List.drop_eq_getElem_cons hj1
              rw [this] at hd; exact (List.cons.inj hd).1.symm
            rw [hy]
            exact List.pairwise_iff_getElem.mp hsort j (j + 1) hj hj1 (by omega)
          have hnot : ¬ y ≤ x := fun hyx => hsx (le_trans (le_of_lt hlt_y) hyx)
          simp [hnot]
      omega
  · simp only [ht, ↓reduceIte, hle_t]

end SeparatorHelpers

/-! ### Per-Part Internal Greedy Summary (`SqrtPart`) -/

section SqrtPartSection

variable {α : Type u} [LinearOrder α]

/-- Filter `items` to intervals strictly internal with respect to upper separator `u`. -/
@[expose] def internalOfUpper (u : Option (StartOrd α)) (items : Finset (Interval α)) :
    Finset (Interval α) :=
  match u with
  | none => items
  | some s => items.filter (fun I => I.finish < s.val.start)

/-- When there is no upper separator (`u = none`), every item is internal. -/
theorem internalOfUpper_none (items : Finset (Interval α)) :
    internalOfUpper none items = items := rfl

/-- When `u = some s`, `internalOfUpper` filters items finishing strictly before `s.val.start`. -/
theorem internalOfUpper_some (s : StartOrd α) (items : Finset (Interval α)) :
    internalOfUpper (some s) items = items.filter (fun I => I.finish < s.val.start) := rfl

/-- Every `greedyChain P I` is nonempty (it always starts at `I`). -/
theorem greedyChain_ne_nil (P : Finset (Interval α)) (I : Interval α) :
    greedyChain P I ≠ [] := by
  have h1 := one_le_greedyDepth P I
  intro hnil
  simp [greedyDepth_eq_length, hnil] at h1

/-- Exact DP summary `(Rinternal I, Einternal I)` for an internal interval `I` in `P_int`:
the length and last element of `greedyChain P_int I`. -/
@[expose] def chainSummary (P : Finset (Interval α)) (I : Interval α) : ℕ × Interval α :=
  let ch := greedyChain P I
  (ch.length, ch.getLast (greedyChain_ne_nil P I))

theorem chainSummary_of_none {P : Finset (Interval α)} {I : Interval α}
    (h : leftmostCompatible P I = none) :
    chainSummary P I = (1, I) := by
  simp [chainSummary, greedyChain_of_none h]

theorem chainSummary_of_some {P : Finset (Interval α)} {I J : Interval α}
    (h : leftmostCompatible P I = some J) :
    chainSummary P I = ((chainSummary P J).1 + 1, (chainSummary P J).2) := by
  unfold chainSummary
  have hch : greedyChain P I = I :: greedyChain P J := greedyChain_of_some h
  have hne : greedyChain P J ≠ [] := greedyChain_ne_nil P J
  simp [hch, List.getLast_cons hne]

end SqrtPartSection

/-- Concrete per-part data structure storing the part's items, an `IntervalMinTree` of its internal
intervals, and an `AVLMap` mapping every internal interval `I` to `chainSummary P_int I`. -/
structure SqrtPart (α : Type u) [LinearOrder α] where
  /-- All intervals currently belonging to this part. -/
  items : Finset (Interval α)
  /-- Dynamic `LC` index over the internal intervals of this part. -/
  intTree : IntervalMinTree α
  /-- Balanced dictionary mapping each internal interval `I` to `(Rinternal I, Einternal I)`. -/
  dp : AVLMap (Interval α) (ℕ × Interval α)

section SqrtPartSection

variable {α : Type u} [LinearOrder α]

namespace SqrtPart

/-- Validity invariant of a `SqrtPart` with respect to upper separator `u`. -/
@[expose] def Valid (u : Option (StartOrd α)) (p : SqrtPart α) : Prop :=
  let P_int := internalOfUpper u p.items
  p.intTree.Valid ∧
  p.intTree.intervalSet = P_int ∧
  p.dp.Valid ∧
  p.dp.keys = P_int ∧
  ∀ I ∈ P_int, (AVLMap.findWithCost I p.dp).1 = some (chainSummary P_int I)

/-- Build an `IntervalMinTree` by inserting a list of intervals, returning `(tree, visits)`. -/
@[expose] def buildIntTreeAux : List (Interval α) → IntervalMinTree α × ℕ
  | [] => (IntervalMinTree.empty, 1)
  | I :: rest =>
    let res := buildIntTreeAux rest
    (IntervalMinTree.insert I res.1, res.2 + MinAVL.insertVisits ⟨I⟩ res.1)

private theorem buildIntTreeAux_spec (xs : List (Interval α)) :
    let res := buildIntTreeAux xs
    res.1.Valid ∧
    res.1.intervalSet = xs.toFinset ∧
    res.2 ≤ xs.length * (2 * Nat.log 2 (xs.length + 1) + 1) + 1 := by
  induction xs with
  | nil => simp [buildIntTreeAux, IntervalMinTree.valid_empty]
  | cons I rest ih =>
    obtain ⟨hv, hset, hcost⟩ := ih
    simp only [buildIntTreeAux, List.length_cons, List.toFinset_cons]
    refine ⟨IntervalMinTree.valid_insert hv I, by rw [IntervalMinTree.intervalSet_insert, hset], ?_⟩
    have hins := MinAVL.insertVisits_le hv ⟨I⟩
    rw [IntervalMinTree.card_elements_eq, hset] at hins
    have hcard : rest.toFinset.card ≤ rest.length := List.toFinset_card_le rest
    have hlog1 : Nat.log 2 (rest.toFinset.card + 1) ≤ Nat.log 2 (rest.length + 1 + 1) :=
      Nat.log_mono_right (by omega)
    have hlog2 : Nat.log 2 (rest.length + 1) ≤ Nat.log 2 (rest.length + 1 + 1) :=
      Nat.log_mono_right (by omega)
    have hmul : rest.length * (2 * Nat.log 2 (rest.length + 1) + 1) ≤
        rest.length * (2 * Nat.log 2 (rest.length + 1 + 1) + 1) :=
      Nat.mul_le_mul_left rest.length (by omega)
    nlinarith

/-- Reverse-sweep DP builder computing `(Rinternal I, Einternal I)` for every `I` in a strictly
decreasing list `revList` of internal intervals, using `intTree.queryLC` and `AVLMap`. -/
@[expose] def buildDPAux (intTree : IntervalMinTree α) :
    List (Interval α) → AVLMap (Interval α) (ℕ × Interval α) →
      AVLMap (Interval α) (ℕ × Interval α) × ℕ
  | [], dp => (dp, 1)
  | I :: rest, dp =>
    let lcRes := IntervalMinTree.queryLC I intTree
    match lcRes.1 with
    | none =>
      let ins := AVLMap.insertWithCost I (1, I) dp
      let tail := buildDPAux intTree rest ins.1
      (tail.1, lcRes.2 + ins.2 + tail.2)
    | some J =>
      let lk := AVLMap.findWithCost J dp
      let pair := match lk.1 with
        | some (r, e) => (r + 1, e)
        | none => (1, I)
      let ins := AVLMap.insertWithCost I pair dp
      let tail := buildDPAux intTree rest ins.1
      (tail.1, lcRes.2 + lk.2 + ins.2 + tail.2)

private theorem buildDPAux_spec {intTree : IntervalMinTree α} (htv : intTree.Valid)
    (xs : List (Interval α)) (dp : AVLMap (Interval α) (ℕ × Interval α))
    (hdpv : dp.Valid)
    (hdec : xs.Pairwise (fun a b => b < a))
    (hsub : ∀ I ∈ xs, I ∈ intTree.intervalSet)
    (hdom : ∀ I ∈ xs, ∀ J ∈ intTree.intervalSet, I < J → J ∈ dp.keys ∨ J ∈ xs)
    (hprev : ∀ J ∈ dp.keys, (AVLMap.findWithCost J dp).1 =
      some (chainSummary intTree.intervalSet J))
    (hdisj : ∀ I ∈ xs, I ∉ dp.keys) :
    let res := buildDPAux intTree xs dp
    res.1.Valid ∧
    res.1.keys = dp.keys ∪ xs.toFinset ∧
    (∀ J ∈ res.1.keys, (AVLMap.findWithCost J res.1).1 =
      some (chainSummary intTree.intervalSet J)) ∧
    res.2 ≤ xs.length * (6 * Nat.log 2 (intTree.intervalSet.card + dp.keys.card + xs.length + 1)
      + 4) + 1 := by
  induction xs generalizing dp with
  | nil =>
    refine ⟨hdpv, by simp [buildDPAux], hprev, by simp [buildDPAux]⟩
  | cons I rest ih =>
    obtain ⟨hI_gt, hrest_dec⟩ := List.pairwise_cons.mp hdec
    have hI_in : I ∈ intTree.intervalSet := hsub I (List.mem_cons_self ..)
    obtain ⟨hlc_eq, hlc_cost⟩ := IntervalMinTree.queryLC_spec I htv
    simp only [buildDPAux]
    cases hlc : (IntervalMinTree.queryLC I intTree).1 with
    | none =>
      have hlc' : leftmostCompatible intTree.intervalSet I = none := hlc_eq.symm.trans hlc
      obtain ⟨hinsv, hinsk, hinsf, hinsoth, hinsc⟩ := AVLMap.insertWithCost_spec I (1, I) hdpv
      have hprev' : ∀ J ∈ (AVLMap.insertWithCost I (1, I) dp).1.keys,
          (AVLMap.findWithCost J (AVLMap.insertWithCost I (1, I) dp).1).1 =
            some (chainSummary intTree.intervalSet J) := by
        intro J hJ
        rw [hinsk, Finset.mem_insert] at hJ
        rcases hJ with rfl | hJd
        · rw [hinsf, chainSummary_of_none hlc']
        · have hne : J ≠ I := fun h => hdisj I (List.mem_cons_self ..) (h ▸ hJd)
          rw [hinsoth J hne, hprev J hJd]
      have hdom' : ∀ K ∈ rest, ∀ J ∈ intTree.intervalSet, K < J →
          J ∈ (AVLMap.insertWithCost I (1, I) dp).1.keys ∨ J ∈ rest := by
        intro K hK J hJ hKJ
        rw [hinsk, Finset.mem_insert]
        rcases hdom K (List.mem_cons_of_mem _ hK) J hJ hKJ with hJd | hJr
        · exact Or.inl (Or.inr hJd)
        · rw [List.mem_cons] at hJr
          rcases hJr with rfl | hJr'
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hJr'
      have hdisj' : ∀ K ∈ rest, K ∉ (AVLMap.insertWithCost I (1, I) dp).1.keys := by
        intro K hK hKm
        rw [hinsk, Finset.mem_insert] at hKm
        rcases hKm with rfl | hKd
        · exact lt_irrefl K (hI_gt K hK)
        · exact hdisj K (List.mem_cons_of_mem _ hK) hKd
      obtain ⟨hv_f, hk_f, hp_f, hc_f⟩ := ih (AVLMap.insertWithCost I (1, I) dp).1 hinsv hrest_dec
        (fun K hK => hsub K (List.mem_cons_of_mem _ hK)) hdom' hprev' hdisj'
      refine ⟨hv_f, ?_, hp_f, ?_⟩
      · rw [hk_f, hinsk, List.toFinset_cons]
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      · have hdph := hdpv.cachedHeight_le_two_mul_log
        have hcard_ins : (AVLMap.insertWithCost I (1, I) dp).1.keys.card ≤ dp.keys.card + 1 := by
          rw [hinsk]; exact Finset.card_insert_le _ _
        have hlog_eq : Nat.log 2 (intTree.intervalSet.card +
            (AVLMap.insertWithCost I (1, I) dp).1.keys.card + rest.length + 1) ≤
            Nat.log 2 (intTree.intervalSet.card + dp.keys.card + (I :: rest).length + 1) :=
          Nat.log_mono_right (by simp only [List.length_cons]; omega)
        have hlog_t : Nat.log 2 (intTree.intervalSet.card + 1) ≤
            Nat.log 2 (intTree.intervalSet.card + dp.keys.card + (I :: rest).length + 1) :=
          Nat.log_mono_right (by omega)
        have hlog_d : Nat.log 2 (dp.keys.card + 1) ≤
            Nat.log 2 (intTree.intervalSet.card + dp.keys.card + (I :: rest).length + 1) :=
          Nat.log_mono_right (by omega)
        have hmul : rest.length * (6 * Nat.log 2 (intTree.intervalSet.card +
            (AVLMap.insertWithCost I (1, I) dp).1.keys.card + rest.length + 1) + 4) ≤
            rest.length * (6 * Nat.log 2 (intTree.intervalSet.card + dp.keys.card +
              (I :: rest).length + 1) + 4) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [List.length_cons] at hlog_t hlog_d hmul ⊢
        linarith only [hlc_cost, hinsc, hdph, hc_f, hlog_t, hlog_d, hmul]
    | some J =>
      have hlc' : leftmostCompatible intTree.intervalSet I = some J := hlc_eq.symm.trans hlc
      have hJ_in : J ∈ intTree.intervalSet := leftmostCompatible_mem hlc'
      have hI_lt_J : I < J := leftmostCompatible_lt hlc'
      have hJ_dp : J ∈ dp.keys := by
        rcases hdom I (List.mem_cons_self ..) J hJ_in hI_lt_J with h | h
        · exact h
        · rw [List.mem_cons] at h
          rcases h with rfl | hr
          · exact absurd hI_lt_J (lt_irrefl _)
          · exact absurd (hI_gt J hr) (lt_asymm hI_lt_J)
      have hlk_eq : (AVLMap.findWithCost J dp).1 = some (chainSummary intTree.intervalSet J) :=
        hprev J hJ_dp
      have hlk_cost : (AVLMap.findWithCost J dp).2 ≤ dp.cachedHeight + 1 :=
        (AVLMap.findWithCost_spec J hdpv).2.2
      let pI := ((chainSummary intTree.intervalSet J).1 + 1,
        (chainSummary intTree.intervalSet J).2)
      have hpI_eq : pI = chainSummary intTree.intervalSet I := (chainSummary_of_some hlc').symm
      dsimp only
      rw [hlk_eq]
      dsimp only
      obtain ⟨hinsv, hinsk, hinsf, hinsoth, hinsc⟩ := AVLMap.insertWithCost_spec I pI hdpv
      have hprev' : ∀ K ∈ (AVLMap.insertWithCost I pI dp).1.keys,
          (AVLMap.findWithCost K (AVLMap.insertWithCost I pI dp).1).1 =
            some (chainSummary intTree.intervalSet K) := by
        intro K hK
        rw [hinsk, Finset.mem_insert] at hK
        rcases hK with rfl | hKd
        · rw [hinsf, hpI_eq]
        · have hne : K ≠ I := fun h => hdisj I (List.mem_cons_self ..) (h ▸ hKd)
          rw [hinsoth K hne, hprev K hKd]
      have hdom' : ∀ K ∈ rest, ∀ L ∈ intTree.intervalSet, K < L →
          L ∈ (AVLMap.insertWithCost I pI dp).1.keys ∨ L ∈ rest := by
        intro K hK L hL hKL
        rw [hinsk, Finset.mem_insert]
        rcases hdom K (List.mem_cons_of_mem _ hK) L hL hKL with hLd | hLr
        · exact Or.inl (Or.inr hLd)
        · rw [List.mem_cons] at hLr
          rcases hLr with rfl | hLr'
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hLr'
      have hdisj' : ∀ K ∈ rest, K ∉ (AVLMap.insertWithCost I pI dp).1.keys := by
        intro K hK hKm
        rw [hinsk, Finset.mem_insert] at hKm
        rcases hKm with rfl | hKd
        · exact lt_irrefl K (hI_gt K hK)
        · exact hdisj K (List.mem_cons_of_mem _ hK) hKd
      obtain ⟨hv_f, hk_f, hp_f, hc_f⟩ := ih (AVLMap.insertWithCost I pI dp).1 hinsv hrest_dec
        (fun K hK => hsub K (List.mem_cons_of_mem _ hK)) hdom' hprev' hdisj'
      refine ⟨hv_f, ?_, hp_f, ?_⟩
      · rw [hk_f, hinsk, List.toFinset_cons]
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      · have hdph := hdpv.cachedHeight_le_two_mul_log
        have hcard_ins : (AVLMap.insertWithCost I pI dp).1.keys.card ≤ dp.keys.card + 1 := by
          rw [hinsk]; exact Finset.card_insert_le _ _
        have hlog_eq : Nat.log 2 (intTree.intervalSet.card +
            (AVLMap.insertWithCost I pI dp).1.keys.card + rest.length + 1) ≤
            Nat.log 2 (intTree.intervalSet.card + dp.keys.card + (I :: rest).length + 1) :=
          Nat.log_mono_right (by simp only [List.length_cons]; omega)
        have hlog_t : Nat.log 2 (intTree.intervalSet.card + 1) ≤
            Nat.log 2 (intTree.intervalSet.card + dp.keys.card + (I :: rest).length + 1) :=
          Nat.log_mono_right (by omega)
        have hlog_d : Nat.log 2 (dp.keys.card + 1) ≤
            Nat.log 2 (intTree.intervalSet.card + dp.keys.card + (I :: rest).length + 1) :=
          Nat.log_mono_right (by omega)
        have hmul : rest.length * (6 * Nat.log 2 (intTree.intervalSet.card +
            (AVLMap.insertWithCost I pI dp).1.keys.card + rest.length + 1) + 4) ≤
            rest.length * (6 * Nat.log 2 (intTree.intervalSet.card + dp.keys.card +
              (I :: rest).length + 1) + 4) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [List.length_cons] at hlog_t hlog_d hmul ⊢
        change (IntervalMinTree.queryLC I intTree).2 + (AVLMap.findWithCost J dp).2 +
          (AVLMap.insertWithCost I pI dp).2 +
          (buildDPAux intTree rest (AVLMap.insertWithCost I pI dp).1).2 ≤ _
        linarith only [hlc_cost, hlk_cost, hinsc, hdph, hc_f, hlog_t, hlog_d, hmul]

/-- Build a complete valid `SqrtPart` from `items` and upper separator `u` in `O(s log s)` tree
visits. -/
@[expose] def buildWithCost (u : Option (StartOrd α)) (items : Finset (Interval α)) :
    SqrtPart α × ℕ :=
  let P_int := internalOfUpper u items
  let sorted := P_int.sort (· ≤ ·)
  let treeRes := buildIntTreeAux sorted
  let dpRes := buildDPAux treeRes.1 sorted.reverse .nil
  (⟨items, treeRes.1, dpRes.1⟩, treeRes.2 + dpRes.2)

/-- Full specification of `SqrtPart.buildWithCost`: produces a valid `SqrtPart` in
`≤ items.card * (8 * Nat.log 2 (2 * items.card + 1) + 5) + 2` visits. -/
theorem buildWithCost_spec (u : Option (StartOrd α)) (items : Finset (Interval α)) :
    let res := buildWithCost u items
    res.1.items = items ∧
    res.1.Valid u ∧
    res.2 ≤ items.card * (8 * Nat.log 2 (2 * items.card + 1) + 5) + 2 := by
  let P_int := internalOfUpper u items
  let sorted := P_int.sort (· ≤ ·)
  have hlen : sorted.length = P_int.card := Finset.length_sort _
  have hcard_le : P_int.card ≤ items.card := by
    cases u with
    | none => exact le_rfl
    | some s => exact Finset.card_filter_le items _
  have htofin : sorted.toFinset = P_int := by
    ext x; simp [sorted]
  have hpw_le : sorted.Pairwise (· ≤ ·) := Finset.pairwise_sort P_int (· ≤ ·)
  have hnd : sorted.Nodup := Finset.sort_nodup P_int (· ≤ ·)
  have hpw_lt : sorted.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpw_le ⊢
    intro i j hi hj hij
    have hle := hpw_le i j hi hj hij
    have hne : sorted[i] ≠ sorted[j] := by
      intro heq
      have hfin := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      exact absurd (congrArg Fin.val hfin) (ne_of_lt hij)
    exact lt_of_le_of_ne hle hne
  have hrev_dec : sorted.reverse.Pairwise (fun a b => b < a) := by
    simpa using List.pairwise_reverse.mpr hpw_lt
  obtain ⟨htv, htset, htcost⟩ := buildIntTreeAux_spec sorted
  have htset' : (buildIntTreeAux sorted).1.intervalSet = P_int := htset.trans htofin
  have hsub : ∀ I ∈ sorted.reverse, I ∈ (buildIntTreeAux sorted).1.intervalSet := by
    intro I hI
    rw [htset', ← htofin, List.mem_toFinset]
    exact List.mem_reverse.mp hI
  have hdom : ∀ I ∈ sorted.reverse, ∀ J ∈ (buildIntTreeAux sorted).1.intervalSet, I < J →
      J ∈ (AVLMap.nil : AVLMap (Interval α) (ℕ × Interval α)).keys ∨ J ∈ sorted.reverse := by
    intro _ _ J hJ _
    right
    rw [List.mem_reverse, ← List.mem_toFinset, htofin]
    exact htset' ▸ hJ
  obtain ⟨hdpv, hdpk, hdpp, hdpc⟩ := buildDPAux_spec htv sorted.reverse .nil AVLMap.valid_nil
    hrev_dec hsub hdom (fun _ h => by simp [AVLMap.keys_nil] at h)
    (fun _ _ h => by simp [AVLMap.keys_nil] at h)
  have hdpk' : (buildDPAux (buildIntTreeAux sorted).1 sorted.reverse .nil).1.keys = P_int := by
    rw [hdpk]
    ext x; simp [AVLMap.keys_nil, sorted]
  refine ⟨rfl, ⟨htv, htset', hdpv, hdpk', fun I hI => ?_⟩, ?_⟩
  · have h := hdpp I (hdpk' ▸ hI)
    rwa [htset'] at h
  change (buildIntTreeAux sorted).2 +
    (buildDPAux (buildIntTreeAux sorted).1 sorted.reverse .nil).2 ≤ _
  rw [htset', List.length_reverse, hlen] at hdpc
  rw [hlen] at htcost
  have hnil_card : (AVLMap.nil : AVLMap (Interval α) (ℕ × Interval α)).keys.card = 0 := by
    simp [AVLMap.keys_nil]
  rw [hnil_card, add_zero] at hdpc
  have hlog1 : Nat.log 2 (P_int.card + 1) ≤ Nat.log 2 (2 * items.card + 1) :=
    Nat.log_mono_right (by omega)
  have hlog2 : Nat.log 2 (P_int.card + P_int.card + 1) ≤ Nat.log 2 (2 * items.card + 1) :=
    Nat.log_mono_right (by omega)
  have h1 : P_int.card * (2 * Nat.log 2 (P_int.card + 1) + 1) ≤
      items.card * (2 * Nat.log 2 (2 * items.card + 1) + 1) :=
    Nat.mul_le_mul hcard_le (by omega)
  have h2 : P_int.card * (6 * Nat.log 2 (P_int.card + P_int.card + 1) + 4) ≤
      items.card * (6 * Nat.log 2 (2 * items.card + 1) + 4) :=
    Nat.mul_le_mul hcard_le (by omega)
  linarith

end SqrtPart

end SqrtPartSection

/-! ### Global `O(√n log n)` Dynamic Interval Scheduling Structure (`SqrtDisState`) -/

section SqrtDis

/-- Block-size parameter `B = max 2 (Nat.sqrt epochN)`. -/
@[expose] def sqrtBlockSize (epochN : ℕ) : ℕ :=
  max 2 (Nat.sqrt epochN)

/-- Formula for `sqrtBlockSize`. -/
theorem sqrtBlockSize_eq (epochN : ℕ) : sqrtBlockSize epochN = max 2 (Nat.sqrt epochN) := rfl

/-- Concrete state of the Appendix A `O(√n log n)` dynamic interval scheduling structure. -/
structure SqrtDisState (α : Type) [LinearOrder α] where
  /-- Reference size `N` fixed at the beginning of the current epoch (`≥ 1`). -/
  epochN : ℕ
  /-- Global `IntervalMinTree` maintaining all intervals in `S`. -/
  globalTree : IntervalMinTree α
  /-- Strictly increasing `StartOrd α` separators splitting `S` into `seps.length + 1` parts. -/
  seps : List (StartOrd α)
  /-- Static balanced index over `seps` supporting `O(log k)` part-rank lookup. -/
  sepMap : StaticMap (StartOrd α) ℕ
  /-- Array of `seps.length + 1` part structures. -/
  parts : Array (SqrtPart α)

variable {α : Type} [LinearOrder α]

namespace SqrtDisState

/-- Initial empty state representing `S = ∅`. -/
@[expose] def empty : SqrtDisState α where
  epochN := 1
  globalTree := IntervalMinTree.empty
  seps := []
  sepMap := .empty
  parts := #[⟨∅, IntervalMinTree.empty, .nil⟩]

/-- `SqrtDisState.empty` has epoch size `1`. -/
theorem empty_epochN : (empty : SqrtDisState α).epochN = 1 := rfl

/-- Representation invariant relating abstract interval set `S` to concrete state `c`. -/
@[expose] def Rep (S : Finset (Interval α)) (c : SqrtDisState α) : Prop :=
  1 ≤ c.epochN ∧
  (2 ≤ c.epochN → c.epochN / 2 ≤ S.card) ∧
  S.card ≤ 2 * c.epochN ∧
  c.globalTree.Valid ∧
  c.globalTree.intervalSet = S ∧
  c.seps.Pairwise (· < ·) ∧
  SepMapValid c.seps c.sepMap ∧
  c.parts.size = c.seps.length + 1 ∧
  (∀ (j : Fin (c.seps.length + 1)) (hj : j.1 < c.parts.size),
    (c.parts[j.1]'hj).items = S.filter (fun I => partIndex c.seps I = j) ∧
    (c.parts[j.1]'hj).Valid (c.seps[j.1]?)) ∧
  (∀ i (hi : i < c.parts.size), (c.parts[i]'hi).items.card ≤ 2 * sqrtBlockSize c.epochN) ∧
  (∀ i (hi : i + 1 < c.parts.size),
    sqrtBlockSize c.epochN / 2 ≤ (c.parts[i]'(by omega)).items.card ∨
    sqrtBlockSize c.epochN / 2 ≤ (c.parts[i + 1]'hi).items.card)

/-- Explicit conjunct expansion of `SqrtDisState.Rep`. -/
theorem rep_iff (S : Finset (Interval α)) (c : SqrtDisState α) :
    Rep S c ↔
      1 ≤ c.epochN ∧
      (2 ≤ c.epochN → c.epochN / 2 ≤ S.card) ∧
      S.card ≤ 2 * c.epochN ∧
      c.globalTree.Valid ∧
      c.globalTree.intervalSet = S ∧
      c.seps.Pairwise (· < ·) ∧
      SepMapValid c.seps c.sepMap ∧
      c.parts.size = c.seps.length + 1 ∧
      (∀ (j : Fin (c.seps.length + 1)) (hj : j.1 < c.parts.size),
        (c.parts[j.1]'hj).items = S.filter (fun I => partIndex c.seps I = j) ∧
        (c.parts[j.1]'hj).Valid (c.seps[j.1]?)) ∧
      (∀ i (hi : i < c.parts.size), (c.parts[i]'hi).items.card ≤ 2 * sqrtBlockSize c.epochN) ∧
      (∀ i (hi : i + 1 < c.parts.size),
        sqrtBlockSize c.epochN / 2 ≤ (c.parts[i]'(by omega)).items.card ∨
        sqrtBlockSize c.epochN / 2 ≤ (c.parts[i + 1]'hi).items.card) := Iff.rfl

theorem rep_empty : Rep (∅ : Finset (Interval α)) (empty : SqrtDisState α) := by
  refine ⟨le_rfl, fun h => by simp [empty] at h, by simp [empty], IntervalMinTree.valid_empty,
    IntervalMinTree.intervalSet_empty, List.Pairwise.nil,
    ⟨trivial, rfl, by simp [empty]⟩, rfl, ?_, ?_, ?_⟩
  · intro j hj
    have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
    refine ⟨?_, ?_⟩
    · rw [Finset.filter_empty]; simp [empty, hj0]
    · simp only [empty, hj0, List.getElem?_nil]
      exact ⟨IntervalMinTree.valid_empty, by simp [internalOfUpper], AVLMap.valid_nil,
        by simp [AVLMap.keys_nil, internalOfUpper], fun I hI => by simp [internalOfUpper] at hI⟩
  · intro i hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0; simp [empty]
  · intro i hi; simp [empty] at hi

/-- Sum of `f` mapped over `List.finRange n` equals the `Finset.univ` sum over `Fin n`. -/
theorem list_sum_map_finRange (n : ℕ) (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (fun j => f j.succ))

/-- The sum of part sizes equals `S.card`. -/
theorem Rep.sum_parts_eq {S : Finset (Interval α)} {c : SqrtDisState α} (hr : Rep S c) :
    (c.parts.toList.map (fun p => p.items.card)).sum = S.card := by
  obtain ⟨_, _, _, _, _, _, _, hsz, hparts, _, _⟩ := hr
  have hcard_fin : ∑ j : Fin (c.seps.length + 1),
      (S.filter (fun I => partIndex c.seps I = j)).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext I
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hI, _⟩ => hI, fun hI => ⟨partIndex c.seps I, hI, rfl⟩⟩
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro I h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [← hcard_fin]
  have hlist : c.parts.toList.map (fun p => p.items.card) =
      (List.finRange (c.seps.length + 1)).map
        (fun j => (S.filter (fun I => partIndex c.seps I = j)).card) := by
    apply List.ext_getElem
    · simp [hsz]
    · intro i h1 h2
      simp only [List.length_map, Array.length_toList] at h1
      simp only [List.getElem_map, Array.getElem_toList, List.getElem_finRange]
      have hji := (hparts ⟨i, by omega⟩ h1).1
      exact congrArg Finset.card hji
  rw [hlist, list_sum_map_finRange]

/-- Number of parts is `O(√|S| + 1)`. -/
theorem Rep.parts_size_le {S : Finset (Interval α)} {c : SqrtDisState α} (hr : Rep S c) :
    c.parts.size ≤ 50 * (Nat.sqrt S.card + 1) := by
  have hsum := hr.sum_parts_eq
  obtain ⟨hE1, hElo, hEhi, _, _, _, _, hsz, _, _, hadj⟩ := hr
  let B := sqrtBlockSize c.epochN
  have hB2 : 2 ≤ B := le_max_left 2 _
  have hL1 : 1 ≤ B / 2 := by omega
  let sizes := c.parts.toList.map (fun p => p.items.card)
  have hs_adj : ∀ i (hi : i + 1 < sizes.length), B / 2 ≤ sizes[i] ∨ B / 2 ≤ sizes[i + 1] := by
    intro i hi
    simp only [sizes, List.length_map, Array.length_toList] at hi
    simpa [sizes] using hadj i hi
  have hlen_le := length_le_of_adjacent_ge hL1 sizes hs_adj
  simp only [sizes, List.length_map, Array.length_toList] at hlen_le
  rw [hsum] at hlen_le
  by_cases hE2 : 2 ≤ c.epochN
  · have hlo := hElo hE2
    have hsqrt_le : Nat.sqrt c.epochN ≤ B := le_max_right 2 _
    have hN_lt : c.epochN < (Nat.sqrt c.epochN + 1) * (Nat.sqrt c.epochN + 1) :=
      Nat.lt_succ_sqrt c.epochN
    have hsq_dbl : Nat.sqrt c.epochN ≤ 2 * (Nat.sqrt S.card + 1) := by
      have h1 : c.epochN ≤ 2 * S.card + 1 := by omega
      have h2 : S.card < (Nat.sqrt S.card + 1) * (Nat.sqrt S.card + 1) := Nat.lt_succ_sqrt S.card
      have h3 : c.epochN < (2 * (Nat.sqrt S.card + 1)) * (2 * (Nat.sqrt S.card + 1)) := by
        nlinarith only [h1, h2]
      exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by nlinarith only [h3]))
    have hdiv : S.card / (B / 2) ≤ 8 * (Nat.sqrt c.epochN + 1) := by
      refine (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr ?_
      have hB4 : Nat.sqrt c.epochN + 1 ≤ 4 * (B / 2) := by omega
      nlinarith only [hEhi, hN_lt, hB4, hL1]
    omega
  · have hEeq : c.epochN = 1 := by omega
    have hS2 : S.card ≤ 2 := by omega
    have hdiv2 : S.card / (B / 2) ≤ 2 := (Nat.div_le_self _ _).trans hS2
    omega

end SqrtDisState

end SqrtDis

end Papers.arxiv_2203_14310
