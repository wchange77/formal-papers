module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Chambi, Daniel Lemire, Owen Kaser,
   Robert Godin, "Better bitmap performance with Roaring bitmaps", arXiv:1402.6407,
   https://arxiv.org/abs/1402.6407, DOI: https://doi.org/10.1002/spe.2325. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log

import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

/-!
# Binary Search and Sorted Array Updates (`arXiv:1402.6407`, Sections 3–4)

This module formalizes generic binary search (`lowerBound`, `binarySearch`) with exact
`⌈log₂(n + 1)⌉` comparison bounds (`main.tex:310-311,323,427`) and sorted-array update
operations (`upsertSorted`, `eraseSorted`) used across both first-level Roaring container arrays
and second-level array containers.

## Main definitions

* `Papers.arxiv_1402_6407.lowerBoundAux`, `lowerBound`, `lowerBoundAuxSteps`,
  `lowerBoundSteps`: binary search lower bound on an arbitrary subinterval `[lo, hi]` with
  exact comparison step counter.
* `Papers.arxiv_1402_6407.binarySearch`: exact key lookup built on `lowerBound`.
* `Papers.arxiv_1402_6407.upsertSorted`, `eraseSorted`: sorted-array insertion/replacement
  and deletion preserving strict key ordering.

## Main results

* `Papers.arxiv_1402_6407.lowerBoundAux_spec`, `lowerBound_spec`: exact lower-bound
  characterization.
* `Papers.arxiv_1402_6407.lowerBoundAuxSteps_le_clog`, `lowerBoundSteps_le_clog`:
  logarithmic step bound `≤ Nat.clog 2 (hi - lo + 1)`.
* `Papers.arxiv_1402_6407.binarySearch_eq_some_iff`, `binarySearch_eq_none_iff`: lookup
  soundness and completeness.
* `Papers.arxiv_1402_6407.upsertSorted_pairwise`, `mem_upsertSorted_iff`,
  `eraseSorted_pairwise`, `mem_eraseSorted_iff`: invariant and membership preservation.
-/

public section

namespace Papers.arxiv_1402_6407

/-- Binary search helper returning the first index `idx ∈ [lo, hi]` with `target ≤ key a[idx]`
(or `hi` if all elements in `[lo, hi)` have keys `< target`). -/
def lowerBoundAux {α β : Type*} [LinearOrder β] (a : Array α) (key : α → β) (target : β)
    (lo hi : ℕ) (hhi : hi ≤ a.size) : ℕ :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    if key (a[mid]'(by omega)) < target then
      lowerBoundAux a key target (mid + 1) hi hhi
    else
      lowerBoundAux a key target lo mid (by omega)
  else lo
termination_by hi - lo
decreasing_by all_goals omega

/-- Exact number of comparison iterations performed by `lowerBoundAux`. -/
def lowerBoundAuxSteps {α β : Type*} [LinearOrder β] (a : Array α) (key : α → β) (target : β)
    (lo hi : ℕ) (hhi : hi ≤ a.size) : ℕ :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    if key (a[mid]'(by omega)) < target then
      1 + lowerBoundAuxSteps a key target (mid + 1) hi hhi
    else
      1 + lowerBoundAuxSteps a key target lo mid (by omega)
  else 0
termination_by hi - lo
decreasing_by all_goals omega

/-- Binary search lower bound on the full array `a`. -/
def lowerBound {α β : Type*} [LinearOrder β] (a : Array α) (key : α → β) (target : β) : ℕ :=
  lowerBoundAux a key target 0 a.size le_rfl

/-- Number of binary-search comparison iterations on `a`. -/
def lowerBoundSteps {α β : Type*} [LinearOrder β] (a : Array α) (key : α → β) (target : β) : ℕ :=
  lowerBoundAuxSteps a key target 0 a.size le_rfl

/-- Binary search for an element whose key equals `target`. -/
def binarySearch {α β : Type*} [LinearOrder β] (a : Array α) (key : α → β) (target : β) :
    Option α :=
  let idx := lowerBound a key target
  if h : idx < a.size then
    let e := a[idx]'h
    if key e = target then some e else none
  else none

/-- Pairwise strict monotonicity on `a.toList.map key` expressed on array indices. -/
theorem key_lt_of_index_lt {α β : Type*} [LinearOrder β] {a : Array α} {key : α → β}
    (hs : (a.toList.map key).Pairwise (· < ·)) {i j : ℕ} (hi : i < a.size) (hj : j < a.size)
    (hij : i < j) : key (a[i]'hi) < key (a[j]'hj) := by
  have hpw := List.pairwise_iff_getElem.mp hs
  have hlt := hpw i j (by simp [hi]) (by simp [hj]) hij
  simpa using hlt

/-- Full specification of `lowerBoundAux` on a key-sorted interval `[lo, hi]`. -/
theorem lowerBoundAux_spec {α β : Type*} [LinearOrder β] {a : Array α} {key : α → β}
    (hs : (a.toList.map key).Pairwise (· < ·)) (target : β)
    (lo hi : ℕ) (hle : lo ≤ hi) (hhi : hi ≤ a.size)
    (hlo : ∀ j (hj : j < a.size), j < lo → key (a[j]'hj) < target)
    (hge : ∀ j (hj : j < a.size), hi ≤ j → target ≤ key (a[j]'hj)) :
    let idx := lowerBoundAux a key target lo hi hhi
    lo ≤ idx ∧ idx ≤ hi ∧
      (∀ j (hj : j < a.size), j < idx → key (a[j]'hj) < target) ∧
      (∀ j (hj : j < a.size), idx ≤ j → target ≤ key (a[j]'hj)) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    rw [lowerBoundAux]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      have hmid_lt : lo + (hi - lo) / 2 < a.size := by omega
      split_ifs with hcmp
      · have hlo' : ∀ j (hj : j < a.size), j < lo + (hi - lo) / 2 + 1 →
            key (a[j]'hj) < target := by
          intro j hj hjm
          by_cases hjeq : j = lo + (hi - lo) / 2
          · subst hjeq; exact hcmp
          · have hjlt : j < lo + (hi - lo) / 2 := by omega
            exact lt_trans (key_lt_of_index_lt hs hj hmid_lt hjlt) hcmp
        have hrec := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega)
          (lo + (hi - lo) / 2 + 1) hi (by omega) hhi hlo' hge rfl
        exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩
      · push Not at hcmp
        have hge' : ∀ j (hj : j < a.size), lo + (hi - lo) / 2 ≤ j →
            target ≤ key (a[j]'hj) := by
          intro j hj hmj
          by_cases hjeq : j = lo + (hi - lo) / 2
          · subst hjeq; exact hcmp
          · have hltm : lo + (hi - lo) / 2 < j := by omega
            exact le_trans hcmp (le_of_lt (key_lt_of_index_lt hs hmid_lt hj hltm))
        have hrec := ih (lo + (hi - lo) / 2 - lo) (by omega) lo (lo + (hi - lo) / 2)
          (by omega) (by omega) hlo hge' rfl
        exact ⟨hrec.1, by omega, hrec.2.2.1, hrec.2.2.2⟩
    · simp only [hlt, ↓reduceDIte]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨le_rfl, le_rfl, hlo, hge⟩

/-- Full specification of `lowerBound` on a key-sorted array. -/
theorem lowerBound_spec {α β : Type*} [LinearOrder β] {a : Array α} {key : α → β}
    (hs : (a.toList.map key).Pairwise (· < ·)) (target : β) :
    let idx := lowerBound a key target
    idx ≤ a.size ∧
      (∀ j (hj : j < a.size), j < idx → key (a[j]'hj) < target) ∧
      (∀ j (hj : j < a.size), idx ≤ j → target ≤ key (a[j]'hj)) := by
  have h := lowerBoundAux_spec hs target 0 a.size (Nat.zero_le _) le_rfl
    (fun _ _ h ↦ absurd h (Nat.not_lt_zero _))
    (fun j hj hge ↦ absurd hj (Nat.not_lt.mpr hge))
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Logarithmic comparison bound for `lowerBoundAux`: at most `⌈log₂(hi - lo + 1)⌉` steps. -/
theorem lowerBoundAuxSteps_le_clog {α β : Type*} [LinearOrder β] (a : Array α) (key : α → β)
    (target : β) (lo hi : ℕ) (hhi : hi ≤ a.size) :
    lowerBoundAuxSteps a key target lo hi hhi ≤ Nat.clog 2 (hi - lo + 1) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | _ d ih =>
    rw [lowerBoundAuxSteps]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      have hdpos : 1 < d + 1 := by omega
      rw [Nat.clog_of_one_lt (by decide : 1 < 2) hdpos]
      split_ifs
      · have h1 := ih (hi - (lo + (hi - lo) / 2 + 1)) (by omega)
          (lo + (hi - lo) / 2 + 1) hi hhi rfl
        have h2 : hi - (lo + (hi - lo) / 2 + 1) + 1 ≤ (d + 1 + 2 - 1) / 2 := by omega
        have h3 := Nat.clog_mono_right 2 h2
        omega
      · have h1 := ih (lo + (hi - lo) / 2 - lo) (by omega) lo (lo + (hi - lo) / 2) (by omega) rfl
        have h2 : lo + (hi - lo) / 2 - lo + 1 ≤ (d + 1 + 2 - 1) / 2 := by omega
        have h3 := Nat.clog_mono_right 2 h2
        omega
    · simp only [hlt, ↓reduceDIte]
      exact Nat.zero_le _

/-- Logarithmic comparison bound for `lowerBound`: at most `⌈log₂(a.size + 1)⌉` comparisons
(`main.tex:310-311,323`). -/
theorem lowerBoundSteps_le_clog {α β : Type*} [LinearOrder β] (a : Array α) (key : α → β)
    (target : β) :
    lowerBoundSteps a key target ≤ Nat.clog 2 (a.size + 1) := by
  simpa [lowerBoundSteps] using lowerBoundAuxSteps_le_clog a key target 0 a.size le_rfl

/-- Exact correctness of `binarySearch` when finding an entry. -/
theorem binarySearch_eq_some_iff {α β : Type*} [LinearOrder β] {a : Array α} {key : α → β}
    (hs : (a.toList.map key).Pairwise (· < ·)) (target : β) (e : α) :
    binarySearch a key target = some e ↔ e ∈ a.toList ∧ key e = target := by
  have hspec := lowerBound_spec hs target
  unfold binarySearch
  dsimp only at hspec ⊢
  set idx := lowerBound a key target
  constructor
  · intro h
    by_cases hlt : idx < a.size
    · simp only [hlt, ↓reduceDIte] at h
      split_ifs at h with hkeq
      injection h with he
      subst he
      exact ⟨Array.getElem_mem_toList hlt, hkeq⟩
    · simp only [hlt, ↓reduceDIte] at h
      exact absurd h (by simp)
  · rintro ⟨hmem, hkeq⟩
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨j, hj, rfl⟩
    have hj' : j < a.size := by simpa using hj
    have hidx_eq : idx = j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt2 := key_lt_of_index_lt hs (lt_trans hlt hj') hj' hlt
        have hge2 := hspec.2.2 idx (lt_trans hlt hj') le_rfl
        have hkeq' : key (a[j]'hj') = target := by simpa using hkeq
        rw [hkeq'] at hlt2
        exact not_lt_of_ge hge2 hlt2
      · have hlt2 := hspec.2.1 j hj' hgt
        have hkeq' : key (a[j]'hj') = target := by simpa using hkeq
        rw [hkeq'] at hlt2
        exact lt_irrefl _ hlt2
    subst hidx_eq
    have hkeq' : key (a[idx]'hj') = target := by simpa using hkeq
    simp [hj', hkeq']

/-- Exact correctness of `binarySearch` when returning `none`. -/
theorem binarySearch_eq_none_iff {α β : Type*} [LinearOrder β] {a : Array α} {key : α → β}
    (hs : (a.toList.map key).Pairwise (· < ·)) (target : β) :
    binarySearch a key target = none ↔ ∀ e ∈ a.toList, key e ≠ target := by
  cases h : binarySearch a key target with
  | none =>
    simp only [true_iff]
    intro e he hkeq
    have hs' := (binarySearch_eq_some_iff hs target e).mpr ⟨he, hkeq⟩
    rw [h] at hs'
    exact absurd hs' (by simp)
  | some e =>
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    have hpair := (binarySearch_eq_some_iff hs target e).mp h
    exact ⟨e, hpair.1, hpair.2⟩

/-- Insert `x` into a key-sorted array `a` at its `lowerBound` position (replacing if a matching
key is already present). -/
def upsertSorted {α β : Type*} [LinearOrder β] (a : Array α) (key : α → β) (x : α) : Array α :=
  let idx := lowerBound a key (key x)
  if h : idx < a.size then
    if key (a[idx]'h) = key x then
      a.set idx x h
    else
      (a.toList.take idx ++ x :: a.toList.drop idx).toArray
  else
    a.push x

/-- Remove the element with key `target` from a key-sorted array `a`, if present. -/
def eraseSorted {α β : Type*} [LinearOrder β] (a : Array α) (key : α → β) (target : β) :
    Array α :=
  let idx := lowerBound a key target
  if h : idx < a.size then
    if key (a[idx]'h) = target then
      (a.toList.take idx ++ a.toList.drop (idx + 1)).toArray
    else a
  else a

private theorem pairwise_take_cons_drop {α β : Type*} [LinearOrder β] {l : List α} {key : α → β}
    (hs : (l.map key).Pairwise (· < ·)) {idx : ℕ} {x : α} (hidx : idx ≤ l.length)
    (hlt : ∀ j (hj : j < l.length), j < idx → key (l[j]'hj) < key x)
    (hgt : ∀ j (hj : j < l.length), idx ≤ j → key x < key (l[j]'hj)) :
    (((l.take idx ++ x :: l.drop idx).map key)).Pairwise (· < ·) := by
  rw [List.map_append, List.map_cons, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_take]
    exact hs.take
  · rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨e, he, rfl⟩
      rw [List.mem_iff_getElem] at he
      rcases he with ⟨k, hk, rfl⟩
      simp only [List.length_drop] at hk
      simp only [List.getElem_drop]
      exact hgt (idx + k) (by omega) (by omega)
    · rw [List.map_drop]
      exact hs.drop
  · intro a ha b hb
    rw [List.mem_map] at ha
    rcases ha with ⟨e₁, he₁, rfl⟩
    rw [List.mem_iff_getElem] at he₁
    rcases he₁ with ⟨j, hj, rfl⟩
    simp only [List.length_take] at hj
    have hj_lt : j < idx := by omega
    have hj_len : j < l.length := by omega
    have hlt1 : key (l[j]'hj_len) < key x := hlt j hj_len hj_lt
    simp only [List.getElem_take]
    rw [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hlt1
    · rw [List.mem_map] at hb
      rcases hb with ⟨e₂, he₂, rfl⟩
      rw [List.mem_iff_getElem] at he₂
      rcases he₂ with ⟨k, hk, rfl⟩
      simp only [List.length_drop] at hk
      simp only [List.getElem_drop]
      exact lt_trans hlt1 (hgt (idx + k) (by omega) (by omega))

/-- `upsertSorted` preserves strict key ordering. -/
theorem upsertSorted_pairwise {α β : Type*} [LinearOrder β] {a : Array α} {key : α → β}
    (hs : (a.toList.map key).Pairwise (· < ·)) (x : α) :
    ((upsertSorted a key x).toList.map key).Pairwise (· < ·) := by
  have hspec := lowerBound_spec hs (key x)
  unfold upsertSorted
  dsimp only at hspec ⊢
  set idx := lowerBound a key (key x)
  split_ifs with hlt hkeq
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map, Array.length_toList, Array.size_set] at hi hj
    simp only [List.getElem_map, Array.getElem_toList, Array.getElem_set]
    have hpw := key_lt_of_index_lt hs hi hj hij
    by_cases hi' : idx = i <;> by_cases hj' : idx = j
    · omega
    · subst hi'; simp only [↓reduceIte, hj']; rw [← hkeq]; exact hpw
    · subst hj'; simp only [↓reduceIte, hi']; rw [← hkeq]; exact hpw
    · simp only [↓reduceIte, hi', hj']; exact hpw
  · have hgt : ∀ j (hj : j < a.toList.length), idx ≤ j → key x < key (a.toList[j]'hj) := by
      intro j hj hge
      have hj' : j < a.size := by simpa using hj
      have hle := hspec.2.2 j hj' hge
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · simpa using hlt'
      · have hne : j ≠ idx := fun h ↦ by subst h; exact hkeq heq'.symm
        have hlt2 := key_lt_of_index_lt hs hlt hj' (by omega)
        have hle2 := hspec.2.2 idx hlt le_rfl
        have hgt' : key x < key (a[j]'hj') := lt_of_le_of_lt hle2 hlt2
        simpa using hgt'
    have hlt' : ∀ j (hj : j < a.toList.length), j < idx → key (a.toList[j]'hj) < key x := by
      intro j hj hjlt
      simpa using hspec.2.1 j (by simpa using hj) hjlt
    simpa using pairwise_take_cons_drop hs (by simpa using hspec.1) hlt' hgt
  · have heq : idx = a.size := by omega
    rw [Array.toList_push, List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨hs, List.pairwise_singleton _ _, ?_⟩
    intro b hb c hc
    rw [List.mem_singleton] at hc
    subst hc
    rw [List.mem_map] at hb
    rcases hb with ⟨e, he, rfl⟩
    rw [List.mem_iff_getElem] at he
    rcases he with ⟨j, hj, rfl⟩
    have hj' : j < a.size := by simpa using hj
    simpa using hspec.2.1 j hj' (by omega)

/-- Membership in `(upsertSorted a key x).toList`. -/
theorem mem_upsertSorted_iff {α β : Type*} [LinearOrder β] {a : Array α} {key : α → β}
    (hs : (a.toList.map key).Pairwise (· < ·)) (x e : α) :
    e ∈ (upsertSorted a key x).toList ↔ e = x ∨ (e ∈ a.toList ∧ key e ≠ key x) := by
  have hspec := lowerBound_spec hs (key x)
  unfold upsertSorted
  dsimp only at hspec ⊢
  set idx := lowerBound a key (key x)
  split_ifs with hlt hkeq
  · constructor
    · intro hm
      rw [List.mem_iff_getElem] at hm
      rcases hm with ⟨j, hj, rfl⟩
      simp only [Array.length_toList, Array.size_set] at hj
      simp only [Array.getElem_toList, Array.getElem_set]
      split_ifs with hjeq
      · exact Or.inl rfl
      · refine Or.inr ⟨Array.getElem_mem_toList hj, ?_⟩
        rcases lt_or_gt_of_ne hjeq with hlt_idx | hgt_idx
        · have hgt := key_lt_of_index_lt hs hlt hj hlt_idx
          rw [hkeq] at hgt
          exact ne_of_gt hgt
        · exact ne_of_lt (hspec.2.1 j hj hgt_idx)
    · rintro (rfl | ⟨hm, hne⟩)
      · rw [List.mem_iff_getElem]
        refine ⟨idx, by simp [hlt], ?_⟩
        simp
      · rw [List.mem_iff_getElem] at hm
        rcases hm with ⟨j, hj, rfl⟩
        have hj' : j < a.size := by simpa using hj
        have hjne : idx ≠ j := by
          intro h; subst h; exact hne (by simpa using hkeq)
        rw [List.mem_iff_getElem]
        refine ⟨j, by simp [hj'], ?_⟩
        simp [hjne]
  · change e ∈ a.toList.take idx ++ x :: a.toList.drop idx ↔ _
    simp only [List.mem_append, List.mem_cons]
    have hnokey : ∀ y ∈ a.toList, key y ≠ key x := by
      intro y hy hky
      rw [List.mem_iff_getElem] at hy
      rcases hy with ⟨j, hj, rfl⟩
      have hj' : j < a.size := by simpa using hj
      rcases lt_trichotomy j idx with hjlt | rfl | hjgt
      · exact ne_of_lt (hspec.2.1 j hj' hjlt) (by simpa using hky)
      · exact hkeq (by simpa using hky)
      · have hlt2 := key_lt_of_index_lt hs hlt hj' hjgt
        have hle2 := hspec.2.2 idx hlt le_rfl
        have hky' : key (a[j]'hj') = key x := by simpa using hky
        rw [hky'] at hlt2
        exact not_lt_of_ge hle2 hlt2
    have hsplit : ∀ y, y ∈ a.toList.take idx ∨ y ∈ a.toList.drop idx ↔ y ∈ a.toList := by
      intro y
      rw [← List.mem_append, List.take_append_drop]
    constructor
    · rintro (h1 | rfl | h2)
      · have hm : e ∈ a.toList := (hsplit e).mp (Or.inl h1)
        exact Or.inr ⟨hm, hnokey e hm⟩
      · exact Or.inl rfl
      · have hm : e ∈ a.toList := (hsplit e).mp (Or.inr h2)
        exact Or.inr ⟨hm, hnokey e hm⟩
    · rintro (rfl | ⟨hm, _⟩)
      · exact Or.inr (Or.inl rfl)
      · rcases (hsplit e).mpr hm with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
  · rw [Array.toList_push, List.mem_append, List.mem_singleton]
    have hnokey : ∀ y ∈ a.toList, key y ≠ key x := by
      intro y hy hky
      rw [List.mem_iff_getElem] at hy
      rcases hy with ⟨j, hj, rfl⟩
      have hj' : j < a.size := by simpa using hj
      have hjlt : j < idx := by omega
      exact ne_of_lt (hspec.2.1 j hj' hjlt) (by simpa using hky)
    constructor
    · rintro (hm | rfl)
      · exact Or.inr ⟨hm, hnokey e hm⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hm, _⟩)
      · exact Or.inr rfl
      · exact Or.inl hm

/-- `eraseSorted` preserves strict key ordering. -/
theorem eraseSorted_pairwise {α β : Type*} [LinearOrder β] {a : Array α} {key : α → β}
    (hs : (a.toList.map key).Pairwise (· < ·)) (target : β) :
    ((eraseSorted a key target).toList.map key).Pairwise (· < ·) := by
  unfold eraseSorted
  dsimp only
  set idx := lowerBound a key target
  split_ifs with hlt hkeq
  · have hsub : (a.toList.take idx ++ a.toList.drop (idx + 1)).Sublist a.toList := by
      have h1 : a.toList = a.toList.take idx ++ a.toList.drop idx :=
        (List.take_append_drop idx a.toList).symm
      have h2 : a.toList.drop idx = (a[idx]'hlt) :: a.toList.drop (idx + 1) := by
        rw [← Array.getElem_toList (h := hlt)]
        exact List.drop_eq_getElem_cons (by simpa using hlt)
      conv_rhs => rw [h1, h2]
      exact List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)
    simpa using hs.sublist (hsub.map key)
  · exact hs
  · exact hs

/-- Membership in `(eraseSorted a key target).toList`. -/
theorem mem_eraseSorted_iff {α β : Type*} [LinearOrder β] {a : Array α} {key : α → β}
    (hs : (a.toList.map key).Pairwise (· < ·)) (target : β) (e : α) :
    e ∈ (eraseSorted a key target).toList ↔ e ∈ a.toList ∧ key e ≠ target := by
  have hspec := lowerBound_spec hs target
  unfold eraseSorted
  dsimp only at hspec ⊢
  set idx := lowerBound a key target
  split_ifs with hlt hkeq
  · change e ∈ a.toList.take idx ++ a.toList.drop (idx + 1) ↔ _
    simp only [List.mem_append]
    constructor
    · rintro (h1 | h2)
      · rw [List.mem_iff_getElem] at h1
        rcases h1 with ⟨j, hj, rfl⟩
        simp only [List.length_take, Array.length_toList] at hj
        have hj' : j < a.size := by omega
        refine ⟨by simp, ?_⟩
        simpa using ne_of_lt (hspec.2.1 j hj' (by omega))
      · rw [List.mem_iff_getElem] at h2
        rcases h2 with ⟨k, hk, rfl⟩
        simp only [List.length_drop, Array.length_toList] at hk
        have hjk : idx + 1 + k < a.size := by omega
        refine ⟨by simp, ?_⟩
        have hgt := key_lt_of_index_lt hs hlt hjk (by omega)
        rw [hkeq] at hgt
        simpa using ne_of_gt hgt
    · rintro ⟨hm, hne⟩
      rw [List.mem_iff_getElem] at hm
      rcases hm with ⟨j, hj, rfl⟩
      have hj' : j < a.size := by simpa using hj
      have hjne : j ≠ idx := by
        intro h; subst h; exact hne (by simpa using hkeq)
      rcases lt_or_gt_of_ne hjne with hjlt | hjgt
      · left
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [hjlt, hj'], by simp⟩
      · right
        rw [List.mem_iff_getElem]
        refine ⟨j - (idx + 1), by simp; omega, ?_⟩
        simp only [List.getElem_drop]
        congr 1
        omega
  · constructor
    · intro hm
      refine ⟨hm, ?_⟩
      intro hky
      rw [List.mem_iff_getElem] at hm
      rcases hm with ⟨j, hj, rfl⟩
      have hj' : j < a.size := by simpa using hj
      rcases lt_trichotomy j idx with hjlt | rfl | hjgt
      · exact ne_of_lt (hspec.2.1 j hj' hjlt) (by simpa using hky)
      · exact hkeq (by simpa using hky)
      · have hlt2 := key_lt_of_index_lt hs hlt hj' hjgt
        have hle2 := hspec.2.2 idx hlt le_rfl
        have hky' : key (a[j]'hj') = target := by simpa using hky
        rw [hky'] at hlt2
        exact not_lt_of_ge hle2 hlt2
    · exact And.left
  · constructor
    · intro hm
      refine ⟨hm, ?_⟩
      intro hky
      rw [List.mem_iff_getElem] at hm
      rcases hm with ⟨j, hj, rfl⟩
      have hj' : j < a.size := by simpa using hj
      exact ne_of_lt (hspec.2.1 j hj' (by omega)) (by simpa using hky)
    · exact And.left

end Papers.arxiv_1402_6407
