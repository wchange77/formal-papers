module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Wald, "GPU-friendly, Parallel, and
   (Almost-)In-Place Construction of Left-Balanced k-d Trees", arXiv:2211.00120,
   https://arxiv.org/abs/2211.00120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00120.ClosedForms
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Nested Sort Order and Observations 3.1 and 3.2

This module formalizes Section 3.1 of Ingo Wald, *"GPU-friendly, Parallel, and (Almost-)In-Place
Construction of Left-Balanced k-d Trees"* (`arXiv:2211.00120`, Revision 3 / v4):

- The nested comparison operators `kdLT`, `kdLE`, and `kdLEB` (major order by ascending tag,
  minor order by ascending coordinate along `dim tag`, `main.tex:307-329`), together with
  transitivity, totality, and `sortTagged` via `List.mergeSort`.
- **Observation 3.1** (`\label{observation-numllas}`, `observation_numllas`): exact tag
  distribution across levels `< l` and level `l`.
- **Observation 3.2** (`\label{observation-order}`, `observation_order`): sorted layout with
  settled prefix `[0, F(l))` and contiguous sorted segments `[sb(s, l), sb(s, l) + ss(s))`.
-/

public section

namespace Papers.arxiv_2211_00120

/-! ### Nested Sort Order (Section 3.1, `main.tex:307-329`) -/

/-- Strict nested comparison `less()` (Section 3.1, `main.tex:321-328`):
major order by ascending tag, minor order by ascending coordinate along `dim tag`. -/
def kdLT {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (a b : ℕ × (Fin k → α)) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 (dim a.1) < b.2 (dim b.1))

/-- Semantic characterization of `kdLT`. -/
theorem kdLT_iff {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (a b : ℕ × (Fin k → α)) :
    kdLT dim a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 (dim a.1) < b.2 (dim b.1)) := by
  rfl

/-- Non-strict nested total preorder corresponding to `kdLT`:
major order by ascending tag, minor order by ascending coordinate along `dim tag`. -/
def kdLE {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (a b : ℕ × (Fin k → α)) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 (dim a.1) ≤ b.2 (dim b.1))

/-- Semantic characterization of `kdLE`. -/
theorem kdLE_iff {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (a b : ℕ × (Fin k → α)) :
    kdLE dim a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 (dim a.1) ≤ b.2 (dim b.1)) := by
  rfl

/-- Computable Boolean comparator for `kdLE`, used with `List.mergeSort`. -/
@[expose]
def kdLEB {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (a b : ℕ × (Fin k → α)) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 (dim a.1) ≤ b.2 (dim b.1)))

/-- `kdLEB` reflects `kdLE`. -/
theorem kdLEB_eq_true_iff {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (a b : ℕ × (Fin k → α)) :
    kdLEB dim a b = true ↔ kdLE dim a b := by
  simp [kdLEB, kdLE]

/-- `kdLE` is the complement of the reversed strict order `kdLT`. -/
theorem kdLE_iff_not_kdLT {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (a b : ℕ × (Fin k → α)) :
    kdLE dim a b ↔ ¬ kdLT dim b a := by
  simp only [kdLE, kdLT, not_or, not_and, not_lt]
  constructor
  · rintro (hlt | ⟨heq, hle⟩)
    · exact ⟨by omega, fun h ↦ by omega⟩
    · refine ⟨by omega, fun _ ↦ ?_⟩
      simpa [heq] using hle
  · rintro ⟨hle_tag, hcoord⟩
    by_cases hlt : a.1 < b.1
    · exact Or.inl hlt
    · have heq : a.1 = b.1 := by omega
      refine Or.inr ⟨heq, ?_⟩
      simpa [heq] using hcoord heq.symm

/-- `kdLE` is transitive. -/
theorem kdLE_trans {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    {a b c : ℕ × (Fin k → α)} (hab : kdLE dim a b) (hbc : kdLE dim b c) :
    kdLE dim a c := by
  rcases hab with h1 | ⟨e1, c1⟩
  · rcases hbc with h2 | ⟨e2, _⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
  · rcases hbc with h2 | ⟨e2, c2⟩
    · exact Or.inl (e1.symm ▸ h2)
    · refine Or.inr ⟨e1.trans e2, ?_⟩
      rw [e1] at c1 ⊢
      rw [← e2] at c2 ⊢
      exact le_trans c1 c2

/-- `kdLE` is total. -/
theorem kdLE_total {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (a b : ℕ × (Fin k → α)) :
    kdLE dim a b ∨ kdLE dim b a := by
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total (a.2 (dim a.1)) (b.2 (dim b.1)) with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inr (Or.inl hgt)

/-- `kdLEB` is transitive on Boolean `true`. -/
theorem kdLEB_trans {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (a b c : ℕ × (Fin k → α))
    (hab : kdLEB dim a b = true) (hbc : kdLEB dim b c = true) :
    kdLEB dim a c = true :=
  (kdLEB_eq_true_iff dim a c).mpr
    (kdLE_trans dim ((kdLEB_eq_true_iff dim a b).mp hab) ((kdLEB_eq_true_iff dim b c).mp hbc))

/-- `kdLEB` is total as a Boolean comparator. -/
theorem kdLEB_total {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (a b : ℕ × (Fin k → α)) :
    (kdLEB dim a b || kdLEB dim b a) = true := by
  simp only [Bool.or_eq_true, kdLEB_eq_true_iff]
  exact kdLE_total dim a b

/-- Sorting tagged points using `List.mergeSort` and `kdLEB`. -/
@[expose]
def sortTagged {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pairs : List (ℕ × (Fin k → α))) : List (ℕ × (Fin k → α)) :=
  pairs.mergeSort (kdLEB dim)

/-- `sortTagged` returns a permutation of its input. -/
theorem sortTagged_perm {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pairs : List (ℕ × (Fin k → α))) :
    List.Perm (sortTagged dim pairs) pairs :=
  List.mergeSort_perm pairs (kdLEB dim)

/-- `sortTagged` produces a list sorted by `kdLE dim`. -/
theorem sortTagged_pairwise {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    (pairs : List (ℕ × (Fin k → α))) :
    (sortTagged dim pairs).Pairwise (kdLE dim) := by
  have h := List.pairwise_mergeSort (le := kdLEB dim)
    (kdLEB_trans dim) (kdLEB_total dim) pairs
  exact h.imp (fun {a b} hab ↦ (kdLEB_eq_true_iff dim a b).mp hab)

/-! ### Counting Helpers on Mapped Ranges and Sorted `ℕ` Lists -/

/-- Exact count of value `x` in `(List.range N).map f`. -/
theorem count_map_range (N : ℕ) (f : ℕ → ℕ) (x : ℕ) :
    ((List.range N).map f).count x = ((Finset.range N).filter (fun n ↦ f n = x)).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, List.map_singleton,
      List.count_singleton, Finset.range_add_one, Finset.filter_insert]
    by_cases h : f N = x
    · have hnot : N ∉ (Finset.range N).filter (fun n ↦ f n = x) := by simp
      simp [h, Finset.card_insert_of_notMem hnot]
    · simp [h]

/-- Exact `countP` of predicate `p` in `(List.range N).map f`. -/
theorem countP_map_range (N : ℕ) (f : ℕ → ℕ) (p : ℕ → Bool) :
    ((List.range N).map f).countP p =
      ((Finset.range N).filter (fun n ↦ p (f n) = true)).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.countP_append, ih, List.map_singleton,
      List.countP_singleton, Finset.range_add_one, Finset.filter_insert]
    by_cases h : p (f N) = true
    · have hnot : N ∉ (Finset.range N).filter (fun n ↦ p (f n) = true) := by simp
      simp [h, Finset.card_insert_of_notMem hnot]
    · simp [h]

private theorem sorted_nat_countP_lt_iff {T : List ℕ} (hT : T.Pairwise (· ≤ ·)) (x : ℕ) :
    ∀ (i : ℕ) (hi : i < T.length),
      (T[i] < x ↔ i < T.countP (fun t ↦ decide (t < x))) ∧
      (T[i] = x ↔ T.countP (fun t ↦ decide (t < x)) ≤ i ∧
        i < T.countP (fun t ↦ decide (t < x)) + T.count x) := by
  induction T with
  | nil => intro i hi; simp at hi
  | cons a tl ih =>
    have ⟨ha, htl⟩ := List.pairwise_cons.mp hT
    intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.countP_cons, List.count_cons, beq_iff_eq]
      by_cases hax : a < x
      · have hne : a ≠ x := by omega
        simp [hax, hne]
      · have h0 : tl.countP (fun t ↦ decide (t < x)) = 0 := by
          rw [List.countP_eq_zero]
          intro t ht
          have hat := ha t ht
          simp only [decide_eq_true_eq]
          omega
        by_cases hxe : a = x
        · subst hxe
          simp [h0]
        · have hc0 : tl.count x = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            have hat := ha x hmem
            omega
          simp [hax, hxe, h0, hc0]
    | succ i =>
      have hi' : i < tl.length := by simpa using hi
      have ⟨ih_lt, ih_eq⟩ := ih htl i hi'
      simp only [List.getElem_cons_succ, List.countP_cons, List.count_cons, beq_iff_eq]
      by_cases hax : a < x
      · have hne : a ≠ x := by omega
        simp only [hax, decide_true, hne, ↓reduceIte]
        exact ⟨⟨fun h ↦ by have := ih_lt.mp h; omega, fun h ↦ ih_lt.mpr (by omega)⟩,
          ⟨fun h ↦ by have := ih_eq.mp h; omega, fun h ↦ ih_eq.mpr (by omega)⟩⟩
      · have h0 : tl.countP (fun t ↦ decide (t < x)) = 0 := by
          rw [List.countP_eq_zero]
          intro t ht
          have hat := ha t ht
          simp only [decide_eq_true_eq]
          omega
        have hlt_false : ¬ tl[i] < x := by
          have hat := ha tl[i] (List.getElem_mem hi')
          omega
        by_cases hxe : a = x
        · subst hxe
          simp only [h0, zero_add] at ih_lt ih_eq
          simp only [hax, decide_false, Bool.false_eq_true, ↓reduceIte, h0, zero_add]
          constructor
          · exact ⟨fun h ↦ absurd h hlt_false, fun h ↦ by omega⟩
          · constructor
            · intro h
              have h1 := ih_eq.mp h
              omega
            · intro h
              exact ih_eq.mpr ⟨by omega, by omega⟩
        · have hc0 : tl.count x = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            have hat := ha x hmem
            omega
          have hne_tl : tl[i] ≠ x := by
            have hat := ha tl[i] (List.getElem_mem hi')
            omega
          simp only [hax, decide_false, Bool.false_eq_true, hxe, ↓reduceIte, h0, hc0]
          exact ⟨⟨fun h ↦ absurd h hlt_false, fun h ↦ by omega⟩,
            ⟨fun h ↦ absurd h hne_tl, fun h ↦ by omega⟩⟩

/-! ### Observation 3.1 (`\label{observation-numllas}`, `main.tex:340-347`) -/

/-- **Observation 3.1** (`\label{observation-numllas}`, `main.tex:340-347`):
for any tag array `T` storing the level-`l` ancestors of the `N` nodes of a tree with
`l < numLevels N`, there are exactly `F(l)` tags pointing to levels `< l` (each node
`0, …, F(l) - 1` occurring once), every remaining tag points to a node on level `l`, and
each level-`l` node `s` appears exactly `subtreeSize N s` times. -/
theorem observation_numllas {N l : ℕ} (hl : l < numLevels N) {T : List ℕ}
    (hT : List.Perm T ((List.range N).map (lla l))) :
    (T.filter (fun t ↦ decide (level t < l))).length = fullTreeSize l ∧
    (∀ t ∈ T, level t < l ∨ level t = l) ∧
    (∀ j < fullTreeSize l, T.count j = 1) ∧
    (∀ s, level s = l → T.count s = subtreeSize N s) := by
  have hFl_lt : fullTreeSize l < N := fullTreeSize_lt_of_lt_numLevels hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← List.countP_eq_length_filter, hT.countP_eq, countP_map_range]
    have hset : (Finset.range N).filter (fun n ↦ decide (level (lla l n) < l) = true) =
        Finset.range (fullTreeSize l) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      constructor
      · intro ⟨_, hlt⟩
        rw [lt_fullTreeSize_iff]
        by_contra hge
        have hlev := level_lla_of_ge (Nat.le_of_not_lt hge)
        omega
      · intro hn
        have hlev : level n < l := lt_fullTreeSize_iff.mp hn
        refine ⟨lt_trans hn hFl_lt, ?_⟩
        rw [lla_of_level_le (le_of_lt hlev)]
        exact hlev
    rw [hset, Finset.card_range]
  · intro t ht
    rw [hT.mem_iff, List.mem_map] at ht
    rcases ht with ⟨n, _, rfl⟩
    have hle := level_lla_le l n
    omega
  · intro j hj
    rw [hT.count_eq, count_map_range]
    exact card_filter_lla_eq_of_level_lt (lt_fullTreeSize_iff.mp hj) (lt_trans hj hFl_lt)
  · intro s hsl
    rw [hT.count_eq, count_map_range]
    exact card_filter_lla_eq_of_level_eq hsl

/-! ### Observation 3.2 (`\label{observation-order}`, `main.tex:351-362`) -/

private theorem card_lla_lt_of_level_lt {N l j : ℕ} (hl : l < numLevels N)
    (hj : j < fullTreeSize l) :
    ((Finset.range N).filter (fun n ↦ lla l n < j)).card = j := by
  have hFl_lt : fullTreeSize l < N := fullTreeSize_lt_of_lt_numLevels hl
  have hset : (Finset.range N).filter (fun n ↦ lla l n < j) = Finset.range j := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨_, hlt⟩
      have hltF : lla l n < fullTreeSize l := lt_trans hlt hj
      have hlev : level (lla l n) < l := lt_fullTreeSize_iff.mp hltF
      have heq : n = lla l n := (lla_eq_iff_eq_of_level_lt hlev).mp rfl
      omega
    · intro hn
      have hlev : level n < l := lt_fullTreeSize_iff.mp (lt_trans hn hj)
      rw [lla_of_level_le (le_of_lt hlev)]
      exact ⟨lt_trans (lt_trans hn hj) hFl_lt, hn⟩
  rw [hset, Finset.card_range]

private theorem card_lla_lt_of_level_eq {N l s : ℕ} (hl : l < numLevels N) (hsl : level s = l) :
    ((Finset.range N).filter (fun n ↦ lla l n < s)).card = sbFormula N s l := by
  have hFl_lt : fullTreeSize l < N := fullTreeSize_lt_of_lt_numLevels hl
  have ⟨hs_lo, hs_hi⟩ := level_eq_iff.mp hsl
  rw [sbFormula_eq_sbSum hl hs_lo (le_of_lt hs_hi), sbSum_eq_add_sum]
  let prefixSet := Finset.range (fullTreeSize l)
  let sibSet := (Finset.Ico (fullTreeSize l) s).biUnion (subtreeFinset N)
  have hdisj_sib : Set.PairwiseDisjoint (Finset.Ico (fullTreeSize l) s : Set ℕ)
      (subtreeFinset N) := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (subtreeFinset N r₁) (subtreeFinset N r₂)
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [mem_subtreeFinset] at hn₁ hn₂
    simp only [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂
    have hlev₁ : level r₁ = l := level_eq_iff.mpr ⟨hr₁.1, lt_trans hr₁.2 hs_hi⟩
    have hlev₂ : level r₂ = l := level_eq_iff.mpr ⟨hr₂.1, lt_trans hr₂.2 hs_hi⟩
    have heq₁ := lla_eq_of_inSubtree hlev₁ hn₁.2
    have heq₂ := lla_eq_of_inSubtree hlev₂ hn₂.2
    exact hne (heq₁.symm.trans heq₂)
  have hdisj_ps : Disjoint prefixSet sibSet := by
    rw [Finset.disjoint_left]
    intro n hnp hns
    simp only [prefixSet, Finset.mem_range] at hnp
    simp only [sibSet, Finset.mem_biUnion, Finset.mem_Ico, mem_subtreeFinset] at hns
    rcases hns with ⟨r, ⟨hr_lo, _⟩, _, hsub⟩
    have hle := hsub.le
    omega
  have hset : (Finset.range N).filter (fun n ↦ lla l n < s) = prefixSet ∪ sibSet := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, prefixSet, sibSet,
      Finset.mem_biUnion, Finset.mem_Ico, mem_subtreeFinset]
    constructor
    · intro ⟨hnN, hlt⟩
      by_cases hlev : level n < l
      · exact Or.inl (lt_fullTreeSize_iff.mpr hlev)
      · have hlla_lev : level (lla l n) = l := level_lla_of_ge (Nat.le_of_not_lt hlev)
        have hlla_lo := (level_eq_iff.mp hlla_lev).1
        exact Or.inr ⟨lla l n, ⟨hlla_lo, hlt⟩, hnN, lla_inSubtree l n⟩
    · rintro (hnp | ⟨r, ⟨hr_lo, hr_hi⟩, hnN, hsub⟩)
      · have hlev : level n < l := lt_fullTreeSize_iff.mp hnp
        rw [lla_of_level_le (le_of_lt hlev)]
        exact ⟨lt_trans hnp hFl_lt, lt_of_lt_of_le hnp hs_lo⟩
      · have hlev_r : level r = l := level_eq_iff.mpr ⟨hr_lo, lt_trans hr_hi hs_hi⟩
        rw [lla_eq_of_inSubtree hlev_r hsub]
        exact ⟨hnN, hr_hi⟩
  rw [hset, Finset.card_union_of_disjoint hdisj_ps, Finset.card_range,
    Finset.card_biUnion hdisj_sib]
  simp only [card_subtreeFinset]

/-- **Observation 3.2** (`\label{observation-order}`, `main.tex:351-362`):
after sorting tagged points `A` by `kdLE dim` in iteration `l < numLevels N`:
1. The first `F(l)` entries have tags `0, 1, …, F(l) - 1` at their exact final indices.
2. For every node `s` on level `l`, an index `i < A.length` has tag `s` iff
   `i ∈ [sb(s, l), sb(s, l) + ss(s))`.
3. Every index `i ≥ F(l)` has a tag `s` on level `l` with `s < N` and lies inside `s`'s segment.
4. Each segment `[sb(s, l), sb(s, l) + ss(s))` has length `ss(s)` and is sorted in ascending
   order along coordinate `dim s`. -/
theorem observation_order {α : Type*} [LinearOrder α] {k : ℕ} (dim : ℕ → Fin k)
    {N l : ℕ} (hl : l < numLevels N)
    {A : List (ℕ × (Fin k → α))}
    (htags : List.Perm (A.map Prod.fst) ((List.range N).map (lla l)))
    (hsort : A.Pairwise (kdLE dim)) :
    A.length = N ∧
    (∀ j < fullTreeSize l,
      ∃ hjA : j < A.length, (A[j]'hjA).1 = j) ∧
    (∀ (s : ℕ), level s = l → ∀ (i : ℕ) (hi : i < A.length),
      (A[i]'hi).1 = s ↔
        sbFormula N s l ≤ i ∧ i < sbFormula N s l + subtreeSize N s) ∧
    (∀ (i : ℕ) (hi : i < A.length), fullTreeSize l ≤ i →
      level (A[i]'hi).1 = l ∧ (A[i]'hi).1 < N ∧
        sbFormula N (A[i]'hi).1 l ≤ i ∧
        i < sbFormula N (A[i]'hi).1 l + subtreeSize N (A[i]'hi).1) ∧
    (∀ (s : ℕ), level s = l →
      let seg := (A.drop (sbFormula N s l)).take (subtreeSize N s)
      seg.length = subtreeSize N s ∧
      (∀ p ∈ seg, p.1 = s) ∧
      (seg.map Prod.snd).Pairwise (fun a b ↦ a (dim s) ≤ b (dim s))) := by
  have hlen : A.length = N := by
    have := htags.length_eq
    simpa using this
  have hFl_lt : fullTreeSize l < N := fullTreeSize_lt_of_lt_numLevels hl
  have hTsort : (A.map Prod.fst).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact hsort.imp (fun {a b} hab ↦ by rcases hab with h | ⟨h, _⟩ <;> omega)
  have hobs := observation_numllas hl htags
  have hpref : ∀ (j : ℕ) (hj : j < fullTreeSize l),
      ∃ hjA : j < A.length, (A[j]'hjA).1 = j := by
    intro j hj
    have hjA : j < A.length := by omega
    refine ⟨hjA, ?_⟩
    have hjT : j < (A.map Prod.fst).length := by simpa using hjA
    have hiff := (sorted_nat_countP_lt_iff hTsort j j hjT).2
    have hlt_cnt : (A.map Prod.fst).countP (fun t ↦ decide (t < j)) = j := by
      rw [htags.countP_eq, countP_map_range]
      simpa using card_lla_lt_of_level_lt hl hj
    have hcnt : (A.map Prod.fst).count j = 1 := hobs.2.2.1 j hj
    have heq : (A.map Prod.fst)[j]'hjT = j := hiff.mpr (by omega)
    simpa using heq
  have hseg_iff : ∀ (s : ℕ), level s = l → ∀ (i : ℕ) (hi : i < A.length),
      (A[i]'hi).1 = s ↔
        sbFormula N s l ≤ i ∧ i < sbFormula N s l + subtreeSize N s := by
    intro s hsl i hi
    have hiT : i < (A.map Prod.fst).length := by simpa using hi
    have hiff := (sorted_nat_countP_lt_iff hTsort s i hiT).2
    have hlt_cnt : (A.map Prod.fst).countP (fun t ↦ decide (t < s)) = sbFormula N s l := by
      rw [htags.countP_eq, countP_map_range]
      simpa using card_lla_lt_of_level_eq hl hsl
    have hcnt : (A.map Prod.fst).count s = subtreeSize N s := hobs.2.2.2 s hsl
    rw [hlt_cnt, hcnt] at hiff
    simpa using hiff
  have hge_Fl : ∀ (i : ℕ) (hi : i < A.length), fullTreeSize l ≤ i →
      level (A[i]'hi).1 = l ∧ (A[i]'hi).1 < N ∧
        sbFormula N (A[i]'hi).1 l ≤ i ∧
        i < sbFormula N (A[i]'hi).1 l + subtreeSize N (A[i]'hi).1 := by
    intro i hi hge
    have hmem : (A[i]'hi).1 ∈ A.map Prod.fst :=
      List.mem_map.mpr ⟨A[i]'hi, List.getElem_mem hi, rfl⟩
    have hlev : level (A[i]'hi).1 = l := by
      rcases hobs.2.1 _ hmem with hlt | heq
      · have hj : (A[i]'hi).1 < fullTreeSize l := lt_fullTreeSize_iff.mpr hlt
        have hiT : i < (A.map Prod.fst).length := by simpa using hi
        have hiff := (sorted_nat_countP_lt_iff hTsort (A[i]'hi).1 i hiT).2
        have hlt_cnt : (A.map Prod.fst).countP (fun t ↦ decide (t < (A[i]'hi).1)) =
            (A[i]'hi).1 := by
          rw [htags.countP_eq, countP_map_range]
          simpa using card_lla_lt_of_level_lt hl hj
        have hcnt : (A.map Prod.fst).count (A[i]'hi).1 = 1 := hobs.2.2.1 _ hj
        have hbounds := hiff.mp (by simp)
        omega
      · exact heq
    have hbounds := (hseg_iff _ hlev i hi).mp rfl
    have hpos : 0 < subtreeSize N (A[i]'hi).1 := by omega
    exact ⟨hlev, subtreeSize_pos_iff.mp hpos, hbounds.1, hbounds.2⟩
  refine ⟨hlen, hpref, hseg_iff, hge_Fl, ?_⟩
  intro s hsl
  have hbd := sbFormula_bounds hl hsl
  have hseglen : ((A.drop (sbFormula N s l)).take (subtreeSize N s)).length =
      subtreeSize N s := by
    simp only [List.length_take, List.length_drop, hlen]
    omega
  have hsegmem : ∀ p ∈ (A.drop (sbFormula N s l)).take (subtreeSize N s), p.1 = s := by
    intro p hp
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨r, hr, rfl⟩
    have hr' : r < subtreeSize N s := by omega
    have hi : sbFormula N s l + r < A.length := by omega
    have hget : ((A.drop (sbFormula N s l)).take (subtreeSize N s))[r]'hr =
        A[sbFormula N s l + r]'hi := by
      simp [List.getElem_take, List.getElem_drop]
    rw [hget]
    exact (hseg_iff s hsl (sbFormula N s l + r) hi).mpr (by omega)
  refine ⟨hseglen, hsegmem, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < subtreeSize N s := by simp only [List.length_map, hseglen] at hi; exact hi
  have hj' : j < subtreeSize N s := by simp only [List.length_map, hseglen] at hj; exact hj
  have hia : sbFormula N s l + i < A.length := by omega
  have hja : sbFormula N s l + j < A.length := by omega
  have hti : (A[sbFormula N s l + i]'hia).1 = s :=
    (hseg_iff s hsl (sbFormula N s l + i) hia).mpr (by omega)
  have htj : (A[sbFormula N s l + j]'hja).1 = s :=
    (hseg_iff s hsl (sbFormula N s l + j) hja).mpr (by omega)
  have hle := List.pairwise_iff_getElem.mp hsort
    (sbFormula N s l + i) (sbFormula N s l + j) hia hja (by omega)
  rcases hle with hlt | ⟨_, hcoord⟩
  · omega
  · simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
    simpa [hti, htj] using hcoord

end Papers.arxiv_2211_00120
