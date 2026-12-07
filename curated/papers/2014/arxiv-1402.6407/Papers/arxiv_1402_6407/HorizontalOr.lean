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

public import Papers.arxiv_1402_6407.ContainerOps
public import Papers.arxiv_1402_6407.Defs

import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Algorithm 4 (`algo:horizontalor`): Multi-Way Heap Union (`arXiv:1402.6407`, Section 4)

This module formalizes Algorithm 4 (`algo:horizontalor`, `main.tex:449-489`) for computing the
union of an arbitrary collection `R` of Roaring bitmaps using a key-ordered min-heap, descending
cardinality sorting per key group, lazy bitwise-OR accumulation without intermediate cardinality
recomputation, and a single final cardinality pass, proved unconditionally under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_1402_6407.ContainerHeap`: binary min-heap of `ContainerEntry` values ordered
  by their 16-bit keys (`main.tex:457`), with `merge`, `push`, `popMin`, `buildHeap`, and
  `extractMinGroup`.
* `Papers.arxiv_1402_6407.sortDescCard`: descending-cardinality sort of a same-key container
  group (`main.tex:468`).
* `Papers.arxiv_1402_6407.LazyContainer`, `lazyMergeStep`, `finalizeLazy`: lazy accumulator
  avoiding intermediate bitmap cardinality recomputation (`main.tex:473-484`).
* `Papers.arxiv_1402_6407.horizontalOr`: executable formalization of Algorithm 4
  (`algo:horizontalor`, `main.tex:449-489`).

## Main results

* `Papers.arxiv_1402_6407.ContainerHeap.extractMinGroup_spec`: min-heap key-group extraction
  correctness, key minimality, and multiset preservation.
* `Papers.arxiv_1402_6407.descending_card_array_invariant`: proves the hidden invariant
  justifying line 478 of Algorithm 4 — when the maximum-cardinality container `Q₁` is an array
  container, every container `Q_i` in the same-key group is also an array container.
* `Papers.arxiv_1402_6407.horizontalOr_wellFormed`, `mem_horizontalOr_iff`,
  `toFinset_horizontalOr`: full correctness and invariant preservation of Algorithm 4.
-/

public section

namespace Papers.arxiv_1402_6407

/-! ### Key-Ordered Min-Heap of Containers (`main.tex:457,463-464`) -/

/-- A binary min-heap storing `ContainerEntry` items ordered by their 16-bit chunk keys
(`main.tex:457`). -/
inductive ContainerHeap where
  /-- Empty min-heap. -/
  | empty
  /-- Heap node storing a minimum-key entry and two sub-heaps. -/
  | node (val : ContainerEntry) (left right : ContainerHeap)
  deriving DecidableEq

namespace ContainerHeap

/-- Number of entries stored in the heap. -/
def size : ContainerHeap → ℕ
  | .empty => 0
  | .node _ l r => 1 + l.size + r.size

/-- List of all entries stored in the heap (in preorder). -/
def toList : ContainerHeap → List ContainerEntry
  | .empty => []
  | .node e l r => e :: (l.toList ++ r.toList)

/-- Min-heap ordering invariant: every node's key is `≤` the key of every descendant. -/
def HeapInv : ContainerHeap → Prop
  | .empty => True
  | .node e l r =>
    (∀ x ∈ l.toList, e.key ≤ x.key) ∧
    (∀ x ∈ r.toList, e.key ≤ x.key) ∧
    l.HeapInv ∧ r.HeapInv

/-- Merge two min-heaps preserving the min-heap invariant. -/
def merge : ContainerHeap → ContainerHeap → ContainerHeap
  | .empty, h => h
  | h, .empty => h
  | .node e₁ l₁ r₁, .node e₂ l₂ r₂ =>
    if e₁.key ≤ e₂.key then
      .node e₁ (merge r₁ (.node e₂ l₂ r₂)) l₁
    else
      .node e₂ (merge (.node e₁ l₁ r₁) r₂) l₂
termination_by h₁ h₂ => h₁.size + h₂.size
decreasing_by
  · simp only [size]; omega
  · simp only [size]; omega

/-- Push a single entry into the min-heap. -/
def push (e : ContainerEntry) (h : ContainerHeap) : ContainerHeap :=
  merge (.node e .empty .empty) h

/-- Pop the minimum-key root entry and return the remaining min-heap. -/
def popMin : ContainerHeap → Option (ContainerEntry × ContainerHeap)
  | .empty => none
  | .node e l r => some (e, merge l r)

/-- Build a min-heap containing all containers from a collection `R` of Roaring bitmaps
(`main.tex:457`). -/
def buildHeap (R : List RoaringBitmap) : ContainerHeap :=
  (R.flatMap fun B ↦ B.entries.toList).foldl (fun h e ↦ push e h) .empty

@[simp]
theorem size_empty : empty.size = 0 := by simp [size]

@[simp]
theorem toList_empty : empty.toList = [] := by simp [toList]

theorem heapInv_empty : empty.HeapInv := by simp [HeapInv]

/-- `toList` length equals `size`. -/
theorem length_toList (h : ContainerHeap) : h.toList.length = h.size := by
  induction h with
  | empty => simp [toList, size]
  | node e l r ihl ihr =>
    simp only [toList, size, List.length_cons, List.length_append, ihl, ihr]
    omega

/-- `merge` preserves exact heap size. -/
theorem size_merge (h₁ h₂ : ContainerHeap) : (merge h₁ h₂).size = h₁.size + h₂.size := by
  fun_induction merge h₁ h₂ with
  | case1 => simp [size]
  | case2 => simp [size]
  | case3 _ _ _ _ _ _ _ ih => simp only [size, ih]; omega
  | case4 _ _ _ _ _ _ _ ih => simp only [size, ih]; omega

private theorem size_popMin_lt {h h' : ContainerHeap} {e : ContainerEntry}
    (hm : popMin h = some (e, h')) : h'.size < h.size := by
  cases h with
  | empty => simp [popMin] at hm
  | node x l r =>
    simp only [popMin, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    rw [size_merge]
    simp only [size]
    omega

/-- Remove from min-heap `h` all entries whose key equals `k` (assuming `k ≤` every key in `h`). -/
def extractKey (k : Fin (2 ^ 16)) (h : ContainerHeap) : List ContainerEntry × ContainerHeap :=
  match _hm : popMin h with
  | none => ([], .empty)
  | some (e, h') =>
    if e.key = k then
      let res := extractKey k h'
      (e :: res.1, res.2)
    else
      ([], h)
termination_by h.size
decreasing_by exact size_popMin_lt _hm

private theorem size_extractKey_le (k : Fin (2 ^ 16)) (h : ContainerHeap) :
    (extractKey k h).2.size ≤ h.size := by
  induction hn : h.size using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    rw [extractKey]
    cases hm : popMin h with
    | none => simp [size]
    | some p =>
      rcases p with ⟨e, h'⟩
      dsimp only
      split_ifs
      · dsimp only
        have hlt : h'.size < h.size := size_popMin_lt hm
        have hlt_n : h'.size < n := by omega
        have hrec := ih h'.size hlt_n h' rfl
        omega
      · dsimp only; omega

/-- Extract the minimum-key root `x` and all entries sharing `x.key` from a non-empty min-heap
(`main.tex:464`). -/
def extractMinGroup (h : ContainerHeap) :
    Option (Fin (2 ^ 16) × List ContainerEntry × ContainerHeap) :=
  match popMin h with
  | none => none
  | some (x, h') =>
    let res := extractKey x.key h'
    some (x.key, x :: res.1, res.2)

/-- `extractMinGroup` strictly decreases heap size. -/
theorem size_extractMinGroup_lt {h h' : ContainerHeap} {k : Fin (2 ^ 16)}
    {Q : List ContainerEntry} (hm : extractMinGroup h = some (k, Q, h')) :
    h'.size < h.size := by
  unfold extractMinGroup at hm
  cases hp : popMin h with
  | none => rw [hp] at hm; exact absurd hm (by simp)
  | some p =>
    rcases p with ⟨x, h₁⟩
    rw [hp] at hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨_, _, rfl⟩
    exact lt_of_le_of_lt (size_extractKey_le x.key h₁) (size_popMin_lt hp)

/-- `merge` preserves the exact multiset of entries. -/
theorem toList_merge_perm (h₁ h₂ : ContainerHeap) :
    (merge h₁ h₂).toList.Perm (h₁.toList ++ h₂.toList) := by
  fun_induction merge h₁ h₂ with
  | case1 => simp [toList]
  | case2 => simp [toList]
  | case3 e₁ l₁ r₁ e₂ l₂ r₂ hle ih =>
    simp only [toList, List.cons_append]
    apply List.Perm.cons
    have h1 := ih.append_right l₁.toList
    refine h1.trans ?_
    rw [List.append_assoc]
    have h2 : (r₁.toList ++ ((e₂ :: (l₂.toList ++ r₂.toList)) ++ l₁.toList)).Perm
        (l₁.toList ++ r₁.toList ++ (e₂ :: (l₂.toList ++ r₂.toList))) := by
      have ha : ((e₂ :: (l₂.toList ++ r₂.toList)) ++ l₁.toList).Perm
          (l₁.toList ++ (e₂ :: (l₂.toList ++ r₂.toList))) := List.perm_append_comm
      have hb : (r₁.toList ++ ((e₂ :: (l₂.toList ++ r₂.toList)) ++ l₁.toList)).Perm
          ((r₁.toList ++ l₁.toList) ++ (e₂ :: (l₂.toList ++ r₂.toList))) := by
        simpa [List.append_assoc] using ha.append_left r₁.toList
      exact hb.trans (List.perm_append_comm.append_right _)
    exact h2
  | case4 e₁ l₁ r₁ e₂ l₂ r₂ hgt ih =>
    simp only [toList]
    have h1 : (e₂ :: ((merge (.node e₁ l₁ r₁) r₂).toList ++ l₂.toList)).Perm
        (e₂ :: (((e₁ :: (l₁.toList ++ r₁.toList)) ++ r₂.toList) ++ l₂.toList)) :=
      (ih.append_right l₂.toList).cons e₂
    refine h1.trans ?_
    have h2 : (((e₁ :: (l₁.toList ++ r₁.toList)) ++ r₂.toList) ++ l₂.toList).Perm
        ((l₂.toList ++ r₂.toList) ++ (e₁ :: (l₁.toList ++ r₁.toList))) := by
      rw [List.append_assoc]
      exact List.perm_append_comm.trans
        (List.perm_append_comm.append_right (e₁ :: (l₁.toList ++ r₁.toList)))
    have h3 : (e₂ :: ((l₂.toList ++ r₂.toList) ++ (e₁ :: (l₁.toList ++ r₁.toList)))).Perm
        ((e₁ :: (l₁.toList ++ r₁.toList)) ++ (e₂ :: (l₂.toList ++ r₂.toList))) := by
      rw [← List.cons_append]
      exact List.perm_append_comm
    exact (h2.cons e₂).trans h3

/-- `merge` preserves `HeapInv`. -/
theorem heapInv_merge {h₁ h₂ : ContainerHeap} (hi₁ : h₁.HeapInv) (hi₂ : h₂.HeapInv) :
    (merge h₁ h₂).HeapInv := by
  fun_induction merge h₁ h₂ with
  | case1 => exact hi₂
  | case2 => exact hi₁
  | case3 e₁ l₁ r₁ e₂ l₂ r₂ hle ih =>
    unfold HeapInv at hi₁ hi₂ ⊢
    refine ⟨?_, hi₁.1, ih hi₁.2.2.2 hi₂, hi₁.2.2.1⟩
    intro x hx
    rw [(toList_merge_perm r₁ (.node e₂ l₂ r₂)).mem_iff, List.mem_append] at hx
    rcases hx with hr | hn
    · exact hi₁.2.1 x hr
    · simp only [toList, List.mem_cons, List.mem_append] at hn
      rcases hn with rfl | hl2 | hr2
      · exact hle
      · exact le_trans hle (hi₂.1 x hl2)
      · exact le_trans hle (hi₂.2.1 x hr2)
  | case4 e₁ l₁ r₁ e₂ l₂ r₂ hgt ih =>
    have hlt : e₂.key < e₁.key := lt_of_not_ge hgt
    unfold HeapInv at hi₁ hi₂ ⊢
    refine ⟨?_, hi₂.1, ih hi₁ hi₂.2.2.2, hi₂.2.2.1⟩
    intro x hx
    rw [(toList_merge_perm (.node e₁ l₁ r₁) r₂).mem_iff, List.mem_append] at hx
    rcases hx with hn | hr
    · simp only [toList, List.mem_cons, List.mem_append] at hn
      rcases hn with rfl | hl1 | hr1
      · exact le_of_lt hlt
      · exact le_trans (le_of_lt hlt) (hi₁.1 x hl1)
      · exact le_trans (le_of_lt hlt) (hi₁.2.1 x hr1)
    · exact hi₂.2.1 x hr

/-- `buildHeap R` satisfies `HeapInv` and contains the exact multiset of all container entries
across `R`. -/
theorem buildHeap_spec (R : List RoaringBitmap) :
    (buildHeap R).HeapInv ∧
      (buildHeap R).toList.Perm (R.flatMap fun B ↦ B.entries.toList) := by
  have hfold : ∀ (l : List ContainerEntry) (init : ContainerHeap), init.HeapInv →
      (l.foldl (fun h e ↦ push e h) init).HeapInv ∧
        (l.foldl (fun h e ↦ push e h) init).toList.Perm (l ++ init.toList) := by
    intro l
    induction l with
    | nil => intro init hi; exact ⟨hi, List.Perm.refl _⟩
    | cons a tl ih =>
      intro init hi
      have hpush_inv : (push a init).HeapInv :=
        heapInv_merge (by simp [HeapInv]) hi
      have hpush_perm : (push a init).toList.Perm (a :: init.toList) := by
        simpa [push, toList] using toList_merge_perm (.node a .empty .empty) init
      have hrec := ih (push a init) hpush_inv
      refine ⟨hrec.1, hrec.2.trans ?_⟩
      exact (hpush_perm.append_left tl).trans List.perm_middle
  have h := hfold (R.flatMap fun B ↦ B.entries.toList) .empty heapInv_empty
  simpa [buildHeap, toList_empty] using h

private theorem popMin_spec {h : ContainerHeap} (hi : h.HeapInv) :
    match popMin h with
    | none => h.toList = []
    | some (e, h') =>
      h'.HeapInv ∧
      h'.size < h.size ∧
      (e :: h'.toList).Perm h.toList ∧
      (∀ x ∈ h'.toList, e.key ≤ x.key) := by
  cases h with
  | empty => simp [popMin, toList]
  | node e l r =>
    unfold HeapInv at hi
    simp only [popMin]
    have hperm := toList_merge_perm l r
    refine ⟨heapInv_merge hi.2.2.1 hi.2.2.2, ?_, ?_, ?_⟩
    · simp only [size_merge, size]; omega
    · simpa [toList] using hperm.cons e
    · intro x hx
      rw [hperm.mem_iff, List.mem_append] at hx
      rcases hx with hl | hr
      · exact hi.1 x hl
      · exact hi.2.1 x hr

private theorem extractKey_spec {h : ContainerHeap} (hi : h.HeapInv) (k : Fin (2 ^ 16))
    (hge : ∀ x ∈ h.toList, k ≤ x.key) :
    let res := extractKey k h
    res.2.HeapInv ∧
      res.2.size ≤ h.size ∧
      (res.1 ++ res.2.toList).Perm h.toList ∧
      (∀ e ∈ res.1, e.key = k) ∧
      (∀ e ∈ res.2.toList, k < e.key) := by
  induction hn : h.size using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    have hpop := popMin_spec hi
    rw [extractKey]
    cases hm : popMin h with
    | none =>
      rw [hm] at hpop
      simp only [hpop, List.nil_append]
      exact ⟨heapInv_empty, Nat.zero_le _, List.Perm.refl _,
        fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
    | some p =>
      rcases p with ⟨e, h'⟩
      rw [hm] at hpop
      dsimp only
      split_ifs with hkeq
      · dsimp only
        have hge' : ∀ x ∈ h'.toList, k ≤ x.key := by
          intro x hx
          exact hge x (hpop.2.2.1.mem_iff.mp (List.mem_cons_of_mem _ hx))
        have hlt_n : h'.size < n := by have := hpop.2.1; omega
        have hrec := ih h'.size hlt_n hpop.1 hge' rfl
        dsimp only at hrec
        refine ⟨hrec.1, by have := hrec.2.1; have := hpop.2.1; omega, ?_, ?_, hrec.2.2.2.2⟩
        · exact ((hrec.2.2.1.cons e).trans hpop.2.2.1)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hkeq
          · exact hrec.2.2.2.1 x hx
      · dsimp only
        refine ⟨hi, by omega, List.Perm.refl _, fun _ h ↦ absurd h List.not_mem_nil, ?_⟩
        intro x hx
        have he_ge : k ≤ e.key := hge e (hpop.2.2.1.mem_iff.mp (List.mem_cons_self ..))
        have he_gt : k < e.key := lt_of_le_of_ne he_ge (Ne.symm hkeq)
        have hx' := hpop.2.2.1.mem_iff.mpr hx
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact he_gt
        · exact lt_of_lt_of_le he_gt (hpop.2.2.2 x hx')

/-- Full specification of `extractMinGroup` (`main.tex:464`): returns `none` iff the heap is
empty, and otherwise returns `(k, Q, h')` where `Q` is non-empty, every entry in `Q` has key `k`,
every remaining entry in `h'` has key strictly greater than `k`, `h'` preserves `HeapInv` with
strictly smaller size, and `(Q ++ h'.toList).Perm h.toList`. -/
theorem extractMinGroup_spec {h : ContainerHeap} (hi : h.HeapInv) :
    match extractMinGroup h with
    | none => h.toList = []
    | some (k, Q, h') =>
      h'.HeapInv ∧
      h'.size < h.size ∧
      Q ≠ [] ∧
      (Q ++ h'.toList).Perm h.toList ∧
      (∀ e ∈ Q, e.key = k) ∧
      (∀ e ∈ h'.toList, k < e.key) := by
  have hpop := popMin_spec hi
  unfold extractMinGroup
  cases hm : popMin h with
  | none =>
    rw [hm] at hpop
    exact hpop
  | some p =>
    rcases p with ⟨x, h'⟩
    rw [hm] at hpop
    dsimp only
    have hrec := extractKey_spec hpop.1 x.key hpop.2.2.2
    dsimp only at hrec
    refine ⟨hrec.1, lt_of_le_of_lt hrec.2.1 hpop.2.1, List.cons_ne_nil x _, ?_, ?_,
      hrec.2.2.2.2⟩
    · exact (hrec.2.2.1.cons x).trans hpop.2.2.1
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact hrec.2.2.2.1 e he

end ContainerHeap

/-! ### Descending Cardinality Sort and Hidden Array-Container Invariant (`main.tex:468,478`) -/

/-- Insert `e` into a list sorted by descending container cardinality. -/
def insertDescCard (e : ContainerEntry) : List ContainerEntry → List ContainerEntry
  | [] => [e]
  | x :: xs =>
    if x.container.card ≤ e.container.card then e :: x :: xs
    else x :: insertDescCard e xs

/-- Sort a same-key container group `Q` by descending cardinality so `Q₁` has maximal
cardinality (`main.tex:468`). -/
def sortDescCard : List ContainerEntry → List ContainerEntry
  | [] => []
  | e :: es => insertDescCard e (sortDescCard es)

private theorem insertDescCard_perm (e : ContainerEntry) (l : List ContainerEntry) :
    (insertDescCard e l).Perm (e :: l) := by
  induction l with
  | nil => simp [insertDescCard]
  | cons x xs ih =>
    unfold insertDescCard
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons x).trans (List.Perm.swap e x xs)

private theorem insertDescCard_pairwise (e : ContainerEntry) {l : List ContainerEntry}
    (hp : l.Pairwise fun a b ↦ b.container.card ≤ a.container.card) :
    (insertDescCard e l).Pairwise fun a b ↦ b.container.card ≤ a.container.card := by
  induction l with
  | nil => simp [insertDescCard]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    unfold insertDescCard
    split_ifs with hle
    · rw [List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, List.pairwise_cons.mpr hp⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hle
      · exact le_trans (hp.1 y hy) hle
    · rw [List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, ih hp.2⟩
      rw [(insertDescCard_perm e xs).mem_iff, List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · exact hp.1 y hy

/-- `sortDescCard Q` is a permutation of `Q`. -/
theorem sortDescCard_perm (Q : List ContainerEntry) : (sortDescCard Q).Perm Q := by
  induction Q with
  | nil => simp [sortDescCard]
  | cons e es ih =>
    unfold sortDescCard
    exact (insertDescCard_perm e _).trans (ih.cons e)

/-- `sortDescCard Q` is sorted in descending order of `container.card` (`main.tex:468`). -/
theorem sortDescCard_pairwise (Q : List ContainerEntry) :
    (sortDescCard Q).Pairwise fun a b ↦ b.container.card ≤ a.container.card := by
  induction Q with
  | nil => simp [sortDescCard]
  | cons e es ih =>
    unfold sortDescCard
    exact insertDescCard_pairwise e ih

/-- Algorithm 4 Descending-Cardinality Array Invariant (`main.tex:468,477-478`): if the
maximum-cardinality container `q₁` in a descending-cardinality list `q₁ :: qs` of well-formed
containers is an array container, then **every** subsequent container in `qs` is also an array
container. This justifies line 478 of Algorithm 4 assuming `Q_i` is an array container whenever
`A` is still an array container. -/
theorem descending_card_array_invariant {q₁ : ContainerEntry} {qs : List ContainerEntry}
    (hdesc : (q₁ :: qs).Pairwise fun a b ↦ b.container.card ≤ a.container.card)
    (hwf : ∀ e ∈ q₁ :: qs, e.container.WellFormed)
    (harr : q₁.container.isArray = true) :
    ∀ e ∈ qs, e.container.isArray = true := by
  rw [List.pairwise_cons] at hdesc
  have hle1 : q₁.container.card ≤ roaringThreshold :=
    (Container.WellFormed.isArray_iff_card_le (hwf q₁ (List.mem_cons_self ..))).mp harr
  intro e he
  have hle_e : e.container.card ≤ roaringThreshold := le_trans (hdesc.1 e he) hle1
  exact (Container.WellFormed.isArray_iff_card_le (hwf e (List.mem_cons_of_mem _ he))).mpr hle_e

/-! ### Lazy Bitmap Accumulation and Algorithm 4 (`algo:horizontalor`, `main.tex:473-488`) -/

/-- Intermediate accumulator for Algorithm 4 (`main.tex:473-484`): either a sorted array
container or a bitmap whose 1024 words are updated without recomputing cardinality until the end
of the key group. -/
inductive LazyContainer where
  /-- Array container phase (`≤ 4096` elements). -/
  | array (a : ArrayContainer)
  /-- Lazy bitmap phase (`> 4096` elements) storing only the 1024 64-bit words. -/
  | lazyBitmap (words : Fin 1024 → BitVec 64)

/-- Semantic set represented by a `LazyContainer`. -/
def LazyContainer.toFinset : LazyContainer → Finset (Fin (2 ^ 16))
  | .array a => a.toFinset
  | .lazyBitmap words => (BitmapContainer.mk words 0).toFinset

/-- Invariant maintained by the Algorithm 4 accumulator `A`: either a well-formed array container
or a lazy bitmap whose represented set has strictly more than 4096 elements. -/
def LazyContainer.Valid : LazyContainer → Prop
  | .array a => a.WellFormed
  | .lazyBitmap words => roaringThreshold < (BitmapContainer.mk words 0).toFinset.card

/-- Set bit `v` in a raw 1024-word bitmap array without touching any cardinality counter. -/
def setWordBit (words : Fin 1024 → BitVec 64) (v : Fin (2 ^ 16)) : Fin 1024 → BitVec 64 :=
  Function.update words (wordIdx v) (words (wordIdx v) ||| (1#64 <<< (bitIdx v).val))

/-- Lazy bitwise OR of a raw 1024-word bitmap with any container `c` without recomputing
cardinality (`main.tex:476`). -/
def lazyBitmapOr (words : Fin 1024 → BitVec 64) : Container → Fin 1024 → BitVec 64
  | .bitmap b => fun i ↦ words i ||| b.words i
  | .array a => a.elems.toList.foldl setWordBit words

/-- Initialize the Algorithm 4 accumulator `A` by cloning `Q₁` (`main.tex:473`). -/
def initLazy : Container → LazyContainer
  | .array a => .array a
  | .bitmap b => .lazyBitmap b.words

/-- Single inner-loop step (`main.tex:475-482`) merging container `c` into accumulator `A`. -/
def lazyMergeStep (acc : LazyContainer) (c : Container) : LazyContainer :=
  match acc with
  | .lazyBitmap words => .lazyBitmap (lazyBitmapOr words c)
  | .array a =>
    match c with
    | .array a' =>
      match arrayArrayOr a a' with
      | .array res => .array res
      | .bitmap res => .lazyBitmap res.words
    | .bitmap b =>
      .lazyBitmap (lazyBitmapOr b.words (.array a))

/-- Finalize accumulator `A` (`main.tex:484`): if `A` is a bitmap container, compute its actual
cardinality once via `∑ i, bitCount (words i)`. -/
def finalizeLazy : LazyContainer → Container
  | .array a => .array a
  | .lazyBitmap words => .bitmap ⟨words, ∑ i : Fin 1024, bitCount (words i)⟩

/-- Merge a non-empty same-key container group `Q` following lines 468–485 of Algorithm 4. -/
def mergeKeyGroup (Q : List ContainerEntry) : Option Container :=
  match sortDescCard Q with
  | [] => none
  | q₁ :: qs =>
    let init := initLazy q₁.container
    let finalAcc := qs.foldl (fun acc e ↦ lazyMergeStep acc e.container) init
    some (finalizeLazy finalAcc)

private theorem setWordBit_toFinset (words : Fin 1024 → BitVec 64) (v : Fin (2 ^ 16)) :
    (BitmapContainer.mk (setWordBit words v) 0).toFinset =
      Insert.insert v (BitmapContainer.mk words 0).toFinset := by
  have h1 : (BitmapContainer.mk (setWordBit words v) 0).toFinset =
      ((BitmapContainer.mk words 0).setBit v).toFinset := by
    ext u
    rw [BitmapContainer.mem_toFinset_iff, BitmapContainer.mem_toFinset_iff,
      BitmapContainer.testBit_setBit, BitmapContainer.testBit_eq, BitmapContainer.testBit_eq]
    unfold setWordBit
    dsimp only
    by_cases hi : wordIdx u = wordIdx v
    · rw [hi, Function.update_self, BitVec.getLsbD_or]
      by_cases huv : u = v
      · subst huv
        have h1 : (1#64 <<< (bitIdx u).val).getLsbD (bitIdx u).val = true := by
          simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Nat.sub_self,
            lt_self_iff_false, decide_false, Bool.not_false, Bool.and_true,
            (bitIdx u).isLt, Nat.zero_lt_succ, decide_true]
        rw [h1, Bool.or_true]
        simp
      · have hbi : (bitIdx u).val ≠ (bitIdx v).val := by
          intro hval
          apply huv
          rw [← wordBitVal_wordIdx_bitIdx u, ← wordBitVal_wordIdx_bitIdx v, hi, Fin.ext hval]
        have h0 : (1#64 <<< (bitIdx v).val).getLsbD (bitIdx u).val = false := by
          rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
          by_cases hlt : (bitIdx u).val < (bitIdx v).val
          · simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
          · have hsub : (bitIdx u).val - (bitIdx v).val ≠ 0 := by omega
            simp only [hsub, decide_false, Bool.and_false]
        rw [h0, Bool.or_false]
        simp [huv]
    · rw [Function.update_of_ne hi]
      have huv : u ≠ v := fun h ↦ hi (congrArg wordIdx h)
      simp [huv]
  rw [h1, BitmapContainer.toFinset_setBit]

private theorem foldl_setWordBit_toFinset (l : List (Fin (2 ^ 16)))
    (words : Fin 1024 → BitVec 64) :
    (BitmapContainer.mk (l.foldl setWordBit words) 0).toFinset =
      (BitmapContainer.mk words 0).toFinset ∪ l.toFinset := by
  induction l generalizing words with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.toFinset_cons]
    rw [ih, setWordBit_toFinset]
    ext v
    simp

private theorem lazyBitmapOr_toFinset (words : Fin 1024 → BitVec 64) (c : Container) :
    (BitmapContainer.mk (lazyBitmapOr words c) 0).toFinset =
      (BitmapContainer.mk words 0).toFinset ∪ c.toFinset := by
  cases c with
  | bitmap b =>
    ext v
    simp only [BitmapContainer.mem_toFinset_iff, Finset.mem_union, Container.toFinset_bitmap,
      BitmapContainer.testBit_eq, lazyBitmapOr, BitVec.getLsbD_or, Bool.or_eq_true]
  | array a =>
    unfold lazyBitmapOr
    rw [foldl_setWordBit_toFinset, Container.toFinset_array]
    ext v
    rw [Finset.mem_union, Finset.mem_union, List.mem_toFinset, ArrayContainer.mem_toFinset_iff]

private theorem initLazy_toFinset (c : Container) : (initLazy c).toFinset = c.toFinset := by
  cases c with
  | array a =>
    rw [initLazy, LazyContainer.toFinset, Container.toFinset_array]
  | bitmap b =>
    ext v
    rw [initLazy, LazyContainer.toFinset, Container.toFinset_bitmap,
      BitmapContainer.mem_toFinset_iff, BitmapContainer.mem_toFinset_iff,
      BitmapContainer.testBit_eq, BitmapContainer.testBit_eq]

private theorem initLazy_valid {c : Container} (h : c.WellFormed) : (initLazy c).Valid := by
  cases c with
  | array a =>
    rw [Container.wellFormed_array_iff] at h
    exact h
  | bitmap b =>
    rw [Container.wellFormed_bitmap_iff, BitmapContainer.wellFormed_iff] at h
    have hcard := BitmapContainer.card_eq_card_toFinset h.1
    have hfin : (BitmapContainer.mk b.words 0).toFinset = b.toFinset := by
      ext v
      rw [BitmapContainer.mem_toFinset_iff, BitmapContainer.mem_toFinset_iff,
        BitmapContainer.testBit_eq, BitmapContainer.testBit_eq]
    dsimp only [initLazy, LazyContainer.Valid]
    rw [hfin, ← hcard]
    exact h.2

private theorem lazyMergeStep_toFinset (acc : LazyContainer) (c : Container) :
    (lazyMergeStep acc c).toFinset = acc.toFinset ∪ c.toFinset := by
  cases acc with
  | lazyBitmap words =>
    dsimp only [lazyMergeStep, LazyContainer.toFinset]
    exact lazyBitmapOr_toFinset words c
  | array a =>
    cases c with
    | array a' =>
      dsimp only [lazyMergeStep, LazyContainer.toFinset]
      have hfin := arrayArrayOr_toFinset a a'
      cases hres : arrayArrayOr a a' with
      | array r =>
        rw [hres, Container.toFinset_array] at hfin
        dsimp only [LazyContainer.toFinset]
        rw [Container.toFinset_array]
        exact hfin
      | bitmap r =>
        rw [hres, Container.toFinset_bitmap] at hfin
        have heq : (BitmapContainer.mk r.words 0).toFinset = r.toFinset := by
          ext v
          rw [BitmapContainer.mem_toFinset_iff, BitmapContainer.mem_toFinset_iff,
            BitmapContainer.testBit_eq, BitmapContainer.testBit_eq]
        dsimp only [LazyContainer.toFinset]
        rw [heq, Container.toFinset_array]
        exact hfin
    | bitmap b =>
      dsimp only [lazyMergeStep, LazyContainer.toFinset]
      have h := lazyBitmapOr_toFinset b.words (.array a)
      have hb : (BitmapContainer.mk b.words 0).toFinset = b.toFinset := by
        ext v
        rw [BitmapContainer.mem_toFinset_iff, BitmapContainer.mem_toFinset_iff,
          BitmapContainer.testBit_eq, BitmapContainer.testBit_eq]
      rw [h, hb, Container.toFinset_array, Container.toFinset_bitmap, Finset.union_comm]

private theorem lazyMergeStep_valid {acc : LazyContainer} {c : Container}
    (ha : acc.Valid) (hc : c.WellFormed) : (lazyMergeStep acc c).Valid := by
  cases acc with
  | lazyBitmap words =>
    dsimp only [lazyMergeStep, LazyContainer.Valid] at ha ⊢
    rw [lazyBitmapOr_toFinset]
    exact lt_of_lt_of_le ha (Finset.card_le_card Finset.subset_union_left)
  | array a =>
    cases c with
    | array a' =>
      rw [Container.wellFormed_array_iff] at hc
      have hwf := arrayArrayOr_wellFormed ha hc
      dsimp only [lazyMergeStep]
      cases hres : arrayArrayOr a a' with
      | array r =>
        rw [hres, Container.wellFormed_array_iff] at hwf
        dsimp only [LazyContainer.Valid]
        exact hwf
      | bitmap r =>
        rw [hres, Container.wellFormed_bitmap_iff, BitmapContainer.wellFormed_iff] at hwf
        have hfin : (BitmapContainer.mk r.words 0).toFinset = r.toFinset := by
          ext v
          rw [BitmapContainer.mem_toFinset_iff, BitmapContainer.mem_toFinset_iff,
            BitmapContainer.testBit_eq, BitmapContainer.testBit_eq]
        dsimp only [LazyContainer.Valid]
        rw [hfin, ← BitmapContainer.card_eq_card_toFinset hwf.1]
        exact hwf.2
    | bitmap b =>
      rw [Container.wellFormed_bitmap_iff, BitmapContainer.wellFormed_iff] at hc
      dsimp only [lazyMergeStep, LazyContainer.Valid]
      rw [lazyBitmapOr_toFinset]
      have hb : (BitmapContainer.mk b.words 0).toFinset = b.toFinset := by
        ext v
        rw [BitmapContainer.mem_toFinset_iff, BitmapContainer.mem_toFinset_iff,
          BitmapContainer.testBit_eq, BitmapContainer.testBit_eq]
      rw [hb]
      have hlt : roaringThreshold < b.toFinset.card := by
        rw [← BitmapContainer.card_eq_card_toFinset hc.1]; exact hc.2
      exact lt_of_lt_of_le hlt (Finset.card_le_card Finset.subset_union_left)

private theorem finalizeLazy_toFinset (acc : LazyContainer) :
    (finalizeLazy acc).toFinset = acc.toFinset := by
  cases acc with
  | array a =>
    rw [finalizeLazy, Container.toFinset_array, LazyContainer.toFinset]
  | lazyBitmap words =>
    ext v
    rw [finalizeLazy, Container.toFinset_bitmap, LazyContainer.toFinset,
      BitmapContainer.mem_toFinset_iff, BitmapContainer.mem_toFinset_iff,
      BitmapContainer.testBit_eq, BitmapContainer.testBit_eq]

private theorem finalizeLazy_wellFormed {acc : LazyContainer} (h : acc.Valid) :
    (finalizeLazy acc).WellFormed := by
  cases acc with
  | array a =>
    rw [finalizeLazy, Container.wellFormed_array_iff]
    exact h
  | lazyBitmap words =>
    rw [finalizeLazy, Container.wellFormed_bitmap_iff, BitmapContainer.wellFormed_iff]
    have hcc : (BitmapContainer.mk words (∑ i : Fin 1024, bitCount (words i))).CardConsistent := by
      rw [BitmapContainer.cardConsistent_iff, BitmapContainer.trueCard_eq_sum]
    refine ⟨hcc, ?_⟩
    rw [BitmapContainer.card_eq_card_toFinset hcc]
    have hfin : (BitmapContainer.mk words (∑ i : Fin 1024, bitCount (words i))).toFinset =
        (BitmapContainer.mk words 0).toFinset := by
      ext v
      rw [BitmapContainer.mem_toFinset_iff, BitmapContainer.mem_toFinset_iff,
        BitmapContainer.testBit_eq, BitmapContainer.testBit_eq]
    rw [hfin]
    exact h

private theorem mergeKeyGroup_spec {Q : List ContainerEntry} (hne : Q ≠ [])
    (hwf : ∀ e ∈ Q, e.container.WellFormed) :
    ∃ c, mergeKeyGroup Q = some c ∧ c.WellFormed ∧
      ∀ v, v ∈ c.toFinset ↔ ∃ e ∈ Q, v ∈ e.container.toFinset := by
  have hperm := sortDescCard_perm Q
  unfold mergeKeyGroup
  cases hs : sortDescCard Q with
  | nil =>
    rw [hs] at hperm
    exact absurd (List.Perm.eq_nil hperm.symm) hne
  | cons q₁ qs =>
    rw [hs] at hperm
    have hwf_s : ∀ e ∈ q₁ :: qs, e.container.WellFormed :=
      fun e he ↦ hwf e (hperm.mem_iff.mp he)
    have hfold : ∀ (l : List ContainerEntry) (acc : LazyContainer),
        acc.Valid → (∀ e ∈ l, e.container.WellFormed) →
        (l.foldl (fun a e ↦ lazyMergeStep a e.container) acc).Valid ∧
          ∀ v, v ∈ (l.foldl (fun a e ↦ lazyMergeStep a e.container) acc).toFinset ↔
            v ∈ acc.toFinset ∨ ∃ e ∈ l, v ∈ e.container.toFinset := by
      intro l
      induction l with
      | nil =>
        intro acc ha _
        exact ⟨ha, fun v ↦ by simp⟩
      | cons e rest ih =>
        intro acc ha hl
        have hstep_v := lazyMergeStep_valid ha (hl e (List.mem_cons_self ..))
        have hrec := ih _ hstep_v (fun e' he' ↦ hl e' (List.mem_cons_of_mem _ he'))
        refine ⟨hrec.1, fun v ↦ ?_⟩
        rw [List.foldl_cons, hrec.2 v, lazyMergeStep_toFinset, Finset.mem_union]
        simp only [List.mem_cons, exists_eq_or_imp]
        tauto
    have hinit_v : (initLazy q₁.container).Valid :=
      initLazy_valid (hwf_s q₁ (List.mem_cons_self ..))
    have hres := hfold qs (initLazy q₁.container) hinit_v
      (fun e he ↦ hwf_s e (List.mem_cons_of_mem _ he))
    refine ⟨finalizeLazy (qs.foldl (fun a e ↦ lazyMergeStep a e.container) (initLazy q₁.container)),
      rfl, finalizeLazy_wellFormed hres.1, fun v ↦ ?_⟩
    rw [finalizeLazy_toFinset, hres.2 v, initLazy_toFinset]
    constructor
    · rintro (hv | ⟨e, he, hv⟩)
      · exact ⟨q₁, hperm.mem_iff.mp (List.mem_cons_self ..), hv⟩
      · exact ⟨e, hperm.mem_iff.mp (List.mem_cons_of_mem _ he), hv⟩
    · rintro ⟨e, he, hv⟩
      rcases List.mem_cons.mp (hperm.mem_iff.mpr he) with rfl | he'
      · exact Or.inl hv
      · exact Or.inr ⟨e, he', hv⟩

/-- Outer while-loop of Algorithm 4 (`main.tex:463-486`): repeatedly extract the minimum-key
group from the min-heap, merge it lazily, and emit `(key, container)`. -/
def horizontalOrLoop (h : ContainerHeap) : List ContainerEntry :=
  match _hm : h.extractMinGroup with
  | none => []
  | some (k, Q, h') =>
    match mergeKeyGroup Q with
    | none => horizontalOrLoop h'
    | some c => ⟨k, c⟩ :: horizontalOrLoop h'
termination_by h.size
decreasing_by
  all_goals exact ContainerHeap.size_extractMinGroup_lt _hm

/-- Algorithm 4 (`algo:horizontalor`, `main.tex:449-489`): optimized multi-way union of a
collection `R` of Roaring bitmaps using a key-ordered min-heap, descending-cardinality sort,
lazy bitmap OR accumulation, and single final cardinality computation. -/
def horizontalOr (R : List RoaringBitmap) : RoaringBitmap :=
  ⟨(horizontalOrLoop (ContainerHeap.buildHeap R)).toArray⟩

private theorem horizontalOrLoop_spec (h : ContainerHeap) (hi : h.HeapInv)
    (hwf : ∀ e ∈ h.toList, e.container.WellFormed) :
    ((horizontalOrLoop h).map ContainerEntry.key).Pairwise (· < ·) ∧
      (∀ e ∈ horizontalOrLoop h, e.container.WellFormed) ∧
      (∀ k, k ∈ (horizontalOrLoop h).map ContainerEntry.key →
        ∃ e ∈ h.toList, e.key = k) ∧
      (∀ x : Fin (2 ^ 32),
        (∃ e ∈ horizontalOrLoop h, high16 x = e.key ∧ low16 x ∈ e.container.toFinset) ↔
          ∃ e ∈ h.toList, high16 x = e.key ∧ low16 x ∈ e.container.toFinset) := by
  induction hn : h.size using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    have hspec := ContainerHeap.extractMinGroup_spec hi
    rw [horizontalOrLoop]
    cases hmg : h.extractMinGroup with
    | none =>
      dsimp only
      rw [hmg] at hspec
      simp [hspec]
    | some triple =>
      rcases triple with ⟨k, Q, h'⟩
      dsimp only
      rw [hmg] at hspec
      rcases hspec with ⟨hi', hsz', hQne, hperm, hQkeys, hh'gt⟩
      have hQwf : ∀ e ∈ Q, e.container.WellFormed :=
        fun e he ↦ hwf e (hperm.mem_iff.mp (List.mem_append_left _ he))
      have hh'wf : ∀ e ∈ h'.toList, e.container.WellFormed :=
        fun e he ↦ hwf e (hperm.mem_iff.mp (List.mem_append_right _ he))
      obtain ⟨c, hmc, hcwf, hcmem⟩ := mergeKeyGroup_spec hQne hQwf
      rw [hmc]
      dsimp only
      have hrec := ih h'.size (by omega) h' hi' hh'wf rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun k' hk' ↦ ?_, hrec.1⟩
        obtain ⟨e, he, rfl⟩ := hrec.2.2.1 k' hk'
        exact hh'gt e he
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hcwf
        · exact hrec.2.1 e he
      · intro k' hk'
        rw [List.map_cons, List.mem_cons] at hk'
        rcases hk' with rfl | hk'
        · rcases List.exists_mem_of_ne_nil Q hQne with ⟨e, he⟩
          exact ⟨e, hperm.mem_iff.mp (List.mem_append_left _ he), hQkeys e he⟩
        · obtain ⟨e, he, rfl⟩ := hrec.2.2.1 k' hk'
          exact ⟨e, hperm.mem_iff.mp (List.mem_append_right _ he), rfl⟩
      · intro x
        constructor
        · rintro ⟨e, he, hhi, hlo⟩
          rcases List.mem_cons.mp he with rfl | he
          · obtain ⟨e₀, he₀, hlo₀⟩ := (hcmem (low16 x)).mp hlo
            exact ⟨e₀, hperm.mem_iff.mp (List.mem_append_left _ he₀),
              hhi.trans (hQkeys e₀ he₀).symm, hlo₀⟩
          · obtain ⟨e₀, he₀, hhi₀, hlo₀⟩ := (hrec.2.2.2 x).mp ⟨e, he, hhi, hlo⟩
            exact ⟨e₀, hperm.mem_iff.mp (List.mem_append_right _ he₀), hhi₀, hlo₀⟩
        · rintro ⟨e, he, hhi, hlo⟩
          rw [← hperm.mem_iff, List.mem_append] at he
          rcases he with heQ | heH'
          · refine ⟨⟨k, c⟩, List.mem_cons_self .., hhi.trans (hQkeys e heQ), ?_⟩
            exact (hcmem (low16 x)).mpr ⟨e, heQ, hlo⟩
          · obtain ⟨e₀, he₀, hhi₀, hlo₀⟩ := (hrec.2.2.2 x).mpr ⟨e, heH', hhi, hlo⟩
            exact ⟨e₀, List.mem_cons_of_mem _ he₀, hhi₀, hlo₀⟩

/-- Algorithm 4 Invariant Preservation (`algo:horizontalor`, `main.tex:449-489`): if every input
Roaring bitmap in `R` is well-formed, then `horizontalOr R` is well-formed. -/
theorem horizontalOr_wellFormed {R : List RoaringBitmap}
    (hR : ∀ B ∈ R, B.WellFormed) : (horizontalOr R).WellFormed := by
  have hb := ContainerHeap.buildHeap_spec R
  have hwf : ∀ e ∈ (ContainerHeap.buildHeap R).toList, e.container.WellFormed := by
    intro e he
    rw [hb.2.mem_iff, List.mem_flatMap] at he
    rcases he with ⟨B, hB, heB⟩
    exact (RoaringBitmap.wellFormed_iff.mp (hR B hB)).2 e heB
  have hloop := horizontalOrLoop_spec _ hb.1 hwf
  rw [RoaringBitmap.wellFormed_iff]
  exact ⟨hloop.1, hloop.2.1⟩

/-- Algorithm 4 Membership Correctness (`algo:horizontalor`, `main.tex:455`): an integer `x`
belongs to `(horizontalOr R).toFinset` iff it belongs to `B.toFinset` for some `B ∈ R`. -/
theorem mem_horizontalOr_iff {R : List RoaringBitmap}
    (hR : ∀ B ∈ R, B.WellFormed) (x : Fin (2 ^ 32)) :
    x ∈ (horizontalOr R).toFinset ↔ ∃ B ∈ R, x ∈ B.toFinset := by
  have hb := ContainerHeap.buildHeap_spec R
  have hwf : ∀ e ∈ (ContainerHeap.buildHeap R).toList, e.container.WellFormed := by
    intro e he
    rw [hb.2.mem_iff, List.mem_flatMap] at he
    rcases he with ⟨B, hB, heB⟩
    exact (RoaringBitmap.wellFormed_iff.mp (hR B hB)).2 e heB
  have hloop := horizontalOrLoop_spec _ hb.1 hwf
  rw [RoaringBitmap.mem_toFinset_iff]
  unfold horizontalOr
  dsimp only
  change (∃ e ∈ horizontalOrLoop _, high16 x = e.key ∧ low16 x ∈ e.container.toFinset) ↔ _
  rw [hloop.2.2.2 x]
  constructor
  · rintro ⟨e, he, hhi, hlo⟩
    rw [hb.2.mem_iff, List.mem_flatMap] at he
    rcases he with ⟨B, hB, heB⟩
    exact ⟨B, hB, RoaringBitmap.mem_toFinset_iff.mpr ⟨e, heB, hhi, hlo⟩⟩
  · rintro ⟨B, hB, hxB⟩
    rcases RoaringBitmap.mem_toFinset_iff.mp hxB with ⟨e, heB, hhi, hlo⟩
    exact ⟨e, hb.2.mem_iff.mpr (List.mem_flatMap.mpr ⟨B, hB, heB⟩), hhi, hlo⟩

/-- Algorithm 4 Set-Union Correctness (`algo:horizontalor`, `main.tex:455`):
`(horizontalOr R).toFinset` equals the iterated union of `B.toFinset` over all `B ∈ R`. -/
theorem toFinset_horizontalOr {R : List RoaringBitmap}
    (hR : ∀ B ∈ R, B.WellFormed) :
    (horizontalOr R).toFinset = R.foldr (fun B acc ↦ B.toFinset ∪ acc) ∅ := by
  ext x
  rw [mem_horizontalOr_iff hR x]
  clear hR
  induction R with
  | nil => simp
  | cons B rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

end Papers.arxiv_1402_6407
