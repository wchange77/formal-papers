module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linus Baumgärtner, Adil Chhabra, Marcelo
   Fonseca Faraj, Christian Schulz, "BuffCut: Prioritized Buffered Streaming Graph
   Partitioning", arXiv:2602.21248, https://arxiv.org/abs/2602.21248. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.PriorityQueue.Spec
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style

/-!
# Algorithm 2: Bucket Priority Queue for BuffCut (arXiv:2602.21248)

This module formalizes the Bucket Priority Queue data structure and its operations from Algorithm 2
(`alg:bucket_pq_universal`, `main.tex:275-312`) and Section 3.2 (`main.tex:314-328`) of
*BuffCut: Prioritized Buffered Streaming Graph Partitioning* (`arXiv:2602.21248`).

## Main definitions

* `Papers.arxiv_2602_21248.BucketPQ`: state consisting of `buckets : Fin B → Array V`, location
  map `loc : V → Option (Fin B × ℕ)`, and top pointer `top : Fin B` (`main.tex:281-284`).
* `Papers.arxiv_2602_21248.BucketPQ.Valid`: representation invariant coupling `loc` to `buckets`
  and maintaining `top = max {b | buckets[b] ≠ ∅}` (or `0` when empty).
* `Papers.arxiv_2602_21248.BucketPQ.empty`, `insert`, `increaseKey`, `scanTop`, `extractMax`:
  exact computable implementations of Algorithm 2 (`main.tex:287-310`).
* `Papers.arxiv_2602_21248.BucketPQ.toIndexedMinPQ`: key-reversing refinement map into
  `Cslib.DataStructure.PriorityQueue.IndexedMinPQ.State`.

## Main results

* `Papers.arxiv_2602_21248.BucketPQ.valid_empty`, `valid_insert`, `valid_increaseKey`:
  invariant preservation, exact abstract key-map updates, and size laws for `empty`, `insert`,
  and `increaseKey` (requiring monotonicity `b ≤ b'`).
* `Papers.arxiv_2602_21248.BucketPQ.not_valid_increaseKey_of_decrease`: sharpness theorem
  showing that a key decrease (`b' < b`) on the unique top-bucket element violates `Valid`,
  justifying the monotonicity requirement in Section 3.2 (`main.tex:323`).
* `Papers.arxiv_2602_21248.BucketPQ.extractMax_spec`: functional correctness, maximum-bucket
  optimality, invariant preservation, and the worst-case `O(B)` scan bound (`steps ≤ top < B`,
  `main.tex:307, 327`).
* `Papers.arxiv_2602_21248.BucketPQ.extractMax_achieves_indexedMinPQ_minKey`: exact optimality
  bridge to `Cslib.DataStructure.PriorityQueue.IndexedMinPQ.findMin`.
-/

public section

namespace Papers.arxiv_2602_21248

/-! ### State, Abstract View, and Representation Invariant (Algorithm 2, `main.tex:281-284`) -/

/-- State of the Bucket Priority Queue with `B` buckets (`0 … B - 1`), location map `L[v] = (b, p)`,
and top pointer `ρ` (Algorithm 2, `main.tex:281-284`). -/
@[ext]
structure BucketPQ (V : Type*) (B : ℕ) where
  /-- Array of dynamic arrays `Buckets[0 … B - 1]`. -/
  buckets : Fin B → Array V
  /-- Location map `L[v] = some (b, p)` when `v` is stored at bucket `b`, index `p`. -/
  loc : V → Option (Fin B × ℕ)
  /-- Top pointer `ρ = max {b | Buckets[b] ≠ ∅}` (or `0` when the queue is empty). -/
  top : Fin B

namespace BucketPQ

variable {V : Type*} {B : ℕ}

/-- Abstract discretized key map `v ↦ some b` for vertices currently in the queue. -/
def keyOf (q : BucketPQ V B) (v : V) : Option (Fin B) :=
  (q.loc v).map Prod.fst

/-- Membership predicate `v ∈ Q`. -/
def mem (q : BucketPQ V B) (v : V) : Prop :=
  (q.loc v).isSome

instance instDecidableMem (q : BucketPQ V B) (v : V) : Decidable (q.mem v) :=
  inferInstanceAs (Decidable (q.loc v).isSome)

/-- Total number of buffered elements `|Q| = ∑_{b=0}^{B-1} |Buckets[b]|`. -/
def size (q : BucketPQ V B) : ℕ :=
  ∑ b : Fin B, (q.buckets b).size

/-- Representation invariant for Algorithm 2 (`main.tex:281-284`):
1. `loc v = some (b, p)` iff `p < |Buckets[b]|` and `Buckets[b][p] = v`.
2. Whenever the queue is nonempty, `Buckets[top]` is nonempty.
3. Every bucket strictly above `top` is empty.
4. When all buckets are empty, `top = 0`. -/
structure Valid (q : BucketPQ V B) : Prop where
  /-- Exact bidirectional coupling between `loc` and `buckets`. -/
  loc_iff_getElem :
    ∀ v b p, q.loc v = some (b, p) ↔ ∃ hp : p < (q.buckets b).size, (q.buckets b)[p] = v
  /-- If any bucket is nonempty, `Buckets[top]` is nonempty. -/
  top_nonempty_of_exists : (∃ b : Fin B, 0 < (q.buckets b).size) → 0 < (q.buckets q.top).size
  /-- Every bucket with index strictly above `top` is empty. -/
  top_max : ∀ b : Fin B, q.top < b → (q.buckets b).size = 0
  /-- When the queue is empty, the top pointer rests at `0`. -/
  top_zero_of_empty : (∀ b : Fin B, (q.buckets b).size = 0) → q.top.val = 0

/-- Elements stored across all buckets are globally unique (no duplicates within or across buckets).
-/
theorem Valid.unique_pos {q : BucketPQ V B} (hq : q.Valid) {b₁ b₂ : Fin B} {p₁ p₂ : ℕ}
    (h₁ : p₁ < (q.buckets b₁).size) (h₂ : p₂ < (q.buckets b₂).size)
    (heq : (q.buckets b₁)[p₁] = (q.buckets b₂)[p₂]) : b₁ = b₂ ∧ p₁ = p₂ := by
  have hl₁ : q.loc ((q.buckets b₁)[p₁]) = some (b₁, p₁) :=
    (hq.loc_iff_getElem _ b₁ p₁).mpr ⟨h₁, rfl⟩
  have hl₂ : q.loc ((q.buckets b₁)[p₁]) = some (b₂, p₂) := by
    rw [heq]
    exact (hq.loc_iff_getElem _ b₂ p₂).mpr ⟨h₂, rfl⟩
  have hp : (b₁, p₁) = (b₂, p₂) := Option.some.inj (hl₁.symm.trans hl₂)
  exact Prod.mk.inj hp

/-- The queue is empty (`size = 0`) iff every bucket is empty. -/
theorem size_eq_zero_iff (q : BucketPQ V B) :
    q.size = 0 ↔ ∀ b : Fin B, (q.buckets b).size = 0 := by
  unfold size
  rw [Finset.sum_eq_zero_iff (f := fun b ↦ (q.buckets b).size)]
  simp only [Finset.mem_univ, forall_const]

/-- The queue is nonempty (`0 < size`) iff some bucket is nonempty. -/
theorem size_pos_iff (q : BucketPQ V B) :
    0 < q.size ↔ ∃ b : Fin B, 0 < (q.buckets b).size := by
  rw [Nat.pos_iff_ne_zero, ne_eq, size_eq_zero_iff q]
  push Not
  simp only [Nat.pos_iff_ne_zero]

/-- In a valid queue, `0 < size` implies `Buckets[top]` is nonempty. -/
theorem Valid.top_nonempty {q : BucketPQ V B} (hq : q.Valid) (hsz : 0 < q.size) :
    0 < (q.buckets q.top).size :=
  hq.top_nonempty_of_exists ((size_pos_iff q).mp hsz)

/-- In a valid queue, every present element has bucket index at most `top`. -/
theorem Valid.keyOf_le_top {q : BucketPQ V B} (hq : q.Valid) {v : V} {b : Fin B}
    (hk : q.keyOf v = some b) : b ≤ q.top := by
  unfold keyOf at hk
  rcases Option.map_eq_some_iff.mp hk with ⟨⟨b', p⟩, hloc, rfl⟩
  obtain ⟨hp, _⟩ := (hq.loc_iff_getElem v b' p).mp hloc
  by_contra hlt
  have hgt : q.top < b' := lt_of_not_ge hlt
  have h0 := hq.top_max b' hgt
  omega

/-- The finite set of vertices currently buffered in `q` (for finite vertex types `V`). -/
def memSet [Fintype V] (q : BucketPQ V B) : Finset V :=
  Finset.univ.filter fun v ↦ q.mem v

@[simp]
theorem mem_memSet [Fintype V] {q : BucketPQ V B} {v : V} : v ∈ q.memSet ↔ q.mem v := by
  simp only [memSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `q.mem v` holds iff `q.keyOf v` is `some _`. -/
theorem mem_iff_keyOf_isSome (q : BucketPQ V B) (v : V) :
    q.mem v ↔ (q.keyOf v).isSome := by
  simp only [mem, keyOf, Option.isSome_map (x := q.loc v)]

/-- In a valid queue over a finite vertex type `V`, `|memSet| = size`. -/
theorem Valid.card_memSet_eq_size [Fintype V] {q : BucketPQ V B} (hq : q.Valid) :
    q.memSet.card = q.size := by
  classical
  let idxType := Σ b : Fin B, Fin (q.buckets b).size
  let f : idxType → V := fun x ↦ (q.buckets x.1)[x.2.val]'x.2.isLt
  have hmem : ∀ x : idxType, f x ∈ q.memSet := fun x ↦ by
    rw [mem_memSet]
    have hl : q.loc (f x) = some (x.1, x.2.val) :=
      (hq.loc_iff_getElem (f x) x.1 x.2.val).mpr ⟨x.2.isLt, rfl⟩
    simp only [mem, hl, Option.isSome_some]
  have hinj : ∀ (x₁ : idxType), x₁ ∈ Finset.univ → ∀ (x₂ : idxType), x₂ ∈ Finset.univ →
      f x₁ = f x₂ → x₁ = x₂ := fun x₁ _ x₂ _ heq ↦ by
    obtain ⟨hb, hp⟩ := hq.unique_pos x₁.2.isLt x₂.2.isLt heq
    cases x₁ with
    | mk b₁ p₁ =>
      cases x₂ with
      | mk b₂ p₂ =>
        subst hb
        congr 1
        exact Fin.ext hp
  have hsurj : ∀ v ∈ q.memSet, ∃ x ∈ (Finset.univ : Finset idxType), f x = v := fun v hv ↦ by
    rw [mem_memSet] at hv
    rcases Option.isSome_iff_exists.mp hv with ⟨⟨b, p⟩, hloc⟩
    obtain ⟨hp, hget⟩ := (hq.loc_iff_getElem v b p).mp hloc
    exact ⟨⟨b, ⟨p, hp⟩⟩, Finset.mem_univ _, hget⟩
  have hcard : Fintype.card idxType = q.memSet.card :=
    Finset.card_bij (fun x _ ↦ f x) (fun x _ ↦ hmem x) hinj
      (fun v hv ↦ by rcases hsurj v hv with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
  rw [← hcard, Fintype.card_sigma]
  simp only [Fintype.card_fin, size]

/-! ### Empty Queue and `Insert` (Algorithm 2, `main.tex:287-292`) -/

/-- The empty Bucket Priority Queue with `B > 0` buckets (`main.tex:202, 281-284`). -/
def empty (B : ℕ) (hB : 0 < B) : BucketPQ V B where
  buckets := fun _ ↦ #[]
  loc := fun _ ↦ none
  top := ⟨0, hB⟩

@[simp]
theorem size_empty (B : ℕ) (hB : 0 < B) : (empty (V := V) B hB).size = 0 := by
  simp only [size, empty, Array.size_empty, Finset.sum_const_zero]

@[simp]
theorem keyOf_empty (B : ℕ) (hB : 0 < B) (v : V) : (empty (V := V) B hB).keyOf v = none := by
  simp only [keyOf, empty, Option.map_none]

@[simp]
theorem not_mem_empty (B : ℕ) (hB : 0 < B) (v : V) : ¬ (empty (V := V) B hB).mem v := by
  simp only [mem, empty, Option.isSome_none, Bool.false_eq_true, not_false_eq_true]

/-- The empty Bucket Priority Queue satisfies the representation invariant `Valid`. -/
theorem valid_empty (B : ℕ) (hB : 0 < B) : (empty (V := V) B hB).Valid where
  loc_iff_getElem := fun v b p ↦ by
    simp only [empty, reduceCtorEq, Array.size_empty, Nat.not_lt_zero, IsEmpty.exists_iff]
  top_nonempty_of_exists := fun ⟨_, hb⟩ ↦ by
    simp only [empty, Array.size_empty, lt_self_iff_false] at hb
  top_max := fun _ _ ↦ by
    simp only [empty, Array.size_empty]
  top_zero_of_empty := fun _ ↦ rfl

/-- `Insert(v, b)` (Algorithm 2, `main.tex:287-292`): appends `v` to `Buckets[b]`, records
`L[v] ← (b, |Buckets[b]| - 1)`, and sets `ρ ← max(ρ, b)`. Runs in `O(1)` primitive operations. -/
def insert [DecidableEq V] (q : BucketPQ V B) (v : V) (b : Fin B) : BucketPQ V B where
  buckets := Function.update q.buckets b ((q.buckets b).push v)
  loc := Function.update q.loc v (some (b, (q.buckets b).size))
  top := max q.top b

@[simp]
theorem insert_buckets [DecidableEq V] (q : BucketPQ V B) (v : V) (b : Fin B) :
    (q.insert v b).buckets = Function.update q.buckets b ((q.buckets b).push v) := by
  unfold insert
  exact Eq.refl (Function.update q.buckets b ((q.buckets b).push v))

@[simp]
theorem insert_loc [DecidableEq V] (q : BucketPQ V B) (v : V) (b : Fin B) :
    (q.insert v b).loc = Function.update q.loc v (some (b, (q.buckets b).size)) := by
  unfold insert
  exact Eq.refl (Function.update q.loc v (some (b, (q.buckets b).size)))

@[simp]
theorem insert_top [DecidableEq V] (q : BucketPQ V B) (v : V) (b : Fin B) :
    (q.insert v b).top = max q.top b := by
  unfold insert
  exact Eq.refl (max q.top b)

/-- Helper: updating a single bucket changes `size` by the bucket-size delta. -/
private theorem sum_update_array_size (f : Fin B → Array V) (b : Fin B) (arr : Array V) :
    ∑ c : Fin B, (Function.update f b arr c).size + (f b).size =
      ∑ c : Fin B, (f c).size + arr.size := by
  have h1 := Finset.add_sum_erase Finset.univ (fun c : Fin B ↦ (Function.update f b arr c).size)
    (Finset.mem_univ b)
  have h2 := Finset.add_sum_erase Finset.univ (fun c : Fin B ↦ (f c).size) (Finset.mem_univ b)
  have hrest :
      ∑ c ∈ Finset.univ.erase b, (Function.update f b arr c).size =
        ∑ c ∈ Finset.univ.erase b, (f c).size := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
  rw [Function.update_self] at h1
  rw [← h1, hrest]
  omega

/-- `Insert` increases the queue size by `1`. -/
theorem size_insert [DecidableEq V] (q : BucketPQ V B) (v : V) (b : Fin B) :
    (q.insert v b).size = q.size + 1 := by
  unfold size
  simp only [insert_buckets]
  have h := sum_update_array_size q.buckets b ((q.buckets b).push v)
  simp only [Array.size_push] at h
  omega

/-- `Insert` updates the abstract key map at `v` to `some b` and leaves all other vertices
unchanged. -/
theorem keyOf_insert [DecidableEq V] (q : BucketPQ V B) (v : V) (b : Fin B) :
    (q.insert v b).keyOf = Function.update q.keyOf v (some b) := by
  funext u
  unfold keyOf
  rw [insert_loc]
  by_cases huv : u = v
  · subst huv
    simp only [Function.update_self, Option.map_some]
  · simp only [Function.update_of_ne huv]

/-- `Insert` preserves `Valid` whenever `v` is not already in the queue (`¬ q.mem v`). -/
theorem valid_insert [DecidableEq V] {q : BucketPQ V B} (hq : q.Valid) {v : V}
    (hv : ¬ q.mem v) (b : Fin B) : (q.insert v b).Valid := by
  have hv_none : q.loc v = none := Option.not_isSome_iff_eq_none.mp hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u c p
    simp only [insert_loc, insert_buckets]
    by_cases huv : u = v
    · subst huv
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨?_, ?_⟩
        · simp only [Function.update_self, Array.size_push]
          exact Nat.lt_succ_self _
        · simp only [Function.update_self, Array.getElem_push_eq]
      · rintro ⟨hp, hget⟩
        by_cases hcb : c = b
        · subst hcb
          simp only [Function.update_self, Array.size_push] at hp
          by_cases hlt : p < (q.buckets c).size
          · simp only [Function.update_self, Array.getElem_push_lt hlt] at hget
            have hloc := (hq.loc_iff_getElem u c p).mpr ⟨hlt, hget⟩
            rw [hv_none] at hloc
            exact absurd hloc (by simp only [reduceCtorEq, not_false_eq_true])
          · exact ⟨rfl, by omega⟩
        · simp only [Function.update_of_ne hcb] at hp hget
          have hloc := (hq.loc_iff_getElem u c p).mpr ⟨hp, hget⟩
          rw [hv_none] at hloc
          exact absurd hloc (by simp only [reduceCtorEq, not_false_eq_true])
    · rw [Function.update_of_ne huv, hq.loc_iff_getElem u c p]
      by_cases hcb : c = b
      · subst hcb
        simp only [Function.update_self, Array.size_push]
        constructor
        · rintro ⟨hp, hget⟩
          refine ⟨Nat.lt_succ_of_lt hp, ?_⟩
          rw [Array.getElem_push_lt hp]
          exact hget
        · rintro ⟨hp, hget⟩
          by_cases hlt : p < (q.buckets c).size
          · rw [Array.getElem_push_lt hlt] at hget
            exact ⟨hlt, hget⟩
          · have hpeq : p = (q.buckets c).size := by omega
            subst hpeq
            rw [Array.getElem_push_eq] at hget
            exact absurd hget.symm huv
      · simp only [Function.update_of_ne hcb]
  · intro _
    simp only [insert_buckets, insert_top]
    by_cases hle : q.top ≤ b
    · rw [max_eq_right hle, Function.update_self, Array.size_push]
      exact Nat.succ_pos _
    · have hgt : b < q.top := lt_of_not_ge hle
      rw [max_eq_left (le_of_lt hgt), Function.update_of_ne (ne_of_gt hgt)]
      by_cases hex : ∃ c : Fin B, 0 < (q.buckets c).size
      · exact hq.top_nonempty_of_exists hex
      · push Not at hex
        have htop0 : q.top.val = 0 := hq.top_zero_of_empty fun c ↦ Nat.eq_zero_of_le_zero (hex c)
        have hlt0 : b.val < 0 := htop0 ▸ Fin.lt_def.mp hgt
        exact absurd hlt0 (Nat.not_lt_zero _)
  · intro c hc
    simp only [insert_buckets, insert_top] at hc ⊢
    have hc1 : q.top < c := lt_of_le_of_lt (le_max_left _ _) hc
    have hc2 : b < c := lt_of_le_of_lt (le_max_right _ _) hc
    rw [Function.update_of_ne (ne_of_gt hc2)]
    exact hq.top_max c hc1
  · intro hall
    have h0 := hall b
    simp only [insert_buckets, Function.update_self, Array.size_push, Nat.add_eq_zero_iff,
      one_ne_zero, and_false] at h0

/-! ### `IncreaseKey` (Algorithm 2, `main.tex:294-302`) -/

/-- `IncreaseKey(v, b')` (Algorithm 2, `main.tex:294-302`): removes `v` from its current bucket `b`
via `O(1)` pop-and-swap (updating `L[x]` for the swapped element `x` if `p < |Buckets[b]|`), then
calls `Insert(v, b')`. Runs in `O(1)` primitive operations. -/
def increaseKey [DecidableEq V] (q : BucketPQ V B) (v : V) (b' : Fin B) : BucketPQ V B :=
  match q.loc v with
  | none => q
  | some (b, p) =>
    let arr := q.buckets b
    if hne : 0 < arr.size then
      let x := arr[arr.size - 1]'(Nat.sub_lt hne Nat.one_pos)
      let arrPop := arr.pop
      if hp : p < arrPop.size then
        let buckets1 := Function.update q.buckets b (arrPop.set p x hp)
        let loc1 := Function.update (Function.update q.loc v none) x (some (b, p))
        BucketPQ.insert ⟨buckets1, loc1, q.top⟩ v b'
      else
        let buckets1 := Function.update q.buckets b arrPop
        let loc1 := Function.update q.loc v none
        BucketPQ.insert ⟨buckets1, loc1, q.top⟩ v b'
    else
      q

/-- Helper: pop-and-swap removal of `v` from bucket `b` preserves `loc_iff_getElem` on the
remaining elements and removes `v` completely. -/
private theorem popSwap_spec [DecidableEq V] {q : BucketPQ V B} (hq : q.Valid) {v : V}
    {b : Fin B} {p : ℕ} (hloc : q.loc v = some (b, p)) :
    let arr := q.buckets b
    have hne : 0 < arr.size := by
      obtain ⟨hp, _⟩ := (hq.loc_iff_getElem v b p).mp hloc
      exact lt_of_le_of_lt (Nat.zero_le p) hp
    let x := arr[arr.size - 1]'(Nat.sub_lt hne Nat.one_pos)
    let arrPop := arr.pop
    let arr1 := if hp : p < arrPop.size then arrPop.set p x hp else arrPop
    let buckets1 := Function.update q.buckets b arr1
    let loc1 :=
      if p < arrPop.size then Function.update (Function.update q.loc v none) x (some (b, p))
      else Function.update q.loc v none
    arr1.size + 1 = arr.size ∧
      loc1 v = none ∧
      (∀ u ≠ v, (loc1 u).map Prod.fst = q.keyOf u) ∧
      (∀ u c j, loc1 u = some (c, j) ↔ ∃ hj : j < (buckets1 c).size, (buckets1 c)[j] = u) := by
  intro arr hne x arrPop arr1 buckets1 loc1
  obtain ⟨hp_lt, hv_get⟩ := (hq.loc_iff_getElem v b p).mp hloc
  have hpop_sz : arrPop.size = arr.size - 1 := Array.size_pop
  have harr1_sz : arr1.size + 1 = arr.size := by
    dsimp only [arr1]
    split_ifs with hp
    · rw [Array.size_set, hpop_sz]
      omega
    · rw [hpop_sz]
      omega
  have hx_loc : q.loc x = some (b, arr.size - 1) :=
    (hq.loc_iff_getElem x b (arr.size - 1)).mpr ⟨Nat.sub_lt hne Nat.one_pos, rfl⟩
  by_cases hp : p < arrPop.size
  · have hp_ne_last : p ≠ arr.size - 1 := by omega
    have hxv : x ≠ v := by
      intro heq
      have hloc_eq : some (b, arr.size - 1) = some (b, p) := by
        rw [← hx_loc, heq, hloc]
      exact hp_ne_last (Prod.mk.inj (Option.some.inj hloc_eq)).2.symm
    have hloc1_v : loc1 v = none := by
      simp only [loc1, hp, ↓reduceIte, Function.update_of_ne (Ne.symm hxv), Function.update_self]
    have hkey_ne : ∀ u ≠ v, (loc1 u).map Prod.fst = q.keyOf u := fun u huv ↦ by
      simp only [loc1, hp, ↓reduceIte]
      by_cases hux : u = x
      · subst hux
        simp only [Function.update_self, Option.map_some, keyOf, hx_loc]
      · simp only [Function.update_of_ne hux, Function.update_of_ne huv, keyOf]
    refine ⟨harr1_sz, hloc1_v, hkey_ne, ?_⟩
    intro u c j
    simp only [loc1, buckets1, arr1, hp, ↓reduceIte, ↓reduceDIte]
    by_cases hux : u = x
    · subst hux
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨by rw [Function.update_self, Array.size_set]; exact hp, ?_⟩
        simp only [Function.update_self, Array.getElem_set_self]
      · rintro ⟨hj, hget⟩
        by_cases hcb : c = b
        · subst hcb
          simp only [Function.update_self, Array.size_set] at hj
          by_cases hjp : j = p
          · exact ⟨rfl, hjp.symm⟩
          · simp only [Function.update_self] at hget
            rw [Array.getElem_set_ne (pj := hj) (h := Ne.symm hjp), Array.getElem_pop] at hget
            have hj_orig : j < arr.size := by
              dsimp only [arr] at hpop_sz ⊢
              omega
            have huniq := (hq.unique_pos hj_orig (Nat.sub_lt hne Nat.one_pos) hget).2
            dsimp only [arr] at hpop_sz
            omega
        · simp only [Function.update_of_ne hcb] at hj hget
          have huniq := (hq.unique_pos hj (Nat.sub_lt hne Nat.one_pos) hget).1
          exact absurd huniq hcb
    · by_cases huv : u = v
      · subst huv
        rw [Function.update_of_ne (Ne.symm hxv), Function.update_self]
        simp only [reduceCtorEq, false_iff, not_exists]
        intro hj hget
        by_cases hcb : c = b
        · subst hcb
          simp only [Function.update_self, Array.size_set] at hj
          by_cases hjp : j = p
          · subst hjp
            simp only [Function.update_self, Array.getElem_set_self] at hget
            exact hxv hget
          · simp only [Function.update_self] at hget
            rw [Array.getElem_set_ne (pj := hj) (h := Ne.symm hjp), Array.getElem_pop] at hget
            have hj_orig : j < arr.size := by
              dsimp only [arr] at hpop_sz ⊢
              omega
            have huniq := (hq.unique_pos hj_orig hp_lt (hget.trans hv_get.symm)).2
            exact hjp huniq
        · simp only [Function.update_of_ne hcb] at hj hget
          have huniq := (hq.unique_pos hj hp_lt (hget.trans hv_get.symm)).1
          exact hcb huniq
      · rw [Function.update_of_ne hux, Function.update_of_ne huv, hq.loc_iff_getElem u c j]
        by_cases hcb : c = b
        · subst hcb
          simp only [Function.update_self, Array.size_set]
          constructor
          · rintro ⟨hj, hget⟩
            have hjp : j ≠ p := by
              intro rfl
              exact huv (hget.symm.trans hv_get)
            have hj_last : j ≠ arr.size - 1 := by
              intro rfl
              exact hux hget.symm
            have hj_pop : j < arrPop.size := by
              dsimp only [arr] at hpop_sz hj_last
              omega
            refine ⟨hj_pop, ?_⟩
            rw [Array.getElem_set_ne (pj := hj_pop) (h := Ne.symm hjp), Array.getElem_pop]
            exact hget
          · rintro ⟨hj, hget⟩
            by_cases hjp : j = p
            · subst hjp
              rw [Array.getElem_set_self] at hget
              exact absurd hget.symm hux
            · rw [Array.getElem_set_ne (pj := hj) (h := Ne.symm hjp), Array.getElem_pop] at hget
              dsimp only [arr] at hpop_sz
              exact ⟨by omega, hget⟩
        · simp only [Function.update_of_ne hcb]
  · have hp_eq : p = arr.size - 1 := by
      dsimp only [arr] at hpop_sz ⊢
      omega
    have hloc1_v : loc1 v = none := by
      simp only [loc1, hp, ↓reduceIte, Function.update_self]
    have hkey_ne : ∀ u ≠ v, (loc1 u).map Prod.fst = q.keyOf u := fun u huv ↦ by
      simp only [loc1, hp, ↓reduceIte, Function.update_of_ne huv, keyOf]
    refine ⟨harr1_sz, hloc1_v, hkey_ne, ?_⟩
    intro u c j
    simp only [loc1, buckets1, arr1, hp, ↓reduceIte, ↓reduceDIte]
    by_cases huv : u = v
    · subst huv
      rw [Function.update_self]
      simp only [reduceCtorEq, false_iff, not_exists]
      intro hj hget
      by_cases hcb : c = b
      · subst hcb
        simp only [Function.update_self] at hj hget
        rw [Array.getElem_pop] at hget
        have hj_orig : j < arr.size := by omega
        have huniq := (hq.unique_pos hj_orig hp_lt (hget.trans hv_get.symm)).2
        dsimp only [arr] at hpop_sz
        omega
      · simp only [Function.update_of_ne hcb] at hj hget
        have huniq := (hq.unique_pos hj hp_lt (hget.trans hv_get.symm)).1
        exact hcb huniq
    · rw [Function.update_of_ne huv, hq.loc_iff_getElem u c j]
      by_cases hcb : c = b
      · subst hcb
        simp only [Function.update_self]
        constructor
        · rintro ⟨hj, hget⟩
          have hj_ne : j ≠ p := by
            intro rfl
            exact huv (hget.symm.trans hv_get)
          have hj_pop : j < arrPop.size := by
            dsimp only [arr] at hpop_sz hp_eq
            omega
          exact ⟨hj_pop, by rw [Array.getElem_pop]; exact hget⟩
        · rintro ⟨hj, hget⟩
          rw [Array.getElem_pop] at hget
          dsimp only [arr] at hpop_sz
          exact ⟨by omega, hget⟩
      · simp only [Function.update_of_ne hcb]

/-- `IncreaseKey` preserves `Valid`, updates `keyOf` at `v` to `some b'`, and preserves `size`,
provided `v` is currently in bucket `b` with `b ≤ b'` (monotonicity, `main.tex:323`). -/
theorem valid_increaseKey [DecidableEq V] {q : BucketPQ V B} (hq : q.Valid) {v : V}
    {b b' : Fin B} (hk : q.keyOf v = some b) (hmono : b ≤ b') :
    (q.increaseKey v b').Valid ∧
      (q.increaseKey v b').keyOf = Function.update q.keyOf v (some b') ∧
      (q.increaseKey v b').size = q.size := by
  unfold keyOf at hk
  rcases Option.map_eq_some_iff.mp hk with ⟨⟨b₀, p⟩, hloc, hb₀⟩
  dsimp only at hb₀
  subst hb₀
  obtain ⟨hp_lt, _⟩ := (hq.loc_iff_getElem v b₀ p).mp hloc
  have hne : 0 < (q.buckets b₀).size := lt_of_le_of_lt (Nat.zero_le p) hp_lt
  have hps := popSwap_spec hq hloc
  dsimp only at hps
  rcases hps with ⟨hsz1, hloc1_v, hkey1_ne, hloc1_iff⟩
  set arr := q.buckets b₀
  set x := arr[arr.size - 1]'(Nat.sub_lt hne Nat.one_pos)
  set arrPop := arr.pop
  set arr1 := if hp : p < arrPop.size then arrPop.set p x hp else arrPop
  set buckets1 := Function.update q.buckets b₀ arr1
  set loc1 :=
    if p < arrPop.size then Function.update (Function.update q.loc v none) x (some (b₀, p))
    else Function.update q.loc v none
  let q1 : BucketPQ V B := ⟨buckets1, loc1, q.top⟩
  have hinc_eq : q.increaseKey v b' = q1.insert v b' := by
    unfold increaseKey
    rw [hloc]
    dsimp only
    rw [dite_eq_left hne]
    by_cases hp : p < arrPop.size
    · simp only [hp, ↓reduceDIte, q1, buckets1, loc1, arr1, arrPop, x, arr, ↓reduceIte]
    · simp only [hp, ↓reduceDIte, q1, buckets1, loc1, arr1, arrPop, arr, ↓reduceIte]
  rw [hinc_eq]
  have hkey_eq : (q1.insert v b').keyOf = Function.update q.keyOf v (some b') := by
    rw [keyOf_insert]
    funext u
    by_cases huv : u = v
    · subst huv
      simp only [Function.update_self]
    · simp only [Function.update_of_ne huv]
      exact hkey1_ne u huv
  have hsz_eq : (q1.insert v b').size = q.size := by
    rw [size_insert]
    have h1 := sum_update_array_size q.buckets b₀ arr1
    change q1.size + (q.buckets b₀).size = q.size + arr1.size at h1
    omega
  refine ⟨?_, hkey_eq, hsz_eq⟩
  have hloc_final :
      ∀ u c j, (q1.insert v b').loc u = some (c, j) ↔
        ∃ hj : j < ((q1.insert v b').buckets c).size, ((q1.insert v b').buckets c)[j] = u := by
    intro u c j
    simp only [insert_loc, insert_buckets, q1]
    by_cases huv : u = v
    · subst huv
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨by simp only [Function.update_self, Array.size_push]; exact Nat.lt_succ_self _, ?_⟩
        simp only [Function.update_self, Array.getElem_push_eq]
      · rintro ⟨hj, hget⟩
        by_cases hcb : c = b'
        · subst hcb
          simp only [Function.update_self, Array.size_push] at hj
          by_cases hlt : j < (buckets1 c).size
          · simp only [Function.update_self, Array.getElem_push_lt hlt] at hget
            have hl := (hloc1_iff u c j).mpr ⟨hlt, hget⟩
            rw [hloc1_v] at hl
            exact absurd hl (by simp only [reduceCtorEq, not_false_eq_true])
          · exact ⟨rfl, by omega⟩
        · simp only [Function.update_of_ne hcb] at hj hget
          have hl := (hloc1_iff u c j).mpr ⟨hj, hget⟩
          rw [hloc1_v] at hl
          exact absurd hl (by simp only [reduceCtorEq, not_false_eq_true])
    · rw [Function.update_of_ne huv]
      rw [hloc1_iff u c j]
      by_cases hcb : c = b'
      · subst hcb
        simp only [Function.update_self, Array.size_push]
        constructor
        · rintro ⟨hj, hget⟩
          exact ⟨Nat.lt_succ_of_lt hj, by rw [Array.getElem_push_lt hj]; exact hget⟩
        · rintro ⟨hj, hget⟩
          by_cases hlt : j < (buckets1 c).size
          · rw [Array.getElem_push_lt hlt] at hget
            exact ⟨hlt, hget⟩
          · have hjeq : j = (buckets1 c).size := by omega
            subst hjeq
            rw [Array.getElem_push_eq] at hget
            exact absurd hget.symm huv
      · simp only [Function.update_of_ne hcb]
  refine ⟨hloc_final, ?_, ?_, ?_⟩
  · intro _
    simp only [insert_buckets, insert_top]
    by_cases hle : q.top ≤ b'
    · rw [max_eq_right hle, Function.update_self, Array.size_push]
      exact Nat.succ_pos _
    · have hgt : b' < q.top := lt_of_not_ge hle
      rw [max_eq_left (le_of_lt hgt), Function.update_of_ne (ne_of_gt hgt)]
      have hb0_ne : q.top ≠ b₀ := ne_of_gt (lt_of_le_of_lt hmono hgt)
      simp only [q1, buckets1, Function.update_of_ne hb0_ne]
      exact hq.top_nonempty_of_exists ⟨b₀, hne⟩
  · intro c hc
    simp only [insert_buckets, insert_top] at hc ⊢
    have hc1 : q.top < c := lt_of_le_of_lt (le_max_left _ _) hc
    have hc2 : b' < c := lt_of_le_of_lt (le_max_right _ _) hc
    have hc3 : b₀ < c := lt_of_le_of_lt hmono hc2
    rw [Function.update_of_ne (ne_of_gt hc2)]
    simp only [q1, buckets1, Function.update_of_ne (ne_of_gt hc3)]
    exact hq.top_max c hc1
  · intro hall
    have h0 := hall b'
    simp only [insert_buckets, Function.update_self, Array.size_push, Nat.add_eq_zero_iff,
      one_ne_zero, and_false] at h0

/-- Sharpness of monotonicity (`main.tex:323`): if a single buffered vertex `v` at bucket `b` has
its key strictly decreased to `b' < b` via `increaseKey`, the top pointer `ρ` stays at `b` while
`Buckets[b]` becomes empty, breaking the representation invariant `Valid`. -/
theorem not_valid_increaseKey_of_decrease [DecidableEq V] {B : ℕ} (hB : 0 < B) (v : V)
    {b b' : Fin B} (hdec : b' < b) :
    ¬ (((empty B hB).insert v b).increaseKey v b').Valid := by
  intro hval
  let q0 := (empty B hB).insert v b
  have h0le : (⟨0, hB⟩ : Fin B) ≤ b := Nat.zero_le b.val
  have htop_q0 : q0.top = b := by
    simp only [q0, insert_top, empty, max_eq_right h0le]
  have hloc_q0 : q0.loc v = some (b, 0) := by
    simp only [q0, insert, empty, Array.size_empty, Function.update_self]
  have hsz_q0 : (q0.buckets b).size = 1 := by
    simp only [q0, insert, empty, Function.update_self, Array.size_push, Array.size_empty]
  have hne_q0 : 0 < (q0.buckets b).size := by omega
  have hpop_q0 : (q0.buckets b).pop.size = 0 := by
    rw [Array.size_pop, hsz_q0]
  have hinc : (q0.increaseKey v b').top = b ∧
      ((q0.increaseKey v b').buckets b).size = 0 ∧
      0 < ((q0.increaseKey v b').buckets b').size := by
    unfold increaseKey
    rw [hloc_q0]
    dsimp only
    rw [dite_eq_left hne_q0]
    have hnotlt : ¬ (0 < (q0.buckets b).pop.size) := by omega
    rw [dite_eq_right hnotlt]
    refine ⟨?_, ?_, ?_⟩
    · simp only [insert_top, htop_q0, max_eq_left (le_of_lt hdec)]
    · simp only [insert_buckets, Function.update_of_ne (ne_of_gt hdec), Function.update_self,
        hpop_q0]
    · simp only [insert_buckets, Function.update_self, Array.size_push]
      exact Nat.succ_pos _
  have htop_pos := hval.top_nonempty_of_exists ⟨b', hinc.2.2⟩
  rw [hinc.1, hinc.2.1] at htop_pos
  exact lt_irrefl 0 htop_pos

/-! ### `ExtractMax` and Worst-Case `O(B)` Scan Bound (Algorithm 2, `main.tex:304-310, 327`) -/

/-- Downward scan loop `while ρ > 0 and Buckets[ρ] empty do ρ ← ρ - 1` (Algorithm 2,
`main.tex:306-308`), returning `(ρ', steps)` where `steps` is the exact number of loop iterations.
-/
def scanTop (buckets : Fin B → Array V) (r : Fin B) : Fin B × ℕ :=
  go r.val r.isLt 0
where
  /-- Tail-recursive scan from bucket index `k < B` accumulating iteration count `steps`. -/
  go (k : ℕ) (hk : k < B) (steps : ℕ) : Fin B × ℕ :=
    if (buckets ⟨k, hk⟩).size = 0 then
      match k with
      | 0 => (⟨0, hk⟩, steps)
      | k' + 1 => go k' (Nat.lt_of_succ_lt hk) (steps + 1)
    else
      (⟨k, hk⟩, steps)

/-- Specification of `scanTop.go`: exact step bound `steps' ≤ steps + k`, result bound, emptiness
above the returned pointer, and stopping condition. -/
private theorem scanTop_go_spec (buckets : Fin B → Array V) (k : ℕ) (hk : k < B) (steps : ℕ) :
    let res := scanTop.go buckets k hk steps
    res.2 ≤ steps + k ∧
      res.1.val ≤ k ∧
      (∀ c : Fin B, res.1 < c → c.val ≤ k → (buckets c).size = 0) ∧
      ((0 < (buckets res.1).size) ∨
        (res.1.val = 0 ∧ ∀ c : Fin B, c.val ≤ k → (buckets c).size = 0)) := by
  induction k generalizing steps with
  | zero =>
    unfold scanTop.go
    dsimp only
    split_ifs with h0
    · refine ⟨by omega, le_refl 0, fun c hc hle ↦ ?_, Or.inr ⟨rfl, fun c hle ↦ ?_⟩⟩
      · have hceq : c = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hle)
        exact hceq ▸ h0
      · have hceq : c = ⟨0, hk⟩ := Fin.ext (Nat.eq_zero_of_le_zero hle)
        exact hceq ▸ h0
    · refine ⟨by omega, le_refl 0, fun c hc hle ↦ ?_, Or.inl (Nat.pos_of_ne_zero h0)⟩
      have hlt : 0 < c.val := Fin.lt_def.mp hc
      omega
  | succ k' ih =>
    unfold scanTop.go
    dsimp only
    split_ifs with h0
    · have hih := ih (Nat.lt_of_succ_lt hk) (steps + 1)
      dsimp only at hih ⊢
      rcases hih with ⟨hsteps, hle, habove, hstop⟩
      refine ⟨by omega, by omega, fun c hc hcle ↦ ?_, ?_⟩
      · by_cases hce : c.val = k' + 1
        · have hceq : c = ⟨k' + 1, hk⟩ := Fin.ext hce
          exact hceq ▸ h0
        · exact habove c hc (by omega)
      · rcases hstop with hpos | ⟨hz, hall⟩
        · exact Or.inl hpos
        · refine Or.inr ⟨hz, fun c hcle ↦ ?_⟩
          by_cases hce : c.val = k' + 1
          · have hceq : c = ⟨k' + 1, hk⟩ := Fin.ext hce
            exact hceq ▸ h0
          · exact hall c (by omega)
    · refine ⟨by omega, le_refl _, fun c hc hcle ↦ ?_, Or.inl (Nat.pos_of_ne_zero h0)⟩
      have hlt : k' + 1 < c.val := Fin.lt_def.mp hc
      omega

/-- `ExtractMax() → (v, q', steps)` (Algorithm 2, `main.tex:304-310`): pops the top element `v`
from `Buckets[ρ]` in `O(1)` time, clears `L[v]`, and runs `scanTop` to restore `ρ`, returning
`none` if `Buckets[ρ]` is empty. -/
def extractMax [DecidableEq V] (q : BucketPQ V B) : Option (V × BucketPQ V B × ℕ) :=
  let arr := q.buckets q.top
  if hne : 0 < arr.size then
    let v := arr[arr.size - 1]'(Nat.sub_lt hne Nat.one_pos)
    let buckets' := Function.update q.buckets q.top arr.pop
    let loc' := Function.update q.loc v none
    let res := scanTop buckets' q.top
    some (v, ⟨buckets', loc', res.1⟩, res.2)
  else
    none

/-- In a valid queue, `extractMax` returns `none` iff the queue is empty (`size = 0`). -/
theorem extractMax_eq_none_iff [DecidableEq V] {q : BucketPQ V B} (hq : q.Valid) :
    q.extractMax = none ↔ q.size = 0 := by
  unfold extractMax
  dsimp only
  split_ifs with hne
  · simp only [false_iff]
    intro h0
    have := (size_eq_zero_iff q).mp h0 q.top
    omega
  · simp only [true_iff]
    by_contra hnz
    have hpos := hq.top_nonempty (Nat.pos_of_ne_zero hnz)
    exact hne hpos

/-- Complete specification of Algorithm 2 `ExtractMax` (`main.tex:304-310, 326-327`):
on any nonempty valid queue, `extractMax` returns `some (v, q', steps)` such that:
1. `q'.Valid` (representation invariant preserved),
2. `q.keyOf v = some q.top` and every element `u` in `q` has `key u ≤ q.top` (maximum priority),
3. `q'.keyOf = Function.update q.keyOf v none` (exact deletion of `v`),
4. `q'.size + 1 = q.size`,
5. `steps ≤ q.top.val` and `steps < B` (worst-case `O(B)` scan bound). -/
theorem extractMax_spec [DecidableEq V] {q : BucketPQ V B} (hq : q.Valid) (hsz : 0 < q.size) :
    ∃ v q' steps,
      q.extractMax = some (v, q', steps) ∧
      q'.Valid ∧
      q.keyOf v = some q.top ∧
      (∀ u b, q.keyOf u = some b → b ≤ q.top) ∧
      q'.keyOf = Function.update q.keyOf v none ∧
      q'.size + 1 = q.size ∧
      steps ≤ q.top.val ∧
      steps < B := by
  have hne : 0 < (q.buckets q.top).size := hq.top_nonempty hsz
  set arr := q.buckets q.top
  set v := arr[arr.size - 1]'(Nat.sub_lt hne Nat.one_pos)
  set buckets' := Function.update q.buckets q.top arr.pop
  set loc' := Function.update q.loc v none
  set res := scanTop buckets' q.top
  let q' : BucketPQ V B := ⟨buckets', loc', res.1⟩
  have hext : q.extractMax = some (v, q', res.2) := by
    unfold extractMax
    rw [dite_eq_left hne]
  have hv_loc : q.loc v = some (q.top, arr.size - 1) :=
    (hq.loc_iff_getElem v q.top (arr.size - 1)).mpr ⟨Nat.sub_lt hne Nat.one_pos, rfl⟩
  have hv_key : q.keyOf v = some q.top := by
    simp only [keyOf, hv_loc, Option.map_some]
  have hkey' : q'.keyOf = Function.update q.keyOf v none := by
    funext u
    unfold keyOf
    change (Function.update q.loc v none u).map Prod.fst = _
    by_cases huv : u = v
    · subst huv
      simp only [Function.update_self, Option.map_none]
    · simp only [Function.update_of_ne huv]
  have hsz' : q'.size + 1 = q.size := by
    have h1 := sum_update_array_size q.buckets q.top arr.pop
    change q'.size + arr.size = q.size + arr.pop.size at h1
    rw [Array.size_pop] at h1
    omega
  have hscan := scanTop_go_spec buckets' q.top.val q.top.isLt 0
  change res.2 ≤ 0 + q.top.val ∧ res.1.val ≤ q.top.val ∧
    (∀ c : Fin B, res.1 < c → c.val ≤ q.top.val → (buckets' c).size = 0) ∧
    ((0 < (buckets' res.1).size) ∨
      (res.1.val = 0 ∧ ∀ c : Fin B, c.val ≤ q.top.val → (buckets' c).size = 0)) at hscan
  rcases hscan with ⟨hsteps, htop_le, habove, hstop⟩
  have hloc_iff' :
      ∀ u c p, q'.loc u = some (c, p) ↔ ∃ hp : p < (q'.buckets c).size, (q'.buckets c)[p] = u := by
    intro u c p
    change Function.update q.loc v none u = some (c, p) ↔
      ∃ hp : p < (buckets' c).size, (buckets' c)[p] = u
    by_cases huv : u = v
    · subst huv
      rw [Function.update_self]
      simp only [reduceCtorEq, false_iff, not_exists]
      intro hp hget
      by_cases hct : c = q.top
      · subst hct
        simp only [buckets', Function.update_self] at hp hget
        rw [Array.getElem_pop] at hget
        have hp_orig : p < arr.size := by
          rw [Array.size_pop] at hp
          omega
        have huniq := (hq.unique_pos hp_orig (Nat.sub_lt hne Nat.one_pos) hget).2
        rw [Array.size_pop] at hp
        dsimp only [arr] at hp huniq
        omega
      · simp only [buckets', Function.update_of_ne hct] at hp hget
        have huniq := (hq.unique_pos hp (Nat.sub_lt hne Nat.one_pos) hget).1
        exact hct huniq
    · rw [Function.update_of_ne huv, hq.loc_iff_getElem u c p]
      by_cases hct : c = q.top
      · subst hct
        simp only [buckets', Function.update_self]
        constructor
        · rintro ⟨hp, hget⟩
          have hp_ne : p ≠ arr.size - 1 := by
            intro rfl
            exact huv hget.symm
          have hp_pop : p < arr.pop.size := by
            rw [Array.size_pop]
            dsimp only [arr] at hp_ne ⊢
            omega
          exact ⟨hp_pop, by rw [Array.getElem_pop]; exact hget⟩
        · rintro ⟨hp, hget⟩
          rw [Array.getElem_pop] at hget
          rw [Array.size_pop] at hp
          dsimp only [arr] at hp
          exact ⟨by omega, hget⟩
      · simp only [buckets', Function.update_of_ne hct]
  have habove_all : ∀ c : Fin B, res.1 < c → (buckets' c).size = 0 := by
    intro c hc
    by_cases hle : c.val ≤ q.top.val
    · exact habove c hc hle
    · have hgt : q.top < c := Fin.lt_def.mpr (lt_of_not_ge hle)
      simp only [buckets', Function.update_of_ne (ne_of_gt hgt)]
      exact hq.top_max c hgt
  have hval' : q'.Valid := by
    refine ⟨hloc_iff', ?_, habove_all, ?_⟩
    · rintro ⟨c, hc⟩
      change 0 < (buckets' c).size at hc
      change 0 < (buckets' res.1).size
      rcases hstop with hpos | ⟨_, hall⟩
      · exact hpos
      · by_cases hle : c.val ≤ q.top.val
        · have h0 := hall c hle
          omega
        · have hgt : q.top < c := Fin.lt_def.mpr (lt_of_not_ge hle)
          have h0 : (buckets' c).size = 0 := by
            simp only [buckets', Function.update_of_ne (ne_of_gt hgt)]
            exact hq.top_max c hgt
          omega
    · intro hall
      change res.1.val = 0
      rcases hstop with hpos | ⟨hz, _⟩
      · have h0 : (buckets' res.1).size = 0 := hall res.1
        omega
      · exact hz
  exact ⟨v, q', res.2, hext, hval', hv_key, fun _ _ h ↦ hq.keyOf_le_top h, hkey', hsz',
    by omega, lt_of_le_of_lt (by omega) q.top.isLt⟩

/-! ### Refinement Bridge to `Cslib.DataStructure.PriorityQueue.IndexedMinPQ` -/

/-- Key-reversing refinement map sending a max-priority `BucketPQ (Fin n) B` to an upstream
`Cslib.DataStructure.PriorityQueue.IndexedMinPQ.State n` (`b ↦ (B - 1) - b.val`). -/
def toIndexedMinPQ {n : ℕ} (q : BucketPQ (Fin n) B) :
    Cslib.DataStructure.PriorityQueue.IndexedMinPQ.State n :=
  fun v ↦ (q.keyOf v).map fun b ↦ (B - 1) - b.val

/-- The active handle domain of `q.toIndexedMinPQ` equals `q.memSet`. -/
theorem dom_toIndexedMinPQ {n : ℕ} (q : BucketPQ (Fin n) B) :
    Cslib.DataStructure.PriorityQueue.IndexedMinPQ.dom q.toIndexedMinPQ = q.memSet := by
  ext v
  simp only [Cslib.DataStructure.PriorityQueue.IndexedMinPQ.dom, Finset.mem_filter,
    Finset.mem_univ, true_and, toIndexedMinPQ, Option.isSome_map, mem_memSet,
    q.mem_iff_keyOf_isSome]

/-- Optimality bridge to `Cslib.DataStructure.PriorityQueue.IndexedMinPQ.findMin`: every element
extracted by `BucketPQ.extractMax` attains the exact minimum reversed key `(B - 1) - q.top.val`
reported by `IndexedMinPQ.findMin`. -/
theorem extractMax_achieves_indexedMinPQ_minKey {n : ℕ} {q : BucketPQ (Fin n) B} (hq : q.Valid)
    (hsz : 0 < q.size) :
    ∃ v q' steps h,
      q.extractMax = some (v, q', steps) ∧
      q.toIndexedMinPQ v = some ((B - 1) - q.top.val) ∧
      Cslib.DataStructure.PriorityQueue.IndexedMinPQ.findMin q.toIndexedMinPQ =
        some (h, (B - 1) - q.top.val) := by
  obtain ⟨v, q', steps, hext, _, hv_key, hmax, _, _, _, _⟩ := extractMax_spec hq hsz
  have hrev_v : q.toIndexedMinPQ v = some ((B - 1) - q.top.val) := by
    simp only [toIndexedMinPQ, hv_key, Option.map_some]
  have hdom_ne :
      (Cslib.DataStructure.PriorityQueue.IndexedMinPQ.dom q.toIndexedMinPQ).Nonempty := by
    refine ⟨v, ?_⟩
    simp only [Cslib.DataStructure.PriorityQueue.IndexedMinPQ.dom, Finset.mem_filter,
      Finset.mem_univ, true_and, hrev_v, Option.isSome_some]
  have hfm_ne :
      Cslib.DataStructure.PriorityQueue.IndexedMinPQ.findMin q.toIndexedMinPQ ≠ none := by
    rw [ne_eq, Cslib.DataStructure.PriorityQueue.IndexedMinPQ.findMin_eq_none_iff]
    exact hdom_ne.ne_empty
  rcases Option.ne_none_iff_exists'.mp hfm_ne with ⟨⟨h, k⟩, hfm⟩
  have hk_le : k ≤ (B - 1) - q.top.val :=
    Cslib.DataStructure.PriorityQueue.IndexedMinPQ.findMin_key_le hfm hrev_v
  have hh_some : q.toIndexedMinPQ h = some k :=
    (Cslib.DataStructure.PriorityQueue.IndexedMinPQ.findMin_eq_some_iff.mp hfm).1
  unfold toIndexedMinPQ at hh_some
  rcases Option.map_eq_some_iff.mp hh_some with ⟨bh, hkh, hk_eq⟩
  have hbh_le : bh ≤ q.top := hmax h bh hkh
  have htop_lt : q.top.val < B := q.top.isLt
  have hge : (B - 1) - q.top.val ≤ k := by
    have hle_val : bh.val ≤ q.top.val := Fin.le_def.mp hbh_le
    omega
  have hkeq : k = (B - 1) - q.top.val := le_antisymm hk_le hge
  subst hkeq
  exact ⟨v, q', steps, h, hext, hrev_v, hfm⟩

end BucketPQ

attribute [nolint defsWithUnderscore] BucketPQ BucketPQ.buckets BucketPQ.loc BucketPQ.top
  BucketPQ.size BucketPQ.mem BucketPQ.instDecidableMem BucketPQ.memSet BucketPQ.keyOf
  BucketPQ.empty BucketPQ.insert BucketPQ.increaseKey BucketPQ.scanTop BucketPQ.extractMax
  BucketPQ.toIndexedMinPQ

end Papers.arxiv_2602_21248
