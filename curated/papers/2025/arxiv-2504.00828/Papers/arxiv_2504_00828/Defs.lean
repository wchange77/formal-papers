module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songpeng Liu, "Linked Array Tree: A
   Constant-Time Search Structure for Big Data", arXiv:2504.00828,
   https://arxiv.org/abs/2504.00828. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-!
# Linked Array Tree: Core Definitions and Lemma 2.1

Core definitions and basic structural properties of the Linked Array Tree (LAT) from Section 2
of Songpeng Liu, *"Linked Array Tree: A Constant-Time Search Structure for Big Data"*
(`arXiv:2504.00828`).

## Main definitions

- `levelCapacity`, `maxSize`: level-wise node capacity recurrence (`l₀ = r`, `lₙ = lₙ₋₁ * r`)
  and maximum data capacity of a LAT (`main.tex:123-129`).
- `remainders`, `remainder`, `ofRemainders`: stack-based base-`r` remainder calculation
  (Algorithm 1, `main.tex:137-145`).
- `LATNode`, `LATChild`, `LinkedArrayTree`: genuine multi-level radix-`r` array tree with
  explicit singly-linked data-array pointers (`head`, `nextPtr`).
- `LATNode.NonEmptySubtree`, `LinksMatch`, `LinkedArrayTree.WellFormed`: structural pruning
  and ordered linked-list invariants.
- `LATNode.searchWithSteps`, `LinkedArrayTree.search`, `LinkedArrayTree.searchSteps`:
  instrumented search returning both looked-up value and iteration count.
- `LinkedArrayTree.growHeight`: dynamic top-level growth multiplying `maxSize` by `r`
  (`main.tex:131`).

## Main results

- `levelCapacity_eq_pow`, `lemma_2_1_maxSize`: Lemma 2.1 (`main.tex:123-129`), `m = r^h`.
- `card_keyPath_eq_maxSize`, `LinkedArrayTree.size_le_maxSize`,
  `LinkedArrayTree.size_full`: address-space cardinality and exact capacity tightness.
- `maxSize_succ`, `LinkedArrayTree.wellFormed_growHeight`,
  `LinkedArrayTree.search_growHeight_lt`, `LinkedArrayTree.search_growHeight_ge`:
  dynamic height growth preserves well-formedness and lookups.
-/

namespace Papers.arxiv_2504_00828

public section

universe u v

/-! ### Level Capacity and Maximum Size (Lemma 2.1) -/

/-- Maximum number of nodes at `level n` (0-indexed from the root) of a LAT with radix `r`,
defined by the recurrence `l₀ = r` and `l_{n+1} = l_n * r` (`main.tex:128`). -/
def levelCapacity (r : ℕ) : ℕ → ℕ
  | 0 => r
  | n + 1 => levelCapacity r n * r

@[simp]
theorem levelCapacity_zero (r : ℕ) : levelCapacity r 0 = r := by
  rfl

@[simp]
theorem levelCapacity_succ (r n : ℕ) :
    levelCapacity r (n + 1) = levelCapacity r n * r := by
  rfl

/-- Closed form for the maximum number of nodes at `level n`: `l_n = r^(n+1)`
(`main.tex:128`). -/
theorem levelCapacity_eq_pow (r n : ℕ) : levelCapacity r n = r ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [levelCapacity_succ, ih, ← pow_succ]

/-- Maximum number of items that a LAT of radix `r` and height `h` can store. For `h ≥ 1`,
this is the node capacity `levelCapacity r (h - 1)` of the data level `h - 1`. -/
def maxSize (r h : ℕ) : ℕ :=
  if h = 0 then 1 else levelCapacity r (h - 1)

@[simp]
theorem maxSize_zero (r : ℕ) : maxSize r 0 = 1 := by
  rfl

/-- For `h ≥ 1`, `maxSize r h` equals the data-level capacity `levelCapacity r (h - 1)`. -/
theorem maxSize_eq_levelCapacity {r h : ℕ} (hh : 1 ≤ h) :
    maxSize r h = levelCapacity r (h - 1) := by
  unfold maxSize
  have hne : h ≠ 0 := by omega
  simp [hne]

/-- **Lemma 2.1** (`main.tex:123-129`): for a LAT of radix `r` and height `h ≥ 1`, the maximum
size `m = l_{h-1}` equals `r^h`. -/
theorem lemma_2_1_maxSize (r h : ℕ) (hh : 1 ≤ h) : maxSize r h = r ^ h := by
  rw [maxSize_eq_levelCapacity hh, levelCapacity_eq_pow]
  have hsub : h - 1 + 1 = h := by omega
  rw [hsub]

/-- Unconditional form of Lemma 2.1: `maxSize r h = r ^ h` for all `r, h : ℕ`. -/
theorem maxSize_eq_pow (r h : ℕ) : maxSize r h = r ^ h := by
  cases h with
  | zero => simp
  | succ h => exact lemma_2_1_maxSize r (h + 1) (Nat.succ_pos h)

/-- Dynamic growth (`main.tex:131`): adding one level on top multiplies `maxSize` by `r`. -/
theorem maxSize_succ (r h : ℕ) : maxSize r (h + 1) = maxSize r h * r := by
  rw [maxSize_eq_pow, maxSize_eq_pow, pow_succ]

/-- The number of distinct root-to-data-slot address paths `(Fin h → Fin r)` equals
`maxSize r h = r ^ h`. -/
theorem card_keyPath_eq_maxSize (r h : ℕ) :
    Fintype.card (Fin h → Fin r) = maxSize r h := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, maxSize_eq_pow]

/-! ### Stack-Based Remainder Sequence (Algorithm 1, `main.tex:137-145`) -/

/-- Auxiliary loop for Algorithm 1: performs `steps` iterations, pushing `q % r` onto the
accumulator stack `acc` and updating `q ↦ q / r`. -/
@[expose]
def remaindersAux (r : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, q, acc => remaindersAux r steps (q / r) ((q % r) :: acc)

@[simp]
theorem remaindersAux_zero (r q : ℕ) (acc : List ℕ) :
    remaindersAux r 0 q acc = acc := rfl

@[simp]
theorem remaindersAux_succ (r steps q : ℕ) (acc : List ℕ) :
    remaindersAux r (steps + 1) q acc =
      remaindersAux r steps (q / r) ((q % r) :: acc) := rfl

/-- Stack-ordered list of `h` base-`r` remainders computed by Algorithm 1 (`main.tex:138`),
ordered from level `0` (most significant) to level `h - 1` (least significant). -/
@[expose]
def remainders (r h k : ℕ) : List ℕ :=
  remaindersAux r h k []

/-- Characterization of `remainders` via `remaindersAux`. -/
theorem remainders_eq_remaindersAux (r h k : ℕ) :
    remainders r h k = remaindersAux r h k [] := rfl

@[simp]
theorem remainders_zero (r k : ℕ) : remainders r 0 k = [] := rfl

/-- Level-`x` remainder (`0 ≤ x < h`) locating the node at level `x` for key `k` in a LAT
of radix `r` and height `h`: `⌊k / r^(h - 1 - x)⌋ mod r`. -/
@[expose]
def remainder (r h k x : ℕ) : ℕ :=
  (k / r ^ (h - 1 - x)) % r

/-- Arithmetic formula for `remainder r h k x`. -/
theorem remainder_eq_div_mod (r h k x : ℕ) :
    remainder r h k x = (k / r ^ (h - 1 - x)) % r := rfl

/-- Reconstruct a nonnegative integer key from its MSB-first list of base-`r` remainders. -/
def ofRemainders (r : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d ↦ acc * r + d) 0

@[simp]
theorem ofRemainders_nil (r : ℕ) : ofRemainders r [] = 0 := by
  rfl

/-- Unfolding lemma for `ofRemainders` as `List.foldl`. -/
theorem ofRemainders_eq_foldl (r : ℕ) (ds : List ℕ) :
    ofRemainders r ds = ds.foldl (fun acc d ↦ acc * r + d) 0 := by
  rfl

/-! ### Linked Array Tree Data Structure -/

mutual
  /-- A node at remaining depth `d` in a Linked Array Tree of radix `r` storing values of type
  `α`. Depth `0` is a **Data Array** (at level `height - 1`) holding `r` optional values;
  depth `d + 1` is an **Index Array** holding `r` child pointers to remaining depth `d`. -/
  inductive LATNode (r : ℕ) (α : Type u) : ℕ → Type u
    /-- Data array at the data level (`height - 1`) holding `r` optional values. -/
    | data (slots : Fin r → Option α) : LATNode r α 0
    /-- Index array holding `r` child pointers to remaining depth `d`. -/
    | index {d : ℕ} (children : Fin r → LATChild r α d) : LATNode r α (d + 1)

  /-- A pointer slot in an index array at remaining depth `d + 1`: either empty (`null`) or
  pointing to a child node at remaining depth `d`. -/
  inductive LATChild (r : ℕ) (α : Type u) : ℕ → Type u
    /-- Null pointer (unallocated subtree). -/
    | null {d : ℕ} : LATChild r α d
    /-- Non-null pointer to a child array at remaining depth `d`. -/
    | ptr {d : ℕ} (node : LATNode r α d) : LATChild r α d
end

/-- Case elimination on `LATChild`, analogous to `Option.elim`. -/
def LATChild.elim {r d : ℕ} {α : Type u} {β : Type v}
    (onNull : β) (onPtr : LATNode r α d → β) : LATChild r α d → β
  | .null => onNull
  | .ptr child => onPtr child

@[simp]
theorem LATChild.elim_null {r d : ℕ} {α : Type u} {β : Type v}
    (onNull : β) (onPtr : LATNode r α d → β) :
    (LATChild.null : LATChild r α d).elim onNull onPtr = onNull := by
  rfl

@[simp]
theorem LATChild.elim_ptr {r d : ℕ} {α : Type u} {β : Type v}
    (onNull : β) (onPtr : LATNode r α d → β) (child : LATNode r α d) :
    (LATChild.ptr child).elim onNull onPtr = onPtr child := by
  rfl

/-- Boolean test checking whether an index-array pointer slot is non-null. -/
def LATChild.isPtr {r d : ℕ} {α : Type u} : LATChild r α d → Bool
  | .null => false
  | .ptr _ => true

@[simp]
theorem LATChild.isPtr_null {r d : ℕ} {α : Type u} :
    (LATChild.null : LATChild r α d).isPtr = false := by
  rfl

@[simp]
theorem LATChild.isPtr_ptr {r d : ℕ} {α : Type u} (node : LATNode r α d) :
    (LATChild.ptr node).isPtr = true := by
  rfl

/-- Empty LAT node at remaining depth `d` with all slots or child pointers empty. -/
def LATNode.empty (r : ℕ) (α : Type u) : (d : ℕ) → LATNode r α d
  | 0 => .data (fun _ ↦ none)
  | _ + 1 => .index (fun _ ↦ .null)

/-- Unfolding `LATNode.empty` at depth `0`. -/
theorem LATNode.empty_zero (r : ℕ) (α : Type u) :
    LATNode.empty r α 0 = .data (fun _ ↦ none) := by
  rfl

/-- Unfolding `LATNode.empty` at depth `d + 1`. -/
theorem LATNode.empty_succ (r : ℕ) (α : Type u) (d : ℕ) :
    LATNode.empty r α (d + 1) = .index (fun _ ↦ .null) := by
  rfl

/-- Full LAT node at remaining depth `d` where every data slot stores `v`. -/
def LATNode.full (r : ℕ) {α : Type u} (v : α) : (d : ℕ) → LATNode r α d
  | 0 => .data (fun _ ↦ some v)
  | d + 1 => .index (fun _ ↦ .ptr (LATNode.full r v d))

/-- Map a function over all stored values while preserving the exact tree shape and slot
occupancy. -/
def LATNode.map {r : ℕ} {α : Type u} {β : Type v} (f : α → β) :
    {d : ℕ} → LATNode r α d → LATNode r β d
  | 0, .data slots => .data (fun i ↦ (slots i).map f)
  | d + 1, .index children =>
    .index fun i ↦
      match children i with
      | .null => .null
      | .ptr child => .ptr (LATNode.map f child)
termination_by d _ => d

/-- Map a function over a child pointer slot. -/
def LATChild.map {r d : ℕ} {α : Type u} {β : Type v} (f : α → β) :
    LATChild r α d → LATChild r β d
  | .null => .null
  | .ptr child => .ptr (child.map f)

@[simp]
theorem LATChild.map_null {r d : ℕ} {α : Type u} {β : Type v} (f : α → β) :
    (LATChild.null : LATChild r α d).map f = .null := by
  rfl

@[simp]
theorem LATChild.map_ptr {r d : ℕ} {α : Type u} {β : Type v} (f : α → β)
    (child : LATNode r α d) :
    (LATChild.ptr child).map f = .ptr (child.map f) := by
  rfl

/-- Number of stored non-empty values in a LAT subtree. -/
def LATNode.size {r : ℕ} {α : Type u} : {d : ℕ} → LATNode r α d → ℕ
  | 0, .data slots => (List.finRange r).countP fun i ↦ (slots i).isSome
  | d + 1, .index children =>
    ((List.finRange r).map fun i ↦ (children i).elim 0 LATNode.size).sum
termination_by d _ => d

/-- Predicate asserting that a LAT subtree contains at least one stored value. -/
def LATNode.hasData {r : ℕ} {α : Type u} : {d : ℕ} → LATNode r α d → Prop
  | 0, .data slots => ∃ i : Fin r, (slots i).isSome = true
  | d + 1, .index children =>
    ∃ (i : Fin r) (child : LATNode r α d), children i = .ptr child ∧ LATNode.hasData child
termination_by d _ => d

/-- Structural pruning invariant: every non-null child pointer in every index array points to
a subtree that contains at least one stored value and recursively satisfies this invariant. -/
def LATNode.NonEmptySubtree {r : ℕ} {α : Type u} : {d : ℕ} → LATNode r α d → Prop
  | 0, .data _ => True
  | d + 1, .index children =>
    ∀ (i : Fin r) (child : LATNode r α d),
      children i = .ptr child → LATNode.hasData child ∧ LATNode.NonEmptySubtree child
termination_by d _ => d

/-- Ascending list of allocated data-array block indices (`< r^d`) present in a LAT subtree. -/
def LATNode.allocatedBlocks {r : ℕ} {α : Type u} : {d : ℕ} → LATNode r α d → List ℕ
  | 0, .data slots =>
    if (List.finRange r).any fun i ↦ (slots i).isSome then [0] else []
  | d + 1, .index children =>
    (List.finRange r).flatMap fun i ↦
      (children i).elim [] fun child ↦
        (LATNode.allocatedBlocks child).map (fun b ↦ i.val * r ^ d + b)
termination_by d _ => d

/-- Instrumented search in a LAT subtree of remaining depth `d`: returns the looked-up value
together with the number of level iterations performed. -/
def LATNode.searchWithSteps {r : ℕ} {α : Type u} :
    {d : ℕ} → LATNode r α d → ℕ → Option α × ℕ
  | 0, .data slots, k =>
    if h : k % r < r then (slots ⟨k % r, h⟩, 1) else (none, 1)
  | d + 1, .index children, k =>
    if h : (k / r ^ (d + 1)) % r < r then
      (children ⟨(k / r ^ (d + 1)) % r, h⟩).elim (none, 1) fun child ↦
        let res := LATNode.searchWithSteps child k
        (res.1, res.2 + 1)
    else (none, 1)
termination_by d _ _ => d

/-- Specification that the data-level singly-linked list `(head, nextPtr)` visits the exact
sequence `blocks` of allocated data-array block indices in order, with `none` at the tail and
for all unallocated blocks. -/
def LinksMatch (blocks : List ℕ) (head : Option ℕ) (nextPtr : ℕ → Option ℕ) : Prop :=
  head = blocks.head? ∧
  (∀ b, b ∉ blocks → nextPtr b = none) ∧
  (∀ (i : ℕ) (hi : i < blocks.length), nextPtr blocks[i] = blocks[i + 1]?)

/-- Follow the data-array singly-linked list `(head, nextPtr)` for up to `fuel` steps. -/
def followLinks (nextPtr : ℕ → Option ℕ) : ℕ → Option ℕ → List ℕ
  | 0, _ => []
  | _ + 1, none => []
  | fuel + 1, some b => b :: followLinks nextPtr fuel (nextPtr b)

/-- A Linked Array Tree (LAT) of radix `r` and height `d + 1` storing values of type `α`,
consisting of the root node (at remaining depth `d`) together with the data-level
singly-linked list `(head, nextPtr)` over allocated data-array block indices. -/
@[ext]
structure LinkedArrayTree (r d : ℕ) (α : Type u) where
  /-- Root array of the tree (data array when `d = 0`, level-0 index array when `d ≥ 1`). -/
  root : LATNode r α d
  /-- Block index of the leftmost allocated data array, or `none` if the tree is empty. -/
  head : Option ℕ
  /-- Next-pointer map on data-array block indices implementing ordered data-level links. -/
  nextPtr : ℕ → Option ℕ

/-- Height of a `LinkedArrayTree r d α`, namely `d + 1 ≥ 1`. -/
def LinkedArrayTree.height {r d : ℕ} {α : Type u} (_t : LinkedArrayTree r d α) : ℕ :=
  d + 1

@[simp]
theorem LinkedArrayTree.height_eq {r d : ℕ} {α : Type u} (t : LinkedArrayTree r d α) :
    t.height = d + 1 := by
  rfl

/-- Empty Linked Array Tree of radix `r` and height `d + 1`. -/
def LinkedArrayTree.empty (r d : ℕ) (α : Type u) : LinkedArrayTree r d α where
  root := LATNode.empty r α d
  head := none
  nextPtr := fun _ ↦ none

/-- Full Linked Array Tree of radix `r` and height `d + 1` with every slot filled by `v`. -/
def LinkedArrayTree.full (r d : ℕ) {α : Type u} (v : α) : LinkedArrayTree r d α where
  root := LATNode.full r v d
  head := if 0 < r then some 0 else none
  nextPtr := fun b ↦ if b + 1 < r ^ d then some (b + 1) else none

/-- Map a function over all stored values in a `LinkedArrayTree` without altering structure
or data-level links. -/
def LinkedArrayTree.map {r d : ℕ} {α : Type u} {β : Type v}
    (f : α → β) (t : LinkedArrayTree r d α) : LinkedArrayTree r d β where
  root := t.root.map f
  head := t.head
  nextPtr := t.nextPtr

/-- Number of stored items in a `LinkedArrayTree`. -/
def LinkedArrayTree.size {r d : ℕ} {α : Type u} (t : LinkedArrayTree r d α) : ℕ :=
  t.root.size

/-- Well-formedness of a `LinkedArrayTree`: every non-null child subtree is non-empty and
recursively well-formed, and `(head, nextPtr)` matches the ascending list of allocated
data-array blocks. -/
def LinkedArrayTree.WellFormed {r d : ℕ} {α : Type u} (t : LinkedArrayTree r d α) : Prop :=
  t.root.NonEmptySubtree ∧ LinksMatch t.root.allocatedBlocks t.head t.nextPtr

/-- Instrumented search on a `LinkedArrayTree`, returning `(value, steps)`. -/
def LinkedArrayTree.searchWithSteps {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) : Option α × ℕ :=
  t.root.searchWithSteps k

/-- Value returned by searching for key `k` in a `LinkedArrayTree`. -/
def LinkedArrayTree.search {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) : Option α :=
  (t.searchWithSteps k).1

/-- Iteration count of searching for key `k` in a `LinkedArrayTree`. -/
def LinkedArrayTree.searchSteps {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) : ℕ :=
  (t.searchWithSteps k).2

/-- Ordered iteration over allocated data-array block indices via `(head, nextPtr)`. -/
def LinkedArrayTree.iterateBlocks {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) : List ℕ :=
  followLinks t.nextPtr (r ^ d) t.head

/-- Dynamic height growth (`main.tex:131`): add a new level-0 index array on top of `t`,
placing `t.root` at slot `0` (if non-empty, or `null` if empty) to preserve `NonEmptySubtree`,
multiplying `maxSize` by `r` while preserving all keys `< r^(d+1)` and all data-level links. -/
def LinkedArrayTree.growHeight {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) : LinkedArrayTree r (d + 1) α where
  root := .index fun i ↦ if i.val = 0 ∧ t.head.isSome then .ptr t.root else .null
  head := t.head
  nextPtr := t.nextPtr

/-! ### Basic Semantic API and Structural Lemmas -/

@[simp]
theorem LATNode.size_data {r : ℕ} {α : Type u} (slots : Fin r → Option α) :
    (LATNode.data slots).size = (List.finRange r).countP (fun i ↦ (slots i).isSome) := by
  rw [LATNode.size]

@[simp]
theorem LATNode.size_index {r d : ℕ} {α : Type u}
    (children : Fin r → LATChild r α d) :
    (LATNode.index children).size =
      ((List.finRange r).map fun i ↦ (children i).elim 0 LATNode.size).sum := by
  rw [LATNode.size]

/-- Characterization of `LATNode.hasData` on a data array. -/
theorem LATNode.hasData_data_iff {r : ℕ} {α : Type u} (slots : Fin r → Option α) :
    (LATNode.data slots).hasData ↔ ∃ i : Fin r, (slots i).isSome = true := by
  rw [LATNode.hasData]

/-- Characterization of `LATNode.hasData` on an index array. -/
theorem LATNode.hasData_index_iff {r d : ℕ} {α : Type u}
    (children : Fin r → LATChild r α d) :
    (LATNode.index children).hasData ↔
      ∃ (i : Fin r) (child : LATNode r α d), children i = .ptr child ∧ child.hasData := by
  rw [LATNode.hasData]

@[simp]
theorem LATNode.nonEmptySubtree_data {r : ℕ} {α : Type u} (slots : Fin r → Option α) :
    (LATNode.data slots).NonEmptySubtree := by
  rw [LATNode.NonEmptySubtree]
  trivial

/-- Characterization of `LATNode.NonEmptySubtree` on an index array. -/
theorem LATNode.nonEmptySubtree_index_iff {r d : ℕ} {α : Type u}
    (children : Fin r → LATChild r α d) :
    (LATNode.index children).NonEmptySubtree ↔
      ∀ (i : Fin r) (child : LATNode r α d),
        children i = .ptr child → child.hasData ∧ child.NonEmptySubtree := by
  rw [LATNode.NonEmptySubtree]

@[simp]
theorem LATNode.allocatedBlocks_data {r : ℕ} {α : Type u} (slots : Fin r → Option α) :
    (LATNode.data slots).allocatedBlocks =
      if (List.finRange r).any fun i ↦ (slots i).isSome then [0] else [] := by
  rw [LATNode.allocatedBlocks]

@[simp]
theorem LATNode.allocatedBlocks_index {r d : ℕ} {α : Type u}
    (children : Fin r → LATChild r α d) :
    (LATNode.index children).allocatedBlocks =
      (List.finRange r).flatMap fun i ↦
        (children i).elim [] fun child ↦ child.allocatedBlocks.map (fun b ↦ i.val * r ^ d + b) := by
  rw [LATNode.allocatedBlocks]

@[simp]
theorem LATNode.searchWithSteps_data {r : ℕ} {α : Type u}
    (slots : Fin r → Option α) (k : ℕ) :
    (LATNode.data slots).searchWithSteps k =
      if h : k % r < r then (slots ⟨k % r, h⟩, 1) else (none, 1) := by
  rw [LATNode.searchWithSteps]

@[simp]
theorem LATNode.searchWithSteps_index {r d : ℕ} {α : Type u}
    (children : Fin r → LATChild r α d) (k : ℕ) :
    (LATNode.index children).searchWithSteps k =
      if h : (k / r ^ (d + 1)) % r < r then
        (children ⟨(k / r ^ (d + 1)) % r, h⟩).elim (none, 1) fun child ↦
          let res := child.searchWithSteps k
          (res.1, res.2 + 1)
      else (none, 1) := by
  rw [LATNode.searchWithSteps]

@[simp]
theorem LATNode.map_data {r : ℕ} {α : Type u} {β : Type v} (f : α → β)
    (slots : Fin r → Option α) :
    (LATNode.data slots).map f = .data (fun i ↦ (slots i).map f) := by
  rw [LATNode.map]

@[simp]
theorem LATNode.map_index {r d : ℕ} {α : Type u} {β : Type v} (f : α → β)
    (children : Fin r → LATChild r α d) :
    (LATNode.index children).map f =
      .index (fun i ↦ (children i).map f) := by
  rw [LATNode.map]
  congr 1
  funext i
  cases children i <;> rfl

/-- Characterization of `LinkedArrayTree.WellFormed`. -/
theorem LinkedArrayTree.wellFormed_iff {r d : ℕ} {α : Type u} (t : LinkedArrayTree r d α) :
    t.WellFormed ↔
      t.root.NonEmptySubtree ∧ LinksMatch t.root.allocatedBlocks t.head t.nextPtr := by
  rfl

/-- Characterization of `LinksMatch`. -/
theorem linksMatch_iff (blocks : List ℕ) (head : Option ℕ) (nextPtr : ℕ → Option ℕ) :
    LinksMatch blocks head nextPtr ↔
      head = blocks.head? ∧
      (∀ b, b ∉ blocks → nextPtr b = none) ∧
      (∀ (i : ℕ) (hi : i < blocks.length), nextPtr blocks[i] = blocks[i + 1]?) := by
  rfl

/-- `LinkedArrayTree.search` equals `(t.root.searchWithSteps k).1`. -/
theorem LinkedArrayTree.search_eq {r d : ℕ} {α : Type u} (t : LinkedArrayTree r d α) (k : ℕ) :
    t.search k = (t.root.searchWithSteps k).1 := by
  rfl

/-- `LinkedArrayTree.searchSteps` equals `(t.root.searchWithSteps k).2`. -/
theorem LinkedArrayTree.searchSteps_eq {r d : ℕ} {α : Type u} (t : LinkedArrayTree r d α) (k : ℕ) :
    t.searchSteps k = (t.root.searchWithSteps k).2 := by
  rfl

@[simp]
theorem LinkedArrayTree.map_root {r d : ℕ} {α : Type u} {β : Type v}
    (f : α → β) (t : LinkedArrayTree r d α) :
    (t.map f).root = t.root.map f := by
  rfl

@[simp]
theorem LinkedArrayTree.map_head {r d : ℕ} {α : Type u} {β : Type v}
    (f : α → β) (t : LinkedArrayTree r d α) :
    (t.map f).head = t.head := by
  rfl

@[simp]
theorem LinkedArrayTree.map_nextPtr {r d : ℕ} {α : Type u} {β : Type v}
    (f : α → β) (t : LinkedArrayTree r d α) :
    (t.map f).nextPtr = t.nextPtr := by
  rfl

@[simp]
theorem LinkedArrayTree.empty_root (r d : ℕ) (α : Type u) :
    (LinkedArrayTree.empty r d α).root = LATNode.empty r α d := by
  rfl

@[simp]
theorem LinkedArrayTree.empty_head (r d : ℕ) (α : Type u) :
    (LinkedArrayTree.empty r d α).head = none := by
  rfl

@[simp]
theorem LinkedArrayTree.empty_nextPtr (r d : ℕ) (α : Type u) :
    (LinkedArrayTree.empty r d α).nextPtr = fun _ ↦ none := by
  rfl

@[simp]
theorem LinkedArrayTree.full_root (r d : ℕ) {α : Type u} (v : α) :
    (LinkedArrayTree.full r d v).root = LATNode.full r v d := by
  rfl

private theorem list_sum_le_mul {β : Type*} (l : List β) (f : β → ℕ) (B : ℕ)
    (hf : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : f a ≤ B := hf a (by simp)
    have htl : (tl.map f).sum ≤ tl.length * B :=
      ih (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
    calc f a + (tl.map f).sum ≤ B + tl.length * B := Nat.add_le_add ha htl
      _ = (tl.length + 1) * B := by ring

private theorem list_sum_const {β : Type*} (l : List β) (B : ℕ) :
    (l.map fun _ ↦ B).sum = l.length * B := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

/-- Every LAT subtree at remaining depth `d` stores at most `r^(d+1)` items. -/
theorem LATNode.size_le_pow {r : ℕ} {α : Type u} :
    {d : ℕ} → (node : LATNode r α d) → node.size ≤ r ^ (d + 1)
  | 0, .data slots => by
    rw [LATNode.size_data, pow_one]
    calc (List.finRange r).countP (fun i ↦ (slots i).isSome)
        ≤ (List.finRange r).length := List.countP_le_length
      _ = r := List.length_finRange
  | d + 1, .index children => by
    rw [LATNode.size_index]
    have hbound :
        ((List.finRange r).map fun i ↦ (children i).elim 0 LATNode.size).sum ≤
          (List.finRange r).length * r ^ (d + 1) := by
      apply list_sum_le_mul
      intro i _
      cases hc : children i with
      | null => simp
      | ptr child => simpa using child.size_le_pow
    rw [List.length_finRange, ← pow_succ'] at hbound
    exact hbound
termination_by d _ => d

/-- Every `LinkedArrayTree` of radix `r` and height `h = d + 1` stores at most
`maxSize r h = r ^ h` items. -/
theorem LinkedArrayTree.size_le_maxSize {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) : t.size ≤ maxSize r t.height := by
  rw [LinkedArrayTree.height_eq, maxSize_eq_pow]
  exact t.root.size_le_pow

/-- A full LAT node at remaining depth `d` achieves the exact maximum size `r^(d+1)`. -/
theorem LATNode.size_full (r : ℕ) {α : Type u} (v : α) :
    (d : ℕ) → (LATNode.full r v d).size = r ^ (d + 1)
  | 0 => by
    simp [LATNode.full, List.length_finRange]
  | d + 1 => by
    simp only [LATNode.full, LATNode.size_index, LATChild.elim_ptr, LATNode.size_full r v d]
    rw [list_sum_const, List.length_finRange, ← pow_succ']

/-- Tightness of Lemma 2.1: the full `LinkedArrayTree` of radix `r` and height `h = d + 1`
stores exactly `maxSize r h = r ^ h` items. -/
theorem LinkedArrayTree.size_full (r d : ℕ) {α : Type u} (v : α) :
    (LinkedArrayTree.full r d v).size = maxSize r (LinkedArrayTree.full r d v).height := by
  rw [LinkedArrayTree.height_eq, maxSize_eq_pow]
  exact LATNode.size_full r v d

/-- Mapping values preserves `hasData`. -/
theorem LATNode.hasData_map {r : ℕ} {α : Type u} {β : Type v} (f : α → β) :
    {d : ℕ} → (node : LATNode r α d) → (node.map f).hasData ↔ node.hasData
  | 0, .data slots => by
    simp [LATNode.hasData_data_iff]
  | d + 1, .index children => by
    simp only [LATNode.map_index, LATNode.hasData_index_iff]
    constructor
    · rintro ⟨i, child', hchild', hdata'⟩
      cases hc : children i with
      | null => simp [hc] at hchild'
      | ptr child =>
        rw [hc, LATChild.map_ptr, LATChild.ptr.injEq] at hchild'
        subst hchild'
        exact ⟨i, child, hc, (LATNode.hasData_map f child).mp hdata'⟩
    · rintro ⟨i, child, hchild, hdata⟩
      exact ⟨i, child.map f, by simp [hchild], (LATNode.hasData_map f child).mpr hdata⟩
termination_by d _ => d

/-- Mapping values preserves `NonEmptySubtree`. -/
theorem LATNode.nonEmptySubtree_map {r : ℕ} {α : Type u} {β : Type v} (f : α → β) :
    {d : ℕ} → (node : LATNode r α d) → (node.map f).NonEmptySubtree ↔ node.NonEmptySubtree
  | 0, .data _ => by simp
  | d + 1, .index children => by
    simp only [LATNode.map_index, LATNode.nonEmptySubtree_index_iff]
    constructor
    · intro h i child hchild
      have h' := h i (child.map f) (by simp [hchild])
      exact ⟨(LATNode.hasData_map f child).mp h'.1,
        (LATNode.nonEmptySubtree_map f child).mp h'.2⟩
    · intro h i child' hchild'
      cases hc : children i with
      | null => simp [hc] at hchild'
      | ptr child =>
        rw [hc, LATChild.map_ptr, LATChild.ptr.injEq] at hchild'
        subst hchild'
        have h' := h i child hc
        exact ⟨(LATNode.hasData_map f child).mpr h'.1,
          (LATNode.nonEmptySubtree_map f child).mpr h'.2⟩
termination_by d _ => d

/-- Mapping values preserves `allocatedBlocks`. -/
theorem LATNode.allocatedBlocks_map {r : ℕ} {α : Type u} {β : Type v} (f : α → β) :
    {d : ℕ} → (node : LATNode r α d) → (node.map f).allocatedBlocks = node.allocatedBlocks
  | 0, .data slots => by
    simp
  | d + 1, .index children => by
    simp only [LATNode.map_index, LATNode.allocatedBlocks_index]
    congr 1
    funext i
    cases hc : children i with
    | null => simp
    | ptr child =>
      simp only [LATChild.map_ptr, LATChild.elim_ptr]
      rw [LATNode.allocatedBlocks_map f child]
termination_by d _ => d

/-- Mapping values preserves `WellFormed`. -/
theorem LinkedArrayTree.wellFormed_map {r d : ℕ} {α : Type u} {β : Type v}
    (f : α → β) {t : LinkedArrayTree r d α} (ht : t.WellFormed) :
    (t.map f).WellFormed := by
  refine ⟨(LATNode.nonEmptySubtree_map f t.root).mpr ht.1, ?_⟩
  simpa [LinkedArrayTree.map, LATNode.allocatedBlocks_map] using ht.2

/-- Mapping values preserves search results (up to `Option.map f`) and exact step count. -/
theorem LATNode.searchWithSteps_map {r : ℕ} {α : Type u} {β : Type v} (f : α → β) :
    {d : ℕ} → (node : LATNode r α d) → (k : ℕ) →
      (node.map f).searchWithSteps k =
        ((node.searchWithSteps k).1.map f, (node.searchWithSteps k).2)
  | 0, .data slots, k => by
    simp only [LATNode.map_data, LATNode.searchWithSteps_data]
    split <;> simp
  | d + 1, .index children, k => by
    simp only [LATNode.map_index, LATNode.searchWithSteps_index]
    split
    · cases hc : children _ with
      | null => simp
      | ptr child =>
        simp only [LATChild.map_ptr, LATChild.elim_ptr]
        rw [LATNode.searchWithSteps_map f child k]
    · simp
termination_by d _ _ => d

/-- Mapping values preserves `searchSteps` identically. -/
theorem LinkedArrayTree.searchSteps_map {r d : ℕ} {α : Type u} {β : Type v}
    (f : α → β) (t : LinkedArrayTree r d α) (k : ℕ) :
    (t.map f).searchSteps k = t.searchSteps k := by
  simp [LinkedArrayTree.searchSteps_eq, LinkedArrayTree.map, LATNode.searchWithSteps_map]

/-- Mapping values preserves `LATNode.empty`. -/
@[simp]
theorem LATNode.map_empty {r : ℕ} {α : Type u} {β : Type v} (f : α → β) :
    (d : ℕ) → (LATNode.empty r α d).map f = LATNode.empty r β d
  | 0 => by simp [LATNode.empty]
  | _ + 1 => by simp [LATNode.empty]

/-- An empty `LATNode` satisfies `NonEmptySubtree`. -/
theorem LATNode.nonEmptySubtree_empty (r : ℕ) (α : Type u) :
    (d : ℕ) → (LATNode.empty r α d).NonEmptySubtree
  | 0 => by simp [LATNode.empty]
  | _ + 1 => by
    simp only [LATNode.empty, LATNode.nonEmptySubtree_index_iff]
    intro _ _ h
    cases h

/-- An empty `LATNode` has no allocated data-array blocks. -/
theorem LATNode.allocatedBlocks_empty (r : ℕ) (α : Type u) :
    (d : ℕ) → (LATNode.empty r α d).allocatedBlocks = []
  | 0 => by simp [LATNode.empty]
  | _ + 1 => by simp [LATNode.empty]

/-- An empty `LinkedArrayTree` is well-formed. -/
theorem LinkedArrayTree.wellFormed_empty (r d : ℕ) (α : Type u) :
    (LinkedArrayTree.empty r d α).WellFormed := by
  refine ⟨LATNode.nonEmptySubtree_empty r α d, ?_⟩
  simp [LinkedArrayTree.empty, LATNode.allocatedBlocks_empty, LinksMatch]

/-- Non-emptiness characterization: for a `NonEmptySubtree` node, `allocatedBlocks` is
non-empty if and only if `hasData` holds. -/
theorem LATNode.allocatedBlocks_ne_nil_iff {r : ℕ} {α : Type u} :
    {d : ℕ} → {node : LATNode r α d} → node.NonEmptySubtree →
      (node.allocatedBlocks ≠ [] ↔ node.hasData)
  | 0, .data slots, _ => by
    simp only [LATNode.allocatedBlocks_data, LATNode.hasData_data_iff]
    constructor
    · intro h
      have hany : (List.finRange r).any (fun i ↦ (slots i).isSome) = true := by
        by_contra hc
        simp [hc] at h
      rw [List.any_eq_true] at hany
      rcases hany with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      have hany : (List.finRange r).any (fun j ↦ (slots j).isSome) = true :=
        List.any_eq_true.mpr ⟨i, List.mem_finRange i, hi⟩
      simp [hany]
  | d + 1, .index children, hne => by
    rw [LATNode.nonEmptySubtree_index_iff] at hne
    simp only [LATNode.allocatedBlocks_index, LATNode.hasData_index_iff]
    constructor
    · intro h
      have hex : ∃ i ∈ List.finRange r,
          ((children i).elim [] fun child ↦
            child.allocatedBlocks.map (fun b ↦ i.val * r ^ d + b)) ≠ [] := by
        by_contra hall
        push Not at hall
        exact h (List.flatMap_eq_nil_iff.mpr hall)
      rcases hex with ⟨i, _, hi⟩
      cases hc : children i with
      | null => simp [hc] at hi
      | ptr child => exact ⟨i, child, hc, (hne i child hc).1⟩
    · rintro ⟨i, child, hc, hdata⟩
      have hcb : child.allocatedBlocks ≠ [] :=
        (LATNode.allocatedBlocks_ne_nil_iff (hne i child hc).2).mpr hdata
      intro hnil
      have hmem := List.flatMap_eq_nil_iff.mp hnil i (List.mem_finRange i)
      simp [hc, hcb] at hmem
termination_by d _ _ => d

/-- Every block index in `allocatedBlocks` is strictly less than `r ^ d`. -/
theorem LATNode.mem_allocatedBlocks_lt {r : ℕ} {α : Type u} :
    {d : ℕ} → {node : LATNode r α d} → {b : ℕ} →
      b ∈ node.allocatedBlocks → b < r ^ d
  | 0, .data slots, b, hb => by
    rw [LATNode.allocatedBlocks_data] at hb
    split at hb
    · simp only [List.mem_singleton] at hb
      subst hb
      simp
    · simp at hb
  | d + 1, .index children, b, hb => by
    rw [LATNode.allocatedBlocks_index, List.mem_flatMap] at hb
    rcases hb with ⟨i, _, hbi⟩
    cases hc : children i with
    | null => simp [hc] at hbi
    | ptr child =>
      simp only [hc, LATChild.elim_ptr, List.mem_map] at hbi
      rcases hbi with ⟨b', hb', rfl⟩
      have hlt : b' < r ^ d := child.mem_allocatedBlocks_lt hb'
      calc i.val * r ^ d + b' < i.val * r ^ d + r ^ d := Nat.add_lt_add_left hlt _
        _ = (i.val + 1) * r ^ d := by ring
        _ ≤ r * r ^ d := Nat.mul_le_mul_right _ i.isLt
        _ = r ^ (d + 1) := by rw [pow_succ, Nat.mul_comm]
termination_by d _ _ _ => d

private theorem pairwise_flatMap_finRange {r m : ℕ} {f : Fin r → List ℕ}
    (hsorted : ∀ i : Fin r, (f i).Pairwise (· < ·))
    (hbound : ∀ i : Fin r, ∀ b ∈ f i, b < m) :
    ((List.finRange r).flatMap fun i ↦ (f i).map (fun b ↦ i.val * m + b)).Pairwise (· < ·) := by
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    rw [List.pairwise_map]
    exact (hsorted i).imp (fun hlt ↦ Nat.add_lt_add_left hlt _)
  · refine List.Pairwise.imp ?_ (List.pairwise_lt_finRange r)
    intro i j hij x hx y hy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨bx, hbx, rfl⟩
    rcases hy with ⟨by_, _, rfl⟩
    have hbxlt : bx < m := hbound i bx hbx
    calc i.val * m + bx < i.val * m + m := Nat.add_lt_add_left hbxlt _
      _ = (i.val + 1) * m := by ring
      _ ≤ j.val * m := Nat.mul_le_mul_right _ hij
      _ ≤ j.val * m + by_ := Nat.le_add_right _ _

/-- `allocatedBlocks` is always strictly ascending. -/
theorem LATNode.allocatedBlocks_pairwise {r : ℕ} {α : Type u} :
    {d : ℕ} → (node : LATNode r α d) → node.allocatedBlocks.Pairwise (· < ·)
  | 0, .data slots => by
    rw [LATNode.allocatedBlocks_data]
    split <;> simp
  | d + 1, .index children => by
    have h := pairwise_flatMap_finRange (r := r) (m := r ^ d)
      (f := fun i ↦ match children i with | .null => [] | .ptr c => c.allocatedBlocks)
      (fun i ↦ by
        cases children i with
        | null => simp
        | ptr c => exact c.allocatedBlocks_pairwise)
      (fun i b hb ↦ by
        cases hc : children i with
        | null => simp [hc] at hb
        | ptr c =>
          simp only [hc] at hb
          exact c.mem_allocatedBlocks_lt hb)
    rw [LATNode.allocatedBlocks_index]
    convert h using 2
    funext i
    cases children i <;> simp
termination_by d _ => d

private theorem length_le_sub_of_pairwise_lt {l : List ℕ} {lo hi : ℕ}
    (hp : l.Pairwise (· < ·)) (hlo : ∀ x ∈ l, lo ≤ x) (hhi : ∀ x ∈ l, x < hi) :
    l.length ≤ hi - lo := by
  induction l generalizing lo with
  | nil => exact Nat.zero_le _
  | cons a tl ih =>
    rw [List.pairwise_cons] at hp
    have ha_lo : lo ≤ a := hlo a (by simp)
    have ha_hi : a < hi := hhi a (by simp)
    have htl_lo : ∀ x ∈ tl, a + 1 ≤ x := fun x hx ↦ hp.1 x hx
    have htl_hi : ∀ x ∈ tl, x < hi := fun x hx ↦ hhi x (List.mem_cons_of_mem a hx)
    have htl := ih hp.2 htl_lo htl_hi
    simp only [List.length_cons]
    omega

/-- The number of allocated data-array blocks in a node at remaining depth `d` is at most
`r ^ d`. -/
theorem LATNode.allocatedBlocks_length_le {r d : ℕ} {α : Type u} (node : LATNode r α d) :
    node.allocatedBlocks.length ≤ r ^ d := by
  have h := length_le_sub_of_pairwise_lt (lo := 0) (hi := r ^ d)
    node.allocatedBlocks_pairwise
    (fun _ _ ↦ Nat.zero_le _)
    (fun _ hb ↦ node.mem_allocatedBlocks_lt hb)
  simpa using h

private theorem followLinks_eq_aux {blocks : List ℕ} {head : Option ℕ}
    {nextPtr : ℕ → Option ℕ} {fuel : ℕ}
    (hhead : head = blocks.head?)
    (hnext : ∀ (i : ℕ) (hi : i < blocks.length), nextPtr blocks[i] = blocks[i + 1]?)
    (hfuel : blocks.length ≤ fuel) :
    followLinks nextPtr fuel head = blocks := by
  induction blocks generalizing head fuel with
  | nil =>
    cases fuel <;> simp [followLinks, hhead]
  | cons a tl ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      simp only [List.head?_cons] at hhead
      simp only [followLinks, hhead]
      have ha : nextPtr a = tl.head? := by
        have h0 := hnext 0 (by simp)
        cases tl with
        | nil => simpa using h0
        | cons b tl' => simpa using h0
      congr 1
      apply ih ha (fun i hi ↦ by simpa using hnext (i + 1) (Nat.succ_lt_succ hi))
      exact Nat.le_of_succ_le_succ hfuel

/-- Following `(head, nextPtr)` under `LinksMatch` recovers `blocks` verbatim once
`blocks.length ≤ fuel`. -/
theorem followLinks_eq_of_linksMatch {blocks : List ℕ} {head : Option ℕ}
    {nextPtr : ℕ → Option ℕ} {fuel : ℕ}
    (hm : LinksMatch blocks head nextPtr) (hfuel : blocks.length ≤ fuel) :
    followLinks nextPtr fuel head = blocks :=
  followLinks_eq_aux hm.1 hm.2.2 hfuel

/-- Ordered iteration via the data-level linked list recovers the exact ascending list of
allocated data-array blocks in a well-formed `LinkedArrayTree`. -/
theorem LinkedArrayTree.iterateBlocks_eq_allocatedBlocks {r d : ℕ} {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) :
    t.iterateBlocks = t.root.allocatedBlocks :=
  followLinks_eq_of_linksMatch ht.2 t.root.allocatedBlocks_length_le

/-- Search on a `LATNode` takes at most `d + 1` level iterations. -/
theorem LATNode.searchWithSteps_snd_le {r : ℕ} {α : Type u} :
    {d : ℕ} → (node : LATNode r α d) → (k : ℕ) → (node.searchWithSteps k).2 ≤ d + 1
  | 0, .data slots, k => by
    rw [LATNode.searchWithSteps_data]
    split <;> omega
  | d + 1, .index children, k => by
    rw [LATNode.searchWithSteps_index]
    split
    · cases hc : children _ with
      | null => simp
      | ptr child =>
        simp only [LATChild.elim_ptr]
        have ih := child.searchWithSteps_snd_le k
        omega
    · omega
termination_by d _ _ => d

/-- Searching a `LinkedArrayTree` of height `h = d + 1` takes at most `h` iterations. -/
theorem LinkedArrayTree.searchSteps_le_height {r d : ℕ} {α : Type u}
    (t : LinkedArrayTree r d α) (k : ℕ) : t.searchSteps k ≤ t.height :=
  t.root.searchWithSteps_snd_le k

/-- A successful search traverses all `h = d + 1` levels (`I_s = h`, `main.tex:229`). -/
theorem LATNode.searchWithSteps_snd_eq_of_isSome {r : ℕ} {α : Type u} :
    {d : ℕ} → {node : LATNode r α d} → {k : ℕ} →
      (node.searchWithSteps k).1.isSome = true → (node.searchWithSteps k).2 = d + 1
  | 0, .data slots, k, _ => by
    rw [LATNode.searchWithSteps_data]
    split <;> rfl
  | d + 1, .index children, k, hsome => by
    rw [LATNode.searchWithSteps_index] at hsome ⊢
    by_cases hlt : (k / r ^ (d + 1)) % r < r
    · simp only [hlt, ↓reduceDIte] at hsome ⊢
      cases hc : children ⟨(k / r ^ (d + 1)) % r, hlt⟩ with
      | null => simp [hc] at hsome
      | ptr child =>
        simp only [hc, LATChild.elim_ptr] at hsome ⊢
        have ih := child.searchWithSteps_snd_eq_of_isSome hsome
        omega
    · simp [hlt] at hsome
termination_by d _ _ _ => d

/-- Searching for an existing key takes exactly `t.height` iterations. -/
theorem LinkedArrayTree.searchSteps_eq_height_of_search_eq_some {r d : ℕ} {α : Type u}
    {t : LinkedArrayTree r d α} {k : ℕ} {v : α} (h : t.search k = some v) :
    t.searchSteps k = t.height := by
  rw [LinkedArrayTree.searchSteps_eq, LinkedArrayTree.height_eq]
  exact LATNode.searchWithSteps_snd_eq_of_isSome (by rw [LinkedArrayTree.search_eq] at h; simp [h])

/-- Searching a full tree for any key returns `some v` in `d + 1` steps (for `0 < r`). -/
theorem LATNode.searchWithSteps_full {r : ℕ} (hr : 0 < r) {α : Type u} (v : α) :
    (d : ℕ) → (k : ℕ) → (LATNode.full r v d).searchWithSteps k = (some v, d + 1)
  | 0, k => by
    have hlt : k % r < r := Nat.mod_lt k hr
    simp [LATNode.full, hlt]
  | d + 1, k => by
    have hlt : (k / r ^ (d + 1)) % r < r := Nat.mod_lt _ hr
    simp [LATNode.full, hlt, LATNode.searchWithSteps_full hr v d k]

/-- Searching a subtree with no stored values always returns `none`. -/
theorem LATNode.search_eq_none_of_not_hasData {r : ℕ} {α : Type u} :
    {d : ℕ} → {node : LATNode r α d} → ¬node.hasData → (k : ℕ) →
      (node.searchWithSteps k).1 = none
  | 0, .data slots, hnodata, k => by
    rw [LATNode.searchWithSteps_data]
    split
    · rename_i hlt
      cases hs : slots ⟨k % r, hlt⟩ with
      | none => rfl
      | some v =>
        exfalso
        exact hnodata (by rw [LATNode.hasData_data_iff]; exact ⟨⟨k % r, hlt⟩, by simp [hs]⟩)
    · rfl
  | d + 1, .index children, hnodata, k => by
    rw [LATNode.searchWithSteps_index]
    split
    · rename_i hlt
      cases hc : children ⟨(k / r ^ (d + 1)) % r, hlt⟩ with
      | null => rfl
      | ptr child =>
        have hcd : ¬child.hasData := fun hd ↦ hnodata (by
          rw [LATNode.hasData_index_iff]
          exact ⟨⟨(k / r ^ (d + 1)) % r, hlt⟩, child, hc, hd⟩)
        exact child.search_eq_none_of_not_hasData hcd k
    · rfl
termination_by d _ _ _ => d

private theorem flatMap_finRange_ite_zero {r : ℕ} (hr : 0 < r) (L : List ℕ) :
    ((List.finRange r).flatMap fun i : Fin r ↦ if i.val = 0 then L else []) = L := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [List.finRange_succ, List.flatMap_cons]
  have htail :
      (((List.finRange r').map Fin.succ).flatMap fun i : Fin (r' + 1) ↦
        if i.val = 0 then L else []) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro i hi
    rw [List.mem_map] at hi
    rcases hi with ⟨j, _, rfl⟩
    simp
  rw [htail]
  simp

/-- Dynamic height growth preserves well-formedness (for `0 < r`). -/
theorem LinkedArrayTree.wellFormed_growHeight {r d : ℕ} (hr : 0 < r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) :
    t.growHeight.WellFormed := by
  rcases ht with ⟨hne, hlinks⟩
  have hhead : t.head = t.root.allocatedBlocks.head? := hlinks.1
  have hblocks : t.growHeight.root.allocatedBlocks = t.root.allocatedBlocks := by
    simp only [LinkedArrayTree.growHeight, LATNode.allocatedBlocks_index]
    cases hsome : t.head.isSome with
    | false =>
      have hnone : t.head = none := Option.not_isSome_iff_eq_none.mp (by simp [hsome])
      rw [hnone] at hhead
      have hnil : t.root.allocatedBlocks = [] := List.head?_eq_none_iff.mp hhead.symm
      simp [hnil]
    | true =>
      have hstep :
          ((List.finRange r).flatMap fun i : Fin r ↦
            (if i.val = 0 ∧ true = true then LATChild.ptr t.root else .null).elim []
              fun child ↦ child.allocatedBlocks.map (fun b ↦ i.val * r ^ d + b)) =
          ((List.finRange r).flatMap fun i : Fin r ↦
            if i.val = 0 then t.root.allocatedBlocks else []) := by
        congr 1
        funext i
        by_cases hi : i.val = 0 <;> simp [hi]
      exact hstep.trans (flatMap_finRange_ite_zero hr t.root.allocatedBlocks)
  refine ⟨?_, ?_⟩
  · simp only [LinkedArrayTree.growHeight, LATNode.nonEmptySubtree_index_iff]
    intro i child hc
    split at hc
    · rename_i hcond
      cases hc
      have hne_blocks : t.root.allocatedBlocks ≠ [] := by
        intro hnil
        rw [hnil] at hhead
        simp [hhead] at hcond
      exact ⟨(LATNode.allocatedBlocks_ne_nil_iff hne).mp hne_blocks, hne⟩
    · cases hc
  · rw [hblocks]
    exact hlinks

/-- Dynamic height growth preserves search for every key `k < maxSize r t.height`
(`main.tex:131`). -/
theorem LinkedArrayTree.search_growHeight_lt {r d : ℕ} (hr : 0 < r) {α : Type u}
    {t : LinkedArrayTree r d α} (ht : t.WellFormed) {k : ℕ} (hk : k < maxSize r t.height) :
    t.growHeight.search k = t.search k := by
  rw [LinkedArrayTree.height_eq, maxSize_eq_pow] at hk
  have hdiv : k / r ^ (d + 1) = 0 := Nat.div_eq_of_lt hk
  have hmod : (k / r ^ (d + 1)) % r = 0 := by simp [hdiv]
  simp only [LinkedArrayTree.search_eq, LinkedArrayTree.growHeight, LATNode.searchWithSteps_index,
    hmod, hr, ↓reduceDIte]
  cases hhead : t.head with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, and_false, ↓reduceIte]
    have hnil : t.root.allocatedBlocks = [] := by
      have h1 := ht.2.1
      rw [hhead] at h1
      exact List.head?_eq_none_iff.mp h1.symm
    have hnodata : ¬t.root.hasData := by
      intro hd
      exact ((LATNode.allocatedBlocks_ne_nil_iff ht.1).mpr hd) hnil
    exact (t.root.search_eq_none_of_not_hasData hnodata k).symm
  | some _ =>
    simp

/-- Dynamic height growth returns `none` for keys in
`[maxSize r t.height, maxSize r (t.height + 1))`. -/
theorem LinkedArrayTree.search_growHeight_ge {r d : ℕ} (hr : 0 < r) {α : Type u}
    (t : LinkedArrayTree r d α) {k : ℕ}
    (hlo : maxSize r t.height ≤ k) (hhi : k < maxSize r (t.height + 1)) :
    t.growHeight.search k = none := by
  rw [LinkedArrayTree.height_eq, maxSize_eq_pow] at hlo hhi
  have hpow : 0 < r ^ (d + 1) := Nat.pow_pos hr
  have hq_pos : 0 < k / r ^ (d + 1) := Nat.div_pos hlo hpow
  have hq_lt : k / r ^ (d + 1) < r := by
    rw [Nat.div_lt_iff_lt_mul hpow]
    simpa [pow_succ, Nat.mul_comm] using hhi
  have hmod : (k / r ^ (d + 1)) % r = k / r ^ (d + 1) := Nat.mod_eq_of_lt hq_lt
  have hne0 : k / r ^ (d + 1) ≠ 0 := Nat.ne_of_gt hq_pos
  simp only [LinkedArrayTree.search_eq, LinkedArrayTree.growHeight, LATNode.searchWithSteps_index,
    hmod, hq_lt, ↓reduceDIte]
  simp [hne0]

end

end Papers.arxiv_2504_00828
