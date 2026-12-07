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

public import CslibFrontier.DataStructure.AVLTree.Erase
public import Papers.arxiv_2203_14310.Defs
public import Papers.arxiv_2203_14310.RangeMinTree

/-!
# Minimum-Augmented Dynamic AVL Trees

This module builds a minimum-augmented AVL binary search tree `MinAVL κ β` directly on top of
`Cslib.DataStructure.AVLTree` by storing, at every node of key `a : κ`, both its cached subtree
height and the minimum of `val x : β` across all keys `x` in its subtree.

A structural homomorphism `toAVLTree : MinAVL κ β → Cslib.DataStructure.AVLTree κ` commutes with
`mkNode`, `rotateRight`, `rotateLeft`, `balance`, `insert`, `splitMin`, `glue`, and `erase`, so
key-set semantics, strict BST ordering, AVL balance, logarithmic height
`t.cachedHeight ≤ 2 * Nat.log 2 ((elements t).card + 1)`, and `O(log n)` update visit bounds are
inherited directly from `Cslib.DataStructure.AVLTree`.

On top of that, monotone-predicate suffix queries (`suffixMinPred`), antitone-predicate prefix
queries (`prefixMinPred`), and two-sided range queries (`rangeMinPred`) return the exact minimum
of `val x` over matching elements in `O(t.cachedHeight) = O(log n)` node visits. Instantiating
with `κ = StartOrd α`, `β = Interval α`, and `val := StartOrd.val` yields `O(1)` `earliestInterval`
and `O(log n)` dynamic `leftmostCompatible` (`LC`) maintenance used throughout the paper.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

universe u v

/-- An AVL binary search tree on keys `κ` caching subtree heights and subtree minima in `β`. -/
inductive MinAVL (κ : Type u) (β : Type v) where
  /-- Empty tree. -/
  | nil : MinAVL κ β
  /-- Internal node storing `key`, `cachedHeight`, subtree `minVal`, and children. -/
  | node (key : κ) (cachedHeight : ℕ) (minVal : β)
      (left : MinAVL κ β) (right : MinAVL κ β) : MinAVL κ β
  deriving DecidableEq

namespace MinAVL

section Structure

variable {κ : Type u} {β : Type v}

/-- Forget cached subtree minima to project onto `Cslib.DataStructure.AVLTree κ`. -/
@[expose] def toAVLTree : MinAVL κ β → AVLTree κ
  | .nil => .nil
  | .node a h _ l r => .node a h l.toAVLTree r.toAVLTree

/-- Cached subtree height in `O(1)`. -/
@[expose] def cachedHeight : MinAVL κ β → ℕ
  | .nil => 0
  | .node _ h _ _ _ => h

/-- Cached subtree minimum in `O(1)` (`none` on `.nil`). -/
@[expose] def minVal? : MinAVL κ β → Option β
  | .nil => none
  | .node _ _ m _ _ => some m

/-- Stored key set, inherited from `Cslib.DataStructure.AVLTree.elements`. -/
@[expose] def elements [LinearOrder κ] (t : MinAVL κ β) : Finset κ :=
  t.toAVLTree.elements

@[simp]
theorem toAVLTree_nil : toAVLTree (.nil : MinAVL κ β) = .nil := rfl

@[simp]
theorem toAVLTree_node (a : κ) (h : ℕ) (m : β) (l r : MinAVL κ β) :
    toAVLTree (.node a h m l r) = .node a h l.toAVLTree r.toAVLTree := rfl

@[simp]
theorem cachedHeight_eq_toAVLTree (t : MinAVL κ β) :
    t.cachedHeight = t.toAVLTree.cachedHeight := by
  cases t <;> rfl

@[simp]
theorem elements_nil [LinearOrder κ] : elements (.nil : MinAVL κ β) = ∅ := rfl

@[simp]
theorem elements_node [LinearOrder κ] (a : κ) (h : ℕ) (m : β) (l r : MinAVL κ β) :
    elements (.node a h m l r) = Insert.insert a (elements l ∪ elements r) := by
  simp [elements]

end Structure

section Operations

variable {κ : Type u} {β : Type v} [LinearOrder β]

/-- Minimum of `a` with an `Option β`. -/
@[expose] def minWithOpt (a : β) : Option β → β
  | none => a
  | some b => min a b

theorem some_minWithOpt (a : β) (o : Option β) :
    some (minWithOpt a o) = optMin (some a) o := by
  cases o <;> rfl

/-- Smart node constructor computing cached height and cached subtree minimum in `O(1)`. -/
@[expose] def mkNode (val : κ → β) (a : κ) (l r : MinAVL κ β) : MinAVL κ β :=
  .node a (1 + max l.cachedHeight r.cachedHeight)
    (minWithOpt (val a) (optMin l.minVal? r.minVal?)) l r

@[simp]
theorem toAVLTree_mkNode (val : κ → β) (a : κ) (l r : MinAVL κ β) :
    (mkNode val a l r).toAVLTree = AVLTree.mkNode a l.toAVLTree r.toAVLTree := by
  simp [mkNode, AVLTree.mkNode]

/-- Every node's cached `minVal` agrees with `optMin` of `val key`, left minimum, and right
minimum. -/
@[expose] def MinConsistent (val : κ → β) : MinAVL κ β → Prop
  | .nil => True
  | .node a _ m l r =>
    some m = optMin (some (val a)) (optMin l.minVal? r.minVal?) ∧
    MinConsistent val l ∧ MinConsistent val r

theorem minConsistent_mkNode {val : κ → β} {a : κ} {l r : MinAVL κ β}
    (hl : MinConsistent val l) (hr : MinConsistent val r) :
    MinConsistent val (mkNode val a l r) :=
  ⟨some_minWithOpt (val a) (optMin l.minVal? r.minVal?), hl, hr⟩

/-- Exact specification of a minimum value over a `Finset κ`. -/
@[expose] def IsMinOver (val : κ → β) (S : Finset κ) : Option β → Prop
  | none => S = ∅
  | some m => (∃ x ∈ S, val x = m) ∧ (∀ x ∈ S, m ≤ val x)

theorem isMinOver_unique {val : κ → β} {S : Finset κ} {o₁ o₂ : Option β}
    (h₁ : IsMinOver val S o₁) (h₂ : IsMinOver val S o₂) : o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some m₂ =>
      obtain ⟨⟨x, hx, _⟩, _⟩ := h₂
      rw [h₁] at hx
      simp at hx
  | some m₁ =>
    cases o₂ with
    | none =>
      obtain ⟨⟨x, hx, _⟩, _⟩ := h₁
      rw [h₂] at hx
      simp at hx
    | some m₂ =>
      obtain ⟨⟨x₁, hx₁, hfx₁⟩, hle₁⟩ := h₁
      obtain ⟨⟨x₂, hx₂, hfx₂⟩, hle₂⟩ := h₂
      congr 1
      exact le_antisymm (hfx₂ ▸ hle₁ x₂ hx₂) (hfx₁ ▸ hle₂ x₁ hx₁)

theorem isMinOver_empty (val : κ → β) : IsMinOver val (∅ : Finset κ) none := rfl

theorem isMinOver_singleton (val : κ → β) (a : κ) :
    IsMinOver val ({a} : Finset κ) (some (val a)) :=
  ⟨⟨a, Finset.mem_singleton_self a, rfl⟩, fun x hx => by
    rw [Finset.mem_singleton.mp hx]⟩

theorem isMinOver_union [DecidableEq κ] {val : κ → β} {S₁ S₂ : Finset κ} {o₁ o₂ : Option β}
    (h₁ : IsMinOver val S₁ o₁) (h₂ : IsMinOver val S₂ o₂) :
    IsMinOver val (S₁ ∪ S₂) (optMin o₁ o₂) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none =>
      simp only [optMin_none_left, IsMinOver] at h₁ h₂ ⊢
      simp [h₁, h₂]
    | some m₂ =>
      simp only [optMin_none_left, IsMinOver] at h₁ h₂ ⊢
      simpa [h₁] using h₂
  | some m₁ =>
    cases o₂ with
    | none =>
      simp only [optMin_none_right, IsMinOver] at h₁ h₂ ⊢
      simpa [h₂] using h₁
    | some m₂ =>
      obtain ⟨⟨x₁, hx₁, hfx₁⟩, hle₁⟩ := h₁
      obtain ⟨⟨x₂, hx₂, hfx₂⟩, hle₂⟩ := h₂
      simp only [optMin_some_some, IsMinOver]
      refine ⟨?_, fun x hx => ?_⟩
      · rcases le_total m₁ m₂ with h | h
        · rw [min_eq_left h]
          exact ⟨x₁, Finset.mem_union_left S₂ hx₁, hfx₁⟩
        · rw [min_eq_right h]
          exact ⟨x₂, Finset.mem_union_right S₁ hx₂, hfx₂⟩
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact le_trans (min_le_left _ _) (hle₁ x hx)
        · exact le_trans (min_le_right _ _) (hle₂ x hx)

theorem isMinOver_insert [DecidableEq κ] {val : κ → β} {a : κ} {S : Finset κ} {o : Option β}
    (h : IsMinOver val S o) :
    IsMinOver val (Insert.insert a S) (optMin (some (val a)) o) := by
  have hu := isMinOver_union (isMinOver_singleton val a) h
  rw [← Finset.insert_eq] at hu
  exact hu

/-- Under `MinConsistent val t`, `t.minVal?` is the exact minimum of `val` over `t.elements`. -/
theorem MinConsistent.isMinOver [LinearOrder κ] {val : κ → β} {t : MinAVL κ β}
    (hm : MinConsistent val t) :
    IsMinOver val (elements t) t.minVal? := by
  induction t with
  | nil => exact isMinOver_empty val
  | node a h m l r ihl ihr =>
    obtain ⟨heq, hml, hmr⟩ := hm
    rw [elements_node]
    change IsMinOver val (Insert.insert a (elements l ∪ elements r)) (some m)
    rw [heq]
    exact isMinOver_insert (isMinOver_union (ihl hml) (ihr hmr))

/-- Single right rotation preserving `MinConsistent` and matching `AVLTree.rotateRight`. -/
@[expose] def rotateRight (val : κ → β) (a : κ) : MinAVL κ β → MinAVL κ β → MinAVL κ β
  | .node la _ _ ll lr, r => mkNode val la ll (mkNode val a lr r)
  | .nil, r => mkNode val a .nil r

/-- Single left rotation preserving `MinConsistent` and matching `AVLTree.rotateLeft`. -/
@[expose] def rotateLeft (val : κ → β) (a : κ) (l : MinAVL κ β) : MinAVL κ β → MinAVL κ β
  | .node ra _ _ rl rr => mkNode val ra (mkNode val a l rl) rr
  | .nil => mkNode val a l .nil

theorem toAVLTree_rotateRight (val : κ → β) (a : κ) (l r : MinAVL κ β) :
    (rotateRight val a l r).toAVLTree = AVLTree.rotateRight a l.toAVLTree r.toAVLTree := by
  cases l <;> simp [rotateRight, AVLTree.rotateRight]

theorem toAVLTree_rotateLeft (val : κ → β) (a : κ) (l r : MinAVL κ β) :
    (rotateLeft val a l r).toAVLTree = AVLTree.rotateLeft a l.toAVLTree r.toAVLTree := by
  cases r <;> simp [rotateLeft, AVLTree.rotateLeft]

theorem minConsistent_rotateRight {val : κ → β} {a : κ} {l r : MinAVL κ β}
    (hl : MinConsistent val l) (hr : MinConsistent val r) :
    MinConsistent val (rotateRight val a l r) := by
  cases l with
  | nil => exact minConsistent_mkNode trivial hr
  | node _ _ _ _ _ => exact minConsistent_mkNode hl.2.1 (minConsistent_mkNode hl.2.2 hr)

theorem minConsistent_rotateLeft {val : κ → β} {a : κ} {l r : MinAVL κ β}
    (hl : MinConsistent val l) (hr : MinConsistent val r) :
    MinConsistent val (rotateLeft val a l r) := by
  cases r with
  | nil => exact minConsistent_mkNode hl trivial
  | node _ _ _ _ _ => exact minConsistent_mkNode (minConsistent_mkNode hl hr.2.1) hr.2.2

/-- AVL rebalancing combinator matching `Cslib.DataStructure.AVLTree.balance`. -/
@[expose] def balance (val : κ → β) (a : κ) (l r : MinAVL κ β) : MinAVL κ β :=
  if r.cachedHeight + 1 < l.cachedHeight then
    match l with
    | .nil => mkNode val a l r
    | .node la _ _ ll lr =>
      if lr.cachedHeight ≤ ll.cachedHeight then
        rotateRight val a l r
      else
        rotateRight val a (rotateLeft val la ll lr) r
  else if l.cachedHeight + 1 < r.cachedHeight then
    match r with
    | .nil => mkNode val a l r
    | .node ra _ _ rl rr =>
      if rl.cachedHeight ≤ rr.cachedHeight then
        rotateLeft val a l r
      else
        rotateLeft val a l (rotateRight val ra rl rr)
  else
    mkNode val a l r

theorem toAVLTree_balance (val : κ → β) (a : κ) (l r : MinAVL κ β) :
    (balance val a l r).toAVLTree = AVLTree.balance a l.toAVLTree r.toAVLTree := by
  unfold balance AVLTree.balance
  simp only [cachedHeight_eq_toAVLTree]
  split_ifs with h1 h2
  · cases l with
    | nil => simp [toAVLTree_mkNode]
    | node la lh lm ll lr =>
      simp only [toAVLTree_node]
      split_ifs
      · simpa [toAVLTree_node] using toAVLTree_rotateRight val a (.node la lh lm ll lr) r
      · rw [toAVLTree_rotateRight, toAVLTree_rotateLeft]
  · cases r with
    | nil => simp [toAVLTree_mkNode]
    | node ra rh rm rl rr =>
      simp only [toAVLTree_node]
      split_ifs
      · simpa [toAVLTree_node] using toAVLTree_rotateLeft val a l (.node ra rh rm rl rr)
      · rw [toAVLTree_rotateLeft, toAVLTree_rotateRight]
  · exact toAVLTree_mkNode val a l r

theorem minConsistent_balance {val : κ → β} {a : κ} {l r : MinAVL κ β}
    (hl : MinConsistent val l) (hr : MinConsistent val r) :
    MinConsistent val (balance val a l r) := by
  unfold balance
  split_ifs
  · cases l with
    | nil => exact minConsistent_mkNode trivial hr
    | node la _ _ ll lr =>
      dsimp only
      split_ifs
      · exact minConsistent_rotateRight hl hr
      · exact minConsistent_rotateRight (minConsistent_rotateLeft hl.2.1 hl.2.2) hr
  · cases r with
    | nil => exact minConsistent_mkNode hl trivial
    | node ra _ _ rl rr =>
      dsimp only
      split_ifs
      · exact minConsistent_rotateLeft hl hr
      · exact minConsistent_rotateLeft hl (minConsistent_rotateRight hr.2.1 hr.2.2)
  · exact minConsistent_mkNode hl hr

/-- Detach the leftmost key of a nonempty node while maintaining cached heights and minima. -/
@[expose] def splitMin (val : κ → β) (a : κ) : MinAVL κ β → MinAVL κ β → κ × MinAVL κ β
  | .nil, r => (a, r)
  | .node b _ _ ll lr, r =>
    let res := splitMin val b ll lr
    (res.1, balance val a res.2 r)

/-- Join children of a deleted node while maintaining cached heights and minima. -/
@[expose] def glue (val : κ → β) (l : MinAVL κ β) : MinAVL κ β → MinAVL κ β
  | .nil => l
  | .node b _ _ rl rr =>
    let res := splitMin val b rl rr
    balance val res.1 l res.2

theorem toAVLTree_splitMin (val : κ → β) (a : κ) (l r : MinAVL κ β) :
    (splitMin val a l r).1 = (AVLTree.splitMin a l.toAVLTree r.toAVLTree).1 ∧
    (splitMin val a l r).2.toAVLTree = (AVLTree.splitMin a l.toAVLTree r.toAVLTree).2 := by
  induction l generalizing a r with
  | nil => simp [splitMin, AVLTree.splitMin]
  | node b bh bm ll lr ihl _ =>
    obtain ⟨h1, h2⟩ := ihl b lr
    exact ⟨h1, by simp only [splitMin, AVLTree.splitMin, toAVLTree_node, toAVLTree_balance, h2]⟩

theorem minConsistent_splitMin {val : κ → β} {a : κ} {l r : MinAVL κ β}
    (hl : MinConsistent val l) (hr : MinConsistent val r) :
    MinConsistent val (splitMin val a l r).2 := by
  induction l generalizing a r with
  | nil => exact hr
  | node b _ _ ll lr ihl _ =>
    exact minConsistent_balance (ihl hl.2.1 hl.2.2) hr

theorem toAVLTree_glue (val : κ → β) (l r : MinAVL κ β) :
    (glue val l r).toAVLTree = AVLTree.glue l.toAVLTree r.toAVLTree := by
  cases r with
  | nil => rfl
  | node b bh bm rl rr =>
    obtain ⟨h1, h2⟩ := toAVLTree_splitMin val b rl rr
    simp only [glue, AVLTree.glue, toAVLTree_node, toAVLTree_balance, h1, h2]

theorem minConsistent_glue {val : κ → β} {l r : MinAVL κ β}
    (hl : MinConsistent val l) (hr : MinConsistent val r) :
    MinConsistent val (glue val l r) := by
  cases r with
  | nil => exact hl
  | node b _ _ rl rr => exact minConsistent_balance hl (minConsistent_splitMin hr.2.1 hr.2.2)

variable [LinearOrder κ]

/-- Full validity invariant: valid underlying `Cslib.DataStructure.AVLTree` and consistent cached
subtree minima. -/
@[expose] def Valid (val : κ → β) (t : MinAVL κ β) : Prop :=
  t.toAVLTree.Valid ∧ MinConsistent val t

/-- Empty tree is valid. -/
theorem valid_nil (val : κ → β) : Valid val (.nil : MinAVL κ β) :=
  ⟨AVLTree.valid_nil, trivial⟩

/-- Logarithmic height bound inherited directly from `Cslib.DataStructure.AVLTree`. -/
theorem Valid.cachedHeight_le_two_mul_log {val : κ → β} {t : MinAVL κ β} (hv : Valid val t) :
    t.cachedHeight ≤ 2 * Nat.log 2 ((elements t).card + 1) := by
  rw [cachedHeight_eq_toAVLTree]
  exact hv.1.cachedHeight_le_two_mul_log

/-- Insert `x` into a `MinAVL` tree, matching `Cslib.DataStructure.AVLTree.insert`. -/
@[expose] def insert (val : κ → β) (x : κ) : MinAVL κ β → MinAVL κ β
  | .nil => mkNode val x .nil .nil
  | .node a h m l r =>
    if x < a then balance val a (insert val x l) r
    else if a < x then balance val a l (insert val x r)
    else .node a h m l r

/-- Erase `x` from a `MinAVL` tree, matching `Cslib.DataStructure.AVLTree.erase`. -/
@[expose] def erase (val : κ → β) (x : κ) : MinAVL κ β → MinAVL κ β
  | .nil => .nil
  | .node a _ _ l r =>
    if x < a then balance val a (erase val x l) r
    else if a < x then balance val a l (erase val x r)
    else glue val l r

theorem toAVLTree_insert (val : κ → β) (x : κ) (t : MinAVL κ β) :
    (insert val x t).toAVLTree = AVLTree.insert x t.toAVLTree := by
  induction t with
  | nil => simp [insert, AVLTree.insert, toAVLTree_mkNode]
  | node a h m l r ihl ihr =>
    simp only [insert, AVLTree.insert, toAVLTree_node]
    split_ifs
    · rw [toAVLTree_balance, ihl]
    · rw [toAVLTree_balance, ihr]
    · rfl

theorem toAVLTree_erase (val : κ → β) (x : κ) (t : MinAVL κ β) :
    (erase val x t).toAVLTree = AVLTree.erase x t.toAVLTree := by
  induction t with
  | nil => rfl
  | node a h m l r ihl ihr =>
    simp only [erase, AVLTree.erase, toAVLTree_node]
    split_ifs
    · rw [toAVLTree_balance, ihl]
    · rw [toAVLTree_balance, ihr]
    · exact toAVLTree_glue val l r

theorem minConsistent_insert {val : κ → β} {t : MinAVL κ β} (hm : MinConsistent val t) (x : κ) :
    MinConsistent val (insert val x t) := by
  induction t with
  | nil => exact minConsistent_mkNode trivial trivial
  | node a h m l r ihl ihr =>
    simp only [insert]
    split_ifs
    · exact minConsistent_balance (ihl hm.2.1) hm.2.2
    · exact minConsistent_balance hm.2.1 (ihr hm.2.2)
    · exact hm

theorem minConsistent_erase {val : κ → β} {t : MinAVL κ β} (hm : MinConsistent val t) (x : κ) :
    MinConsistent val (erase val x t) := by
  induction t with
  | nil => trivial
  | node a h m l r ihl ihr =>
    simp only [erase]
    split_ifs
    · exact minConsistent_balance (ihl hm.2.1) hm.2.2
    · exact minConsistent_balance hm.2.1 (ihr hm.2.2)
    · exact minConsistent_glue hm.2.1 hm.2.2

/-- Insertion preserves `Valid`. -/
theorem valid_insert {val : κ → β} {t : MinAVL κ β} (hv : Valid val t) (x : κ) :
    Valid val (insert val x t) :=
  ⟨by rw [toAVLTree_insert]; exact AVLTree.valid_insert hv.1 x, minConsistent_insert hv.2 x⟩

/-- Deletion preserves `Valid`. -/
theorem valid_erase {val : κ → β} {t : MinAVL κ β} (hv : Valid val t) (x : κ) :
    Valid val (erase val x t) :=
  ⟨by rw [toAVLTree_erase]; exact AVLTree.valid_erase hv.1 x, minConsistent_erase hv.2 x⟩

/-- Insertion adds `x` to `elements t`. -/
theorem elements_insert (val : κ → β) (x : κ) (t : MinAVL κ β) :
    elements (insert val x t) = Insert.insert x (elements t) := by
  simp only [elements, toAVLTree_insert, AVLTree.elements_insert]

/-- Deletion removes `x` from `elements t`. -/
theorem elements_erase {val : κ → β} {t : MinAVL κ β} (hv : Valid val t) (x : κ) :
    elements (erase val x t) = (elements t).erase x := by
  simp only [elements, toAVLTree_erase, AVLTree.elements_erase hv.1.ordered]

/-- Internal-node visit count of `insert`, inherited from `AVLTree.searchVisits`. -/
@[expose] def insertVisits (x : κ) (t : MinAVL κ β) : ℕ :=
  AVLTree.searchVisits x t.toAVLTree + 1

/-- Internal-node visit count of `erase`, inherited from `AVLTree.eraseVisits`. -/
@[expose] def eraseVisits (x : κ) (t : MinAVL κ β) : ℕ :=
  AVLTree.eraseVisits x t.toAVLTree + 1

/-- Insertion visits at most `2 * Nat.log 2 ((elements t).card + 1) + 1` nodes. -/
theorem insertVisits_le {val : κ → β} {t : MinAVL κ β} (hv : Valid val t) (x : κ) :
    insertVisits x t ≤ 2 * Nat.log 2 ((elements t).card + 1) + 1 := by
  have h1 := AVLTree.searchVisits_le_cachedHeight hv.1.heightConsistent x
  have h2 := hv.1.cachedHeight_le_two_mul_log
  unfold insertVisits elements
  omega

/-- Deletion visits at most `2 * Nat.log 2 ((elements t).card + 1) + 1` nodes. -/
theorem eraseVisits_le {val : κ → β} {t : MinAVL κ β} (hv : Valid val t) (x : κ) :
    eraseVisits x t ≤ 2 * Nat.log 2 ((elements t).card + 1) + 1 := by
  have h1 := AVLTree.eraseVisits_le_cachedHeight hv.1.heightConsistent x
  have h2 := hv.1.cachedHeight_le_two_mul_log
  unfold eraseVisits elements
  omega

/-! ### Monotone Suffix, Antitone Prefix, and Range Minimum Queries -/

/-- Suffix minimum over all keys satisfying a monotone predicate `P : κ → Prop`, returning
`(answer, visits)`. Descends along a single root-to-leaf path in `≤ t.cachedHeight + 1` visits. -/
@[expose] def suffixMinPred (val : κ → β) (P : κ → Prop) [DecidablePred P] :
    MinAVL κ β → Option β × ℕ
  | .nil => (none, 1)
  | .node a _ _ l r =>
    if P a then
      let res := suffixMinPred val P l
      (optMin res.1 (optMin (some (val a)) r.minVal?), res.2 + 1)
    else
      let res := suffixMinPred val P r
      (res.1, res.2 + 1)

/-- Prefix minimum over all keys satisfying an antitone predicate `Q : κ → Prop`, returning
`(answer, visits)`. Descends along a single root-to-leaf path in `≤ t.cachedHeight + 1` visits. -/
@[expose] def prefixMinPred (val : κ → β) (Q : κ → Prop) [DecidablePred Q] :
    MinAVL κ β → Option β × ℕ
  | .nil => (none, 1)
  | .node a _ _ l r =>
    if Q a then
      let res := prefixMinPred val Q r
      (optMin (optMin l.minVal? (some (val a))) res.1, res.2 + 1)
    else
      let res := prefixMinPred val Q l
      (res.1, res.2 + 1)

/-- Two-sided range minimum over all keys satisfying `L x ∧ U x` for monotone `L` and antitone `U`,
returning `(answer, visits)`. Visits at most `2 * t.cachedHeight + 2` nodes. -/
@[expose] def rangeMinPred (val : κ → β) (L U : κ → Prop) [DecidablePred L] [DecidablePred U] :
    MinAVL κ β → Option β × ℕ
  | .nil => (none, 1)
  | .node a _ _ l r =>
    if L a then
      if U a then
        let lres := suffixMinPred val L l
        let rres := prefixMinPred val U r
        (optMin lres.1 (optMin (some (val a)) rres.1), lres.2 + rres.2 + 1)
      else
        let res := rangeMinPred val L U l
        (res.1, res.2 + 1)
    else
      let res := rangeMinPred val L U r
      (res.1, res.2 + 1)

omit [LinearOrder κ] in
private theorem filter_insert_union [DecidableEq κ] (P : κ → Prop) [DecidablePred P]
    (a : κ) (s₁ s₂ : Finset κ) :
    (Insert.insert a (s₁ ∪ s₂)).filter P =
      (if P a then Insert.insert a (s₁.filter P ∪ s₂.filter P)
       else s₁.filter P ∪ s₂.filter P) := by
  ext x
  by_cases hPa : P a
  · simp only [hPa, ↓reduceIte, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | h | h, hPx⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨h, hPx⟩)
      · exact Or.inr (Or.inr ⟨h, hPx⟩)
    · rintro (rfl | ⟨h, hPx⟩ | ⟨h, hPx⟩)
      · exact ⟨Or.inl rfl, hPa⟩
      · exact ⟨Or.inr (Or.inl h), hPx⟩
      · exact ⟨Or.inr (Or.inr h), hPx⟩
  · simp only [hPa, ↓reduceIte, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | h | h, hPx⟩
      · exact absurd hPx hPa
      · exact Or.inl ⟨h, hPx⟩
      · exact Or.inr ⟨h, hPx⟩
    · rintro (⟨h, hPx⟩ | ⟨h, hPx⟩)
      · exact ⟨Or.inr (Or.inl h), hPx⟩
      · exact ⟨Or.inr (Or.inr h), hPx⟩

/-- Correctness and `O(height)` visit bound for `suffixMinPred`. -/
theorem suffixMinPred_spec {val : κ → β} {P : κ → Prop} [DecidablePred P]
    (hmono : ∀ ⦃x y : κ⦄, x ≤ y → P x → P y)
    {t : MinAVL κ β} (hv : Valid val t) :
    IsMinOver val ((elements t).filter P) (suffixMinPred val P t).1 ∧
    (suffixMinPred val P t).2 ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => exact ⟨isMinOver_empty val, by simp [suffixMinPred, cachedHeight]⟩
  | node a h m l r ihl ihr =>
    obtain ⟨⟨⟨hol, hor, hl_a, ha_r⟩, ⟨hh, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩, ⟨_, hml, hmr⟩⟩ := hv
    have hvl : Valid val l := ⟨⟨hol, hcl, hbl⟩, hml⟩
    have hvr : Valid val r := ⟨⟨hor, hcr, hbr⟩, hmr⟩
    simp only [suffixMinPred, cachedHeight]
    split_ifs with hPa
    · obtain ⟨hminl, hcostl⟩ := ihl hvl
      have hr_all : (elements r).filter P = elements r := by
        rw [Finset.filter_eq_self]
        intro x hx
        exact hmono (le_of_lt (ha_r x hx)) hPa
      have hminr : IsMinOver val ((elements r).filter P) r.minVal? := by
        rw [hr_all]; exact hmr.isMinOver
      have hcomb := isMinOver_union hminl (isMinOver_insert (a := a) hminr)
      have hset : (elements (.node a h m l r)).filter P =
          (elements l).filter P ∪ Insert.insert a ((elements r).filter P) := by
        rw [elements_node, filter_insert_union]
        simp only [hPa, ↓reduceIte]
        ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      rw [hset]
      refine ⟨hcomb, ?_⟩
      rw [cachedHeight_eq_toAVLTree] at hcostl
      omega
    · obtain ⟨hminr, hcostr⟩ := ihr hvr
      have hl_none : (elements l).filter P = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hPx
        exact hPa (hmono (le_of_lt (hl_a x hx)) hPx)
      have hset : (elements (.node a h m l r)).filter P = (elements r).filter P := by
        rw [elements_node, filter_insert_union]
        simp only [hPa, ↓reduceIte, hl_none, Finset.empty_union]
      rw [hset]
      refine ⟨hminr, ?_⟩
      rw [cachedHeight_eq_toAVLTree] at hcostr
      omega

/-- Correctness and `O(height)` visit bound for `prefixMinPred`. -/
theorem prefixMinPred_spec {val : κ → β} {Q : κ → Prop} [DecidablePred Q]
    (hanti : ∀ ⦃x y : κ⦄, x ≤ y → Q y → Q x)
    {t : MinAVL κ β} (hv : Valid val t) :
    IsMinOver val ((elements t).filter Q) (prefixMinPred val Q t).1 ∧
    (prefixMinPred val Q t).2 ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => exact ⟨isMinOver_empty val, by simp [prefixMinPred, cachedHeight]⟩
  | node a h m l r ihl ihr =>
    obtain ⟨⟨⟨hol, hor, hl_a, ha_r⟩, ⟨hh, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩, ⟨_, hml, hmr⟩⟩ := hv
    have hvl : Valid val l := ⟨⟨hol, hcl, hbl⟩, hml⟩
    have hvr : Valid val r := ⟨⟨hor, hcr, hbr⟩, hmr⟩
    simp only [prefixMinPred, cachedHeight]
    split_ifs with hQa
    · obtain ⟨hminr, hcostr⟩ := ihr hvr
      have hl_all : (elements l).filter Q = elements l := by
        rw [Finset.filter_eq_self]
        intro x hx
        exact hanti (le_of_lt (hl_a x hx)) hQa
      have hminl : IsMinOver val ((elements l).filter Q) l.minVal? := by
        rw [hl_all]; exact hml.isMinOver
      have hcomb := isMinOver_union (isMinOver_union hminl (isMinOver_singleton val a)) hminr
      have hset : (elements (.node a h m l r)).filter Q =
          ((elements l).filter Q ∪ {a}) ∪ (elements r).filter Q := by
        rw [elements_node, filter_insert_union]
        simp only [hQa, ↓reduceIte]
        ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
      rw [hset]
      refine ⟨hcomb, ?_⟩
      rw [cachedHeight_eq_toAVLTree] at hcostr
      omega
    · obtain ⟨hminl, hcostl⟩ := ihl hvl
      have hr_none : (elements r).filter Q = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hQx
        exact hQa (hanti (le_of_lt (ha_r x hx)) hQx)
      have hset : (elements (.node a h m l r)).filter Q = (elements l).filter Q := by
        rw [elements_node, filter_insert_union]
        simp only [hQa, ↓reduceIte, hr_none, Finset.union_empty]
      rw [hset]
      refine ⟨hminl, ?_⟩
      rw [cachedHeight_eq_toAVLTree] at hcostl
      omega

/-- Correctness and `O(height)` visit bound for two-sided `rangeMinPred`. -/
theorem rangeMinPred_spec {val : κ → β} {L U : κ → Prop} [DecidablePred L] [DecidablePred U]
    (hL : ∀ ⦃x y : κ⦄, x ≤ y → L x → L y)
    (hU : ∀ ⦃x y : κ⦄, x ≤ y → U y → U x)
    {t : MinAVL κ β} (hv : Valid val t) :
    IsMinOver val ((elements t).filter (fun x => L x ∧ U x)) (rangeMinPred val L U t).1 ∧
    (rangeMinPred val L U t).2 ≤ 2 * t.cachedHeight + 2 := by
  induction t with
  | nil => exact ⟨isMinOver_empty val, by simp [rangeMinPred, cachedHeight]⟩
  | node a h m l r ihl ihr =>
    obtain ⟨⟨⟨hol, hor, hl_a, ha_r⟩, ⟨hh, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩, ⟨_, hml, hmr⟩⟩ := hv
    have hvl : Valid val l := ⟨⟨hol, hcl, hbl⟩, hml⟩
    have hvr : Valid val r := ⟨⟨hor, hcr, hbr⟩, hmr⟩
    simp only [rangeMinPred, cachedHeight]
    split_ifs with hLa hUa
    · obtain ⟨hminl, hcostl⟩ := suffixMinPred_spec hL hvl
      obtain ⟨hminr, hcostr⟩ := prefixMinPred_spec hU hvr
      have hl_eq : (elements l).filter (fun x => L x ∧ U x) = (elements l).filter L := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx, hLx, _⟩ => ⟨hx, hLx⟩,
          fun ⟨hx, hLx⟩ => ⟨hx, hLx, hU (le_of_lt (hl_a x hx)) hUa⟩⟩
      have hr_eq : (elements r).filter (fun x => L x ∧ U x) = (elements r).filter U := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx, _, hUx⟩ => ⟨hx, hUx⟩,
          fun ⟨hx, hUx⟩ => ⟨hx, hL (le_of_lt (ha_r x hx)) hLa, hUx⟩⟩
      have hcomb := isMinOver_union hminl (isMinOver_insert (a := a) hminr)
      have hset : (elements (.node a h m l r)).filter (fun x => L x ∧ U x) =
          (elements l).filter L ∪ Insert.insert a ((elements r).filter U) := by
        rw [← hl_eq, ← hr_eq, elements_node, filter_insert_union]
        simp only [hLa, hUa, and_self, ↓reduceIte]
        ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      rw [hset]
      refine ⟨hcomb, ?_⟩
      rw [cachedHeight_eq_toAVLTree] at hcostl hcostr
      omega
    · obtain ⟨hminl, hcostl⟩ := ihl hvl
      have hset : (elements (.node a h m l r)).filter (fun x => L x ∧ U x) =
          (elements l).filter (fun x => L x ∧ U x) := by
        ext x
        simp only [elements_node, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hl | hr, hLx, hUx⟩
          · exact absurd hUx hUa
          · exact ⟨hl, hLx, hUx⟩
          · exact absurd (hU (le_of_lt (ha_r x hr)) hUx) hUa
        · rintro ⟨hl, hLx, hUx⟩
          exact ⟨Or.inr (Or.inl hl), hLx, hUx⟩
      rw [hset]
      refine ⟨hminl, ?_⟩
      rw [cachedHeight_eq_toAVLTree] at hcostl
      omega
    · obtain ⟨hminr, hcostr⟩ := ihr hvr
      have hset : (elements (.node a h m l r)).filter (fun x => L x ∧ U x) =
          (elements r).filter (fun x => L x ∧ U x) := by
        ext x
        simp only [elements_node, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨rfl | hl | hr, hLx, hUx⟩
          · exact absurd hLx hLa
          · exact absurd (hL (le_of_lt (hl_a x hl)) hLx) hLa
          · exact ⟨hr, hLx, hUx⟩
        · rintro ⟨hr, hLx, hUx⟩
          exact ⟨Or.inr (Or.inr hr), hLx, hUx⟩
      rw [hset]
      refine ⟨hminr, ?_⟩
      rw [cachedHeight_eq_toAVLTree] at hcostr
      omega

end Operations

end MinAVL

/-! ### Dynamic Interval `LC` & Earliest-Interval Index (`IntervalMinTree`) -/

section IntervalIndex

/-- Dynamic balanced BST storing intervals keyed by `StartOrd α` and augmented with the minimum
interval under finish-first order `Interval α`. -/
abbrev IntervalMinTree (α : Type u) [LinearOrder α] :=
  MinAVL (StartOrd α) (Interval α)

variable {α : Type u} [LinearOrder α]

namespace IntervalMinTree

/-- The set of intervals stored in an `IntervalMinTree`. -/
@[expose] def intervalSet (t : IntervalMinTree α) : Finset (Interval α) :=
  (MinAVL.elements t).image StartOrd.val

/-- Validity of an `IntervalMinTree`. -/
@[expose] def Valid (t : IntervalMinTree α) : Prop :=
  MinAVL.Valid StartOrd.val t

/-- Empty `IntervalMinTree`. -/
@[expose] def empty : IntervalMinTree α := .nil

theorem valid_empty : Valid (empty : IntervalMinTree α) :=
  MinAVL.valid_nil StartOrd.val

@[simp]
theorem intervalSet_empty : intervalSet (empty : IntervalMinTree α) = ∅ := by
  simp [intervalSet, empty]

theorem card_elements_eq (t : IntervalMinTree α) :
    (MinAVL.elements t).card = (intervalSet t).card := by
  unfold intervalSet
  symm
  exact Finset.card_image_of_injective _ (fun a b h => StartOrd.ext h)

/-- Insert an interval `I` into an `IntervalMinTree`. -/
@[expose] def insert (I : Interval α) (t : IntervalMinTree α) : IntervalMinTree α :=
  MinAVL.insert StartOrd.val ⟨I⟩ t

/-- Erase an interval `I` from an `IntervalMinTree`. -/
@[expose] def erase (I : Interval α) (t : IntervalMinTree α) : IntervalMinTree α :=
  MinAVL.erase StartOrd.val ⟨I⟩ t

theorem valid_insert {t : IntervalMinTree α} (hv : Valid t) (I : Interval α) :
    Valid (insert I t) :=
  MinAVL.valid_insert hv ⟨I⟩

theorem valid_erase {t : IntervalMinTree α} (hv : Valid t) (I : Interval α) :
    Valid (erase I t) :=
  MinAVL.valid_erase hv ⟨I⟩

theorem intervalSet_insert (I : Interval α) (t : IntervalMinTree α) :
    intervalSet (insert I t) = Insert.insert I (intervalSet t) := by
  simp [intervalSet, insert, MinAVL.elements_insert]

theorem intervalSet_erase {t : IntervalMinTree α} (hv : Valid t) (I : Interval α) :
    intervalSet (erase I t) = (intervalSet t).erase I := by
  unfold intervalSet erase
  rw [MinAVL.elements_erase hv ⟨I⟩]
  ext J
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨hne, hmem⟩, rfl⟩
    exact ⟨fun heq => hne (StartOrd.ext heq), x, hmem, rfl⟩
  · rintro ⟨hne, x, hmem, rfl⟩
    exact ⟨x, ⟨fun heq => hne (congrArg StartOrd.val heq), hmem⟩, rfl⟩

/-- `earliestInterval` characterization via `MinAVL.IsMinOver`. -/
theorem earliestInterval_eq_of_isMinOver {S : Finset (StartOrd α)} {o : Option (Interval α)}
    (h : MinAVL.IsMinOver StartOrd.val S o) :
    o = earliestInterval (S.image StartOrd.val) := by
  cases o with
  | none =>
    simp only [MinAVL.IsMinOver] at h
    rw [h, Finset.image_empty]
    symm
    exact earliestInterval_eq_none_iff.mpr rfl
  | some m =>
    obtain ⟨⟨x, hx, rfl⟩, hle⟩ := h
    have hne : (S.image StartOrd.val).Nonempty := ⟨x.val, Finset.mem_image_of_mem _ hx⟩
    rw [earliestInterval_of_nonempty hne]
    congr 1
    apply le_antisymm
    · have hmin_mem : (S.image StartOrd.val).min' hne ∈ S.image StartOrd.val :=
        Finset.min'_mem _ hne
      obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hmin_mem
      exact hy_eq ▸ hle y hy
    · exact Finset.min'_le _ x.val (Finset.mem_image_of_mem _ hx)

/-- `O(1)` query returning `earliestInterval (intervalSet t)`. -/
@[expose] def queryEarliest (t : IntervalMinTree α) : Option (Interval α) :=
  t.minVal?

theorem queryEarliest_eq {t : IntervalMinTree α} (hv : Valid t) :
    queryEarliest t = earliestInterval (intervalSet t) :=
  earliestInterval_eq_of_isMinOver hv.2.isMinOver

/-- `O(log n)` query returning `(earliestInterval {J ∈ S | x ≤ J.start}, visits)`. -/
@[expose] def queryEarliestStartingGe (x : α) (t : IntervalMinTree α) :
    Option (Interval α) × ℕ :=
  MinAVL.suffixMinPred StartOrd.val (fun J : StartOrd α => x ≤ J.val.start) t

/-- `O(log n)` query returning `(leftmostCompatible (intervalSet t) I, visits)`. -/
@[expose] def queryLC (I : Interval α) (t : IntervalMinTree α) :
    Option (Interval α) × ℕ :=
  queryEarliestStartingGe I.finish t

private theorem start_le_of_startOrd_le {a b : StartOrd α} (h : a ≤ b) :
    a.val.start ≤ b.val.start := by
  rcases h with h | ⟨hs, _⟩
  · exact le_of_lt h
  · exact le_of_eq hs

/-- Correctness and `O(log n)` visit bound for `queryEarliestStartingGe`. -/
theorem queryEarliestStartingGe_spec (x : α) {t : IntervalMinTree α} (hv : Valid t) :
    (queryEarliestStartingGe x t).1 =
      earliestInterval ((intervalSet t).filter (fun J => x ≤ J.start)) ∧
    (queryEarliestStartingGe x t).2 ≤ 2 * Nat.log 2 ((intervalSet t).card + 1) + 1 := by
  have hmono : ∀ ⦃a b : StartOrd α⦄, a ≤ b → x ≤ a.val.start → x ≤ b.val.start :=
    fun _ _ hab hxa => le_trans hxa (start_le_of_startOrd_le hab)
  obtain ⟨hmin, hcost⟩ := MinAVL.suffixMinPred_spec hmono hv
  have himg : ((MinAVL.elements t).filter (fun J : StartOrd α => x ≤ J.val.start)).image
      StartOrd.val = (intervalSet t).filter (fun J => x ≤ J.start) := by
    ext J
    simp only [intervalSet, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, hxa⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hxa⟩
    · rintro ⟨⟨a, ha, rfl⟩, hxa⟩
      exact ⟨a, ⟨ha, hxa⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← himg]
    exact earliestInterval_eq_of_isMinOver hmin
  · have hh := hv.cachedHeight_le_two_mul_log
    rw [card_elements_eq] at hh
    unfold queryEarliestStartingGe
    omega

/-- Correctness and `O(log n)` visit bound for dynamic `leftmostCompatible` (`queryLC`). -/
theorem queryLC_spec (I : Interval α) {t : IntervalMinTree α} (hv : Valid t) :
    (queryLC I t).1 = leftmostCompatible (intervalSet t) I ∧
    (queryLC I t).2 ≤ 2 * Nat.log 2 ((intervalSet t).card + 1) + 1 :=
  queryEarliestStartingGe_spec I.finish hv

/-- `O(log n)` query returning `(earliestInterval {J ∈ S | x < J.start}, visits)`. -/
@[expose] def queryEarliestStartingGt (x : α) (t : IntervalMinTree α) :
    Option (Interval α) × ℕ :=
  MinAVL.suffixMinPred StartOrd.val (fun J : StartOrd α => x < J.val.start) t

/-- Correctness and `O(log n)` visit bound for `queryEarliestStartingGt`. -/
theorem queryEarliestStartingGt_spec (x : α) {t : IntervalMinTree α} (hv : Valid t) :
    (queryEarliestStartingGt x t).1 =
      earliestInterval ((intervalSet t).filter (fun J => x < J.start)) ∧
    (queryEarliestStartingGt x t).2 ≤ 2 * Nat.log 2 ((intervalSet t).card + 1) + 1 := by
  have hmono : ∀ ⦃a b : StartOrd α⦄, a ≤ b → x < a.val.start → x < b.val.start :=
    fun _ _ hab hxa => lt_of_lt_of_le hxa (start_le_of_startOrd_le hab)
  obtain ⟨hmin, hcost⟩ := MinAVL.suffixMinPred_spec hmono hv
  have himg : ((MinAVL.elements t).filter (fun J : StartOrd α => x < J.val.start)).image
      StartOrd.val = (intervalSet t).filter (fun J => x < J.start) := by
    ext J
    simp only [intervalSet, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, hxa⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hxa⟩
    · rintro ⟨⟨a, ha, rfl⟩, hxa⟩
      exact ⟨a, ⟨ha, hxa⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← himg]
    exact earliestInterval_eq_of_isMinOver hmin
  · have hh := hv.cachedHeight_le_two_mul_log
    rw [card_elements_eq] at hh
    unfold queryEarliestStartingGt
    omega

/-- `O(log n)` query returning `(earliestInterval {J ∈ S | lo ≤ J.start ∧ J.start ≤ hi}, visits)`.
-/
@[expose] def queryEarliestStartingInRange (lo hi : α) (t : IntervalMinTree α) :
    Option (Interval α) × ℕ :=
  MinAVL.rangeMinPred StartOrd.val
    (fun J : StartOrd α => lo ≤ J.val.start) (fun J : StartOrd α => J.val.start ≤ hi) t

/-- Correctness and `O(log n)` visit bound for `queryEarliestStartingInRange`. -/
theorem queryEarliestStartingInRange_spec (lo hi : α) {t : IntervalMinTree α} (hv : Valid t) :
    (queryEarliestStartingInRange lo hi t).1 =
      earliestInterval ((intervalSet t).filter (fun J => lo ≤ J.start ∧ J.start ≤ hi)) ∧
    (queryEarliestStartingInRange lo hi t).2 ≤ 4 * Nat.log 2 ((intervalSet t).card + 1) + 2 := by
  have hL : ∀ ⦃a b : StartOrd α⦄, a ≤ b → lo ≤ a.val.start → lo ≤ b.val.start :=
    fun _ _ hab h => le_trans h (start_le_of_startOrd_le hab)
  have hU : ∀ ⦃a b : StartOrd α⦄, a ≤ b → b.val.start ≤ hi → a.val.start ≤ hi :=
    fun _ _ hab h => le_trans (start_le_of_startOrd_le hab) h
  obtain ⟨hmin, hcost⟩ := MinAVL.rangeMinPred_spec hL hU hv
  have himg : ((MinAVL.elements t).filter
      (fun J : StartOrd α => lo ≤ J.val.start ∧ J.val.start ≤ hi)).image StartOrd.val =
      (intervalSet t).filter (fun J => lo ≤ J.start ∧ J.start ≤ hi) := by
    ext J
    simp only [intervalSet, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, h⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, h⟩
    · rintro ⟨⟨a, ha, rfl⟩, h⟩
      exact ⟨a, ⟨ha, h⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← himg]
    exact earliestInterval_eq_of_isMinOver hmin
  · have hh := hv.cachedHeight_le_two_mul_log
    rw [card_elements_eq] at hh
    unfold queryEarliestStartingInRange
    omega

end IntervalMinTree

end IntervalIndex

end Papers.arxiv_2203_14310
