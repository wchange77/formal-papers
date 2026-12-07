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

public import CslibFrontier.DataStructure.AVLTree.Basic
public import Mathlib.Algebra.Order.Group.Int

/-!
# Join-Based Augmented AVL Sequence Trees (`SeqAVL`)

This module implements an executable join-based AVL sequence tree `SeqAVL τ` storing an arbitrary
sequence `toList : List τ` augmented with:
* `cachedHeight : ℕ` (AVL height),
* `size : ℕ` (subtree length),
* `sumDelta : ℤ` (sum of integer weights `δ : τ → ℤ`, e.g. `+1`/`-1` on Euler-tour enter/exit
  tokens), and
* `minPref : ℤ` (minimum prefix sum over `0 ≤ i ≤ size`).

Every tree projects structurally via `toUnitAVL : SeqAVL τ → Cslib.DataStructure.AVLTree Unit`,
inheriting AVL rebalancing (`AVLTree.balanced_and_height_balance`) and the Fibonacci height bound
`t.cachedHeight ≤ 2 * Nat.log 2 (t.size + 1)` directly from `Cslib.DataStructure.AVLTree`.

We prove exact correctness and `O(height) = O(log n)` node-visit bounds for:
* `joinWithCost` and `concatWithCost` (Adams/Blelloch–Ferizovic–Sun AVL join),
* `splitAtWithCost` (with exact telescoping bound `visits ≤ 4 * t.cachedHeight + 1`),
* `prefixSumAtWithCost` (depth / prefix-sum query in `≤ t.cachedHeight + 1` visits),
* `findLastPrefixLeWithCost` (rightmost prefix with sum `≤ target`, enabling `O(log n)` level
  ancestor queries on Euler-tour greedy trees), and
* `moveRangeWithCost` (cutting and pasting a contiguous Euler-tour range in `O(log n)` visits,
  used in §2.2–2.4 and Remark 9 for bulk subtree reparenting).
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

universe u

/-! ### Prefix-Sum Minimum Specification on Lists -/

/-- Minimum prefix sum of an integer list over all prefixes `0 ≤ i ≤ xs.length` (including the
empty prefix `0`). -/
@[expose] def listMinPref : List ℤ → ℤ
  | [] => 0
  | x :: xs => min 0 (x + listMinPref xs)

theorem listMinPref_le_zero (xs : List ℤ) : listMinPref xs ≤ 0 := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs => exact min_le_left 0 _

theorem listMinPref_le_sum (xs : List ℤ) : listMinPref xs ≤ xs.sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [listMinPref, List.sum_cons]
    exact le_trans (min_le_right _ _) (by omega)

theorem listMinPref_append (xs ys : List ℤ) :
    listMinPref (xs ++ ys) = min (listMinPref xs) (xs.sum + listMinPref ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, listMinPref, List.sum_nil, zero_add]
    exact (min_eq_right (listMinPref_le_zero ys)).symm
  | cons x xs ih =>
    simp only [List.cons_append, listMinPref, List.sum_cons, ih]
    omega

theorem listMinPref_append_cons (xs : List ℤ) (a : ℤ) (ys : List ℤ) :
    listMinPref (xs ++ a :: ys) = min (listMinPref xs) (xs.sum + a + listMinPref ys) := by
  rw [listMinPref_append]
  have hle := listMinPref_le_sum xs
  simp only [listMinPref]
  omega

theorem listMinPref_le_take (xs : List ℤ) (k : ℕ) :
    listMinPref xs ≤ (xs.take k).sum := by
  have hsplit : xs.take k ++ xs.drop k = xs := List.take_append_drop k xs
  conv_lhs => rw [← hsplit]
  rw [listMinPref_append]
  exact le_trans (min_le_left _ _) (listMinPref_le_sum (xs.take k))

theorem exists_take_eq_listMinPref (xs : List ℤ) :
    ∃ k ≤ xs.length, (xs.take k).sum = listMinPref xs := by
  induction xs with
  | nil => exact ⟨0, le_rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨k, hkl, hkeq⟩ := ih
    simp only [listMinPref]
    rcases le_total 0 (x + listMinPref xs) with h | h
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp [min_eq_left h]
    · refine ⟨k + 1, Nat.succ_le_succ hkl, ?_⟩
      simp [List.take_succ_cons, List.sum_cons, hkeq, min_eq_right h]

/-! ### Augmented Sequence AVL Tree -/

/-- Join-based AVL sequence tree storing entries `τ` with cached height, size, weight sum, and
minimum prefix sum. -/
inductive SeqAVL (τ : Type u) where
  /-- Empty sequence tree. -/
  | nil : SeqAVL τ
  /-- Internal node storing entry, cached height, subtree size, weight sum, minimum prefix sum,
  and children. -/
  | node (val : τ) (cachedHeight : ℕ) (size : ℕ) (sumDelta : ℤ) (minPref : ℤ)
      (left : SeqAVL τ) (right : SeqAVL τ) : SeqAVL τ
  deriving DecidableEq

namespace SeqAVL

section Structure

variable {τ : Type u}

/-- Forget entries and augmentations, keeping AVL shape as `Cslib.DataStructure.AVLTree Unit`. -/
@[expose] def toUnitAVL : SeqAVL τ → AVLTree Unit
  | .nil => .nil
  | .node _ h _ _ _ l r => .node () h l.toUnitAVL r.toUnitAVL

/-- In-order sequence represented by the tree. -/
@[expose] def toList : SeqAVL τ → List τ
  | .nil => []
  | .node a _ _ _ _ l r => l.toList ++ a :: r.toList

/-- Cached AVL height in `O(1)`. -/
@[expose] def cachedHeight : SeqAVL τ → ℕ
  | .nil => 0
  | .node _ h _ _ _ _ _ => h

/-- Cached sequence length in `O(1)`. -/
@[expose] def size : SeqAVL τ → ℕ
  | .nil => 0
  | .node _ _ s _ _ _ _ => s

/-- Cached total weight sum in `O(1)`. -/
@[expose] def sumDelta : SeqAVL τ → ℤ
  | .nil => 0
  | .node _ _ _ sd _ _ _ => sd

/-- Cached minimum prefix sum in `O(1)`. -/
@[expose] def minPref : SeqAVL τ → ℤ
  | .nil => 0
  | .node _ _ _ _ mp _ _ => mp

@[simp]
theorem toUnitAVL_nil : toUnitAVL (.nil : SeqAVL τ) = .nil := rfl

@[simp]
theorem toUnitAVL_node (a : τ) (h s : ℕ) (sd mp : ℤ) (l r : SeqAVL τ) :
    toUnitAVL (.node a h s sd mp l r) = .node () h l.toUnitAVL r.toUnitAVL := rfl

@[simp]
theorem cachedHeight_eq_toUnitAVL (t : SeqAVL τ) :
    t.cachedHeight = t.toUnitAVL.cachedHeight := by
  cases t <;> rfl

@[simp] theorem toList_nil : toList (.nil : SeqAVL τ) = [] := rfl
@[simp] theorem toList_node (a : τ) (h s : ℕ) (sd mp : ℤ) (l r : SeqAVL τ) :
    toList (.node a h s sd mp l r) = l.toList ++ a :: r.toList := rfl
@[simp] theorem cachedHeight_nil : cachedHeight (.nil : SeqAVL τ) = 0 := rfl
@[simp] theorem cachedHeight_node (a : τ) (h s : ℕ) (sd mp : ℤ) (l r : SeqAVL τ) :
    cachedHeight (.node a h s sd mp l r) = h := rfl
@[simp] theorem size_nil : size (.nil : SeqAVL τ) = 0 := rfl
@[simp] theorem size_node (a : τ) (h s : ℕ) (sd mp : ℤ) (l r : SeqAVL τ) :
    size (.node a h s sd mp l r) = s := rfl
@[simp] theorem sumDelta_nil : sumDelta (.nil : SeqAVL τ) = 0 := rfl
@[simp] theorem sumDelta_node (a : τ) (h s : ℕ) (sd mp : ℤ) (l r : SeqAVL τ) :
    sumDelta (.node a h s sd mp l r) = sd := rfl
@[simp] theorem minPref_nil : minPref (.nil : SeqAVL τ) = 0 := rfl
@[simp] theorem minPref_node (a : τ) (h s : ℕ) (sd mp : ℤ) (l r : SeqAVL τ) :
    minPref (.node a h s sd mp l r) = mp := rfl

/-- Augmentation consistency: `size`, `sumDelta`, and `minPref` match their structural recurrences
at every node. -/
@[expose] def AugConsistent (δ : τ → ℤ) : SeqAVL τ → Prop
  | .nil => True
  | .node a _ s sd mp l r =>
    s = l.size + 1 + r.size ∧
    sd = l.sumDelta + δ a + r.sumDelta ∧
    mp = min l.minPref (l.sumDelta + δ a + r.minPref) ∧
    AugConsistent δ l ∧ AugConsistent δ r

/-- Full validity of a `SeqAVL`: height-consistent, AVL-balanced (via `toUnitAVL`), and
augmentation-consistent. -/
@[expose] def Valid (δ : τ → ℤ) (t : SeqAVL τ) : Prop :=
  t.toUnitAVL.HeightConsistent ∧ t.toUnitAVL.Balanced ∧ AugConsistent δ t

theorem valid_nil (δ : τ → ℤ) : Valid δ (.nil : SeqAVL τ) :=
  ⟨trivial, trivial, trivial⟩

theorem AugConsistent.size_eq_length {δ : τ → ℤ} {t : SeqAVL τ} (ha : AugConsistent δ t) :
    t.size = t.toList.length := by
  induction t with
  | nil => rfl
  | node a _ s _ _ l r ihl ihr =>
    obtain ⟨hs, _, _, hal, har⟩ := ha
    simp only [size_node, toList_node, List.length_append, List.length_cons, hs, ihl hal, ihr har]
    omega

theorem AugConsistent.size_eq_numNodes {δ : τ → ℤ} {t : SeqAVL τ} (ha : AugConsistent δ t) :
    t.size = t.toUnitAVL.numNodes := by
  induction t with
  | nil => rfl
  | node a _ s _ _ l r ihl ihr =>
    obtain ⟨hs, _, _, hal, har⟩ := ha
    simp only [size_node, toUnitAVL_node, AVLTree.numNodes_node, hs, ihl hal, ihr har]
    omega

theorem AugConsistent.sumDelta_eq {δ : τ → ℤ} {t : SeqAVL τ} (ha : AugConsistent δ t) :
    t.sumDelta = (t.toList.map δ).sum := by
  induction t with
  | nil => rfl
  | node a _ _ sd _ l r ihl ihr =>
    obtain ⟨_, hsd, _, hal, har⟩ := ha
    simp only [sumDelta_node, toList_node, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons, hsd, ihl hal, ihr har]
    omega

theorem AugConsistent.minPref_eq {δ : τ → ℤ} {t : SeqAVL τ} (ha : AugConsistent δ t) :
    t.minPref = listMinPref (t.toList.map δ) := by
  induction t with
  | nil => rfl
  | node a _ _ _ mp l r ihl ihr =>
    obtain ⟨_, _, hmp, hal, har⟩ := ha
    simp only [minPref_node, toList_node, List.map_append, List.map_cons, listMinPref_append_cons,
      hmp, ihl hal, ihr har, hal.sumDelta_eq]

private theorem two_pow_half_succ_le_fib : ∀ h : ℕ, 2 ^ ((h + 1) / 2) ≤ Nat.fib (h + 2)
  | 0 => by decide
  | 1 => by decide
  | h + 2 => by
    have ih := two_pow_half_succ_le_fib h
    have hmono : Nat.fib (h + 2) ≤ Nat.fib (h + 2 + 1) := Nat.fib_le_fib_succ
    rw [Nat.add_right_comm h 2 1, Nat.add_div_right _ zero_lt_two, pow_succ, Nat.fib_add_two]
    omega

/-- Logarithmic height bound `t.cachedHeight ≤ 2 * Nat.log 2 (t.size + 1)`, derived from
`Cslib.DataStructure.AVLTree.fib_height_le_numNodes_add_one`. -/
theorem Valid.cachedHeight_le_two_mul_log {δ : τ → ℤ} {t : SeqAVL τ} (hv : Valid δ t) :
    t.cachedHeight ≤ 2 * Nat.log 2 (t.size + 1) := by
  have hfib := AVLTree.fib_height_le_numNodes_add_one hv.1 hv.2.1
  rw [← cachedHeight_eq_toUnitAVL, ← hv.2.2.size_eq_numNodes] at hfib
  have hpow : 2 ^ ((t.cachedHeight + 1) / 2) ≤ t.size + 1 :=
    le_trans (two_pow_half_succ_le_fib t.cachedHeight) hfib
  have hlog : (t.cachedHeight + 1) / 2 ≤ Nat.log 2 (t.size + 1) :=
    Nat.le_log_of_pow_le Nat.one_lt_two hpow
  omega

/-! ### Constructors, Rotations, and Rebalancing -/

/-- Smart `O(1)` node constructor maintaining cached height, size, weight sum, and min prefix. -/
@[expose] def mkNode (δ : τ → ℤ) (a : τ) (l r : SeqAVL τ) : SeqAVL τ :=
  .node a (1 + max l.cachedHeight r.cachedHeight) (l.size + 1 + r.size)
    (l.sumDelta + δ a + r.sumDelta) (min l.minPref (l.sumDelta + δ a + r.minPref)) l r

@[simp]
theorem toUnitAVL_mkNode (δ : τ → ℤ) (a : τ) (l r : SeqAVL τ) :
    (mkNode δ a l r).toUnitAVL = AVLTree.mkNode () l.toUnitAVL r.toUnitAVL := by
  simp [mkNode, AVLTree.mkNode]

@[simp]
theorem toList_mkNode (δ : τ → ℤ) (a : τ) (l r : SeqAVL τ) :
    (mkNode δ a l r).toList = l.toList ++ a :: r.toList := rfl

theorem augConsistent_mkNode {δ : τ → ℤ} {a : τ} {l r : SeqAVL τ}
    (hl : AugConsistent δ l) (hr : AugConsistent δ r) :
    AugConsistent δ (mkNode δ a l r) :=
  ⟨rfl, rfl, rfl, hl, hr⟩

/-- Single right rotation preserving in-order sequence and augmentations. -/
@[expose] def rotateRight (δ : τ → ℤ) (a : τ) : SeqAVL τ → SeqAVL τ → SeqAVL τ
  | .node la _ _ _ _ ll lr, r => mkNode δ la ll (mkNode δ a lr r)
  | .nil, r => mkNode δ a .nil r

/-- Right rotation on a nonempty left child. -/
theorem rotateRight_node (δ : τ → ℤ) (a la : τ) (lh ls : ℕ) (lsd lmp : ℤ)
    (ll lr r : SeqAVL τ) :
    rotateRight δ a (.node la lh ls lsd lmp ll lr) r = mkNode δ la ll (mkNode δ a lr r) := rfl

/-- Single left rotation preserving in-order sequence and augmentations. -/
@[expose] def rotateLeft (δ : τ → ℤ) (a : τ) (l : SeqAVL τ) : SeqAVL τ → SeqAVL τ
  | .node ra _ _ _ _ rl rr => mkNode δ ra (mkNode δ a l rl) rr
  | .nil => mkNode δ a l .nil

/-- Left rotation on a nonempty right child. -/
theorem rotateLeft_node (δ : τ → ℤ) (a ra : τ) (rh rs : ℕ) (rsd rmp : ℤ)
    (l rl rr : SeqAVL τ) :
    rotateLeft δ a l (.node ra rh rs rsd rmp rl rr) = mkNode δ ra (mkNode δ a l rl) rr := rfl

theorem toUnitAVL_rotateRight (δ : τ → ℤ) (a : τ) (l r : SeqAVL τ) :
    (rotateRight δ a l r).toUnitAVL = AVLTree.rotateRight () l.toUnitAVL r.toUnitAVL := by
  cases l <;> simp [rotateRight, AVLTree.rotateRight]

theorem toUnitAVL_rotateLeft (δ : τ → ℤ) (a : τ) (l r : SeqAVL τ) :
    (rotateLeft δ a l r).toUnitAVL = AVLTree.rotateLeft () l.toUnitAVL r.toUnitAVL := by
  cases r <;> simp [rotateLeft, AVLTree.rotateLeft]

theorem toList_rotateRight (δ : τ → ℤ) (a : τ) (l r : SeqAVL τ) :
    (rotateRight δ a l r).toList = l.toList ++ a :: r.toList := by
  cases l <;> simp [rotateRight, toList, List.append_assoc]

theorem toList_rotateLeft (δ : τ → ℤ) (a : τ) (l r : SeqAVL τ) :
    (rotateLeft δ a l r).toList = l.toList ++ a :: r.toList := by
  cases r <;> simp [rotateLeft, toList, List.append_assoc]

theorem augConsistent_rotateRight {δ : τ → ℤ} {a : τ} {l r : SeqAVL τ}
    (hl : AugConsistent δ l) (hr : AugConsistent δ r) :
    AugConsistent δ (rotateRight δ a l r) := by
  cases l with
  | nil => exact augConsistent_mkNode trivial hr
  | node _ _ _ _ _ _ _ => exact augConsistent_mkNode hl.2.2.2.1 (augConsistent_mkNode hl.2.2.2.2 hr)

theorem augConsistent_rotateLeft {δ : τ → ℤ} {a : τ} {l r : SeqAVL τ}
    (hl : AugConsistent δ l) (hr : AugConsistent δ r) :
    AugConsistent δ (rotateLeft δ a l r) := by
  cases r with
  | nil => exact augConsistent_mkNode hl trivial
  | node _ _ _ _ _ _ _ => exact augConsistent_mkNode (augConsistent_mkNode hl hr.2.2.2.1) hr.2.2.2.2

/-- AVL rebalancing combinator projecting directly to `Cslib.DataStructure.AVLTree.balance`. -/
@[expose] def balance (δ : τ → ℤ) (a : τ) (l r : SeqAVL τ) : SeqAVL τ :=
  if r.cachedHeight + 1 < l.cachedHeight then
    match l with
    | .nil => mkNode δ a l r
    | .node la _ _ _ _ ll lr =>
      if lr.cachedHeight ≤ ll.cachedHeight then
        rotateRight δ a l r
      else
        rotateRight δ a (rotateLeft δ la ll lr) r
  else if l.cachedHeight + 1 < r.cachedHeight then
    match r with
    | .nil => mkNode δ a l r
    | .node ra _ _ _ _ rl rr =>
      if rl.cachedHeight ≤ rr.cachedHeight then
        rotateLeft δ a l r
      else
        rotateLeft δ a l (rotateRight δ ra rl rr)
  else
    mkNode δ a l r

/-- Rebalancing equation when `l` is strictly heavier (`r.cachedHeight + 1 < l.cachedHeight`). -/
theorem balance_of_left_heavy (δ : τ → ℤ) (a : τ) {l r : SeqAVL τ}
    (h : r.cachedHeight + 1 < l.cachedHeight) :
    balance δ a l r =
      match l with
      | .nil => mkNode δ a l r
      | .node la _ _ _ _ ll lr =>
        if lr.cachedHeight ≤ ll.cachedHeight then rotateRight δ a l r
        else rotateRight δ a (rotateLeft δ la ll lr) r := by
  unfold balance; simp only [h, ↓reduceIte]; cases l <;> rfl

/-- Rebalancing equation when `r` is strictly heavier (`l.cachedHeight + 1 < r.cachedHeight`). -/
theorem balance_of_right_heavy (δ : τ → ℤ) (a : τ) {l r : SeqAVL τ}
    (h1 : ¬ r.cachedHeight + 1 < l.cachedHeight) (h2 : l.cachedHeight + 1 < r.cachedHeight) :
    balance δ a l r =
      match r with
      | .nil => mkNode δ a l r
      | .node ra _ _ _ _ rl rr =>
        if rl.cachedHeight ≤ rr.cachedHeight then rotateLeft δ a l r
        else rotateLeft δ a l (rotateRight δ ra rl rr) := by
  unfold balance; simp only [h1, h2, ↓reduceIte]; cases r <;> rfl

/-- Rebalancing equation when `l` and `r` are already height-balanced. -/
theorem balance_of_balanced (δ : τ → ℤ) (a : τ) {l r : SeqAVL τ}
    (h1 : ¬ r.cachedHeight + 1 < l.cachedHeight) (h2 : ¬ l.cachedHeight + 1 < r.cachedHeight) :
    balance δ a l r = mkNode δ a l r := by
  unfold balance; simp only [h1, h2, ↓reduceIte]

theorem toUnitAVL_balance (δ : τ → ℤ) (a : τ) (l r : SeqAVL τ) :
    (balance δ a l r).toUnitAVL = AVLTree.balance () l.toUnitAVL r.toUnitAVL := by
  unfold balance AVLTree.balance
  simp only [cachedHeight_eq_toUnitAVL]
  split_ifs with h1 h2
  · cases l with
    | nil => simp [toUnitAVL_mkNode]
    | node la lh ls lsd lmp ll lr =>
      simp only [toUnitAVL_node]
      split_ifs
      · simpa [toUnitAVL_node] using toUnitAVL_rotateRight δ a (.node la lh ls lsd lmp ll lr) r
      · rw [toUnitAVL_rotateRight, toUnitAVL_rotateLeft]
  · cases r with
    | nil => simp [toUnitAVL_mkNode]
    | node ra rh rs rsd rmp rl rr =>
      simp only [toUnitAVL_node]
      split_ifs
      · simpa [toUnitAVL_node] using toUnitAVL_rotateLeft δ a l (.node ra rh rs rsd rmp rl rr)
      · rw [toUnitAVL_rotateLeft, toUnitAVL_rotateRight]
  · exact toUnitAVL_mkNode δ a l r

theorem toList_balance (δ : τ → ℤ) (a : τ) (l r : SeqAVL τ) :
    (balance δ a l r).toList = l.toList ++ a :: r.toList := by
  unfold balance
  split_ifs
  · cases l with
    | nil => rfl
    | node la _ _ _ _ ll lr =>
      dsimp only
      split_ifs
      · exact toList_rotateRight δ a _ r
      · rw [toList_rotateRight, toList_rotateLeft]; rfl
  · cases r with
    | nil => rfl
    | node ra _ _ _ _ rl rr =>
      dsimp only
      split_ifs
      · exact toList_rotateLeft δ a l _
      · rw [toList_rotateLeft, toList_rotateRight]; rfl
  · rfl

theorem augConsistent_balance {δ : τ → ℤ} {a : τ} {l r : SeqAVL τ}
    (hl : AugConsistent δ l) (hr : AugConsistent δ r) :
    AugConsistent δ (balance δ a l r) := by
  unfold balance
  split_ifs
  · cases l with
    | nil => exact augConsistent_mkNode trivial hr
    | node la _ _ _ _ ll lr =>
      dsimp only
      split_ifs
      · exact augConsistent_rotateRight hl hr
      · exact augConsistent_rotateRight (augConsistent_rotateLeft hl.2.2.2.1 hl.2.2.2.2) hr
  · cases r with
    | nil => exact augConsistent_mkNode hl trivial
    | node ra _ _ _ _ rl rr =>
      dsimp only
      split_ifs
      · exact augConsistent_rotateLeft hl hr
      · exact augConsistent_rotateLeft hl (augConsistent_rotateRight hr.2.2.2.1 hr.2.2.2.2)
  · exact augConsistent_mkNode hl hr

/-- Full structural contract of `balance` on valid children differing in height by at most `2`. -/
theorem valid_and_height_balance (δ : τ → ℤ) (a : τ) {l r : SeqAVL τ}
    (hl : Valid δ l) (hr : Valid δ r)
    (hlr : l.cachedHeight ≤ r.cachedHeight + 2)
    (hrl : r.cachedHeight ≤ l.cachedHeight + 2) :
    Valid δ (balance δ a l r) ∧
      max l.cachedHeight r.cachedHeight ≤ (balance δ a l r).cachedHeight ∧
      (balance δ a l r).cachedHeight ≤ 1 + max l.cachedHeight r.cachedHeight ∧
      (l.cachedHeight ≤ r.cachedHeight + 1 → r.cachedHeight ≤ l.cachedHeight + 1 →
        (balance δ a l r).cachedHeight = 1 + max l.cachedHeight r.cachedHeight) := by
  simp only [cachedHeight_eq_toUnitAVL] at hlr hrl
  obtain ⟨hbal, hlo, hhi, heq⟩ :=
    AVLTree.balanced_and_height_balance () hl.1 hr.1 hl.2.1 hr.2.1 hlr hrl
  have hhc := AVLTree.heightConsistent_balance (a := ()) hl.1 hr.1
  have haug := augConsistent_balance (a := a) hl.2.2 hr.2.2
  refine ⟨⟨?_, ?_, haug⟩, ?_, ?_, ?_⟩
  · rw [toUnitAVL_balance]; exact hhc
  · rw [toUnitAVL_balance]; exact hbal
  · simp only [cachedHeight_eq_toUnitAVL, toUnitAVL_balance]; exact hlo
  · simp only [cachedHeight_eq_toUnitAVL, toUnitAVL_balance]; exact hhi
  · intro h1 h2
    simp only [cachedHeight_eq_toUnitAVL] at h1 h2 ⊢
    rw [toUnitAVL_balance]; exact heq h1 h2

/-! ### Adams / Blelloch–Ferizovic–Sun Join and Concat -/

/-- Descend the right spine of `l` (when `r.cachedHeight + 1 < l.cachedHeight`) to join `(l, a, r)`,
returning `(tree, visits)`. -/
@[expose] def joinRight (δ : τ → ℤ) : SeqAVL τ → τ → SeqAVL τ → SeqAVL τ × ℕ
  | .nil, a, r => (mkNode δ a .nil r, 1)
  | .node la _ _ _ _ ll lr, a, r =>
    if lr.cachedHeight ≤ r.cachedHeight + 1 then
      (balance δ la ll (mkNode δ a lr r), 1)
    else
      let res := joinRight δ lr a r
      (balance δ la ll res.1, res.2 + 1)

/-- Descend the left spine of `r` (when `l.cachedHeight + 1 < r.cachedHeight`) to join `(l, a, r)`,
returning `(tree, visits)`. -/
@[expose] def joinLeft (δ : τ → ℤ) (l : SeqAVL τ) (a : τ) : SeqAVL τ → SeqAVL τ × ℕ
  | .nil => (mkNode δ a l .nil, 1)
  | .node ra _ _ _ _ rl rr =>
    if rl.cachedHeight ≤ l.cachedHeight + 1 then
      (balance δ ra (mkNode δ a l rl) rr, 1)
    else
      let res := joinLeft δ l a rl
      (balance δ ra res.1 rr, res.2 + 1)

/-- Join two arbitrary valid `SeqAVL` trees with a middle entry `a`, returning `(tree, visits)`. -/
@[expose] def joinWithCost (δ : τ → ℤ) (l : SeqAVL τ) (a : τ) (r : SeqAVL τ) : SeqAVL τ × ℕ :=
  if r.cachedHeight + 1 < l.cachedHeight then
    joinRight δ l a r
  else if l.cachedHeight + 1 < r.cachedHeight then
    joinLeft δ l a r
  else
    (mkNode δ a l r, 1)

/-- `joinRight` step equation on a nonempty left tree. -/
theorem joinRight_node (δ : τ → ℤ) (la a : τ) (lh ls : ℕ) (lsd lmp : ℤ)
    (ll lr r : SeqAVL τ) :
    joinRight δ (.node la lh ls lsd lmp ll lr) a r =
      if lr.cachedHeight ≤ r.cachedHeight + 1 then
        (balance δ la ll (mkNode δ a lr r), 1)
      else
        let res := joinRight δ lr a r
        (balance δ la ll res.1, res.2 + 1) := rfl

/-- `joinLeft` step equation on a nonempty right tree. -/
theorem joinLeft_node (δ : τ → ℤ) (l : SeqAVL τ) (a ra : τ) (rh rs : ℕ) (rsd rmp : ℤ)
    (rl rr : SeqAVL τ) :
    joinLeft δ l a (.node ra rh rs rsd rmp rl rr) =
      if rl.cachedHeight ≤ l.cachedHeight + 1 then
        (balance δ ra (mkNode δ a l rl) rr, 1)
      else
        let res := joinLeft δ l a rl
        (balance δ ra res.1 rr, res.2 + 1) := rfl

/-- `joinWithCost` delegates to `joinRight` when `r.cachedHeight + 1 < l.cachedHeight`. -/
theorem joinWithCost_of_left_heavy (δ : τ → ℤ) {l r : SeqAVL τ} (a : τ)
    (h : r.cachedHeight + 1 < l.cachedHeight) :
    joinWithCost δ l a r = joinRight δ l a r := by
  unfold joinWithCost; simp only [h, ↓reduceIte]

/-- `joinWithCost` delegates to `joinLeft` when `l.cachedHeight + 1 < r.cachedHeight`. -/
theorem joinWithCost_of_right_heavy (δ : τ → ℤ) {l r : SeqAVL τ} (a : τ)
    (h1 : ¬ r.cachedHeight + 1 < l.cachedHeight) (h2 : l.cachedHeight + 1 < r.cachedHeight) :
    joinWithCost δ l a r = joinLeft δ l a r := by
  unfold joinWithCost; simp only [h1, h2, ↓reduceIte]

/-- `joinWithCost` builds a node directly when `l` and `r` are already height-balanced. -/
theorem joinWithCost_of_balanced (δ : τ → ℤ) {l r : SeqAVL τ} (a : τ)
    (h1 : ¬ r.cachedHeight + 1 < l.cachedHeight) (h2 : ¬ l.cachedHeight + 1 < r.cachedHeight) :
    joinWithCost δ l a r = (mkNode δ a l r, 1) := by
  unfold joinWithCost; simp only [h1, h2, ↓reduceIte]

private theorem valid_mkNode_of_balanced {δ : τ → ℤ} {a : τ} {l r : SeqAVL τ}
    (hl : Valid δ l) (hr : Valid δ r)
    (hlr : l.cachedHeight ≤ r.cachedHeight + 1)
    (hrl : r.cachedHeight ≤ l.cachedHeight + 1) :
    Valid δ (mkNode δ a l r) := by
  simp only [cachedHeight_eq_toUnitAVL] at hlr hrl
  refine ⟨⟨?_, hl.1, hr.1⟩, ⟨hlr, hrl, hl.2.1, hr.2.1⟩, augConsistent_mkNode hl.2.2 hr.2.2⟩
  simp only [cachedHeight_eq_toUnitAVL]

private theorem joinRight_spec {δ : τ → ℤ} {l r : SeqAVL τ} (a : τ)
    (hl : Valid δ l) (hr : Valid δ r) (hgt : r.cachedHeight + 1 < l.cachedHeight) :
    let res := joinRight δ l a r
    Valid δ res.1 ∧
    res.1.toList = l.toList ++ a :: r.toList ∧
    l.cachedHeight ≤ res.1.cachedHeight ∧
    res.1.cachedHeight ≤ l.cachedHeight + 1 ∧
    res.2 ≤ l.cachedHeight - r.cachedHeight := by
  induction l with
  | nil => simp at hgt
  | node la lh ls lsd lmp ll lr _ ihr =>
    obtain ⟨⟨hlh, hcll, hclr⟩, ⟨hll_lr, hlr_ll, hbll, hblr⟩, ⟨_, _, _, hall, halr⟩⟩ := hl
    have hvll : Valid δ ll := ⟨hcll, hbll, hall⟩
    have hvlr : Valid δ lr := ⟨hclr, hblr, halr⟩
    simp only [← cachedHeight_eq_toUnitAVL] at hlh hll_lr hlr_ll
    simp only [cachedHeight_node] at hgt ⊢
    simp only [joinRight]
    split_ifs with hstop
    · dsimp only
      have hmk_v : Valid δ (mkNode δ a lr r) :=
        valid_mkNode_of_balanced hvlr hr hstop (by omega)
      have hmk_h : (mkNode δ a lr r).cachedHeight = 1 + max lr.cachedHeight r.cachedHeight := rfl
      obtain ⟨hbv, hblo, hbhi, _⟩ :=
        valid_and_height_balance δ la hvll hmk_v (by omega) (by omega)
      refine ⟨hbv, ?_, by omega, by omega, by omega⟩
      simp [toList_balance, toList_mkNode, toList_node, List.append_assoc]
    · dsimp only
      have hgt_lr : r.cachedHeight + 1 < lr.cachedHeight := by omega
      obtain ⟨hv', htl', hlo', hhi', hc'⟩ := ihr hvlr hgt_lr
      obtain ⟨hbv, hblo, hbhi, _⟩ :=
        valid_and_height_balance δ la hvll hv' (by omega) (by omega)
      refine ⟨hbv, ?_, by omega, by omega, by omega⟩
      simp [toList_balance, htl', toList_node, List.append_assoc]

private theorem joinLeft_spec {δ : τ → ℤ} {l r : SeqAVL τ} (a : τ)
    (hl : Valid δ l) (hr : Valid δ r) (hgt : l.cachedHeight + 1 < r.cachedHeight) :
    let res := joinLeft δ l a r
    Valid δ res.1 ∧
    res.1.toList = l.toList ++ a :: r.toList ∧
    r.cachedHeight ≤ res.1.cachedHeight ∧
    res.1.cachedHeight ≤ r.cachedHeight + 1 ∧
    res.2 ≤ r.cachedHeight - l.cachedHeight := by
  induction r with
  | nil => simp at hgt
  | node ra rh rs rsd rmp rl rr ihrl _ =>
    obtain ⟨⟨hrh, hcrl, hcrr⟩, ⟨hrl_rr, hrr_rl, hbrl, hbrr⟩, ⟨_, _, _, harl, harr⟩⟩ := hr
    have hvrl : Valid δ rl := ⟨hcrl, hbrl, harl⟩
    have hvrr : Valid δ rr := ⟨hcrr, hbrr, harr⟩
    simp only [← cachedHeight_eq_toUnitAVL] at hrh hrl_rr hrr_rl
    simp only [cachedHeight_node] at hgt ⊢
    simp only [joinLeft]
    split_ifs with hstop
    · dsimp only
      have hmk_v : Valid δ (mkNode δ a l rl) :=
        valid_mkNode_of_balanced hl hvrl (by omega) hstop
      have hmk_h : (mkNode δ a l rl).cachedHeight = 1 + max l.cachedHeight rl.cachedHeight := rfl
      obtain ⟨hbv, hblo, hbhi, _⟩ :=
        valid_and_height_balance δ ra hmk_v hvrr (by omega) (by omega)
      refine ⟨hbv, ?_, by omega, by omega, by omega⟩
      simp [toList_balance, toList_mkNode, toList_node, List.append_assoc]
    · dsimp only
      have hgt_rl : l.cachedHeight + 1 < rl.cachedHeight := by omega
      obtain ⟨hv', htl', hlo', hhi', hc'⟩ := ihrl hvrl hgt_rl
      obtain ⟨hbv, hblo, hbhi, _⟩ :=
        valid_and_height_balance δ ra hv' hvrr (by omega) (by omega)
      refine ⟨hbv, ?_, by omega, by omega, by omega⟩
      simp [toList_balance, htl', toList_node, List.append_assoc]

/-- Full specification of `joinWithCost`: preserves `Valid`, concatenates sequences with `a`,
keeps height in `[max l.h r.h, max l.h r.h + 1]`, and pays `≤ max l.h r.h - min l.h r.h + 1`. -/
theorem joinWithCost_spec {δ : τ → ℤ} {l r : SeqAVL τ} (a : τ)
    (hl : Valid δ l) (hr : Valid δ r) :
    let res := joinWithCost δ l a r
    Valid δ res.1 ∧
    res.1.toList = l.toList ++ a :: r.toList ∧
    max l.cachedHeight r.cachedHeight ≤ res.1.cachedHeight ∧
    res.1.cachedHeight ≤ max l.cachedHeight r.cachedHeight + 1 ∧
    res.2 ≤ max l.cachedHeight r.cachedHeight - min l.cachedHeight r.cachedHeight + 1 := by
  unfold joinWithCost
  split_ifs with h1 h2
  · obtain ⟨hv, htl, hlo, hhi, hc⟩ := joinRight_spec a hl hr h1
    exact ⟨hv, htl, by omega, by omega, by omega⟩
  · obtain ⟨hv, htl, hlo, hhi, hc⟩ := joinLeft_spec a hl hr h2
    exact ⟨hv, htl, by omega, by omega, by omega⟩
  · dsimp only
    have hmk_h : (mkNode δ a l r).cachedHeight = 1 + max l.cachedHeight r.cachedHeight := rfl
    exact ⟨valid_mkNode_of_balanced hl hr (by omega) (by omega),
      rfl, by omega, by omega, by omega⟩

/-- Detach the leftmost entry of a nonempty node with visit count. -/
@[expose] def splitMinWithCost (δ : τ → ℤ) (a : τ) :
    SeqAVL τ → SeqAVL τ → τ × SeqAVL τ × ℕ
  | .nil, r => (a, r, 1)
  | .node b _ _ _ _ ll lr, r =>
    let res := splitMinWithCost δ b ll lr
    (res.1, balance δ a res.2.1 r, res.2.2 + 1)

/-- `splitMinWithCost` on an empty left child returns `(a, r, 1)`. -/
theorem splitMinWithCost_nil (δ : τ → ℤ) (a : τ) (r : SeqAVL τ) :
    splitMinWithCost δ a .nil r = (a, r, 1) := rfl

/-- `splitMinWithCost` step equation on a nonempty left child. -/
theorem splitMinWithCost_node (δ : τ → ℤ) (a b : τ) (bh bs : ℕ) (bsd bmp : ℤ)
    (ll lr r : SeqAVL τ) :
    splitMinWithCost δ a (.node b bh bs bsd bmp ll lr) r =
      let res := splitMinWithCost δ b ll lr
      (res.1, balance δ a res.2.1 r, res.2.2 + 1) := rfl

theorem splitMinWithCost_spec {δ : τ → ℤ} {a : τ} {h s : ℕ} {sd mp : ℤ}
    {l r : SeqAVL τ} (hv : Valid δ (.node a h s sd mp l r)) :
    let res := splitMinWithCost δ a l r
    Valid δ res.2.1 ∧
    res.1 :: res.2.1.toList = (SeqAVL.node a h s sd mp l r).toList ∧
    res.2.1.cachedHeight ≤ h ∧
    h ≤ res.2.1.cachedHeight + 1 ∧
    res.2.2 ≤ h := by
  induction l generalizing a h s sd mp r with
  | nil =>
    obtain ⟨⟨hh, _, hcr⟩, ⟨_, hrl, _, hbr⟩, ⟨_, _, _, _, har⟩⟩ := hv
    simp only [← cachedHeight_eq_toUnitAVL, cachedHeight_nil] at hh hrl
    simp only [splitMinWithCost]
    exact ⟨⟨hcr, hbr, har⟩, rfl, by omega, by omega, by omega⟩
  | node b bh bs bsd bmp ll lr ihl _ =>
    obtain ⟨⟨hh, hcl, hcr⟩, ⟨hlr, hrl, hbl, hbr⟩, ⟨_, _, _, hal, har⟩⟩ := hv
    obtain ⟨hv', htl', hhi', hlo', hc'⟩ := ihl ⟨hcl, hbl, hal⟩
    simp only [← cachedHeight_eq_toUnitAVL, cachedHeight_node] at hh hlr hrl
    obtain ⟨hbv, hblo, hbhi, hbeq⟩ :=
      valid_and_height_balance δ a hv' ⟨hcr, hbr, har⟩ (by omega) (by omega)
    have hlow : h ≤ (balance δ a (splitMinWithCost δ b ll lr).2.1 r).cachedHeight + 1 := by
      by_cases hbal : (splitMinWithCost δ b ll lr).2.1.cachedHeight ≤ r.cachedHeight + 1 ∧
          r.cachedHeight ≤ (splitMinWithCost δ b ll lr).2.1.cachedHeight + 1
      · have := hbeq hbal.1 hbal.2; omega
      · omega
    simp only [splitMinWithCost]
    exact ⟨hbv, by rw [toList_balance, toList_node, ← List.cons_append, htl', toList_node],
      by omega, hlow, by omega⟩

/-- Concatenate two valid `SeqAVL` trees in `O(max l.height r.height)` visits. -/
@[expose] def concatWithCost (δ : τ → ℤ) (l : SeqAVL τ) : SeqAVL τ → SeqAVL τ × ℕ
  | .nil => (l, 1)
  | .node b _ _ _ _ rl rr =>
    let sm := splitMinWithCost δ b rl rr
    let j := joinWithCost δ l sm.1 sm.2.1
    (j.1, sm.2.2 + j.2)

/-- `concatWithCost` with an empty right tree returns `(l, 1)`. -/
theorem concatWithCost_nil_right (δ : τ → ℤ) (l : SeqAVL τ) :
    concatWithCost δ l .nil = (l, 1) := rfl

/-- `concatWithCost` step equation on a nonempty right tree. -/
theorem concatWithCost_node_right (δ : τ → ℤ) (l : SeqAVL τ) (b : τ) (bh bs : ℕ) (bsd bmp : ℤ)
    (rl rr : SeqAVL τ) :
    concatWithCost δ l (.node b bh bs bsd bmp rl rr) =
      let sm := splitMinWithCost δ b rl rr
      let j := joinWithCost δ l sm.1 sm.2.1
      (j.1, sm.2.2 + j.2) := rfl

/-- Full specification of `concatWithCost`. -/
theorem concatWithCost_spec {δ : τ → ℤ} {l r : SeqAVL τ} (hl : Valid δ l) (hr : Valid δ r) :
    let res := concatWithCost δ l r
    Valid δ res.1 ∧
    res.1.toList = l.toList ++ r.toList ∧
    res.1.cachedHeight ≤ max l.cachedHeight r.cachedHeight + 1 ∧
    res.2 ≤ 2 * max l.cachedHeight r.cachedHeight + 2 := by
  cases r with
  | nil =>
    exact ⟨hl, by simp [concatWithCost], by simp [concatWithCost], by simp [concatWithCost]⟩
  | node b bh bs bsd bmp rl rr =>
    obtain ⟨hsmv, hsmtl, hsmhi, hsmlo, hsmc⟩ := splitMinWithCost_spec hr
    obtain ⟨hjv, hjtl, hjlo, hjhi, hjc⟩ :=
      joinWithCost_spec (splitMinWithCost δ b rl rr).1 hl hsmv
    refine ⟨hjv, ?_, by simp only [concatWithCost, cachedHeight_node]; omega,
      by simp only [concatWithCost, cachedHeight_node]; omega⟩
    simp only [concatWithCost]
    rw [hjtl, hsmtl]

/-! ### Exact `O(log n)` Sequence Splitting (`splitAtWithCost`) -/

/-- Split a `SeqAVL` tree at position `k`, returning `(left, right, visits)` with
`left.toList = t.toList.take k` and `right.toList = t.toList.drop k`. -/
@[expose] def splitAtWithCost (δ : τ → ℤ) (k : ℕ) :
    SeqAVL τ → SeqAVL τ × SeqAVL τ × ℕ
  | .nil => (.nil, .nil, 1)
  | .node a _ _ _ _ l r =>
    if k < l.size then
      let sp := splitAtWithCost δ k l
      let j := joinWithCost δ sp.2.1 a r
      (sp.1, j.1, sp.2.2 + j.2 + 1)
    else if k = l.size then
      let j := joinWithCost δ .nil a r
      (l, j.1, j.2 + 1)
    else
      let sp := splitAtWithCost δ (k - l.size - 1) r
      let j := joinWithCost δ l a sp.1
      (j.1, sp.2.1, sp.2.2 + j.2 + 1)

/-- `splitAtWithCost` on `.nil` returns `(.nil, .nil, 1)`. -/
theorem splitAtWithCost_nil (δ : τ → ℤ) (k : ℕ) :
    splitAtWithCost δ k .nil = (.nil, .nil, 1) := rfl

/-- `splitAtWithCost` step equation on a nonempty node. -/
theorem splitAtWithCost_node (δ : τ → ℤ) (k : ℕ) (a : τ) (h s : ℕ) (sd mp : ℤ)
    (l r : SeqAVL τ) :
    splitAtWithCost δ k (.node a h s sd mp l r) =
      if k < l.size then
        let sp := splitAtWithCost δ k l
        let j := joinWithCost δ sp.2.1 a r
        (sp.1, j.1, sp.2.2 + j.2 + 1)
      else if k = l.size then
        let j := joinWithCost δ .nil a r
        (l, j.1, j.2 + 1)
      else
        let sp := splitAtWithCost δ (k - l.size - 1) r
        let j := joinWithCost δ l a sp.1
        (j.1, sp.2.1, sp.2.2 + j.2 + 1) := rfl

/-- Telescoping proof that `splitAtWithCost` preserves `Valid`, splits `toList` at `k`, keeps both
result heights `≤ t.cachedHeight`, and pays at most `3 * t.cachedHeight + l'.h + r'.h + 1`. -/
private theorem splitAtWithCost_spec_aux {δ : τ → ℤ} {t : SeqAVL τ} (hv : Valid δ t) (k : ℕ) :
    let res := splitAtWithCost δ k t
    Valid δ res.1 ∧
    Valid δ res.2.1 ∧
    res.1.toList = t.toList.take k ∧
    res.2.1.toList = t.toList.drop k ∧
    res.1.cachedHeight ≤ t.cachedHeight ∧
    res.2.1.cachedHeight ≤ t.cachedHeight ∧
    res.2.2 ≤ 3 * t.cachedHeight + res.1.cachedHeight + res.2.1.cachedHeight + 1 := by
  induction t generalizing k with
  | nil =>
    exact ⟨valid_nil δ, valid_nil δ, by simp [splitAtWithCost],
      by simp [splitAtWithCost], le_rfl, le_rfl, by simp [splitAtWithCost]⟩
  | node a h s sd mp l r ihl ihr =>
    obtain ⟨⟨hh, hcl, hcr⟩, ⟨hlr, hrl, hbl, hbr⟩, ⟨hs, _, _, hal, har⟩⟩ := hv
    have hvl : Valid δ l := ⟨hcl, hbl, hal⟩
    have hvr : Valid δ r := ⟨hcr, hbr, har⟩
    have hllen : l.size = l.toList.length := hal.size_eq_length
    simp only [← cachedHeight_eq_toUnitAVL] at hh hlr hrl
    simp only [splitAtWithCost, cachedHeight_node]
    split_ifs with hlt heq
    · dsimp only
      obtain ⟨hlv', hrv', hltl, hrtl, hlh, hrh, hsc⟩ := ihl hvl k
      obtain ⟨hjv, hjtl, hjlo, hjhi, hjc⟩ := joinWithCost_spec a hrv' hvr
      refine ⟨hlv', hjv, ?_, ?_, by omega, by omega, by omega⟩
      · rw [hltl, toList_node, List.take_append_of_le_length (by omega)]
      · rw [hjtl, hrtl, toList_node, List.drop_append_of_le_length (by omega)]
    · dsimp only
      obtain ⟨hjv, hjtl, hjlo, hjhi, hjc⟩ := joinWithCost_spec a (valid_nil δ) hvr
      simp only [cachedHeight_nil] at hjlo hjhi hjc
      refine ⟨hvl, hjv, ?_, ?_, by omega, by omega, by omega⟩
      · rw [heq, hllen, toList_node, List.take_left]
      · rw [hjtl, toList_nil, List.nil_append, heq, hllen, toList_node, List.drop_left]
    · dsimp only
      obtain ⟨hlv', hrv', hltl, hrtl, hlh, hrh, hsc⟩ := ihr hvr (k - l.size - 1)
      obtain ⟨hjv, hjtl, hjlo, hjhi, hjc⟩ := joinWithCost_spec a hvl hlv'
      have hgt : l.toList.length ≤ k := by omega
      have hsub : k - l.toList.length = (k - l.size - 1) + 1 := by omega
      refine ⟨hjv, hrv', ?_, ?_, by omega, by omega, by omega⟩
      · rw [toList_node, List.take_append, List.take_of_length_le hgt, hsub,
          List.take_succ_cons, hjtl, hltl]
      · rw [toList_node, List.drop_append, List.drop_of_length_le hgt, List.nil_append,
          hsub, List.drop_succ_cons, hrtl]

/-- Exact `O(height)` specification of `splitAtWithCost`: visits `≤ 5 * t.cachedHeight + 1`. -/
theorem splitAtWithCost_spec {δ : τ → ℤ} {t : SeqAVL τ} (hv : Valid δ t) (k : ℕ) :
    let res := splitAtWithCost δ k t
    Valid δ res.1 ∧
    Valid δ res.2.1 ∧
    res.1.toList = t.toList.take k ∧
    res.2.1.toList = t.toList.drop k ∧
    res.2.2 ≤ 5 * t.cachedHeight + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := splitAtWithCost_spec_aux hv k
  exact ⟨h1, h2, h3, h4, by omega⟩

/-! ### Prefix-Sum Queries and Last-Prefix Search (Level Ancestor Primitive) -/

/-- Compute `(t.toList.take k |>.map δ).sum` in `≤ t.cachedHeight + 1` visits. -/
@[expose] def prefixSumAtWithCost (δ : τ → ℤ) (k : ℕ) : SeqAVL τ → ℤ × ℕ
  | .nil => (0, 1)
  | .node a _ _ _ _ l r =>
    if k ≤ l.size then
      if k = l.size then (l.sumDelta, 1)
      else
        let res := prefixSumAtWithCost δ k l
        (res.1, res.2 + 1)
    else
      let res := prefixSumAtWithCost δ (k - l.size - 1) r
      (l.sumDelta + δ a + res.1, res.2 + 1)

/-- Correctness and `O(height)` visit bound for `prefixSumAtWithCost`. -/
theorem prefixSumAtWithCost_spec {δ : τ → ℤ} {t : SeqAVL τ} (hv : Valid δ t) (k : ℕ) :
    (prefixSumAtWithCost δ k t).1 = ((t.toList.take k).map δ).sum ∧
    (prefixSumAtWithCost δ k t).2 ≤ t.cachedHeight + 1 := by
  induction t generalizing k with
  | nil => simp [prefixSumAtWithCost]
  | node a h s sd mp l r ihl ihr =>
    obtain ⟨⟨hh, hcl, hcr⟩, ⟨hlr, hrl, hbl, hbr⟩, ⟨hs, _, _, hal, har⟩⟩ := hv
    have hvl : Valid δ l := ⟨hcl, hbl, hal⟩
    have hvr : Valid δ r := ⟨hcr, hbr, har⟩
    have hllen : l.size = l.toList.length := hal.size_eq_length
    simp only [← cachedHeight_eq_toUnitAVL] at hh
    simp only [prefixSumAtWithCost, cachedHeight_node]
    split_ifs with hle heq
    · refine ⟨?_, by omega⟩
      rw [heq, hllen, toList_node, List.take_left, hal.sumDelta_eq]
    · obtain ⟨h1, h2⟩ := ihl hvl k
      refine ⟨?_, by omega⟩
      rw [h1, toList_node, List.take_append_of_le_length (by omega)]
    · obtain ⟨h1, h2⟩ := ihr hvr (k - l.size - 1)
      have hgt : l.toList.length ≤ k := by omega
      have hsub : k - l.toList.length = (k - l.size - 1) + 1 := by omega
      refine ⟨?_, by omega⟩
      rw [toList_node, List.take_append, List.take_of_length_le hgt, hsub,
        List.take_succ_cons, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        h1, hal.sumDelta_eq]
      omega

/-- Find the largest prefix length `i ≤ t.size` whose weight sum `(t.toList.take i |>.map δ).sum`
is `≤ target`, assuming `t.minPref ≤ target`. Returns `(i, visits)` in `≤ t.cachedHeight + 1`
visits. Used on Euler tours to compute `levelAncestor` in `O(log n)` visits. -/
@[expose] def findLastPrefixLeWithCost (δ : τ → ℤ) (target : ℤ) : SeqAVL τ → ℕ × ℕ
  | .nil => (0, 1)
  | .node a _ _ _ _ l r =>
    let midSum := l.sumDelta + δ a
    if midSum + r.minPref ≤ target then
      let res := findLastPrefixLeWithCost δ (target - midSum) r
      (l.size + 1 + res.1, res.2 + 1)
    else
      let res := findLastPrefixLeWithCost δ target l
      (res.1, res.2 + 1)

/-- Correctness and `O(height)` visit bound for `findLastPrefixLeWithCost`. -/
theorem findLastPrefixLeWithCost_spec {δ : τ → ℤ} {t : SeqAVL τ} (hv : Valid δ t)
    {target : ℤ} (hfeas : t.minPref ≤ target) :
    let res := findLastPrefixLeWithCost δ target t
    res.1 ≤ t.size ∧
    ((t.toList.take res.1).map δ).sum ≤ target ∧
    (∀ j ≤ t.size, res.1 < j → target < ((t.toList.take j).map δ).sum) ∧
    res.2 ≤ t.cachedHeight + 1 := by
  induction t generalizing target with
  | nil =>
    refine ⟨le_rfl, ?_, fun j hj hlt => by simp [findLastPrefixLeWithCost] at hj hlt; omega,
      by simp [findLastPrefixLeWithCost]⟩
    simpa [findLastPrefixLeWithCost] using hfeas
  | node a h s sd mp l r ihl ihr =>
    obtain ⟨⟨hh, hcl, hcr⟩, ⟨hlr, hrl, hbl, hbr⟩, ⟨hs, _, hmp, hal, har⟩⟩ := hv
    have hvl : Valid δ l := ⟨hcl, hbl, hal⟩
    have hvr : Valid δ r := ⟨hcr, hbr, har⟩
    have hllen : l.size = l.toList.length := hal.size_eq_length
    have hrlen : r.size = r.toList.length := har.size_eq_length
    simp only [← cachedHeight_eq_toUnitAVL] at hh
    simp only [minPref_node] at hfeas
    simp only [findLastPrefixLeWithCost, cachedHeight_node, size_node]
    split_ifs with hr_ok
    · obtain ⟨hr1, hr2, hr3, hrc⟩ := ihr hvr (target := target - (l.sumDelta + δ a)) (by omega)
      refine ⟨by omega, ?_, ?_, by omega⟩
      · have htake : (SeqAVL.node a h s sd mp l r).toList.take (l.size + 1 +
            (findLastPrefixLeWithCost δ (target - (l.sumDelta + δ a)) r).1) =
            l.toList ++ a :: r.toList.take
              (findLastPrefixLeWithCost δ (target - (l.sumDelta + δ a)) r).1 := by
          rw [toList_node, List.take_append, List.take_of_length_le (by omega)]
          have hsub : l.size + 1 +
              (findLastPrefixLeWithCost δ (target - (l.sumDelta + δ a)) r).1 - l.toList.length =
              (findLastPrefixLeWithCost δ (target - (l.sumDelta + δ a)) r).1 + 1 := by omega
          rw [hsub, List.take_succ_cons]
        rw [htake, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          ← hal.sumDelta_eq]
        omega
      · intro j hj hlt
        have hj' : j - l.size - 1 ≤ r.size := by omega
        have hlt' : (findLastPrefixLeWithCost δ (target - (l.sumDelta + δ a)) r).1 <
            j - l.size - 1 := by omega
        have hgt := hr3 (j - l.size - 1) hj' hlt'
        have htake : (SeqAVL.node a h s sd mp l r).toList.take j =
            l.toList ++ a :: r.toList.take (j - l.size - 1) := by
          rw [toList_node, List.take_append, List.take_of_length_le (by omega)]
          have hsub : j - l.toList.length = (j - l.size - 1) + 1 := by omega
          rw [hsub, List.take_succ_cons]
        rw [htake, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
          ← hal.sumDelta_eq]
        omega
    · have hl_ok : l.minPref ≤ target := by omega
      obtain ⟨hl1, hl2, hl3, hlc⟩ := ihl hvl hl_ok
      refine ⟨by omega, ?_, ?_, by omega⟩
      · have htake : (SeqAVL.node a h s sd mp l r).toList.take
            (findLastPrefixLeWithCost δ target l).1 =
            l.toList.take (findLastPrefixLeWithCost δ target l).1 := by
          rw [toList_node, List.take_append_of_le_length (by omega)]
        rw [htake]; exact hl2
      · intro j hj hlt
        by_cases hjl : j ≤ l.size
        · have htake : (SeqAVL.node a h s sd mp l r).toList.take j = l.toList.take j := by
            rw [toList_node, List.take_append_of_le_length (by omega)]
          rw [htake]; exact hl3 j hjl hlt
        · have htake : (SeqAVL.node a h s sd mp l r).toList.take j =
              l.toList ++ a :: r.toList.take (j - l.size - 1) := by
            rw [toList_node, List.take_append, List.take_of_length_le (by omega)]
            have hsub : j - l.toList.length = (j - l.size - 1) + 1 := by omega
            rw [hsub, List.take_succ_cons]
          rw [htake, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
            ← hal.sumDelta_eq]
          have hrmin := listMinPref_le_take (r.toList.map δ) (j - l.size - 1)
          rw [← List.map_take, ← har.minPref_eq] at hrmin
          omega

/-! ### Contiguous Subsequence Cut-and-Paste (`moveRangeWithCost`) -/

/-- Cut the contiguous slice `[lo, hi)` out of `t` and reinsert it at index `dest` of the remaining
sequence (for `lo ≤ hi ≤ t.size`), returning `(tree', visits)` in `O(log n)` visits. -/
@[expose] def moveRangeWithCost (δ : τ → ℤ) (lo hi dest : ℕ) (t : SeqAVL τ) : SeqAVL τ × ℕ :=
  let s1 := splitAtWithCost δ hi t
  let s2 := splitAtWithCost δ lo s1.1
  let rem := concatWithCost δ s2.1 s1.2.1
  let s3 := splitAtWithCost δ dest rem.1
  let m1 := concatWithCost δ s3.1 s2.2.1
  let m2 := concatWithCost δ m1.1 s3.2.1
  (m2.1, s1.2.2 + s2.2.2 + rem.2 + s3.2.2 + m1.2 + m2.2)

/-- Exact correctness and `O(log n)` visit bound for `moveRangeWithCost`. -/
theorem moveRangeWithCost_spec {δ : τ → ℤ} {t : SeqAVL τ} (hv : Valid δ t) (lo hi dest : ℕ) :
    let res := moveRangeWithCost δ lo hi dest t
    let pref := (t.toList.take hi).take lo
    let mid := (t.toList.take hi).drop lo
    let suff := t.toList.drop hi
    let remList := pref ++ suff
    Valid δ res.1 ∧
    res.1.toList = remList.take dest ++ mid ++ remList.drop dest ∧
    res.2 ≤ 50 * Nat.log 2 (t.size + 1) + 20 := by
  obtain ⟨hs1l, hs1r, hs1ltl, hs1rtl, hs1c⟩ := splitAtWithCost_spec hv hi
  obtain ⟨hs2l, hs2r, hs2ltl, hs2rtl, hs2c⟩ := splitAtWithCost_spec hs1l lo
  obtain ⟨hremv, hremtl, _, hremc⟩ := concatWithCost_spec hs2l hs1r
  obtain ⟨hs3l, hs3r, hs3ltl, hs3rtl, hs3c⟩ := splitAtWithCost_spec hremv dest
  obtain ⟨hm1v, hm1tl, _, hm1c⟩ := concatWithCost_spec hs3l hs2r
  obtain ⟨hm2v, hm2tl, _, hm2c⟩ := concatWithCost_spec hm1v hs3r
  have hlog : ∀ {u : SeqAVL τ}, Valid δ u → u.size ≤ t.size →
      u.cachedHeight ≤ 2 * Nat.log 2 (t.size + 1) := fun hu hsz =>
    le_trans hu.cachedHeight_le_two_mul_log
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hsz 1)))
  have hts : t.size = t.toList.length := hv.2.2.size_eq_length
  have hs1ls : (splitAtWithCost δ hi t).1.size ≤ t.size := by
    rw [hs1l.2.2.size_eq_length, hs1ltl, hts, List.length_take]; omega
  have hs1rs : (splitAtWithCost δ hi t).2.1.size ≤ t.size := by
    rw [hs1r.2.2.size_eq_length, hs1rtl, hts, List.length_drop]; omega
  have hs2ls : (splitAtWithCost δ lo (splitAtWithCost δ hi t).1).1.size ≤ t.size := by
    rw [hs2l.2.2.size_eq_length, hs2ltl, hs1ltl, hts, List.length_take, List.length_take]; omega
  have hs2rs : (splitAtWithCost δ lo (splitAtWithCost δ hi t).1).2.1.size ≤ t.size := by
    rw [hs2r.2.2.size_eq_length, hs2rtl, hs1ltl, hts, List.length_drop, List.length_take]; omega
  have hrems : (concatWithCost δ (splitAtWithCost δ lo (splitAtWithCost δ hi t).1).1
      (splitAtWithCost δ hi t).2.1).1.size ≤ t.size := by
    rw [hremv.2.2.size_eq_length, hremtl, hs2ltl, hs1ltl, hs1rtl, List.length_append, hts,
      List.length_take, List.length_take, List.length_drop]
    omega
  have hs3ls : (splitAtWithCost δ dest (concatWithCost δ
      (splitAtWithCost δ lo (splitAtWithCost δ hi t).1).1
      (splitAtWithCost δ hi t).2.1).1).1.size ≤ t.size := by
    rw [hs3l.2.2.size_eq_length, hs3ltl, List.length_take, ← hremv.2.2.size_eq_length]
    omega
  have hs3rs : (splitAtWithCost δ dest (concatWithCost δ
      (splitAtWithCost δ lo (splitAtWithCost δ hi t).1).1
      (splitAtWithCost δ hi t).2.1).1).2.1.size ≤ t.size := by
    rw [hs3r.2.2.size_eq_length, hs3rtl, List.length_drop, ← hremv.2.2.size_eq_length]
    omega
  have hm1s : (concatWithCost δ (splitAtWithCost δ dest (concatWithCost δ
      (splitAtWithCost δ lo (splitAtWithCost δ hi t).1).1
      (splitAtWithCost δ hi t).2.1).1).1
      (splitAtWithCost δ lo (splitAtWithCost δ hi t).1).2.1).1.size ≤ t.size := by
    rw [hm1v.2.2.size_eq_length, hm1tl, hs3ltl, hs2rtl, hremtl, hs2ltl, hs1ltl, hs1rtl,
      List.length_append, hts, List.length_take, List.length_append, List.length_take,
      List.length_take, List.length_drop, List.length_drop, List.length_take]
    omega
  have ht_h := hlog hv le_rfl
  have hs1l_h := hlog hs1l hs1ls
  have hs1r_h := hlog hs1r hs1rs
  have hs2l_h := hlog hs2l hs2ls
  have hs2r_h := hlog hs2r hs2rs
  have hrem_h := hlog hremv hrems
  have hs3l_h := hlog hs3l hs3ls
  have hs3r_h := hlog hs3r hs3rs
  have hm1_h := hlog hm1v hm1s
  refine ⟨hm2v, ?_, ?_⟩
  · simp only [moveRangeWithCost]
    rw [hm2tl, hm1tl, hs3ltl, hs3rtl, hremtl, hs2ltl, hs2rtl, hs1ltl, hs1rtl]
  · simp only [moveRangeWithCost]
    omega

end Structure

end SeqAVL

end Papers.arxiv_2203_14310
