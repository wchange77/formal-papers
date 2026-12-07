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

/-!
# Dynamic Key-Value AVL Dictionary (`AVLMap`)

This module provides an executable key-value AVL dictionary `AVLMap κ ν` projecting structurally
onto `Cslib.DataStructure.AVLTree κ`, inheriting strict BST ordering, AVL balance, and the
logarithmic height bound `t.cachedHeight ≤ 2 * Nat.log 2 ((elements t).card + 1)`.

It supports `O(log n)` insertion (`insertWithCost`, updating the value if the key is already
present) and `O(log n)` lookup (`findWithCost`), enabling `O(s log s)` bottom-up DP sweeps in
`OneMachineSqrt`, `OneMachineCubeRoot`, and `MultiMachineDynamic`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

universe u v

/-- A dynamic height-balanced AVL dictionary mapping keys `κ` to values `ν`. -/
inductive AVLMap (κ : Type u) (ν : Type v) where
  /-- Empty dictionary. -/
  | nil : AVLMap κ ν
  /-- Internal node storing `key`, `val`, `cachedHeight`, and children. -/
  | node (key : κ) (val : ν) (cachedHeight : ℕ)
      (left : AVLMap κ ν) (right : AVLMap κ ν) : AVLMap κ ν
  deriving DecidableEq

namespace AVLMap

section Basic

variable {κ : Type u} {ν : Type v}

/-- Forget values to project onto `Cslib.DataStructure.AVLTree κ`. -/
@[expose] def toAVLTree : AVLMap κ ν → AVLTree κ
  | .nil => .nil
  | .node k _ h l r => .node k h l.toAVLTree r.toAVLTree

/-- Cached subtree height in `O(1)`. -/
@[expose] def cachedHeight : AVLMap κ ν → ℕ
  | .nil => 0
  | .node _ _ h _ _ => h

/-- In-order list of `(key, value)` pairs. -/
@[expose] def toList : AVLMap κ ν → List (κ × ν)
  | .nil => []
  | .node k v _ l r => l.toList ++ (k, v) :: r.toList

@[simp] theorem toAVLTree_nil : toAVLTree (.nil : AVLMap κ ν) = .nil := rfl
@[simp] theorem toAVLTree_node (k : κ) (v : ν) (h : ℕ) (l r : AVLMap κ ν) :
    toAVLTree (.node k v h l r) = .node k h l.toAVLTree r.toAVLTree := rfl
@[simp] theorem cachedHeight_eq_toAVLTree (t : AVLMap κ ν) :
    t.cachedHeight = t.toAVLTree.cachedHeight := by cases t <;> rfl
@[simp] theorem cachedHeight_nil : cachedHeight (.nil : AVLMap κ ν) = 0 := rfl
@[simp] theorem cachedHeight_node (k : κ) (v : ν) (h : ℕ) (l r : AVLMap κ ν) :
    cachedHeight (.node k v h l r) = h := rfl
@[simp] theorem toList_nil : toList (.nil : AVLMap κ ν) = [] := rfl
@[simp] theorem toList_node (k : κ) (v : ν) (h : ℕ) (l r : AVLMap κ ν) :
    toList (.node k v h l r) = l.toList ++ (k, v) :: r.toList := rfl

/-- Smart node constructor maintaining cached height. -/
@[expose] def mkNode (k : κ) (v : ν) (l r : AVLMap κ ν) : AVLMap κ ν :=
  .node k v (1 + max l.cachedHeight r.cachedHeight) l r

@[simp]
theorem toAVLTree_mkNode (k : κ) (v : ν) (l r : AVLMap κ ν) :
    (mkNode k v l r).toAVLTree = AVLTree.mkNode k l.toAVLTree r.toAVLTree := by
  simp [mkNode, AVLTree.mkNode]

@[simp]
theorem toList_mkNode (k : κ) (v : ν) (l r : AVLMap κ ν) :
    (mkNode k v l r).toList = l.toList ++ (k, v) :: r.toList := rfl

/-- Single right rotation. -/
@[expose] def rotateRight (k : κ) (v : ν) : AVLMap κ ν → AVLMap κ ν → AVLMap κ ν
  | .node lk lv _ ll lr, r => mkNode lk lv ll (mkNode k v lr r)
  | .nil, r => mkNode k v .nil r

/-- Single left rotation. -/
@[expose] def rotateLeft (k : κ) (v : ν) (l : AVLMap κ ν) : AVLMap κ ν → AVLMap κ ν
  | .node rk rv _ rl rr => mkNode rk rv (mkNode k v l rl) rr
  | .nil => mkNode k v l .nil

theorem toAVLTree_rotateRight (k : κ) (v : ν) (l r : AVLMap κ ν) :
    (rotateRight k v l r).toAVLTree = AVLTree.rotateRight k l.toAVLTree r.toAVLTree := by
  cases l <;> simp [rotateRight, AVLTree.rotateRight]

theorem toAVLTree_rotateLeft (k : κ) (v : ν) (l r : AVLMap κ ν) :
    (rotateLeft k v l r).toAVLTree = AVLTree.rotateLeft k l.toAVLTree r.toAVLTree := by
  cases r <;> simp [rotateLeft, AVLTree.rotateLeft]

theorem toList_rotateRight (k : κ) (v : ν) (l r : AVLMap κ ν) :
    (rotateRight k v l r).toList = l.toList ++ (k, v) :: r.toList := by
  cases l <;> simp [rotateRight, List.append_assoc]

theorem toList_rotateLeft (k : κ) (v : ν) (l r : AVLMap κ ν) :
    (rotateLeft k v l r).toList = l.toList ++ (k, v) :: r.toList := by
  cases r <;> simp [rotateLeft, List.append_assoc]

/-- AVL rebalancing combinator matching `Cslib.DataStructure.AVLTree.balance`. -/
@[expose] def balance (k : κ) (v : ν) (l r : AVLMap κ ν) : AVLMap κ ν :=
  if r.cachedHeight + 1 < l.cachedHeight then
    match l with
    | .nil => mkNode k v l r
    | .node lk lv _ ll lr =>
      if lr.cachedHeight ≤ ll.cachedHeight then
        rotateRight k v l r
      else
        rotateRight k v (rotateLeft lk lv ll lr) r
  else if l.cachedHeight + 1 < r.cachedHeight then
    match r with
    | .nil => mkNode k v l r
    | .node rk rv _ rl rr =>
      if rl.cachedHeight ≤ rr.cachedHeight then
        rotateLeft k v l r
      else
        rotateLeft k v l (rotateRight rk rv rl rr)
  else
    mkNode k v l r

theorem toAVLTree_balance (k : κ) (v : ν) (l r : AVLMap κ ν) :
    (balance k v l r).toAVLTree = AVLTree.balance k l.toAVLTree r.toAVLTree := by
  unfold balance AVLTree.balance
  simp only [cachedHeight_eq_toAVLTree]
  split_ifs with h1 h2
  · cases l with
    | nil => simp [toAVLTree_mkNode]
    | node lk lv lh ll lr =>
      simp only [toAVLTree_node]
      split_ifs
      · simpa [toAVLTree_node] using toAVLTree_rotateRight k v (.node lk lv lh ll lr) r
      · rw [toAVLTree_rotateRight, toAVLTree_rotateLeft]
  · cases r with
    | nil => simp [toAVLTree_mkNode]
    | node rk rv rh rl rr =>
      simp only [toAVLTree_node]
      split_ifs
      · simpa [toAVLTree_node] using toAVLTree_rotateLeft k v l (.node rk rv rh rl rr)
      · rw [toAVLTree_rotateLeft, toAVLTree_rotateRight]
  · exact toAVLTree_mkNode k v l r

theorem toList_balance (k : κ) (v : ν) (l r : AVLMap κ ν) :
    (balance k v l r).toList = l.toList ++ (k, v) :: r.toList := by
  unfold balance
  split_ifs
  · cases l with
    | nil => rfl
    | node lk lv _ ll lr =>
      dsimp only
      split_ifs
      · exact toList_rotateRight k v _ r
      · rw [toList_rotateRight, toList_rotateLeft]; rfl
  · cases r with
    | nil => rfl
    | node rk rv _ rl rr =>
      dsimp only
      split_ifs
      · exact toList_rotateLeft k v l _
      · rw [toList_rotateLeft, toList_rotateRight]; rfl
  · rfl

variable [LinearOrder κ]

/-- Stored key set, inherited from `Cslib.DataStructure.AVLTree.elements`. -/
@[expose] def keys (t : AVLMap κ ν) : Finset κ :=
  t.toAVLTree.elements

/-- The empty `AVLMap` has empty key set. -/
theorem keys_nil : (.nil : AVLMap κ ν).keys = ∅ := rfl

/-- `AVLMap.keys` equals the underlying `AVLTree.elements`. -/
theorem keys_eq_elements (t : AVLMap κ ν) : t.keys = t.toAVLTree.elements := rfl

/-- Validity invariant: the underlying `Cslib.DataStructure.AVLTree` is valid. -/
@[expose] def Valid (t : AVLMap κ ν) : Prop :=
  t.toAVLTree.Valid

theorem valid_nil : Valid (.nil : AVLMap κ ν) :=
  AVLTree.valid_nil

theorem Valid.cachedHeight_le_two_mul_log {t : AVLMap κ ν} (hv : Valid t) :
    t.cachedHeight ≤ 2 * Nat.log 2 ((keys t).card + 1) := by
  rw [cachedHeight_eq_toAVLTree]
  exact AVLTree.Valid.cachedHeight_le_two_mul_log hv

theorem mem_keys_iff_exists_toList {t : AVLMap κ ν} {k : κ} :
    k ∈ keys t ↔ ∃ v, (k, v) ∈ t.toList := by
  induction t with
  | nil => simp [keys]
  | node k' v' h l r ihl ihr =>
    simp only [keys, toAVLTree_node, AVLTree.mem_elements_node, toList_node, List.mem_append,
      List.mem_cons]
    constructor
    · rintro (rfl | hl | hr)
      · exact ⟨v', Or.inr (Or.inl rfl)⟩
      · obtain ⟨v, hv⟩ := ihl.mp hl; exact ⟨v, Or.inl hv⟩
      · obtain ⟨v, hv⟩ := ihr.mp hr; exact ⟨v, Or.inr (Or.inr hv)⟩
    · rintro ⟨v, hl | heq | hr⟩
      · exact Or.inr (Or.inl (ihl.mpr ⟨v, hl⟩))
      · exact Or.inl (Prod.mk.inj heq).1
      · exact Or.inr (Or.inr (ihr.mpr ⟨v, hr⟩))

/-- Lookup key `k` returning `(Option ν, visits)`. -/
@[expose] def findWithCost (k : κ) : AVLMap κ ν → Option ν × ℕ
  | .nil => (none, 1)
  | .node k' v' _ l r =>
    if k < k' then
      let res := findWithCost k l
      (res.1, res.2 + 1)
    else if k' < k then
      let res := findWithCost k r
      (res.1, res.2 + 1)
    else
      (some v', 1)

/-- Lookup in an empty `AVLMap` returns `(none, 1)`. -/
theorem findWithCost_nil (k : κ) : findWithCost k (.nil : AVLMap κ ν) = (none, 1) := rfl

/-- Insert or overwrite `(k, v)` in an `AVLMap`, returning `(map', visits)`. -/
@[expose] def insertWithCost (k : κ) (v : ν) : AVLMap κ ν → AVLMap κ ν × ℕ
  | .nil => (mkNode k v .nil .nil, 1)
  | .node k' v' h l r =>
    if k < k' then
      let res := insertWithCost k v l
      (balance k' v' res.1 r, res.2 + 1)
    else if k' < k then
      let res := insertWithCost k v r
      (balance k' v' l res.1, res.2 + 1)
    else
      (.node k' v h l r, 1)

theorem toAVLTree_insertWithCost (k : κ) (v : ν) (t : AVLMap κ ν) :
    (insertWithCost k v t).1.toAVLTree = AVLTree.insert k t.toAVLTree := by
  induction t with
  | nil => simp [insertWithCost, AVLTree.insert, toAVLTree_mkNode]
  | node k' v' h l r ihl ihr =>
    simp only [insertWithCost, AVLTree.insert, toAVLTree_node]
    split_ifs
    · rw [toAVLTree_balance, ihl]
    · rw [toAVLTree_balance, ihr]
    · rfl

/-- Exact lookup specification and `O(height)` visit bound for `findWithCost`. -/
theorem findWithCost_spec (k : κ) {t : AVLMap κ ν} (hv : Valid t) :
    ((findWithCost k t).1 = none ↔ k ∉ keys t) ∧
    (∀ v, (findWithCost k t).1 = some v ↔ (k, v) ∈ t.toList) ∧
    (findWithCost k t).2 ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => simp [findWithCost, keys]
  | node k' v' h l r ihl ihr =>
    obtain ⟨⟨hol, hor, hl_lt, hr_gt⟩, ⟨hh, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := hv
    have hvl : Valid l := ⟨hol, hcl, hbl⟩
    have hvr : Valid r := ⟨hor, hcr, hbr⟩
    simp only [findWithCost, cachedHeight_node]
    split_ifs with hlt hgt
    · obtain ⟨hnone, hsome, hc⟩ := ihl hvl
      refine ⟨?_, ?_, by rw [cachedHeight_eq_toAVLTree] at hc; omega⟩
      · rw [hnone]
        simp only [keys, toAVLTree_node, AVLTree.mem_elements_node, not_or]
        exact ⟨fun hnot => ⟨ne_of_lt hlt, hnot, fun hr => not_lt_of_gt hlt (hr_gt k hr)⟩,
          fun ⟨_, hnot, _⟩ => hnot⟩
      · intro v
        rw [hsome, toList_node, List.mem_append, List.mem_cons]
        constructor
        · exact fun h1 => Or.inl h1
        · rintro (h1 | h2 | h3)
          · exact h1
          · exact absurd (Prod.mk.inj h2).1 (ne_of_lt hlt)
          · exact absurd (hr_gt k (mem_keys_iff_exists_toList.mpr ⟨v, h3⟩)) (not_lt_of_gt hlt)
    · obtain ⟨hnone, hsome, hc⟩ := ihr hvr
      refine ⟨?_, ?_, by rw [cachedHeight_eq_toAVLTree] at hc; omega⟩
      · rw [hnone]
        simp only [keys, toAVLTree_node, AVLTree.mem_elements_node, not_or]
        exact ⟨fun hnot => ⟨ne_of_gt hgt, fun hl => not_lt_of_gt hgt (hl_lt k hl), hnot⟩,
          fun ⟨_, _, hnot⟩ => hnot⟩
      · intro v
        rw [hsome, toList_node, List.mem_append, List.mem_cons]
        constructor
        · exact fun h3 => Or.inr (Or.inr h3)
        · rintro (h1 | h2 | h3)
          · exact absurd (hl_lt k (mem_keys_iff_exists_toList.mpr ⟨v, h1⟩)) (not_lt_of_gt hgt)
          · exact absurd (Prod.mk.inj h2).1 (ne_of_gt hgt)
          · exact h3
    · have hkeq : k = k' := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst hkeq
      refine ⟨?_, ?_, by omega⟩
      · simp [keys]
      · intro v
        simp only [Option.some.injEq, toList_node, List.mem_append, List.mem_cons, Prod.mk.injEq,
          true_and]
        constructor
        · rintro rfl; exact Or.inr (Or.inl rfl)
        · rintro (h1 | h2 | h3)
          · exact absurd (hl_lt k (mem_keys_iff_exists_toList.mpr ⟨v, h1⟩)) (lt_irrefl k)
          · exact h2.symm
          · exact absurd (hr_gt k (mem_keys_iff_exists_toList.mpr ⟨v, h3⟩)) (lt_irrefl k)

/-- Full specification of `insertWithCost`: preserves `Valid`, updates key set, maps `k ↦ v` while
preserving all other bindings, and visits `≤ t.cachedHeight + 1` nodes. -/
theorem insertWithCost_spec (k : κ) (v : ν) {t : AVLMap κ ν} (hv : Valid t) :
    let res := insertWithCost k v t
    Valid res.1 ∧
    keys res.1 = Insert.insert k (keys t) ∧
    (findWithCost k res.1).1 = some v ∧
    (∀ k', k' ≠ k → (findWithCost k' res.1).1 = (findWithCost k' t).1) ∧
    res.2 ≤ t.cachedHeight + 1 := by
  have hv' : Valid (insertWithCost k v t).1 := by
    unfold Valid
    rw [toAVLTree_insertWithCost]
    exact AVLTree.valid_insert hv k
  have hkeys : keys (insertWithCost k v t).1 = Insert.insert k (keys t) := by
    simp only [keys, toAVLTree_insertWithCost, AVLTree.elements_insert]
  have hmem_cost : ((k, v) ∈ (insertWithCost k v t).1.toList ∧
      (∀ k' v', k' ≠ k → ((k', v') ∈ (insertWithCost k v t).1.toList ↔
        (k', v') ∈ t.toList)) ∧
      (insertWithCost k v t).2 ≤ t.cachedHeight + 1) := by
    clear hv' hkeys
    induction t with
    | nil =>
      refine ⟨by simp [insertWithCost], ?_, by simp [insertWithCost]⟩
      intro k' v' hne
      simp [insertWithCost, hne]
    | node k₀ v₀ h l r ihl ihr =>
      obtain ⟨⟨hol, hor, hl_lt, hr_gt⟩, ⟨hh, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := hv
      have hvl : Valid l := ⟨hol, hcl, hbl⟩
      have hvr : Valid r := ⟨hor, hcr, hbr⟩
      simp only [insertWithCost, cachedHeight_node]
      split_ifs with hlt hgt
      · obtain ⟨hm, hoth, hc⟩ := ihl hvl
        refine ⟨?_, ?_, by rw [cachedHeight_eq_toAVLTree] at hc; omega⟩
        · rw [toList_balance, List.mem_append]; exact Or.inl hm
        · intro k' v' hne
          simp only [toList_balance, toList_node, List.mem_append, List.mem_cons,
            hoth k' v' hne]
      · obtain ⟨hm, hoth, hc⟩ := ihr hvr
        refine ⟨?_, ?_, by rw [cachedHeight_eq_toAVLTree] at hc; omega⟩
        · rw [toList_balance, List.mem_append, List.mem_cons]; exact Or.inr (Or.inr hm)
        · intro k' v' hne
          simp only [toList_balance, toList_node, List.mem_append, List.mem_cons,
            hoth k' v' hne]
      · have hkeq : k = k₀ := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst hkeq
        refine ⟨by rw [toList_node, List.mem_append, List.mem_cons]; exact Or.inr (Or.inl rfl),
          ?_, by omega⟩
        intro k' v' hne
        simp only [toList_node, List.mem_append, List.mem_cons, Prod.mk.injEq, hne, false_and,
          false_or]
  obtain ⟨hm, hoth, hc⟩ := hmem_cost
  refine ⟨hv', hkeys, (findWithCost_spec k hv').2.1 v |>.mpr hm, ?_, hc⟩
  intro k' hne
  cases hf : (findWithCost k' t).1 with
  | none =>
    have hnot : k' ∉ keys t := (findWithCost_spec k' hv).1.mp hf
    have hnot' : k' ∉ keys (insertWithCost k v t).1 := by
      rw [hkeys, Finset.mem_insert, not_or]; exact ⟨hne, hnot⟩
    exact (findWithCost_spec k' hv').1.mpr hnot'
  | some v' =>
    have hmem := (findWithCost_spec k' hv).2.1 v' |>.mp hf
    exact (findWithCost_spec k' hv').2.1 v' |>.mpr ((hoth k' v' hne).mpr hmem)

end Basic

end AVLMap

end Papers.arxiv_2203_14310
