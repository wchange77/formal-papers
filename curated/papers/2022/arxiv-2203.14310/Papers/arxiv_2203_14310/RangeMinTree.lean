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

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Concrete 1D Static Range-Minimum Tree with Leaf Deletion

This module provides `optMin`, `listOptMin`, and `RangeMinTree`, a concrete height-balanced 1D
segment / range-minimum tree with `O(log n)` leaf deletion and `O(log n)` open-range, prefix,
and suffix-minimum queries (used in `lemma:decremental_active` and as the inner layer of
`RangeTree2D`).

## Main definitions

- `optMin`, `listOptMin`: optional minimum (`none` acts as `+∞`).
- `RangeMinTree`: static 1D range-minimum tree over keys `α` and optional values `Option β`.
- `RangeMinTree.buildWithCost`, `RangeMinTree.build`, `RangeMinTree.buildVisits`.
- `RangeMinTree.deleteWithCost`, `RangeMinTree.eraseKeyList`.
- `RangeMinTree.filterOptMin`, `RangeMinTree.prefixMinLt`, `RangeMinTree.suffixMinGt`,
  `RangeMinTree.suffixMinGe`, `RangeMinTree.rangeMinOpen`.

## Main results

- `RangeMinTree.buildVisits_le`, `RangeMinTree.height_build_le`, `RangeMinTree.build_spec`.
- `RangeMinTree.deleteWithCost_spec`: deletion preserves validity and visits `≤ height + 1` nodes.
- `RangeMinTree.prefixMinLt_spec`, `RangeMinTree.suffixMinGt_spec`,
  `RangeMinTree.suffixMinGe_spec`, `RangeMinTree.rangeMinOpen_spec`.
-/

public section

namespace Papers.arxiv_2203_14310

universe u v

/-! ### Optional Minimum Helper (`none` = `+∞`) -/

/-- Minimum of two `Option β` values, where `none` represents `+∞`. -/
@[expose] def optMin {β : Type v} [LinearOrder β] : Option β → Option β → Option β
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- `optMin` on two `some` values takes their minimum. -/
theorem optMin_some_some {β : Type v} [LinearOrder β] (a b : β) :
    optMin (some a) (some b) = some (min a b) := rfl

section OptMin

variable {β : Type v} [LinearOrder β]

@[simp] theorem optMin_none_left (b : Option β) : optMin none b = b := rfl

@[simp] theorem optMin_none_right (a : Option β) : optMin a none = a := by cases a <;> rfl

theorem optMin_comm (a b : Option β) : optMin a b = optMin b a := by
  cases a <;> cases b <;> simp [optMin, min_comm]

theorem optMin_assoc (a b c : Option β) : optMin (optMin a b) c = optMin a (optMin b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMin, min_assoc]

/-- List fold of `optMin` over a list of `Option β`. -/
@[expose] def listOptMin (l : List (Option β)) : Option β :=
  l.foldr optMin none

@[simp] theorem listOptMin_nil : listOptMin ([] : List (Option β)) = none := rfl

@[simp] theorem listOptMin_cons (a : Option β) (l : List (Option β)) :
    listOptMin (a :: l) = optMin a (listOptMin l) := rfl

theorem listOptMin_append (l₁ l₂ : List (Option β)) :
    listOptMin (l₁ ++ l₂) = optMin (listOptMin l₁) (listOptMin l₂) := by
  induction l₁ with
  | nil => simp
  | cons a tl ih => simp [ih, optMin_assoc]

/-- `listOptMin l = none` iff every element in `l` is `none`. -/
theorem listOptMin_eq_none_iff {l : List (Option β)} :
    listOptMin l = none ↔ ∀ x ∈ l, x = none := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases a with
    | none => simp [ih]
    | some v =>
      simp only [listOptMin_cons, List.mem_cons, forall_eq_or_imp, reduceCtorEq, false_and,
        iff_false]
      cases h : listOptMin tl <;> simp [optMin]

/-- `listOptMin l = some v` iff `some v ∈ l` and `v ≤ u` for all `some u ∈ l`. -/
theorem listOptMin_eq_some_iff {l : List (Option β)} {v : β} :
    listOptMin l = some v ↔ some v ∈ l ∧ ∀ u, some u ∈ l → v ≤ u := by
  induction l generalizing v with
  | nil => simp
  | cons a tl ih =>
    cases a with
    | none =>
      simp only [listOptMin_cons, optMin_none_left, List.mem_cons, reduceCtorEq, false_or]
      exact ih
    | some w =>
      cases htl : listOptMin tl with
      | none =>
        have hall := listOptMin_eq_none_iff.mp htl
        simp only [listOptMin_cons, htl, optMin_none_right, Option.some.injEq, List.mem_cons]
        constructor
        · rintro rfl
          refine ⟨Or.inl rfl, fun u hu => ?_⟩
          rcases hu with rfl | hu
          · exact le_rfl
          · exact absurd (hall _ hu) (by simp)
        · rintro ⟨rfl | hv, _⟩
          · rfl
          · exact absurd (hall _ hv) (by simp)
      | some m =>
        obtain ⟨hm_mem, hm_le⟩ := ih.mp htl
        simp only [listOptMin_cons, htl, optMin, Option.some.injEq, List.mem_cons]
        constructor
        · rintro rfl
          constructor
          · rcases le_total w m with hwm | hmw
            · rw [min_eq_left hwm]; exact Or.inl rfl
            · rw [min_eq_right hmw]; exact Or.inr hm_mem
          · intro u hu
            rcases hu with huw | hu
            · rw [huw]; exact min_le_left w m
            · exact le_trans (min_le_right w m) (hm_le u hu)
        · rintro ⟨rfl | hv, hle⟩
          · exact min_eq_left (hle m (Or.inr hm_mem))
          · have hvm : m ≤ v := hm_le v hv
            have hvw : v ≤ w := hle w (Or.inl rfl)
            have hmv : v ≤ m := hle m (Or.inr hm_mem)
            have heq : v = m := le_antisymm hmv hvm
            subst heq
            exact min_eq_right hvw

/-- `listOptMin` agrees on two lists whenever each `some` element of one is bounded below by a
`some` element of the other. -/
theorem listOptMin_eq_of_dom {l₁ l₂ : List (Option β)}
    (h12 : ∀ v : β, some v ∈ l₁ → ∃ u ≤ v, some u ∈ l₂)
    (h21 : ∀ u : β, some u ∈ l₂ → ∃ v ≤ u, some v ∈ l₁) :
    listOptMin l₁ = listOptMin l₂ := by
  cases h1 : listOptMin l₁ with
  | none =>
    symm
    rw [listOptMin_eq_none_iff]
    intro x hx
    cases x with
    | none => rfl
    | some u =>
      obtain ⟨v, _, hv1⟩ := h21 u hx
      exact absurd (listOptMin_eq_none_iff.mp h1 _ hv1) (by simp)
  | some v =>
    symm
    rw [listOptMin_eq_some_iff]
    obtain ⟨hv1, hmin1⟩ := listOptMin_eq_some_iff.mp h1
    obtain ⟨u, huv, hu2⟩ := h12 v hv1
    obtain ⟨v', hv'u, hv'1⟩ := h21 u hu2
    have hvv' : v ≤ v' := hmin1 v' hv'1
    have heq : u = v := le_antisymm huv (le_trans hvv' hv'u)
    subst heq
    refine ⟨hu2, fun w hw2 => ?_⟩
    obtain ⟨v'', hv''w, hv''1⟩ := h21 w hw2
    exact le_trans (hmin1 v'' hv''1) hv''w

/-- `listOptMin` depends only on the set of `some` values appearing in the list. -/
theorem listOptMin_congr {l₁ l₂ : List (Option β)}
    (h : ∀ v : β, some v ∈ l₁ ↔ some v ∈ l₂) :
    listOptMin l₁ = listOptMin l₂ :=
  listOptMin_eq_of_dom (fun v hv => ⟨v, le_rfl, (h v).mp hv⟩)
    (fun u hu => ⟨u, le_rfl, (h u).mpr hu⟩)

end OptMin

/-! ### Static Balanced 1D Range-Minimum Tree with Leaf Deletion -/

/-- A static height-balanced 1D segment / range-minimum tree over keys `α` with deletable leaf
values `Option β`, caching subtree height, key span `[lo, hi]`, and subtree minimum value. -/
inductive RangeMinTree (α : Type u) (β : Type v) where
  /-- Empty tree. -/
  | empty : RangeMinTree α β
  /-- Leaf storing key `k` and optional active value `val`. -/
  | leaf (k : α) (val : Option β) : RangeMinTree α β
  /-- Internal node caching height `h`, min/max keys `lo`/`hi`, and subtree minimum `minVal`. -/
  | node (h : ℕ) (lo hi : α) (minVal : Option β)
      (l r : RangeMinTree α β) : RangeMinTree α β

namespace RangeMinTree

section Basic

variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

/-- Cached height of a `RangeMinTree` (`0` for empty, `1` for leaf). -/
@[expose] def height : RangeMinTree α β → ℕ
  | .empty => 0
  | .leaf _ _ => 1
  | .node h _ _ _ _ _ => h

omit [LinearOrder α] [LinearOrder β] in
/-- Height of an empty `RangeMinTree`. -/
theorem height_empty : (.empty : RangeMinTree α β).height = 0 := rfl

omit [LinearOrder α] [LinearOrder β] in
/-- Height of a leaf `RangeMinTree`. -/
theorem height_leaf (k : α) (v : Option β) : (RangeMinTree.leaf k v).height = 1 := rfl

omit [LinearOrder α] [LinearOrder β] in
/-- Height of an internal node `RangeMinTree`. -/
theorem height_node (h : ℕ) (lo hi : α) (m : Option β) (l r : RangeMinTree α β) :
    (RangeMinTree.node h lo hi m l r).height = h := rfl

/-- Cached minimum active value in the subtree. -/
@[expose] def minVal : RangeMinTree α β → Option β
  | .empty => none
  | .leaf _ v => v
  | .node _ _ _ m _ _ => m

/-- Leftmost key in a nonempty tree. -/
@[expose] def minKey? : RangeMinTree α β → Option α
  | .empty => none
  | .leaf k _ => some k
  | .node _ lo _ _ _ _ => some lo

omit [LinearOrder α] [LinearOrder β] in
/-- Leftmost key of an empty `RangeMinTree`. -/
theorem minKey?_empty : (.empty : RangeMinTree α β).minKey? = none := rfl

omit [LinearOrder α] [LinearOrder β] in
/-- Leftmost key of a leaf `RangeMinTree`. -/
theorem minKey?_leaf (k : α) (v : Option β) : (RangeMinTree.leaf k v).minKey? = some k := rfl

omit [LinearOrder α] [LinearOrder β] in
/-- Leftmost key of an internal node `RangeMinTree`. -/
theorem minKey?_node (h : ℕ) (lo hi : α) (m : Option β) (l r : RangeMinTree α β) :
    (RangeMinTree.node h lo hi m l r).minKey? = some lo := rfl

/-- Rightmost key in a nonempty tree. -/
@[expose] def maxKey? : RangeMinTree α β → Option α
  | .empty => none
  | .leaf k _ => some k
  | .node _ _ hi _ _ _ => some hi

omit [LinearOrder α] [LinearOrder β] in
/-- Rightmost key of an empty `RangeMinTree`. -/
theorem maxKey?_empty : (.empty : RangeMinTree α β).maxKey? = none := rfl

omit [LinearOrder α] [LinearOrder β] in
/-- Rightmost key of a leaf `RangeMinTree`. -/
theorem maxKey?_leaf (k : α) (v : Option β) : (RangeMinTree.leaf k v).maxKey? = some k := rfl

omit [LinearOrder α] [LinearOrder β] in
/-- Rightmost key of an internal node `RangeMinTree`. -/
theorem maxKey?_node (h : ℕ) (lo hi : α) (m : Option β) (l r : RangeMinTree α β) :
    (RangeMinTree.node h lo hi m l r).maxKey? = some hi := rfl

/-- In-order list of `(key, optional value)` leaves stored in the tree. -/
@[expose] def toList : RangeMinTree α β → List (α × Option β)
  | .empty => []
  | .leaf k v => [(k, v)]
  | .node _ _ _ _ l r => l.toList ++ r.toList

omit [LinearOrder α] [LinearOrder β] in
/-- In-order list of an empty `RangeMinTree`. -/
theorem toList_empty : (.empty : RangeMinTree α β).toList = [] := rfl

omit [LinearOrder α] [LinearOrder β] in
/-- In-order list of a leaf `RangeMinTree`. -/
theorem toList_leaf (k : α) (v : Option β) : (RangeMinTree.leaf k v).toList = [(k, v)] := rfl

omit [LinearOrder α] [LinearOrder β] in
/-- In-order list of an internal node `RangeMinTree`. -/
theorem toList_node (h : ℕ) (lo hi : α) (m : Option β) (l r : RangeMinTree α β) :
    (RangeMinTree.node h lo hi m l r).toList = l.toList ++ r.toList := rfl

/-- Structural validity invariant of a `RangeMinTree`: cached heights, key bounds, strict key
separation between left and right subtrees, and cached `minVal`. -/
@[expose] def Valid : RangeMinTree α β → Prop
  | .empty => True
  | .leaf _ _ => True
  | .node h lo hi m l r =>
      l.Valid ∧ r.Valid ∧
      h = max l.height r.height + 1 ∧
      l.minKey? = some lo ∧ r.maxKey? = some hi ∧
      (∃ lhi rlo, l.maxKey? = some lhi ∧ r.minKey? = some rlo ∧ lhi < rlo) ∧
      m = optMin l.minVal r.minVal

/-- A valid tree with a `some` `minKey?` has nonempty `toList`. -/
theorem Valid.toList_ne_nil_of_minKey? {t : RangeMinTree α β} (hv : t.Valid) {k : α}
    (hk : t.minKey? = some k) : t.toList ≠ [] := by
  induction t generalizing k with
  | empty => cases hk
  | leaf _ _ => simp [toList]
  | node _ _ _ _ l _ ihl _ =>
    obtain ⟨hlv, _, _, hlmin, _, _, _⟩ := hv
    simp only [minKey?, Option.some.injEq] at hk
    have hlne := ihl hlv (hk ▸ hlmin)
    simp [toList, hlne]

/-- Every key in a valid tree lies in `[lo, hi]`. -/
theorem Valid.key_bounds {t : RangeMinTree α β} (hv : t.Valid) :
    ∀ lo hi, t.minKey? = some lo → t.maxKey? = some hi →
      ∀ p ∈ t.toList, lo ≤ p.1 ∧ p.1 ≤ hi := by
  induction t with
  | empty => intro _ _ h; cases h
  | leaf k v =>
    intro lo hi hlo hhi p hp
    simp only [minKey?, maxKey?, Option.some.injEq] at hlo hhi
    simp only [toList, List.mem_singleton] at hp
    rw [hp, ← hlo, ← hhi]; exact ⟨le_rfl, le_rfl⟩
  | node _ llo rhi _ l r ihl ihr =>
    obtain ⟨hlv, hrv, _, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, _⟩ := hv
    intro lo hi hlo hhi p hp
    simp only [minKey?, maxKey?, Option.some.injEq] at hlo hhi
    subst hlo hhi
    rw [toList, List.mem_append] at hp
    have hl_le : llo ≤ lhi := by
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (hlv.toList_ne_nil_of_minKey? hlmin)
      have hqb := ihl hlv llo lhi hlmin hlmax q hq
      exact le_trans hqb.1 hqb.2
    have hr_le : rlo ≤ rhi := by
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (hrv.toList_ne_nil_of_minKey? hrmin)
      have hqb := ihr hrv rlo rhi hrmin hrmax q hq
      exact le_trans hqb.1 hqb.2
    rcases hp with hpl | hpr
    · have hb := ihl hlv llo lhi hlmin hlmax p hpl
      exact ⟨hb.1, le_trans hb.2 (le_trans (le_of_lt hsep) hr_le)⟩
    · have hb := ihr hrv rlo rhi hrmin hrmax p hpr
      exact ⟨le_trans hl_le (le_trans (le_of_lt hsep) hb.1), hb.2⟩

/-- For a valid tree, `t.minVal` equals `listOptMin (t.toList.map Prod.snd)`. -/
theorem Valid.minVal_eq {t : RangeMinTree α β} (hv : t.Valid) :
    t.minVal = listOptMin (t.toList.map Prod.snd) := by
  induction t with
  | empty => rfl
  | leaf k v => simp [minVal, toList]
  | node _ _ _ m l r ihl ihr =>
    obtain ⟨hlv, hrv, _, _, _, _, hm⟩ := hv
    change m = listOptMin ((l.toList ++ r.toList).map Prod.snd)
    rw [List.map_append, listOptMin_append, hm, ihl hlv, ihr hrv]

/-- Smart internal-node constructor from two nonempty subtrees. -/
@[expose] def mkNode (l r : RangeMinTree α β) : RangeMinTree α β :=
  match l.minKey?, r.maxKey? with
  | some lo, some hi => .node (max l.height r.height + 1) lo hi (optMin l.minVal r.minVal) l r
  | _, _ => .empty

/-- Structurally recursive midpoint-splitting builder with explicit fuel `fuel ≥ xs.length`. -/
@[expose] def buildAux : ℕ → List (α × Option β) → RangeMinTree α β × ℕ
  | _, [] => (.empty, 1)
  | _, [(k, v)] => (.leaf k v, 1)
  | 0, _ => (.empty, 1)
  | fuel + 1, a :: b :: rest =>
    let xs := a :: b :: rest
    let mid := xs.length / 2
    let lres := buildAux fuel (xs.take mid)
    let rres := buildAux fuel (xs.drop mid)
    (mkNode lres.1 rres.1, lres.2 + rres.2 + 1)

/-- Build a balanced `RangeMinTree` from a list of `(key, value)` pairs, returning
`(tree, buildVisits)`. -/
@[expose] def buildWithCost (xs : List (α × Option β)) : RangeMinTree α β × ℕ :=
  buildAux xs.length xs

/-- Build a balanced `RangeMinTree` from a strictly key-sorted list. -/
@[expose] def build (xs : List (α × Option β)) : RangeMinTree α β :=
  (buildWithCost xs).1

/-- Exact node-construction visits performed by `buildWithCost`. -/
@[expose] def buildVisits (xs : List (α × Option β)) : ℕ :=
  (buildWithCost xs).2

omit [LinearOrder α] in
private theorem buildAux_visits_eq : ∀ (fuel : ℕ) (xs : List (α × Option β)),
    xs.length ≤ fuel → xs ≠ [] → (buildAux fuel xs).2 = 2 * xs.length - 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hle hne
    have : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    exact absurd this hne
  | succ fuel ih =>
    intro xs hle hne
    match xs with
    | [] => exact absurd rfl hne
    | [(k, v)] => rfl
    | a :: b :: rest =>
      let ys := a :: b :: rest
      let mid := ys.length / 2
      have hle_ys : ys.length ≤ fuel + 1 := hle
      have hlen : ys.length = rest.length + 2 := rfl
      have hle1 : (ys.take mid).length ≤ fuel := by rw [List.length_take]; omega
      have hle2 : (ys.drop mid).length ≤ fuel := by rw [List.length_drop]; omega
      have hne1 : ys.take mid ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take] at this; simp only [List.length_nil] at this; omega
      have hne2 : ys.drop mid ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_drop] at this; simp only [List.length_nil] at this; omega
      have hc1 := ih (ys.take mid) hle1 hne1
      have hc2 := ih (ys.drop mid) hle2 hne2
      have hsum : (ys.take mid).length + (ys.drop mid).length = ys.length := by
        rw [← List.length_append, List.take_append_drop]
      have hpos1 : 1 ≤ (ys.take mid).length := List.length_pos_of_ne_nil hne1
      have hpos2 : 1 ≤ (ys.drop mid).length := List.length_pos_of_ne_nil hne2
      change (buildAux fuel (ys.take mid)).2 + (buildAux fuel (ys.drop mid)).2 + 1 =
        2 * ys.length - 1
      rw [hc1, hc2]
      omega

omit [LinearOrder α] in
/-- `buildVisits xs` is bounded by `2 * xs.length + 1`. -/
theorem buildVisits_le (xs : List (α × Option β)) :
    buildVisits xs ≤ 2 * xs.length + 1 := by
  by_cases h : xs = []
  · subst h; simp [buildVisits, buildWithCost, buildAux]
  · have := buildAux_visits_eq xs.length xs le_rfl h
    unfold buildVisits buildWithCost
    omega

private theorem buildAux_spec : ∀ (fuel : ℕ) (xs : List (α × Option β)),
    xs.length ≤ fuel → xs.Pairwise (fun p q => p.1 < q.1) →
    (buildAux fuel xs).1.Valid ∧
    (buildAux fuel xs).1.toList = xs ∧
    (buildAux fuel xs).1.minKey? = xs.head?.map Prod.fst ∧
    (buildAux fuel xs).1.maxKey? = xs.getLast?.map Prod.fst := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hle _
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    subst hnil
    simp [buildAux, Valid, toList, minKey?, maxKey?]
  | succ fuel ih =>
    intro xs hle hsort
    match xs with
    | [] => simp [buildAux, Valid, toList, minKey?, maxKey?]
    | [(k, v)] => simp [buildAux, Valid, toList, minKey?, maxKey?]
    | a :: b :: rest =>
      let ys := a :: b :: rest
      let mid := ys.length / 2
      have hle_ys : ys.length ≤ fuel + 1 := hle
      have hlen : ys.length = rest.length + 2 := rfl
      have hle1 : (ys.take mid).length ≤ fuel := by rw [List.length_take]; omega
      have hle2 : (ys.drop mid).length ≤ fuel := by rw [List.length_drop]; omega
      have hne1 : ys.take mid ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take] at this; simp only [List.length_nil] at this; omega
      have hne2 : ys.drop mid ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_drop] at this; simp only [List.length_nil] at this; omega
      have hsplit : ys.take mid ++ ys.drop mid = ys := List.take_append_drop mid ys
      have hsort' : (ys.take mid ++ ys.drop mid).Pairwise (fun p q => p.1 < q.1) := by
        rwa [hsplit]
      have hpw := List.pairwise_append.mp hsort'
      obtain ⟨hlv, hltl, hlmin, hlmax⟩ := ih (ys.take mid) hle1 hpw.1
      obtain ⟨hrv, hrtl, hrmin, hrmax⟩ := ih (ys.drop mid) hle2 hpw.2.1
      have hhead1 : (ys.take mid).head? = ys.head? := by
        cases h1 : ys.take mid with
        | nil => exact absurd h1 hne1
        | cons x xs' =>
          have hcat : (x :: xs') ++ ys.drop mid = ys := h1 ▸ hsplit
          rw [← hcat]; rfl
      have hlast2 : (ys.drop mid).getLast? = ys.getLast? := by
        exact (List.getLast?_append_of_ne_nil (l₁ := ys.take mid) hne2).symm.trans (by rw [hsplit])
      obtain ⟨p1, hp1⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hne1)
      obtain ⟨q1, hq1⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hne1)
      obtain ⟨p2, hp2⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hne2)
      obtain ⟨q2, hq2⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hne2)
      have hsep : q1.1 < p2.1 := hpw.2.2 q1 (List.mem_of_getLast? hq1) p2 (List.mem_of_head? hp2)
      let l := (buildAux fuel (ys.take mid)).1
      let r := (buildAux fuel (ys.drop mid)).1
      have hlmin' : l.minKey? = some p1.1 := by rw [hlmin, hp1]; rfl
      have hlmax' : l.maxKey? = some q1.1 := by rw [hlmax, hq1]; rfl
      have hrmin' : r.minKey? = some p2.1 := by rw [hrmin, hp2]; rfl
      have hrmax' : r.maxKey? = some q2.1 := by rw [hrmax, hq2]; rfl
      have hmk : (buildAux (fuel + 1) ys).1 =
          .node (max l.height r.height + 1) p1.1 q2.1 (optMin l.minVal r.minVal) l r := by
        change mkNode l r = _
        simp [mkNode, hlmin', hrmax']
      rw [hmk]
      refine ⟨⟨hlv, hrv, rfl, hlmin', hrmax', ⟨q1.1, p2.1, hlmax', hrmin', hsep⟩, rfl⟩,
        by change l.toList ++ r.toList = ys; rw [hltl, hrtl, hsplit],
        by change some p1.1 = ys.head?.map Prod.fst; rw [← hhead1, hp1]; rfl,
        by change some q2.1 = ys.getLast?.map Prod.fst; rw [← hlast2, hq2]; rfl⟩

/-- Structural properties of `build xs`: `Valid`, `toList`, `minKey?`, and `maxKey?`. -/
theorem build_spec (xs : List (α × Option β))
    (hsort : xs.Pairwise (fun p q => p.1 < q.1)) :
    (build xs).Valid ∧
    (build xs).toList = xs ∧
    (build xs).minKey? = xs.head?.map Prod.fst ∧
    (build xs).maxKey? = xs.getLast?.map Prod.fst :=
  buildAux_spec xs.length xs le_rfl hsort

omit [LinearOrder α] in
private theorem height_buildAux_le_of_pow (k : ℕ) :
    ∀ (fuel : ℕ) (xs : List (α × Option β)), xs.length ≤ fuel → xs.length ≤ 2 ^ k →
      (buildAux fuel xs).1.height ≤ k + 1 := by
  induction k with
  | zero =>
    intro fuel xs _ hlen
    cases xs with
    | nil => cases fuel <;> simp [buildAux, height]
    | cons a tl =>
      cases tl with
      | nil => cases fuel <;> simp [buildAux, height]
      | cons b _ => simp at hlen
  | succ k ih =>
    intro fuel xs hle hlen
    match xs with
    | [] => cases fuel <;> simp [buildAux, height]
    | [(a, v)] => cases fuel <;> simp [buildAux, height]
    | a :: b :: rest =>
      cases fuel with
      | zero => simp at hle
      | succ fuel =>
        let ys := a :: b :: rest
        let mid := ys.length / 2
        have hle_ys : ys.length ≤ fuel + 1 := hle
        have hlen_bnd : ys.length ≤ 2 ^ (k + 1) := hlen
        have hlen_ys : ys.length = rest.length + 2 := rfl
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        have hle1 : (ys.take mid).length ≤ fuel := by rw [List.length_take]; omega
        have hle2 : (ys.drop mid).length ≤ fuel := by rw [List.length_drop]; omega
        have hlen1 : (ys.take mid).length ≤ 2 ^ k := by rw [List.length_take]; omega
        have hlen2 : (ys.drop mid).length ≤ 2 ^ k := by rw [List.length_drop]; omega
        have hh1 := ih fuel (ys.take mid) hle1 hlen1
        have hh2 := ih fuel (ys.drop mid) hle2 hlen2
        change (mkNode (buildAux fuel (ys.take mid)).1 (buildAux fuel (ys.drop mid)).1).height ≤ _
        unfold mkNode
        cases (buildAux fuel (ys.take mid)).1.minKey? <;>
          cases (buildAux fuel (ys.drop mid)).1.maxKey?
        · simp only [height]; omega
        · simp only [height]; omega
        · simp only [height]; omega
        · simp only [height]
          exact Nat.add_le_add_right (max_le hh1 hh2) 1

omit [LinearOrder α] in
/-- Logarithmic height bound: `(build xs).height ≤ Nat.log 2 xs.length + 2`. -/
theorem height_build_le (xs : List (α × Option β)) :
    (build xs).height ≤ Nat.log 2 xs.length + 2 :=
  height_buildAux_le_of_pow (Nat.log 2 xs.length + 1) xs.length xs le_rfl
    (Nat.le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two xs.length))

/-! #### Leaf Deletion in `O(height)` Visits -/

/-- Delete key `k` from a `RangeMinTree` (marking its leaf `none`), returning `(tree', visits)`. -/
@[expose] def deleteWithCost (k : α) : RangeMinTree α β → RangeMinTree α β × ℕ
  | .empty => (.empty, 1)
  | .leaf k' v => (if k = k' then .leaf k' none else .leaf k' v, 1)
  | .node h lo hi m l r =>
    if k < lo ∨ hi < k then (.node h lo hi m l r, 1)
    else
      match l.maxKey? with
      | some lhi =>
        if k ≤ lhi then
          let lres := deleteWithCost k l
          (.node h lo hi (optMin lres.1.minVal r.minVal) lres.1 r, lres.2 + 1)
        else
          let rres := deleteWithCost k r
          (.node h lo hi (optMin l.minVal rres.1.minVal) l rres.1, rres.2 + 1)
      | none => (.node h lo hi m l r, 1)

/-- List-level deletion specification: replace `(k, _)` by `(k, none)`. -/
@[expose] def eraseKeyList (k : α) (xs : List (α × Option β)) : List (α × Option β) :=
  xs.map (fun p => if k = p.1 then (p.1, none) else p)

omit [LinearOrder β] in
/-- Explicit `List.map` expansion of `eraseKeyList`. -/
theorem eraseKeyList_eq_map (k : α) (xs : List (α × Option β)) :
    eraseKeyList k xs = xs.map (fun p => if k = p.1 then (p.1, none) else p) := rfl

omit [LinearOrder β] in
private theorem eraseKeyList_of_forall_ne {k : α} {xs : List (α × Option β)}
    (h : ∀ p ∈ xs, k ≠ p.1) : eraseKeyList k xs = xs := by
  induction xs with
  | nil => rfl
  | cons p tl ih =>
    simp only [eraseKeyList, List.map_cons]
    have hp : k ≠ p.1 := h p (List.mem_cons_self ..)
    simp only [hp, ↓reduceIte]
    exact congrArg (p :: ·) (ih fun q hq => h q (List.mem_cons_of_mem p hq))

/-- Deletion preserves validity, key bounds, and height, matches `eraseKeyList`, and visits at most
`t.height + 1` nodes. -/
theorem deleteWithCost_spec (k : α) {t : RangeMinTree α β} (hv : t.Valid) :
    let res := deleteWithCost k t
    res.1.Valid ∧
    res.1.height = t.height ∧
    res.1.minKey? = t.minKey? ∧
    res.1.maxKey? = t.maxKey? ∧
    res.1.toList = eraseKeyList k t.toList ∧
    res.2 ≤ t.height + 1 := by
  induction t with
  | empty => simp [deleteWithCost, Valid, height, minKey?, maxKey?, toList, eraseKeyList]
  | leaf k' v =>
    by_cases hk : k = k' <;>
      simp [deleteWithCost, hk, Valid, height, minKey?, maxKey?, toList, eraseKeyList]
  | node h lo hi m l r ihl ihr =>
    obtain ⟨hlv, hrv, hh, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hm⟩ := hv
    have hvself : (RangeMinTree.node h lo hi m l r).Valid :=
      ⟨hlv, hrv, hh, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hm⟩
    simp only [deleteWithCost]
    split_ifs with hout
    · have hno : ∀ p ∈ (RangeMinTree.node h lo hi m l r).toList, k ≠ p.1 := by
        intro p hp hkp
        have hb := hvself.key_bounds lo hi rfl rfl p hp
        rcases hout with hlt | hgt
        · exact not_le_of_gt (hkp ▸ hlt) hb.1
        · exact not_le_of_gt (hkp ▸ hgt) hb.2
      exact ⟨hvself, rfl, rfl, rfl, (eraseKeyList_of_forall_ne hno).symm, by simp [height]⟩
    · rw [hlmax]
      dsimp only
      split_ifs with hkl
      · obtain ⟨hlv', hlh', hlmin', hlmax', hltl', hlc⟩ := ihl hlv
        have hnor : ∀ p ∈ r.toList, k ≠ p.1 := by
          intro p hp hkp
          have hb := hrv.key_bounds rlo hi hrmin hrmax p hp
          exact not_lt_of_ge (le_trans (hkp ▸ hkl) (le_trans (le_of_lt hsep) hb.1))
            (lt_of_le_of_lt (hkp ▸ hkl) (lt_of_lt_of_le hsep hb.1))
        have her_r : eraseKeyList k r.toList = r.toList := eraseKeyList_of_forall_ne hnor
        refine ⟨⟨hlv', hrv, by rw [hlh']; exact hh, hlmin'.trans hlmin, hrmax,
          ⟨lhi, rlo, hlmax'.trans hlmax, hrmin, hsep⟩, rfl⟩,
          rfl, rfl, rfl, ?_, by simp [height]; omega⟩
        change (deleteWithCost k l).1.toList ++ r.toList = eraseKeyList k (l.toList ++ r.toList)
        conv_lhs => rw [hltl', ← her_r]
        exact (List.map_append ..).symm
      · obtain ⟨hrv', hrh', hrmin', hrmax', hrtl', hrc⟩ := ihr hrv
        have hnol : ∀ p ∈ l.toList, k ≠ p.1 := by
          intro p hp hkp
          have hb := hlv.key_bounds lo lhi hlmin hlmax p hp
          exact hkl (hkp ▸ hb.2)
        have her_l : eraseKeyList k l.toList = l.toList := eraseKeyList_of_forall_ne hnol
        refine ⟨⟨hlv, hrv', by rw [hrh']; exact hh, hlmin, hrmax'.trans hrmax,
          ⟨lhi, rlo, hlmax, hrmin'.trans hrmin, hsep⟩, rfl⟩,
          rfl, rfl, rfl, ?_, by simp [height]; omega⟩
        change l.toList ++ (deleteWithCost k r).1.toList = eraseKeyList k (l.toList ++ r.toList)
        conv_lhs => rw [hrtl', ← her_l]
        exact (List.map_append ..).symm

/-! #### 1D Prefix, Suffix, and Open-Range Minimum Queries in `O(height)` Visits -/

/-- Exact list-level filtered minimum for predicate `P : α → Prop`. -/
@[expose] def filterOptMin (P : α → Prop) [DecidablePred P] (xs : List (α × Option β)) :
    Option β :=
  listOptMin ((xs.filter (fun p => decide (P p.1))).map Prod.snd)

omit [LinearOrder α] in
/-- Express `filterOptMin` as `listOptMin` over filtered entries. -/
theorem filterOptMin_eq_listOptMin (P : α → Prop) [DecidablePred P] (xs : List (α × Option β)) :
    filterOptMin P xs = listOptMin ((xs.filter (fun p => decide (P p.1))).map Prod.snd) := rfl

omit [LinearOrder α] in
private theorem filterOptMin_append (P : α → Prop) [DecidablePred P]
    (xs ys : List (α × Option β)) :
    filterOptMin P (xs ++ ys) = optMin (filterOptMin P xs) (filterOptMin P ys) := by
  simp [filterOptMin, List.filter_append, List.map_append, listOptMin_append]

omit [LinearOrder α] in
private theorem filterOptMin_eq_none_of_forall_not {P : α → Prop} [DecidablePred P]
    {xs : List (α × Option β)} (h : ∀ p ∈ xs, ¬ P p.1) :
    filterOptMin P xs = none := by
  have hf : xs.filter (fun p => decide (P p.1)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp; simp [h p hp]
  simp [filterOptMin, hf]

omit [LinearOrder α] in
private theorem filterOptMin_eq_all_of_forall {P : α → Prop} [DecidablePred P]
    {xs : List (α × Option β)} (h : ∀ p ∈ xs, P p.1) :
    filterOptMin P xs = listOptMin (xs.map Prod.snd) := by
  have hf : xs.filter (fun p => decide (P p.1)) = xs := by
    rw [List.filter_eq_self]
    intro p hp; simp [h p hp]
  simp [filterOptMin, hf]

omit [LinearOrder α] in
private theorem filterOptMin_congr {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    {xs : List (α × Option β)} (h : ∀ p ∈ xs, P p.1 ↔ Q p.1) :
    filterOptMin P xs = filterOptMin Q xs := by
  unfold filterOptMin
  congr 1; congr 1
  exact List.filter_congr fun p hp => by simp [h p hp]

/-- Prefix minimum over keys strictly less than `hi`: returns `(answer, visits)`. -/
@[expose] def prefixMinLt (hi : α) : RangeMinTree α β → Option β × ℕ
  | .empty => (none, 1)
  | .leaf k v => (if k < hi then v else none, 1)
  | .node _ lo rhi m l r =>
    if hi ≤ lo then (none, 1)
    else if rhi < hi then (m, 1)
    else
      match r.minKey? with
      | some rlo =>
        if hi ≤ rlo then
          let lres := prefixMinLt hi l
          (lres.1, lres.2 + 1)
        else
          let rres := prefixMinLt hi r
          (optMin l.minVal rres.1, rres.2 + 1)
      | none => (none, 1)

/-- Suffix minimum over keys strictly greater than `lo`: returns `(answer, visits)`. -/
@[expose] def suffixMinGt (lo : α) : RangeMinTree α β → Option β × ℕ
  | .empty => (none, 1)
  | .leaf k v => (if lo < k then v else none, 1)
  | .node _ llo hi m l r =>
    if hi ≤ lo then (none, 1)
    else if lo < llo then (m, 1)
    else
      match l.maxKey? with
      | some lhi =>
        if lhi ≤ lo then
          let rres := suffixMinGt lo r
          (rres.1, rres.2 + 1)
        else
          let lres := suffixMinGt lo l
          (optMin lres.1 r.minVal, lres.2 + 1)
      | none => (none, 1)

/-- Suffix minimum over keys `≥ lo`: returns `(answer, visits)`. -/
@[expose] def suffixMinGe (lo : α) : RangeMinTree α β → Option β × ℕ
  | .empty => (none, 1)
  | .leaf k v => (if lo ≤ k then v else none, 1)
  | .node _ llo hi m l r =>
    if hi < lo then (none, 1)
    else if lo ≤ llo then (m, 1)
    else
      match l.maxKey? with
      | some lhi =>
        if lhi < lo then
          let rres := suffixMinGe lo r
          (rres.1, rres.2 + 1)
        else
          let lres := suffixMinGe lo l
          (optMin lres.1 r.minVal, lres.2 + 1)
      | none => (none, 1)

/-- Open-range minimum over keys `lo < k < hi`: returns `(answer, visits)`. -/
@[expose] def rangeMinOpen (lo hi : α) : RangeMinTree α β → Option β × ℕ
  | .empty => (none, 1)
  | .leaf k v => (if lo < k ∧ k < hi then v else none, 1)
  | .node h llo rhi m l r =>
    if rhi ≤ lo ∨ hi ≤ llo then (none, 1)
    else if lo < llo ∧ rhi < hi then (m, 1)
    else if lo < llo then prefixMinLt hi (.node h llo rhi m l r)
    else if rhi < hi then suffixMinGt lo (.node h llo rhi m l r)
    else
      match l.maxKey?, r.minKey? with
      | some lhi, some rlo =>
        if hi ≤ rlo then
          let lres := rangeMinOpen lo hi l
          (lres.1, lres.2 + 1)
        else if lhi ≤ lo then
          let rres := rangeMinOpen lo hi r
          (rres.1, rres.2 + 1)
        else
          let lres := suffixMinGt lo l
          let rres := prefixMinLt hi r
          (optMin lres.1 rres.1, lres.2 + rres.2 + 1)
      | _, _ => (none, 1)

/-- Correctness and `height + 1` visit bound for `prefixMinLt`. -/
theorem prefixMinLt_spec (hi : α) {t : RangeMinTree α β} (hv : t.Valid) :
    (prefixMinLt hi t).1 = filterOptMin (· < hi) t.toList ∧
    (prefixMinLt hi t).2 ≤ t.height + 1 := by
  induction t with
  | empty => simp [prefixMinLt, filterOptMin, toList, height]
  | leaf k v =>
    by_cases h : k < hi <;> simp [prefixMinLt, filterOptMin, toList, height, h]
  | node h lo rhi m l r ihl ihr =>
    obtain ⟨hlv, hrv, hh, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hm⟩ := hv
    have hvself : (RangeMinTree.node h lo rhi m l r).Valid :=
      ⟨hlv, hrv, hh, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hm⟩
    simp only [prefixMinLt]
    split_ifs with h1 h2
    · refine ⟨(filterOptMin_eq_none_of_forall_not (P := (· < hi)) fun p hp =>
        not_lt_of_ge (le_trans h1 (hvself.key_bounds lo rhi rfl rfl p hp).1)).symm,
        by simp [height]⟩
    · refine ⟨?_, by simp [height]⟩
      rw [filterOptMin_eq_all_of_forall (P := (· < hi)) fun p hp =>
        lt_of_le_of_lt (hvself.key_bounds lo rhi rfl rfl p hp).2 h2]
      exact hvself.minVal_eq
    · rw [hrmin]; dsimp only
      split_ifs with h3
      · obtain ⟨hl1, hl2⟩ := ihl hlv
        refine ⟨?_, by simp [height]; omega⟩
        rw [toList, filterOptMin_append, hl1,
          filterOptMin_eq_none_of_forall_not (P := (· < hi)) fun p hp =>
            not_lt_of_ge (le_trans h3 (hrv.key_bounds rlo rhi hrmin hrmax p hp).1),
          optMin_none_right]
      · obtain ⟨hr1, hr2⟩ := ihr hrv
        have hlt_rlo : rlo < hi := lt_of_not_ge h3
        refine ⟨?_, by simp [height]; omega⟩
        rw [toList, filterOptMin_append, hr1,
          filterOptMin_eq_all_of_forall (P := (· < hi)) fun p hp =>
            lt_of_le_of_lt (hlv.key_bounds lo lhi hlmin hlmax p hp).2 (lt_trans hsep hlt_rlo),
          ← hlv.minVal_eq]

/-- Correctness and `height + 1` visit bound for `suffixMinGt`. -/
theorem suffixMinGt_spec (lo : α) {t : RangeMinTree α β} (hv : t.Valid) :
    (suffixMinGt lo t).1 = filterOptMin (lo < ·) t.toList ∧
    (suffixMinGt lo t).2 ≤ t.height + 1 := by
  induction t with
  | empty => simp [suffixMinGt, filterOptMin, toList, height]
  | leaf k v =>
    by_cases h : lo < k <;> simp [suffixMinGt, filterOptMin, toList, height, h]
  | node h llo hi m l r ihl ihr =>
    obtain ⟨hlv, hrv, hh, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hm⟩ := hv
    have hvself : (RangeMinTree.node h llo hi m l r).Valid :=
      ⟨hlv, hrv, hh, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hm⟩
    simp only [suffixMinGt]
    split_ifs with h1 h2
    · refine ⟨(filterOptMin_eq_none_of_forall_not fun p hp =>
        not_lt_of_ge (le_trans (hvself.key_bounds llo hi rfl rfl p hp).2 h1)).symm,
        by simp [height]⟩
    · refine ⟨?_, by simp [height]⟩
      rw [filterOptMin_eq_all_of_forall fun p hp =>
        lt_of_lt_of_le h2 (hvself.key_bounds llo hi rfl rfl p hp).1]
      exact hvself.minVal_eq
    · rw [hlmax]; dsimp only
      split_ifs with h3
      · obtain ⟨hr1, hr2⟩ := ihr hrv
        refine ⟨?_, by simp [height]; omega⟩
        rw [toList, filterOptMin_append, hr1,
          filterOptMin_eq_none_of_forall_not fun p hp =>
            not_lt_of_ge (le_trans (hlv.key_bounds llo lhi hlmin hlmax p hp).2 h3),
          optMin_none_left]
      · obtain ⟨hl1, hl2⟩ := ihl hlv
        have hlt_lhi : lo < lhi := lt_of_not_ge h3
        refine ⟨?_, by simp [height]; omega⟩
        rw [toList, filterOptMin_append, hl1,
          filterOptMin_eq_all_of_forall fun p hp =>
            lt_of_lt_of_le (lt_trans hlt_lhi hsep) (hrv.key_bounds rlo hi hrmin hrmax p hp).1,
          ← hrv.minVal_eq]

/-- Correctness and `height + 1` visit bound for `suffixMinGe`. -/
theorem suffixMinGe_spec (lo : α) {t : RangeMinTree α β} (hv : t.Valid) :
    (suffixMinGe lo t).1 = filterOptMin (lo ≤ ·) t.toList ∧
    (suffixMinGe lo t).2 ≤ t.height + 1 := by
  induction t with
  | empty => simp [suffixMinGe, filterOptMin, toList, height]
  | leaf k v =>
    by_cases h : lo ≤ k <;> simp [suffixMinGe, filterOptMin, toList, height, h]
  | node h llo hi m l r ihl ihr =>
    obtain ⟨hlv, hrv, hh, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hm⟩ := hv
    have hvself : (RangeMinTree.node h llo hi m l r).Valid :=
      ⟨hlv, hrv, hh, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hm⟩
    simp only [suffixMinGe]
    split_ifs with h1 h2
    · refine ⟨(filterOptMin_eq_none_of_forall_not fun p hp =>
        not_le_of_gt (lt_of_le_of_lt (hvself.key_bounds llo hi rfl rfl p hp).2 h1)).symm,
        by simp [height]⟩
    · refine ⟨?_, by simp [height]⟩
      rw [filterOptMin_eq_all_of_forall fun p hp =>
        le_trans h2 (hvself.key_bounds llo hi rfl rfl p hp).1]
      exact hvself.minVal_eq
    · rw [hlmax]; dsimp only
      split_ifs with h3
      · obtain ⟨hr1, hr2⟩ := ihr hrv
        refine ⟨?_, by simp [height]; omega⟩
        rw [toList, filterOptMin_append, hr1,
          filterOptMin_eq_none_of_forall_not fun p hp =>
            not_le_of_gt (lt_of_le_of_lt (hlv.key_bounds llo lhi hlmin hlmax p hp).2 h3),
          optMin_none_left]
      · obtain ⟨hl1, hl2⟩ := ihl hlv
        have hle_lhi : lo ≤ lhi := le_of_not_gt h3
        refine ⟨?_, by simp [height]; omega⟩
        rw [toList, filterOptMin_append, hl1,
          filterOptMin_eq_all_of_forall fun p hp =>
            le_trans hle_lhi (le_trans (le_of_lt hsep)
              (hrv.key_bounds rlo hi hrmin hrmax p hp).1),
          ← hrv.minVal_eq]

/-- Correctness and `2 * height + 2` visit bound for `rangeMinOpen`. -/
theorem rangeMinOpen_spec (lo hi : α) {t : RangeMinTree α β} (hv : t.Valid) :
    (rangeMinOpen lo hi t).1 = filterOptMin (fun k => lo < k ∧ k < hi) t.toList ∧
    (rangeMinOpen lo hi t).2 ≤ 2 * t.height + 2 := by
  induction t with
  | empty => simp [rangeMinOpen, filterOptMin, toList, height]
  | leaf k v =>
    by_cases h : lo < k ∧ k < hi <;> simp [rangeMinOpen, filterOptMin, toList, height, h]
  | node h llo rhi m l r ihl ihr =>
    obtain ⟨hlv, hrv, hh, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hm⟩ := hv
    have hvself : (RangeMinTree.node h llo rhi m l r).Valid :=
      ⟨hlv, hrv, hh, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hm⟩
    simp only [rangeMinOpen]
    split_ifs with h1 h2 h3 h4
    · refine ⟨(filterOptMin_eq_none_of_forall_not fun p hp => ?_).symm, by simp [height]⟩
      have hb := hvself.key_bounds llo rhi rfl rfl p hp
      rintro ⟨hlo, hhi⟩
      rcases h1 with hle | hge
      · exact not_lt_of_ge (le_trans hb.2 hle) hlo
      · exact not_lt_of_ge (le_trans hge hb.1) hhi
    · refine ⟨?_, by simp [height]⟩
      rw [filterOptMin_eq_all_of_forall fun p hp =>
        ⟨lt_of_lt_of_le h2.1 (hvself.key_bounds llo rhi rfl rfl p hp).1,
         lt_of_le_of_lt (hvself.key_bounds llo rhi rfl rfl p hp).2 h2.2⟩]
      exact hvself.minVal_eq
    · obtain ⟨hp1, hp2⟩ := prefixMinLt_spec hi hvself
      refine ⟨?_, by omega⟩
      rw [hp1]
      exact filterOptMin_congr fun p hp =>
        by have hlo : lo < p.1 := lt_of_lt_of_le h3 (hvself.key_bounds llo rhi rfl rfl p hp).1
           simp [hlo]
    · obtain ⟨hs1, hs2⟩ := suffixMinGt_spec lo hvself
      refine ⟨?_, by omega⟩
      rw [hs1]
      exact filterOptMin_congr fun p hp =>
        by have hhi : p.1 < hi := lt_of_le_of_lt (hvself.key_bounds llo rhi rfl rfl p hp).2 h4
           simp [hhi]
    · rw [hlmax, hrmin]; dsimp only
      split_ifs with h5 h6
      · obtain ⟨hl1, hl2⟩ := ihl hlv
        refine ⟨?_, by simp [height]; omega⟩
        rw [toList, filterOptMin_append, hl1,
          filterOptMin_eq_none_of_forall_not fun p hp => fun hlt =>
            not_lt_of_ge (le_trans h5 (hrv.key_bounds rlo rhi hrmin hrmax p hp).1) hlt.2,
          optMin_none_right]
      · obtain ⟨hr1, hr2⟩ := ihr hrv
        refine ⟨?_, by simp [height]; omega⟩
        rw [toList, filterOptMin_append, hr1,
          filterOptMin_eq_none_of_forall_not fun p hp => fun hlt =>
            not_lt_of_ge (le_trans (hlv.key_bounds llo lhi hlmin hlmax p hp).2 h6) hlt.1,
          optMin_none_left]
      · obtain ⟨hl1, hl2⟩ := suffixMinGt_spec lo hlv
        obtain ⟨hr1, hr2⟩ := prefixMinLt_spec hi hrv
        have hlt_rlo : rlo < hi := lt_of_not_ge h5
        have hlt_lhi : lo < lhi := lt_of_not_ge h6
        refine ⟨?_, by simp [height]; omega⟩
        change optMin (suffixMinGt lo l).1 (prefixMinLt hi r).1 =
          filterOptMin (fun k => lo < k ∧ k < hi) (l.toList ++ r.toList)
        rw [filterOptMin_append, hl1, hr1]
        congr 1
        · exact filterOptMin_congr fun p hp => by
            have hhi : p.1 < hi :=
              lt_of_le_of_lt (hlv.key_bounds llo lhi hlmin hlmax p hp).2 (lt_trans hsep hlt_rlo)
            simp [hhi]
        · exact filterOptMin_congr fun p hp => by
            have hlo : lo < p.1 :=
              lt_of_lt_of_le (lt_trans hlt_lhi hsep) (hrv.key_bounds rlo rhi hrmin hrmax p hp).1
            simp [hlo]

end Basic

end RangeMinTree

end Papers.arxiv_2203_14310
