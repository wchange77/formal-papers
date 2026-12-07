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

public import Papers.arxiv_2203_14310.RangeMinTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete 2D Static Range-Minimum Tree (`O(n log² n)` Build, `O(log² n)` Query)

This module implements `RangeTree2D`, a concrete static 2D range-minimum tree built on top of
`RangeMinTree`, supporting exact `O(n log² n)` construction and `O(log² n)` 2D quadrant minimum
queries (`x₀ ≤ x ∧ y₀ ≤ y` and `x₀ ≤ x ∧ y₀ < y`), used in §2.4 (buffer indirect switching via
3-sided rectangles) and §3.2 (`FMR` all-pairs dynamic programming) of `arXiv:2203.14310`.

## Main definitions

- `RangeTree2D`: static 2D range-minimum tree with outer `x`-tree and inner `RangeMinTree` on `y`.
- `RangeTree2D.buildWithCost`, `RangeTree2D.build`, `RangeTree2D.buildVisits`.
- `RangeTree2D.quadrantMinGeGe`, `RangeTree2D.quadrantMinGeGt`.

## Main results

- `RangeTree2D.build_spec`, `RangeTree2D.height_build_le`, `RangeTree2D.buildVisits_le`.
- `RangeTree2D.quadrantMinGeGe_spec`, `RangeTree2D.quadrantMinGeGt_spec`.
-/

public section

namespace Papers.arxiv_2203_14310

universe u v w

/-- Static 2D range-minimum tree over points `(x, y, val)` with outer `x`-tree and inner
`RangeMinTree y val` at every internal node. -/
inductive RangeTree2D (α : Type u) (β : Type v) (γ : Type w) where
  /-- Empty 2D tree. -/
  | empty : RangeTree2D α β γ
  /-- Leaf storing a single point `(x, y, val)`. -/
  | leaf (x : α) (y : β) (val : γ) : RangeTree2D α β γ
  /-- Internal node caching outer height `h`, `x`-span `[lo, hi]`, an inner 1D tree over all points
  in the subtree (sorted by `y`), and left/right children. -/
  | node (h : ℕ) (lo hi : α) (inner : RangeMinTree β γ)
      (l r : RangeTree2D α β γ) : RangeTree2D α β γ

namespace RangeTree2D

section Basic

variable {α : Type u} {β : Type v} {γ : Type w}
  [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- Outer height of a `RangeTree2D`. -/
@[expose] def height : RangeTree2D α β γ → ℕ
  | .empty => 0
  | .leaf _ _ _ => 1
  | .node h _ _ _ _ _ => h

omit [LinearOrder α] [LinearOrder β] [LinearOrder γ] in
/-- Height of an empty `RangeTree2D`. -/
theorem height_empty : (.empty : RangeTree2D α β γ).height = 0 := rfl

omit [LinearOrder α] [LinearOrder β] [LinearOrder γ] in
/-- Height of a leaf `RangeTree2D`. -/
theorem height_leaf (x : α) (y : β) (v : γ) : (RangeTree2D.leaf x y v).height = 1 := rfl

omit [LinearOrder α] [LinearOrder β] [LinearOrder γ] in
/-- Height of an internal node `RangeTree2D`. -/
theorem height_node (h : ℕ) (lo hi : α) (inner : RangeMinTree β γ) (l r : RangeTree2D α β γ) :
    (RangeTree2D.node h lo hi inner l r).height = h := rfl

/-- Leftmost `x`-coordinate. -/
@[expose] def minX? : RangeTree2D α β γ → Option α
  | .empty => none
  | .leaf x _ _ => some x
  | .node _ lo _ _ _ _ => some lo

/-- Rightmost `x`-coordinate. -/
@[expose] def maxX? : RangeTree2D α β γ → Option α
  | .empty => none
  | .leaf x _ _ => some x
  | .node _ _ hi _ _ _ => some hi

omit [LinearOrder α] [LinearOrder β] [LinearOrder γ] in
/-- Rightmost `x`-coordinate of an empty `RangeTree2D`. -/
theorem maxX?_empty : (.empty : RangeTree2D α β γ).maxX? = none := rfl

omit [LinearOrder α] [LinearOrder β] [LinearOrder γ] in
/-- Rightmost `x`-coordinate of a leaf `RangeTree2D`. -/
theorem maxX?_leaf (x : α) (y : β) (v : γ) : (RangeTree2D.leaf x y v).maxX? = some x := rfl

omit [LinearOrder α] [LinearOrder β] [LinearOrder γ] in
/-- Rightmost `x`-coordinate of an internal node `RangeTree2D`. -/
theorem maxX?_node (h : ℕ) (lo hi : α) (inner : RangeMinTree β γ) (l r : RangeTree2D α β γ) :
    (RangeTree2D.node h lo hi inner l r).maxX? = some hi := rfl

/-- Flat list of all `(x, y, val)` points stored in the 2D tree. -/
@[expose] def toList : RangeTree2D α β γ → List (α × β × γ)
  | .empty => []
  | .leaf x y v => [(x, y, v)]
  | .node _ _ _ _ l r => l.toList ++ r.toList

omit [LinearOrder α] [LinearOrder β] [LinearOrder γ] in
/-- Flat list of an empty `RangeTree2D`. -/
theorem toList_empty : (.empty : RangeTree2D α β γ).toList = [] := rfl

omit [LinearOrder α] [LinearOrder β] [LinearOrder γ] in
/-- Flat list of a leaf `RangeTree2D`. -/
theorem toList_leaf (x : α) (y : β) (v : γ) :
    (RangeTree2D.leaf x y v).toList = [(x, y, v)] := rfl

omit [LinearOrder α] [LinearOrder β] [LinearOrder γ] in
/-- Flat list of an internal node `RangeTree2D`. -/
theorem toList_node (h : ℕ) (lo hi : α) (inner : RangeMinTree β γ) (l r : RangeTree2D α β γ) :
    (RangeTree2D.node h lo hi inner l r).toList = l.toList ++ r.toList := rfl

/-- Build an inner `RangeMinTree` from a list of `(x, y, val)` points by deduplicating/sorting
by `y` (taking the minimum `val` for equal `y`), returning `(tree, cost)`. -/
@[expose] def buildInnerWithCost (pts : List (α × β × γ)) : RangeMinTree β γ × ℕ :=
  let ys : Finset β := (pts.map (fun p => p.2.1)).toFinset
  let sortedYs : List β := ys.sort (· ≤ ·)
  let pairs : List (β × Option γ) := sortedYs.map fun y =>
    (y, listOptMin ((pts.filter (fun p => decide (p.2.1 = y))).map (fun p => some p.2.2)))
  let res := RangeMinTree.buildWithCost pairs
  (res.1, res.2 + pts.length * (Nat.log 2 (pts.length + 1) + 1))

/-- Structural validity of a `RangeTree2D`: outer `x`-interval separation + valid inner tree whose
entries summarize all points in the subtree with bounded inner height. -/
@[expose] def Valid : RangeTree2D α β γ → Prop
  | .empty => True
  | .leaf _ _ _ => True
  | .node h lo hi inner l r =>
      l.Valid ∧ r.Valid ∧ inner.Valid ∧
      h = max l.height r.height + 1 ∧
      inner.height ≤ Nat.log 2 (l.toList.length + r.toList.length) + 2 ∧
      l.minX? = some lo ∧ r.maxX? = some hi ∧
      (∃ lhi rlo, l.maxX? = some lhi ∧ r.minX? = some rlo ∧ lhi < rlo) ∧
      (∀ y₀ : β, RangeMinTree.filterOptMin (y₀ ≤ ·) inner.toList =
        listOptMin (((l.toList ++ r.toList).filter (fun p => decide (y₀ ≤ p.2.1))).map
          (fun p => some p.2.2))) ∧
      (∀ y₀ : β, RangeMinTree.filterOptMin (y₀ < ·) inner.toList =
        listOptMin (((l.toList ++ r.toList).filter (fun p => decide (y₀ < p.2.1))).map
          (fun p => some p.2.2)))

omit [LinearOrder α] in
private theorem buildInner_valid (pts : List (α × β × γ)) :
    let t := (buildInnerWithCost pts).1
    t.Valid ∧
    t.height ≤ Nat.log 2 pts.length + 2 ∧
    (∀ y₀ : β, RangeMinTree.filterOptMin (y₀ ≤ ·) t.toList =
      listOptMin ((pts.filter (fun p => decide (y₀ ≤ p.2.1))).map (fun p => some p.2.2))) ∧
    (∀ y₀ : β, RangeMinTree.filterOptMin (y₀ < ·) t.toList =
      listOptMin ((pts.filter (fun p => decide (y₀ < p.2.1))).map (fun p => some p.2.2))) := by
  let ys : Finset β := (pts.map (fun p => p.2.1)).toFinset
  let sortedYs : List β := ys.sort (· ≤ ·)
  let pairs : List (β × Option γ) := sortedYs.map fun y =>
    (y, listOptMin ((pts.filter (fun p => decide (p.2.1 = y))).map (fun p => some p.2.2)))
  have hsort : pairs.Pairwise (fun p q => p.1 < q.1) := by
    rw [List.pairwise_map]
    have hpw := Finset.pairwise_sort ys (· ≤ ·)
    have hnd := Finset.sort_nodup ys (· ≤ ·)
    exact (hpw.and hnd).imp fun {a b} ⟨hle, hne⟩ => lt_of_le_of_ne hle hne
  obtain ⟨hv, htl, _, _⟩ := RangeMinTree.build_spec pairs hsort
  have hlen : pairs.length ≤ pts.length := by
    calc pairs.length = sortedYs.length := List.length_map _
      _ = ys.card := Finset.length_sort _
      _ ≤ (pts.map (fun p => p.2.1)).length := List.toFinset_card_le _
      _ = pts.length := List.length_map _
  have hh : (RangeMinTree.build pairs).height ≤ Nat.log 2 pts.length + 2 :=
    (RangeMinTree.height_build_le pairs).trans
      (Nat.add_le_add_right (Nat.log_mono_right hlen) 2)
  have hpred : ∀ (P : β → Prop) [DecidablePred P],
      RangeMinTree.filterOptMin P pairs =
        listOptMin ((pts.filter (fun p => decide (P p.2.1))).map (fun p => some p.2.2)) := by
    intro P _
    rw [RangeMinTree.filterOptMin_eq_listOptMin]
    apply listOptMin_eq_of_dom
    · intro v hv
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, pairs] at hv ⊢
      rcases hv with ⟨⟨y, ov⟩, ⟨⟨y', _, hpair⟩, hPy⟩, hv_eq⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      dsimp only at hv_eq hPy
      obtain ⟨hmem, _⟩ := listOptMin_eq_some_iff.mp hv_eq
      rw [List.mem_map] at hmem
      obtain ⟨p, hp, hpeq⟩ := hmem
      rw [List.mem_filter] at hp
      have hpy : p.2.1 = y' := of_decide_eq_true hp.2
      exact ⟨v, le_rfl, p, ⟨hp.1, hpy ▸ hPy⟩, hpeq⟩
    · intro u hu
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hu
      obtain ⟨p, ⟨hp, hPp⟩, hpeq⟩ := hu
      have hy_mem : p.2.1 ∈ sortedYs := by
        rw [Finset.mem_sort]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      let bucket := (pts.filter (fun q => decide (q.2.1 = p.2.1))).map (fun q => some q.2.2)
      have hu_in : some u ∈ bucket :=
        List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true rfl⟩, hpeq⟩
      cases hmin : listOptMin bucket with
      | none => exact absurd (listOptMin_eq_none_iff.mp hmin _ hu_in) (by simp)
      | some m =>
        obtain ⟨_, hmle⟩ := listOptMin_eq_some_iff.mp hmin
        refine ⟨m, hmle u hu_in, ?_⟩
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, pairs]
        exact ⟨(p.2.1, listOptMin bucket), ⟨⟨p.2.1, hy_mem, rfl⟩, hPp⟩, hmin⟩
  refine ⟨hv, hh, fun y₀ => ?_, fun y₀ => ?_⟩
  · change RangeMinTree.filterOptMin (y₀ ≤ ·) (RangeMinTree.build pairs).toList = _
    rw [htl]; exact hpred (y₀ ≤ ·)
  · change RangeMinTree.filterOptMin (y₀ < ·) (RangeMinTree.build pairs).toList = _
    rw [htl]; exact hpred (y₀ < ·)

omit [LinearOrder α] in
private theorem buildInner_cost_le (pts : List (α × β × γ)) :
    (buildInnerWithCost pts).2 ≤ 2 * pts.length + 1 +
      pts.length * (Nat.log 2 (pts.length + 1) + 1) := by
  let ys : Finset β := (pts.map (fun p => p.2.1)).toFinset
  let sortedYs : List β := ys.sort (· ≤ ·)
  let pairs : List (β × Option γ) := sortedYs.map fun y =>
    (y, listOptMin ((pts.filter (fun p => decide (p.2.1 = y))).map (fun p => some p.2.2)))
  have hlen : pairs.length ≤ pts.length := by
    calc pairs.length = sortedYs.length := List.length_map _
      _ = ys.card := Finset.length_sort _
      _ ≤ (pts.map (fun p => p.2.1)).length := List.toFinset_card_le _
      _ = pts.length := List.length_map _
  have hb : (RangeMinTree.buildWithCost pairs).2 ≤ 2 * pairs.length + 1 :=
    RangeMinTree.buildVisits_le pairs
  change (RangeMinTree.buildWithCost pairs).2 +
      pts.length * (Nat.log 2 (pts.length + 1) + 1) ≤ _
  omega

/-- Smart internal-node constructor for `RangeTree2D`. -/
@[expose] def mkNode (l r : RangeTree2D α β γ) : RangeTree2D α β γ × ℕ :=
  match l.minX?, r.maxX? with
  | some lo, some hi =>
    let inRes := buildInnerWithCost (l.toList ++ r.toList)
    (.node (max l.height r.height + 1) lo hi inRes.1 l r, inRes.2 + 1)
  | _, _ => (.empty, 1)

/-- Structurally recursive midpoint-splitting builder for `RangeTree2D` with explicit fuel. -/
@[expose] def buildAux : ℕ → List (α × β × γ) → RangeTree2D α β γ × ℕ
  | _, [] => (.empty, 1)
  | _, [(x, y, v)] => (.leaf x y v, 1)
  | 0, _ => (.empty, 1)
  | fuel + 1, a :: b :: rest =>
    let xs := a :: b :: rest
    let mid := xs.length / 2
    let lres := buildAux fuel (xs.take mid)
    let rres := buildAux fuel (xs.drop mid)
    let mres := mkNode lres.1 rres.1
    (mres.1, lres.2 + rres.2 + mres.2)

/-- Build a balanced `RangeTree2D` from strictly `x`-sorted points, returning `(tree, cost)`. -/
@[expose] def buildWithCost (pts : List (α × β × γ)) : RangeTree2D α β γ × ℕ :=
  buildAux pts.length pts

/-- Build a balanced `RangeTree2D`. -/
@[expose] def build (pts : List (α × β × γ)) : RangeTree2D α β γ :=
  (buildWithCost pts).1

/-- Build cost of `buildWithCost`. -/
@[expose] def buildVisits (pts : List (α × β × γ)) : ℕ :=
  (buildWithCost pts).2

omit [LinearOrder α] in
/-- Building a `RangeTree2D` on `[]` produces `.empty` in `1` visit. -/
theorem buildWithCost_nil : buildWithCost ([] : List (α × β × γ)) = (.empty, 1) := rfl

omit [LinearOrder α] in
/-- Building a `RangeTree2D` on `[]` produces `.empty`. -/
theorem build_nil : build ([] : List (α × β × γ)) = .empty := rfl

omit [LinearOrder α] in
/-- `buildVisits [] = 1`. -/
theorem buildVisits_nil : buildVisits ([] : List (α × β × γ)) = 1 := rfl

omit [LinearOrder α] in
/-- `build pts` equals `(buildWithCost pts).1`. -/
theorem build_eq_fst (pts : List (α × β × γ)) : build pts = (buildWithCost pts).1 := rfl

omit [LinearOrder α] in
/-- `buildVisits pts` equals `(buildWithCost pts).2`. -/
theorem buildVisits_eq_snd (pts : List (α × β × γ)) : buildVisits pts = (buildWithCost pts).2 := rfl

/-- A valid 2D tree with a `some` `minX?` has nonempty `toList`. -/
theorem Valid.toList_ne_nil_of_minX? {t : RangeTree2D α β γ} (hv : t.Valid) {x : α}
    (hx : t.minX? = some x) : t.toList ≠ [] := by
  induction t generalizing x with
  | empty => cases hx
  | leaf _ _ _ => simp [toList]
  | node _ _ _ _ l _ ihl _ =>
    obtain ⟨hlv, _, _, _, _, hlmin, _, _, _, _⟩ := hv
    simp only [minX?, Option.some.injEq] at hx
    have hlne := ihl hlv (hx ▸ hlmin)
    simp [toList, hlne]

/-- Every point in a valid 2D tree has `x`-coordinate in `[lo, hi]`. -/
theorem Valid.x_bounds {t : RangeTree2D α β γ} (hv : t.Valid) :
    ∀ lo hi, t.minX? = some lo → t.maxX? = some hi →
      ∀ p ∈ t.toList, lo ≤ p.1 ∧ p.1 ≤ hi := by
  induction t with
  | empty => intro _ _ h; cases h
  | leaf x y v =>
    intro lo hi hlo hhi p hp
    simp only [minX?, maxX?, Option.some.injEq] at hlo hhi
    simp only [toList, List.mem_singleton] at hp
    rw [hp, ← hlo, ← hhi]; exact ⟨le_rfl, le_rfl⟩
  | node _ llo rhi _ l r ihl ihr =>
    obtain ⟨hlv, hrv, _, _, _, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, _, _⟩ := hv
    intro lo hi hlo hhi p hp
    simp only [minX?, maxX?, Option.some.injEq] at hlo hhi
    subst hlo hhi
    rw [toList, List.mem_append] at hp
    have hl_le : llo ≤ lhi := by
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (hlv.toList_ne_nil_of_minX? hlmin)
      have hqb := ihl hlv llo lhi hlmin hlmax q hq
      exact le_trans hqb.1 hqb.2
    have hr_le : rlo ≤ rhi := by
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (hrv.toList_ne_nil_of_minX? hrmin)
      have hqb := ihr hrv rlo rhi hrmin hrmax q hq
      exact le_trans hqb.1 hqb.2
    rcases hp with hpl | hpr
    · have hb := ihl hlv llo lhi hlmin hlmax p hpl
      exact ⟨hb.1, le_trans hb.2 (le_trans (le_of_lt hsep) hr_le)⟩
    · have hb := ihr hrv rlo rhi hrmin hrmax p hpr
      exact ⟨le_trans hl_le (le_trans (le_of_lt hsep) hb.1), hb.2⟩

private theorem buildAux_spec : ∀ (fuel : ℕ) (pts : List (α × β × γ)),
    pts.length ≤ fuel → pts.Pairwise (fun p q => p.1 < q.1) →
    (buildAux fuel pts).1.Valid ∧
    (buildAux fuel pts).1.toList = pts ∧
    (buildAux fuel pts).1.minX? = pts.head?.map Prod.fst ∧
    (buildAux fuel pts).1.maxX? = pts.getLast?.map Prod.fst := by
  intro fuel
  induction fuel with
  | zero =>
    intro pts hle _
    have hnil : pts = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    subst hnil
    simp [buildAux, Valid, toList, minX?, maxX?]
  | succ fuel ih =>
    intro pts hle hsort
    match pts with
    | [] => simp [buildAux, Valid, toList, minX?, maxX?]
    | [(x, y, v)] => simp [buildAux, Valid, toList, minX?, maxX?]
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
      have hlmin' : l.minX? = some p1.1 := by rw [hlmin, hp1]; rfl
      have hlmax' : l.maxX? = some q1.1 := by rw [hlmax, hq1]; rfl
      have hrmin' : r.minX? = some p2.1 := by rw [hrmin, hp2]; rfl
      have hrmax' : r.maxX? = some q2.1 := by rw [hrmax, hq2]; rfl
      have hmk : (buildAux (fuel + 1) ys).1 =
          .node (max l.height r.height + 1) p1.1 q2.1
            (buildInnerWithCost (l.toList ++ r.toList)).1 l r := by
        change (mkNode l r).1 = _
        simp [mkNode, hlmin', hrmax']
      obtain ⟨hiv, hih, hge, hgt⟩ := buildInner_valid (l.toList ++ r.toList)
      rw [hmk]
      refine ⟨⟨hlv, hrv, hiv, rfl, by simpa [List.length_append] using hih, hlmin', hrmax',
        ⟨q1.1, p2.1, hlmax', hrmin', hsep⟩, hge, hgt⟩,
        by change l.toList ++ r.toList = ys; rw [hltl, hrtl, hsplit],
        by change some p1.1 = ys.head?.map Prod.fst; rw [← hhead1, hp1]; rfl,
        by change some q2.1 = ys.getLast?.map Prod.fst; rw [← hlast2, hq2]; rfl⟩

/-- Structural properties of `RangeTree2D.build`. -/
theorem build_spec (pts : List (α × β × γ))
    (hsort : pts.Pairwise (fun p q => p.1 < q.1)) :
    (build pts).Valid ∧
    (build pts).toList = pts ∧
    (build pts).minX? = pts.head?.map Prod.fst ∧
    (build pts).maxX? = pts.getLast?.map Prod.fst :=
  buildAux_spec pts.length pts le_rfl hsort

omit [LinearOrder α] in
private theorem height_buildAux_le_of_pow (k : ℕ) :
    ∀ (fuel : ℕ) (pts : List (α × β × γ)), pts.length ≤ fuel → pts.length ≤ 2 ^ k →
      (buildAux fuel pts).1.height ≤ k + 1 := by
  induction k with
  | zero =>
    intro fuel pts _ hlen
    cases pts with
    | nil => cases fuel <;> simp [buildAux, height]
    | cons a tl =>
      cases tl with
      | nil => cases fuel <;> simp [buildAux, height]
      | cons b _ => simp at hlen
  | succ k ih =>
    intro fuel pts hle hlen
    match pts with
    | [] => cases fuel <;> simp [buildAux, height]
    | [(x, y, v)] => cases fuel <;> simp [buildAux, height]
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
        change (mkNode (buildAux fuel (ys.take mid)).1 (buildAux fuel (ys.drop mid)).1).1.height ≤ _
        unfold mkNode
        cases (buildAux fuel (ys.take mid)).1.minX? <;>
          cases (buildAux fuel (ys.drop mid)).1.maxX?
        · simp only [height]; omega
        · simp only [height]; omega
        · simp only [height]; omega
        · simp only [height]
          exact Nat.add_le_add_right (max_le hh1 hh2) 1

omit [LinearOrder α] in
/-- Logarithmic outer height bound for `RangeTree2D.build`. -/
theorem height_build_le (pts : List (α × β × γ)) :
    (build pts).height ≤ Nat.log 2 pts.length + 2 :=
  height_buildAux_le_of_pow (Nat.log 2 pts.length + 1) pts.length pts le_rfl
    (Nat.le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two pts.length))

private theorem buildAux_visits_le_of_pow (k : ℕ) :
    ∀ (fuel : ℕ) (pts : List (α × β × γ)), pts.length ≤ fuel →
      pts.Pairwise (fun p q => p.1 < q.1) →
      pts.length ≤ 2 ^ k →
      (buildAux fuel pts).2 ≤ (k + 1) * (4 * pts.length * (k + 3) + 2) := by
  induction k with
  | zero =>
    intro fuel pts _ _ hlen
    cases pts with
    | nil => cases fuel <;> simp [buildAux]
    | cons a tl =>
      cases tl with
      | nil => cases fuel <;> simp [buildAux]
      | cons b _ => simp at hlen
  | succ k ih =>
    intro fuel pts hle hsort hlen
    match pts with
    | [] => cases fuel <;> simp [buildAux] <;> nlinarith
    | [(x, y, v)] => cases fuel <;> simp [buildAux] <;> nlinarith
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
        have hsplit : ys.take mid ++ ys.drop mid = ys := List.take_append_drop mid ys
        have hsort' : (ys.take mid ++ ys.drop mid).Pairwise (fun p q => p.1 < q.1) := by
          rwa [hsplit]
        have hpw := List.pairwise_append.mp hsort'
        have hle1 : (ys.take mid).length ≤ fuel := by rw [List.length_take]; omega
        have hle2 : (ys.drop mid).length ≤ fuel := by rw [List.length_drop]; omega
        have hlen1 : (ys.take mid).length ≤ 2 ^ k := by rw [List.length_take]; omega
        have hlen2 : (ys.drop mid).length ≤ 2 ^ k := by rw [List.length_drop]; omega
        have hc1 := ih fuel (ys.take mid) hle1 hpw.1 hlen1
        have hc2 := ih fuel (ys.drop mid) hle2 hpw.2.1 hlen2
        have hsum : (ys.take mid).length + (ys.drop mid).length = ys.length := by
          rw [← List.length_append, hsplit]
        have htl1 := (buildAux_spec fuel (ys.take mid) hle1 hpw.1).2.1
        have htl2 := (buildAux_spec fuel (ys.drop mid) hle2 hpw.2.1).2.1
        have hcat_len : ((buildAux fuel (ys.take mid)).1.toList ++
            (buildAux fuel (ys.drop mid)).1.toList).length = ys.length := by
          rw [htl1, htl2, hsplit]
        have hmk_le : (mkNode (buildAux fuel (ys.take mid)).1
            (buildAux fuel (ys.drop mid)).1).2 ≤
            2 * ys.length + 2 + ys.length * (Nat.log 2 (ys.length + 1) + 1) := by
          unfold mkNode
          cases (buildAux fuel (ys.take mid)).1.minX? <;>
            cases (buildAux fuel (ys.drop mid)).1.maxX?
          · simp; omega
          · simp; omega
          · simp; omega
          · dsimp only
            have hi := buildInner_cost_le ((buildAux fuel (ys.take mid)).1.toList ++
              (buildAux fuel (ys.drop mid)).1.toList)
            rw [hcat_len] at hi
            omega
        have hlog_le : Nat.log 2 (ys.length + 1) ≤ k + 2 := by
          have hle2 : ys.length + 1 < 2 ^ (k + 3) := by
            have : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by rw [pow_add]; ring
            have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
            omega
          exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hle2)
        have hmul1 : (k + 1) * (4 * (ys.take mid).length * (k + 3) + 2) +
            (k + 1) * (4 * (ys.drop mid).length * (k + 3) + 2) =
            (k + 1) * (4 * ys.length * (k + 3) + 4) := by
          rw [← hsum]; ring
        have hmul2 : ys.length * (Nat.log 2 (ys.length + 1) + 1) ≤ ys.length * (k + 3) :=
          Nat.mul_le_mul_left ys.length (by omega)
        have hfinal : (k + 1) * (4 * ys.length * (k + 3) + 4) +
            (2 * ys.length + 2 + ys.length * (k + 3)) ≤
            (k + 2) * (4 * ys.length * (k + 4) + 2) := by
          nlinarith
        change (buildAux fuel (ys.take mid)).2 + (buildAux fuel (ys.drop mid)).2 +
          (mkNode (buildAux fuel (ys.take mid)).1 (buildAux fuel (ys.drop mid)).1).2 ≤
          (k + 2) * (4 * ys.length * (k + 4) + 2)
        omega

/-- Exact `O(n log² n)` build-cost bound for `RangeTree2D.buildWithCost`. -/
theorem buildVisits_le (pts : List (α × β × γ)) (hsort : pts.Pairwise (fun p q => p.1 < q.1)) :
    buildVisits pts ≤
      (Nat.log 2 pts.length + 2) * (4 * pts.length * (Nat.log 2 pts.length + 4) + 2) :=
  buildAux_visits_le_of_pow (Nat.log 2 pts.length + 1) pts.length pts le_rfl hsort
    (Nat.le_of_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two pts.length))

/-- 2D quadrant minimum query for `x₀ ≤ x` and `y₀ ≤ y`: returns `(answer, visits)`. -/
@[expose] def quadrantMinGeGe (x₀ : α) (y₀ : β) : RangeTree2D α β γ → Option γ × ℕ
  | .empty => (none, 1)
  | .leaf x y v => (if x₀ ≤ x ∧ y₀ ≤ y then some v else none, 1)
  | .node _ lo hi inner l r =>
    if hi < x₀ then (none, 1)
    else if x₀ ≤ lo then
      let res := RangeMinTree.suffixMinGe y₀ inner
      (res.1, res.2 + 1)
    else
      match l.maxX? with
      | some lhi =>
        if lhi < x₀ then
          let rres := quadrantMinGeGe x₀ y₀ r
          (rres.1, rres.2 + 1)
        else
          let lres := quadrantMinGeGe x₀ y₀ l
          let rres := quadrantMinGeGe x₀ y₀ r
          (optMin lres.1 rres.1, lres.2 + rres.2 + 1)
      | none => (none, 1)

/-- 2D quadrant minimum query for `x₀ ≤ x` and `y₀ < y`: returns `(answer, visits)`. -/
@[expose] def quadrantMinGeGt (x₀ : α) (y₀ : β) : RangeTree2D α β γ → Option γ × ℕ
  | .empty => (none, 1)
  | .leaf x y v => (if x₀ ≤ x ∧ y₀ < y then some v else none, 1)
  | .node _ lo hi inner l r =>
    if hi < x₀ then (none, 1)
    else if x₀ ≤ lo then
      let res := RangeMinTree.suffixMinGt y₀ inner
      (res.1, res.2 + 1)
    else
      match l.maxX? with
      | some lhi =>
        if lhi < x₀ then
          let rres := quadrantMinGeGt x₀ y₀ r
          (rres.1, rres.2 + 1)
        else
          let lres := quadrantMinGeGt x₀ y₀ l
          let rres := quadrantMinGeGt x₀ y₀ r
          (optMin lres.1 rres.1, lres.2 + rres.2 + 1)
      | none => (none, 1)

/-- Correctness and `O(log² n)` visit bound for `quadrantMinGeGe`. -/
theorem quadrantMinGeGe_spec (x₀ : α) (y₀ : β) {t : RangeTree2D α β γ} (hv : t.Valid) :
    (quadrantMinGeGe x₀ y₀ t).1 =
      listOptMin ((t.toList.filter (fun p => decide (x₀ ≤ p.1 ∧ y₀ ≤ p.2.1))).map
        (fun p => some p.2.2)) ∧
    (quadrantMinGeGe x₀ y₀ t).2 ≤
      (t.height + 1) * (Nat.log 2 t.toList.length + 5) := by
  induction t with
  | empty => simp [quadrantMinGeGe, toList, height]
  | leaf x y v =>
    by_cases h : x₀ ≤ x ∧ y₀ ≤ y <;> simp [quadrantMinGeGe, toList, height, h]
  | node h lo hi inner l r ihl ihr =>
    obtain ⟨hlv, hrv, hiv, hh, hih, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hge, _⟩ := hv
    have hvself : (RangeTree2D.node h lo hi inner l r).Valid :=
      ⟨hlv, hrv, hiv, hh, hih, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hge, ‹_›⟩
    have hlen_eq : (RangeTree2D.node h lo hi inner l r).toList.length =
        l.toList.length + r.toList.length := List.length_append
    simp only [quadrantMinGeGe]
    split_ifs with h1 h2
    · refine ⟨?_, by simp only [height]; nlinarith⟩
      have hf : (RangeTree2D.node h lo hi inner l r).toList.filter
          (fun p => decide (x₀ ≤ p.1 ∧ y₀ ≤ p.2.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        have hb := hvself.x_bounds lo hi rfl rfl p hp
        simp [not_le_of_gt (lt_of_le_of_lt hb.2 h1)]
      rw [hf]; rfl
    · obtain ⟨hs1, hs2⟩ := RangeMinTree.suffixMinGe_spec y₀ hiv
      refine ⟨?_, ?_⟩
      · rw [hs1, hge y₀]
        congr 1; congr 1
        apply List.filter_congr
        intro p hp
        have hx : x₀ ≤ p.1 := le_trans h2 (hvself.x_bounds lo hi rfl rfl p hp).1
        simp [hx]
      · simp only [height, hlen_eq]
        have : inner.height + 2 ≤ Nat.log 2 (l.toList.length + r.toList.length) + 4 := by omega
        nlinarith
    · rw [hlmax]; dsimp only
      split_ifs with h3
      · obtain ⟨hr1, hr2⟩ := ihr hrv
        have hf_l : l.toList.filter (fun p => decide (x₀ ≤ p.1 ∧ y₀ ≤ p.2.1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          have hb := hlv.x_bounds lo lhi hlmin hlmax p hp
          simp [not_le_of_gt (lt_of_le_of_lt hb.2 h3)]
        refine ⟨?_, ?_⟩
        · rw [toList, List.filter_append, hf_l, List.nil_append, hr1]
        · have hlog : Nat.log 2 r.toList.length ≤
              Nat.log 2 (l.toList.length + r.toList.length) :=
            Nat.log_mono_right (Nat.le_add_left _ _)
          have hrh : r.height + 1 ≤ h := by omega
          simp only [height, hlen_eq]
          nlinarith
      · obtain ⟨hl1, hl2⟩ := ihl hlv
        obtain ⟨hr1, hr2⟩ := ihr hrv
        have hle_lhi : x₀ ≤ lhi := le_of_not_gt h3
        have hx_r : x₀ ≤ rlo := le_trans hle_lhi (le_of_lt hsep)
        have hr_fast : (quadrantMinGeGe x₀ y₀ r).2 ≤
            Nat.log 2 (l.toList.length + r.toList.length) + 4 := by
          cases r with
          | empty => cases hrmin
          | leaf rx ry rv => simp [quadrantMinGeGe]
          | node rh rlo' rhi' rinner rl rr =>
            simp only [minX?, Option.some.injEq] at hrmin
            subst hrmin
            have hrv_self := hrv
            obtain ⟨_, _, hriv, _, hrih, _, _, _, _, _⟩ := hrv
            have hnotlt : ¬ rhi' < x₀ := by
              obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _
                (hrv_self.toList_ne_nil_of_minX? (x := rlo') rfl)
              have hb := hrv_self.x_bounds rlo' rhi' rfl rfl q hq
              exact not_lt_of_ge (le_trans hx_r (le_trans hb.1 hb.2))
            simp only [quadrantMinGeGe, hnotlt, ↓reduceIte, hx_r]
            have hspec := (RangeMinTree.suffixMinGe_spec y₀ hriv).2
            have hlog : Nat.log 2 (rl.toList.length + rr.toList.length) ≤
                Nat.log 2 (l.toList.length + (rl.toList.length + rr.toList.length)) :=
              Nat.log_mono_right (Nat.le_add_left _ _)
            simp only [toList, List.length_append]
            omega
        refine ⟨?_, ?_⟩
        · rw [toList, List.filter_append, List.map_append, listOptMin_append, hl1, hr1]
        · have hlogl : Nat.log 2 l.toList.length ≤
              Nat.log 2 (l.toList.length + r.toList.length) :=
            Nat.log_mono_right (Nat.le_add_right _ _)
          have hlh : l.height + 1 ≤ h := by omega
          simp only [height, hlen_eq]
          nlinarith

/-- Correctness and `O(log² n)` visit bound for `quadrantMinGeGt`. -/
theorem quadrantMinGeGt_spec (x₀ : α) (y₀ : β) {t : RangeTree2D α β γ} (hv : t.Valid) :
    (quadrantMinGeGt x₀ y₀ t).1 =
      listOptMin ((t.toList.filter (fun p => decide (x₀ ≤ p.1 ∧ y₀ < p.2.1))).map
        (fun p => some p.2.2)) ∧
    (quadrantMinGeGt x₀ y₀ t).2 ≤
      (t.height + 1) * (Nat.log 2 t.toList.length + 5) := by
  induction t with
  | empty => simp [quadrantMinGeGt, toList, height]
  | leaf x y v =>
    by_cases h : x₀ ≤ x ∧ y₀ < y <;> simp [quadrantMinGeGt, toList, height, h]
  | node h lo hi inner l r ihl ihr =>
    obtain ⟨hlv, hrv, hiv, hh, hih, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, _, hgt⟩ := hv
    have hvself : (RangeTree2D.node h lo hi inner l r).Valid :=
      ⟨hlv, hrv, hiv, hh, hih, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, ‹_›, hgt⟩
    have hlen_eq : (RangeTree2D.node h lo hi inner l r).toList.length =
        l.toList.length + r.toList.length := List.length_append
    simp only [quadrantMinGeGt]
    split_ifs with h1 h2
    · refine ⟨?_, by simp only [height]; nlinarith⟩
      have hf : (RangeTree2D.node h lo hi inner l r).toList.filter
          (fun p => decide (x₀ ≤ p.1 ∧ y₀ < p.2.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        have hb := hvself.x_bounds lo hi rfl rfl p hp
        simp [not_le_of_gt (lt_of_le_of_lt hb.2 h1)]
      rw [hf]; rfl
    · obtain ⟨hs1, hs2⟩ := RangeMinTree.suffixMinGt_spec y₀ hiv
      refine ⟨?_, ?_⟩
      · rw [hs1, hgt y₀]
        congr 1; congr 1
        apply List.filter_congr
        intro p hp
        have hx : x₀ ≤ p.1 := le_trans h2 (hvself.x_bounds lo hi rfl rfl p hp).1
        simp [hx]
      · simp only [height, hlen_eq]
        have : inner.height + 2 ≤ Nat.log 2 (l.toList.length + r.toList.length) + 4 := by omega
        nlinarith
    · rw [hlmax]; dsimp only
      split_ifs with h3
      · obtain ⟨hr1, hr2⟩ := ihr hrv
        have hf_l : l.toList.filter (fun p => decide (x₀ ≤ p.1 ∧ y₀ < p.2.1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          have hb := hlv.x_bounds lo lhi hlmin hlmax p hp
          simp [not_le_of_gt (lt_of_le_of_lt hb.2 h3)]
        refine ⟨?_, ?_⟩
        · rw [toList, List.filter_append, hf_l, List.nil_append, hr1]
        · have hlog : Nat.log 2 r.toList.length ≤
              Nat.log 2 (l.toList.length + r.toList.length) :=
            Nat.log_mono_right (Nat.le_add_left _ _)
          have hrh : r.height + 1 ≤ h := by omega
          simp only [height, hlen_eq]
          nlinarith
      · obtain ⟨hl1, hl2⟩ := ihl hlv
        obtain ⟨hr1, hr2⟩ := ihr hrv
        have hle_lhi : x₀ ≤ lhi := le_of_not_gt h3
        have hx_r : x₀ ≤ rlo := le_trans hle_lhi (le_of_lt hsep)
        have hr_fast : (quadrantMinGeGt x₀ y₀ r).2 ≤
            Nat.log 2 (l.toList.length + r.toList.length) + 4 := by
          cases r with
          | empty => cases hrmin
          | leaf rx ry rv => simp [quadrantMinGeGt]
          | node rh rlo' rhi' rinner rl rr =>
            simp only [minX?, Option.some.injEq] at hrmin
            subst hrmin
            have hrv_self := hrv
            obtain ⟨_, _, hriv, _, hrih, _, _, _, _, _⟩ := hrv
            have hnotlt : ¬ rhi' < x₀ := by
              obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _
                (hrv_self.toList_ne_nil_of_minX? (x := rlo') rfl)
              have hb := hrv_self.x_bounds rlo' rhi' rfl rfl q hq
              exact not_lt_of_ge (le_trans hx_r (le_trans hb.1 hb.2))
            simp only [quadrantMinGeGt, hnotlt, ↓reduceIte, hx_r]
            have hspec := (RangeMinTree.suffixMinGt_spec y₀ hriv).2
            have hlog : Nat.log 2 (rl.toList.length + rr.toList.length) ≤
                Nat.log 2 (l.toList.length + (rl.toList.length + rr.toList.length)) :=
              Nat.log_mono_right (Nat.le_add_left _ _)
            simp only [toList, List.length_append]
            omega
        refine ⟨?_, ?_⟩
        · rw [toList, List.filter_append, List.map_append, listOptMin_append, hl1, hr1]
        · have hlogl : Nat.log 2 l.toList.length ≤
              Nat.log 2 (l.toList.length + r.toList.length) :=
            Nat.log_mono_right (Nat.le_add_right _ _)
          have hlh : l.height + 1 ≤ h := by omega
          simp only [height, hlen_eq]
          nlinarith

end Basic

end RangeTree2D

end Papers.arxiv_2203_14310
