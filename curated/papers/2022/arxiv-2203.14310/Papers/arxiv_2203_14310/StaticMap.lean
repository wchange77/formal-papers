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

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Pairwise

/-!
# Static Balanced Lookup Map (`StaticMap`)

This module provides a lightweight static balanced binary search tree `StaticMap κ ν` built from a
strictly key-sorted list `xs : List (κ × ν)` in `O(xs.length)` construction visits, supporting exact
lookup `findWithCost k t` in `≤ Nat.log 2 xs.length + 3` node visits and binary-search separator
rank `rankWithCost k t` in `≤ Nat.log 2 xs.length + 3` visits.

It is shared by the part-summary tables of `OneMachineSqrt`, `OneMachineCubeRoot`, and
`MultiMachineDynamic`.
-/

public section

namespace Papers.arxiv_2203_14310

universe u v

/-- A static balanced binary search tree mapping keys `κ` to values `ν`. -/
inductive StaticMap (κ : Type u) (ν : Type v) where
  /-- Empty map. -/
  | empty : StaticMap κ ν
  /-- Internal node holding key `k`, value `v`, cached height, and subtrees. -/
  | node (key : κ) (val : ν) (height : ℕ)
      (left : StaticMap κ ν) (right : StaticMap κ ν) : StaticMap κ ν
  deriving DecidableEq

namespace StaticMap

section Basic

variable {κ : Type u} {ν : Type v}

/-- Cached height of a `StaticMap`. -/
@[expose] def height : StaticMap κ ν → ℕ
  | .empty => 0
  | .node _ _ h _ _ => h

/-- In-order association list of a `StaticMap`. -/
@[expose] def toList : StaticMap κ ν → List (κ × ν)
  | .empty => []
  | .node k v _ l r => l.toList ++ (k, v) :: r.toList

@[simp] theorem height_empty : height (.empty : StaticMap κ ν) = 0 := rfl
@[simp] theorem height_node (k : κ) (v : ν) (h : ℕ) (l r : StaticMap κ ν) :
    height (.node k v h l r) = h := rfl
@[simp] theorem toList_empty : toList (.empty : StaticMap κ ν) = [] := rfl
@[simp] theorem toList_node (k : κ) (v : ν) (h : ℕ) (l r : StaticMap κ ν) :
    toList (.node k v h l r) = l.toList ++ (k, v) :: r.toList := rfl

variable [LinearOrder κ]

/-- Validity invariant: accurate height and strict BST ordering at every node. -/
@[expose] def Valid : StaticMap κ ν → Prop
  | .empty => True
  | .node k _ h l r =>
    h = max l.height r.height + 1 ∧
    Valid l ∧ Valid r ∧
    (∀ p ∈ l.toList, p.1 < k) ∧
    (∀ p ∈ r.toList, k < p.1)

/-- Fuel-based balanced builder from a strictly sorted list, returning `(map, visits)`. -/
@[expose] def buildAux : ℕ → List (κ × ν) → StaticMap κ ν × ℕ
  | _, [] => (.empty, 1)
  | 0, _ => (.empty, 1)
  | fuel + 1, xs =>
    let mid := xs.length / 2
    match xs.drop mid with
    | [] => (.empty, 1)
    | (k, v) :: rightList =>
      let lres := buildAux fuel (xs.take mid)
      let rres := buildAux fuel rightList
      (.node k v (max lres.1.height rres.1.height + 1) lres.1 rres.1, lres.2 + rres.2 + 1)

/-- Build a balanced `StaticMap` from a strictly key-sorted list, returning `(map, visits)`. -/
@[expose] def buildWithCost (xs : List (κ × ν)) : StaticMap κ ν × ℕ :=
  buildAux xs.length xs

/-- Build a balanced `StaticMap` from a strictly key-sorted list. -/
@[expose] def build (xs : List (κ × ν)) : StaticMap κ ν :=
  (buildWithCost xs).1

private theorem buildAux_spec : ∀ (fuel : ℕ) (xs : List (κ × ν)),
    xs.length ≤ fuel → xs.Pairwise (fun p q => p.1 < q.1) →
    (buildAux fuel xs).1.Valid ∧
    (buildAux fuel xs).1.toList = xs ∧
    (buildAux fuel xs).2 ≤ 2 * xs.length + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hle _
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    subst hnil; simp [buildAux, Valid]
  | succ fuel ih =>
    intro xs hle hsort
    cases xs with
    | nil => simp [buildAux, Valid]
    | cons a tl =>
      let ys := a :: tl
      let mid := ys.length / 2
      have hmid_lt : mid < ys.length := by
        change (a :: tl).length / 2 < (a :: tl).length
        simp only [List.length_cons]; omega
      have hdrop_ne : ys.drop mid ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_drop] at this; simp only [List.length_nil] at this; omega
      cases hdrop : ys.drop mid with
      | nil => exact absurd hdrop hdrop_ne
      | cons kv rightList =>
        rcases kv with ⟨k, v⟩
        have hsplit : ys.take mid ++ (k, v) :: rightList = ys := by
          rw [← hdrop, List.take_append_drop]
        have hlen_sum : (ys.take mid).length + 1 + rightList.length = ys.length := by
          have := congrArg List.length hsplit
          rw [List.length_append, List.length_cons] at this
          omega
        have hle_ys : ys.length ≤ fuel + 1 := hle
        have hle1 : (ys.take mid).length ≤ fuel := by omega
        have hle2 : rightList.length ≤ fuel := by omega
        have hsort' : (ys.take mid ++ (k, v) :: rightList).Pairwise (fun p q => p.1 < q.1) := by
          rwa [hsplit]
        have hpw := List.pairwise_append.mp hsort'
        have hpw_r := List.pairwise_cons.mp hpw.2.1
        obtain ⟨hlv, hltl, hlc⟩ := ih (ys.take mid) hle1 hpw.1
        obtain ⟨hrv, hrtl, hrc⟩ := ih rightList hle2 hpw_r.2
        have hEq : buildAux (fuel + 1) ys =
            (.node k v (max (buildAux fuel (ys.take mid)).1.height
                (buildAux fuel rightList).1.height + 1)
              (buildAux fuel (ys.take mid)).1 (buildAux fuel rightList).1,
             (buildAux fuel (ys.take mid)).2 + (buildAux fuel rightList).2 + 1) := by
          change (match ys.drop mid with | [] => _ | (k', v') :: r' => _) = _
          rw [hdrop]
        change (buildAux (fuel + 1) ys).1.Valid ∧
          (buildAux (fuel + 1) ys).1.toList = ys ∧
          (buildAux (fuel + 1) ys).2 ≤ 2 * ys.length + 1
        rw [hEq]
        dsimp only
        refine ⟨⟨rfl, hlv, hrv, ?_, ?_⟩, ?_, by omega⟩
        · intro p hp
          rw [hltl] at hp
          exact hpw.2.2 p hp (k, v) (List.mem_cons_self ..)
        · intro p hp
          rw [hrtl] at hp
          exact hpw_r.1 p hp
        · rw [toList_node, hltl, hrtl, hsplit]

omit [LinearOrder κ] in
private theorem height_buildAux_le_of_pow (k : ℕ) :
    ∀ (fuel : ℕ) (xs : List (κ × ν)), xs.length ≤ fuel → xs.length < 2 ^ k →
      (buildAux fuel xs).1.height ≤ k := by
  induction k with
  | zero =>
    intro fuel xs _ hlt
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; cases fuel <;> simp [buildAux]
  | succ k ih =>
    intro fuel xs hle hlt
    cases xs with
    | nil => cases fuel <;> simp [buildAux]
    | cons a tl =>
      cases fuel with
      | zero => simp at hle
      | succ fuel =>
        let ys := a :: tl
        let mid := ys.length / 2
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hle_ys : ys.length ≤ fuel + 1 := hle
        have hlt_ys : ys.length < 2 ^ (k + 1) := hlt
        cases hdrop : ys.drop mid with
        | nil =>
          have hEq : buildAux (fuel + 1) ys = (.empty, 1) := by
            conv_lhs => unfold buildAux
            dsimp only; rw [hdrop]
          change (buildAux (fuel + 1) ys).1.height ≤ k + 1
          rw [hEq]; simp
        | cons kv rightList =>
          rcases kv with ⟨key, val⟩
          have hsplit : ys.take mid ++ (key, val) :: rightList = ys := by
            rw [← hdrop, List.take_append_drop]
          have hlen_sum : (ys.take mid).length + 1 + rightList.length = ys.length := by
            have := congrArg List.length hsplit
            rw [List.length_append, List.length_cons] at this; omega
          have htake_eq : (ys.take mid).length = ys.length / 2 := by
            rw [List.length_take]; simp only [mid]; omega
          have hlt_ys2 : ys.length < 2 * 2 ^ k := hpow ▸ hlt_ys
          have hle1 : (ys.take mid).length ≤ fuel := by omega
          have hle2 : rightList.length ≤ fuel := by omega
          have hlt1 : (ys.take mid).length < 2 ^ k := by omega
          have hlt2 : rightList.length < 2 ^ k := by omega
          have hh1 := ih fuel (ys.take mid) hle1 hlt1
          have hh2 := ih fuel rightList hle2 hlt2
          have hEq : buildAux (fuel + 1) ys =
              (.node key val (max (buildAux fuel (ys.take mid)).1.height
                (buildAux fuel rightList).1.height + 1)
                (buildAux fuel (ys.take mid)).1 (buildAux fuel rightList).1,
               (buildAux fuel (ys.take mid)).2 + (buildAux fuel rightList).2 + 1) := by
            conv_lhs => unfold buildAux
            dsimp only; rw [hdrop]
          change (buildAux (fuel + 1) ys).1.height ≤ k + 1
          rw [hEq, height_node]
          omega

/-- Full specification of `StaticMap.buildWithCost`. -/
theorem buildWithCost_spec (xs : List (κ × ν))
    (hsort : xs.Pairwise (fun p q => p.1 < q.1)) :
    (buildWithCost xs).1.Valid ∧
    (buildWithCost xs).1.toList = xs ∧
    (buildWithCost xs).1.height ≤ Nat.log 2 xs.length + 1 ∧
    (buildWithCost xs).2 ≤ 2 * xs.length + 1 := by
  obtain ⟨hv, htl, hc⟩ := buildAux_spec xs.length xs le_rfl hsort
  have hh := height_buildAux_le_of_pow (Nat.log 2 xs.length + 1) xs.length xs le_rfl
    (Nat.lt_pow_succ_log_self Nat.one_lt_two xs.length)
  exact ⟨hv, htl, hh, hc⟩

/-- Exact BST lookup returning `(Option ν, visits)`. -/
@[expose] def findWithCost (k : κ) : StaticMap κ ν → Option ν × ℕ
  | .empty => (none, 1)
  | .node k' v' _ l r =>
    if k < k' then
      let res := findWithCost k l
      (res.1, res.2 + 1)
    else if k' < k then
      let res := findWithCost k r
      (res.1, res.2 + 1)
    else
      (some v', 1)

/-- Correctness and `O(height)` visit bound for `findWithCost`. -/
theorem findWithCost_spec (k : κ) {t : StaticMap κ ν} (hv : t.Valid) :
    ((findWithCost k t).1 = none ↔ ∀ v, (k, v) ∉ t.toList) ∧
    (∀ v, (findWithCost k t).1 = some v ↔ (k, v) ∈ t.toList) ∧
    (findWithCost k t).2 ≤ t.height + 1 := by
  induction t with
  | empty => simp [findWithCost]
  | node k' v' h l r ihl ihr =>
    obtain ⟨hh, hlv, hrv, hl_lt, hr_gt⟩ := hv
    simp only [findWithCost, height_node]
    split_ifs with hlt hgt
    · obtain ⟨hnone, hsome, hc⟩ := ihl hlv
      refine ⟨?_, ?_, by omega⟩
      · rw [hnone]
        constructor
        · intro hno v hvmem
          rw [toList_node, List.mem_append, List.mem_cons] at hvmem
          rcases hvmem with h1 | h2 | h3
          · exact hno v h1
          · exact ne_of_lt hlt (Prod.mk.inj h2).1
          · exact not_lt_of_gt hlt (hr_gt (k, v) h3)
        · intro hno v hvmem
          exact hno v (by rw [toList_node, List.mem_append]; exact Or.inl hvmem)
      · intro v
        rw [hsome, toList_node, List.mem_append, List.mem_cons]
        constructor
        · exact fun h1 => Or.inl h1
        · rintro (h1 | h2 | h3)
          · exact h1
          · exact absurd (Prod.mk.inj h2).1 (ne_of_lt hlt)
          · exact absurd (hr_gt (k, v) h3) (not_lt_of_gt hlt)
    · obtain ⟨hnone, hsome, hc⟩ := ihr hrv
      refine ⟨?_, ?_, by omega⟩
      · rw [hnone]
        constructor
        · intro hno v hvmem
          rw [toList_node, List.mem_append, List.mem_cons] at hvmem
          rcases hvmem with h1 | h2 | h3
          · exact not_lt_of_gt hgt (hl_lt (k, v) h1)
          · exact ne_of_gt hgt (Prod.mk.inj h2).1
          · exact hno v h3
        · intro hno v hvmem
          exact hno v (by
            rw [toList_node, List.mem_append, List.mem_cons]; exact Or.inr (Or.inr hvmem))
      · intro v
        rw [hsome, toList_node, List.mem_append, List.mem_cons]
        constructor
        · exact fun h3 => Or.inr (Or.inr h3)
        · rintro (h1 | h2 | h3)
          · exact absurd (hl_lt (k, v) h1) (not_lt_of_gt hgt)
          · exact absurd (Prod.mk.inj h2).1 (ne_of_gt hgt)
          · exact h3
    · have hkeq : k = k' := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst hkeq
      refine ⟨?_, ?_, by omega⟩
      · simp only [false_iff, not_forall, not_not]
        exact ⟨v', by rw [toList_node, List.mem_append, List.mem_cons]; exact Or.inr (Or.inl rfl)⟩
      · intro v
        simp only [Option.some.injEq, toList_node, List.mem_append, List.mem_cons, Prod.mk.injEq,
          true_and]
        constructor
        · rintro rfl; exact Or.inr (Or.inl rfl)
        · rintro (h1 | h2 | h3)
          · exact absurd (hl_lt (k, v) h1) (lt_irrefl k)
          · exact h2.symm
          · exact absurd (hr_gt (k, v) h3) (lt_irrefl k)

/-- Count how many keys in a valid `StaticMap κ ℕ` storing `(seps[i], i)` are `≤ x`, returning
`(rank, visits)` in `≤ t.height + 1` visits. -/
@[expose] def rankWithCost (x : κ) : StaticMap κ ℕ → ℕ × ℕ
  | .empty => (0, 1)
  | .node k idx _ l r =>
    if k ≤ x then
      let res := rankWithCost x r
      (max (idx + 1) res.1, res.2 + 1)
    else
      let res := rankWithCost x l
      (res.1, res.2 + 1)

/-- Correctness and `O(height)` visit bound for `rankWithCost`: for a valid `StaticMap κ ℕ` whose
entries are `(k_i, i)` with strictly increasing keys and values, `(rankWithCost x t).1` equals
the number of entries in `t.toList` with `k ≤ x` whenever every entry `(k, idx)` equals the
`0`-based index of `k` in a global sorted list `seps`. -/
theorem rankWithCost_spec (x : κ) {t : StaticMap κ ℕ} (hv : t.Valid)
    (hidx : ∀ p q, p ∈ t.toList → q ∈ t.toList → p.1 < q.1 → p.2 < q.2) :
    ((∀ p ∈ t.toList, x < p.1) → (rankWithCost x t).1 = 0) ∧
    (∀ m, (∃ p ∈ t.toList, p.1 ≤ x ∧ p.2 = m) →
      (∀ p ∈ t.toList, p.1 ≤ x → p.2 ≤ m) → (rankWithCost x t).1 = m + 1) ∧
    (rankWithCost x t).2 ≤ t.height + 1 := by
  induction t with
  | empty =>
    refine ⟨fun _ => rfl, fun _ ⟨p, hp, _⟩ _ => by simp at hp, by simp [rankWithCost]⟩
  | node k idx h l r ihl ihr =>
    obtain ⟨hh, hlv, hrv, hl_lt, hr_gt⟩ := hv
    have hidx_l : ∀ p q, p ∈ l.toList → q ∈ l.toList → p.1 < q.1 → p.2 < q.2 :=
      fun p q hp hq => hidx p q (by simp [hp]) (by simp [hq])
    have hidx_r : ∀ p q, p ∈ r.toList → q ∈ r.toList → p.1 < q.1 → p.2 < q.2 :=
      fun p q hp hq => hidx p q (by simp [hp]) (by simp [hq])
    simp only [rankWithCost, height_node]
    split_ifs with hkx
    · obtain ⟨hr0, hrmax, hrc⟩ := ihr hrv hidx_r
      refine ⟨fun hall => absurd (hall (k, idx) (by simp)) (not_lt_of_ge hkx), ?_, by omega⟩
      intro m ⟨p, hp, hpx, hpm⟩ hmax
      by_cases hr_any : ∃ q ∈ r.toList, q.1 ≤ x
      · have hpm_r : ∃ q ∈ r.toList, q.1 ≤ x ∧ q.2 = m := by
          obtain ⟨q, hqr, hqx⟩ := hr_any
          have hkq : k < q.1 := hr_gt q hqr
          have hlt_idx : idx < q.2 := hidx (k, idx) q (by simp) (by simp [hqr]) hkq
          have hp_in_r : p ∈ r.toList := by
            rw [toList_node, List.mem_append, List.mem_cons] at hp
            rcases hp with hpl | rfl | hpr
            · have hlt1 : p.2 < idx := hidx p (k, idx) (by simp [hpl]) (by simp) (hl_lt p hpl)
              have hqle : q.2 ≤ m := hmax q (by simp [hqr]) hqx
              omega
            · have hqle : q.2 ≤ m := hmax q (by simp [hqr]) hqx
              omega
            · exact hpr
          exact ⟨p, hp_in_r, hpx, hpm⟩
        have hreq := hrmax m hpm_r (fun q hqr hqx => hmax q (by simp [hqr]) hqx)
        have hidx_le : idx ≤ m := hmax (k, idx) (by simp) hkx
        rw [hreq]
        exact max_eq_right (by omega)
      · push Not at hr_any
        have hr_zero := hr0 hr_any
        have hm_eq : m = idx := by
          have h1 : idx ≤ m := hmax (k, idx) (by simp) hkx
          rw [toList_node, List.mem_append, List.mem_cons] at hp
          rcases hp with hpl | rfl | hpr
          · have hlt1 : p.2 < idx := hidx p (k, idx) (by simp [hpl]) (by simp) (hl_lt p hpl)
            omega
          · exact hpm.symm
          · exact absurd (hr_any p hpr) (not_lt_of_ge hpx)
        rw [hr_zero, hm_eq]
        exact max_eq_left (Nat.zero_le _)
    · obtain ⟨hl0, hlmax, hlc⟩ := ihl hlv hidx_l
      have hx_lt_k : x < k := lt_of_not_ge hkx
      refine ⟨fun hall => hl0 (fun q hq => hall q (by simp [hq])), ?_, by omega⟩
      intro m ⟨p, hp, hpx, hpm⟩ hmax
      have hp_l : p ∈ l.toList := by
        rw [toList_node, List.mem_append, List.mem_cons] at hp
        rcases hp with hpl | rfl | hpr
        · exact hpl
        · exact absurd hpx (not_le_of_gt hx_lt_k)
        · exact absurd hpx (not_le_of_gt (lt_trans hx_lt_k (hr_gt p hpr)))
      exact hlmax m ⟨p, hp_l, hpx, hpm⟩ (fun q hql hqx => hmax q (by simp [hql]) hqx)

end Basic

end StaticMap

end Papers.arxiv_2203_14310
