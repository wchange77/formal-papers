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

public import Papers.arxiv_2203_14310.MultiMachineGeneralCases
public import Papers.arxiv_2203_14310.MultiMachineTwoBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `m`-Machine Part Auxiliary Structures (`GeneralPartBase`, §3.2)

This module packages the per-part static auxiliary structures (`GeneralPartBase`) and `AVLMap`
in-order key-ordering lemmas used by Section 3.2 of `arXiv:2203.14310` (`main.tex:1164-1255`):

1. **`AVLMap` ordering & cardinality**: `avlMap_toList_pairwise_lt` and
   `AVLMap.toList_length_eq_card`.
2. **`GeneralPartBase`**: wraps the 2D/1D `NextG` range trees (`t2`, `t1`), Euler-tour greedy
   forest (`ett`), `AVLMap` membership index (`actMap`) for `activeSet P`, and the all-slots FMR
   table (`fmr`, built via `fmrAllSlotsWithCost`), built in `O((|P| + 1)² log²(|P| + 4))` visits.

## Main definitions

- `GeneralPartBase`, `GeneralPartBase.Rep`, `GeneralPartBase.buildWithCost`.
- `buildIntervalSetWithCost`.

## Main results

- `avlMap_toList_pairwise_lt`, `AVLMap.toList_length_eq_card`.
- `buildIntervalSetWithCost_spec`, `fmrAllSlotsWithCost_keys_spec`.
- `GeneralPartBase.buildWithCost_spec`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

/-! ### `AVLMap` In-Order Key Ordering & Length -/

section AVLMapOrder

variable {κ ν : Type} [LinearOrder κ]

/-- `AVLMap.toList` emits keys in strictly increasing order whenever `t.Valid`. -/
theorem avlMap_toList_pairwise_lt {t : AVLMap κ ν} (hv : t.Valid) :
    (t.toList.map Prod.fst).Pairwise (· < ·) := by
  induction t with
  | nil => simp [AVLMap.toList_nil]
  | node k v h l r ihl ihr =>
    obtain ⟨⟨hol, hor, hl_lt, hr_gt⟩, ⟨_, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := hv
    have hvl : l.Valid := ⟨hol, hcl, hbl⟩
    have hvr : r.Valid := ⟨hor, hcr, hbr⟩
    simp only [AVLMap.toList_node, List.map_append, List.map_cons, List.pairwise_append,
      List.pairwise_cons]
    refine ⟨ihl hvl, ⟨fun b hb => ?_, ihr hvr⟩, fun a ha b hb => ?_⟩
    · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hb
      exact hr_gt kv.1 (AVLMap.mem_keys_iff_exists_toList.mpr ⟨kv.2, hkv⟩)
    · obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp ha
      have ha_lt : kv.1 < k := hl_lt kv.1 (AVLMap.mem_keys_iff_exists_toList.mpr ⟨kv.2, hkv⟩)
      rcases List.mem_cons.mp hb with rfl | hbr_m
      · exact ha_lt
      · obtain ⟨kv2, hkv2, rfl⟩ := List.mem_map.mp hbr_m
        exact lt_trans ha_lt (hr_gt kv2.1 (AVLMap.mem_keys_iff_exists_toList.mpr ⟨kv2.2, hkv2⟩))

/-- Length of `AVLMap.toList` equals `(AVLMap.keys t).card` whenever `t.Valid`. -/
theorem AVLMap.toList_length_eq_card {t : AVLMap κ ν} (hv : t.Valid) :
    t.toList.length = (AVLMap.keys t).card := by
  have hnd : (t.toList.map Prod.fst).Nodup :=
    (avlMap_toList_pairwise_lt hv).imp fun h => ne_of_lt h
  have hmem : ∀ k : κ, k ∈ t.toList.map Prod.fst ↔ k ∈ AVLMap.keys t := fun k => by
    rw [AVLMap.mem_keys_iff_exists_toList, List.mem_map]
    exact ⟨fun ⟨kv, hkv, hk⟩ => ⟨kv.2, hk ▸ hkv⟩, fun ⟨v, hv⟩ => ⟨(k, v), hv, rfl⟩⟩
  have hperm : (t.toList.map Prod.fst).Perm ((AVLMap.keys t).sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup hnd (Finset.sort_nodup _ _)).mpr fun k => by
      rw [Finset.mem_sort]; exact hmem k
  have hlen := hperm.length_eq
  rw [List.length_map, Finset.length_sort] at hlen
  exact hlen

end AVLMapOrder

/-! ### `GeneralPartBase` Auxiliary Structures -/

section GeneralPartBaseSec

/-- Static auxiliary structures per finish-time part `P` for the `m ≥ 3` algorithm (§3.2). -/
structure GeneralPartBase (α : Type) [LinearOrder α] where
  /-- 2D orthogonal range tree indexing `(start, finish) ↦ I` over `P`. -/
  t2 : RangeTree2D α α (Interval α)
  /-- 1D range-minimum tree over `P` keyed by `start`. -/
  t1 : RangeMinTree α (Interval α)
  /-- Euler-tour representation of the greedy tree on `activeSet P`. -/
  ett : GreedyETT α
  /-- Membership index for `activeSet P`. -/
  actMap : AVLMap (Interval α) Unit
  /-- Precomputed all-pairs FMR lookup table over `P`. -/
  fmr : AVLMap (Slot α) (AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α))
  /-- Active intervals of `P` in descending finish-time order. -/
  activeRev : List (Interval α)
  /-- Inactive intervals of `P` in descending finish-time order. -/
  inactRev : List (Interval α)

variable {α : Type} [LinearOrder α]

/-- Build an `AVLMap (Interval α) Unit` membership index from a list of intervals. -/
@[expose] def buildIntervalSetWithCost (xs : List (Interval α)) :
    AVLMap (Interval α) Unit × ℕ :=
  xs.foldl (fun (acc : AVLMap (Interval α) Unit × ℕ) I =>
    let ins := acc.1.insertWithCost I ()
    (ins.1, acc.2 + ins.2 + 1)) (.nil, 1)

theorem buildIntervalSetWithCost_spec (xs : List (Interval α)) :
    let res := buildIntervalSetWithCost xs
    res.1.Valid ∧
    AVLMap.keys res.1 = xs.toFinset ∧
    res.2 ≤ xs.length * (2 * Nat.log 2 (xs.length + 2) + 2) + 1 := by
  set L := 2 * Nat.log 2 (xs.length + 2) + 2
  let step := fun (acc : AVLMap (Interval α) Unit × ℕ) (I : Interval α) =>
    let ins := acc.1.insertWithCost I ()
    (ins.1, acc.2 + ins.2 + 1)
  have hfold : ∀ (ys : List (Interval α)) (t : AVLMap (Interval α) Unit) (c0 : ℕ),
      t.Valid →
      (AVLMap.keys t).card + ys.length ≤ xs.length →
      let r := ys.foldl step (t, c0)
      r.1.Valid ∧
      AVLMap.keys r.1 = AVLMap.keys t ∪ ys.toFinset ∧
      r.2 ≤ c0 + ys.length * L := by
    intro ys
    induction ys with
    | nil =>
      intro t c0 hv _
      simp only [List.foldl_nil, List.toFinset_nil, Finset.union_empty, List.length_nil, zero_mul,
        add_zero]
      exact ⟨hv, trivial, le_rfl⟩
    | cons y rest ih =>
      intro t c0 hv hsz
      obtain ⟨hv', hkeys', _, _, hc⟩ := t.insertWithCost_spec y () hv
      have hh : t.cachedHeight ≤ 2 * Nat.log 2 (xs.length + 2) := by
        have h1 := hv.cachedHeight_le_two_mul_log
        have h2 : (AVLMap.keys t).card + 1 ≤ xs.length + 2 := by omega
        have h3 := Nat.log_mono_right (b := 2) h2
        omega
      have hsz' : (AVLMap.keys (t.insertWithCost y ()).1).card + rest.length ≤ xs.length := by
        rw [hkeys']
        have := Finset.card_insert_le y (AVLMap.keys t)
        simp only [List.length_cons] at hsz
        omega
      obtain ⟨r1, r2, r3⟩ := ih (t.insertWithCost y ()).1 (c0 + (t.insertWithCost y ()).2 + 1)
        hv' hsz'
      have hstep : step (t, c0) y =
        ((t.insertWithCost y ()).1, c0 + (t.insertWithCost y ()).2 + 1) :=
        rfl
      simp only [List.foldl_cons, hstep]
      refine ⟨r1, ?_, ?_⟩
      · rw [r2, hkeys', List.toFinset_cons]
        ext z; simp
      · rw [List.length_cons, Nat.succ_mul]
        omega
  obtain ⟨r1, r2, r3⟩ := hfold xs .nil 1 AVLMap.valid_nil (by simp [AVLMap.keys_nil])
  refine ⟨r1, ?_, ?_⟩
  · change AVLMap.keys (xs.foldl step (.nil, 1)).1 = xs.toFinset
    rw [r2]; simp [AVLMap.keys_nil]
  · change (xs.foldl step (.nil, 1)).2 ≤ xs.length * L + 1
    omega

private theorem buildFmrRowWithCost_val_mem {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    (s₁ : Slot α) :
    let t2 := (buildPartNextTreeWithCost P).1
    let row := (buildFmrRowWithCost t2 s₁ (P.sort (· ≤ ·)).reverse).1
    ∀ I₂ Im cnt Il, (row.findWithCost I₂).1 = some (some Im, cnt, Il) → Im ∈ P := by
  set t2 := (buildPartNextTreeWithCost P).1
  obtain ⟨_, _, _, h2q, _⟩ := partNextTree_spec hd
  have hq_mem : ∀ I₂ ∈ P, ∀ I₃, (fmrStepQueryWithCost t2 s₁ I₂).1 = some I₃ → I₃ ∈ P := by
    intro I₂ hI₂ I₃ hq
    have hq_spec : (fmrStepQueryWithCost t2 s₁ I₂).1 =
        (((P.filter (fun K => I₂ < K)).sort (· ≤ ·)).filter
          (fun K => decide (Slot.avail s₁ K))).head? := by
      cases s₁ with
      | orig u =>
        cases u with
        | top =>
          rw [fmrStepQueryWithCost_orig_top]
          symm
          have hf : ((P.filter (fun K => I₂ < K)).sort (· ≤ ·)).filter
              (fun K => decide (Slot.avail (Slot.orig (⊤ : WithTop α)) K)) = [] := by
            rw [List.filter_eq_nil_iff]; intro K _; simp [Slot.avail_orig]
          rw [hf]; rfl
        | coe u =>
          exact (congrArg Prod.fst (fmrStepQueryWithCost_orig_coe t2 u I₂)).trans
            (by simpa [t2, Slot.avail_orig, WithTop.coe_le_coe] using h2q u I₂ hI₂)
      | real I₁ =>
        simpa [fmrStepQueryWithCost_real, Slot.avail_real] using h2q I₁.finish I₂ hI₂
    rw [hq_spec] at hq
    have hm := List.mem_of_head? hq
    exact (Finset.mem_filter.mp ((Finset.mem_sort _).mp (List.mem_filter.mp hm).1)).1
  let stepFn := fun (acc : AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α) × ℕ)
      (I₂ : Interval α) =>
    let q := fmrStepQueryWithCost t2 s₁ I₂
    match q.1 with
    | none =>
      let ins := acc.1.insertWithCost I₂ (none, 0, I₂)
      (ins.1, acc.2 + q.2 + ins.2 + 1)
    | some I₃ =>
      if I₂.finish ≤ I₃.start then
        let lk := acc.1.findWithCost I₃
        let val := match lk.1 with
          | some (r, c, l) => (r, c + 1, l)
          | none => (none, 1, I₃)
        let ins := acc.1.insertWithCost I₂ val
        (ins.1, acc.2 + q.2 + lk.2 + ins.2 + 1)
      else
        let ins := acc.1.insertWithCost I₂ (some I₃, 1, I₂)
        (ins.1, acc.2 + q.2 + ins.2 + 1)
  have hfold : ∀ (xs : List (Interval α))
      (tbl : AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α)) (c0 : ℕ),
      (∀ x ∈ xs, x ∈ P) →
      tbl.Valid →
      (∀ k Im cnt Il, (tbl.findWithCost k).1 = some (some Im, cnt, Il) → Im ∈ P) →
      let r := xs.foldl stepFn (tbl, c0)
      ∀ k Im cnt Il, (r.1.findWithCost k).1 = some (some Im, cnt, Il) → Im ∈ P := by
    intro xs
    induction xs with
    | nil => intro tbl c0 _ _ hok; exact hok
    | cons I₂ rest ih =>
      intro tbl c0 hxsP htv hok
      have hI₂P : I₂ ∈ P := hxsP I₂ (List.mem_cons_self ..)
      have hrestP : ∀ x ∈ rest, x ∈ P := fun x hx => hxsP x (List.mem_cons_of_mem I₂ hx)
      have hins_ok : ∀ (val : Option (Interval α) × ℕ × Interval α),
          (∀ Im, val.1 = some Im → Im ∈ P) →
          ∀ c1, ∀ k Im cnt Il,
            ((rest.foldl stepFn ((tbl.insertWithCost I₂ val).1, c1)).1.findWithCost k).1 =
              some (some Im, cnt, Il) → Im ∈ P := by
        intro val hval c1
        obtain ⟨hv', _, hfs, hfo, _⟩ := tbl.insertWithCost_spec I₂ val htv
        refine ih _ c1 hrestP hv' fun k Im cnt Il hfind => ?_
        by_cases heq : k = I₂
        · subst heq; rw [hfs, Option.some.injEq] at hfind
          exact hval Im (by rw [hfind])
        · rw [hfo k heq] at hfind; exact hok k Im cnt Il hfind
      simp only [List.foldl_cons]
      cases hq1 : (fmrStepQueryWithCost t2 s₁ I₂).1 with
      | none =>
        have hs : stepFn (tbl, c0) I₂ =
            ((tbl.insertWithCost I₂ (none, 0, I₂)).1,
              c0 + (fmrStepQueryWithCost t2 s₁ I₂).2 +
                (tbl.insertWithCost I₂ (none, 0, I₂)).2 + 1) := by
          dsimp only [stepFn]; rw [hq1]
        rw [hs]; exact hins_ok (none, 0, I₂) (fun _ h => by cases h) _
      | some I₃ =>
        have hI₃P : I₃ ∈ P := hq_mem I₂ hI₂P I₃ hq1
        by_cases hcomp : I₂.finish ≤ I₃.start
        · let lk := tbl.findWithCost I₃
          let val := match lk.1 with | some (r, c, l) => (r, c + 1, l) | none => (none, 1, I₃)
          have hs : stepFn (tbl, c0) I₂ =
              ((tbl.insertWithCost I₂ val).1,
                c0 + (fmrStepQueryWithCost t2 s₁ I₂).2 + lk.2 +
                  (tbl.insertWithCost I₂ val).2 + 1) := by
            dsimp only [stepFn]; rw [hq1]; simp only [hcomp, ↓reduceIte]; rfl
          rw [hs]
          apply hins_ok val
          intro Im hIm
          dsimp only [val] at hIm
          cases hlk : lk.1 with
          | none => rw [hlk] at hIm; cases hIm
          | some v =>
            rcases v with ⟨r, c, l⟩
            rw [hlk] at hIm; dsimp only at hIm; subst hIm
            exact hok I₃ Im c l hlk
        · have hs : stepFn (tbl, c0) I₂ =
              ((tbl.insertWithCost I₂ (some I₃, 1, I₂)).1,
                c0 + (fmrStepQueryWithCost t2 s₁ I₂).2 +
                  (tbl.insertWithCost I₂ (some I₃, 1, I₂)).2 + 1) := by
            dsimp only [stepFn]; rw [hq1]; simp only [hcomp, ↓reduceIte]
          rw [hs]; exact hins_ok (some I₃, 1, I₂) (fun Im h => by
            rw [Option.some.injEq] at h; exact h ▸ hI₃P) _
  exact hfold (P.sort (· ≤ ·)).reverse .nil 1
    (fun x hx => (Finset.mem_sort _).mp (List.mem_reverse.mp hx))
    AVLMap.valid_nil (fun _ _ _ _ h => by simp [AVLMap.findWithCost_nil] at h)

/-- Auxiliary key-set & value-membership characterization for `fmrAllSlotsWithCost`. -/
theorem fmrAllSlotsWithCost_keys_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P) :
    let t2 := (buildPartNextTreeWithCost P).1
    let res := fmrAllSlotsWithCost P t2
    AVLMap.keys res.1 = partSlots P ∧
    ∀ s₁ ∈ partSlots P, ∃ row, (res.1.findWithCost s₁).1 = some row ∧ row.Valid ∧
      AVLMap.keys row = P ∧
      (∀ I₂ Im cnt Il, (row.findWithCost I₂).1 = some (some Im, cnt, Il) → Im ∈ P) ∧
      ∀ I₂ ∈ P,
        (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
        (row.findWithCost I₂).1 = some (fmrFull P s₁ I₂) := by
  set t2 := (buildPartNextTreeWithCost P).1
  set revP := (P.sort (· ≤ ·)).reverse
  let stepSlot := fun (acc : AVLMap (Slot α)
      (AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α)) × ℕ) (s₁ : Slot α) =>
    let row := buildFmrRowWithCost t2 s₁ revP
    let ins := acc.1.insertWithCost s₁ row.1
    (ins.1, acc.2 + row.2 + ins.2 + 1)
  have hfold : ∀ (xs : List (Slot α))
      (outer : AVLMap (Slot α)
        (AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α))) (c0 : ℕ),
      outer.Valid →
      (∀ s₁ ∈ AVLMap.keys outer, ∃ row, (outer.findWithCost s₁).1 = some row ∧ row.Valid ∧
        AVLMap.keys row = P ∧
        (∀ I₂ Im cnt Il, (row.findWithCost I₂).1 = some (some Im, cnt, Il) → Im ∈ P) ∧
        ∀ I₂ ∈ P,
          (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
          (row.findWithCost I₂).1 = some (fmrFull P s₁ I₂)) →
      let r := xs.foldl stepSlot (outer, c0)
      AVLMap.keys r.1 = AVLMap.keys outer ∪ xs.toFinset ∧
      ∀ s₁ ∈ AVLMap.keys r.1, ∃ row, (r.1.findWithCost s₁).1 = some row ∧ row.Valid ∧
        AVLMap.keys row = P ∧
        (∀ I₂ Im cnt Il, (row.findWithCost I₂).1 = some (some Im, cnt, Il) → Im ∈ P) ∧
        ∀ I₂ ∈ P,
          (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
          (row.findWithCost I₂).1 = some (fmrFull P s₁ I₂) := by
    intro xs
    induction xs with
    | nil =>
      intro outer c0 _ hok
      simp only [List.foldl_nil, List.toFinset_nil, Finset.union_empty]
      exact ⟨trivial, hok⟩
    | cons s₁ rest ih =>
      intro outer c0 hov hok
      obtain ⟨hrow_v, hrow_k, hrow_ok, _⟩ := buildFmrRowWithCost_spec hd s₁
      have hrow_vm := buildFmrRowWithCost_val_mem hd s₁
      set row := buildFmrRowWithCost t2 s₁ revP
      obtain ⟨hov', hkeys', hfind_s, hfind_o, _⟩ := outer.insertWithCost_spec s₁ row.1 hov
      have hok' : ∀ s ∈ AVLMap.keys (outer.insertWithCost s₁ row.1).1,
          ∃ rw', ((outer.insertWithCost s₁ row.1).1.findWithCost s).1 = some rw' ∧ rw'.Valid ∧
            AVLMap.keys rw' = P ∧
            (∀ I₂ Im cnt Il, (rw'.findWithCost I₂).1 = some (some Im, cnt, Il) → Im ∈ P) ∧
            ∀ I₂ ∈ P,
              (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s K) →
              (rw'.findWithCost I₂).1 = some (fmrFull P s I₂) := by
        intro s hs
        by_cases heq : s = s₁
        · subst heq; exact ⟨row.1, hfind_s, hrow_v, hrow_k, hrow_vm, hrow_ok⟩
        · rw [hfind_o s heq]
          have hs_old : s ∈ AVLMap.keys outer := by
            by_contra hno
            have h1 := (outer.findWithCost_spec s hov).1.mpr hno
            have h2 := ((outer.insertWithCost s₁ row.1).1.findWithCost_spec s hov').1
            rw [hfind_o s heq] at h2
            exact h2.mp h1 hs
          exact hok s hs_old
      obtain ⟨r1, r2⟩ := ih (outer.insertWithCost s₁ row.1).1
        (c0 + row.2 + (outer.insertWithCost s₁ row.1).2 + 1) hov' hok'
      simp only [List.foldl_cons]
      have hstep_eq : stepSlot (outer, c0) s₁ =
          ((outer.insertWithCost s₁ row.1).1,
            c0 + row.2 + (outer.insertWithCost s₁ row.1).2 + 1) := rfl
      rw [hstep_eq]
      refine ⟨?_, r2⟩
      rw [r1, hkeys', List.toFinset_cons]
      ext z; simp; tauto
  obtain ⟨hkeys, hok⟩ := hfold ((partSlots P).sort (· ≤ ·)) .nil 1 AVLMap.valid_nil
    (fun _ h => False.elim (by simp [AVLMap.keys_nil] at h))
  have hks_eq : AVLMap.keys (fmrAllSlotsWithCost P t2).1 = partSlots P := by
    change AVLMap.keys (((partSlots P).sort (· ≤ ·)).foldl stepSlot (.nil, 1)).1 = partSlots P
    rw [hkeys]
    ext z; simp [AVLMap.keys_nil]
  refine ⟨hks_eq, fun s₁ hs₁ => ?_⟩
  rw [← hks_eq] at hs₁
  exact hok s₁ hs₁

/-- Representation invariant for `GeneralPartBase` on a finish-time part `P`. -/
@[expose] def GeneralPartBase.Rep (P : Finset (Interval α)) (b : GeneralPartBase α) : Prop :=
  b.t2 = (buildPartNextTreeWithCost P).1 ∧
  b.t1 = (buildPartStartTreeWithCost P).1 ∧
  b.ett.Rep (activeSet P) ∧
  b.ett.tour.nextId = 2 * (activeSet P).card ∧
  b.actMap.Valid ∧
  AVLMap.keys b.actMap = activeSet P ∧
  b.fmr.Valid ∧
  AVLMap.keys b.fmr = partSlots P ∧
  (∀ s₁ ∈ partSlots P, ∃ row, (b.fmr.findWithCost s₁).1 = some row ∧ row.Valid ∧
    AVLMap.keys row = P ∧
    (∀ I₂ Im cnt Il, (row.findWithCost I₂).1 = some (some Im, cnt, Il) → Im ∈ P) ∧
    ∀ I₂ ∈ P,
      (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K) →
      (row.findWithCost I₂).1 = some (fmrFull P s₁ I₂)) ∧
  b.activeRev = ((activeSet P).sort (· ≤ ·)).reverse ∧
  b.inactRev = ((P \ activeSet P).sort (· ≤ ·)).reverse

/-- Build `GeneralPartBase` for part `P` in `O((|P| + 1)² log²(|P| + 4))` visits. -/
@[expose] def GeneralPartBase.buildWithCost (P : Finset (Interval α)) :
    GeneralPartBase α × ℕ :=
  let rTwo := TwoPartBase.buildWithCost P
  let rAct := buildIntervalSetWithCost rTwo.1.activeRev
  let rFmr := fmrAllSlotsWithCost P rTwo.1.t2
  (⟨rTwo.1.t2, rTwo.1.t1, rTwo.1.ett, rAct.1, rFmr.1, rTwo.1.activeRev, rTwo.1.inactRev⟩,
    rTwo.2 + rAct.2 + rFmr.2 + 1)

theorem GeneralPartBase.buildWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P) :
    let res := GeneralPartBase.buildWithCost P
    res.1.Rep P ∧
    res.2 ≤ 3600 * (P.card + 1) ^ 2 * (Nat.log 2 (2 * P.card + 4) + 5) ^ 2 := by
  obtain ⟨hr2, hc2⟩ := TwoPartBase.buildWithCost_spec hd
  obtain ⟨ht2, ht1, _, hett, hnid, _, _, _, _, _, _, _, hactRev, hinactRev⟩ := hr2
  obtain ⟨hact_v, hact_k, hact_c⟩ :=
    buildIntervalSetWithCost_spec (TwoPartBase.buildWithCost P).1.activeRev
  obtain ⟨hfmr_v, _, hfmr_c⟩ := fmrAllSlotsWithCost_spec hd
  obtain ⟨hfmr_k, hfmr_rows⟩ := fmrAllSlotsWithCost_keys_spec hd
  have hact_k' :
      AVLMap.keys (buildIntervalSetWithCost (TwoPartBase.buildWithCost P).1.activeRev).1 =
      activeSet P := by
    rw [hact_k, hactRev]
    ext x; simp
  refine ⟨?_, ?_⟩
  · refine ⟨ht2, ht1, hett, hnid, hact_v, hact_k', ?_, ?_, ?_, hactRev, hinactRev⟩
    · dsimp only [GeneralPartBase.buildWithCost]; rw [ht2]; exact hfmr_v
    · dsimp only [GeneralPartBase.buildWithCost]; rw [ht2]; exact hfmr_k
    · dsimp only [GeneralPartBase.buildWithCost]; rw [ht2]; exact hfmr_rows
  · dsimp only [GeneralPartBase.buildWithCost]
    rw [ht2]
    set L := Nat.log 2 (2 * P.card + 4) + 5
    have hL : 5 ≤ L := by omega
    have hLsq : 25 ≤ L ^ 2 := by nlinarith only [hL]
    have hcardA : (TwoPartBase.buildWithCost P).1.activeRev.length ≤ P.card := by
      rw [hactRev, List.length_reverse, Finset.length_sort]
      exact Finset.card_le_card (activeSet_subset P)
    have hlog1 : Nat.log 2 (P.card + 1) ≤ Nat.log 2 (2 * P.card + 4) :=
      Nat.log_mono_right (by omega)
    have hlogA : Nat.log 2 ((TwoPartBase.buildWithCost P).1.activeRev.length + 2) ≤
        Nat.log 2 (2 * P.card + 4) := Nat.log_mono_right (by omega)
    have hc_act : (buildIntervalSetWithCost (TwoPartBase.buildWithCost P).1.activeRev).2 ≤
        10 * (P.card + 1) ^ 2 * L ^ 2 := by
      have h1 : 2 * Nat.log 2 ((TwoPartBase.buildWithCost P).1.activeRev.length + 2) + 2 ≤ 2 * L :=
        by omega
      have h2 := Nat.mul_le_mul hcardA h1
      have h3 : P.card * (2 * L) ≤ 2 * (P.card + 1) * L := by nlinarith only [hL]
      have h4 : 1 ≤ P.card + 1 := by omega
      have h5 : (P.card + 1) * L ≤ (P.card + 1) ^ 2 * L ^ 2 := by
        have ha : P.card + 1 ≤ (P.card + 1) ^ 2 := by nlinarith only [h4]
        have hb : L ≤ L ^ 2 := by nlinarith only [hL]
        exact Nat.mul_le_mul ha hb
      nlinarith only [hact_c, h2, h3, h5, hL, hLsq]
    have hc_two : (TwoPartBase.buildWithCost P).2 ≤ 3500 * (P.card + 1) ^ 2 * L ^ 2 := by
      have h4 : 1 ≤ P.card + 1 := by omega
      have ha : P.card + 1 ≤ (P.card + 1) ^ 2 := by nlinarith only [h4]
      have := Nat.mul_le_mul_right (L ^ 2) (Nat.mul_le_mul_left 3500 ha)
      nlinarith only [hc2, this]
    have hpos : 1 ≤ (P.card + 1) ^ 2 * L ^ 2 := by
      have h4 : 1 ≤ (P.card + 1) ^ 2 := Nat.one_le_pow 2 (P.card + 1) (by omega)
      nlinarith only [h4, hLsq]
    have hc_fmr : (fmrAllSlotsWithCost P (buildPartNextTreeWithCost P).1).2 ≤
        51 * (P.card + 1) ^ 2 * L ^ 2 := by
      have hpow : (Nat.log 2 (P.card + 1) + 5) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hmul := Nat.mul_le_mul_left (50 * (P.card + 1) ^ 2) hpow
      nlinarith only [hfmr_c, hmul, hpos]
    nlinarith only [hc_two, hc_act, hc_fmr, hpos]

end GeneralPartBaseSec

end Papers.arxiv_2203_14310
