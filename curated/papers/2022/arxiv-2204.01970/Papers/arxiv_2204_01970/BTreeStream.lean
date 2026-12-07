module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Fu, Yumei Huo, Hairong Zhao, "Streaming
   Algorithms for Multitasking Scheduling with Shared Processing", arXiv:2204.01970,
   https://arxiv.org/abs/2204.01970. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01970.StreamingKnownMax
public import CslibFrontier.DataStructure.BTree.Basic
public import CslibFrontier.DataStructure.BTree.Height
public import CslibFrontier.DataStructure.BTree.Lookup
public import CslibFrontier.DataStructure.BTree.Insert
public import CslibFrontier.DataStructure.BTree.MinMax
public import CslibFrontier.DataStructure.BTree.Erase.Basic
public import CslibFrontier.DataStructure.BTree.Erase.MinMax
public import CslibFrontier.DataStructure.BTree.Comparisons.Query
public import CslibFrontier.DataStructure.BTree.Comparisons.Insert
public import CslibFrontier.DataStructure.BTree.Comparisons.Erase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic B-Tree Streaming Engine for Algorithm 3 (Section 2.4)

Implements the dynamic B-tree bucket engine for Algorithm 3 (`main.tex:466-598`) on top of
`Cslib.DataStructure.BTree ℤ BucketData` (minimum degree `t = 2`, 2-3-4 trees) from `CslibFrontier`,
with comparison-plus-height `TimeM ℕ` cost accounting, dynamic threshold initialization
`qOpt : Option ℤ := none` (repairing the literal `q₀ = 0` initialization defect in `main.tex:477,
507`), amortized `O(log log (2m / (ε e₀)))` and worst-case `O(γ₀ log γ₀)` update-time bounds,
exact stream-prefix space bounds, and `O(ñ + t₁)` post-processing equivalence to `BucketStream`.

## Main definitions

* `btreeOpCost`, `btreeLookupT`, `btreeInsertT`, `btreeMinT`, `btreeEraseMinT`, `evictLeT`.
* `Alg3State`, `initAlg3State`, `btreeWorkingSpaceWords`, `alg3WorkingSpace`, `alg3StepT`.
* `alg3Pass1RunT`, `alg3PostProcessT`.

## Main results

* `alg3ShapeInv_foldl`: unconditional B-tree well-formedness, key-window, and size `≤ γ₀ + 1`
  invariant on every prefix `pref : List ℝ`.
* `alg3WorkingSpace_le`: working space bound `≤ ñ + 100 * (m² / (ε e₀ m₁)) * log₂(2m / (ε e₀))`
  at every prefix.
* `alg3StepT_time_le_worst` and `alg3Pass1RunT_time_le_amortized`: both worst-case single-job and
  exact potential-method amortized `O(log log(2m / (ε e₀)))` per-job time bounds.
* `alg3PostProcessT_correct`: unified soundness, `(1 + ε)`-approximation, Pass-2 space, and
  `O(ñ + t₁)` post-processing time theorem for Theorems 7–8.
-/

public section

namespace Papers.arxiv_2204_01970

open Finset
open Cslib.Algorithms.Lean
open Cslib.DataStructure

/-! ### Timed B-tree primitives (`t = 2`) -/

/-- Upper bound on the ticks of a single comparison-plus-height B-tree operation on a well-formed
2-3-4 tree (`t = 2`) of size at most `M`: `6 * Nat.log 2 (M + 2) + 9`. -/
def btreeOpCost (M : ℕ) : ℕ :=
  6 * Nat.log 2 (M + 2) + 9

/-- Timed B-tree lookup charging key comparisons (`lookupQ`) plus node visits (`height + 1`). -/
def btreeLookupT (k : ℤ) (tr : BTree ℤ BucketData) : TimeM ℕ (Option BucketData) :=
  ⟨(BTree.lookupQ k tr).eval BTree.orderOracle,
    (BTree.lookupQ k tr).countQueries BTree.orderOracle + tr.height + 1⟩

/-- Timed B-tree insert (`t = 2`) charging key comparisons (`insertQ`) plus node visits
(`height + 1`). -/
def btreeInsertT (k : ℤ) (v : BucketData) (tr : BTree ℤ BucketData) :
    TimeM ℕ (BTree ℤ BucketData) :=
  ⟨(BTree.insertQ 2 k v tr).eval BTree.orderOracle,
    (BTree.insertQ 2 k v tr).countQueries BTree.orderOracle + tr.height + 1⟩

/-- Timed B-tree minimum query charging `minQ` comparisons plus node visits (`height + 1`). -/
def btreeMinT (tr : BTree ℤ BucketData) : TimeM ℕ (Option (ℤ × BucketData)) :=
  ⟨(BTree.minQ tr).eval BTree.orderOracle,
    (BTree.minQ tr).countQueries BTree.orderOracle + tr.height + 1⟩

/-- Timed B-tree minimum erasure (`t = 2`) charging key comparisons (`eraseMinQ`) plus node visits
(`height + 1`). -/
def btreeEraseMinT (tr : BTree ℤ BucketData) :
    TimeM ℕ (Option ((ℤ × BucketData) × BTree ℤ BucketData)) :=
  ⟨(BTree.eraseMinQ 2 tr).eval BTree.orderOracle,
    (BTree.eraseMinQ 2 tr).countQueries BTree.orderOracle + tr.height + 1⟩

private theorem btree_height_le_of_size_le {tr : BTree ℤ BucketData} {M : ℕ}
    (hwf : tr.IsWF 2) (hsz : tr.size ≤ M) :
    tr.height ≤ Nat.log 2 (M + 2) + 1 := by
  have h1 := hwf.height_le_log
  have h2 : (tr.size + 1) / 2 ≤ M + 2 := by omega
  have h3 := Nat.log_mono_right (b := 2) h2
  omega

private theorem btreeLookupT_ret (k : ℤ) (tr : BTree ℤ BucketData) :
    (btreeLookupT k tr).ret = BTree.lookup k tr :=
  BTree.eval_lookupQ k

private theorem btreeLookupT_time_le {tr : BTree ℤ BucketData} {M : ℕ}
    (hwf : tr.IsWF 2) (hsz : tr.size ≤ M) (k : ℤ) :
    (btreeLookupT k tr).time ≤ 5 * Nat.log 2 (M + 2) + 6 := by
  have hq := BTree.countQueries_lookupQ_le BTree.orderOracle hwf k
  have hh := btree_height_le_of_size_le hwf hsz
  dsimp only [btreeLookupT]
  omega

private theorem btreeInsertT_ret (k : ℤ) (v : BucketData) (tr : BTree ℤ BucketData) :
    (btreeInsertT k v tr).ret = BTree.insert 2 k v tr :=
  BTree.eval_insertQ

private theorem btreeInsertT_time_le {tr : BTree ℤ BucketData} {M : ℕ}
    (hwf : tr.IsWF 2) (hsz : tr.size ≤ M) (k : ℤ) (v : BucketData) :
    (btreeInsertT k v tr).time ≤ 5 * Nat.log 2 (M + 2) + 6 := by
  have hq := BTree.countQueries_insertQ_le (k := k) (v := v) BTree.orderOracle hwf
  have hh := btree_height_le_of_size_le hwf hsz
  dsimp only [btreeInsertT]
  omega

private theorem btreeMinT_ret (tr : BTree ℤ BucketData) :
    (btreeMinT tr).ret = BTree.min? tr :=
  BTree.eval_minQ BTree.orderOracle

private theorem btreeMinT_time_le {tr : BTree ℤ BucketData} {M : ℕ}
    (hwf : tr.IsWF 2) (hsz : tr.size ≤ M) :
    (btreeMinT tr).time ≤ Nat.log 2 (M + 2) + 2 := by
  have hq := BTree.countQueries_minQ (oracle := BTree.orderOracle) tr
  have hh := btree_height_le_of_size_le hwf hsz
  dsimp only [btreeMinT]
  omega

private theorem btreeEraseMinT_ret (tr : BTree ℤ BucketData) :
    (btreeEraseMinT tr).ret = BTree.eraseMin? 2 tr :=
  BTree.eval_eraseMinQ

private theorem btreeEraseMinT_time_le {tr : BTree ℤ BucketData} {M : ℕ}
    (hwf : tr.IsWF 2) (hsz : tr.size ≤ M) :
    (btreeEraseMinT tr).time ≤ 5 * Nat.log 2 (M + 2) + 6 := by
  have hq := BTree.countQueries_eraseMinQ_le BTree.orderOracle hwf
  have hh := btree_height_le_of_size_le hwf hsz
  dsimp only [btreeEraseMinT]
  omega

/-! ### Timed threshold eviction loop (`evictLeT`) -/

/-- Evict every entry `(k, b)` with `k ≤ q'` from a B-tree using repeated `min?` / `eraseMin?`,
accumulating evicted `b.totalTime` into `pBelow`. -/
def evictLeT (q' : ℤ) :
    ℕ → BTree ℤ BucketData → ℝ → TimeM ℕ (BTree ℤ BucketData × ℝ)
  | 0, tr, pBelow => ⟨(tr, pBelow), 1⟩
  | fuel + 1, tr, pBelow => do
    let om ← btreeMinT tr
    match om with
    | none => ⟨(tr, pBelow), 1⟩
    | some (k, _) =>
      if k ≤ q' then do
        let oe ← btreeEraseMinT tr
        match oe with
        | none => ⟨(tr, pBelow), 1⟩
        | some ((_, b), tr') => evictLeT q' fuel tr' (pBelow + b.totalTime)
      else
        ⟨(tr, pBelow), 1⟩

private theorem list_filter_sum_split (q' : ℤ) (l : List (ℤ × BucketData)) :
    ((l.filter (fun kv => decide (kv.1 ≤ q'))).map (fun kv => kv.2.totalTime)).sum +
      ((l.filter (fun kv => decide (q' < kv.1))).map (fun kv => kv.2.totalTime)).sum =
      (l.map (fun kv => kv.2.totalTime)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    by_cases h : a.1 ≤ q'
    · have hnot : ¬ q' < a.1 := not_lt.2 h
      simp only [List.filter_cons, decide_eq_true h, decide_eq_false hnot, ↓reduceIte,
        Bool.false_eq_true, List.map_cons, List.sum_cons]
      linarith
    · have hgt : q' < a.1 := lt_of_not_ge h
      simp only [List.filter_cons, decide_eq_false h, decide_eq_true hgt, ↓reduceIte,
        Bool.false_eq_true, List.map_cons, List.sum_cons]
      linarith

private theorem isWF_leaf_two : (BTree.leaf : BTree ℤ BucketData).IsWF 2 :=
  ⟨by omega, by simp, fun h => absurd rfl h, by simp, .leaf, by simp⟩

private theorem evictLeT_spec (q' : ℤ) (M : ℕ) :
    ∀ (fuel : ℕ) (tr : BTree ℤ BucketData) (pBelow : ℝ),
      tr.IsWF 2 → tr.size ≤ fuel → tr.size ≤ M →
      let res := evictLeT q' fuel tr pBelow
      let tr' := res.ret.1
      let pB' := res.ret.2
      tr'.IsWF 2 ∧
      tr'.toList = tr.toList.filter (fun kv => decide (q' < kv.1)) ∧
      pB' = pBelow +
        ((tr.toList.filter (fun kv => decide (kv.1 ≤ q'))).map (fun kv => kv.2.totalTime)).sum ∧
      tr'.size ≤ tr.size ∧
      res.time ≤ (tr.size - tr'.size + 1) * btreeOpCost M := by
  intro fuel
  induction fuel with
  | zero =>
    intro tr pBelow hwf hfuel _
    have hsz0 : tr.size = 0 := by omega
    have hnil : tr.toList = [] :=
      List.eq_nil_of_length_eq_zero (by rw [BTree.length_toList]; exact hsz0)
    refine ⟨hwf, by simp [evictLeT, hnil], by simp [evictLeT, hnil], by simp [evictLeT], ?_⟩
    simp only [evictLeT, hsz0, Nat.sub_self, zero_add, one_mul, btreeOpCost]
    omega
  | succ f ih =>
    intro tr pBelow hwf hfuel hM
    have hmin_t := btreeMinT_time_le hwf hM
    cases hmin : BTree.min? tr with
    | none =>
      have hsz0 : tr.size = 0 := BTree.min?_eq_none_iff.1 hmin
      have hnil : tr.toList = [] :=
        List.eq_nil_of_length_eq_zero (by rw [BTree.length_toList]; exact hsz0)
      have hret : (evictLeT q' (f + 1) tr pBelow).ret = (tr, pBelow) := by
        simp [evictLeT, btreeMinT_ret, hmin]
      have htime : (evictLeT q' (f + 1) tr pBelow).time = (btreeMinT tr).time + 1 := by
        simp [evictLeT, btreeMinT_ret, hmin]
      refine ⟨by rw [hret]; exact hwf, by rw [hret, hnil]; simp,
        by rw [hret, hnil]; simp, by rw [hret], ?_⟩
      rw [hret, htime, Nat.sub_self, zero_add, one_mul]
      dsimp only [btreeOpCost]
      omega
    | some p =>
      rcases p with ⟨k, v⟩
      by_cases hle : k ≤ q'
      · have herase_some : BTree.eraseMin? 2 tr = some ((k, v), BTree.erase 2 k tr) := by
          rw [BTree.eraseMin?_eq_map_min?, hmin]
          rfl
        set tr1 := BTree.erase 2 k tr
        have hsplit := BTree.toList_of_eraseMin?_eq_some hwf herase_some
        rcases hsplit with ⟨htl_eq, hwf1⟩
        have hsz_eq : tr.size = tr1.size + 1 := by
          rw [← BTree.length_toList, htl_eq, List.length_cons, BTree.length_toList]
        have hfuel1 : tr1.size ≤ f := by omega
        have hM1 : tr1.size ≤ M := by omega
        have hstep := ih tr1 (pBelow + v.totalTime) hwf1 hfuel1 hM1
        rcases hstep with ⟨hwf', hlist', hpB', hsz', htime'⟩
        have hret : (evictLeT q' (f + 1) tr pBelow).ret =
            (evictLeT q' f tr1 (pBelow + v.totalTime)).ret := by
          simp only [evictLeT, TimeM.ret_bind, btreeMinT_ret, hmin, hle, ↓reduceIte,
            btreeEraseMinT_ret, herase_some]
        have htime : (evictLeT q' (f + 1) tr pBelow).time =
            (btreeMinT tr).time + ((btreeEraseMinT tr).time +
              (evictLeT q' f tr1 (pBelow + v.totalTime)).time) := by
          simp only [evictLeT, TimeM.time_bind, btreeMinT_ret, hmin, hle, ↓reduceIte,
            btreeEraseMinT_ret, herase_some]
        have herase_t := btreeEraseMinT_time_le hwf hM
        have hnotgt : ¬ q' < k := not_lt.2 hle
        refine ⟨by rw [hret]; exact hwf', ?_, ?_, by rw [hret]; omega, ?_⟩
        · rw [hret, hlist', htl_eq]
          simp [hnotgt]
        · rw [hret, hpB', htl_eq]
          simp only [List.filter_cons, decide_eq_true hle, ↓reduceIte, List.map_cons, List.sum_cons]
          ring
        · rw [hret, htime]
          have hsub : tr.size - (evictLeT q' f tr1 (pBelow + v.totalTime)).ret.1.size + 1 =
              (tr1.size - (evictLeT q' f tr1 (pBelow + v.totalTime)).ret.1.size + 1) + 1 := by
            omega
          rw [hsub, Nat.add_mul, one_mul]
          have hcost : (btreeMinT tr).time + (btreeEraseMinT tr).time ≤ btreeOpCost M := by
            dsimp only [btreeOpCost]; omega
          omega
      · have hgt : q' < k := lt_of_not_ge hle
        have hmin_prop := (BTree.min?_eq_some_iff hwf).1 hmin
        have hall_gt : ∀ kv ∈ tr.toList, q' < kv.1 := fun kv hkv =>
          lt_of_lt_of_le hgt (hmin_prop.2 kv hkv)
        have hfilt_gt : tr.toList.filter (fun kv => decide (q' < kv.1)) = tr.toList :=
          List.filter_eq_self.2 fun kv hkv => decide_eq_true (hall_gt kv hkv)
        have hfilt_le : tr.toList.filter (fun kv => decide (kv.1 ≤ q')) = [] :=
          List.filter_eq_nil_iff.2 fun kv hkv => by
            simp [not_le.2 (hall_gt kv hkv)]
        have hret : (evictLeT q' (f + 1) tr pBelow).ret = (tr, pBelow) := by
          simp [evictLeT, btreeMinT_ret, hmin, hle]
        have htime : (evictLeT q' (f + 1) tr pBelow).time = (btreeMinT tr).time + 1 := by
          simp [evictLeT, btreeMinT_ret, hmin, hle]
        refine ⟨by rw [hret]; exact hwf, by rw [hret, hfilt_gt],
          by rw [hret, hfilt_le]; simp, by rw [hret], ?_⟩
        rw [hret, htime, Nat.sub_self, zero_add, one_mul]
        dsimp only [btreeOpCost]
        omega

/-! ### Helpers on sorted association lists and `ceilLog2` -/

private theorem length_le_of_pairwise_lt_bounds :
    ∀ (l : List ℤ) (lo hi : ℤ), l.Pairwise (· < ·) → lo ≤ hi + 1 →
      (∀ x ∈ l, lo ≤ x ∧ x ≤ hi) → (l.length : ℤ) ≤ hi - lo + 1
  | [], lo, hi, _, hlo, _ => by simp; omega
  | a :: tl, lo, hi, hpw, _, hmem => by
    rw [List.pairwise_cons] at hpw
    have ha := hmem a (by simp)
    have htl : ∀ x ∈ tl, a + 1 ≤ x ∧ x ≤ hi := fun x hx =>
      ⟨by have := hpw.1 x hx; omega, (hmem x (by simp [hx])).2⟩
    have ih := length_le_of_pairwise_lt_bounds tl (a + 1) hi hpw.2 (by omega) htl
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private theorem btree_size_le_of_bounds {tr : BTree ℤ BucketData} {q : ℤ} {γ₀ : ℕ}
    (hwf : tr.IsWF 2) (hbnd : ∀ kv ∈ tr.toList, q < kv.1 ∧ kv.1 ≤ q + (γ₀ : ℤ) + 1) :
    tr.size ≤ γ₀ + 1 := by
  have hpw : (tr.toList.map Prod.fst).Pairwise (· < ·) :=
    List.isSortedAssoc_iff_pairwise.1 hwf.sorted
  have hmem : ∀ x ∈ tr.toList.map Prod.fst, q + 1 ≤ x ∧ x ≤ q + (γ₀ : ℤ) + 1 := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨kv, hkv, rfl⟩
    have := hbnd kv hkv
    omega
  have hle := length_le_of_pairwise_lt_bounds (tr.toList.map Prod.fst) (q + 1)
    (q + (γ₀ : ℤ) + 1) hpw (by omega) hmem
  rw [List.length_map, BTree.length_toList] at hle
  omega

private theorem le_zpow_iff_ceilLog2_le {x : ℝ} (hx : 0 < x) (z : ℤ) :
    x ≤ (2 : ℝ) ^ z ↔ ceilLog2 x ≤ z := by
  have hb := zpow_ceilLog2_bounds hx
  constructor
  · intro hle
    by_contra hgt
    push Not at hgt
    have hz_le : z ≤ ceilLog2 x - 1 := by omega
    have hpow : (2 : ℝ) ^ z ≤ (2 : ℝ) ^ (ceilLog2 x - 1) :=
      zpow_le_zpow_right₀ (by norm_num) hz_le
    linarith
  · intro hle
    exact hb.2.trans (zpow_le_zpow_right₀ (by norm_num) hle)

private theorem ceilLog2_max_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ceilLog2 (max a b) = max (ceilLog2 a) (ceilLog2 b) := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (ceilLog2_mono ha hab)]
  · rw [max_eq_left hba, max_eq_left (ceilLog2_mono hb hba)]

private theorem sortedAssoc_insert_sum (f : BucketData → ℝ) (k : ℤ) (v : BucketData) :
    ∀ (l : List (ℤ × BucketData)), l.IsSortedAssoc →
      (List.lookup k l = none →
        ((Cslib.SortedAssoc.insert k v l).map (fun kv => f kv.2)).sum =
          (l.map (fun kv => f kv.2)).sum + f v) ∧
      (∀ v₀, List.lookup k l = some v₀ →
        ((Cslib.SortedAssoc.insert k v l).map (fun kv => f kv.2)).sum + f v₀ =
          (l.map (fun kv => f kv.2)).sum + f v)
  | [], _ => by
    refine ⟨fun _ => by simp [Cslib.SortedAssoc.insert], fun v₀ h => by simp at h⟩
  | (k', v') :: rest, hsorted => by
    rw [List.isSortedAssoc_cons_iff] at hsorted
    rcases hsorted with ⟨hlt_rest, hrest_s⟩
    have ih := sortedAssoc_insert_sum f k v rest hrest_s
    rw [Cslib.SortedAssoc.insert_cons]
    by_cases h1 : k < k'
    · have hnone : List.lookup k ((k', v') :: rest) = none := by
        apply List.lookup_eq_none_of_forall_ne
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hpr
        · exact h1.ne'
        · exact (h1.trans (hlt_rest p hpr)).ne'
      simp only [h1, ↓reduceIte, hnone]
      refine ⟨fun _ => by simp; ring, fun v₀ h => by simp at h⟩
    · by_cases h2 : k = k'
      · subst h2
        simp only [lt_irrefl, ↓reduceIte, List.lookup_cons_self]
        refine ⟨fun h => by simp at h, fun v₀ h => ?_⟩
        injection h with hveq
        subst hveq
        simp only [List.map_cons, List.sum_cons]
        ring
      · have hne : k ≠ k' := h2
        simp only [h1, h2, ↓reduceIte, List.lookup_cons_of_ne hne, List.map_cons, List.sum_cons]
        exact ⟨fun h => by rw [ih.1 h]; ring, fun v₀ h => by linarith [ih.2 v₀ h]⟩

private theorem groupIndex_eq_nat_iff_ceilLog2 {q : ℤ} {b : ℕ} {x : ℝ} (hx : 0 < x) :
    groupIndex q x = (b : ℤ) ↔ ceilLog2 x = q + (b : ℤ) + 1 := by
  rw [groupIndex_eq_nat_iff hx b]
  have hb := zpow_ceilLog2_bounds hx
  constructor
  · rintro ⟨hlo, hhi⟩
    have hle1 : ceilLog2 x ≤ q + (b : ℤ) + 1 := (le_zpow_iff_ceilLog2_le hx _).1 hhi
    have hgt1 : q + (b : ℤ) < ceilLog2 x := by
      by_contra hnot
      push Not at hnot
      have := (le_zpow_iff_ceilLog2_le hx (q + (b : ℤ))).2 hnot
      linarith
    omega
  · intro heq
    have h1 : ceilLog2 x - 1 = q + (b : ℤ) := by omega
    rw [← heq, ← h1]
    exact hb

private theorem zipIdx_append_singleton_aux (s : List ℝ) (x : ℝ) (k : ℕ) :
    (s ++ [x]).zipIdx k = s.zipIdx k ++ [(x, k + s.length)] := by
  induction s generalizing k with
  | nil => simp
  | cons a tl ih =>
    simp only [List.cons_append, List.zipIdx_cons, List.length_cons, ih (k + 1)]
    rw [show k + 1 + tl.length = k + (tl.length + 1) by omega]

private theorem foldr_max_append_aux (s : List ℝ) (x : ℝ) :
    (s ++ [x]).foldr max 0 = max (s.foldr max 0) x := by
  induction s with
  | nil => simp [max_comm]
  | cons a tl ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    rw [max_assoc, max_comm (tl.foldr max 0) x, ← max_assoc]

/-! ### Algorithm 3 state, space accounting, and dynamic B-tree update -/

/-- Pass-1 memory state of Algorithm 3 (`main.tex:473-548`): stores the stream length, current
threshold `q₀` (`none` initially or when `m = 1`), cumulative processing time `P_{-1}` below the
threshold, and a 2-3-4 B-tree mapping exponent keys `e = ceilLog2 p_j` to `BucketData`. -/
@[ext]
structure Alg3State where
  /-- Number of jobs processed so far (`0, 1, ..., n`). -/
  streamLen : ℕ
  /-- Current threshold exponent `q₀` (`none` before the first job or when `m = 1`). -/
  qOpt : Option ℤ
  /-- Total processing time `P_{-1}` of jobs in `H_{-1}` (or all jobs when `m = 1`). -/
  pBelow : ℝ
  /-- 2-3-4 B-tree (`t = 2`) storing non-empty buckets `H_k` keyed by `e = q₀ + k + 1`. -/
  tree : BTree ℤ BucketData

/-- Initial empty state of Algorithm 3 (`qOpt = none`, empty B-tree, `P_{-1} = 0`). -/
def initAlg3State : Alg3State where
  streamLen := 0
  qOpt := none
  pBelow := 0
  tree := .leaf

/-- Working space (in words) of the B-tree: `1` word per stored key plus `BucketData.spaceWords`
per stored bucket summary. -/
def btreeWorkingSpaceWords (tr : BTree ℤ BucketData) : ℕ :=
  (tr.toList.map (fun kv => kv.2.spaceWords + 1)).sum

/-- Total working space (in words) of Algorithm 3's Pass-1 state together with the `m` machine
sharing-ratio profiles (`ñ + m` words for intervals + `3` scalars + B-tree words). -/
def alg3WorkingSpace {m : ℕ} (cfg : MachineConfig m) (st : Alg3State) : ℕ :=
  cfg.totalIntervals + m + 3 + btreeWorkingSpaceWords st.tree

/-- Timed per-job update of Algorithm 3 (`main.tex:509-546`) with dynamic first-job initialization
`qOpt = none → some (ceilLog2 pj - γ₀ - 1)` and `m = 1` short-circuit. -/
noncomputable def alg3StepT (m N₀ γ₀ : ℕ) (st : Alg3State) (pj : ℝ) : TimeM ℕ Alg3State :=
  if m = 1 then
    ⟨{ streamLen := st.streamLen + 1
       qOpt := none
       pBelow := st.pBelow + pj
       tree := .leaf }, 3⟩
  else
    let e := ceilLog2 pj
    match st.qOpt with
    | none => do
      let q' := e - (γ₀ : ℤ) - 1
      let b := BucketData.empty.addJob N₀ st.streamLen pj
      let tr' ← btreeInsertT e b st.tree
      ⟨{ streamLen := st.streamLen + 1
         qOpt := some q'
         pBelow := st.pBelow
         tree := tr' }, 3⟩
    | some q =>
      if pj ≤ (2 : ℝ) ^ q then
        ⟨{ streamLen := st.streamLen + 1
           qOpt := some q
           pBelow := st.pBelow + pj
           tree := st.tree }, 3⟩
      else if pj ≤ (2 : ℝ) ^ (q + (γ₀ : ℤ) + 1) then do
        let ob ← btreeLookupT e st.tree
        let b' := (ob.getD BucketData.empty).addJob N₀ st.streamLen pj
        let tr' ← btreeInsertT e b' st.tree
        ⟨{ streamLen := st.streamLen + 1
           qOpt := some q
           pBelow := st.pBelow
           tree := tr' }, 3⟩
      else do
        let q' := e - (γ₀ : ℤ) - 1
        let (tr1, pB1) ← evictLeT q' st.tree.size st.tree st.pBelow
        let b := BucketData.empty.addJob N₀ st.streamLen pj
        let tr' ← btreeInsertT e b tr1
        ⟨{ streamLen := st.streamLen + 1
           qOpt := some q'
           pBelow := pB1
           tree := tr' }, 3⟩

/-- Full timed Pass-1 run of Algorithm 3 over a stream `s : List ℝ`, accumulating total update
time in `TimeM ℕ`. -/
noncomputable def alg3Pass1RunT (m N₀ γ₀ : ℕ) (st : Alg3State) : List ℝ → TimeM ℕ Alg3State
  | [] => ⟨st, 0⟩
  | pj :: rest => do
    let st' ← alg3StepT m N₀ γ₀ st pj
    alg3Pass1RunT m N₀ γ₀ st' rest

/-- `alg3Pass1RunT` computes the exact same final state as `List.foldl`. -/
theorem alg3Pass1RunT_ret (m N₀ γ₀ : ℕ) (s : List ℝ) (st : Alg3State) :
    (alg3Pass1RunT m N₀ γ₀ st s).ret =
      s.foldl (fun u pj => (alg3StepT m N₀ γ₀ u pj).ret) st := by
  induction s generalizing st with
  | nil => rfl
  | cons pj rest ih =>
    simp only [alg3Pass1RunT, TimeM.ret_bind, List.foldl_cons]
    exact ih _

/-! ### Unconditional shape, space, and time invariants (every prefix `pref : List ℝ`) -/

/-- Unconditional B-tree shape, key-window, and bucket-size invariant holding after every stream
prefix `pref : List ℝ` (without positivity assumptions). -/
def Alg3ShapeInv (m N₀ γ₀ : ℕ) (st : Alg3State) : Prop :=
  st.tree.IsWF 2 ∧
  (m = 1 → st.tree = .leaf ∧ st.qOpt = none) ∧
  (st.qOpt = none → st.tree = .leaf) ∧
  (∀ q, st.qOpt = some q → ∀ kv ∈ st.tree.toList, q < kv.1 ∧ kv.1 ≤ q + (γ₀ : ℤ) + 1) ∧
  (∀ kv ∈ st.tree.toList, kv.2.jobsRev.length ≤ N₀ ∧ kv.2.jobsRev.length ≤ kv.2.count)

private theorem alg3ShapeInv_size_le {m N₀ γ₀ : ℕ} {st : Alg3State}
    (hinv : Alg3ShapeInv m N₀ γ₀ st) :
    st.tree.size ≤ γ₀ + 1 := by
  rcases hinv with ⟨hwf, _, hnone, hsome, _⟩
  cases hq : st.qOpt with
  | none =>
    rw [hnone hq]
    simp
  | some q =>
    exact btree_size_le_of_bounds hwf (hsome q hq)

private theorem alg3ShapeInv_init (m N₀ γ₀ : ℕ) : Alg3ShapeInv m N₀ γ₀ initAlg3State :=
  ⟨isWF_leaf_two, fun _ => ⟨rfl, rfl⟩, fun _ => rfl,
    fun _ h => by simp [initAlg3State] at h, fun _ h => by simp [initAlg3State] at h⟩

private theorem alg3ShapeInv_step_and_time {m N₀ γ₀ : ℕ} {st : Alg3State}
    (hinv : Alg3ShapeInv m N₀ γ₀ st) (pj : ℝ) :
    let res := alg3StepT m N₀ γ₀ st pj
    let st' := res.ret
    let C := btreeOpCost (γ₀ + 1)
    Alg3ShapeInv m N₀ γ₀ st' ∧
    res.time + C * st'.tree.size ≤ C * st.tree.size + 3 * C + 3 ∧
    res.time ≤ (γ₀ + 3) * C + 3 := by
  have hsz := alg3ShapeInv_size_le hinv
  rcases hinv with ⟨hwf, hm1_inv, hnone, hsome, hlen⟩
  set C := btreeOpCost (γ₀ + 1)
  have hC_ge : 9 ≤ C := by dsimp only [C, btreeOpCost]; omega
  by_cases hm1 : m = 1
  · rcases hm1_inv hm1 with ⟨htr_leaf, _⟩
    have hret : (alg3StepT m N₀ γ₀ st pj).ret =
        { streamLen := st.streamLen + 1, qOpt := none, pBelow := st.pBelow + pj,
          tree := .leaf } := by
      simp [alg3StepT, hm1]
    have htime : (alg3StepT m N₀ γ₀ st pj).time = 3 := by
      simp [alg3StepT, hm1]
    refine ⟨?_, ?_, ?_⟩
    · rw [hret]
      exact ⟨isWF_leaf_two, fun _ => ⟨rfl, rfl⟩, fun _ => rfl,
        fun _ h => by simp at h, fun _ h => by simp at h⟩
    · rw [hret, htime, htr_leaf]
      simp
    · rw [htime]; nlinarith
  · cases hq : st.qOpt with
    | none =>
      have hleaf : st.tree = .leaf := hnone hq
      set e := ceilLog2 pj
      set q' := e - (γ₀ : ℤ) - 1
      set b := BucketData.empty.addJob N₀ st.streamLen pj
      set tr' := BTree.insert 2 e b st.tree
      have hret : (alg3StepT m N₀ γ₀ st pj).ret =
          { streamLen := st.streamLen + 1, qOpt := some q', pBelow := st.pBelow, tree := tr' } := by
        simp [alg3StepT, hm1, hq, btreeInsertT_ret, e, q', b, tr']
      have htime : (alg3StepT m N₀ γ₀ st pj).time = (btreeInsertT e b st.tree).time + 3 := by
        simp [alg3StepT, hm1, hq, e, b]
      have hwf' : tr'.IsWF 2 := hwf.insert e b
      have htl' : tr'.toList = [(e, b)] := by
        rw [BTree.toList_insert hwf e b, hleaf]
        rfl
      have hsz' : tr'.size = 1 := by rw [← BTree.length_toList, htl']; rfl
      have hsz0 : st.tree.size = 0 := by rw [hleaf]; rfl
      have hb_len : b.jobsRev.length ≤ N₀ ∧ b.jobsRev.length ≤ b.count :=
        BucketData.jobsRev_length_addJob_le N₀ BucketData.empty st.streamLen pj
          (by rw [BucketData.empty_eq]; simp)
      have hins_t := btreeInsertT_time_le hwf hsz e b
      have hins_C : (btreeInsertT e b st.tree).time ≤ C := by dsimp only [C, btreeOpCost]; omega
      refine ⟨?_, ?_, ?_⟩
      · rw [hret]
        refine ⟨hwf', fun h => absurd h hm1, fun h => by simp at h, fun q0 hq0 kv hkv => ?_,
          fun kv hkv => ?_⟩
        · injection hq0 with hqeq; subst hqeq
          rw [htl', List.mem_singleton] at hkv
          rcases hkv with rfl
          dsimp only [q']; omega
        · rw [htl', List.mem_singleton] at hkv
          rcases hkv with rfl
          exact hb_len
      · rw [hret, htime]; dsimp only
        rw [hsz', hsz0, Nat.mul_zero, Nat.mul_one, zero_add]
        omega
      · rw [htime]
        have : 1 ≤ γ₀ + 3 := by omega
        nlinarith
    | some q =>
      by_cases hle1 : pj ≤ (2 : ℝ) ^ q
      · have hret : (alg3StepT m N₀ γ₀ st pj).ret =
            { streamLen := st.streamLen + 1, qOpt := some q, pBelow := st.pBelow + pj,
              tree := st.tree } := by
          simp [alg3StepT, hm1, hq, hle1]
        have htime : (alg3StepT m N₀ γ₀ st pj).time = 3 := by
          simp [alg3StepT, hm1, hq, hle1]
        refine ⟨?_, ?_, ?_⟩
        · rw [hret]
          refine ⟨hwf, fun h => absurd h hm1, fun h => by simp at h, fun q0 hq0 kv hkv => ?_, hlen⟩
          injection hq0 with hqeq; subst hqeq
          exact hsome q hq kv hkv
        · rw [hret, htime]; dsimp only; omega
        · rw [htime]; nlinarith
      · have hpj_pos : 0 < pj := lt_trans (zpow_pos (by norm_num) q) (lt_of_not_ge hle1)
        by_cases hle2 : pj ≤ (2 : ℝ) ^ (q + (γ₀ : ℤ) + 1)
        · set e := ceilLog2 pj
          set ob := BTree.lookup e st.tree
          set b' := (ob.getD BucketData.empty).addJob N₀ st.streamLen pj
          set tr' := BTree.insert 2 e b' st.tree
          have hret : (alg3StepT m N₀ γ₀ st pj).ret =
              { streamLen := st.streamLen + 1, qOpt := some q, pBelow := st.pBelow,
                tree := tr' } := by
            simp [alg3StepT, hm1, hq, hle1, hle2, btreeLookupT_ret, btreeInsertT_ret, e, ob, b',
              tr']
          have htime : (alg3StepT m N₀ γ₀ st pj).time =
              (btreeLookupT e st.tree).time + ((btreeInsertT e b' st.tree).time + 3) := by
            simp [alg3StepT, hm1, hq, hle1, hle2, btreeLookupT_ret, e, ob, b']
          have he_gt : q < e := by
            by_contra hnot; push Not at hnot
            exact hle1 ((le_zpow_iff_ceilLog2_le hpj_pos q).2 hnot)
          have he_le : e ≤ q + (γ₀ : ℤ) + 1 := (le_zpow_iff_ceilLog2_le hpj_pos _).1 hle2
          have hwf' : tr'.IsWF 2 := hwf.insert e b'
          have hb'_len : b'.jobsRev.length ≤ N₀ ∧ b'.jobsRev.length ≤ b'.count := by
            apply BucketData.jobsRev_length_addJob_le
            cases hob : ob with
            | none => rw [Option.getD_none, BucketData.empty_eq]; simp
            | some b0 =>
              rw [Option.getD_some]
              have hlk : List.lookup e st.tree.toList = some b0 := by
                rw [← BTree.lookup_eq hwf e]; exact hob
              exact (hlen (e, b0) (List.mem_of_lookup_eq_some hlk)).2
          have hsz'_le : tr'.size ≤ st.tree.size + 1 := by
            rw [BTree.size_insert hwf e b']
            split_ifs <;> omega
          have hlk_C : (btreeLookupT e st.tree).time ≤ C := by
            have := btreeLookupT_time_le hwf hsz e; dsimp only [C, btreeOpCost]; omega
          have hins_C : (btreeInsertT e b' st.tree).time ≤ C := by
            have := btreeInsertT_time_le hwf hsz e b'; dsimp only [C, btreeOpCost]; omega
          refine ⟨?_, ?_, ?_⟩
          · rw [hret]
            refine ⟨hwf', fun h => absurd h hm1, fun h => by simp at h,
              fun q0 hq0 kv hkv => ?_, fun kv hkv => ?_⟩
            · injection hq0 with hqeq; subst hqeq
              rw [BTree.toList_insert hwf e b'] at hkv
              rcases Cslib.SortedAssoc.eq_or_mem_of_mem_insert hkv with rfl | hmem
              · exact ⟨he_gt, he_le⟩
              · exact hsome q hq kv hmem
            · rw [BTree.toList_insert hwf e b'] at hkv
              rcases Cslib.SortedAssoc.eq_or_mem_of_mem_insert hkv with rfl | hmem
              · exact hb'_len
              · exact hlen kv hmem
          · rw [hret, htime]; dsimp only
            have hmul : C * tr'.size ≤ C * st.tree.size + C := by
              have := Nat.mul_le_mul_left C hsz'_le
              rw [Nat.mul_add, Nat.mul_one] at this
              exact this
            omega
          · rw [htime]
            have : 2 ≤ γ₀ + 3 := by omega
            nlinarith
        · set e := ceilLog2 pj
          set q' := e - (γ₀ : ℤ) - 1
          set ev := evictLeT q' st.tree.size st.tree st.pBelow
          set tr1 := ev.ret.1
          set pB1 := ev.ret.2
          set b := BucketData.empty.addJob N₀ st.streamLen pj
          set tr' := BTree.insert 2 e b tr1
          have hret : (alg3StepT m N₀ γ₀ st pj).ret =
              { streamLen := st.streamLen + 1, qOpt := some q', pBelow := pB1, tree := tr' } := by
            simp [alg3StepT, hm1, hq, hle1, hle2, btreeInsertT_ret, e, q', ev, tr1, pB1, b, tr']
          have htime : (alg3StepT m N₀ γ₀ st pj).time =
              ev.time + ((btreeInsertT e b tr1).time + 3) := by
            simp [alg3StepT, hm1, hq, hle1, hle2, e, q', ev, tr1, b]
          have he_gt : q + (γ₀ : ℤ) + 1 < e := by
            by_contra hnot; push Not at hnot
            exact hle2 ((le_zpow_iff_ceilLog2_le hpj_pos _).2 hnot)
          have hev_spec := evictLeT_spec q' (γ₀ + 1) st.tree.size st.tree st.pBelow hwf le_rfl hsz
          rcases hev_spec with ⟨hwf1, hlist1, _, hsz1_le, hev_time⟩
          have hwf1' : tr1.IsWF 2 := hwf1
          have hsz1_le' : tr1.size ≤ st.tree.size := hsz1_le
          have hev_time' : ev.time ≤ (st.tree.size - tr1.size + 1) * C := hev_time
          have hsz1_M : tr1.size ≤ γ₀ + 1 := hsz1_le'.trans hsz
          have hwf' : tr'.IsWF 2 := hwf1'.insert e b
          have hb_len : b.jobsRev.length ≤ N₀ ∧ b.jobsRev.length ≤ b.count :=
            BucketData.jobsRev_length_addJob_le N₀ BucketData.empty st.streamLen pj
              (by rw [BucketData.empty_eq]; simp)
          have hsz'_le : tr'.size ≤ tr1.size + 1 := by
            rw [BTree.size_insert hwf1' e b]
            split_ifs <;> omega
          have hins_C : (btreeInsertT e b tr1).time ≤ C := by
            have := btreeInsertT_time_le hwf1' hsz1_M e b; dsimp only [C, btreeOpCost]; omega
          refine ⟨?_, ?_, ?_⟩
          · rw [hret]
            refine ⟨hwf', fun h => absurd h hm1, fun h => by simp at h,
              fun q0 hq0 kv hkv => ?_, fun kv hkv => ?_⟩
            · injection hq0 with hqeq; subst hqeq
              rw [BTree.toList_insert hwf1 e b] at hkv
              rcases Cslib.SortedAssoc.eq_or_mem_of_mem_insert hkv with rfl | hmem
              · dsimp only [q']; omega
              · rw [hlist1, List.mem_filter] at hmem
                have hgt_q' : q' < kv.1 := of_decide_eq_true hmem.2
                have hle_old := (hsome q hq kv hmem.1).2
                dsimp only [q']; omega
            · rw [BTree.toList_insert hwf1 e b] at hkv
              rcases Cslib.SortedAssoc.eq_or_mem_of_mem_insert hkv with rfl | hmem
              · exact hb_len
              · rw [hlist1, List.mem_filter] at hmem
                exact hlen kv hmem.1
          · rw [hret, htime]; dsimp only
            have hmul1 : C * tr'.size ≤ C * tr1.size + C := by
              have := Nat.mul_le_mul_left C hsz'_le
              rw [Nat.mul_add, Nat.mul_one] at this
              exact this
            have hmul2 : (st.tree.size - tr1.size + 1) * C + C * tr1.size =
                C * st.tree.size + C := by
              rw [Nat.add_mul, one_mul, Nat.mul_comm (st.tree.size - tr1.size) C]
              have hsub : C * (st.tree.size - tr1.size) + C * tr1.size = C * st.tree.size := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hsz1_le']
              omega
            omega
          · rw [htime]
            have hdiff : st.tree.size - tr1.size + 1 ≤ γ₀ + 2 := by omega
            have hev_le : ev.time ≤ (γ₀ + 2) * C :=
              hev_time'.trans (Nat.mul_le_mul_right C hdiff)
            have hadd : (γ₀ + 2) * C + C = (γ₀ + 3) * C := by ring
            omega

/-- Unconditional shape invariant holds after folding `alg3StepT` over any prefix `pref`. -/
theorem alg3ShapeInv_foldl (m N₀ γ₀ : ℕ) (pref : List ℝ) :
    Alg3ShapeInv m N₀ γ₀ (pref.foldl (fun u pj => (alg3StepT m N₀ γ₀ u pj).ret) initAlg3State) := by
  refine List.reverseRecOn pref (alg3ShapeInv_init m N₀ γ₀) ?_
  intro l a ih
  rw [List.foldl_concat]
  exact (alg3ShapeInv_step_and_time ih a).1

/-- Worst-case per-job update time of `alg3StepT` from any reachable Pass-1 state:
at most `(γ₀ + 3) * (6 * Nat.log 2 (γ₀ + 3) + 9) + 3`, which is `O(1)` when `m, m₁, e₀, ε` are
constant. -/
theorem alg3StepT_time_le_worst (m N₀ γ₀ : ℕ) (pref : List ℝ) (pj : ℝ) :
    (alg3StepT m N₀ γ₀
      (pref.foldl (fun u x => (alg3StepT m N₀ γ₀ u x).ret) initAlg3State) pj).time ≤
      (γ₀ + 3) * (6 * Nat.log 2 (γ₀ + 3) + 9) + 3 :=
  (alg3ShapeInv_step_and_time (alg3ShapeInv_foldl m N₀ γ₀ pref) pj).2.2

/-- Exact potential-method amortized Pass-1 time bound: over any stream `s : List ℝ`, total time
spent by `alg3Pass1RunT` is at most `s.length * (18 * Nat.log 2 (γ₀ + 3) + 30)`, i.e.,
`O(log log (2m / (ε e₀)))` amortized time per job. -/
theorem alg3Pass1RunT_time_le_amortized (m N₀ γ₀ : ℕ) (s : List ℝ) :
    (alg3Pass1RunT m N₀ γ₀ initAlg3State s).time ≤
      s.length * (18 * Nat.log 2 (γ₀ + 3) + 30) := by
  set C := btreeOpCost (γ₀ + 1)
  have hpot : ∀ (l : List ℝ) (st : Alg3State), Alg3ShapeInv m N₀ γ₀ st →
      (alg3Pass1RunT m N₀ γ₀ st l).time + C * (alg3Pass1RunT m N₀ γ₀ st l).ret.tree.size ≤
        C * st.tree.size + l.length * (3 * C + 3) := by
    intro l
    induction l with
    | nil =>
      intro st _
      simp [alg3Pass1RunT]
    | cons pj rest ih =>
      intro st hinv
      have hst := alg3ShapeInv_step_and_time hinv pj
      have hst_p : (alg3StepT m N₀ γ₀ st pj).time +
          C * (alg3StepT m N₀ γ₀ st pj).ret.tree.size ≤ C * st.tree.size + 3 * C + 3 := hst.2.1
      have hrest := ih (alg3StepT m N₀ γ₀ st pj).ret hst.1
      simp only [alg3Pass1RunT, TimeM.time_bind, TimeM.ret_bind, List.length_cons]
      have hmul : (rest.length + 1) * (3 * C + 3) = rest.length * (3 * C + 3) + (3 * C + 3) := by
        ring
      omega
  have h0 := hpot s initAlg3State (alg3ShapeInv_init m N₀ γ₀)
  have hinit_sz : initAlg3State.tree.size = 0 := rfl
  have hC_eq : 3 * C + 3 = 18 * Nat.log 2 (γ₀ + 3) + 30 := by
    dsimp only [C, btreeOpCost]; ring
  rw [hinit_sz, Nat.mul_zero, zero_add, hC_eq] at h0
  omega

/-- Space algebra bound for Algorithm 3:
`ñ + 3m + 4 + (γ₀ + 1) * (4 + 2 N₀) ≤ ñ + 100 * (m² / (ε e₀ m₁)) * log₂(2m / (ε e₀))`. -/
theorem alg3_space_words_bound {m : ℕ} (cfg : MachineConfig m) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ((cfg.totalIntervals + 3 * m + 4 +
        (gammaZero m cfg.m₁ cfg.e₀ ε + 1) * (4 + 2 * nZero m cfg.m₁ cfg.e₀ ε) : ℕ) : ℝ) ≤
      (cfg.totalIntervals : ℝ) +
        100 * ((m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
          Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀))) := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast cfg.m_pos
  have hm₁_ge1 : (1 : ℝ) ≤ (cfg.m₁ : ℝ) := by exact_mod_cast cfg.m₁_pos
  have hm₁_le : (cfg.m₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast cfg.m₁_le
  have he₀ : 0 < cfg.e₀ := cfg.e₀_pos
  have hεe : ε * cfg.e₀ ≤ 1 := by nlinarith [cfg.e₀_le_one]
  set R : ℝ := (m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ))
  set L : ℝ := Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀))
  have hm_le_R : (m : ℝ) ≤ R := by
    rw [le_div_iff₀ (by positivity)]
    have : ε * cfg.e₀ * (cfg.m₁ : ℝ) ≤ (m : ℝ) := by nlinarith
    nlinarith
  have h1_le_L : (1 : ℝ) ≤ L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one,
      le_div_iff₀ (by positivity)]; nlinarith
  have hN0_le : (nZero m cfg.m₁ cfg.e₀ ε : ℝ) ≤ 9 * R := by
    have := nZero_le cfg.m₁_pos cfg.m₁_le cfg.e₀_pos cfg.e₀_le_one hε hε1
    rwa [← mul_div_assoc]
  have hG_le : ((gammaZero m cfg.m₁ cfg.e₀ ε : ℝ) + 1) ≤ 4 * L := by
    have h1 := gammaZero_add_one_le cfg.m₁_pos cfg.m₁_le cfg.e₀_pos cfg.e₀_le_one hε hε1
    have harg : 2 * (m : ℝ) / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) ≤ 2 * (m : ℝ) / (ε * cfg.e₀) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left hm₁_ge1
        (show (0 : ℝ) ≤ 2 * (m : ℝ) * (ε * cfg.e₀) by positivity)
      linarith
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) harg
    linarith
  have hprod := mul_le_mul hG_le (show (4 + 2 * (nZero m cfg.m₁ cfg.e₀ ε : ℝ)) ≤ 22 * R by
    nlinarith) (by positivity) (by positivity)
  push_cast
  nlinarith

/-- Working space bound of Algorithm 3 at EVERY stream prefix `pref : List ℝ`:
`alg3WorkingSpace cfg st ≤ ñ + 100 * (m² / (ε e₀ m₁)) * log₂(2m / (ε e₀))`. -/
theorem alg3WorkingSpace_le {m : ℕ} (cfg : MachineConfig m) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (pref : List ℝ) :
    let N₀ := nZero m cfg.m₁ cfg.e₀ ε
    let γ₀ := gammaZero m cfg.m₁ cfg.e₀ ε
    (alg3WorkingSpace cfg
      (pref.foldl (fun u pj => (alg3StepT m N₀ γ₀ u pj).ret) initAlg3State) : ℝ) ≤
      (cfg.totalIntervals : ℝ) +
        100 * ((m : ℝ) ^ 2 / (ε * cfg.e₀ * (cfg.m₁ : ℝ)) *
          Real.logb 2 (2 * (m : ℝ) / (ε * cfg.e₀))) := by
  intro N₀ γ₀
  set st := pref.foldl (fun u pj => (alg3StepT m N₀ γ₀ u pj).ret) initAlg3State
  have hinv := alg3ShapeInv_foldl m N₀ γ₀ pref
  have hsz := alg3ShapeInv_size_le hinv
  have hlen := hinv.2.2.2.2
  have hsum_le : ∀ (l : List (ℤ × BucketData)), (∀ kv ∈ l, kv.2.jobsRev.length ≤ N₀) →
      (l.map (fun kv => kv.2.spaceWords + 1)).sum ≤ l.length * (4 + 2 * N₀) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 : a.2.spaceWords + 1 ≤ 4 + 2 * N₀ := by
        rw [BucketData.spaceWords_eq]
        have := hl a (by simp)
        omega
      have h2 := ih (fun x hx => hl x (by simp [hx]))
      nlinarith
  have htree_sp : btreeWorkingSpaceWords st.tree ≤ (γ₀ + 1) * (4 + 2 * N₀) := by
    dsimp only [btreeWorkingSpaceWords]
    have h1 := hsum_le st.tree.toList (fun kv hkv => (hlen kv hkv).1)
    rw [BTree.length_toList] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hsz)
  have hnat : alg3WorkingSpace cfg st ≤
      cfg.totalIntervals + 3 * m + 4 + (γ₀ + 1) * (4 + 2 * N₀) := by
    dsimp only [alg3WorkingSpace]
    omega
  exact (by exact_mod_cast hnat : (alg3WorkingSpace cfg st : ℝ) ≤ _).trans
    (alg3_space_words_bound cfg hε hε1)

/-! ### Exact data invariant on positive job streams and post-processing equivalence -/

/-- Exact data invariant relating `Alg3State` to a positive job stream `s : List ℝ`. -/
def Alg3DataInv (m N₀ γ₀ : ℕ) (s : List ℝ) (st : Alg3State) : Prop :=
  st.streamLen = s.length ∧
  st.tree.IsWF 2 ∧
  st.pBelow + (st.tree.toList.map (fun kv => kv.2.totalTime)).sum = s.sum ∧
  (m = 1 → st.tree = .leaf ∧ st.qOpt = none ∧ st.pBelow = s.sum) ∧
  (m ≠ 1 → s = [] → st.tree = .leaf ∧ st.qOpt = none) ∧
  (m ≠ 1 → s ≠ [] →
    let q := ceilLog2 (s.foldr max 0) - (γ₀ : ℤ) - 1
    st.qOpt = some q ∧
    (∀ kv ∈ st.tree.toList, q < kv.1 ∧ kv.1 ≤ q + (γ₀ : ℤ) + 1) ∧
    ∀ e : ℤ, q < e → e ≤ q + (γ₀ : ℤ) + 1 →
      let bJobs := (s.zipIdx 0).filter fun x => ceilLog2 x.1 == e
      let bkt := (BTree.lookup e st.tree).getD BucketData.empty
      bkt.count = bJobs.length ∧
      bkt.totalTime = (bJobs.map Prod.fst).sum ∧
      bkt.jobsRev = if bkt.count < N₀ then (bJobs.map Prod.swap).reverse else [])

private theorem foldr_max_pos_of_ne_nil {s : List ℝ} (hne : s ≠ []) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.foldr max 0 := by
  cases s with
  | nil => exact absurd rfl hne
  | cons a tl =>
    simp only [List.foldr_cons]
    exact lt_of_lt_of_le (hpos a (by simp)) (le_max_left _ _)

private theorem le_foldr_max {s : List ℝ} {x : ℝ} (hx : x ∈ s) : x ≤ s.foldr max 0 := by
  induction s with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | htl
    · exact le_max_left _ _
    · exact (ih htl).trans (le_max_right _ _)

private theorem alg3DataInv_init (m N₀ γ₀ : ℕ) : Alg3DataInv m N₀ γ₀ [] initAlg3State :=
  ⟨rfl, isWF_leaf_two, by simp [initAlg3State], fun _ => ⟨rfl, rfl, rfl⟩,
    fun _ _ => ⟨rfl, rfl⟩, fun _ h => absurd rfl h⟩

private theorem alg3DataInv_step {m N₀ γ₀ : ℕ} {s : List ℝ} {st : Alg3State}
    (hpos : ∀ x ∈ s, 0 < x) (hinv : Alg3DataInv m N₀ γ₀ s st) {pj : ℝ} (hpj : 0 < pj) :
    Alg3DataInv m N₀ γ₀ (s ++ [pj]) (alg3StepT m N₀ γ₀ st pj).ret := by
  rcases hinv with ⟨hlen, hwf, hsum, hm1_inv, hnil_inv, hne_inv⟩
  have hzip : (s ++ [pj]).zipIdx 0 = s.zipIdx 0 ++ [(pj, s.length)] := by
    simpa using zipIdx_append_singleton_aux s pj 0
  by_cases hm1 : m = 1
  · rcases hm1_inv hm1 with ⟨htr, _, hpB⟩
    have hret : (alg3StepT m N₀ γ₀ st pj).ret =
        { streamLen := st.streamLen + 1, qOpt := none, pBelow := st.pBelow + pj,
          tree := .leaf } := by
      simp [alg3StepT, hm1]
    rw [hret]
    refine ⟨by simp [hlen], isWF_leaf_two, by simp [hpB],
      fun _ => ⟨rfl, rfl, by simp [hpB]⟩, fun h _ => absurd hm1 h, fun h _ => absurd hm1 h⟩
  · by_cases hs : s = []
    · subst hs
      rcases hnil_inv hm1 rfl with ⟨htr, hqnone⟩
      set e := ceilLog2 pj
      set q' := e - (γ₀ : ℤ) - 1
      set b := BucketData.empty.addJob N₀ st.streamLen pj
      set tr' := BTree.insert 2 e b st.tree
      have hret : (alg3StepT m N₀ γ₀ st pj).ret =
          { streamLen := st.streamLen + 1, qOpt := some q', pBelow := st.pBelow, tree := tr' } := by
        simp [alg3StepT, hm1, hqnone, btreeInsertT_ret, e, q', b, tr']
      have hwf' : tr'.IsWF 2 := hwf.insert e b
      have htl' : tr'.toList = [(e, b)] := by
        rw [BTree.toList_insert hwf e b, htr]; rfl
      have hpB0 : st.pBelow = 0 := by
        rw [htr] at hsum; simpa using hsum
      have hmax1 : ([pj].foldr max 0) = pj := by
        simp [max_eq_left (le_of_lt hpj)]
      rw [hret]
      refine ⟨by simp [hlen], hwf', ?_, fun h => absurd h hm1,
        fun _ h => by simp at h, fun _ _ => ?_⟩
      · simp only [htl', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          hpB0, zero_add, List.nil_append]
        dsimp only [b]
        rw [BucketData.addJob_eq, BucketData.empty_eq]
        simp
      · simp only [List.nil_append, hmax1]
        refine ⟨rfl, fun kv hkv => ?_, fun e' he'_lo he'_hi => ?_⟩
        · rw [htl', List.mem_singleton] at hkv
          rcases hkv with rfl
          dsimp only [q']; omega
        · have hlk : BTree.lookup e' tr' = if e' = e then some b else none := by
            rw [BTree.lookup_insert hwf e e' b, htr, BTree.lookup_leaf]
          by_cases hee' : e' = e
          · subst hee'
            have hbeq : (ceilLog2 pj == e) = true := beq_self_eq_true e
            simp only [hlk, ↓reduceIte, Option.getD_some, List.zipIdx_cons, List.zipIdx_nil,
              List.filter_cons, List.filter_nil, hbeq]
            simp [b, BucketData.addJob_eq, BucketData.empty_eq, hlen]
          · have hne_beq : (ceilLog2 pj == e') = false := beq_eq_false_iff_ne.2 (Ne.symm hee')
            simp only [hlk, hee', ↓reduceIte, Option.getD_none, List.zipIdx_cons, List.zipIdx_nil,
              List.filter_cons, List.filter_nil, hne_beq, BucketData.empty_eq]
            simp
    · have hsne : s ≠ [] := hs
      rcases hne_inv hm1 hsne with ⟨hq_eq, hkeys, hbkts⟩
      set M_old := s.foldr max 0
      set q := ceilLog2 M_old - (γ₀ : ℤ) - 1
      have hM_pos : 0 < M_old := foldr_max_pos_of_ne_nil hsne hpos
      have hM_new : (s ++ [pj]).foldr max 0 = max M_old pj := foldr_max_append_aux s pj
      have hceil_max : ceilLog2 (max M_old pj) = max (ceilLog2 M_old) (ceilLog2 pj) :=
        ceilLog2_max_eq hM_pos hpj
      have hq_plus : q + (γ₀ : ℤ) + 1 = ceilLog2 M_old := by dsimp only [q]; omega
      set e := ceilLog2 pj
      by_cases hle1 : pj ≤ (2 : ℝ) ^ q
      · have he_le_q : e ≤ q := (le_zpow_iff_ceilLog2_le hpj q).1 hle1
        have hq_new : ceilLog2 ((s ++ [pj]).foldr max 0) - (γ₀ : ℤ) - 1 = q := by
          rw [hM_new, hceil_max, max_eq_left (by omega)]
        have hret : (alg3StepT m N₀ γ₀ st pj).ret =
            { streamLen := st.streamLen + 1, qOpt := some q, pBelow := st.pBelow + pj,
              tree := st.tree } := by
          simp [alg3StepT, hm1, hq_eq, hle1]
        rw [hret]
        refine ⟨by simp [hlen], hwf, by simp only [List.sum_append, List.sum_singleton]; linarith,
          fun h => absurd h hm1, fun _ h => by simp at h, fun _ _ => ?_⟩
        rw [hq_new]
        refine ⟨rfl, hkeys, fun e' he'_lo he'_hi => ?_⟩
        have hne_e : (e == e') = false := beq_eq_false_iff_ne.2 (by omega)
        have hfilt : ((s ++ [pj]).zipIdx 0).filter (fun x => ceilLog2 x.1 == e') =
            (s.zipIdx 0).filter (fun x => ceilLog2 x.1 == e') := by
          rw [hzip, List.filter_append]
          simp [hne_e, e]
        simpa only [hfilt] using hbkts e' he'_lo he'_hi
      · by_cases hle2 : pj ≤ (2 : ℝ) ^ (q + (γ₀ : ℤ) + 1)
        · have he_lo : q < e := by
            by_contra hnot; push Not at hnot
            exact hle1 ((le_zpow_iff_ceilLog2_le hpj q).2 hnot)
          have he_hi : e ≤ q + (γ₀ : ℤ) + 1 := (le_zpow_iff_ceilLog2_le hpj _).1 hle2
          have hq_new : ceilLog2 ((s ++ [pj]).foldr max 0) - (γ₀ : ℤ) - 1 = q := by
            rw [hM_new, hceil_max, max_eq_left (by omega)]
          set ob := BTree.lookup e st.tree
          set b0 := ob.getD BucketData.empty
          set b' := b0.addJob N₀ st.streamLen pj
          set tr' := BTree.insert 2 e b' st.tree
          have hret : (alg3StepT m N₀ γ₀ st pj).ret =
              { streamLen := st.streamLen + 1, qOpt := some q, pBelow := st.pBelow,
                tree := tr' } := by
            simp [alg3StepT, hm1, hq_eq, hle1, hle2, btreeLookupT_ret, btreeInsertT_ret,
              e, ob, b0, b', tr']
          have hwf' : tr'.IsWF 2 := hwf.insert e b'
          have hsum' : st.pBelow + (tr'.toList.map (fun kv => kv.2.totalTime)).sum =
              (s ++ [pj]).sum := by
            rw [BTree.toList_insert hwf e b']
            have hins_s := sortedAssoc_insert_sum BucketData.totalTime e b' st.tree.toList
              hwf.sorted
            have hlk_eq : List.lookup e st.tree.toList = ob := (BTree.lookup_eq hwf e).symm
            cases hob : ob with
            | none =>
              have h1 := hins_s.1 (by rw [hlk_eq, hob])
              have hb't : b'.totalTime = pj := by
                dsimp only [b', b0]; rw [hob, Option.getD_none, BucketData.addJob_eq,
                  BucketData.empty_eq]; simp
              rw [h1, hb't, List.sum_append, List.sum_singleton]
              linarith
            | some bold =>
              have h1 := hins_s.2 bold (by rw [hlk_eq, hob])
              have hb't : b'.totalTime = bold.totalTime + pj := by
                dsimp only [b', b0]; rw [hob, Option.getD_some, BucketData.addJob_eq]
              rw [hb't] at h1
              rw [List.sum_append, List.sum_singleton]
              linarith
          rw [hret]
          refine ⟨by simp [hlen], hwf', hsum', fun h => absurd h hm1,
            fun _ h => by simp at h, fun _ _ => ?_⟩
          rw [hq_new]
          refine ⟨rfl, fun kv hkv => ?_, fun e' he'_lo he'_hi => ?_⟩
          · rw [BTree.toList_insert hwf e b'] at hkv
            rcases Cslib.SortedAssoc.eq_or_mem_of_mem_insert hkv with rfl | hmem
            · exact ⟨he_lo, he_hi⟩
            · exact hkeys kv hmem
          · have hlk' : BTree.lookup e' tr' = if e' = e then some b' else BTree.lookup e' st.tree :=
              BTree.lookup_insert hwf e e' b'
            by_cases hee' : e' = e
            · subst hee'
              rcases hbkts e he_lo he_hi with ⟨hc0, ht0, hrev0⟩
              have hfilt : ((s ++ [pj]).zipIdx 0).filter (fun x => ceilLog2 x.1 == e) =
                  ((s.zipIdx 0).filter (fun x => ceilLog2 x.1 == e)) ++ [(pj, s.length)] := by
                rw [hzip, List.filter_append]
                simp [e]
              rw [hlk', ite_eq_left rfl, Option.getD_some, hfilt]
              simp only [List.length_append, List.length_singleton, List.map_append,
                List.map_singleton, List.sum_append, List.sum_singleton, List.reverse_append,
                List.reverse_singleton, List.singleton_append, Prod.swap_prod_mk]
              have hb'eq : b' = b0.addJob N₀ s.length pj := by dsimp only [b']; rw [hlen]
              rw [hb'eq, BucketData.addJob_eq]
              dsimp only [b0, ob]
              refine ⟨by omega, by linarith, ?_⟩
              by_cases hltN : b0.count + 1 < N₀
              · have hltN0 : b0.count < N₀ := by omega
                rw [ite_eq_left hltN, ite_eq_left hltN, hrev0, ite_eq_left hltN0]
              · rw [ite_eq_right hltN, ite_eq_right hltN]
            · have hne_beq : (e == e') = false := beq_eq_false_iff_ne.2 (Ne.symm hee')
              have hfilt : ((s ++ [pj]).zipIdx 0).filter (fun x => ceilLog2 x.1 == e') =
                  (s.zipIdx 0).filter (fun x => ceilLog2 x.1 == e') := by
                rw [hzip, List.filter_append]
                simp [hne_beq, e]
              rw [hlk', ite_eq_right hee', hfilt]
              exact hbkts e' he'_lo he'_hi
        · -- `pj > 2 ^ (q + γ₀ + 1)`: shift `q` upward and evict keys `≤ q'`
          have he_gt : q + (γ₀ : ℤ) + 1 < e := by
            by_contra hnot; push Not at hnot
            exact hle2 ((le_zpow_iff_ceilLog2_le hpj _).2 hnot)
          set q' := e - (γ₀ : ℤ) - 1
          have hq_lt_q' : q < q' := by dsimp only [q']; omega
          have hq_new : ceilLog2 ((s ++ [pj]).foldr max 0) - (γ₀ : ℤ) - 1 = q' := by
            rw [hM_new, hceil_max, max_eq_right (by omega)]
          set ev := evictLeT q' st.tree.size st.tree st.pBelow
          set tr1 := ev.ret.1
          set pB1 := ev.ret.2
          set b := BucketData.empty.addJob N₀ st.streamLen pj
          set tr' := BTree.insert 2 e b tr1
          have hret : (alg3StepT m N₀ γ₀ st pj).ret =
              { streamLen := st.streamLen + 1, qOpt := some q', pBelow := pB1, tree := tr' } := by
            simp [alg3StepT, hm1, hq_eq, hle1, hle2, btreeInsertT_ret, e, q', ev, tr1, pB1, b, tr']
          have hev := evictLeT_spec q' st.tree.size st.tree.size st.tree st.pBelow hwf le_rfl le_rfl
          rcases hev with ⟨hwf1, hlist1, hpB1_eq, _, _⟩
          have hpB1' : pB1 = st.pBelow +
              ((st.tree.toList.filter (fun kv => decide (kv.1 ≤ q'))).map
                (fun kv => kv.2.totalTime)).sum := hpB1_eq
          have hlist1' : tr1.toList = st.tree.toList.filter (fun kv => decide (q' < kv.1)) := hlist1
          have hwf' : tr'.IsWF 2 := hwf1.insert e b
          have hsum1 : pB1 + (tr1.toList.map (fun kv => kv.2.totalTime)).sum = s.sum := by
            rw [hpB1', hlist1', add_assoc, list_filter_sum_split q' st.tree.toList]
            exact hsum
          have he_not_in_tr1 : BTree.lookup e tr1 = none := by
            rw [BTree.lookup_eq hwf1 e]
            apply List.lookup_eq_none_of_forall_ne
            intro kv hkv
            rw [hlist1', List.mem_filter] at hkv
            have := (hkeys kv hkv.1).2
            omega
          have hsum' : pB1 + (tr'.toList.map (fun kv => kv.2.totalTime)).sum = (s ++ [pj]).sum := by
            rw [BTree.toList_insert hwf1 e b]
            have hins_s := sortedAssoc_insert_sum BucketData.totalTime e b tr1.toList hwf1.sorted
            have h1 := hins_s.1 (by rw [← BTree.lookup_eq hwf1 e]; exact he_not_in_tr1)
            have hbt : b.totalTime = pj := by
              dsimp only [b]; rw [BucketData.addJob_eq, BucketData.empty_eq]; simp
            rw [h1, hbt, List.sum_append, List.sum_singleton]
            linarith
          have hs_ceil_le : ∀ x ∈ s, ceilLog2 x ≤ q + (γ₀ : ℤ) + 1 := fun x hx => by
            rw [hq_plus]
            exact ceilLog2_mono (hpos x hx) (le_foldr_max hx)
          rw [hret]
          refine ⟨by simp [hlen], hwf', hsum', fun h => absurd h hm1,
            fun _ h => by simp at h, fun _ _ => ?_⟩
          rw [hq_new]
          refine ⟨rfl, fun kv hkv => ?_, fun e' he'_lo he'_hi => ?_⟩
          · rw [BTree.toList_insert hwf1 e b] at hkv
            rcases Cslib.SortedAssoc.eq_or_mem_of_mem_insert hkv with rfl | hmem
            · dsimp only [q']; omega
            · rw [hlist1', List.mem_filter] at hmem
              have hgt_q' : q' < kv.1 := of_decide_eq_true hmem.2
              have hle_old := (hkeys kv hmem.1).2
              dsimp only [q']; omega
          · have hlk' : BTree.lookup e' tr' = if e' = e then some b else BTree.lookup e' tr1 :=
              BTree.lookup_insert hwf1 e e' b
            by_cases hee' : e' = e
            · subst hee'
              have hs_empty : (s.zipIdx 0).filter (fun x => ceilLog2 x.1 == e) = [] := by
                rw [List.filter_eq_nil_iff]
                intro x hx
                rcases x with ⟨x1, x2⟩
                have hxmem : x1 ∈ s := by
                  have h := (List.mem_zipIdx hx).2.2; rw [h]; exact List.getElem_mem _
                have := hs_ceil_le x1 hxmem
                simp [show ceilLog2 x1 ≠ e by omega]
              have hfilt : ((s ++ [pj]).zipIdx 0).filter (fun x => ceilLog2 x.1 == e) =
                  [(pj, s.length)] := by
                rw [hzip, List.filter_append, hs_empty, List.nil_append]
                simp [e]
              rw [hlk', ite_eq_left rfl, Option.getD_some, hfilt]
              have hbeq : b = BucketData.empty.addJob N₀ s.length pj := by dsimp only [b]; rw [hlen]
              rw [hbeq]
              simp [BucketData.addJob_eq, BucketData.empty_eq]
            · have hne_beq : (e == e') = false := beq_eq_false_iff_ne.2 (Ne.symm hee')
              have hfilt : ((s ++ [pj]).zipIdx 0).filter (fun x => ceilLog2 x.1 == e') =
                  (s.zipIdx 0).filter (fun x => ceilLog2 x.1 == e') := by
                rw [hzip, List.filter_append]
                simp [hne_beq, e]
              have hlk_tr1 : BTree.lookup e' tr1 = BTree.lookup e' st.tree := by
                rw [BTree.lookup_eq hwf1 e', BTree.lookup_eq hwf e']
                cases hst_lk : List.lookup e' st.tree.toList with
                | none =>
                  apply List.lookup_eq_none_of_forall_ne
                  intro kv hkv
                  rw [hlist1', List.mem_filter] at hkv
                  exact (bne_iff_ne.1 (List.lookup_eq_none_iff.1 hst_lk kv hkv.1)).symm
                | some v0 =>
                  rw [hwf1.sorted.lookup_eq_some_iff, hlist1', List.mem_filter]
                  exact ⟨hwf.sorted.lookup_eq_some_iff.1 hst_lk, decide_eq_true he'_lo⟩
              rw [hlk', ite_eq_right hee', hlk_tr1, hfilt]
              by_cases he'_old : e' ≤ q + (γ₀ : ℤ) + 1
              · exact hbkts e' (lt_trans hq_lt_q' he'_lo) he'_old
              · have hst_none : BTree.lookup e' st.tree = none := by
                  rw [BTree.lookup_eq hwf e']
                  apply List.lookup_eq_none_of_forall_ne
                  intro kv hkv
                  have := (hkeys kv hkv).2
                  omega
                have hs_empty : (s.zipIdx 0).filter (fun x => ceilLog2 x.1 == e') = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro x hx
                  rcases x with ⟨x1, x2⟩
                  have hxmem : x1 ∈ s := by
                    have h := (List.mem_zipIdx hx).2.2; rw [h]; exact List.getElem_mem _
                  have := hs_ceil_le x1 hxmem
                  simp [show ceilLog2 x1 ≠ e' by omega]
                rw [hst_none, Option.getD_none, hs_empty, BucketData.empty_eq]
                simp

/-- `Alg3DataInv` holds after folding `alg3StepT` over any positive job stream `s : List ℝ`. -/
theorem alg3DataInv_foldl (m N₀ γ₀ : ℕ) {s : List ℝ} (hpos : ∀ x ∈ s, 0 < x) :
    Alg3DataInv m N₀ γ₀ s
      (s.foldl (fun u pj => (alg3StepT m N₀ γ₀ u pj).ret) initAlg3State) := by
  induction s using List.reverseRecOn with
  | nil => exact alg3DataInv_init m N₀ γ₀
  | append_singleton l a ih =>
    rw [List.foldl_concat]
    exact alg3DataInv_step (fun x hx => hpos x (List.mem_append_left _ hx))
      (ih (fun x hx => hpos x (List.mem_append_left _ hx))) (hpos a (by simp))

/-! ### Timed post-processing of Algorithm 3 (`main.tex:547-555`) -/

/-- Timed sum of bucket processing times `∑_{k ≥ 0} P_k` (`main.tex:547`). -/
def sumTreeTotalTimeT : List (ℤ × BucketData) → TimeM ℕ ℝ
  | [] => ⟨0, 1⟩
  | (_, b) :: rest => do
    let s ← sumTreeTotalTimeT rest
    ⟨b.totalTime + s, 1⟩

private theorem sumTreeTotalTimeT_spec (l : List (ℤ × BucketData)) :
    (sumTreeTotalTimeT l).ret = (l.map (fun kv => kv.2.totalTime)).sum ∧
    (sumTreeTotalTimeT l).time = l.length + 1 := by
  induction l with
  | nil => simp [sumTreeTotalTimeT]
  | cons a tl ih =>
    rcases a with ⟨k, b⟩
    simp [sumTreeTotalTimeT, ih.1, ih.2]

/-- Timed array materialization from the sorted association list of the B-tree, placing each entry
`(e, b)` at bucket index `(e - q - 1).toNat`. -/
def fillBucketsFromListT (q : ℤ) :
    List (ℤ × BucketData) → Array BucketData → TimeM ℕ (Array BucketData)
  | [], arr => ⟨arr, 1⟩
  | (e, b) :: rest, arr =>
    let idx := (e - q - 1).toNat
    let arr' := if h : idx < arr.size then arr.set idx b h else arr
    do
      let res ← fillBucketsFromListT q rest arr'
      ⟨res, 1⟩

private theorem fillBucketsFromListT_spec (q : ℤ) :
    ∀ (l : List (ℤ × BucketData)) (arr : Array BucketData),
      l.IsSortedAssoc →
      (∀ kv ∈ l, q < kv.1 ∧ kv.1 ≤ q + (arr.size : ℤ)) →
      let res := fillBucketsFromListT q l arr
      res.ret.size = arr.size ∧
      res.time = l.length + 1 ∧
      ∀ (b : ℕ), b < arr.size →
        res.ret.getD b BucketData.empty =
          (List.lookup (q + (b : ℤ) + 1) l).getD (arr.getD b BucketData.empty) := by
  intro l
  induction l with
  | nil =>
    intro arr _ _
    exact ⟨rfl, rfl, fun b _ => rfl⟩
  | cons hd tl ih =>
    intro arr hsorted hbnds
    rcases hd with ⟨e, v⟩
    rw [List.isSortedAssoc_cons_iff] at hsorted
    rcases hsorted with ⟨hlt_tl, htl_s⟩
    have he_b := hbnds (e, v) (by simp)
    set idx := (e - q - 1).toNat
    have hidx_lt : idx < arr.size := by dsimp only [idx]; omega
    set arr' := arr.set idx v hidx_lt
    have harr'_sz : arr'.size = arr.size := Array.size_set hidx_lt
    have htl_b : ∀ kv ∈ tl, q < kv.1 ∧ kv.1 ≤ q + (arr'.size : ℤ) := fun kv hkv => by
      rw [harr'_sz]; exact hbnds kv (by simp [hkv])
    have hstep := ih arr' htl_s htl_b
    have hret_eq : (fillBucketsFromListT q ((e, v) :: tl) arr).ret =
        (fillBucketsFromListT q tl arr').ret := by
      change ((fillBucketsFromListT q tl
        (if h : idx < arr.size then arr.set idx v h else arr)).bind fun res => ⟨res, 1⟩).ret = _
      rw [dite_eq_left hidx_lt]
      rfl
    have htime_eq : (fillBucketsFromListT q ((e, v) :: tl) arr).time =
        (fillBucketsFromListT q tl arr').time + 1 := by
      change ((fillBucketsFromListT q tl
        (if h : idx < arr.size then arr.set idx v h else arr)).bind fun res => ⟨res, 1⟩).time = _
      rw [dite_eq_left hidx_lt]
      rfl
    refine ⟨by rw [hret_eq, hstep.1, harr'_sz], by rw [htime_eq, hstep.2.1]; simp, fun b hb => ?_⟩
    rw [hret_eq, hstep.2.2 b (by omega)]
    by_cases hbe : q + (b : ℤ) + 1 = e
    · have hbi : b = idx := by dsimp only [idx]; omega
      have hnone_tl : List.lookup (q + (b : ℤ) + 1) tl = none := by
        apply List.lookup_eq_none_of_forall_ne
        intro kv hkv
        have := hlt_tl kv hkv
        omega
      rw [hbe, List.lookup_cons_self, Option.getD_some, ← hbe, hnone_tl, Option.getD_none, hbi]
      simp [arr', Array.getD, harr'_sz, hidx_lt]
    · have hbi : b ≠ idx := by dsimp only [idx]; omega
      rw [List.lookup_cons_of_ne hbe]
      have hget' : arr'.getD b BucketData.empty = arr.getD b BucketData.empty := by
        simp only [arr', Array.getD, harr'_sz, hb, ↓reduceDIte]
        exact Array.getElem_set_ne hidx_lt hb (Ne.symm hbi)
      rw [hget']

/-- Timed post-processing of Algorithm 3 (`main.tex:547-555`), outputting the `(1 + ε)`-approximate
makespan together with the Pass-2 `SmallSchedState` for Theorem 8. -/
noncomputable def alg3PostProcessT {m : ℕ} (cfg : MachineConfig m) (ε : ℝ) (st : Alg3State) :
    TimeM ℕ (ℝ × SmallSchedState m) :=
  if m = 1 then
    let bSt : BucketStreamState :=
      { streamLen := st.streamLen, seenMax := 0, totalP := st.pBelow, pBelow := st.pBelow,
        buckets := #[] }
    bucketPostProcessT cfg ε 0 false bSt
  else
    match st.qOpt with
    | none => ⟨(0, { remLarge := [], openStack := [], ovfCount := 0 }), 1⟩
    | some q => do
      let entries := st.tree.toList
      let treeSum ← sumTreeTotalTimeT entries
      let totalP := st.pBelow + treeSum
      let γ₀ := gammaZero m cfg.m₁ cfg.e₀ ε
      let arr0 ← (⟨Array.replicate (γ₀ + 1) BucketData.empty, γ₀ + 1⟩ :
        TimeM ℕ (Array BucketData))
      let arr ← fillBucketsFromListT q entries arr0
      let bSt : BucketStreamState :=
        { streamLen := st.streamLen, seenMax := 0, totalP := totalP, pBelow := st.pBelow,
          buckets := arr }
      bucketPostProcessT cfg ε q false bSt

/-- Core post-processing correctness theorem for Algorithm 3 (Theorems 7–8):
proves makespan soundness, `(1 + ε)`-approximation for one-pass and two-pass scheduling,
Pass-2 working-space bound, and `O(ñ + t₁)` post-processing time (`≤ 28 * (ñ + t₁ + 1)`). -/
theorem alg3PostProcessT_correct {m n : ℕ} [NeZero n] (cfg : MachineConfig m)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let jobs := List.ofFn p
    let N₀ := nZero m cfg.m₁ cfg.e₀ ε
    let γ₀ := gammaZero m cfg.m₁ cfg.e₀ ε
    let st := jobs.foldl (fun u pj => (alg3StepT m N₀ γ₀ u pj).ret) initAlg3State
    let pp := alg3PostProcessT cfg ε st
    let outVal := pp.ret.1
    let st0 := pp.ret.2
    let pass2Assign : Fin n → Fin m :=
      if m = 1 then fun _ => ⟨0, cfg.m_pos⟩
      else fun j => (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le st0 0 jobs).ret.1[j.val]'(by
        rw [runSmallSchedAuxT_length, List.length_ofFn]; exact j.isLt)
    optMakespan cfg p ≤ outVal ∧
    outVal ≤ (1 + ε) * optMakespan cfg p ∧
    optMakespan cfg p ≤ assignmentMakespan cfg p pass2Assign ∧
    assignmentMakespan cfg p pass2Assign ≤ (1 + ε) * optMakespan cfg p ∧
    smallSchedSpaceWords st0 ≤ 2 * N₀ * (γ₀ + 1) + 2 * m + 1 ∧
    (pp.time : ℝ) ≤ 28 * ((cfg.totalIntervals : ℝ) +
      t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ + 1) := by
  intro jobs N₀ γ₀ st pp outVal st0 pass2Assign
  have hpos_jobs : ∀ x ∈ jobs, 0 < x := by
    intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact hp j
  have hjobs_ne : jobs ≠ [] := by
    intro h
    have hlen : jobs.length = 0 := by rw [h]; rfl
    have : n = 0 := by simpa [jobs] using hlen
    exact NeZero.ne n this
  have hinv := alg3DataInv_foldl m N₀ γ₀ hpos_jobs
  rcases hinv with ⟨hlen, hwf, hsum, hm1_inv, _, hne_inv⟩
  set q₀ := qZero m cfg.m₁ cfg.e₀ ε (univ.sup' univ_nonempty p)
  set numB := if m = 1 then 0 else γ₀ + 1
  set bRef := jobs.foldl (fun u pj => (bucketStreamStepT N₀ q₀ u pj).ret)
    (initBucketStreamState numB)
  have href_pp := bucketPostProcessT_correct cfg p hp hε hε1 (baseQ := q₀) (numBuckets := numB)
    false ⟨(fun _ => rfl), (fun h => nomatch h), (fun _ hm1 => by simp [numB, hm1, γ₀])⟩
  have href_spec := bucketStream_foldl_spec N₀ numB q₀ jobs
  have ht1_m := mul_m_le_t1Bound cfg hε hε1
  have ht1_nn : 0 ≤ t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _; linarith
  have hI_nn : (0 : ℝ) ≤ (cfg.totalIntervals : ℝ) := Nat.cast_nonneg _
  by_cases hm1 : m = 1
  · rcases hm1_inv hm1 with ⟨_, _, hpB_eq⟩
    have hpp_eq : pp = bucketPostProcessT cfg ε q₀ false bRef := by
      have h1 : pp = bucketPostProcessT cfg ε 0 false
          { streamLen := st.streamLen, seenMax := 0, totalP := st.pBelow, pBelow := st.pBelow,
            buckets := #[] } := by
        dsimp only [pp, alg3PostProcessT]; simp [hm1]
      rw [h1]
      exact bucketPostProcessT_congr_m1 cfg hm1 ε 0 q₀ (by dsimp only; rw [hpB_eq, href_spec.1])
    have hout_eq : outVal = (bucketPostProcessT cfg ε q₀ false bRef).ret.1 :=
      congrArg (·.ret.1) hpp_eq
    have hst0_eq : st0 = (bucketPostProcessT cfg ε q₀ false bRef).ret.2 :=
      congrArg (·.ret.2) hpp_eq
    have ht_eq : pp.time = (bucketPostProcessT cfg ε q₀ false bRef).time :=
      congrArg (·.time) hpp_eq
    rcases href_pp with ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨by rw [hout_eq]; exact h1, by rw [hout_eq]; exact h2, ?_, ?_,
      by rw [hst0_eq]; exact h5, by rw [ht_eq]; linarith⟩
    · have hpa : pass2Assign = fun _ => ⟨0, cfg.m_pos⟩ := by dsimp only [pass2Assign]; simp [hm1]
      rw [hpa]; simpa [hm1] using h3
    · have hpa : pass2Assign = fun _ => ⟨0, cfg.m_pos⟩ := by dsimp only [pass2Assign]; simp [hm1]
      rw [hpa]; simpa [hm1] using h4
  · have hm2 : 2 ≤ m := by have := cfg.m_pos; omega
    rcases hne_inv hm1 hjobs_ne with ⟨hq_eq, hkeys, hbkts⟩
    have hmax_eq : jobs.foldr max 0 = univ.sup' univ_nonempty p := foldr_max_ofFn_eq_sup' p hp
    have hq_val : ceilLog2 (jobs.foldr max 0) - (γ₀ : ℤ) - 1 = q₀ := by
      dsimp only [q₀]; rw [hmax_eq, qZero_eq]
    rw [hq_val] at hq_eq hkeys hbkts
    set entries := st.tree.toList
    set arr0 := Array.replicate (γ₀ + 1) BucketData.empty
    set fillRes := fillBucketsFromListT q₀ entries arr0
    set bMat : BucketStreamState :=
      { streamLen := st.streamLen, seenMax := 0,
        totalP := st.pBelow + (sumTreeTotalTimeT entries).ret,
        pBelow := st.pBelow, buckets := fillRes.ret }
    have hsumT := sumTreeTotalTimeT_spec entries
    have hfill := fillBucketsFromListT_spec q₀ entries arr0 hwf.sorted (fun kv hkv => by
      have hsz0 : arr0.size = γ₀ + 1 := by simp [arr0]
      rw [hsz0]
      have hk := hkeys kv hkv
      omega)
    have htot_eq : bMat.totalP = bRef.totalP := by
      dsimp only [bMat]
      rw [hsumT.1, hsum, href_spec.1]
    have hnumB_eq : numB = γ₀ + 1 := by simp [numB, hm1]
    have hbkts_eq : bMat.buckets = bRef.buckets := by
      have hsz1 : bMat.buckets.size = γ₀ + 1 := by
        dsimp only [bMat]; rw [hfill.1]; simp [arr0]
      have hsz2 : bRef.buckets.size = γ₀ + 1 := by rw [href_spec.2.1, hnumB_eq]
      apply Array.ext
      · rw [hsz1, hsz2]
      · intro b hb1 hb2
        have hb_lt : b < γ₀ + 1 := by omega
        have hget1 : bMat.buckets[b]'hb1 = bMat.buckets.getD b BucketData.empty := by
          simp [Array.getD, hb1]
        have hget2 : bRef.buckets[b]'hb2 = bRef.buckets.getD b BucketData.empty := by
          simp [Array.getD, hb2]
        rw [hget1, hget2]
        have hfill_b := hfill.2.2 b (by simp [arr0, hb_lt])
        have harr0_b : arr0.getD b BucketData.empty = BucketData.empty := by
          simp [arr0, Array.getD, hb_lt]
        have hmat_b : bMat.buckets.getD b BucketData.empty =
            (BTree.lookup (q₀ + (b : ℤ) + 1) st.tree).getD BucketData.empty := by
          dsimp only [bMat]
          rw [hfill_b, harr0_b, BTree.lookup_eq hwf]
        have href_b := href_spec.2.2 b (by rw [hnumB_eq]; exact hb_lt)
        have htr_b := hbkts (q₀ + (b : ℤ) + 1) (by omega) (by omega)
        have hfilt_eq :
            (jobs.zipIdx 0).filter (fun x => ceilLog2 x.1 == q₀ + (b : ℤ) + 1) =
            (jobs.zipIdx 0).filter (fun x => groupIndex q₀ x.1 == (b : ℤ)) := by
          apply List.filter_congr
          intro x hx
          rcases x with ⟨x1, x2⟩
          have hxmem : x1 ∈ jobs := by
            have h := (List.mem_zipIdx hx).2.2
            rw [h]; exact List.getElem_mem _
          have hxpos : 0 < x1 := hpos_jobs x1 hxmem
          exact Bool.eq_iff_iff.2 (by
            simp only [beq_iff_eq]; exact (groupIndex_eq_nat_iff_ceilLog2 hxpos).symm)
        rw [hmat_b]
        apply BucketData.ext
        · rw [htr_b.1, hfilt_eq, href_b.1]
        · rw [htr_b.2.1, hfilt_eq, href_b.2.1]
        · rw [htr_b.2.2, htr_b.1, hfilt_eq, ← href_b.1, href_b.2.2]
    have hcongr := bucketPostProcessT_congr cfg ε q₀ htot_eq hbkts_eq
    have hpp_eq : pp = (do
        let treeSum ← sumTreeTotalTimeT entries
        let totalP := st.pBelow + treeSum
        let arr0' ← (⟨arr0, γ₀ + 1⟩ : TimeM ℕ (Array BucketData))
        let arr ← fillBucketsFromListT q₀ entries arr0'
        bucketPostProcessT cfg ε q₀ false
          { streamLen := st.streamLen, seenMax := 0, totalP := totalP,
            pBelow := st.pBelow, buckets := arr }) := by
      change alg3PostProcessT cfg ε st = _
      unfold alg3PostProcessT
      rw [ite_eq_right hm1, hq_eq]
    have hpp_ret : pp.ret = (bucketPostProcessT cfg ε q₀ false bRef).ret := by
      rw [hpp_eq]
      simp only [TimeM.ret_bind]
      exact congrArg TimeM.ret hcongr
    have hpp_time : pp.time = (sumTreeTotalTimeT entries).time +
        ((γ₀ + 1) + ((fillBucketsFromListT q₀ entries arr0).time +
          (bucketPostProcessT cfg ε q₀ false bRef).time)) := by
      rw [hpp_eq]
      simp only [TimeM.time_bind]
      exact congrArg (fun k => (sumTreeTotalTimeT entries).time +
        ((γ₀ + 1) + ((fillBucketsFromListT q₀ entries arr0).time + k)))
        (congrArg TimeM.time hcongr)
    have hsz_tr : entries.length ≤ γ₀ + 1 := by
      dsimp only [entries]
      rw [BTree.length_toList]
      exact btree_size_le_of_bounds hwf hkeys
    have hγ_le_t1 : ((γ₀ : ℝ) + 1) ≤
        t1Bound m cfg.m₁ (fun i => (cfg.machines i).segments.length) ε cfg.e₀ := by
      have hNG := nZero_gammaZero_le_t1Bound cfg hm2 hε hε1
      have h4 := four_le_nZero_mul_gammaZero_add_one hm2 cfg.m₁_pos
        cfg.e₀_pos cfg.e₀_le_one hε hε1
      have hN0_pos : 1 ≤ N₀ := by
        by_contra hc; push Not at hc
        have h0 : N₀ = 0 := by omega
        simp [N₀, h0] at h4
      have h1 : γ₀ + 1 ≤ N₀ * (γ₀ + 1) := Nat.le_mul_of_pos_left _ hN0_pos
      exact (by exact_mod_cast h1 : ((γ₀ : ℝ) + 1) ≤ ((N₀ * (γ₀ + 1) : ℕ) : ℝ)).trans hNG
    rcases href_pp with ⟨h1, h2, h3, h4, h5, h6⟩
    have hout_eq : outVal = (bucketPostProcessT cfg ε q₀ false bRef).ret.1 :=
      congrArg Prod.fst hpp_ret
    have hst0_eq : st0 = (bucketPostProcessT cfg ε q₀ false bRef).ret.2 :=
      congrArg Prod.snd hpp_ret
    have hpa_eq : pass2Assign = fun j =>
        (runSmallSchedAuxT cfg.m₁ cfg.m₁_pos cfg.m₁_le
          (bucketPostProcessT cfg ε q₀ false bRef).ret.2 0 jobs).ret.1[j.val]'(by
          rw [runSmallSchedAuxT_length, List.length_ofFn]; exact j.isLt) := by
      funext j
      dsimp only [pass2Assign]
      simp only [hm1, ↓reduceIte, hst0_eq]
    have htime_nat : pp.time ≤
        3 * (γ₀ + 1) + 2 + (bucketPostProcessT cfg ε q₀ false bRef).time := by
      rw [hpp_time, hsumT.2, hfill.2.1]
      omega
    have htime_R : (pp.time : ℝ) ≤
        3 * ((γ₀ : ℝ) + 1) + 2 + ((bucketPostProcessT cfg ε q₀ false bRef).time : ℝ) := by
      exact_mod_cast htime_nat
    refine ⟨by rw [hout_eq]; exact h1, by rw [hout_eq]; exact h2,
      by rw [hpa_eq]; simpa [hm1] using h3, by rw [hpa_eq]; simpa [hm1] using h4,
      by rw [hst0_eq]; exact h5, by linarith⟩

end Papers.arxiv_2204_01970
