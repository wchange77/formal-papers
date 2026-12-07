module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Text Indexing and Pattern
   Matching with Ephemeral Edits", arXiv:2508.05124, https://arxiv.org/abs/2508.05124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05124.PerfectHashing
public import CslibFrontier.DataStructure.OrderedSet.Basic
import Mathlib.Data.Nat.Log

/-!
# Static `y`-Fast Trie (`O(k)` Space & Expected Build, `O(log log U)` Worst-Case Predecessor)

Implements Willard's (1983) static `y`-fast trie over sorted distinct `(key, value)` pairs in
`Fin U × β`, used in Section 3.2 (`TREE(P)` and `TREE_S(P)` interval predecessor queries) of
`arXiv:2508.05124`:

* Partition `k` sorted items into `g = ⌈k / B⌉` contiguous blocks of stride
  `B = Nat.log 2 (U + 1) + 1 = O(log U)` when `k ≥ B` (and fall back to direct binary search of
  size `< B` in `O(log log U)` steps when `k < B`).
* Store the X-fast prefix table `(depth, rep >>> (B - depth)) ↦ (minBlock, maxBlock)` of at most
  `(B + 1) * g ≤ 3 * k` entries in a single `FKSDict` (`O(k)` worst-case word space, `O(k)` Las
  Vegas expected build time).
* Answer weak predecessor queries `≤ q` in `≤ 14 * (Nat.log 2 (yFastBits U) + 1) + 12 =
  O(log log U)` worst-case steps, proved equivalent to `Cslib.DataStructure.OrderedSet.predecessor`
  evaluated at `q.val + 1`.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.OrderedSet
open scoped ENNReal

/-! ## Bit-Width, Packed X-Fast Keys, and Block Indexing -/

/-- Bit-width `B = ⌊log₂ (U + 1)⌋ + 1 ≥ 1` satisfying `x.val < 2 ^ B` for every `x : Fin U`. -/
@[expose] def yFastBits (U : ℕ) : ℕ :=
  Nat.log 2 (U + 1) + 1

theorem one_le_yFastBits (U : ℕ) : 1 ≤ yFastBits U :=
  Nat.le_add_left 1 _

theorem lt_two_pow_yFastBits {U : ℕ} (x : Fin U) : x.val < 2 ^ yFastBits U := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide : 1 < 2) (U + 1)
  have hx := x.isLt
  unfold yFastBits
  omega

/-- Packed X-fast key `(depth, x / 2 ^ (B - depth))` inside `Fin ((B + 1) * (U + 1))`. -/
@[expose] def xFastKey (U d : ℕ) (hd : d ≤ yFastBits U) (x : Fin U) :
    Fin ((yFastBits U + 1) * (U + 1)) :=
  ⟨d * (U + 1) + x.val / 2 ^ (yFastBits U - d), by
    have hdiv : x.val / 2 ^ (yFastBits U - d) < U + 1 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_succ_of_lt x.isLt)
    have h1 : d * (U + 1) + x.val / 2 ^ (yFastBits U - d) < (d + 1) * (U + 1) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (Nat.succ_le_succ hd))⟩

/-- Number of contiguous blocks of stride `B = yFastBits U` covering `k` sorted items. -/
@[expose] def yFastNumBlocks (U k : ℕ) : ℕ :=
  (k + yFastBits U - 1) / yFastBits U

theorem yFast_block_mul_lt {U k b : ℕ} (hb : b < yFastNumBlocks U k) :
    b * yFastBits U < k := by
  have hB := one_le_yFastBits U
  unfold yFastNumBlocks at hb
  have h1 := (Nat.le_div_iff_mul_le (by omega)).mp (Nat.succ_le_of_lt hb)
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at h1
  omega

/-! ## Binary Search Helpers (`O(log (hi - lo))` Worst-Case Steps) -/

/-- Binary search in sorted `items[lo..hi]` (with `items[lo].1 ≤ q`) for the greatest index
`i ∈ [lo, hi]` with `items[i].1 ≤ q`, in `≤ 4 * (Nat.log 2 (hi - lo) + 1) + 2` steps. -/
def binSearchPred {U : ℕ} {β : Type} (items : Array (Fin U × β)) (q : Fin U)
    (lo hi : ℕ) : CostM ℕ :=
  if lo < hi then
    let mid := (lo + hi + 1) / 2
    match items[mid]? with
    | some kv =>
      if kv.1 ≤ q then
        (binSearchPred items q mid hi).bind fun ans => CostM.charge 4 ans
      else
        (binSearchPred items q lo (mid - 1)).bind fun ans => CostM.charge 4 ans
    | none =>
      (binSearchPred items q lo (mid - 1)).bind fun ans => CostM.charge 4 ans
  else
    CostM.charge 2 lo
termination_by hi - lo
decreasing_by all_goals omega

private theorem binSearchPred_spec {U : ℕ} {β : Type} (items : Array (Fin U × β))
    (hsort : ∀ i j (hi : i < items.size) (hj : j < items.size),
      i < j → (items[i]'hi).1 < (items[j]'hj).1)
    (q : Fin U) :
    ∀ d lo hi, hi - lo = d → (hle : lo ≤ hi) → (hhi : hi < items.size) →
      (items[lo]'(by omega)).1 ≤ q →
      let res := binSearchPred items q lo hi
      ∃ (_ : lo ≤ res.val) (_ : res.val ≤ hi),
      (items[res.val]'(by omega)).1 ≤ q ∧
      (∀ j (hj : j ≤ hi), res.val < j → q < (items[j]'(by omega)).1) ∧
      res.cost ≤ 4 * (Nat.log 2 d + 1) + 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo hi hd hle hhi hlo_q
    suffices ∀ res : CostM ℕ, res = binSearchPred items q lo hi →
        ∃ (_ : lo ≤ res.val) (_ : res.val ≤ hi),
        (items[res.val]'(by omega)).1 ≤ q ∧
        (∀ j (hj : j ≤ hi), res.val < j → q < (items[j]'(by omega)).1) ∧
        res.cost ≤ 4 * (Nat.log 2 d + 1) + 2 by
      exact this _ rfl
    intro res hres
    by_cases hlt : lo < hi
    · set mid := (lo + hi + 1) / 2
      have hmid_lt : mid < items.size := by omega
      have hmid_get : items[mid]? = some (items[mid]'hmid_lt) :=
        Array.getElem?_eq_getElem hmid_lt
      by_cases hmq : (items[mid]'hmid_lt).1 ≤ q
      · have hbin : binSearchPred items q lo hi =
            (binSearchPred items q mid hi).bind fun ans => CostM.charge 4 ans := by
          rw [binSearchPred]
          simp only [hlt, ↓reduceIte]
          rw [show items[(lo + hi + 1) / 2]? = some (items[mid]'hmid_lt) from hmid_get]
          simp only [hmq, ↓reduceIte]; rfl
        rw [hbin] at hres; subst hres
        simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
        obtain ⟨r1, r2, r3, r4, r5⟩ :=
          ih (hi - mid) (by omega) mid hi rfl (by omega) hhi hmq
        refine ⟨by omega, r2, r3, r4, ?_⟩
        by_cases hd1 : d = 1
        · have hmeq : mid = hi := by omega
          have hbase : binSearchPred items q mid hi = CostM.charge 2 mid := by
            rw [binSearchPred]; simp [hmeq]
          rw [hbase]
          simp only [CostM.cost_charge]
          have : 0 ≤ Nat.log 2 d := Nat.zero_le _
          omega
        · have hlog1 : Nat.log 2 (hi - mid) ≤ Nat.log 2 (d / 2) :=
            Nat.log_mono_right (b := 2) (by omega)
          have hlog2 : Nat.log 2 (d / 2) + 1 = Nat.log 2 d := by
            rw [Nat.log_div_base]
            have : 1 ≤ Nat.log 2 d :=
              Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
            omega
          omega
      · have hbin : binSearchPred items q lo hi =
            (binSearchPred items q lo (mid - 1)).bind fun ans => CostM.charge 4 ans := by
          rw [binSearchPred]
          simp only [hlt, ↓reduceIte]
          rw [show items[(lo + hi + 1) / 2]? = some (items[mid]'hmid_lt) from hmid_get]
          simp only [hmq, ↓reduceIte]; rfl
        rw [hbin] at hres; subst hres
        simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
        obtain ⟨r1, r2, r3, r4, r5⟩ :=
          ih (mid - 1 - lo) (by omega) lo (mid - 1) rfl (by omega) (by omega) hlo_q
        refine ⟨r1, by omega, r3, fun j hj hltj => ?_, ?_⟩
        · by_cases hjm : j ≤ mid - 1
          · exact r4 j hjm hltj
          · have hmj : mid ≤ j := by omega
            have hq_mid : q < (items[mid]'hmid_lt).1 := lt_of_not_ge hmq
            rcases eq_or_lt_of_le hmj with rfl | hmj_lt
            · exact hq_mid
            · exact lt_trans hq_mid (hsort mid j hmid_lt (by omega) hmj_lt)
        · by_cases hd1 : d = 1
          · have hmeq : lo = mid - 1 := by omega
            have hbase : binSearchPred items q lo (mid - 1) = CostM.charge 2 lo := by
              rw [binSearchPred]; simp [← hmeq]
            rw [hbase]
            simp only [CostM.cost_charge]
            have : 0 ≤ Nat.log 2 d := Nat.zero_le _
            omega
          · have hlog1 : Nat.log 2 (mid - 1 - lo) ≤ Nat.log 2 (d / 2) :=
              Nat.log_mono_right (b := 2) (by omega)
            have hlog2 : Nat.log 2 (d / 2) + 1 = Nat.log 2 d := by
              rw [Nat.log_div_base]
              have : 1 ≤ Nat.log 2 d :=
                Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
              omega
            omega
    · have hbin : binSearchPred items q lo hi = CostM.charge 2 lo := by
        rw [binSearchPred]; simp [hlt]
      rw [hbin] at hres; subst hres
      simp only [CostM.val_charge, CostM.cost_charge]
      refine ⟨le_rfl, hle, hlo_q, fun j hj hltj => by omega, by omega⟩

/-- Binary search over depths `d ∈ [lo, hi]` in the X-fast prefix `FKSDict` to find the deepest
matching prefix depth `d*` and its `(bMin, bMax)` block range, in
`≤ 10 * (Nat.log 2 (hi - lo) + 1) + 2` worst-case steps. -/
def xFastDepthSearch {U : ℕ}
    (xfast : FKSDict ((yFastBits U + 1) * (U + 1)) (ℕ × ℕ))
    (q : Fin U) (lo hi : ℕ) (hhi : hi ≤ yFastBits U) (cur : ℕ × ℕ) :
    CostM (ℕ × ℕ × ℕ) :=
  if h : lo < hi then
    let mid := (lo + hi + 1) / 2
    have hmid : mid ≤ yFastBits U := by omega
    (xfast.lookup (xFastKey U mid hmid q)).bind fun res =>
      match res with
      | some p =>
        (xFastDepthSearch xfast q mid hi hhi p).bind fun ans => CostM.charge 4 ans
      | none =>
        (xFastDepthSearch xfast q lo (mid - 1) (by omega) cur).bind fun ans => CostM.charge 4 ans
  else
    CostM.charge 2 (lo, cur)
termination_by hi - lo
decreasing_by all_goals omega

private theorem xFastDepthSearch_spec {U : ℕ}
    (xfast : FKSDict ((yFastBits U + 1) * (U + 1)) (ℕ × ℕ))
    (q : Fin U) :
    ∀ dist lo hi (hhi : hi ≤ yFastBits U) (cur : ℕ × ℕ),
      hi - lo = dist → (hle : lo ≤ hi) →
      (xfast.lookup (xFastKey U lo (by omega) q)).val = some cur →
      (∀ (hhi1 : hi + 1 ≤ yFastBits U),
        (xfast.lookup (xFastKey U (hi + 1) hhi1 q)).val = none) →
      let res := xFastDepthSearch xfast q lo hi hhi cur
      ∃ (hd : res.val.1 ≤ yFastBits U),
        lo ≤ res.val.1 ∧ res.val.1 ≤ hi ∧
        (xfast.lookup (xFastKey U res.val.1 hd q)).val = some res.val.2 ∧
        (∀ (hd1 : res.val.1 + 1 ≤ yFastBits U),
          (xfast.lookup (xFastKey U (res.val.1 + 1) hd1 q)).val = none) ∧
        res.cost ≤ 10 * (Nat.log 2 dist + 1) + 2 := by
  intro dist
  induction dist using Nat.strong_induction_on with
  | ind dist ih =>
    intro lo hi hhi cur hdist hle hlo_some hhi_none
    by_cases hlt : lo < hi
    · set mid := (lo + hi + 1) / 2
      have hmid : mid ≤ yFastBits U := by omega
      have hlook_cost := xfast.lookup_cost_le (xFastKey U mid hmid q)
      have hbody : xFastDepthSearch xfast q lo hi hhi cur =
          (xfast.lookup (xFastKey U mid hmid q)).bind fun res =>
            match res with
            | some p =>
              (xFastDepthSearch xfast q mid hi hhi p).bind fun ans => CostM.charge 4 ans
            | none =>
              (xFastDepthSearch xfast q lo (mid - 1) (by omega) cur).bind fun ans =>
                CostM.charge 4 ans := by
        rw [xFastDepthSearch]
        simp only [hlt, ↓reduceDIte]
        rfl
      cases hlook : (xfast.lookup (xFastKey U mid hmid q)).val with
      | some p =>
        have hstep : xFastDepthSearch xfast q lo hi hhi cur =
            ⟨(xFastDepthSearch xfast q mid hi hhi p).val,
              (xfast.lookup (xFastKey U mid hmid q)).cost +
                ((xFastDepthSearch xfast q mid hi hhi p).cost + 4)⟩ := by
          rw [hbody]
          apply CostM.ext
          · simp [hlook]
          · simp [hlook]
        dsimp only
        rw [hstep]
        dsimp only
        obtain ⟨hd, r1, r2, r3, r4, r5⟩ :=
          ih (hi - mid) (by omega) mid hi hhi p rfl (by omega) hlook hhi_none
        refine ⟨hd, by omega, r2, r3, r4, ?_⟩
        by_cases hd1 : dist = 1
        · have hmeq : mid = hi := by omega
          have hbase : xFastDepthSearch xfast q mid hi hhi p = CostM.charge 2 (mid, p) := by
            rw [xFastDepthSearch]; simp [hmeq]
          rw [hbase]
          simp only [CostM.cost_charge]
          have : 0 ≤ Nat.log 2 dist := Nat.zero_le _
          omega
        · have hlog1 : Nat.log 2 (hi - mid) ≤ Nat.log 2 (dist / 2) :=
            Nat.log_mono_right (b := 2) (by omega)
          have hlog2 : Nat.log 2 (dist / 2) + 1 = Nat.log 2 dist := by
            rw [Nat.log_div_base]
            have : 1 ≤ Nat.log 2 dist :=
              Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
            omega
          omega
      | none =>
        have hstep : xFastDepthSearch xfast q lo hi hhi cur =
            ⟨(xFastDepthSearch xfast q lo (mid - 1) (by omega) cur).val,
              (xfast.lookup (xFastKey U mid hmid q)).cost +
                ((xFastDepthSearch xfast q lo (mid - 1) (by omega) cur).cost + 4)⟩ := by
          rw [hbody]
          apply CostM.ext
          · simp [hlook]
          · simp [hlook]
        dsimp only
        rw [hstep]
        dsimp only
        have hmid_none : ∀ (h1 : mid - 1 + 1 ≤ yFastBits U),
            (xfast.lookup (xFastKey U (mid - 1 + 1) h1 q)).val = none := by
          intro h1
          have heq : mid - 1 + 1 = mid := by omega
          have hkey : xFastKey U (mid - 1 + 1) h1 q = xFastKey U mid hmid q := by
            apply Fin.ext; simp [xFastKey, heq]
          rw [hkey]; exact hlook
        obtain ⟨hd, r1, r2, r3, r4, r5⟩ :=
          ih (mid - 1 - lo) (by omega) lo (mid - 1) (by omega) cur rfl (by omega) hlo_some hmid_none
        refine ⟨hd, r1, by omega, r3, r4, ?_⟩
        by_cases hd1 : dist = 1
        · have hmeq : lo = mid - 1 := by omega
          have hbase : xFastDepthSearch xfast q lo (mid - 1) (by omega) cur =
              CostM.charge 2 (lo, cur) := by
            rw [xFastDepthSearch]; simp [← hmeq]
          rw [hbase]
          simp only [CostM.cost_charge]
          have : 0 ≤ Nat.log 2 dist := Nat.zero_le _
          omega
        · have hlog1 : Nat.log 2 (mid - 1 - lo) ≤ Nat.log 2 (dist / 2) :=
            Nat.log_mono_right (b := 2) (by omega)
          have hlog2 : Nat.log 2 (dist / 2) + 1 = Nat.log 2 dist := by
            rw [Nat.log_div_base]
            have : 1 ≤ Nat.log 2 dist :=
              Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
            omega
          omega
    · have hbase : xFastDepthSearch xfast q lo hi hhi cur = CostM.charge 2 (lo, cur) := by
        rw [xFastDepthSearch]; simp [hlt]
      dsimp only
      rw [hbase]
      simp only [CostM.val_charge, CostM.cost_charge]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨hhi, le_rfl, le_rfl, hlo_some, hhi_none, by omega⟩

/-! ## `YFastTrie` Structure, Construction, and `O(log log U)` Predecessor -/

/-- Static `y`-fast trie (Willard 1983) over sorted distinct keys in `Fin U` with values in `β`:
stores `items` plus an X-fast prefix `FKSDict` over block representatives of stride
`B = yFastBits U`, using `O(k)` words and answering predecessor queries in `O(log log U)` steps. -/
structure YFastTrie (U : ℕ) (β : Type) where
  /-- Sorted array of `(key, value)` pairs with strictly increasing keys. -/
  items : Array (Fin U × β)
  /-- X-fast prefix `FKSDict` mapping `(depth, rep / 2 ^ (B - depth)) ↦ (minBlock, maxBlock)`. -/
  xfast : FKSDict ((yFastBits U + 1) * (U + 1)) (ℕ × ℕ)

/-- Word space of `YFastTrie`: `2 * items.size + xfast.wordSpace`. -/
@[expose] def YFastTrie.wordSpace {U : ℕ} {β : Type} (t : YFastTrie U β) : ℕ :=
  2 * t.items.size + t.xfast.wordSpace

/-- Weak predecessor query (`≤ q`) in `YFastTrie` in `O(log log U)` worst-case steps. -/
def YFastTrie.predecessor {U : ℕ} {β : Type} (t : YFastTrie U β) (q : Fin U) :
    CostM (Option (Fin U × β)) :=
  let k := t.items.size
  let B := yFastBits U
  if k = 0 then
    CostM.charge 2 none
  else
    match t.items[0]? with
    | none => CostM.charge 2 none
    | some first =>
      if q < first.1 then
        CostM.charge 3 none
      else if k < B then
        (binSearchPred t.items q 0 (k - 1)).bind fun idx =>
          CostM.charge 2 t.items[idx]?
      else
        let g := yFastNumBlocks U k
        (xFastDepthSearch t.xfast q 0 B le_rfl (0, g - 1)).bind fun res =>
          let d := res.1
          let bMin := res.2.1
          let bMax := res.2.2
          let bStar :=
            if d = B then bMin
            else if (q.val / 2 ^ (B - 1 - d)) % 2 = 1 then bMax
            else bMin - 1
          let lo := bStar * B
          let hi := min ((bStar + 1) * B - 1) (k - 1)
          (binSearchPred t.items q lo hi).bind fun idx =>
            CostM.charge 6 t.items[idx]?

/-- Run-length collection of `(xFastKey U d rep[b], (bMin, bMax))` entries for a fixed depth `d`
over sorted block representatives `rep[b] = items[b * B].1` (`b < g`), in `O(g)` steps. -/
private def collectDepthEntriesLoop {U : ℕ} {β : Type} (items : Array (Fin U × β))
    (d : ℕ) (hd : d ≤ yFastBits U) (g b : ℕ)
    (curPref bMin bMax : ℕ) (curRep : Fin U)
    (acc : List (Fin ((yFastBits U + 1) * (U + 1)) × (ℕ × ℕ))) :
    CostM (List (Fin ((yFastBits U + 1) * (U + 1)) × (ℕ × ℕ))) :=
  if b < g then
    let B := yFastBits U
    match items[b * B]? with
    | some kv =>
      let pref := kv.1.val / 2 ^ (B - d)
      if pref = curPref then
        (collectDepthEntriesLoop items d hd g (b + 1) curPref bMin b curRep acc).bind
          fun out => CostM.charge 3 out
      else
        let entry := (xFastKey U d hd curRep, (bMin, bMax))
        (collectDepthEntriesLoop items d hd g (b + 1) pref b b kv.1 (entry :: acc)).bind
          fun out => CostM.charge 4 out
    | none => CostM.charge 1 acc
  else
    let entry := (xFastKey U d hd curRep, (bMin, bMax))
    CostM.charge 2 (entry :: acc)
termination_by g - b

private def collectXFastLoop {U : ℕ} {β : Type} (items : Array (Fin U × β))
    (g : ℕ) (firstKey : Fin U) (d : ℕ)
    (acc : List (Fin ((yFastBits U + 1) * (U + 1)) × (ℕ × ℕ))) :
    CostM (List (Fin ((yFastBits U + 1) * (U + 1)) × (ℕ × ℕ))) :=
  if hd : d ≤ yFastBits U then
    let B := yFastBits U
    let pref0 := firstKey.val / 2 ^ (B - d)
    (collectDepthEntriesLoop items d hd g 1 pref0 0 0 firstKey acc).bind fun acc' =>
      (collectXFastLoop items g firstKey (d + 1) acc').bind fun out => CostM.charge 3 out
  else
    CostM.charge 1 acc
termination_by yFastBits U + 1 - d

/-- Collect all X-fast entries across depths `d = 0 .. yFastBits U` in deterministic `O(k)` steps
(when `k ≥ yFastBits U`), returning `[]` when `k < yFastBits U`. -/
def collectXFastEntries {U : ℕ} {β : Type} (items : Array (Fin U × β)) :
    CostM (List (Fin ((yFastBits U + 1) * (U + 1)) × (ℕ × ℕ))) :=
  let k := items.size
  let B := yFastBits U
  if k < B then
    CostM.charge 1 []
  else
    let g := yFastNumBlocks U k
    match items[0]? with
    | none => CostM.charge 1 []
    | some first => collectXFastLoop items g first.1 0 []

/-- Semantic specification of the X-fast prefix table for sorted `items` with `k ≥ yFastBits U`. -/
@[expose] def XFastSpec {U : ℕ} {β : Type} (items : Array (Fin U × β))
    (xfast : FKSDict ((yFastBits U + 1) * (U + 1)) (ℕ × ℕ)) : Prop :=
  let B := yFastBits U
  let g := yFastNumBlocks U items.size
  ∀ d (hd : d ≤ B) (q : Fin U),
    match (xfast.lookup (xFastKey U d hd q)).val with
    | some (bMin, bMax) =>
      bMin ≤ bMax ∧ bMax < g ∧
      ∀ b (hb : b < g),
        (items[b * B]'(yFast_block_mul_lt hb)).1.val / 2 ^ (B - d) = q.val / 2 ^ (B - d) ↔
        bMin ≤ b ∧ b ≤ bMax
    | none =>
      ∀ b (hb : b < g),
        (items[b * B]'(yFast_block_mul_lt hb)).1.val / 2 ^ (B - d) ≠ q.val / 2 ^ (B - d)

/-- Validity invariant of a static `YFastTrie U β` over sorted `items`. -/
@[expose] def YFastTrie.Valid {U : ℕ} {β : Type} (t : YFastTrie U β) (items : Array (Fin U × β)) :
    Prop :=
  t.items = items ∧
  (∀ i j (hi : i < items.size) (hj : j < items.size),
    i < j → (items[i]'hi).1 < (items[j]'hj).1) ∧
  (yFastBits U ≤ items.size → XFastSpec items t.xfast) ∧
  t.wordSpace ≤ 40 * items.size + 12

private theorem collectDepthEntriesLoop_spec {U : ℕ} {β : Type}
    (items : Array (Fin U × β))
    (hsort : ∀ i j (hi : i < items.size) (hj : j < items.size),
      i < j → (items[i]'hi).1 < (items[j]'hj).1)
    (d : ℕ) (hd : d ≤ yFastBits U) (g : ℕ) (hg : g = yFastNumBlocks U items.size) :
    ∀ b curPref bMin bMax (curRep : Fin U)
      (acc : List (Fin ((yFastBits U + 1) * (U + 1)) × (ℕ × ℕ))),
      1 ≤ b → (hbg : b ≤ g) →
      bMin ≤ bMax → bMax + 1 = b →
      curRep.val / 2 ^ (yFastBits U - d) = curPref →
      (∀ t (ht : t < b),
        (items[t * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val / 2 ^ (yFastBits U - d) =
          curPref ↔ bMin ≤ t) →
      (∀ e ∈ acc, e.1.val < d * (U + 1) + curPref) →
      (∀ e ∈ acc, d * (U + 1) ≤ e.1.val →
        ∃ p, e.1.val = d * (U + 1) + p ∧ p < curPref ∧
          e.2.1 ≤ e.2.2 ∧ e.2.2 < bMin ∧
          ∀ t (ht : t < b),
            (items[t * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val /
              2 ^ (yFastBits U - d) = p ↔ e.2.1 ≤ t ∧ t ≤ e.2.2) →
      (∀ p < curPref,
        (∃ t, ∃ (ht : t < b),
          (items[t * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val /
            2 ^ (yFastBits U - d) = p) →
        ∃ e ∈ acc, e.1.val = d * (U + 1) + p) →
      (acc.map Prod.fst).Nodup →
      let res := collectDepthEntriesLoop items d hd g b curPref bMin bMax curRep acc
      res.val.length ≤ acc.length + (g - b) + 1 ∧
      res.cost ≤ 4 * (g - b) + 2 ∧
      (res.val.map Prod.fst).Nodup ∧
      (∀ e ∈ acc, e ∈ res.val) ∧
      (∀ e ∈ res.val, e.1.val < (d + 1) * (U + 1)) ∧
      (∀ e ∈ res.val, e ∈ acc ∨
        (d * (U + 1) ≤ e.1.val ∧ e.1.val < (d + 1) * (U + 1))) ∧
      (∀ e ∈ res.val, d * (U + 1) ≤ e.1.val →
        ∃ p < U + 1, e.1.val = d * (U + 1) + p ∧
          e.2.1 ≤ e.2.2 ∧ e.2.2 < g ∧
          ∀ t (ht : t < g),
            (items[t * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val /
              2 ^ (yFastBits U - d) = p ↔ e.2.1 ≤ t ∧ t ≤ e.2.2) ∧
      (∀ q : Fin U,
        (∃ t, ∃ (ht : t < g),
          (items[t * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val /
            2 ^ (yFastBits U - d) = q.val / 2 ^ (yFastBits U - d)) →
        ∃ e ∈ res.val, e.1 = xFastKey U d hd q) := by
  have hB := one_le_yFastBits U
  have hrep_mono : ∀ t₁ t₂ (h1 : t₁ < g) (h2 : t₂ < g), t₁ ≤ t₂ →
      (items[t₁ * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val / 2 ^ (yFastBits U - d) ≤
      (items[t₂ * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val / 2 ^ (yFastBits U - d) := by
    intro t₁ t₂ h1 h2 hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact Nat.div_le_div_right (le_of_lt
        (hsort _ _ _ _ (Nat.mul_lt_mul_of_pos_right hlt (by omega))))
  intro b
  induction hrem : g - b generalizing b with
  | zero =>
    intro curPref bMin bMax curRep acc hb1 hbg hbm hbm1 hrep hcur hlt_acc hacc_spec hacc_cov hnd
    have hbg_eq : b = g := by omega
    subst hbg_eq
    unfold collectDepthEntriesLoop
    simp only [lt_irrefl, ↓reduceIte, CostM.val_charge, CostM.cost_charge, List.length_cons]
    have hkey_val : (xFastKey U d hd curRep).val = d * (U + 1) + curPref := by
      simp [xFastKey, hrep]
    have hcp_lt : curPref < U + 1 := by
      rw [← hrep]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_succ_of_lt curRep.isLt)
    have hkey_lt : (xFastKey U d hd curRep).val < (d + 1) * (U + 1) := by
      rw [hkey_val, Nat.add_mul, Nat.one_mul]; omega
    have hnotin : xFastKey U d hd curRep ∉ acc.map Prod.fst := by
      intro hmem
      obtain ⟨e, he, hfk⟩ := List.mem_map.mp hmem
      have h1 := hlt_acc e he
      have h2 : e.1.val = d * (U + 1) + curPref := by rw [hfk, hkey_val]
      omega
    refine ⟨by omega, by omega, List.nodup_cons.mpr ⟨hnotin, hnd⟩,
      fun e he => List.mem_cons_of_mem _ he, fun e he => ?_, fun e he => ?_,
      fun e he hge => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.mp he with rfl | heacc
      · exact hkey_lt
      · have h1 := hlt_acc e heacc
        have h2 : d * (U + 1) + curPref < (d + 1) * (U + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        exact lt_trans h1 h2
    · rcases List.mem_cons.mp he with rfl | heacc
      · right; exact ⟨by rw [hkey_val]; omega, hkey_lt⟩
      · exact Or.inl heacc
    · rcases List.mem_cons.mp he with rfl | heacc
      · dsimp only
        refine ⟨curPref, hcp_lt, hkey_val, hbm, by omega, fun t ht => ?_⟩
        rw [hcur t ht]; exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
      · obtain ⟨p, hp_eq, hp_lt, h1, h2, h3⟩ := hacc_spec e heacc hge
        exact ⟨p, by omega, hp_eq, h1, by omega, h3⟩
    · obtain ⟨t, ht, hpref_t⟩ := hq
      have hle_cp : (items[t * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val /
          2 ^ (yFastBits U - d) ≤ curPref := by
        have hlast := (hcur bMax (by omega)).mpr hbm
        rw [← hlast]
        exact hrep_mono t bMax ht (by omega) (by omega)
      rw [hpref_t] at hle_cp
      rcases eq_or_lt_of_le hle_cp with heq | hlt
      · refine ⟨(xFastKey U d hd curRep, (bMin, bMax)), List.mem_cons_self, ?_⟩
        apply Fin.ext; simp [xFastKey, hrep, heq]
      · obtain ⟨e, he, he_val⟩ := hacc_cov (q.val / 2 ^ (yFastBits U - d)) hlt ⟨t, ht, hpref_t⟩
        refine ⟨e, List.mem_cons_of_mem _ he, ?_⟩
        apply Fin.ext; simp [xFastKey, he_val]
  | succ rem ih =>
    intro curPref bMin bMax curRep acc hb1 hbg hbm hbm1 hrep hcur hlt_acc hacc_spec hacc_cov hnd
    have hblt : b < g := by omega
    unfold collectDepthEntriesLoop
    simp only [hblt, ↓reduceIte]
    have hmul_lt : b * yFastBits U < items.size := yFast_block_mul_lt (by omega)
    have hget : items[b * yFastBits U]? = some (items[b * yFastBits U]'hmul_lt) :=
      Array.getElem?_eq_getElem hmul_lt
    rw [hget]
    let kv := items[b * yFastBits U]'hmul_lt
    let pref := kv.1.val / 2 ^ (yFastBits U - d)
    have hcp_le_pref : curPref ≤ pref := by
      have hlast := (hcur bMax (by omega)).mpr hbm
      rw [← hlast]
      exact hrep_mono bMax b (by omega) hblt (by omega)
    by_cases hpeq : pref = curPref
    · simp only [pref, kv] at hpeq
      simp only [hpeq, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      have hcur' : ∀ t (ht : t < b + 1),
          (items[t * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val /
            2 ^ (yFastBits U - d) = curPref ↔ bMin ≤ t := by
        intro t ht
        by_cases htb : t < b
        · exact hcur t htb
        · have hteq : t = b := by omega
          subst t
          exact ⟨fun _ => by omega, fun _ => hpeq⟩
      have hacc_spec' : ∀ e ∈ acc, d * (U + 1) ≤ e.1.val →
          ∃ p, e.1.val = d * (U + 1) + p ∧ p < curPref ∧
            e.2.1 ≤ e.2.2 ∧ e.2.2 < bMin ∧
            ∀ t (ht : t < b + 1),
              (items[t * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val /
                2 ^ (yFastBits U - d) = p ↔ e.2.1 ≤ t ∧ t ≤ e.2.2 := by
        intro e he hge
        obtain ⟨p, hp_eq, hp_lt, h1, h2, h3⟩ := hacc_spec e he hge
        refine ⟨p, hp_eq, hp_lt, h1, h2, fun t ht => ?_⟩
        by_cases htb : t < b
        · exact h3 t htb
        · have hteq : t = b := by omega
          subst t
          exact ⟨fun h => by omega, fun h => by omega⟩
      have hacc_cov' : ∀ p < curPref,
          (∃ t, ∃ (ht : t < b + 1),
            (items[t * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val /
              2 ^ (yFastBits U - d) = p) →
          ∃ e ∈ acc, e.1.val = d * (U + 1) + p := by
        intro p hp ⟨t, ht, hpt⟩
        have htb : t < b := by
          by_contra hge
          have hteq : t = b := by omega
          subst t; omega
        exact hacc_cov p hp ⟨t, htb, hpt⟩
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
        ih (b + 1) (by omega) curPref bMin b curRep acc (by omega) (by omega) (by omega) rfl hrep
          hcur' hlt_acc hacc_spec' hacc_cov' hnd
      exact ⟨by omega, by omega, r3, r4, r5, r6, r7, r8⟩
    · simp only [pref, kv] at hpeq
      simp only [hpeq, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      have hcp_lt_pref : curPref < pref := lt_of_le_of_ne hcp_le_pref (Ne.symm hpeq)
      set entry := (xFastKey U d hd curRep, (bMin, bMax))
      have hkey_val : entry.1.val = d * (U + 1) + curPref := by simp [entry, xFastKey, hrep]
      have hnotin : entry.1 ∉ acc.map Prod.fst := by
        intro hmem
        obtain ⟨e, he, hfk⟩ := List.mem_map.mp hmem
        have h1 := hlt_acc e he
        have h2 : e.1.val = d * (U + 1) + curPref := by rw [hfk, hkey_val]
        omega
      have hnd' : ((entry :: acc).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnotin, hnd⟩
      have hlt_acc' : ∀ e ∈ entry :: acc, e.1.val < d * (U + 1) + pref := by
        intro e he
        rcases List.mem_cons.mp he with rfl | heacc
        · omega
        · have := hlt_acc e heacc; omega
      have hcur' : ∀ t (ht : t < b + 1),
          (items[t * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val /
            2 ^ (yFastBits U - d) = pref ↔ b ≤ t := by
        intro t ht
        by_cases htb : t < b
        · have hle_cp : (items[t * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val /
              2 ^ (yFastBits U - d) ≤ curPref := by
            have hlast := (hcur bMax (by omega)).mpr hbm
            rw [← hlast]; exact hrep_mono t bMax (by omega) (by omega) (by omega)
          exact ⟨fun h => by omega, fun h => by omega⟩
        · have hteq : t = b := by omega
          subst t
          exact ⟨fun _ => le_rfl, fun _ => rfl⟩
      have hacc_spec' : ∀ e ∈ entry :: acc, d * (U + 1) ≤ e.1.val →
          ∃ p, e.1.val = d * (U + 1) + p ∧ p < pref ∧
            e.2.1 ≤ e.2.2 ∧ e.2.2 < b ∧
            ∀ t (ht : t < b + 1),
              (items[t * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val /
                2 ^ (yFastBits U - d) = p ↔ e.2.1 ≤ t ∧ t ≤ e.2.2 := by
        intro e he hge
        rcases List.mem_cons.mp he with rfl | heacc
        · dsimp only [entry]
          refine ⟨curPref, hkey_val, hcp_lt_pref, hbm, by omega, fun t ht => ?_⟩
          by_cases htb : t < b
          · rw [hcur t htb]; exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩
          · have hteq : t = b := by omega
            subst t; exact ⟨fun h => by omega, fun h => by omega⟩
        · obtain ⟨p, hp_eq, hp_lt, h1, h2, h3⟩ := hacc_spec e heacc hge
          refine ⟨p, hp_eq, by omega, h1, by omega, fun t ht => ?_⟩
          by_cases htb : t < b
          · exact h3 t htb
          · have hteq : t = b := by omega
            subst t
            dsimp only [pref, kv] at hcp_lt_pref
            exact ⟨fun h => by omega, fun h => by omega⟩
      have hacc_cov' : ∀ p < pref,
          (∃ t, ∃ (ht : t < b + 1),
            (items[t * yFastBits U]'(yFast_block_mul_lt (by omega))).1.val /
              2 ^ (yFastBits U - d) = p) →
          ∃ e ∈ entry :: acc, e.1.val = d * (U + 1) + p := by
        intro p hp ⟨t, ht, hpt⟩
        have htb : t < b := by
          by_contra hge
          have hteq : t = b := by omega
          subst t
          dsimp only [pref, kv] at hp
          omega
        have hle_cp : p ≤ curPref := by
          rw [← hpt]
          have hlast := (hcur bMax (by omega)).mpr hbm
          rw [← hlast]; exact hrep_mono t bMax (by omega) (by omega) (by omega)
        rcases eq_or_lt_of_le hle_cp with rfl | hlt
        · exact ⟨entry, List.mem_cons_self, hkey_val⟩
        · obtain ⟨e, he, he_val⟩ := hacc_cov p hlt ⟨t, htb, hpt⟩
          exact ⟨e, List.mem_cons_of_mem _ he, he_val⟩
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
        ih (b + 1) (by omega) pref b b kv.1 (entry :: acc) (by omega) (by omega) le_rfl rfl rfl
          hcur' hlt_acc' hacc_spec' hacc_cov' hnd'
      simp only [List.length_cons] at r1
      dsimp only [pref, kv] at r1 r2 r3 r4 r5 r6 r7 r8
      refine ⟨by omega, by omega, r3, fun e he => r4 e (List.mem_cons_of_mem _ he), r5,
        fun e he => ?_, r7, r8⟩
      rcases r6 e he with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | hacc
        · right
          have hcp_lt : curPref < U + 1 := by
            rw [← hrep]
            exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_succ_of_lt curRep.isLt)
          have hbound : d * (U + 1) + curPref < (d + 1) * (U + 1) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          exact ⟨by omega, by omega⟩
        · exact Or.inl hacc
      · exact Or.inr h2

/-- Specification of `collectXFastEntries`: produces a duplicate-free list of at most `3 * k`
entries in deterministic `O(k)` steps (when `k ≥ yFastBits U`), encoding the exact X-fast
`(depth, prefix) ↦ (minBlock, maxBlock)` map. -/
theorem collectXFastEntries_spec {U : ℕ} {β : Type} (items : Array (Fin U × β))
    (hsort : ∀ i j (hi : i < items.size) (hj : j < items.size),
      i < j → (items[i]'hi).1 < (items[j]'hj).1) :
    let res := collectXFastEntries items
    (res.val.map Prod.fst).Nodup ∧
    res.val.length ≤ 3 * items.size ∧
    res.cost ≤ 27 * items.size + 4 ∧
    (yFastBits U ≤ items.size →
      ∀ (d : FKSDict ((yFastBits U + 1) * (U + 1)) (ℕ × ℕ)),
        d.Valid res.val → XFastSpec items d) := by
  let k := items.size
  let B := yFastBits U
  have hB := one_le_yFastBits U
  unfold collectXFastEntries
  by_cases hkb : items.size < yFastBits U
  · simp only [hkb, ↓reduceIte, CostM.val_charge, CostM.cost_charge, List.map_nil,
      List.nodup_nil, List.length_nil]
    exact ⟨trivial, by omega, by omega, fun h => by omega⟩
  · simp only [hkb, ↓reduceIte]
    have hk_pos : 0 < k := by omega
    have hget0 : items[0]? = some (items[0]'hk_pos) := Array.getElem?_eq_getElem hk_pos
    rw [hget0]
    let g := yFastNumBlocks U k
    have hg_pos : 0 < g := by
      dsimp only [g]; unfold yFastNumBlocks
      exact Nat.div_pos (by omega) (by omega)
    have hBg_le : (B + 1) * g ≤ 3 * k := by
      have h1 : B * g ≤ k + B - 1 := by
        dsimp only [g]; unfold yFastNumBlocks; exact Nat.mul_div_le (k + B - 1) B
      have h2 : g ≤ k := by
        dsimp only [g]; unfold yFastNumBlocks
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have hmul : k ≤ yFastBits U * k := by simpa only [one_mul] using Nat.mul_le_mul_right k hB
        omega
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hloop : ∀ d acc (hd : d ≤ B + 1),
        (acc.map Prod.fst).Nodup →
        (∀ e ∈ acc, e.1.val < d * (U + 1)) →
        (∀ d' (hd' : d' < d),
          (∀ e ∈ acc, d' * (U + 1) ≤ e.1.val ∧ e.1.val < (d' + 1) * (U + 1) →
            ∃ p < U + 1, e.1.val = d' * (U + 1) + p ∧
              e.2.1 ≤ e.2.2 ∧ e.2.2 < g ∧
              ∀ t (ht : t < g),
                (items[t * B]'(yFast_block_mul_lt (by omega))).1.val / 2 ^ (B - d') = p ↔
                  e.2.1 ≤ t ∧ t ≤ e.2.2) ∧
          (∀ q : Fin U,
            (∃ t, ∃ (ht : t < g),
              (items[t * B]'(yFast_block_mul_lt (by omega))).1.val / 2 ^ (B - d') =
                q.val / 2 ^ (B - d')) →
            ∃ e ∈ acc, e.1 = xFastKey U d' (by omega) q)) →
        let out := collectXFastLoop items g (items[0]'hk_pos).1 d acc
        out.val.length ≤ acc.length + (B + 1 - d) * g ∧
        out.cost ≤ (B + 1 - d) * (4 * g + 5) + 1 ∧
        (out.val.map Prod.fst).Nodup ∧
        (∀ d' (hd' : d' ≤ B),
          (∀ e ∈ out.val, d' * (U + 1) ≤ e.1.val ∧ e.1.val < (d' + 1) * (U + 1) →
            ∃ p < U + 1, e.1.val = d' * (U + 1) + p ∧
              e.2.1 ≤ e.2.2 ∧ e.2.2 < g ∧
              ∀ t (ht : t < g),
                (items[t * B]'(yFast_block_mul_lt (by omega))).1.val / 2 ^ (B - d') = p ↔
                  e.2.1 ≤ t ∧ t ≤ e.2.2) ∧
          (∀ q : Fin U,
            (∃ t, ∃ (ht : t < g),
              (items[t * B]'(yFast_block_mul_lt (by omega))).1.val / 2 ^ (B - d') =
                q.val / 2 ^ (B - d')) →
            ∃ e ∈ out.val, e.1 = xFastKey U d' hd' q)) := by
      intro d
      induction hrem : B + 1 - d generalizing d with
      | zero =>
        intro acc hd hnd _ hspec
        have hdeq : d = B + 1 := by omega
        subst hdeq
        unfold collectXFastLoop
        have hnot : ¬ B + 1 ≤ yFastBits U := by dsimp only [B]; omega
        simp only [hnot, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
          Nat.zero_mul, Nat.add_zero]
        exact ⟨le_rfl, by omega, hnd, fun d' hd' => hspec d' (by omega)⟩
      | succ rem ih =>
        intro acc hd hnd hlt_acc hspec
        have hdB : d ≤ yFastBits U := by dsimp only [B] at hd hrem ⊢; omega
        unfold collectXFastLoop
        simp only [hdB, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
          CostM.cost_bind, CostM.cost_charge]
        set pref0 := (items[0]'hk_pos).1.val / 2 ^ (B - d)
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
          collectDepthEntriesLoop_spec items hsort d hdB g rfl 1 pref0 0 0 (items[0]'hk_pos).1 acc
            le_rfl hg_pos le_rfl rfl rfl
            (fun t ht => by
              have ht0 : t = 0 := by omega
              subst ht0
              simp only [Nat.zero_mul, Nat.zero_le, iff_true]; rfl)
            (fun e he => lt_of_lt_of_le (hlt_acc e he) (Nat.le_add_right _ _))
            (fun e he hge => False.elim (not_lt_of_ge hge (hlt_acc e he)))
            (fun p hp ⟨t, ht, hpt⟩ => by
              have ht0 : t = 0 := by omega
              subst ht0
              simp only [Nat.zero_mul] at hpt
              dsimp only [pref0, B] at hp
              omega)
            hnd
        set acc' := (collectDepthEntriesLoop items d hdB g 1 pref0 0 0 (items[0]'hk_pos).1 acc).val
        have hspec' : ∀ d' (hd' : d' < d + 1),
            (∀ e ∈ acc', d' * (U + 1) ≤ e.1.val ∧ e.1.val < (d' + 1) * (U + 1) →
              ∃ p < U + 1, e.1.val = d' * (U + 1) + p ∧
                e.2.1 ≤ e.2.2 ∧ e.2.2 < g ∧
                ∀ t (ht : t < g),
                  (items[t * B]'(yFast_block_mul_lt (by omega))).1.val / 2 ^ (B - d') = p ↔
                    e.2.1 ≤ t ∧ t ≤ e.2.2) ∧
            (∀ q : Fin U,
              (∃ t, ∃ (ht : t < g),
                (items[t * B]'(yFast_block_mul_lt (by omega))).1.val / 2 ^ (B - d') =
                  q.val / 2 ^ (B - d')) →
              ∃ e ∈ acc', e.1 = xFastKey U d' (by omega) q) := by
          intro d' hd'
          by_cases hd'd : d' < d
          · refine ⟨fun e he hrange => ?_, fun q hq => ?_⟩
            · rcases r6 e he with heacc | hnew
              · exact (hspec d' hd'd).1 e heacc hrange
              · exfalso
                have hle : (d' + 1) * (U + 1) ≤ d * (U + 1) :=
                  Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hd'd)
                omega
            · obtain ⟨e, he, heq⟩ := (hspec d' hd'd).2 q hq
              exact ⟨e, r4 e he, heq⟩
          · have hdeq : d' = d := by omega
            subst hdeq
            exact ⟨fun e he hrange => r7 e he hrange.1, r8⟩
        obtain ⟨o1, o2, o3, o4⟩ := ih (d + 1) (by omega) acc' (by omega) r3 r5 hspec'
        refine ⟨?_, ?_, o3, o4⟩
        · rw [Nat.add_mul rem 1 g, Nat.one_mul]
          omega
        · rw [Nat.add_mul rem 1 (4 * g + 5), Nat.one_mul]
          omega
    obtain ⟨hlen, hcost, hnd, hspec⟩ :=
      hloop 0 [] (Nat.zero_le _) List.nodup_nil (fun _ h => (by cases h))
        (fun _ h => (by omega))
    simp only [List.length_nil, Nat.zero_add, Nat.sub_zero] at hlen hcost
    refine ⟨hnd, le_trans hlen hBg_le, ?_, fun _ dict hdict => ?_⟩
    · have h1 : (B + 1) * (4 * g + 5) = 4 * ((B + 1) * g) + 5 * (B + 1) := by ring
      have h2 : B + 1 ≤ 2 * k := by omega
      dsimp only [k, B, g] at hcost h1 h2 hBg_le ⊢
      omega
    · intro d hd q
      obtain ⟨_, hlook, _⟩ := hdict
      rw [hlook (xFastKey U d hd q)]
      set res := (collectXFastLoop items g (items[0]'hk_pos).1 0 []).val
      cases hfind : res.find? (fun kv => decide (kv.1 = xFastKey U d hd q)) with
      | some kv =>
        simp only [Option.map_some]
        have hkv_mem : kv ∈ res := List.mem_of_find?_eq_some hfind
        have hkv_key : kv.1 = xFastKey U d hd q := by simpa using List.find?_some hfind
        have hkv_val : kv.1.val = d * (U + 1) + q.val / 2 ^ (B - d) := by
          rw [hkv_key]; rfl
        have hq_div : q.val / 2 ^ (B - d) < U + 1 :=
          lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_succ_of_lt q.isLt)
        have hrange : d * (U + 1) ≤ kv.1.val ∧ kv.1.val < (d + 1) * (U + 1) := by
          rw [hkv_val, Nat.add_mul, Nat.one_mul]
          exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hq_div _⟩
        obtain ⟨p, hp_lt, hp_eq, h1, h2, h3⟩ := (hspec d hd).1 kv hkv_mem hrange
        have hp_q : p = q.val / 2 ^ (B - d) := by omega
        subst hp_q
        exact ⟨h1, h2, fun b hb => h3 b hb⟩
      | none =>
        simp only [Option.map_none]
        intro b hb heq
        obtain ⟨e, he_mem, he_key⟩ := (hspec d hd).2 q ⟨b, hb, heq⟩
        have hnone := List.find?_eq_none.mp hfind e he_mem
        simp [he_key] at hnone

/-- Exact correctness, `O(log log U)` worst-case step bound, and exact bridge to
`Cslib.DataStructure.OrderedSet.predecessor` for `YFastTrie.predecessor`. -/
theorem YFastTrie.predecessor_spec {U : ℕ} {β : Type}
    {t : YFastTrie U β} {items : Array (Fin U × β)}
    (hval : t.Valid items) (q : Fin U) :
    let res := t.predecessor q
    res.cost ≤ 14 * (Nat.log 2 (yFastBits U) + 1) + 12 ∧
    (match res.val with
     | none => ∀ i (hi : i < items.size), q < (items[i]'hi).1
     | some kv =>
       ∃ (i : ℕ) (hi : i < items.size), items[i]'hi = kv ∧ kv.1 ≤ q ∧
         ∀ j (hj : j < items.size), (items[j]'hj).1 ≤ q → j ≤ i) ∧
    (res.val.map (fun kv => kv.1.val) =
      Cslib.DataStructure.OrderedSet.predecessor
        (items.toList.map (fun kv => kv.1.val)).toFinset (q.val + 1)) := by
  obtain ⟨hitems, hsort, hxfast, _⟩ := hval
  have hB := one_le_yFastBits U
  let k := items.size
  let B := yFastBits U
  have hmain : (t.predecessor q).cost ≤ 14 * (Nat.log 2 B + 1) + 12 ∧
      match (t.predecessor q).val with
      | none => ∀ i (hi : i < k), q < (items[i]'hi).1
      | some kv =>
        ∃ (i : ℕ) (hi : i < k), items[i]'hi = kv ∧ kv.1 ≤ q ∧
          ∀ j (hj : j < k), (items[j]'hj).1 ≤ q → j ≤ i := by
    unfold YFastTrie.predecessor
    rw [hitems]
    by_cases hk0 : items.size = 0
    · simp only [hk0, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
      exact ⟨by omega, fun i hi => by omega⟩
    · simp only [hk0, ↓reduceIte]
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hget0 : items[0]? = some (items[0]'hk_pos) := Array.getElem?_eq_getElem hk_pos
      rw [hget0]
      by_cases hq0 : q < (items[0]'hk_pos).1
      · simp only [hq0, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
        refine ⟨by omega, fun i hi => ?_⟩
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · exact hq0
        · exact lt_trans hq0 (hsort 0 i hk_pos hi hipos)
      · simp only [hq0, ↓reduceIte]
        have h0_le_q : (items[0]'hk_pos).1 ≤ q := le_of_not_gt hq0
        by_cases hkb : items.size < yFastBits U
        · simp only [hkb, ↓reduceIte, CostM.val_bind, CostM.val_charge,
            CostM.cost_bind, CostM.cost_charge]
          obtain ⟨r1, r2, r3, r4, r5⟩ :=
            binSearchPred_spec items hsort q (k - 1) 0 (k - 1) (Nat.sub_zero _) (Nat.zero_le _)
              (by omega) h0_le_q
          set idx := (binSearchPred items q 0 (k - 1)).val
          have hidx_lt : idx < k := by omega
          rw [Array.getElem?_eq_getElem hidx_lt]
          have hlog : Nat.log 2 (k - 1) ≤ Nat.log 2 B := Nat.log_mono_right (b := 2) (by omega)
          refine ⟨by dsimp only [k, B] at r5 hlog ⊢; omega,
            idx, hidx_lt, rfl, r3, fun j hj hqj => ?_⟩
          by_contra hgt
          have := r4 j (by omega) (by omega)
          exact not_lt_of_ge hqj this
        · simp only [hkb, ↓reduceIte, CostM.val_bind, CostM.cost_bind]
          have hBk : B ≤ k := Nat.le_of_not_lt hkb
          have hxf := hxfast hBk
          let g := yFastNumBlocks U k
          have hg_pos : 0 < g := by
            dsimp only [g]; unfold yFastNumBlocks
            exact Nat.div_pos (by omega) (by omega)
          have hdiv0 : ∀ x : Fin U, x.val / 2 ^ B = 0 := fun x =>
            Nat.div_eq_of_lt (lt_two_pow_yFastBits x)
          have hlook0 : (t.xfast.lookup (xFastKey U 0 (Nat.zero_le _) q)).val =
              some (0, g - 1) := by
            have hspec0 := hxf 0 (Nat.zero_le _) q
            cases h0 : (t.xfast.lookup (xFastKey U 0 (Nat.zero_le _) q)).val with
            | none =>
              rw [h0] at hspec0
              exfalso
              have := hspec0 0 hg_pos
              simp only [Nat.sub_zero] at this
              exact this (by rw [hdiv0, hdiv0])
            | some p =>
              rw [h0] at hspec0
              obtain ⟨h1, h2, hiff⟩ := hspec0
              have hg_eq : yFastNumBlocks U items.size = g := rfl
              rw [hg_eq] at h2
              have hb0 := (hiff 0 hg_pos).mp (by simp only [Nat.sub_zero]; rw [hdiv0, hdiv0])
              have hbg := (hiff (g - 1) (by rw [hg_eq]; omega)).mp
                (by simp only [Nat.sub_zero]; rw [hdiv0, hdiv0])
              congr 1; ext <;> omega
          obtain ⟨hd, _, hd_le, hlook_d, hlook_d1, hxd_cost⟩ :=
            xFastDepthSearch_spec t.xfast q B 0 B le_rfl (0, g - 1) (Nat.sub_zero _)
              (Nat.zero_le _) hlook0 (fun h => by omega)
          generalize hresD : (xFastDepthSearch t.xfast q 0 B le_rfl (0, g - 1)).val = resD
            at hd hd_le hlook_d hlook_d1
          rcases resD with ⟨d, bMin, bMax⟩
          dsimp only at hd hd_le hlook_d hlook_d1
          have hspecD := hxf d hd q
          rw [hlook_d] at hspecD
          obtain ⟨hbm_le, hbm_lt, hiffD⟩ := hspecD
          have hg_eq : yFastNumBlocks U items.size = g := rfl
          rw [hg_eq] at hbm_lt
          set bStar :=
            if d = B then bMin
            else if (q.val / 2 ^ (B - 1 - d)) % 2 = 1 then bMax
            else bMin - 1
          have hbStar_lt_raw : bStar < yFastNumBlocks U items.size := by
            rw [hg_eq]; dsimp only [bStar]; split_ifs <;> omega
          have hbStar_spec : bStar < g ∧
              (items[bStar * B]'(yFast_block_mul_lt hbStar_lt_raw)).1 ≤ q ∧
              ∀ b (hb : b < g), bStar < b →
                q < (items[b * B]'(yFast_block_mul_lt hb)).1 := by
            by_cases hdB : d = B
            · simp only [bStar, hdB, ↓reduceIte]
              have hbMin_lt : bMin < yFastNumBlocks U items.size := by rw [hg_eq]; omega
              have hrep_eq : (items[bMin * B]'(yFast_block_mul_lt hbMin_lt)).1 = q := by
                have h1 := (hiffD bMin hbMin_lt).mpr ⟨le_rfl, hbm_le⟩
                have hsub : yFastBits U - d = 0 := by dsimp only [B] at hdB; omega
                simp only [hsub, Nat.pow_zero, Nat.div_one] at h1
                exact Fin.ext h1
              refine ⟨by omega, le_of_eq hrep_eq, fun b hb hlt => ?_⟩
              rw [← hrep_eq]
              exact hsort _ _ _ _ (Nat.mul_lt_mul_of_pos_right hlt (by omega))
            · simp only [bStar, hdB, ↓reduceIte]
              have hd1 : d + 1 ≤ B := by omega
              have hspecD1 := hxf (d + 1) hd1 q
              rw [hlook_d1 hd1] at hspecD1
              have hdiv_step : ∀ x : ℕ,
                  x / 2 ^ (B - d) = (x / 2 ^ (B - 1 - d)) / 2 := by
                intro x
                rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
                congr 2; omega
              have hbit_ne : ∀ b (hb : b < g), bMin ≤ b → b ≤ bMax →
                  (items[b * B]'(yFast_block_mul_lt hb)).1.val / 2 ^ (B - 1 - d) ≠
                    q.val / 2 ^ (B - 1 - d) := by
                intro b hb h1 h2
                have hne := hspecD1 b hb
                rwa [show B - (d + 1) = B - 1 - d by omega] at hne
              have hbit_cmp : ∀ b (hb : b < g), bMin ≤ b → b ≤ bMax →
                  ((q.val / 2 ^ (B - 1 - d)) % 2 = 1 →
                    (items[b * B]'(yFast_block_mul_lt hb)).1 < q) ∧
                  ((q.val / 2 ^ (B - 1 - d)) % 2 ≠ 1 →
                    q < (items[b * B]'(yFast_block_mul_lt hb)).1) := by
                intro b hb h1 h2
                set x := (items[b * B]'(yFast_block_mul_lt hb)).1.val
                have hsame : x / 2 ^ (B - d) = q.val / 2 ^ (B - d) := (hiffD b hb).mpr ⟨h1, h2⟩
                have hne : x / 2 ^ (B - 1 - d) ≠ q.val / 2 ^ (B - 1 - d) := hbit_ne b hb h1 h2
                rw [hdiv_step x, hdiv_step q.val] at hsame
                have hx_dm := Nat.div_add_mod (x / 2 ^ (B - 1 - d)) 2
                have hq_dm := Nat.div_add_mod (q.val / 2 ^ (B - 1 - d)) 2
                have hpow_pos : 0 < 2 ^ (B - 1 - d) := Nat.pow_pos (by decide)
                constructor
                · intro hq1
                  have hlt_div : x / 2 ^ (B - 1 - d) < q.val / 2 ^ (B - 1 - d) := by omega
                  have hmul := Nat.mul_le_mul_left (2 ^ (B - 1 - d)) (Nat.succ_le_of_lt hlt_div)
                  rw [Nat.mul_succ] at hmul
                  have h1 := Nat.div_add_mod x (2 ^ (B - 1 - d))
                  have h2 := Nat.div_add_mod q.val (2 ^ (B - 1 - d))
                  have hmod_lt := Nat.mod_lt x hpow_pos
                  change x < q.val
                  omega
                · intro hq0
                  have hlt_div : q.val / 2 ^ (B - 1 - d) < x / 2 ^ (B - 1 - d) := by omega
                  have hmul := Nat.mul_le_mul_left (2 ^ (B - 1 - d)) (Nat.succ_le_of_lt hlt_div)
                  rw [Nat.mul_succ] at hmul
                  have h1 := Nat.div_add_mod x (2 ^ (B - 1 - d))
                  have h2 := Nat.div_add_mod q.val (2 ^ (B - 1 - d))
                  have hmod_lt := Nat.mod_lt q.val hpow_pos
                  change q.val < x
                  omega
              by_cases hqbit : (q.val / 2 ^ (B - 1 - d)) % 2 = 1
              · simp only [hqbit, ↓reduceIte]
                refine ⟨hbm_lt, le_of_lt ((hbit_cmp bMax hbm_lt hbm_le le_rfl).1 hqbit),
                  fun b hb hlt => ?_⟩
                have hgt_pref : q.val / 2 ^ (B - d) <
                    (items[b * B]'(yFast_block_mul_lt hb)).1.val / 2 ^ (B - d) := by
                  have hne_p : (items[b * B]'(yFast_block_mul_lt hb)).1.val / 2 ^ (B - d) ≠
                      q.val / 2 ^ (B - d) := fun heq => by
                    have := (hiffD b hb).mp heq; omega
                  have hle_p : q.val / 2 ^ (B - d) ≤
                      (items[b * B]'(yFast_block_mul_lt hb)).1.val / 2 ^ (B - d) := by
                    rw [← (hiffD bMax hbm_lt).mpr ⟨hbm_le, le_rfl⟩]
                    exact Nat.div_le_div_right (le_of_lt
                      (hsort _ _ _ _ (Nat.mul_lt_mul_of_pos_right hlt (by omega))))
                  omega
                have hpow_pos : 0 < 2 ^ (B - d) := Nat.pow_pos (by decide)
                have hmul := Nat.mul_le_mul_left (2 ^ (B - d)) (Nat.succ_le_of_lt hgt_pref)
                rw [Nat.mul_succ] at hmul
                have h1 := Nat.div_add_mod q.val (2 ^ (B - d))
                have h2 := Nat.div_add_mod
                  (items[b * B]'(yFast_block_mul_lt hb)).1.val (2 ^ (B - d))
                have hmod_lt := Nat.mod_lt q.val hpow_pos
                change q.val < (items[b * B]'(yFast_block_mul_lt hb)).1.val
                omega
              · simp only [hqbit, ↓reduceIte]
                have hbMin_lt : bMin < yFastNumBlocks U items.size := by rw [hg_eq]; omega
                have hq_lt_bMin : q < (items[bMin * B]'(yFast_block_mul_lt hbMin_lt)).1 :=
                  (hbit_cmp bMin (by omega) le_rfl hbm_le).2 hqbit
                have hbMin_pos : 0 < bMin := by
                  by_contra h0
                  have h0eq : bMin = 0 := by omega
                  subst h0eq
                  simp only [Nat.zero_mul] at hq_lt_bMin
                  exact not_lt_of_ge h0_le_q hq_lt_bMin
                refine ⟨by omega, ?_, fun b hb hlt => ?_⟩
                · have hb1_lt : bMin - 1 < yFastNumBlocks U items.size := by rw [hg_eq]; omega
                  have hne_p : (items[(bMin - 1) * B]'(yFast_block_mul_lt hb1_lt)).1.val /
                      2 ^ (B - d) ≠ q.val / 2 ^ (B - d) := fun heq => by
                    have := (hiffD (bMin - 1) hb1_lt).mp heq; omega
                  have hle_p : (items[(bMin - 1) * B]'(yFast_block_mul_lt hb1_lt)).1.val /
                      2 ^ (B - d) ≤ q.val / 2 ^ (B - d) := by
                    rw [← (hiffD bMin hbMin_lt).mpr ⟨le_rfl, hbm_le⟩]
                    exact Nat.div_le_div_right (le_of_lt
                      (hsort _ _ _ _ (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))))
                  have hlt_p : (items[(bMin - 1) * B]'(yFast_block_mul_lt hb1_lt)).1.val /
                      2 ^ (B - d) < q.val / 2 ^ (B - d) := lt_of_le_of_ne hle_p hne_p
                  have hpow_pos : 0 < 2 ^ (B - d) := Nat.pow_pos (by decide)
                  have hmul := Nat.mul_le_mul_left (2 ^ (B - d)) (Nat.succ_le_of_lt hlt_p)
                  rw [Nat.mul_succ] at hmul
                  have h1 := Nat.div_add_mod
                    (items[(bMin - 1) * B]'(yFast_block_mul_lt hb1_lt)).1.val (2 ^ (B - d))
                  have h2 := Nat.div_add_mod q.val (2 ^ (B - d))
                  have hmod_lt := Nat.mod_lt
                    (items[(bMin - 1) * B]'(yFast_block_mul_lt hb1_lt)).1.val hpow_pos
                  change (items[(bMin - 1) * B]'(yFast_block_mul_lt hb1_lt)).1.val ≤ q.val
                  omega
                · have hle_bMin : bMin ≤ b := by omega
                  rcases eq_or_lt_of_le hle_bMin with rfl | hlt_bMin
                  · exact hq_lt_bMin
                  · exact lt_trans hq_lt_bMin
                      (hsort _ _ _ _ (Nat.mul_lt_mul_of_pos_right hlt_bMin (by omega)))
          obtain ⟨hbStar_lt, hbStar_le_q, hbStar_gt⟩ := hbStar_spec
          set lo := bStar * B
          set hi := min ((bStar + 1) * B - 1) (k - 1)
          have hlo_lt : lo < k := yFast_block_mul_lt hbStar_lt
          have hlo_le_hi : lo ≤ hi := by
            simp only [lo, hi, le_min_iff]
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hhi_lt : hi < k := by
            simp only [hi]; have := Nat.min_le_right ((bStar + 1) * B - 1) (k - 1); omega
          have hdist_le : hi - lo ≤ B := by
            have h1 : hi ≤ (bStar + 1) * B - 1 := Nat.min_le_left _ _
            rw [Nat.add_mul, Nat.one_mul] at h1
            dsimp only [lo]; omega
          obtain ⟨r1, r2, r3, r4, r5⟩ :=
            binSearchPred_spec items hsort q (hi - lo) lo hi rfl hlo_le_hi hhi_lt hbStar_le_q
          set idx := (binSearchPred items q lo hi).val
          have hidx_lt : idx < k := by omega
          simp only [CostM.val_charge, CostM.cost_charge]
          rw [Array.getElem?_eq_getElem hidx_lt]
          have hlog_hi : Nat.log 2 (hi - lo) ≤ Nat.log 2 B := Nat.log_mono_right (b := 2) hdist_le
          refine ⟨by dsimp only [k, B, g, lo, hi, bStar] at hxd_cost r5 hlog_hi ⊢; omega,
            idx, hidx_lt, rfl, r3, fun j hj hqj => ?_⟩
          by_contra hgt
          by_cases hjhi : j ≤ hi
          · exact not_lt_of_ge hqj (r4 j hjhi (by omega))
          · have hj_ge : (bStar + 1) * B ≤ j := by
              have : hi = (bStar + 1) * B - 1 := by
                simp only [hi]
                have : (bStar + 1) * B - 1 ≤ k - 1 := by omega
                exact Nat.min_eq_left this
              omega
            have hb1_lt : bStar + 1 < g := by
              dsimp only [g]; unfold yFastNumBlocks
              have h1 : (bStar + 1) * B < k := by omega
              have h2 : (bStar + 2) * B ≤ k + B - 1 := by
                rw [Nat.add_mul] at h1 ⊢; omega
              have hdiv := (Nat.le_div_iff_mul_le (by omega)).mpr h2
              dsimp only [B] at hdiv ⊢
              omega
            have hq_lt_next := hbStar_gt (bStar + 1) hb1_lt (Nat.lt_succ_self _)
            rcases eq_or_lt_of_le hj_ge with rfl | hj_gt
            · exact not_lt_of_ge hqj hq_lt_next
            · exact not_lt_of_ge hqj (lt_trans hq_lt_next (hsort _ _ _ _ hj_gt))
  refine ⟨hmain.1, hmain.2, ?_⟩
  have hmem_finset : ∀ v : ℕ, v ∈ (items.toList.map (fun kv => kv.1.val)).toFinset ↔
      ∃ (i : ℕ) (hi : i < k), (items[i]'hi).1.val = v := by
    intro v
    rw [List.mem_toFinset, List.mem_map]
    simp only [List.mem_iff_getElem, Array.length_toList, Array.getElem_toList]
    constructor
    · rintro ⟨kv, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨items[i]'hi, ⟨i, hi, rfl⟩, rfl⟩
  cases hres : (t.predecessor q).val with
  | none =>
    simp only [Option.map_none]
    symm
    rw [Cslib.DataStructure.OrderedSet.predecessor_eq_none_iff]
    intro b hb
    obtain ⟨i, hi, rfl⟩ := (hmem_finset b).mp hb
    have hlt := hmain.2
    rw [hres] at hlt
    have := hlt i hi
    exact Nat.succ_le_of_lt this
  | some kv =>
    simp only [Option.map_some]
    symm
    rw [Cslib.DataStructure.OrderedSet.predecessor_eq_some_iff]
    have hspec := hmain.2
    rw [hres] at hspec
    obtain ⟨i, hi, hget, hle, hmax⟩ := hspec
    refine ⟨(hmem_finset kv.1.val).mpr ⟨i, hi, by rw [hget]⟩, Nat.lt_succ_of_le hle,
      fun b hb hblt => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (hmem_finset b).mp hb
    have hj_le_i : j ≤ i := hmax j hj (Nat.le_of_lt_succ hblt)
    rcases eq_or_lt_of_le hj_le_i with rfl | hji
    · rw [hget]
    · have hlt := hsort j i hj hi hji
      rw [hget] at hlt
      exact le_of_lt hlt

/-- **Las Vegas Static `y`-Fast Trie Construction**: collecting the `≤ 3 * k` X-fast entries takes
`≤ 27 * k + 4` deterministic steps; building the single `FKSDict` takes `≤ 6 * k + 2` expected
seed draws and `≤ 12 * k` expected hash evaluations (`O(k)` expected time), fails with probability
`≤ (3 * k + 2) * 2⁻¹ ^ fuel`, and every returned description materializes in `≤ 54 * k + 14`
deterministic steps to a valid `O(k)`-space (`≤ 40 * k + 12` words) `YFastTrie`. -/
theorem buildYFastTrie_lasVegas_spec {U : ℕ} {β : Type} (fuel : ℕ)
    (items : Array (Fin U × β))
    (hsort : ∀ i j (hi : i < items.size) (hj : j < items.size),
      i < j → (items[i]'hi).1 < (items[j]'hj).1) :
    let entriesRes := collectXFastEntries items
    let F := carterWegmanFamily ((yFastBits U + 1) * (U + 1))
    let keys := entriesRes.val.map Prod.fst
    entriesRes.cost ≤ 27 * items.size + 4 ∧
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.drawCost
      (PerfectHashing.build F fuel keys) ≤ 2 * ((3 * items.size + 2 : ℕ) : ℝ≥0∞) ∧
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.evalCost
      (PerfectHashing.build F fuel keys) ≤ 12 * (items.size : ℝ≥0∞) ∧
    OracleComp.evalWith (PerfectHashing.answer F)
      (PerfectHashing.build F fuel keys) none ≤
      ((3 * items.size + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ fuel ∧
    ∀ D, some D ∈ (OracleComp.evalWith (PerfectHashing.answer F)
      (PerfectHashing.build F fuel keys)).support →
      let mat := materializeFKSDict D entriesRes.val
      (⟨items, mat.val⟩ : YFastTrie U β).Valid items ∧
      mat.cost ≤ 54 * items.size + 14 := by
  obtain ⟨hnd, hlen, hcost, hxf_of_valid⟩ := collectXFastEntries_spec items hsort
  obtain ⟨hdraw, heval, hfail, hmat⟩ :=
    buildFKSDict_lasVegas_spec fuel (collectXFastEntries items).val hnd
  refine ⟨hcost, ?_, ?_, ?_, fun D hD => ?_⟩
  · refine le_trans hdraw ?_
    gcongr
    exact_mod_cast (show (collectXFastEntries items).val.length - 1 ≤ 3 * items.size by omega)
  · refine le_trans heval ?_
    calc 4 * ((collectXFastEntries items).val.length : ℝ≥0∞)
        ≤ 4 * ((3 * items.size : ℕ) : ℝ≥0∞) := by gcongr
      _ = 12 * (items.size : ℝ≥0∞) := by push_cast; ring
  · refine le_trans hfail ?_
    gcongr
    exact_mod_cast (show (collectXFastEntries items).val.length - 1 ≤ 3 * items.size by omega)
  · obtain ⟨hvalid_d, hmat_cost⟩ := hmat D hD
    refine ⟨⟨rfl, hsort, fun hBk => hxf_of_valid hBk _ hvalid_d, ?_⟩, by omega⟩
    unfold YFastTrie.wordSpace
    dsimp only
    have hsp := hvalid_d.2.2
    omega

/-- Existence of a valid `O(k)`-space static `YFastTrie` for any strictly sorted `items`. -/
theorem exists_valid_yFastTrie {U : ℕ} {β : Type} (items : Array (Fin U × β))
    (hsort : ∀ i j (hi : i < items.size) (hj : j < items.size),
      i < j → (items[i]'hi).1 < (items[j]'hj).1) :
    ∃ t : YFastTrie U β, t.Valid items := by
  obtain ⟨hnd, hlen, _, hxf_of_valid⟩ := collectXFastEntries_spec items hsort
  obtain ⟨d, hd_val⟩ := exists_valid_fksDict (collectXFastEntries items).val hnd
  refine ⟨⟨items, d⟩, rfl, hsort, fun hBk => hxf_of_valid hBk d hd_val, ?_⟩
  unfold YFastTrie.wordSpace
  dsimp only
  have hsp := hd_val.2.2
  omega

end Papers.arxiv_2508_05124
