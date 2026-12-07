module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Navarro, Francisco Olivares,
   "Optimal-Time Contextual Pattern Matching in Compressed Space", arXiv:2606.31030,
   https://arxiv.org/abs/2606.31030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31030.HashTableProg
public import CslibFrontier.DataStructure.FusionTree.WordRAM.Query
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Space Distance-Sensitive Predecessor Structure (Mathematical Core)

Given a strictly increasing array of `L` unsigned `w`-bit keys `keys` (`4 ≤ w`, `6 * L ≤ 2 ^ w`),
this module constructs a static linear-space (`≤ 380 * L + 40` words) predecessor data structure
answering finger queries `(t, j₀)` with `t ≤ keys[j₀]` in `O(1 + log log(keys[j₀] - t + 2))` time:

* When `L ≤ w`, the structure stores a single static fusion tree on `keys` (`O(1)` query time) and
  one FKS table mapping keys to array indices.
* When `L > w`, `keys` is partitioned into `L' = ⌈L / w⌉` blocks of size `≤ w` with minima
  `r_b = keys[b * w]`. Each block holds a size-`≤ w` fusion tree (`O(1)` query time), and for each
  shift `h ∈ {0, ..., w}` an FKS table `H_h` maps every occurring prefix `r_b >>> h` to its exact
  block-index interval `[b_min, b_max]`. Given finger `j₀` (`b₀ = j₀ / w`), either `r_{b₀} ≤ t`
  (block `b₀` answers immediately) or `Δ = r_{b₀} - t ≤ keys[j₀] - t` yields `k = Nat.log2 Δ + 1`,
  and binary search on `h ∈ [0, k]` finds the exact answer block `b*` in `O(log(k + 1))` FKS probes.

## Main definitions

* `Papers.arxiv_2606_31030.DistPred.predIndex`: inclusive predecessor index specification.
* `Papers.arxiv_2606_31030.DistPred.numBlocks`, `blockKeys`, `blockMin`: `w`-sized blocks.
* `Papers.arxiv_2606_31030.DistPred.prefixEntries`, `keyToIdxEntries`: FKS table entry lists.
* `Papers.arxiv_2606_31030.DistPred.Structure`: static data structure descriptor and word span.

## Main results

* `Papers.arxiv_2606_31030.DistPred.exists_structure`: existence with linear span
  `≤ 380 * keys.length + 40` words.
* `Papers.arxiv_2606_31030.DistPred.block_answer_*`: complete branch correctness lemmas for
  finger-guided block identification and binary search on prefix tables.
-/

public section

namespace Papers.arxiv_2606_31030.DistPred

open Cslib.WordRAM Cslib.DataStructure.FusionTree Cslib.DataStructure.FusionTree.WordRAM
open Papers.arxiv_2606_31030.FKS Finset

/-! ## Inclusive predecessor specification -/

/-- Inclusive predecessor index in `keys`: the largest `i < keys.length` with `keys[i] ≤ t`,
or `none` if every key is strictly greater than `t`. -/
def predIndex (keys : List ℕ) (t : ℕ) : Option ℕ :=
  ((List.range keys.length).filter fun i =>
    if h : i < keys.length then decide (keys[i] ≤ t) else false).getLast?

private theorem keys_strictMono {keys : List ℕ} (hsort : keys.Pairwise (· < ·))
    {i j : ℕ} (hij : i < j) (hj : j < keys.length) :
    keys[i]'(lt_trans hij hj) < keys[j] :=
  List.pairwise_iff_getElem.mp hsort i j (lt_trans hij hj) hj hij

theorem keys_mono {keys : List ℕ} (hsort : keys.Pairwise (· < ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < keys.length) :
    keys[i]'(lt_of_le_of_lt hij hj) ≤ keys[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (keys_strictMono hsort hlt hj)

theorem keys_getElem_inj {keys : List ℕ} (hsort : keys.Pairwise (· < ·))
    {i j : ℕ} (hi : i < keys.length) (hj : j < keys.length) (heq : keys[i] = keys[j]) :
    i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (keys_strictMono hsort hlt hj))
  · rfl
  · exact absurd heq.symm (ne_of_lt (keys_strictMono hsort hgt hi))

private theorem filter_range_pairwise (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).Pairwise (· < ·) :=
  List.Pairwise.filter p List.pairwise_lt_range

theorem predIndex_eq_some_iff {keys : List ℕ} {t i : ℕ} :
    predIndex keys t = some i ↔
      ∃ hi : i < keys.length, keys[i] ≤ t ∧ ∀ j (hj : j < keys.length), keys[j] ≤ t → j ≤ i := by
  unfold predIndex
  set L := (List.range keys.length).filter fun idx =>
    if h : idx < keys.length then decide (keys[idx] ≤ t) else false
  have hmem_iff : ∀ idx, idx ∈ L ↔ ∃ h : idx < keys.length, keys[idx] ≤ t := by
    intro idx
    simp only [L, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hidx, hp⟩
      rw [dite_eq_left hidx, decide_eq_true_eq] at hp
      exact ⟨hidx, hp⟩
    · rintro ⟨hidx, hle⟩
      exact ⟨hidx, by rw [dite_eq_left hidx, decide_eq_true_eq]; exact hle⟩
  have hpw : L.Pairwise (· < ·) := filter_range_pairwise keys.length _
  constructor
  · intro hlast
    have hne : L ≠ [] := by intro h; simp [h] at hlast
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
    have hmem : i ∈ L := hlast ▸ List.getLast_mem hne
    obtain ⟨hi, hki⟩ := (hmem_iff i).mp hmem
    refine ⟨hi, hki, fun j hj hkj => ?_⟩
    have hj_mem : j ∈ L := (hmem_iff j).mpr ⟨hj, hkj⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj_mem
    have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
    have hlast_eq : L[L.length - 1]'(by omega) = i := by
      rw [← List.getLast_eq_getElem hne]; exact hlast
    rcases eq_or_lt_of_le (show idx ≤ L.length - 1 by omega) with hEq | hLt
    · subst hEq; rw [← hget, ← hlast_eq]
    · have := List.pairwise_iff_getElem.mp hpw idx (L.length - 1) hidx (by omega) hLt
      rw [hget, hlast_eq] at this; omega
  · rintro ⟨hi, hki, hmax⟩
    have hmem : i ∈ L := (hmem_iff i).mpr ⟨hi, hki⟩
    have hne : L ≠ [] := List.ne_nil_of_mem hmem
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq]
    have hlast_mem : L.getLast hne ∈ L := List.getLast_mem hne
    obtain ⟨hl_lt, hl_le⟩ := (hmem_iff _).mp hlast_mem
    have h1 : L.getLast hne ≤ i := hmax _ hl_lt hl_le
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    have h2 : i ≤ L.getLast hne := by
      rw [List.getLast_eq_getElem hne]
      rcases eq_or_lt_of_le (show idx ≤ L.length - 1 by omega) with hEq | hLt
      · subst hEq; rw [← hget]
      · have := List.pairwise_iff_getElem.mp hpw idx (L.length - 1) hidx (by omega) hLt
        rw [hget] at this; omega
    omega

theorem predIndex_eq_none_iff {keys : List ℕ} {t : ℕ} :
    predIndex keys t = none ↔ ∀ k ∈ keys, t < k := by
  unfold predIndex
  rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
  constructor
  · intro h k hk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
    have hni := h i (List.mem_range.mpr hi)
    rw [dite_eq_left hi, decide_eq_true_eq] at hni
    omega
  · intro h i hi
    have hlt : i < keys.length := List.mem_range.mp hi
    rw [dite_eq_left hlt, decide_eq_true_eq]
    have := h keys[i] (List.getElem_mem hlt)
    omega

theorem predIndex_of_predKey {keys : List ℕ} (hsort : keys.Pairwise (· < ·)) {t a : ℕ}
    (ha_mem : a ∈ keys) (ha_le : a ≤ t) (ha_max : ∀ k ∈ keys, k ≤ t → k ≤ a) :
    ∃ i, predIndex keys t = some i ∧ ∃ hi : i < keys.length, keys[i] = a := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha_mem
  refine ⟨i, predIndex_eq_some_iff.mpr ⟨hi, ha_le, fun j hj hkj => ?_⟩, hi, rfl⟩
  have hle := ha_max keys[j] (List.getElem_mem hj) hkj
  by_contra hgt
  have hlt : i < j := by omega
  have := keys_strictMono hsort hlt hj
  omega

/-! ## Block partition into chunks of size `≤ w` -/

/-- Number of `w`-element blocks covering an array of length `L`. -/
@[expose] def numBlocks (w L : ℕ) : ℕ := (L + w - 1) / w

theorem numBlocks_pos {w L : ℕ} (hw : 0 < w) (hL : 0 < L) : 0 < numBlocks w L := by
  unfold numBlocks
  exact Nat.div_pos (by omega) hw

theorem numBlocks_le_one_of_le {w L : ℕ} (hw : 0 < w) (hL : L ≤ w) : numBlocks w L ≤ 1 := by
  unfold numBlocks
  have : (L + w - 1) / w < 2 := Nat.div_lt_of_lt_mul (by omega)
  omega

theorem block_mul_lt {w L b : ℕ} (hw : 0 < w) (hb : b < numBlocks w L) : b * w < L := by
  unfold numBlocks at hb
  have h1 : b + 1 ≤ (L + w - 1) / w := hb
  have h2 : (b + 1) * w ≤ L + w - 1 := (Nat.le_div_iff_mul_le hw).mp h1
  have h3 : (b + 1) * w = b * w + w := by ring
  omega

theorem numBlocks_mul_ge {w L : ℕ} (hw : 0 < w) : L ≤ numBlocks w L * w := by
  unfold numBlocks
  have hmod := Nat.div_add_mod (L + w - 1) w
  have hlt := Nat.mod_lt (L + w - 1) hw
  have hcomm : (L + w - 1) / w * w = w * ((L + w - 1) / w) := Nat.mul_comm _ _
  omega

theorem div_lt_numBlocks {w L i : ℕ} (hw : 0 < w) (hi : i < L) : i / w < numBlocks w L := by
  unfold numBlocks
  have h1 : i / w * w ≤ i := Nat.div_mul_le_self i w
  have h2 : (i / w + 1) * w = i / w * w + w := by ring
  have h3 : (i / w + 1) * w ≤ L + w - 1 := by omega
  exact (Nat.le_div_iff_mul_le hw).mpr h3

/-- Keys belonging to block `b`: slice `keys[b * w .. min ((b + 1) * w) L)`. -/
@[expose] def blockKeys (w : ℕ) (keys : List ℕ) (b : ℕ) : List ℕ :=
  (keys.drop (b * w)).take w

/-- Minimum (first) key of block `b`. -/
@[expose] def blockMin (w : ℕ) (keys : List ℕ) (b : ℕ)
    (hw : 0 < w) (hb : b < numBlocks w keys.length) : ℕ :=
  keys[b * w]'(block_mul_lt hw hb)

theorem blockKeys_length_le (w : ℕ) (keys : List ℕ) (b : ℕ) :
    (blockKeys w keys b).length ≤ w := by
  simp [blockKeys]

theorem blockKeys_length_eq (w : ℕ) (keys : List ℕ) (b : ℕ) :
    (blockKeys w keys b).length = min w (keys.length - b * w) := by
  simp [blockKeys]

theorem blockKeys_nonempty {w : ℕ} (hw : 0 < w) (keys : List ℕ) {b : ℕ}
    (hb : b < numBlocks w keys.length) :
    0 < (blockKeys w keys b).length := by
  rw [blockKeys_length_eq w keys b]
  have := block_mul_lt hw hb
  omega

theorem blockKeys_pairwise {w : ℕ} {keys : List ℕ} (hsort : keys.Pairwise (· < ·)) (b : ℕ) :
    (blockKeys w keys b).Pairwise (· < ·) :=
  hsort.drop.take

theorem blockKeys_mem_iff {w : ℕ} (hw : 0 < w) {keys : List ℕ} {b x : ℕ} :
    x ∈ blockKeys w keys b ↔
      ∃ i, ∃ hi : i < keys.length, i / w = b ∧ keys[i] = x := by
  unfold blockKeys
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.length_take, List.length_drop] at hj
    have hlt : b * w + j < keys.length := by omega
    have hjw : j < w := by omega
    refine ⟨b * w + j, hlt, ?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hjw, Nat.zero_add]
    · simp [List.getElem_take, List.getElem_drop]
  · rintro ⟨i, hi, hdiv, rfl⟩
    have hlo : b * w ≤ i := by
      have := Nat.div_mul_le_self i w
      rw [hdiv] at this; exact this
    have hhi : i < b * w + w := by
      have h1 := Nat.lt_mul_div_succ i hw
      rw [hdiv] at h1
      have h2 : w * (b + 1) = b * w + w := by ring
      omega
    refine ⟨i - b * w, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · simp only [List.getElem_take, List.getElem_drop]
      congr 1; omega

theorem blockMin_mem_blockKeys {w : ℕ} (hw : 0 < w) {keys : List ℕ} {b : ℕ}
    (hb : b < numBlocks w keys.length) :
    blockMin w keys b hw hb ∈ blockKeys w keys b := by
  rw [blockKeys_mem_iff hw]
  refine ⟨b * w, block_mul_lt hw hb, Nat.mul_div_cancel b hw, rfl⟩

theorem blockKeys_fits {w : ℕ} (hw : 0 < w) {keys : List ℕ} (hfit : ∀ k ∈ keys, Fits w k)
    (b : ℕ) :
    ∀ k ∈ blockKeys w keys b, Fits w k := by
  intro k hk
  obtain ⟨i, hi, _, rfl⟩ := (blockKeys_mem_iff hw).mp hk
  exact hfit _ (List.getElem_mem hi)

theorem blockMin_strictMono {w : ℕ} (hw : 0 < w) {keys : List ℕ} (hsort : keys.Pairwise (· < ·))
    {b₁ b₂ : ℕ} (hb₁ : b₁ < numBlocks w keys.length) (hb₂ : b₂ < numBlocks w keys.length)
    (hlt : b₁ < b₂) :
    blockMin w keys b₁ hw hb₁ < blockMin w keys b₂ hw hb₂ := by
  unfold blockMin
  exact keys_strictMono hsort (Nat.mul_lt_mul_of_pos_right hlt hw) (block_mul_lt hw hb₂)

theorem blockMin_mono {w : ℕ} (hw : 0 < w) {keys : List ℕ} (hsort : keys.Pairwise (· < ·))
    {b₁ b₂ : ℕ} (hb₁ : b₁ < numBlocks w keys.length) (hb₂ : b₂ < numBlocks w keys.length)
    (hle : b₁ ≤ b₂) :
    blockMin w keys b₁ hw hb₁ ≤ blockMin w keys b₂ hw hb₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (blockMin_strictMono hw hsort hb₁ hb₂ hlt)

theorem sum_blockKeys_length {w : ℕ} (hw : 0 < w) (keys : List ℕ) :
    ∑ b : Fin (numBlocks w keys.length), (blockKeys w keys b.val).length = keys.length := by
  rcases Nat.eq_zero_or_pos keys.length with h0 | hpos
  · have hnb : numBlocks w keys.length = 0 := by
      unfold numBlocks; rw [h0]; exact Nat.div_eq_of_lt (by omega)
    rw [Fin.sum_univ_eq_sum_range (fun b => (blockKeys w keys b).length), hnb, h0]
    simp
  · have hsum_range : ∀ m ≤ numBlocks w keys.length,
        ∑ b ∈ Finset.range m, (blockKeys w keys b).length = min (m * w) keys.length := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih (by omega),
          blockKeys_length_eq w keys m]
        have hlt : m * w < keys.length := block_mul_lt hw (by omega)
        have hmin : min (m * w) keys.length = m * w := min_eq_left (le_of_lt hlt)
        rw [hmin]
        have : (m + 1) * w = m * w + w := by ring
        omega
    rw [Fin.sum_univ_eq_sum_range (fun b => (blockKeys w keys b).length),
      hsum_range _ (le_refl _), min_eq_right (numBlocks_mul_ge hw)]

/-- If `b` is the unique block with `r_b ≤ t` and (`b + 1 = L'` or `t < r_{b+1}`), then
any inclusive predecessor of `t` inside `blockKeys w keys b` is the global inclusive predecessor
of `t` in `keys` (and always exists). -/
theorem block_pred_is_global_pred {w : ℕ} (hw : 0 < w) {keys : List ℕ}
    (hsort : keys.Pairwise (· < ·)) {b t a : ℕ}
    (hb : b < numBlocks w keys.length)
    (hlo : blockMin w keys b hw hb ≤ t)
    (hhi : ∀ hb' : b + 1 < numBlocks w keys.length, t < blockMin w keys (b + 1) hw hb')
    (ha_mem : a ∈ blockKeys w keys b) (ha_le : a ≤ t)
    (ha_max : ∀ k ∈ blockKeys w keys b, k ≤ t → k ≤ a) :
    ∃ i, predIndex keys t = some i ∧ ∃ hi : i < keys.length, keys[i] = a := by
  obtain ⟨ia, hia, hia_blk, rfl⟩ := (blockKeys_mem_iff hw).mp ha_mem
  refine predIndex_of_predKey hsort (List.getElem_mem hia) ha_le fun k hk hkt => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hk
  let bj := j / w
  have hbj_lt : bj < numBlocks w keys.length := div_lt_numBlocks hw hj
  rcases lt_trichotomy bj b with hlt | heq | hgt
  · have hjb : j < b * w := by
      have h1 : j < w * (bj + 1) := Nat.lt_mul_div_succ j hw
      have h2 : (bj + 1) * w = w * (bj + 1) := Nat.mul_comm _ _
      have h3 : (bj + 1) * w ≤ b * w := Nat.mul_le_mul_right w hlt
      omega
    have h1 : keys[j] < blockMin w keys b hw hb := keys_strictMono hsort hjb (block_mul_lt hw hb)
    have h2 : blockMin w keys b hw hb ≤ keys[ia] :=
      ha_max _ (blockMin_mem_blockKeys hw hb) hlo
    omega
  · exact ha_max keys[j] ((blockKeys_mem_iff hw).mpr ⟨j, hj, heq, rfl⟩) hkt
  · have hb1 : b + 1 < numBlocks w keys.length := by omega
    have hle1 : (b + 1) * w ≤ j := by
      have : (b + 1) * w ≤ bj * w := Nat.mul_le_mul_right w hgt
      have : bj * w ≤ j := Nat.div_mul_le_self j w
      omega
    have h1 : blockMin w keys (b + 1) hw hb1 ≤ keys[j] := keys_mono hsort hle1 hj
    have h2 : t < blockMin w keys (b + 1) hw hb1 := hhi hb1
    omega

/-! ## Prefix FKS tables and key-to-index FKS table -/

/-- Entry list mapping every key `keys[i]` to `(i, 0)`. -/
def keyToIdxEntries (keys : List ℕ) : List FKS.Entry :=
  (List.finRange keys.length).map fun i => ⟨keys[i], i.val, 0⟩

theorem keyToIdxEntries_length (keys : List ℕ) : (keyToIdxEntries keys).length = keys.length := by
  simp [keyToIdxEntries]

theorem keyToIdxEntries_nodup {keys : List ℕ} (hsort : keys.Pairwise (· < ·)) :
    ((keyToIdxEntries keys).map Entry.key).Nodup := by
  have hmap : (keyToIdxEntries keys).map Entry.key = keys := by
    unfold keyToIdxEntries
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp
  rw [hmap]
  exact hsort.nodup

theorem keyToIdxEntries_fits {w : ℕ} {keys : List ℕ}
    (hfit : ∀ k ∈ keys, Fits w k) (hlen : Fits w keys.length) :
    ∀ e ∈ keyToIdxEntries keys, Fits w e.key ∧ Fits w e.val1 ∧ Fits w e.val2 := by
  intro e he
  simp only [keyToIdxEntries, List.mem_map, List.mem_finRange, true_and] at he
  obtain ⟨i, rfl⟩ := he
  exact ⟨hfit _ (List.getElem_mem i.isLt), hlen.of_le (le_of_lt i.isLt), fits_zero w⟩

theorem listLookup_keyToIdxEntries {keys : List ℕ} (hsort : keys.Pairwise (· < ·))
    {i : ℕ} (hi : i < keys.length) :
    listLookup (keyToIdxEntries keys) keys[i] = some (i, 0) := by
  rw [listLookup_eq_some_iff (keyToIdxEntries_nodup hsort)]
  simp only [keyToIdxEntries, List.mem_map, List.mem_finRange, true_and]
  exact ⟨⟨i, hi⟩, rfl⟩

/-- Entry list for shift `h`: maps each distinct prefix `p = r_b >>> h` to `(bMin, bMax)`, the
minimum and maximum block indices sharing prefix `p`. -/
def prefixEntries (w : ℕ) (keys : List ℕ) (hw : 0 < w) (h : ℕ) : List FKS.Entry :=
  let L' := numBlocks w keys.length
  let prefs := ((List.finRange L').map fun b => blockMin w keys b.val hw b.isLt >>> h).dedup
  prefs.filterMap fun p =>
    let bs := (List.finRange L').filter fun b => blockMin w keys b.val hw b.isLt >>> h == p
    match bs.head?, bs.getLast? with
    | some bMin, some bMax => some ⟨p, bMin.val, bMax.val⟩
    | _, _ => none

theorem prefixEntries_length_le (w : ℕ) (keys : List ℕ) (hw : 0 < w) (h : ℕ) :
    (prefixEntries w keys hw h).length ≤ numBlocks w keys.length := by
  unfold prefixEntries
  calc
    (((List.finRange (numBlocks w keys.length)).map
        (fun b => blockMin w keys b.val hw b.isLt >>> h)).dedup.filterMap _).length
      ≤ (((List.finRange (numBlocks w keys.length)).map
        (fun b => blockMin w keys b.val hw b.isLt >>> h)).dedup).length :=
        List.length_filterMap_le _ _
    _ ≤ ((List.finRange (numBlocks w keys.length)).map
        (fun b => blockMin w keys b.val hw b.isLt >>> h)).length :=
        List.Sublist.length_le (List.dedup_sublist _)
    _ = numBlocks w keys.length := by simp

private theorem filterMap_map_key_sublist (f : ℕ → Option Entry)
    (hf : ∀ p e, f p = some e → e.key = p) (ps : List ℕ) :
    ((ps.filterMap f).map Entry.key).Sublist ps := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.filterMap_cons]
    cases hfp : f p with
    | none => exact List.Sublist.cons p ih
    | some e =>
      simp only [List.map_cons, hf p e hfp]
      exact List.Sublist.cons_cons p ih

theorem prefixEntries_nodup (w : ℕ) (keys : List ℕ) (hw : 0 < w) (h : ℕ) :
    ((prefixEntries w keys hw h).map Entry.key).Nodup := by
  unfold prefixEntries
  exact (List.nodup_dedup _).sublist
    (filterMap_map_key_sublist _ (fun p e he => by
      dsimp only at he
      split at he
      · cases he; rfl
      · cases he) _)

theorem prefixEntries_fits {w : ℕ} (hw : 0 < w) {keys : List ℕ}
    (hfit : ∀ k ∈ keys, Fits w k) (hL' : Fits w (numBlocks w keys.length)) (h : ℕ) :
    ∀ e ∈ prefixEntries w keys hw h, Fits w e.key ∧ Fits w e.val1 ∧ Fits w e.val2 := by
  intro e he
  unfold prefixEntries at he
  rw [List.mem_filterMap] at he
  obtain ⟨p, hp_dedup, hfm⟩ := he
  simp only [List.mem_dedup, List.mem_map, List.mem_finRange, true_and] at hp_dedup
  obtain ⟨b0, rfl⟩ := hp_dedup
  dsimp only at hfm
  split at hfm
  · rename_i bMin bMax hhead hlast
    simp only [Option.some.injEq] at hfm
    subst hfm
    have hkey_fit : Fits w (blockMin w keys b0.val hw b0.isLt >>> h) := by
      rw [Nat.shiftRight_eq_div_pow]
      have hm := hfit _ (List.getElem_mem (block_mul_lt hw b0.isLt))
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hm
    exact ⟨hkey_fit, hL'.of_le (le_of_lt bMin.isLt), hL'.of_le (le_of_lt bMax.isLt)⟩
  · simp at hfm

private theorem finRange_filter_bounds {n : ℕ} (pred : Fin n → Bool)
    (bMin bMax : Fin n)
    (hhead : ((List.finRange n).filter pred).head? = some bMin)
    (hlast : ((List.finRange n).filter pred).getLast? = some bMax) :
    pred bMin = true ∧ pred bMax = true ∧
    (∀ b : Fin n, pred b = true → bMin.val ≤ b.val ∧ b.val ≤ bMax.val) := by
  set bs := (List.finRange n).filter pred
  have hne : bs ≠ [] := by intro h; simp [h] at hhead
  have hpw : bs.Pairwise (· < ·) := List.Pairwise.filter pred (by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [Fin.lt_def, hij])
  rw [List.head?_eq_some_head hne, Option.some.injEq] at hhead
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
  have hmin_mem : bMin ∈ bs := hhead ▸ List.head_mem hne
  have hmax_mem : bMax ∈ bs := hlast ▸ List.getLast_mem hne
  have hmin_p : pred bMin = true := (List.mem_filter.mp hmin_mem).2
  have hmax_p : pred bMax = true := (List.mem_filter.mp hmax_mem).2
  refine ⟨hmin_p, hmax_p, fun b hb => ?_⟩
  have hb_mem : b ∈ bs := List.mem_filter.mpr ⟨List.mem_finRange b, hb⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb_mem
  have hlen : 0 < bs.length := List.length_pos_of_ne_nil hne
  have h0 : bs[0]'hlen = bMin := by rw [← List.head_eq_getElem_zero hne]; exact hhead
  have hlast' : bs[bs.length - 1]'(by omega) = bMax := by
    rw [← List.getLast_eq_getElem hne]; exact hlast
  constructor
  · rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [h0]
    · exact le_of_lt (by rw [← h0]; exact List.pairwise_iff_getElem.mp hpw 0 i hlen hi hipos)
  · rcases eq_or_lt_of_le (show i ≤ bs.length - 1 by omega) with hEq | hlt
    · rw [← hlast']; simp [hEq]
    · exact le_of_lt (by
        rw [← hlast']; exact List.pairwise_iff_getElem.mp hpw i (bs.length - 1) hi (by omega) hlt)

theorem listLookup_prefixEntries_some_iff {w : ℕ} (hw : 0 < w) {keys : List ℕ}
    (hsort : keys.Pairwise (· < ·)) (h p bMin bMax : ℕ) :
    listLookup (prefixEntries w keys hw h) p = some (bMin, bMax) ↔
      ∃ (_ : bMin < numBlocks w keys.length) (_ : bMax < numBlocks w keys.length),
        bMin ≤ bMax ∧
        ∀ b (hb : b < numBlocks w keys.length),
          blockMin w keys b hw hb >>> h = p ↔ bMin ≤ b ∧ b ≤ bMax := by
  let L' := numBlocks w keys.length
  rw [listLookup_eq_some_iff (prefixEntries_nodup w keys hw h)]
  constructor
  · intro hmem
    unfold prefixEntries at hmem
    rw [List.mem_filterMap] at hmem
    obtain ⟨p', _, hfm⟩ := hmem
    dsimp only at hfm
    split at hfm
    · rename_i fMin fMax hhead hlast
      simp only [Option.some.injEq, Entry.mk.injEq] at hfm
      rcases hfm with ⟨rfl, rfl, rfl⟩
      obtain ⟨hmin_p, hmax_p, hbounds⟩ := finRange_filter_bounds _ fMin fMax hhead hlast
      simp only [beq_iff_eq] at hmin_p hmax_p
      refine ⟨fMin.isLt, fMax.isLt, (hbounds fMax (by simp [hmax_p])).1, fun b hb => ?_⟩
      constructor
      · intro hbeq
        exact hbounds ⟨b, hb⟩ (by simp [hbeq])
      · rintro ⟨h1, h2⟩
        have hlo : blockMin w keys fMin.val hw fMin.isLt ≤ blockMin w keys b hw hb :=
          blockMin_mono hw hsort fMin.isLt hb h1
        have hhi : blockMin w keys b hw hb ≤ blockMin w keys fMax.val hw fMax.isLt :=
          blockMin_mono hw hsort hb fMax.isLt h2
        have hsh1 : blockMin w keys fMin.val hw fMin.isLt >>> h ≤
            blockMin w keys b hw hb >>> h := by
          simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hlo
        have hsh2 : blockMin w keys b hw hb >>> h ≤
            blockMin w keys fMax.val hw fMax.isLt >>> h := by
          simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hhi
        omega
    · simp at hfm
  · rintro ⟨hMin, hMax, hle, hiff⟩
    unfold prefixEntries
    rw [List.mem_filterMap]
    refine ⟨p, ?_, ?_⟩
    · simp only [List.mem_dedup, List.mem_map, List.mem_finRange, true_and]
      exact ⟨⟨bMin, hMin⟩, (hiff bMin hMin).mpr ⟨le_refl _, hle⟩⟩
    · dsimp only
      set bs := (List.finRange L').filter fun b => blockMin w keys b.val hw b.isLt >>> h == p
      have hne : bs ≠ [] := by
        apply List.ne_nil_of_mem (a := (⟨bMin, hMin⟩ : Fin L'))
        simp only [bs, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
        exact (hiff bMin hMin).mpr ⟨le_refl _, hle⟩
      rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne]
      dsimp only
      obtain ⟨hmin_p, hmax_p, hbounds⟩ := finRange_filter_bounds
        (fun b : Fin L' => blockMin w keys b.val hw b.isLt >>> h == p)
        (bs.head hne) (bs.getLast hne)
        (List.head?_eq_some_head hne) (List.getLast?_eq_some_getLast hne)
      simp only [beq_iff_eq] at hmin_p hmax_p
      have h1 := (hiff _ (bs.head hne).isLt).mp hmin_p
      have h2 := (hiff _ (bs.getLast hne).isLt).mp hmax_p
      have h3 := hbounds ⟨bMin, hMin⟩ (by simp [(hiff bMin hMin).mpr ⟨le_refl _, hle⟩])
      have h4 := hbounds ⟨bMax, hMax⟩ (by simp [(hiff bMax hMax).mpr ⟨hle, le_refl _⟩])
      dsimp only at h3 h4
      have heq1 : (bs.head hne).val = bMin := by omega
      have heq2 : (bs.getLast hne).val = bMax := by omega
      simp [heq1, heq2]

theorem listLookup_prefixEntries_none_iff {w : ℕ} (hw : 0 < w) {keys : List ℕ}
    (hsort : keys.Pairwise (· < ·)) (h p : ℕ) :
    listLookup (prefixEntries w keys hw h) p = none ↔
      ∀ b (hb : b < numBlocks w keys.length), blockMin w keys b hw hb >>> h ≠ p := by
  constructor
  · intro hnone b hb hbeq
    have hex : ∃ e ∈ prefixEntries w keys hw h, e.key = p := by
      unfold prefixEntries
      set bs := (List.finRange (numBlocks w keys.length)).filter
        fun b' => blockMin w keys b'.val hw b'.isLt >>> h == p
      have hne : bs ≠ [] := by
        apply List.ne_nil_of_mem (a := ⟨b, hb⟩)
        simp only [bs, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
        exact hbeq
      refine ⟨⟨p, (bs.head hne).val, (bs.getLast hne).val⟩, ?_, rfl⟩
      rw [List.mem_filterMap]
      refine ⟨p, ?_, ?_⟩
      · simp only [List.mem_dedup, List.mem_map, List.mem_finRange, true_and]
        exact ⟨⟨b, hb⟩, hbeq⟩
      · dsimp only
        rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne]
    obtain ⟨e, he, hke⟩ := hex
    exact listLookup_eq_none_iff.mp hnone e he hke
  · intro hforall
    cases hl : listLookup (prefixEntries w keys hw h) p with
    | none => rfl
    | some pr =>
      obtain ⟨hMin, _, hle, hiff⟩ :=
        (listLookup_prefixEntries_some_iff hw hsort h p pr.1 pr.2).mp hl
      exact absurd ((hiff pr.1 hMin).mpr ⟨le_refl _, hle⟩) (hforall pr.1 hMin)

/-! ## Finger-search mathematical correctness theorems -/

private theorem lt_of_shr_lt {a b h : ℕ} (hsh : a >>> h < b >>> h) : a < b := by
  simp only [Nat.shiftRight_eq_div_pow] at hsh
  by_contra hge
  have : b / 2 ^ h ≤ a / 2 ^ h := Nat.div_le_div_right (by omega)
  omega

/-- Case A (`r_{b₀} ≤ t` with `t ≤ keys[j₀]`): block `b₀ = j₀ / w` is the exact answer block. -/
theorem finger_case_same_block {w : ℕ} (hw : 0 < w) {keys : List ℕ}
    (hsort : keys.Pairwise (· < ·)) {j₀ t : ℕ}
    (hj₀ : j₀ < keys.length) (ht : t ≤ keys[j₀]) :
    ∀ hb' : j₀ / w + 1 < numBlocks w keys.length,
      t < blockMin w keys (j₀ / w + 1) hw hb' := by
  intro hb'
  have hj_lt : j₀ < (j₀ / w + 1) * w := by
    rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ j₀ hw
  have hlt : keys[j₀] < blockMin w keys (j₀ / w + 1) hw hb' :=
    keys_strictMono hsort hj_lt (block_mul_lt hw hb')
  omega

/-- Distance bound on `r_{b₀} >>> k` when `t < r_{b₀}` and `k = Nat.log2 (r_{b₀} - t) + 1`. -/
theorem finger_shift_dichotomy {w : ℕ} (hw : 0 < w) {keys : List ℕ}
    {b₀ t : ℕ} (hb₀ : b₀ < numBlocks w keys.length)
    (hlt : t < blockMin w keys b₀ hw hb₀) :
    let k := (blockMin w keys b₀ hw hb₀ - t).log2 + 1
    blockMin w keys b₀ hw hb₀ >>> k = t >>> k ∨
    blockMin w keys b₀ hw hb₀ >>> k = t >>> k + 1 := by
  intro k
  have hΔ_pos : 0 < blockMin w keys b₀ hw hb₀ - t := by omega
  have hΔ_lt : blockMin w keys b₀ hw hb₀ - t < 2 ^ k := by
    have hlog := Nat.lt_pow_succ_log_self (b := 2) (by omega) (blockMin w keys b₀ hw hb₀ - t)
    rwa [← Nat.log2_eq_log_two] at hlog
  simp only [Nat.shiftRight_eq_div_pow]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 := Nat.div_add_mod t (2 ^ k)
  have h2 := Nat.mod_lt t hpos
  have h3 := Nat.div_add_mod (blockMin w keys b₀ hw hb₀) (2 ^ k)
  have h4 := Nat.mod_lt (blockMin w keys b₀ hw hb₀) hpos
  have hle : t / 2 ^ k ≤ blockMin w keys b₀ hw hb₀ / 2 ^ k := Nat.div_le_div_right (le_of_lt hlt)
  have hlt2 : blockMin w keys b₀ hw hb₀ / 2 ^ k ≤ t / 2 ^ k + 1 := by
    by_contra hgt
    have hm : 2 ^ k * (t / 2 ^ k + 2) ≤ 2 ^ k * (blockMin w keys b₀ hw hb₀ / 2 ^ k) :=
      Nat.mul_le_mul_left (2 ^ k) (by omega)
    have hexp : 2 ^ k * (t / 2 ^ k + 2) = 2 ^ k * (t / 2 ^ k) + 2 ^ k + 2 ^ k := by ring
    omega
  omega

/-- Case B1a (`q_t ∉ H_k`): `q_t + 1` must be in `H_k`, and its `bMin` determines the block. -/
theorem finger_case_qt_absent {w : ℕ} (hw : 0 < w) {keys : List ℕ}
    (hsort : keys.Pairwise (· < ·)) {b₀ t : ℕ}
    (hb₀ : b₀ < numBlocks w keys.length) (hlt : t < blockMin w keys b₀ hw hb₀)
    (habsent : listLookup (prefixEntries w keys hw ((blockMin w keys b₀ hw hb₀ - t).log2 + 1))
      (t >>> ((blockMin w keys b₀ hw hb₀ - t).log2 + 1)) = none) :
    let k := (blockMin w keys b₀ hw hb₀ - t).log2 + 1
    ∃ b₁ b₂,
      listLookup (prefixEntries w keys hw k) (t >>> k + 1) = some (b₁, b₂) ∧
      (b₁ = 0 → ∀ x ∈ keys, t < x) ∧
      (0 < b₁ →
        ∃ hb_prev : b₁ - 1 < numBlocks w keys.length,
          blockMin w keys (b₁ - 1) hw hb_prev ≤ t ∧
          ∀ hb' : b₁ - 1 + 1 < numBlocks w keys.length,
            t < blockMin w keys (b₁ - 1 + 1) hw hb') := by
  intro k
  have hfor := (listLookup_prefixEntries_none_iff hw hsort k (t >>> k)).mp habsent
  have hdich := finger_shift_dichotomy hw hb₀ hlt
  have hb₀_eq : blockMin w keys b₀ hw hb₀ >>> k = t >>> k + 1 := by
    rcases hdich with h1 | h2
    · exact absurd h1 (hfor b₀ hb₀)
    · exact h2
  cases hl : listLookup (prefixEntries w keys hw k) (t >>> k + 1) with
  | none =>
    exact absurd hb₀_eq ((listLookup_prefixEntries_none_iff hw hsort k (t >>> k + 1)).mp hl b₀ hb₀)
  | some pr =>
    obtain ⟨b₁, b₂⟩ := pr
    obtain ⟨hMin, _, hle, hiff⟩ := (listLookup_prefixEntries_some_iff hw hsort k _ b₁ b₂).mp hl
    refine ⟨b₁, b₂, rfl, ?_, ?_⟩
    · intro hb10 x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have h0lt : 0 < numBlocks w keys.length := by omega
      have h0eq : blockMin w keys 0 hw h0lt >>> k = t >>> k + 1 := by
        simpa [hb10] using (hiff b₁ hMin).mpr ⟨le_refl _, hle⟩
      have h0gt : t < blockMin w keys 0 hw h0lt := lt_of_shr_lt (h := k) (by omega)
      have hle0 : blockMin w keys 0 hw h0lt ≤ keys[i] := by
        simpa [blockMin] using keys_mono hsort (Nat.zero_le _) hi
      omega
    · intro hpos
      have hb_prev : b₁ - 1 < numBlocks w keys.length := by omega
      have hsh_lt : blockMin w keys (b₁ - 1) hw hb_prev >>> k < t >>> k + 1 := by
        have h1 : blockMin w keys (b₁ - 1) hw hb_prev ≤ blockMin w keys b₁ hw hMin :=
          blockMin_mono hw hsort hb_prev hMin (by omega)
        have h2 : blockMin w keys (b₁ - 1) hw hb_prev >>> k ≤
            blockMin w keys b₁ hw hMin >>> k := by
          simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right h1
        have h3 : blockMin w keys b₁ hw hMin >>> k = t >>> k + 1 :=
          (hiff b₁ hMin).mpr ⟨le_refl _, hle⟩
        have hne : blockMin w keys (b₁ - 1) hw hb_prev >>> k ≠ t >>> k + 1 := by
          intro heq
          have := ((hiff (b₁ - 1) hb_prev).mp heq).1
          omega
        omega
      have hsh_lt2 : blockMin w keys (b₁ - 1) hw hb_prev >>> k < t >>> k := by
        have hne := hfor (b₁ - 1) hb_prev
        omega
      refine ⟨hb_prev, le_of_lt (lt_of_shr_lt (h := k) hsh_lt2), fun hb' => ?_⟩
      have heq_idx : b₁ - 1 + 1 = b₁ := by omega
      have h3 : blockMin w keys (b₁ - 1 + 1) hw hb' >>> k = t >>> k + 1 := by
        simpa [heq_idx] using (hiff b₁ hMin).mpr ⟨le_refl _, hle⟩
      exact lt_of_shr_lt (h := k) (by omega)

/-- Case B1b (`q_t ∈ H_k` returning `(b₁, b₂)` with `t < r_{b₁}`): either `b₁ = 0` (`none`)
or `b* = b₁ - 1`. -/
theorem finger_case_qt_gt {w : ℕ} (hw : 0 < w) {keys : List ℕ}
    (hsort : keys.Pairwise (· < ·)) {k t b₁ b₂ : ℕ}
    (hl : listLookup (prefixEntries w keys hw k) (t >>> k) = some (b₁, b₂))
    (hgt : ∀ hb₁ : b₁ < numBlocks w keys.length, t < blockMin w keys b₁ hw hb₁) :
    (b₁ = 0 → ∀ x ∈ keys, t < x) ∧
    (0 < b₁ →
      ∃ hb_prev : b₁ - 1 < numBlocks w keys.length,
        blockMin w keys (b₁ - 1) hw hb_prev ≤ t ∧
        ∀ hb' : b₁ - 1 + 1 < numBlocks w keys.length, t < blockMin w keys (b₁ - 1 + 1) hw hb') := by
  obtain ⟨hMin, _, hle, hiff⟩ := (listLookup_prefixEntries_some_iff hw hsort k _ b₁ b₂).mp hl
  refine ⟨?_, ?_⟩
  · intro hb10 x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have h0lt : 0 < numBlocks w keys.length := by omega
    have h0gt : t < blockMin w keys 0 hw h0lt := by simpa [hb10] using hgt hMin
    have hle0 : blockMin w keys 0 hw h0lt ≤ keys[i] := by
      simpa [blockMin] using keys_mono hsort (Nat.zero_le _) hi
    omega
  · intro hpos
    have hb_prev : b₁ - 1 < numBlocks w keys.length := by omega
    have hsh_lt : blockMin w keys (b₁ - 1) hw hb_prev >>> k < t >>> k := by
      have h1 : blockMin w keys (b₁ - 1) hw hb_prev ≤ blockMin w keys b₁ hw hMin :=
        blockMin_mono hw hsort hb_prev hMin (by omega)
      have h2 : blockMin w keys (b₁ - 1) hw hb_prev >>> k ≤
          blockMin w keys b₁ hw hMin >>> k := by
        simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right h1
      have h3 : blockMin w keys b₁ hw hMin >>> k = t >>> k :=
        (hiff b₁ hMin).mpr ⟨le_refl _, hle⟩
      have hne : blockMin w keys (b₁ - 1) hw hb_prev >>> k ≠ t >>> k := by
        intro heq
        have := ((hiff (b₁ - 1) hb_prev).mp heq).1
        omega
      omega
    refine ⟨hb_prev, le_of_lt (lt_of_shr_lt hsh_lt), fun hb' => ?_⟩
    have heq_idx : b₁ - 1 + 1 = b₁ := by omega
    simpa [heq_idx] using hgt hMin

/-- Case B2 (binary search exit at minimal `h*` with `t >>> h* ∈ H_{h*}` and
`h* = 0 ∨ t >>> (h* - 1) ∉ H_{h* - 1}`, given `r_0 ≤ t`): exact formula for `b*`. -/
theorem finger_case_bsearch_exit {w : ℕ} (hw : 0 < w) {keys : List ℕ}
    (hsort : keys.Pairwise (· < ·)) {hstar t bLo bHi : ℕ}
    (h0_le : ∃ hb0 : 0 < numBlocks w keys.length, blockMin w keys 0 hw hb0 ≤ t)
    (hl : listLookup (prefixEntries w keys hw hstar) (t >>> hstar) = some (bLo, bHi))
    (hmin : 0 < hstar →
      listLookup (prefixEntries w keys hw (hstar - 1)) (t >>> (hstar - 1)) = none) :
    let bStar :=
      if hstar = 0 then bLo
      else if (t >>> (hstar - 1)) &&& 1 = 0 then bLo - 1
      else bHi
    (hstar ≠ 0 → (t >>> (hstar - 1)) &&& 1 = 0 → 0 < bLo) ∧
    ∃ hbStar : bStar < numBlocks w keys.length,
      blockMin w keys bStar hw hbStar ≤ t ∧
      ∀ hb' : bStar + 1 < numBlocks w keys.length, t < blockMin w keys (bStar + 1) hw hb' := by
  intro bStar
  obtain ⟨hLo, hHi, hle, hiff⟩ := (listLookup_prefixEntries_some_iff hw hsort hstar _ bLo bHi).mp hl
  by_cases hh0 : hstar = 0
  · subst hh0
    have hbStar_eq : bStar = bLo := by simp [bStar]
    rw [hbStar_eq]
    have hEq : blockMin w keys bLo hw hLo = t := by
      simpa using (hiff bLo hLo).mpr ⟨le_refl _, hle⟩
    refine ⟨fun h => absurd rfl h, hLo, le_of_eq hEq, fun hb' => ?_⟩
    have hlt := blockMin_strictMono hw hsort hLo hb' (by omega)
    omega
  · have hhpos : 0 < hstar := Nat.pos_of_ne_zero hh0
    have hnone := (listLookup_prefixEntries_none_iff hw hsort (hstar - 1)
      (t >>> (hstar - 1))).mp (hmin hhpos)
    have hshr_split : ∀ a : ℕ, a >>> hstar = (a >>> (hstar - 1)) / 2 := fun a => by
      simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ,
        Nat.sub_add_cancel hhpos]
    by_cases hbit : (t >>> (hstar - 1)) &&& 1 = 0
    · have hbStar_eq : bStar = bLo - 1 := by simp [bStar, hh0, hbit]
      have ht_even : t >>> (hstar - 1) = 2 * (t >>> hstar) := by
        rw [Nat.and_one_is_mod] at hbit
        rw [hshr_split t]; omega
      have hblo_gt : t < blockMin w keys bLo hw hLo := by
        have h1 : blockMin w keys bLo hw hLo >>> hstar = t >>> hstar :=
          (hiff bLo hLo).mpr ⟨le_refl _, hle⟩
        have h2 := hshr_split (blockMin w keys bLo hw hLo)
        have hne := hnone bLo hLo
        have h3 : t >>> (hstar - 1) < blockMin w keys bLo hw hLo >>> (hstar - 1) := by omega
        exact lt_of_shr_lt h3
      have hbLo_pos : 0 < bLo := by
        obtain ⟨hb0, h0t⟩ := h0_le
        by_contra hb0'
        have hb0eq : bLo = 0 := by omega
        have : blockMin w keys 0 hw hb0 = blockMin w keys bLo hw hLo := by simp [hb0eq]
        omega
      rw [hbStar_eq]
      have hb_prev : bLo - 1 < numBlocks w keys.length := by omega
      have hprev_lt : blockMin w keys (bLo - 1) hw hb_prev >>> hstar < t >>> hstar := by
        have h1 : blockMin w keys (bLo - 1) hw hb_prev ≤ blockMin w keys bLo hw hLo :=
          blockMin_mono hw hsort hb_prev hLo (by omega)
        have h2 : blockMin w keys (bLo - 1) hw hb_prev >>> hstar ≤
            blockMin w keys bLo hw hLo >>> hstar := by
          simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right h1
        have h3 : blockMin w keys bLo hw hLo >>> hstar = t >>> hstar :=
          (hiff bLo hLo).mpr ⟨le_refl _, hle⟩
        have hne : blockMin w keys (bLo - 1) hw hb_prev >>> hstar ≠ t >>> hstar := by
          intro heq
          have := ((hiff (bLo - 1) hb_prev).mp heq).1
          omega
        omega
      refine ⟨fun _ _ => hbLo_pos, hb_prev, le_of_lt (lt_of_shr_lt hprev_lt), fun hb' => ?_⟩
      have heq : bLo - 1 + 1 = bLo := by omega
      simpa [heq] using hblo_gt
    · have hbStar_eq : bStar = bHi := by simp only [bStar, hh0, hbit, ite_false]
      have ht_odd : t >>> (hstar - 1) = 2 * (t >>> hstar) + 1 := by
        rw [Nat.and_one_is_mod] at hbit
        rw [hshr_split t]; omega
      have hbhi_lt : blockMin w keys bHi hw hHi < t := by
        have h1 : blockMin w keys bHi hw hHi >>> hstar = t >>> hstar :=
          (hiff bHi hHi).mpr ⟨hle, le_refl _⟩
        have h2 := hshr_split (blockMin w keys bHi hw hHi)
        have hne := hnone bHi hHi
        have h3 : blockMin w keys bHi hw hHi >>> (hstar - 1) < t >>> (hstar - 1) := by omega
        exact lt_of_shr_lt h3
      rw [hbStar_eq]
      refine ⟨fun _ h => absurd h hbit, hHi, le_of_lt hbhi_lt, fun hb' => ?_⟩
      have hnext_gt : t >>> hstar < blockMin w keys (bHi + 1) hw hb' >>> hstar := by
        have h1 : blockMin w keys bHi hw hHi ≤ blockMin w keys (bHi + 1) hw hb' :=
          blockMin_mono hw hsort hHi hb' (by omega)
        have h2 : blockMin w keys bHi hw hHi >>> hstar ≤
            blockMin w keys (bHi + 1) hw hb' >>> hstar := by
          simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right h1
        have h3 : blockMin w keys bHi hw hHi >>> hstar = t >>> hstar :=
          (hiff bHi hHi).mpr ⟨hle, le_refl _⟩
        have hne : blockMin w keys (bHi + 1) hw hb' >>> hstar ≠ t >>> hstar := by
          intro heq
          have := ((hiff (bHi + 1) hb').mp heq).2
          omega
        omega
      exact lt_of_shr_lt hnext_gt

/-- Monotonicity of prefix-table membership across shift heights `h₁ ≤ h₂`. -/
theorem prefixEntries_mono_present {w : ℕ} (hw : 0 < w) {keys : List ℕ}
    (hsort : keys.Pairwise (· < ·)) {t h₁ h₂ : ℕ} (hle : h₁ ≤ h₂)
    (h1 : (listLookup (prefixEntries w keys hw h₁) (t >>> h₁)).isSome) :
    (listLookup (prefixEntries w keys hw h₂) (t >>> h₂)).isSome := by
  cases hl : listLookup (prefixEntries w keys hw h₁) (t >>> h₁) with
  | none => simp [hl] at h1
  | some pr =>
    obtain ⟨hMin, _, hbl, hiff⟩ := (listLookup_prefixEntries_some_iff hw hsort h₁ _ pr.1 pr.2).mp hl
    have heq1 : blockMin w keys pr.1 hw hMin >>> h₁ = t >>> h₁ :=
      (hiff pr.1 hMin).mpr ⟨le_refl _, hbl⟩
    have heq2 : blockMin w keys pr.1 hw hMin >>> h₂ = t >>> h₂ := by
      have hsub : h₁ + (h₂ - h₁) = h₂ := Nat.add_sub_cancel' hle
      simp only [Nat.shiftRight_eq_div_pow] at heq1 ⊢
      rw [← hsub, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, heq1]
    cases hl2 : listLookup (prefixEntries w keys hw h₂) (t >>> h₂) with
    | none =>
      have hn := (listLookup_prefixEntries_none_iff hw hsort h₂ (t >>> h₂)).mp hl2 pr.1 hMin
      exact absurd heq2 hn
    | some _ => rfl

/-! ## Complete static distance-sensitive predecessor descriptor -/

/-- Static linear-space distance-sensitive predecessor data structure for a sorted list `keys`. -/
structure Structure (w : ℕ) (keys : List ℕ) (hw : 0 < w) where
  /-- Key-to-index FKS dictionary mapping `keys[i] ↦ (i, 0)`. -/
  keyToIdx : FKS.Table w (keyToIdxEntries keys)
  /-- Prefix FKS tables `H_h` for `h ∈ {0, ..., w}` (used when `w < keys.length`). -/
  prefixTables : (h : Fin (w + 1)) → FKS.Table w (prefixEntries w keys hw h.val)

/-- Built fusion tree for the entire array when `keys.length ≤ w`. -/
@[expose] def smallFusionTree (w : ℕ) (keys : List ℕ) : Tree :=
  Tree.build (branching w) keys

/-- Built fusion tree for block `b` when `w < keys.length`. -/
@[expose] def blockFusionTree (w : ℕ) (keys : List ℕ) (b : ℕ) : Tree :=
  Tree.build (branching w) (blockKeys w keys b)

/-- Total word span of `Structure w keys hw` in flat RAM.
Header is 12 words; when `keys.length ≤ w` we store `keyToIdx` and `smallFusionTree`;
when `w < keys.length` we additionally store `B_ptr` (`L'`), `R` (`L'`), `H_ptr` (`w + 1`),
`keyToIdx`, all `L'` block fusion trees, and all `w + 1` prefix FKS tables. -/
@[expose] def Structure.span {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) : ℕ :=
  if keys.length ≤ w then
    12 + S.keyToIdx.span + WordRAM.span (smallFusionTree w keys)
  else
    12 + numBlocks w keys.length + numBlocks w keys.length + (w + 1) + S.keyToIdx.span +
      (∑ b : Fin (numBlocks w keys.length), WordRAM.span (blockFusionTree w keys b.val)) +
      (∑ h : Fin (w + 1), (S.prefixTables h).span)

/-- Every distance-sensitive predecessor structure occupies at least its 12-word header. -/
theorem Structure.twelve_le_span {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) : 12 ≤ S.span := by
  unfold Structure.span; split_ifs <;> omega

/-- Span formula in small-array mode (`keys.length ≤ w`). -/
theorem Structure.span_small {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (hsmall : keys.length ≤ w) :
    S.span = 12 + S.keyToIdx.span + WordRAM.span (smallFusionTree w keys) := by
  unfold Structure.span; rw [ite_eq_left hsmall]

/-- Span formula in large-array mode (`w < keys.length`). -/
theorem Structure.span_large {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (hlarge : ¬ keys.length ≤ w) :
    S.span = 12 + numBlocks w keys.length + numBlocks w keys.length + (w + 1) + S.keyToIdx.span +
      (∑ b : Fin (numBlocks w keys.length), WordRAM.span (blockFusionTree w keys b.val)) +
      (∑ h : Fin (w + 1), (S.prefixTables h).span) := by
  unfold Structure.span; rw [ite_eq_right hlarge]

private theorem numBlocks_le_self {w L : ℕ} (hw : 0 < w) : numBlocks w L ≤ L := by
  unfold numBlocks
  cases L with
  | zero => simp [Nat.div_eq_of_lt (show w - 1 < w by omega)]
  | succ L' =>
    cases w with
    | zero => omega
    | succ w' =>
      refine Nat.div_le_of_le_mul ?_
      have : (w' + 1) * (L' + 1) = w' * L' + L' + w' + 1 := by ring
      omega

private theorem numBlocks_mul_w_add_one_le {w L : ℕ} (hw : 0 < w) (hL : w < L) :
    numBlocks w L * (w + 1) ≤ 3 * L := by
  unfold numBlocks
  have hq : (L + w - 1) / w ≤ L / w + 1 := by
    have h1 : L < w * (L / w + 1) := Nat.lt_mul_div_succ L hw
    have h2 : L + w - 1 < w * (L / w + 2) := by
      have : w * (L / w + 2) = w * (L / w + 1) + w := by ring
      omega
    have h3 : (L + w - 1) / w < L / w + 2 := Nat.div_lt_of_lt_mul h2
    omega
  have hdw : L / w * w ≤ L := Nat.div_mul_le_self L w
  have hd : L / w ≤ L := Nat.div_le_self L w
  nlinarith

/-- Uniform linear space bound: `S.span ≤ 380 * keys.length + 40` words for all `L ≥ 0`. -/
theorem Structure.span_le {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) :
    S.span ≤ 380 * keys.length + 40 := by
  unfold Structure.span
  have hki : S.keyToIdx.span ≤ 54 * keys.length + 10 := by
    have := S.keyToIdx.span_le
    rwa [keyToIdxEntries_length] at this
  by_cases hsmall : keys.length ≤ w
  · rw [ite_eq_left hsmall]
    have hft : WordRAM.span (smallFusionTree w keys) ≤ 126 * keys.length + 18 :=
      span_build_le (two_le_branching w) keys
    omega
  · rw [ite_eq_right hsmall]
    have hLgt : w < keys.length := by omega
    have hL'le : numBlocks w keys.length ≤ keys.length := numBlocks_le_self hw
    have hsum_ft : ∑ b : Fin (numBlocks w keys.length),
        WordRAM.span (blockFusionTree w keys b.val) ≤
        126 * keys.length + 18 * numBlocks w keys.length := by
      calc ∑ b : Fin (numBlocks w keys.length), WordRAM.span (blockFusionTree w keys b.val)
          ≤ ∑ b : Fin (numBlocks w keys.length), (126 * (blockKeys w keys b.val).length + 18) :=
            Finset.sum_le_sum fun b _ => span_build_le (two_le_branching w) _
        _ = 126 * (∑ b : Fin (numBlocks w keys.length), (blockKeys w keys b.val).length) +
              18 * numBlocks w keys.length := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              Nat.mul_comm (numBlocks w keys.length) 18]
        _ = 126 * keys.length + 18 * numBlocks w keys.length := by
            rw [sum_blockKeys_length hw keys]
    have hsum_pref : ∑ h : Fin (w + 1), (S.prefixTables h).span ≤
        (w + 1) * (54 * numBlocks w keys.length + 10) := by
      calc ∑ h : Fin (w + 1), (S.prefixTables h).span
          ≤ ∑ _h : Fin (w + 1), (54 * numBlocks w keys.length + 10) := by
            refine Finset.sum_le_sum fun h _ => ?_
            have h1 := (S.prefixTables h).span_le
            have h2 := prefixEntries_length_le w keys hw h.val
            omega
        _ = (w + 1) * (54 * numBlocks w keys.length + 10) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hprod : numBlocks w keys.length * (w + 1) ≤ 3 * keys.length :=
      numBlocks_mul_w_add_one_le hw hLgt
    have hpref_bound : (w + 1) * (54 * numBlocks w keys.length + 10) ≤ 172 * keys.length := by
      have : (w + 1) * (54 * numBlocks w keys.length + 10) =
          54 * (numBlocks w keys.length * (w + 1)) + 10 * (w + 1) := by ring
      omega
    omega

/-- Existence of a linear-space distance-sensitive predecessor structure for any sorted array of
`w`-bit keys with `4 ≤ w` and `6 * keys.length ≤ 2 ^ w`. -/
theorem exists_structure {w : ℕ} (hw : 4 ≤ w) {keys : List ℕ}
    (hsort : keys.Pairwise (· < ·)) (hfit : ∀ k ∈ keys, Fits w k)
    (hsize : 6 * keys.length ≤ 2 ^ w) :
    Nonempty (Structure w keys (by omega)) := by
  have hw_pos : 0 < w := by omega
  have hki_fit : ∀ e ∈ keyToIdxEntries keys, Fits w e.key := by
    intro e he
    simp only [keyToIdxEntries, List.mem_map, List.mem_finRange, true_and] at he
    obtain ⟨i, rfl⟩ := he
    exact hfit _ (List.getElem_mem i.isLt)
  obtain ⟨keyToIdx⟩ := FKS.exists_table hw (keyToIdxEntries_nodup hsort) hki_fit
    (by rw [keyToIdxEntries_length]; exact hsize)
  have hpref_exists : ∀ h : Fin (w + 1),
      Nonempty (FKS.Table w (prefixEntries w keys hw_pos h.val)) := by
    intro h
    have hlen_le : (prefixEntries w keys hw_pos h.val).length ≤ keys.length :=
      (prefixEntries_length_le w keys hw_pos h.val).trans (numBlocks_le_self hw_pos)
    have hp_fit : ∀ e ∈ prefixEntries w keys hw_pos h.val, Fits w e.key := by
      intro e he
      unfold prefixEntries at he
      rw [List.mem_filterMap] at he
      obtain ⟨p, hp, hfm⟩ := he
      simp only [List.mem_dedup, List.mem_map, List.mem_finRange, true_and] at hp
      obtain ⟨b0, rfl⟩ := hp
      dsimp only at hfm
      split at hfm
      · simp only [Option.some.injEq] at hfm
        subst hfm
        rw [Nat.shiftRight_eq_div_pow]
        exact lt_of_le_of_lt (Nat.div_le_self _ _)
          (hfit _ (List.getElem_mem (block_mul_lt hw_pos b0.isLt)))
      · simp at hfm
    exact FKS.exists_table hw (prefixEntries_nodup w keys hw_pos h.val) hp_fit (by omega)
  have hpref_all : ∀ h : Fin (w + 1), ∃ T : FKS.Table w (prefixEntries w keys hw_pos h.val), True :=
    fun h => let ⟨T⟩ := hpref_exists h; ⟨T, trivial⟩
  choose prefixTables _ using hpref_all
  exact ⟨⟨keyToIdx, prefixTables⟩⟩

end Papers.arxiv_2606_31030.DistPred
