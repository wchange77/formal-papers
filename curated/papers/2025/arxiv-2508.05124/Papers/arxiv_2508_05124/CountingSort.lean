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

public import Papers.arxiv_2508_05124.Defs
import CslibFrontier.Algorithms.Sorting.Counting

/-!
# Step-Counted Stable Counting Sort, LSD Radix Sort, and Alphabet Rank Compression

Deterministic linear-time stable counting sort (`countingSortCost`), multi-pass least-significant-
digit radix sort (`radixSortByKey`), and order-preserving alphabet rank compression (`rankCompress`)
for polynomial integer alphabets `[0, (max n 2)^c)`, verified directly against
`Cslib.Algorithms.CountingSort.position`.

## Main definitions

* `countingSortCost`: stable `O(n + K)` counting sort on `Array α` with keys in `[0, K)`.
* `radixSortByKey`: `passes`-pass LSD radix sort in base `base` (`O(passes * (n + base))`).
* `rankCompress`: maps `w : Array ℕ` over `[0, (max n 2)^c)` to an order-isomorphic array over
  `[1, n]` in `O((c + 1) * n)` steps.

## Main results

* `countingSortCost_spec`: exact permutation, sortedness, stability, and `O(n + K)` step bound.
* `radixSortByKey_spec`: exact permutation, sortedness, stability, and `O(passes * (n + base))`.
* `rankCompress_spec`: strict order-isomorphism, positive range `[1, n]`, and `O((c + 1) * n)`.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Algorithms.CountingSort

/-! ## Stable Counting Sort (`O(n + K)` Steps) -/

private def countFreqLoop {α : Type*} [Inhabited α] (items : Array α) (key : α → ℕ)
    (i : ℕ) (counts : Array ℕ) : CostM (Array ℕ) :=
  if h : i < items.size then
    let k := key (items[i]'h)
    let cur := counts.getD k 0
    (countFreqLoop items key (i + 1) (counts.setIfInBounds k (cur + 1))).bind fun out =>
      CostM.charge 3 out
  else
    CostM.charge 1 counts
termination_by items.size - i

private def prefixSumLoop (counts : Array ℕ) (K b acc : ℕ) (starts : Array ℕ) :
    CostM (Array ℕ) :=
  if b < K then
    let c := counts.getD b 0
    (prefixSumLoop counts K (b + 1) (acc + c) (starts.push acc)).bind fun out =>
      CostM.charge 3 out
  else
    CostM.charge 1 starts
termination_by K - b

private def scatterLoop {α : Type*} [Inhabited α] (items : Array α) (key : α → ℕ)
    (i : ℕ) (starts : Array ℕ) (out : Array α) : CostM (Array α) :=
  if h : i < items.size then
    let x := items[i]'h
    let k := key x
    let pos := starts.getD k 0
    (scatterLoop items key (i + 1) (starts.setIfInBounds k (pos + 1))
      (out.setIfInBounds pos x)).bind fun res =>
      CostM.charge 5 res
  else
    CostM.charge 1 out
termination_by items.size - i

/-- Stable step-counted counting sort of `items` by `key : α → ℕ` with keys `< K`. -/
def countingSortCost {α : Type*} [Inhabited α] (items : Array α) (key : α → ℕ) (K : ℕ) :
    CostM (Array α) :=
  if items.size = 0 then
    CostM.charge 1 #[]
  else
    (CostM.replicate K 0).bind fun counts0 =>
      (countFreqLoop items key 0 counts0).bind fun counts =>
        (prefixSumLoop counts K 0 0 #[]).bind fun starts =>
          (CostM.replicate items.size (items.getD 0 default)).bind fun out0 =>
            scatterLoop items key 0 starts out0

theorem array_getD_setIfInBounds {α : Type*} (a : Array α) (idx : ℕ) (v d : α)
    (hidx : idx < a.size) (j : ℕ) :
    (a.setIfInBounds idx v).getD j d = if idx = j then v else a.getD j d := by
  have hset : a.setIfInBounds idx v = a.set idx v hidx := by
    simp [Array.setIfInBounds, hidx]
  rw [hset]
  by_cases hj : j < a.size
  · rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by rw [Array.size_set]; exact hj),
      Array.getElem?_eq_getElem hj, Option.getD_some, Option.getD_some, Array.getElem_set]
  · have hne : idx ≠ j := by omega
    simp only [hne, ↓reduceIte]
    rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by rw [Array.size_set]; omega),
      Array.getElem?_eq_none (by omega)]

private theorem countFreqLoop_spec {α : Type*} [Inhabited α] (items : Array α) (key : α → ℕ)
    (K : ℕ) (hK : ∀ j (hj : j < items.size), key (items[j]'hj) < K) :
    let keyFn := fun t => key (items.getD t default)
    ∀ (i : ℕ) (counts : Array ℕ), i ≤ items.size → counts.size = K →
      (∀ b < K, counts.getD b 0 = Nat.count (fun t => keyFn t = b) i) →
      let res := countFreqLoop items key i counts
      res.val.size = K ∧
      res.cost ≤ 3 * (items.size - i) + 1 ∧
      ∀ b < K, res.val.getD b 0 = Nat.count (fun t => keyFn t = b) items.size := by
  intro keyFn i
  induction hrem : items.size - i generalizing i with
  | zero =>
    intro counts hi hsz hprev
    have heq : i = items.size := by omega
    subst heq
    rw [countFreqLoop]
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, hprev⟩
  | succ rem ih =>
    intro counts hi hsz hprev
    have hilt : i < items.size := by omega
    rw [countFreqLoop]
    simp only [hilt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    set k := key (items[i]'hilt)
    have hklt : k < K := hK i hilt
    have hkey_i : keyFn i = k := by
      simp only [keyFn, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hilt,
        Option.getD_some, k]
    set counts' := counts.setIfInBounds k (counts.getD k 0 + 1)
    have hsz' : counts'.size = K := by simp [counts', hsz]
    have hprev' : ∀ b < K, counts'.getD b 0 = Nat.count (fun t => keyFn t = b) (i + 1) := by
      intro b hb
      rw [array_getD_setIfInBounds counts k _ 0 (by omega) b, Nat.count_succ, hkey_i]
      by_cases hkb : k = b
      · subst hkb
        simp only [↓reduceIte, hprev k hklt]
      · simp only [hkb, ↓reduceIte, hprev b hb, Nat.add_zero]
    obtain ⟨h1, h2, h3⟩ := ih (i + 1) (by omega) counts' (by omega) hsz' hprev'
    exact ⟨h1, by omega, h3⟩

private theorem prefixSumLoop_spec (counts : Array ℕ) (K : ℕ) (keyFn : ℕ → ℕ) (n : ℕ)
    (hcnt : ∀ b < K, counts.getD b 0 = Nat.count (fun t => keyFn t = b) n) :
    ∀ (b acc : ℕ) (starts : Array ℕ), b ≤ K → starts.size = b →
      acc = Nat.count (fun t => keyFn t < b) n →
      (∀ c < b, starts.getD c 0 = Nat.count (fun t => keyFn t < c) n) →
      let res := prefixSumLoop counts K b acc starts
      res.val.size = K ∧
      res.cost ≤ 3 * (K - b) + 1 ∧
      ∀ c < K, res.val.getD c 0 = Nat.count (fun t => keyFn t < c) n := by
  intro b
  induction hrem : K - b generalizing b with
  | zero =>
    intro acc starts hb hsz _ hprev
    have heq : b = K := by omega
    subst heq
    rw [prefixSumLoop]
    simp only [lt_irrefl, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, hprev⟩
  | succ rem ih =>
    intro acc starts hb hsz hacc hprev
    have hblt : b < K := by omega
    rw [prefixSumLoop]
    simp only [hblt, ↓reduceIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    have hacc' : acc + counts.getD b 0 = Nat.count (fun t => keyFn t < b + 1) n := by
      rw [hacc, hcnt b hblt, ← count_lt_succ]
    have hprev' : ∀ c < b + 1, (starts.push acc).getD c 0 = Nat.count (fun t => keyFn t < c) n := by
      intro c hc
      by_cases hcb : c < b
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_push]; omega),
          Option.getD_some, Array.getElem_push_lt (by omega)]
        have h1 := hprev c hcb
        rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some] at h1
      · have hceq : c = b := by omega
        subst hceq
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_push]; omega),
          Option.getD_some]
        have : starts.size = c := hsz
        subst this
        rw [Array.getElem_push_eq, hacc]
    obtain ⟨h1, h2, h3⟩ :=
      ih (b + 1) (by omega) (acc + counts.getD b 0) (starts.push acc)
        (by omega) (by rw [Array.size_push, hsz]) hacc' hprev'
    exact ⟨h1, by omega, h3⟩

private theorem scatterLoop_spec {α : Type*} [Inhabited α] (items : Array α) (key : α → ℕ)
    (K : ℕ) (hK : ∀ j (hj : j < items.size), key (items[j]'hj) < K) :
    let keyFn := fun t => key (items.getD t default)
    ∀ (i : ℕ) (starts : Array ℕ) (out : Array α),
      i ≤ items.size → starts.size = K → out.size = items.size →
      (∀ b < K, starts.getD b 0 =
        Nat.count (fun t => keyFn t < b) items.size + Nat.count (fun t => keyFn t = b) i) →
      (∀ t < i, out.getD (position keyFn items.size t) default = items.getD t default) →
      let res := scatterLoop items key i starts out
      res.val.size = items.size ∧
      res.cost ≤ 5 * (items.size - i) + 1 ∧
      ∀ t < items.size,
        res.val.getD (position keyFn items.size t) default = items.getD t default := by
  intro keyFn i
  induction hrem : items.size - i generalizing i with
  | zero =>
    intro starts out hi _ houtsz _ hplaced
    have heq : i = items.size := by omega
    subst heq
    rw [scatterLoop]
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨houtsz, by omega, hplaced⟩
  | succ rem ih =>
    intro starts out hi hssz houtsz hstarts hplaced
    have hilt : i < items.size := by omega
    rw [scatterLoop]
    simp only [hilt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    set x := items[i]'hilt
    set k := key x
    have hklt : k < K := hK i hilt
    have hx_getD : items.getD i default = x := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hilt, Option.getD_some]
    have hkey_i : keyFn i = k := by simp only [keyFn, hx_getD, k]
    set pos := starts.getD k 0
    have hpos_eq : pos = position keyFn items.size i := by
      rw [show pos = starts.getD k 0 from rfl, hstarts k hklt, position, hkey_i]
    have hpos_lt : pos < items.size := by rw [hpos_eq]; exact position_lt keyFn hilt
    set starts' := starts.setIfInBounds k (pos + 1)
    set out' := out.setIfInBounds pos x
    have hssz' : starts'.size = K := by simp [starts', hssz]
    have houtsz' : out'.size = items.size := by simp [out', houtsz]
    have hstarts' : ∀ b < K, starts'.getD b 0 =
        Nat.count (fun t => keyFn t < b) items.size + Nat.count (fun t => keyFn t = b) (i + 1) := by
      intro b hb
      rw [array_getD_setIfInBounds starts k (pos + 1) 0 (by omega) b, Nat.count_succ, hkey_i]
      by_cases hkb : k = b
      · subst hkb
        simp only [↓reduceIte, pos, hstarts k hklt]
        omega
      · simp only [hkb, ↓reduceIte, Nat.add_zero, hstarts b hb]
    have hplaced' : ∀ t < i + 1,
        out'.getD (position keyFn items.size t) default = items.getD t default := by
      intro t ht
      rw [array_getD_setIfInBounds out pos x default (by omega)]
      by_cases hti : t = i
      · subst hti
        simp only [hpos_eq, ↓reduceIte, hx_getD]
      · have hne : pos ≠ position keyFn items.size t := by
          rw [hpos_eq]
          intro heq
          have hinj := position_injective keyFn items.size
            (a₁ := ⟨i, hilt⟩) (a₂ := ⟨t, by omega⟩) heq
          simp at hinj
          exact hti hinj.symm
        simp only [hne, ↓reduceIte]
        exact hplaced t (by omega)
    obtain ⟨h1, h2, h3⟩ :=
      ih (i + 1) (by omega) starts' out' (by omega) hssz' houtsz' hstarts' hplaced'
    refine ⟨h1, by omega, h3⟩

/-- Helper: given a bijection `f : Fin n → Fin n` and two arrays `a, b` of size `n` with
`b[f i] = a[i]`, `b.toList.Perm a.toList`. -/
private theorem perm_of_bijective_getElem {α : Type*} {a b : Array α}
    (hsz : b.size = a.size) (f : Fin a.size → Fin a.size) (hf : Function.Bijective f)
    (heq : ∀ i : Fin a.size, b[(f i).val]'(by omega) = a[i.val]'i.isLt) :
    b.toList.Perm a.toList := by
  have hperm_fin : ((List.finRange a.size).map f).Perm (List.finRange a.size) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange a.size).map hf.1)
      (List.nodup_finRange a.size)]
    intro y
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact hf.2 y
  have hb_eq : b.toList =
      (List.finRange a.size).map (fun j : Fin a.size => b[j.val]'(by omega)) := by
    apply List.ext_getElem
    · simp [hsz]
    · intro i hi1 hi2
      simp [Array.getElem_toList]
  have ha_eq : a.toList =
      ((List.finRange a.size).map f).map (fun j : Fin a.size => b[j.val]'(by omega)) := by
    rw [List.map_map]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_toList, List.getElem_map, List.getElem_finRange, Function.comp_apply]
      exact (heq ⟨i, by simpa using hi1⟩).symm
  rw [hb_eq, ha_eq]
  exact (hperm_fin.map _).symm

/-- Exact specification of `countingSortCost`: permutation, sortedness, stability, and
`O(n + K)` deterministic step bound. -/
theorem countingSortCost_spec {α : Type*} [Inhabited α] (items : Array α) (key : α → ℕ) (K : ℕ)
    (hK : ∀ j (hj : j < items.size), key (items[j]'hj) < K) :
    let res := countingSortCost items key K
    res.val.size = items.size ∧
    res.cost ≤ 10 * items.size + 4 * K + 6 ∧
    res.val.toList.Perm items.toList ∧
    (res.val.toList.Pairwise fun x y => key x ≤ key y) ∧
    (∀ R : α → α → Prop,
      (items.toList.Pairwise fun x y => key x = key y → R x y) →
      res.val.toList.Pairwise fun x y => key x < key y ∨ (key x = key y ∧ R x y)) := by
  unfold countingSortCost
  by_cases h0 : items.size = 0
  · simp only [h0, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    have hnil : items.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
    refine ⟨by simp, by omega, by simp [hnil], by simp, fun R _ => by simp⟩
  · simp only [h0, ↓reduceIte, CostM.val_bind, CostM.cost_bind, CostM.val_replicate,
      CostM.cost_replicate]
    set keyFn := fun t => key (items.getD t default)
    obtain ⟨hc_sz, hc_cost, hc_val⟩ :=
      countFreqLoop_spec items key K hK 0 (Array.replicate K 0) (Nat.zero_le _) (by simp)
        (fun b hb => by simp [Array.getD_eq_getD_getElem?, hb])
    set counts := (countFreqLoop items key 0 (Array.replicate K 0)).val
    obtain ⟨hs_sz, hs_cost, hs_val⟩ :=
      prefixSumLoop_spec counts K keyFn items.size hc_val 0 0 #[] (Nat.zero_le _) rfl
        (by simp) (fun _ h => by omega)
    set starts := (prefixSumLoop counts K 0 0 #[]).val
    obtain ⟨ho_sz, ho_cost, ho_val⟩ :=
      scatterLoop_spec items key K hK 0 starts (Array.replicate items.size (items.getD 0 default))
        (Nat.zero_le _) hs_sz (by simp)
        (fun b hb => by rw [hs_val b hb, Nat.count_zero, Nat.add_zero]) (fun _ h => by omega)
    set out := (scatterLoop items key 0 starts
      (Array.replicate items.size (items.getD 0 default))).val
    have ho_getElem : ∀ i (hi : i < items.size),
        out[position keyFn items.size i]'(by rw [ho_sz]; exact position_lt keyFn hi) =
          items[i]'hi := by
      intro i hi
      have h := ho_val i hi
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by rw [ho_sz]; exact position_lt keyFn hi),
        Array.getElem?_eq_getElem hi, Option.getD_some, Option.getD_some] at h
      exact h
    let posFin : Fin items.size → Fin items.size :=
      fun i => ⟨position keyFn items.size i.val, position_lt keyFn i.isLt⟩
    have hbij : Function.Bijective posFin := position_bijective keyFn items.size
    have hperm : out.toList.Perm items.toList :=
      perm_of_bijective_getElem ho_sz posFin hbij (fun i => ho_getElem i.val i.isLt)
    have hkey_get : ∀ i (hi : i < items.size), keyFn i = key (items[i]'hi) := by
      intro i hi
      simp only [keyFn, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    have hstab : ∀ R : α → α → Prop,
        (items.toList.Pairwise fun x y => key x = key y → R x y) →
        out.toList.Pairwise fun x y => key x < key y ∨ (key x = key y ∧ R x y) := by
      intro R hR
      rw [List.pairwise_iff_getElem] at hR ⊢
      intro a b ha hb hab
      have ha' : a < items.size := by rw [← ho_sz]; simpa using ha
      have hb' : b < items.size := by rw [← ho_sz]; simpa using hb
      obtain ⟨ia, hia⟩ := hbij.2 ⟨a, ha'⟩
      obtain ⟨ib, hib⟩ := hbij.2 ⟨b, hb'⟩
      have ha_eq : position keyFn items.size ia.val = a := congrArg Fin.val hia
      have hb_eq : position keyFn items.size ib.val = b := congrArg Fin.val hib
      have hout_a : out.toList[a]'ha = items[ia.val]'ia.isLt := by
        rw [Array.getElem_toList]
        have h := ho_getElem ia.val ia.isLt
        convert h using 2; exact ha_eq.symm
      have hout_b : out.toList[b]'hb = items[ib.val]'ib.isLt := by
        rw [Array.getElem_toList]
        have h := ho_getElem ib.val ib.isLt
        convert h using 2; exact hb_eq.symm
      rw [hout_a, hout_b]
      have hle : key (items[ia.val]'ia.isLt) ≤ key (items[ib.val]'ib.isLt) := by
        by_contra hgt
        have hlt_k : keyFn ib.val < keyFn ia.val := by
          rw [hkey_get _ ia.isLt, hkey_get _ ib.isLt]; omega
        have := position_lt_key keyFn ib.isLt hlt_k
        omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        have hkeq : keyFn ia.val = keyFn ib.val := by
          rw [hkey_get _ ia.isLt, hkey_get _ ib.isLt, heq]
        have hlt_idx : ia.val < ib.val := by
          by_contra hge
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with hsame | hgt
          · have : ia = ib := Fin.ext hsame.symm
            rw [this] at ha_eq; omega
          · have := position_lt_same keyFn items.size hgt hkeq.symm
            omega
        have h1 := hR ia.val ib.val (by simp) (by simp) hlt_idx
        simpa [Array.getElem_toList] using h1 heq
    have hsorted : out.toList.Pairwise fun x y => key x ≤ key y := by
      have h := hstab (fun _ _ => True) (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ _ => trivial)
      exact h.imp fun hxy => by rcases hxy with hlt | ⟨heq, _⟩ <;> omega
    refine ⟨ho_sz, ?_, hperm, hsorted, hstab⟩
    simp only [Nat.sub_zero] at hc_cost hs_cost ho_cost
    omega

/-! ## Multi-Pass LSD Radix Sort (`O(passes * (n + base))`) -/

private def radixPassesLoop {α : Type*} [Inhabited α] (key : α → ℕ) (base : ℕ) :
    ℕ → ℕ → Array α → CostM (Array α)
  | 0, _, cur => CostM.charge 1 cur
  | rem + 1, div, cur =>
    (countingSortCost cur (fun x => (key x / div) % base) base).bind fun nxt =>
      (radixPassesLoop key base rem (div * base) nxt).bind fun out => CostM.charge 2 out

/-- Multi-pass LSD radix sort of `items` by `key` in base `base ≥ 2` using `passes` counting-sort
passes. Sorts all items with `key x < base ^ passes` in `O(passes * (n + base))` steps. -/
def radixSortByKey {α : Type*} [Inhabited α] (items : Array α) (key : α → ℕ)
    (base passes : ℕ) : CostM (Array α) :=
  radixPassesLoop key base passes 1 items

private theorem radixPassesLoop_spec {α : Type*} [Inhabited α] (key : α → ℕ) (base : ℕ)
    (hbase : 0 < base) :
    ∀ (passes div : ℕ) (cur : Array α),
      (cur.toList.Pairwise fun x y => key x % div ≤ key y % div) →
      let res := radixPassesLoop key base passes div cur
      res.val.size = cur.size ∧
      res.cost ≤ passes * (10 * cur.size + 4 * base + 8) + 1 ∧
      res.val.toList.Perm cur.toList ∧
      (res.val.toList.Pairwise fun x y =>
        key x % (div * base ^ passes) ≤ key y % (div * base ^ passes)) := by
  intro passes
  induction passes with
  | zero =>
    intro div cur hpw
    simp only [radixPassesLoop, CostM.val_charge, CostM.cost_charge, Nat.zero_mul, Nat.zero_add,
      Nat.pow_zero, Nat.mul_one]
    exact ⟨trivial, le_rfl, List.Perm.refl _, hpw⟩
  | succ p ih =>
    intro div cur hpw
    simp only [radixPassesLoop, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    set cs := countingSortCost cur (fun x => (key x / div) % base) base
    obtain ⟨hcs_sz, hcs_cost, hcs_perm, _, hcs_stab⟩ :=
      countingSortCost_spec cur (fun x => (key x / div) % base) base
        (fun j hj => Nat.mod_lt _ hbase)
    have hpw_nxt : cs.val.toList.Pairwise fun x y =>
        key x % (div * base) ≤ key y % (div * base) := by
      have hpw_imp : cur.toList.Pairwise fun x y =>
          (key x / div) % base = (key y / div) % base → key x % div ≤ key y % div :=
        hpw.imp fun {x y} h (_ : (key x / div) % base = (key y / div) % base) => h
      have h1 := hcs_stab (fun x y => key x % div ≤ key y % div) hpw_imp
      refine h1.imp fun {x y} hxy => ?_
      have hx : key x % (div * base) = key x % div + div * ((key x / div) % base) := by
        rw [Nat.mod_mul, Nat.add_comm]
      have hy : key y % (div * base) = key y % div + div * ((key y / div) % base) := by
        rw [Nat.mod_mul, Nat.add_comm]
      rw [hx, hy]
      rcases hxy with hlt | ⟨heq, hrem⟩
      · by_cases hdiv0 : div = 0
        · subst hdiv0; simp at hlt
        · have hdiv_pos : 0 < div := Nat.pos_of_ne_zero hdiv0
          have hxm : key x % div < div := Nat.mod_lt _ hdiv_pos
          have hmul : div * ((key x / div) % base + 1) ≤ div * ((key y / div) % base) :=
            Nat.mul_le_mul_left div (by omega)
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
      · rw [heq]; omega
    obtain ⟨hr_sz, hr_cost, hr_perm, hr_pw⟩ := ih (div * base) cs.val hpw_nxt
    have hpow : div * base ^ (p + 1) = div * base * base ^ p := by
      rw [Nat.pow_succ', ← Nat.mul_assoc]
    rw [hcs_sz] at hr_sz hr_cost
    refine ⟨hr_sz, ?_, hr_perm.trans hcs_perm, by rw [hpow]; exact hr_pw⟩
    have hmul : (p + 1) * (10 * cur.size + 4 * base + 8) =
        p * (10 * cur.size + 4 * base + 8) + (10 * cur.size + 4 * base + 8) := by
      rw [Nat.add_mul, Nat.one_mul]
    change (countingSortCost cur (fun x => (key x / div) % base) base).cost +
      ((radixPassesLoop key base p (div * base) cs.val).cost + 2) ≤ _
    omega

/-- Exact specification of `radixSortByKey`: sorts any array whose keys are `< base ^ passes`
in `O(passes * (n + base))` steps. -/
theorem radixSortByKey_spec {α : Type*} [Inhabited α] (items : Array α) (key : α → ℕ)
    (base passes : ℕ) (hbase : 0 < base)
    (hbound : ∀ i (hi : i < items.size), key (items[i]'hi) < base ^ passes) :
    let res := radixSortByKey items key base passes
    res.val.size = items.size ∧
    res.cost ≤ passes * (10 * items.size + 4 * base + 8) + 1 ∧
    res.val.toList.Perm items.toList ∧
    (res.val.toList.Pairwise fun x y => key x ≤ key y) := by
  have hpw0 : items.toList.Pairwise fun x y => key x % 1 ≤ key y % 1 :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => by simp only [Nat.mod_one, le_refl]
  obtain ⟨hsz, hcost, hperm, hpw⟩ := radixPassesLoop_spec key base hbase passes 1 items hpw0
  simp only [Nat.one_mul] at hpw
  unfold radixSortByKey
  have hmem_lt : ∀ x ∈ (radixPassesLoop key base passes 1 items).val.toList,
      key x < base ^ passes := by
    intro x hx
    have hx' : x ∈ items.toList := hperm.mem_iff.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx'
    simpa [Array.getElem_toList] using hbound i (by simpa using hi)
  have hpw' : (radixPassesLoop key base passes 1 items).val.toList.Pairwise fun x y =>
      key x ≤ key y := by
    rw [List.pairwise_iff_getElem] at hpw ⊢
    intro i j hi hj hij
    have h1 := hpw i j hi hj hij
    have hlt_i := hmem_lt _ (List.getElem_mem hi)
    have hlt_j := hmem_lt _ (List.getElem_mem hj)
    rwa [Nat.mod_eq_of_lt hlt_i, Nat.mod_eq_of_lt hlt_j] at h1
  exact ⟨hsz, hcost, hperm, hpw'⟩

/-! ## Alphabet Rank Compression (`O((c + 1) * n)` for `σ ≤ (max n 2)^c`) -/

private def pairWithIdxLoop (w : Array ℕ) (i : ℕ) (acc : Array (ℕ × ℕ)) :
    CostM (Array (ℕ × ℕ)) :=
  if h : i < w.size then
    (pairWithIdxLoop w (i + 1) (acc.push (w[i]'h, i))).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by w.size - i

private def assignRanksLoop (sorted : Array (ℕ × ℕ)) (i prevVal curRank : ℕ)
    (out : Array ℕ) : CostM (Array ℕ) :=
  if h : i < sorted.size then
    let p := sorted[i]'h
    let nextRank := if i = 0 ∨ p.1 = prevVal then curRank else curRank + 1
    (assignRanksLoop sorted (i + 1) p.1 nextRank (out.setIfInBounds p.2 nextRank)).bind
      fun res => CostM.charge 4 res
  else
    CostM.charge 1 out
termination_by sorted.size - i

/-- Compress `w : Array ℕ` over `[0, (max w.size 2)^c)` into an order-isomorphic array over
`[1, w.size]` in deterministic `O((c + 1) * w.size)` steps. -/
def rankCompress (w : Array ℕ) (c : ℕ) : CostM (Array ℕ) :=
  if w.size = 0 then
    CostM.charge 1 #[]
  else
    let base := max w.size 2
    (pairWithIdxLoop w 0 #[]).bind fun pairs =>
      (radixSortByKey pairs Prod.fst base c).bind fun sorted =>
        (CostM.replicate w.size 0).bind fun out0 =>
          assignRanksLoop sorted 0 (sorted.getD 0 (0, 0)).1 1 out0

private theorem pairWithIdxLoop_spec (w : Array ℕ) :
    ∀ (i : ℕ) (acc : Array (ℕ × ℕ)), i ≤ w.size → acc.size = i →
      (∀ j < i, acc.getD j (0, 0) = (w.getD j 0, j)) →
      let res := pairWithIdxLoop w i acc
      res.val.size = w.size ∧
      res.cost ≤ 2 * (w.size - i) + 1 ∧
      ∀ j < w.size, res.val.getD j (0, 0) = (w.getD j 0, j) := by
  intro i
  induction hrem : w.size - i generalizing i with
  | zero =>
    intro acc hi hsz hprev
    have heq : i = w.size := by omega
    subst heq
    rw [pairWithIdxLoop]
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, hprev⟩
  | succ rem ih =>
    intro acc hi hsz hprev
    have hilt : i < w.size := by omega
    rw [pairWithIdxLoop]
    simp only [hilt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    have hprev' : ∀ j < i + 1, (acc.push (w[i]'hilt, i)).getD j (0, 0) = (w.getD j 0, j) := by
      intro j hj
      by_cases hji : j < i
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_push]; omega),
          Option.getD_some, Array.getElem_push_lt (by omega)]
        have h := hprev j hji
        rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega),
          Option.getD_some] at h
      · have hjeq : j = i := by omega
        subst hjeq
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [Array.size_push]; omega),
          Option.getD_some]
        have h1 : (acc.push (w[j]'hilt, j))[j]'(by rw [Array.size_push]; omega) =
            (w[j]'hilt, j) := by
          have : acc.size = j := hsz
          subst this
          rw [Array.getElem_push_eq]
        rw [h1, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hilt, Option.getD_some]
    obtain ⟨h1, h2, h3⟩ :=
      ih (i + 1) (by omega) (acc.push (w[i]'hilt, i)) (by omega)
        (by rw [Array.size_push, hsz]) hprev'
    exact ⟨h1, by omega, h3⟩

private theorem assignRanksLoop_spec (sorted : Array (ℕ × ℕ))
    (hsorted : sorted.toList.Pairwise fun x y => x.1 ≤ y.1)
    (hidx_lt : ∀ j (hj : j < sorted.size), (sorted[j]'hj).2 < sorted.size)
    (hidx_inj : ∀ j₁ j₂ (h₁ : j₁ < sorted.size) (h₂ : j₂ < sorted.size),
      (sorted[j₁]'h₁).2 = (sorted[j₂]'h₂).2 → j₁ = j₂) :
    ∀ (i prevVal curRank : ℕ) (out : Array ℕ),
      i ≤ sorted.size → out.size = sorted.size →
      1 ≤ curRank → curRank ≤ max 1 i →
      (0 < i → prevVal = (sorted.getD (i - 1) (0, 0)).1) →
      (∀ j < i,
        let p := sorted.getD j (0, 0)
        1 ≤ out.getD p.2 0 ∧ out.getD p.2 0 ≤ curRank ∧
        (out.getD p.2 0 = curRank ↔ p.1 = prevVal)) →
      (∀ j₁ j₂, j₁ < i → j₂ < i →
        (out.getD (sorted.getD j₁ (0, 0)).2 0 < out.getD (sorted.getD j₂ (0, 0)).2 0 ↔
          (sorted.getD j₁ (0, 0)).1 < (sorted.getD j₂ (0, 0)).1)) →
      let res := assignRanksLoop sorted i prevVal curRank out
      res.val.size = sorted.size ∧
      res.cost ≤ 4 * (sorted.size - i) + 1 ∧
      (∀ j < sorted.size,
        let p := sorted.getD j (0, 0)
        1 ≤ res.val.getD p.2 0 ∧ res.val.getD p.2 0 ≤ sorted.size) ∧
      (∀ j₁ j₂, j₁ < sorted.size → j₂ < sorted.size →
        (res.val.getD (sorted.getD j₁ (0, 0)).2 0 < res.val.getD (sorted.getD j₂ (0, 0)).2 0 ↔
          (sorted.getD j₁ (0, 0)).1 < (sorted.getD j₂ (0, 0)).1)) := by
  have hgetD_s : ∀ j (hj : j < sorted.size), sorted.getD j (0, 0) = sorted[j]'hj := fun j hj => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
  have hmono : ∀ j₁ j₂, j₁ < sorted.size → j₂ < sorted.size → j₁ ≤ j₂ →
      (sorted.getD j₁ (0, 0)).1 ≤ (sorted.getD j₂ (0, 0)).1 := by
    intro j₁ j₂ h₁ h₂ hle
    rw [hgetD_s j₁ h₁, hgetD_s j₂ h₂]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have := List.pairwise_iff_getElem.mp hsorted j₁ j₂ (by simpa using h₁) (by simpa using h₂) hlt
      simpa [Array.getElem_toList] using this
  intro i
  induction hrem : sorted.size - i generalizing i with
  | zero =>
    intro prevVal curRank out hi houtsz hcr1 hcr_le _ hprev hord
    have heq : i = sorted.size := by omega
    subst heq
    rw [assignRanksLoop]
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    refine ⟨houtsz, by omega, fun j hj => ?_, hord⟩
    obtain ⟨h1, h2, _⟩ := hprev j hj
    exact ⟨h1, by omega⟩
  | succ rem ih =>
    intro prevVal curRank out hi houtsz hcr1 hcr_le hprevVal hprev hord
    have hilt : i < sorted.size := by omega
    rw [assignRanksLoop]
    simp only [hilt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    set p := sorted[i]'hilt
    set nextRank := if i = 0 ∨ p.1 = prevVal then curRank else curRank + 1
    set out' := out.setIfInBounds p.2 nextRank
    have houtsz' : out'.size = sorted.size := by simp [out', houtsz]
    have hp2_lt : p.2 < sorted.size := hidx_lt i hilt
    have hget_out' : ∀ j < i + 1,
        out'.getD (sorted.getD j (0, 0)).2 0 =
          if j = i then nextRank else out.getD (sorted.getD j (0, 0)).2 0 := by
      intro j hj
      rw [array_getD_setIfInBounds out p.2 nextRank 0 (by omega)]
      by_cases hji : j = i
      · subst hji
        simp only [hgetD_s j hilt, ↓reduceIte, p]
      · have hne : p.2 ≠ (sorted.getD j (0, 0)).2 := by
          rw [hgetD_s j (by omega)]
          intro heq
          exact hji (hidx_inj i j hilt (by omega) heq).symm
        simp only [hne, hji, ↓reduceIte]
    have hprev' : ∀ j < i + 1,
        let q := sorted.getD j (0, 0)
        1 ≤ out'.getD q.2 0 ∧ out'.getD q.2 0 ≤ nextRank ∧
        (out'.getD q.2 0 = nextRank ↔ q.1 = p.1) := by
      intro j hj
      dsimp only
      rw [hget_out' j hj]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, hgetD_s j hilt, p, le_rfl, and_true]
        dsimp only [nextRank]; split_ifs <;> omega
      · simp only [hji, ↓reduceIte]
        have hjlt : j < i := by omega
        obtain ⟨h1, h2, h3⟩ := hprev j hjlt
        have hipos : 0 < i := by omega
        have hpv : prevVal = (sorted.getD (i - 1) (0, 0)).1 := hprevVal hipos
        have hle_pv : (sorted.getD j (0, 0)).1 ≤ prevVal := by
          rw [hpv]; exact hmono j (i - 1) (by omega) (by omega) (by omega)
        have hpv_le_p : prevVal ≤ p.1 := by
          rw [hpv, show p.1 = (sorted.getD i (0, 0)).1 by rw [hgetD_s i hilt]]
          exact hmono (i - 1) i (by omega) hilt (by omega)
        by_cases hpeq : p.1 = prevVal
        · have hnr : nextRank = curRank := by simp [nextRank, hpeq]
          rw [hnr, hpeq]; exact ⟨h1, h2, h3⟩
        · have hnr : nextRank = curRank + 1 := by
            simp [nextRank, show i ≠ 0 by omega, hpeq]
          rw [hnr]
          exact ⟨h1, by omega, ⟨fun h => by omega, fun h => by omega⟩⟩
    have hord' : ∀ j₁ j₂, j₁ < i + 1 → j₂ < i + 1 →
        (out'.getD (sorted.getD j₁ (0, 0)).2 0 < out'.getD (sorted.getD j₂ (0, 0)).2 0 ↔
          (sorted.getD j₁ (0, 0)).1 < (sorted.getD j₂ (0, 0)).1) := by
      intro j₁ j₂ h₁ h₂
      rw [hget_out' j₁ h₁, hget_out' j₂ h₂]
      by_cases h1i : j₁ = i <;> by_cases h2i : j₂ = i
      · subst h1i; subst h2i; simp
      · subst h1i
        simp only [↓reduceIte, h2i]
        have hj2 : j₂ < j₁ := by omega
        obtain ⟨_, h2le, _⟩ := hprev j₂ hj2
        have hle_j2 : (sorted.getD j₂ (0, 0)).1 ≤ (sorted.getD j₁ (0, 0)).1 :=
          hmono j₂ j₁ (by omega) hilt (by omega)
        have hnr_ge : curRank ≤ nextRank := by dsimp only [nextRank]; split_ifs <;> omega
        exact ⟨fun h => by omega, fun h => by omega⟩
      · subst h2i
        simp only [h1i, ↓reduceIte]
        have hj1 : j₁ < j₂ := by omega
        obtain ⟨_, h1le, h1eq⟩ := hprev j₁ hj1
        have hipos : 0 < j₂ := by omega
        have hpv : prevVal = (sorted.getD (j₂ - 1) (0, 0)).1 := hprevVal hipos
        have hle_pv : (sorted.getD j₁ (0, 0)).1 ≤ prevVal := by
          rw [hpv]; exact hmono j₁ (j₂ - 1) (by omega) (by omega) (by omega)
        have hp_eq_s : (sorted.getD j₂ (0, 0)).1 = p.1 := by rw [hgetD_s j₂ hilt]
        have hpv_le_p : prevVal ≤ p.1 := by
          rw [hpv, ← hp_eq_s]; exact hmono (j₂ - 1) j₂ (by omega) hilt (by omega)
        rw [hp_eq_s]
        by_cases hpeq : p.1 = prevVal
        · have hnr : nextRank = curRank := by simp [nextRank, hpeq]
          rw [hnr]
          constructor
          · intro hlt
            have hne : (sorted.getD j₁ (0, 0)).1 ≠ prevVal := fun h => by
              have := h1eq.mpr h; omega
            omega
          · intro hlt
            have hne : out.getD (sorted.getD j₁ (0, 0)).2 0 ≠ curRank := fun h => by
              have := h1eq.mp h; omega
            omega
        · have hnr : nextRank = curRank + 1 := by
            simp [nextRank, show j₂ ≠ 0 by omega, hpeq]
          rw [hnr]
          exact ⟨fun _ => by omega, fun _ => by omega⟩
      · simp only [h1i, h2i, ↓reduceIte]
        exact hord j₁ j₂ (by omega) (by omega)
    have hnr1 : 1 ≤ nextRank := by dsimp only [nextRank]; split_ifs <;> omega
    have hnr_le : nextRank ≤ max 1 (i + 1) := by dsimp only [nextRank]; split_ifs <;> omega
    obtain ⟨h1, h2, h3, h4⟩ :=
      ih (i + 1) (by omega) p.1 nextRank out' (by omega) houtsz' hnr1 hnr_le
        (fun _ => by simp only [Nat.add_sub_cancel]; exact congrArg Prod.fst (hgetD_s i hilt).symm)
        hprev' hord'
    exact ⟨h1, by omega, h3, h4⟩

/-- Exact specification of `rankCompress`: maps any array over `[0, (max n 2)^c)` to an
order-isomorphic array of positive integers in `[1, n]` in `O((c + 1) * n)` steps. -/
theorem rankCompress_spec (w : Array ℕ) (c : ℕ)
    (hbound : ∀ i (hi : i < w.size), w[i]'hi < (max w.size 2) ^ c) :
    let res := rankCompress w c
    res.val.size = w.size ∧
    res.cost ≤ (14 * c + 7) * w.size + 12 * c + 6 ∧
    (∀ i < w.size, 1 ≤ res.val.getD i 0 ∧ res.val.getD i 0 ≤ w.size) ∧
    (∀ i j, i < w.size → j < w.size →
      (res.val.getD i 0 < res.val.getD j 0 ↔ w.getD i 0 < w.getD j 0) ∧
      (res.val.getD i 0 = res.val.getD j 0 ↔ w.getD i 0 = w.getD j 0)) := by
  unfold rankCompress
  by_cases h0 : w.size = 0
  · simp only [h0, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨by simp, by omega, fun i hi => by omega, fun i j hi => by omega⟩
  · simp only [h0, ↓reduceIte, CostM.val_bind, CostM.cost_bind, CostM.val_replicate,
      CostM.cost_replicate]
    set base := max w.size 2
    have hbase : 0 < base := by simp [base]
    obtain ⟨hp_sz, hp_cost, hp_val⟩ :=
      pairWithIdxLoop_spec w 0 #[] (Nat.zero_le _) rfl (fun _ h => by omega)
    set pairs := (pairWithIdxLoop w 0 #[]).val
    have hp_getElem : ∀ i (hi : i < w.size), pairs[i]'(by omega) = (w[i]'hi, i) := by
      intro i hi
      have h := hp_val i hi
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hi,
        Option.getD_some, Option.getD_some] at h
      exact h
    have hp_bound : ∀ i (hi : i < pairs.size), (pairs[i]'hi).1 < base ^ c := by
      intro i hi
      have hiw : i < w.size := by omega
      rw [show pairs[i]'hi = (w[i]'hiw, i) from hp_getElem i hiw]
      exact hbound i hiw
    obtain ⟨hs_sz, hs_cost, hs_perm, hs_pw⟩ :=
      radixSortByKey_spec pairs Prod.fst base c hbase hp_bound
    set sorted := (radixSortByKey pairs Prod.fst base c).val
    have hs_mem : ∀ p, p ∈ sorted.toList ↔ ∃ (i : ℕ) (hi : i < w.size), p = (w[i]'hi, i) := by
      intro p
      rw [hs_perm.mem_iff, List.mem_iff_getElem]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hiw : i < w.size := by simpa [hp_sz] using hi
        refine ⟨i, hiw, ?_⟩
        rw [Array.getElem_toList]
        exact hp_getElem i hiw
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i, by simpa [hp_sz] using hi, ?_⟩
        rw [Array.getElem_toList]
        exact hp_getElem i hi
    have hidx_lt : ∀ j (hj : j < sorted.size), (sorted[j]'hj).2 < sorted.size := by
      intro j hj
      have hmem : sorted[j]'hj ∈ sorted.toList := by
        rw [← Array.getElem_toList]; exact List.getElem_mem _
      obtain ⟨i, hi, heq⟩ := (hs_mem _).mp hmem
      rw [heq]; omega
    have hp_nodup : pairs.toList.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      have hiw : i < w.size := by simpa [hp_sz] using hi
      have hjw : j < w.size := by simpa [hp_sz] using hj
      simp only [Array.getElem_toList] at heq
      rw [hp_getElem i hiw, hp_getElem j hjw] at heq
      exact Fin.ext (congrArg Prod.snd heq)
    have hs_nodup : sorted.toList.Nodup := hs_perm.nodup_iff.mpr hp_nodup
    have hidx_inj : ∀ j₁ j₂ (h₁ : j₁ < sorted.size) (h₂ : j₂ < sorted.size),
        (sorted[j₁]'h₁).2 = (sorted[j₂]'h₂).2 → j₁ = j₂ := by
      intro j₁ j₂ h₁ h₂ heq
      have hm1 : sorted[j₁]'h₁ ∈ sorted.toList := by
        rw [← Array.getElem_toList]; exact List.getElem_mem _
      have hm2 : sorted[j₂]'h₂ ∈ sorted.toList := by
        rw [← Array.getElem_toList]; exact List.getElem_mem _
      obtain ⟨i₁, hi₁, hq1⟩ := (hs_mem _).mp hm1
      obtain ⟨i₂, hi₂, hq2⟩ := (hs_mem _).mp hm2
      have hi_eq : i₁ = i₂ := by rw [hq1, hq2] at heq; exact heq
      subst hi_eq
      have hp_eq :
          sorted.toList[j₁]'(by simpa using h₁) = sorted.toList[j₂]'(by simpa using h₂) := by
        rw [Array.getElem_toList, Array.getElem_toList, hq1, hq2]
      have hfin := (List.nodup_iff_injective_getElem.mp hs_nodup)
        (a₁ := ⟨j₁, by simpa using h₁⟩) (a₂ := ⟨j₂, by simpa using h₂⟩) hp_eq
      exact congrArg Fin.val hfin
    obtain ⟨ha_sz, ha_cost, ha_rng, ha_ord⟩ :=
      assignRanksLoop_spec sorted hs_pw hidx_lt hidx_inj
        0 (sorted.getD 0 (0, 0)).1 1 (Array.replicate w.size 0)
        (Nat.zero_le _) (by simp [hs_sz, hp_sz]) le_rfl (by simp)
        (fun h => by omega) (fun _ h => by omega) (fun _ _ h => by omega)
    have hfind : ∀ i (hi : i < w.size), ∃ j < sorted.size,
        sorted.getD j (0, 0) = (w.getD i 0, i) := by
      intro i hi
      have hmem : (w[i]'hi, i) ∈ sorted.toList := (hs_mem _).mpr ⟨i, hi, rfl⟩
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
      have hj' : j < sorted.size := by simpa using hj
      refine ⟨j, hj', ?_⟩
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hj', Array.getElem?_eq_getElem hi,
        Option.getD_some, Option.getD_some]
      simpa [Array.getElem_toList] using hget
    refine ⟨by omega, ?_, ?_, ?_⟩
    · simp only [Nat.sub_zero] at hp_cost ha_cost
      have hbase_le1 : base ≤ w.size + 1 := by simp [base]; omega
      have hcmul' : c * (10 * pairs.size + 4 * base + 8) ≤ c * (14 * w.size + 12) := by
        apply Nat.mul_le_mul_left c; omega
      have hcmul2' : c * (14 * w.size + 12) = 14 * c * w.size + 12 * c := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm c 14, Nat.mul_comm c 12]
      have hdist : (14 * c + 7) * w.size = 14 * c * w.size + 7 * w.size := Nat.add_mul _ _ _
      change (pairWithIdxLoop w 0 #[]).cost +
        ((radixSortByKey pairs Prod.fst base c).cost +
          ((w.size + 1) + (assignRanksLoop sorted 0 (sorted.getD 0 (0, 0)).1 1
            (Array.replicate w.size 0)).cost)) ≤ _
      omega
    · intro i hi
      obtain ⟨j, hj, hget⟩ := hfind i hi
      have h := ha_rng j hj
      rw [hget] at h
      dsimp only at h
      rw [hs_sz, hp_sz] at h
      exact h
    · intro i₁ i₂ hi₁ hi₂
      obtain ⟨j₁, hj₁, hg1⟩ := hfind i₁ hi₁
      obtain ⟨j₂, hj₂, hg2⟩ := hfind i₂ hi₂
      have hord1 := ha_ord j₁ j₂ hj₁ hj₂
      have hord2 := ha_ord j₂ j₁ hj₂ hj₁
      rw [hg1, hg2] at hord1 hord2
      dsimp only at hord1 hord2
      exact ⟨hord1, ⟨fun h => by omega, fun h => by omega⟩⟩

end Papers.arxiv_2508_05124
