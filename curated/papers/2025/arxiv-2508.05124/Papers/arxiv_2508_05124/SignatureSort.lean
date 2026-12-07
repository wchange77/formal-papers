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

public import Papers.arxiv_2508_05124.SignatureDFS
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# AHNR Signature Sorting and Unified `O(m log log m)` Expected-Time Integer Sort

Completes the full three-regime `O(m log log m)` expected-time word-RAM integer sorting algorithm
(Andersson–Hagerup–Nilsson–Raman 1998, Kirkpatrick–Reisch 1983, radix sort) on arbitrary `b`-bit
keys:

* `SeedAHNR`, `ahnrSort`, `ahnrSort_correct`, `ahnrSort_expected_cost`: Regime 3
  (`b > 128 * (sortLog m)^2 * (sortLogLog m)^2`) via Carter–Wegman deduplication, SWAR
  word-parallel Dietzfelbinger multiply-shift chunk hashing, Kirkpatrick–Reisch signature sort,
  monotonic-stack compressed trie, SWAR-packed bitonic edge sort (`Cslib.BitonicSort`), iterative
  DFS, and `O(g)` deterministic certificate verification with `mergeSortPairs` fallback.
* `SeedGeneral`, `integerSortGeneral`, `integerSortGeneral_correct`,
  `integerSortGeneral_expected_cost`: unified `O(m log log m)` expected-time integer sort for ALL
  `m` and `b` with cost independent of `b`, `σ`, and `n`.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.BitonicSort

attribute [local instance] fintypeSeedKR

/-! ## Helper Loops for AHNR Regime 3 -/

private def hashBucketsLoop {β : Type} (p s w r : ℕ) (masks : SwarMasks)
    (buckets : Array (ℕ × List β)) (i : ℕ) (acc : Array (ℕ × ℕ)) : CostM (Array (ℕ × ℕ)) :=
  if h : i < buckets.size then
    let k := (buckets[i]'h).1
    (swarHashAndPack p s w r k masks).bind fun sig =>
      (hashBucketsLoop p s w r masks buckets (i + 1) (acc.push (sig, i))).bind fun out =>
        CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by buckets.size - i

private theorem hashBucketsLoop_spec {β : Type} {p s w r : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s)
    (hws : w ≤ s) (hr : r < 2 ^ (s - 1)) (buckets : Array (ℕ × List β))
    (hkeys : ∀ i (hi : i < buckets.size), (buckets[i]'hi).1 < 2 ^ (2 ^ p * s)) :
    let masks := (buildSwarMasks p s w).val
    ∀ i acc, (hi : i ≤ buckets.size) → (hsz : acc.size = i) →
      (∀ j (hj : j < i), acc[j]'(by omega) =
        (chunkSum p w (fun c => mulShiftHash s w r (((buckets[j]'(by omega)).1 / 2 ^ (c * s)) %
          2 ^ s)), j)) →
      let res := hashBucketsLoop p s w r masks buckets i acc
      ∃ hres : res.val.size = buckets.size,
      (∀ j (hj : j < buckets.size), res.val[j]'(hres.symm ▸ hj) =
        (chunkSum p w (fun c => mulShiftHash s w r (((buckets[j]'hj).1 / 2 ^ (c * s)) %
          2 ^ s)), j)) ∧
      res.cost ≤ (4 * p + 15) * (buckets.size - i) + 1 := by
  intro masks i
  induction hrem : buckets.size - i generalizing i with
  | zero =>
    intro acc hi hsz hprev
    have hieq : i = buckets.size := by omega
    subst hieq
    unfold hashBucketsLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, hprev, by omega⟩
  | succ rem ih =>
    intro acc hi hsz hprev
    have hi_lt : i < buckets.size := by omega
    have hsw := swarHashAndPack_spec hp hs hws hr (hkeys i hi_lt)
    have hstep : hashBucketsLoop p s w r masks buckets i acc =
        (swarHashAndPack p s w r (buckets[i]'hi_lt).1 masks).bind fun sig =>
          (hashBucketsLoop p s w r masks buckets (i + 1) (acc.push (sig, i))).bind fun out =>
            CostM.charge 2 out := by
      conv_lhs => unfold hashBucketsLoop
      simp only [hi_lt, ↓reduceDIte]
    set sig := (swarHashAndPack p s w r (buckets[i]'hi_lt).1 masks).val
    obtain ⟨rsz, rget, rcost⟩ := ih (i + 1) (by omega) (acc.push (sig, i)) (by omega)
      (by simp [hsz]) (fun j hj => by
        by_cases hji : j = i
        · subst hji
          have heq : (acc.push (sig, j))[j]'(by simp [hsz]) =
              (acc.push (sig, j))[acc.size]'(by simp) := by congr 1; exact hsz.symm
          rw [heq, Array.getElem_push_eq]
          exact Prod.ext hsw.2.1 rfl
        · rw [Array.getElem_push_lt (by omega)]
          exact hprev j (by omega))
    dsimp only
    rw [hstep]
    simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
    refine ⟨rsz, rget, ?_⟩
    have hmul : (4 * p + 15) * (rem + 1) = (4 * p + 15) * rem + (4 * p + 15) := by ring
    have hsw_c : (swarHashAndPack p s w r (buckets[i]'hi_lt).1 masks).cost ≤ 4 * p + 13 := hsw.2.2
    dsimp only [sig] at rcost
    omega

private def padSigsLoop (m g : ℕ) (i : ℕ) (acc : Array (ℕ × ℕ)) : CostM (Array (ℕ × ℕ)) :=
  if h : i < m then
    (padSigsLoop m g (i + 1) (acc.push (0, g))).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by m - i

private theorem padSigsLoop_spec (m g : ℕ) :
    ∀ i acc, i ≤ m →
      let res := padSigsLoop m g i acc
      res.val.toList = acc.toList ++ List.replicate (m - i) (0, g) ∧
      res.cost ≤ 2 * (m - i) + 1 := by
  intro i
  induction hrem : m - i generalizing i with
  | zero =>
    intro acc hi
    have hieq : i = m := by omega
    subst hieq
    unfold padSigsLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      List.replicate_zero, List.append_nil]
    exact ⟨trivial, by omega⟩
  | succ rem ih =>
    intro acc hi
    have hi_lt : i < m := by omega
    have hstep : padSigsLoop m g i acc =
        (padSigsLoop m g (i + 1) (acc.push (0, g))).bind fun out => CostM.charge 2 out := by
      conv_lhs => unfold padSigsLoop
      simp only [hi_lt, ↓reduceDIte]
    obtain ⟨rlist, rcost⟩ := ih (i + 1) (by omega) (acc.push (0, g)) (by omega)
    dsimp only
    rw [hstep]
    simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
    refine ⟨?_, by omega⟩
    rw [rlist, Array.toList_push, List.append_assoc, List.singleton_append, List.replicate_succ]

private def filterBidsLoop (g : ℕ) (sorted : Array (ℕ × ℕ)) (i : ℕ) (acc : Array (ℕ × ℕ)) :
    CostM (Array (ℕ × ℕ)) :=
  if h : i < sorted.size then
    let e := sorted[i]'h
    if e.2 < g then
      (filterBidsLoop g sorted (i + 1) (acc.push e)).bind fun out => CostM.charge 3 out
    else
      (filterBidsLoop g sorted (i + 1) acc).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by sorted.size - i

private theorem filterBidsLoop_spec (g : ℕ) (sorted : Array (ℕ × ℕ)) :
    ∀ i acc, i ≤ sorted.size →
      let res := filterBidsLoop g sorted i acc
      res.val.toList = acc.toList ++ (sorted.toList.drop i).filter (fun e => decide (e.2 < g)) ∧
      res.cost ≤ 3 * (sorted.size - i) + 1 := by
  intro i
  induction hrem : sorted.size - i generalizing i with
  | zero =>
    intro acc hi
    have hieq : i = sorted.size := by omega
    subst hieq
    unfold filterBidsLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    rw [List.drop_of_length_le (by simp)]
    simp
  | succ rem ih =>
    intro acc hi
    have hi_lt : i < sorted.size := by omega
    have hdrop : sorted.toList.drop i = sorted[i]'hi_lt :: sorted.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi_lt), Array.getElem_toList]
    by_cases hlt : (sorted[i]'hi_lt).2 < g
    · have hstep : filterBidsLoop g sorted i acc =
          (filterBidsLoop g sorted (i + 1) (acc.push (sorted[i]'hi_lt))).bind fun out =>
            CostM.charge 3 out := by
        conv_lhs => unfold filterBidsLoop
        simp only [hi_lt, ↓reduceDIte, hlt, ↓reduceIte]
      dsimp only
      rw [hstep]
      simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
      obtain ⟨rlist, rcost⟩ := ih (i + 1) (by omega) (acc.push (sorted[i]'hi_lt)) (by omega)
      refine ⟨?_, by omega⟩
      rw [rlist, Array.toList_push, hdrop, List.filter_cons_of_pos (by simpa using hlt)]
      simp [List.append_assoc]
    · have hstep : filterBidsLoop g sorted i acc =
          (filterBidsLoop g sorted (i + 1) acc).bind fun out => CostM.charge 2 out := by
        conv_lhs => unfold filterBidsLoop
        simp only [hi_lt, ↓reduceDIte, hlt, ↓reduceIte]
      dsimp only
      rw [hstep]
      simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
      obtain ⟨rlist, rcost⟩ := ih (i + 1) (by omega) acc (by omega)
      refine ⟨?_, by omega⟩
      rw [rlist, hdrop, List.filter_cons_of_neg (by simpa using hlt)]

private def emitBucketItemsLoop {β : Type} (k : ℕ) :
    List β → Array (ℕ × β) → CostM (Array (ℕ × β))
  | [], acc => CostM.charge 1 acc
  | v :: vs, acc =>
    (emitBucketItemsLoop k vs (acc.push (k, v))).bind fun out => CostM.charge 2 out

private theorem emitBucketItemsLoop_spec {β : Type} (k : ℕ) :
    ∀ (vs : List β) (acc : Array (ℕ × β)),
      let res := emitBucketItemsLoop k vs acc
      res.val.toList = acc.toList ++ vs.map (fun v => (k, v)) ∧
      res.cost ≤ 2 * vs.length + 1 := by
  intro vs
  induction vs with
  | nil => intro acc; simp [emitBucketItemsLoop]
  | cons v vs ih =>
    intro acc
    unfold emitBucketItemsLoop
    simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
    obtain ⟨rlist, rcost⟩ := ih (acc.push (k, v))
    refine ⟨?_, by simp; omega⟩
    rw [rlist, Array.toList_push]; simp [List.append_assoc]

private def emitBucketsByOrderLoop {β : Type} (buckets : Array (ℕ × List β))
    (sortedBids : Array ℕ) (t : ℕ) (acc : Array (ℕ × β)) : CostM (Array (ℕ × β)) :=
  if h : t < sortedBids.size then
    let b := buckets.getD (sortedBids[t]'h) (0, [])
    (emitBucketItemsLoop b.1 b.2 acc).bind fun acc' =>
      (emitBucketsByOrderLoop buckets sortedBids (t + 1) acc').bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by sortedBids.size - t

private theorem emitBucketsByOrderLoop_spec {β : Type} (buckets : Array (ℕ × List β))
    (sortedBids : Array ℕ) :
    ∀ t acc, t ≤ sortedBids.size →
      let res := emitBucketsByOrderLoop buckets sortedBids t acc
      res.val.toList = acc.toList ++
        ((sortedBids.toList.drop t).flatMap fun bid =>
          let b := buckets.getD bid (0, [])
          b.2.map fun v => (b.1, v)) ∧
      res.cost ≤ 2 * ((sortedBids.toList.drop t).flatMap fun bid =>
          (buckets.getD bid (0, [])).2).length + 3 * (sortedBids.size - t) + 1 := by
  intro t
  induction hrem : sortedBids.size - t generalizing t with
  | zero =>
    intro acc ht
    have hteq : t = sortedBids.size := by omega
    subst hteq
    unfold emitBucketsByOrderLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    rw [List.drop_of_length_le (by simp)]
    simp
  | succ rem ih =>
    intro acc ht
    have ht_lt : t < sortedBids.size := by omega
    set b := buckets.getD (sortedBids[t]'ht_lt) (0, [])
    have hstep : emitBucketsByOrderLoop buckets sortedBids t acc =
        (emitBucketItemsLoop b.1 b.2 acc).bind fun acc' =>
          (emitBucketsByOrderLoop buckets sortedBids (t + 1) acc').bind fun out =>
            CostM.charge 2 out := by
      conv_lhs => unfold emitBucketsByOrderLoop
      simp only [ht_lt, ↓reduceDIte]
      rfl
    obtain ⟨he_list, he_cost⟩ := emitBucketItemsLoop_spec b.1 b.2 acc
    obtain ⟨rlist, rcost⟩ := ih (t + 1) (by omega) (emitBucketItemsLoop b.1 b.2 acc).val (by omega)
    have hdrop : sortedBids.toList.drop t = sortedBids[t]'ht_lt :: sortedBids.toList.drop (t + 1) :=
      by rw [List.drop_eq_getElem_cons (by simpa using ht_lt), Array.getElem_toList]
    dsimp only
    rw [hstep]
    simp only [CostM.val_bind, CostM.cost_bind, CostM.val_charge, CostM.cost_charge]
    refine ⟨?_, ?_⟩
    · rw [rlist, he_list, hdrop, List.flatMap_cons, List.append_assoc]
    · rw [hdrop, List.flatMap_cons, List.length_append]
      dsimp only [b] at he_cost rcost ⊢
      omega

/-! ## AHNR Regime 3 Definition and Deterministic Correctness -/

/-- Finite product seed space for Regime 3 AHNR signature sort on `m` items of `b` bits:
1. Carter–Wegman deduplication seed,
2. Dietzfelbinger odd multiplier `r : Fin (2 ^ (sigS m b - 1))`,
3. Kirkpatrick–Reisch signature-sort seed tuple. -/
abbrev SeedAHNR (m b : ℕ) : Type :=
  carterWegmanSeed (2 ^ b) (max m 1 - 1) ×
    Fin (2 ^ (sigS m b - 1)) ×
    SeedKR m (sigTotalBits m) (krMediumRounds m)

/-- Every `SeedAHNR m b` is nonempty. -/
theorem nonempty_seedAHNR (m b : ℕ) : Nonempty (SeedAHNR m b) := by
  obtain ⟨s1⟩ := Fintype.card_pos_iff.mp (carterWegmanSeed_card_pos (2 ^ b) (max m 1 - 1))
  obtain ⟨s3⟩ := nonempty_seedKR m (sigTotalBits m) (krMediumRounds m)
  exact ⟨(s1, ⟨0, Nat.two_pow_pos _⟩, s3)⟩

/-- **AHNR Regime 3 Signature Sort**: sorts `m` items of `b` bits (`b > ahnrThreshold m`) via
Carter–Wegman deduplication, SWAR word-parallel multiply-shift signatures, Kirkpatrick–Reisch
signature sort, monotonic-stack compressed trie, SWAR-packed bitonic edge sort
(`Cslib.BitonicSort`), iterative DFS, and `O(g)` certificate verification with `mergeSortPairs`
fallback. Deterministically exact for every seed, with `O(m log log m)` expected step cost. -/
def ahnrSort {β : Type} (m b : ℕ) (seed : SeedAHNR m b)
    (items : Array (ℕ × β)) : CostM (Array (ℕ × β)) :=
  if items.size ≤ 1 then
    CostM.charge 1 items
  else
    (groupByHash (2 ^ b) m seed.1 items).bind fun buckets =>
      let g := buckets.size
      if g ≤ 1 then
        if hg0 : g = 0 then
          CostM.charge 1 #[]
        else
          let b0 := buckets[0]'(Nat.pos_of_ne_zero hg0)
          (emitBucketItemsLoop b0.1 b0.2 #[]).bind fun out => CostM.charge 2 out
      else
        let p := sigP m
        let s := sigS m b
        let w := sigW m
        let q := 2 ^ p
        let d := sigD m
        let r := seed.2.1.val
        let keyOf : ℕ → ℕ := fun bid => (buckets.getD bid (0, [])).1
        (buildSwarMasks p s w).bind fun masks =>
          (hashBucketsLoop p s w r masks buckets 0 #[]).bind fun rawSigs =>
            (padSigsLoop m g g rawSigs).bind fun sigItems =>
              (krSort m (sigTotalBits m) (krMediumRounds m) seed.2.2 sigItems).bind fun sSigs =>
                (filterBidsLoop g sSigs 0 #[]).bind fun ord =>
                  (buildSigTrie q s w keyOf ord).bind fun (nid, lvs, eds) =>
                    (packedBitonicMergeSort d eds).bind fun sortedEds =>
                      (buildAdj nid sortedEds).bind fun adj =>
                        (dfsTrie nid lvs adj).bind fun sortedBids =>
                          (verifySortedBids g keyOf sortedBids).bind fun ok =>
                            if ok then
                              (emitBucketsByOrderLoop buckets sortedBids 0 #[]).bind fun out =>
                                CostM.charge 4 out
                            else
                              (mergeSortPairs items).bind fun out => CostM.charge 4 out

private theorem emit_verified_correct {β : Type} (buckets : Array (ℕ × List β))
    (items : Array (ℕ × β)) (sortedBids : Array ℕ)
    (hb_perm : (buckets.toList.flatMap fun b => b.2.map fun v => (b.1, v)).Perm items.toList)
    (hsz : sortedBids.size = buckets.size)
    (hlt : ∀ b ∈ sortedBids.toList, b < buckets.size)
    (hpw : sortedBids.toList.Pairwise
      (fun a c => (buckets.getD a (0, [])).1 < (buckets.getD c (0, [])).1)) :
    let out := (emitBucketsByOrderLoop buckets sortedBids 0 #[]).val
    out.size = items.size ∧ out.toList.Perm items.toList ∧
      out.toList.Pairwise (fun a c => a.1 ≤ c.1) := by
  set g := buckets.size
  set keyOf : ℕ → ℕ := fun bid => (buckets.getD bid (0, [])).1
  have hsb_perm : sortedBids.toList.Perm (List.range g) :=
    perm_range_of_strictly_increasing g keyOf sortedBids.toList
      (by simpa [g] using hsz) hlt hpw
  obtain ⟨hout_list, _⟩ := emitBucketsByOrderLoop_spec buckets sortedBids 0 #[] (Nat.zero_le _)
  simp only [List.nil_append, List.drop_zero] at hout_list
  have hrange_eq : ((List.range g).flatMap fun bid =>
        let b := buckets.getD bid (0, []); b.2.map fun v => (b.1, v)) =
      buckets.toList.flatMap fun b => b.2.map fun v => (b.1, v) := by
    have hstep : ∀ k (hk : k ≤ g),
        ((List.range k).flatMap fun bid =>
          let b := buckets.getD bid (0, []); b.2.map fun v => (b.1, v)) =
        (buckets.toList.take k).flatMap fun b => b.2.map fun v => (b.1, v) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k' ihk =>
        intro hk
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ihk (by omega),
          List.take_succ_eq_append_getElem (by simpa [g] using hk), List.flatMap_append,
          List.flatMap_singleton, Array.getElem_toList, Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem hk, Option.getD_some]
    simpa [g, List.take_of_length_le] using hstep g le_rfl
  have hperm : (emitBucketsByOrderLoop buckets sortedBids 0 #[]).val.toList.Perm items.toList := by
    rw [hout_list]
    exact (List.Perm.flatMap_right _ hsb_perm).trans (hrange_eq ▸ hb_perm)
  have hout_pw : (emitBucketsByOrderLoop buckets sortedBids 0 #[]).val.toList.Pairwise
      (fun a c => a.1 ≤ c.1) := by
    rw [hout_list]
    change (List.map (fun bid =>
      let b := buckets.getD bid (0, []); b.2.map fun v => (b.1, v))
      sortedBids.toList).flatten.Pairwise _
    rw [List.pairwise_flatten]
    refine ⟨?_, ?_⟩
    · intro L hL
      obtain ⟨bid, _, rfl⟩ := List.mem_map.mp hL
      rw [List.pairwise_map]
      exact List.pairwise_of_forall fun _ _ => le_rfl
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {b1 b2} hlt_k x hx y hy => ?_) hpw
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact le_of_lt hlt_k
  exact ⟨by rw [← Array.length_toList, hperm.length_eq, Array.length_toList], hperm, hout_pw⟩

/-- **Deterministic exactness of `ahnrSort`**: for EVERY seed `seed : SeedAHNR m b`, `ahnrSort`
returns a sorted permutation of `items`. -/
theorem ahnrSort_correct {β : Type} (m b : ℕ) (seed : SeedAHNR m b)
    (items : Array (ℕ × β)) (hsz : items.size = m)
    (hlt : ∀ i (hi : i < items.size), (items[i]'hi).1 < 2 ^ b) :
    let res := ahnrSort m b seed items
    res.val.size = m ∧ res.val.toList.Perm items.toList ∧
      res.val.toList.Pairwise (fun a c => a.1 ≤ c.1) := by
  dsimp only
  unfold ahnrSort
  by_cases hle1 : items.size ≤ 1
  · simp only [hle1, ↓reduceIte, CostM.val_charge]
    refine ⟨hsz, List.Perm.refl _, ?_⟩
    cases h : items.toList with
    | nil => exact List.Pairwise.nil
    | cons x xs =>
      cases xs with
      | nil => exact List.pairwise_singleton _ _
      | cons _ _ =>
        have hlen := Array.length_toList (xs := items)
        rw [h] at hlen; simp at hlen; omega
  · simp only [hle1, ↓reduceIte, CostM.val_bind]
    obtain ⟨_, _, _, hb_perm, _⟩ := groupByHash_spec (2 ^ b) m seed.1 items hsz hlt
    set buckets := (groupByHash (2 ^ b) m seed.1 items).val
    set g := buckets.size
    by_cases hg : g ≤ 1
    · simp only [show buckets.size ≤ 1 from hg, ↓reduceIte]
      by_cases hg0 : g = 0
      · simp only [show buckets.size = 0 from hg0, ↓reduceDIte, CostM.val_charge]
        have hbnil : buckets.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [g] using hg0)
        rw [hbnil, List.flatMap_nil] at hb_perm
        have hilen : items.size = 0 := by simpa using hb_perm.symm.length_eq
        omega
      · simp only [show ¬ buckets.size = 0 from hg0, ↓reduceDIte, CostM.val_bind, CostM.val_charge]
        have hg1 : g = 1 := by omega
        have hb_eq : buckets.toList = [buckets[0]'(by omega)] := by
          apply List.ext_getElem
          · simp [g, hg1]
          · intro j hj1 hj2
            have hj0 : j = 0 := by
              simp only [List.length_singleton, Nat.lt_one_iff] at hj2; exact hj2
            subst hj0; simp [Array.getElem_toList]
        rw [hb_eq, List.flatMap_singleton] at hb_perm
        obtain ⟨he_list, _⟩ :=
          emitBucketItemsLoop_spec (buckets[0]'(by omega)).1 (buckets[0]'(by omega)).2 #[]
        simp only [List.nil_append] at he_list
        have hperm : (emitBucketItemsLoop (buckets[0]'(by omega)).1
            (buckets[0]'(by omega)).2 #[]).val.toList.Perm items.toList := by
          rw [he_list]; exact hb_perm
        have hpw : (emitBucketItemsLoop (buckets[0]'(by omega)).1
            (buckets[0]'(by omega)).2 #[]).val.toList.Pairwise (fun a c => a.1 ≤ c.1) := by
          rw [he_list, List.pairwise_map]
          exact List.pairwise_of_forall fun _ _ => le_rfl
        exact ⟨by rw [← Array.length_toList, hperm.length_eq, Array.length_toList, hsz],
          hperm, hpw⟩
    · simp only [show ¬ buckets.size ≤ 1 from hg, ↓reduceIte, CostM.val_bind]
      set keyOf : ℕ → ℕ := fun bid => (buckets.getD bid (0, [])).1
      set p := sigP m; set s := sigS m b; set w := sigW m; set q := 2 ^ p; set d := sigD m
      set masks := (buildSwarMasks p s w).val
      set rawSigs := (hashBucketsLoop p s w seed.2.1.val masks buckets 0 #[]).val
      set sigItems := (padSigsLoop m g g rawSigs).val
      set sSigs := (krSort m (sigTotalBits m) (krMediumRounds m) seed.2.2 sigItems).val
      set ord := (filterBidsLoop g sSigs 0 #[]).val
      set trieRes := (buildSigTrie q s w keyOf ord).val
      set sortedEds := (packedBitonicMergeSort d trieRes.2.2).val
      set adj := (buildAdj trieRes.1 sortedEds).val
      set sortedBids := (dfsTrie trieRes.1 trieRes.2.1 adj).val
      set ok := (verifySortedBids g keyOf sortedBids).val
      let resOut :=
        if ok = true then
          (emitBucketsByOrderLoop buckets sortedBids 0 #[]).bind fun out => CostM.charge 4 out
        else
          (mergeSortPairs items).bind fun out => CostM.charge 4 out
      change resOut.val.size = m ∧ resOut.val.toList.Perm items.toList ∧
        resOut.val.toList.Pairwise (fun a c => a.1 ≤ c.1)
      dsimp only [resOut]
      cases hok : ok with
      | true =>
        simp only [↓reduceIte, CostM.val_bind, CostM.val_charge]
        obtain ⟨hv_sz, hv_lt, hv_pw⟩ := (verifySortedBids_spec g keyOf sortedBids).1.mp hok
        obtain ⟨h1, h2, h3⟩ :=
          emit_verified_correct buckets items sortedBids hb_perm hv_sz hv_lt hv_pw
        exact ⟨h1.trans hsz, h2, h3⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, CostM.val_bind, CostM.val_charge]
        obtain ⟨h1, h2, h3, _⟩ := mergeSortPairs_spec items
        exact ⟨h1.trans hsz, h2, h3⟩

/-! ## Collision-Free Union Bound and Exact `O(m log log m)` Expected Cost of `ahnrSort` -/

private def NoChunkCol {β : Type} (p s w r : ℕ) (buckets : Array (ℕ × List β)) : Prop :=
  ∀ b1 (h1 : b1 < buckets.size), ∀ b2 (h2 : b2 < buckets.size), ∀ d < 2 ^ p,
    chunkAt (2 ^ p) s d (buckets[b1]'h1).1 ≠ chunkAt (2 ^ p) s d (buckets[b2]'h2).1 →
    mulShiftHash s w r (chunkAt (2 ^ p) s d (buckets[b1]'h1).1) ≠
      mulShiftHash s w r (chunkAt (2 ^ p) s d (buckets[b2]'h2).1)

private theorem bad_mult_card_le {β : Type} {p s w : ℕ} (hw1 : 1 ≤ w) (hws : w ≤ s)
    (buckets : Array (ℕ × List β))
    [DecidablePred fun r : Fin (2 ^ (s - 1)) => ¬ NoChunkCol p s w r.val buckets] :
    let g := buckets.size
    let q := 2 ^ p
    ((Finset.univ : Finset (Fin (2 ^ (s - 1)))).filter fun r : Fin (2 ^ (s - 1)) =>
      ¬ NoChunkCol p s w r.val buckets).card ≤ (q * g) ^ 2 * 2 ^ (s - w) := by
  set g := buckets.size
  set q := 2 ^ p
  let badPair : Fin g × Fin g × Fin q → Finset (Fin (2 ^ (s - 1))) := fun ⟨b1, b2, d⟩ =>
    let u := chunkAt q s d.val (buckets[b1.val]'b1.isLt).1
    let v := chunkAt q s d.val (buckets[b2.val]'b2.isLt).1
    if u ≠ v then
      Finset.univ.filter fun r : Fin (2 ^ (s - 1)) =>
        mulShiftHash s w r.val u = mulShiftHash s w r.val v
    else ∅
  have hsub : (Finset.univ.filter fun r : Fin (2 ^ (s - 1)) => ¬ NoChunkCol p s w r.val buckets) ⊆
      Finset.univ.biUnion badPair := by
    intro r hr
    rw [Finset.mem_filter] at hr
    unfold NoChunkCol at hr
    push Not at hr
    obtain ⟨b1, h1, b2, h2, d, hd, hne, heq⟩ := hr.2
    rw [Finset.mem_biUnion]
    refine ⟨(⟨b1, h1⟩, ⟨b2, h2⟩, ⟨d, hd⟩), Finset.mem_univ _, ?_⟩
    change r ∈ if chunkAt (2 ^ p) s d (buckets[b1]'h1).1 ≠ chunkAt (2 ^ p) s d (buckets[b2]'h2).1
      then Finset.univ.filter fun x : Fin (2 ^ (s - 1)) =>
        mulShiftHash s w x.val (chunkAt (2 ^ p) s d (buckets[b1]'h1).1) =
          mulShiftHash s w x.val (chunkAt (2 ^ p) s d (buckets[b2]'h2).1)
      else ∅
    split_ifs with hcond
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    · exact absurd hne hcond
  have hle1 : (Finset.univ.filter fun r : Fin (2 ^ (s - 1)) =>
      ¬ NoChunkCol p s w r.val buckets).card ≤
      ∑ x : Fin g × Fin g × Fin q, (badPair x).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hterm : ∀ x : Fin g × Fin g × Fin q, (badPair x).card ≤ 2 ^ (s - w) := by
    rintro ⟨b1, b2, d⟩
    simp only [badPair]
    split_ifs with hne
    · exact mulShiftHash_collision_card_le hw1 hws (chunkAt_lt ..) (chunkAt_lt ..) hne
    · exact Nat.zero_le _
  have hle2 : (∑ x : Fin g × Fin g × Fin q, (badPair x).card) ≤
      (g * g * q) * 2 ^ (s - w) := by
    calc ∑ x : Fin g × Fin g × Fin q, (badPair x).card
        ≤ ∑ _x : Fin g × Fin g × Fin q, 2 ^ (s - w) := Finset.sum_le_sum fun x _ => hterm x
      _ = Fintype.card (Fin g × Fin g × Fin q) * 2 ^ (s - w) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (g * g * q) * 2 ^ (s - w) := by
          simp only [Fintype.card_prod, Fintype.card_fin]; ring
  have hqg : g * g * q ≤ (q * g) ^ 2 := by
    have hq1 : 1 ≤ q := Nat.one_le_two_pow
    have h1 : g * g * q = q * (g * g) := by ring
    have h2 : (q * g) ^ 2 = (q * q) * (g * g) := by ring
    rw [h1, h2]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right q (by omega))
  exact le_trans (le_trans hle1 hle2) (Nat.mul_le_mul_right _ hqg)

private theorem packedBitonic_edges_cost_le {m E : ℕ} (hm : 2 ≤ m) (hE : E ≤ 2 * m) :
    let d := sigD m
    let B := arity d
    let k := (E + B - 1) / B
    4 * E + 2 * k + k * ((2 * d + 12) * clog2 k + d * (d + 1) + 4) + 5 ≤
      60 * m * sortLogLog m + 5 := by
  set d := sigD m
  set B := arity d
  set k := (E + B - 1) / B
  have hB_eq : B = 2 ^ d := arity_eq_two_pow d
  have hB_pos : 0 < B := by rw [hB_eq]; exact Nat.two_pow_pos d
  obtain ⟨hB_gt, _, hd_le⟩ := sigD_bounds m
  have hL := one_le_sortLog m
  have hLL := one_le_sortLogLog m
  have hLL_le := sortLogLog_le_sortLog m
  have hL_le := sortLog_le_self hm
  have hk_le : k ≤ E / B + 1 := by
    have h1 : E < (E / B + 1) * B := by
      have hdm := Nat.div_add_mod E B
      have hml := Nat.mod_lt E hB_pos
      have hadd : (E / B + 1) * B = E / B * B + B := by ring
      rw [Nat.mul_comm] at hdm
      omega
    have h2 : E + B - 1 < (E / B + 2) * B := by
      have : (E / B + 2) * B = (E / B + 1) * B + B := by ring
      omega
    have h3 : (E + B - 1) / B < E / B + 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    omega
  have hk_le_4m : k ≤ 4 * m := by
    have : E / B ≤ E := Nat.div_le_self E B
    omega
  have hclog : clog2 k ≤ 2 * sortLog m := by
    have h1 := clog2_mono hk_le_4m
    have h2 : clog2 (4 * m) ≤ sortLog m + 2 := by
      rw [clog2_eq_ite, sortLog_eq_log_add_one]
      have hmax : max m 2 = m := Nat.max_eq_left hm
      rw [hmax]
      split_ifs with h4
      · omega
      · have hle4 : 4 * m - 1 ≤ 2 ^ 2 * m := by omega
        have hlog1 := Nat.log_mono_right (b := 2) hle4
        have hlog2 : Nat.log 2 (2 ^ 2 * m) = Nat.log 2 m + 2 := by
          have h22 : 2 ^ 2 * m = m * 2 * 2 := by ring
          rw [h22, Nat.log_mul_base (by omega) (by omega),
            Nat.log_mul_base (by omega) (by omega)]
        omega
    omega
  have hC : 2 + (2 * d + 12) * clog2 k + d * (d + 1) + 4 ≤ 28 * (sortLog m * sortLogLog m) := by
    have h1 : (2 * d + 12) * clog2 k ≤ (10 * sortLogLog m) * (2 * sortLog m) :=
      Nat.mul_le_mul (by omega) hclog
    have h2 : d * (d + 1) ≤ (2 * sortLogLog m) * (3 * sortLogLog m) :=
      Nat.mul_le_mul hd_le (by omega)
    have h3 : (2 * sortLogLog m) * (3 * sortLogLog m) ≤ 6 * (sortLog m * sortLogLog m) := by
      have := Nat.mul_le_mul_right (sortLogLog m) hLL_le
      nlinarith
    have h4 : 6 ≤ 2 * (sortLog m * sortLogLog m) := by nlinarith
    nlinarith
  have hkC : 2 * k + k * ((2 * d + 12) * clog2 k + d * (d + 1) + 4) ≤
      56 * m * sortLogLog m := by
    have hfactor : 2 * k + k * ((2 * d + 12) * clog2 k + d * (d + 1) + 4) =
        k * (2 + (2 * d + 12) * clog2 k + d * (d + 1) + 4) := by ring
    rw [hfactor]
    have h1 : k * (2 + (2 * d + 12) * clog2 k + d * (d + 1) + 4) ≤
        (E / B + 1) * (28 * (sortLog m * sortLogLog m)) := Nat.mul_le_mul hk_le hC
    have h2 : (E / B) * (sortLog m * sortLogLog m) ≤ E := by
      calc (E / B) * (sortLog m * sortLogLog m)
          ≤ (E / B) * B := Nat.mul_le_mul_left _ (by rw [hB_eq]; dsimp only [d]; omega)
        _ ≤ E := by rw [Nat.mul_comm]; exact Nat.mul_div_le E B
    have h3 : sortLog m * sortLogLog m ≤ m * sortLogLog m := Nat.mul_le_mul_right _ hL_le
    have h4 : 28 * E ≤ 28 * m * sortLogLog m := by nlinarith
    nlinarith
  have h4E : 4 * E ≤ 4 * m * sortLogLog m := by nlinarith
  have h60 : 60 * m * sortLogLog m = 4 * m * sortLogLog m + 56 * m * sortLogLog m := by ring
  dsimp only
  change 4 * E + 2 * k + k * ((2 * d + 12) * clog2 k + d * (d + 1) + 4) + 5 ≤
    60 * m * sortLogLog m + 5
  omega

/-- Exact `ℕ` expected step cost of `ahnrSort` in Regime 3 (`ahnrThreshold m < b`):
`E_seed[cost] ≤ 450 * m * sortLogLog m + 230` (`O(m log log m)`), independent of `b`, `σ`, `n`. -/
theorem ahnrSort_expected_cost {β : Type} (m b : ℕ)
    (items : Array (ℕ × β)) (hsz : items.size = m) (hb : ahnrThreshold m < b)
    (hlt : ∀ i (hi : i < items.size), (items[i]'hi).1 < 2 ^ b) :
    (∑ seed : SeedAHNR m b, (ahnrSort m b seed items).cost) ≤
      (450 * m * sortLogLog m + 230) * Fintype.card (SeedAHNR m b) := by
  classical
  by_cases hle1 : items.size ≤ 1
  · have hall : ∀ seed : SeedAHNR m b, (ahnrSort m b seed items).cost = 1 := fun seed => by
      unfold ahnrSort; simp only [hle1, ↓reduceIte, CostM.cost_charge]
    calc ∑ seed : SeedAHNR m b, (ahnrSort m b seed items).cost
        = 1 * Fintype.card (SeedAHNR m b) := by simp [hall, Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have hm : 2 ≤ m := by omega
    set S1 := carterWegmanSeed (2 ^ b) (max m 1 - 1)
    set S2 := Fin (2 ^ (sigS m b - 1))
    set S3 := SeedKR m (sigTotalBits m) (krMediumRounds m)
    set p := sigP m; set s := sigS m b; set w := sigW m; set q := 2 ^ p; set d := sigD m
    obtain ⟨hp1, hp_le, hq_gt, _⟩ := sigP_bounds m
    obtain ⟨hw1, _, hcube⟩ := sigW_bounds m
    obtain ⟨hcov_b, hws, hs1⟩ := sigS_bounds hb
    have hL := one_le_sortLog m
    have hLL := one_le_sortLogLog m
    have hLL_le := sortLogLog_le_sortLog m
    have hL_le := sortLog_le_self hm
    have hkr_cov : sigTotalBits m ≤ 2 ^ krMediumRounds m * (sortLog m * sortLogLog m) :=
      le_trans (sigTotalBits_le_threshold m) (krMediumRounds_covers m)
    -- Step 1: for fixed `s1 : S1`, bound the double sum over `(r : S2, s3 : S3)`.
    have hstep_s1 : ∀ s1 : S1,
        (∑ r : S2, ∑ s3 : S3, (ahnrSort m b (s1, r, s3) items).cost) ≤
          ((groupByHash (2 ^ b) m s1 items).cost + 445 * m * sortLogLog m + 223) *
            (Fintype.card S2 * Fintype.card S3) := by
      intro s1
      obtain ⟨hnd_keys, hg_le, hb_mem, hb_perm, _⟩ :=
        groupByHash_spec (2 ^ b) m s1 items hsz hlt
      set buckets := (groupByHash (2 ^ b) m s1 items).val
      set g := buckets.size
      have hflat_len : (buckets.toList.flatMap fun b => b.2).length = m := by
        have hlen : (buckets.toList.flatMap fun b => b.2.map fun v => (b.1, v)).length = m := by
          simpa [hsz] using hb_perm.length_eq
        have heq : (buckets.toList.flatMap fun b => b.2.map fun v => (b.1, v)).length =
            (buckets.toList.flatMap fun b => b.2).length := by
          clear hlen
          induction buckets.toList with
          | nil => simp
          | cons bk bs ih => simp [ih]
        omega
      by_cases hg : g ≤ 1
      · have hper : ∀ r : S2, ∀ s3 : S3, (ahnrSort m b (s1, r, s3) items).cost ≤
            (groupByHash (2 ^ b) m s1 items).cost + 2 * m + 4 := by
          intro r s3
          unfold ahnrSort
          simp only [hle1, ↓reduceIte, CostM.cost_bind]
          change (groupByHash (2 ^ b) m s1 items).cost +
            (if buckets.size ≤ 1 then
              if hg0 : buckets.size = 0 then CostM.charge 1 #[]
              else
                let b0 := buckets[0]'(Nat.pos_of_ne_zero hg0)
                (emitBucketItemsLoop b0.1 b0.2 #[]).bind fun out => CostM.charge 2 out
            else _).cost ≤ _
          simp only [show buckets.size ≤ 1 from hg, ↓reduceIte]
          by_cases hg0 : g = 0
          · simp only [show buckets.size = 0 from hg0, ↓reduceDIte, CostM.cost_charge]; omega
          · simp only [show ¬ buckets.size = 0 from hg0, ↓reduceDIte,
              CostM.cost_bind, CostM.cost_charge]
            have hc := (emitBucketItemsLoop_spec (buckets[0]'(Nat.pos_of_ne_zero hg0)).1
              (buckets[0]'(Nat.pos_of_ne_zero hg0)).2 #[]).2
            have hbl : (buckets[0]'(Nat.pos_of_ne_zero hg0)).2.length ≤ m := by
              have hmem : buckets[0]'(Nat.pos_of_ne_zero hg0) ∈ buckets.toList := by
                rw [← Array.getElem_toList]; exact List.getElem_mem _
              have hle : ∀ L : List (ℕ × List β), ∀ x ∈ L,
                  x.2.length ≤ (L.flatMap Prod.snd).length := by
                  intro L
                  induction L with
                  | nil => intro _ h; cases h
                  | cons y ys ih =>
                    intro x hx
                    rcases List.mem_cons.mp hx with rfl | hys
                    · rw [List.flatMap_cons, List.length_append]; omega
                    · have := ih x hys; rw [List.flatMap_cons, List.length_append]; omega
              exact le_trans (hle _ _ hmem) (le_of_eq hflat_len)
            omega
        calc ∑ r : S2, ∑ s3 : S3, (ahnrSort m b (s1, r, s3) items).cost
            ≤ ∑ _r : S2, ∑ _s3 : S3, ((groupByHash (2 ^ b) m s1 items).cost + 2 * m + 4) :=
              Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s3 _ => hper r s3
          _ = ((groupByHash (2 ^ b) m s1 items).cost + 2 * m + 4) *
                (Fintype.card S2 * Fintype.card S3) := by
              simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith only [hm, hLL])
      · have hg_ge2 : 2 ≤ g := by omega
        have hkeys_lt : ∀ i (hi : i < buckets.size), (buckets[i]'hi).1 < 2 ^ (2 ^ p * s) := by
          intro i hi
          have hmem : buckets[i]'hi ∈ buckets.toList := by
            rw [← Array.getElem_toList]; exact List.getElem_mem _
          exact lt_of_lt_of_le (hb_mem _ hmem).2 (Nat.pow_le_pow_right (by omega) hcov_b)
        have hmasks_cost : (buildSwarMasks p s w).cost ≤ 51 * m * sortLogLog m + 5 := by
          have h0 := (swarHashAndPack_spec hp1 hs1 hws (show 0 < 2 ^ (s - 1) from Nat.two_pow_pos _)
            (Nat.two_pow_pos _)).1
          have h1 : 4 * p * p ≤ 36 * (sortLogLog m * sortLogLog m) := by nlinarith only [hp_le]
          have h2 : sortLogLog m * sortLogLog m ≤ m * sortLogLog m :=
            Nat.mul_le_mul_right _ (le_trans hLL_le hL_le)
          have h3 : 10 * p ≤ 30 * sortLogLog m := by omega
          have h4 : 30 * sortLogLog m ≤ 15 * m * sortLogLog m := by nlinarith only [hm, hLL]
          nlinarith only [h0, h1, h2, h3, h4]
        -- For fixed `r : S2`, bound sum over `s3 : S3`.
        have hstep_r : ∀ r : S2,
            (∑ s3 : S3, (ahnrSort m b (s1, r, s3) items).cost) ≤
              ((groupByHash (2 ^ b) m s1 items).cost + 443 * m * sortLogLog m + 223 +
                (if NoChunkCol p s w r.val buckets then 0 else 8 * m * sortLog m + 4)) *
                Fintype.card S3 := by
          intro r
          set masks := (buildSwarMasks p s w).val
          obtain ⟨hraw_sz, hraw_get, hraw_cost⟩ :=
            hashBucketsLoop_spec hp1 hs1 hws r.isLt buckets hkeys_lt 0 #[]
              (Nat.zero_le _) rfl (fun _ h => by omega)
          simp only [Nat.sub_zero] at hraw_cost
          set rawSigs := (hashBucketsLoop p s w r.val masks buckets 0 #[]).val
          obtain ⟨hpad_list, hpad_cost⟩ := padSigsLoop_spec m g g rawSigs hg_le
          set sigItems := (padSigsLoop m g g rawSigs).val
          have hsig_sz : sigItems.size = m := by
            rw [← Array.length_toList, hpad_list, List.length_append, Array.length_toList,
              List.length_replicate, hraw_sz]; omega
          have hsig_lt : ∀ i (hi : i < sigItems.size), (sigItems[i]'hi).1 < 2 ^ sigTotalBits m := by
            intro i hi
            have hmem : sigItems[i]'hi ∈ sigItems.toList := by
              rw [← Array.getElem_toList]; exact List.getElem_mem _
            rw [hpad_list, List.mem_append] at hmem
            rcases hmem with h1 | h2
            · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp h1
              have hjg : j < buckets.size := by rw [Array.length_toList, hraw_sz] at hj; exact hj
              rw [← hjeq, Array.getElem_toList, hraw_get j hjg]
              exact chunkSum_lt p w _ fun _ _ => mulShiftHash_lt hws
            · rw [List.eq_of_mem_replicate h2]; exact Nat.two_pow_pos _
          have hkr_exp := krSort_expected_cost m (sigTotalBits m) (krMediumRounds m)
            sigItems hsig_sz hsig_lt hkr_cov
          -- Per-`s3` deterministic cost bound.
          have hper_s3 : ∀ s3 : S3, (ahnrSort m b (s1, r, s3) items).cost ≤
              (groupByHash (2 ^ b) m s1 items).cost +
              (krSort m (sigTotalBits m) (krMediumRounds m) s3 sigItems).cost +
              163 * m * sortLogLog m + 57 +
              (if NoChunkCol p s w r.val buckets then 0 else 8 * m * sortLog m + 4) := by
            intro s3
            obtain ⟨hsS_sz, hsS_perm, hsS_pw⟩ :=
              krSort_correct m (sigTotalBits m) (krMediumRounds m) s3 sigItems
                hsig_sz hsig_lt hkr_cov
            set sSigs := (krSort m (sigTotalBits m) (krMediumRounds m) s3 sigItems).val
            obtain ⟨hord_list, hord_cost⟩ := filterBidsLoop_spec g sSigs 0 #[] (Nat.zero_le _)
            simp only [List.nil_append, List.drop_zero,
              Nat.sub_zero] at hord_list hord_cost
            set ord := (filterBidsLoop g sSigs 0 #[]).val
            have hord_perm_raw : ord.toList.Perm rawSigs.toList := by
              rw [hord_list]
              have hp := hsS_perm.filter (fun e : ℕ × ℕ => decide (e.2 < g))
              refine hp.trans ?_
              rw [hpad_list, List.filter_append]
              have hf1 : rawSigs.toList.filter (fun e : ℕ × ℕ => decide (e.2 < g)) =
                  rawSigs.toList := by
                rw [List.filter_eq_self]
                intro e he
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
                have hjg : j < buckets.size := by rw [Array.length_toList, hraw_sz] at hj; exact hj
                rw [Array.getElem_toList, hraw_get j hjg]
                simp [show j < g from hjg]
              have hf2 : (List.replicate (m - g) (0, g)).filter
                  (fun e : ℕ × ℕ => decide (e.2 < g)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro e he; rw [List.eq_of_mem_replicate he]; simp
              rw [hf1, hf2, List.append_nil]
            have hord_sz : ord.size = g := by
              rw [← Array.length_toList, hord_perm_raw.length_eq, Array.length_toList, hraw_sz]
            have hord_pw : ord.toList.Pairwise (fun a c => a.1 ≤ c.1) := by
              rw [hord_list]
              exact hsS_pw.filter _
            have hord_get_sig : ∀ t (ht : t < ord.size),
                let bid := (ord[t]'ht).2
                ∃ hbg : bid < g,
                  (ord[t]'ht).1 = chunkSum p w (fun c =>
                    mulShiftHash s w r.val (((buckets[bid]'hbg).1 / 2 ^ (c * s)) % 2 ^ s)) := by
              intro t ht
              have hmem : ord[t]'ht ∈ rawSigs.toList :=
                hord_perm_raw.subset (by rw [← Array.getElem_toList]; exact List.getElem_mem _)
              obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
              have hjg : j < g := by rw [Array.length_toList, hraw_sz] at hj; exact hj
              rw [Array.getElem_toList, hraw_get j hjg] at hjeq
              have hbid : (ord[t]'ht).2 = j := (congrArg Prod.snd hjeq).symm
              have hsig : (ord[t]'ht).1 = chunkSum p w (fun c =>
                  mulShiftHash s w r.val (((buckets[j]'hjg).1 / 2 ^ (c * s)) % 2 ^ s)) :=
                (congrArg Prod.fst hjeq).symm
              exact ⟨hbid.symm ▸ hjg, by simpa [hbid] using hsig⟩
            have hord_bids_perm : (ord.toList.map Prod.snd).Perm (List.range g) := by
              refine (hord_perm_raw.map Prod.snd).trans ?_
              have heq : rawSigs.toList.map Prod.snd = List.range g := by
                apply List.ext_getElem
                · simp [hraw_sz, g]
                · intro j hj1 hj2
                  rw [List.getElem_map, Array.getElem_toList, hraw_get j (by simpa [g] using hj2),
                    List.getElem_range]
              rw [heq]
            set keyOf : ℕ → ℕ := fun bid => (buckets.getD bid (0, [])).1
            have hkey_lt_all : ∀ bid, keyOf bid < 2 ^ (2 ^ p * s) := by
              intro bid
              dsimp only [keyOf]
              by_cases hbg : bid < buckets.size
              · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hbg, Option.getD_some]
                exact hkeys_lt bid hbg
              · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega),
                  Option.getD_none]
                exact Nat.two_pow_pos _
            have hlcp_ok : NoChunkCol p s w r.val buckets → ∀ t (ht : t + 1 < ord.size),
                let k1 := keyOf (ord[t]'(by omega)).2
                let k2 := keyOf (ord[t + 1]'ht).2
                let d0 := 2 ^ p - 1 - Nat.log 2 ((ord[t]'(by omega)).1 ^^^ (ord[t + 1]'ht).1) / w
                (∀ j < d0, chunkAt (2 ^ p) s j k1 = chunkAt (2 ^ p) s j k2) ∧
                mulShiftHash s w r.val (chunkAt (2 ^ p) s d0 k1) <
                  mulShiftHash s w r.val (chunkAt (2 ^ p) s d0 k2) := by
              intro hnc t ht
              set b1 := (ord[t]'(by omega)).2
              set b2 := (ord[t + 1]'ht).2
              obtain ⟨hb1, hsig1⟩ := hord_get_sig t (by omega)
              obtain ⟨hb2, hsig2⟩ := hord_get_sig (t + 1) ht
              have hne_b : b1 ≠ b2 := by
                have hnd : (ord.toList.map Prod.snd).Nodup :=
                  hord_bids_perm.nodup_iff.mpr List.nodup_range
                have h := List.pairwise_iff_getElem.mp hnd t (t + 1)
                  (by simp; omega) (by simp; omega) (by omega)
                simpa [b1, b2, Array.getElem_toList] using h
              have hk1_eq : keyOf b1 = (buckets[b1]'hb1).1 := by
                dsimp only [keyOf]
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb1, Option.getD_some]
              have hk2_eq : keyOf b2 = (buckets[b2]'hb2).1 := by
                dsimp only [keyOf]
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb2, Option.getD_some]
              have hne_k : keyOf b1 ≠ keyOf b2 := by
                rw [hk1_eq, hk2_eq]
                have h := List.pairwise_iff_getElem.mp hnd_keys
                rcases lt_or_gt_of_ne hne_b with hltb | hltb
                · have h1 := h b1 b2 (by simpa using hb1) (by simpa using hb2) hltb
                  simpa [List.getElem_map, Array.getElem_toList] using h1
                · have h2 := h b2 b1 (by simpa using hb2) (by simpa using hb1) hltb
                  exact Ne.symm (by simpa [List.getElem_map, Array.getElem_toList] using h2)
              obtain ⟨d0, hd0, hpref_d, hdiff_d⟩ :=
                exists_first_diff_chunk (hkey_lt_all b1) (hkey_lt_all b2) hne_k
              have hch_ne_h : mulShiftHash s w r.val (chunkAt (2 ^ p) s d0 (keyOf b1)) ≠
                  mulShiftHash s w r.val (chunkAt (2 ^ p) s d0 (keyOf b2)) := by
                rw [hk1_eq, hk2_eq] at hdiff_d ⊢
                exact hnc b1 hb1 b2 hb2 d0 hd0 hdiff_d
              have hlog_eq : Nat.log 2 ((ord[t]'(by omega)).1 ^^^ (ord[t + 1]'ht).1) / w =
                  2 ^ p - 1 - d0 := by
                rw [hsig1, hsig2]
                refine chunkSum_xor_log_div_eq hw1 (by omega)
                  (fun _ _ => ⟨mulShiftHash_lt hws, mulShiftHash_lt hws⟩) ?_ ?_
                · simpa only [chunkAt_eq_div_mod, hk1_eq, hk2_eq] using hch_ne_h
                · intro c hc1 hc2
                  have hj : 2 ^ p - 1 - c < d0 := by omega
                  have h := hpref_d (2 ^ p - 1 - c) hj
                  have hsub : 2 ^ p - 1 - (2 ^ p - 1 - c) = c := by omega
                  rw [hk1_eq, hk2_eq] at h
                  simpa only [chunkAt_eq_div_mod, hsub] using congrArg (mulShiftHash s w r.val) h
              have hd_eq : 2 ^ p - 1 - Nat.log 2 ((ord[t]'(by omega)).1 ^^^
                  (ord[t + 1]'ht).1) / w = d0 := by
                rw [hlog_eq]; omega
              refine ⟨by rw [hd_eq]; exact hpref_d, ?_⟩
              rw [hd_eq]
              have hle_sig : (ord[t]'(by omega)).1 ≤ (ord[t + 1]'ht).1 := by
                have h := List.pairwise_iff_getElem.mp hord_pw t (t + 1)
                  (by simp; omega) (by simp; omega) (by omega)
                simpa [Array.getElem_toList] using h
              rcases lt_or_gt_of_ne hch_ne_h with hlt_h | hgt_h
              · exact hlt_h
              · exfalso
                have hgt_sig : (ord[t + 1]'ht).1 < (ord[t]'(by omega)).1 := by
                  rw [hsig1, hsig2]
                  refine lt_of_chunkAt_lt
                    (chunkSum_lt p w _ fun _ _ => mulShiftHash_lt hws)
                    (chunkSum_lt p w _ fun _ _ => mulShiftHash_lt hws) hd0 ?_ ?_
                  · intro j hj
                    have hsub : 2 ^ p - 1 - j < 2 ^ p := by omega
                    rw [chunkAt_eq_div_mod, chunkAt_eq_div_mod]
                    rw [chunkSum_extract p w _ (fun _ _ => mulShiftHash_lt hws) hsub,
                      chunkSum_extract p w _ (fun _ _ => mulShiftHash_lt hws) hsub]
                    have h := hpref_d j hj
                    rw [hk1_eq, hk2_eq] at h
                    simpa only [chunkAt_eq_div_mod, b1, b2] using
                      (congrArg (mulShiftHash s w r.val) h).symm
                  · have hsub : 2 ^ p - 1 - d0 < 2 ^ p := by omega
                    rw [chunkAt_eq_div_mod, chunkAt_eq_div_mod]
                    rw [chunkSum_extract p w _ (fun _ _ => mulShiftHash_lt hws) hsub,
                      chunkSum_extract p w _ (fun _ _ => mulShiftHash_lt hws) hsub]
                    rw [hk1_eq, hk2_eq] at hgt_h
                    simpa only [chunkAt_eq_div_mod, b1, b2] using hgt_h
                omega
            obtain ⟨dep, rep, hlvs_sz, hnid_ge, hnid_le, hdep0, hperm_n, hedge_ok, hleaf_dep,
                hfm_eq, hedge_pref, hedge_dist, htrie_cost⟩ :=
              buildSigTrie_spec (p := p) (s := s) (w := w) Nat.one_le_two_pow keyOf
                (mulShiftHash s w r.val) (NoChunkCol p s w r.val buckets) ord
                (by omega) hlcp_ok
            set trieRes := (buildSigTrie q s w keyOf ord).val
            set nid := trieRes.1; set lvs := trieRes.2.1; set eds := trieRes.2.2
            have heds_sz : eds.size ≤ 2 * m := by
              have hlen := hperm_n.length_eq
              simp only [List.length_cons, List.length_map, Array.length_toList,
                List.length_range] at hlen
              omega
            obtain ⟨hse_sz, hse_perm, hse_pw, hse_cost⟩ := packedBitonicMergeSort_spec d eds
            set sortedEds := (packedBitonicMergeSort d eds).val
            have hse_par : ∀ e ∈ sortedEds.toList, e.2.1 < nid := fun e he =>
              (hedge_ok e (hse_perm.subset he)).1
            obtain ⟨hadj_sz, hadj_list, hadj_cost⟩ := buildAdj_spec nid sortedEds hse_par
            set adj := (buildAdj nid sortedEds).val
            obtain ⟨hdfs_perm, hdfs_cost, hdfs_pw⟩ :=
              dfsTrie_spec nid lvs eds sortedEds adj keyOf dep rep (NoChunkCol p s w r.val buckets)
                (by omega) hlvs_sz hadj_sz hdep0 hkey_lt_all hperm_n hedge_ok hleaf_dep
                hse_perm hse_pw hadj_list hedge_pref hedge_dist
            set sortedBids := (dfsTrie nid lvs adj).val
            obtain ⟨hver_iff, hver_cost⟩ := verifySortedBids_spec g keyOf sortedBids
            have hpb_cost := packedBitonic_edges_cost_le hm heds_sz
            have hraw_c : (hashBucketsLoop p s w r.val masks buckets 0 #[]).cost ≤
                20 * m * sortLogLog m + 1 := by
              have h1 : 4 * p + 15 ≤ 20 * sortLogLog m := by omega
              have h2 : (4 * p + 15) * g ≤ (20 * sortLogLog m) * m := Nat.mul_le_mul h1 hg_le
              have h3 : (20 * sortLogLog m) * m = 20 * m * sortLogLog m := by ring
              have h4 : (hashBucketsLoop p s w r.val masks buckets 0 #[]).cost ≤
                  (4 * p + 15) * g + 1 := hraw_cost
              omega
            -- When `NoChunkCol` holds, verifier MUST return `true`!
            have hok_of_nc : NoChunkCol p s w r.val buckets →
                (verifySortedBids g keyOf sortedBids).val = true := by
              intro hnc
              rw [hver_iff]
              have hperm_g : sortedBids.toList.Perm (List.range g) :=
                hdfs_perm.trans (hfm_eq ▸ hord_bids_perm)
              refine ⟨by rw [← Array.length_toList, hperm_g.length_eq, List.length_range],
                fun b hb => List.mem_range.mp (hperm_g.subset hb), hdfs_pw hnc⟩
            have hbranch_cost :
                (if (verifySortedBids g keyOf sortedBids).val then
                  ((emitBucketsByOrderLoop buckets sortedBids 0 #[]).bind fun out =>
                    CostM.charge 4 out).cost
                else ((mergeSortPairs items).bind fun out => CostM.charge 4 out).cost) ≤
                5 * m + 5 +
                  (if NoChunkCol p s w r.val buckets then 0 else 8 * m * sortLog m + 4) := by
              cases hok : (verifySortedBids g keyOf sortedBids).val with
              | true =>
                simp only [↓reduceIte, CostM.cost_bind, CostM.cost_charge]
                obtain ⟨hv_sz, hv_lt, hv_pw⟩ := hver_iff.mp hok
                have hsb_perm := perm_range_of_strictly_increasing g keyOf sortedBids.toList
                  (by simpa [g] using hv_sz) hv_lt hv_pw
                have hc := (emitBucketsByOrderLoop_spec buckets sortedBids 0 #[] (Nat.zero_le _)).2
                simp only [List.drop_zero, Nat.sub_zero] at hc
                have hlen_fl : (sortedBids.toList.flatMap fun bid =>
                    (buckets.getD bid (0, [])).2).length = m := by
                  have hp := (List.Perm.flatMap_right (fun bid => (buckets.getD bid (0, [])).2)
                    hsb_perm).length_eq
                  rw [hp]
                  have heq_r : ((List.range g).flatMap fun bid => (buckets.getD bid (0, [])).2) =
                      buckets.toList.flatMap Prod.snd := by
                    have hstep : ∀ k (hk : k ≤ g),
                        ((List.range k).flatMap fun bid => (buckets.getD bid (0, [])).2) =
                        (buckets.toList.take k).flatMap Prod.snd := by
                      intro k
                      induction k with
                      | zero => intro _; simp
                      | succ k' ihk =>
                        intro hk
                        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
                          ihk (by omega), List.take_succ_eq_append_getElem (by simpa [g] using hk),
                          List.flatMap_append, List.flatMap_singleton, Array.getElem_toList,
                          Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk,
                          Option.getD_some]
                    simpa [g, List.take_of_length_le] using hstep g le_rfl
                  rw [heq_r, hflat_len]
                split_ifs <;> omega
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, CostM.cost_bind, CostM.cost_charge]
                have hnot_nc : ¬ NoChunkCol p s w r.val buckets := fun hnc => by
                  have := hok_of_nc hnc; rw [hok] at this; cases this
                simp only [hnot_nc, ↓reduceIte]
                have hms := (mergeSortPairs_spec items).2.2.2
                rw [hsz] at hms; omega
            have htot_unfold : (ahnrSort m b (s1, r, s3) items).cost =
                (groupByHash (2 ^ b) m s1 items).cost +
                ((buildSwarMasks p s w).cost +
                  ((hashBucketsLoop p s w r.val masks buckets 0 #[]).cost +
                    ((padSigsLoop m g g rawSigs).cost +
                      ((krSort m (sigTotalBits m) (krMediumRounds m) s3 sigItems).cost +
                        ((filterBidsLoop g sSigs 0 #[]).cost +
                          ((buildSigTrie q s w keyOf ord).cost +
                            ((packedBitonicMergeSort d eds).cost +
                              ((buildAdj nid sortedEds).cost +
                                ((dfsTrie nid lvs adj).cost +
                                  ((verifySortedBids g keyOf sortedBids).cost +
                                    (if (verifySortedBids g keyOf sortedBids).val then
                                      ((emitBucketsByOrderLoop buckets sortedBids 0 #[]).bind
                                        fun out => CostM.charge 4 out).cost
                                    else
                                      ((mergeSortPairs items).bind
                                        fun out => CostM.charge 4 out).cost))))))))))) := by
              unfold ahnrSort
              simp only [hle1, ↓reduceIte, CostM.cost_bind]
              have hg' : ¬ (groupByHash (2 ^ b) m s1 items).val.size ≤ 1 := hg
              simp only [hg', ↓reduceIte, CostM.cost_bind]
              split_ifs <;> rfl
            dsimp only [d, q] at hse_cost htot_unfold
            rw [htot_unfold]
            have hlin : 62 * m ≤ 31 * m * sortLogLog m := by nlinarith only [hLL]
            have h163 : 163 * m * sortLogLog m =
                51 * m * sortLogLog m + 20 * m * sortLogLog m + 60 * m * sortLogLog m +
                  31 * m * sortLogLog m + 1 * m * sortLogLog m := by ring
            have hm1 : m ≤ 1 * m * sortLogLog m := by nlinarith only [hLL]
            omega
          have hkr_simp : ((36 * krMediumRounds m + 28 * sortLogLog m) * m +
              20 * krMediumRounds m + 32 * sortLogLog m + 6) ≤ 280 * m * sortLogLog m + 166 := by
            rw [krMediumRounds_eq]
            have h1 : 288 * m ≤ 144 * m * sortLogLog m := by nlinarith only [hLL]
            have h2 : 72 * sortLogLog m ≤ 36 * m * sortLogLog m := by nlinarith only [hm]
            nlinarith only [h1, h2]
          calc ∑ s3 : S3, (ahnrSort m b (s1, r, s3) items).cost
              ≤ ∑ s3 : S3, ((groupByHash (2 ^ b) m s1 items).cost +
                  163 * m * sortLogLog m + 57 +
                  (if NoChunkCol p s w r.val buckets then 0 else 8 * m * sortLog m + 4) +
                  (krSort m (sigTotalBits m) (krMediumRounds m) s3 sigItems).cost) :=
                Finset.sum_le_sum fun s3 _ => by have := hper_s3 s3; omega
            _ = ((groupByHash (2 ^ b) m s1 items).cost + 163 * m * sortLogLog m + 57 +
                  (if NoChunkCol p s w r.val buckets then 0 else 8 * m * sortLog m + 4)) *
                  Fintype.card S3 +
                ∑ s3 : S3, (krSort m (sigTotalBits m) (krMediumRounds m) s3 sigItems).cost := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
                  Nat.mul_comm]
            _ ≤ ((groupByHash (2 ^ b) m s1 items).cost + 163 * m * sortLogLog m + 57 +
                  (if NoChunkCol p s w r.val buckets then 0 else 8 * m * sortLog m + 4)) *
                  Fintype.card S3 +
                (280 * m * sortLogLog m + 166) * Fintype.card S3 :=
                Nat.add_le_add_left (le_trans hkr_exp (Nat.mul_le_mul_right _ hkr_simp)) _
            _ = ((groupByHash (2 ^ b) m s1 items).cost + 443 * m * sortLogLog m + 223 +
                  (if NoChunkCol p s w r.val buckets then 0 else 8 * m * sortLog m + 4)) *
                  Fintype.card S3 := by ring
        -- Sum over `r : S2` and apply Dietzfelbinger union bound: expected fallback ≤ 2!
        have hfb_sum : (∑ r : S2,
            if NoChunkCol p s w r.val buckets then 0 else 8 * m * sortLog m + 4) ≤
            2 * Fintype.card S2 := by
          have hrew : (∑ r : S2,
              if NoChunkCol p s w r.val buckets then 0 else 8 * m * sortLog m + 4) =
              (Finset.univ.filter fun r : S2 => ¬ NoChunkCol p s w r.val buckets).card *
                (8 * m * sortLog m + 4) := by
            rw [Finset.card_filter, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            split_ifs <;> simp
          rw [hrew]
          have hbad := bad_mult_card_le (p := p) (s := s) (w := w) hw1 hws buckets
          have hbad_m : (Finset.univ.filter fun r : S2 => ¬ NoChunkCol p s w r.val buckets).card ≤
              (q * m) ^ 2 * 2 ^ (s - w) :=
            le_trans hbad (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
              (Nat.mul_le_mul_left q hg_le) 2))
          have hfb_le : 8 * m * sortLog m + 4 ≤ 2 * (q * m) := by
            have h1 : 8 * sortLog m ≤ q := by dsimp only [q, p]; nlinarith only [hLL, hq_gt]
            have h2 : 8 * m * sortLog m ≤ q * m := by nlinarith only [h1]
            have h3 : 4 ≤ q * m := by nlinarith only [hm, hL, h1]
            omega
          have h2s : 2 ^ w * 2 ^ (s - w) = 2 * Fintype.card S2 := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hws, Fintype.card_fin]
            conv_lhs => rw [show sigS m b = (sigS m b - 1) + 1 by omega]
            rw [Nat.pow_succ, Nat.mul_comm]
          calc (Finset.univ.filter fun r : S2 => ¬ NoChunkCol p s w r.val buckets).card *
                (8 * m * sortLog m + 4)
              ≤ ((q * m) ^ 2 * 2 ^ (s - w)) * (2 * (q * m)) := Nat.mul_le_mul hbad_m hfb_le
            _ = (2 * (q * m) ^ 3) * 2 ^ (s - w) := by ring
            _ ≤ 2 ^ w * 2 ^ (s - w) := Nat.mul_le_mul_right _ hcube
            _ = 2 * Fintype.card S2 := h2s
        calc ∑ r : S2, ∑ s3 : S3, (ahnrSort m b (s1, r, s3) items).cost
            ≤ ∑ r : S2, ((groupByHash (2 ^ b) m s1 items).cost + 443 * m * sortLogLog m + 223 +
                (if NoChunkCol p s w r.val buckets then 0 else 8 * m * sortLog m + 4)) *
                Fintype.card S3 := Finset.sum_le_sum fun r _ => hstep_r r
          _ = (((groupByHash (2 ^ b) m s1 items).cost + 443 * m * sortLogLog m + 223) *
                Fintype.card S2 +
              ∑ r : S2, if NoChunkCol p s w r.val buckets then 0 else 8 * m * sortLog m + 4) *
                Fintype.card S3 := by
              rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                smul_eq_mul, Nat.mul_comm (Fintype.card S2)]
          _ ≤ (((groupByHash (2 ^ b) m s1 items).cost + 443 * m * sortLogLog m + 223) *
                Fintype.card S2 + 2 * Fintype.card S2) * Fintype.card S3 :=
              Nat.mul_le_mul_right _ (Nat.add_le_add_left hfb_sum _)
          _ ≤ ((groupByHash (2 ^ b) m s1 items).cost + 445 * m * sortLogLog m + 223) *
                (Fintype.card S2 * Fintype.card S3) := by
              have h2le : 2 ≤ 2 * m * sortLogLog m := by nlinarith only [hm, hLL]
              have hre : (((groupByHash (2 ^ b) m s1 items).cost + 443 * m * sortLogLog m + 223) *
                    Fintype.card S2 + 2 * Fintype.card S2) * Fintype.card S3 =
                  ((groupByHash (2 ^ b) m s1 items).cost + 443 * m * sortLogLog m + 223 + 2) *
                    (Fintype.card S2 * Fintype.card S3) := by ring
              have h445 : 445 * m * sortLogLog m =
                  443 * m * sortLogLog m + 2 * m * sortLogLog m := by ring
              rw [hre]
              exact Nat.mul_le_mul_right _ (by omega)
    -- Step 2: sum over `s1 : S1` and apply `groupByHash_expected_cost`.
    have hgb_exp := groupByHash_expected_cost (2 ^ b) m items hsz hlt
    have hcard_eq : Fintype.card (SeedAHNR m b) =
        Fintype.card S1 * (Fintype.card S2 * Fintype.card S3) := by
      change Fintype.card (S1 × (S2 × S3)) = _
      conv_lhs => rw [Fintype.card_prod]; arg 2; rw [Fintype.card_prod]
    rw [hcard_eq]
    have hsum_eq : (∑ seed : SeedAHNR m b, (ahnrSort m b seed items).cost) =
        ∑ s1 : S1, ∑ r : S2, ∑ s3 : S3, (ahnrSort m b (s1, r, s3) items).cost := by
      change (∑ seed : S1 × (S2 × S3), (ahnrSort m b seed items).cost) = _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s1 _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hsum_eq]
    calc ∑ s1 : S1, ∑ r : S2, ∑ s3 : S3, (ahnrSort m b (s1, r, s3) items).cost
        ≤ ∑ s1 : S1, ((groupByHash (2 ^ b) m s1 items).cost + 445 * m * sortLogLog m + 223) *
            (Fintype.card S2 * Fintype.card S3) := Finset.sum_le_sum fun s1 _ => hstep_s1 s1
      _ = (∑ s1 : S1, (groupByHash (2 ^ b) m s1 items).cost +
            (445 * m * sortLogLog m + 223) * Fintype.card S1) *
            (Fintype.card S2 * Fintype.card S3) := by
          rw [← Finset.sum_mul]
          congr 1
          have hre : ∀ s1 : S1,
              (groupByHash (2 ^ b) m s1 items).cost + 445 * m * sortLogLog m + 223 =
              (groupByHash (2 ^ b) m s1 items).cost + (445 * m * sortLogLog m + 223) :=
            fun _ => by ring
          simp_rw [hre]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            Nat.mul_comm]
      _ ≤ ((10 * m + 7) * Fintype.card S1 +
            (445 * m * sortLogLog m + 223) * Fintype.card S1) *
            (Fintype.card S2 * Fintype.card S3) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right hgb_exp _)
      _ = (10 * m + 445 * m * sortLogLog m + 230) *
            (Fintype.card S1 * (Fintype.card S2 * Fintype.card S3)) := by ring
      _ ≤ (450 * m * sortLogLog m + 230) *
            (Fintype.card S1 * (Fintype.card S2 * Fintype.card S3)) :=
          Nat.mul_le_mul_right _ (by nlinarith only [hLL])

/-! ## Unified Three-Regime `O(m log log m)` Expected-Time Integer Sort -/

/-- Unified finite seed space for `O(m log log m)` expected-time integer sorting of `m` items of
arbitrary bit-width `b` across all three regimes (radix / Kirkpatrick–Reisch / AHNR). -/
@[expose] def SeedGeneral (m b : ℕ) : Type :=
  if m ≤ 1 then PUnit
  else if b ≤ sortLog m * sortLogLog m then PUnit
  else if b ≤ ahnrThreshold m then SeedKR m b (krMediumRounds m)
  else SeedAHNR m b

/-- `Fintype` instance on `SeedGeneral m b`. -/
@[instance_reducible] def fintypeSeedGeneral (m b : ℕ) : Fintype (SeedGeneral m b) := by
  unfold SeedGeneral
  split_ifs
  · exact inferInstanceAs (Fintype PUnit)
  · exact inferInstanceAs (Fintype PUnit)
  · exact fintypeSeedKR m b (krMediumRounds m)
  · exact inferInstanceAs (Fintype (SeedAHNR m b))

attribute [local instance] fintypeSeedGeneral

/-- Every `SeedGeneral m b` is nonempty. -/
theorem nonempty_seedGeneral (m b : ℕ) : Nonempty (SeedGeneral m b) := by
  unfold SeedGeneral
  split_ifs
  · exact ⟨PUnit.unit⟩
  · exact ⟨PUnit.unit⟩
  · exact nonempty_seedKR m b (krMediumRounds m)
  · exact nonempty_seedAHNR m b

/-- **Unified `O(m log log m)` Expected-Time Word-RAM Integer Sort** for `m` items with arbitrary
`b`-bit keys: dispatches to radix sort (Regime 1), Kirkpatrick–Reisch range-halving (Regime 2), or
AHNR signature sorting (Regime 3). Deterministically exact for every seed, with expected step cost
`≤ 450 * m * sortLogLog m + 230` independent of `b`, `σ`, and `n`. -/
def integerSortGeneral {β : Type} [Inhabited β] (m b : ℕ) (seed : SeedGeneral m b)
    (items : Array (ℕ × β)) : CostM (Array (ℕ × β)) :=
  if hm : m ≤ 1 then
    CostM.charge 1 items
  else if hb1 : b ≤ sortLog m * sortLogLog m then
    radixSortBits items
  else if hb2 : b ≤ ahnrThreshold m then
    let s : SeedKR m b (krMediumRounds m) :=
      cast (by unfold SeedGeneral; simp only [hm, hb1, hb2, ↓reduceIte]) seed
    krSort m b (krMediumRounds m) s items
  else
    let s : SeedAHNR m b :=
      cast (by unfold SeedGeneral; simp only [hm, hb1, hb2, ↓reduceIte]) seed
    ahnrSort m b s items

/-- Deterministic correctness of `integerSortGeneral` for EVERY seed `seed : SeedGeneral m b`. -/
theorem integerSortGeneral_correct {β : Type} [Inhabited β] (m b : ℕ) (seed : SeedGeneral m b)
    (items : Array (ℕ × β)) (hsz : items.size = m)
    (hlt : ∀ i (hi : i < items.size), (items[i]'hi).1 < 2 ^ b) :
    let res := integerSortGeneral m b seed items
    res.val.size = m ∧ res.val.toList.Perm items.toList ∧
      res.val.toList.Pairwise (fun a c => a.1 ≤ c.1) := by
  dsimp only; unfold integerSortGeneral
  split_ifs with hm hb1 hb2
  · simp only [CostM.val_charge]
    refine ⟨hsz, List.Perm.refl _, ?_⟩
    cases h : items.toList with
    | nil => exact List.Pairwise.nil
    | cons x xs =>
      cases xs with
      | nil => exact List.pairwise_singleton _ _
      | cons _ _ =>
        have hlen := Array.length_toList (xs := items); rw [h] at hlen; simp at hlen; omega
  · have hb' : ∀ i (hi : i < items.size),
        (items[i]'hi).1 < 2 ^ (sortLog items.size * sortLogLog items.size) := fun i hi =>
      lt_of_lt_of_le (hlt i hi) (Nat.pow_le_pow_right (by omega) (by rw [hsz]; exact hb1))
    obtain ⟨h1, _, h3, h4⟩ := radixSortBits_spec items hb'
    exact ⟨h1.trans hsz, h3, h4⟩
  · exact krSort_correct m b (krMediumRounds m) _ items hsz hlt
      (le_trans hb2 (krMediumRounds_covers m))
  · exact ahnrSort_correct m b _ items hsz hlt

/-- Exact `ℕ` expected step cost of `integerSortGeneral`:
`E_seed[cost] ≤ 450 * m * sortLogLog m + 230` (`O(m log log m)`), independent of `b`. -/
theorem integerSortGeneral_expected_cost {β : Type} [Inhabited β] (m b : ℕ)
    (items : Array (ℕ × β)) (hsz : items.size = m)
    (hlt : ∀ i (hi : i < items.size), (items[i]'hi).1 < 2 ^ b) :
    (∑ seed : SeedGeneral m b, (integerSortGeneral m b seed items).cost) ≤
      (450 * m * sortLogLog m + 230) * Fintype.card (SeedGeneral m b) := by
  by_cases hm : m ≤ 1
  · have hall : ∀ seed : SeedGeneral m b, (integerSortGeneral m b seed items).cost = 1 :=
      fun seed => by unfold integerSortGeneral; simp only [hm, ↓reduceDIte, CostM.cost_charge]
    calc ∑ seed : SeedGeneral m b, (integerSortGeneral m b seed items).cost
        = 1 * Fintype.card (SeedGeneral m b) := by simp [hall, Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · by_cases hb1 : b ≤ sortLog m * sortLogLog m
    · have hb' : ∀ i (hi : i < items.size),
          (items[i]'hi).1 < 2 ^ (sortLog items.size * sortLogLog items.size) := fun i hi =>
        lt_of_lt_of_le (hlt i hi) (Nat.pow_le_pow_right (by omega) (by rw [hsz]; exact hb1))
      have hc := (radixSortBits_spec items hb').2.1
      rw [hsz] at hc
      have hall : ∀ seed : SeedGeneral m b,
          (integerSortGeneral m b seed items).cost ≤ 450 * m * sortLogLog m + 230 := fun seed => by
        unfold integerSortGeneral; simp only [hm, hb1, ↓reduceDIte]
        have hm2 : 2 ≤ m := by omega
        have h32 : 32 * sortLogLog m ≤ 16 * m * sortLogLog m := by nlinarith
        nlinarith
      calc ∑ seed : SeedGeneral m b, (integerSortGeneral m b seed items).cost
          ≤ ∑ _seed : SeedGeneral m b, (450 * m * sortLogLog m + 230) :=
            Finset.sum_le_sum fun s _ => hall s
        _ = (450 * m * sortLogLog m + 230) * Fintype.card (SeedGeneral m b) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    · by_cases hb2 : b ≤ ahnrThreshold m
      · have heq_ty : SeedGeneral m b = SeedKR m b (krMediumRounds m) := by
          unfold SeedGeneral; simp only [hm, hb1, hb2, ↓reduceIte]
        let he : SeedGeneral m b ≃ SeedKR m b (krMediumRounds m) := Equiv.cast heq_ty
        rw [← Equiv.sum_comp he.symm, Fintype.card_congr he]
        have hcast : ∀ s : SeedKR m b (krMediumRounds m),
            (integerSortGeneral m b (he.symm s) items).cost =
              (krSort m b (krMediumRounds m) s items).cost := fun s => by
          unfold integerSortGeneral
          simp only [hm, hb1, hb2, ↓reduceDIte]
          have hcc : cast heq_ty (he.symm s) = s := cast_cast _ _ s
          rw [hcc]
        simp_rw [hcast]
        have hkr := krSort_expected_cost m b (krMediumRounds m) items hsz hlt
          (le_trans hb2 (krMediumRounds_covers m))
        refine le_trans hkr (Nat.mul_le_mul_right _ ?_)
        rw [krMediumRounds_eq]
        have hm2 : 2 ≤ m := by omega
        have hLL := one_le_sortLogLog m
        have h1 : 288 * m ≤ 144 * m * sortLogLog m := by nlinarith
        have h2 : 72 * sortLogLog m ≤ 36 * m * sortLogLog m := by nlinarith
        nlinarith
      · have heq_ty : SeedGeneral m b = SeedAHNR m b := by
          unfold SeedGeneral; simp only [hm, hb1, hb2, ↓reduceIte]
        let he : SeedGeneral m b ≃ SeedAHNR m b := Equiv.cast heq_ty
        rw [← Equiv.sum_comp he.symm, Fintype.card_congr he]
        have hcast : ∀ s : SeedAHNR m b,
            (integerSortGeneral m b (he.symm s) items).cost = (ahnrSort m b s items).cost :=
          fun s => by
            unfold integerSortGeneral
            simp only [hm, hb1, hb2, ↓reduceDIte]
            have hcc : cast heq_ty (he.symm s) = s := cast_cast _ _ s
            rw [hcc]
        simp_rw [hcast]
        exact ahnrSort_expected_cost m b items hsz (by omega) hlt

end Papers.arxiv_2508_05124
