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

public import Papers.arxiv_2508_05124.CountingSort
public import Papers.arxiv_2508_05124.PerfectHashing
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Integer Sorting Primitives: Rank Compression, Hash Chaining, and Small-Bit Radix Sort

Provides the deterministic and universal-hashing primitives shared by Kirkpatrick–Reisch and
AHNR signature sorting (`arXiv:2508.05124`, Section 3.2):

1. Deterministic `O((c + 1) * m)` rank compression `rankCompressPoly` into `[0, m)` when
   `σ ≤ (max m 2) ^ c`.
2. Universal hash-chaining grouping `groupByHash` using `carterWegmanHash` (`PerfectHashing.lean`),
   with 100% deterministic correctness for every seed and exact `O(m)` expected step cost.
3. Small-bit deterministic radix sort `radixSortBits` (`b ≤ sortLog m * sortLogLog m`) in
   `O(m * log log m)` steps.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Probability

/-! ## Deterministic Polynomial-Alphabet Rank Compression (`[0, m)`) -/

private def decArrLoop (a : Array ℕ) (i : ℕ) (acc : Array ℕ) : CostM (Array ℕ) :=
  if h : i < a.size then
    (decArrLoop a (i + 1) (acc.push (a[i]'h - 1))).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by a.size - i

private theorem decArrLoop_spec (a : Array ℕ) :
    ∀ i acc (hi : i ≤ a.size) (hsz : acc.size = i),
      (∀ j (hj : j < i), acc[j]'(by omega) = a[j]'(by omega) - 1) →
      let res := decArrLoop a i acc
      ∃ hres_sz : res.val.size = a.size,
        res.cost ≤ 2 * (a.size - i) + 1 ∧
        ∀ j (hj : j < a.size), res.val[j]'(hres_sz.symm ▸ hj) = a[j]'hj - 1 := by
  intro i
  induction hrem : a.size - i generalizing i with
  | zero =>
    intro acc hi hsz hacc
    have hieq : i = a.size := by omega
    subst hieq
    unfold decArrLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, fun j hj => hacc j hj⟩
  | succ rem ih =>
    intro acc hi hsz hacc
    have hi_lt : i < a.size := by omega
    unfold decArrLoop
    simp only [hi_lt, ↓reduceDIte, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
      CostM.cost_charge]
    obtain ⟨r1, r2, r3⟩ := ih (i + 1) (by omega) (acc.push (a[i]'hi_lt - 1)) (by omega)
      (by simp [hsz]) (fun j hj => by
        by_cases hji : j = i
        · subst hji
          have heq_idx : (acc.push (a[j]'hi_lt - 1))[j]'(by simp [hsz]) =
              (acc.push (a[j]'hi_lt - 1))[acc.size]'(by simp) := by congr 1; exact hsz.symm
          rw [heq_idx, Array.getElem_push_eq]
        · rw [Array.getElem_push_lt (by omega)]; exact hacc j (by omega))
    exact ⟨r1, by omega, r3⟩

/-- Deterministic `O((c + 1) * m)` rank compression of `w` into `[0, w.size)` when every entry of
`w` lies in `[0, (max w.size 2)^c)`. -/
def rankCompressPoly (w : Array ℕ) (c : ℕ) : CostM (Array ℕ) :=
  (rankCompress w c).bind fun r =>
    (decArrLoop r 0 #[]).bind fun out => CostM.charge 1 out

theorem rankCompressPoly_spec (w : Array ℕ) (c : ℕ)
    (hbound : ∀ i (hi : i < w.size), w[i]'hi < (max w.size 2) ^ c) :
    let res := rankCompressPoly w c
    res.val.size = w.size ∧
    res.cost ≤ (14 * c + 9) * w.size + 12 * c + 8 ∧
    (∀ i < w.size, res.val.getD i 0 < w.size) ∧
    (∀ i j, i < w.size → j < w.size →
      (res.val.getD i 0 < res.val.getD j 0 ↔ w.getD i 0 < w.getD j 0) ∧
      (res.val.getD i 0 = res.val.getD j 0 ↔ w.getD i 0 = w.getD j 0)) := by
  unfold rankCompressPoly
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
  obtain ⟨hr_sz, hr_cost, hr_rng, hr_ord⟩ := rankCompress_spec w c hbound
  set r := (rankCompress w c).val
  obtain ⟨hd_sz, hd_cost, hd_get⟩ :=
    decArrLoop_spec r 0 #[] (Nat.zero_le _) rfl (fun _ h => by omega)
  have hgetD : ∀ i (hi : i < w.size),
      (decArrLoop r 0 #[]).val.getD i 0 = r.getD i 0 - 1 := fun i hi => by
    have hir : i < r.size := by omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      hd_get i hir, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hir, Option.getD_some]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have hmul : (14 * c + 9) * w.size = (14 * c + 7) * w.size + 2 * w.size := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    simp only [Nat.sub_zero] at hd_cost; omega
  · intro i hi
    rw [hgetD i hi]; have := hr_rng i hi; omega
  · intro i j hi hj
    rw [hgetD i hi, hgetD j hj]
    have hri := hr_rng i hi
    have hrj := hr_rng j hj
    have hord := hr_ord i j hi hj
    constructor
    · constructor
      · intro h; exact hord.1.mp (by omega)
      · intro h; have := hord.1.mpr h; omega
    · constructor
      · intro h; exact hord.2.mp (by omega)
      · intro h; have := hord.2.mpr h; omega

/-! ## Carter–Wegman Collision Counting and Universal Hash-Chaining Grouping -/

/-- The Carter–Wegman seed space is nonempty (`0 < Fintype.card`). -/
theorem carterWegmanSeed_card_pos (U r : ℕ) : 0 < Fintype.card (carterWegmanSeed U r) := by
  have : Nonempty (carterWegmanSeed U r) :=
    ⟨⟨⟨0, by have := two_le_carterWegmanPrime U r; omega⟩,
      ⟨0, by have := two_le_carterWegmanPrime U r; omega⟩⟩⟩
  exact Fintype.card_pos

/-- Exact natural-number collision count bound for `carterWegmanHash U r`, delegating directly to
`carterWegman_collision_card`. -/
theorem carterWegman_collision_card_le (U r : ℕ) {x y : Fin U} (hxy : x ≠ y) :
    (r + 1) * (Finset.univ.filter fun s : carterWegmanSeed U r =>
      carterWegmanHash U r s x = carterWegmanHash U r s y).card ≤
    Fintype.card (carterWegmanSeed U r) :=
  carterWegman_collision_card U r hxy

/-- Insert `(k, v)` into a hash-chaining bucket list, paying 1 step per distinct key inspected. -/
private def insertChain {β : Type} (k : ℕ) (v : β) :
    List (ℕ × List β) → CostM (List (ℕ × List β))
  | [] => CostM.charge 1 [(k, [v])]
  | (k', vs) :: rest =>
    if k' = k then
      CostM.charge 1 ((k', v :: vs) :: rest)
    else
      (insertChain k v rest).bind fun rest' => CostM.charge 1 ((k', vs) :: rest')

private theorem insertChain_spec {β : Type} (k : ℕ) (v : β) :
    ∀ ch : List (ℕ × List β),
      (ch.map Prod.fst).Nodup → (∀ b ∈ ch, b.2 ≠ []) →
      let res := insertChain k v ch
      res.cost ≤ (ch.filter fun b => decide (b.1 ≠ k)).length + 1 ∧
      (res.val.map Prod.fst).Nodup ∧
      (∀ b ∈ res.val, b.2 ≠ []) ∧
      (∀ b ∈ res.val, b.1 = k ∨ b.1 ∈ ch.map Prod.fst) ∧
      (res.val.flatMap fun b => b.2.map fun x => (b.1, x)).Perm
        ((k, v) :: ch.flatMap fun b => b.2.map fun x => (b.1, x)) := by
  intro ch
  induction ch with
  | nil =>
    intro _ _
    simp only [insertChain, CostM.val_charge, CostM.cost_charge, List.filter_nil, List.length_nil,
      List.map_cons, List.map_nil, List.nodup_singleton, List.mem_singleton, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    exact ⟨le_rfl, trivial, fun b hb => by rw [hb]; simp, fun b hb => Or.inl (by rw [hb]),
      List.Perm.refl _⟩
  | cons hd tl ih =>
    rcases hd with ⟨k', vs⟩
    intro hnd hne
    unfold insertChain
    by_cases hk : k' = k
    · subst hk
      simp only [↓reduceIte, CostM.val_charge, CostM.cost_charge]
      refine ⟨Nat.le_add_left _ _, hnd, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | htl
        · exact List.cons_ne_nil _ _
        · exact hne b (List.mem_cons_of_mem _ htl)
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | htl
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, htl, rfl⟩))
      · simp only [List.flatMap_cons, List.map_cons, List.cons_append]
        exact List.Perm.refl _
    · simp only [hk, ↓reduceIte, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
        CostM.cost_charge]
      have hnd_tl : (tl.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have hk'_not_tl : k' ∉ tl.map Prod.fst := (List.nodup_cons.mp hnd).1
      have hne_tl : ∀ b ∈ tl, b.2 ≠ [] := fun b hb => hne b (List.mem_cons_of_mem _ hb)
      obtain ⟨hc, hnd', hne', hkeys', hperm'⟩ := ih hnd_tl hne_tl
      have hk'_not_res : k' ∉ (insertChain k v tl).val.map Prod.fst := by
        intro hm
        obtain ⟨b, hb, hbk⟩ := List.mem_map.mp hm
        rcases hkeys' b hb with hbk' | hmem_tl
        · exact hk (hbk.symm.trans hbk')
        · exact hk'_not_tl (hbk ▸ hmem_tl)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hfilt : (((k', vs) :: tl).filter fun b => decide (b.1 ≠ k)).length =
            (tl.filter fun b => decide (b.1 ≠ k)).length + 1 := by
          simp [hk]
        omega
      · exact List.nodup_cons.mpr ⟨hk'_not_res, hnd'⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | htl
        · exact hne (k', vs) List.mem_cons_self
        · exact hne' b htl
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | htl
        · exact Or.inr List.mem_cons_self
        · rcases hkeys' b htl with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · simp only [List.flatMap_cons]
        exact (List.Perm.append_left _ hperm').trans List.perm_middle

private def groupByHashLoop {β : Type} (U r : ℕ) (seed : carterWegmanSeed U r)
    (items : Array (ℕ × β)) (i : ℕ) (buckets : Array (List (ℕ × List β))) :
    CostM (Array (List (ℕ × List β))) :=
  if h : i < items.size then
    let kv := items[i]'h
    if hk : kv.1 < U then
      let slot := (carterWegmanHash U r seed ⟨kv.1, hk⟩).val
      (insertChain kv.1 kv.2 (buckets.getD slot [])).bind fun ch' =>
        (groupByHashLoop U r seed items (i + 1) (buckets.setIfInBounds slot ch')).bind fun out =>
          CostM.charge 3 out
    else
      (groupByHashLoop U r seed items (i + 1) buckets).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 buckets
termination_by items.size - i

private def flattenBucketsLoop {β : Type} (buckets : Array (List (ℕ × List β)))
    (s : ℕ) (acc : Array (ℕ × List β)) : CostM (Array (ℕ × List β)) :=
  if h : s < buckets.size then
    let ch := buckets[s]'h
    (flattenBucketsLoop buckets (s + 1) (acc ++ ch.toArray)).bind fun out =>
      CostM.charge (ch.length + 2) out
  else
    CostM.charge 1 acc
termination_by buckets.size - s

/-- Group `items : Array (ℕ × β)` by key `< U` using Carter–Wegman hash chaining with table size
`max m 1` (`m = items.size`). Deterministically exact for every seed `seed`, with `O(m)` expected
step cost over uniform `seed`. -/
def groupByHash {β : Type} (U m : ℕ) (seed : carterWegmanSeed U (max m 1 - 1))
    (items : Array (ℕ × β)) : CostM (Array (ℕ × List β)) :=
  (CostM.replicate (max m 1) ([] : List (ℕ × List β))).bind fun init =>
    (groupByHashLoop U (max m 1 - 1) seed items 0 init).bind fun buckets =>
      (flattenBucketsLoop buckets 0 #[]).bind fun out => CostM.charge 1 out

private theorem flattenBucketsLoop_spec {β : Type} (buckets : Array (List (ℕ × List β))) :
    ∀ s acc, s ≤ buckets.size →
      let res := flattenBucketsLoop buckets s acc
      res.val.toList = acc.toList ++ (buckets.toList.drop s).flatten ∧
      res.cost ≤ (buckets.toList.drop s).flatten.length + 2 * (buckets.size - s) + 1 := by
  intro s
  induction hrem : buckets.size - s generalizing s with
  | zero =>
    intro acc hs
    have hseq : s = buckets.size := by omega
    subst hseq
    unfold flattenBucketsLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      List.drop_eq_nil_of_le (by simp : buckets.toList.length ≤ buckets.size), List.flatten_nil,
      List.append_nil, List.length_nil]
    exact ⟨trivial, by omega⟩
  | succ rem ih =>
    intro acc hs
    have hs_lt : s < buckets.size := by omega
    unfold flattenBucketsLoop
    simp only [hs_lt, ↓reduceDIte, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
      CostM.cost_charge]
    obtain ⟨hlist, hcost⟩ := ih (s + 1) (by omega) (acc ++ (buckets[s]'hs_lt).toArray) (by omega)
    have hdrop : buckets.toList.drop s = buckets[s]'hs_lt :: buckets.toList.drop (s + 1) := by
      rw [← Array.getElem_toList, List.drop_eq_getElem_cons (by simpa using hs_lt)]
    rw [hdrop, List.flatten_cons, List.length_append]
    refine ⟨?_, by omega⟩
    simp [hlist, List.append_assoc]

private theorem groupByHashLoop_spec {β : Type} (U r : ℕ) (seed : carterWegmanSeed U r)
    (items : Array (ℕ × β))
    (hlt : ∀ j (hj : j < items.size), (items[j]'hj).1 < U) :
    ∀ i (buckets : Array (List (ℕ × List β))) (hi : i ≤ items.size),
      buckets.size = r + 1 →
      (∀ s (hs : s < buckets.size), ((buckets[s]'hs).map Prod.fst).Nodup) →
      (∀ s (hs : s < buckets.size), ∀ b ∈ buckets[s]'hs,
        b.2 ≠ [] ∧ ∃ (hb : b.1 < U), (carterWegmanHash U r seed ⟨b.1, hb⟩).val = s) →
      (∀ s (hs : s < buckets.size), ∀ b ∈ buckets[s]'hs,
        ∃ j, ∃ (_ : j < i), (items[j]'(by omega)).1 = b.1) →
      (buckets.toList.flatten.flatMap fun b => b.2.map fun x => (b.1, x)).Perm
        (items.toList.take i) →
      let res := groupByHashLoop U r seed items i buckets
      res.val.size = r + 1 ∧
      (∀ s (hs : s < res.val.size), ((res.val[s]'hs).map Prod.fst).Nodup) ∧
      (∀ s (hs : s < res.val.size), ∀ b ∈ res.val[s]'hs,
        b.2 ≠ [] ∧ ∃ (hb : b.1 < U), (carterWegmanHash U r seed ⟨b.1, hb⟩).val = s) ∧
      (res.val.toList.flatten.flatMap fun b => b.2.map fun x => (b.1, x)).Perm items.toList ∧
      res.cost ≤ 4 * (items.size - i) + 1 +
        ∑ p ∈ (Finset.univ.filter fun p : Fin items.size => i ≤ p.val),
          (Finset.univ.filter fun q : Fin items.size =>
            (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 ∧
            carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
              carterWegmanHash U r seed ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card := by
  intro i
  induction hrem : items.size - i generalizing i with
  | zero =>
    intro buckets hi hsz hnd hslot hsrc hperm
    have hieq : i = items.size := by omega
    subst hieq
    unfold groupByHashLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    rw [List.take_of_length_le (by simp)] at hperm
    exact ⟨hsz, hnd, hslot, hperm, by omega⟩
  | succ rem ih =>
    intro buckets hi hsz hnd hslot hsrc hperm
    have hi_lt : i < items.size := by omega
    have hki : (items[i]'hi_lt).1 < U := hlt i hi_lt
    set kv := items[i]'hi_lt
    set slot := (carterWegmanHash U r seed ⟨kv.1, hki⟩).val
    have hstep : groupByHashLoop U r seed items i buckets =
        (insertChain kv.1 kv.2 (buckets.getD slot [])).bind fun ch' =>
          (groupByHashLoop U r seed items (i + 1) (buckets.setIfInBounds slot ch')).bind fun out =>
            CostM.charge 3 out := by
      conv_lhs => unfold groupByHashLoop
      split_ifs
      dsimp only
      split_ifs with h2
      · rfl
      · exact absurd hki h2
    dsimp only
    rw [hstep]
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    have hslot_lt : slot < buckets.size := by
      rw [hsz]; exact (carterWegmanHash U r seed ⟨kv.1, hki⟩).isLt
    have hch_eq : buckets.getD slot [] = buckets[slot]'hslot_lt := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hslot_lt, Option.getD_some]
    obtain ⟨hc_ins, hnd_ins, hne_ins, hkeys_ins, hperm_ins⟩ :=
      insertChain_spec kv.1 kv.2 (buckets.getD slot [])
        (by rw [hch_eq]; exact hnd slot hslot_lt)
        (by rw [hch_eq]; exact fun b hb => (hslot slot hslot_lt b hb).1)
    set ch' := (insertChain kv.1 kv.2 (buckets.getD slot [])).val
    set buckets' := buckets.setIfInBounds slot ch'
    have hsz' : buckets'.size = r + 1 := by simp [buckets', hsz]
    have hnd' : ∀ s (hs : s < buckets'.size), ((buckets'[s]'hs).map Prod.fst).Nodup := by
      intro s hs
      dsimp only [buckets']
      by_cases hss : s = slot
      · subst hss; rw [Array.getElem_setIfInBounds_self]; exact hnd_ins
      · rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hss)]; exact hnd s (by omega)
    have hslot' : ∀ s (hs : s < buckets'.size), ∀ b ∈ buckets'[s]'hs,
        b.2 ≠ [] ∧ ∃ (hb : b.1 < U), (carterWegmanHash U r seed ⟨b.1, hb⟩).val = s := by
      intro s hs b hb
      dsimp only [buckets'] at hb
      by_cases hss : s = slot
      · subst hss
        rw [Array.getElem_setIfInBounds_self] at hb
        refine ⟨hne_ins b hb, ?_⟩
        rcases hkeys_ins b hb with hbk | hmem
        · exact ⟨hbk ▸ hki, by simp [slot, hbk]⟩
        · rw [hch_eq] at hmem
          obtain ⟨b0, hb0, hbk⟩ := List.mem_map.mp hmem
          obtain ⟨_, hb0_lt, hb0_h⟩ := hslot slot hslot_lt b0 hb0
          exact ⟨hbk ▸ hb0_lt, by simpa [hbk] using hb0_h⟩
      · rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hss)] at hb
        exact hslot s (by omega) b hb
    have hsrc' : ∀ s (hs : s < buckets'.size), ∀ b ∈ buckets'[s]'hs,
        ∃ j, ∃ (_ : j < i + 1), (items[j]'(by omega)).1 = b.1 := by
      intro s hs b hb
      dsimp only [buckets'] at hb
      by_cases hss : s = slot
      · subst hss
        rw [Array.getElem_setIfInBounds_self] at hb
        rcases hkeys_ins b hb with hbk | hmem
        · exact ⟨i, Nat.lt_succ_self i, hbk.symm⟩
        · rw [hch_eq] at hmem
          obtain ⟨b0, hb0, hbk⟩ := List.mem_map.mp hmem
          obtain ⟨j, hj, hj_eq⟩ := hsrc slot hslot_lt b0 hb0
          exact ⟨j, by omega, hj_eq.trans hbk⟩
      · rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hss)] at hb
        obtain ⟨j, hj, hj_eq⟩ := hsrc s (by omega) b hb
        exact ⟨j, by omega, hj_eq⟩
    have hperm' : (buckets'.toList.flatten.flatMap fun b => b.2.map fun x => (b.1, x)).Perm
        (items.toList.take (i + 1)) := by
      have hset_toList : buckets'.toList = buckets.toList.set slot ch' := by
        refine List.ext_getElem (by simp [buckets']) fun idx h1 h2 => ?_
        rw [Array.getElem_toList]
        dsimp only [buckets']
        by_cases hidx : idx = slot
        · subst hidx; rw [Array.getElem_setIfInBounds_self, List.getElem_set_self]
        · rw [Array.getElem_setIfInBounds_ne (by simpa [buckets'] using h1) (Ne.symm hidx),
            List.getElem_set_ne (Ne.symm hidx), Array.getElem_toList]
      have hsplit : buckets.toList =
          buckets.toList.take slot ++ [buckets[slot]'hslot_lt] ++
            buckets.toList.drop (slot + 1) := by
        have := List.take_append_drop slot buckets.toList
        rw [List.drop_eq_getElem_cons (by simpa using hslot_lt), Array.getElem_toList] at this
        simpa [List.append_assoc] using this.symm
      have hsplit' : buckets'.toList =
          buckets.toList.take slot ++ [ch'] ++ buckets.toList.drop (slot + 1) := by
        rw [hset_toList, List.set_eq_take_append_cons_drop]
        have hlt_len : slot < buckets.toList.length := by simpa using hslot_lt
        simp only [hlt_len, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
      have hfl_perm : (buckets'.toList.flatten.flatMap fun b => b.2.map fun x => (b.1, x)).Perm
          (kv :: buckets.toList.flatten.flatMap fun b => b.2.map fun x => (b.1, x)) := by
        conv_lhs => rw [hsplit']
        conv_rhs => rw [hsplit]
        simp only [List.flatten_append, List.flatten_singleton, List.flatMap_append,
          List.append_assoc]
        have h1 : (ch'.flatMap fun b => b.2.map fun x => (b.1, x)).Perm
            (kv :: (buckets[slot]'hslot_lt).flatMap fun b => b.2.map fun x => (b.1, x)) := by
          simpa [ch', hch_eq] using hperm_ins
        have hstep1 := List.Perm.append_left
          ((buckets.toList.take slot).flatten.flatMap fun b => b.2.map fun x => (b.1, x))
          (List.Perm.append_right
            ((buckets.toList.drop (slot + 1)).flatten.flatMap fun b => b.2.map fun x => (b.1, x))
            h1)
        rw [List.cons_append] at hstep1
        exact hstep1.trans List.perm_middle
      have htake_succ : items.toList.take (i + 1) = items.toList.take i ++ [kv] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hi_lt), Array.getElem_toList]
      rw [htake_succ]
      exact (hfl_perm.trans (List.Perm.cons kv hperm)).trans (List.perm_append_singleton kv _).symm
    obtain ⟨r1, r2, r3, r4, r5⟩ :=
      ih (i + 1) (by omega) buckets' (by omega) hsz' hnd' hslot' hsrc' hperm'
    have hfilt_le : ((buckets.getD slot []).filter fun b => decide (b.1 ≠ kv.1)).length ≤
        (Finset.univ.filter fun q : Fin items.size =>
          (items[q.val]'q.isLt).1 ≠ kv.1 ∧
          carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
            carterWegmanHash U r seed ⟨kv.1, hki⟩).card := by
      rw [hch_eq]
      set L := (buckets[slot]'hslot_lt).filter fun b => decide (b.1 ≠ kv.1)
      have hL_nd : (L.map Prod.fst).Nodup := by
        have hsub : L.Sublist (buckets[slot]'hslot_lt) := List.filter_sublist
        exact (hnd slot hslot_lt).sublist (hsub.map Prod.fst)
      have hL_len : L.length = (L.map Prod.fst).toFinset.card := by
        rw [List.toFinset_card_of_nodup hL_nd, List.length_map]
      rw [hL_len]
      set Q := Finset.univ.filter fun q : Fin items.size =>
        (items[q.val]'q.isLt).1 ≠ kv.1 ∧
        carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
          carterWegmanHash U r seed ⟨kv.1, hki⟩
      have hsub : (L.map Prod.fst).toFinset ⊆
          Q.image (fun q : Fin items.size => (items[q.val]'q.isLt).1) := by
        intro k hk
        rw [List.mem_toFinset, List.mem_map] at hk
        obtain ⟨b, hbL, rfl⟩ := hk
        have hb_mem : b ∈ buckets[slot]'hslot_lt := (List.mem_filter.mp hbL).1
        have hb_ne : b.1 ≠ kv.1 := of_decide_eq_true (List.mem_filter.mp hbL).2
        obtain ⟨j, hj_lt, hj_eq⟩ := hsrc slot hslot_lt b hb_mem
        obtain ⟨_, hb_u, hb_h⟩ := hslot slot hslot_lt b hb_mem
        rw [Finset.mem_image]
        refine ⟨⟨j, by omega⟩, ?_, hj_eq⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, by rwa [hj_eq], ?_⟩
        apply Fin.ext
        have hfin_eq : (⟨(items[j]'(by omega)).1, hlt j (by omega)⟩ : Fin U) = ⟨b.1, hb_u⟩ :=
          Fin.ext hj_eq
        rw [hfin_eq, hb_h]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hsum_split :
        ∑ p ∈ (Finset.univ.filter fun p : Fin items.size => i ≤ p.val),
          (Finset.univ.filter fun q : Fin items.size =>
            (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 ∧
            carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
              carterWegmanHash U r seed ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card =
        (Finset.univ.filter fun q : Fin items.size =>
          (items[q.val]'q.isLt).1 ≠ kv.1 ∧
          carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
            carterWegmanHash U r seed ⟨kv.1, hki⟩).card +
        ∑ p ∈ (Finset.univ.filter fun p : Fin items.size => i + 1 ≤ p.val),
          (Finset.univ.filter fun q : Fin items.size =>
            (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 ∧
            carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
              carterWegmanHash U r seed ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card := by
      have hset : (Finset.univ.filter fun p : Fin items.size => i ≤ p.val) =
          insert ⟨i, hi_lt⟩ (Finset.univ.filter fun p : Fin items.size => i + 1 ≤ p.val) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hset, Finset.sum_insert (by simp)]
    refine ⟨r1, r2, r3, r4, ?_⟩
    dsimp only [buckets', ch', slot, kv] at hc_ins hfilt_le r5 hsum_split ⊢
    rw [hsum_split]
    omega

/-- Deterministic correctness and per-seed collision cost bound for `groupByHash`. -/
theorem groupByHash_spec {β : Type} (U m : ℕ) (seed : carterWegmanSeed U (max m 1 - 1))
    (items : Array (ℕ × β)) (hsz : items.size = m)
    (hlt : ∀ j (hj : j < items.size), (items[j]'hj).1 < U) :
    let res := groupByHash U m seed items
    (res.val.toList.map Prod.fst).Nodup ∧
    res.val.size ≤ m ∧
    (∀ b ∈ res.val.toList, b.2 ≠ [] ∧ b.1 < U) ∧
    (res.val.toList.flatMap fun b => b.2.map fun x => (b.1, x)).Perm items.toList ∧
    res.cost ≤ 9 * m + 7 +
      ∑ p : Fin items.size,
        (Finset.univ.filter fun q : Fin items.size =>
          (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 ∧
          carterWegmanHash U (max m 1 - 1) seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
            carterWegmanHash U (max m 1 - 1) seed
              ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card := by
  unfold groupByHash
  simp only [CostM.val_replicate, CostM.cost_replicate, CostM.val_bind, CostM.val_charge,
    CostM.cost_bind, CostM.cost_charge]
  have hr1 : (max m 1 - 1) + 1 = max m 1 := by omega
  have hrep_flat : ∀ k : ℕ, (List.replicate k ([] : List (ℕ × List β))).flatten = [] := fun k => by
    induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
  obtain ⟨hb_sz, hb_nd, hb_slot, hb_perm, hb_cost⟩ :=
    groupByHashLoop_spec U (max m 1 - 1) seed items hlt 0 (Array.replicate (max m 1) [])
      (Nat.zero_le _) (by simp [hr1]) (fun s hs => by simp) (fun s hs b hb => by simp at hb)
      (fun s hs b hb => by simp at hb) (by simp [hrep_flat])
  set buckets :=
    (groupByHashLoop U (max m 1 - 1) seed items 0 (Array.replicate (max m 1) [])).val
  obtain ⟨hf_list, hf_cost⟩ := flattenBucketsLoop_spec buckets 0 #[] (Nat.zero_le _)
  simp only [List.nil_append, List.drop_zero, Nat.sub_zero] at hf_list hf_cost
  have hflat_len : buckets.toList.flatten.length ≤ m := by
    have h1 : buckets.toList.flatten.length ≤
        (buckets.toList.flatten.flatMap fun b => b.2.map fun x => (b.1, x)).length := by
      have hne_all : ∀ b ∈ buckets.toList.flatten, b.2 ≠ [] := by
        intro b hb
        obtain ⟨ch, hch, hbc⟩ := List.mem_flatten.mp hb
        obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hch
        rw [Array.getElem_toList] at hbc
        exact (hb_slot s (by simpa using hs) b hbc).1
      generalize buckets.toList.flatten = L at hne_all ⊢
      induction L with
      | nil => simp
      | cons b rest ih =>
        simp only [List.length_cons, List.flatMap_cons, List.length_append, List.length_map]
        have hpos : 1 ≤ b.2.length := List.length_pos_of_ne_nil (hne_all b List.mem_cons_self)
        have hih := ih (fun x hx => hne_all x (List.mem_cons_of_mem _ hx))
        omega
    have h2 : (buckets.toList.flatten.flatMap fun b => b.2.map fun x => (b.1, x)).length = m := by
      rw [hb_perm.length_eq, Array.length_toList, hsz]
    omega
  have hnodup_flat : (buckets.toList.flatten.map Prod.fst).Nodup := by
    rw [List.map_flatten, List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hl
      obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hch
      rw [Array.getElem_toList]
      exact hb_nd s (by simpa using hs)
    · rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro s₁ s₂ h₁ h₂ hlt_s k hk1 hk2
      obtain ⟨b₁, hb₁, rfl⟩ := List.mem_map.mp hk1
      obtain ⟨b₂, hb₂, hbk⟩ := List.mem_map.mp hk2
      rw [Array.getElem_toList] at hb₁ hb₂
      obtain ⟨_, hu₁, hh₁⟩ := hb_slot s₁ (by simpa using h₁) b₁ hb₁
      obtain ⟨_, hu₂, hh₂⟩ := hb_slot s₂ (by simpa using h₂) b₂ hb₂
      have hfin : (⟨b₁.1, hu₁⟩ : Fin U) = ⟨b₂.1, hu₂⟩ := Fin.ext hbk.symm
      rw [hfin, hh₂] at hh₁
      omega
  have hall_mem : ∀ b ∈ buckets.toList.flatten, b.2 ≠ [] ∧ b.1 < U := by
    intro b hb
    obtain ⟨ch, hch, hbc⟩ := List.mem_flatten.mp hb
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hch
    rw [Array.getElem_toList] at hbc
    obtain ⟨hne, hu, _⟩ := hb_slot s (by simpa using hs) b hbc
    exact ⟨hne, hu⟩
  have hfilt_univ : (Finset.univ.filter fun p : Fin items.size => 0 ≤ p.val) = Finset.univ := by
    ext p; simp
  rw [hfilt_univ] at hb_cost
  simp only [Nat.sub_zero] at hb_cost
  have hmax : max m 1 ≤ m + 1 := by omega
  have hbsz : buckets.size = max m 1 := by rw [hb_sz, hr1]
  have hcost_tot : (max m 1 + 1) +
      ((groupByHashLoop U (max m 1 - 1) seed items 0
          (Array.replicate (max m 1) [])).cost +
        ((flattenBucketsLoop buckets 0 #[]).cost + 1)) ≤
      9 * m + 7 +
      ∑ p : Fin items.size,
        (Finset.univ.filter fun q : Fin items.size =>
          (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 ∧
          carterWegmanHash U (max m 1 - 1) seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
            carterWegmanHash U (max m 1 - 1) seed
              ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card := by
    have := Nat.add_le_add hb_cost hf_cost
    omega
  dsimp only [buckets] at hf_list hflat_len hnodup_flat hall_mem hb_perm hcost_tot
  exact ⟨by rw [hf_list]; exact hnodup_flat,
    by rw [← Array.length_toList, hf_list]; exact hflat_len,
    by rw [hf_list]; exact hall_mem,
    by rw [hf_list]; exact hb_perm, hcost_tot⟩

/-- Exact `ℕ` expected step cost of `groupByHash` over uniform Carter–Wegman seeds:
`E_seed[cost] ≤ 10 * m + 7` (`O(m)`). -/
theorem groupByHash_expected_cost {β : Type} (U m : ℕ) (items : Array (ℕ × β))
    (hsz : items.size = m) (hlt : ∀ j (hj : j < items.size), (items[j]'hj).1 < U) :
    (∑ seed : carterWegmanSeed U (max m 1 - 1), (groupByHash U m seed items).cost) ≤
      (10 * m + 7) * Fintype.card (carterWegmanSeed U (max m 1 - 1)) := by
  set r := max m 1 - 1
  set S := carterWegmanSeed U r
  have hr1 : r + 1 = max m 1 := by omega
  have hper : ∀ seed : S, (groupByHash U m seed items).cost ≤
      9 * m + 7 + ∑ p : Fin items.size,
        (Finset.univ.filter fun q : Fin items.size =>
          (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 ∧
          carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
            carterWegmanHash U r seed ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card :=
    fun seed => (groupByHash_spec U m seed items hsz hlt).2.2.2.2
  have hsum_le : (∑ seed : S, (groupByHash U m seed items).cost) ≤
      (9 * m + 7) * Fintype.card S +
      ∑ p : Fin items.size, ∑ q : Fin items.size,
        (if (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 then
          (Finset.univ.filter fun seed : S =>
            carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
              carterWegmanHash U r seed ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card
        else 0) := by
    calc ∑ seed : S, (groupByHash U m seed items).cost
        ≤ ∑ seed : S, (9 * m + 7 + ∑ p : Fin items.size,
            (Finset.univ.filter fun q : Fin items.size =>
              (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 ∧
              carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
                carterWegmanHash U r seed ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card) :=
          Finset.sum_le_sum fun seed _ => hper seed
      _ = (9 * m + 7) * Fintype.card S +
          ∑ seed : S, ∑ p : Fin items.size, ∑ q : Fin items.size,
            (if (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 ∧
                carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
                  carterWegmanHash U r seed ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩
              then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
          congr 1; refine Finset.sum_congr rfl fun seed _ => Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
      _ = (9 * m + 7) * Fintype.card S +
          ∑ p : Fin items.size, ∑ q : Fin items.size,
            (if (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 then
              (Finset.univ.filter fun seed : S =>
                carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
                  carterWegmanHash U r seed ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card
            else 0) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs with hne
          · rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun seed _ => by simp [hne]
          · simp [hne]
  have hcol_le : (r + 1) * (∑ p : Fin items.size, ∑ q : Fin items.size,
        (if (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 then
          (Finset.univ.filter fun seed : S =>
            carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
              carterWegmanHash U r seed ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card
        else 0)) ≤ m * m * Fintype.card S := by
    rw [Finset.mul_sum]
    calc ∑ p : Fin items.size, (r + 1) * ∑ q : Fin items.size,
          (if (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 then
            (Finset.univ.filter fun seed : S =>
              carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
                carterWegmanHash U r seed ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card
          else 0)
        ≤ ∑ _p : Fin items.size, ∑ _q : Fin items.size, Fintype.card S := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun q _ => ?_
          split_ifs with hne
          · exact carterWegman_collision_card_le U r (fun h => hne (congrArg Fin.val h))
          · simp
      _ = m * m * Fintype.card S := by
          simp [Finset.sum_const, Fintype.card_fin, hsz, smul_eq_mul, Nat.mul_assoc]
  have hcol_bound : (∑ p : Fin items.size, ∑ q : Fin items.size,
        (if (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 then
          (Finset.univ.filter fun seed : S =>
            carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
              carterWegmanHash U r seed ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card
        else 0)) ≤ m * Fintype.card S := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : items.size = 0 := hsz
      have hsum0 : ∑ p : Fin items.size, ∑ q : Fin items.size,
          (if (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 then
            (Finset.univ.filter fun seed : S =>
              carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
                carterWegmanHash U r seed ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card
          else 0) = 0 := Finset.sum_eq_zero fun p _ => absurd p.isLt (by omega)
      omega
    · have hm_eq : r + 1 = m := by omega
      have hcol_m : m * (∑ p : Fin items.size, ∑ q : Fin items.size,
            (if (items[q.val]'q.isLt).1 ≠ (items[p.val]'p.isLt).1 then
              (Finset.univ.filter fun seed : S =>
                carterWegmanHash U r seed ⟨(items[q.val]'q.isLt).1, hlt q.val q.isLt⟩ =
                  carterWegmanHash U r seed ⟨(items[p.val]'p.isLt).1, hlt p.val p.isLt⟩).card
            else 0)) ≤ m * (m * Fintype.card S) := by
        calc m * _ = (r + 1) * _ := by congr 1; exact hm_eq.symm
          _ ≤ m * m * Fintype.card S := hcol_le
          _ = m * (m * Fintype.card S) := Nat.mul_assoc _ _ _
      exact Nat.le_of_mul_le_mul_left hcol_m hm
  have htot := Nat.add_le_add_left hcol_bound ((9 * m + 7) * Fintype.card S)
  calc ∑ seed : S, (groupByHash U m seed items).cost
      ≤ (9 * m + 7) * Fintype.card S + m * Fintype.card S := le_trans hsum_le htot
    _ = (10 * m + 7) * Fintype.card S := by ring

/-! ## Regime 1: Small-Bit Deterministic Radix Sort (`b ≤ sortLog m * sortLogLog m`) -/

/-- `⌈log₂(max m 2)⌉ + 1` helper for bit-width thresholds. -/
@[expose] def sortLog (m : ℕ) : ℕ := Nat.log 2 (max m 2) + 1

theorem sortLog_eq_log_add_one (m : ℕ) : sortLog m = Nat.log 2 (max m 2) + 1 := rfl

/-- `⌈log₂(sortLog m)⌉ + 1` helper for `O(log log m)` bounds. -/
@[expose] def sortLogLog (m : ℕ) : ℕ := Nat.log 2 (sortLog m) + 1

theorem sortLogLog_eq_log_add_one (m : ℕ) : sortLogLog m = Nat.log 2 (sortLog m) + 1 := rfl

theorem one_le_sortLog (m : ℕ) : 2 ≤ sortLog m := by
  unfold sortLog
  have h1 : 1 ≤ Nat.log 2 (max m 2) := Nat.le_log_of_pow_le (by omega) (by omega)
  omega

theorem one_le_sortLogLog (m : ℕ) : 2 ≤ sortLogLog m := by
  unfold sortLogLog
  have h2 := one_le_sortLog m
  have h1 : 1 ≤ Nat.log 2 (sortLog m) := Nat.le_log_of_pow_le (by omega) (by omega)
  omega

/-- Key exponent bound: `2 ^ (sortLog m * sortLogLog m) ≤ (max m 2) ^ (2 * sortLogLog m)`. -/
theorem two_pow_sortLog_mul_le (m : ℕ) :
    2 ^ (sortLog m * sortLogLog m) ≤ (max m 2) ^ (2 * sortLogLog m) := by
  have hlog : 1 ≤ Nat.log 2 (max m 2) := Nat.le_log_of_pow_le (by omega) (by omega)
  have hpow : 2 ^ Nat.log 2 (max m 2) ≤ max m 2 := Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 ^ sortLog m ≤ (max m 2) ^ 2 := by
    calc 2 ^ sortLog m
        ≤ 2 ^ (2 * Nat.log 2 (max m 2)) :=
          Nat.pow_le_pow_right (by omega) (by unfold sortLog; omega)
      _ = (2 ^ Nat.log 2 (max m 2)) ^ 2 := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ (max m 2) ^ 2 := Nat.pow_le_pow_left hpow 2
  calc 2 ^ (sortLog m * sortLogLog m)
      = (2 ^ sortLog m) ^ sortLogLog m := Nat.pow_mul 2 _ _
    _ ≤ ((max m 2) ^ 2) ^ sortLogLog m := Nat.pow_le_pow_left h2 _
    _ = (max m 2) ^ (2 * sortLogLog m) := (Nat.pow_mul _ 2 _).symm

/-- Deterministic `O(m * log log m)` radix sort for `m` items with keys
`< 2 ^ (sortLog m * sortLogLog m)`. -/
def radixSortBits {β : Type} [Inhabited β] (items : Array (ℕ × β)) : CostM (Array (ℕ × β)) :=
  radixSortByKey items Prod.fst (max items.size 2) (2 * sortLogLog items.size)

theorem radixSortBits_spec {β : Type} [Inhabited β] (items : Array (ℕ × β))
    (hbound : ∀ i (hi : i < items.size),
      (items[i]'hi).1 < 2 ^ (sortLog items.size * sortLogLog items.size)) :
    let res := radixSortBits items
    res.val.size = items.size ∧
    res.cost ≤ 28 * sortLogLog items.size * items.size + 32 * sortLogLog items.size + 4 ∧
    res.val.toList.Perm items.toList ∧
    res.val.toList.Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold radixSortBits
  have hb : ∀ i (hi : i < items.size),
      (items[i]'hi).1 < (max items.size 2) ^ (2 * sortLogLog items.size) := fun i hi =>
    lt_of_lt_of_le (hbound i hi) (two_pow_sortLog_mul_le items.size)
  obtain ⟨hsz, hcost, hperm, hpw⟩ :=
    radixSortByKey_spec items Prod.fst (max items.size 2) (2 * sortLogLog items.size)
      (by omega) hb
  refine ⟨hsz, ?_, hperm, hpw⟩
  have h1 : 10 * items.size + 4 * max items.size 2 + 8 ≤ 14 * items.size + 16 := by omega
  have h2 := Nat.mul_le_mul_left (2 * sortLogLog items.size) h1
  have h3 : 2 * sortLogLog items.size * (14 * items.size + 16) =
      28 * sortLogLog items.size * items.size + 32 * sortLogLog items.size := by ring
  omega


end Papers.arxiv_2508_05124
