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

public import Papers.arxiv_2508_05124.IntegerSort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Kirkpatrick–Reisch Range-Halving Integer Sort (Medium Word Regime)

Reduces medium `b`-bit integer sorting (`b ≤ 128 * (sortLog m)^2 * (sortLogLog m)^2`) to small-bit
radix sort (`radixSortBits`) in `2 * sortLogLog m + 8` hash-chaining range-halving rounds:

* `krSort`: total step-counted algorithm parameterized by a tuple of Carter–Wegman seeds.
* `krSort_correct`: 100% deterministic permutation and sortedness for EVERY seed tuple.
* `krSort_expected_cost`: exact `ℕ` finite-sum expected step cost `O(m * log log m)`.
* `krMediumRounds_covers`: proves `2 * sortLogLog m + 8` rounds cover the entire medium regime.
-/

public section

namespace Papers.arxiv_2508_05124

/-! ## Regime 2: Kirkpatrick–Reisch Hash-Chaining Range Halving -/

private def splitHiLoLoop {β : Type} (h : ℕ) (items : Array (ℕ × β)) (i : ℕ)
    (acc : Array (ℕ × (ℕ × ℕ))) : CostM (Array (ℕ × (ℕ × ℕ))) :=
  if hi : i < items.size then
    let k := (items[i]'hi).1
    let d := 2 ^ h
    (splitHiLoLoop h items (i + 1) (acc.push (k / d, (k % d, i)))).bind fun out =>
      CostM.charge 3 out
  else
    CostM.charge 1 acc
termination_by items.size - i

private theorem splitHiLoLoop_spec {β : Type} (h : ℕ) (items : Array (ℕ × β)) :
    ∀ i acc (hi : i ≤ items.size) (hsz : acc.size = i),
      (∀ j (hj : j < i), acc[j]'(by omega) =
        ((items[j]'(by omega)).1 / 2 ^ h, ((items[j]'(by omega)).1 % 2 ^ h, j))) →
      let res := splitHiLoLoop h items i acc
      ∃ hres_sz : res.val.size = items.size,
        res.cost ≤ 3 * (items.size - i) + 1 ∧
        ∀ j (hj : j < items.size), res.val[j]'(hres_sz.symm ▸ hj) =
          ((items[j]'hj).1 / 2 ^ h, ((items[j]'hj).1 % 2 ^ h, j)) := by
  intro i
  induction hrem : items.size - i generalizing i with
  | zero =>
    intro acc hi hsz hacc
    have hieq : i = items.size := by omega
    subst hieq
    unfold splitHiLoLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, fun j hj => hacc j hj⟩
  | succ rem ih =>
    intro acc hi hsz hacc
    have hi_lt : i < items.size := by omega
    unfold splitHiLoLoop
    simp only [hi_lt, ↓reduceDIte, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
      CostM.cost_charge]
    obtain ⟨r1, r2, r3⟩ := ih (i + 1) (by omega)
      (acc.push ((items[i]'hi_lt).1 / 2 ^ h, ((items[i]'hi_lt).1 % 2 ^ h, i))) (by omega)
      (by simp [hsz]) (fun j hj => by
        by_cases hji : j = i
        · subst hji
          have heq : (acc.push ((items[j]'hi_lt).1 / 2 ^ h,
              ((items[j]'hi_lt).1 % 2 ^ h, j)))[j]'(by simp [hsz]) =
            (acc.push ((items[j]'hi_lt).1 / 2 ^ h,
              ((items[j]'hi_lt).1 % 2 ^ h, j)))[acc.size]'(by simp) := by congr 1; exact hsz.symm
          rw [heq, Array.getElem_push_eq]
        · rw [Array.getElem_push_lt (by omega)]; exact hacc j (by omega))
    exact ⟨r1, by omega, r3⟩

private def pushTailLoop (bid : ℕ) : List (ℕ × ℕ) → Array (ℕ × Sum ℕ (ℕ × ℕ)) →
    CostM (Array (ℕ × Sum ℕ (ℕ × ℕ)))
  | [], acc => CostM.charge 1 acc
  | (lo, idx) :: rest, acc =>
    (pushTailLoop bid rest (acc.push (lo, Sum.inr (bid, idx)))).bind fun out => CostM.charge 2 out

private theorem pushTailLoop_spec (bid : ℕ) :
    ∀ l acc,
      let res := pushTailLoop bid l acc
      res.val.toList = acc.toList ++ l.map (fun p => (p.1, Sum.inr (bid, p.2))) ∧
      res.cost ≤ 2 * l.length + 1 := by
  intro l
  induction l with
  | nil =>
    intro acc
    simp [pushTailLoop]
  | cons p rest ih =>
    rcases p with ⟨lo, idx⟩
    intro acc
    unfold pushTailLoop
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    obtain ⟨hl, hc⟩ := ih (acc.push (lo, Sum.inr (bid, idx)))
    refine ⟨?_, by simp; omega⟩
    rw [hl, Array.toList_push]; simp [List.append_assoc]

private def buildCombinedLoop (buckets : Array (ℕ × List (ℕ × ℕ))) (bid : ℕ)
    (reps : Array (ℕ × ℕ)) (comb : Array (ℕ × Sum ℕ (ℕ × ℕ))) :
    CostM (Array (ℕ × ℕ) × Array (ℕ × Sum ℕ (ℕ × ℕ))) :=
  if h : bid < buckets.size then
    let b := buckets[bid]'h
    match b.2 with
    | [] =>
      (buildCombinedLoop buckets (bid + 1) (reps.push (0, 0))
        (comb.push (b.1, Sum.inl bid))).bind fun out => CostM.charge 3 out
    | rep :: tl =>
      (pushTailLoop bid tl (comb.push (b.1, Sum.inl bid))).bind fun comb' =>
        (buildCombinedLoop buckets (bid + 1) (reps.push rep) comb').bind fun out =>
          CostM.charge 3 out
  else
    CostM.charge 1 (reps, comb)
termination_by buckets.size - bid

private def splitSortedCombLoop (sortedComb : Array (ℕ × Sum ℕ (ℕ × ℕ))) (i : ℕ)
    (sortedBids : Array ℕ) (tails : Array (Array (ℕ × ℕ))) :
    CostM (Array ℕ × Array (Array (ℕ × ℕ))) :=
  if h : i < sortedComb.size then
    match sortedComb[i]'h with
    | (_, Sum.inl bid) =>
      (splitSortedCombLoop sortedComb (i + 1) (sortedBids.push bid) tails).bind fun out =>
        CostM.charge 3 out
    | (lo, Sum.inr (bid, idx)) =>
      let arr := tails.getD bid #[]
      (splitSortedCombLoop sortedComb (i + 1) sortedBids
        (tails.setIfInBounds bid (arr.push (lo, idx)))).bind fun out => CostM.charge 4 out
  else
    CostM.charge 1 (sortedBids, tails)
termination_by sortedComb.size - i

private def insertSortedLo (rep : ℕ × ℕ) : List (ℕ × ℕ) → CostM (List (ℕ × ℕ))
  | [] => CostM.charge 1 [rep]
  | p :: rest =>
    if rep.1 ≤ p.1 then
      CostM.charge 1 (rep :: p :: rest)
    else
      (insertSortedLo rep rest).bind fun rest' => CostM.charge 1 (p :: rest')

private theorem insertSortedLo_spec (rep : ℕ × ℕ) :
    ∀ l : List (ℕ × ℕ), l.Pairwise (fun a b => a.1 ≤ b.1) →
      let res := insertSortedLo rep l
      res.val.Perm (rep :: l) ∧
      res.val.Pairwise (fun a b => a.1 ≤ b.1) ∧
      res.cost ≤ l.length + 1 := by
  intro l
  induction l with
  | nil =>
    intro _
    simp [insertSortedLo]
  | cons p rest ih =>
    intro hpw
    unfold insertSortedLo
    by_cases hle : rep.1 ≤ p.1
    · simp only [hle, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
      refine ⟨List.Perm.refl _, ?_, by omega⟩
      rw [List.pairwise_cons] at hpw ⊢
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨hpw.1, hpw.2⟩⟩
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact hle
      · exact le_trans hle (hpw.1 x hrest)
    · simp only [hle, ↓reduceIte, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
        CostM.cost_charge]
      rw [List.pairwise_cons] at hpw
      obtain ⟨hperm, hpw', hcost⟩ := ih hpw.2
      refine ⟨(List.Perm.cons p hperm).trans (List.Perm.swap _ _ _), ?_, by simp; omega⟩
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, hpw'⟩
      rcases List.mem_cons.mp (hperm.subset hx) with rfl | hrest
      · omega
      · exact hpw.1 x hrest

private def emitBucketList {β : Type} (items : Array (ℕ × β)) (d : ℕ × β) :
    List (ℕ × ℕ) → Array (ℕ × β) → CostM (Array (ℕ × β))
  | [], acc => CostM.charge 1 acc
  | (_, idx) :: rest, acc =>
    (emitBucketList items d rest (acc.push (items.getD idx d))).bind fun out => CostM.charge 2 out

private theorem emitBucketList_spec {β : Type} (items : Array (ℕ × β)) (d : ℕ × β) :
    ∀ l acc,
      let res := emitBucketList items d l acc
      res.val.toList = acc.toList ++ l.map (fun p => items.getD p.2 d) ∧
      res.cost ≤ 2 * l.length + 1 := by
  intro l
  induction l with
  | nil => intro acc; simp [emitBucketList]
  | cons p rest ih =>
    rcases p with ⟨lo, idx⟩
    intro acc
    unfold emitBucketList
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    obtain ⟨hl, hc⟩ := ih (acc.push (items.getD idx d))
    refine ⟨?_, by simp only [List.length_cons]; omega⟩
    rw [hl, Array.toList_push]; simp [List.append_assoc]

private def stitchBucketsLoop {β : Type} (items : Array (ℕ × β)) (d : ℕ × β)
    (sortedBids : Array ℕ) (reps : Array (ℕ × ℕ)) (tails : Array (Array (ℕ × ℕ)))
    (t : ℕ) (acc : Array (ℕ × β)) : CostM (Array (ℕ × β)) :=
  if h : t < sortedBids.size then
    let bid := sortedBids[t]'h
    let rep := reps.getD bid (0, 0)
    let tl := (tails.getD bid #[]).toList
    (insertSortedLo rep tl).bind fun full =>
      (emitBucketList items d full acc).bind fun acc' =>
        (stitchBucketsLoop items d sortedBids reps tails (t + 1) acc').bind fun out =>
          CostM.charge 3 out
  else
    CostM.charge 1 acc
termination_by sortedBids.size - t

/-- Finite product seed space for `rounds` iterations of Kirkpatrick–Reisch hash-chaining range
halving on `m` items of `b` bits. -/
@[expose] def SeedKR (m : ℕ) : (b rounds : ℕ) → Type
  | _, 0 => PUnit
  | b, r + 1 =>
    if b ≤ sortLog m * sortLogLog m then PUnit
    else carterWegmanSeed (2 ^ ((b + 1) / 2)) (max m 1 - 1) × SeedKR m ((b + 1) / 2) r

/-- `Fintype` instance on `SeedKR m b rounds`. -/
@[instance_reducible] def fintypeSeedKR (m : ℕ) : (b rounds : ℕ) → Fintype (SeedKR m b rounds)
  | _, 0 => inferInstanceAs (Fintype PUnit)
  | b, r + 1 => by
    unfold SeedKR
    split_ifs
    · exact inferInstanceAs (Fintype PUnit)
    · have := fintypeSeedKR m ((b + 1) / 2) r
      exact inferInstanceAs (Fintype (carterWegmanSeed _ _ × SeedKR m ((b + 1) / 2) r))

attribute [local instance] fintypeSeedKR

/-- Every `SeedKR m b rounds` is nonempty. -/
theorem nonempty_seedKR (m : ℕ) : ∀ b rounds, Nonempty (SeedKR m b rounds)
  | _, 0 => ⟨PUnit.unit⟩
  | b, r + 1 => by
    unfold SeedKR
    split_ifs
    · exact ⟨PUnit.unit⟩
    · have : Nonempty (carterWegmanSeed (2 ^ ((b + 1) / 2)) (max m 1 - 1)) :=
        Fintype.card_pos_iff.mp (carterWegmanSeed_card_pos _ _)
      have := nonempty_seedKR m ((b + 1) / 2) r
      exact inferInstance

/-- **Kirkpatrick–Reisch Hash-Chaining Range-Halving Sort**: halves key bit-width `b ↦ ⌈b / 2⌉`
for `rounds` iterations down to `sortLog m * sortLogLog m`, then finishes with `radixSortBits`.
Deterministically exact for every seed tuple, with `O((rounds + log log m) * m)` expected step
cost and `O(m)` space. -/
def krSort {β : Type} [Inhabited β] (m : ℕ) : (b rounds : ℕ) → SeedKR m b rounds → Array (ℕ × β) →
    CostM (Array (ℕ × β))
  | _, 0, _, items => radixSortBits items
  | b, r + 1, seed, items =>
    if hb : b ≤ sortLog m * sortLogLog m then
      radixSortBits items
    else
      if h0 : items.size = 0 then
        CostM.charge 1 items
      else
        let d := items[0]'(Nat.pos_of_ne_zero h0)
        let h := (b + 1) / 2
        let seeds : carterWegmanSeed (2 ^ h) (max m 1 - 1) × SeedKR m h r :=
          cast (by conv_lhs => unfold SeedKR; simp only [hb, ↓reduceIte]) seed
        (splitHiLoLoop h items 0 #[]).bind fun his =>
          (groupByHash (2 ^ h) m seeds.1 his).bind fun buckets =>
            (buildCombinedLoop buckets 0 #[] #[]).bind fun (reps, comb) =>
              (krSort m h r seeds.2 comb).bind fun sortedComb =>
                (CostM.replicate buckets.size (#[] : Array (ℕ × ℕ))).bind fun initTails =>
                  (splitSortedCombLoop sortedComb 0 #[] initTails).bind fun (sortedBids, tails) =>
                    (stitchBucketsLoop items d sortedBids reps tails 0 #[]).bind fun out =>
                      CostM.charge 2 out

/-! ### Correctness and Expected-Cost Proofs for `krSort` -/

private theorem buildCombinedLoop_spec (buckets : Array (ℕ × List (ℕ × ℕ)))
    (hne : ∀ b ∈ buckets.toList, b.2 ≠ []) :
    ∀ bid reps comb (hbid : bid ≤ buckets.size) (hsz : reps.size = bid),
      (∀ t (ht : t < bid), (buckets[t]'(by omega)).2.head? = some (reps[t]'(by omega))) →
      let res := buildCombinedLoop buckets bid reps comb
      ∃ hreps_sz : res.val.1.size = buckets.size,
        (∀ t (ht : t < buckets.size),
          (buckets[t]'ht).2 = (res.val.1[t]'(hreps_sz.symm ▸ ht)) :: (buckets[t]'ht).2.tail) ∧
        res.val.2.toList = comb.toList ++
          ((List.range (buckets.size - bid)).flatMap fun d =>
            let t := bid + d
            let b := buckets.getD t (0, [])
            (b.1, Sum.inl t) :: b.2.tail.map fun p => (p.1, Sum.inr (t, p.2))) ∧
        res.cost ≤ 2 * ((buckets.toList.drop bid).flatMap fun b => b.2.tail).length +
          4 * (buckets.size - bid) + 1 := by
  intro bid
  induction hrem : buckets.size - bid generalizing bid with
  | zero =>
    intro reps comb hbid hsz hreps
    have hbeq : bid = buckets.size := by omega
    subst hbeq
    unfold buildCombinedLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      List.range_zero, List.flatMap_nil, List.append_nil]
    refine ⟨hsz, fun t ht => ?_, trivial, by omega⟩
    have hhd := hreps t ht
    cases htl : (buckets[t]'ht).2 with
    | nil =>
      exact absurd htl (hne _ (by rw [← Array.getElem_toList]; exact List.getElem_mem _))
    | cons x xs =>
      rw [htl, List.head?_cons, Option.some.injEq] at hhd
      simp [hhd]
  | succ rem ih =>
    intro reps comb hbid hsz hreps
    have hlt : bid < buckets.size := by omega
    have hne_b : (buckets[bid]'hlt).2 ≠ [] :=
      hne _ (by rw [← Array.getElem_toList]; exact List.getElem_mem _)
    obtain ⟨rep, tl, hcons⟩ := List.exists_cons_of_ne_nil hne_b
    have hstep : buildCombinedLoop buckets bid reps comb =
        (pushTailLoop bid tl (comb.push ((buckets[bid]'hlt).1, Sum.inl bid))).bind fun comb' =>
          (buildCombinedLoop buckets (bid + 1) (reps.push rep) comb').bind fun out =>
            CostM.charge 3 out := by
      conv_lhs => unfold buildCombinedLoop
      split_ifs
      dsimp only
      rw [hcons]
    suffices ∀ x, x = buildCombinedLoop buckets bid reps comb →
        ∃ hreps_sz : x.val.1.size = buckets.size,
          (∀ t (ht : t < buckets.size),
            (buckets[t]'ht).2 = (x.val.1[t]'(hreps_sz.symm ▸ ht)) :: (buckets[t]'ht).2.tail) ∧
          x.val.2.toList = comb.toList ++
            ((List.range (rem + 1)).flatMap fun d =>
              let t := bid + d
              let b := buckets.getD t (0, [])
              (b.1, Sum.inl t) :: b.2.tail.map fun p => (p.1, Sum.inr (t, p.2))) ∧
          x.cost ≤ 2 * ((buckets.toList.drop bid).flatMap fun b => b.2.tail).length +
            4 * (rem + 1) + 1 by
      exact this _ rfl
    intro x hx
    rw [hstep] at hx; subst hx
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    obtain ⟨hp_list, hp_cost⟩ :=
      pushTailLoop_spec bid tl (comb.push ((buckets[bid]'hlt).1, Sum.inl bid))
    obtain ⟨r1, r2, r3, r4⟩ := ih (bid + 1) (by omega) (reps.push rep)
      (pushTailLoop bid tl (comb.push ((buckets[bid]'hlt).1, Sum.inl bid))).val
      (by omega) (by simp [hsz]) (fun t ht => by
        by_cases htb : t = bid
        · subst htb
          have heq : (reps.push rep)[t]'(by simp [hsz]) =
              (reps.push rep)[reps.size]'(by simp) := by congr 1; exact hsz.symm
          rw [heq, Array.getElem_push_eq, hcons]; rfl
        · rw [Array.getElem_push_lt (by omega)]; exact hreps t (by omega))
    have hdrop : buckets.toList.drop bid = buckets[bid]'hlt :: buckets.toList.drop (bid + 1) := by
      rw [← Array.getElem_toList, List.drop_eq_getElem_cons (by simpa using hlt)]
    have hrange : List.range (rem + 1) =
        0 :: (List.range (buckets.size - (bid + 1))).map (· + 1) := by
      have heq : rem + 1 = (buckets.size - (bid + 1)) + 1 := by omega
      rw [heq, List.range_succ_eq_map]
    refine ⟨r1, r2, ?_, ?_⟩
    · rw [r3, hp_list, Array.toList_push, hrange, List.flatMap_cons, List.flatMap_map]
      have hget : buckets.getD (bid + 0) (0, []) = buckets[bid]'hlt := by
        rw [Nat.add_zero, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt,
          Option.getD_some]
      rw [hget, hcons, List.tail_cons]
      simp only [List.append_assoc, List.cons_append, Nat.add_zero, List.nil_append]
      congr 1; congr 1; congr 1
      have hrem' : rem = buckets.size - (bid + 1) := by omega
      rw [hrem']
      refine List.flatMap_congr fun d _ => ?_
      have hadd : bid + (d + 1) = bid + 1 + d := by omega
      rw [hadd]
    · rw [hdrop, List.flatMap_cons, List.length_append, hcons, List.tail_cons]
      omega

private theorem splitSortedCombLoop_spec (sortedComb : Array (ℕ × Sum ℕ (ℕ × ℕ))) (g : ℕ)
    (hbid_lt : ∀ i (hi : i < sortedComb.size), match (sortedComb[i]'hi).2 with
      | Sum.inl b => b < g | Sum.inr (b, _) => b < g) :
    ∀ i (sortedBids : Array ℕ) (tails : Array (Array (ℕ × ℕ)))
      (_hi : i ≤ sortedComb.size) (hsz : tails.size = g),
      let res := splitSortedCombLoop sortedComb i sortedBids tails
      ∃ htails_sz : res.val.2.size = g,
        res.val.1.toList = sortedBids.toList ++
          (sortedComb.toList.drop i).filterMap (fun p => match p.2 with
            | Sum.inl b => some b | Sum.inr _ => none) ∧
        (∀ b (hb : b < g),
          (res.val.2[b]'(htails_sz.symm ▸ hb)).toList = (tails[b]'(by omega)).toList ++
            (sortedComb.toList.drop i).filterMap (fun p => match p.2 with
              | Sum.inl _ => none
              | Sum.inr (b', idx) => if b' = b then some (p.1, idx) else none)) ∧
        res.cost ≤ 4 * (sortedComb.size - i) + 1 := by
  intro i
  induction hrem : sortedComb.size - i generalizing i with
  | zero =>
    intro sortedBids tails hi hsz
    have hieq : i = sortedComb.size := by omega
    subst hieq
    dsimp only
    unfold splitSortedCombLoop
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      List.drop_eq_nil_of_le (by simp : sortedComb.toList.length ≤ sortedComb.size),
      List.filterMap_nil, List.append_nil]
    exact ⟨hsz, trivial, fun _ _ => trivial, by omega⟩
  | succ rem ih =>
    intro sortedBids tails hi hsz
    have hi_lt : i < sortedComb.size := by omega
    suffices ∀ x, x = splitSortedCombLoop sortedComb i sortedBids tails →
        ∃ htails_sz : x.val.2.size = g,
          x.val.1.toList = sortedBids.toList ++
            (sortedComb.toList.drop i).filterMap (fun p => match p.2 with
              | Sum.inl b => some b | Sum.inr _ => none) ∧
          (∀ b (hb : b < g),
            (x.val.2[b]'(htails_sz.symm ▸ hb)).toList = (tails[b]'(by omega)).toList ++
              (sortedComb.toList.drop i).filterMap (fun p => match p.2 with
                | Sum.inl _ => none
                | Sum.inr (b', idx) => if b' = b then some (p.1, idx) else none)) ∧
          x.cost ≤ 4 * (rem + 1) + 1 by
      exact this _ rfl
    intro x hx
    have hdrop : sortedComb.toList.drop i =
        sortedComb[i]'hi_lt :: sortedComb.toList.drop (i + 1) := by
      rw [← Array.getElem_toList, List.drop_eq_getElem_cons (by simpa using hi_lt)]
    rcases hcur : sortedComb[i]'hi_lt with ⟨k, v⟩
    cases v with
    | inl bid =>
      have hstep : splitSortedCombLoop sortedComb i sortedBids tails =
          (splitSortedCombLoop sortedComb (i + 1) (sortedBids.push bid) tails).bind fun out =>
            CostM.charge 3 out := by
        conv_lhs => unfold splitSortedCombLoop
        split_ifs
        dsimp only
        rw [hcur]
      rw [hstep] at hx; subst hx
      simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
      obtain ⟨r1, r2, r3, r4⟩ := ih (i + 1) (by omega) (sortedBids.push bid) tails (by omega) hsz
      refine ⟨r1, ?_, ?_, by omega⟩
      · rw [r2, Array.toList_push, hdrop, hcur, List.filterMap_cons_some (by rfl)]
        simp [List.append_assoc]
      · intro b hb
        rw [r3 b hb, hdrop, hcur, List.filterMap_cons_none (by rfl)]
    | inr p =>
      rcases p with ⟨bid, idx⟩
      have hstep : splitSortedCombLoop sortedComb i sortedBids tails =
          (splitSortedCombLoop sortedComb (i + 1) sortedBids
            (tails.setIfInBounds bid ((tails.getD bid #[]).push (k, idx)))).bind fun out =>
            CostM.charge 4 out := by
        conv_lhs => unfold splitSortedCombLoop
        split_ifs
        dsimp only
        rw [hcur]
      rw [hstep] at hx; subst hx
      simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
      have hblt : bid < g := by have := hbid_lt i hi_lt; rw [hcur] at this; exact this
      set arr := tails.getD bid #[]
      have harr_eq : arr = tails[bid]'(by omega) := by
        dsimp only [arr]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
      set tails' := tails.setIfInBounds bid (arr.push (k, idx))
      obtain ⟨r1, r2, r3, r4⟩ := ih (i + 1) (by omega) sortedBids tails' (by omega)
        (by simp [tails', hsz])
      refine ⟨r1, ?_, ?_, by omega⟩
      · rw [r2, hdrop, hcur, List.filterMap_cons_none (by rfl)]
      · intro b hb
        rw [r3 b hb, hdrop, hcur]
        dsimp only [tails']
        by_cases hbb : bid = b
        · subst hbb
          rw [Array.getElem_setIfInBounds_self, harr_eq, Array.toList_push]
          simp [List.append_assoc]
        · rw [Array.getElem_setIfInBounds_ne (by omega) hbb]
          simp [hbb]

private theorem stitchBucketsLoop_spec {β : Type} (items : Array (ℕ × β)) (d : ℕ × β)
    (sortedBids : Array ℕ) (reps : Array (ℕ × ℕ)) (tails : Array (Array (ℕ × ℕ)))
    (hsorted_tails : ∀ b, (tails.getD b #[]).toList.Pairwise (fun a c => a.1 ≤ c.1)) :
    ∀ t (acc : Array (ℕ × β)) (ht : t ≤ sortedBids.size),
      let res := stitchBucketsLoop items d sortedBids reps tails t acc
      ∃ chunks : List (List (ℕ × ℕ)),
        ∃ hlen : chunks.length = sortedBids.size - t,
          (∀ j (hj : j < sortedBids.size - t),
            let bid := sortedBids[t + j]'(by omega)
            (chunks[j]'(hlen.symm ▸ hj)).Perm
              (reps.getD bid (0, 0) :: (tails.getD bid #[]).toList) ∧
            (chunks[j]'(hlen.symm ▸ hj)).Pairwise (fun a c => a.1 ≤ c.1)) ∧
          res.val.toList = acc.toList ++ chunks.flatten.map (fun p => items.getD p.2 d) ∧
          res.cost ≤ 3 * (chunks.flatten.length) + 4 * (sortedBids.size - t) + 1 := by
  have hmain : ∀ k t (acc : Array (ℕ × β)) (ht : t ≤ sortedBids.size),
      sortedBids.size - t = k →
      let res := stitchBucketsLoop items d sortedBids reps tails t acc
      ∃ chunks : List (List (ℕ × ℕ)),
        ∃ hlen : chunks.length = sortedBids.size - t,
          (∀ j (hj : j < sortedBids.size - t),
            let bid := sortedBids[t + j]'(by omega)
            (chunks[j]'(hlen.symm ▸ hj)).Perm
              (reps.getD bid (0, 0) :: (tails.getD bid #[]).toList) ∧
            (chunks[j]'(hlen.symm ▸ hj)).Pairwise (fun a c => a.1 ≤ c.1)) ∧
          res.val.toList = acc.toList ++ chunks.flatten.map (fun p => items.getD p.2 d) ∧
          res.cost ≤ 3 * (chunks.flatten.length) + 4 * (sortedBids.size - t) + 1 := by
    intro k
    induction k with
    | zero =>
      intro t acc ht hrem
      have hteq : t = sortedBids.size := by omega
      subst hteq
      dsimp only
      unfold stitchBucketsLoop
      simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
      exact ⟨[], by simp, fun j hj => by simp at hj, by simp, by simp⟩
    | succ rem ih =>
      intro t acc ht hrem
      have ht_lt : t < sortedBids.size := by omega
      have hstep : stitchBucketsLoop items d sortedBids reps tails t acc =
          let bid := sortedBids[t]'ht_lt
          let rep := reps.getD bid (0, 0)
          let tl := (tails.getD bid #[]).toList
          (insertSortedLo rep tl).bind fun full =>
            (emitBucketList items d full acc).bind fun acc' =>
              (stitchBucketsLoop items d sortedBids reps tails (t + 1) acc').bind fun out =>
                CostM.charge 3 out := by
        conv_lhs => unfold stitchBucketsLoop
        split_ifs
        rfl
      dsimp only
      rw [hstep]
      simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
      set bid := sortedBids[t]'ht_lt
      set rep := reps.getD bid (0, 0)
      set tl := (tails.getD bid #[]).toList
      obtain ⟨hins_p, hins_pw, hins_c⟩ := insertSortedLo_spec rep tl (hsorted_tails bid)
      set full := (insertSortedLo rep tl).val
      obtain ⟨hem_l, hem_c⟩ := emitBucketList_spec items d full acc
      obtain ⟨chunks, hch_len, hch_spec, hres_l, hres_c⟩ :=
        ih (t + 1) (emitBucketList items d full acc).val (by omega) (by omega)
      refine ⟨full :: chunks, by simp [hch_len]; omega, fun j hj => ?_, ?_, ?_⟩
      · cases j with
        | zero => exact ⟨hins_p, hins_pw⟩
        | succ j' =>
          have hspec := hch_spec j' (by omega)
          have hidx : t + (j' + 1) = t + 1 + j' := by omega
          simpa [hidx] using hspec
      · rw [hres_l, hem_l, List.flatten_cons, List.map_append, List.append_assoc]
      · have hfl : full.length = tl.length + 1 := by simpa using hins_p.length_eq
        rw [List.flatten_cons, List.length_append]
        dsimp only [full, tl, rep, bid] at hfl hins_c hem_c hres_c ⊢
        omega
  exact fun t acc ht => hmain (sortedBids.size - t) t acc ht rfl

private theorem kr_half_bound {b r base : ℕ} (hb : b ≤ 2 ^ (r + 1) * base) :
    (b + 1) / 2 ≤ 2 ^ r * base := by
  have hpow : 2 ^ (r + 1) * base = 2 * (2 ^ r * base) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc]
  omega

private theorem kr_comb_bounds {β : Type} (h m : ℕ) (items : Array (ℕ × β))
    (his : Array (ℕ × ℕ × ℕ)) (buckets : Array (ℕ × List (ℕ × ℕ)))
    (comb : Array (ℕ × Sum ℕ (ℕ × ℕ))) (reps : Array (ℕ × ℕ))
    (hsz : items.size = m) (hhis_sz : his.size = items.size)
    (hhis_get : ∀ j (hj : j < items.size),
      his[j]'(hhis_sz.symm ▸ hj) = ((items[j]'hj).1 / 2 ^ h, ((items[j]'hj).1 % 2 ^ h, j)))
    (hb_mem : ∀ b ∈ buckets.toList, b.2 ≠ [] ∧ b.1 < 2 ^ h)
    (hb_perm : (buckets.toList.flatMap fun b => b.2.map fun x => (b.1, x)).Perm his.toList)
    (hreps_sz : reps.size = buckets.size)
    (hreps_eq : ∀ t (ht : t < buckets.size),
      (buckets[t]'ht).2 = reps[t]'(hreps_sz.symm ▸ ht) :: (buckets[t]'ht).2.tail)
    (hcomb_list : comb.toList = (List.range buckets.size).flatMap fun d =>
      let b := buckets.getD d (0, [])
      (b.1, Sum.inl d) :: b.2.tail.map fun p => (p.1, Sum.inr (d, p.2))) :
    (buckets.toList.flatMap fun b => b.2).length = m ∧
    comb.size = m ∧
    (∀ i (hi : i < comb.size), (comb[i]'hi).1 < 2 ^ h) := by
  have hflat : (buckets.toList.flatMap fun b => b.2).length = m := by
    have h1 : (buckets.toList.flatMap fun b => b.2.map fun x => (b.1, x)).length = m := by
      rw [hb_perm.length_eq, Array.length_toList, hhis_sz, hsz]
    have h2 : (buckets.toList.flatMap fun b => b.2.map fun x => (b.1, x)).length =
        (buckets.toList.flatMap fun b => b.2).length := by
      clear h1; induction buckets.toList with | nil => rfl | cons x xs ih => simp [ih]
    omega
  have hcomb_sz : comb.size = m := by
    rw [← Array.length_toList, hcomb_list]
    have hstep : ∀ k (hk : k ≤ buckets.size),
        ((List.range k).flatMap fun t =>
          let b := buckets.getD t (0, [])
          (b.1, Sum.inl t) :: b.2.tail.map fun p => (p.1, Sum.inr (t, p.2))).length =
        ((buckets.toList.take k).flatMap fun b => b.2).length := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k' ihk =>
        intro hk
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
          ihk (by omega), List.take_succ_eq_append_getElem (by simpa using hk),
          List.flatMap_append, List.flatMap_singleton, List.length_append]
        have hget : buckets.getD k' (0, []) = buckets[k']'hk := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
        rw [hget, Array.getElem_toList]
        conv_rhs => rw [hreps_eq k' hk]
        simp [List.length_cons]
    simpa [List.take_of_length_le, hflat] using hstep buckets.size le_rfl
  have hcomb_lt : ∀ i (hi : i < comb.size), (comb[i]'hi).1 < 2 ^ h := by
    intro i hi
    have hmem : comb[i]'hi ∈ comb.toList := by
      rw [← Array.getElem_toList]; exact List.getElem_mem _
    rw [hcomb_list, List.mem_flatMap] at hmem
    obtain ⟨t, ht_r, hmt⟩ := hmem
    have ht : t < buckets.size := List.mem_range.mp ht_r
    have hget : buckets.getD t (0, []) = buckets[t]'ht := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
    rw [hget] at hmt
    rcases List.mem_cons.mp hmt with heq | htl
    · rw [heq]; exact (hb_mem _ (by rw [← Array.getElem_toList]; exact List.getElem_mem _)).2
    · obtain ⟨p, hp, heq⟩ := List.mem_map.mp htl
      rw [← heq]
      have hp_mem : ((buckets[t]'ht).1, p) ∈
          buckets.toList.flatMap fun b => b.2.map fun x => (b.1, x) := by
        rw [List.mem_flatMap]
        exact ⟨buckets[t]'ht, by rw [← Array.getElem_toList]; exact List.getElem_mem _,
          List.mem_map.mpr ⟨p, List.mem_of_mem_tail hp, rfl⟩⟩
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (hb_perm.subset hp_mem)
      rw [Array.getElem_toList, hhis_get j (by simpa [hhis_sz] using hj)] at hj_eq
      have hlo : p.1 = (items[j]'(by simpa [hhis_sz] using hj)).1 % 2 ^ h :=
        (congrArg (Prod.fst ∘ Prod.snd) hj_eq).symm
      rw [hlo]; exact Nat.mod_lt _ (Nat.two_pow_pos h)
  exact ⟨hflat, hcomb_sz, hcomb_lt⟩

private theorem kr_tails_pairwise (g : ℕ) (sortedComb : Array (ℕ × Sum ℕ (ℕ × ℕ)))
    (tails : Array (Array (ℕ × ℕ))) (htails_sz : tails.size = g)
    (hsc_pw : sortedComb.toList.Pairwise (fun a c => a.1 ≤ c.1))
    (htails_list : ∀ b (hb : b < g), (tails[b]'(htails_sz.symm ▸ hb)).toList =
      sortedComb.toList.filterMap fun p => match p.2 with
        | Sum.inl _ => none
        | Sum.inr (b', idx) => if b' = b then some (p.1, idx) else none) :
    ∀ b, (tails.getD b #[]).toList.Pairwise (fun a c => a.1 ≤ c.1) := by
  intro b
  by_cases hbg : b < g
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
      htails_list b hbg]
    exact List.Pairwise.filterMap
      (f := fun p : ℕ × Sum ℕ (ℕ × ℕ) => match p.2 with
        | Sum.inl _ => none
        | Sum.inr (b', idx) => if b' = b then some (p.1, idx) else none)
      (fun a c hac x hx y hy => by
        rcases a with ⟨ak, av⟩; rcases c with ⟨ck, cv⟩
        cases av with
        | inl _ => simp at hx
        | inr pa =>
          rcases pa with ⟨ba, ia⟩
          cases cv with
          | inl _ => simp at hy
          | inr pc =>
            rcases pc with ⟨bc, ic⟩
            dsimp only at hx hy
            split_ifs at hx hy
            simp only [Option.some.injEq] at hx hy
            subst hx; subst hy; exact hac) hsc_pw
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    exact List.Pairwise.nil

/-- Deterministic correctness (`List.Perm` + `Pairwise (≤)`) of `krSort` for EVERY seed tuple. -/
theorem krSort_correct (m : ℕ) :
    ∀ b rounds {β : Type} [Inhabited β] (seed : SeedKR m b rounds) (items : Array (ℕ × β)),
      items.size = m →
      (∀ i (hi : i < items.size), (items[i]'hi).1 < 2 ^ b) →
      b ≤ 2 ^ rounds * (sortLog m * sortLogLog m) →
      let res := krSort m b rounds seed items
      res.val.size = m ∧
      res.val.toList.Perm items.toList ∧
      res.val.toList.Pairwise (fun a c => a.1 ≤ c.1) := by
  intro b rounds
  induction rounds generalizing b with
  | zero =>
    intro β _ seed items hsz hlt hb
    simp only [Nat.pow_zero, one_mul] at hb
    unfold krSort
    have hb' : ∀ i (hi : i < items.size),
        (items[i]'hi).1 < 2 ^ (sortLog items.size * sortLogLog items.size) := fun i hi =>
      lt_of_lt_of_le (hlt i hi) (Nat.pow_le_pow_right (by omega) (by rw [hsz]; exact hb))
    obtain ⟨r1, _, r3, r4⟩ := radixSortBits_spec items hb'
    exact ⟨r1.trans hsz, r3, r4⟩
  | succ r ih =>
    intro β _ seed items hsz hlt hb
    unfold krSort
    by_cases hsmall : b ≤ sortLog m * sortLogLog m
    · simp only [hsmall, ↓reduceDIte]
      have hb' : ∀ i (hi : i < items.size),
          (items[i]'hi).1 < 2 ^ (sortLog items.size * sortLogLog items.size) := fun i hi =>
        lt_of_lt_of_le (hlt i hi) (Nat.pow_le_pow_right (by omega) (by rw [hsz]; exact hsmall))
      obtain ⟨r1, _, r3, r4⟩ := radixSortBits_spec items hb'
      exact ⟨r1.trans hsz, r3, r4⟩
    · simp only [hsmall, ↓reduceDIte]
      by_cases h0 : items.size = 0
      · simp only [h0, ↓reduceDIte, CostM.val_charge]
        have hemp : items.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using h0)
        exact ⟨by omega, List.Perm.refl _, by rw [hemp]; exact List.Pairwise.nil⟩
      · simp only [h0, ↓reduceDIte, CostM.val_bind, CostM.val_charge, CostM.val_replicate]
        set d := items[0]'(Nat.pos_of_ne_zero h0)
        set h := (b + 1) / 2
        let seeds : carterWegmanSeed (2 ^ h) (max m 1 - 1) × SeedKR m h r :=
          cast (by conv_lhs => unfold SeedKR; simp only [hsmall, ↓reduceIte]) seed
        obtain ⟨hhis_sz, _, hhis_get⟩ :=
          splitHiLoLoop_spec h items 0 #[] (Nat.zero_le _) rfl (fun _ h => by omega)
        set his := (splitHiLoLoop h items 0 #[]).val
        have hhis_lt : ∀ j (hj : j < his.size), (his[j]'hj).1 < 2 ^ h := by
          intro j hj
          have hj' : j < items.size := by omega
          rw [hhis_get j hj']
          have hkj : (items[j]'hj').1 < 2 ^ (h + h) :=
            lt_of_lt_of_le (hlt j hj') (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.pow_add] at hkj
          exact Nat.div_lt_of_lt_mul hkj
        obtain ⟨hb_nd, hb_le, hb_mem, hb_perm, _⟩ :=
          groupByHash_spec (2 ^ h) m seeds.1 his (hhis_sz.trans hsz) hhis_lt
        set buckets := (groupByHash (2 ^ h) m seeds.1 his).val
        set g := buckets.size
        obtain ⟨hreps_sz, hreps_eq, hcomb_list, _⟩ :=
          buildCombinedLoop_spec buckets (fun b hb => (hb_mem b hb).1) 0 #[] #[]
            (Nat.zero_le _) rfl (fun _ h => by omega)
        simp only [List.nil_append, Nat.sub_zero, Nat.zero_add] at hcomb_list
        set reps := (buildCombinedLoop buckets 0 #[] #[]).val.1
        set comb := (buildCombinedLoop buckets 0 #[] #[]).val.2
        obtain ⟨_, hcomb_sz, hcomb_lt⟩ := kr_comb_bounds h m items his buckets comb reps
          hsz hhis_sz hhis_get hb_mem hb_perm hreps_sz (fun t ht => hreps_eq t ht) hcomb_list
        obtain ⟨hsc_sz, hsc_perm, hsc_pw⟩ :=
          ih h seeds.2 comb hcomb_sz hcomb_lt (kr_half_bound hb)
        set sortedComb := (krSort m h r seeds.2 comb).val
        have hsc_bid_lt : ∀ i (hi : i < sortedComb.size), match (sortedComb[i]'hi).2 with
            | Sum.inl b => b < g | Sum.inr (b, _) => b < g := by
          intro i hi
          have hmem : sortedComb[i]'hi ∈ comb.toList :=
            hsc_perm.subset (by rw [← Array.getElem_toList]; exact List.getElem_mem _)
          rw [hcomb_list, List.mem_flatMap] at hmem
          obtain ⟨t, ht_r, hmt⟩ := hmem
          have ht : t < g := List.mem_range.mp ht_r
          rcases List.mem_cons.mp hmt with heq | htl
          · rw [heq]; exact ht
          · obtain ⟨p, _, heq⟩ := List.mem_map.mp htl; rw [← heq]; exact ht
        obtain ⟨htails_sz, hsb_list, htails_list, _⟩ :=
          splitSortedCombLoop_spec sortedComb g hsc_bid_lt 0 #[]
            (Array.replicate g #[]) (Nat.zero_le _) Array.size_replicate
        simp only [List.nil_append, List.drop_zero] at hsb_list htails_list
        set sortedBids := (splitSortedCombLoop sortedComb 0 #[] (Array.replicate g #[])).val.1
        set tails := (splitSortedCombLoop sortedComb 0 #[] (Array.replicate g #[])).val.2
        have htails_list' : ∀ b (hb : b < g), (tails[b]'(htails_sz.symm ▸ hb)).toList =
            sortedComb.toList.filterMap fun p => match p.2 with
              | Sum.inl _ => none
              | Sum.inr (b', idx) => if b' = b then some (p.1, idx) else none := fun b hb => by
          simpa using htails_list b hb
        have htails_pw := kr_tails_pairwise g sortedComb tails htails_sz hsc_pw htails_list'
        obtain ⟨chunks, hch_len, hch_spec, hout_list, _⟩ :=
          stitchBucketsLoop_spec items d sortedBids reps tails htails_pw 0 #[] (Nat.zero_le _)
        simp only [List.nil_append, Nat.sub_zero, Nat.zero_add] at hch_len hch_spec hout_list
        -- Each `p = (lo, idx)` in `buckets[b].2` maps to `(buckets[b].1, (lo, idx)) = his[idx]`.
        have hbucket_item : ∀ b (hb : b < g), ∀ p ∈ (buckets[b]'hb).2,
            ∃ (hj : p.2 < items.size),
              (items[p.2]'hj).1 / 2 ^ h = (buckets[b]'hb).1 ∧
              (items[p.2]'hj).1 % 2 ^ h = p.1 := by
          intro b hb p hp
          have hmem : ((buckets[b]'hb).1, p) ∈
              buckets.toList.flatMap fun x => x.2.map fun y => (x.1, y) := by
            rw [List.mem_flatMap]
            exact ⟨buckets[b]'hb, by rw [← Array.getElem_toList]; exact List.getElem_mem _,
              List.mem_map.mpr ⟨p, hp, rfl⟩⟩
          obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (hb_perm.subset hmem)
          have hj' : j < items.size := by simpa [hhis_sz] using hj
          rw [Array.getElem_toList, hhis_get j hj'] at hj_eq
          have hj_idx : j = p.2 := congrArg (Prod.snd ∘ Prod.snd) hj_eq
          subst hj_idx
          exact ⟨hj', congrArg Prod.fst hj_eq, congrArg (Prod.fst ∘ Prod.snd) hj_eq⟩
        -- `sortedBids` is a permutation of `List.range g` and sorted by `buckets[bid].1`.
        have hsb_perm : sortedBids.toList.Perm (List.range g) := by
          rw [hsb_list]
          refine (hsc_perm.filterMap _).trans ?_
          rw [hcomb_list, List.filterMap_flatMap]
          have hstep : ∀ k (hk : k ≤ g),
              ((List.range k).flatMap fun t =>
                let b := buckets.getD t (0, [])
                ((b.1, Sum.inl t) :: b.2.tail.map fun p => (p.1, Sum.inr (t, p.2))).filterMap
                  (fun p => match p.2 with | Sum.inl b => some b | Sum.inr _ => none)) =
              List.range k := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ k' ihk =>
              intro hk
              rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ihk (by omega)]
              congr 1
              rw [List.filterMap_cons_some (by rfl), List.filterMap_map]
              have hnil : (List.filterMap (fun _ => (none : Option ℕ))
                  ((buckets.getD k' (0, [])).2.tail)) = [] := by
                induction (buckets.getD k' (0, [])).2.tail with
                | nil => rfl | cons _ _ ih2 => exact ih2
              simp [hnil]
          rw [hstep g le_rfl]
        have hsb_len : sortedBids.size = g := by
          rw [← Array.length_toList, hsb_perm.length_eq, List.length_range]
        have hsb_lt : ∀ j (hj : j < sortedBids.size), sortedBids[j]'hj < g := fun j hj =>
          List.mem_range.mp
            (hsb_perm.subset (by rw [← Array.getElem_toList]; exact List.getElem_mem _))
        -- `sortedComb` preserves `(buckets[bid].1, Sum.inl bid)` pairs, so `sortedBids` is sorted.
        have hcomb_inl_key : ∀ p ∈ sortedComb.toList, ∀ b, p.2 = Sum.inl b →
            ∃ hb : b < g, p.1 = (buckets[b]'hb).1 := by
          intro p hp b hpb
          have hm := hsc_perm.subset hp
          rw [hcomb_list, List.mem_flatMap] at hm
          obtain ⟨t, ht_r, hmt⟩ := hm
          have ht : t < g := List.mem_range.mp ht_r
          rcases List.mem_cons.mp hmt with heq | htl
          · rw [heq] at hpb; injection hpb with htb; subst htb
            have hget : buckets.getD t (0, []) = buckets[t]'ht := by
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
            rw [hget] at heq; exact ⟨ht, congrArg Prod.fst heq⟩
          · obtain ⟨_, _, heq⟩ := List.mem_map.mp htl; rw [← heq] at hpb; cases hpb
        have hsb_pw : sortedBids.toList.Pairwise (fun b₁ b₂ =>
            (buckets.getD b₁ (0, [])).1 < (buckets.getD b₂ (0, [])).1) := by
          have hle_pw : sortedBids.toList.Pairwise (fun b₁ b₂ =>
              (buckets.getD b₁ (0, [])).1 ≤ (buckets.getD b₂ (0, [])).1) := by
            rw [hsb_list]
            have hpw_mem := List.Pairwise.imp_of_mem (R := fun a c : ℕ × Sum ℕ (ℕ × ℕ) => a.1 ≤ c.1)
              (S := fun a c => (a ∈ sortedComb.toList ∧ c ∈ sortedComb.toList) ∧ a.1 ≤ c.1)
              (fun ha hc h => ⟨⟨ha, hc⟩, h⟩) hsc_pw
            exact List.Pairwise.filterMap
              (f := fun p : ℕ × Sum ℕ (ℕ × ℕ) =>
                match p.2 with | Sum.inl b => some b | Sum.inr _ => none)
              (fun a c ⟨⟨ha, hc⟩, hac⟩ b₁ h₁ b₂ h₂ => by
                rcases a with ⟨ak, av⟩; rcases c with ⟨ck, cv⟩
                dsimp only at h₁ h₂
                cases av with
                | inr _ => simp at h₁
                | inl a1 =>
                  cases cv with
                  | inr _ => simp at h₂
                  | inl c1 =>
                    simp only [Option.some.injEq] at h₁ h₂
                    rw [← h₁, ← h₂]
                    obtain ⟨hb1, hk1⟩ := hcomb_inl_key (ak, Sum.inl a1) ha a1 rfl
                    obtain ⟨hb2, hk2⟩ := hcomb_inl_key (ck, Sum.inl c1) hc c1 rfl
                    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb1,
                      Option.getD_some, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb2,
                      Option.getD_some, ← hk1, ← hk2]
                    exact hac) hpw_mem
          have hsb_nd : sortedBids.toList.Nodup := hsb_perm.nodup_iff.mpr List.nodup_range
          have hpair_ne := List.pairwise_iff_getElem.mp hsb_nd
          have hpair_le := List.pairwise_iff_getElem.mp hle_pw
          rw [List.pairwise_iff_getElem]
          intro j₁ j₂ h₁ h₂ hlt_j
          have hne := hpair_ne j₁ j₂ h₁ h₂ hlt_j
          have hle := hpair_le j₁ j₂ h₁ h₂ hlt_j
          have hb1 : sortedBids.toList[j₁]'h₁ < g := hsb_lt j₁ (by simpa using h₁)
          have hb2 : sortedBids.toList[j₂]'h₂ < g := hsb_lt j₂ (by simpa using h₂)
          have hne_hi : (buckets.getD (sortedBids.toList[j₁]'h₁) (0, [])).1 ≠
              (buckets.getD (sortedBids.toList[j₂]'h₂) (0, [])).1 := by
            intro heq_hi
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb1, Option.getD_some,
              Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb2,
              Option.getD_some] at heq_hi
            have hinj := List.nodup_iff_injective_getElem.mp hb_nd
            have := hinj (a₁ := ⟨sortedBids.toList[j₁]'h₁, by simpa [g] using hb1⟩)
              (a₂ := ⟨sortedBids.toList[j₂]'h₂, by simpa [g] using hb2⟩)
              (by simpa [Array.getElem_toList] using heq_hi)
            exact hne (congrArg Fin.val this)
          exact lt_of_le_of_ne hle hne_hi
        -- Each `tails[b]` is a permutation of `(buckets[b]'hb).2.tail`.
        have htails_perm : ∀ b (hb : b < g),
            (tails.getD b #[]).toList.Perm (buckets[b]'hb).2.tail := by
          intro b hb
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some,
            htails_list b hb]
          have hrep_nil : ((Array.replicate g (#[] : Array (ℕ × ℕ)))[b]'(by simp [hb])).toList =
              [] := by simp
          rw [hrep_nil, List.nil_append]
          refine (hsc_perm.filterMap _).trans ?_
          rw [hcomb_list, List.filterMap_flatMap]
          have hstep : ∀ k (hk : k ≤ g),
              ((List.range k).flatMap fun t =>
                let bk := buckets.getD t (0, [])
                ((bk.1, Sum.inl t) :: bk.2.tail.map fun p => (p.1, Sum.inr (t, p.2))).filterMap
                  (fun p => match p.2 with
                    | Sum.inl _ => none
                    | Sum.inr (b', idx) => if b' = b then some (p.1, idx) else none)) =
              if b < k then (buckets[b]'hb).2.tail else [] := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ k' ihk =>
              intro hk
              rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ihk (by omega),
                List.filterMap_cons_none (by rfl), List.filterMap_map]
              by_cases hkb : k' = b
              · subst hkb
                simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, List.nil_append]
                have hget : buckets.getD k' (0, []) = buckets[k']'hb := by
                  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb, Option.getD_some]
                rw [hget]
                induction (buckets[k']'hb).2.tail with
                | nil => rfl | cons p ps _ => simp
              · have hnil : List.filterMap
                    ((fun p : ℕ × Sum ℕ (ℕ × ℕ) => match p.2 with
                      | Sum.inl _ => none
                      | Sum.inr (b', idx) => if b' = b then some (p.1, idx) else none) ∘
                      fun p : ℕ × ℕ => (p.1, Sum.inr (k', p.2)))
                    ((buckets.getD k' (0, [])).2.tail) = [] := by
                  induction (buckets.getD k' (0, [])).2.tail with
                  | nil => rfl
                  | cons p ps _ => simp [hkb]
                rw [hnil, List.append_nil]
                by_cases hlt_b : b < k'
                · simp only [hlt_b, show b < k' + 1 by omega, ↓reduceIte]
                · simp only [hlt_b, show ¬ b < k' + 1 by omega, ↓reduceIte]
          rw [hstep g le_rfl]; simp only [hb, ↓reduceIte]; exact List.Perm.refl _
        -- Each chunk `chunks[j]` is a permutation of `(buckets[sortedBids[j]]).2`.
        have hch_perm : ∀ j (hj : j < g),
            (chunks[j]'(by omega)).Perm
              (buckets[sortedBids[j]'(by omega)]'(hsb_lt j (by omega))).2 := by
          intro j hj
          have h1 := (hch_spec j (by omega)).1
          have hbid_lt : sortedBids[j]'(by omega) < g := hsb_lt j (by omega)
          have hrep_get : reps.getD (sortedBids[j]'(by omega)) (0, 0) =
              reps[sortedBids[j]'(by omega)]'(by omega) := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [hrep_get] at h1
          have hcons := hreps_eq (sortedBids[j]'(by omega)) hbid_lt
          conv_rhs => rw [hcons]
          exact h1.trans (List.Perm.cons _ (htails_perm _ hbid_lt))
        -- Flattened chunks are a permutation of `his.toList.map Prod.snd`.
        have hflat_perm : chunks.flatten.Perm (his.toList.map Prod.snd) := by
          have h1 : chunks.flatten.Perm
              (sortedBids.toList.flatMap fun b => (buckets.getD b (0, [])).2) := by
            have hzip : chunks.length = sortedBids.toList.length := by
              rw [hch_len, Array.length_toList]
            have hstep : ∀ k (hk : k ≤ g),
                (chunks.take k).flatten.Perm
                  ((sortedBids.toList.take k).flatMap fun b => (buckets.getD b (0, [])).2) := by
              intro k
              induction k with
              | zero => intro _; simp
              | succ k' ihk =>
                intro hk
                rw [List.take_succ_eq_append_getElem (by omega), List.flatten_append,
                  List.flatten_singleton,
                  List.take_succ_eq_append_getElem (by rw [Array.length_toList, hsb_len]; exact hk),
                  List.flatMap_append, List.flatMap_singleton]
                refine (ihk (by omega)).append ?_
                have hbl : sortedBids[k']'(by omega) < g := hsb_lt k' (by omega)
                have hget : buckets.getD
                    (sortedBids.toList[k']'(by rw [Array.length_toList, hsb_len]; exact hk))
                    (0, []) = buckets[sortedBids[k']'(by omega)]'hbl := by
                  rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
                    Array.getElem?_eq_getElem hbl, Option.getD_some]
                rw [hget]
                exact hch_perm k' hk
            simpa [List.take_of_length_le, hch_len, hsb_len] using hstep g le_rfl
          have h2 : (sortedBids.toList.flatMap fun b => (buckets.getD b (0, [])).2).Perm
              ((List.range g).flatMap fun b => (buckets.getD b (0, [])).2) :=
            List.Perm.flatMap_right _ hsb_perm
          have h3 : ((List.range g).flatMap fun b => (buckets.getD b (0, [])).2) =
              buckets.toList.flatMap Prod.snd := by
            have hstep : ∀ k (hk : k ≤ g),
                ((List.range k).flatMap fun b => (buckets.getD b (0, [])).2) =
                (buckets.toList.take k).flatMap Prod.snd := by
              intro k
              induction k with
              | zero => intro _; simp
              | succ k' ihk =>
                intro hk
                rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ihk (by omega),
                  List.take_succ_eq_append_getElem (by simpa [g] using hk),
                  List.flatMap_append, List.flatMap_singleton, Array.getElem_toList,
                  Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some]
            simpa [g, List.take_of_length_le] using hstep g le_rfl
          have h4 : (buckets.toList.flatMap Prod.snd).Perm (his.toList.map Prod.snd) := by
            have hmap := hb_perm.map Prod.snd
            rw [List.map_flatMap] at hmap
            have heq : (buckets.toList.flatMap fun b => (b.2.map fun x => (b.1, x)).map Prod.snd) =
                buckets.toList.flatMap Prod.snd := by
              refine List.flatMap_congr fun b _ => ?_
              simp
            rwa [heq] at hmap
          exact (h1.trans h2).trans (h3 ▸ h4)
        -- Final output is a permutation of `items.toList`.
        have hout_perm : (stitchBucketsLoop items d sortedBids reps tails 0 #[]).val.toList.Perm
            items.toList := by
          rw [hout_list]
          refine (hflat_perm.map _).trans ?_
          rw [List.map_map]
          have heq : his.toList.map ((fun p : ℕ × ℕ => items.getD p.2 d) ∘ Prod.snd) =
              items.toList := by
            refine List.ext_getElem (by simp [hhis_sz]) fun j h₁ h₂ => ?_
            rw [List.getElem_map, Array.getElem_toList, hhis_get j (by simpa using h₂)]
            dsimp only [Function.comp]
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using h₂),
              Option.getD_some, Array.getElem_toList]
          rw [heq]
        -- Final output is sorted by `.1`.
        have hout_pw : (stitchBucketsLoop items d sortedBids reps tails 0 #[]).val.toList.Pairwise
            (fun a c => a.1 ≤ c.1) := by
          rw [hout_list, List.pairwise_map, List.pairwise_flatten]
          refine ⟨?_, ?_⟩
          · intro ch hch
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hch
            have hjg : j < g := by omega
            have hpw_j := (hch_spec j (by omega)).2
            have hpm_j := hch_perm j hjg
            have hbl := hsb_lt j (by omega)
            exact List.Pairwise.imp_of_mem (fun {a c} ha hc hle => by
              obtain ⟨ha_lt, ha_div, ha_mod⟩ := hbucket_item _ hbl _ (hpm_j.subset ha)
              obtain ⟨hc_lt, hc_div, hc_mod⟩ := hbucket_item _ hbl _ (hpm_j.subset hc)
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha_lt, Option.getD_some,
                Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc_lt, Option.getD_some]
              have hda := Nat.div_add_mod (items[a.2]'ha_lt).1 (2 ^ h)
              have hdc := Nat.div_add_mod (items[c.2]'hc_lt).1 (2 ^ h)
              rw [ha_div, ha_mod] at hda
              rw [hc_div, hc_mod] at hdc
              omega) hpw_j
          · rw [List.pairwise_iff_getElem]
            intro j₁ j₂ h₁ h₂ hlt_j a ha c hc
            have h1g : j₁ < g := by omega
            have h2g : j₂ < g := by omega
            have hbl1 := hsb_lt j₁ (by omega)
            have hbl2 := hsb_lt j₂ (by omega)
            obtain ⟨ha_lt, ha_div, _⟩ := hbucket_item _ hbl1 a ((hch_perm j₁ h1g).subset ha)
            obtain ⟨hc_lt, hc_div, _⟩ := hbucket_item _ hbl2 c ((hch_perm j₂ h2g).subset hc)
            have hhi_lt : (buckets[sortedBids[j₁]'(by omega)]'hbl1).1 <
                (buckets[sortedBids[j₂]'(by omega)]'hbl2).1 := by
              have h := List.pairwise_iff_getElem.mp hsb_pw j₁ j₂
                (by rw [Array.length_toList, hsb_len]; exact h1g)
                (by rw [Array.length_toList, hsb_len]; exact h2g) hlt_j
              simpa [Array.getElem_toList, Array.getD_eq_getD_getElem?,
                Array.getElem?_eq_getElem hbl1, Array.getElem?_eq_getElem hbl2] using h
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ha_lt, Option.getD_some,
              Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc_lt, Option.getD_some]
            have hda := Nat.div_add_mod (items[a.2]'ha_lt).1 (2 ^ h)
            have hdc := Nat.div_add_mod (items[c.2]'hc_lt).1 (2 ^ h)
            have hmod_a : (items[a.2]'ha_lt).1 % 2 ^ h < 2 ^ h := Nat.mod_lt _ (Nat.two_pow_pos h)
            have hmul := Nat.mul_le_mul_left (2 ^ h) (Nat.succ_le_of_lt (show
              (items[a.2]'ha_lt).1 / 2 ^ h < (items[c.2]'hc_lt).1 / 2 ^ h by omega))
            rw [Nat.mul_succ] at hmul; omega
        exact ⟨by rw [← Array.length_toList, hout_perm.length_eq, Array.length_toList, hsz],
          hout_perm, hout_pw⟩

/-- Exact `ℕ` expected step cost of `krSort` over uniform `SeedKR m b rounds`:
`E_seed[cost] ≤ (36 * rounds + 28 * sortLogLog m) * m + 20 * rounds + 32 * sortLogLog m + 6`. -/
theorem krSort_expected_cost (m : ℕ) :
    ∀ b rounds {β : Type} [Inhabited β] (items : Array (ℕ × β)),
      items.size = m →
      (∀ i (hi : i < items.size), (items[i]'hi).1 < 2 ^ b) →
      b ≤ 2 ^ rounds * (sortLog m * sortLogLog m) →
      (∑ seed : SeedKR m b rounds, (krSort m b rounds seed items).cost) ≤
        ((36 * rounds + 28 * sortLogLog m) * m + 20 * rounds + 32 * sortLogLog m + 6) *
          Fintype.card (SeedKR m b rounds) := by
  intro b rounds
  induction rounds generalizing b with
  | zero =>
    intro β _ items hsz hlt hb
    simp only [Nat.pow_zero, one_mul] at hb
    have hb' : ∀ i (hi : i < items.size),
        (items[i]'hi).1 < 2 ^ (sortLog items.size * sortLogLog items.size) := fun i hi =>
      lt_of_lt_of_le (hlt i hi) (Nat.pow_le_pow_right (by omega) (by rw [hsz]; exact hb))
    have hc := (radixSortBits_spec items hb').2.1
    rw [hsz] at hc
    have hcard : Fintype.card (SeedKR m b 0) = 1 := rfl
    have hsum : (∑ seed : SeedKR m b 0, (krSort m b 0 seed items).cost) =
        (radixSortBits items).cost := by
      change (∑ _ : PUnit, (radixSortBits items).cost) = (radixSortBits items).cost
      simp
    rw [hcard, hsum, mul_one]
    have hrhs : (36 * 0 + 28 * sortLogLog m) * m + 20 * 0 + 32 * sortLogLog m + 6 =
        28 * sortLogLog m * m + 32 * sortLogLog m + 6 := by ring
    omega
  | succ r ih =>
    intro β _ items hsz hlt hb
    by_cases hsmall : b ≤ sortLog m * sortLogLog m
    · have hb' : ∀ i (hi : i < items.size),
          (items[i]'hi).1 < 2 ^ (sortLog items.size * sortLogLog items.size) := fun i hi =>
        lt_of_lt_of_le (hlt i hi) (Nat.pow_le_pow_right (by omega) (by rw [hsz]; exact hsmall))
      have hc := (radixSortBits_spec items hb').2.1
      rw [hsz] at hc
      have hcost_all : ∀ seed : SeedKR m b (r + 1), (krSort m b (r + 1) seed items).cost ≤
          28 * sortLogLog m * m + 32 * sortLogLog m + 4 := fun seed => by
        unfold krSort; simp only [hsmall, ↓reduceDIte]; exact hc
      calc ∑ seed : SeedKR m b (r + 1), (krSort m b (r + 1) seed items).cost
          ≤ ∑ _seed : SeedKR m b (r + 1), (28 * sortLogLog m * m + 32 * sortLogLog m + 4) :=
            Finset.sum_le_sum fun seed _ => hcost_all seed
        _ = (28 * sortLogLog m * m + 32 * sortLogLog m + 4) *
              Fintype.card (SeedKR m b (r + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
        _ ≤ _ := Nat.mul_le_mul_right _ (by
            have : (36 * (r + 1) + 28 * sortLogLog m) * m =
                36 * (r + 1) * m + 28 * sortLogLog m * m := Nat.add_mul _ _ _
            omega)
    · by_cases h0 : items.size = 0
      · have hcost_all : ∀ seed : SeedKR m b (r + 1), (krSort m b (r + 1) seed items).cost = 1 :=
          fun seed => by unfold krSort; simp only [hsmall, h0, ↓reduceDIte, CostM.cost_charge]
        calc ∑ seed : SeedKR m b (r + 1), (krSort m b (r + 1) seed items).cost
            = 1 * Fintype.card (SeedKR m b (r + 1)) := by
              simp [hcost_all, Finset.sum_const, smul_eq_mul]
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      · set h := (b + 1) / 2
        set S1 := carterWegmanSeed (2 ^ h) (max m 1 - 1)
        set S2 := SeedKR m h r
        have heq_ty : SeedKR m b (r + 1) = (S1 × S2) := by
          unfold SeedKR; simp only [hsmall, ↓reduceIte]; rfl
        -- Re-express sum over `S1 × S2` via equivalence.
        let hequiv : SeedKR m b (r + 1) ≃ S1 × S2 := Equiv.cast heq_ty
        rw [← Equiv.sum_comp hequiv.symm, Fintype.card_congr hequiv, Fintype.card_prod]
        set d := items[0]'(Nat.pos_of_ne_zero h0)
        obtain ⟨hhis_sz, hhis_cost, hhis_get⟩ :=
          splitHiLoLoop_spec h items 0 #[] (Nat.zero_le _) rfl (fun _ h => by omega)
        set his := (splitHiLoLoop h items 0 #[]).val
        have hhis_lt : ∀ j (hj : j < his.size), (his[j]'hj).1 < 2 ^ h := by
          intro j hj
          have hj' : j < items.size := by omega
          rw [hhis_get j hj']
          have hkj : (items[j]'hj').1 < 2 ^ (h + h) :=
            lt_of_lt_of_le (hlt j hj') (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.pow_add] at hkj
          exact Nat.div_lt_of_lt_mul hkj
        -- For each `s1 : S1`, bound the sum over `s2 : S2`.
        have hstep_s1 : ∀ s1 : S1,
            (∑ s2 : S2, (krSort m b (r + 1) (hequiv.symm (s1, s2)) items).cost) ≤
            ((groupByHash (2 ^ h) m s1 his).cost + 26 * m + 13 +
              (36 * r + 28 * sortLogLog m) * m + 20 * r + 32 * sortLogLog m + 6) *
              Fintype.card S2 := by
          intro s1
          obtain ⟨_, hb_le, hb_mem, hb_perm, _⟩ :=
            groupByHash_spec (2 ^ h) m s1 his (hhis_sz.trans hsz) hhis_lt
          set buckets := (groupByHash (2 ^ h) m s1 his).val
          set g := buckets.size
          obtain ⟨hreps_sz, hreps_eq, hcomb_list, hcomb_cost⟩ :=
            buildCombinedLoop_spec buckets (fun b hb => (hb_mem b hb).1) 0 #[] #[]
              (Nat.zero_le _) rfl (fun _ h => by omega)
          simp only [List.nil_append, Nat.sub_zero, Nat.zero_add,
            List.drop_zero] at hcomb_list hcomb_cost
          set reps := (buildCombinedLoop buckets 0 #[] #[]).val.1
          set comb := (buildCombinedLoop buckets 0 #[] #[]).val.2
          obtain ⟨hflat_len, hcomb_sz, hcomb_lt⟩ := kr_comb_bounds h m items his buckets comb reps
            hsz hhis_sz hhis_get hb_mem hb_perm hreps_sz (fun t ht => hreps_eq t ht) hcomb_list
          have htail_len : (buckets.toList.flatMap fun b => b.2.tail).length ≤ m := by
            have hle_t : ∀ L : List (ℕ × List (ℕ × ℕ)),
                (L.flatMap fun b => b.2.tail).length ≤ (L.flatMap fun b => b.2).length := by
              intro L
              induction L with
              | nil => simp
              | cons b bs ihL =>
                simp only [List.flatMap_cons, List.length_append, List.length_tail]; omega
            exact le_trans (hle_t buckets.toList) (le_of_eq hflat_len)
          have hrec_exp := ih h comb hcomb_sz hcomb_lt (kr_half_bound hb)
          have hper_s2 : ∀ s2 : S2,
              (krSort m b (r + 1) (hequiv.symm (s1, s2)) items).cost ≤
                (groupByHash (2 ^ h) m s1 his).cost +
                  (krSort m h r s2 comb).cost + 26 * m + 13 := by
            intro s2
            obtain ⟨hsc_sz, hsc_perm, hsc_pw⟩ :=
              krSort_correct m h r s2 comb hcomb_sz hcomb_lt (kr_half_bound hb)
            set sortedComb := (krSort m h r s2 comb).val
            have hsc_bid_lt : ∀ i (hi : i < sortedComb.size), match (sortedComb[i]'hi).2 with
                | Sum.inl b => b < g | Sum.inr (b, _) => b < g := by
              intro i hi
              have hmem : sortedComb[i]'hi ∈ comb.toList :=
                hsc_perm.subset (by rw [← Array.getElem_toList]; exact List.getElem_mem _)
              rw [hcomb_list, List.mem_flatMap] at hmem
              obtain ⟨t, ht_r, hmt⟩ := hmem
              have ht : t < g := List.mem_range.mp ht_r
              rcases List.mem_cons.mp hmt with heq | htl
              · rw [heq]; exact ht
              · obtain ⟨_, _, heq⟩ := List.mem_map.mp htl; rw [← heq]; exact ht
            obtain ⟨htails_sz, hsb_list, htails_list, hsplit_cost⟩ :=
              splitSortedCombLoop_spec sortedComb g hsc_bid_lt 0 #[]
                (Array.replicate g #[]) (Nat.zero_le _) Array.size_replicate
            simp only [List.nil_append, List.drop_zero,
                Nat.sub_zero] at hsb_list htails_list hsplit_cost
            set sortedBids := (splitSortedCombLoop sortedComb 0 #[] (Array.replicate g #[])).val.1
            set tails := (splitSortedCombLoop sortedComb 0 #[] (Array.replicate g #[])).val.2
            have htails_list' : ∀ b (hb : b < g), (tails[b]'(htails_sz.symm ▸ hb)).toList =
                sortedComb.toList.filterMap fun p => match p.2 with
                  | Sum.inl _ => none
                  | Sum.inr (b', idx) => if b' = b then some (p.1, idx) else none := fun b hb => by
              simpa using htails_list b hb
            have htails_pw := kr_tails_pairwise g sortedComb tails htails_sz hsc_pw htails_list'
            obtain ⟨chunks, hch_len, hch_spec, _, hstitch_cost⟩ :=
              stitchBucketsLoop_spec items d sortedBids reps tails htails_pw 0 #[] (Nat.zero_le _)
            simp only [Nat.sub_zero, Nat.zero_add] at hch_len hch_spec hstitch_cost
            have hsb_len : sortedBids.size ≤ g := by
              rw [← Array.length_toList, hsb_list]
              have hp := hsc_perm.filterMap (fun p : ℕ × Sum ℕ (ℕ × ℕ) =>
                match p.2 with | Sum.inl b => some b | Sum.inr _ => none)
              rw [hp.length_eq, hcomb_list, List.filterMap_flatMap]
              have hstep : ∀ k (hk : k ≤ g),
                  ((List.range k).flatMap fun t =>
                    let b := buckets.getD t (0, [])
                    ((b.1, Sum.inl t) :: b.2.tail.map fun p => (p.1, Sum.inr (t, p.2))).filterMap
                      (fun p => match p.2 with
                        | Sum.inl b => some b | Sum.inr _ => none)).length = k := by
                intro k
                induction k with
                | zero => intro _; simp
                | succ k' ihk =>
                  intro hk
                  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
                    List.length_append, ihk (by omega), List.filterMap_cons_some (by rfl),
                    List.filterMap_map]
                  have hnil : List.filterMap (fun _ => (none : Option ℕ))
                      ((buckets.getD k' (0, [])).2.tail) = [] := by
                    induction (buckets.getD k' (0, [])).2.tail with
                    | nil => rfl | cons _ _ ih2 => exact ih2
                  simp [hnil]
              exact le_of_eq (hstep g le_rfl)
            have hchunks_len : chunks.flatten.length ≤ m := by
              -- Every element of `chunks` comes from `reps` + `tails`.
              have hsb_nd : sortedBids.toList.Nodup := by
                rw [hsb_list]
                have hp := (hsc_perm.filterMap (fun p : ℕ × Sum ℕ (ℕ × ℕ) =>
                  match p.2 with | Sum.inl b => some b | Sum.inr _ => none)).nodup_iff
                rw [hp, hcomb_list, List.filterMap_flatMap]
                have hstep : ∀ k (hk : k ≤ g),
                    ((List.range k).flatMap fun t =>
                      let b := buckets.getD t (0, [])
                      ((b.1, Sum.inl t) :: b.2.tail.map fun p => (p.1, Sum.inr (t, p.2))).filterMap
                        (fun p => match p.2 with | Sum.inl b => some b | Sum.inr _ => none)) =
                    List.range k := by
                  intro k
                  induction k with
                  | zero => intro _; simp
                  | succ k' ihk =>
                    intro hk
                    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
                      ihk (by omega)]
                    congr 1; rw [List.filterMap_cons_some (by rfl), List.filterMap_map]
                    have hnil : List.filterMap (fun _ => (none : Option ℕ))
                        ((buckets.getD k' (0, [])).2.tail) = [] := by
                      induction (buckets.getD k' (0, [])).2.tail with
                      | nil => rfl | cons _ _ ih2 => exact ih2
                    simp [hnil]
                rw [hstep g le_rfl]; exact List.nodup_range
              have hstep_len : ∀ k (hk : k ≤ sortedBids.size),
                  (chunks.take k).flatten.length =
                    k + ((sortedBids.toList.take k).map fun b => (tails.getD b #[]).size).sum := by
                intro k
                induction k with
                | zero => intro _; simp
                | succ k' ihk =>
                  intro hk
                  rw [List.take_succ_eq_append_getElem (by omega), List.flatten_append,
                    List.flatten_singleton, List.length_append, ihk (by omega),
                    List.take_succ_eq_append_getElem (by simpa using hk), List.map_append,
                    List.sum_append, List.map_singleton, List.sum_singleton]
                  have h1 := (hch_spec k' hk).1.length_eq
                  simp only [List.length_cons, Array.length_toList] at h1
                  have hget : (chunks[k']'(by omega)).length =
                      (tails.getD (sortedBids.toList[k']'(by simpa using hk)) #[]).size + 1 := by
                    simpa [Array.getElem_toList] using h1
                  rw [hget]; omega
              have htot_ch := hstep_len sortedBids.size le_rfl
              rw [List.take_of_length_le (by omega), List.take_of_length_le (by simp)] at htot_ch
              have htails_sum : ((sortedBids.toList).map fun b => (tails.getD b #[]).size).sum ≤
                  m - sortedBids.size := by
                have hpart : ∀ (l : List (ℕ × Sum ℕ (ℕ × ℕ))),
                    (l.filterMap fun p =>
                      match p.2 with | Sum.inl b => some b | Sum.inr _ => none).length +
                    (l.filterMap fun p =>
                      match p.2 with | Sum.inl _ => none | Sum.inr x => some x).length =
                    l.length := by
                  intro l
                  induction l with
                  | nil => simp
                  | cons p ps ihl =>
                    rcases p with ⟨_, v⟩; cases v <;> simp <;> omega
                have hsum_inr : ((sortedBids.toList).map fun b => (tails.getD b #[]).size).sum ≤
                    (sortedComb.toList.filterMap fun p =>
                      match p.2 with | Sum.inl _ => none | Sum.inr x => some x).length := by
                  have hle_all : ∀ (bs : List ℕ), bs.Nodup → (∀ b ∈ bs, b < g) →
                      (bs.map fun b => (tails.getD b #[]).size).sum ≤
                        (sortedComb.toList.filterMap fun p =>
                          match p.2 with | Sum.inl _ => none | Sum.inr x => some x).length := by
                    intro bs hbs_nd hbs_lt
                    have heq_f : ∀ b ∈ bs, (tails.getD b #[]).size =
                        (sortedComb.toList.filterMap fun p =>
                          match p.2 with
                          | Sum.inl _ => none
                          | Sum.inr (b', idx) =>
                            if b' = b then some (p.1, idx) else none).length := by
                      intro b hb
                      have hbg := hbs_lt b hb
                      rw [← Array.length_toList, Array.getD_eq_getD_getElem?,
                        Array.getElem?_eq_getElem (by omega), Option.getD_some, htails_list b hbg]
                      have hrep_nil :
                          ((Array.replicate g (#[] : Array (ℕ × ℕ)))[b]'(by simp [hbg])).toList =
                            [] := by
                        simp
                      rw [hrep_nil, List.nil_append]
                    rw [List.map_congr_left heq_f]
                    clear heq_f hbs_lt htails_list htails_list' htails_pw htails_sz
                    induction sortedComb.toList with
                    | nil => simp
                    | cons p ps ihp =>
                      rcases p with ⟨k, v⟩
                      cases v with
                      | inl _ => simpa using ihp
                      | inr q =>
                        rcases q with ⟨b', idx⟩
                        have hsplit : (bs.map fun b =>
                            (List.filterMap (fun p : ℕ × Sum ℕ (ℕ × ℕ) => match p.2 with
                              | Sum.inl _ => none
                              | Sum.inr (b0, i0) => if b0 = b then some (p.1, i0) else none)
                              ((k, Sum.inr (b', idx)) :: ps)).length).sum ≤
                            1 + (bs.map fun b =>
                              (List.filterMap (fun p : ℕ × Sum ℕ (ℕ × ℕ) => match p.2 with
                                | Sum.inl _ => none
                                | Sum.inr (b0, i0) => if b0 = b then some (p.1, i0) else none)
                                ps).length).sum := by
                          clear ihp
                          induction bs with
                          | nil => simp
                          | cons x xs ihx =>
                            rw [List.nodup_cons] at hbs_nd
                            simp only [List.map_cons, List.sum_cons]
                            by_cases hbx : b' = x
                            · subst hbx
                              have hhead : (List.filterMap (fun p : ℕ × Sum ℕ (ℕ × ℕ) =>
                                  match p.2 with
                                  | Sum.inl _ => none
                                  | Sum.inr (b0, i0) => if b0 = b' then some (p.1, i0) else none)
                                  ((k, Sum.inr (b', idx)) :: ps)).length =
                                  (List.filterMap (fun p : ℕ × Sum ℕ (ℕ × ℕ) =>
                                  match p.2 with
                                  | Sum.inl _ => none
                                  | Sum.inr (b0, i0) => if b0 = b' then some (p.1, i0) else none)
                                  ps).length + 1 := by simp
                              have hrest_eq : (xs.map fun b =>
                                  (List.filterMap (fun p : ℕ × Sum ℕ (ℕ × ℕ) => match p.2 with
                                    | Sum.inl _ => none
                                    | Sum.inr (b0, i0) => if b0 = b then some (p.1, i0) else none)
                                    ((k, Sum.inr (b', idx)) :: ps)).length) =
                                  (xs.map fun b =>
                                    (List.filterMap (fun p : ℕ × Sum ℕ (ℕ × ℕ) => match p.2 with
                                      | Sum.inl _ => none
                                      | Sum.inr (b0, i0) => if b0 = b then some (p.1, i0) else none)
                                      ps).length) := by
                                refine List.map_congr_left fun b hb => ?_
                                have hne : b' ≠ b := fun h => hbs_nd.1 (h ▸ hb)
                                simp [hne]
                              rw [hhead, hrest_eq]; omega
                            · have hhead : (List.filterMap (fun p : ℕ × Sum ℕ (ℕ × ℕ) =>
                                  match p.2 with
                                  | Sum.inl _ => none
                                  | Sum.inr (b0, i0) => if b0 = x then some (p.1, i0) else none)
                                  ((k, Sum.inr (b', idx)) :: ps)).length =
                                  (List.filterMap (fun p : ℕ × Sum ℕ (ℕ × ℕ) =>
                                  match p.2 with
                                  | Sum.inl _ => none
                                  | Sum.inr (b0, i0) => if b0 = x then some (p.1, i0) else none)
                                  ps).length := by simp [hbx]
                              rw [hhead]
                              have := ihx hbs_nd.2; omega
                        have hrhs : (List.filterMap (fun p : ℕ × Sum ℕ (ℕ × ℕ) =>
                            match p.2 with | Sum.inl _ => none | Sum.inr x => some x)
                            ((k, Sum.inr (b', idx)) :: ps)).length =
                            (List.filterMap (fun p : ℕ × Sum ℕ (ℕ × ℕ) =>
                            match p.2 with | Sum.inl _ => none | Sum.inr x => some x)
                            ps).length + 1 := by simp
                        omega
                  exact hle_all sortedBids.toList hsb_nd (fun b hb => by
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
                    have hmem : sortedBids.toList[j]'hj ∈ sortedComb.toList.filterMap (fun p =>
                        match p.2 with | Sum.inl b => some b | Sum.inr _ => none) := by
                      rw [← hsb_list]; exact List.getElem_mem hj
                    obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp hmem
                    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
                    have hbi := hsc_bid_lt i (by simpa using hi)
                    rw [Array.getElem_toList] at hpe
                    rcases hsi : sortedComb[i]'(by simpa using hi) with ⟨sk, sv⟩
                    rw [hsi] at hpe hbi
                    cases sv with
                    | inl b0 =>
                      simp only [Option.some.injEq] at hpe
                      rwa [← hpe]
                    | inr _ => cases hpe)
                have hp := hpart sortedComb.toList
                rw [← hsb_list] at hp
                simp only [Array.length_toList, hsc_sz] at hp
                omega
              omega
            have hcast_eq :
                cast (by conv_lhs => unfold SeedKR; simp only [hsmall, ↓reduceIte])
                  (hequiv.symm (s1, s2)) = (s1, s2) := by
              dsimp only [hequiv]
              exact cast_cast _ _ (s1, s2)
            conv_lhs => unfold krSort
            simp only [hsmall, h0, ↓reduceDIte, CostM.cost_bind, CostM.cost_charge,
              CostM.val_replicate, CostM.cost_replicate, hcast_eq]
            simp only [Nat.sub_zero] at hhis_cost
            dsimp only [his, buckets, g, reps, comb, sortedComb, sortedBids, tails, d, h] at *
            omega
          calc ∑ s2 : S2, (krSort m b (r + 1) (hequiv.symm (s1, s2)) items).cost
              ≤ ∑ s2 : S2, ((groupByHash (2 ^ h) m s1 his).cost + 26 * m + 13 +
                  (krSort m h r s2 comb).cost) :=
                Finset.sum_le_sum fun s2 _ => by have := hper_s2 s2; omega
            _ = ((groupByHash (2 ^ h) m s1 his).cost + 26 * m + 13) * Fintype.card S2 +
                ∑ s2 : S2, (krSort m h r s2 comb).cost := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
                  Nat.mul_comm]
            _ ≤ ((groupByHash (2 ^ h) m s1 his).cost + 26 * m + 13) * Fintype.card S2 +
                ((36 * r + 28 * sortLogLog m) * m + 20 * r + 32 * sortLogLog m + 6) *
                  Fintype.card S2 := Nat.add_le_add_left hrec_exp _
            _ = ((groupByHash (2 ^ h) m s1 his).cost + 26 * m + 13 +
                (36 * r + 28 * sortLogLog m) * m + 20 * r + 32 * sortLogLog m + 6) *
                  Fintype.card S2 := by ring
        have hgb_exp := groupByHash_expected_cost (2 ^ h) m his (hhis_sz.trans hsz) hhis_lt
        rw [Fintype.sum_prod_type]
        calc ∑ s1 : S1, ∑ s2 : S2, (krSort m b (r + 1) (hequiv.symm (s1, s2)) items).cost
            ≤ ∑ s1 : S1, ((groupByHash (2 ^ h) m s1 his).cost + 26 * m + 13 +
                (36 * r + 28 * sortLogLog m) * m + 20 * r + 32 * sortLogLog m + 6) *
                  Fintype.card S2 := Finset.sum_le_sum fun s1 _ => hstep_s1 s1
          _ = (∑ s1 : S1, (groupByHash (2 ^ h) m s1 his).cost +
                (26 * m + 13 + (36 * r + 28 * sortLogLog m) * m + 20 * r +
                  32 * sortLogLog m + 6) * Fintype.card S1) * Fintype.card S2 := by
              rw [← Finset.sum_mul]
              congr 1
              have hre : ∀ s1 : S1,
                  (groupByHash (2 ^ h) m s1 his).cost + 26 * m + 13 +
                    (36 * r + 28 * sortLogLog m) * m + 20 * r + 32 * sortLogLog m + 6 =
                  (groupByHash (2 ^ h) m s1 his).cost +
                    (26 * m + 13 + (36 * r + 28 * sortLogLog m) * m + 20 * r +
                      32 * sortLogLog m + 6) := fun _ => by ring
              simp_rw [hre]
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
                Nat.mul_comm]
          _ ≤ ((10 * m + 7) * Fintype.card S1 +
                (26 * m + 13 + (36 * r + 28 * sortLogLog m) * m + 20 * r +
                  32 * sortLogLog m + 6) * Fintype.card S1) * Fintype.card S2 :=
              Nat.mul_le_mul_right _ (Nat.add_le_add_right hgb_exp _)
          _ = ((36 * (r + 1) + 28 * sortLogLog m) * m + 20 * (r + 1) +
                32 * sortLogLog m + 6) * (Fintype.card S1 * Fintype.card S2) := by ring

/-- Medium-regime round count `2 * sortLogLog m + 8` covers all
`b ≤ 128 * (sortLog m)^2 * (sortLogLog m)^2`. -/
def krMediumRounds (m : ℕ) : ℕ := 2 * sortLogLog m + 8

/-- Explicit formula for `krMediumRounds`. -/
theorem krMediumRounds_eq (m : ℕ) : krMediumRounds m = 2 * sortLogLog m + 8 := by
  unfold krMediumRounds; rfl

theorem krMediumRounds_covers (m : ℕ) :
    128 * (sortLog m) ^ 2 * (sortLogLog m) ^ 2 ≤
      2 ^ krMediumRounds m * (sortLog m * sortLogLog m) := by
  have h1 : sortLog m < 2 ^ sortLogLog m := Nat.lt_pow_succ_log_self (by omega) _
  have h2 : sortLogLog m ≤ 2 ^ sortLogLog m := le_of_lt Nat.lt_two_pow_self
  have hprod : sortLog m * sortLogLog m ≤ 2 ^ (2 * sortLogLog m) := by
    calc sortLog m * sortLogLog m
        ≤ 2 ^ sortLogLog m * 2 ^ sortLogLog m := Nat.mul_le_mul (le_of_lt h1) h2
      _ = 2 ^ (2 * sortLogLog m) := by rw [← Nat.pow_add, Nat.two_mul]
  have h8 : 128 ≤ 2 ^ 8 := by decide
  calc 128 * (sortLog m) ^ 2 * (sortLogLog m) ^ 2
      = (128 * (sortLog m * sortLogLog m)) * (sortLog m * sortLogLog m) := by ring
    _ ≤ (2 ^ 8 * 2 ^ (2 * sortLogLog m)) * (sortLog m * sortLogLog m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h8 hprod)
    _ = 2 ^ krMediumRounds m * (sortLog m * sortLogLog m) := by
        unfold krMediumRounds; rw [← Nat.pow_add, Nat.add_comm 8]

end Papers.arxiv_2508_05124
