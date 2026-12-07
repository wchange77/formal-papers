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

public import Papers.arxiv_2203_14310.MultiMachineNext
public import Papers.arxiv_2203_14310.StaticMap
import Mathlib.Tactic.Linarith

/-!
# Finish-Time Partitions and `O(log |P|)` Entry Rounding (§3)

This module provides the shared finish-time separator partition, `O(|S|)` sorted chunking,
`O(log |P|)` entry-time rounding (`roundEndWithCost` directly on `partStartTree`), and computable
unrounding (`unroundList`) used by both Section 3.1 (`MultiMachineTwo`) and Section 3.2
(`MultiMachineGeneral`).

## Main definitions

- `RangeMinTree.firstKeyGeWithCost`, `roundEndWithCost`: `O(log |P|)` rounding via `t1`.
- `unroundList`: computable unrounding matching `unroundEnds`.
- `finSepRank`, `finPartIndex`, `FinSepMapValid`, `buildFinSepMapWithCost`.
- `chunkSortedWithCost`: `O(|S|)` finish-time chunking into parts of size `≤ B`.
- `insertFinSep`: single-separator insertion for part splitting in §3.2.

## Main results

- `RangeMinTree.firstKeyGeWithCost_spec`, `roundEndWithCost_spec`.
- `unroundList_eq_unroundEnds`, `simList_end_mem`.
- `chunkSortedWithCost_spec`, `sort_eq_flatMap_finPartIndex`, `finish_lt_of_finPartIndex_lt`.
- `insertFinSep_pairwise`, `finSepRank_insertFinSep`.
-/

public section

namespace Papers.arxiv_2203_14310

universe u v

/-! ### `O(log |P|)` Entry Rounding via `RangeMinTree` -/

section TreeRounding

variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

/-- Smallest key in a `RangeMinTree` that is `≥ x`, returning `(key, visits)` in `≤ height + 1`
visits along a single root-to-leaf path. -/
@[expose] def RangeMinTree.firstKeyGeWithCost (x : α) : RangeMinTree α β → WithTop α × ℕ
  | .empty => (⊤, 1)
  | .leaf k _ => (if x ≤ k then (k : WithTop α) else ⊤, 1)
  | .node _ lo hi _ l r =>
    if hi < x then (⊤, 1)
    else if x ≤ lo then ((lo : WithTop α), 1)
    else
      match l.maxKey? with
      | some lhi =>
        if x ≤ lhi then
          let res := l.firstKeyGeWithCost x
          (res.1, res.2 + 1)
        else
          let res := r.firstKeyGeWithCost x
          (res.1, res.2 + 1)
      | none =>
        let res := r.firstKeyGeWithCost x
        (res.1, res.2 + 1)

theorem RangeMinTree.Valid.head?_keys_eq_minKey? {t : RangeMinTree α β} (hv : t.Valid) :
    (t.toList.map Prod.fst).head? = t.minKey? := by
  induction t with
  | empty => rfl
  | leaf k _ => rfl
  | node _ lo _ _ l _ ihl _ =>
    obtain ⟨hlv, _, _, hlmin, _, _, _⟩ := hv
    have hlne : l.toList ≠ [] := hlv.toList_ne_nil_of_minKey? hlmin
    simp only [RangeMinTree.toList_node, List.map_append, RangeMinTree.minKey?_node]
    have hmap_ne : l.toList.map Prod.fst ≠ [] := by simpa using hlne
    rw [List.head?_append_of_ne_nil _ hmap_ne, ihl hlv, hlmin]

theorem RangeMinTree.Valid.mem_keys_of_maxKey? {t : RangeMinTree α β} (hv : t.Valid) {k : α}
    (hk : t.maxKey? = some k) : k ∈ t.toList.map Prod.fst := by
  induction t generalizing k with
  | empty => cases hk
  | leaf k' _ =>
    simp only [RangeMinTree.maxKey?_leaf, Option.some.injEq] at hk
    subst hk; simp [RangeMinTree.toList_leaf]
  | node _ _ hi _ _ r _ ihr =>
    obtain ⟨_, hrv, _, _, hrmax, _, _⟩ := hv
    simp only [RangeMinTree.maxKey?_node, Option.some.injEq] at hk
    subst hk
    simp only [RangeMinTree.toList_node, List.map_append, List.mem_append]
    exact Or.inr (ihr hrv hrmax)

/-- Exact specification and `O(height)` visit bound for `RangeMinTree.firstKeyGeWithCost`. -/
theorem RangeMinTree.firstKeyGeWithCost_spec (x : α) {t : RangeMinTree α β} (hv : t.Valid) :
    let cands := (t.toList.map Prod.fst).filter (fun k => decide (x ≤ k))
    (t.firstKeyGeWithCost x).1 = (match cands.head? with | none => ⊤ | some k => (k : WithTop α)) ∧
    (t.firstKeyGeWithCost x).2 ≤ t.height + 1 := by
  induction t with
  | empty =>
    simp [RangeMinTree.firstKeyGeWithCost, RangeMinTree.toList_empty, RangeMinTree.height_empty]
  | leaf k v =>
    simp only [RangeMinTree.firstKeyGeWithCost, RangeMinTree.toList_leaf, List.map_cons,
      List.map_nil, List.filter_cons, List.filter_nil, RangeMinTree.height_leaf]
    by_cases hxk : x ≤ k
    · simp [hxk]
    · simp [hxk]
  | node h lo hi m l r ihl ihr =>
    have hv' : (RangeMinTree.node h lo hi m l r).Valid := hv
    obtain ⟨hlv, hrv, hh, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, _⟩ := hv
    obtain ⟨hl_eq, hl_c⟩ := ihl hlv
    obtain ⟨hr_eq, hr_c⟩ := ihr hrv
    have hkeys : (RangeMinTree.node h lo hi m l r).toList.map Prod.fst =
        l.toList.map Prod.fst ++ r.toList.map Prod.fst := by
      simp [RangeMinTree.toList_node]
    have hfilt : ((RangeMinTree.node h lo hi m l r).toList.map Prod.fst).filter
          (fun k => decide (x ≤ k)) =
        (l.toList.map Prod.fst).filter (fun k => decide (x ≤ k)) ++
        (r.toList.map Prod.fst).filter (fun k => decide (x ≤ k)) := by
      rw [hkeys, List.filter_append]
    have hbounds := RangeMinTree.Valid.key_bounds hv' lo hi rfl rfl
    simp only [RangeMinTree.firstKeyGeWithCost, RangeMinTree.height_node]
    by_cases hhi : hi < x
    · simp only [hhi, ↓reduceIte]
      have hnil : ((RangeMinTree.node h lo hi m l r).toList.map Prod.fst).filter
          (fun k => decide (x ≤ k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro k hk
        rw [List.mem_map] at hk
        obtain ⟨p, hp, rfl⟩ := hk
        exact by simp [not_le_of_gt (lt_of_le_of_lt (hbounds p hp).2 hhi)]
      rw [hnil]; exact ⟨rfl, by omega⟩
    · simp only [hhi, ↓reduceIte]
      by_cases hlo : x ≤ lo
      · simp only [hlo, ↓reduceIte]
        have hall : ((RangeMinTree.node h lo hi m l r).toList.map Prod.fst).filter
            (fun k => decide (x ≤ k)) =
            (RangeMinTree.node h lo hi m l r).toList.map Prod.fst := by
          rw [List.filter_eq_self]
          intro k hk
          rw [List.mem_map] at hk
          obtain ⟨p, hp, rfl⟩ := hk
          exact decide_eq_true (le_trans hlo (hbounds p hp).1)
        rw [hall, RangeMinTree.Valid.head?_keys_eq_minKey? hv']
        exact ⟨rfl, by omega⟩
      · simp only [hlo, ↓reduceIte, hlmax]
        by_cases hlhi : x ≤ lhi
        · simp only [hlhi, ↓reduceIte]
          have hlne : (l.toList.map Prod.fst).filter (fun k => decide (x ≤ k)) ≠ [] := by
            intro h0
            have hmem : lhi ∈ (l.toList.map Prod.fst).filter (fun k => decide (x ≤ k)) :=
              List.mem_filter.mpr ⟨hlv.mem_keys_of_maxKey? hlmax, decide_eq_true hlhi⟩
            rw [h0] at hmem; cases hmem
          rw [hfilt, List.head?_append_of_ne_nil _ hlne]
          exact ⟨hl_eq, by omega⟩
        · simp only [hlhi, ↓reduceIte]
          have hlnil : (l.toList.map Prod.fst).filter (fun k => decide (x ≤ k)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro k hk
            rw [List.mem_map] at hk
            obtain ⟨p, hp, rfl⟩ := hk
            have hle_lhi := (hlv.key_bounds lo lhi hlmin hlmax p hp).2
            exact by simp [not_le_of_gt (lt_of_le_of_lt hle_lhi (lt_of_not_ge hlhi))]
          rw [hfilt, hlnil, List.nil_append]
          exact ⟨hr_eq, by omega⟩

end TreeRounding

section RoundEndTree

variable {α : Type} [LinearOrder α]

/-- Compute `roundEnd P t` in `O(log |P|)` visits using the part's 1D start-key tree `t1`. -/
@[expose] def roundEndWithCost (t1 : RangeMinTree α (Interval α)) (t : WithBot α) :
    WithTop α × ℕ :=
  match t with
  | ⊥ =>
    match t1.minKey? with
    | none => (⊤, 1)
    | some k => ((k : WithTop α), 1)
  | (x : α) => t1.firstKeyGeWithCost x

private theorem roundEndWithCost_bot (t1 : RangeMinTree α (Interval α)) :
    roundEndWithCost t1 ⊥ =
      match t1.minKey? with | none => (⊤, 1) | some k => ((k : WithTop α), 1) := rfl

private theorem roundEndWithCost_coe (t1 : RangeMinTree α (Interval α)) (x : α) :
    roundEndWithCost t1 (x : WithBot α) = t1.firstKeyGeWithCost x := rfl

private theorem partStartTree_keys (P : Finset (Interval α)) :
    (buildPartStartTreeWithCost P).1.toList.map Prod.fst =
      (P.image Interval.start).sort (· ≤ ·) := by
  rw [buildPartStartTreeWithCost_fst]
  set xs := (P.image Interval.start).sort (· ≤ ·)
  set pairs := xs.map fun s =>
    (s, listOptMin (((P.filter (fun K => K.start = s)).sort (· ≤ ·)).map some))
  have hpw : pairs.Pairwise (fun p q => p.1 < q.1) := by
    have hsort := Finset.pairwise_sort (P.image Interval.start) (· ≤ ·)
    have hnd := Finset.sort_nodup (P.image Interval.start) (· ≤ ·)
    have hlt : xs.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp hsort i j hi hj hij
      have hne : xs[i] ≠ xs[j] := fun h =>
        absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)) (ne_of_lt hij)
      exact lt_of_le_of_ne hle hne
    exact hlt.map _ fun _ _ h => h
  have htl := (RangeMinTree.build_spec pairs hpw).2.1
  change (RangeMinTree.build pairs).toList.map Prod.fst = xs
  rw [htl]
  simp [pairs, Function.comp_def]

private theorem finset_sort_head?_eq_min' (S : Finset α) :
    (match (S.sort (· ≤ ·)).head? with | none => (⊤ : WithTop α) | some k => (k : WithTop α)) =
      if h : S.Nonempty then (S.min' h : WithTop α) else ⊤ := by
  cases hh : (S.sort (· ≤ ·)).head? with
  | none =>
    have hnil : S.sort (· ≤ ·) = [] := List.head?_eq_none_iff.mp hh
    have hempty : ¬ S.Nonempty := by
      rintro ⟨x, hx⟩
      have hm : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort _).mpr hx
      rw [hnil] at hm; cases hm
    simp [hempty]
  | some k =>
    have hmem_l : k ∈ S.sort (· ≤ ·) := List.mem_of_head? hh
    have hmem : k ∈ S := (Finset.mem_sort _).mp hmem_l
    have hne : S.Nonempty := ⟨k, hmem⟩
    simp only [hne, ↓reduceDIte, WithTop.coe_eq_coe]
    cases hs : S.sort (· ≤ ·) with
    | nil => rw [hs] at hh; cases hh
    | cons a tl =>
      rw [hs, List.head?_cons, Option.some.injEq] at hh
      subst hh
      have hpw := Finset.pairwise_sort S (· ≤ ·)
      rw [hs] at hpw
      have hmin : ∀ y ∈ S, a ≤ y := fun y hy => by
        have hyl : y ∈ a :: tl := hs ▸ (Finset.mem_sort _).mpr hy
        rcases List.mem_cons.mp hyl with rfl | hytl
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpw).1 y hytl
      exact le_antisymm (hmin _ (Finset.min'_mem S hne)) (Finset.min'_le S a hmem)

/-- Exact specification and `O(log |P|)` visit bound for `roundEndWithCost` on `partStartTree`. -/
theorem roundEndWithCost_spec (P : Finset (Interval α)) (t : WithBot α) :
    let t1 := (buildPartStartTreeWithCost P).1
    (roundEndWithCost t1 t).1 = roundEnd P t ∧
    (roundEndWithCost t1 t).2 ≤ Nat.log 2 (P.card + 1) + 3 := by
  obtain ⟨h1v, h1h, _, _⟩ := partStartTree_spec P
  dsimp only
  set t1 := (buildPartStartTreeWithCost P).1
  have hkeys : t1.toList.map Prod.fst = (P.image Interval.start).sort (· ≤ ·) :=
    partStartTree_keys P
  cases t with
  | bot =>
    rw [roundEndWithCost_bot]
    have hfilt : P.filter (fun J => (⊥ : WithBot α) ≤ (J.start : WithBot α)) = P := by
      ext J; simp
    rw [roundEnd_eq_dite, hfilt]
    have hhd : t1.minKey? = ((P.image Interval.start).sort (· ≤ ·)).head? := by
      rw [← h1v.head?_keys_eq_minKey?, hkeys]
    rw [hhd]
    have hm := finset_sort_head?_eq_min' (P.image Interval.start)
    cases h : ((P.image Interval.start).sort (· ≤ ·)).head? <;> simp_all
  | coe x =>
    rw [roundEndWithCost_coe]
    obtain ⟨hf_eq, hf_c⟩ := RangeMinTree.firstKeyGeWithCost_spec x h1v
    refine ⟨?_, by omega⟩
    rw [hf_eq, hkeys]
    have hcands : (P.filter (fun J => (x : WithBot α) ≤ (J.start : WithBot α))).image
          Interval.start =
        (P.image Interval.start).filter (fun s => x ≤ s) := by
      ext s; simp only [Finset.mem_image, Finset.mem_filter, WithBot.coe_le_coe]
      constructor
      · rintro ⟨J, ⟨hJP, hxs⟩, rfl⟩; exact ⟨⟨J, hJP, rfl⟩, hxs⟩
      · rintro ⟨⟨J, hJP, rfl⟩, hxs⟩; exact ⟨J, ⟨hJP, hxs⟩, rfl⟩
    rw [roundEnd_eq_dite]; dsimp only; rw [hcands, ← finset_sort_head?_eq_min']
    have hsort_f : ((P.image Interval.start).filter (fun s => x ≤ s)).sort (· ≤ ·) =
        ((P.image Interval.start).sort (· ≤ ·)).filter (fun s => decide (x ≤ s)) := by
      have hperm : List.Perm (((P.image Interval.start).filter (fun s => x ≤ s)).sort (· ≤ ·))
          (((P.image Interval.start).sort (· ≤ ·)).filter (fun s => decide (x ≤ s))) := by
        rw [List.perm_iff_count]
        intro a
        have hnd1 := Finset.sort_nodup ((P.image Interval.start).filter (fun s => x ≤ s)) (· ≤ ·)
        have hnd2 := (Finset.sort_nodup (P.image Interval.start) (· ≤ ·)).filter
          (fun s => decide (x ≤ s))
        rw [List.Nodup.count hnd1, List.Nodup.count hnd2]
        have hiff : a ∈ ((P.image Interval.start).filter (fun s => x ≤ s)).sort (· ≤ ·) ↔
            a ∈ ((P.image Interval.start).sort (· ≤ ·)).filter (fun s => decide (x ≤ s)) := by
          simp [Finset.mem_sort, Finset.mem_filter]
        by_cases ha : a ∈ ((P.image Interval.start).filter (fun s => x ≤ s)).sort (· ≤ ·)
        · simp [ha, hiff.mp ha]
        · simp [ha, mt hiff.mpr ha]
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        (Finset.pairwise_sort _ _) ((Finset.pairwise_sort _ _).filter _)
    rw [hsort_f]; rfl

end RoundEndTree

/-! ### Computable Unrounding & `simList` Membership -/

section ComputableUnround

variable {α : Type u} [LinearOrder α]

/-- Computable unrounding matching `unroundEnds P eInit sOut` using already-computed rounded
entry keys `uInit = eInit.map (roundEnd P)` in `O(m²)` time. -/
@[expose] def unroundList :
    List (WithTop α) → List (WithBot α) → List (Slot α) → List (WithBot α)
  | u :: us, e :: es, sOut =>
    if Slot.orig u ∈ sOut then
      e :: unroundList us es (sOut.erase (Slot.orig u))
    else
      unroundList us es sOut
  | _, _, sOut =>
    sOut.filterMap fun s =>
      match s with
      | .orig _ => none
      | .real I => some (I.finish : WithBot α)

/-- `unroundList` equals `unroundEnds` whenever `uInit = eInit.map (roundEnd P)`. -/
theorem unroundList_eq_unroundEnds (P : Finset (Interval α)) (eInit : List (WithBot α))
    (sOut : List (Slot α)) :
    unroundList (eInit.map (roundEnd P)) eInit sOut = unroundEnds P eInit sOut := by
  induction eInit generalizing sOut with
  | nil =>
    simp only [List.map_nil, unroundList, unroundEnds_nil]
    congr 1; funext s; cases s <;> rfl
  | cons e es ih =>
    simp only [List.map_cons, unroundList, unroundEnds_cons]
    split_ifs
    · exact congrArg (e :: ·) (ih _)
    · exact ih _

/-- Every end time in `(simList m init L).1` either equals some `init i` or is `K.finish` for some
`K ∈ L`. -/
theorem simList_end_mem {m : ℕ} (init : Fin m → WithBot α) (L : List (Interval α)) :
    ∀ j : Fin m, (∃ i, (simList m init L).1 j = init i) ∨
      ∃ K ∈ L, (simList m init L).1 j = (K.finish : WithBot α) := by
  induction L generalizing init with
  | nil => intro j; exact Or.inl ⟨j, rfl⟩
  | cons I rest ih =>
    intro j
    simp only [simList_cons]
    rcases ih (simStep m init I).1 j with ⟨i, hi⟩ | ⟨K, hK, hKj⟩
    · rw [hi]
      cases h : latestAvailEnd m init I with
      | none => rw [simStep_of_none h]; exact Or.inl ⟨i, rfl⟩
      | some jstar =>
        rw [simStep_of_some h]
        by_cases hij : i = jstar
        · subst hij; simp only [Function.update_self]
          exact Or.inr ⟨I, List.mem_cons_self .., rfl⟩
        · simp only [Function.update_of_ne hij]
          exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨K, List.mem_cons_of_mem I hK, hKj⟩

end ComputableUnround

/-! ### Finish-Time Separator Partition & `O(|S|)` Sorted Chunking -/

section FinSeparatorPartition

variable {α : Type u} [LinearOrder α]

/-- Finish-time part index of `I : Interval α` with respect to strictly increasing separators
`seps : List (Interval α)`: the number of separators `s ∈ seps` with `s ≤ I`. -/
@[expose] def finSepRank : List (Interval α) → Interval α → ℕ
  | [], _ => 0
  | s :: rest, x => if s ≤ x then finSepRank rest x + 1 else 0

theorem finSepRank_le_length (seps : List (Interval α)) (x : Interval α) :
    finSepRank seps x ≤ seps.length := by
  induction seps with
  | nil => exact le_rfl
  | cons s rest ih =>
    simp only [finSepRank, List.length_cons]
    split_ifs <;> omega

/-- Part index in `Fin (seps.length + 1)` under finish-time separators `seps`. -/
@[expose] def finPartIndex (seps : List (Interval α)) (I : Interval α) :
    Fin (seps.length + 1) :=
  ⟨finSepRank seps I, Nat.lt_succ_of_le (finSepRank_le_length seps I)⟩

theorem finSepRank_mono (seps : List (Interval α)) {x y : Interval α} (hxy : x ≤ y) :
    finSepRank seps x ≤ finSepRank seps y := by
  induction seps with
  | nil => exact le_rfl
  | cons s rest ih =>
    simp only [finSepRank]
    split_ifs with h1 h2
    · exact Nat.add_le_add_right ih 1
    · exact absurd (le_trans h1 hxy) h2
    · exact Nat.zero_le _
    · exact le_rfl

theorem finSep_le_of_lt_finSepRank {seps : List (Interval α)}
    (hsort : seps.Pairwise (· < ·)) {x : Interval α} {i : ℕ}
    (hi : i < finSepRank seps x) (hlen : i < seps.length) :
    seps[i]'hlen ≤ x := by
  induction seps generalizing i with
  | nil => simp [finSepRank] at hi
  | cons s rest ih =>
    simp only [finSepRank] at hi
    split_ifs at hi with hsx
    · cases i with
      | zero => exact hsx
      | succ i =>
        exact ih (List.pairwise_cons.mp hsort).2 (by omega) (by simpa using hlen)
    · omega

theorem lt_finSep_of_finSepRank_lt {seps : List (Interval α)}
    (hsort : seps.Pairwise (· < ·)) {x : Interval α}
    (hlt : finSepRank seps x < seps.length) :
    x < seps[finSepRank seps x]'hlt := by
  induction seps with
  | nil => simp at hlt
  | cons s rest ih =>
    simp only [finSepRank] at hlt ⊢
    split_ifs with hsx
    · simp only [hsx, ↓reduceIte] at hlt
      exact ih (List.pairwise_cons.mp hsort).2 (by simpa using hlt)
    · exact lt_of_not_ge hsx

/-- Strict finish-time separation between distinct parts under `DistinctEndpoints S`. -/
theorem lt_of_finPartIndex_lt {seps : List (Interval α)} (hsort : seps.Pairwise (· < ·))
    {I J : Interval α} (h : (finPartIndex seps I).1 < (finPartIndex seps J).1) :
    I < J := by
  have hlt : finSepRank seps I < seps.length := by
    have := finSepRank_le_length seps J; simp only [finPartIndex] at h; omega
  have h1 : I < seps[finSepRank seps I]'hlt := lt_finSep_of_finSepRank_lt hsort hlt
  have h2 : seps[finSepRank seps I]'hlt ≤ J :=
    finSep_le_of_lt_finSepRank hsort h hlt
  exact lt_of_lt_of_le h1 h2

/-- Under `DistinctEndpoints S`, any interval in an earlier finish-time part finishes strictly
before any interval in a later finish-time part. -/
theorem finish_lt_of_finPartIndex_lt {S : Finset (Interval α)} (hd : DistinctEndpoints S)
    {seps : List (Interval α)} (hsort : seps.Pairwise (· < ·))
    {I J : Interval α} (hI : I ∈ S) (hJ : J ∈ S)
    (h : (finPartIndex seps I).1 < (finPartIndex seps J).1) :
    I.finish < J.finish := by
  have hlt : I < J := lt_of_finPartIndex_lt hsort h
  rcases hlt with hf | ⟨hfeq, hst⟩
  · exact hf
  · exact absurd (hd.2.1 I hI J hJ hfeq)
      (fun heq => ne_of_lt hst (congrArg Interval.start heq.symm))

/-- Balanced `StaticMap` separator index for finish-time separators `seps`. -/
@[expose] def FinSepMapValid (seps : List (Interval α)) (m : StaticMap (Interval α) ℕ) : Prop :=
  m.Valid ∧ m.toList = seps.zipIdx ∧ m.height ≤ Nat.log 2 seps.length + 2

/-- Build the balanced finish-time separator index in `O(|seps|)` visits. -/
@[expose] def buildFinSepMapWithCost (seps : List (Interval α)) :
    StaticMap (Interval α) ℕ × ℕ :=
  let pairs := seps.zipIdx
  let res := StaticMap.buildWithCost pairs
  (res.1, res.2 + seps.length + 1)

theorem buildFinSepMapWithCost_spec {seps : List (Interval α)} (hsort : seps.Pairwise (· < ·)) :
    FinSepMapValid seps (buildFinSepMapWithCost seps).1 ∧
    (buildFinSepMapWithCost seps).2 ≤ 3 * seps.length + 2 := by
  have hpw : seps.zipIdx.Pairwise (fun p q => p.1 < q.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_zipIdx] at hi hj
    simp only [List.getElem_zipIdx]
    exact List.pairwise_iff_getElem.mp hsort i j hi hj hij
  obtain ⟨hv, htl, hh, hc⟩ := StaticMap.buildWithCost_spec seps.zipIdx hpw
  rw [List.length_zipIdx] at hh hc
  unfold buildFinSepMapWithCost; dsimp only
  exact ⟨⟨hv, htl, by omega⟩, by omega⟩

/-- Exact `O(log |seps|)` rank lookup via `FinSepMapValid`. -/
theorem FinSepMapValid.rankWithCost_spec {seps : List (Interval α)}
    {m : StaticMap (Interval α) ℕ} (hsort : seps.Pairwise (· < ·))
    (hm : FinSepMapValid seps m) (x : Interval α) :
    (StaticMap.rankWithCost x m).1 = finSepRank seps x ∧
    (StaticMap.rankWithCost x m).2 ≤ Nat.log 2 seps.length + 3 := by
  obtain ⟨hv, htl, hh⟩ := hm
  have hidx : ∀ p q, p ∈ m.toList → q ∈ m.toList → p.1 < q.1 → p.2 < q.2 := by
    intro p q hp hq hlt
    rw [htl] at hp hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zipIdx] at hi hj
    simp only [List.getElem_zipIdx, Nat.zero_add] at hlt ⊢
    by_contra hge
    have hji : j ≤ i := Nat.le_of_not_lt hge
    rcases eq_or_lt_of_le hji with rfl | hlt_ji
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (List.pairwise_iff_getElem.mp hsort j i hj hi hlt_ji)
  obtain ⟨h0, hmax, hc⟩ := StaticMap.rankWithCost_spec x hv hidx
  refine ⟨?_, by omega⟩
  cases hsr : finSepRank seps x with
  | zero =>
    apply h0
    intro p hp
    rw [htl] at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx, Nat.zero_add]
    have h0lt : x < seps[0]'(by omega) := by
      have := lt_finSep_of_finSepRank_lt hsort (x := x) (by omega)
      simpa [hsr] using this
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact h0lt
    · exact lt_trans h0lt (List.pairwise_iff_getElem.mp hsort 0 i (by omega) hi hpos)
  | succ r =>
    have hr_lt : r < seps.length := by
      have := finSepRank_le_length seps x; omega
    apply hmax r
    · refine ⟨(seps[r]'hr_lt, r), ?_, finSep_le_of_lt_finSepRank hsort (by omega) hr_lt, rfl⟩
      rw [htl, List.mem_iff_getElem]
      exact ⟨r, by simpa using hr_lt, by simp⟩
    · intro p hp hpx
      rw [htl] at hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      simp only [List.length_zipIdx] at hi
      simp only [List.getElem_zipIdx, Nat.zero_add] at hpx ⊢
      by_contra hgt
      have hge : r + 1 ≤ i := Nat.lt_of_not_ge hgt
      have hlt_sep : x < seps[r + 1]'(by omega) := by
        have := lt_finSep_of_finSepRank_lt hsort (x := x) (by omega)
        simpa [hsr] using this
      have hsep_le : seps[r + 1]'(by omega) ≤ seps[i]'hi := by
        rcases eq_or_lt_of_le hge with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (List.pairwise_iff_getElem.mp hsort (r + 1) i (by omega) hi hlt)
      exact not_lt_of_ge hpx (lt_of_lt_of_le hlt_sep hsep_le)

/-- Global sorted order of `S` decomposes as the flatMap of the sorted finish-time parts. -/
theorem sort_eq_flatMap_finPartIndex (S : Finset (Interval α)) {seps : List (Interval α)}
    (hsort : seps.Pairwise (· < ·)) :
    S.sort (· ≤ ·) = (List.finRange (seps.length + 1)).flatMap fun j =>
      (S.filter (fun I => finPartIndex seps I = j)).sort (· ≤ ·) := by
  have hperm : List.Perm (S.sort (· ≤ ·)) ((List.finRange (seps.length + 1)).flatMap fun j =>
      (S.filter (fun I => finPartIndex seps I = j)).sort (· ≤ ·)) := by
    rw [List.perm_iff_count]
    intro I
    have hndL := Finset.sort_nodup S (· ≤ ·)
    have hndR : ((List.finRange (seps.length + 1)).flatMap fun j =>
        (S.filter (fun K => finPartIndex seps K = j)).sort (· ≤ ·)).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun j _ => Finset.sort_nodup _ _, ?_⟩
      apply (List.nodup_finRange (seps.length + 1)).pairwise_of_forall_ne
      intro j₁ _ j₂ _ hne K hK1 hK2
      rw [Finset.mem_sort, Finset.mem_filter] at hK1 hK2
      exact hne (hK1.2.symm.trans hK2.2)
    rw [List.Nodup.count hndL, List.Nodup.count hndR]
    have hiff : I ∈ S.sort (· ≤ ·) ↔
        I ∈ (List.finRange (seps.length + 1)).flatMap fun j =>
          (S.filter (fun K => finPartIndex seps K = j)).sort (· ≤ ·) := by
      simp only [Finset.mem_sort, List.mem_flatMap, List.mem_finRange, Finset.mem_filter, true_and]
      exact ⟨fun hI => ⟨finPartIndex seps I, hI, rfl⟩, fun ⟨_, hI, _⟩ => hI⟩
    by_cases hI : I ∈ S.sort (· ≤ ·)
    · simp [hI, hiff.mp hI]
    · simp [hI, mt hiff.mpr hI]
  have hpwR : ((List.finRange (seps.length + 1)).flatMap fun j =>
      (S.filter (fun I => finPartIndex seps I = j)).sort (· ≤ ·)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun j _ => Finset.pairwise_sort _ _, ?_⟩
    apply (List.pairwise_lt_finRange (seps.length + 1)).imp
    intro j₁ j₂ hjlt K₁ hK₁ K₂ hK₂
    rw [Finset.mem_sort, Finset.mem_filter] at hK₁ hK₂
    exact le_of_lt (lt_of_finPartIndex_lt hsort (by rw [hK₁.2, hK₂.2]; exact hjlt))
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort S (· ≤ ·)) hpwR

/-- Fuel-based `O(|xs|)` chunking of a strictly sorted list `xs` into parts of size `≤ B`,
returning `((chunks, seps), visits)`. -/
@[expose] def chunkSortedAux (B : ℕ) : ℕ → List (Interval α) →
    (List (List (Interval α)) × List (Interval α)) × ℕ
  | 0, xs => (([xs], []), 1)
  | fuel + 1, xs =>
    if xs.length ≤ B then
      (([xs], []), xs.length + 1)
    else
      let hd := xs.take B
      match xs.drop B with
      | [] => (([xs], []), xs.length + 1)
      | s :: rest =>
        let res := chunkSortedAux B fuel (s :: rest)
        ((hd :: res.1.1, s :: res.1.2), B + res.2 + 1)

/-- Chunk a strictly sorted list `xs` into parts of size `≤ B` (`1 ≤ B`) in `O(|xs|)` visits. -/
@[expose] def chunkSortedWithCost (B : ℕ) (xs : List (Interval α)) :
    (List (List (Interval α)) × List (Interval α)) × ℕ :=
  chunkSortedAux B xs.length xs

private theorem chunkSortedAux_spec {B : ℕ} (hB : 1 ≤ B) :
    ∀ (fuel : ℕ) (xs : List (Interval α)),
      xs.length ≤ fuel → xs.Pairwise (· < ·) →
      let res := chunkSortedAux B fuel xs
      let chunks := res.1.1
      let seps := res.1.2
      chunks.length = seps.length + 1 ∧
      chunks.flatten = xs ∧
      seps.Pairwise (· < ·) ∧
      (∀ c ∈ chunks, c.length ≤ B) ∧
      seps.length * B ≤ xs.length ∧
      (∀ (j : ℕ) (hj : j < chunks.length) (x : Interval α), x ∈ chunks[j]'hj →
        finSepRank seps x = j) ∧
      res.2 ≤ 3 * xs.length + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hle _
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    refine ⟨rfl, rfl, List.Pairwise.nil,
      fun c hc => by simp only [chunkSortedAux, List.mem_singleton] at hc; subst hc; simp,
      by simp [chunkSortedAux], fun j hj x hx => ?_, by simp [chunkSortedAux]⟩
    simp only [chunkSortedAux, List.length_singleton] at hj
    have hj0 : j = 0 := by omega
    subst hj0; simp [chunkSortedAux] at hx
  | succ fuel ih =>
    intro xs hle hpw
    simp only [chunkSortedAux]
    by_cases hlen : xs.length ≤ B
    · simp only [hlen, ↓reduceIte]
      refine ⟨rfl, by simp, List.Pairwise.nil,
        fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact hlen,
        by simp, fun j hj x _ => ?_, by omega⟩
      simp only [List.length_singleton] at hj
      have hj0 : j = 0 := by omega
      subst hj0; rfl
    · simp only [hlen, ↓reduceIte]
      have hdrop_ne : xs.drop B ≠ [] := by
        intro h0; have :=
          congrArg List.length h0; rw [List.length_drop] at this; simp at this; omega
      obtain ⟨s, rest, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
      simp only [hdrop]
      have hsplit : xs.take B ++ s :: rest = xs := by rw [← hdrop, List.take_append_drop]
      have htlen : (xs.take B).length = B := by rw [List.length_take]; omega
      have hdlen : (s :: rest).length = xs.length - B := by
        rw [← hdrop, List.length_drop]
      have hpw_app := List.pairwise_append.mp (hsplit.symm ▸ hpw)
      have hpw_tl : (s :: rest).Pairwise (· < ·) := hpw_app.2.1
      have hhd_lt_s : ∀ x ∈ xs.take B, x < s :=
        fun x hx => hpw_app.2.2 x hx s (List.mem_cons_self ..)
      have hs_le_tl : ∀ x ∈ s :: rest, s ≤ x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpw_tl).1 x hxr)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (s :: rest) (by omega) hpw_tl
      refine ⟨by simp [h1], by simp [h2, hsplit], ?_, ?_, ?_, ?_, by omega⟩
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, h3⟩
        have hylen : 0 < (chunkSortedAux B fuel (s :: rest)).1.2.length := by
          cases h : (chunkSortedAux B fuel (s :: rest)).1.2 with
          | nil => rw [h] at hy; cases hy
          | cons _ _ => simp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
        have hsr_zero : finSepRank (chunkSortedAux B fuel (s :: rest)).1.2 s = 0 := by
          by_contra hne
          have h0lt : 0 < finSepRank (chunkSortedAux B fuel (s :: rest)).1.2 s :=
            Nat.pos_of_ne_zero hne
          have hsep0 := finSep_le_of_lt_finSepRank h3 h0lt hylen
          have hc0_lt : 0 < (chunkSortedAux B fuel (s :: rest)).1.1.length := by omega
          have h0_ne : (chunkSortedAux B fuel (s :: rest)).1.1[0]'hc0_lt ≠ [] := by
            have hne_s : (s :: rest) ≠ [] := List.cons_ne_nil s rest
            cases fuel with
            | zero => simp at hdlen; omega
            | succ f' =>
              simp only [chunkSortedAux]
              split_ifs
              · simp
              · by_cases h' : (s :: rest).drop B = []
                · simp [h', hne_s]
                · obtain ⟨s', r', hd'⟩ := List.exists_cons_of_ne_nil h'
                  simp only [hd', List.getElem_cons_zero]
                  intro he
                  have := congrArg List.length he
                  rw [List.length_take] at this; simp at this; omega
          obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ h0_ne
          have hz_in : z ∈ s :: rest := by
            rw [← h2]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem hc0_lt, hz⟩
          have hz_rk : finSepRank (chunkSortedAux B fuel (s :: rest)).1.2 z = 0 :=
            h6 0 hc0_lt z hz
          have hz_lt : z < (chunkSortedAux B fuel (s :: rest)).1.2[0]'hylen := by
            have := lt_finSep_of_finSepRank_lt h3 (x := z) (by rw [hz_rk]; exact hylen)
            simpa [hz_rk] using this
          exact not_lt_of_ge (le_trans hsep0 (hs_le_tl z hz_in)) hz_lt
        have h0lt : s < (chunkSortedAux B fuel (s :: rest)).1.2[0]'hylen := by
          have := lt_finSep_of_finSepRank_lt h3 (x := s) (by rw [hsr_zero]; exact hylen)
          simpa [hsr_zero] using this
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact h0lt
        · exact lt_trans h0lt (List.pairwise_iff_getElem.mp h3 0 i hylen hi hpos)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · omega
        · exact h4 c hc'
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · intro j hj x hx
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at hx
          have hxs : x < s := hhd_lt_s x hx
          simp [finSepRank, not_le_of_gt hxs]
        | succ j' =>
          simp only [List.getElem_cons_succ] at hx
          have hx_tl : x ∈ s :: rest := by
            rw [← h2]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem (by simpa using hj), hx⟩
          have hsx : s ≤ x := hs_le_tl x hx_tl
          simp only [finSepRank, hsx, ↓reduceIte]
          exact congrArg (· + 1) (h6 j' (by simpa using hj) x hx)

/-- Exact specification of `chunkSortedWithCost` on `S.sort (· ≤ ·)`. -/
theorem chunkSortedWithCost_spec (S : Finset (Interval α)) {B : ℕ} (hB : 1 ≤ B) :
    let res := chunkSortedWithCost B (S.sort (· ≤ ·))
    let chunks := res.1.1
    let seps := res.1.2
    chunks.length = seps.length + 1 ∧
    chunks.flatten = S.sort (· ≤ ·) ∧
    seps.Pairwise (· < ·) ∧
    seps.length * B ≤ S.card ∧
    (∀ (j : Fin (seps.length + 1)) (hj : j.1 < chunks.length),
      (chunks[j.1]'hj).length ≤ B ∧
      (chunks[j.1]'hj).toFinset = S.filter (fun I => finPartIndex seps I = j)) ∧
    res.2 ≤ 3 * S.card + 1 := by
  have hpw : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
    have h1 := Finset.pairwise_sort S (· ≤ ·)
    have hnd := Finset.sort_nodup S (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : (S.sort (· ≤ ·))[i] ≠ (S.sort (· ≤ ·))[j] := fun h =>
        absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)) (ne_of_lt hij)
      exact lt_of_le_of_ne hle hne
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    chunkSortedAux_spec hB (S.sort (· ≤ ·)).length (S.sort (· ≤ ·)) le_rfl hpw
  have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  unfold chunkSortedWithCost
  refine ⟨h1, h2, h3, by omega, fun j hj => ⟨h4 _ (List.getElem_mem hj), ?_⟩, by omega⟩
  ext I
  simp only [List.mem_toFinset, Finset.mem_filter]
  constructor
  · intro hI
    have hI_flat : I ∈ (chunkSortedAux B (S.sort (· ≤ ·)).length (S.sort (· ≤ ·))).1.1.flatten :=
      List.mem_flatten.mpr ⟨_, List.getElem_mem hj, hI⟩
    rw [h2, Finset.mem_sort] at hI_flat
    exact ⟨hI_flat, Fin.ext (h6 j.1 hj I hI)⟩
  · rintro ⟨hIS, hidx⟩
    have hI_flat : I ∈ (chunkSortedAux B (S.sort (· ≤ ·)).length (S.sort (· ≤ ·))).1.1.flatten := by
      rw [h2, Finset.mem_sort]; exact hIS
    obtain ⟨c, hc_mem, hIc⟩ := List.mem_flatten.mp hI_flat
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc_mem
    have hkj : k = j.1 := by
      have hk_rk := h6 k hk I hIc
      have hj_rk : finSepRank _ I = j.1 := congrArg Fin.val hidx
      exact hk_rk.symm.trans hj_rk
    subst hkj; exact hIc

/-- Insert a finish-time separator `sNew` at index `j` of `seps`. -/
@[expose] def insertFinSep (seps : List (Interval α)) (j : ℕ) (sNew : Interval α) :
    List (Interval α) :=
  seps.take j ++ sNew :: seps.drop j

theorem insertFinSep_length {seps : List (Interval α)} {j : ℕ} (hj : j ≤ seps.length)
    (sNew : Interval α) : (insertFinSep seps j sNew).length = seps.length + 1 := by
  simp only [insertFinSep, List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

theorem insertFinSep_pairwise {seps : List (Interval α)} (hsort : seps.Pairwise (· < ·))
    {j : ℕ} (hj : j ≤ seps.length) {sNew : Interval α}
    (hlo : ∀ (h : 0 < j), seps[j - 1]'(by omega) < sNew)
    (hhi : ∀ (h : j < seps.length), sNew < seps[j]'h) :
    (insertFinSep seps j sNew).Pairwise (· < ·) := by
  have hsplit : seps.take j ++ seps.drop j = seps := List.take_append_drop j seps
  have hpw := List.pairwise_append.mp (hsplit.symm ▸ hsort)
  rw [insertFinSep, List.pairwise_append, List.pairwise_cons]
  refine ⟨hpw.1, ⟨?_, hpw.2.1⟩, ?_⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.length_drop] at hi; rw [List.getElem_drop]
    have h0 := hhi (by omega)
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simpa using h0
    · exact lt_trans h0 (List.pairwise_iff_getElem.mp hsort j (j + i) (by omega) (by omega)
        (by omega))
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi_len : i < seps.length := by rw [List.length_take] at hi; omega
    have hi_j : i < j := by rw [List.length_take] at hi; omega
    rw [List.mem_cons] at hy
    rcases hy with rfl | hyd
    · rw [List.getElem_take]
      have hprev := hlo (by omega)
      rcases eq_or_lt_of_le (show i ≤ j - 1 by omega) with rfl | hlt
      · exact hprev
      · exact lt_trans (List.pairwise_iff_getElem.mp hsort i (j - 1) hi_len (by omega) hlt) hprev
    · exact hpw.2.2 _ hx _ hyd

theorem finSepRank_append {l₁ l₂ : List (Interval α)} {x : Interval α}
    (hsort : (l₁ ++ l₂).Pairwise (· < ·)) :
    finSepRank (l₁ ++ l₂) x =
      if finSepRank l₁ x = l₁.length then l₁.length + finSepRank l₂ x else finSepRank l₁ x := by
  induction l₁ with
  | nil => simp [finSepRank]
  | cons s rest ih =>
    have hsort' : (rest ++ l₂).Pairwise (· < ·) := (List.pairwise_cons.mp hsort).2
    simp only [List.cons_append, finSepRank, List.length_cons]
    by_cases hsx : s ≤ x
    · simp only [hsx, ↓reduceIte]
      rw [ih hsort']
      by_cases hlen : finSepRank rest x = rest.length
      · simp only [hlen, ↓reduceIte]; omega
      · have hne : finSepRank rest x + 1 ≠ rest.length + 1 := by omega
        simp only [hlen, hne, ↓reduceIte]
    · simp only [hsx, ↓reduceIte]
      have hne : (0 : ℕ) ≠ rest.length + 1 := by omega
      simp only [hne, ↓reduceIte]

/-- Exact effect of inserting a finish-time separator `sNew` at index `j` on `finSepRank`. -/
theorem finSepRank_insertFinSep {seps : List (Interval α)} (hsort : seps.Pairwise (· < ·))
    {j : ℕ} (hj : j ≤ seps.length) {sNew : Interval α}
    (hlo : ∀ (h : 0 < j), seps[j - 1]'(by omega) < sNew)
    (hhi : ∀ (h : j < seps.length), sNew < seps[j]'h) (x : Interval α) :
    finSepRank (insertFinSep seps j sNew) x =
      if finSepRank seps x < j then finSepRank seps x
      else if finSepRank seps x = j then (if sNew ≤ x then j + 1 else j)
      else finSepRank seps x + 1 := by
  have hsort' := insertFinSep_pairwise hsort hj hlo hhi
  have hsplit : seps.take j ++ seps.drop j = seps := List.take_append_drop j seps
  have hlen_t : (seps.take j).length = j := by rw [List.length_take]; omega
  have hsr_orig : finSepRank seps x =
      if finSepRank (seps.take j) x = j then j + finSepRank (seps.drop j) x
      else finSepRank (seps.take j) x := by
    have := finSepRank_append (x := x) (hsplit.symm ▸ hsort)
    rwa [hsplit, hlen_t] at this
  have hsr_new : finSepRank (insertFinSep seps j sNew) x =
      if finSepRank (seps.take j) x = j then j + finSepRank (sNew :: seps.drop j) x
      else finSepRank (seps.take j) x := by
    have := finSepRank_append (x := x) hsort'
    rwa [hlen_t] at this
  have hle_t : finSepRank (seps.take j) x ≤ j := by
    have := finSepRank_le_length (seps.take j) x; omega
  rw [hsr_new, hsr_orig]
  by_cases ht : finSepRank (seps.take j) x = j
  · simp only [ht, ↓reduceIte, finSepRank]
    by_cases hd : finSepRank (seps.drop j) x = 0
    · simp only [hd, add_zero, lt_irrefl, ↓reduceIte]
      split_ifs <;> omega
    · have hgt : 0 < finSepRank (seps.drop j) x := Nat.pos_of_ne_zero hd
      have hdrop_ne : seps.drop j ≠ [] := by
        intro h; rw [h] at hgt; simp [finSepRank] at hgt
      have hjlt : j < seps.length := by
        by_contra h; exact hdrop_ne (List.drop_eq_nil_of_le (Nat.le_of_not_lt h))
      have hfirst : seps[j]'hjlt ≤ x := by
        have hdrop_eq : seps.drop j = seps[j]'hjlt :: seps.drop (j + 1) :=
          List.drop_eq_getElem_cons hjlt
        rw [hdrop_eq, finSepRank] at hgt
        split_ifs at hgt with h
        · exact h
        · omega
      have hsx : sNew ≤ x := le_of_lt (lt_of_lt_of_le (hhi hjlt) hfirst)
      simp only [hsx, ↓reduceIte]
      split_ifs <;> omega
  · have hlt : finSepRank (seps.take j) x < j := by omega
    simp only [ht, ↓reduceIte, hlt]

end FinSeparatorPartition

end Papers.arxiv_2203_14310
