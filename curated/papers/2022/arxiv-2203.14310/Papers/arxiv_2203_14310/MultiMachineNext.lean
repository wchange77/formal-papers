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

public import Papers.arxiv_2203_14310.MultiMachineSlot
public import Papers.arxiv_2203_14310.RangeTree2D
public import Papers.arxiv_2203_14310.EpochPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Machine `NextG` Queries & Two-Machine Greedy State Classification (§3, §3.1)

This module formalizes:

1. **`NextG` (`prop:next_greedy_state`, `main.tex:800-818`)**: `nextGreedyStateWithCost` computes
   the next accepted interval and greedy state in `O(m * log² |P|)` visits via static 1D and 2D
   range-minimum trees (`RangeMinTree`, `RangeTree2D`).
2. **Two-machine state classification (`lemma:two-machine-cases`, `main.tex:967-1014`)**:
   inductive preservation of forms `(a)`, `(b)`, `(c)` across all 7 transitions
   `(aa)`, `(ab)`, `(ac)`, `(ba)`, `(bb)`, `(ca)`, `(cb)`.

## Main definitions

- `stateMaxReal`, `partTail`, `nextAcceptedInPart`, `nextGreedyState`.
- `buildPartNextTreeWithCost`, `buildPartStartTreeWithCost`, `querySlotNextWithCost`,
  `nextGreedyStateWithCost`.
- `TwoMachineForm`.

## Main results

- `partStartTree_spec`, `partNextTree_spec`, `prop_next_greedy_state`.
- `lemma_two_machine_cases`.
-/

public section

namespace Papers.arxiv_2203_14310

universe u

/-! ### `NextG` (`prop:next_greedy_state`, `main.tex:800-818`) -/

section NextGreedyState

variable {α : Type} [LinearOrder α]

/-- Canonical finish-time cutoff for a nonempty greedy state `G`: `none` if all entries are `orig`,
otherwise `some I_max` where `real I_max` is the maximum entry of `G`. -/
@[expose] def stateMaxReal {m : ℕ} (_hm : 1 ≤ m) (G : Fin m → Slot α) : Option (Interval α) :=
  match listArgmax G (List.finRange m) with
  | some j =>
    match G j with
    | .orig _ => none
    | .real I => some I
  | none => none

/-- Expand `stateMaxReal` via `listArgmax G (List.finRange m)`. -/
theorem stateMaxReal_eq {m : ℕ} (hm : 1 ≤ m) (G : Fin m → Slot α) :
    stateMaxReal hm G =
      match listArgmax G (List.finRange m) with
      | some j => match G j with | .orig _ => none | .real I => some I
      | none => none := rfl

/-- The remaining intervals of part `P` strictly after `stateMaxReal G`. -/
@[expose] def partTail (P : Finset (Interval α)) {m : ℕ} (hm : 1 ≤ m)
    (G : Fin m → Slot α) : List (Interval α) :=
  match stateMaxReal hm G with
  | none => P.sort (· ≤ ·)
  | some Imax => (P.filter (fun K => Imax < K)).sort (· ≤ ·)

/-- `partTail` when `stateMaxReal = none`. -/
theorem partTail_of_none (P : Finset (Interval α)) {m : ℕ} {hm : 1 ≤ m} {G : Fin m → Slot α}
    (h : stateMaxReal hm G = none) : partTail P hm G = P.sort (· ≤ ·) := by
  simp [partTail, h]

/-- `partTail` when `stateMaxReal = some Imax`. -/
theorem partTail_of_some (P : Finset (Interval α)) {m : ℕ} {hm : 1 ≤ m} {G : Fin m → Slot α}
    {Imax : Interval α} (h : stateMaxReal hm G = some Imax) :
    partTail P hm G = (P.filter (fun K => Imax < K)).sort (· ≤ ·) := by
  simp [partTail, h]

/-- Semantic next accepted interval after `G` in `P`. -/
@[expose] def nextAcceptedInPart (P : Finset (Interval α)) {m : ℕ} (hm : 1 ≤ m)
    (G : Fin m → Slot α) : Option (Interval α) :=
  ((partTail P hm G).filter (fun K => decide (∃ j : Fin m, Slot.avail (G j) K))).head?

/-- Expand `nextAcceptedInPart` as the head of available intervals in `partTail`. -/
theorem nextAcceptedInPart_eq (P : Finset (Interval α)) {m : ℕ} (hm : 1 ≤ m)
    (G : Fin m → Slot α) :
    nextAcceptedInPart P hm G =
      ((partTail P hm G).filter (fun K => decide (∃ j : Fin m, Slot.avail (G j) K))).head? := rfl

/-- Semantic `NextG(G)` (`main.tex:808-809`): replaces the latest-busy available slot of `G` with
`real I_next`, returning `none` if no further interval in `partTail P hm G` can be accepted. -/
@[expose] def nextGreedyState (P : Finset (Interval α)) {m : ℕ} (hm : 1 ≤ m)
    (G : Fin m → Slot α) : Option (Interval α × (Fin m → Slot α)) :=
  match nextAcceptedInPart P hm G with
  | none => none
  | some K => some (K, (slotStep m G K).1)

/-- `nextGreedyState = none` iff `nextAcceptedInPart = none`. -/
theorem nextGreedyState_eq_none_iff {P : Finset (Interval α)} {m : ℕ} {hm : 1 ≤ m}
    {G : Fin m → Slot α} :
    nextGreedyState P hm G = none ↔ nextAcceptedInPart P hm G = none := by
  unfold nextGreedyState
  cases nextAcceptedInPart P hm G <;> simp

/-- `nextGreedyState = some (K, G')` iff `nextAcceptedInPart = some K` and
`G' = (slotStep m G K).1`. -/
theorem nextGreedyState_eq_some_iff {P : Finset (Interval α)} {m : ℕ} {hm : 1 ≤ m}
    {G G' : Fin m → Slot α} {K : Interval α} :
    nextGreedyState P hm G = some (K, G') ↔
      nextAcceptedInPart P hm G = some K ∧ G' = (slotStep m G K).1 := by
  unfold nextGreedyState
  cases nextAcceptedInPart P hm G with
  | none => simp
  | some K' =>
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- Build the 2D quadrant-min tree over `(K.start, K.finish, K)` (sorted by `K.start`) for part
`P` in `O(|P| log² |P|)` visits, supporting `O(log² |P|)` next-accepted-interval queries. -/
@[expose] def buildPartNextTreeWithCost (P : Finset (Interval α)) :
    RangeTree2D α α (Interval α) × ℕ :=
  let pts := ((P.image StartOrd.mk).sort (· ≤ ·)).map fun s => (s.val.start, s.val.finish, s.val)
  RangeTree2D.buildWithCost pts

/-- Build a 1D static range-min tree over `(K.start, K)` for `partTail` when `stateMaxReal = none`
(`O(|P| log |P|)` visits). -/
@[expose] def buildPartStartTreeWithCost (P : Finset (Interval α)) :
    RangeMinTree α (Interval α) × ℕ :=
  let xs := (P.image Interval.start).sort (· ≤ ·)
  let pairs := xs.map fun s =>
    (s, listOptMin (((P.filter (fun K => K.start = s)).sort (· ≤ ·)).map some))
  let res := RangeMinTree.buildWithCost pairs
  (res.1, res.2 + P.card * (Nat.log 2 (P.card + 1) + 1))

/-- Explicit expansion of `(buildPartStartTreeWithCost P).1`. -/
theorem buildPartStartTreeWithCost_fst (P : Finset (Interval α)) :
    (buildPartStartTreeWithCost P).1 =
      (RangeMinTree.buildWithCost
        (((P.image Interval.start).sort (· ≤ ·)).map fun s =>
          (s, listOptMin (((P.filter (fun K => K.start = s)).sort (· ≤ ·)).map some)))).1 := rfl

/-- Query the earliest interval in `partTail P hm G` compatible with a single slot `s` using the
2D and 1D part range trees (`O(log² |P|)` visits). -/
@[expose] def querySlotNextWithCost (t2 : RangeTree2D α α (Interval α))
    (t1 : RangeMinTree α (Interval α)) (maxReal : Option (Interval α)) (s : Slot α) :
    Option (Interval α) × ℕ :=
  match s with
  | .orig ⊤ => (none, 1)
  | .orig (some u) =>
    match maxReal with
    | none => RangeMinTree.suffixMinGe u t1
    | some Imax => RangeTree2D.quadrantMinGeGt u Imax.finish t2
  | .real I =>
    match maxReal with
    | none => RangeMinTree.suffixMinGe I.finish t1
    | some Imax => RangeTree2D.quadrantMinGeGt I.finish Imax.finish t2

/-- Compute `nextAcceptedInPart` and `NextG(G)` in `O(m * log² |P|)` visits by querying
`querySlotNextWithCost` for each machine `j : Fin m` and taking the minimum accepted interval
(`main.tex:810-818`). -/
@[expose] def nextGreedyStateWithCost (t2 : RangeTree2D α α (Interval α))
    (t1 : RangeMinTree α (Interval α)) {m : ℕ} (hm : 1 ≤ m) (G : Fin m → Slot α) :
    Option (Interval α × (Fin m → Slot α)) × ℕ :=
  let maxReal := stateMaxReal hm G
  let scan := (List.finRange m).foldl
    (fun (acc : Option (Interval α) × ℕ) j =>
      let q := querySlotNextWithCost t2 t1 maxReal (G j)
      let best := match acc.1, q.1 with
        | none, o => o
        | o, none => o
        | some a, some b => some (min a b)
      (best, acc.2 + q.2 + 1))
    (none, m + 1)
  match scan.1 with
  | none => (none, scan.2)
  | some K => (some (K, (slotStep m G K).1), scan.2 + m + 1)

private theorem listOptMin_eq_filter_min {L : List (Interval α)} (hsort : L.Pairwise (· ≤ ·))
    (p : Interval α → Bool) :
    listOptMin ((L.filter p).map some) = (L.filter p).head? := by
  have hp : (L.filter p).Pairwise (· ≤ ·) := hsort.filter p
  cases h : L.filter p with
  | nil => rfl
  | cons a tl =>
    rw [h] at hp
    obtain ⟨ha, _⟩ := List.pairwise_cons.mp hp
    simp only [List.map_cons, List.head?_cons]
    have hfold : ∀ (ts : List (Interval α)), (∀ x ∈ ts, a ≤ x) →
        listOptMin (some a :: ts.map some) = some a := by
      intro ts
      induction ts with
      | nil => intro _; rfl
      | cons b bs ihb =>
        intro hts
        simp only [List.map_cons, listOptMin_cons]
        have hab : a ≤ b := hts b (List.mem_cons_self ..)
        have hih := ihb (fun x hx => hts x (List.mem_cons_of_mem b hx))
        rw [listOptMin_cons] at hih
        rw [← optMin_assoc, show optMin (some a) (some b) = some a from by
          simp [optMin_some_some, min_eq_left hab]]
        exact hih
    exact hfold tl ha

private theorem listOptMin_perm_eq {l₁ l₂ : List (Option (Interval α))}
    (h : (l₁ : Multiset (Option (Interval α))) = (l₂ : Multiset (Option (Interval α)))) :
    listOptMin l₁ = listOptMin l₂ := by
  have hgen : ∀ {a b : List (Option (Interval α))}, a.Perm b → listOptMin a = listOptMin b := by
    intro a b hp
    induction hp with
    | nil => rfl
    | cons x _ ih => simp only [listOptMin_cons, ih]
    | swap x y l =>
      simp only [listOptMin_cons]
      rw [← optMin_assoc, optMin_comm y x, optMin_assoc]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  exact hgen (Multiset.coe_eq_coe.mp h)

theorem partStartTree_spec (P : Finset (Interval α)) :
    let res := buildPartStartTreeWithCost P
    res.1.Valid ∧
    res.1.height ≤ Nat.log 2 (P.card + 1) + 2 ∧
    (∀ u : α, (RangeMinTree.suffixMinGe u res.1).1 =
      ((P.sort (· ≤ ·)).filter (fun K => decide (u ≤ K.start))).head?) ∧
    res.2 ≤ 10 * (P.card + 1) * (Nat.log 2 (P.card + 1) + 2) := by
  unfold buildPartStartTreeWithCost
  set xs := (P.image Interval.start).sort (· ≤ ·)
  set pairs := xs.map fun s =>
    (s, listOptMin (((P.filter (fun K => K.start = s)).sort (· ≤ ·)).map some))
  have hpw_xs : xs.Pairwise (· < ·) := by
    have h1 := Finset.pairwise_sort (P.image Interval.start) (· ≤ ·)
    have hnd := Finset.sort_nodup (P.image Interval.start) (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : xs[i] ≠ xs[j] := fun heq =>
        absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)) (ne_of_lt hij)
      exact lt_of_le_of_ne hle hne
  have hpw_p : pairs.Pairwise (fun p q => p.1 < q.1) := by
    rw [List.pairwise_map]
    exact hpw_xs
  have hbuilt := RangeMinTree.build_spec pairs hpw_p
  have hh_bd := RangeMinTree.height_build_le pairs
  have hc_bd := RangeMinTree.buildVisits_le pairs
  have hplen : pairs.length ≤ P.card := by
    rw [List.length_map, Finset.length_sort]
    exact Finset.card_image_le
  refine ⟨hbuilt.1, ?_, fun u => ?_, ?_⟩
  · have hlog : Nat.log 2 pairs.length ≤ Nat.log 2 (P.card + 1) :=
      Nat.log_mono_right (by omega)
    change (RangeMinTree.build pairs).height ≤ _
    omega
  · obtain ⟨hs1, _⟩ := RangeMinTree.suffixMinGe_spec u hbuilt.1
    change (RangeMinTree.suffixMinGe u (RangeMinTree.build pairs)).1 = _
    rw [hs1, hbuilt.2.1, ← listOptMin_eq_filter_min (Finset.pairwise_sort P (· ≤ ·))]
    have h1 : RangeMinTree.filterOptMin (u ≤ ·) pairs =
        listOptMin ((xs.filter (fun s => decide (u ≤ s))).flatMap fun s =>
          ((P.filter (fun K => K.start = s)).sort (· ≤ ·)).map some) := by
      clear hs1 hbuilt
      have haux : ∀ (l : List α),
          RangeMinTree.filterOptMin (u ≤ ·) (l.map fun s =>
            (s, listOptMin (((P.filter (fun K => K.start = s)).sort (· ≤ ·)).map some))) =
          listOptMin ((l.filter (fun s => decide (u ≤ s))).flatMap fun s =>
            ((P.filter (fun K => K.start = s)).sort (· ≤ ·)).map some) := by
        intro l
        induction l with
        | nil => rfl
        | cons s tl ih =>
          simp only [List.map_cons, RangeMinTree.filterOptMin_eq_listOptMin, List.filter_cons]
          by_cases hus : u ≤ s
          · simp only [hus, ↓reduceIte, decide_true, List.flatMap_cons, listOptMin_append,
              List.map_cons, listOptMin_cons]
            rw [← ih]; rfl
          · simp only [hus, decide_false]
            exact ih
      exact haux xs
    rw [h1]
    apply listOptMin_perm_eq
    have hnd1 : ((xs.filter (fun s => decide (u ≤ s))).flatMap fun s =>
        ((P.filter (fun K => K.start = s)).sort (· ≤ ·)).map some).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun s _ => (Finset.sort_nodup _ _).map (fun _ _ h => Option.some.inj h), ?_⟩
      refine ((Finset.sort_nodup _ _).filter _).imp_of_mem fun {s₁ s₂} _ _ hne a ha hb => ?_
      rw [List.mem_map] at ha hb
      obtain ⟨K₁, hK₁, rfl⟩ := ha
      obtain ⟨K₂, hK₂, heq2⟩ := hb
      cases heq2
      rw [Finset.mem_sort, Finset.mem_filter] at hK₁ hK₂
      exact hne (hK₁.2.symm.trans hK₂.2)
    have hnd2 : (((P.sort (· ≤ ·)).filter (fun K => decide (u ≤ K.start))).map some).Nodup :=
      ((Finset.sort_nodup P (· ≤ ·)).filter _).map (fun _ _ h => Option.some.inj h)
    have hmem_eq : ∀ y,
        y ∈ ((xs.filter (fun s => decide (u ≤ s))).flatMap fun s =>
          ((P.filter (fun K => K.start = s)).sort (· ≤ ·)).map some) ↔
        y ∈ ((P.sort (· ≤ ·)).filter (fun K => decide (u ≤ K.start))).map some := by
      intro y
      simp only [List.mem_flatMap, List.mem_filter, List.mem_map, Finset.mem_sort,
        Finset.mem_filter, decide_eq_true_eq, xs, Finset.mem_image]
      constructor
      · rintro ⟨s, ⟨⟨_, _, _⟩, hus⟩, K, ⟨hKP, rfl⟩, rfl⟩
        exact ⟨K, ⟨hKP, hus⟩, rfl⟩
      · rintro ⟨K, ⟨hKP, huK⟩, rfl⟩
        exact ⟨K.start, ⟨⟨K, hKP, rfl⟩, huK⟩, K, ⟨hKP, rfl⟩, rfl⟩
    exact Multiset.coe_eq_coe.mpr ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hmem_eq)
  · change RangeMinTree.buildVisits pairs + P.card * (Nat.log 2 (P.card + 1) + 1) ≤ _
    have hlog : Nat.log 2 (P.card + 1) + 1 ≤ Nat.log 2 (P.card + 1) + 2 := by omega
    nlinarith only [hc_bd, hplen, hlog]

theorem partNextTree_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P) :
    let res := buildPartNextTreeWithCost P
    res.1.Valid ∧
    res.1.height ≤ Nat.log 2 (P.card + 1) + 2 ∧
    res.1.toList.length = P.card ∧
    (∀ (u : α) (Imax : Interval α), Imax ∈ P →
      (RangeTree2D.quadrantMinGeGt u Imax.finish res.1).1 =
        (((P.filter (fun K => Imax < K)).sort (· ≤ ·)).filter
          (fun K => decide (u ≤ K.start))).head?) ∧
    res.2 ≤ 20 * (P.card + 1) * (Nat.log 2 (P.card + 1) + 4) ^ 2 := by
  unfold buildPartNextTreeWithCost
  set ss := (P.image StartOrd.mk).sort (· ≤ ·)
  set pts := ss.map fun s => (s.val.start, s.val.finish, s.val)
  have hlen_ss : ss.length = P.card := by
    rw [Finset.length_sort]
    exact Finset.card_image_of_injective P (fun _ _ h => by cases h; rfl)
  have hlen_pts : pts.length = P.card := by simp [pts, hlen_ss]
  have hpw_pts : pts.Pairwise (fun p q => p.1 < q.1) := by
    rw [List.pairwise_map]
    have h1 := Finset.pairwise_sort (P.image StartOrd.mk) (· ≤ ·)
    have hnd := Finset.sort_nodup (P.image StartOrd.mk) (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : ss[i] ≠ ss[j] := fun heq =>
        absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)) (ne_of_lt hij)
      have hlt : ss[i] < ss[j] := lt_of_le_of_ne hle hne
      have him : ss[i].val ∈ P := by
        have hm := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
        rw [Finset.mem_image] at hm; obtain ⟨K, hKP, hKeq⟩ := hm; rw [← hKeq]; exact hKP
      have hjm : ss[j].val ∈ P := by
        have hm := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
        rw [Finset.mem_image] at hm; obtain ⟨K, hKP, hKeq⟩ := hm; rw [← hKeq]; exact hKP
      rcases hlt with hslt | ⟨hseq, _⟩
      · exact hslt
      · exact absurd (by cases ss[i]; cases ss[j]; simp_all [hd.1 _ him _ hjm hseq]) hne
  have hbuilt := RangeTree2D.build_spec pts hpw_pts
  have hh_bd := RangeTree2D.height_build_le pts
  have hc_bd := RangeTree2D.buildVisits_le pts hpw_pts
  refine ⟨hbuilt.1, ?_, ?_, fun u Imax hImax => ?_, ?_⟩
  · have hlog : Nat.log 2 pts.length ≤ Nat.log 2 (P.card + 1) :=
      Nat.log_mono_right (by omega)
    change (RangeTree2D.build pts).height ≤ _
    omega
  · change (RangeTree2D.build pts).toList.length = P.card
    rw [hbuilt.2.1, hlen_pts]
  · obtain ⟨hq1, _⟩ := RangeTree2D.quadrantMinGeGt_spec u Imax.finish hbuilt.1
    change (RangeTree2D.quadrantMinGeGt u Imax.finish (RangeTree2D.build pts)).1 = _
    rw [hq1, hbuilt.2.1, ← listOptMin_eq_filter_min (Finset.pairwise_sort _ (· ≤ ·))]
    apply listOptMin_perm_eq
    have hnd_ss : ss.Nodup := Finset.sort_nodup _ _
    have hnd1 : ((pts.filter (fun p => decide (u ≤ p.1 ∧ Imax.finish < p.2.1))).map
        (fun p => some p.2.2)).Nodup := by
      have hmap_eq : (pts.filter (fun p => decide (u ≤ p.1 ∧ Imax.finish < p.2.1))).map
          (fun p => some p.2.2) =
        (ss.filter (fun s => decide (u ≤ s.val.start ∧ Imax.finish < s.val.finish))).map
          (fun s => some s.val) := by
        simp [pts, List.filter_map, List.map_map, Function.comp_def]
      rw [hmap_eq]
      exact (hnd_ss.filter _).map fun a b h => by
        cases a; cases b; simp only [Option.some.injEq] at h; subst h; rfl
    have hnd2 : ((((P.filter (fun K => Imax < K)).sort (· ≤ ·)).filter
        (fun K => decide (u ≤ K.start))).map some).Nodup :=
      ((Finset.sort_nodup _ _).filter _).map (fun _ _ h => Option.some.inj h)
    have hmem_iff : ∀ x, x ∈ (pts.filter (fun p => decide (u ≤ p.1 ∧ Imax.finish < p.2.1))).map
        (fun p => some p.2.2) ↔
      x ∈ (((P.filter (fun K => Imax < K)).sort (· ≤ ·)).filter
        (fun K => decide (u ≤ K.start))).map some := by
      intro x
      simp only [pts, ss, List.mem_map, List.mem_filter, Finset.mem_sort, Finset.mem_filter,
        Finset.mem_image, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨⟨s, ⟨K, hKP, rfl⟩, rfl⟩, huK, hfK⟩, rfl⟩
        exact ⟨K, ⟨⟨hKP, (hd.lt_iff_finish_lt hImax hKP).mpr hfK⟩, huK⟩, rfl⟩
      · rintro ⟨K, ⟨⟨hKP, hlt⟩, huK⟩, rfl⟩
        exact ⟨(K.start, K.finish, K),
          ⟨⟨StartOrd.mk K, ⟨K, hKP, rfl⟩, rfl⟩, huK,
            (hd.lt_iff_finish_lt hImax hKP).mp hlt⟩, rfl⟩
    exact Multiset.coe_eq_coe.mpr ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hmem_iff)
  · change RangeTree2D.buildVisits pts ≤ _
    have hlog : Nat.log 2 pts.length ≤ Nat.log 2 (P.card + 1) :=
      Nat.log_mono_right (by omega)
    set L := Nat.log 2 (P.card + 1) + 4
    have h1 : Nat.log 2 pts.length + 2 ≤ L := by omega
    have h2 : 4 * pts.length * (Nat.log 2 pts.length + 4) + 2 ≤ 6 * (P.card + 1) * L := by
      have ha : pts.length ≤ P.card + 1 := by omega
      have hb : Nat.log 2 pts.length + 4 ≤ L := by omega
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 4 ha) hb
      have hL4 : 4 ≤ L := by omega
      nlinarith only [hm, hL4]
    have hm := Nat.mul_le_mul h1 h2
    calc RangeTree2D.buildVisits pts
        ≤ (Nat.log 2 pts.length + 2) * (4 * pts.length * (Nat.log 2 pts.length + 4) + 2) := hc_bd
      _ ≤ L * (6 * (P.card + 1) * L) := hm
      _ = 6 * (P.card + 1) * L ^ 2 := by ring
      _ ≤ 20 * (P.card + 1) * L ^ 2 := by
        have hnn : 0 ≤ (P.card + 1) * L ^ 2 := Nat.zero_le _
        nlinarith only [hnn]

/-- **Corollary (`prop:next_greedy_state`, `main.tex:815-818`)**: Using the static 2D and 1D range
trees built for part `P` (`buildPartNextTreeWithCost`, `buildPartStartTreeWithCost`),
`nextGreedyStateWithCost` computes `NextG(G)` exactly in `O(m * log² |P|)` visits for any
greedy state `G` whose `real` entries lie in `P`. -/
theorem prop_next_greedy_state {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {m : ℕ} (hm : 1 ≤ m) (G : Fin m → Slot α)
    (hG_in : ∀ j I, G j = .real I → I ∈ P) :
    let t2 := (buildPartNextTreeWithCost P).1
    let t1 := (buildPartStartTreeWithCost P).1
    let res := nextGreedyStateWithCost t2 t1 hm G
    res.1 = nextGreedyState P hm G ∧
    res.2 ≤ 30 * m * (Nat.log 2 (P.card + 1) + 5) ^ 2 + 2 := by
  obtain ⟨h2v, h2h, h2len, h2q, _⟩ := partNextTree_spec hd
  obtain ⟨h1v, h1h, h1q, _⟩ := partStartTree_spec P
  set t2 := (buildPartNextTreeWithCost P).1
  set t1 := (buildPartStartTreeWithCost P).1
  set maxReal := stateMaxReal hm G
  have hmaxReal_mem : ∀ Imax, maxReal = some Imax → Imax ∈ P := by
    intro Imax hmax
    unfold maxReal stateMaxReal at hmax
    cases harg : listArgmax G (List.finRange m) with
    | none => rw [harg] at hmax; cases hmax
    | some j =>
      rw [harg] at hmax; dsimp only at hmax
      cases hGj : G j with
      | orig _ => rw [hGj] at hmax; cases hmax
      | real I =>
        rw [hGj] at hmax; cases hmax
        exact hG_in j Imax hGj
  have hq_slot : ∀ j : Fin m,
      let q := querySlotNextWithCost t2 t1 maxReal (G j)
      q.1 = ((partTail P hm G).filter (fun K => decide (Slot.avail (G j) K))).head? ∧
      q.2 ≤ (Nat.log 2 (P.card + 1) + 5) ^ 2 := by
    intro j
    have hL : 1 ≤ Nat.log 2 (P.card + 1) + 5 := by omega
    have hLsq : Nat.log 2 (P.card + 1) + 5 ≤ (Nat.log 2 (P.card + 1) + 5) ^ 2 := by
      nlinarith only [hL]
    cases hGj : G j with
    | orig u =>
      cases u with
      | top =>
        refine ⟨?_, by simp [querySlotNextWithCost]; nlinarith only [hL, hLsq]⟩
        simp only [querySlotNextWithCost, Slot.avail_orig, top_le_iff, WithTop.coe_ne_top,
          decide_false]
        rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp)]
        rfl
      | coe a =>
        cases hmr : maxReal with
        | none =>
          have hmr' : stateMaxReal hm G = none := hmr
          simp only [querySlotNextWithCost, partTail, hmr']
          obtain ⟨_, hs2⟩ := RangeMinTree.suffixMinGe_spec a h1v
          refine ⟨by simpa [Slot.avail_orig] using h1q a, by omega⟩
        | some Imax =>
          have hmr' : stateMaxReal hm G = some Imax := hmr
          simp only [querySlotNextWithCost, partTail, hmr']
          obtain ⟨_, hq2⟩ := RangeTree2D.quadrantMinGeGt_spec a Imax.finish h2v
          refine ⟨by simpa [Slot.avail_orig] using h2q a Imax (hmaxReal_mem Imax hmr), ?_⟩
          have hlog2 : Nat.log 2 t2.toList.length ≤ Nat.log 2 (P.card + 1) :=
            Nat.log_mono_right (by omega)
          have h1 : t2.height + 1 ≤ Nat.log 2 (P.card + 1) + 5 := by omega
          have h2 : Nat.log 2 t2.toList.length + 5 ≤ Nat.log 2 (P.card + 1) + 5 := by omega
          have hm12 := Nat.mul_le_mul h1 h2
          nlinarith only [hq2, hm12]
    | real I =>
      cases hmr : maxReal with
      | none =>
        have hmr' : stateMaxReal hm G = none := hmr
        simp only [querySlotNextWithCost, partTail, hmr']
        obtain ⟨_, hs2⟩ := RangeMinTree.suffixMinGe_spec I.finish h1v
        refine ⟨by simpa [Slot.avail_real] using h1q I.finish, by omega⟩
      | some Imax =>
        have hmr' : stateMaxReal hm G = some Imax := hmr
        simp only [querySlotNextWithCost, partTail, hmr']
        obtain ⟨_, hq2⟩ := RangeTree2D.quadrantMinGeGt_spec I.finish Imax.finish h2v
        refine ⟨by simpa [Slot.avail_real] using h2q I.finish Imax (hmaxReal_mem Imax hmr), ?_⟩
        have hlog2 : Nat.log 2 t2.toList.length ≤ Nat.log 2 (P.card + 1) :=
          Nat.log_mono_right (by omega)
        have h1 : t2.height + 1 ≤ Nat.log 2 (P.card + 1) + 5 := by omega
        have h2 : Nat.log 2 t2.toList.length + 5 ≤ Nat.log 2 (P.card + 1) + 5 := by omega
        have hm12 := Nat.mul_le_mul h1 h2
        nlinarith only [hq2, hm12]
  have htail_pw : (partTail P hm G).Pairwise (· ≤ ·) := by
    unfold partTail; cases stateMaxReal hm G <;> exact Finset.pairwise_sort _ (· ≤ ·)
  have hfold_spec : ∀ (js : List (Fin m)) (acc : Option (Interval α) × ℕ),
      let res := js.foldl
        (fun (a : Option (Interval α) × ℕ) j =>
          let q := querySlotNextWithCost t2 t1 maxReal (G j)
          let best := match a.1, q.1 with
            | none, o => o
            | o, none => o
            | some x, some y => some (min x y)
          (best, a.2 + q.2 + 1))
        acc
      res.1 = optMin acc.1
        ((partTail P hm G).filter (fun K => decide (∃ j ∈ js, Slot.avail (G j) K))).head? ∧
      res.2 ≤ acc.2 + js.length * ((Nat.log 2 (P.card + 1) + 5) ^ 2 + 1) := by
    intro js
    induction js with
    | nil =>
      intro acc
      have hfnil : (partTail P hm G).filter
          (fun K => decide (∃ j ∈ ([] : List (Fin m)), Slot.avail (G j) K)) = [] := by
        rw [List.filter_eq_nil_iff]; intro K _; simp
      simp only [List.foldl_nil, hfnil, List.head?_nil, List.length_nil, zero_mul, add_zero]
      exact ⟨(optMin_none_right acc.1).symm, le_rfl⟩
    | cons j rest ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      set q := querySlotNextWithCost t2 t1 maxReal (G j)
      have hqj := hq_slot j
      set acc' : Option (Interval α) × ℕ := (optMin acc.1 q.1, acc.2 + q.2 + 1)
      have hstep_eq : (match acc.1, q.1 with
          | none, o => o | o, none => o | some x, some y => some (min x y)) =
          optMin acc.1 q.1 := by
        cases acc.1 <;> cases q.1 <;> rfl
      rw [hstep_eq]
      obtain ⟨hih1, hih2⟩ := ih acc'
      refine ⟨?_, ?_⟩
      · rw [hih1]
        dsimp only [acc']
        rw [optMin_assoc, hqj.1]
        congr 1
        have hor : ∀ (L : List (Interval α)) (p₁ p₂ : Interval α → Bool),
            L.Pairwise (· ≤ ·) →
            optMin (L.filter p₁).head? (L.filter p₂).head? =
              (L.filter (fun x => p₁ x || p₂ x)).head? := by
          intro L p₁ p₂ hpw
          induction L with
          | nil => rfl
          | cons a tl iht =>
            obtain ⟨ha, htl⟩ := List.pairwise_cons.mp hpw
            simp only [List.filter_cons]
            by_cases hp1 : p₁ a = true <;> by_cases hp2 : p₂ a = true
            · simp [hp1, hp2, optMin_some_some]
            · simp only [Bool.not_eq_true] at hp2
              rw [hp1, hp2]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_or,
                List.head?_cons]
              cases h2 : (tl.filter p₂).head? with
              | none => rfl
              | some b =>
                have hb : b ∈ tl := (List.mem_filter.mp (List.mem_of_head? h2)).1
                simp [optMin_some_some, min_eq_left (ha b hb)]
            · simp only [Bool.not_eq_true] at hp1
              rw [hp1, hp2]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or,
                List.head?_cons]
              cases h1 : (tl.filter p₁).head? with
              | none => rfl
              | some b =>
                have hb : b ∈ tl := (List.mem_filter.mp (List.mem_of_head? h1)).1
                simp [optMin_some_some, min_eq_right (ha b hb)]
            · simp only [Bool.not_eq_true] at hp1 hp2
              rw [hp1, hp2]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
              exact iht htl
        rw [hor (partTail P hm G) _ _ htail_pw]
        congr 1
        apply List.filter_congr
        intro K _
        simp only [List.mem_cons, exists_eq_or_imp, Bool.decide_or]
      · dsimp only [acc'] at hih2
        have hq2 := hqj.2
        nlinarith only [hih2, hq2]
  have hf := hfold_spec (List.finRange m) (none, m + 1)
  have hhead_eq : ((partTail P hm G).filter
      (fun K => decide (∃ j ∈ List.finRange m, Slot.avail (G j) K))).head? =
      nextAcceptedInPart P hm G := by
    unfold nextAcceptedInPart
    congr 1; apply List.filter_congr; intro K _
    simp [List.mem_finRange]
  unfold nextGreedyStateWithCost nextGreedyState
  dsimp only [t2, t1, maxReal] at hf ⊢
  rw [optMin_none_left, hhead_eq] at hf
  have h1 := hf.1
  have h2 := hf.2
  rw [List.length_finRange] at h2
  have hL5 : 5 ≤ Nat.log 2 (P.card + 1) + 5 := by omega
  have hLsq : 1 ≤ (Nat.log 2 (P.card + 1) + 5) ^ 2 := by nlinarith only [hL5]
  cases hsc : ((List.finRange m).foldl
      (fun (acc : Option (Interval α) × ℕ) j =>
        let q := querySlotNextWithCost t2 t1 maxReal (G j)
        let best := match acc.1, q.1 with
          | none, o => o
          | o, none => o
          | some a, some b => some (min a b)
        (best, acc.2 + q.2 + 1))
      (none, m + 1)).1 with
  | none =>
    rw [hsc] at h1
    rw [← h1]
    exact ⟨rfl, by nlinarith only [h2, hLsq]⟩
  | some K =>
    rw [hsc] at h1
    rw [← h1]
    exact ⟨rfl, by nlinarith only [h2, hLsq]⟩

end NextGreedyState

/-! ### `lemma:two-machine-cases` (`main.tex:967-1014`) -/

section TwoMachineCases

variable {α : Type u} [LinearOrder α]

/-- **Definition of the three 2-machine greedy state forms (`lemma:two-machine-cases`,
`main.tex:967-978`)**: for a sorted 2-machine state `{I₁, I₂}` (`I₁ < I₂`) of intervals in `S`:
- `(a)` `I₁` and `I₂` are compatible (`I₁.finish ≤ I₂.start`) and `I₂` is active in `S`;
- `(b)` `I₁` and `I₂` overlap (`I₂.start < I₁.finish`) and `I₂` is active in `S`;
- `(c)` `I₁` is the latest (and active) interval strictly contained inside inactive `I₂`. -/
inductive TwoMachineForm (S : Finset (Interval α)) (I₁ I₂ : Interval α) : Prop where
  | formA (h1 : I₁ ∈ S) (h2 : I₂ ∈ activeSet S) (hlt : I₁ < I₂)
      (hcomp : I₁.finish ≤ I₂.start) : TwoMachineForm S I₁ I₂
  | formB (h1 : I₁ ∈ S) (h2 : I₂ ∈ activeSet S) (hlt : I₁ < I₂)
      (hov : I₂.start < I₁.finish) : TwoMachineForm S I₁ I₂
  | formC (h1 : I₁ ∈ activeSet S) (h2S : I₂ ∈ S) (h2inact : I₂ ∉ activeSet S)
      (hsub : ContainedIn I₁ I₂) (hne : I₁ ≠ I₂)
      (hlat : ∀ K ∈ S, K ≠ I₂ → ContainedIn K I₂ → K ≤ I₁) : TwoMachineForm S I₁ I₂

/-- **Lemma (`lemma:two-machine-cases`, `main.tex:967-1014`)**:
Under `DistinctEndpoints S`, if a 2-machine greedy state `{I₁, I₂}` has one of forms `(a)`, `(b)`,
or `(c)`, and `I₃ ∈ S` is the earliest interval strictly after `I₂` compatible with `I₁` (so `I₃`
is the next accepted interval in `NextG({I₁, I₂})`), then the resulting sorted 2-machine greedy
state `{J₁, J₂}` again satisfies `TwoMachineForm S J₁ J₂` via one of the 7 transitions `(aa)`,
`(ab)`, `(ac)`, `(ba)`, `(bb)`, `(ca)`, `(cb)`. -/
theorem lemma_two_machine_cases {S : Finset (Interval α)} (hd : DistinctEndpoints S)
    {I₁ I₂ I₃ : Interval α} (hform : TwoMachineForm S I₁ I₂)
    (hI₃S : I₃ ∈ S) (hI₂lt : I₂ < I₃) (hcomp13 : I₁.finish ≤ I₃.start)
    (hmin : ∀ K ∈ S, I₂ < K → K < I₃ → K.start < I₁.finish) :
    let J₁ := if I₂.finish ≤ I₃.start then I₁ else I₂
    TwoMachineForm S J₁ I₃ := by
  have hI₂f_lt : I₂.finish < I₃.finish := by
    have hI₂S : I₂ ∈ S := by
      cases hform with
      | formA _ h2 _ _ => exact activeSet_subset S h2
      | formB _ h2 _ _ => exact activeSet_subset S h2
      | formC _ h2S _ _ _ _ => exact h2S
    exact (hd.lt_iff_finish_lt hI₂S hI₃S).mp hI₂lt
  cases hform with
  | formA h1S h2A hlt12 hcomp12 =>
    by_cases h23f : I₂.finish ≤ I₃.start
    · -- Case `(aa)`: `I₂.finish ≤ I₃.start`, `I₃` replaces `I₂` → `{I₁, I₃}` is form `(a)`
      simp only [h23f, ↓reduceIte]
      have hI₃A : I₃ ∈ activeSet S := by
        rw [mem_activeSet_iff]
        refine ⟨hI₃S, fun K hKS hKne hc => ?_⟩
        have hKlt : K < I₃ := by
          rcases eq_or_lt_of_le hc.2 with hfeq | hflt
          · exact absurd (hd.2.1 K hKS I₃ hI₃S hfeq) hKne
          · exact Or.inl hflt
        have hI₂ltK : I₂ < K :=
          Or.inl (lt_of_le_of_lt (le_trans h23f hc.1) K.lt)
        exact not_le_of_gt (hmin K hKS hI₂ltK hKlt) (le_trans hcomp13 hc.1)
      exact TwoMachineForm.formA h1S hI₃A (lt_trans hlt12 hI₂lt) hcomp13
    · push Not at h23f
      simp only [not_le.mpr h23f, ↓reduceIte]
      by_cases h23s : I₂.start < I₃.start
      · -- Case `(ab)`: `I₂.start < I₃.start < I₂.finish` → `{I₂, I₃}` is form `(b)`
        have hI₃A : I₃ ∈ activeSet S := by
          rw [mem_activeSet_iff]
          refine ⟨hI₃S, fun K hKS hKne hc => ?_⟩
          have hKlt : K < I₃ := by
            rcases eq_or_lt_of_le hc.2 with hfeq | hflt
            · exact absurd (hd.2.1 K hKS I₃ hI₃S hfeq) hKne
            · exact Or.inl hflt
          have hI₂ltK : I₂ < K := by
            by_contra hle
            have hKle : K ≤ I₂ := le_of_not_gt hle
            have hKf : K.finish ≤ I₂.finish := Interval.finish_le_of_le hKle
            have hKs : I₂.start < K.start := lt_of_lt_of_le h23s hc.1
            have hKne2 : K ≠ I₂ := fun h => ne_of_lt hKs (congrArg Interval.start h).symm
            exact (mem_activeSet_iff.mp h2A).2 K hKS hKne2 ⟨le_of_lt hKs, hKf⟩
          exact not_le_of_gt (hmin K hKS hI₂ltK hKlt) (le_trans hcomp13 hc.1)
        exact TwoMachineForm.formB (activeSet_subset S h2A) hI₃A hI₂lt h23f
      · -- Case `(ac)`: `I₃.start ≤ I₂.start`, so `I₂ ⊊ I₃` → `{I₂, I₃}` is form `(c)`
        have h32s : I₃.start ≤ I₂.start := le_of_not_gt h23s
        have hsub23 : ContainedIn I₂ I₃ := ⟨h32s, le_of_lt hI₂f_lt⟩
        have hne23 : I₂ ≠ I₃ := ne_of_lt hI₂lt
        have hI₃inact : I₃ ∉ activeSet S := by
          intro hA
          exact (mem_activeSet_iff.mp hA).2 I₂ (activeSet_subset S h2A) hne23 hsub23
        refine TwoMachineForm.formC h2A hI₃S hI₃inact hsub23 hne23 fun K hKS hKne hc => ?_
        by_contra hgt
        have hI₂ltK : I₂ < K := lt_of_not_ge hgt
        have hKlt3 : K < I₃ := by
          rcases eq_or_lt_of_le hc.2 with hfeq | hflt
          · exact absurd (hd.2.1 K hKS I₃ hI₃S hfeq) hKne
          · exact Or.inl hflt
        exact not_le_of_gt (hmin K hKS hI₂ltK hKlt3) (le_trans hcomp13 hc.1)
  | formB h1S h2A hlt12 hov12 =>
    have hI₃A : I₃ ∈ activeSet S := by
      rw [mem_activeSet_iff]
      refine ⟨hI₃S, fun K hKS hKne hc => ?_⟩
      have hKlt : K < I₃ := by
        rcases eq_or_lt_of_le hc.2 with hfeq | hflt
        · exact absurd (hd.2.1 K hKS I₃ hI₃S hfeq) hKne
        · exact Or.inl hflt
      have h23s : I₂.start < I₃.start := lt_of_lt_of_le hov12 hcomp13
      have hI₂ltK : I₂ < K := by
        by_contra hle
        have hKle : K ≤ I₂ := le_of_not_gt hle
        have hKf : K.finish ≤ I₂.finish := Interval.finish_le_of_le hKle
        have hKs : I₂.start < K.start := lt_of_lt_of_le h23s hc.1
        have hKne2 : K ≠ I₂ := fun h => ne_of_lt hKs (congrArg Interval.start h).symm
        exact (mem_activeSet_iff.mp h2A).2 K hKS hKne2 ⟨le_of_lt hKs, hKf⟩
      exact not_le_of_gt (hmin K hKS hI₂ltK hKlt) (le_trans hcomp13 hc.1)
    by_cases h23f : I₂.finish ≤ I₃.start
    · -- Case `(ba)`: `{I₁, I₃}` is form `(a)`
      simp only [h23f, ↓reduceIte]
      exact TwoMachineForm.formA h1S hI₃A (lt_trans hlt12 hI₂lt) hcomp13
    · -- Case `(bb)`: `{I₂, I₃}` is form `(b)`
      simp only [h23f, ↓reduceIte]
      exact TwoMachineForm.formB (activeSet_subset S h2A) hI₃A hI₂lt (lt_of_not_ge h23f)
  | formC h1A h2S _ hsub12 hne12 hlat12 =>
    have h1lt2 : I₁ < I₂ := by
      rcases eq_or_lt_of_le hsub12.2 with hfeq | hflt
      · exact absurd (hd.2.1 I₁ (activeSet_subset S h1A) I₂ h2S hfeq) hne12
      · exact Or.inl hflt
    have hI₃A : I₃ ∈ activeSet S := by
      rw [mem_activeSet_iff]
      refine ⟨hI₃S, fun K hKS hKne hc => ?_⟩
      have hKlt : K < I₃ := by
        rcases eq_or_lt_of_le hc.2 with hfeq | hflt
        · exact absurd (hd.2.1 K hKS I₃ hI₃S hfeq) hKne
        · exact Or.inl hflt
      have hI₂ltK : I₂ < K := by
        by_contra hle
        have hKle : K ≤ I₂ := le_of_not_gt hle
        have hKf : K.finish ≤ I₂.finish := Interval.finish_le_of_le hKle
        have hKs : I₂.start < K.start :=
          lt_of_le_of_lt hsub12.1 (lt_of_lt_of_le I₁.lt (le_trans hcomp13 hc.1))
        have hKne2 : K ≠ I₂ := fun h => ne_of_lt hKs (congrArg Interval.start h).symm
        have hKle1 : K ≤ I₁ := hlat12 K hKS hKne2 ⟨le_of_lt hKs, hKf⟩
        have hKf_gt : I₁.finish < K.finish := lt_of_le_of_lt (le_trans hcomp13 hc.1) K.lt
        exact not_lt_of_ge (Interval.finish_le_of_le hKle1) hKf_gt
      exact not_le_of_gt (hmin K hKS hI₂ltK hKlt) (le_trans hcomp13 hc.1)
    by_cases h23f : I₂.finish ≤ I₃.start
    · -- Case `(ca)`: `{I₁, I₃}` is form `(a)`
      simp only [h23f, ↓reduceIte]
      exact TwoMachineForm.formA (activeSet_subset S h1A) hI₃A (lt_trans h1lt2 hI₂lt) hcomp13
    · -- Case `(cb)`: `{I₂, I₃}` is form `(b)`
      simp only [h23f, ↓reduceIte]
      exact TwoMachineForm.formB h2S hI₃A hI₂lt (lt_of_not_ge h23f)

end TwoMachineCases

end Papers.arxiv_2203_14310
