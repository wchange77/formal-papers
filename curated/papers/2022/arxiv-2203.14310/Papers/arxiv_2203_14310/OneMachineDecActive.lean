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

public import Papers.arxiv_2203_14310.OneMachineActive
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Delete-Only Active-Set Maintenance & Greedy-Tree Reconnection (§2.1–2.2)

This module completes §2.1 (`lemma:decremental_active`, `main.tex:439-478`) and the combinatorial
core of §2.2 (`proposition:predecessors_range`, `main.tex:485-496`; decremental & incremental
greedy-tree reconnection partitions, `main.tex:519-538, 601-616`).
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

/-! ### Delete-Only Active-Set Maintenance (`lemma:decremental_active`, Part 2) -/

section DecActive

/-- Concrete delete-only active-set data structure (`main.tex:468-478`): maintains the active
Pareto front in an `AVLTree (StartOrd α)` and all initial intervals in a static `RangeMinTree`
keyed by `StartOrd α` with `O(log n)` leaf deletion and open-range minimum queries. -/
@[ext]
structure DecActiveState (α : Type) [LinearOrder α] where
  /-- Balanced BST of currently active intervals (`activeSet S`). -/
  front : AVLTree (StartOrd α)
  /-- Static range-minimum tree over initial intervals (`some I` if `I ∈ S`, `none` if deleted). -/
  all : RangeMinTree (StartOrd α) (Interval α)
  /-- Initial collection size `|S₀|` bounding `all.height ≤ log₂(initN) + 2`. -/
  initN : ℕ

variable {α : Type} [LinearOrder α]

/-- Representation invariant for `DecActiveState` on a collection `S` with `DistinctEndpoints S`. -/
@[expose] def DecActiveState.Rep (S : Finset (Interval α)) (st : DecActiveState α) : Prop :=
  S.card ≤ st.initN ∧
  st.front.Valid ∧
  st.front.elements = (activeSet S).image StartOrd.mk ∧
  st.all.Valid ∧
  st.all.height ≤ Nat.log 2 st.initN + 2 ∧
  (∀ p ∈ st.all.toList, p.2 = none ∨ p.2 = some p.1.val) ∧
  (∀ I, I ∈ S ↔ (StartOrd.mk I, some I) ∈ st.all.toList)

/-- Query the minimum-finish surviving interval in `all` strictly inside open interval `(lo?, hi?)`,
returning `(minInterval?, visits)`. -/
@[expose] def queryOpenRangeMin (lo? hi? : Option (StartOrd α))
    (all : RangeMinTree (StartOrd α) (Interval α)) : Option (Interval α) × ℕ :=
  match lo?, hi? with
  | none, none => (all.minVal, 1)
  | none, some hi => RangeMinTree.prefixMinLt hi all
  | some lo, none => RangeMinTree.suffixMinGt lo all
  | some lo, some hi => RangeMinTree.rangeMinOpen lo hi all

/-- Helper predicate for open interval `(lo?, hi?)`. -/
@[expose] def inOpenBounds (lo? hi? : Option (StartOrd α)) (x : StartOrd α) : Prop :=
  (match lo? with | none => True | some lo => lo < x) ∧
  (match hi? with | none => True | some hi => x < hi)

/-- Decidability instance for open-interval membership `inOpenBounds`. -/
local instance instDecidableInOpenBounds (lo? hi? : Option (StartOrd α)) (x : StartOrd α) :
    Decidable (inOpenBounds lo? hi? x) := by
  unfold inOpenBounds
  cases lo? <;> cases hi? <;> infer_instance

private theorem queryOpenRangeMin_spec {S : Finset (Interval α)}
    {all : RangeMinTree (StartOrd α) (Interval α)} (hv : all.Valid)
    (hvals : ∀ p ∈ all.toList, p.2 = none ∨ p.2 = some p.1.val)
    (hmem : ∀ I, I ∈ S ↔ (StartOrd.mk I, some I) ∈ all.toList)
    (lo? hi? : Option (StartOrd α)) :
    let res := queryOpenRangeMin lo? hi? all
    (res.1 = none → ∀ I ∈ S, ¬ inOpenBounds lo? hi? ⟨I⟩) ∧
    (∀ K, res.1 = some K →
      K ∈ S ∧ inOpenBounds lo? hi? ⟨K⟩ ∧
      ∀ L ∈ S, inOpenBounds lo? hi? ⟨L⟩ → K ≤ L) ∧
    res.2 ≤ 2 * all.height + 2 := by
  have hfilt_spec : ∀ (P : StartOrd α → Prop) [DecidablePred P],
      (RangeMinTree.filterOptMin P all.toList = none → ∀ I ∈ S, ¬ P ⟨I⟩) ∧
      (∀ K, RangeMinTree.filterOptMin P all.toList = some K →
        K ∈ S ∧ P ⟨K⟩ ∧ ∀ L ∈ S, P ⟨L⟩ → K ≤ L) := by
    intro P _
    constructor
    · intro hnone I hIS hPI
      have hm : (StartOrd.mk I, some I) ∈ all.toList := (hmem I).mp hIS
      have h1 := listOptMin_eq_none_iff.mp hnone (some I)
        (List.mem_map.mpr ⟨(⟨I⟩, some I),
          List.mem_filter.mpr ⟨hm, decide_eq_true hPI⟩, rfl⟩)
      cases h1
    · intro K hsome
      obtain ⟨hm, hmin⟩ := listOptMin_eq_some_iff.mp hsome
      obtain ⟨p, hpf, hpv⟩ := List.mem_map.mp hm
      obtain ⟨hpm, hPp⟩ := List.mem_filter.mp hpf
      have hPp' : P p.1 := of_decide_eq_true hPp
      have hp_eq : p = (⟨K⟩, some K) := by
        rcases hvals p hpm with h | h
        · rw [h] at hpv; cases hpv
        · rcases p with ⟨x, v⟩
          dsimp only at h hpv
          rw [h] at hpv
          cases hpv
          cases h
          cases x
          rfl
      subst hp_eq
      refine ⟨(hmem K).mpr hpm, hPp', fun L hLS hPL => ?_⟩
      exact hmin L (List.mem_map.mpr ⟨(⟨L⟩, some L),
        List.mem_filter.mpr ⟨(hmem L).mp hLS, decide_eq_true hPL⟩, rfl⟩)
  cases lo? with
  | none =>
    cases hi? with
    | none =>
      have h1 := hv.minVal_eq
      have htr : RangeMinTree.filterOptMin (fun _ : StartOrd α => True) all.toList =
          listOptMin (all.toList.map Prod.snd) := by
        rw [RangeMinTree.filterOptMin_eq_listOptMin]
        have hf : all.toList.filter (fun _ => decide True) = all.toList := by
          rw [List.filter_eq_self]
          intro _ _; decide
        rw [hf]
      obtain ⟨hn, hs⟩ := hfilt_spec (fun _ => True)
      rw [htr, ← h1] at hn hs
      refine ⟨fun h I hIS _ => hn h I hIS trivial, fun K hK => ?_, by simp [queryOpenRangeMin]⟩
      obtain ⟨hKS, _, hmin⟩ := hs K hK
      exact ⟨hKS, ⟨trivial, trivial⟩, fun L hLS _ => hmin L hLS trivial⟩
    | some hi =>
      obtain ⟨hq, hc⟩ := RangeMinTree.prefixMinLt_spec hi hv
      obtain ⟨hn, hs⟩ := hfilt_spec (· < hi)
      dsimp only [queryOpenRangeMin]
      rw [hq]
      refine ⟨fun h I hIS hbd => hn h I hIS hbd.2, fun K hK => ?_, by omega⟩
      obtain ⟨hKS, hlt, hmin⟩ := hs K hK
      exact ⟨hKS, ⟨trivial, hlt⟩, fun L hLS hbd => hmin L hLS hbd.2⟩
  | some lo =>
    cases hi? with
    | none =>
      obtain ⟨hq, hc⟩ := RangeMinTree.suffixMinGt_spec lo hv
      obtain ⟨hn, hs⟩ := hfilt_spec (lo < ·)
      dsimp only [queryOpenRangeMin]
      rw [hq]
      refine ⟨fun h I hIS hbd => hn h I hIS hbd.1, fun K hK => ?_, by omega⟩
      obtain ⟨hKS, hlt, hmin⟩ := hs K hK
      exact ⟨hKS, ⟨hlt, trivial⟩, fun L hLS hbd => hmin L hLS hbd.1⟩
    | some hi =>
      obtain ⟨hq, hc⟩ := RangeMinTree.rangeMinOpen_spec lo hi hv
      obtain ⟨hn, hs⟩ := hfilt_spec (fun k => lo < k ∧ k < hi)
      dsimp only [queryOpenRangeMin]
      rw [hq]
      refine ⟨fun h I hIS hbd => hn h I hIS hbd, fun K hK => ?_, by omega⟩
      obtain ⟨hKS, hlt, hmin⟩ := hs K hK
      exact ⟨hKS, hlt, fun L hLS hbd => hmin L hLS hbd⟩

/-- Extract all active intervals strictly inside `(lo?, hi?)` from `all` and insert them into
`front` (returning `(front', activatedList, visits)`). Used by BOTH `buildWithCost` and
`deleteWithCost`. -/
@[expose] def activateRangeWithCost (all : RangeMinTree (StartOrd α) (Interval α))
    (hi? : Option (StartOrd α)) :
    ℕ → Option (StartOrd α) → AVLTree (StartOrd α) →
      (AVLTree (StartOrd α) × List (Interval α)) × ℕ
  | 0, _, front => ((front, []), 0)
  | fuel + 1, lo?, front =>
    let q := queryOpenRangeMin lo? hi? all
    match q.1 with
    | none => ((front, []), q.2)
    | some K =>
      let ok : Bool := match hi? with
        | none => true
        | some hi => decide (K.finish < hi.val.finish)
      if ok then
        let cIns := AVLTree.searchVisits ⟨K⟩ front + 1
        let front1 := AVLTree.insert ⟨K⟩ front
        let rest := activateRangeWithCost all hi? fuel (some ⟨K⟩) front1
        ((rest.1.1, K :: rest.1.2), q.2 + cIns + rest.2)
      else
        ((front, []), q.2)

private theorem activateRangeWithCost_spec {S : Finset (Interval α)} (hd : DistinctEndpoints S)
    {all : RangeMinTree (StartOrd α) (Interval α)} (hv_all : all.Valid)
    (hvals : ∀ p ∈ all.toList, p.2 = none ∨ p.2 = some p.1.val)
    (hmem : ∀ I, I ∈ S ↔ (StartOrd.mk I, some I) ∈ all.toList)
    (hi? : Option (StartOrd α))
    (hhi_act : ∀ hi, hi? = some hi → hi.val ∈ activeSet S) :
    ∀ (fuel : ℕ) (lo? : Option (StartOrd α)) (front : AVLTree (StartOrd α)),
      front.Valid →
      front.elements ⊆ (activeSet S).image StartOrd.mk →
      (∀ lo, lo? = some lo → lo.val ∈ activeSet S) →
      (∀ I ∈ S, inOpenBounds lo? hi? ⟨I⟩ → StartOrd.mk I ∉ front.elements) →
      (S.filter (fun I => inOpenBounds lo? hi? ⟨I⟩)).card ≤ fuel →
      let res := activateRangeWithCost all hi? fuel lo? front
      res.1.1.Valid ∧
      res.1.2.Pairwise (· < ·) ∧
      (∀ K, K ∈ res.1.2 ↔ K ∈ activeSet S ∧ inOpenBounds lo? hi? ⟨K⟩) ∧
      res.1.1.elements =
        front.elements ∪ ((activeSet S).filter (fun K => inOpenBounds lo? hi? ⟨K⟩)).image
          StartOrd.mk ∧
      res.2 ≤ (2 * all.height + 2 * Nat.log 2 (S.card + 1) + 4) * (res.1.2.length + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo? front hvf _ _ _ hle
    have hemp : S.filter (fun I => inOpenBounds lo? hi? ⟨I⟩) = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hle)
    have hno : ∀ I ∈ S, ¬ inOpenBounds lo? hi? ⟨I⟩ := fun I hIS hbd =>
      Finset.notMem_empty I (hemp ▸ Finset.mem_filter.mpr ⟨hIS, hbd⟩)
    dsimp only [activateRangeWithCost]
    refine ⟨hvf, List.Pairwise.nil, ?_, ?_, Nat.zero_le _⟩
    · intro K; simp only [List.mem_nil_iff, false_iff]
      rintro ⟨hKa, hbd⟩; exact hno K (activeSet_subset S hKa) hbd
    · ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      exact ⟨Or.inl, fun h => h.elim id (fun ⟨K, ⟨hKa, hbd⟩, _⟩ =>
        absurd hbd (hno K (activeSet_subset S hKa)))⟩
  | succ fuel ih =>
    intro lo? front hvf hfsub hlo_act hdisj hle
    obtain ⟨hq_none, hq_some, hq_cost⟩ := queryOpenRangeMin_spec hv_all hvals hmem lo? hi?
    dsimp only [activateRangeWithCost]
    cases hq : (queryOpenRangeMin lo? hi? all).1 with
    | none =>
      refine ⟨hvf, List.Pairwise.nil, ?_, ?_, by simp only [List.length_nil]; omega⟩
      · intro K; simp only [List.mem_nil_iff, false_iff]
        rintro ⟨hKa, hbd⟩; exact hq_none hq K (activeSet_subset S hKa) hbd
      · ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
        exact ⟨Or.inl, fun h => h.elim id (fun ⟨K, ⟨hKa, hbd⟩, _⟩ =>
          absurd hbd (hq_none hq K (activeSet_subset S hKa)))⟩
    | some K =>
      obtain ⟨hKS, hKbd, hKmin⟩ := hq_some K hq
      dsimp only
      split_ifs with hok
      · have hKact : K ∈ activeSet S := by
          rw [mem_activeSet_iff]
          refine ⟨hKS, fun L hLS hne hc => ?_⟩
          have hst : K.start < L.start :=
            lt_of_le_of_ne hc.1 (fun heq => hne (hd.1 L hLS K hKS heq.symm))
          have hfin : L.finish < K.finish :=
            lt_of_le_of_ne hc.2 (fun heq => hne (hd.2.1 L hLS K hKS heq))
          have hloL : inOpenBounds lo? none ⟨L⟩ := by
            refine ⟨?_, trivial⟩
            cases lo? with
            | none => trivial
            | some lo => exact lt_trans hKbd.1 (Or.inl hst)
          cases hi? with
          | none =>
            have hKL := hKmin L hLS ⟨hloL.1, trivial⟩
            exact not_lt_of_ge (Interval.finish_le_of_le hKL) hfin
          | some hi =>
            simp only [decide_eq_true_eq] at hok
            by_cases hLhi : StartOrd.mk L < hi
            · have hKL := hKmin L hLS ⟨hloL.1, hLhi⟩
              exact not_lt_of_ge (Interval.finish_le_of_le hKL) hfin
            · have hhiA := hhi_act hi rfl
              obtain ⟨A, hAa, hcAL⟩ := exists_active_containedIn hLS
              have hhi_le_A : hi.val.start ≤ A.start :=
                le_trans (startOrd_start_le_of_le (le_of_not_gt hLhi)) hcAL.1
              have hhi_fin_A : hi.val.finish ≤ A.finish := by
                rcases eq_or_lt_of_le hhi_le_A with heq | hlt
                · rw [activeSet_start_inj hhiA hAa heq]
                · exact le_of_lt ((activeSet_monotonic hhiA hAa).mp hlt)
              have hhi_fin_L : hi.val.finish ≤ L.finish := le_trans hhi_fin_A hcAL.2
              exact not_lt_of_ge (le_trans hhi_fin_L (le_of_lt hfin)) hok
        have hv1 : (AVLTree.insert ⟨K⟩ front).Valid := AVLTree.valid_insert hvf ⟨K⟩
        have hel1 : (AVLTree.insert ⟨K⟩ front).elements = insert ⟨K⟩ front.elements :=
          AVLTree.elements_insert ⟨K⟩ front
        have hfsub1 : (AVLTree.insert ⟨K⟩ front).elements ⊆ (activeSet S).image StartOrd.mk := by
          rw [hel1]; intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxf
          · exact Finset.mem_image.mpr ⟨K, hKact, rfl⟩
          · exact hfsub hxf
        have hdisj1 : ∀ I ∈ S, inOpenBounds (some ⟨K⟩) hi? ⟨I⟩ →
            StartOrd.mk I ∉ (AVLTree.insert ⟨K⟩ front).elements := by
          intro I hIS hbd1 hIm
          rw [hel1, Finset.mem_insert] at hIm
          rcases hIm with hIK | hIf
          · exact lt_irrefl _ (hIK ▸ hbd1.1)
          · have hbd0 : inOpenBounds lo? hi? ⟨I⟩ := by
              refine ⟨?_, hbd1.2⟩
              cases lo? with
              | none => trivial
              | some lo => exact lt_trans hKbd.1 hbd1.1
            exact hdisj I hIS hbd0 hIf
        have hcard1 : (S.filter (fun I => inOpenBounds (some ⟨K⟩) hi? ⟨I⟩)).card ≤ fuel := by
          have hss : S.filter (fun I => inOpenBounds (some ⟨K⟩) hi? ⟨I⟩) ⊂
              S.filter (fun I => inOpenBounds lo? hi? ⟨I⟩) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨K, Finset.mem_filter.mpr ⟨hKS, hKbd⟩, ?_⟩
              intro h; exact lt_irrefl _ (Finset.mem_filter.mp h).2.1
            · intro I hI
              rw [Finset.mem_filter] at hI ⊢
              refine ⟨hI.1, ?_, hI.2.2⟩
              cases lo? with
              | none => trivial
              | some lo => exact lt_trans hKbd.1 hI.2.1
          have := Finset.card_lt_card hss
          omega
        obtain ⟨hrv, hrpw, hrmem, hrel, hrcost⟩ :=
          ih (some ⟨K⟩) (AVLTree.insert ⟨K⟩ front) hv1 hfsub1 (fun _ h => by cases h; exact hKact)
            hdisj1 hcard1
        have hK_le_act : ∀ L ∈ activeSet S, inOpenBounds lo? hi? ⟨L⟩ →
            L = K ∨ StartOrd.mk K < ⟨L⟩ := by
          intro L hLa hLbd
          have hKL := hKmin L (activeSet_subset S hLa) hLbd
          rcases eq_or_lt_of_le hKL with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ((activeSet_order_equiv hKact hLa).2.1.mpr
              ((activeSet_order_equiv hKact hLa).1.mp hlt))
        have hf_card_le : front.elements.card ≤ S.card := by
          have h1 := Finset.card_le_card hfsub
          have h2 : ((activeSet S).image StartOrd.mk).card = (activeSet S).card :=
            Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)
          exact h1.trans (h2 ▸ Finset.card_le_card (activeSet_subset S))
        have hcIns : AVLTree.searchVisits ⟨K⟩ front ≤ 2 * Nat.log 2 (S.card + 1) := by
          have h1 := AVLTree.searchVisits_le_cachedHeight hvf.heightConsistent ⟨K⟩
          have h2 := avl_cachedHeight_le_two_mul_log hvf
          have h3 : Nat.log 2 (front.elements.card + 1) ≤ Nat.log 2 (S.card + 1) :=
            Nat.log_mono_right (by omega)
          omega
        refine ⟨hrv, ?_, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun L hL => ?_, hrpw⟩
          obtain ⟨hLa, hLbd⟩ := (hrmem L).mp hL
          exact (activeSet_order_equiv hKact hLa).1.mpr
            ((activeSet_order_equiv hKact hLa).2.1.mp hLbd.1)
        · intro L
          rw [List.mem_cons, hrmem L]
          constructor
          · rintro (rfl | ⟨hLa, hLbd⟩)
            · exact ⟨hKact, hKbd⟩
            · refine ⟨hLa, ?_, hLbd.2⟩
              cases lo? with
              | none => trivial
              | some lo => exact lt_trans hKbd.1 hLbd.1
          · rintro ⟨hLa, hLbd⟩
            rcases hK_le_act L hLa hLbd with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hLa, hlt, hLbd.2⟩
        · rw [hrel, hel1]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ((rfl | hxf) | ⟨L, ⟨hLa, hLbd⟩, rfl⟩)
            · exact Or.inr ⟨K, ⟨hKact, hKbd⟩, rfl⟩
            · exact Or.inl hxf
            · refine Or.inr ⟨L, ⟨hLa, ?_, hLbd.2⟩, rfl⟩
              cases lo? with
              | none => trivial
              | some lo => exact lt_trans hKbd.1 hLbd.1
          · rintro (hxf | ⟨L, ⟨hLa, hLbd⟩, rfl⟩)
            · exact Or.inl (Or.inr hxf)
            · rcases hK_le_act L hLa hLbd with rfl | hlt
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨L, ⟨hLa, hlt, hLbd.2⟩, rfl⟩
        · simp only [List.length_cons]
          nlinarith only [hq_cost, hcIns, hrcost]
      · have hno_act : ∀ L ∈ activeSet S, ¬ inOpenBounds lo? hi? ⟨L⟩ := by
          intro L hLa hLbd
          cases hi? with
          | none => simp at hok
          | some hi =>
            simp only [decide_eq_true_eq, not_lt] at hok
            have hKL := hKmin L (activeSet_subset S hLa) hLbd
            have hhi_fin : hi.val.finish ≤ L.finish := le_trans hok (Interval.finish_le_of_le hKL)
            have hL_st : L.start < hi.val.start := by
              rcases hLbd.2 with hst | ⟨hst, _⟩
              · exact hst
              · exact absurd (activeSet_start_inj hLa (hhi_act hi rfl) hst)
                  (fun heq => lt_irrefl _ (heq ▸ hLbd.2))
            have hhiA := hhi_act hi rfl
            have hL_fin_lt := (activeSet_monotonic hLa hhiA).mp hL_st
            exact not_lt_of_ge hhi_fin hL_fin_lt
        refine ⟨hvf, List.Pairwise.nil, ?_, ?_, by simp only [List.length_nil]; omega⟩
        · intro L; simp only [List.mem_nil_iff, false_iff]
          rintro ⟨hLa, hLbd⟩; exact hno_act L hLa hLbd
        · ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
          exact ⟨Or.inl, fun h => h.elim id (fun ⟨L, ⟨hLa, hLbd⟩, _⟩ =>
            absurd hLbd (hno_act L hLa))⟩

/-- Build a `DecActiveState` from an initial collection `S₀` in `O(|S₀| log |S₀|)` visits. -/
@[expose] def DecActiveState.buildWithCost (S₀ : Finset (Interval α)) :
    DecActiveState α × ℕ :=
  let sorted := (S₀.image StartOrd.mk).sort (· ≤ ·)
  let pairs := sorted.map (fun x => (x, some x.val))
  let allRes := RangeMinTree.buildWithCost pairs
  let actRes := activateRangeWithCost allRes.1 none S₀.card none .nil
  (⟨actRes.1.1, allRes.1, S₀.card⟩, allRes.2 + actRes.2)

/-- Specification of `DecActiveState.buildWithCost`: valid `DecActiveState.Rep S₀` in
`O((|S₀| + 1) * (log₂(|S₀| + 2) + 1))` visits. -/
theorem DecActiveState.buildWithCost_spec {S₀ : Finset (Interval α)} (hd : DistinctEndpoints S₀) :
    let res := DecActiveState.buildWithCost S₀
    res.1.Rep S₀ ∧
    res.1.initN = S₀.card ∧
    res.2 ≤ (6 * Nat.log 2 (S₀.card + 2) + 12) * (S₀.card + 1) := by
  let sorted := (S₀.image StartOrd.mk).sort (· ≤ ·)
  have hlen : sorted.length = S₀.card := by
    rw [Finset.length_sort, Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
  have hpw_le : sorted.Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
  have hnd : sorted.Nodup := Finset.sort_nodup _ (· ≤ ·)
  have hpw_lt : sorted.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpw_le ⊢
    intro i j hi hj hij
    have hle := hpw_le i j hi hj hij
    have hne : sorted[i] ≠ sorted[j] := fun heq =>
      absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)) (ne_of_lt hij)
    exact lt_of_le_of_ne hle hne
  let pairs := sorted.map (fun x => (x, some x.val))
  have hpairs_pw : pairs.Pairwise (fun p q => p.1 < q.1) := by
    rw [List.pairwise_map]
    exact hpw_lt
  obtain ⟨hv_all, htl_all, _, _⟩ := RangeMinTree.build_spec pairs hpairs_pw
  have hh_all : (RangeMinTree.build pairs).height ≤ Nat.log 2 S₀.card + 2 := by
    have h := RangeMinTree.height_build_le pairs
    simpa [pairs, List.length_map, hlen] using h
  have hc_all : RangeMinTree.buildVisits pairs ≤ 2 * S₀.card + 1 := by
    have h := RangeMinTree.buildVisits_le pairs
    simpa [pairs, List.length_map, hlen] using h
  have hvals : ∀ p ∈ (RangeMinTree.build pairs).toList, p.2 = none ∨ p.2 = some p.1.val := by
    intro p hp
    rw [htl_all, List.mem_map] at hp
    obtain ⟨x, _, rfl⟩ := hp
    exact Or.inr rfl
  have hmem : ∀ I, I ∈ S₀ ↔ (StartOrd.mk I, some I) ∈ (RangeMinTree.build pairs).toList := by
    intro I
    rw [htl_all, List.mem_map]
    constructor
    · intro hI
      exact ⟨⟨I⟩, (Finset.mem_sort _).mpr (Finset.mem_image.mpr ⟨I, hI, rfl⟩), rfl⟩
    · rintro ⟨x, hx, heq⟩
      have h1 : x = ⟨I⟩ := congrArg Prod.fst heq
      subst h1
      have hm := (Finset.mem_sort _).mp hx
      obtain ⟨J, hJ, hJI⟩ := Finset.mem_image.mp hm
      exact (StartOrd.mk.inj hJI) ▸ hJ
  have hnil_v : (AVLTree.nil : AVLTree (StartOrd α)).Valid := ⟨trivial, trivial, trivial⟩
  have hnil_el : (AVLTree.nil : AVLTree (StartOrd α)).elements = ∅ := rfl
  obtain ⟨hfv, hact_pw, hact_mem, hfel, hact_c⟩ :=
    activateRangeWithCost_spec hd hv_all hvals hmem none (fun _ h => by cases h) S₀.card none .nil
      hnil_v (by simp [hnil_el]) (fun _ h => by cases h)
      (fun _ _ _ => by simp [hnil_el]) (Finset.card_filter_le _ _)
  have hact_len :
      (activateRangeWithCost (RangeMinTree.build pairs) none S₀.card none .nil).1.2.length ≤
      S₀.card := by
    have hnd_a :
        (activateRangeWithCost (RangeMinTree.build pairs) none S₀.card none .nil).1.2.Nodup :=
      hact_pw.imp (fun h => ne_of_lt h)
    have hsub :
        (activateRangeWithCost (RangeMinTree.build pairs) none S₀.card none .nil).1.2.toFinset ⊆
        S₀ := fun K hK => activeSet_subset S₀ ((hact_mem K).mp (List.mem_toFinset.mp hK)).1
    rw [← List.toFinset_card_of_nodup hnd_a]
    exact Finset.card_le_card hsub
  have hlog1 : Nat.log 2 S₀.card ≤ Nat.log 2 (S₀.card + 2) := Nat.log_mono_right (by omega)
  have hlog2 : Nat.log 2 (S₀.card + 1) ≤ Nat.log 2 (S₀.card + 2) := Nat.log_mono_right (by omega)
  dsimp only [DecActiveState.buildWithCost]
  change (DecActiveState.mk
      (activateRangeWithCost (RangeMinTree.build pairs) none S₀.card none .nil).1.1
      (RangeMinTree.build pairs) S₀.card).Rep S₀ ∧
    S₀.card = S₀.card ∧
    RangeMinTree.buildVisits pairs +
      (activateRangeWithCost (RangeMinTree.build pairs) none S₀.card none .nil).2 ≤ _
  refine ⟨⟨le_rfl, hfv, ?_, hv_all, hh_all, hvals, hmem⟩, rfl, ?_⟩
  · rw [hfel, hnil_el]
    ext x
    simp only [Finset.empty_union, Finset.mem_image, Finset.mem_filter,
      inOpenBounds, and_self, and_true]
  · have hmul : (2 * (RangeMinTree.build pairs).height + 2 * Nat.log 2 (S₀.card + 1) + 4) *
        ((activateRangeWithCost (RangeMinTree.build pairs) none S₀.card none .nil).1.2.length + 1) ≤
        (6 * Nat.log 2 (S₀.card + 2) + 8) * (S₀.card + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [hc_all, hact_c, hmul]

/-- Delete interval `I` from `DecActiveState`, returning `((newState, newlyActivated), visits)`
where `newlyActivated` is strictly sorted in `<` (`≺`) order! -/
@[expose] def DecActiveState.deleteWithCost (st : DecActiveState α) (I : Interval α) :
    (DecActiveState α × List (Interval α)) × ℕ :=
  let allRes := RangeMinTree.deleteWithCost ⟨I⟩ st.all
  let cCont := AVLTree.searchVisits ⟨I⟩ st.front + 1
  if AVLTree.contains ⟨I⟩ st.front then
    let cEr := AVLTree.eraseVisits ⟨I⟩ st.front + 1
    let front1 := AVLTree.erase ⟨I⟩ st.front
    let pr := avlPredWithCost ⟨I⟩ front1
    let su := avlSuccWithCost ⟨I⟩ front1
    let actRes := activateRangeWithCost allRes.1 su.1 st.initN pr.1 front1
    ((⟨actRes.1.1, allRes.1, st.initN⟩, actRes.1.2),
      allRes.2 + cCont + cEr + pr.2 + su.2 + actRes.2)
  else
    ((⟨st.front, allRes.1, st.initN⟩, []), allRes.2 + cCont)

/-- Full specification of `DecActiveState.deleteWithCost`: maintains `activeSet (S.erase I)`
exactly, returns all newly activated intervals strictly sorted in `<` order, and uses
`O((log₂(initN + 2) + 1) * (newlyActivated.length + 1))` visits. -/
theorem DecActiveState.deleteWithCost_spec {S : Finset (Interval α)} (hd : DistinctEndpoints S)
    {st : DecActiveState α} (hr : st.Rep S) (I : Interval α) :
    let res := st.deleteWithCost I
    res.1.1.Rep (S.erase I) ∧
    res.1.1.initN = st.initN ∧
    res.1.2.Pairwise (· < ·) ∧
    (∀ K, K ∈ res.1.2 ↔ K ∈ activeSet (S.erase I) ∧ K ∉ activeSet S) ∧
    res.2 ≤ (16 * Nat.log 2 (st.initN + 2) + 22) * (res.1.2.length + 1) := by
  obtain ⟨hS_le, hfv, hfel, hv_all, hh_all, hvals, hmem⟩ := hr
  have hd' : DistinctEndpoints (S.erase I) :=
    ⟨fun a ha b hb h => hd.1 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) h,
     fun a ha b hb h => hd.2.1 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) h,
     fun a ha b hb => hd.2.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩
  obtain ⟨hv_all', hh_all', _, _, htl_all', hc_all⟩ := RangeMinTree.deleteWithCost_spec ⟨I⟩ hv_all
  have hvals' : ∀ p ∈ (RangeMinTree.deleteWithCost ⟨I⟩ st.all).1.toList,
      p.2 = none ∨ p.2 = some p.1.val := by
    intro p hp
    rw [htl_all', RangeMinTree.eraseKeyList_eq_map, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    split_ifs
    · exact Or.inl rfl
    · exact hvals q hq
  have hmem' : ∀ K, K ∈ S.erase I ↔
      (StartOrd.mk K, some K) ∈ (RangeMinTree.deleteWithCost ⟨I⟩ st.all).1.toList := by
    intro K
    rw [htl_all', RangeMinTree.eraseKeyList_eq_map, List.mem_map, Finset.mem_erase]
    constructor
    · rintro ⟨hKI, hKS⟩
      refine ⟨(⟨K⟩, some K), (hmem K).mp hKS, ?_⟩
      have hne : StartOrd.mk I ≠ ⟨K⟩ := fun h => hKI (StartOrd.mk.inj h).symm
      simp [hne]
    · rintro ⟨⟨qk, qv⟩, hq, hqe⟩
      dsimp only at hqe
      split_ifs at hqe with heq
      · cases hqe
      · cases hqe
        exact ⟨fun hKI => heq (congrArg StartOrd.mk hKI.symm), (hmem K).mpr hq⟩
  have hf_card : st.front.elements.card ≤ st.initN := by
    rw [hfel, Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
    exact (Finset.card_le_card (activeSet_subset S)).trans hS_le
  have hh_f := avl_cachedHeight_le_two_mul_log hfv
  have hlog_f : Nat.log 2 (st.front.elements.card + 1) ≤ Nat.log 2 (st.initN + 2) :=
    Nat.log_mono_right (by omega)
  have hlog_all : Nat.log 2 st.initN ≤ Nat.log 2 (st.initN + 2) := Nat.log_mono_right (by omega)
  have hcCont := AVLTree.searchVisits_le_cachedHeight hfv.heightConsistent ⟨I⟩
  have hcont_iff : AVLTree.contains ⟨I⟩ st.front = true ↔ I ∈ activeSet S := by
    rw [AVLTree.contains_eq_true hfv.ordered, hfel, Finset.mem_image]
    exact ⟨fun ⟨J, hJ, hJI⟩ => (StartOrd.mk.inj hJI) ▸ hJ, fun h => ⟨I, h, rfl⟩⟩
  dsimp only
  unfold DecActiveState.deleteWithCost
  dsimp only
  by_cases hIact : AVLTree.contains ⟨I⟩ st.front = true
  · simp only [hIact, ↓reduceIte]
    have hIaS : I ∈ activeSet S := hcont_iff.mp hIact
    have hf1v : (AVLTree.erase ⟨I⟩ st.front).Valid := AVLTree.valid_erase hfv ⟨I⟩
    have hf1el : (AVLTree.erase ⟨I⟩ st.front).elements =
        ((activeSet S).erase I).image StartOrd.mk := by
      rw [AVLTree.elements_erase hfv.ordered ⟨I⟩, hfel,
        Finset.image_erase (fun a b h => by cases h; rfl)]
    have hf1sub : (AVLTree.erase ⟨I⟩ st.front).elements ⊆
        (activeSet (S.erase I)).image StartOrd.mk := by
      rw [hf1el]
      intro x hx
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hJI, hJa⟩ := Finset.mem_erase.mp hJ
      exact Finset.mem_image.mpr ⟨J, activeSet_subset_erase hJa hJI, rfl⟩
    obtain ⟨hp_none, hp_some, hp_cost⟩ := avlPredWithCost_spec ⟨I⟩ hf1v
    obtain ⟨hs_none, hs_some, hs_cost⟩ := avlSuccWithCost_spec ⟨I⟩ hf1v
    have hlo_act : ∀ lo, (avlPredWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1 = some lo →
        lo.val ∈ activeSet (S.erase I) := by
      intro lo hlo
      have hm := hf1sub (hp_some lo hlo).1
      obtain ⟨J, hJ, hJeq⟩ := Finset.mem_image.mp hm
      exact (StartOrd.ext_iff.mp hJeq) ▸ hJ
    have hhi_act : ∀ hi, (avlSuccWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1 = some hi →
        hi.val ∈ activeSet (S.erase I) := by
      intro hi hhi
      have hm := hf1sub (hs_some hi hhi).1
      obtain ⟨J, hJ, hJeq⟩ := Finset.mem_image.mp hm
      exact (StartOrd.ext_iff.mp hJeq) ▸ hJ
    have hdisj : ∀ J ∈ S.erase I,
        inOpenBounds (avlPredWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1
          (avlSuccWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1 ⟨J⟩ →
        StartOrd.mk J ∉ (AVLTree.erase ⟨I⟩ st.front).elements := by
      intro J _ hbd hJm
      rcases lt_trichotomy (StartOrd.mk J) ⟨I⟩ with hlt | heq | hgt
      · cases hp : (avlPredWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1 with
        | none => exact not_lt_of_ge (hp_none hp ⟨J⟩ hJm) hlt
        | some lo =>
          rw [hp] at hbd
          exact not_lt_of_ge ((hp_some lo hp).2.2 ⟨J⟩ hJm hlt) hbd.1
      · rw [hf1el, Finset.mem_image] at hJm
        obtain ⟨K, hK, hKJ⟩ := hJm
        exact (Finset.mem_erase.mp hK).1 (StartOrd.mk.inj (hKJ.trans heq))
      · cases hs : (avlSuccWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1 with
        | none => exact not_lt_of_ge (hs_none hs ⟨J⟩ hJm) hgt
        | some hi =>
          rw [hs] at hbd
          exact not_lt_of_ge ((hs_some hi hs).2.2 ⟨J⟩ hJm hgt) hbd.2
    -- Characterization: `K ∈ activeSet (S.erase I) \ activeSet S` iff `⟨K⟩ ∈ (lo?, hi?)`.
    have hnew_iff_bounds : ∀ K ∈ activeSet (S.erase I),
        K ∉ activeSet S ↔
          inOpenBounds (avlPredWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1
            (avlSuccWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1 ⟨K⟩ := by
      intro K hKa'
      have hK_er : K ∈ S.erase I := activeSet_subset _ hKa'
      have hKI : K ≠ I := (Finset.mem_erase.mp hK_er).1
      have hKS : K ∈ S := Finset.mem_of_mem_erase hK_er
      constructor
      · intro hKnotA
        -- Since `K` is active in `S.erase I` but inactive in `S`, `I` MUST be contained in `K`!
        have hcIK : ContainedIn I K := by
          by_contra hnotc
          apply hKnotA
          rw [mem_activeSet_iff]
          refine ⟨hKS, fun J hJS hJK hcJK => ?_⟩
          by_cases hJI : J = I
          · exact hnotc (hJI ▸ hcJK)
          · exact (mem_activeSet_iff.mp hKa').2 J (Finset.mem_erase.mpr ⟨hJI, hJS⟩) hJK hcJK
        have hKst_lt : K.start < I.start :=
          lt_of_le_of_ne hcIK.1 (fun h => hKI (hd.1 K hKS I (activeSet_subset S hIaS) h))
        have hIfin_lt : I.finish < K.finish :=
          lt_of_le_of_ne hcIK.2 (fun h => hKI (hd.2.1 K hKS I (activeSet_subset S hIaS) h.symm))
        constructor
        · cases hp : (avlPredWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1 with
          | none => trivial
          | some lo =>
            have hloA' := hlo_act lo hp
            have hlo_lt_I := (hp_some lo hp).2.1
            have hlo_mem := (hp_some lo hp).1
            rw [hf1el, Finset.mem_image] at hlo_mem
            obtain ⟨L, hL, hLlo⟩ := hlo_mem
            have hLaS := (Finset.mem_erase.mp hL).2
            have hlo_st_lt : lo.val.start < I.start :=
              ((activeSet_order_equiv (hLlo ▸ hLaS) hIaS).2.1).mp hlo_lt_I
            have hlo_fin_lt : lo.val.finish < I.finish :=
              (activeSet_monotonic (hLlo ▸ hLaS) hIaS).mp hlo_st_lt
            have hlo_fin_K : lo.val.finish < K.finish := lt_trans hlo_fin_lt hIfin_lt
            exact (activeSet_order_equiv hloA' hKa').2.1.mpr
              ((activeSet_monotonic hloA' hKa').mpr hlo_fin_K)
        · cases hs : (avlSuccWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1 with
          | none => trivial
          | some hi =>
            have hhi_gt_I := (hs_some hi hs).2.1
            have hhi_mem := (hs_some hi hs).1
            rw [hf1el, Finset.mem_image] at hhi_mem
            obtain ⟨R, hR, hRhi⟩ := hhi_mem
            have hRaS := (Finset.mem_erase.mp hR).2
            have hI_st_lt : I.start < hi.val.start :=
              ((activeSet_order_equiv hIaS (hRhi ▸ hRaS)).2.1).mp hhi_gt_I
            exact Or.inl (lt_trans hKst_lt hI_st_lt)
      · intro hbd hKaS
        have hKm : StartOrd.mk K ∈ (AVLTree.erase ⟨I⟩ st.front).elements := by
          rw [hf1el]; exact Finset.mem_image.mpr ⟨K, Finset.mem_erase.mpr ⟨hKI, hKaS⟩, rfl⟩
        exact hdisj K hK_er hbd hKm
    have hcard_er : (S.erase I).card ≤ st.initN := Finset.card_erase_le.trans hS_le
    obtain ⟨hresv, hrespw, hresmem, hresel, hresc⟩ :=
      activateRangeWithCost_spec hd' hv_all' hvals' hmem'
        (avlSuccWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1 hhi_act
        st.initN (avlPredWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1
        (AVLTree.erase ⟨I⟩ st.front) hf1v hf1sub hlo_act hdisj
        ((Finset.card_filter_le _ _).trans hcard_er)
    have hcEr := AVLTree.eraseVisits_le_cachedHeight hfv.heightConsistent ⟨I⟩
    have hh_f1 : (AVLTree.erase ⟨I⟩ st.front).cachedHeight ≤ st.front.cachedHeight :=
      (AVLTree.cachedHeight_erase_bounds hfv ⟨I⟩).1
    have hlog_er : Nat.log 2 ((S.erase I).card + 1) ≤ Nat.log 2 (st.initN + 2) :=
      Nat.log_mono_right (by omega)
    refine ⟨⟨hcard_er, hresv, ?_, hv_all', hh_all'.trans_le hh_all, hvals', hmem'⟩, trivial,
      hrespw, ?_, ?_⟩
    · rw [hresel, hf1el]
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨J, ⟨hJI, hJa⟩, rfl⟩ | ⟨J, ⟨hJa', _⟩, rfl⟩)
        · exact ⟨J, activeSet_subset_erase hJa hJI, rfl⟩
        · exact ⟨J, hJa', rfl⟩
      · rintro ⟨J, hJa', rfl⟩
        by_cases hJa : J ∈ activeSet S
        · have hJI : J ≠ I := (Finset.mem_erase.mp (activeSet_subset _ hJa')).1
          exact Or.inl ⟨J, ⟨hJI, hJa⟩, rfl⟩
        · exact Or.inr ⟨J, ⟨hJa', (hnew_iff_bounds J hJa').mp hJa⟩, rfl⟩
    · intro K
      rw [hresmem K]
      constructor
      · rintro ⟨hKa', hbd⟩; exact ⟨hKa', (hnew_iff_bounds K hKa').mpr hbd⟩
      · rintro ⟨hKa', hnotA⟩; exact ⟨hKa', (hnew_iff_bounds K hKa').mp hnotA⟩
    · set actList := (activateRangeWithCost (RangeMinTree.deleteWithCost ⟨I⟩ st.all).1
        (avlSuccWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1 st.initN
        (avlPredWithCost ⟨I⟩ (AVLTree.erase ⟨I⟩ st.front)).1
        (AVLTree.erase ⟨I⟩ st.front)).1.2
      have hmul : (2 * (RangeMinTree.deleteWithCost ⟨I⟩ st.all).1.height +
            2 * Nat.log 2 ((S.erase I).card + 1) + 4) * (actList.length + 1) ≤
          (4 * Nat.log 2 (st.initN + 2) + 8) * (actList.length + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith only [hc_all, hh_all, hlog_all, hcCont, hcEr, hp_cost, hs_cost,
        hh_f, hh_f1, hlog_f, hresc, hmul]
  · have hIact_f : AVLTree.contains ⟨I⟩ st.front = false := Bool.eq_false_iff.mpr hIact
    simp only [hIact_f, Bool.false_eq_true, ↓reduceIte]
    have hInotA : I ∉ activeSet S := fun h => hIact (hcont_iff.mpr h)
    have hact_eq := activeSet_erase_of_not_active hInotA
    refine ⟨⟨Finset.card_erase_le.trans hS_le, hfv, by rw [hact_eq]; exact hfel,
      hv_all', hh_all'.trans_le hh_all, hvals', hmem'⟩, trivial, List.Pairwise.nil, ?_, ?_⟩
    · intro K; simp [hact_eq]
    · simp only [List.length_nil]; omega

/-- Amortized `O(log n)` deletion potential bound for `DecActiveState`: each initial interval is
activated at most once (`main.tex:475-478`). -/
theorem DecActiveState.deleteWithCost_amortized {S : Finset (Interval α)}
    (hd : DistinctEndpoints S) {st : DecActiveState α} (hr : st.Rep S) (I : Interval α) :
    let res := st.deleteWithCost I
    let C := 16 * Nat.log 2 (st.initN + 2) + 22
    let pot := fun (T : Finset (Interval α)) => C * (T.card - (activeSet T).card)
    res.2 + pot (S.erase I) ≤ C + pot S := by
  obtain ⟨_, _, hpw, hmem, hcost⟩ := st.deleteWithCost_spec hd hr I
  have hnd : (st.deleteWithCost I).1.2.Nodup := hpw.imp (fun h => ne_of_lt h)
  -- Accounting: `(S.erase I).card - |active(S.erase I)| + |newlyActivated| ≤ S.card - |active(S)|`.
  have hpot_drop : ((S.erase I).card - (activeSet (S.erase I)).card) +
      (st.deleteWithCost I).1.2.length ≤ S.card - (activeSet S).card := by
    have hact_le_S : (activeSet S).card ≤ S.card := Finset.card_le_card (activeSet_subset S)
    have hact_le_er : (activeSet (S.erase I)).card ≤ (S.erase I).card :=
      Finset.card_le_card (activeSet_subset (S.erase I))
    by_cases hIact : I ∈ activeSet S
    · have hIS : I ∈ S := activeSet_subset S hIact
      have hcard_er : (S.erase I).card + 1 = S.card := Finset.card_erase_add_one hIS
      have hdisj : Disjoint ((activeSet S).erase I) (st.deleteWithCost I).1.2.toFinset := by
        rw [Finset.disjoint_left]
        intro K h1 h2
        exact ((hmem K).mp (List.mem_toFinset.mp h2)).2 (Finset.mem_of_mem_erase h1)
      have hsub : (activeSet S).erase I ∪ (st.deleteWithCost I).1.2.toFinset ⊆
          activeSet (S.erase I) := by
        intro K hK
        rw [Finset.mem_union] at hK
        rcases hK with h1 | h2
        · obtain ⟨hKI, hKa⟩ := Finset.mem_erase.mp h1
          exact activeSet_subset_erase hKa hKI
        · exact ((hmem K).mp (List.mem_toFinset.mp h2)).1
      have hu := Finset.card_union_of_disjoint hdisj
      have hle := Finset.card_le_card hsub
      have hca := Finset.card_erase_add_one hIact
      have hndc := List.toFinset_card_of_nodup hnd
      omega
    · have hact_eq := activeSet_erase_of_not_active hIact
      have hnil : (st.deleteWithCost I).1.2 = [] := by
        cases h : (st.deleteWithCost I).1.2 with
        | nil => rfl
        | cons K _ =>
          have := (hmem K).mp (h ▸ List.mem_cons_self ..)
          rw [hact_eq] at this; exact absurd this.1 this.2
      rw [hnil, List.length_nil, hact_eq]
      have := Finset.card_erase_le (s := S) (a := I)
      omega
  dsimp only
  nlinarith only [hcost, hpot_drop]

/-- **Lemma 6 (`lemma:decremental_active`, `main.tex:439-444`)**: Unified theorem certifying BOTH
(1) the insert-only active-set structure `IncActiveState` (`O(log n)` amortized per insertion) and
(2) the delete-only active-set structure `DecActiveState` (`O(n log n)` build, `O(log n)` amortized
per deletion). -/
theorem lemma_decremental_active :
    (∀ (maxN : ℕ) (S : Finset (Interval α)) (st : IncActiveState α) (I : Interval α),
      st.Rep S → S.card ≤ maxN →
      let res := st.insertWithCost I
      res.1.1.Rep (insert I S) ∧
      res.2 + (12 * Nat.log 2 (maxN + 2) + 12) * (activeSet (insert I S)).card ≤
        2 * (12 * Nat.log 2 (maxN + 2) + 12) +
          (12 * Nat.log 2 (maxN + 2) + 12) * (activeSet S).card) ∧
    (∀ (S₀ : Finset (Interval α)), DistinctEndpoints S₀ →
      let b := DecActiveState.buildWithCost S₀
      b.1.Rep S₀ ∧ b.2 ≤ (6 * Nat.log 2 (S₀.card + 2) + 12) * (S₀.card + 1)) ∧
    (∀ (S : Finset (Interval α)) (st : DecActiveState α) (I : Interval α),
      DistinctEndpoints S → st.Rep S →
      let res := st.deleteWithCost I
      let C := 16 * Nat.log 2 (st.initN + 2) + 22
      res.1.1.Rep (S.erase I) ∧
      res.2 + C * ((S.erase I).card - (activeSet (S.erase I)).card) ≤
        C + C * (S.card - (activeSet S).card)) :=
  ⟨fun _ _ st I hr hm =>
     ⟨(st.insertWithCost_spec hr I).1, st.insertWithCost_amortized hr I hm⟩,
   fun _ hd => ⟨(DecActiveState.buildWithCost_spec hd).1,
     (DecActiveState.buildWithCost_spec hd).2.2⟩,
   fun _ st I hd hr =>
     ⟨(st.deleteWithCost_spec hd hr I).1, st.deleteWithCost_amortized hd hr I⟩⟩

end DecActive

/-! ### §2.2 Greedy-Tree Predecessor Range & Reconnection Partitions -/

section GreedyTreeCombinatorics

variable {α : Type} [LinearOrder α]

/-- **Proposition 7 (`proposition:predecessors_range`, `main.tex:485-496`)**: The greedy
predecessors `{I' ∈ activeSet S | LC(activeSet S, I') = some I}` of any interval `I` form a
contiguous range in `activeSet S` ordered by `<` (`≺`). -/
theorem proposition_predecessors_range {S : Finset (Interval α)}
    {I I₁ I₂ I₃ : Interval α}
    (_h1 : I₁ ∈ activeSet S) (_h2 : I₂ ∈ activeSet S) (_h3 : I₃ ∈ activeSet S)
    (h13 : I₁ ≤ I₃) (h32 : I₃ ≤ I₂)
    (hlc1 : leftmostCompatible (activeSet S) I₁ = some I)
    (hlc2 : leftmostCompatible (activeSet S) I₂ = some I) :
    leftmostCompatible (activeSet S) I₃ = some I := by
  have h13f : I₁.finish ≤ I₃.finish := Interval.finish_le_of_le h13
  have h32f : I₃.finish ≤ I₂.finish := Interval.finish_le_of_le h32
  obtain ⟨J₃, hlc3, hJ₃_le_I⟩ := leftmostCompatible_mono h32f hlc2
  obtain ⟨J₁, hlc1', hJ₁_le_J₃⟩ := leftmostCompatible_mono h13f hlc3
  rw [hlc1] at hlc1'
  cases hlc1'
  have hEq : J₃ = I := le_antisymm hJ₃_le_I hJ₁_le_J₃
  exact hEq ▸ hlc3

/-- Same predecessor-range contiguity when `LC` is `none` (children of the artificial root `⊥`). -/
theorem proposition_predecessors_range_none {S : Finset (Interval α)}
    {I₁ I₃ : Interval α} (h13 : I₁ ≤ I₃)
    (hlc1 : leftmostCompatible (activeSet S) I₁ = none) :
    leftmostCompatible (activeSet S) I₃ = none := by
  rw [leftmostCompatible_eq_none_iff] at hlc1 ⊢
  intro K hK
  exact lt_of_lt_of_le (hlc1 K hK) (Interval.finish_le_of_le h13)

/-- Immediate successor of `I` in `activeSet S` (the smallest `J ∈ activeSet S` with `I < J`),
or `none` if `I` has no strictly larger active interval. -/
@[expose] def activeSucc (S : Finset (Interval α)) (I : Interval α) : Option (Interval α) :=
  earliestInterval ((activeSet S).filter (fun J => I < J))

/-- Express `activeSucc S I` via `earliestInterval` on active intervals strictly after `I`. -/
theorem activeSucc_eq_earliestInterval (S : Finset (Interval α)) (I : Interval α) :
    activeSucc S I = earliestInterval ((activeSet S).filter (fun J => I < J)) := rfl

/-- **Case-1 counterexample to literal `main.tex:521-527`**: on the 3-interval `DistinctEndpoints`
instance `{c = (0, 1), I = (2, 4), K = (3, 5)}`, all three intervals are active, `LC(S, c) = I`,
`LC(S, I) = none`, deleting `I` activates no new intervals, yet `LC(S \ {I}, c) = K ≠ LC(S, I)`. -/
theorem decremental_reconnection_lc_counterexample :
    ∃ (S : Finset (Interval ℕ)) (c I K : Interval ℕ),
      DistinctEndpoints S ∧
      c ∈ activeSet S ∧ I ∈ activeSet S ∧ K ∈ activeSet S ∧
      leftmostCompatible S c = some I ∧
      leftmostCompatible S I = none ∧
      (∀ J ∈ activeSet (S.erase I), J ∈ activeSet S) ∧
      leftmostCompatible (S.erase I) c = some K ∧
      leftmostCompatible (S.erase I) c ≠ leftmostCompatible S I := by
  let c : Interval ℕ := ⟨0, 1, by omega⟩
  let I : Interval ℕ := ⟨2, 4, by omega⟩
  let K : Interval ℕ := ⟨3, 5, by omega⟩
  let S : Finset (Interval ℕ) := {c, I, K}
  have hcS : c ∈ S := by simp [S]
  have hIS : I ∈ S := by simp [S]
  have hKS : K ∈ S := by simp [S]
  have hmemS : ∀ x, x ∈ S ↔ x = c ∨ x = I ∨ x = K := by intro x; simp [S]
  have hmemEr : ∀ x, x ∈ S.erase I ↔ x = c ∨ x = K := by
    intro x
    simp only [Finset.mem_erase, hmemS]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨by intro h; have := congrArg Interval.start h; simp [c, I] at this, Or.inl rfl⟩
      · exact ⟨by intro h; have := congrArg Interval.start h; simp [K, I] at this,
          Or.inr (Or.inr rfl)⟩
  have hcA : c ∈ activeSet S := by
    rw [mem_activeSet_iff]
    refine ⟨hcS, fun J hJS hne hc => ?_⟩
    rcases (hmemS J).mp hJS with rfl | rfl | rfl
    · exact hne rfl
    · exact absurd hc.2 (by simp [c, I])
    · exact absurd hc.2 (by simp [c, K])
  have hIA : I ∈ activeSet S := by
    rw [mem_activeSet_iff]
    refine ⟨hIS, fun J hJS hne hc => ?_⟩
    rcases (hmemS J).mp hJS with rfl | rfl | rfl
    · exact absurd hc.1 (by simp [c, I])
    · exact hne rfl
    · exact absurd hc.2 (by simp [I, K])
  have hKA : K ∈ activeSet S := by
    rw [mem_activeSet_iff]
    refine ⟨hKS, fun J hJS hne hc => ?_⟩
    rcases (hmemS J).mp hJS with rfl | rfl | rfl
    · exact absurd hc.1 (by simp [c, K])
    · exact absurd hc.1 (by simp [I, K])
    · exact hne rfl
  have hlc_c : leftmostCompatible S c = some I := by
    rw [leftmostCompatible_eq_some_iff]
    refine ⟨hIS, by simp [c, I], fun J hJS hst => ?_⟩
    rcases (hmemS J).mp hJS with rfl | rfl | rfl
    · exact absurd hst (by simp [c])
    · exact le_rfl
    · exact le_of_lt (Interval.lt_of_finish_lt (by simp [I, K]))
  have hlc_I : leftmostCompatible S I = none := by
    rw [leftmostCompatible_eq_none_iff]
    intro J hJS
    rcases (hmemS J).mp hJS with rfl | rfl | rfl <;> simp [c, I, K]
  have hlc_c' : leftmostCompatible (S.erase I) c = some K := by
    rw [leftmostCompatible_eq_some_iff]
    refine ⟨(hmemEr K).mpr (Or.inr rfl), by simp [c, K], fun J hJS hst => ?_⟩
    rcases (hmemEr J).mp hJS with rfl | rfl
    · exact absurd hst (by simp [c])
    · exact le_rfl
  refine ⟨S, c, I, K, ?_, hcA, hIA, hKA, hlc_c, hlc_I, ?_, hlc_c', ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb h
      rcases (hmemS a).mp ha with rfl | rfl | rfl <;>
        rcases (hmemS b).mp hb with rfl | rfl | rfl <;> simp [c, I, K] at h ⊢
    · intro a ha b hb h
      rcases (hmemS a).mp ha with rfl | rfl | rfl <;>
        rcases (hmemS b).mp hb with rfl | rfl | rfl <;> simp [c, I, K] at h ⊢
    · intro a ha b hb h
      rcases (hmemS a).mp ha with rfl | rfl | rfl <;>
        rcases (hmemS b).mp hb with rfl | rfl | rfl <;> simp [c, I, K] at h
  · intro J hJa'
    rcases (hmemEr J).mp (activeSet_subset _ hJa') with rfl | rfl
    · exact hcA
    · exact hKA
  · rw [hlc_c', hlc_I]; simp

/-- **Decremental reconnection partition (repaired `main.tex:519-538`)**: When active interval
`I ∈ activeSet S` is deleted to form `S' = S.erase I`:
1. Every surviving active interval `J ∈ activeSet S \ {I}` with `LC(S, J) ≠ some I` keeps its exact
   same parent `LC(S', J) = LC(S, J)`.
2. Every child `c ∈ activeSet S \ {I}` with `LC(S, c) = some I` receives a new parent `LC(S', c)`
   which is either `some K` for some newly activated `K ∈ activeSet S' \ activeSet S` or equals
   `activeSucc S I` (the immediate successor of `I` in `activeSet S`, or `none` if none exists).
3. Every newly activated `K ∈ activeSet S' \ activeSet S` strictly precedes `activeSucc S I` (and
   hence also strictly precedes `LC(S, I)`). -/
theorem decremental_reconnection_partition {S : Finset (Interval α)}
    {I : Interval α} (hI : I ∈ activeSet S) :
    let S' := S.erase I
    (∀ J ∈ activeSet S, J ≠ I → leftmostCompatible S J ≠ some I →
      leftmostCompatible S' J = leftmostCompatible S J) ∧
    (∀ c ∈ activeSet S, c ≠ I → leftmostCompatible S c = some I →
      leftmostCompatible S' c = activeSucc S I ∨
      ∃ K ∈ activeSet S', K ∉ activeSet S ∧ leftmostCompatible S' c = some K) ∧
    (∀ K ∈ activeSet S', K ∉ activeSet S →
      ∀ P, activeSucc S I = some P → K < P) := by
  dsimp only
  have hIS : I ∈ S := activeSet_subset S hI
  refine ⟨?_, ?_, ?_⟩
  · intro J hJa hJI hneI
    cases hlc : leftmostCompatible S J with
    | none =>
      rw [leftmostCompatible_eq_none_iff] at hlc ⊢
      exact fun K hK => hlc K (Finset.mem_of_mem_erase hK)
    | some P =>
      have hPI : P ≠ I := fun heq => hneI (heq ▸ hlc)
      rw [leftmostCompatible_eq_some_iff]
      exact ⟨Finset.mem_erase.mpr ⟨hPI, leftmostCompatible_mem hlc⟩,
        leftmostCompatible_start_ge hlc,
        fun K hK hst => leftmostCompatible_le hlc (Finset.mem_of_mem_erase hK) hst⟩
  · intro c hca hcI hlc_c
    cases hlc' : leftmostCompatible (S.erase I) c with
    | none =>
      left
      symm
      rw [activeSucc, earliestInterval_eq_none_iff, Finset.filter_eq_empty_iff]
      intro P hPa hIP
      have hPI : P ≠ I := ne_of_gt hIP
      have hP_er : P ∈ S.erase I := Finset.mem_erase.mpr ⟨hPI, activeSet_subset S hPa⟩
      have hcP : c.finish ≤ P.start :=
        le_trans (leftmostCompatible_start_ge hlc_c)
          (le_of_lt ((activeSet_order_equiv hI hPa).1.mp hIP))
      exact not_le_of_gt ((leftmostCompatible_eq_none_iff.mp hlc') P hP_er) hcP
    | some K =>
      have hKa' : K ∈ activeSet (S.erase I) :=
        mem_activeSet_iff.mpr (leftmostCompatible_isActive hlc')
      by_cases hKa : K ∈ activeSet S
      · left
        have hKI : K ≠ I := (Finset.mem_erase.mp (leftmostCompatible_mem hlc')).1
        have hIK : I < K :=
          lt_of_le_of_ne (leftmostCompatible_le hlc_c (activeSet_subset S hKa)
            (leftmostCompatible_start_ge hlc')) (Ne.symm hKI)
        symm
        unfold activeSucc
        have hne : ((activeSet S).filter (fun J => I < J)).Nonempty :=
          ⟨K, Finset.mem_filter.mpr ⟨hKa, hIK⟩⟩
        rw [earliestInterval_of_nonempty hne]
        congr 1
        apply le_antisymm
        · exact Finset.min'_le _ K (Finset.mem_filter.mpr ⟨hKa, hIK⟩)
        · have hm := Finset.mem_filter.mp (Finset.min'_mem _ hne)
          have hne_m : ((activeSet S).filter (fun J => I < J)).min' hne ≠ I := ne_of_gt hm.2
          have hm_er : ((activeSet S).filter (fun J => I < J)).min' hne ∈ S.erase I :=
            Finset.mem_erase.mpr ⟨hne_m, activeSet_subset S hm.1⟩
          have hc_m : c.finish ≤ (((activeSet S).filter (fun J => I < J)).min' hne).start :=
            le_trans (leftmostCompatible_start_ge hlc_c)
              (le_of_lt ((activeSet_order_equiv hI hm.1).1.mp hm.2))
          exact leftmostCompatible_le hlc' hm_er hc_m
      · exact Or.inr ⟨K, hKa', hKa, rfl⟩
  · intro K hKa' hKnotA P hsucc
    have hPm := Finset.mem_filter.mp (earliestInterval_mem hsucc)
    have hPa : P ∈ activeSet S := hPm.1
    have hIP : I < P := hPm.2
    have hKS : K ∈ S := Finset.mem_of_mem_erase (activeSet_subset _ hKa')
    have hcIK : ContainedIn I K := by
      by_contra hnotc
      apply hKnotA
      rw [mem_activeSet_iff]
      refine ⟨hKS, fun J hJS hJK hcJK => ?_⟩
      by_cases hJI : J = I
      · exact hnotc (hJI ▸ hcJK)
      · exact (mem_activeSet_iff.mp hKa').2 J (Finset.mem_erase.mpr ⟨hJI, hJS⟩) hJK hcJK
    have hPI : P ≠ I := ne_of_gt hIP
    have hP_er : P ∈ S.erase I := Finset.mem_erase.mpr ⟨hPI, activeSet_subset S hPa⟩
    have hK_st_lt_P : K.start < P.start :=
      lt_of_le_of_lt hcIK.1 ((activeSet_order_equiv hI hPa).1.mp hIP)
    have hPK : P ≠ K := fun heq => lt_irrefl _ (heq ▸ hK_st_lt_P)
    have hnotc : ¬ ContainedIn P K := (mem_activeSet_iff.mp hKa').2 P hP_er hPK
    have hKf_lt_Pf : K.finish < P.finish := by
      by_contra hge
      exact hnotc ⟨le_of_lt hK_st_lt_P, le_of_not_gt hge⟩
    exact Interval.lt_of_finish_lt hKf_lt_Pf

/-- **Incremental reconnection partition (Remark 9, `main.tex:601-616`)**: When `I` is inserted
into `S` (forming `S' = insert I S`) and `I ∈ activeSet S'`:
1. Every surviving active interval `c ∈ activeSet S ∩ activeSet S'` whose `LC` changes receives
   new parent `LC(S', c) = some I`.
2. At most ONE surviving non-deactivated parent `P ∈ activeSet S ∩ activeSet S'` loses a child to
   `I`: if `P₁ < P₂` in `activeSet S` are old parents of surviving intervals switching to `I`, then
   `P₁` MUST be deactivated (`P₁ ∉ activeSet S'`). -/
theorem incremental_reconnection_partition {S : Finset (Interval α)}
    {I : Interval α} (_hI : I ∈ activeSet (insert I S)) :
    let S' := insert I S
    (∀ c ∈ activeSet S, c ∈ activeSet S' →
      leftmostCompatible S' c ≠ leftmostCompatible S c →
      leftmostCompatible S' c = some I) ∧
    (∀ P₁ P₂ c₁ c₂,
      P₁ ∈ activeSet S → P₂ ∈ activeSet S → P₁ < P₂ →
      c₁ ∈ activeSet S → c₂ ∈ activeSet S →
      leftmostCompatible S c₁ = some P₁ → leftmostCompatible S c₂ = some P₂ →
      leftmostCompatible S' c₁ = some I → leftmostCompatible S' c₂ = some I →
      P₁ ∉ activeSet S') := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro c _ _ hne
    cases hlc' : leftmostCompatible (insert I S) c with
    | none =>
      exfalso; apply hne
      symm
      rw [hlc', leftmostCompatible_eq_none_iff]
      rw [leftmostCompatible_eq_none_iff] at hlc'
      exact fun K hK => hlc' K (Finset.mem_insert_of_mem hK)
    | some J =>
      by_cases hJI : J = I
      · exact hJI ▸ rfl
      · exfalso; apply hne
        have hJS : J ∈ S := (Finset.mem_insert.mp (leftmostCompatible_mem hlc')).resolve_left hJI
        symm
        rw [hlc', leftmostCompatible_eq_some_iff]
        exact ⟨hJS, leftmostCompatible_start_ge hlc',
          fun K hK hst => leftmostCompatible_le hlc' (Finset.mem_insert_of_mem hK) hst⟩
  · intro P₁ P₂ c₁ c₂ hP₁a hP₂a hP₁₂ _ _ hlc1 hlc2 hlc1' hlc2' hP₁a'
    have hP₁_not_c2 : P₁.start < c₂.finish := by
      by_contra hge
      have hle := leftmostCompatible_le hlc2 (activeSet_subset S hP₁a) (le_of_not_gt hge)
      exact not_lt_of_ge hle hP₁₂
    have hc2_I : c₂.finish ≤ I.start := leftmostCompatible_start_ge hlc2'
    have hI_le_P₁ : I ≤ P₁ :=
      leftmostCompatible_le hlc1' (Finset.mem_insert_of_mem (leftmostCompatible_mem hlc1))
        (leftmostCompatible_start_ge hlc1)
    have hP₁_st_lt_I : P₁.start < I.start := lt_of_lt_of_le hP₁_not_c2 hc2_I
    have hIP₁_ne : I ≠ P₁ := fun heq => lt_irrefl _ (heq ▸ hP₁_st_lt_I)
    have hcIP₁ : ContainedIn I P₁ := ⟨le_of_lt hP₁_st_lt_I, Interval.finish_le_of_le hI_le_P₁⟩
    exact (mem_activeSet_iff.mp hP₁a').2 I (Finset.mem_insert_self I S) hIP₁_ne hcIP₁

end GreedyTreeCombinatorics

end Papers.arxiv_2203_14310

