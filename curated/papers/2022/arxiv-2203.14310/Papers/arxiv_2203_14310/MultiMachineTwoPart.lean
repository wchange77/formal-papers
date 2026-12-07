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

public import Papers.arxiv_2203_14310.MultiMachineTwoFormA
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Two-Machine Per-Part DP Build & `O(log² |P|)` Entry Query (§3.1)

This module completes the per-part engine for Section 3.1 (`main.tex:1025-1084`):

1. **Form-(b) evaluation (`evalFormBWithCost`)**: handles transitions `(ba)` via
   `evalFormAWithCost` and `(bb)` via `GreedyETT.lcaWithCost` + `GreedyETT.skipChainToAncWithCost`
   followed by `evalFormAWithCost`, in `O(log² |P|)` visits.
2. **Form-(c) evaluation (`evalFormCWithCost`)**: handles transitions `(ca)` via
   `evalFormAWithCost` and `(cb)` via `evalFormBWithCost`, in `O(log² |P|)` visits.
3. **Reverse-sweep build (`TwoMachinePart.buildWithCost`)**: builds `TwoPartBase` and fills
   `tblB` and `tblC` in decreasing interval order in `O(|P| log² |P|)` visits.
4. **Entry-state query (`TwoMachinePart.evalEntryWithCost`)**: evaluates any valid rounded entry
   `(Slot.orig u₁, Slot.orig u₂)` (`u₁ ≤ u₂`) in `O(log² |P|)` visits, matching
   `slotSimList 2 (pairSlots (Slot.orig u₁, Slot.orig u₂)) (P.sort (· ≤ ·))` exactly up to
   multiset equality.

## Main definitions

- `evalFormBWithCost`, `evalFormCWithCost`.
- `TwoMachinePart`, `TwoMachinePart.Rep`, `TwoMachinePart.buildWithCost`,
  `TwoMachinePart.evalEntryWithCost`.

## Main results

- `evalFormBWithCost_spec`, `evalFormCWithCost_spec`.
- `TwoMachinePart.buildWithCost_spec`, `TwoMachinePart.evalEntryWithCost_spec`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section FormBC

variable {α : Type} [LinearOrder α]

/-- Evaluate a form-(b) 2-machine state `(Slot.real I₁, Slot.real I₂)` (`I₁ ∈ P`,
`I₂ ∈ activeSet P`, `I₁ < I₂`, `I₂.start < I₁.finish`) in `O(log² |P|)` visits
(`main.tex:1076-1080`). -/
@[expose] def evalFormBWithCost (b : TwoPartBase α)
    (tblB tblC : AVLMap (Interval α) ((Slot α × Slot α) × ℕ))
    (I₁ I₂ : Interval α) : ((Slot α × Slot α) × ℕ) × ℕ :=
  let q := nextGreedyStateWithCost b.t2 b.t1 (by omega : 1 ≤ 2)
    (pairSlots (Slot.real I₁, Slot.real I₂))
  match q.1 with
  | none => (((Slot.real I₁, Slot.real I₂), 0), q.2 + 1)
  | some (I₃, _) =>
    if I₂.finish ≤ I₃.start then
      let rA := evalFormAWithCost b tblB tblC (Slot.real I₁) I₃
      ((rA.1.1, rA.1.2 + 1), q.2 + rA.2 + 1)
    else
      let lca := b.ett.lcaWithCost I₂ I₃
      match lca.1 with
      | none =>
        let d1 := b.ett.depthWithCost I₂
        let e1 := b.ett.exitWithCost I₂
        let d2 := b.ett.depthWithCost I₃
        let e2 := b.ett.exitWithCost I₃
        (((Slot.real (e1.1.getD I₂), Slot.real (e2.1.getD I₃)),
          1 + (d1.1.getD 1 - 1) + (d2.1.getD 1 - 1)),
          q.2 + lca.2 + d1.2 + e1.2 + d2.2 + e2.2 + 1)
      | some Kstar =>
        let sk1 := b.ett.skipChainToAncWithCost Kstar I₂
        let sk2 := b.ett.skipChainToAncWithCost Kstar I₃
        let Smin := min sk1.1.1 sk2.1.1
        let rA := evalFormAWithCost b tblB tblC (Slot.real Smin) Kstar
        ((rA.1.1, 1 + sk1.1.2 + sk2.1.2 + 1 + rA.1.2),
          q.2 + lca.2 + sk1.2 + sk2.2 + rA.2 + 1)

/-- Evaluate a form-(c) 2-machine state `(Slot.real I₁, Slot.real I₂)` (`I₂ ∈ P \ activeSet P`,
`I₁ = prevAct[I₂]`) in `O(log² |P|)` visits (`main.tex:1082-1083`). -/
@[expose] def evalFormCWithCost (b : TwoPartBase α)
    (tblB tblC : AVLMap (Interval α) ((Slot α × Slot α) × ℕ))
    (I₁ I₂ : Interval α) : ((Slot α × Slot α) × ℕ) × ℕ :=
  let q := nextGreedyStateWithCost b.t2 b.t1 (by omega : 1 ≤ 2)
    (pairSlots (Slot.real I₁, Slot.real I₂))
  match q.1 with
  | none => (((Slot.real I₁, Slot.real I₂), 0), q.2 + 1)
  | some (I₃, _) =>
    if I₂.finish ≤ I₃.start then
      let rA := evalFormAWithCost b tblB tblC (Slot.real I₁) I₃
      ((rA.1.1, rA.1.2 + 1), q.2 + rA.2 + 1)
    else
      let rB := evalFormBWithCost b tblB tblC I₂ I₃
      ((rB.1.1, rB.1.2 + 1), q.2 + rB.2 + 1)

private theorem earliestCommonAnc_pair (P : Finset (Interval α)) (I J : Interval α) :
    earliestCommonAnc P ![I, J] = greedyLca (activeSet P) I J := by
  cases h : greedyLca (activeSet P) I J with
  | none =>
    rw [earliestCommonAnc_eq_none_iff]
    intro K hKA j₁ j₂ hne h1 h2
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hne
    · exact greedyLca_eq_none_iff.mp h K hKA ⟨h1, h2⟩
    · exact greedyLca_eq_none_iff.mp h K hKA ⟨h2, h1⟩
    · exact absurd rfl hne
  | some Kstar =>
    obtain ⟨hKA, h1, h2, hmin⟩ := greedyLca_eq_some_iff.mp h
    rw [earliestCommonAnc_eq_some_iff]
    refine ⟨hKA, ⟨0, 1, by decide, h1, h2⟩, fun M hMA ⟨j₁, j₂, hne, hm1, hm2⟩ => ?_⟩
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hne
    · exact hmin M hMA hm1 hm2
    · exact hmin M hMA hm2 hm1
    · exact absurd rfl hne

theorem slotStep_pair_compat (s₁ : Slot α) (I₂ I₃ : Interval α)
    (hs₁_lt : s₁ < Slot.real I₂) (hs₁_av : Slot.avail s₁ I₃) (h23 : I₂.finish ≤ I₃.start) :
    slotStep 2 (pairSlots (s₁, Slot.real I₂)) I₃ = (pairSlots (s₁, Slot.real I₃), 1) := by
  have hlat : latestAvailSlot 2 (pairSlots (s₁, Slot.real I₂)) I₃ = some 1 := by
    rw [latestAvailSlot_eq_listArgmax]
    have hfin : (List.finRange 2).reverse = [1, 0] := by decide
    rw [hfin]
    have ha1 : Slot.avail (Slot.real I₂) I₃ := h23
    simp only [pairSlots_one, pairSlots_zero, List.filter_cons, List.filter_nil, hs₁_av, ha1,
      decide_true, ↓reduceIte, listArgmax_cons, List.foldl_cons, List.foldl_nil,
      not_lt_of_ge (le_of_lt hs₁_lt)]
  rw [slotStep_of_some hlat]
  refine Prod.ext (funext fun j => ?_) rfl
  fin_cases j <;> simp [pairSlots_zero, pairSlots_one]

theorem slotStep_pair_overlap (s₁ : Slot α) (I₂ I₃ : Interval α)
    (hs₁_av : Slot.avail s₁ I₃) (h23 : ¬ I₂.finish ≤ I₃.start) :
    slotStep 2 (pairSlots (s₁, Slot.real I₂)) I₃ = (pairSlots (Slot.real I₃, Slot.real I₂), 1) := by
  have hlat : latestAvailSlot 2 (pairSlots (s₁, Slot.real I₂)) I₃ = some 0 := by
    rw [latestAvailSlot_eq_listArgmax]
    have hfin : (List.finRange 2).reverse = [1, 0] := by decide
    rw [hfin]
    have ha1 : ¬ Slot.avail (Slot.real I₂) I₃ := h23
    simp only [pairSlots_one, pairSlots_zero, List.filter_cons, List.filter_nil, hs₁_av, ha1,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, listArgmax_cons, List.foldl_nil]
  rw [slotStep_of_some hlat]
  refine Prod.ext (funext fun j => ?_) rfl
  fin_cases j <;> simp [pairSlots_zero, pairSlots_one]

private theorem slotStep_pair_both_real (S₁ S₂ K : Interval α)
    (h1 : S₁.finish ≤ K.start) (h2 : S₂.finish ≤ K.start) :
    slotsMultiset (slotStep 2 (pairSlots (Slot.real S₁, Slot.real S₂)) K).1 =
      slotsMultiset (pairSlots (Slot.real (min S₁ S₂), Slot.real K)) ∧
    (slotStep 2 (pairSlots (Slot.real S₁, Slot.real S₂)) K).2 = 1 := by
  have hfin : (List.finRange 2).reverse = [1, 0] := by decide
  have ha0 : Slot.avail (Slot.real S₁) K := h1
  have ha1 : Slot.avail (Slot.real S₂) K := h2
  by_cases hlt : S₂ < S₁
  · have hltS : Slot.real S₂ < Slot.real S₁ := hlt
    have hlat : latestAvailSlot 2 (pairSlots (Slot.real S₁, Slot.real S₂)) K = some 0 := by
      rw [latestAvailSlot_eq_listArgmax, hfin]
      simp only [pairSlots_one, pairSlots_zero, List.filter_cons, List.filter_nil, ha0, ha1,
        decide_true, ↓reduceIte, listArgmax_cons, List.foldl_cons, List.foldl_nil, hltS]
    rw [slotStep_of_some hlat, min_eq_right (le_of_lt hlt)]
    refine ⟨?_, rfl⟩
    have hfn : Function.update (pairSlots (Slot.real S₁, Slot.real S₂)) 0 (Slot.real K) =
        pairSlots (Slot.real K, Slot.real S₂) := by
      funext j; fin_cases j <;> simp [pairSlots_zero, pairSlots_one]
    rw [hfn]
    exact slotsMultiset_pair_comm (Slot.real K) (Slot.real S₂)
  · have hle : S₁ ≤ S₂ := le_of_not_gt hlt
    have hnot : ¬ Slot.real S₂ < Slot.real S₁ := hlt
    have hlat : latestAvailSlot 2 (pairSlots (Slot.real S₁, Slot.real S₂)) K = some 1 := by
      rw [latestAvailSlot_eq_listArgmax, hfin]
      simp only [pairSlots_one, pairSlots_zero, List.filter_cons, List.filter_nil, ha0, ha1,
        decide_true, ↓reduceIte, listArgmax_cons, List.foldl_cons, List.foldl_nil, hnot]
    rw [slotStep_of_some hlat, min_eq_left hle]
    refine ⟨?_, rfl⟩
    have hfn : Function.update (pairSlots (Slot.real S₁, Slot.real S₂)) 1 (Slot.real K) =
        pairSlots (Slot.real S₁, Slot.real K) := by
      funext j; fin_cases j <;> simp [pairSlots_zero, pairSlots_one]
    rw [hfn]

private theorem sort_filter_split_le (P : Finset (Interval α)) {I₃ Kstar : Interval α}
    (hKP : Kstar ∈ P) (h3lt : I₃ < Kstar) :
    (P.filter (fun K => I₃ < K)).sort (· ≤ ·) =
      (P.filter (fun K => I₃ < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·) ++
        Kstar :: (P.filter (fun K => Kstar < K)).sort (· ≤ ·) := by
  set L1 := (P.filter (fun K => I₃ < K)).sort (· ≤ ·)
  set Lpre := (P.filter (fun K => I₃ < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·)
  set Lpost := (P.filter (fun K => Kstar < K)).sort (· ≤ ·)
  have hnd1 : L1.Nodup := Finset.sort_nodup _ _
  have hnd2 : (Lpre ++ Kstar :: Lpost).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.sort_nodup _ _, List.nodup_cons.mpr ⟨?_, Finset.sort_nodup _ _⟩, ?_⟩
    · intro hK; exact lt_irrefl Kstar (Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)).2
    · intro x hx y hy heq; subst heq
      have hxlt : x < Kstar :=
        (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).2.2 Kstar rfl
      rcases List.mem_cons.mp hy with rfl | hyp
      · exact lt_irrefl _ hxlt
      · exact lt_asymm hxlt (Finset.mem_filter.mp ((Finset.mem_sort _).mp hyp)).2
  have hperm : L1.Perm (Lpre ++ Kstar :: Lpost) :=
    (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => by
      dsimp only [L1, Lpre, Lpost]
      rw [List.mem_append, List.mem_cons, Finset.mem_sort, Finset.mem_sort, Finset.mem_sort,
        Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨hxP, hxgt⟩
        rcases lt_trichotomy x Kstar with hlt | rfl | hgt
        · exact Or.inl ⟨hxP, hxgt, fun _ h => by cases h; exact hlt⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hxP, hgt⟩)
      · rintro (⟨hxP, hxgt, _⟩ | rfl | ⟨hxP, hxgt⟩)
        · exact ⟨hxP, hxgt⟩
        · exact ⟨hKP, h3lt⟩
        · exact ⟨hxP, lt_trans h3lt hxgt⟩
  have hpw2 : (Lpre ++ Kstar :: Lpost).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, List.pairwise_cons.mpr ⟨?_, Finset.pairwise_sort _ _⟩, ?_⟩
    · intro y hy; exact le_of_lt (Finset.mem_filter.mp ((Finset.mem_sort _).mp hy)).2
    · intro x hx y hy
      have hxlt : x < Kstar :=
        (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).2.2 Kstar rfl
      rcases List.mem_cons.mp hy with rfl | hyp
      · exact le_of_lt hxlt
      · exact le_of_lt (lt_trans hxlt (Finset.mem_filter.mp ((Finset.mem_sort _).mp hyp)).2)
  exact hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b)
    (Finset.pairwise_sort _ _) hpw2

private theorem twoPart_log_bounds (n : ℕ) :
    5 ≤ Nat.log 2 (2 * n + 4) + 5 ∧
    Nat.log 2 (2 * n + 4) + 5 ≤ (Nat.log 2 (2 * n + 4) + 5) ^ 2 ∧
    Nat.log 2 (n + 1) ≤ Nat.log 2 (2 * n + 4) := by
  have h5 : 5 ≤ Nat.log 2 (2 * n + 4) + 5 := by omega
  exact ⟨h5, by nlinarith only [h5], Nat.log_mono_right (by omega)⟩

/-- Exact specification and `O(log² |P|)` visit bound for `evalFormBWithCost`. -/
theorem evalFormBWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {b : TwoPartBase α} (hb : b.Rep P)
    {cutoff : Option (Interval α)} {tblB tblC : AVLMap (Interval α) ((Slot α × Slot α) × ℕ)}
    (htbl : TwoPartTblRep P b cutoff tblB tblC)
    {I₁ I₂ : Interval α}
    (hI₁P : I₁ ∈ P) (hI₂A : I₂ ∈ activeSet P) (hlt12 : I₁ < I₂) (hov12 : I₂.start < I₁.finish)
    (hcut : ∀ cut, cutoff = some cut → cut ≤ I₂) :
    let res := evalFormBWithCost b tblB tblC I₁ I₂
    let sim := slotSimList 2 (pairSlots (Slot.real I₁, Slot.real I₂))
      ((P.filter (fun K => I₂ < K)).sort (· ≤ ·))
    slotsMultiset (pairSlots res.1.1) = slotsMultiset sim.1 ∧
    res.1.2 = sim.2 ∧
    res.2 ≤ 480 * (Nat.log 2 (2 * P.card + 4) + 5) ^ 2 := by
  set A := activeSet P
  have hI₂P : I₂ ∈ P := activeSet_subset P hI₂A
  have h12lt_slot : Slot.real I₁ < Slot.real I₂ := hlt12
  have hG_in : ∀ j I, pairSlots (Slot.real I₁, Slot.real I₂) j = .real I → I ∈ P := by
    intro j I hj; fin_cases j <;> simp_all [pairSlots_zero, pairSlots_one]
  have hq := prop_next_greedy_state hd (by omega : 1 ≤ 2)
    (pairSlots (Slot.real I₁, Slot.real I₂)) hG_in
  rw [← hb.1, ← hb.2.1] at hq
  set L := Nat.log 2 (2 * P.card + 4) + 5
  obtain ⟨(hL5 : 5 ≤ L), (hLsq : L ≤ L ^ 2), hlogP⟩ := twoPart_log_bounds P.card
  have hq_c : (nextGreedyStateWithCost b.t2 b.t1 (by omega : 1 ≤ 2)
      (pairSlots (Slot.real I₁, Slot.real I₂))).2 ≤ 60 * L ^ 2 + 2 := by
    have hsq : (Nat.log 2 (P.card + 1) + 5) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 := hq.2
    nlinarith only [h2, hsq]
  have hlogEtt : Nat.log 2 (b.ett.tour.nextId + 2) + 1 ≤ L := by
    have hcA : (activeSet P).card ≤ P.card := Finset.card_le_card (activeSet_subset P)
    have hnid := hb.2.2.2.2.1
    have hlog := Nat.log_mono_right (b := 2) (show b.ett.tour.nextId + 2 ≤ 2 * P.card + 4 by omega)
    omega
  have hEtt_sq : (Nat.log 2 (b.ett.tour.nextId + 2) + 1) ^ 2 ≤ L ^ 2 :=
    Nat.pow_le_pow_left hlogEtt 2
  have htail_eq := partTail_pair_real P h12lt_slot
  unfold evalFormBWithCost
  dsimp only
  cases hq1 : (nextGreedyStateWithCost b.t2 b.t1 (by omega : 1 ≤ 2)
      (pairSlots (Slot.real I₁, Slot.real I₂))).1 with
  | none =>
    have hnext_n : nextAcceptedInPart P (by omega : 1 ≤ 2)
        (pairSlots (Slot.real I₁, Slot.real I₂)) = none :=
      nextGreedyState_eq_none_iff.mp (hq.1.symm.trans hq1)
    have hsim := slotSimList_partTail_none (by omega : 1 ≤ 2) hnext_n
    rw [htail_eq] at hsim
    rw [hsim]
    exact ⟨rfl, rfl, by nlinarith only [hq_c, hL5, hLsq]⟩
  | some p =>
    rcases p with ⟨I₃, G'⟩
    have hnext_s : nextAcceptedInPart P (by omega : 1 ≤ 2)
        (pairSlots (Slot.real I₁, Slot.real I₂)) = some I₃ :=
      (nextGreedyState_eq_some_iff.mp (hq.1.symm.trans hq1)).1
    obtain ⟨hI₃P, hI₃av, hI₃gt, hI₃min, _, hsim_split⟩ :=
      slotSimList_partTail_some (by omega : 1 ≤ 2) hnext_s
    rw [htail_eq] at hsim_split
    have hI₂ltI₃ : I₂ < I₃ := hI₃gt I₂ (stateMaxReal_pair_real h12lt_slot)
    have hI₁_av_I₃ : I₁.finish ≤ I₃.start := by
      obtain ⟨j, hj⟩ := hI₃av
      fin_cases j
      · exact hj
      · exact le_trans (Interval.finish_le_of_lt hlt12) hj
    have hmin_form : ∀ K ∈ P, I₂ < K → K < I₃ → K.start < I₁.finish := fun K hKP h2K hK3 => by
      have hna := hI₃min K hKP (fun Im hm => by
        rw [stateMaxReal_pair_real h12lt_slot, Option.some.injEq] at hm; subst hm; exact h2K) hK3 0
      exact lt_of_not_ge hna
    have htwo := lemma_two_machine_cases hd (TwoMachineForm.formB hI₁P hI₂A hlt12 hov12)
      hI₃P hI₂ltI₃ hI₁_av_I₃ hmin_form
    by_cases h23 : I₂.finish ≤ I₃.start
    · -- Case `(ba)`
      simp only [h23, ↓reduceIte] at htwo ⊢
      have hI₃A : I₃ ∈ A := by
        cases htwo with
        | formA _ hA _ _ => exact hA
        | formB _ hA _ _ => exact hA
        | formC _ _ _ hsub _ _ =>
          exact False.elim (not_lt_of_ge hI₁_av_I₃ (lt_of_le_of_lt hsub.1 I₁.lt))
      have hstep_eq := slotStep_pair_compat (Slot.real I₁) I₂ I₃ h12lt_slot hI₁_av_I₃ h23
      have hdom : ∀ X ∈ P, I₃ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start →
          Slot.avail (Slot.real I₁) K := fun X _ h3X K _ _ hcomp =>
        le_trans
          (le_trans hI₁_av_I₃ (le_trans (le_of_lt I₃.lt) (Interval.finish_le_of_le h3X))) hcomp
      obtain ⟨hA1, hA2, hA3⟩ := evalFormAWithCost_spec hd hb htbl hI₃A
        (show Slot.real I₁ < Slot.real I₃ from lt_trans (a := I₁) hlt12 hI₂ltI₃)
        (show Slot.avail (Slot.real I₁) I₃ from hI₁_av_I₃) hdom
        (fun cut hc => le_of_lt (lt_of_le_of_lt (hcut cut hc) hI₂ltI₃))
      have hA3L : (evalFormAWithCost b tblB tblC (Slot.real I₁) I₃).2 ≤ 150 * L ^ 2 := hA3
      rw [hsim_split, hstep_eq]
      refine ⟨hA1, by dsimp only; omega, by nlinarith only [hq_c, hA3L, hL5, hLsq]⟩
    · -- Case `(bb)`
      simp only [h23, ↓reduceIte] at htwo ⊢
      have hI₃A : I₃ ∈ A := by
        cases htwo with
        | formA _ hA _ _ => exact hA
        | formB _ hA _ _ => exact hA
        | formC _ _ _ hsub _ _ =>
          exact False.elim (not_lt_of_ge (le_trans hI₁_av_I₃ hsub.1) hov12)
      have h32s : I₃.start < I₂.finish := lt_of_not_ge h23
      have hstep_eq := slotStep_pair_overlap (Slot.real I₁) I₂ I₃ hI₁_av_I₃ h23
      have hms_swap := slotsMultiset_pair_comm (Slot.real I₃) (Slot.real I₂)
      have hsim_sw := slotSimList_multiset hms_swap ((P.filter (fun K => I₃ < K)).sort (· ≤ ·))
      have hinj : Function.Injective (![I₂, I₃] : Fin 2 → Interval α) := by
        intro j₁ j₂ heq
        fin_cases j₁ <;> fin_cases j₂
        · rfl
        · exact absurd heq (ne_of_lt hI₂ltI₃)
        · exact absurd heq (ne_of_gt hI₂ltI₃)
        · rfl
      have hov_pair : ∀ j₁ j₂ : Fin 2, Overlaps (![I₂, I₃] j₁) (![I₂, I₃] j₂) := by
        intro j₁ j₂
        have hov23 : Overlaps I₂ I₃ :=
          (overlaps_iff I₂ I₃).mpr
            ⟨lt_trans I₂.lt ((hd.lt_iff_finish_lt hI₂P hI₃P).mp hI₂ltI₃), h32s⟩
        fin_cases j₁ <;> fin_cases j₂
        · exact not_compatible_self I₂
        · exact hov23
        · exact fun hc => hov23 hc.symm
        · exact not_compatible_self I₃
      have hact_pair : ∀ j : Fin 2, ![I₂, I₃] j ∈ A := by
        intro j; fin_cases j <;> assumption
      have hneU : (Finset.image (![I₂, I₃] : Fin 2 → Interval α) Finset.univ).Nonempty :=
        Finset.image_nonempty.mpr ⟨0, Finset.mem_univ 0⟩
      have hmaxU : (Finset.image (![I₂, I₃] : Fin 2 → Interval α) Finset.univ).max' hneU = I₃ := by
        apply le_antisymm
        · rw [Finset.max'_le_iff]
          intro K hK; rw [Finset.mem_image] at hK; obtain ⟨j, _, rfl⟩ := hK
          fin_cases j
          · exact le_of_lt hI₂ltI₃
          · exact le_rfl
        · exact Finset.le_max' _ I₃ (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩)
      have hskip := lemma_greedy_tree_skip (by omega : 1 ≤ 2) ![I₂, I₃] hact_pair hinj hov_pair
      obtain ⟨hlca_eq, hlca_c⟩ := b.ett.lcaWithCost_spec hb.2.2.2.1 hI₂A hI₃A
      have heca_eq : earliestCommonAnc P ![I₂, I₃] = greedyLca A I₂ I₃ :=
        earliestCommonAnc_pair P I₂ I₃
      have hpair_eq : (fun j : Fin 2 => Slot.real (![I₂, I₃] j)) =
          pairSlots (Slot.real I₂, Slot.real I₃) := by
        funext j; fin_cases j <;> rfl
      cases hlca1 : (b.ett.lcaWithCost I₂ I₃).1 with
      | none =>
        have hgl_n : greedyLca A I₂ I₃ = none := hlca_eq.symm.trans hlca1
        have heca_n : earliestCommonAnc P ![I₂, I₃] = none := heca_eq.trans hgl_n
        obtain ⟨hd1_eq, hd1_c⟩ := b.ett.depthWithCost_spec hb.2.2.2.1 hI₂A
        obtain ⟨R₁, _, he1_eq, hR1ch, hR1lc, he1_c⟩ := b.ett.exitWithCost_spec hb.2.2.2.1 hI₂A
        obtain ⟨hd2_eq, hd2_c⟩ := b.ett.depthWithCost_spec hb.2.2.2.1 hI₃A
        obtain ⟨R₂, _, he2_eq, hR2ch, hR2lc, he2_c⟩ := b.ett.exitWithCost_spec hb.2.2.2.1 hI₃A
        have hlast_exit : ∀ {X R : Interval α}, R ∈ greedyChain A X →
            leftmostCompatible A R = none → skipChainLast P none X = R := by
          intro X R hRch hRlc
          have hpre : skipChainPrefix P none X = greedyChain A X := by
            rw [skipChainPrefix_eq_filter, List.filter_eq_self]
            intro K _; exact decide_eq_true (fun _ h => by cases h)
          rw [skipChainLast_eq_getLastD, hpre]
          have hne : greedyChain A X ≠ [] := by
            intro h0; have := greedyChain_mem_self_two A X; rw [h0] at this; cases this
          obtain ⟨lst, hlst⟩ :=
            Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hne)
          rw [hlst, Option.getD_some]
          have hR_max : ∀ Y ∈ greedyChain A X, Y ≤ R := by
            intro Y hY; by_contra hgt
            have hRY : R < Y := lt_of_not_ge hgt
            have hYch := greedyChain_suffix_two hRch hY (le_of_lt hRY)
            rw [greedyChain_of_none hRlc, List.mem_singleton] at hYch
            exact ne_of_lt hRY hYch.symm
          apply le_antisymm (hR_max lst (List.mem_of_getLast? hlst))
          obtain ⟨a, ha, ha_eq⟩ := List.getElem_of_mem hRch
          have hlen_pos : 0 < (greedyChain A X).length := List.length_pos_of_ne_nil hne
          have hlst_end : (greedyChain A X)[(greedyChain A X).length - 1]'(by omega) = lst := by
            have h1 := List.getLast?_eq_getElem? (l := greedyChain A X)
            rw [hlst, List.getElem?_eq_getElem (by omega)] at h1
            exact Option.some.inj h1.symm
          have hpw : (greedyChain A X).Pairwise (· < ·) :=
            (greedyChain_pairwise_compatible A X).imp fun hc =>
              Or.inl (lt_of_le_of_lt hc (Interval.lt _))
          rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt ha) with heq | hlt'
          · rw [← ha_eq, ← hlst_end]; simp [heq]
          · rw [← ha_eq, ← hlst_end]
            exact le_of_lt (List.pairwise_iff_getElem.mp hpw _ _ _ _ hlt')
        have hlen_pre : ∀ X : Interval α, (skipChainPrefix P none X).length = greedyDepth A X := by
          intro X
          have hpre : skipChainPrefix P none X = greedyChain A X := by
            rw [skipChainPrefix_eq_filter, List.filter_eq_self]
            intro K _; exact decide_eq_true (fun _ h => by cases h)
          rw [hpre]; rfl
        have hfilt_eq : P.filter (fun K => I₃ < K ∧ beforeAnc none K) =
            P.filter (fun K => I₃ < K) := by ext K; simp [beforeAnc_none]
        dsimp only at hskip
        rw [hmaxU, heca_n, hfilt_eq, hpair_eq] at hskip
        have hsim_end : (slotSimList 2 (pairSlots (Slot.real I₂, Slot.real I₃))
            ((P.filter (fun K => I₃ < K)).sort (· ≤ ·))).1 =
            pairSlots (Slot.real R₁, Slot.real R₂) := by
          funext j; fin_cases j
          · have h0 := hskip.1 0
            simp only [Matrix.cons_val_zero] at h0
            exact h0.trans (congrArg Slot.real (hlast_exit hR1ch hR1lc))
          · have h1 := hskip.1 1
            simp only [Matrix.cons_val_one] at h1
            exact h1.trans (congrArg Slot.real (hlast_exit hR2ch hR2lc))
        have hsim_cnt : (slotSimList 2 (pairSlots (Slot.real I₂, Slot.real I₃))
            ((P.filter (fun K => I₃ < K)).sort (· ≤ ·))).2 =
            (greedyDepth A I₂ - 1) + (greedyDepth A I₃ - 1) := by
          rw [hskip.2, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hlen_pre I₂, hlen_pre I₃]
        dsimp only
        rw [hd1_eq, he1_eq, hd2_eq, he2_eq, Option.getD_some, Option.getD_some,
          Option.getD_some, Option.getD_some, hsim_split, hstep_eq]
        dsimp only
        refine ⟨?_, ?_, ?_⟩
        · rw [hsim_sw.2, hsim_end]
        · rw [hsim_sw.1, hsim_cnt]; dsimp only [A]; omega
        · have hlca' : (b.ett.lcaWithCost I₂ I₃).2 ≤ 90 * L ^ 2 :=
            hlca_c.trans (Nat.mul_le_mul_left 90 hEtt_sq)
          have hd1' : (b.ett.depthWithCost I₂).2 ≤ 12 * L ^ 2 :=
            hd1_c.trans (Nat.mul_le_mul_left 12 hEtt_sq)
          have he1' : (b.ett.exitWithCost I₂).2 ≤ 35 * L ^ 2 :=
            he1_c.trans (Nat.mul_le_mul_left 35 hEtt_sq)
          have hd2' : (b.ett.depthWithCost I₃).2 ≤ 12 * L ^ 2 :=
            hd2_c.trans (Nat.mul_le_mul_left 12 hEtt_sq)
          have he2' : (b.ett.exitWithCost I₃).2 ≤ 35 * L ^ 2 :=
            he2_c.trans (Nat.mul_le_mul_left 35 hEtt_sq)
          nlinarith only [hq_c, hlca', hd1', he1', hd2', he2', hL5, hLsq]
      | some Kstar =>
        have hgl_s : greedyLca A I₂ I₃ = some Kstar := hlca_eq.symm.trans hlca1
        have heca_s : earliestCommonAnc P ![I₂, I₃] = some Kstar := heca_eq.trans hgl_s
        have hKstar_mem : Kstar ∈ A ∧ Kstar ∈ greedyChain A I₂ ∧ Kstar ∈ greedyChain A I₃ := by
          obtain ⟨hKA, h1, h2, _⟩ := greedyLca_eq_some_iff.mp hgl_s
          exact ⟨hKA, h1, h2⟩
        have hI₂_lt_K : I₂ < Kstar := by
          rcases eq_or_lt_of_le (greedyChain_mem_le_self_two hKstar_mem.2.1) with rfl | hlt
          · exact False.elim (not_lt_of_ge (greedyChain_mem_le_self_two hKstar_mem.2.2) hI₂ltI₃)
          · exact hlt
        have hI₃_lt_K : I₃ < Kstar := by
          rcases eq_or_lt_of_le (greedyChain_mem_le_self_two hKstar_mem.2.2) with rfl | hlt
          · -- `I₃ ∈ greedyChain A I₂` with `I₂ < I₃` forces `I₂.finish ≤ I₃.start`
            have hpw := greedyChain_pairwise_compatible A I₂
            have hch2 := hKstar_mem.2.1
            cases hch : greedyChain A I₂ with
            | nil => rw [hch] at hch2; cases hch2
            | cons hd2 tl2 =>
              have hhd : hd2 = I₂ := Option.some.inj (by rw [← greedyChain_head? A I₂, hch]; rfl)
              subst hhd; rw [hch] at hch2 hpw
              rcases List.mem_cons.mp hch2 with rfl | htl
              · exact False.elim (lt_irrefl _ hI₂ltI₃)
              · exact False.elim (not_le_of_gt h32s ((List.pairwise_cons.mp hpw).1 I₃ htl))
          · exact hlt
        obtain ⟨hsk1_1, hsk1_2, hsk1_lc, hsk1_c⟩ :=
          b.ett.skipChainToAncWithCost_spec hb.2.2.2.1 hI₂A hKstar_mem.2.1 hI₂_lt_K
        obtain ⟨hsk2_1, hsk2_2, hsk2_lc, hsk2_c⟩ :=
          b.ett.skipChainToAncWithCost_spec hb.2.2.2.1 hI₃A hKstar_mem.2.2 hI₃_lt_K
        set S₁ := (b.ett.skipChainToAncWithCost Kstar I₂).1.1
        set S₂ := (b.ett.skipChainToAncWithCost Kstar I₃).1.1
        set Smin := min S₁ S₂
        have hS1_comp : S₁.finish ≤ Kstar.start :=
          (leftmostCompatible_eq_some_iff.mp hsk1_lc).2.1
        have hS2_comp : S₂.finish ≤ Kstar.start :=
          (leftmostCompatible_eq_some_iff.mp hsk2_lc).2.1
        have hSmin_comp : Smin.finish ≤ Kstar.start := by
          rcases le_total S₁ S₂ with hle | hle
          · simp only [Smin, min_eq_left hle]; exact hS1_comp
          · simp only [Smin, min_eq_right hle]; exact hS2_comp
        have hSmin_lt_K : Smin < Kstar := Or.inl (lt_of_le_of_lt hSmin_comp Kstar.lt)
        have hdomK : ∀ X ∈ P, Kstar ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start →
            Slot.avail (Slot.real Smin) K := fun X _ hKX K _ _ hcomp =>
          le_trans
            (le_trans hSmin_comp (le_trans (le_of_lt Kstar.lt) (Interval.finish_le_of_le hKX)))
            hcomp
        obtain ⟨hA1, hA2, hA3⟩ := evalFormAWithCost_spec hd hb htbl hKstar_mem.1
          (show Slot.real Smin < Slot.real Kstar from hSmin_lt_K)
          (show Slot.avail (Slot.real Smin) Kstar from hSmin_comp) hdomK
          (fun cut hc => le_of_lt (lt_of_le_of_lt (hcut cut hc) (lt_trans hI₂ltI₃ hI₃_lt_K)))
        have hK_split := sort_filter_split_le P (activeSet_subset P hKstar_mem.1) hI₃_lt_K
        dsimp only at hskip
        rw [hmaxU, heca_s, hpair_eq] at hskip
        have hpre_end : (slotSimList 2 (pairSlots (Slot.real I₂, Slot.real I₃))
            ((P.filter (fun K => I₃ < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·))).1 =
            pairSlots (Slot.real S₁, Slot.real S₂) := by
          funext j; fin_cases j
          · have h0 := hskip.1 0
            simp only [Matrix.cons_val_zero] at h0
            exact h0.trans (congrArg Slot.real hsk1_1.symm)
          · have h1 := hskip.1 1
            simp only [Matrix.cons_val_one] at h1
            exact h1.trans (congrArg Slot.real hsk2_1.symm)
        have hpre_cnt : (slotSimList 2 (pairSlots (Slot.real I₂, Slot.real I₃))
            ((P.filter (fun K => I₃ < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·))).2 =
            (b.ett.skipChainToAncWithCost Kstar I₂).1.2 +
              (b.ett.skipChainToAncWithCost Kstar I₃).1.2 := by
          rw [hskip.2, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← hsk1_2, ← hsk2_2]
        obtain ⟨hst_ms, hst_c⟩ := slotStep_pair_both_real S₁ S₂ Kstar hS1_comp hS2_comp
        have hpost_ms := slotSimList_multiset hst_ms ((P.filter (fun K => Kstar < K)).sort (· ≤ ·))
        have hA3L : (evalFormAWithCost b tblB tblC (Slot.real Smin) Kstar).2 ≤ 150 * L ^ 2 := hA3
        dsimp only
        rw [hsim_split, hstep_eq]
        dsimp only
        refine ⟨?_, ?_, ?_⟩
        · rw [hsim_sw.2, hK_split, slotSimList_append]
          dsimp only
          rw [hpre_end]
          simp only [slotSimList_cons]
          exact hA1.trans hpost_ms.2.symm
        · rw [hsim_sw.1, hK_split, slotSimList_append]
          dsimp only
          rw [hpre_end, hpre_cnt]
          simp only [slotSimList_cons, hst_c]
          rw [hpost_ms.1]
          change 1 + (b.ett.skipChainToAncWithCost Kstar I₂).1.2 +
              (b.ett.skipChainToAncWithCost Kstar I₃).1.2 + 1 +
              (evalFormAWithCost b tblB tblC (Slot.real Smin) Kstar).1.2 =
            1 + ((b.ett.skipChainToAncWithCost Kstar I₂).1.2 +
              (b.ett.skipChainToAncWithCost Kstar I₃).1.2 +
              (1 + (slotSimList 2 (pairSlots (Slot.real Smin, Slot.real Kstar))
                ((P.filter (fun K => Kstar < K)).sort (· ≤ ·))).2))
          rw [← hA2]
          omega
        · have hlca' : (b.ett.lcaWithCost I₂ I₃).2 ≤ 90 * L ^ 2 :=
            hlca_c.trans (Nat.mul_le_mul_left 90 hEtt_sq)
          have hsk1' : (b.ett.skipChainToAncWithCost Kstar I₂).2 ≤ 65 * L ^ 2 :=
            hsk1_c.trans (Nat.mul_le_mul_left 65 hEtt_sq)
          have hsk2' : (b.ett.skipChainToAncWithCost Kstar I₃).2 ≤ 65 * L ^ 2 :=
            hsk2_c.trans (Nat.mul_le_mul_left 65 hEtt_sq)
          change (nextGreedyStateWithCost b.t2 b.t1 (by omega : 1 ≤ 2)
              (pairSlots (Slot.real I₁, Slot.real I₂))).2 +
              (b.ett.lcaWithCost I₂ I₃).2 + (b.ett.skipChainToAncWithCost Kstar I₂).2 +
              (b.ett.skipChainToAncWithCost Kstar I₃).2 +
              (evalFormAWithCost b tblB tblC (Slot.real Smin) Kstar).2 + 1 ≤ 480 * L ^ 2
          nlinarith only [hq_c, hlca', hsk1', hsk2', hA3L, hL5, hLsq]

/-- Exact specification and `O(log² |P|)` visit bound for `evalFormCWithCost`. -/
theorem evalFormCWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {b : TwoPartBase α} (hb : b.Rep P)
    {cutoff : Option (Interval α)} {tblB tblC : AVLMap (Interval α) ((Slot α × Slot α) × ℕ)}
    (htbl : TwoPartTblRep P b cutoff tblB tblC)
    {I₁ I₂ : Interval α}
    (hI₂P : I₂ ∈ P) (hI₂notA : I₂ ∉ activeSet P)
    (hprev : (b.prevAct.findWithCost I₂).1 = some I₁)
    (hcut : ∀ cut, cutoff = some cut → cut ≤ I₂) :
    let res := evalFormCWithCost b tblB tblC I₁ I₂
    let sim := slotSimList 2 (pairSlots (Slot.real I₁, Slot.real I₂))
      ((P.filter (fun K => I₂ < K)).sort (· ≤ ·))
    slotsMultiset (pairSlots res.1.1) = slotsMultiset sim.1 ∧
    res.1.2 = sim.2 ∧
    res.2 ≤ 560 * (Nat.log 2 (2 * P.card + 4) + 5) ^ 2 := by
  set A := activeSet P
  obtain ⟨hI₁A, hlt12, hI₁max⟩ := (hb.2.2.2.2.2.2.2.2.2.2.1 I₂ hI₂P I₁).mp hprev
  have hI₁P : I₁ ∈ P := activeSet_subset P hI₁A
  have h12lt_slot : Slot.real I₁ < Slot.real I₂ := hlt12
  have hG_in : ∀ j I, pairSlots (Slot.real I₁, Slot.real I₂) j = .real I → I ∈ P := by
    intro j I hj; fin_cases j <;> simp_all [pairSlots_zero, pairSlots_one]
  have hq := prop_next_greedy_state hd (by omega : 1 ≤ 2)
    (pairSlots (Slot.real I₁, Slot.real I₂)) hG_in
  rw [← hb.1, ← hb.2.1] at hq
  set L := Nat.log 2 (2 * P.card + 4) + 5
  obtain ⟨(hL5 : 5 ≤ L), (hLsq : L ≤ L ^ 2), hlogP⟩ := twoPart_log_bounds P.card
  have hq_c : (nextGreedyStateWithCost b.t2 b.t1 (by omega : 1 ≤ 2)
      (pairSlots (Slot.real I₁, Slot.real I₂))).2 ≤ 60 * L ^ 2 + 2 := by
    have hsq : (Nat.log 2 (P.card + 1) + 5) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 := hq.2
    nlinarith only [h2, hsq]
  have htail_eq := partTail_pair_real P h12lt_slot
  unfold evalFormCWithCost
  dsimp only
  cases hq1 : (nextGreedyStateWithCost b.t2 b.t1 (by omega : 1 ≤ 2)
      (pairSlots (Slot.real I₁, Slot.real I₂))).1 with
  | none =>
    have hnext_n : nextAcceptedInPart P (by omega : 1 ≤ 2)
        (pairSlots (Slot.real I₁, Slot.real I₂)) = none :=
      nextGreedyState_eq_none_iff.mp (hq.1.symm.trans hq1)
    have hsim := slotSimList_partTail_none (by omega : 1 ≤ 2) hnext_n
    rw [htail_eq] at hsim
    rw [hsim]
    exact ⟨rfl, rfl, by nlinarith only [hq_c, hL5, hLsq]⟩
  | some p =>
    rcases p with ⟨I₃, G'⟩
    have hnext_s : nextAcceptedInPart P (by omega : 1 ≤ 2)
        (pairSlots (Slot.real I₁, Slot.real I₂)) = some I₃ :=
      (nextGreedyState_eq_some_iff.mp (hq.1.symm.trans hq1)).1
    obtain ⟨hI₃P, hI₃av, hI₃gt, hI₃min, _, hsim_split⟩ :=
      slotSimList_partTail_some (by omega : 1 ≤ 2) hnext_s
    rw [htail_eq] at hsim_split
    have hI₂ltI₃ : I₂ < I₃ := hI₃gt I₂ (stateMaxReal_pair_real h12lt_slot)
    have hI₁_av_I₃ : I₁.finish ≤ I₃.start := by
      obtain ⟨j, hj⟩ := hI₃av
      fin_cases j
      · exact hj
      · exact le_trans (Interval.finish_le_of_lt hlt12) hj
    -- `I₃` is ALWAYS active in `P`!
    have hI₃A : I₃ ∈ A := by
      rw [mem_activeSet_iff]
      refine ⟨hI₃P, fun J hJP hJne hc => ?_⟩
      have hJlt3 : J < I₃ := by
        rcases eq_or_lt_of_le hc.2 with hfeq | hflt
        · exact absurd (hd.2.1 J hJP I₃ hI₃P hfeq) hJne
        · exact Or.inl hflt
      have hI₂ltJ : I₂ < J := by
        by_contra hle
        have hJle2 : J ≤ I₂ := le_of_not_gt hle
        obtain ⟨J', hJ'A, hJ'c⟩ := exists_active_containedIn hJP
        have hJ'ne2 : J' ≠ I₂ := fun heq => hI₂notA (heq ▸ hJ'A)
        have hJ'lt2 : J' < I₂ := by
          have hJ'f : J'.finish ≤ I₂.finish := le_trans hJ'c.2 (Interval.finish_le_of_le hJle2)
          rcases eq_or_lt_of_le hJ'f with hfeq | hflt
          · exact absurd (hd.2.1 J' (activeSet_subset P hJ'A) I₂ hI₂P hfeq) hJ'ne2
          · exact Or.inl hflt
        have hJ'le1 : J' ≤ I₁ := hI₁max J' hJ'A hJ'lt2
        have hbad : I₁.finish < I₁.finish :=
          lt_of_le_of_lt (le_trans hI₁_av_I₃ (le_trans hc.1 hJ'c.1))
            (lt_of_lt_of_le J'.lt (Interval.finish_le_of_le hJ'le1))
        exact lt_irrefl _ hbad
      have hna := hI₃min J hJP (fun Im hm => by
        rw [stateMaxReal_pair_real h12lt_slot, Option.some.injEq] at hm; subst hm; exact hI₂ltJ)
        hJlt3 0
      exact hna (le_trans hI₁_av_I₃ hc.1)
    by_cases h23 : I₂.finish ≤ I₃.start
    · -- Case `(ca)`
      simp only [h23, ↓reduceIte]
      have hstep_eq := slotStep_pair_compat (Slot.real I₁) I₂ I₃ h12lt_slot hI₁_av_I₃ h23
      have hdom : ∀ X ∈ P, I₃ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start →
          Slot.avail (Slot.real I₁) K := fun X _ h3X K _ _ hcomp =>
        le_trans
          (le_trans hI₁_av_I₃ (le_trans (le_of_lt I₃.lt) (Interval.finish_le_of_le h3X))) hcomp
      obtain ⟨hA1, hA2, hA3⟩ := evalFormAWithCost_spec hd hb htbl hI₃A
        (show Slot.real I₁ < Slot.real I₃ from lt_trans (a := I₁) hlt12 hI₂ltI₃)
        (show Slot.avail (Slot.real I₁) I₃ from hI₁_av_I₃) hdom
        (fun cut hc => le_of_lt (lt_of_le_of_lt (hcut cut hc) hI₂ltI₃))
      have hA3L : (evalFormAWithCost b tblB tblC (Slot.real I₁) I₃).2 ≤ 150 * L ^ 2 := hA3
      rw [hsim_split, hstep_eq]
      refine ⟨hA1, by dsimp only; omega, by nlinarith only [hq_c, hA3L, hL5, hLsq]⟩
    · -- Case `(cb)`
      simp only [h23, ↓reduceIte]
      have hstep_eq := slotStep_pair_overlap (Slot.real I₁) I₂ I₃ hI₁_av_I₃ h23
      have hms_sw := slotsMultiset_pair_comm (Slot.real I₃) (Slot.real I₂)
      have hsim_sw := slotSimList_multiset hms_sw ((P.filter (fun K => I₃ < K)).sort (· ≤ ·))
      obtain ⟨hB1, hB2, hB3⟩ := evalFormBWithCost_spec hd hb htbl hI₂P hI₃A hI₂ltI₃
        (lt_of_not_ge h23) (fun cut hc => le_of_lt (lt_of_le_of_lt (hcut cut hc) hI₂ltI₃))
      have hB3L : (evalFormBWithCost b tblB tblC I₂ I₃).2 ≤ 480 * L ^ 2 := hB3
      rw [hsim_split, hstep_eq]
      dsimp only
      refine ⟨hB1.trans hsim_sw.2.symm, by rw [hsim_sw.1, ← hB2]; omega,
        by nlinarith only [hq_c, hB3L, hL5, hLsq]⟩

end FormBC

/-! ### Complete `TwoMachinePart` Build & Entry Query -/

section TwoMachinePartSec

/-- Complete per-part data structure for the 2-machine algorithm (`main.tex:1027-1084`). -/
structure TwoMachinePart (α : Type) [LinearOrder α] where
  /-- Static range-tree, ETT, and first-off-chain base structures for the part. -/
  base : TwoPartBase α
  /-- Precomputed exit table for Form-B states indexed by the latest active interval. -/
  tblB : AVLMap (Interval α) ((Slot α × Slot α) × ℕ)
  /-- Precomputed exit table for Form-C states indexed by the latest inactive interval. -/
  tblC : AVLMap (Interval α) ((Slot α × Slot α) × ℕ)

variable {α : Type} [LinearOrder α]

/-- Representation invariant for a complete `TwoMachinePart` on `P`. -/
@[expose] def TwoMachinePart.Rep (P : Finset (Interval α)) (p : TwoMachinePart α) : Prop :=
  p.base.Rep P ∧ TwoPartTblRep P p.base none p.tblB p.tblC

/-- Build `TwoMachinePart` for `P` in `O(|P| log² |P|)` visits via a single reverse sweep over
`(P.sort (· ≤ ·)).reverse`. -/
@[expose] def TwoMachinePart.buildWithCost (P : Finset (Interval α)) :
    TwoMachinePart α × ℕ :=
  let rBase := TwoPartBase.buildWithCost P
  let b := rBase.1
  let revP := (P.sort (· ≤ ·)).reverse
  let sweep := revP.foldl
    (fun (acc : AVLMap (Interval α) ((Slot α × Slot α) × ℕ) ×
        AVLMap (Interval α) ((Slot α × Slot α) × ℕ) × ℕ) I =>
      let tblB := acc.1
      let tblC := acc.2.1
      let cost := acc.2.2
      let lkAct := b.firstOff.findWithCost I
      let lkPrev := b.prevAct.findWithCost I
      match lkAct.1 with
      | some _ =>
        match lkPrev.1 with
        | some X =>
          if I.start < X.finish then
            let rB := evalFormBWithCost b tblB tblC X I
            let ins := tblB.insertWithCost X rB.1
            (ins.1, tblC, cost + lkAct.2 + lkPrev.2 + rB.2 + ins.2 + 1)
          else
            (tblB, tblC, cost + lkAct.2 + lkPrev.2 + 1)
        | none => (tblB, tblC, cost + lkAct.2 + lkPrev.2 + 1)
      | none =>
        match lkPrev.1 with
        | some la =>
          let rC := evalFormCWithCost b tblB tblC la I
          let ins := tblC.insertWithCost I rC.1
          (tblB, ins.1, cost + lkAct.2 + lkPrev.2 + rC.2 + ins.2 + 1)
        | none => (tblB, tblC, cost + lkAct.2 + lkPrev.2 + 1))
    (.nil, .nil, 1)
  (⟨b, sweep.1, sweep.2.1⟩, rBase.2 + sweep.2.2)

theorem TwoMachinePart.buildWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P) :
    let res := TwoMachinePart.buildWithCost P
    res.1.Rep P ∧
    res.2 ≤ 4200 * (P.card + 1) * (Nat.log 2 (2 * P.card + 4) + 5) ^ 2 := by
  set A := activeSet P
  obtain ⟨hb, hb_c⟩ := TwoPartBase.buildWithCost_spec hd
  set b := (TwoPartBase.buildWithCost P).1
  set revP := (P.sort (· ≤ ·)).reverse
  have hpw_rev : revP.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    have h1 := Finset.pairwise_sort P (· ≤ ·)
    have hnd := Finset.sort_nodup P (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : (P.sort (· ≤ ·))[i] ≠ (P.sort (· ≤ ·))[j] := fun heq =>
        absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)) (ne_of_lt hij)
      exact lt_of_le_of_ne hle hne
  set L := Nat.log 2 (2 * P.card + 4) + 5
  obtain ⟨(hL5 : 5 ≤ L), (hLsq : L ≤ L ^ 2), hlogP⟩ := twoPart_log_bounds P.card
  have hfo_v := hb.2.2.2.2.2.1
  have hfo_k := hb.2.2.2.2.2.2.1
  have hpa_v := hb.2.2.2.2.2.2.2.2.1
  have hpa_k := hb.2.2.2.2.2.2.2.2.2.1
  have hpa_ok := hb.2.2.2.2.2.2.2.2.2.2.1
  have hpa_ex := hb.2.2.2.2.2.2.2.2.2.2.2.1
  have hfo_c : ∀ I, (b.firstOff.findWithCost I).2 ≤ 2 * L := fun I => by
    have h1 := (AVLMap.findWithCost_spec I hfo_v).2.2
    have h2 := hfo_v.cachedHeight_le_two_mul_log
    have h3 : (AVLMap.keys b.firstOff).card ≤ P.card := by
      rw [hfo_k]; exact Finset.card_le_card (activeSet_subset P)
    have h4 := Nat.log_mono_right (b := 2)
      (show (AVLMap.keys b.firstOff).card + 1 ≤ P.card + 1 by omega)
    omega
  have hpa_c : ∀ I, (b.prevAct.findWithCost I).2 ≤ 2 * L := fun I => by
    have h1 := (AVLMap.findWithCost_spec I hpa_v).2.2
    have h2 := hpa_v.cachedHeight_le_two_mul_log
    have h3 : (AVLMap.keys b.prevAct).card ≤ P.card := Finset.card_le_card hpa_k
    have h4 := Nat.log_mono_right (b := 2)
      (show (AVLMap.keys b.prevAct).card + 1 ≤ P.card + 1 by omega)
    omega
  set stepFn : AVLMap (Interval α) ((Slot α × Slot α) × ℕ) ×
      AVLMap (Interval α) ((Slot α × Slot α) × ℕ) × ℕ → Interval α →
      AVLMap (Interval α) ((Slot α × Slot α) × ℕ) ×
      AVLMap (Interval α) ((Slot α × Slot α) × ℕ) × ℕ :=
    fun acc I =>
      let tblB := acc.1
      let tblC := acc.2.1
      let cost := acc.2.2
      let lkAct := b.firstOff.findWithCost I
      let lkPrev := b.prevAct.findWithCost I
      match lkAct.1 with
      | some _ =>
        match lkPrev.1 with
        | some X =>
          if I.start < X.finish then
            let rB := evalFormBWithCost b tblB tblC X I
            let ins := tblB.insertWithCost X rB.1
            (ins.1, tblC, cost + lkAct.2 + lkPrev.2 + rB.2 + ins.2 + 1)
          else
            (tblB, tblC, cost + lkAct.2 + lkPrev.2 + 1)
        | none => (tblB, tblC, cost + lkAct.2 + lkPrev.2 + 1)
      | none =>
        match lkPrev.1 with
        | some la =>
          let rC := evalFormCWithCost b tblB tblC la I
          let ins := tblC.insertWithCost I rC.1
          (tblB, ins.1, cost + lkAct.2 + lkPrev.2 + rC.2 + ins.2 + 1)
        | none => (tblB, tblC, cost + lkAct.2 + lkPrev.2 + 1)
  have hinv : ∀ (rest : List (Interval α))
      (tblB tblC : AVLMap (Interval α) ((Slot α × Slot α) × ℕ)) (c0 : ℕ),
      rest.Pairwise (· > ·) →
      (∀ x ∈ rest, x ∈ P) →
      TwoPartTblRep P b rest.head? tblB tblC →
      (∀ K ∈ P, (∀ cut, rest.head? = some cut → cut < K) ↔ K ∉ rest) →
      let res := rest.foldl stepFn (tblB, tblC, c0)
      TwoPartTblRep P b none res.1 res.2.1 ∧
      res.2.2 ≤ c0 + rest.length * (600 * L ^ 2) := by
    intro rest
    induction rest with
    | nil =>
      intro tblB tblC c0 _ _ htbl _
      exact ⟨htbl, by simp⟩
    | cons I tl ih =>
      intro tblB tblC c0 hpw hsub htbl hcut_iff
      obtain ⟨hI_gt_tl, htl_pw⟩ := List.pairwise_cons.mp hpw
      have hIP : I ∈ P := hsub I (List.mem_cons_self ..)
      have hsub_tl : ∀ x ∈ tl, x ∈ P := fun x hx => hsub x (List.mem_cons_of_mem I hx)
      have htl_cut_iff : ∀ K ∈ P, (∀ cut, tl.head? = some cut → cut < K) ↔ K ∉ tl := by
        intro K hKP
        cases htl : tl with
        | nil => simp
        | cons J tl' =>
          simp only [List.head?_cons, Option.some.injEq, List.mem_cons, not_or]
          have hJ_gt : ∀ x ∈ tl', J > x := by
            rw [htl] at htl_pw; exact (List.pairwise_cons.mp htl_pw).1
          constructor
          · intro hJK
            have hJK' : J < K := hJK J rfl
            refine ⟨ne_of_gt hJK', fun hmem => lt_asymm hJK' (hJ_gt K hmem)⟩
          · rintro ⟨hKneJ, hKnot⟩ cut hcut
            subst hcut
            have hK_cut : (I < K) ↔ K ≠ I ∧ K ∉ J :: tl' := by
              have := hcut_iff K hKP
              simpa [htl] using this
            by_contra hle
            have hKltJ : K < J := lt_of_le_of_ne (le_of_not_gt hle) hKneJ
            have hKltI : K < I := lt_trans hKltJ (hI_gt_tl J (by rw [htl]; simp))
            have hnotIK : ¬ I < K := not_lt_of_gt hKltI
            have hKmem := hK_cut.not.mp hnotIK
            push Not at hKmem
            rcases eq_or_ne K I with rfl | hKneI
            · exact lt_irrefl _ hKltI
            · have hm := hKmem hKneI
              rcases List.mem_cons.mp hm with rfl | hmem'
              · exact hKneJ rfl
              · exact hKnot hmem'
      have hnext_gt : ∀ K ∈ P, (∀ cut, tl.head? = some cut → cut < K) → K = I ∨ I < K := by
        intro K hKP hK
        have hKnot := (htl_cut_iff K hKP).mp hK
        by_cases hKI : K = I
        · exact Or.inl hKI
        · right
          have hnot_in : K ∉ I :: tl := by simp [hKI, hKnot]
          exact (hcut_iff K hKP).mpr hnot_in I rfl
      have hB_h : tblB.cachedHeight ≤ 2 * L := by
        have h1 := htbl.1.cachedHeight_le_two_mul_log
        have h2 : (AVLMap.keys tblB).card ≤ P.card :=
          (Finset.card_le_card htbl.2.1).trans (Finset.card_le_card (activeSet_subset P))
        have h3 := Nat.log_mono_right (b := 2)
          (show (AVLMap.keys tblB).card + 1 ≤ P.card + 1 by omega)
        omega
      have hC_h : tblC.cachedHeight ≤ 2 * L := by
        have h1 := htbl.2.2.1.cachedHeight_le_two_mul_log
        have h2 : (AVLMap.keys tblC).card ≤ P.card :=
          (Finset.card_le_card htbl.2.2.2.1).trans (Finset.card_le_card Finset.sdiff_subset)
        have h3 := Nat.log_mono_right (b := 2)
          (show (AVLMap.keys tblC).card + 1 ≤ P.card + 1 by omega)
        omega
      have hfo_I := hfo_c I
      have hpa_I := hpa_c I
      dsimp only
      rw [List.foldl_cons]
      cases hact : (b.firstOff.findWithCost I).1 with
      | some v =>
        have hIA : I ∈ A := by
          change I ∈ activeSet P
          rw [← hfo_k]
          by_contra hnot
          have := (AVLMap.findWithCost_spec I hfo_v).1.mpr hnot
          rw [this] at hact; cases hact
        cases hprev : (b.prevAct.findWithCost I).1 with
        | none =>
          have hstep : stepFn (tblB, tblC, c0) I =
              (tblB, tblC, c0 + ((b.firstOff.findWithCost I).2 +
                (b.prevAct.findWithCost I).2 + 1)) := by
            simp only [stepFn, hact,
              hprev]; exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
          rw [hstep]
          have htbl' : TwoPartTblRep P b tl.head? tblB tblC := by
            refine ⟨htbl.1, htbl.2.1, htbl.2.2.1, htbl.2.2.2.1, ?_, ?_⟩
            · intro X hXA K hKA hXK hsucc hov hKcut
              rcases hnext_gt K (activeSet_subset P hKA) hKcut with rfl | hIltK
              · have hXex : (b.prevAct.findWithCost K).1 = some X :=
                  (hpa_ok K hIP X).mpr ⟨hXA, hXK, fun J hJA hJK => by
                    by_contra hgt; exact not_le_of_gt hJK (hsucc J hJA (lt_of_not_ge hgt))⟩
                rw [hprev] at hXex; cases hXex
              · exact htbl.2.2.2.2.1 X hXA K hKA hXK hsucc hov fun cut hc => by
                  simp only [List.head?_cons, Option.some.injEq] at hc; subst hc; exact hIltK
            · intro K hKP hKnA hKcut la hla
              rcases hnext_gt K hKP hKcut with rfl | hIltK
              · exact absurd hIA hKnA
              · exact htbl.2.2.2.2.2 K hKP hKnA (fun cut hc => by
                  simp only [List.head?_cons,
                    Option.some.injEq] at hc; subst hc; exact hIltK) la hla
          obtain ⟨r1, r2⟩ := ih tblB tblC _ htl_pw hsub_tl htbl' htl_cut_iff
          refine ⟨r1, ?_⟩
          rw [List.length_cons, Nat.succ_mul]
          nlinarith only [r2, hfo_I, hpa_I, hL5, hLsq]
        | some X =>
          obtain ⟨hXA, hXI, hXmax⟩ := (hpa_ok I hIP X).mp hprev
          by_cases hov : I.start < X.finish
          · set rB := evalFormBWithCost b tblB tblC X I
            obtain ⟨hB1, hB2, hB3⟩ := evalFormBWithCost_spec hd hb htbl
              (activeSet_subset P hXA) hIA hXI hov
              (fun cut hc => by simp only [List.head?_cons,
                Option.some.injEq] at hc; subst hc; exact le_rfl)
            obtain ⟨hvB', hkB', hfX, hfoth, hins_c⟩ := tblB.insertWithCost_spec X rB.1 htbl.1
            have hstep : stepFn (tblB, tblC, c0) I =
                ((tblB.insertWithCost X rB.1).1, tblC,
                  c0 + ((b.firstOff.findWithCost I).2 + (b.prevAct.findWithCost I).2 +
                    rB.2 + (tblB.insertWithCost X rB.1).2 + 1)) := by
              simp only [stepFn, hact, hprev, hov, ↓reduceIte, rB]
              exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
            rw [hstep]
            have htbl' : TwoPartTblRep P b tl.head? (tblB.insertWithCost X rB.1).1 tblC := by
              refine ⟨hvB', ?_, htbl.2.2.1, htbl.2.2.2.1, ?_, ?_⟩
              · rw [hkB']; exact Finset.insert_subset hXA htbl.2.1
              · intro X' hX'A K hKA hX'K hsucc' hov' hKcut
                rcases hnext_gt K (activeSet_subset P hKA) hKcut with rfl | hIltK
                · have hX'eq : X' = X := le_antisymm (hXmax X' hX'A hX'K)
                    (by
                      by_contra hlt
                      exact not_le_of_gt hXI (hsucc' X hXA (lt_of_not_ge hlt)))
                  subst hX'eq
                  exact ⟨rB.1, hfX, hB1, hB2⟩
                · have hX'neX : X' ≠ X := by
                    rintro rfl
                    exact not_le_of_gt hIltK (hsucc' I hIA hXI)
                  rw [hfoth X' hX'neX]
                  exact htbl.2.2.2.2.1 X' hX'A K hKA hX'K hsucc' hov' fun cut hc => by
                    simp only [List.head?_cons, Option.some.injEq] at hc; subst hc; exact hIltK
              · intro K hKP hKnA hKcut la hla
                rcases hnext_gt K hKP hKcut with rfl | hIltK
                · exact absurd hIA hKnA
                · exact htbl.2.2.2.2.2 K hKP hKnA (fun cut hc => by
                    simp only [List.head?_cons,
                      Option.some.injEq] at hc; subst hc; exact hIltK) la hla
            obtain ⟨r1, r2⟩ := ih _ tblC _ htl_pw hsub_tl htbl' htl_cut_iff
            refine ⟨r1, ?_⟩
            rw [List.length_cons, Nat.succ_mul]
            have hB3L : rB.2 ≤ 480 * L ^ 2 := hB3
            nlinarith only [r2, hfo_I, hpa_I, hB3L, hins_c, hB_h, hL5, hLsq]
          · have hstep : stepFn (tblB, tblC, c0) I =
                (tblB, tblC, c0 + ((b.firstOff.findWithCost I).2 +
                  (b.prevAct.findWithCost I).2 + 1)) := by
              simp only [stepFn, hact, hprev, hov, ↓reduceIte]
              exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
            rw [hstep]
            have htbl' : TwoPartTblRep P b tl.head? tblB tblC := by
              refine ⟨htbl.1, htbl.2.1, htbl.2.2.1, htbl.2.2.2.1, ?_, ?_⟩
              · intro X' hX'A K hKA hX'K hsucc' hov' hKcut
                rcases hnext_gt K (activeSet_subset P hKA) hKcut with rfl | hIltK
                · have hX'eq : X' = X := le_antisymm (hXmax X' hX'A hX'K)
                    (by
                      by_contra hlt
                      exact not_le_of_gt hXI (hsucc' X hXA (lt_of_not_ge hlt)))
                  subst hX'eq; exact absurd hov' hov
                · exact htbl.2.2.2.2.1 X' hX'A K hKA hX'K hsucc' hov' fun cut hc => by
                    simp only [List.head?_cons, Option.some.injEq] at hc; subst hc; exact hIltK
              · intro K hKP hKnA hKcut la hla
                rcases hnext_gt K hKP hKcut with rfl | hIltK
                · exact absurd hIA hKnA
                · exact htbl.2.2.2.2.2 K hKP hKnA (fun cut hc => by
                    simp only [List.head?_cons,
                      Option.some.injEq] at hc; subst hc; exact hIltK) la hla
            obtain ⟨r1, r2⟩ := ih tblB tblC _ htl_pw hsub_tl htbl' htl_cut_iff
            refine ⟨r1, ?_⟩
            rw [List.length_cons, Nat.succ_mul]
            nlinarith only [r2, hfo_I, hpa_I, hL5, hLsq]
      | none =>
        have hInA : I ∉ A := by
          intro hIA
          have hmem : I ∈ AVLMap.keys b.firstOff := hfo_k ▸ hIA
          exact (AVLMap.findWithCost_spec I hfo_v).1.mp hact hmem
        obtain ⟨la, hla_eq⟩ := hpa_ex I hIP hInA
        set rC := evalFormCWithCost b tblB tblC la I
        obtain ⟨hC1, hC2, hC3⟩ := evalFormCWithCost_spec hd hb htbl hIP hInA hla_eq
          (fun cut hc => by simp only [List.head?_cons,
            Option.some.injEq] at hc; subst hc; exact le_rfl)
        obtain ⟨hvC', hkC', hfI, hfoth, hins_c⟩ := tblC.insertWithCost_spec I rC.1 htbl.2.2.1
        have hstep : stepFn (tblB, tblC, c0) I =
            (tblB, (tblC.insertWithCost I rC.1).1,
              c0 + ((b.firstOff.findWithCost I).2 + (b.prevAct.findWithCost I).2 +
                rC.2 + (tblC.insertWithCost I rC.1).2 + 1)) := by
          simp only [stepFn, hact, hla_eq, rC]
          exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
        rw [hstep]
        have htbl' : TwoPartTblRep P b tl.head? tblB (tblC.insertWithCost I rC.1).1 := by
          refine ⟨htbl.1, htbl.2.1, hvC', ?_, ?_, ?_⟩
          · rw [hkC']; exact Finset.insert_subset (Finset.mem_sdiff.mpr ⟨hIP, hInA⟩) htbl.2.2.2.1
          · intro X' hX'A K hKA hX'K hsucc' hov' hKcut
            rcases hnext_gt K (activeSet_subset P hKA) hKcut with rfl | hIltK
            · exact absurd hKA hInA
            · exact htbl.2.2.2.2.1 X' hX'A K hKA hX'K hsucc' hov' fun cut hc => by
                simp only [List.head?_cons, Option.some.injEq] at hc; subst hc; exact hIltK
          · intro K hKP hKnA hKcut la' hla'
            rcases hnext_gt K hKP hKcut with rfl | hIltK
            · have hla_same : la' = la := Option.some.inj (hla'.symm.trans hla_eq)
              subst hla_same
              exact ⟨rC.1, hfI, hC1, hC2⟩
            · rw [hfoth K (ne_of_gt hIltK)]
              exact htbl.2.2.2.2.2 K hKP hKnA (fun cut hc => by
                simp only [List.head?_cons,
                  Option.some.injEq] at hc; subst hc; exact hIltK) la' hla'
        obtain ⟨r1, r2⟩ := ih tblB _ _ htl_pw hsub_tl htbl' htl_cut_iff
        refine ⟨r1, ?_⟩
        rw [List.length_cons, Nat.succ_mul]
        have hC3L : rC.2 ≤ 560 * L ^ 2 := hC3
        nlinarith only [r2, hfo_I, hpa_I, hC3L, hins_c, hC_h, hL5, hLsq]
  have hinit_tbl : TwoPartTblRep P b revP.head? .nil .nil := by
    refine ⟨AVLMap.valid_nil, by simp [AVLMap.keys_nil], AVLMap.valid_nil,
      by simp [AVLMap.keys_nil], ?_, ?_⟩
    · intro X _ K hKA _ _ _ hKcut
      cases hr : revP with
      | nil =>
        have hKm : K ∈ revP := by
          rw [List.mem_reverse, Finset.mem_sort]; exact activeSet_subset P hKA
        rw [hr] at hKm; cases hKm
      | cons mx tl =>
        have hmx_gt : ∀ y ∈ tl, mx > y := by
          rw [hr] at hpw_rev; exact (List.pairwise_cons.mp hpw_rev).1
        have hKlt : mx < K := hKcut mx (by simp [hr])
        have hKm : K ∈ mx :: tl := by
          rw [← hr, List.mem_reverse, Finset.mem_sort]; exact activeSet_subset P hKA
        rcases List.mem_cons.mp hKm with rfl | htl
        · exact False.elim (lt_irrefl _ hKlt)
        · exact False.elim (lt_asymm hKlt (hmx_gt K htl))
    · intro K hKP _ hKcut _ _
      cases hr : revP with
      | nil =>
        have hKm : K ∈ revP := by rw [List.mem_reverse, Finset.mem_sort]; exact hKP
        rw [hr] at hKm; cases hKm
      | cons mx tl =>
        have hmx_gt : ∀ y ∈ tl, mx > y := by
          rw [hr] at hpw_rev; exact (List.pairwise_cons.mp hpw_rev).1
        have hKlt : mx < K := hKcut mx (by simp [hr])
        have hKm : K ∈ mx :: tl := by rw [← hr, List.mem_reverse, Finset.mem_sort]; exact hKP
        rcases List.mem_cons.mp hKm with rfl | htl
        · exact False.elim (lt_irrefl _ hKlt)
        · exact False.elim (lt_asymm hKlt (hmx_gt K htl))
  have hinit_cut : ∀ K ∈ P, (∀ cut, revP.head? = some cut → cut < K) ↔ K ∉ revP := by
    intro K hKP
    have hKm : K ∈ revP := by rw [List.mem_reverse, Finset.mem_sort]; exact hKP
    constructor
    · intro hK
      cases hr : revP with
      | nil => rw [hr] at hKm; cases hKm
      | cons mx tl =>
        have hmx_gt : ∀ y ∈ tl, mx > y := by
          rw [hr] at hpw_rev; exact (List.pairwise_cons.mp hpw_rev).1
        have hKlt : mx < K := hK mx (by simp [hr])
        rw [hr] at hKm
        rcases List.mem_cons.mp hKm with rfl | htl
        · exact False.elim (lt_irrefl _ hKlt)
        · exact False.elim (lt_asymm hKlt (hmx_gt K htl))
    · intro hnot; exact absurd hKm hnot
  obtain ⟨hr1, hr2⟩ := hinv revP .nil .nil 1 hpw_rev
    (fun x hx => (Finset.mem_sort _).mp (List.mem_reverse.mp hx)) hinit_tbl hinit_cut
  refine ⟨⟨hb, hr1⟩, ?_⟩
  have hlen : revP.length = P.card := by rw [List.length_reverse, Finset.length_sort]
  change (TwoPartBase.buildWithCost P).2 + (revP.foldl stepFn (.nil, .nil, 1)).2.2 ≤
    4200 * (P.card + 1) * L ^ 2
  rw [hlen] at hr2
  have hmul : P.card * (600 * L ^ 2) ≤ 600 * (P.card + 1) * L ^ 2 := by
    calc P.card * (600 * L ^ 2) = 600 * P.card * L ^ 2 := by ring
      _ ≤ 600 * (P.card + 1) * L ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have h1L : 1 ≤ (P.card + 1) * L ^ 2 := by nlinarith only [hL5, hLsq]
  nlinarith only [hb_c, hr2, hmul, h1L]

end TwoMachinePartSec

end Papers.arxiv_2203_14310
