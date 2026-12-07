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

public import Papers.arxiv_2203_14310.MultiMachineTwoPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Two-Machine Per-Part Entry Query (`evalEntryWithCost`, §3.1)

This module proves exactness and the `O(log² |P|)` visit bound for
`TwoMachinePart.evalEntryWithCost`, evaluating any valid rounded 2-machine entry state
`(Slot.orig u₁, Slot.orig u₂)` (`u₁ ≤ u₂`) on a built `TwoMachinePart` (`main.tex:1056-1084`).

## Main definitions

- `TwoMachinePart.evalEntryWithCost`.

## Main results

- `TwoMachinePart.evalEntryWithCost_spec`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section TwoMachineEntry

variable {α : Type} [LinearOrder α]

/-- Evaluate a valid rounded 2-machine entry state `(Slot.orig u₁, Slot.orig u₂)` (`u₁ ≤ u₂`)
against a built `TwoMachinePart` in `O(log² |P|)` visits (`main.tex:1056-1084`). -/
@[expose] def TwoMachinePart.evalEntryWithCost (p : TwoMachinePart α)
    (u₁ u₂ : WithTop α) : ((Slot α × Slot α) × ℕ) × ℕ :=
  match u₁, u₂ with
  | ⊤, _ => (((Slot.orig ⊤, Slot.orig u₂), 0), 1)
  | (x₁ : α), ⊤ =>
    let q := RangeMinTree.suffixMinGe x₁ p.base.t1
    match q.1 with
    | none => (((Slot.orig (x₁ : WithTop α), Slot.orig ⊤), 0), q.2 + 1)
    | some I₁ =>
      let d := p.base.ett.depthWithCost I₁
      let ex := p.base.ett.exitWithCost I₁
      (((Slot.real (ex.1.getD I₁), Slot.orig ⊤), d.1.getD 1), q.2 + d.2 + ex.2 + 1)
  | (x₁ : α), (x₂ : α) =>
    let q1 := nextGreedyStateWithCost p.base.t2 p.base.t1 (by omega : 1 ≤ 2)
      (pairSlots (Slot.orig (x₁ : WithTop α), Slot.orig (x₂ : WithTop α)))
    match q1.1 with
    | none => (((Slot.orig (x₁ : WithTop α), Slot.orig (x₂ : WithTop α)), 0), q1.2 + 1)
    | some (I₁, _) =>
      if x₂ ≤ I₁.start then
        let rA := evalFormAWithCost p.base p.tblB p.tblC (Slot.orig (x₁ : WithTop α)) I₁
        ((rA.1.1, rA.1.2 + 1), q1.2 + rA.2 + 1)
      else
        let q2 := nextGreedyStateWithCost p.base.t2 p.base.t1 (by omega : 1 ≤ 2)
          (pairSlots (Slot.orig (x₂ : WithTop α), Slot.real I₁))
        match q2.1 with
        | none => (((Slot.orig (x₂ : WithTop α), Slot.real I₁), 1), q1.2 + q2.2 + 1)
        | some (I₂, _) =>
          if I₁.finish ≤ I₂.start then
            let rA := evalFormAWithCost p.base p.tblB p.tblC (Slot.orig (x₂ : WithTop α)) I₂
            ((rA.1.1, rA.1.2 + 2), q1.2 + q2.2 + rA.2 + 1)
          else
            let rB := evalFormBWithCost p.base p.tblB p.tblC I₁ I₂
            ((rB.1.1, rB.1.2 + 2), q1.2 + q2.2 + rB.2 + 1)

private theorem evalEntryWithCost_top (p : TwoMachinePart α) (u₂ : WithTop α) :
    p.evalEntryWithCost ⊤ u₂ = (((Slot.orig ⊤, Slot.orig u₂), 0), 1) := rfl

private theorem evalEntryWithCost_coe_top (p : TwoMachinePart α) (x₁ : α) :
    p.evalEntryWithCost (x₁ : WithTop α) ⊤ =
      let q := RangeMinTree.suffixMinGe x₁ p.base.t1
      match q.1 with
      | none => (((Slot.orig (x₁ : WithTop α), Slot.orig ⊤), 0), q.2 + 1)
      | some I₁ =>
        let d := p.base.ett.depthWithCost I₁
        let ex := p.base.ett.exitWithCost I₁
        (((Slot.real (ex.1.getD I₁), Slot.orig ⊤), d.1.getD 1), q.2 + d.2 + ex.2 + 1) := rfl

private theorem evalEntryWithCost_coe_coe (p : TwoMachinePart α) (x₁ x₂ : α) :
    p.evalEntryWithCost (x₁ : WithTop α) (x₂ : WithTop α) =
      let q1 := nextGreedyStateWithCost p.base.t2 p.base.t1 (by omega : 1 ≤ 2)
        (pairSlots (Slot.orig (x₁ : WithTop α), Slot.orig (x₂ : WithTop α)))
      match q1.1 with
      | none => (((Slot.orig (x₁ : WithTop α), Slot.orig (x₂ : WithTop α)), 0), q1.2 + 1)
      | some (I₁, _) =>
        if x₂ ≤ I₁.start then
          let rA := evalFormAWithCost p.base p.tblB p.tblC (Slot.orig (x₁ : WithTop α)) I₁
          ((rA.1.1, rA.1.2 + 1), q1.2 + rA.2 + 1)
        else
          let q2 := nextGreedyStateWithCost p.base.t2 p.base.t1 (by omega : 1 ≤ 2)
            (pairSlots (Slot.orig (x₂ : WithTop α), Slot.real I₁))
          match q2.1 with
          | none => (((Slot.orig (x₂ : WithTop α), Slot.real I₁), 1), q1.2 + q2.2 + 1)
          | some (I₂, _) =>
            if I₁.finish ≤ I₂.start then
              let rA := evalFormAWithCost p.base p.tblB p.tblC (Slot.orig (x₂ : WithTop α)) I₂
              ((rA.1.1, rA.1.2 + 2), q1.2 + q2.2 + rA.2 + 1)
            else
              let rB := evalFormBWithCost p.base p.tblB p.tblC I₁ I₂
              ((rB.1.1, rB.1.2 + 2), q1.2 + q2.2 + rB.2 + 1) := rfl

private theorem slotSimList_one_machine_top {P : Finset (Interval α)}
    {I₁ : Interval α} (hI₁A : I₁ ∈ activeSet P)
    {R : Interval α} (hRch : R ∈ greedyChain (activeSet P) I₁)
    (hRlc : leftmostCompatible (activeSet P) R = none) :
    slotSimList 2 (pairSlots (Slot.real I₁, Slot.orig ⊤))
      ((P.filter (fun K => I₁ < K)).sort (· ≤ ·)) =
      (pairSlots (Slot.real R, Slot.orig ⊤), greedyDepth (activeSet P) I₁ - 1) := by
  set A := activeSet P
  have hgen : ∀ (L : List (Interval α)) (X : Interval α),
      L.Pairwise (· < ·) →
      (∀ K ∈ L, K ∈ P ∧ X < K) →
      X ∈ greedyChain A I₁ →
      (∀ K ∈ greedyChain A X, K ∈ L ↔ X < K) →
      (∀ K ∈ L, X.finish ≤ K.start →
        ∃ Y ∈ greedyChain A X, X < Y ∧ Y ≤ K) →
      slotSimList 2 (pairSlots (Slot.real X, Slot.orig ⊤)) L =
        (pairSlots (Slot.real R, Slot.orig ⊤), greedyDepth A X - 1) := by
    intro L
    induction L with
    | nil =>
      intro X _ _ hXc hiff _
      have hXeq : X = R := by
        have hR_le : X ≤ R := by
          by_contra hgt
          have hRX : R < X := lt_of_not_ge hgt
          have hXchR := greedyChain_suffix_two hRch hXc (le_of_lt hRX)
          rw [greedyChain_of_none hRlc, List.mem_singleton] at hXchR
          exact ne_of_lt hRX hXchR.symm
        rcases eq_or_lt_of_le hR_le with rfl | hlt
        · rfl
        · have hRchX := greedyChain_suffix_two hXc hRch hR_le
          have := (hiff R hRchX).mpr hlt; cases this
      subst hXeq
      rw [greedyDepth_of_none hRlc]; rfl
    | cons K tl ih =>
      intro X hpw hsub hXc hiff hnext
      obtain ⟨hK_lt_tl, htl_pw⟩ := List.pairwise_cons.mp hpw
      obtain ⟨hKP, hXltK⟩ := hsub K (List.mem_cons_self ..)
      by_cases hcomp : X.finish ≤ K.start
      · obtain ⟨Y, hYch, hXltY, hYleK⟩ := hnext K (List.mem_cons_self ..) hcomp
        have hYmem : Y ∈ K :: tl := (hiff Y hYch).mpr hXltY
        have hYK : Y = K := by
          rcases List.mem_cons.mp hYmem with rfl | hYtl
          · rfl
          · exact absurd (lt_of_lt_of_le (hK_lt_tl Y hYtl) hYleK) (lt_irrefl _)
        subst hYK
        have hlc : leftmostCompatible A X = some Y := by
          cases h : leftmostCompatible A X with
          | none =>
            rw [greedyChain_of_none h, List.mem_singleton] at hYch
            exact absurd hYch (ne_of_gt hXltY)
          | some Z =>
            have hZch : Z ∈ greedyChain A X :=
              greedyChain_mem_next_two (greedyChain_mem_self_two A X) h
            have hZleY : Z ≤ Y := by
              rw [greedyChain_of_some h, List.mem_cons] at hYch
              rcases hYch with rfl | htl
              · exact absurd hXltY (lt_irrefl _)
              · exact greedyChain_mem_le_self_two htl
            have hXltZ : X < Z :=
              Or.inl (lt_of_le_of_lt (leftmostCompatible_eq_some_iff.mp h).2.1 Z.lt)
            have hZmem := (hiff Z hZch).mpr hXltZ
            rcases List.mem_cons.mp hZmem with rfl | hZtl
            · rfl
            · exact absurd (lt_of_lt_of_le (hK_lt_tl Z hZtl) hZleY) (lt_irrefl _)
        have hstep : slotStep 2 (pairSlots (Slot.real X, Slot.orig ⊤)) Y =
            (pairSlots (Slot.real Y, Slot.orig ⊤), 1) := by
          have hlat : latestAvailSlot 2 (pairSlots (Slot.real X, Slot.orig ⊤)) Y = some 0 := by
            rw [latestAvailSlot_eq_listArgmax]
            have hfin : (List.finRange 2).reverse = [1, 0] := by decide
            rw [hfin]
            have ha0 : Slot.avail (Slot.real X) Y := hcomp
            have ha1 : ¬ Slot.avail (Slot.orig (⊤ : WithTop α)) Y := by simp [Slot.avail_orig]
            simp only [pairSlots_one, pairSlots_zero, List.filter_cons, List.filter_nil, ha0, ha1,
              decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, listArgmax_cons,
              List.foldl_nil]
          rw [slotStep_of_some hlat]
          refine Prod.ext (funext fun j => ?_) rfl
          fin_cases j <;> simp [pairSlots_zero, pairSlots_one]
        have hY_chI₁ : Y ∈ greedyChain A I₁ := greedyChain_mem_next_two hXc hlc
        have hih := ih Y htl_pw
          (fun J hJ => ⟨(hsub J (List.mem_cons_of_mem Y hJ)).1, hK_lt_tl J hJ⟩)
          hY_chI₁
          (fun J hJchY => by
            have hJchX : J ∈ greedyChain A X := by
              rw [greedyChain_of_some hlc]; exact List.mem_cons_of_mem X hJchY
            constructor
            · intro hJtl; exact hK_lt_tl J hJtl
            · intro hYltJ
              have hJm := (hiff J hJchX).mpr (lt_trans hXltY hYltJ)
              rcases List.mem_cons.mp hJm with rfl | hJtl
              · exact absurd hYltJ (lt_irrefl _)
              · exact hJtl)
          (fun J hJtl hYJ => by
            have hJP := (hsub J (List.mem_cons_of_mem Y hJtl)).1
            have hlcY : leftmostCompatible A Y ≠ none := by
              intro h0
              have h0P := (leftmostCompatible_activeSet P Y).symm.trans h0
              exact not_le_of_gt (leftmostCompatible_eq_none_iff.mp h0P J hJP) hYJ
            obtain ⟨Z, hZ⟩ := Option.ne_none_iff_exists'.mp hlcY
            have hZP : leftmostCompatible P Y = some Z :=
              (leftmostCompatible_activeSet P Y).symm.trans hZ
            exact ⟨Z, greedyChain_mem_next_two (greedyChain_mem_self_two A Y) hZ,
              Or.inl (lt_of_le_of_lt (leftmostCompatible_eq_some_iff.mp hZ).2.1 Z.lt),
              (leftmostCompatible_eq_some_iff.mp hZP).2.2 J hJP hYJ⟩)
        simp only [slotSimList_cons, hstep, hih]
        have hd_X := greedyDepth_of_some hlc
        have hd_Y := one_le_greedyDepth A Y
        exact Prod.ext rfl (by omega)
      · have hstep : slotStep 2 (pairSlots (Slot.real X, Slot.orig ⊤)) K =
            (pairSlots (Slot.real X, Slot.orig ⊤), 0) := by
          apply slotStep_eq_self_of_not_avail
          intro j; fin_cases j
          · exact hcomp
          · simp [pairSlots_one, Slot.avail_orig]
        have hK_not_ch : K ∉ greedyChain A X := by
          intro hKch
          cases hch : greedyChain A X with
          | nil => rw [hch] at hKch; cases hKch
          | cons hd0 tl0 =>
            have hhd : hd0 = X := Option.some.inj (by rw [← greedyChain_head? A X, hch]; rfl)
            subst hhd; rw [hch] at hKch
            rcases List.mem_cons.mp hKch with rfl | htl0
            · exact lt_irrefl _ hXltK
            · have hpwc := greedyChain_pairwise_compatible A hd0
              rw [hch] at hpwc
              exact hcomp ((List.pairwise_cons.mp hpwc).1 K htl0)
        have hih := ih X htl_pw
          (fun J hJ => hsub J (List.mem_cons_of_mem K hJ))
          hXc
          (fun J hJch => by
            have hne : J ≠ K := fun heq => hK_not_ch (heq ▸ hJch)
            rw [← hiff J hJch, List.mem_cons]
            exact ⟨fun h => Or.inr h, fun h => h.resolve_left hne⟩)
          (fun J hJ => hnext J (List.mem_cons_of_mem K hJ))
        simp only [slotSimList_cons, hstep, hih, zero_add]
  apply hgen _ I₁
  · have h1 := Finset.pairwise_sort (P.filter (fun K => I₁ < K)) (· ≤ ·)
    have hnd := Finset.sort_nodup (P.filter (fun K => I₁ < K)) (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : ((P.filter (fun K => I₁ < K)).sort (· ≤ ·))[i] ≠
          ((P.filter (fun K => I₁ < K)).sort (· ≤ ·))[j] := fun heq =>
        absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)) (ne_of_lt hij)
      exact lt_of_le_of_ne hle hne
  · intro K hK; exact Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)
  · exact greedyChain_mem_self_two A I₁
  · intro K hKch
    rw [Finset.mem_sort, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨activeSet_subset P (greedyChain_subset hI₁A K hKch), h⟩⟩
  · intro K hK hcomp
    have hKP := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)).1
    have hlc1 : leftmostCompatible A I₁ ≠ none := by
      intro h0
      have h0P := (leftmostCompatible_activeSet P I₁).symm.trans h0
      exact not_le_of_gt (leftmostCompatible_eq_none_iff.mp h0P K hKP) hcomp
    obtain ⟨Z, hZ⟩ := Option.ne_none_iff_exists'.mp hlc1
    have hZP : leftmostCompatible P I₁ = some Z :=
      (leftmostCompatible_activeSet P I₁).symm.trans hZ
    exact ⟨Z, greedyChain_mem_next_two (greedyChain_mem_self_two A I₁) hZ,
      Or.inl (lt_of_le_of_lt (leftmostCompatible_eq_some_iff.mp hZ).2.1 Z.lt),
      (leftmostCompatible_eq_some_iff.mp hZP).2.2 K hKP hcomp⟩

/-- Exact specification and `O(log² |P|)` visit bound for `TwoMachinePart.evalEntryWithCost`. -/
theorem TwoMachinePart.evalEntryWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {p : TwoMachinePart α} (hp : p.Rep P)
    {u₁ u₂ : WithTop α} (hle : u₁ ≤ u₂) (hv₁ : ValidOrig P u₁) (hv₂ : ValidOrig P u₂) :
    let res := p.evalEntryWithCost u₁ u₂
    let sim := slotSimList 2 (pairSlots (Slot.orig u₁, Slot.orig u₂)) (P.sort (· ≤ ·))
    slotsMultiset (pairSlots res.1.1) = slotsMultiset sim.1 ∧
    res.1.2 = sim.2 ∧
    res.2 ≤ 650 * (Nat.log 2 (2 * P.card + 4) + 5) ^ 2 := by
  obtain ⟨hb, htbl⟩ := hp
  set A := activeSet P
  set L := Nat.log 2 (2 * P.card + 4) + 5
  have hL5 : 5 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL5]
  have hlogP : Nat.log 2 (P.card + 1) ≤ Nat.log 2 (2 * P.card + 4) :=
    Nat.log_mono_right (by omega)
  have hlogEtt : Nat.log 2 (p.base.ett.tour.nextId + 2) + 1 ≤ L := by
    have hcA : (activeSet P).card ≤ P.card := Finset.card_le_card (activeSet_subset P)
    have hnid := hb.2.2.2.2.1
    have hlog := Nat.log_mono_right (b := 2)
      (show p.base.ett.tour.nextId + 2 ≤ 2 * P.card + 4 by omega)
    omega
  have hEtt_sq : (Nat.log 2 (p.base.ett.tour.nextId + 2) + 1) ^ 2 ≤ L ^ 2 :=
    Nat.pow_le_pow_left hlogEtt 2
  cases u₁ with
  | top =>
    have hu₂ : u₂ = ⊤ := top_le_iff.mp hle
    subst hu₂
    rw [evalEntryWithCost_top]
    have hsim : slotSimList 2 (pairSlots (Slot.orig (⊤ : WithTop α), Slot.orig ⊤))
        (P.sort (· ≤ ·)) = (pairSlots (Slot.orig ⊤, Slot.orig ⊤), 0) := by
      apply slotSimList_eq_self_of_not_avail
      intro K _ j; fin_cases j <;> simp [pairSlots_zero, pairSlots_one, Slot.avail_orig]
    rw [hsim]
    exact ⟨rfl, rfl, by nlinarith only [hL5, hLsq]⟩
  | coe x₁ =>
    cases u₂ with
    | top =>
      rw [evalEntryWithCost_coe_top]
      obtain ⟨h1v, h1h, h1q, _⟩ := partStartTree_spec P
      rw [← hb.2.1] at h1v h1h h1q
      obtain ⟨hs_eq, hs_c⟩ := RangeMinTree.suffixMinGe_spec x₁ h1v
      have hq1_eq : (RangeMinTree.suffixMinGe x₁ p.base.t1).1 =
          nextAcceptedInPart P (by omega : 1 ≤ 2)
            (pairSlots (Slot.orig (x₁ : WithTop α), Slot.orig ⊤)) := by
        rw [h1q x₁, nextAcceptedInPart_eq, partTail_of_none P (stateMaxReal_pair_orig _ _)]
        congr 1
        apply List.filter_congr
        intro K _
        simp only [decide_eq_decide]
        constructor
        · intro h; exact ⟨0, WithTop.coe_le_coe.mpr h⟩
        · rintro ⟨j, hj⟩; fin_cases j
          · exact WithTop.coe_le_coe.mp hj
          · simp [pairSlots_one, Slot.avail_orig] at hj
      have hs_L : (RangeMinTree.suffixMinGe x₁ p.base.t1).2 ≤ L := by omega
      dsimp only
      cases hq : (RangeMinTree.suffixMinGe x₁ p.base.t1).1 with
      | none =>
        have hnext_n : nextAcceptedInPart P (by omega : 1 ≤ 2)
            (pairSlots (Slot.orig (x₁ : WithTop α), Slot.orig ⊤)) = none := hq1_eq.symm.trans hq
        have hsim := slotSimList_partTail_none (by omega : 1 ≤ 2) hnext_n
        rw [partTail_of_none P (stateMaxReal_pair_orig _ _)] at hsim
        rw [hsim]
        exact ⟨rfl, rfl, by nlinarith only [hs_L, hL5, hLsq]⟩
      | some I₁ =>
        have hnext_s : nextAcceptedInPart P (by omega : 1 ≤ 2)
            (pairSlots (Slot.orig (x₁ : WithTop α), Slot.orig ⊤)) = some I₁ := hq1_eq.symm.trans hq
        obtain ⟨hI₁P, hI₁av, _, hI₁min, _, hsim_split⟩ :=
          slotSimList_partTail_some (by omega : 1 ≤ 2) hnext_s
        rw [partTail_of_none P (stateMaxReal_pair_orig _ _)] at hsim_split
        have hx₁I₁ : x₁ ≤ I₁.start := by
          obtain ⟨j, hj⟩ := hI₁av; fin_cases j
          · exact WithTop.coe_le_coe.mp hj
          · simp [pairSlots_one, Slot.avail_orig] at hj
        have hI₁A : I₁ ∈ A := by
          rw [mem_activeSet_iff]
          refine ⟨hI₁P, fun J hJP hJne hc => ?_⟩
          have hJlt : J < I₁ := by
            rcases eq_or_lt_of_le hc.2 with hfeq | hflt
            · exact absurd (hd.2.1 J hJP I₁ hI₁P hfeq) hJne
            · exact Or.inl hflt
          exact hI₁min J hJP (fun _ h => by rw [stateMaxReal_pair_orig] at h; cases h) hJlt 0
            (WithTop.coe_le_coe.mpr (le_trans hx₁I₁ hc.1))
        obtain ⟨hd1_eq, hd1_c⟩ := p.base.ett.depthWithCost_spec hb.2.2.2.1 hI₁A
        obtain ⟨R, _, hex_eq, hRch, hRlc, hex_c⟩ := p.base.ett.exitWithCost_spec hb.2.2.2.1 hI₁A
        have hstep1 : slotStep 2 (pairSlots (Slot.orig (x₁ : WithTop α), Slot.orig ⊤)) I₁ =
            (pairSlots (Slot.real I₁, Slot.orig ⊤), 1) := by
          have hlat : latestAvailSlot 2
              (pairSlots (Slot.orig (x₁ : WithTop α), Slot.orig ⊤)) I₁ = some 0 := by
            rw [latestAvailSlot_eq_listArgmax]
            have hfin : (List.finRange 2).reverse = [1, 0] := by decide
            rw [hfin]
            have ha0 : Slot.avail (Slot.orig (x₁ : WithTop α)) I₁ := WithTop.coe_le_coe.mpr hx₁I₁
            have ha1 : ¬ Slot.avail (Slot.orig (⊤ : WithTop α)) I₁ := by simp [Slot.avail_orig]
            simp only [pairSlots_one, pairSlots_zero, List.filter_cons, List.filter_nil, ha0, ha1,
              decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, listArgmax_cons,
              List.foldl_nil]
          rw [slotStep_of_some hlat]
          refine Prod.ext (funext fun j => ?_) rfl
          fin_cases j <;> simp [pairSlots_zero, pairSlots_one]
        have hsim_tail := slotSimList_one_machine_top hI₁A hRch hRlc
        dsimp only
        rw [hd1_eq, hex_eq, Option.getD_some, Option.getD_some, hsim_split, hstep1, hsim_tail]
        have hd_pos := one_le_greedyDepth (activeSet P) I₁
        refine ⟨rfl, by dsimp only; omega, ?_⟩
        have hd1' : (p.base.ett.depthWithCost I₁).2 ≤ 12 * L ^ 2 :=
          hd1_c.trans (Nat.mul_le_mul_left 12 hEtt_sq)
        have hex' : (p.base.ett.exitWithCost I₁).2 ≤ 35 * L ^ 2 :=
          hex_c.trans (Nat.mul_le_mul_left 35 hEtt_sq)
        nlinarith only [hs_L, hd1', hex', hL5, hLsq]
    | coe x₂ =>
      rw [evalEntryWithCost_coe_coe]
      have hx₁₂ : x₁ ≤ x₂ := WithTop.coe_le_coe.mp hle
      have hq1 := prop_next_greedy_state hd (by omega : 1 ≤ 2)
        (pairSlots (Slot.orig (x₁ : WithTop α), Slot.orig (x₂ : WithTop α)))
        (fun j _ hj => by fin_cases j <;> simp [pairSlots_zero, pairSlots_one] at hj)
      rw [← hb.1, ← hb.2.1] at hq1
      have hq1_c : (nextGreedyStateWithCost p.base.t2 p.base.t1 (by omega : 1 ≤ 2)
          (pairSlots (Slot.orig (x₁ : WithTop α), Slot.orig (x₂ : WithTop α)))).2 ≤
            60 * L ^ 2 + 2 := by
        have hsq : (Nat.log 2 (P.card + 1) + 5) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h2 := hq1.2; nlinarith only [h2, hsq]
      dsimp only
      cases hq1_r : (nextGreedyStateWithCost p.base.t2 p.base.t1 (by omega : 1 ≤ 2)
          (pairSlots (Slot.orig (x₁ : WithTop α), Slot.orig (x₂ : WithTop α)))).1 with
      | none =>
        have hnext_n : nextAcceptedInPart P (by omega : 1 ≤ 2)
            (pairSlots (Slot.orig (x₁ : WithTop α), Slot.orig (x₂ : WithTop α))) = none :=
          nextGreedyState_eq_none_iff.mp (hq1.1.symm.trans hq1_r)
        have hsim := slotSimList_partTail_none (by omega : 1 ≤ 2) hnext_n
        rw [partTail_of_none P (stateMaxReal_pair_orig _ _)] at hsim
        rw [hsim]
        exact ⟨rfl, rfl, by nlinarith only [hq1_c, hL5, hLsq]⟩
      | some p1 =>
        rcases p1 with ⟨I₁, G₁⟩
        have hnext1 : nextAcceptedInPart P (by omega : 1 ≤ 2)
            (pairSlots (Slot.orig (x₁ : WithTop α), Slot.orig (x₂ : WithTop α))) = some I₁ :=
          (nextGreedyState_eq_some_iff.mp (hq1.1.symm.trans hq1_r)).1
        obtain ⟨hI₁P, hI₁av, _, hI₁min, _, hsim1⟩ :=
          slotSimList_partTail_some (by omega : 1 ≤ 2) hnext1
        rw [partTail_of_none P (stateMaxReal_pair_orig _ _)] at hsim1
        have hx₁I₁ : x₁ ≤ I₁.start := by
          obtain ⟨j, hj⟩ := hI₁av; fin_cases j
          · exact WithTop.coe_le_coe.mp hj
          · exact le_trans hx₁₂ (WithTop.coe_le_coe.mp hj)
        have hI₁A : I₁ ∈ A := by
          rw [mem_activeSet_iff]
          refine ⟨hI₁P, fun J hJP hJne hc => ?_⟩
          have hJlt : J < I₁ := by
            rcases eq_or_lt_of_le hc.2 with hfeq | hflt
            · exact absurd (hd.2.1 J hJP I₁ hI₁P hfeq) hJne
            · exact Or.inl hflt
          exact hI₁min J hJP (fun _ h => by rw [stateMaxReal_pair_orig] at h; cases h) hJlt 0
            (WithTop.coe_le_coe.mpr (le_trans hx₁I₁ hc.1))
        by_cases hx₂I₁ : x₂ ≤ I₁.start
        · simp only [hx₂I₁, ↓reduceIte]
          have hstep1 : slotStep 2 (pairSlots (Slot.orig (x₁ : WithTop α),
            Slot.orig (x₂ : WithTop α))) I₁ =
              (pairSlots (Slot.orig (x₁ : WithTop α), Slot.real I₁), 1) := by
            have hlat : latestAvailSlot 2 (pairSlots (Slot.orig (x₁ : WithTop α),
                Slot.orig (x₂ : WithTop α))) I₁ = some 1 := by
              rw [latestAvailSlot_eq_listArgmax]
              have hfin : (List.finRange 2).reverse = [1, 0] := by decide
              rw [hfin]
              have ha0 : Slot.avail (Slot.orig (x₁ : WithTop α)) I₁ := WithTop.coe_le_coe.mpr hx₁I₁
              have ha1 : Slot.avail (Slot.orig (x₂ : WithTop α)) I₁ := WithTop.coe_le_coe.mpr hx₂I₁
              have hle_s : ¬ Slot.orig (x₂ : WithTop α) < Slot.orig (x₁ : WithTop α) := by
                change ¬ (x₂ : WithTop α) < (x₁ : WithTop α)
                exact not_lt_of_ge (WithTop.coe_le_coe.mpr hx₁₂)
              simp only [pairSlots_one, pairSlots_zero, List.filter_cons, List.filter_nil, ha0, ha1,
                decide_true, ↓reduceIte, listArgmax_cons, List.foldl_cons, List.foldl_nil, hle_s]
            rw [slotStep_of_some hlat]
            refine Prod.ext (funext fun j => ?_) rfl
            fin_cases j <;> simp [pairSlots_zero, pairSlots_one]
          have hdom1 : ∀ X ∈ P, I₁ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start →
              Slot.avail (Slot.orig (x₁ : WithTop α)) K := fun X hXP _ K hKP _ hcomp =>
            hv₁ X hXP K hKP hcomp
          obtain ⟨hA1, hA2, hA3⟩ := evalFormAWithCost_spec hd hb htbl hI₁A
            (by trivial : Slot.orig (x₁ : WithTop α) < Slot.real I₁)
            (WithTop.coe_le_coe.mpr hx₁I₁) hdom1 (fun _ h => by cases h)
          have hA3L : (evalFormAWithCost p.base p.tblB p.tblC
              (Slot.orig (x₁ : WithTop α)) I₁).2 ≤ 150 * L ^ 2 := hA3
          rw [hsim1, hstep1]
          refine ⟨hA1, by dsimp only; omega, by nlinarith only [hq1_c, hA3L, hL5, hLsq]⟩
        · simp only [hx₂I₁, ↓reduceIte]
          have hstep1 : slotStep 2 (pairSlots (Slot.orig (x₁ : WithTop α),
            Slot.orig (x₂ : WithTop α))) I₁ =
              (pairSlots (Slot.real I₁, Slot.orig (x₂ : WithTop α)), 1) := by
            have hlat : latestAvailSlot 2 (pairSlots (Slot.orig (x₁ : WithTop α),
                Slot.orig (x₂ : WithTop α))) I₁ = some 0 := by
              rw [latestAvailSlot_eq_listArgmax]
              have hfin : (List.finRange 2).reverse = [1, 0] := by decide
              rw [hfin]
              have ha0 : Slot.avail (Slot.orig (x₁ : WithTop α)) I₁ := WithTop.coe_le_coe.mpr hx₁I₁
              have ha1 : ¬ Slot.avail (Slot.orig (x₂ : WithTop α)) I₁ :=
                fun h => hx₂I₁ (WithTop.coe_le_coe.mp h)
              simp only [pairSlots_one, pairSlots_zero, List.filter_cons, List.filter_nil, ha0, ha1,
                decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, listArgmax_cons,
                List.foldl_nil]
            rw [slotStep_of_some hlat]
            refine Prod.ext (funext fun j => ?_) rfl
            fin_cases j <;> simp [pairSlots_zero, pairSlots_one]
          have hms1 := slotsMultiset_pair_comm (Slot.real I₁) (Slot.orig (x₂ : WithTop α))
          have hsim1_sw := slotSimList_multiset hms1 ((P.filter (fun K => I₁ < K)).sort (· ≤ ·))
          have hq2 := prop_next_greedy_state hd (by omega : 1 ≤ 2)
            (pairSlots (Slot.orig (x₂ : WithTop α), Slot.real I₁))
            (fun j I hj => by fin_cases j <;> simp_all [pairSlots_zero, pairSlots_one])
          rw [← hb.1, ← hb.2.1] at hq2
          have hq2_c : (nextGreedyStateWithCost p.base.t2 p.base.t1 (by omega : 1 ≤ 2)
              (pairSlots (Slot.orig (x₂ : WithTop α), Slot.real I₁))).2 ≤ 60 * L ^ 2 + 2 := by
            have hsq : (Nat.log 2 (P.card + 1) + 5) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have h2 := hq2.2; nlinarith only [h2, hsq]
          have hlt_o1 : Slot.orig (x₂ : WithTop α) < Slot.real I₁ := trivial
          have htail2 := partTail_pair_real P hlt_o1
          cases hq2_r : (nextGreedyStateWithCost p.base.t2 p.base.t1 (by omega : 1 ≤ 2)
              (pairSlots (Slot.orig (x₂ : WithTop α), Slot.real I₁))).1 with
          | none =>
            have hnext2_n : nextAcceptedInPart P (by omega : 1 ≤ 2)
                (pairSlots (Slot.orig (x₂ : WithTop α), Slot.real I₁)) = none :=
              nextGreedyState_eq_none_iff.mp (hq2.1.symm.trans hq2_r)
            have hsim2 := slotSimList_partTail_none (by omega : 1 ≤ 2) hnext2_n
            rw [htail2] at hsim2
            rw [hsim1, hstep1]
            dsimp only
            rw [hsim1_sw.2, hsim1_sw.1, hsim2]
            exact ⟨rfl, by simp, by nlinarith only [hq1_c, hq2_c, hL5, hLsq]⟩
          | some p2 =>
            rcases p2 with ⟨I₂, G₂⟩
            have hnext2 : nextAcceptedInPart P (by omega : 1 ≤ 2)
                (pairSlots (Slot.orig (x₂ : WithTop α), Slot.real I₁)) = some I₂ :=
              (nextGreedyState_eq_some_iff.mp (hq2.1.symm.trans hq2_r)).1
            obtain ⟨hI₂P, hI₂av, hI₂gt, hI₂min, _, hsim2⟩ :=
              slotSimList_partTail_some (by omega : 1 ≤ 2) hnext2
            rw [htail2] at hsim2
            have hI₁ltI₂ : I₁ < I₂ := hI₂gt I₁ (stateMaxReal_pair_real hlt_o1)
            by_cases h12 : I₁.finish ≤ I₂.start
            · simp only [h12, ↓reduceIte]
              have hx₂I₂ : x₂ ≤ I₂.start := WithTop.coe_le_coe.mp (hv₂ I₁ hI₁P I₂ hI₂P h12)
              have hI₂A : I₂ ∈ A := by
                rw [mem_activeSet_iff]
                refine ⟨hI₂P, fun J hJP hJne hc => ?_⟩
                have hJlt2 : J < I₂ := by
                  rcases eq_or_lt_of_le hc.2 with hfeq | hflt
                  · exact absurd (hd.2.1 J hJP I₂ hI₂P hfeq) hJne
                  · exact Or.inl hflt
                have hI₁ltJ : I₁ < J := Or.inl (lt_of_le_of_lt (le_trans h12 hc.1) J.lt)
                exact hI₂min J hJP (fun Im hm => by
                  rw [stateMaxReal_pair_real hlt_o1, Option.some.injEq] at hm; subst hm
                  exact hI₁ltJ) hJlt2 1 (le_trans h12 hc.1)
              have hstep2 := slotStep_pair_compat (Slot.orig (x₂ : WithTop α)) I₁ I₂ hlt_o1
                (WithTop.coe_le_coe.mpr hx₂I₂) h12
              have hdom2 : ∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start →
                  Slot.avail (Slot.orig (x₂ : WithTop α)) K := fun X hXP _ K hKP _ hcomp =>
                hv₂ X hXP K hKP hcomp
              obtain ⟨hA1, hA2, hA3⟩ := evalFormAWithCost_spec hd hb htbl hI₂A
                (by trivial : Slot.orig (x₂ : WithTop α) < Slot.real I₂)
                (WithTop.coe_le_coe.mpr hx₂I₂) hdom2 (fun _ h => by cases h)
              have hA3L : (evalFormAWithCost p.base p.tblB p.tblC
                  (Slot.orig (x₂ : WithTop α)) I₂).2 ≤ 150 * L ^ 2 := hA3
              rw [hsim1, hstep1]
              dsimp only
              rw [hsim1_sw.2, hsim1_sw.1, hsim2, hstep2]
              refine ⟨hA1, by dsimp only; omega, by nlinarith only [hq1_c, hq2_c, hA3L, hL5, hLsq]⟩
            · simp only [h12, ↓reduceIte]
              have hx₂I₂ : x₂ ≤ I₂.start := by
                obtain ⟨j, hj⟩ := hI₂av; fin_cases j
                · exact WithTop.coe_le_coe.mp hj
                · exact absurd hj h12
              have hI₂A : I₂ ∈ A := by
                rw [mem_activeSet_iff]
                refine ⟨hI₂P, fun J hJP hJne hc => ?_⟩
                have hJlt2 : J < I₂ := by
                  rcases eq_or_lt_of_le hc.2 with hfeq | hflt
                  · exact absurd (hd.2.1 J hJP I₂ hI₂P hfeq) hJne
                  · exact Or.inl hflt
                have hI₁ltJ : I₁ < J := by
                  by_contra hle
                  have hJle1 : J ≤ I₁ := le_of_not_gt hle
                  have hI₁s_lt_Js : I₁.start < J.start :=
                    lt_of_lt_of_le (lt_of_not_ge hx₂I₁) (le_trans hx₂I₂ hc.1)
                  have hJne1 : J ≠ I₁ :=
                    fun heq => ne_of_lt hI₁s_lt_Js (congrArg Interval.start heq).symm
                  have hJlt1 : J < I₁ := lt_of_le_of_ne hJle1 hJne1
                  exact hI₁min J hJP (fun _ h => by rw [stateMaxReal_pair_orig] at h; cases h)
                    hJlt1 0 (WithTop.coe_le_coe.mpr (le_trans hx₁I₁ (le_of_lt hI₁s_lt_Js)))
                exact hI₂min J hJP (fun Im hm => by
                  rw [stateMaxReal_pair_real hlt_o1, Option.some.injEq] at hm; subst hm
                  exact hI₁ltJ) hJlt2 0 (WithTop.coe_le_coe.mpr (le_trans hx₂I₂ hc.1))
              have hstep2 := slotStep_pair_overlap (Slot.orig (x₂ : WithTop α)) I₁ I₂
                (WithTop.coe_le_coe.mpr hx₂I₂) h12
              have hms2 := slotsMultiset_pair_comm (Slot.real I₂) (Slot.real I₁)
              have hsim2_sw := slotSimList_multiset hms2 ((P.filter (fun K => I₂ < K)).sort (· ≤ ·))
              obtain ⟨hB1, hB2, hB3⟩ := evalFormBWithCost_spec hd hb htbl hI₁P hI₂A hI₁ltI₂
                (lt_of_not_ge h12) (fun _ h => by cases h)
              have hB3L : (evalFormBWithCost p.base p.tblB p.tblC I₁ I₂).2 ≤ 480 * L ^ 2 := hB3
              rw [hsim1, hstep1]
              dsimp only
              rw [hsim1_sw.2, hsim1_sw.1, hsim2, hstep2]
              dsimp only
              refine ⟨hB1.trans hsim2_sw.2.symm, by rw [hsim2_sw.1, ← hB2]; omega,
                by nlinarith only [hq1_c, hq2_c, hB3L, hL5, hLsq]⟩

end TwoMachineEntry

end Papers.arxiv_2203_14310
