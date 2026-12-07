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

public import Papers.arxiv_2203_14310.MultiMachineTwoBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Two-Machine Form-(a) Part Evaluation (§3.1)

This module proves exactness and the `O(log² |P|)` visit bound for `evalFormAWithCost`
(`main.tex:1060-1074`), evaluating any form-(a) 2-machine greedy state `(s₁, Slot.real I₂)`
inside a finish-time part `P` against the partial/complete DP tables `tblB` and `tblC`.

## Main definitions

- `TwoPartTblRep`, `slotKey?`, `evalFormAWithCost`.

## Main results

- `evalFormAWithCost_spec`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section FormAEval

variable {α : Type} [LinearOrder α]

/-- Partial-table invariant during the reverse sweep (or complete tables when `cutoff = none`):
- `tblB` holds exact part-query answers for every `X ∈ activeSet P` whose active successor
  is `some K` with `Overlaps X K` and `cutoff < K`;
- `tblC` holds exact part-query answers for every `K ∈ P \ activeSet P` with `cutoff < K`
  (started from `(prevAct[K], K)`). -/
@[expose] def TwoPartTblRep (P : Finset (Interval α)) (b : TwoPartBase α)
    (cutoff : Option (Interval α))
    (tblB tblC : AVLMap (Interval α) ((Slot α × Slot α) × ℕ)) : Prop :=
  tblB.Valid ∧ AVLMap.keys tblB ⊆ activeSet P ∧
  tblC.Valid ∧ AVLMap.keys tblC ⊆ P \ activeSet P ∧
  (∀ X ∈ activeSet P, ∀ K ∈ activeSet P,
    X < K → (∀ J ∈ activeSet P, X < J → K ≤ J) → K.start < X.finish →
    (∀ cut, cutoff = some cut → cut < K) →
    ∃ ans, (tblB.findWithCost X).1 = some ans ∧
      slotsMultiset (pairSlots ans.1) =
        slotsMultiset (slotSimList 2 (pairSlots (Slot.real X, Slot.real K))
          ((P.filter (fun J => K < J)).sort (· ≤ ·))).1 ∧
      ans.2 = (slotSimList 2 (pairSlots (Slot.real X, Slot.real K))
          ((P.filter (fun J => K < J)).sort (· ≤ ·))).2) ∧
  (∀ K ∈ P, K ∉ activeSet P →
    (∀ cut, cutoff = some cut → cut < K) →
    ∀ la, (b.prevAct.findWithCost K).1 = some la →
    ∃ ans, (tblC.findWithCost K).1 = some ans ∧
      slotsMultiset (pairSlots ans.1) =
        slotsMultiset (slotSimList 2 (pairSlots (Slot.real la, Slot.real K))
          ((P.filter (fun J => K < J)).sort (· ≤ ·))).1 ∧
      ans.2 = (slotSimList 2 (pairSlots (Slot.real la, Slot.real K))
          ((P.filter (fun J => K < J)).sort (· ≤ ·))).2)

/-- Extract the start-time threshold `x` of a non-`⊤` slot `s`. -/
@[expose] def slotKey? : Slot α → Option α
  | .orig ⊤ => none
  | .orig (some u) => some u
  | .real I => some I.finish

/-- Evaluate a form-(a) 2-machine state `(s₁, Slot.real I₂)` (`I₂ ∈ activeSet P`,
`Slot.avail s₁ I₂`) in `O(log² |P|)` visits using `TwoPartBase` and `(tblB, tblC)`
(`main.tex:1060-1074`). -/
@[expose] def evalFormAWithCost (b : TwoPartBase α)
    (tblB tblC : AVLMap (Interval α) ((Slot α × Slot α) × ℕ))
    (s₁ : Slot α) (I₂ : Interval α) : ((Slot α × Slot α) × ℕ) × ℕ :=
  let fo := b.firstOff.findWithCost I₂
  let qIn := match slotKey? s₁ with
    | none => (none, 1)
    | some x => RangeTree2D.quadrantMinGeGt x I₂.finish b.t2Inact
  let cBase := fo.2 + qIn.2 + 1
  match fo.1.join, qIn.1 with
  | none, none =>
    let d := b.ett.depthWithCost I₂
    let ex := b.ett.exitWithCost I₂
    (((s₁, Slot.real (ex.1.getD I₂)), d.1.getD 1 - 1), cBase + d.2 + ex.2)
  | some (Ka, Xa, steps), none =>
    let lk := tblB.findWithCost Xa
    let ans := lk.1.getD ((Slot.real Xa, Slot.real Ka), 0)
    ((ans.1, steps + 1 + ans.2), cBase + lk.2)
  | none, some Ki =>
    let lkLa := b.prevAct.findWithCost Ki
    let Xi := lkLa.1.getD I₂
    let d2 := b.ett.depthWithCost I₂
    let dX := b.ett.depthWithCost Xi
    let lkC := tblC.findWithCost Ki
    let ans := lkC.1.getD ((Slot.real Xi, Slot.real Ki), 0)
    ((ans.1, (d2.1.getD 0 - dX.1.getD 0) + 1 + ans.2),
      cBase + lkLa.2 + d2.2 + dX.2 + lkC.2)
  | some (Ka, Xa, steps), some Ki =>
    if Ka < Ki then
      let lk := tblB.findWithCost Xa
      let ans := lk.1.getD ((Slot.real Xa, Slot.real Ka), 0)
      ((ans.1, steps + 1 + ans.2), cBase + lk.2)
    else
      let lkLa := b.prevAct.findWithCost Ki
      let Xi := lkLa.1.getD I₂
      let d2 := b.ett.depthWithCost I₂
      let dX := b.ett.depthWithCost Xi
      let lkC := tblC.findWithCost Ki
      let ans := lkC.1.getD ((Slot.real Xi, Slot.real Ki), 0)
      ((ans.1, (d2.1.getD 0 - dX.1.getD 0) + 1 + ans.2),
        cBase + lkLa.2 + d2.2 + dX.2 + lkC.2)

private theorem sort_filter_gt_split (P : Finset (Interval α)) {I₂ M : Interval α}
    (hMP : M ∈ P) (hI₂ltM : I₂ < M) :
    (P.filter (fun K => I₂ < K)).sort (· ≤ ·) =
      (P.filter (fun K => I₂ < K ∧ K < M)).sort (· ≤ ·) ++
        M :: (P.filter (fun K => M < K)).sort (· ≤ ·) := by
  set L1 := (P.filter (fun K => I₂ < K)).sort (· ≤ ·)
  set Lpre := (P.filter (fun K => I₂ < K ∧ K < M)).sort (· ≤ ·)
  set Lpost := (P.filter (fun K => M < K)).sort (· ≤ ·)
  have hnd1 : L1.Nodup := Finset.sort_nodup _ _
  have hnd2 : (Lpre ++ M :: Lpost).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.sort_nodup _ _, List.nodup_cons.mpr ⟨?_, Finset.sort_nodup _ _⟩, ?_⟩
    · intro hM; exact lt_irrefl M (Finset.mem_filter.mp ((Finset.mem_sort _).mp hM)).2
    · intro x hx y hy heq; subst heq
      have hxlt : x < M := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).2.2
      rcases List.mem_cons.mp hy with rfl | hyp
      · exact lt_irrefl _ hxlt
      · exact lt_asymm hxlt (Finset.mem_filter.mp ((Finset.mem_sort _).mp hyp)).2
  have hperm : L1.Perm (Lpre ++ M :: Lpost) :=
    (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => by
      dsimp only [L1, Lpre, Lpost]
      rw [List.mem_append, List.mem_cons, Finset.mem_sort, Finset.mem_sort, Finset.mem_sort,
        Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨hxP, hxgt⟩
        rcases lt_trichotomy x M with hlt | rfl | hgt
        · exact Or.inl ⟨hxP, hxgt, hlt⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hxP, hgt⟩)
      · rintro (⟨hxP, hxgt, _⟩ | rfl | ⟨hxP, hxgt⟩)
        · exact ⟨hxP, hxgt⟩
        · exact ⟨hMP, hI₂ltM⟩
        · exact ⟨hxP, lt_trans hI₂ltM hxgt⟩
  have hpw2 : (Lpre ++ M :: Lpost).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, List.pairwise_cons.mpr ⟨?_, Finset.pairwise_sort _ _⟩, ?_⟩
    · intro y hy; exact le_of_lt (Finset.mem_filter.mp ((Finset.mem_sort _).mp hy)).2
    · intro x hx y hy
      have hxlt : x < M := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hx)).2.2
      rcases List.mem_cons.mp hy with rfl | hyp
      · exact le_of_lt hxlt
      · exact le_of_lt (lt_trans hxlt (Finset.mem_filter.mp ((Finset.mem_sort _).mp hyp)).2)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) hpw2

private theorem sort_pairwise_lt (S : Finset (Interval α)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 := Finset.pairwise_sort S (· ≤ ·)
  have hnd := Finset.sort_nodup S (· ≤ ·)
  exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
    have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
    have hne : (S.sort (· ≤ ·))[i] ≠ (S.sort (· ≤ ·))[j] := fun heq =>
      absurd (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)) (ne_of_lt hij)
    exact lt_of_le_of_ne hle hne

/-- Core simulation lemma for form `(a)`: on any prefix of `(P.filter (· > I₂)).sort (· ≤ ·)`
where every active interval lies on `greedyChain A I₂` and no inactive interval is compatible with
`s₁`, machine 2 follows `greedyChain A I₂` while machine 1 stays untouched at `s₁`. -/
private theorem formA_prefix_sim {P : Finset (Interval α)}
    {s₁ : Slot α} {I₂ : Interval α} (hI₂A : I₂ ∈ activeSet P)
    (hs₁_lt : s₁ < Slot.real I₂)
    (hdom : ∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K)
    {L : List (Interval α)} (hL_pw : L.Pairwise (· < ·))
    (hL_sub : ∀ K ∈ L, K ∈ P ∧ I₂ < K)
    (hL_act_on : ∀ K ∈ L, K ∈ activeSet P → K ∈ greedyChain (activeSet P) I₂)
    (hL_inact_no : ∀ K ∈ L, K ∉ activeSet P → ¬ Slot.avail s₁ K)
    {Xend : Interval α} (hXch : Xend ∈ greedyChain (activeSet P) I₂)
    (hX_eq : ∀ K ∈ greedyChain (activeSet P) I₂, K ∈ L ↔ I₂ < K ∧ K ≤ Xend) :
    slotSimList 2 (pairSlots (s₁, Slot.real I₂)) L =
      (pairSlots (s₁, Slot.real Xend),
        greedyDepth (activeSet P) I₂ - greedyDepth (activeSet P) Xend) := by
  set A := activeSet P
  have hgen : ∀ (L : List (Interval α)) (X : Interval α),
      L.Pairwise (· < ·) →
      (∀ K ∈ L, K ∈ P ∧ X < K) →
      X ∈ greedyChain A I₂ →
      (∀ K ∈ L, K ∈ A → K ∈ greedyChain A X) →
      (∀ K ∈ L, K ∉ A → ¬ Slot.avail s₁ K) →
      X ≤ Xend →
      (∀ K ∈ greedyChain A X, K ∈ L ↔ X < K ∧ K ≤ Xend) →
      slotSimList 2 (pairSlots (s₁, Slot.real X)) L =
        (pairSlots (s₁, Slot.real Xend), greedyDepth A X - greedyDepth A Xend) := by
    intro L
    induction L with
    | nil =>
      intro X _ _ hXc _ _ hXle hiff
      have hXeq : X = Xend := by
        rcases eq_or_lt_of_le hXle with rfl | hlt
        · rfl
        · have hXend_ch : Xend ∈ greedyChain A X := greedyChain_suffix_two hXc hXch hXle
          have hmem := (hiff Xend hXend_ch).mpr ⟨hlt, le_rfl⟩
          cases hmem
      subst hXeq
      simp [slotSimList_nil]
    | cons K tl ih =>
      intro X hpw hsub hXc hact_on hinact_no hXle hiff
      obtain ⟨hK_lt_tl, htl_pw⟩ := List.pairwise_cons.mp hpw
      obtain ⟨hKP, hXltK⟩ := hsub K (List.mem_cons_self ..)
      have hXP : X ∈ P := activeSet_subset P (greedyChain_subset hI₂A X hXc)
      have hI₂leX : I₂ ≤ X := greedyChain_mem_le_self_two hXc
      have hs₁_lt_X : s₁ < Slot.real X := lt_of_lt_of_le hs₁_lt hI₂leX
      by_cases hKA : K ∈ A
      · have hK_chX : K ∈ greedyChain A X := hact_on K (List.mem_cons_self ..) hKA
        have hlc : leftmostCompatible A X = some K := by
          cases h : leftmostCompatible A X with
          | none =>
            have h1 := greedyChain_of_none h
            rw [h1, List.mem_singleton] at hK_chX
            exact absurd hK_chX (ne_of_gt hXltK)
          | some Y =>
            have hY_le_K : Y ≤ K := by
              rw [greedyChain_of_some h, List.mem_cons] at hK_chX
              rcases hK_chX with rfl | hmem
              · exact absurd hXltK (lt_irrefl _)
              · exact greedyChain_mem_le_self_two hmem
            have hY_chX : Y ∈ greedyChain A X :=
              greedyChain_mem_next_two (greedyChain_mem_self_two A X) h
            have hXltY : X < Y := by
              have hXY := (leftmostCompatible_eq_some_iff.mp h).2.1
              exact Or.inl (lt_of_le_of_lt hXY Y.lt)
            have hKleXend : K ≤ Xend := ((hiff K hK_chX).mp (List.mem_cons_self ..)).2
            have hY_in_L : Y ∈ K :: tl := (hiff Y hY_chX).mpr ⟨hXltY, le_trans hY_le_K hKleXend⟩
            rcases List.mem_cons.mp hY_in_L with rfl | hYtl
            · rfl
            · exact absurd (lt_of_lt_of_le (hK_lt_tl Y hYtl) hY_le_K) (lt_irrefl _)
        have hXK_comp : X.finish ≤ K.start := (leftmostCompatible_eq_some_iff.mp hlc).2.1
        have hs₁_av_K : Slot.avail s₁ K := hdom X hXP hI₂leX K hKP hXltK hXK_comp
        have hstep_K : slotStep 2 (pairSlots (s₁, Slot.real X)) K =
            (pairSlots (s₁, Slot.real K), 1) := by
          have hlat : latestAvailSlot 2 (pairSlots (s₁, Slot.real X)) K = some 1 := by
            rw [latestAvailSlot_eq_listArgmax]
            have hfin : (List.finRange 2).reverse = [1, 0] := by decide
            rw [hfin]
            have ha1 : Slot.avail (Slot.real X) K := hXK_comp
            simp only [pairSlots_one, pairSlots_zero, List.filter_cons, List.filter_nil,
              hs₁_av_K, ha1, decide_true, ↓reduceIte, listArgmax_cons, List.foldl_cons,
              List.foldl_nil, not_lt_of_ge (le_of_lt hs₁_lt_X)]
          rw [slotStep_of_some hlat]
          refine Prod.ext (funext fun j => ?_) rfl
          fin_cases j <;> simp [pairSlots_zero, pairSlots_one]
        have hK_chI₂ : K ∈ greedyChain A I₂ := greedyChain_mem_next_two hXc hlc
        have hK_le_Xend : K ≤ Xend := ((hiff K hK_chX).mp (List.mem_cons_self ..)).2
        have hih := ih K htl_pw
          (fun J hJ => ⟨(hsub J (List.mem_cons_of_mem K hJ)).1, hK_lt_tl J hJ⟩)
          hK_chI₂
          (fun J hJ hJA => by
            have hJchX := hact_on J (List.mem_cons_of_mem K hJ) hJA
            exact greedyChain_suffix_two hK_chX hJchX (le_of_lt (hK_lt_tl J hJ)))
          (fun J hJ => hinact_no J (List.mem_cons_of_mem K hJ))
          hK_le_Xend
          (fun J hJchK => by
            have hJchX : J ∈ greedyChain A X := by
              rw [greedyChain_of_some hlc]; exact List.mem_cons_of_mem X hJchK
            constructor
            · intro hJtl
              exact ⟨hK_lt_tl J hJtl, ((hiff J hJchX).mp (List.mem_cons_of_mem K hJtl)).2⟩
            · rintro ⟨hKltJ, hJleXend⟩
              have hJmem := (hiff J hJchX).mpr ⟨lt_trans hXltK hKltJ, hJleXend⟩
              rcases List.mem_cons.mp hJmem with rfl | hJtl
              · exact absurd hKltJ (lt_irrefl _)
              · exact hJtl)
        simp only [slotSimList_cons, hstep_K, hih]
        have hd_X : greedyDepth A X = greedyDepth A K + 1 := greedyDepth_of_some hlc
        have hd_K_ge : greedyDepth A Xend ≤ greedyDepth A K := by
          rcases eq_or_lt_of_le hK_le_Xend with rfl | hlt
          · exact le_rfl
          · have hXend_chK : Xend ∈ greedyChain A K :=
              greedyChain_suffix_two hK_chI₂ hXch hK_le_Xend
            exact le_of_lt ((greedyChain_lt_iff_depth_gt
              (greedyChain_mem_self_two A K) hXend_chK).mp hlt)
        exact Prod.ext rfl (by omega)
      · have hno_s₁ : ¬ Slot.avail s₁ K := hinact_no K (List.mem_cons_self ..) hKA
        have hno_X : ¬ Slot.avail (Slot.real X) K := by
          intro hXK
          exact hno_s₁ (hdom X hXP hI₂leX K hKP hXltK hXK)
        have hstep_K : slotStep 2 (pairSlots (s₁, Slot.real X)) K =
            (pairSlots (s₁, Slot.real X), 0) := by
          apply slotStep_eq_self_of_not_avail
          intro j; fin_cases j <;> assumption
        have hih := ih X htl_pw
          (fun J hJ => hsub J (List.mem_cons_of_mem K hJ))
          hXc
          (fun J hJ => hact_on J (List.mem_cons_of_mem K hJ))
          (fun J hJ => hinact_no J (List.mem_cons_of_mem K hJ))
          hXle
          (fun J hJchX => by
            have hJA : J ∈ A := greedyChain_subset (greedyChain_subset hI₂A X hXc) J hJchX
            have hne : J ≠ K := fun heq => hKA (heq ▸ hJA)
            rw [← hiff J hJchX, List.mem_cons]
            exact ⟨fun h => Or.inr h, fun h => h.resolve_left hne⟩)
        simp only [slotSimList_cons, hstep_K, hih, zero_add]
  exact hgen L I₂ hL_pw hL_sub (greedyChain_mem_self_two A I₂) hL_act_on hL_inact_no
    (greedyChain_mem_le_self_two hXch) hX_eq

private theorem slotStep_replace_first (s₁ : Slot α) (X K : Interval α)
    (hs₁_av : Slot.avail s₁ K) (hX_not : ¬ Slot.avail (Slot.real X) K) :
    slotStep 2 (pairSlots (s₁, Slot.real X)) K = (pairSlots (Slot.real K, Slot.real X), 1) := by
  have hlat : latestAvailSlot 2 (pairSlots (s₁, Slot.real X)) K = some 0 := by
    rw [latestAvailSlot_eq_listArgmax]
    have hfin : (List.finRange 2).reverse = [1, 0] := by decide
    rw [hfin]
    simp only [pairSlots_one, pairSlots_zero, List.filter_cons, List.filter_nil, hs₁_av, hX_not,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, listArgmax_cons, List.foldl_nil]
  rw [slotStep_of_some hlat]
  refine Prod.ext (funext fun j => ?_) rfl
  fin_cases j <;> simp [pairSlots_zero, pairSlots_one]

/-- Exact specification and `O(log² |P|)` visit bound for `evalFormAWithCost`. -/
theorem evalFormAWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {b : TwoPartBase α} (hb : b.Rep P)
    {cutoff : Option (Interval α)} {tblB tblC : AVLMap (Interval α) ((Slot α × Slot α) × ℕ)}
    (htbl : TwoPartTblRep P b cutoff tblB tblC)
    {s₁ : Slot α} {I₂ : Interval α}
    (hI₂A : I₂ ∈ activeSet P)
    (hs₁_lt : s₁ < Slot.real I₂)
    (hs₁_av : Slot.avail s₁ I₂)
    (hdom : ∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₁ K)
    (hcut : ∀ cut, cutoff = some cut → cut ≤ I₂) :
    let res := evalFormAWithCost b tblB tblC s₁ I₂
    let sim := slotSimList 2 (pairSlots (s₁, Slot.real I₂))
      ((P.filter (fun K => I₂ < K)).sort (· ≤ ·))
    slotsMultiset (pairSlots res.1.1) = slotsMultiset sim.1 ∧
    res.1.2 = sim.2 ∧
    res.2 ≤ 150 * (Nat.log 2 (2 * P.card + 4) + 5) ^ 2 := by
  set A := activeSet P
  have hmono : activeSet A = A := activeSet_idempotent P
  have hI₂P : I₂ ∈ P := activeSet_subset P hI₂A
  obtain ⟨ht2, ht1, ht2In, hett_r, hett_nid, hfo_v, hfo_k, hfo_ok, hpa_v, hpa_k, hpa_ok, hpa_ex,
    _, _⟩ := hb
  obtain ⟨htB_v, htB_sub, htC_v, htC_sub, htB_ok, htC_ok⟩ := htbl
  obtain ⟨foVal, hfo_eq, hfo_spec⟩ := hfo_ok I₂ hI₂A
  have hkey_ex : ∃ x : α, slotKey? s₁ = some x ∧ ∀ K : Interval α, Slot.avail s₁ K ↔
    x ≤ K.start := by
    cases s₁ with
    | orig u =>
      cases u with
      | top => simp [Slot.avail_orig] at hs₁_av
      | coe x => exact ⟨x, rfl, fun K => by simp [Slot.avail_orig]⟩
    | real I₁ => exact ⟨I₁.finish, rfl, fun K => by simp [Slot.avail_real]⟩
  obtain ⟨x, hx_eq, hx_av⟩ := hkey_ex
  have hqIn_spec := inactNextTree_query_spec hd x hI₂P
  rw [← ht2In] at hqIn_spec
  set L := Nat.log 2 (2 * P.card + 4) + 5
  have hL5 : 5 ≤ L := by omega
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL5]
  have hlogP : Nat.log 2 (P.card + 1) ≤ Nat.log 2 (2 * P.card + 4) :=
    Nat.log_mono_right (by omega)
  have hlogEtt : Nat.log 2 (b.ett.tour.nextId + 2) + 1 ≤ L := by
    have hcA : (activeSet P).card ≤ P.card := Finset.card_le_card (activeSet_subset P)
    have hlog := Nat.log_mono_right (b := 2) (show b.ett.tour.nextId + 2 ≤ 2 * P.card + 4 by omega)
    omega
  have hEtt_sq : (Nat.log 2 (b.ett.tour.nextId + 2) + 1) ^ 2 ≤ L ^ 2 :=
    Nat.pow_le_pow_left hlogEtt 2
  have hfo_c : (b.firstOff.findWithCost I₂).2 ≤ 2 * L := by
    have h1 := (AVLMap.findWithCost_spec I₂ hfo_v).2.2
    have h2 := hfo_v.cachedHeight_le_two_mul_log
    have h3 : (AVLMap.keys b.firstOff).card ≤ P.card := by
      rw [hfo_k]; exact Finset.card_le_card (activeSet_subset P)
    have h4 := Nat.log_mono_right (b := 2)
      (show (AVLMap.keys b.firstOff).card + 1 ≤ P.card + 1 by omega)
    omega
  have hqIn_c : (RangeTree2D.quadrantMinGeGt x I₂.finish b.t2Inact).2 ≤ L ^ 2 :=
    hqIn_spec.2.trans (Nat.pow_le_pow_left (by omega) 2)
  have htB_c : ∀ k, (tblB.findWithCost k).2 ≤ 2 * L := fun k => by
    have h1 := (AVLMap.findWithCost_spec k htB_v).2.2
    have h2 := htB_v.cachedHeight_le_two_mul_log
    have h3 : (AVLMap.keys tblB).card ≤ P.card :=
      (Finset.card_le_card htB_sub).trans (Finset.card_le_card (activeSet_subset P))
    have h4 := Nat.log_mono_right (b := 2)
      (show (AVLMap.keys tblB).card + 1 ≤ P.card + 1 by omega)
    omega
  have htC_c : ∀ k, (tblC.findWithCost k).2 ≤ 2 * L := fun k => by
    have h1 := (AVLMap.findWithCost_spec k htC_v).2.2
    have h2 := htC_v.cachedHeight_le_two_mul_log
    have h3 : (AVLMap.keys tblC).card ≤ P.card :=
      (Finset.card_le_card htC_sub).trans (Finset.card_le_card Finset.sdiff_subset)
    have h4 := Nat.log_mono_right (b := 2)
      (show (AVLMap.keys tblC).card + 1 ≤ P.card + 1 by omega)
    omega
  have hpa_c : ∀ k, (b.prevAct.findWithCost k).2 ≤ 2 * L := fun k => by
    have h1 := (AVLMap.findWithCost_spec k hpa_v).2.2
    have h2 := hpa_v.cachedHeight_le_two_mul_log
    have h3 : (AVLMap.keys b.prevAct).card ≤ P.card := Finset.card_le_card hpa_k
    have h4 := Nat.log_mono_right (b := 2)
      (show (AVLMap.keys b.prevAct).card + 1 ≤ P.card + 1 by omega)
    omega
  -- Reusable proof for the `Ka` branch
  have hbranchB : ∀ (Ka Xa : Interval α) (steps : ℕ),
      FirstOffSpec P I₂ (some (Ka, Xa, steps)) →
      (∀ K ∈ P, I₂ < K → K < Ka → K ∉ A → ¬ Slot.avail s₁ K) →
      let lk := tblB.findWithCost Xa
      let ans := lk.1.getD ((Slot.real Xa, Slot.real Ka), 0)
      let sim := slotSimList 2 (pairSlots (s₁, Slot.real I₂))
        ((P.filter (fun K => I₂ < K)).sort (· ≤ ·))
      slotsMultiset (pairSlots ans.1) = slotsMultiset sim.1 ∧
      steps + 1 + ans.2 = sim.2 ∧
      (b.firstOff.findWithCost I₂).2 +
        (RangeTree2D.quadrantMinGeGt x I₂.finish b.t2Inact).2 + 1 + lk.2 ≤ 150 * L ^ 2 := by
    intro Ka Xa steps hfoB hnoIn
    obtain ⟨hKaA, hI₂Ka, _, hXa_ch, hXaKa, hov, hall, hst⟩ := hfoB
    have hKaP : Ka ∈ P := activeSet_subset P hKaA
    have hXaA : Xa ∈ A := greedyChain_subset hI₂A Xa hXa_ch
    have hsucc : ∀ J ∈ A, Xa < J → Ka ≤ J := by
      intro J hJA hXltJ
      by_contra hlt
      have hJltKa : J < Ka := lt_of_not_ge hlt
      have hI₂leJ : I₂ ≤ J := le_trans (greedyChain_mem_le_self_two hXa_ch) (le_of_lt hXltJ)
      exact not_le_of_gt hXltJ (hall J hJA hI₂leJ hJltKa).2
    have hcutKa : ∀ cut, cutoff = some cut → cut < Ka := fun cut h =>
      lt_of_le_of_lt (hcut cut h) hI₂Ka
    obtain ⟨ans, hlk_eq, hans_ms, hans_cnt⟩ := htB_ok Xa hXaA Ka hKaA hXaKa hsucc hov hcutKa
    have hsplit := sort_filter_gt_split P hKaP hI₂Ka
    set Lpre := (P.filter (fun K => I₂ < K ∧ K < Ka)).sort (· ≤ ·)
    set Lpost := (P.filter (fun K => Ka < K)).sort (· ≤ ·)
    have hpre_sim : slotSimList 2 (pairSlots (s₁, Slot.real I₂)) Lpre =
        (pairSlots (s₁, Slot.real Xa), steps) := by
      rw [hst]
      apply formA_prefix_sim hI₂A hs₁_lt hdom (sort_pairwise_lt _)
      · intro K hK
        have hf := Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)
        exact ⟨hf.1, hf.2.1⟩
      · intro K hK hKA
        have hf := Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)
        exact (hall K hKA (le_of_lt hf.2.1) hf.2.2).1
      · intro K hK hKnA
        have hf := Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)
        exact hnoIn K hf.1 hf.2.1 hf.2.2 hKnA
      · exact hXa_ch
      · intro K hKch
        rw [Finset.mem_sort, Finset.mem_filter]
        constructor
        · rintro ⟨_, hI₂K, hKKa⟩
          exact ⟨hI₂K, (hall K (greedyChain_subset hI₂A K hKch) (le_of_lt hI₂K) hKKa).2⟩
        · rintro ⟨hI₂K, hKXa⟩
          exact ⟨activeSet_subset P (greedyChain_subset hI₂A K hKch), hI₂K,
            lt_of_le_of_lt hKXa hXaKa⟩
    have hs₁_av_Ka : Slot.avail s₁ Ka := by
      rw [hx_av]
      have hI₂s : I₂.start < Ka.start := (activeSet_order_equiv hI₂A hKaA).1.mp hI₂Ka
      exact le_trans ((hx_av I₂).mp hs₁_av) (le_of_lt hI₂s)
    have hXa_not_Ka : ¬ Slot.avail (Slot.real Xa) Ka := not_le_of_gt hov
    have hstep_Ka := slotStep_replace_first s₁ Xa Ka hs₁_av_Ka hXa_not_Ka
    have hsim_post :=
      slotSimList_multiset (slotsMultiset_pair_comm (Slot.real Ka) (Slot.real Xa)) Lpost
    dsimp only
    rw [hlk_eq, Option.getD_some, hsplit, slotSimList_append, hpre_sim]
    simp only [slotSimList_cons, hstep_Ka]
    refine ⟨hans_ms.trans hsim_post.2.symm, ?_, ?_⟩
    · rw [hans_cnt, hsim_post.1]; omega
    · have hB := htB_c Xa
      nlinarith only [hfo_c, hqIn_c, hB, hL5, hLsq]
  -- Reusable proof for the `Ki` branch
  have hbranchC : ∀ (Ki : Interval α),
      (RangeTree2D.quadrantMinGeGt x I₂.finish b.t2Inact).1 = some Ki →
      (∀ K ∈ A, I₂ ≤ K → K < Ki → K ∈ greedyChain A I₂) →
      let lkLa := b.prevAct.findWithCost Ki
      let Xi := lkLa.1.getD I₂
      let d2 := b.ett.depthWithCost I₂
      let dX := b.ett.depthWithCost Xi
      let lkC := tblC.findWithCost Ki
      let ans := lkC.1.getD ((Slot.real Xi, Slot.real Ki), 0)
      let sim := slotSimList 2 (pairSlots (s₁, Slot.real I₂))
        ((P.filter (fun K => I₂ < K)).sort (· ≤ ·))
      slotsMultiset (pairSlots ans.1) = slotsMultiset sim.1 ∧
      (d2.1.getD 0 - dX.1.getD 0) + 1 + ans.2 = sim.2 ∧
      (b.firstOff.findWithCost I₂).2 +
        (RangeTree2D.quadrantMinGeGt x I₂.finish b.t2Inact).2 + 1 +
        lkLa.2 + d2.2 + dX.2 + lkC.2 ≤ 150 * L ^ 2 := by
    intro Ki hqKi hall_on
    have hKi_mem : Ki ∈ (((P \ A).filter (fun K => I₂ < K)).sort (· ≤ ·)).filter
        (fun K => decide (x ≤ K.start)) :=
      List.mem_of_head? (hqIn_spec.1.symm.trans hqKi)
    obtain ⟨hKi_s, hKi_xd⟩ := List.mem_filter.mp hKi_mem
    obtain ⟨hKi_sd, hI₂Ki⟩ := Finset.mem_filter.mp ((Finset.mem_sort _).mp hKi_s)
    obtain ⟨hKiP, hKi_notA⟩ := Finset.mem_sdiff.mp hKi_sd
    have hs₁_av_Ki : Slot.avail s₁ Ki := (hx_av Ki).mpr (of_decide_eq_true hKi_xd)
    have hnoIn : ∀ K ∈ P, I₂ < K → K < Ki → K ∉ A → ¬ Slot.avail s₁ K := by
      intro K hKP hI₂K hKKi hKnA havK
      have hKf : K ∈ (((P \ A).filter (fun J => I₂ < J)).sort (· ≤ ·)).filter
          (fun J => decide (x ≤ J.start)) :=
        List.mem_filter.mpr ⟨(Finset.mem_sort _).mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hKP, hKnA⟩, hI₂K⟩), decide_eq_true ((hx_av K).mp havK)⟩
      have hpw_f := (Finset.pairwise_sort ((P \ A).filter (fun J => I₂ < J)) (· ≤ ·)).filter
        (fun J => decide (x ≤ J.start))
      cases hf : (((P \ A).filter (fun J => I₂ < J)).sort (· ≤ ·)).filter
          (fun J => decide (x ≤ J.start)) with
      | nil => rw [hf] at hKf; cases hKf
      | cons a tl =>
        have haKi : a = Ki := Option.some.inj
          (show some a = some Ki by
            rw [← List.head?_cons (a := a) (l := tl), ← hf, ← hqIn_spec.1, hqKi])
        subst haKi
        rw [hf] at hpw_f hKf
        rcases List.mem_cons.mp hKf with rfl | hKtl
        · exact lt_irrefl _ hKKi
        · exact not_le_of_gt hKKi ((List.pairwise_cons.mp hpw_f).1 K hKtl)
    obtain ⟨Xi, hXi_eq⟩ := hpa_ex Ki hKiP hKi_notA
    obtain ⟨hXiA, hXiKi, hXi_max⟩ := (hpa_ok Ki hKiP Xi).mp hXi_eq
    have hI₂leXi : I₂ ≤ Xi := hXi_max I₂ hI₂A hI₂Ki
    have hXi_ch : Xi ∈ greedyChain A I₂ := hall_on Xi hXiA hI₂leXi hXiKi
    obtain ⟨hd2_eq, hd2_c⟩ := b.ett.depthWithCost_spec hett_r hI₂A
    obtain ⟨hdX_eq, hdX_c⟩ := b.ett.depthWithCost_spec hett_r hXiA
    have hcutKi : ∀ cut, cutoff = some cut → cut < Ki := fun cut h =>
      lt_of_le_of_lt (hcut cut h) hI₂Ki
    obtain ⟨ans, hlkC_eq, hans_ms, hans_cnt⟩ := htC_ok Ki hKiP hKi_notA hcutKi Xi hXi_eq
    have hsplit := sort_filter_gt_split P hKiP hI₂Ki
    set Lpre := (P.filter (fun K => I₂ < K ∧ K < Ki)).sort (· ≤ ·)
    set Lpost := (P.filter (fun K => Ki < K)).sort (· ≤ ·)
    have hpre_sim : slotSimList 2 (pairSlots (s₁, Slot.real I₂)) Lpre =
        (pairSlots (s₁, Slot.real Xi), greedyDepth A I₂ - greedyDepth A Xi) := by
      apply formA_prefix_sim hI₂A hs₁_lt hdom (sort_pairwise_lt _)
      · intro K hK
        have hf := Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)
        exact ⟨hf.1, hf.2.1⟩
      · intro K hK hKA
        have hf := Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)
        exact hall_on K hKA (le_of_lt hf.2.1) hf.2.2
      · intro K hK hKnA
        have hf := Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)
        exact hnoIn K hf.1 hf.2.1 hf.2.2 hKnA
      · exact hXi_ch
      · intro K hKch
        rw [Finset.mem_sort, Finset.mem_filter]
        constructor
        · rintro ⟨_, hI₂K, hKKi⟩
          exact ⟨hI₂K, hXi_max K (greedyChain_subset hI₂A K hKch) hKKi⟩
        · rintro ⟨hI₂K, hKXi⟩
          exact ⟨activeSet_subset P (greedyChain_subset hI₂A K hKch), hI₂K,
            lt_of_le_of_lt hKXi hXiKi⟩
    have hXi_not_Ki : ¬ Slot.avail (Slot.real Xi) Ki := by
      obtain ⟨J₀, hJ₀A, hJ₀c⟩ := exists_active_containedIn hKiP
      have hJ₀ne : J₀ ≠ Ki := fun heq => hKi_notA (heq ▸ hJ₀A)
      have hJ₀lt : J₀ < Ki := by
        rcases eq_or_lt_of_le hJ₀c.2 with hfeq | hflt
        · exact absurd (hd.2.1 J₀ (activeSet_subset P hJ₀A) Ki hKiP hfeq) hJ₀ne
        · exact Or.inl hflt
      have hJ₀leXi : J₀ ≤ Xi := hXi_max J₀ hJ₀A hJ₀lt
      have hJ₀f : J₀.finish ≤ Xi.finish := Interval.finish_le_of_le hJ₀leXi
      exact not_le_of_gt (lt_of_le_of_lt hJ₀c.1 (lt_of_lt_of_le J₀.lt hJ₀f))
    have hstep_Ki := slotStep_replace_first s₁ Xi Ki hs₁_av_Ki hXi_not_Ki
    have hsim_post :=
      slotSimList_multiset (slotsMultiset_pair_comm (Slot.real Ki) (Slot.real Xi)) Lpost
    dsimp only
    rw [hXi_eq, Option.getD_some, hd2_eq, hdX_eq, hlkC_eq, Option.getD_some, Option.getD_some,
      Option.getD_some, hsplit, slotSimList_append, hpre_sim]
    simp only [slotSimList_cons, hstep_Ki]
    refine ⟨hans_ms.trans hsim_post.2.symm, ?_, ?_⟩
    · rw [hans_cnt, hsim_post.1]; dsimp only [A]; omega
    · have hpa := hpa_c Ki
      have hC := htC_c Ki
      have hd2' : (b.ett.depthWithCost I₂).2 ≤ 12 * L ^ 2 :=
        hd2_c.trans (Nat.mul_le_mul_left 12 hEtt_sq)
      have hdX' : (b.ett.depthWithCost Xi).2 ≤ 12 * L ^ 2 :=
        hdX_c.trans (Nat.mul_le_mul_left 12 hEtt_sq)
      nlinarith only [hfo_c, hqIn_c, hpa, hd2', hdX', hC, hL5, hLsq]
  -- Dispatch on `foVal` and `qIn.1`
  unfold evalFormAWithCost
  dsimp only
  rw [hfo_eq, hx_eq]
  simp only [Option.join_some]
  cases hfoV : foVal with
  | none =>
    rw [hfoV] at hfo_spec
    cases hq1 : (RangeTree2D.quadrantMinGeGt x I₂.finish b.t2Inact).1 with
    | none =>
      obtain ⟨hd2_eq, hd2_c⟩ := b.ett.depthWithCost_spec hett_r hI₂A
      obtain ⟨R, _, hex_eq, hRch, hRlc, hex_c⟩ := b.ett.exitWithCost_spec hett_r hI₂A
      dsimp only
      rw [hd2_eq, hex_eq, Option.getD_some, Option.getD_some]
      have hnoIn : ∀ K ∈ P, I₂ < K → K ∉ A → ¬ Slot.avail s₁ K := by
        intro K hKP hI₂K hKnA havK
        have hnil := List.head?_eq_none_iff.mp (hqIn_spec.1.symm.trans hq1)
        have hmem : K ∈ (((P \ A).filter (fun J => I₂ < J)).sort (· ≤ ·)).filter
            (fun J => decide (x ≤ J.start)) :=
          List.mem_filter.mpr ⟨(Finset.mem_sort _).mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hKP, hKnA⟩, hI₂K⟩), decide_eq_true ((hx_av K).mp havK)⟩
        rw [hnil] at hmem; cases hmem
      have hR_max : ∀ K ∈ greedyChain A I₂, K ≤ R := by
        intro K hKch
        by_contra hgt
        have hRltK : R < K := lt_of_not_ge hgt
        have hKchR := greedyChain_suffix_two hRch hKch (le_of_lt hRltK)
        rw [greedyChain_of_none hRlc, List.mem_singleton] at hKchR
        exact ne_of_lt hRltK hKchR.symm
      have hsim := formA_prefix_sim hI₂A hs₁_lt hdom (sort_pairwise_lt _)
        (fun K hK => Finset.mem_filter.mp ((Finset.mem_sort _).mp hK))
        (fun K hK hKA => hfo_spec K hKA
          (le_of_lt (Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)).2))
        (fun K hK hKnA => hnoIn K (Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)).1
          (Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)).2 hKnA)
        hRch
        (fun K hKch => by
          rw [Finset.mem_sort, Finset.mem_filter]
          exact ⟨fun h => ⟨h.2, hR_max K hKch⟩,
            fun h => ⟨activeSet_subset P (greedyChain_subset hI₂A K hKch), h.1⟩⟩)
      rw [hsim, greedyDepth_of_none hRlc]
      refine ⟨rfl, rfl, ?_⟩
      have hd2' : (b.ett.depthWithCost I₂).2 ≤ 12 * L ^ 2 :=
        hd2_c.trans (Nat.mul_le_mul_left 12 hEtt_sq)
      have hex' : (b.ett.exitWithCost I₂).2 ≤ 35 * L ^ 2 :=
        hex_c.trans (Nat.mul_le_mul_left 35 hEtt_sq)
      nlinarith only [hfo_c, hqIn_c, hd2', hex', hL5, hLsq]
    | some Ki =>
      exact hbranchC Ki hq1 fun K hKA hI₂K _ => hfo_spec K hKA hI₂K
  | some triple =>
    rcases triple with ⟨Ka, Xa, steps⟩
    rw [hfoV] at hfo_spec
    cases hq1 : (RangeTree2D.quadrantMinGeGt x I₂.finish b.t2Inact).1 with
    | none =>
      have hnoIn : ∀ K ∈ P, I₂ < K → K < Ka → K ∉ A → ¬ Slot.avail s₁ K := by
        intro K hKP hI₂K _ hKnA havK
        have hnil := List.head?_eq_none_iff.mp (hqIn_spec.1.symm.trans hq1)
        have hmem : K ∈ (((P \ A).filter (fun J => I₂ < J)).sort (· ≤ ·)).filter
            (fun J => decide (x ≤ J.start)) :=
          List.mem_filter.mpr ⟨(Finset.mem_sort _).mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hKP, hKnA⟩, hI₂K⟩), decide_eq_true ((hx_av K).mp havK)⟩
        rw [hnil] at hmem; cases hmem
      exact hbranchB Ka Xa steps hfo_spec hnoIn
    | some Ki =>
      dsimp only
      by_cases hlt : Ka < Ki
      · simp only [hlt, ↓reduceIte]
        have hnoIn : ∀ K ∈ P, I₂ < K → K < Ka → K ∉ A → ¬ Slot.avail s₁ K := by
          intro K hKP hI₂K hKKa hKnA havK
          have hKf : K ∈ (((P \ A).filter (fun J => I₂ < J)).sort (· ≤ ·)).filter
              (fun J => decide (x ≤ J.start)) :=
            List.mem_filter.mpr ⟨(Finset.mem_sort _).mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hKP, hKnA⟩, hI₂K⟩), decide_eq_true ((hx_av K).mp havK)⟩
          have hpw_f := (Finset.pairwise_sort ((P \ A).filter (fun J => I₂ < J)) (· ≤ ·)).filter
            (fun J => decide (x ≤ J.start))
          cases hf : (((P \ A).filter (fun J => I₂ < J)).sort (· ≤ ·)).filter
              (fun J => decide (x ≤ J.start)) with
          | nil => rw [hf] at hKf; cases hKf
          | cons a tl =>
            have haKi : a = Ki := Option.some.inj
              (show some a = some Ki by
                rw [← List.head?_cons (a := a) (l := tl), ← hf, ← hqIn_spec.1, hq1])
            subst haKi
            rw [hf] at hpw_f hKf
            rcases List.mem_cons.mp hKf with rfl | hKtl
            · exact lt_asymm hlt hKKa
            · exact not_le_of_gt (lt_trans hKKa hlt) ((List.pairwise_cons.mp hpw_f).1 K hKtl)
        exact hbranchB Ka Xa steps hfo_spec hnoIn
      · simp only [hlt, ↓reduceIte]
        have hKi_mem : Ki ∈ (((P \ A).filter (fun K => I₂ < K)).sort (· ≤ ·)).filter
            (fun K => decide (x ≤ K.start)) :=
          List.mem_of_head? (hqIn_spec.1.symm.trans hq1)
        have hKi_notA : Ki ∉ A :=
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp ((Finset.mem_sort _).mp
            (List.mem_filter.mp hKi_mem).1)).1).2
        have hKi_lt_Ka : Ki < Ka :=
          lt_of_le_of_ne (le_of_not_gt hlt) (fun heq => hKi_notA (heq ▸ hfo_spec.1))
        exact hbranchC Ki hq1 fun K hKA hI₂K hKKi =>
          (hfo_spec.2.2.2.2.2.2.1 K hKA hI₂K (lt_trans hKKi hKi_lt_Ka)).1

end FormAEval

end Papers.arxiv_2203_14310
