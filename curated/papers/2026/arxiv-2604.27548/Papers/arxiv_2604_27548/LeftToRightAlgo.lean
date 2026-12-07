module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Köppl, Gregory Kucherov, "Smallest
   suffixient set maintenance in near-real-time", arXiv:2604.27548,
   https://arxiv.org/abs/2604.27548. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27548.LeftToRightClients
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-!
# Online Near-Real-Time Left-to-Right SRE & SSS Maintenance (Theorem 13)

This module formalizes **Theorem 13** (`main.tex` lines 667–669) of arXiv:2604.27548 as a
compositional `Cslib.DataStructure.Module` maintaining the set of supermaximal right extensions
(SREs), the leftmost smallest suffixient set (SSS) via a growable bit vector (Brodnik et al.
1999), and the suffixient-set cardinality `χ(w)` under online left-to-right character appending.

## Main definitions

* `ltrMethods`, `ltrSuffixientModule`, `ltrSuffixientFullModule`: verified compositional module
  reducing left-to-right SRE and leftmost-SSS maintenance to `coloredPredSpec (List α) α`,
  `coloredPredSpec (List α) PUnit`, `dynamicLCASpec`, `bitVectorSpec`, and `regSpec`.
* `ltrStepBound`: exact worst-case per-letter cost bound
  `14 * T_CP (4 * (n + 2)) + 10 * T_CP1 (4 * (n + 2)) + 26 * T_LCA + 4 * T_BV + 2 * T_reg`.

## Main results

* `ltrSuffixient_chargeBound`, `ltrSuffixientFull_chargeBound`: exact worst-case primitive cost
  bounds.
* `theorem_left_to_right_bound`: compositional `Bound` for any primitive realization `R`.
* `theorem_left_to_right_isBigO_mortensen`: `O((log log n)^2)` worst-case time per letter for
  general integer alphabets (with `O(log log m)` 1-color predecessor for Operation (B)).
* `theorem_left_to_right_isBigO_giyoraKaplan`: `O(log log n)` worst-case time per letter when
  `σ = O(log^{1/4} n)`.
* `theorem_left_to_right_canonical_witness`: unconditional non-vacuous concrete realization via
  `canonicalImpl`.
-/

namespace Papers.arxiv_2604_27548

open Cslib.DataStructure

public section

universe u

section LeftToRightAlgorithm

variable {α : Type u} [DecidableEq α]

/-! ### Method implementations for Theorem 13 (`ltrMethods`) -/

private def isSomeEq (a? : Option (List α)) (ν : List α) : Bool :=
  decide (a? = some ν)

/-- Method implementations of `ltrSuffixientSpec` over `ltrLowerSpec` (Section 4.2.2, Lemma 10,
Lemma 11, Repaired Lemma 12, Operation (A), Operation (B), and leftmost-SSS bit-vector flips). -/
def ltrMethods (sent : α) : Methods (ltrSuffixientSpec α sent) (ltrLowerSpec α)
  | .append x =>
    .liftBind (.inr (.inr .get)) fun m =>
      match m.word with
      | [] =>
        weinerBothClient [sent] 0 m.startDist x none fun sd' =>
        .liftBind (.inr (.inr (.set {
          word := [x]
          newestLeafParent := []
          startDist := sd'
          sres := ∅
          srePos := fun _ => 0
        }))) fun _ => .pure .unit
      | _ :: _ =>
        let r := revSent m.word sent
        let ν := m.newestLeafParent
        .liftBind (.inl (.inl (.lowestColoredAnc r x))) fun a? =>
          match isSomeEq a? ν with
          | true =>
            weinerBothClient r m.word.length m.startDist x a? fun sd' =>
            .liftBind (.inr (.inr (.set {
              word := m.word ++ [x]
              newestLeafParent := Option.elim a? [] (fun a => x :: a)
              startDist := sd'
              sres := m.sres
              srePos := m.srePos
            }))) fun _ => .pure .unit
          | false =>
            testHasTwoClient ν fun hasTwo =>
              match hasTwo with
              | true =>
                let delACond := Option.elim a? false (fun a => decide ((a.reverse, x) ∈ m.sres))
                let delAPos := Option.elim a? 0 (fun a => m.srePos (a.reverse, x))
                let sres1 := Option.elim a? m.sres (fun a => m.sres.erase (a.reverse, x))
                maybeFlipBitLTR delACond delAPos (
                .liftBind (.inr (.inl (.flipBit m.word.length))) fun _ =>
                weinerBothClient r m.word.length m.startDist x a? fun sd' =>
                .liftBind (.inl (.inr (.addColor ν .unit))) fun _ =>
                .liftBind (.inr (.inr (.set {
                  word := m.word ++ [x]
                  newestLeafParent := Option.elim a? [] (fun a => x :: a)
                  startDist := sd'
                  sres := insert (ν.reverse, x) sres1
                  srePos := fun p => if p = (ν.reverse, x) then m.word.length else m.srePos p
                }))) fun _ => .pure .unit)
              | false =>
                let y := witnessSigmaWLink m.word ν (m.startDist ν) sent
                lookupWLinkTargetClient ν y fun tY =>
                let posY := m.startDist tY
                .liftBind (.inl (.inr (.lowestColoredAnc ν .unit))) fun μ? =>
                let delACond := Option.elim a? false (fun a => decide ((a.reverse, x) ∈ m.sres))
                let delAPos := Option.elim a? 0 (fun a => m.srePos (a.reverse, x))
                let delMCond := Option.elim μ? false (fun μ => decide ((μ.reverse, y) ∈ m.sres))
                let delMPos := Option.elim μ? 0 (fun μ => m.srePos (μ.reverse, y))
                let sres1 := Option.elim a? m.sres (fun a => m.sres.erase (a.reverse, x))
                let sres2 := Option.elim μ? sres1 (fun μ => sres1.erase (μ.reverse, y))
                maybeFlipBitLTR delACond delAPos (
                maybeFlipBitLTR delMCond delMPos (
                .liftBind (.inr (.inl (.flipBit posY))) fun _ =>
                .liftBind (.inr (.inl (.flipBit m.word.length))) fun _ =>
                weinerBothClient r m.word.length m.startDist x a? fun sd' =>
                .liftBind (.inl (.inr (.addColor ν .unit))) fun _ =>
                .liftBind (.inr (.inr (.set {
                  word := m.word ++ [x]
                  newestLeafParent := Option.elim a? [] (fun a => x :: a)
                  startDist := sd'
                  sres := insert (ν.reverse, x) (insert (ν.reverse, y) sres2)
                  srePos := fun p =>
                    if p = (ν.reverse, x) then m.word.length
                    else if p = (ν.reverse, y) then posY
                    else m.srePos p
                }))) fun _ => .pure .unit))
  | .isSRE u c =>
    .liftBind (.inr (.inr .get)) fun m => .pure ⟨decide ((u, c) ∈ m.sres)⟩
  | .hasLeftmostSSS i =>
    .liftBind (.inr (.inl (.getBit i))) fun b => .pure b
  | .queryChi =>
    .liftBind (.inr (.inl .countOnes)) fun n => .pure n

/-! ### Module correctness (`ltrRep_valid`, `ltrRep_step`, `ltrSuffixientModule`) -/

omit [DecidableEq α] in
private theorem not_isColored_nu_of_not_hasTwo {w ν : List α} {sent : α}
    {frD : FringeState (List α) PUnit.{u + 1}}
    (ht : IsSuffixTreeRTree (revSent w sent) frD.tree)
    (hcov : IsExplicitColorCover w sent {u | frD.exp u PUnit.unit = true})
    (hnot2 : ¬ HasTwoSigmaWLinks w sent ν) :
    ¬ RTree.IsColored frD.tree (fun v d => frD.exp v d = true) ν .unit := by
  rw [RTree.isColored_iff]
  rintro ⟨d, hνd, hd_exp⟩
  obtain ⟨hν_node, _, hνd_p⟩ := (ht.isAncestor_iff ν d).mp hνd
  exact hnot2 (hasTwoSigmaWLinks_of_ancestor
    ((isExplicitColorCover_iff.mp hcov).1 d hd_exp).2 hν_node hνd_p)

omit [DecidableEq α] in
private theorem weinerLowestWLinkAnc_singleton_eq_none {sent x : α} (hx : x ≠ sent) :
    weinerLowestWLinkAnc [sent] x = none := by
  cases h : weinerLowestWLinkAnc [sent] x with
  | none => rfl
  | some a =>
    exfalso
    have ha := weinerRep_lowest_of_some h
    have hx_mem : x ∈ [sent] :=
      (hasWLink_iff.mp (isLowestWLinkAncestor_iff.mp ha).2.2.1).2.subset List.mem_cons_self
    exact hx (List.mem_singleton.mp hx_mem)

private theorem clientHistory_eq {β : Type u}
    (s : (ltrLowerSpec α).State) (c : (ltrLowerSpec α).Client β) :
    ((ltrLowerSpec α).runClient s c).2.2 = (ltrLowerSpec α).clientHistory s c := rfl

private theorem ltr_runClient_get {β : Type u}
    (frW : FringeState (List α) α) (frD : FringeState (List α) PUnit.{u + 1})
    (bv : BitVecState.{u}) (m : LTRMeta α)
    (k : (ltrLowerSpec α).signature.B (.inr (.inr .get)) → (ltrLowerSpec α).Client β) :
    (ltrLowerSpec α).runClient ((frW, frD), bv, m) (.liftBind (.inr (.inr .get)) k) =
      let res := (ltrLowerSpec α).runClient ((frW, frD), bv, m) (k m)
      (res.1, res.2.1, .inr (.inr .get) :: res.2.2) := rfl

private theorem ltr_lowestAnc_eq {w : List α} {sent x : α} {frW : FringeState (List α) α}
    (hsent : sent ∉ w) (ht : IsSuffixTreeRTree (revSent w sent) frW.tree)
    (hexp : ∀ u c, frW.exp u c = true ↔ HasHardWLink (revSent w sent) u c) :
    RTree.lowestAncOpt frW.tree (revSent w sent)
      (RTree.eulerPred frW.tree frW.exp (revSent w sent) x)
      (RTree.eulerSucc frW.tree frW.exp (revSent w sent) x) =
      weinerLowestWLinkAnc (revSent w sent) x := by
  rw [exp_eq_decide_hardWLink hexp]
  exact weinerLowestWLinkAnc_eq_euler (hasUniqueSentinel_revSent hsent) ht

private theorem ltrRep_valid (sent : α) {w : List α}
    {e : (FringeState (List α) α × FringeState (List α) PUnit.{u + 1}) ×
      (BitVecState.{u} × LTRMeta α)}
    (o : LTROp α) (hr : ltrRep sent w e) (hv : ltrValid sent w o) :
    (ltrLowerSpec α).ValidHistory e
      ((ltrLowerSpec α).clientHistory e (ltrMethods sent o)) := by
  rcases e with ⟨⟨frW, frD⟩, bv, m⟩
  obtain ⟨ht, htD, hexp, hcov, _, hword, hpar_fn, _, _, _⟩ := ltrRep_iff.mp hr
  dsimp only at ht htD hexp hcov hword hpar_fn
  cases o with
  | append x =>
    obtain ⟨hsent, hx⟩ := hv
    have hw := hasUniqueSentinel_revSent hsent
    dsimp only [ltrMethods, StateTransitionSpec.clientHistory]
    rw [ltr_runClient_get]
    dsimp only
    rw [hword]
    cases hw_eq : w with
    | nil =>
      subst hw_eq
      have hrev_nil : revSent ([] : List α) sent = [sent] := by rw [revSent_eq]; rfl
      have hnone : weinerLowestWLinkAnc [sent] x = none := weinerLowestWLinkAnc_singleton_eq_none hx
      refine ⟨trivial, ?_⟩
      change (ltrLowerSpec α).ValidHistory ((frW, frD), bv, m) _
      rw [clientHistory_eq]
      have hval := weinerBothClient_valid (w := []) (sent := sent) (x := x) m.startDist
        (fun sd' => .liftBind (.inr (.inr (.set {
          word := [x], newestLeafParent := [], startDist := sd', sres := ∅,
          srePos := fun _ => 0 }))) fun _ => .pure PUnit.unit)
        frW frD bv m hsent ht htD hexp (by
          simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory,
            StateTransitionSpec.runClient])
      rw [hrev_nil, hnone, List.length_nil] at hval
      exact hval
    | cons c0 w' =>
      subst hw_eq
      simp only [StateTransitionSpec.runClient, fringeStep_lowestColoredAnc]
      dsimp only [isSomeEq]
      set w0 := c0 :: w'
      have hw0_ne : w0 ≠ [] := List.cons_ne_nil c0 w'
      have hpar := hpar_fn hw0_ne
      set ν := m.newestLeafParent
      have hν_node : IsSTNode (revSent w0 sent) ν := (isSTChild_iff.mp hpar).1
      have hν_mem : ν ∈ frW.tree.nodes := (ht.mem_nodes_iff ν).mpr hν_node
      have hr_mem : revSent w0 sent ∈ frW.tree.nodes :=
        (ht.mem_nodes_iff _).mpr (isSTNode_of_suffix hw.ne_nil (List.suffix_refl _))
      have hnot_col_r := not_isColored_word_hardWLink (x := x) hw ht hexp
      rw [ltr_lowestAnc_eq hsent ht hexp]
      refine ⟨trivial, ⟨ht.nodup, hr_mem, hnot_col_r⟩, ?_⟩
      simp only [regStep_get, fringeStep_lowestColoredAnc]
      cases hcaseA : decide (weinerLowestWLinkAnc (revSent w0 sent) x = some ν) with
      | true =>
        dsimp only
        rw [clientHistory_eq]
        exact weinerBothClient_valid m.startDist _ frW frD bv m hsent ht htD hexp (by
          simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory,
            StateTransitionSpec.runClient])
      | false =>
        dsimp only
        rw [clientHistory_eq]
        refine testHasTwoClient_valid ν _ frW frD bv m (htD ▸ ht.nodup) (htD ▸ hν_mem) ?_
        cases htwo : testHasTwoBool frD ν with
        | true =>
          dsimp only
          refine maybeFlipBitLTR_valid _ _ _ frW frD bv m ?_
          simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
            bitVecStep_flipBit]
          refine ⟨trivial, ?_⟩
          simp only [bitVecStep_flipBit]
          rw [clientHistory_eq]
          exact weinerBothClient_valid m.startDist _ frW frD _ m hsent ht htD hexp (by
            simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory,
              StateTransitionSpec.runClient])
        | false =>
          dsimp only
          have hnot2 : ¬ HasTwoSigmaWLinks w0 sent ν := fun h2 =>
            Bool.false_ne_true (htwo ▸ (testHasTwoBool_eq_true_iff (htD ▸ ht) hcov hν_node).mpr h2)
          have hnot_col_ν := not_isColored_nu_of_not_hasTwo (htD ▸ ht) hcov hnot2
          refine lookupWLinkTargetClient_valid ν _ _ frW frD bv m ht.nodup hν_mem ?_
          simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
            fringeStep_lowestColoredAnc]
          refine ⟨⟨htD ▸ ht.nodup, htD ▸ hν_mem, hnot_col_ν⟩, ?_⟩
          simp only [fringeStep_lowestColoredAnc]
          rw [clientHistory_eq]
          refine maybeFlipBitLTR_valid _ _ _ frW frD bv m
            (maybeFlipBitLTR_valid _ _ _ frW frD _ m ?_)
          simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
            bitVecStep_flipBit]
          refine ⟨trivial, trivial, ?_⟩
          simp only [bitVecStep_flipBit]
          rw [clientHistory_eq]
          exact weinerBothClient_valid m.startDist _ frW frD _ m hsent ht htD hexp (by
            simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory,
              StateTransitionSpec.runClient])
  | isSRE _ _ =>
    dsimp only [ltrMethods, StateTransitionSpec.clientHistory]
    rw [ltr_runClient_get]
    simp [StateTransitionSpec.ValidHistory, StateTransitionSpec.runClient]
  | hasLeftmostSSS _ =>
    simp only [ltrMethods, StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, bitVecStep_getBit]
    exact ⟨trivial, trivial⟩
  | queryChi =>
    simp only [ltrMethods, StateTransitionSpec.ValidHistory, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, bitVecStep_countOnes]
    exact ⟨trivial, trivial⟩

private theorem ltrRep_step (sent : α) {w : List α}
    {e : (FringeState (List α) α × FringeState (List α) PUnit.{u + 1}) ×
      (BitVecState.{u} × LTRMeta α)}
    (o : LTROp α) (hr : ltrRep sent w e) (hv : ltrValid sent w o) :
    (ltrLowerSpec α).clientResult e (ltrMethods sent o) = (ltrStep w o).2 ∧
    ltrRep sent (ltrStep w o).1 ((ltrLowerSpec α).clientState e (ltrMethods sent o)) := by
  rcases e with ⟨⟨frW, frD⟩, bv, m⟩
  obtain ⟨ht, htD, hexp, hcov, hbits, hword, hpar_fn, hsres, hsd, hsrePos⟩ :=
    ltrRep_iff.mp hr
  dsimp only at ht htD hexp hcov hbits hword hpar_fn hsres hsd hsrePos
  cases o with
  | append x =>
    obtain ⟨hsent, hx⟩ := hv
    have hw := hasUniqueSentinel_revSent hsent
    dsimp only [ltrMethods, StateTransitionSpec.clientResult, StateTransitionSpec.clientState]
    rw [ltr_runClient_get]
    simp only [ltrStep_append, ltrRep_iff]
    rw [hword]
    cases hw_eq : w with
    | nil =>
      subst hw_eq
      have hrev_nil : revSent ([] : List α) sent = [sent] := by rw [revSent_eq]; rfl
      have hnone : weinerLowestWLinkAnc [sent] x = none := weinerLowestWLinkAnc_singleton_eq_none hx
      have hspec := weinerBothNext_spec hsent hx ht htD hexp hsd
      dsimp only at hspec
      rw [hrev_nil, hnone, List.length_nil] at hspec
      rw [(weinerBothClient_run [sent] 0 m.startDist x none _ frW frD bv m).1,
        (weinerBothClient_run [sent] 0 m.startDist x none _ frW frD bv m).2]
      simp only [StateTransitionSpec.runClient, regStep_set]
      have hD_empty : {u : List α | frD.exp u PUnit.unit = true} = ∅ := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hu
        exact not_hasTwoSigmaWLinks_nil sent u ((isExplicitColorCover_iff.mp hcov).1 u hu).2
      refine ⟨rfl, hspec.1, hspec.2.1, hspec.2.2.2.1, ?_, ?_, rfl,
        fun _ => hspec.2.2.2.2.1, (sreFinset_singleton_eq_empty_ltr x).symm,
        hspec.2.2.2.2.2.1, fun p hp => (Finset.notMem_empty p
          (sreFinset_singleton_eq_empty_ltr x ▸ hp)).elim⟩
      · rw [hspec.2.2.1, hD_empty]; exact isExplicitColorCover_empty_singleton sent x
      · rw [hbits, List.nil_append, leftmostSSS_nil_eq_empty, leftmostSSS_singleton_eq_empty]
    | cons c0 w' =>
      subst hw_eq
      simp only [StateTransitionSpec.runClient, fringeStep_lowestColoredAnc]
      dsimp only [isSomeEq]
      set w0 := c0 :: w'
      have hw0_ne : w0 ≠ [] := List.cons_ne_nil c0 w'
      have hpar := hpar_fn hw0_ne
      set ν := m.newestLeafParent
      have hν_node : IsSTNode (revSent w0 sent) ν := (isSTChild_iff.mp hpar).1
      rw [ltr_lowestAnc_eq hsent ht hexp]
      set a? := weinerLowestWLinkAnc (revSent w0 sent) x
      have hspec := weinerBothNext_spec hsent hx ht htD hexp hsd
      cases hcaseA : decide (a? = some ν) with
      | true =>
        have hνx : HasSigmaWLink w0 sent ν x :=
          (weinerLowestWLinkAnc_eq_some_nu_iff hsent hx hpar).mp (of_decide_eq_true hcaseA)
        obtain ⟨hsres', hsss'⟩ := leftmostSSS_append_a hsent hx hpar hνx
        have hcov' := lem_explicitmark hsent hw0_ne hx hpar hcov
        simp only [hνx, not_true_eq_false, ↓reduceIte] at hcov'
        rw [(weinerBothClient_run (revSent w0 sent) w0.length m.startDist x a? _ frW frD bv m).1,
          (weinerBothClient_run (revSent w0 sent) w0.length m.startDist x a? _ frW frD bv m).2]
        simp only [StateTransitionSpec.runClient, regStep_set]
        refine ⟨rfl, hspec.1, hspec.2.1, hspec.2.2.2.1, hspec.2.2.1 ▸ hcov',
          by rw [hbits, hsss'], trivial, fun _ => hspec.2.2.2.2.1, by rw [hsres, hsres'],
          hspec.2.2.2.2.2.1, fun p hp => ?_⟩
        rw [hsres'] at hp
        have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp hp)).1).2
        rw [hsrePos p hp, leftmostEndPos?_append_eq (by simp) hinf]
      | false =>
        have hν_not_x : ¬ HasSigmaWLink w0 sent ν x := fun h =>
          of_decide_eq_false hcaseA ((weinerLowestWLinkAnc_eq_some_nu_iff hsent hx hpar).mpr h)
        have hcov' := lem_explicitmark hsent hw0_ne hx hpar hcov
        simp only [hν_not_x, not_false_eq_true, ↓reduceIte] at hcov'
        have hD_ins : ∀ expD : List α → PUnit.{u + 1} → Bool,
            {u | (if u = ν ∧ True then true else expD u PUnit.unit) = true} =
            insert ν {u | expD u PUnit.unit = true} := by
          intro expD; ext u
          by_cases hu : u = ν <;> simp [hu]
        rw [(testHasTwoClient_run ν _ frW frD bv m).1, (testHasTwoClient_run ν _ frW frD bv m).2]
        cases htwo : testHasTwoBool frD ν with
        | true =>
          have hν2 : HasTwoSigmaWLinks w0 sent ν :=
            (testHasTwoBool_eq_true_iff (htD ▸ ht) hcov hν_node).mp htwo
          obtain ⟨hsres', hmem_a, hnot_len, hsss'⟩ :=
            leftmostSSS_append_b_two hsent hw0_ne hx hpar hν_not_x hν2
          set delACond := a?.elim false (fun a => decide ((a.reverse, x) ∈ m.sres))
          set delAPos := a?.elim 0 (fun a => m.srePos (a.reverse, x))
          rw [(maybeFlipBitLTR_run delACond delAPos _ frW frD bv m).1,
            (maybeFlipBitLTR_run delACond delAPos _ frW frD bv m).2]
          simp only [StateTransitionSpec.runClient, bitVecStep_flipBit]
          rw [(weinerBothClient_run (revSent w0 sent) w0.length m.startDist x a? _ frW frD _ m).1,
            (weinerBothClient_run (revSent w0 sent) w0.length m.startDist x a? _ frW frD _ m).2]
          simp only [StateTransitionSpec.runClient, fringeStep_addColor, regStep_set]
          have hB1 : (flipBitsLTR delACond delAPos bv).bits =
              match weinerLowestWLinkAnc (revSent w0 sent) x with
              | none => leftmostSSS w0
              | some a => if (a.reverse, x) ∈ sreFinset w0 then
                  (leftmostSSS w0).erase ((leftmostEndPos? w0 (a.reverse ++ [x])).getD 0)
                else leftmostSSS w0 := by
            cases ha? : weinerLowestWLinkAnc (revSent w0 sent) x with
            | none =>
              have : delACond = false := by simp [delACond, a?, ha?]
              rw [this, flipBitsLTR_false, hbits]
            | some a =>
              by_cases hm : (a.reverse, x) ∈ sreFinset w0
              · have hmm : (a.reverse, x) ∈ m.sres := hsres.symm ▸ hm
                have hc : delACond = true := by simp [delACond, a?, ha?, hmm]
                have hp : delAPos = (leftmostEndPos? w0 (a.reverse ++ [x])).getD 0 := by
                  simp [delAPos, a?, ha?, hsrePos _ hm]
                rw [hc, flipBitsLTR_true, hp, hbits]
                simp only [hm, hmem_a a ha? hm, ↓reduceIte]
              · have hmm : (a.reverse, x) ∉ m.sres := fun h => hm (hsres ▸ h)
                have hc : delACond = false := by simp [delACond, a?, ha?, hmm]
                rw [hc, flipBitsLTR_false, hbits]
                simp only [hm, ↓reduceIte]
          have hsres_eq :
              insert (ν.reverse, x) (a?.elim m.sres (fun a => m.sres.erase (a.reverse, x))) =
              sreFinset (w0 ++ [x]) := by
            rw [hsres', hsres]
            dsimp only [a?]
            cases weinerLowestWLinkAnc (revSent w0 sent) x <;> rfl
          refine ⟨rfl, hspec.1, hspec.2.1, hspec.2.2.2.1,
            by rw [hD_ins, hspec.2.2.1]; exact hcov', ?_, trivial, fun _ => hspec.2.2.2.2.1,
            hsres_eq, hspec.2.2.2.2.2.1, fun p hp => ?_⟩
          · rw [hB1, hsss']
            split_ifs with h
            · refine absurd ?_ hnot_len
              cases ha? : weinerLowestWLinkAnc (revSent w0 sent) x with
              | none => simpa [ha?] using h
              | some a =>
                by_cases hm : (a.reverse, x) ∈ sreFinset w0 <;> simpa [ha?, hm] using h
            · congr 1
          · rw [hsres'] at hp
            by_cases hpx : p = (ν.reverse, x)
            · subst hpx
              simp only [↓reduceIte, leftmostEndPos?_append_new_x hsent hx hpar hν_not_x,
                Option.getD_some]
            · simp only [hpx, ↓reduceIte]
              have hp_w : p ∈ sreFinset w0 := by
                have hp1 := (Finset.mem_insert.mp hp).resolve_left hpx
                cases ha? : weinerLowestWLinkAnc (revSent w0 sent) x with
                | none => simpa [ha?] using hp1
                | some a => exact Finset.mem_of_mem_erase (by simpa [ha?] using hp1)
              have hinf := (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp hp_w)).1).2
              rw [hsrePos p hp_w, leftmostEndPos?_append_eq (by simp) hinf]
        | false =>
          have hnot2 : ¬ HasTwoSigmaWLinks w0 sent ν := fun h2 =>
            Bool.false_ne_true (htwo ▸ (testHasTwoBool_eq_true_iff (htD ▸ ht) hcov hν_node).mpr h2)
          set y := witnessSigmaWLink w0 ν (m.startDist ν) sent
          have hy_uniq : HasUniqueSigmaWLink w0 sent ν y := by
            dsimp only [y]
            rw [hsd ν hν_node]
            exact witnessSigmaWLink_unique hsent hw0_ne hpar hnot2
          have hy_wl : HasWLink (revSent w0 sent) ν y :=
            (hasSigmaWLink_iff.mp (hasUniqueSigmaWLink_iff.mp hy_uniq).1).2
          have hy_inf_w : (ν.reverse ++ [y]) <:+: w0 := by
            have hinf_r := (hasWLink_iff.mp hy_wl).2
            have hny_sent : sent ∉ (y :: ν) := by
              simp only [List.mem_cons, not_or]
              refine ⟨(hasSigmaWLink_iff.mp (hasUniqueSigmaWLink_iff.mp hy_uniq).1).1.symm,
                fun hm => ?_⟩
              obtain ⟨q, hq⟩ := (isSTChild_iff.mp hpar).2.2.1
              have hq_ne : q ≠ [] :=
                fun heq => (isSTChild_iff.mp hpar).2.2.2.1 (by simpa [heq] using hq)
              have hdl := congrArg List.dropLast hq
              rw [List.dropLast_append_of_ne_nil hq_ne] at hdl
              exact (hasUniqueSentinel_iff.mp hw).2 (hdl ▸ List.mem_append_left _ hm)
            obtain ⟨l, r', hlr⟩ := hinf_r
            cases r' with
            | nil =>
              exfalso; rw [List.append_nil] at hlr
              have hgl := congrArg List.getLast? hlr
              rw [List.getLast?_append_of_ne_nil l (List.cons_ne_nil y ν),
                (hasUniqueSentinel_iff.mp hw).1] at hgl
              exact hny_sent (List.mem_of_getLast? hgl)
            | cons b r'' =>
              have hdl := congrArg List.dropLast hlr
              rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b r''), revSent_eq,
                List.dropLast_concat] at hdl
              have h := List.reverse_infix.mpr ⟨l, (b :: r'').dropLast, hdl⟩
              simpa using h
          set tY := lookupWLinkTargetVal frW ν y
          have htY : IsWLinkTarget (revSent w0 sent) ν y tY :=
            lookupWLinkTargetVal_spec hw ht hexp hy_wl
          have htY_node : IsSTNode (revSent w0 sent) tY :=
            (isClosestDescendant_iff.mp (isWLinkTarget_iff.mp htY).2).1
          have hposY_eq : m.startDist tY = (leftmostEndPos? w0 (ν.reverse ++ [y])).getD 0 := by
            have hlt := leftmostEndPos?_eq_rightmostStartDist_target hsent hy_inf_w
              (by simpa using htY)
            rw [hsd tY htY_node, hlt, Option.getD_some]
          rw [(lookupWLinkTargetClient_run ν y _ frW frD bv m).1,
            (lookupWLinkTargetClient_run ν y _ frW frD bv m).2]
          simp only [StateTransitionSpec.runClient, fringeStep_lowestColoredAnc]
          set μ? := RTree.lowestAncOpt frD.tree ν
            (RTree.eulerPred frD.tree frD.exp ν .unit) (RTree.eulerSucc frD.tree frD.exp ν .unit)
          have hμ? : ∀ μ, (∃ ch y', IsOpBTarget w0 sent ν μ ch y') ↔ μ? = some μ :=
            fun μ => opB_eq_euler_lca_punit hsent hw0_ne (htD ▸ ht) hpar hcov hnot2
          obtain ⟨hsres', hmem_a, hmem_μ, hnot_posY, hnot_len, hsss'⟩ :=
            leftmostSSS_append_b_one hsent hw0_ne hx hpar hν_not_x hy_uniq hμ?
          set delACond := a?.elim false (fun a => decide ((a.reverse, x) ∈ m.sres))
          set delAPos := a?.elim 0 (fun a => m.srePos (a.reverse, x))
          set delMCond := μ?.elim false (fun μ => decide ((μ.reverse, y) ∈ m.sres))
          set delMPos := μ?.elim 0 (fun μ => m.srePos (μ.reverse, y))
          rw [(maybeFlipBitLTR_run delACond delAPos _ frW frD bv m).1,
            (maybeFlipBitLTR_run delACond delAPos _ frW frD bv m).2]
          rw [(maybeFlipBitLTR_run delMCond delMPos _ frW frD _ m).1,
            (maybeFlipBitLTR_run delMCond delMPos _ frW frD _ m).2]
          simp only [StateTransitionSpec.runClient, bitVecStep_flipBit]
          rw [(weinerBothClient_run (revSent w0 sent) w0.length m.startDist x a? _ frW frD _ m).1,
            (weinerBothClient_run (revSent w0 sent) w0.length m.startDist x a? _ frW frD _ m).2]
          simp only [StateTransitionSpec.runClient, fringeStep_addColor, regStep_set]
          have hB1 : (flipBitsLTR delACond delAPos bv).bits =
              (weinerLowestWLinkAnc (revSent w0 sent) x).elim (leftmostSSS w0) (fun a =>
                if (a.reverse, x) ∈ sreFinset w0 then
                  (leftmostSSS w0).erase ((leftmostEndPos? w0 (a.reverse ++ [x])).getD 0)
                else leftmostSSS w0) := by
            cases ha? : weinerLowestWLinkAnc (revSent w0 sent) x with
            | none =>
              have : delACond = false := by simp [delACond, a?, ha?]
              rw [this, flipBitsLTR_false, hbits, Option.elim_none]
            | some a =>
              rw [Option.elim_some]
              by_cases hm : (a.reverse, x) ∈ sreFinset w0
              · have hmm : (a.reverse, x) ∈ m.sres := hsres.symm ▸ hm
                have hc : delACond = true := by simp [delACond, a?, ha?, hmm]
                have hp : delAPos = (leftmostEndPos? w0 (a.reverse ++ [x])).getD 0 := by
                  simp [delAPos, a?, ha?, hsrePos _ hm]
                rw [hc, flipBitsLTR_true, hp, hbits]
                simp only [hm, hmem_a a ha? hm, ↓reduceIte]
              · have hmm : (a.reverse, x) ∉ m.sres := fun h => hm (hsres ▸ h)
                have hc : delACond = false := by simp [delACond, a?, ha?, hmm]
                rw [hc, flipBitsLTR_false, hbits]
                simp only [hm, ↓reduceIte]
          have hB2 : (flipBitsLTR delMCond delMPos (flipBitsLTR delACond delAPos bv)).bits =
              let B₁ := (weinerLowestWLinkAnc (revSent w0 sent) x).elim (leftmostSSS w0) (fun a =>
                if (a.reverse, x) ∈ sreFinset w0 then
                  (leftmostSSS w0).erase ((leftmostEndPos? w0 (a.reverse ++ [x])).getD 0)
                else leftmostSSS w0)
              μ?.elim B₁ (fun μ =>
                if (μ.reverse, y) ∈ sreFinset w0 then
                  B₁.erase ((leftmostEndPos? w0 (μ.reverse ++ [y])).getD 0)
                else B₁) := by
            cases hμeq : μ? with
            | none =>
              have : delMCond = false := by simp [delMCond, hμeq]
              rw [this, flipBitsLTR_false, hB1, Option.elim_none]
            | some μ =>
              dsimp only; rw [Option.elim_some]
              by_cases hm : (μ.reverse, y) ∈ sreFinset w0
              · have hmm : (μ.reverse, y) ∈ m.sres := hsres.symm ▸ hm
                have hc : delMCond = true := by simp [delMCond, hμeq, hmm]
                have hp : delMPos = (leftmostEndPos? w0 (μ.reverse ++ [y])).getD 0 := by
                  simp [delMPos, hμeq, hsrePos _ hm]
                rw [hc, flipBitsLTR_true, hp, hB1]
                simp only [hm, hmem_μ μ hμeq hm, ↓reduceIte]
              · have hmm : (μ.reverse, y) ∉ m.sres := fun h => hm (hsres ▸ h)
                have hc : delMCond = false := by simp [delMCond, hμeq, hmm]
                rw [hc, flipBitsLTR_false, hB1]
                simp only [hm, ↓reduceIte]
          refine ⟨rfl, hspec.1, hspec.2.1, hspec.2.2.2.1,
            by rw [hD_ins, hspec.2.2.1]; exact hcov', ?_, trivial, fun _ => hspec.2.2.2.2.1,
            by rw [hsres, hsres'], hspec.2.2.2.2.2.1, fun p hp => ?_⟩
          · rw [hB2, hposY_eq]
            dsimp only
            have hflip_notMem : ∀ (S : Finset ℕ) (k : ℕ), k ∉ S →
                (if k ∈ S then S.erase k else insert k S) = insert k S := fun S k hk => by
              simp [hk]
            rw [hflip_notMem _ _ hnot_posY, hflip_notMem _ _ hnot_len, hsss']
          · rw [hsres'] at hp
            by_cases hpx : p = (ν.reverse, x)
            · subst hpx
              simp only [↓reduceIte, leftmostEndPos?_append_new_x hsent hx hpar hν_not_x,
                Option.getD_some]
            · by_cases hpy : p = (ν.reverse, y)
              · subst hpy
                split_ifs with h1
                · rw [hposY_eq, leftmostEndPos?_append_eq (by simp) hy_inf_w]
                · exact absurd rfl h1
              · simp only [hpx, hpy, ↓reduceIte]
                have hp_w : p ∈ sreFinset w0 := by
                  have hp2 := (Finset.mem_insert.mp
                    ((Finset.mem_insert.mp hp).resolve_left hpx)).resolve_left hpy
                  have hp1 : p ∈ (weinerLowestWLinkAnc (revSent w0 sent) x).elim (sreFinset w0)
                      (fun a => (sreFinset w0).erase (a.reverse, x)) := by
                    cases hμeq : μ? with
                    | none => simpa [hμeq] using hp2
                    | some μ => exact Finset.mem_of_mem_erase (by simpa [hμeq] using hp2)
                  cases ha? : weinerLowestWLinkAnc (revSent w0 sent) x with
                  | none => simpa [ha?] using hp1
                  | some a => exact Finset.mem_of_mem_erase (by simpa [ha?] using hp1)
                have hinf :=
                  (isRightExtension_iff.mp (isSRE_iff.mp (mem_sreFinset_iff.mp hp_w)).1).2
                rw [hsrePos p hp_w, leftmostEndPos?_append_eq (by simp) hinf]
  | isSRE u c =>
    dsimp only [ltrMethods, StateTransitionSpec.clientResult, StateTransitionSpec.clientState]
    rw [ltr_runClient_get]
    simp only [StateTransitionSpec.runClient, ltrStep_isSRE, ltrRep_iff]
    exact ⟨by rw [hsres], ht, htD, hexp, hcov, hbits, hword, hpar_fn, hsres, hsd, hsrePos⟩
  | hasLeftmostSSS i =>
    simp only [ltrMethods, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.runClient, bitVecStep_getBit, ltrStep_hasLeftmostSSS, ltrRep_iff]
    exact ⟨by rw [hbits], ht, htD, hexp, hcov, hbits, hword, hpar_fn, hsres, hsd, hsrePos⟩
  | queryChi =>
    simp only [ltrMethods, StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.runClient, bitVecStep_countOnes, ltrStep_queryChi, ltrRep_iff]
    exact ⟨by rw [hbits, card_leftmostSSS], ht, htD, hexp, hcov, hbits, hword, hpar_fn, hsres, hsd,
      hsrePos⟩

/-- Verified compositional module implementing left-to-right SRE and leftmost-SSS maintenance
over `ltrLowerSpec` (**Theorem 13**, Section 4.2.2). -/
noncomputable def ltrSuffixientModule (sent : α) :
    Module (ltrSuffixientSpec α sent) (ltrLowerSpec α) :=
  Module.ofFn (ltrMethods sent) (ltrRep sent) (ltrRep_valid sent) (ltrRep_step sent)

/-! ### Exact worst-case per-step primitive cost bound (`ltrStepBound`) -/

/-- Exact worst-case per-step primitive cost bound for online left-to-right SRE and leftmost-SSS
maintenance (**Theorem 13**): at string length `n`, at most `14` `Σ`-colored predecessor calls and
`10` `1`-colored predecessor calls on Euler tours of length `≤ 4 * (n + 2)`, `26` dynamic LCA
calls, `4` bit-vector calls, and `2` register accesses. -/
def ltrStepBound (T_CP T_CP1 : ℕ → ℕ) (T_LCA T_BV T_reg : ℕ) (n : ℕ) : ℕ :=
  14 * T_CP (4 * (n + 2)) + 10 * T_CP1 (4 * (n + 2)) + 26 * T_LCA + 4 * T_BV + 2 * T_reg

/-- Exact `Module.ChargeBound` for `ltrSuffixientModule`. -/
theorem ltrSuffixient_chargeBound (sent : α) {T_CP T_CP1 : ℕ → ℕ} (hmono : Monotone T_CP)
    (hmono1 : Monotone T_CP1) (T_LCA T_BV T_reg : ℕ) :
    (ltrSuffixientModule sent).ChargeBound
      (ltrLowerCharge T_CP T_CP1 T_LCA T_BV T_reg)
      (fun w _ => ltrStepBound T_CP T_CP1 T_LCA T_BV T_reg w.length) := by
  apply Module.ChargeBound.ofFn
  intro w e o hr hv
  rcases e with ⟨⟨frW, frD⟩, bv, m⟩
  dsimp only [ltrSuffixientModule, Module.ofFn] at hr
  obtain ⟨ht, htD, hexp, _, _, hword, _, _, hsd, _⟩ := ltrRep_iff.mp hr
  dsimp only at ht htD hexp hword hsd
  cases o with
  | append x =>
    obtain ⟨hsent, hx⟩ := hv
    have hw := hasUniqueSentinel_revSent hsent
    have hlen_r : (revSent w sent).length = w.length + 1 := by
      rw [revSent_eq, List.length_append, List.length_reverse, List.length_singleton]
    have hlen_et : frW.tree.eulerTour.length ≤ 4 * (w.length + 1) := by
      simpa [hlen_r] using ht.eulerTour_length_le hw
    have hCP0 := hmono (show frW.tree.eulerTour.length ≤ 4 * (w.length + 2) by omega)
    have hCP10 := hmono1 (show frW.tree.eulerTour.length ≤ 4 * (w.length + 2) by omega)
    dsimp only [ltrSuffixientModule, Module.ofFn, ltrMethods, StateTransitionSpec.clientHistory]
    rw [ltr_runClient_get]
    simp only [StateTransitionSpec.totalCost, regStep_get, ltrStepBound]
    rw [ltrLowerCharge_inr_inr]
    simp only [regCharge_get]
    rw [hword]
    cases hw_eq : w with
    | nil =>
      subst hw_eq
      have hrev_nil : revSent ([] : List α) sent = [sent] := by rw [revSent_eq]; rfl
      have hnone : weinerLowestWLinkAnc [sent] x = none := weinerLowestWLinkAnc_singleton_eq_none hx
      rw [clientHistory_eq]
      have hwb := weinerBothClient_cost_le (w := []) (sent := sent) (x := x) hmono hmono1
        T_LCA T_BV T_reg m.startDist
        (fun sd' => .liftBind (.inr (.inr (.set {
          word := [x], newestLeafParent := [], startDist := sd', sres := ∅,
          srePos := fun _ => 0 }))) fun _ => .pure PUnit.unit)
        frW frD bv m hsent ht htD hexp
      simp only [hrev_nil, hnone, List.length_nil] at hwb ⊢
      refine Nat.le_trans (Nat.add_le_add_left hwb _) ?_
      simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
        StateTransitionSpec.totalCost, regStep_set]
      rw [ltrLowerCharge_inr_inr]
      simp only [regCharge_set]
      omega
    | cons c0 w' =>
      subst hw_eq
      simp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost,
        fringeStep_lowestColoredAnc]
      rw [ltrLowerCharge_inl_inl]
      simp only [fringeCharge_lowestColoredAnc]
      dsimp only [isSomeEq]
      set w0 := c0 :: w'
      rw [ltr_lowestAnc_eq hsent ht hexp]
      set a? := weinerLowestWLinkAnc (revSent w0 sent) x
      set ν := m.newestLeafParent
      have hspec := weinerBothNext_spec hsent hx ht htD hexp hsd
      have hCP1_next := hmono1 hspec.2.2.2.2.2.2
      cases decide (a? = some ν) with
      | true =>
        dsimp only
        rw [clientHistory_eq]
        refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left
          (weinerBothClient_cost_le (w := w0) (sent := sent) (x := x) hmono hmono1
            T_LCA T_BV T_reg m.startDist _ frW frD bv m hsent ht htD hexp) _) _) ?_
        simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          StateTransitionSpec.totalCost, regStep_set]
        rw [ltrLowerCharge_inr_inr]
        simp only [regCharge_set]
        omega
      | false =>
        dsimp only
        rw [clientHistory_eq]
        refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left
          (testHasTwoClient_cost_le T_CP T_CP1 T_LCA T_BV T_reg ν _ frW frD bv m) _) _) ?_
        rw [htD]
        cases testHasTwoBool frD ν with
        | true =>
          dsimp only
          refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
            (maybeFlipBitLTR_cost_le T_CP T_CP1 T_LCA T_BV T_reg _ _ _ frW frD bv m) _) _) _) ?_
          simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
            StateTransitionSpec.totalCost, bitVecStep_flipBit, a?]
          rw [ltrLowerCharge_inr_inl]
          simp only [bitVecCharge_flipBit]
          rw [clientHistory_eq]
          refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
            (Nat.add_le_add_left (Nat.add_le_add_left
              (weinerBothClient_cost_le (w := w0) (sent := sent) (x := x) hmono hmono1
                T_LCA T_BV T_reg m.startDist _ frW frD _ m hsent ht htD hexp) _) _) _) _) _) ?_
          simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
            StateTransitionSpec.totalCost, fringeStep_addColor, regStep_set]
          rw [ltrLowerCharge_inl_inr, ltrLowerCharge_inr_inr]
          simp only [fringeCharge_addColor, regCharge_set]
          omega
        | false =>
          dsimp only
          refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
            (lookupWLinkTargetClient_cost_le T_CP T_CP1 T_LCA T_BV T_reg ν _ _
              frW frD bv m) _) _) _) ?_
          simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
            StateTransitionSpec.totalCost, fringeStep_lowestColoredAnc]
          rw [ltrLowerCharge_inl_inr]
          simp only [fringeCharge_lowestColoredAnc]
          rw [htD, clientHistory_eq]
          refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
            (Nat.add_le_add_left (Nat.add_le_add_left
              (maybeFlipBitLTR_cost_le T_CP T_CP1 T_LCA T_BV T_reg _ _ _
                frW frD bv m) _) _) _) _) _) ?_
          refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
              (maybeFlipBitLTR_cost_le T_CP T_CP1 T_LCA T_BV T_reg _ _ _
                frW frD _ m) _) _) _) _) _) _) ?_
          simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
            StateTransitionSpec.totalCost, bitVecStep_flipBit, a?]
          rw [ltrLowerCharge_inr_inl, ltrLowerCharge_inr_inl]
          simp only [bitVecCharge_flipBit]
          rw [clientHistory_eq]
          refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
            (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
              (Nat.add_le_add_left (Nat.add_le_add_left
                (weinerBothClient_cost_le (w := w0) (sent := sent) (x := x) hmono hmono1
                  T_LCA T_BV T_reg m.startDist _ frW frD _ m hsent ht htD hexp)
                _) _) _) _) _) _) _) _) _) ?_
          simp only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
            StateTransitionSpec.totalCost, fringeStep_addColor, regStep_set]
          rw [ltrLowerCharge_inl_inr, ltrLowerCharge_inr_inr]
          simp only [fringeCharge_addColor, regCharge_set]
          omega
  | isSRE _ _ =>
    dsimp only [ltrSuffixientModule, Module.ofFn, ltrMethods, StateTransitionSpec.clientHistory]
    rw [ltr_runClient_get]
    simp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost, regStep_get,
      ltrStepBound]
    rw [ltrLowerCharge_inr_inr]
    simp only [regCharge_get]
    omega
  | hasLeftmostSSS _ =>
    simp only [ltrSuffixientModule, Module.ofFn, ltrMethods, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, StateTransitionSpec.totalCost, bitVecStep_getBit,
      ltrStepBound]
    rw [ltrLowerCharge_inr_inl]
    simp only [bitVecCharge_getBit]
    omega
  | queryChi =>
    simp only [ltrSuffixientModule, Module.ofFn, ltrMethods, StateTransitionSpec.clientHistory,
      StateTransitionSpec.runClient, StateTransitionSpec.totalCost, bitVecStep_countOnes,
      ltrStepBound]
    rw [ltrLowerCharge_inr_inl]
    simp only [bitVecCharge_countOnes]
    omega

/-! ### Composed end-to-end Theorem 13 and asymptotic bounds -/

end LeftToRightAlgorithm

/-- Primitive backend specification for **Theorem 13**:
`((coloredPredSpec (List α) α × dynamicLCASpec (List α)) ×
  (coloredPredSpec (List α) PUnit × dynamicLCASpec (List α))) ×
  (bitVectorSpec × regSpec (LTRMeta α))`. -/
noncomputable abbrev ltrPrimitiveSpec (α : Type u) [DecidableEq α] :
    StateTransitionSpec.{u, u, u} :=
  product
    (product
      (product (coloredPredSpec (List α) α) (dynamicLCASpec (List α)))
      (product (coloredPredSpec (List α) PUnit.{u + 1}) (dynamicLCASpec (List α))))
    (product bitVectorSpec.{u} (regSpec (LTRMeta α)))

section LeftToRightFinal

variable {α : Type u} [DecidableEq α]

/-- Composed end-to-end verified module for **Theorem 13**, reducing online left-to-right SRE and
leftmost-SSS maintenance directly to colored predecessor (`Σ` colors + `1` color), dynamic LCA,
growable bit vector, and metadata register. -/
noncomputable def ltrSuffixientFullModule (sent : α) :
    Module (ltrSuffixientSpec α sent) (ltrPrimitiveSpec α) :=
  (ltrSuffixientModule sent).comp
    (moduleProd
      (moduleProd (fringeColoredAncestorModule (V := List α) (C := α))
        (fringeColoredAncestorModule (V := List α) (C := PUnit.{u + 1})))
      (Module.id (product bitVectorSpec.{u} (regSpec (LTRMeta α)))))

/-- Primitive charge on `ltrPrimitiveSpec`. -/
noncomputable def ltrPrimitiveCharge (T_CP T_CP1 : ℕ → ℕ) (T_LCA T_BV T_reg : ℕ) :
    (ltrPrimitiveSpec α).State → (ltrPrimitiveSpec α).Op → ℕ :=
  prodCharge
    (prodCharge
      (prodCharge (coloredPredCharge T_CP) (dynamicLCACharge T_LCA))
      (prodCharge (coloredPredCharge T_CP1) (dynamicLCACharge T_LCA)))
    (prodCharge (bitVecCharge T_BV) (regCharge T_reg))

/-- Composed end-to-end `Module.ChargeBound` for **Theorem 13**. -/
theorem ltrSuffixientFull_chargeBound (sent : α) {T_CP T_CP1 : ℕ → ℕ}
    (hmono : Monotone T_CP) (hmono1 : Monotone T_CP1) (T_LCA T_BV T_reg : ℕ) :
    (ltrSuffixientFullModule sent).ChargeBound
      (ltrPrimitiveCharge T_CP T_CP1 T_LCA T_BV T_reg)
      (fun w _ => ltrStepBound T_CP T_CP1 T_LCA T_BV T_reg w.length) :=
  Module.ChargeBound.comp (ltrSuffixient_chargeBound sent hmono hmono1 T_LCA T_BV T_reg)
    (chargeBound_prod
      (chargeBound_prod (fringeColoredAncestor_chargeBound hmono T_LCA)
        (fringeColoredAncestor_chargeBound hmono1 T_LCA))
      (chargeBound_id (product bitVectorSpec.{u} (regSpec (LTRMeta α)))
        (prodCharge (bitVecCharge T_BV) (regCharge T_reg))))

/-- **Theorem 13** (`main.tex` lines 667–669, compositional realization): given any realization `R`
of `ltrPrimitiveSpec` with monotone `Σ`-color predecessor bound `T_CP`, monotone `1`-color
predecessor bound `T_CP1`, and constant dynamic LCA, bit-vector, and register bounds `T_LCA`,
`T_BV`, `T_reg`, `(ltrSuffixientFullModule sent).realize R` maintains the SRE set, leftmost SSS,
and `χ(w)` online from left to right in worst-case cost
`≤ 14 * T_CP (4 * (w.length + 2)) + 10 * T_CP1 (4 * (w.length + 2)) + 26 * T_LCA + 4 * T_BV +
2 * T_reg` per operation. -/
theorem theorem_left_to_right_bound (sent : α) {T_CP T_CP1 : ℕ → ℕ}
    (hmono : Monotone T_CP) (hmono1 : Monotone T_CP1) (T_LCA T_BV T_reg : ℕ)
    {C τ : Type u} {exec : Execution (ltrPrimitiveSpec α) C τ}
    (R : StateTransitionImpl (ltrPrimitiveSpec α) exec) {weight : τ → ℕ}
    (hB : Bound R weight (ltrPrimitiveCharge T_CP T_CP1 T_LCA T_BV T_reg)) :
    Bound ((ltrSuffixientFullModule sent).realize R) (total weight)
      (fun w _ => ltrStepBound T_CP T_CP1 T_LCA T_BV T_reg w.length) :=
  Module.ChargeBound.realize
    (ltrSuffixientFull_chargeBound sent hmono hmono1 T_LCA T_BV T_reg) R hB

omit [DecidableEq α] in
/-- **Theorem 13** (general integer alphabet via Theorem 3 / Mortensen 2006 + `O(log log m)`
1-color predecessor for Operation (B), `main.tex` line 657):
`O((log log n)^2)` worst-case time per letter. -/
theorem theorem_left_to_right_isBigO_mortensen {T_CP T_CP1 : ℕ → ℕ} (T_LCA T_BV T_reg : ℕ)
    (hCP : (fun m : ℕ => (T_CP m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ => (Real.log (Real.log (m : ℝ))) ^ 2))
    (hCP1 : (fun m : ℕ => (T_CP1 m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ => Real.log (Real.log (m : ℝ)))) :
    (fun n : ℕ => (ltrStepBound T_CP T_CP1 T_LCA T_BV T_reg n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2) := by
  have h1 : (fun n : ℕ => (T_CP (4 * n + 8) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2) :=
    (isBigO_comp_linear hCP 4 8 (by omega)).trans (isBigO_log_log_sq_linear 4 8 (by omega))
  have h2 : (fun n : ℕ => (T_CP1 (4 * n + 8) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2) :=
    ((isBigO_comp_linear hCP1 4 8 (by omega)).trans
      (isBigO_log_log_linear 4 8 (by omega))).trans isBigO_log_log_sq_of_log_log
  have hconst := isBigO_const_log_log_sq ((26 * T_LCA + 4 * T_BV + 2 * T_reg : ℕ) : ℝ)
  have hsum := ((h1.const_mul_left 14).add (h2.const_mul_left 10)).add hconst
  refine hsum.congr' (Filter.Eventually.of_forall fun n => ?_)
    (Filter.Eventually.of_forall fun _ => rfl)
  simp only [ltrStepBound, Nat.mul_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

omit [DecidableEq α] in
/-- **Theorem 13** (small alphabet `σ = O(log^{1/4} n)` via Theorem 4 / Giyora–Kaplan 2009):
`O(log log n)` worst-case time per letter. -/
theorem theorem_left_to_right_isBigO_giyoraKaplan {T_CP T_CP1 : ℕ → ℕ} (T_LCA T_BV T_reg : ℕ)
    (hCP : (fun m : ℕ => (T_CP m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ => Real.log (Real.log (m : ℝ))))
    (hCP1 : (fun m : ℕ => (T_CP1 m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ => Real.log (Real.log (m : ℝ)))) :
    (fun n : ℕ => (ltrStepBound T_CP T_CP1 T_LCA T_BV T_reg n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) := by
  have h1 : (fun n : ℕ => (T_CP (4 * n + 8) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) :=
    (isBigO_comp_linear hCP 4 8 (by omega)).trans (isBigO_log_log_linear 4 8 (by omega))
  have h2 : (fun n : ℕ => (T_CP1 (4 * n + 8) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) :=
    (isBigO_comp_linear hCP1 4 8 (by omega)).trans (isBigO_log_log_linear 4 8 (by omega))
  have hconst := isBigO_const_log_log ((26 * T_LCA + 4 * T_BV + 2 * T_reg : ℕ) : ℝ)
  have hsum := ((h1.const_mul_left 14).add (h2.const_mul_left 10)).add hconst
  refine hsum.congr' (Filter.Eventually.of_forall fun n => ?_)
    (Filter.Eventually.of_forall fun _ => rfl)
  simp only [ltrStepBound, Nat.mul_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Unconditional concrete non-vacuity witness for **Theorem 13** on `canonicalImpl`: for any
sentinel `sent` and monotone `T_CP`, `T_CP1`, the realized implementation satisfies the exact
`Bound` and admits a valid initial state representing `w = []`. -/
theorem theorem_left_to_right_canonical_witness (sent : α) {T_CP T_CP1 : ℕ → ℕ}
    (hmono : Monotone T_CP) (hmono1 : Monotone T_CP1) (T_LCA T_BV T_reg : ℕ) :
    Bound ((ltrSuffixientFullModule sent).realize
        (canonicalImpl (ltrPrimitiveSpec α) (ltrPrimitiveCharge T_CP T_CP1 T_LCA T_BV T_reg)))
      (total ULift.down)
      (fun w _ => ltrStepBound T_CP T_CP1 T_LCA T_BV T_reg w.length) ∧
    ∃ e, (ltrSuffixientFullModule sent).rep [] e := by
  refine ⟨theorem_left_to_right_bound sent hmono hmono1 T_LCA T_BV T_reg
      (canonicalImpl (ltrPrimitiveSpec α) (ltrPrimitiveCharge T_CP T_CP1 T_LCA T_BV T_reg))
      (bound_canonicalImpl (ltrPrimitiveSpec α)
        (ltrPrimitiveCharge T_CP T_CP1 T_LCA T_BV T_reg)), ?_⟩
  refine ⟨(((⟨(weinerInitTree sent).eulerTour, weinerInitExp sent⟩, weinerInitTree sent),
      (⟨(weinerInitTree sent).eulerTour, ltrInitExpD⟩, weinerInitTree sent)),
      ⟨∅⟩, ltrInitMeta),
    ((⟨weinerInitTree sent, weinerInitExp sent⟩, ⟨weinerInitTree sent, ltrInitExpD⟩),
      ⟨∅⟩, ltrInitMeta),
    ltrRep_init sent, ?_⟩
  rw [moduleProd_rep_iff, moduleProd_rep_iff, fringeColoredAncestorModule_rep_iff,
    fringeColoredAncestorModule_rep_iff, fringeRep_iff, fringeRep_iff]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩, rfl⟩

end LeftToRightFinal

end

end Papers.arxiv_2604_27548
