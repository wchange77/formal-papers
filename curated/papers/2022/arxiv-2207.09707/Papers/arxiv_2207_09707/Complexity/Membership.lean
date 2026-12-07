module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.Complexity.Instance
public import Papers.arxiv_2207_09707.Complexity.MembershipExec
public import Papers.arxiv_2207_09707.Complexity.TwoExpTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Papers.arxiv_2207_09707.Complexity.ExecPitermanPoly
import Papers.arxiv_2207_09707.Complexity.ExecUnfoldingPoly

/-!
# `2EXPTIME` Membership of Bounded Careful Cooperative Rational Synthesis with LTL Objectives

Establishes the upper-bound half of Theorem 5 (`arXiv:2207.09707`, Section 4): bounded careful
cooperative rational synthesis with LTL objectives (`BoundedCarefulLTL`) belongs to `TwoExpTime`.
Every stage of `decideBoundedCareful` (`Complexity.MembershipExec`) is shown to be computable in
polynomial time with unary padding `pad`, and
`setOf_mem_TwoExpTime_of_computableInPolyTime_doublePad`
lifts `decideBoundedCareful` at `pad = 2 ^ (2 ^ padExponent inst)` into `TwoExpTime`.

## Main results

* `Papers.arxiv_2207_09707.computableInPolyTime_decideBoundedCareful`: the padded decision
  procedure `decideBoundedCareful` runs in polynomial time in `(inst, pad)`.
* `Papers.arxiv_2207_09707.boundedCarefulLTL_mem_twoExpTime`:
  `BoundedCarefulLTL ∈ TwoExpTime encBoundedCarefulInstance` (upper bound of Theorem 5).

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* D. Fisman, O. Kupferman, Y. Lustig, *Rational Synthesis*, TACAS 2010.
-/

public section

namespace Papers.arxiv_2207_09707

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Helper Combinators for Polynomial-Time Composition -/

private theorem poly_congr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut := by
  rwa [show g = f from funext fun x => (h x).symm]

private abbrev encTok : (ℕ × ℕ) ↪ List Bool :=
  encPair encNat encNat

private abbrev encTokList : List (ℕ × ℕ) ↪ List Bool :=
  encList encTok

private abbrev encPunEntry : (TableDPA × List Bool) ↪ List Bool :=
  encPair encTableDPA encBits

private abbrev encPunData : List (TableDPA × List Bool) ↪ List Bool :=
  encList encPunEntry

private theorem computableInPolyTime_bitsGetDFalseU :
    ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD p.2 false)
      (encPair encBits encUnary) encBool :=
  ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.bitsGetElem?
      (ComputableInPolyTime.fst encBits encUnary)
      (ComputableInPolyTime.snd encBits encUnary))
    (ComputableInPolyTime.const false)

private theorem computableInPolyTime_testBitNatU :
    ComputableInPolyTime (fun p : ℕ × ℕ => testBitNat p.1 p.2)
      (encPair encUnary encUnary) encBool := by
  have h : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.testBit p.2)
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.binary_testBit
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.snd encUnary encUnary)
  exact poly_congr h fun p => by
    rw [testBitNat_eq_decide, Nat.testBit_eq_decide_div_mod_eq]

/-! ### Polynomial-Time Polish-Token LTL Combinators -/

private theorem computableInPolyTime_notTokens :
    ComputableInPolyTime notTokens encTokList encTokList :=
  poly_congr
    ((ComputableInPolyTime.cons encTok).comp
      ((ComputableInPolyTime.const (1, 0)).prod ComputableInPolyTime.id'))
    fun _ => rfl

private theorem computableInPolyTime_andTokens :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => andTokens p.1 p.2)
      (encPair encTokList encTokList) encTokList := by
  let encIn := encPair encTokList encTokList
  have h1 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => p.1) encIn encTokList :=
    ComputableInPolyTime.fst _ _
  have h2 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => p.2) encIn encTokList :=
    ComputableInPolyTime.snd _ _
  have hc2 : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => (1, 0) :: p.2)
      encIn encTokList :=
    poly_congr
      ((ComputableInPolyTime.cons encTok).comp ((ComputableInPolyTime.const (1, 0)).prod h2))
      fun _ => rfl
  have happ : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => p.1 ++ ((1, 0) :: p.2))
      encIn encTokList :=
    poly_congr ((ComputableInPolyTime.listAppend encTok).comp (h1.prod hc2)) fun _ => rfl
  have hr1 : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => (1, 0) :: (p.1 ++ ((1, 0) :: p.2)))
      encIn encTokList :=
    poly_congr ((ComputableInPolyTime.cons encTok).comp
      ((ComputableInPolyTime.const (1, 0)).prod happ)) fun _ => rfl
  have hr2 : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => (2, 0) :: (1, 0) :: (p.1 ++ ((1, 0) :: p.2)))
      encIn encTokList :=
    poly_congr ((ComputableInPolyTime.cons encTok).comp
      ((ComputableInPolyTime.const (2, 0)).prod hr1)) fun _ => rfl
  have hr3 : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) =>
        (1, 0) :: (2, 0) :: (1, 0) :: (p.1 ++ ((1, 0) :: p.2)))
      encIn encTokList :=
    poly_congr ((ComputableInPolyTime.cons encTok).comp
      ((ComputableInPolyTime.const (1, 0)).prod hr2)) fun _ => rfl
  exact poly_congr hr3 fun _ => rfl

private theorem computableInPolyTime_liftBotTokens :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => liftBotTokens p.1 p.2)
      (encPair encNat encTokList) encTokList := by
  let encIn := encPair encNat encTokList
  have hb : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.1) encIn encNat :=
    ComputableInPolyTime.fst _ _
  have ht : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => p.2) encIn encTokList :=
    ComputableInPolyTime.snd _ _
  have h0b : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => (0, p.1)) encIn encTok :=
    poly_congr ((ComputableInPolyTime.const 0).prod hb) fun _ => rfl
  have s0 : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => [(0, p.1)]) encIn encTokList :=
    poly_congr ((ComputableInPolyTime.cons encTok).comp
      (h0b.prod (ComputableInPolyTime.const []))) fun _ => rfl
  have s1 : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => [(0, p.1), (0, p.1)])
      encIn encTokList :=
    poly_congr ((ComputableInPolyTime.cons encTok).comp (h0b.prod s0)) fun _ => rfl
  have s2 : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => [(1, 0), (0, p.1), (0, p.1)])
      encIn encTokList :=
    poly_congr ((ComputableInPolyTime.cons encTok).comp
      ((ComputableInPolyTime.const (1, 0)).prod s1)) fun _ => rfl
  have s3 : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => [(0, p.1), (1, 0), (0, p.1), (0, p.1)])
      encIn encTokList :=
    poly_congr ((ComputableInPolyTime.cons encTok).comp (h0b.prod s2)) fun _ => rfl
  have s4 : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => [(2, 0), (0, p.1), (1, 0), (0, p.1), (0, p.1)])
      encIn encTokList :=
    poly_congr ((ComputableInPolyTime.cons encTok).comp
      ((ComputableInPolyTime.const (2, 0)).prod s3)) fun _ => rfl
  have s5 : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => [(4, 0), (2, 0), (0, p.1), (1, 0), (0, p.1), (0, p.1)])
      encIn encTokList :=
    poly_congr ((ComputableInPolyTime.cons encTok).comp
      ((ComputableInPolyTime.const (4, 0)).prod s4)) fun _ => rfl
  have s6 : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ) => [(1, 0), (4, 0), (2, 0), (0, p.1), (1, 0), (0, p.1), (0, p.1)])
      encIn encTokList :=
    poly_congr ((ComputableInPolyTime.cons encTok).comp
      ((ComputableInPolyTime.const (1, 0)).prod s5)) fun _ => rfl
  exact poly_congr (computableInPolyTime_andTokens.comp (ht.prod s6)) fun _ => rfl

private theorem computableInPolyTime_coalitionTokens :
    ComputableInPolyTime (fun p : BoundedCarefulInstance × ℕ => coalitionTokens p.1 p.2)
      (encPair encBoundedCarefulInstance encUnary) encTokList := by
  let encIn := encPair encBoundedCarefulInstance encUnary
  have hinst : ComputableInPolyTime (fun p : BoundedCarefulInstance × ℕ => p.1)
      encIn encBoundedCarefulInstance := ComputableInPolyTime.fst _ _
  have hmask : ComputableInPolyTime (fun p : BoundedCarefulInstance × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hrange : ComputableInPolyTime
      (fun p : BoundedCarefulInstance × ℕ => List.range p.1.playerObjs.length)
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encLTLFormula).comp
        (computableInPolyTime_playerObjs.comp hinst))
  have hinit : ComputableInPolyTime
      (fun p : BoundedCarefulInstance × ℕ =>
        liftBotTokens (botAP p.1) p.1.globalObj.toTokens) encIn encTokList :=
    computableInPolyTime_liftBotTokens.comp
      ((computableInPolyTime_botAP.comp hinst).prod
        (computableInPolyTime_toTokens.comp (computableInPolyTime_globalObj.comp hinst)))
  have hstep : ComputableInPolyTime
      (fun q : ((BoundedCarefulInstance × ℕ) × List (ℕ × ℕ)) × ℕ =>
        if testBitNat q.1.1.2 q.2 then
          andTokens q.1.2 (q.1.1.1.playerObjs.getD q.2 (.atom 0)).toTokens
        else q.1.2)
      (encPair (encPair encIn encTokList) encUnary) encTokList := by
    let encS := encPair (encPair encIn encTokList) encUnary
    have hp : ComputableInPolyTime
        (fun q : ((BoundedCarefulInstance × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.1) encS encIn :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hacc : ComputableInPolyTime
        (fun q : ((BoundedCarefulInstance × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.2) encS encTokList :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hi : ComputableInPolyTime
        (fun q : ((BoundedCarefulInstance × ℕ) × List (ℕ × ℕ)) × ℕ => q.2) encS encUnary :=
      ComputableInPolyTime.snd _ _
    have hcond := computableInPolyTime_testBitNatU.comp ((hmask.comp hp).prod hi)
    have hφi := ComputableInPolyTime.listGetDWithInput
      (computableInPolyTime_playerObjs.comp (hinst.comp hp)) hi (.atom 0)
    have htoki := computableInPolyTime_toTokens.comp hφi
    exact poly_congr
      (hcond.ite' (computableInPolyTime_andTokens.comp (hacc.prod htoki)) hacc)
      fun _ => rfl
  obtain ⟨cP, dP, hP_le⟩ :=
    ((ComputableInPolyTime.encoding_length (encList encLTLFormula)).comp
      computableInPolyTime_playerObjs).polyBounded.exists_le
  let cTok : ℕ :=
    (frame (encTok (1, 0))).length + (frame (encTok (2, 0))).length +
      (frame (encTok (1, 0))).length + (frame (encTok (1, 0))).length +
      (encTokList (LTLFormula.atom 0).toTokens).length
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (par := fun p : BoundedCarefulInstance × ℕ => p)
    (list := fun p => List.range p.1.playerObjs.length)
    (init := fun p => liftBotTokens (botAP p.1) p.1.globalObj.toTokens)
    (step := fun p acc i =>
      if testBitNat p.2 i then andTokens acc (p.1.playerObjs.getD i (.atom 0)).toTokens else acc)
    ComputableInPolyTime.id' hrange hinit hstep
    (growth := fun p => cP * ((encIn p).length + 1) ^ dP + cTok)
    (PolyBounded.of_forall_le (cP + cTok) dP fun p => by
      have h1 : 1 ≤ ((encIn p).length + 1) ^ dP := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right cTok h1) _)
    (fun p acc i _ => by
      split_ifs
      · have hlen_and : (encTokList (andTokens acc
            (p.1.playerObjs.getD i (.atom 0)).toTokens)).length ≤
            (encTokList acc).length +
              (encTokList (p.1.playerObjs.getD i (.atom 0)).toTokens).length +
              ((frame (encTok (1, 0))).length + (frame (encTok (2, 0))).length +
                (frame (encTok (1, 0))).length + (frame (encTok (1, 0))).length) := by
          rw [andTokens_eq]
          dsimp only [encTokList]
          simp only [encList_cons, encList_append, List.length_append]
          omega
        have hlen_phi : (encTokList (p.1.playerObjs.getD i (.atom 0)).toTokens).length ≤
            cP * ((encIn p).length + 1) ^ dP +
              (encTokList (LTLFormula.atom 0).toTokens).length := by
          by_cases hi : i < p.1.playerObjs.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            have h1 : (encLTLFormula p.1.playerObjs[i]).length ≤
                (encList encLTLFormula p.1.playerObjs).length :=
              (inferInstance : SizedListEncoding encLTLFormula
                (encList encLTLFormula)).length_elem_le _ _ (List.getElem_mem hi)
            have h2 : (encList encLTLFormula p.1.playerObjs).length ≤
                cP * ((encBoundedCarefulInstance p.1).length + 1) ^ dP := hP_le p.1
            have h3 : (encBoundedCarefulInstance p.1).length ≤ (encIn p).length := by
              dsimp only [encIn]; rw [length_encPair]; omega
            have h2' : cP * ((encBoundedCarefulInstance p.1).length + 1) ^ dP ≤
                cP * ((encIn p).length + 1) ^ dP :=
              Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (by omega) dP)
            have h4 : (encTokList p.1.playerObjs[i].toTokens).length =
                (encLTLFormula p.1.playerObjs[i]).length := by
              rw [encLTLFormula_apply]
            omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            omega
        dsimp only [cTok]
        omega
      · omega)
  exact poly_congr hfold fun _ => rfl

/-! ### Polynomial-Time Product Parity Game and Punishment Table Builders -/

private theorem computableInPolyTime_buildProdParityGameTable :
    ComputableInPolyTime
      (fun p : (TableArena × TableDPA) × (ℕ × ℕ) =>
        buildProdParityGameTable p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encTableArena encTableDPA) (encPair encUnary encUnary))
      encTableParityGame := by
  let encIn := encPair (encPair encTableArena encTableDPA) (encPair encUnary encUnary)
  have hU : ComputableInPolyTime (fun p : (TableArena × TableDPA) × (ℕ × ℕ) => p.1.1)
      encIn encTableArena := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hD : ComputableInPolyTime (fun p : (TableArena × TableDPA) × (ℕ × ℕ) => p.1.2)
      encIn encTableDPA := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun p : (TableArena × TableDPA) × (ℕ × ℕ) => p.2.1)
      encIn encUnary := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hpad : ComputableInPolyTime (fun p : (TableArena × TableDPA) × (ℕ × ℕ) => p.2.2)
      encIn encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hU1 := (ComputableInPolyTime.fst _ _).comp hU
  have hUown := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hU))
  have hUedge := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hU)))
  have hD1 := (ComputableInPolyTime.fst _ _).comp hD
  have hDstep := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hD)
  have hDprio := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hD))
  have hDbd := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hD))
  have hprod := ComputableInPolyTime.unary_mul.comp (hU1.prod hD1)
  have hn : ComputableInPolyTime
      (fun p : (TableArena × TableDPA) × (ℕ × ℕ) =>
        if p.1.1.1 * p.1.2.1 ≤ p.2.2 then p.1.1.1 * p.1.2.1 else 0)
      encIn encUnary :=
    poly_congr
      ((ComputableInPolyTime.unary_le.comp (hprod.prod hpad)).ite' hprod
        (ComputableInPolyTime.const 0))
      fun _ => by simp only [Function.comp_apply, decide_eq_true_eq]
  have hrangeN := ComputableInPolyTime.range.comp hn
  have howner : ComputableInPolyTime
      (fun p : (TableArena × TableDPA) × (ℕ × ℕ) =>
        let n := if p.1.1.1 * p.1.2.1 ≤ p.2.2 then p.1.1.1 * p.1.2.1 else 0
        (List.range n).map fun v => !(p.1.1.2.2.1.getD (v / p.1.2.1) 0 == p.2.1))
      encIn encBits := by
    refine poly_congr (ComputableInPolyTime.mapToBitsWithInput hrangeN ?_) fun _ => rfl
    have hb := ComputableInPolyTime.fst encIn encUnary
    have hv := ComputableInPolyTime.snd encIn encUnary
    have hu := ComputableInPolyTime.unary_div' hv (hD1.comp hb)
    have hown := ComputableInPolyTime.listGetDWithInput (hUown.comp hb) hu 0
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hown (hi.comp hb))
  have hprio : ComputableInPolyTime
      (fun p : (TableArena × TableDPA) × (ℕ × ℕ) =>
        let n := if p.1.1.1 * p.1.2.1 ≤ p.2.2 then p.1.1.1 * p.1.2.1 else 0
        (List.range n).map fun v =>
          min ((p.1.2.2.2.1.getD (v % p.1.2.1) []).getD (v / p.1.2.1) 0) p.1.2.2.2.2)
      encIn (encList encUnary) := by
    refine poly_congr (ComputableInPolyTime.mapWithInput hrangeN ?_) fun _ => rfl
    have hb := ComputableInPolyTime.fst encIn encUnary
    have hv := ComputableInPolyTime.snd encIn encUnary
    have hu := ComputableInPolyTime.unary_div' hv (hD1.comp hb)
    have hq := ComputableInPolyTime.unary_mod' hv (hD1.comp hb)
    have hrow := ComputableInPolyTime.listGetDWithInput (hDprio.comp hb) hq []
    have hpr := ComputableInPolyTime.listGetDWithInput hrow hu 0
    exact ComputableInPolyTime.unary_min.comp (hpr.prod (hDbd.comp hb))
  have hedge : ComputableInPolyTime
      (fun p : (TableArena × TableDPA) × (ℕ × ℕ) =>
        let n := if p.1.1.1 * p.1.2.1 ≤ p.2.2 then p.1.1.1 * p.1.2.1 else 0
        (List.range n).map fun v =>
          let u := v / p.1.2.1
          let q := v % p.1.2.1
          let nxtRaw := (p.1.2.2.1.getD q []).getD u 0
          let nxt := if nxtRaw < p.1.2.1 then nxtRaw else 0
          (List.range n).map fun v' =>
            (p.1.1.2.2.2.1.getD u []).getD (v' / p.1.2.1) false && (v' % p.1.2.1 == nxt))
      encIn (encList encBits) := by
    refine poly_congr (ComputableInPolyTime.mapWithInput hrangeN ?_) fun _ => rfl
    let enc1 := encPair encIn encUnary
    have hb1 := ComputableInPolyTime.fst encIn encUnary
    have hv := ComputableInPolyTime.snd encIn encUnary
    refine poly_congr (ComputableInPolyTime.mapToBitsWithInput (hrangeN.comp hb1) ?_) fun _ => rfl
    have hb2 := ComputableInPolyTime.fst enc1 encUnary
    have hv' := ComputableInPolyTime.snd enc1 encUnary
    have hbase := hb1.comp hb2
    have hv2 := hv.comp hb2
    have hD1_2 := hD1.comp hbase
    have hu := ComputableInPolyTime.unary_div' hv2 hD1_2
    have hq := ComputableInPolyTime.unary_mod' hv2 hD1_2
    have hnxtRaw : ComputableInPolyTime
        (fun q : (((TableArena × TableDPA) × ℕ × ℕ) × ℕ) × ℕ =>
          (q.1.1.1.2.2.1.getD (q.1.2 % q.1.1.1.2.1) []).getD (q.1.2 / q.1.1.1.2.1) 0)
        (encPair enc1 encUnary) encUnary := by
      have htmp := ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.listGetDWithInput (hDstep.comp hbase) hq []) hu 0
      exact poly_congr htmp fun _ => by simp only [Function.comp_apply]
    have hD1_clean : ComputableInPolyTime
        (fun q : (((TableArena × TableDPA) × ℕ × ℕ) × ℕ) × ℕ => q.1.1.1.2.1)
        (encPair enc1 encUnary) encUnary :=
      poly_congr hD1_2 fun _ => by simp only [Function.comp_apply]
    have hnxt : ComputableInPolyTime
        (fun q : (((TableArena × TableDPA) × ℕ × ℕ) × ℕ) × ℕ =>
          let nxtRaw :=
            (q.1.1.1.2.2.1.getD (q.1.2 % q.1.1.1.2.1) []).getD (q.1.2 / q.1.1.1.2.1) 0
          if nxtRaw < q.1.1.1.2.1 then nxtRaw else 0)
        (encPair enc1 encUnary) encUnary :=
      poly_congr
        ((ComputableInPolyTime.unary_lt.comp (hnxtRaw.prod hD1_clean)).ite' hnxtRaw
          (ComputableInPolyTime.const 0))
        fun _ => by simp only [Function.comp_apply, decide_eq_true_eq]
    have huRow := ComputableInPolyTime.listGetDWithInput (hUedge.comp hbase) hu []
    have hu' := ComputableInPolyTime.unary_div' hv' hD1_clean
    have hq' := ComputableInPolyTime.unary_mod' hv' hD1_clean
    exact poly_congr
      (ComputableInPolyTime.bool_and'
        (computableInPolyTime_bitsGetDFalseU.comp (huRow.prod hu'))
        (ComputableInPolyTime.unary_beq hq' hnxt))
      fun _ => by simp only [Function.comp_apply]
  have hbd1 := ComputableInPolyTime.unary_add' hDbd (ComputableInPolyTime.const 1)
  exact poly_congr (hn.prod (howner.prod (hprio.prod (hedge.prod hbd1)))) fun _ => rfl

private theorem computableInPolyTime_buildPunishEntry :
    ComputableInPolyTime
      (fun p : (TableArena × ℕ) × (LTLFormula ℕ × ℕ × ℕ) =>
        buildPunishEntry p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encTableArena encNat)
        (encPair encLTLFormula (encPair encUnary encUnary)))
      encPunEntry := by
  let encIn := encPair (encPair encTableArena encNat)
    (encPair encLTLFormula (encPair encUnary encUnary))
  have hU : ComputableInPolyTime
      (fun p : (TableArena × ℕ) × (LTLFormula ℕ × ℕ × ℕ) => p.1.1) encIn encTableArena :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hbAP : ComputableInPolyTime
      (fun p : (TableArena × ℕ) × (LTLFormula ℕ × ℕ × ℕ) => p.1.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hφ : ComputableInPolyTime
      (fun p : (TableArena × ℕ) × (LTLFormula ℕ × ℕ × ℕ) => p.2.1) encIn encLTLFormula :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hi : ComputableInPolyTime
      (fun p : (TableArena × ℕ) × (LTLFormula ℕ × ℕ × ℕ) => p.2.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hpad : ComputableInPolyTime
      (fun p : (TableArena × ℕ) × (LTLFormula ℕ × ℕ × ℕ) => p.2.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hUlbls := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hU)))
  have htok := computableInPolyTime_notTokens.comp
    (computableInPolyTime_liftBotTokens.comp (hbAP.prod (computableInPolyTime_toTokens.comp hφ)))
  have hprog := computableInPolyTime_compileTokens.comp htok
  have hnba := computableInPolyTime_buildVWNBATable.comp (hprog.prod (hUlbls.prod hpad))
  have hdpa := computableInPolyTime_buildPitermanDPATable.comp (hnba.prod hpad)
  have hpg := computableInPolyTime_buildProdParityGameTable.comp
    ((hU.prod hdpa).prod (hi.prod hpad))
  have hwin := computableInPolyTime_spmWinTable.comp (hpg.prod hpad)
  exact poly_congr (hdpa.prod hwin) fun _ => rfl

private theorem computableInPolyTime_buildPunishData_aux :
    ComputableInPolyTime
      (fun p : (BoundedCarefulInstance × TableArena) × ℕ =>
        (List.range p.1.1.playerObjs.length).map fun i =>
          buildPunishEntry p.1.2 (botAP p.1.1) (p.1.1.playerObjs.getD i (.atom 0)) i p.2)
      (encPair (encPair encBoundedCarefulInstance encTableArena) encUnary) encPunData := by
  let encIn := encPair (encPair encBoundedCarefulInstance encTableArena) encUnary
  have hinst : ComputableInPolyTime (fun p : (BoundedCarefulInstance × TableArena) × ℕ => p.1.1)
      encIn encBoundedCarefulInstance :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hU : ComputableInPolyTime (fun p : (BoundedCarefulInstance × TableArena) × ℕ => p.1.2)
      encIn encTableArena :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hpad : ComputableInPolyTime (fun p : (BoundedCarefulInstance × TableArena) × ℕ => p.2)
      encIn encUnary := ComputableInPolyTime.snd _ _
  have hrange : ComputableInPolyTime
      (fun p : (BoundedCarefulInstance × TableArena) × ℕ => List.range p.1.1.playerObjs.length)
      encIn (encList encUnary) :=
    poly_congr
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encLTLFormula).comp
          (computableInPolyTime_playerObjs.comp hinst)))
      fun _ => by simp only [Function.comp_apply]
  have hbody : ComputableInPolyTime
      (fun q : ((BoundedCarefulInstance × TableArena) × ℕ) × ℕ =>
        buildPunishEntry q.1.1.2 (botAP q.1.1.1)
          (q.1.1.1.playerObjs.getD q.2 (.atom 0)) q.2 q.1.2)
      (encPair encIn encUnary) encPunEntry := by
    have hb := ComputableInPolyTime.fst encIn encUnary
    have hi : ComputableInPolyTime
        (fun q : ((BoundedCarefulInstance × TableArena) × ℕ) × ℕ => q.2)
        (encPair encIn encUnary) encUnary := ComputableInPolyTime.snd encIn encUnary
    have hU_q : ComputableInPolyTime
        (fun q : ((BoundedCarefulInstance × TableArena) × ℕ) × ℕ => q.1.1.2)
        (encPair encIn encUnary) encTableArena :=
      poly_congr (hU.comp hb) fun _ => by simp only [Function.comp_apply]
    have hbAP_q : ComputableInPolyTime
        (fun q : ((BoundedCarefulInstance × TableArena) × ℕ) × ℕ => botAP q.1.1.1)
        (encPair encIn encUnary) encNat :=
      poly_congr (computableInPolyTime_botAP.comp (hinst.comp hb)) fun _ => by
        simp only [Function.comp_apply]
    have hφi : ComputableInPolyTime
        (fun q : ((BoundedCarefulInstance × TableArena) × ℕ) × ℕ =>
          q.1.1.1.playerObjs.getD q.2 (.atom 0))
        (encPair encIn encUnary) encLTLFormula :=
      poly_congr
        (ComputableInPolyTime.listGetDWithInput
          (computableInPolyTime_playerObjs.comp (hinst.comp hb)) hi (.atom 0))
        fun _ => by simp only [Function.comp_apply]
    have hpad_q : ComputableInPolyTime
        (fun q : ((BoundedCarefulInstance × TableArena) × ℕ) × ℕ => q.1.2)
        (encPair encIn encUnary) encUnary :=
      poly_congr (hpad.comp hb) fun _ => by simp only [Function.comp_apply]
    exact poly_congr
      (computableInPolyTime_buildPunishEntry.comp
        ((hU_q.prod hbAP_q).prod (hφi.prod (hi.prod hpad_q))))
      fun _ => by simp only [Function.comp_apply]
  have hres := ComputableInPolyTime.mapWithInput
    (f := fun (p : (BoundedCarefulInstance × TableArena) × ℕ) (i : ℕ) =>
      buildPunishEntry p.1.2 (botAP p.1.1) (p.1.1.playerObjs.getD i (.atom 0)) i p.2)
    (list := fun (p : (BoundedCarefulInstance × TableArena) × ℕ) =>
      List.range p.1.1.playerObjs.length)
    hrange hbody
  exact hres

private theorem computableInPolyTime_buildPunishData :
    ComputableInPolyTime
      (fun p : (BoundedCarefulInstance × TableArena) × ℕ => buildPunishData p.1.1 p.1.2 p.2)
      (encPair (encPair encBoundedCarefulInstance encTableArena) encUnary) encPunData :=
  poly_congr computableInPolyTime_buildPunishData_aux fun _ => rfl

/-! ### Polynomial-Time Coalition Checker and Complete Decision Procedure -/

private abbrev CoalCtx : Type :=
  (TableArena × List (TableDPA × List Bool)) × (List ℕ × List ℕ) × (TableNBA × ℕ × ℕ × ℕ)

private abbrev encCoalCtx : CoalCtx ↪ List Bool :=
  encPair (encPair encTableArena encPunData)
    (encPair (encPair (encList encUnary) (encList encUnary))
      (encPair encTableNBA (encPair encUnary (encPair encUnary encUnary))))

private theorem computableInPolyTime_checkCoalitionBody :
    ComputableInPolyTime
      (fun c : CoalCtx =>
        checkCoalitionBody c.1.1 c.1.2 c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2)
      encCoalCtx encBool := by
  have hU : ComputableInPolyTime (fun c : CoalCtx => c.1.1) encCoalCtx encTableArena :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hpun : ComputableInPolyTime (fun c : CoalCtx => c.1.2) encCoalCtx encPunData :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hlos : ComputableInPolyTime (fun c : CoalCtx => c.2.1.1) encCoalCtx (encList encUnary) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hrad : ComputableInPolyTime (fun c : CoalCtx => c.2.1.2) encCoalCtx (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hbW : ComputableInPolyTime (fun c : CoalCtx => c.2.2.1) encCoalCtx encTableNBA :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hqb : ComputableInPolyTime (fun c : CoalCtx => c.2.2.2.1) encCoalCtx encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have htot : ComputableInPolyTime (fun c : CoalCtx => c.2.2.2.2.1) encCoalCtx encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
  have hpad : ComputableInPolyTime (fun c : CoalCtx => c.2.2.2.2.2) encCoalCtx encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
  have hU1 := (ComputableInPolyTime.fst _ _).comp hU
  have hUinit := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hU)
  have hUown := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hU))
  have hUedge := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hU)))
  have hbCard := (ComputableInPolyTime.fst _ _).comp hbW
  have hbInit := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hbW)
  have hbAcc := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hbW))
  have hbTrans := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hbW))
  have hlosLen := (ComputableInPolyTime.length_list encUnary).comp hlos
  have hrangeTot := ComputableInPolyTime.range.comp htot
  -- Initial-state bitvector
  have hinitVec : ComputableInPolyTime
      (fun c : CoalCtx =>
        (List.range c.2.2.2.2.1).map fun x =>
          (x / c.2.2.2.1 == c.1.1.2.1) && ((x % c.2.2.2.1) / c.2.2.1.1 == 0) &&
            c.2.2.1.2.1.getD ((x % c.2.2.2.1) % c.2.2.1.1) false)
      encCoalCtx encBits := by
    refine poly_congr (ComputableInPolyTime.mapToBitsWithInput hrangeTot ?_) fun _ => rfl
    have hc := ComputableInPolyTime.fst encCoalCtx encUnary
    have hx := ComputableInPolyTime.snd encCoalCtx encUnary
    have hu := ComputableInPolyTime.unary_div' hx (hqb.comp hc)
    have hrem := ComputableInPolyTime.unary_mod' hx (hqb.comp hc)
    have hqC := ComputableInPolyTime.unary_div' hrem (hbCard.comp hc)
    have hb := ComputableInPolyTime.unary_mod' hrem (hbCard.comp hc)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_beq hu (hUinit.comp hc))
        (ComputableInPolyTime.unary_beq hqC (ComputableInPolyTime.const 0)))
      (computableInPolyTime_bitsGetDFalseU.comp ((hbInit.comp hc).prod hb))
  -- Accepting-state bitvector
  have haccVec : ComputableInPolyTime
      (fun c : CoalCtx =>
        (List.range c.2.2.2.2.1).map fun x =>
          c.2.2.1.2.2.1.getD ((x % c.2.2.2.1) % c.2.2.1.1) false)
      encCoalCtx encBits := by
    refine poly_congr (ComputableInPolyTime.mapToBitsWithInput hrangeTot ?_) fun _ => rfl
    have hc := ComputableInPolyTime.fst encCoalCtx encUnary
    have hx := ComputableInPolyTime.snd encCoalCtx encUnary
    have hrem := ComputableInPolyTime.unary_mod' hx (hqb.comp hc)
    have hb := ComputableInPolyTime.unary_mod' hrem (hbCard.comp hc)
    exact computableInPolyTime_bitsGetDFalseU.comp ((hbAcc.comp hc).prod hb)
  -- Next-DPA-state vector for `(c, x)`
  have hnextQVec : ComputableInPolyTime
      (fun p : CoalCtx × ℕ =>
        let c := p.1
        let x := p.2
        let u := x / c.2.2.2.1
        let qVec := decodeVec c.2.1.2 ((x % c.2.2.2.1) / c.2.2.1.1)
        (List.range c.2.1.1.length).map fun k =>
          let i := c.2.1.1.getD k 0
          let D := (c.1.2.getD i (defaultTableDPA, [])).1
          let nxtRaw := (D.2.1.getD (qVec.getD k 0) []).getD u 0
          if nxtRaw < D.1 then nxtRaw else 0)
      (encPair encCoalCtx encUnary) (encList encUnary) := by
    let enc1 := encPair encCoalCtx encUnary
    have hc1 := ComputableInPolyTime.fst encCoalCtx encUnary
    have hx1 := ComputableInPolyTime.snd encCoalCtx encUnary
    refine poly_congr
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hlosLen.comp hc1)) ?_)
      fun _ => rfl
    have hp := ComputableInPolyTime.fst enc1 encUnary
    have hk := ComputableInPolyTime.snd enc1 encUnary
    have hc2 := hc1.comp hp
    have hx2 := hx1.comp hp
    have hu := ComputableInPolyTime.unary_div' hx2 (hqb.comp hc2)
    have hqC := ComputableInPolyTime.unary_div'
      (ComputableInPolyTime.unary_mod' hx2 (hqb.comp hc2)) (hbCard.comp hc2)
    have hqVec := computableInPolyTime_decodeVec.comp ((hrad.comp hc2).prod hqC)
    have hi := ComputableInPolyTime.listGetDWithInput (hlos.comp hc2) hk 0
    have hentry := ComputableInPolyTime.listGetDWithInput (hpun.comp hc2) hi (defaultTableDPA, [])
    have hD := (ComputableInPolyTime.fst _ _).comp hentry
    have hD1 := (ComputableInPolyTime.fst _ _).comp hD
    have hDstep := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hD)
    have hqk := ComputableInPolyTime.listGetDWithInput hqVec hk 0
    have hnxtRaw := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hDstep hqk []) hu 0
    exact poly_congr
      ((ComputableInPolyTime.unary_lt.comp (hnxtRaw.prod hD1)).ite' hnxtRaw
        (ComputableInPolyTime.const 0))
      fun _ => by simp only [Function.comp_apply, decide_eq_true_eq]
  -- Edge bit `edge[x][x']` for `((c, x), x')`
  have hedgeBit : ComputableInPolyTime
      (fun q : (CoalCtx × ℕ) × ℕ =>
        let c := q.1.1
        let x := q.1.2
        let x' := q.2
        let u := x / c.2.2.2.1
        let rem := x % c.2.2.2.1
        let qCode := rem / c.2.2.1.1
        let b := rem % c.2.2.1.1
        let qVec := decodeVec c.2.1.2 qCode
        let own := c.1.1.2.2.1.getD u 0
        let nextQVec := (List.range c.2.1.1.length).map fun k =>
          let i := c.2.1.1.getD k 0
          let D := (c.1.2.getD i (defaultTableDPA, [])).1
          let nxtRaw := (D.2.1.getD (qVec.getD k 0) []).getD u 0
          if nxtRaw < D.1 then nxtRaw else 0
        let nextQCode := encodeVecCapped c.2.1.2 nextQVec c.2.2.2.2.2
        let uEdgeRow := c.1.1.2.2.2.1.getD u []
        let bTransRow := (c.2.2.1.2.2.2.getD u []).getD b []
        let u' := x' / c.2.2.2.1
        let rem' := x' % c.2.2.2.1
        let qCode' := rem' / c.2.2.1.1
        let b' := rem' % c.2.2.1.1
        let punOk := (List.range c.2.1.1.length).all fun k =>
          let i := c.2.1.1.getD k 0
          if own == i then
            let entry := c.1.2.getD i (defaultTableDPA, [])
            let D := entry.1
            let win := entry.2
            let qi' := nextQVec.getD k 0
            (List.range c.1.1.1).all fun u'' =>
              if uEdgeRow.getD u'' false && !(u'' == u') then
                win.getD (u'' * D.1 + qi') false
              else true
          else true
        uEdgeRow.getD u' false && bTransRow.getD b' false && (qCode' == nextQCode) && punOk)
      (encPair (encPair encCoalCtx encUnary) encUnary) encBool := by
    let enc1 := encPair encCoalCtx encUnary
    let enc2 := encPair enc1 encUnary
    have hp := ComputableInPolyTime.fst enc1 encUnary
    have hx' := ComputableInPolyTime.snd enc1 encUnary
    have hc := (ComputableInPolyTime.fst encCoalCtx encUnary).comp hp
    have hx := (ComputableInPolyTime.snd encCoalCtx encUnary).comp hp
    have hu := ComputableInPolyTime.unary_div' hx (hqb.comp hc)
    have hrem := ComputableInPolyTime.unary_mod' hx (hqb.comp hc)
    have hb := ComputableInPolyTime.unary_mod' hrem (hbCard.comp hc)
    have hown := ComputableInPolyTime.listGetDWithInput (hUown.comp hc) hu 0
    have hnqv := hnextQVec.comp hp
    have hnqCode := computableInPolyTime_encodeVecCapped.comp
      (((hrad.comp hc).prod hnqv).prod (hpad.comp hc))
    have huRow := ComputableInPolyTime.listGetDWithInput (hUedge.comp hc) hu []
    have hbRow := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (hbTrans.comp hc) hu []) hb []
    have hu' := ComputableInPolyTime.unary_div' hx' (hqb.comp hc)
    have hrem' := ComputableInPolyTime.unary_mod' hx' (hqb.comp hc)
    have hqC' := ComputableInPolyTime.unary_div' hrem' (hbCard.comp hc)
    have hb' := ComputableInPolyTime.unary_mod' hrem' (hbCard.comp hc)
    have hpunOk : ComputableInPolyTime
        (fun q : (CoalCtx × ℕ) × ℕ =>
          let c := q.1.1
          let u := q.1.2 / c.2.2.2.1
          let own := c.1.1.2.2.1.getD u 0
          let uEdgeRow := c.1.1.2.2.2.1.getD u []
          let u' := q.2 / c.2.2.2.1
          let qVec := decodeVec c.2.1.2 ((q.1.2 % c.2.2.2.1) / c.2.2.1.1)
          let nextQVec := (List.range c.2.1.1.length).map fun k =>
            let i := c.2.1.1.getD k 0
            let D := (c.1.2.getD i (defaultTableDPA, [])).1
            let nxtRaw := (D.2.1.getD (qVec.getD k 0) []).getD u 0
            if nxtRaw < D.1 then nxtRaw else 0
          (List.range c.2.1.1.length).all fun k =>
            let i := c.2.1.1.getD k 0
            if own == i then
              let entry := c.1.2.getD i (defaultTableDPA, [])
              let D := entry.1
              let win := entry.2
              let qi' := nextQVec.getD k 0
              (List.range c.1.1.1).all fun u'' =>
                if uEdgeRow.getD u'' false && !(u'' == u') then
                  win.getD (u'' * D.1 + qi') false
                else true
            else true)
        enc2 encBool := by
      refine poly_congr
        (ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp (hlosLen.comp hc)) ?_)
        fun _ => rfl
      let enc3 := encPair enc2 encUnary
      have hq3 := ComputableInPolyTime.fst enc2 encUnary
      have hk := ComputableInPolyTime.snd enc2 encUnary
      have hc3 := hc.comp hq3
      have hi3 := ComputableInPolyTime.listGetDWithInput (hlos.comp hc3) hk 0
      have hcondOwn := ComputableInPolyTime.unary_beq (hown.comp hq3) hi3
      have hallU : ComputableInPolyTime
          (fun r : ((CoalCtx × ℕ) × ℕ) × ℕ =>
            let c := r.1.1.1
            let u := r.1.1.2 / c.2.2.2.1
            let uEdgeRow := c.1.1.2.2.2.1.getD u []
            let u' := r.1.2 / c.2.2.2.1
            let i := c.2.1.1.getD r.2 0
            let entry := c.1.2.getD i (defaultTableDPA, [])
            let D := entry.1
            let win := entry.2
            let qVec := decodeVec c.2.1.2 ((r.1.1.2 % c.2.2.2.1) / c.2.2.1.1)
            let nextQVec := (List.range c.2.1.1.length).map fun k =>
              let ik := c.2.1.1.getD k 0
              let Dk := (c.1.2.getD ik (defaultTableDPA, [])).1
              let nxtRaw := (Dk.2.1.getD (qVec.getD k 0) []).getD u 0
              if nxtRaw < Dk.1 then nxtRaw else 0
            let qi' := nextQVec.getD r.2 0
            (List.range c.1.1.1).all fun u'' =>
              if uEdgeRow.getD u'' false && !(u'' == u') then
                win.getD (u'' * D.1 + qi') false
              else true)
          enc3 encBool := by
        refine poly_congr
          (ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp (hU1.comp hc3)) ?_)
          fun _ => rfl
        have hr4 := ComputableInPolyTime.fst enc3 encUnary
        have hu'' := ComputableInPolyTime.snd enc3 encUnary
        have hq4 := hq3.comp hr4
        have hk4 := hk.comp hr4
        have hc4 := hc3.comp hr4
        have hi4 := hi3.comp hr4
        have hentry := ComputableInPolyTime.listGetDWithInput (hpun.comp hc4) hi4
          (defaultTableDPA, [])
        have hD1_4 := (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp hentry)
        have hwin4 := (ComputableInPolyTime.snd _ _).comp hentry
        have hqi' := ComputableInPolyTime.listGetDWithInput (hnqv.comp hq4) hk4 0
        have hcondDev := ComputableInPolyTime.bool_and'
          (computableInPolyTime_bitsGetDFalseU.comp ((huRow.comp hq4).prod hu''))
          (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hu'' (hu'.comp hq4)))
        have hidx := ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul.comp (hu''.prod hD1_4)) hqi'
        exact poly_congr
          (hcondDev.ite' (computableInPolyTime_bitsGetDFalseU.comp (hwin4.prod hidx))
            (ComputableInPolyTime.const true))
          fun _ => rfl
      exact poly_congr (hcondOwn.ite' hallU (ComputableInPolyTime.const true)) fun _ => rfl
    exact poly_congr
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (computableInPolyTime_bitsGetDFalseU.comp (huRow.prod hu'))
            (computableInPolyTime_bitsGetDFalseU.comp (hbRow.prod hb')))
          (ComputableInPolyTime.unary_beq hqC' hnqCode))
        hpunOk)
      fun _ => rfl
  have hedgeMat : ComputableInPolyTime
      (fun c : CoalCtx =>
        (List.range c.2.2.2.2.1).map fun x =>
          let u := x / c.2.2.2.1
          let rem := x % c.2.2.2.1
          let qCode := rem / c.2.2.1.1
          let b := rem % c.2.2.1.1
          let qVec := decodeVec c.2.1.2 qCode
          let own := c.1.1.2.2.1.getD u 0
          let nextQVec := (List.range c.2.1.1.length).map fun k =>
            let i := c.2.1.1.getD k 0
            let D := (c.1.2.getD i (defaultTableDPA, [])).1
            let nxtRaw := (D.2.1.getD (qVec.getD k 0) []).getD u 0
            if nxtRaw < D.1 then nxtRaw else 0
          let nextQCode := encodeVecCapped c.2.1.2 nextQVec c.2.2.2.2.2
          let uEdgeRow := c.1.1.2.2.2.1.getD u []
          let bTransRow := (c.2.2.1.2.2.2.getD u []).getD b []
          (List.range c.2.2.2.2.1).map fun x' =>
            let u' := x' / c.2.2.2.1
            let rem' := x' % c.2.2.2.1
            let qCode' := rem' / c.2.2.1.1
            let b' := rem' % c.2.2.1.1
            let punOk := (List.range c.2.1.1.length).all fun k =>
              let i := c.2.1.1.getD k 0
              if own == i then
                let entry := c.1.2.getD i (defaultTableDPA, [])
                let D := entry.1
                let win := entry.2
                let qi' := nextQVec.getD k 0
                (List.range c.1.1.1).all fun u'' =>
                  if uEdgeRow.getD u'' false && !(u'' == u') then
                    win.getD (u'' * D.1 + qi') false
                  else true
              else true
            uEdgeRow.getD u' false && bTransRow.getD b' false && (qCode' == nextQCode) && punOk)
      encCoalCtx (encList encBits) :=
    poly_congr
      (ComputableInPolyTime.mapWithInput hrangeTot
        (ComputableInPolyTime.mapToBitsWithInput
          (hrangeTot.comp (ComputableInPolyTime.fst encCoalCtx encUnary)) hedgeBit))
      fun _ => rfl
  exact poly_congr
    (computableInPolyTime_buchiLassoCheck.comp
      (htot.prod (hinitVec.prod (haccVec.prod hedgeMat))))
    fun _ => rfl

private abbrev CheckCoalIn : Type :=
  ((BoundedCarefulInstance × TableArena) × (List (TableDPA × List Bool) × ℕ)) × ℕ

private theorem computableInPolyTime_checkCoalition :
    ComputableInPolyTime
      (fun p : CheckCoalIn => checkCoalition p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encBoundedCarefulInstance encTableArena)
        (encPair encPunData encUnary)) encUnary)
      encBool := by
  let encIn := encPair (encPair (encPair encBoundedCarefulInstance encTableArena)
    (encPair encPunData encUnary)) encUnary
  have hinst : ComputableInPolyTime (fun p : CheckCoalIn => p.1.1.1)
      encIn encBoundedCarefulInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hU : ComputableInPolyTime (fun p : CheckCoalIn => p.1.1.2) encIn encTableArena :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hpun : ComputableInPolyTime (fun p : CheckCoalIn => p.1.2.1) encIn encPunData :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hpad : ComputableInPolyTime (fun p : CheckCoalIn => p.1.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hmask : ComputableInPolyTime (fun p : CheckCoalIn => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hU1 := (ComputableInPolyTime.fst _ _).comp hU
  have hUlbls := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hU)))
  have hpLen := (ComputableInPolyTime.length_list encLTLFormula).comp
    (computableInPolyTime_playerObjs.comp hinst)
  have hlosTest : ComputableInPolyTime
      (fun q : CheckCoalIn × ℕ => !testBitNat q.1.2 q.2) (encPair encIn encUnary) encBool :=
    poly_congr
      (ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_testBitNatU.comp
          ((hmask.comp (ComputableInPolyTime.fst encIn encUnary)).prod
            (ComputableInPolyTime.snd encIn encUnary))))
      fun _ => rfl
  have hlos := ComputableInPolyTime.filterWithInput
    (test := fun p i => !testBitNat p.2 i) (ComputableInPolyTime.range.comp hpLen) hlosTest
  have hradBody : ComputableInPolyTime
      (fun q : CheckCoalIn × ℕ => (q.1.1.2.1.getD q.2 (defaultTableDPA, [])).1.1)
      (encPair encIn encUnary) encUnary :=
    poly_congr
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp
          (ComputableInPolyTime.listGetDWithInput
            (hpun.comp (ComputableInPolyTime.fst encIn encUnary))
            (ComputableInPolyTime.snd encIn encUnary) (defaultTableDPA, []))))
      fun _ => by simp only [Function.comp_apply]
  have hrad := ComputableInPolyTime.mapWithInput
    (f := fun p i => (p.1.2.1.getD i (defaultTableDPA, [])).1.1) hlos hradBody
  have hqProd := computableInPolyTime_radixProd.comp (hrad.prod hpad)
  have hprogW := computableInPolyTime_compileTokens.comp
    (computableInPolyTime_coalitionTokens.comp (hinst.prod hmask))
  have hbW := computableInPolyTime_buildVWNBATable.comp (hprogW.prod (hUlbls.prod hpad))
  have hbCard := (ComputableInPolyTime.fst _ _).comp hbW
  have hqbRaw := ComputableInPolyTime.unary_mul.comp (hqProd.prod hbCard)
  have hqb := (ComputableInPolyTime.unary_le.comp (hqbRaw.prod hpad)).ite' hqbRaw
    (ComputableInPolyTime.const 0)
  have htotRaw := ComputableInPolyTime.unary_mul.comp (hU1.prod hqb)
  have htot := (ComputableInPolyTime.unary_le.comp (htotRaw.prod hpad)).ite' htotRaw
    (ComputableInPolyTime.const 0)
  have hctx := (hU.prod hpun).prod ((hlos.prod hrad).prod (hbW.prod (hqb.prod (htot.prod hpad))))
  exact poly_congr (computableInPolyTime_checkCoalitionBody.comp hctx) fun _ => by
    rw [checkCoalition_eq]; simp only [Function.comp_apply, decide_eq_true_eq]

private theorem computableInPolyTime_decideBoundedCareful_aux :
    ComputableInPolyTime
      (fun p : BoundedCarefulInstance × ℕ =>
        p.1.wellFormedBool &&
          ((List.range (cappedPow 2 p.1.playerObjs.length p.2)).any fun wMask =>
            checkCoalition p.1 (buildUnfoldingTable p.1 p.2)
              (buildPunishData p.1 (buildUnfoldingTable p.1 p.2) p.2) p.2 wMask))
      (encPair encBoundedCarefulInstance encUnary) encBool := by
  let encIn := encPair encBoundedCarefulInstance encUnary
  have hinst : ComputableInPolyTime (fun p : BoundedCarefulInstance × ℕ => p.1)
      encIn encBoundedCarefulInstance := ComputableInPolyTime.fst _ _
  have hpad : ComputableInPolyTime (fun p : BoundedCarefulInstance × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hwf : ComputableInPolyTime (fun p : BoundedCarefulInstance × ℕ => p.1.wellFormedBool)
      encIn encBool :=
    poly_congr (computableInPolyTime_wellFormedBool.comp hinst) fun _ => by
      simp only [Function.comp_apply]
  have hU : ComputableInPolyTime
      (fun p : BoundedCarefulInstance × ℕ => buildUnfoldingTable p.1 p.2)
      encIn encTableArena := computableInPolyTime_buildUnfoldingTable
  have hpun : ComputableInPolyTime
      (fun p : BoundedCarefulInstance × ℕ =>
        buildPunishData p.1 (buildUnfoldingTable p.1 p.2) p.2)
      encIn encPunData :=
    poly_congr (computableInPolyTime_buildPunishData.comp ((hinst.prod hU).prod hpad)) fun _ => by
      simp only [Function.comp_apply]
  have hpLen : ComputableInPolyTime (fun p : BoundedCarefulInstance × ℕ => p.1.playerObjs.length)
      encIn encUnary :=
    poly_congr
      ((ComputableInPolyTime.length_list encLTLFormula).comp
        (computableInPolyTime_playerObjs.comp hinst))
      fun _ => by simp only [Function.comp_apply]
  have hrangeCoal : ComputableInPolyTime
      (fun p : BoundedCarefulInstance × ℕ =>
        List.range (cappedPow 2 p.1.playerObjs.length p.2))
      encIn (encList encUnary) :=
    poly_congr
      (ComputableInPolyTime.range.comp
        (computableInPolyTime_cappedPow.comp
          ((ComputableInPolyTime.const 2).prod (hpLen.prod hpad))))
      fun _ => by simp only [Function.comp_apply]
  have hchkBody : ComputableInPolyTime
      (fun q : (BoundedCarefulInstance × ℕ) × ℕ =>
        checkCoalition q.1.1 (buildUnfoldingTable q.1.1 q.1.2)
          (buildPunishData q.1.1 (buildUnfoldingTable q.1.1 q.1.2) q.1.2) q.1.2 q.2)
      (encPair encIn encUnary) encBool := by
    have hb := ComputableInPolyTime.fst encIn encUnary
    have hm : ComputableInPolyTime (fun q : (BoundedCarefulInstance × ℕ) × ℕ => q.2)
        (encPair encIn encUnary) encUnary := ComputableInPolyTime.snd encIn encUnary
    have hinst_q : ComputableInPolyTime (fun q : (BoundedCarefulInstance × ℕ) × ℕ => q.1.1)
        (encPair encIn encUnary) encBoundedCarefulInstance :=
      poly_congr (hinst.comp hb) fun _ => by simp only [Function.comp_apply]
    have hU_q : ComputableInPolyTime
        (fun q : (BoundedCarefulInstance × ℕ) × ℕ => buildUnfoldingTable q.1.1 q.1.2)
        (encPair encIn encUnary) encTableArena :=
      poly_congr (hU.comp hb) fun _ => by simp only [Function.comp_apply]
    have hpun_q : ComputableInPolyTime
        (fun q : (BoundedCarefulInstance × ℕ) × ℕ =>
          buildPunishData q.1.1 (buildUnfoldingTable q.1.1 q.1.2) q.1.2)
        (encPair encIn encUnary) encPunData :=
      poly_congr (hpun.comp hb) fun _ => by simp only [Function.comp_apply]
    have hpad_q : ComputableInPolyTime (fun q : (BoundedCarefulInstance × ℕ) × ℕ => q.1.2)
        (encPair encIn encUnary) encUnary :=
      poly_congr (hpad.comp hb) fun _ => by simp only [Function.comp_apply]
    exact poly_congr
      (computableInPolyTime_checkCoalition.comp
        (((hinst_q.prod hU_q).prod (hpun_q.prod hpad_q)).prod hm))
      fun _ => by simp only [Function.comp_apply]
  have hany := ComputableInPolyTime.anyWithInput
    (test := fun (p : BoundedCarefulInstance × ℕ) (wMask : ℕ) =>
      checkCoalition p.1 (buildUnfoldingTable p.1 p.2)
        (buildPunishData p.1 (buildUnfoldingTable p.1 p.2) p.2) p.2 wMask)
    (list := fun (p : BoundedCarefulInstance × ℕ) =>
      List.range (cappedPow 2 p.1.playerObjs.length p.2))
    hrangeCoal hchkBody
  have hres := ComputableInPolyTime.bool_and' hwf hany
  exact hres

/-- The padded decision procedure `decideBoundedCareful` runs in polytime in `(inst, pad)`. -/
theorem computableInPolyTime_decideBoundedCareful :
    ComputableInPolyTime (fun p : BoundedCarefulInstance × ℕ => decideBoundedCareful p.1 p.2)
      (encPair encBoundedCarefulInstance encUnary) encBool :=
  poly_congr computableInPolyTime_decideBoundedCareful_aux fun _ => rfl

/-! ### `2EXPTIME` Membership (Theorem 5, Upper Bound) -/

/-- **Theorem 5 (Upper Bound, `arXiv:2207.09707` Section 4)**: bounded careful cooperative rational
synthesis with LTL objectives (`BoundedCarefulLTL`) is in `2EXPTIME`. -/
theorem boundedCarefulLTL_mem_twoExpTime :
    BoundedCarefulLTL ∈ TwoExpTime encBoundedCarefulInstance := by
  have hmem := setOf_mem_TwoExpTime_of_computableInPolyTime_doublePad
    computableInPolyTime_decideBoundedCareful computableInPolyTime_padExponent
  have heq : {inst | decideBoundedCareful inst (2 ^ (2 ^ padExponent inst)) = true} =
      BoundedCarefulLTL := by
    ext inst
    exact decideBoundedCareful_eq_true_iff inst (2 ^ (2 ^ padExponent inst)) le_rfl
  rwa [heq] at hmem

end Papers.arxiv_2207_09707
