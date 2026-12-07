module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, Max von Hippel, Cristina
   Nita-Rotaru, "Automated Channel Fault Analysis with Tofu", arXiv:2605.01721,
   https://arxiv.org/abs/2605.01721. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01721.TokenLasso
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
import CslibFrontier.Foundations.Data.BitString.ShortWords

/-!
# PSPACE Membership of Explicit LTL Model Checking

This module proves genuine Turing-machine `Cslib.Complexity.PSPACE` membership for explicit
finite-state LTL model checking (`LTLModelCheckViolation` and `LTLModelCheckValid`) via Savitch's
algorithm (`Cslib.Reachability.exists_polyBounded_space_savitch`) and `PSPACE` closure under
polynomially bounded existential quantification (`Cslib.Complexity.setOf_exists_mem_PSPACE`).

## Main results

* `Papers.arxiv_2605_01721.computableInPolyTime_checkWellFormed`: polynomial-time check for
  `FinProcess.WellFormed`.
* `Papers.arxiv_2605_01721.ltlModelCheckViolation_mem_PSPACE`:
  `LTLModelCheckViolation ∈ Cslib.Complexity.PSPACE encMCInstance`.
* `Papers.arxiv_2605_01721.ltlModelCheckValid_mem_PSPACE`:
  `LTLModelCheckValid ∈ Cslib.Complexity.PSPACE encMCInstance`.
-/

public section

namespace Papers.arxiv_2605_01721

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: Polynomial-Time Certificates for the Product Breakpoint Checker -/

section PolyTimeChecker

/-- Prefix tokenization of LTL formulas is polynomial-time. -/
theorem tokens_polyTime :
    ComputableInPolyTime LTLFormula.tokens encLTL (encList encLTLToken) :=
  ComputableInPolyTime.of_eq fun φ => (encLTL_apply φ).symm

/-- Checking well-formedness of an explicit `FinProcess` is polynomial-time. -/
theorem computableInPolyTime_checkWellFormed :
    ComputableInPolyTime FinProcess.checkWellFormed encFinProcess encBool := by
  have hinit : ComputableInPolyTime
      (fun P : FinProcess => decide (P.init < P.labels.length)) encFinProcess encBool := by
    have h1 : ComputableInPolyTime (fun P : FinProcess => P.init) encFinProcess encNat :=
      encFinProcess_init_polyTime ComputableInPolyTime.id'
    have h2 : ComputableInPolyTime (fun P : FinProcess => P.labels.length) encFinProcess encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list (encList encNat)).comp
          (encFinProcess_labels_polyTime ComputableInPolyTime.id'))
    exact ComputableInPolyTime.binary_lt' h1 h2
  have hio : ComputableInPolyTime
      (fun P : FinProcess => P.inputs.all fun a => !P.outputs.contains a)
      encFinProcess encBool := by
    refine ComputableInPolyTime.allWith (encA := encNat) (encP := encFinProcess)
      (test := fun p : FinProcess × ℕ => !p.1.outputs.contains p.2)
      ?_ ComputableInPolyTime.id' (encFinProcess_inputs_polyTime ComputableInPolyTime.id')
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.contains
        (encFinProcess_outputs_polyTime (ComputableInPolyTime.fst encFinProcess encNat))
        (ComputableInPolyTime.snd encFinProcess encNat))
  have htr : ComputableInPolyTime
      (fun P : FinProcess => P.transitions.all fun t =>
        decide (t.1 < P.labels.length) &&
          decide (t.2.2 < P.labels.length) &&
          t.2.1.elim true (fun a => P.inputs.contains a || P.outputs.contains a))
      encFinProcess encBool := by
    let encTr : (ℕ × Option ℕ × ℕ) ↪ List Bool :=
      encPair encNat (encPair (encOption encNat) encNat)
    let encP : (FinProcess × (ℕ × Option ℕ × ℕ)) ↪ List Bool := encPair encFinProcess encTr
    refine ComputableInPolyTime.allWith (encA := encTr) (encP := encFinProcess)
      (test := fun p : FinProcess × (ℕ × Option ℕ × ℕ) =>
        decide (p.2.1 < p.1.labels.length) &&
          decide (p.2.2.2 < p.1.labels.length) &&
          p.2.2.1.elim true (fun a => p.1.inputs.contains a || p.1.outputs.contains a))
      ?_ ComputableInPolyTime.id' (encFinProcess_transitions_polyTime ComputableInPolyTime.id')
    have hp1 : ComputableInPolyTime (fun p : FinProcess × (ℕ × Option ℕ × ℕ) => p.1)
        encP encFinProcess := ComputableInPolyTime.fst encFinProcess encTr
    have hp2 : ComputableInPolyTime (fun p : FinProcess × (ℕ × Option ℕ × ℕ) => p.2)
        encP encTr := ComputableInPolyTime.snd encFinProcess encTr
    have hlen : ComputableInPolyTime
        (fun p : FinProcess × (ℕ × Option ℕ × ℕ) => p.1.labels.length) encP encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list (encList encNat)).comp
          (encFinProcess_labels_polyTime hp1))
    have ht1 : ComputableInPolyTime (fun p : FinProcess × (ℕ × Option ℕ × ℕ) => p.2.1)
        encP encNat := (ComputableInPolyTime.fst encNat _).comp hp2
    have ht2 : ComputableInPolyTime (fun p : FinProcess × (ℕ × Option ℕ × ℕ) => p.2.2)
        encP (encPair (encOption encNat) encNat) :=
      (ComputableInPolyTime.snd encNat _).comp hp2
    have hta : ComputableInPolyTime (fun p : FinProcess × (ℕ × Option ℕ × ℕ) => p.2.2.1)
        encP (encOption encNat) := (ComputableInPolyTime.fst (encOption encNat) encNat).comp ht2
    have hts2 : ComputableInPolyTime (fun p : FinProcess × (ℕ × Option ℕ × ℕ) => p.2.2.2)
        encP encNat := (ComputableInPolyTime.snd (encOption encNat) encNat).comp ht2
    have h1 := ComputableInPolyTime.binary_lt' ht1 hlen
    have h2 := ComputableInPolyTime.binary_lt' hts2 hlen
    have h3 : ComputableInPolyTime
        (fun p : FinProcess × (ℕ × Option ℕ × ℕ) =>
          p.2.2.1.elim true (fun a => p.1.inputs.contains a || p.1.outputs.contains a))
        encP encBool := by
      refine ComputableInPolyTime.optionElimWithInput hta (ComputableInPolyTime.const true) ?_
      have hpa := ComputableInPolyTime.fst encP encNat
      have ha := ComputableInPolyTime.snd encP encNat
      have hpin := encFinProcess_inputs_polyTime (hp1.comp hpa)
      have hpout := encFinProcess_outputs_polyTime (hp1.comp hpa)
      exact (ComputableInPolyTime.contains hpin ha).bool_or'
        (ComputableInPolyTime.contains hpout ha)
    exact (h1.bool_and' h2).bool_and' h3
  exact ((hinit.bool_and' hio).bool_and' htr).of_enc_eq fun _ => rfl

/-- Parameters for `initScanStep`: state labels, `X`-bits, and `U`-bits. -/
abbrev InitPar : Type := List ℕ × List Bool × List Bool
/-- Bit-string encoding of `InitPar`. -/
abbrev encInitPar : InitPar ↪ List Bool :=
  encPair (encList encNat) (encPair encBits encBits)
/-- Accumulator for `initScanStep`: subformula stack and validity flag. -/
abbrev InitAcc : Type := List Bool × Bool
/-- Bit-string encoding of `InitAcc`. -/
abbrev encInitAcc : InitAcc ↪ List Bool :=
  encPair (encList encBool) encBool
/-- Indexed reverse-order LTL token `(token, reverseIndex)`. -/
abbrev TokIdx : Type := (LTLKind × ℕ) × ℕ
/-- Bit-string encoding of `TokIdx`. -/
abbrev encTokIdx : TokIdx ↪ List Bool :=
  encPair encLTLToken encUnary

private theorem initScanStepAt_polyTime (k : LTLKind) :
    ComputableInPolyTime
      (fun q : (InitPar × InitAcc) × TokIdx =>
        initScanStepAt q.1.1.1 q.1.1.2.1 q.1.1.2.2 k q.2.1.2 q.2.2 q.1.2)
      (encPair (encPair encInitPar encInitAcc) encTokIdx) encInitAcc := by
  let encQ := encPair (encPair encInitPar encInitAcc) encTokIdx
  have h1 : ComputableInPolyTime (fun q : (InitPar × InitAcc) × TokIdx => q.1)
      encQ (encPair encInitPar encInitAcc) := ComputableInPolyTime.fst _ _
  have h2 : ComputableInPolyTime (fun q : (InitPar × InitAcc) × TokIdx => q.2)
      encQ encTokIdx := ComputableInPolyTime.snd _ _
  have hpar := (ComputableInPolyTime.fst encInitPar encInitAcc).comp h1
  have hacc := (ComputableInPolyTime.snd encInitPar encInitAcc).comp h1
  have hL := (ComputableInPolyTime.fst (encList encNat) (encPair encBits encBits)).comp hpar
  have hxu := (ComputableInPolyTime.snd (encList encNat) (encPair encBits encBits)).comp hpar
  have hx := (ComputableInPolyTime.fst encBits encBits).comp hxu
  have hu := (ComputableInPolyTime.snd encBits encBits).comp hxu
  have hst := (ComputableInPolyTime.fst (encList encBool) encBool).comp hacc
  have hok := (ComputableInPolyTime.snd (encList encBool) encBool).comp hacc
  have htok := (ComputableInPolyTime.fst encLTLToken encUnary).comp h2
  have hp := (ComputableInPolyTime.snd encLTLKind encNat).comp htok
  have hr := (ComputableInPolyTime.snd encLTLToken encUnary).comp h2
  have hxr := ComputableInPolyTime.bitsGetDWithInput hx hr false
  have hur := ComputableInPolyTime.bitsGetDWithInput hu hr false
  have hnxr := ComputableInPolyTime.bool_not.comp hxr
  have hnur := ComputableInPolyTime.bool_not.comp hur
  have htail := (ComputableInPolyTime.listTail encBool).comp hst
  have htail2 := (ComputableInPolyTime.listTail encBool).comp htail
  have hhd := ComputableInPolyTime.listHeadDWithInput hst (ComputableInPolyTime.const false)
  have hhd2 := ComputableInPolyTime.listHeadDWithInput htail (ComputableInPolyTime.const false)
  have hcons := ComputableInPolyTime.cons encBool
  cases k
  · -- top
    exact (hcons.comp ((ComputableInPolyTime.const true).prod hst)).prod
      ((hok.bool_and' hnxr).bool_and' hnur)
  · -- atom
    exact (hcons.comp ((ComputableInPolyTime.contains hL hp).prod hst)).prod
      ((hok.bool_and' hnxr).bool_and' hnur)
  · -- neg
    exact (hcons.comp ((ComputableInPolyTime.bool_not.comp hhd).prod htail)).prod
      ((hok.bool_and' hnxr).bool_and' hnur)
  · -- and
    exact (hcons.comp ((hhd.bool_and' hhd2).prod htail2)).prod
      ((hok.bool_and' hnxr).bool_and' hnur)
  · -- next
    exact (hcons.comp (hxr.prod htail)).prod (hok.bool_and' hnur)
  · -- untilTok
    exact (hcons.comp (hur.prod htail2)).prod (hok.bool_and' hnxr)

private theorem ltlKind_cases_polyTime {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {tag : α → LTLKind} {branch : LTLKind → α → β}
    (htag : ComputableInPolyTime tag encIn encLTLKind)
    (hbranch : ∀ k : LTLKind, ComputableInPolyTime (branch k) encIn encOut) :
    ComputableInPolyTime (fun x => branch (tag x) x) encIn encOut := by
  have h :=
    ComputableInPolyTime.ite (htag.decide_eq' (.const .top)) (hbranch .top) <|
    ComputableInPolyTime.ite (htag.decide_eq' (.const .atom)) (hbranch .atom) <|
    ComputableInPolyTime.ite (htag.decide_eq' (.const .neg)) (hbranch .neg) <|
    ComputableInPolyTime.ite (htag.decide_eq' (.const .and)) (hbranch .and) <|
    ComputableInPolyTime.ite (htag.decide_eq' (.const .next)) (hbranch .next) (hbranch .untilTok)
  refine h.of_enc_eq fun x => ?_
  cases tag x <;> rfl

/-- Testing that all bits in a bit-list are `false` is polynomial-time. -/
theorem bitsAllNot_polyTime {α : Type} {encIn : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f encIn encBits) :
    ComputableInPolyTime (fun x => (f x).all fun b => !b) encIn encBool :=
  ComputableInPolyTime.bitsAllWithInput (test := fun (_ : α) (b : Bool) => !b) hf
    (by simpa [Function.comp_def] using
      ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd encIn encBool))

/-- Single token-scan step `initScanStep` is polynomial-time. -/
theorem initScanStep_polyTime :
    ComputableInPolyTime
      (fun q : (InitPar × InitAcc) × TokIdx =>
        initScanStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair encInitPar encInitAcc) encTokIdx) encInitAcc := by
  have htag : ComputableInPolyTime (fun q : (InitPar × InitAcc) × TokIdx => q.2.1.1)
      (encPair (encPair encInitPar encInitAcc) encTokIdx) encLTLKind :=
    (ComputableInPolyTime.fst encLTLKind encNat).comp
      ((ComputableInPolyTime.fst encLTLToken encUnary).comp (ComputableInPolyTime.snd _ _))
  exact ltlKind_cases_polyTime
    (tag := fun q : (InitPar × InitAcc) × TokIdx => q.2.1.1)
    (branch := fun k q => initScanStepAt q.1.1.1 q.1.1.2.1 q.1.1.2.2 k q.2.1.2 q.2.2 q.1.2)
    htag initScanStepAt_polyTime

private lemma length_encList_encBool (l : List Bool) :
    (encList encBool l).length = 3 * l.length := by
  induction l with
  | nil => simp [encList_nil]
  | cons b l ih =>
    simp only [encList_cons, List.length_append, length_frame, encBool_apply,
      List.length_cons, List.length_nil, ih]
    omega

/-- Encoded `InitAcc` grows by at most 6 bits per `initScanStep`. -/
theorem length_initScanStep_le (L : List ℕ) (x u : List Bool) (acc : InitAcc)
    (item : TokIdx) :
    (encInitAcc (initScanStep L x u acc item)).length ≤ (encInitAcc acc).length + 6 := by
  have hst := length_initScanStep_fst_le L x u acc item
  simp only [encInitAcc, length_encPair, length_encList_encBool, encBool_apply,
    List.length_singleton]
  omega

private theorem initScanFold_polyTime :
    ComputableInPolyTime
      (fun q : MCInstance × ProdCfg =>
        (q.1.2.tokens.reverse.zipIdx).foldl
          (initScanStep (q.1.1.labels.getD q.2.stateIdx []) q.2.xBits q.2.uBits)
          ([], true))
      (encPair encMCInstance encProdCfg) encInitAcc := by
  let encQ := encPair encMCInstance encProdCfg
  have hI := ComputableInPolyTime.fst encMCInstance encProdCfg
  have hc := ComputableInPolyTime.snd encMCInstance encProdCfg
  have hP := (ComputableInPolyTime.fst encFinProcess encLTL).comp hI
  have hφ := (ComputableInPolyTime.snd encFinProcess encLTL).comp hI
  have hL : ComputableInPolyTime
      (fun q : MCInstance × ProdCfg => q.1.1.labels.getD q.2.stateIdx [])
      encQ (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput (encFinProcess_labels_polyTime hP)
      (encProdCfg_stateIdx_polyTime hc) []
  have hpar : ComputableInPolyTime
      (fun q : MCInstance × ProdCfg =>
        (q.1.1.labels.getD q.2.stateIdx [], q.2.xBits, q.2.uBits))
      encQ encInitPar :=
    hL.prod ((encProdCfg_xBits_polyTime hc).prod (encProdCfg_uBits_polyTime hc))
  have hlist : ComputableInPolyTime
      (fun q : MCInstance × ProdCfg => q.1.2.tokens.reverse.zipIdx)
      encQ (encList encTokIdx) :=
    (ComputableInPolyTime.zipIdx encLTLToken).comp
      ((ComputableInPolyTime.listReverse encLTLToken).comp (tokens_polyTime.comp hφ))
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encTokIdx) (encL := encList encTokIdx) (encP := encInitPar) (encB := encInitAcc)
    (step := fun p acc item => initScanStep p.1 p.2.1 p.2.2 acc item)
    hpar hlist (ComputableInPolyTime.const ([], true)) initScanStep_polyTime
    (growth := fun _ => 6) (PolyBounded.const 6)
    fun _ acc item _ => length_initScanStep_le _ _ _ acc item
  exact hfold.of_enc_eq fun _ => rfl

/-- Parameters for `scanStep`: label pair, configuration pair, and `dEmpty` flag. -/
abbrev ScanPar : Type := (List ℕ × List ℕ) × (ProdCfg × ProdCfg) × Bool
/-- Bit-string encoding of `ScanPar`. -/
abbrev encScanPar : ScanPar ↪ List Bool :=
  encPair (encPair (encList encNat) (encList encNat))
    (encPair (encPair encProdCfg encProdCfg) encBool)
/-- Accumulator for `scanStep`: two subformula evaluation stacks and validity flag. -/
abbrev ScanAcc : Type := List Bool × List Bool × Bool
/-- Bit-string encoding of `ScanAcc`. -/
abbrev encScanAcc : ScanAcc ↪ List Bool :=
  encPair (encList encBool) (encPair (encList encBool) encBool)

private theorem scanStepAt_polyTime (k : LTLKind) :
    ComputableInPolyTime
      (fun q : (ScanPar × ScanAcc) × TokIdx =>
        let p := q.1.1
        scanStepAt p.1.1 p.1.2 p.2.1.1.xBits p.2.1.1.uBits p.2.1.1.dBits
          p.2.1.2.xBits p.2.1.2.uBits p.2.1.2.dBits p.2.2 k q.2.1.2 q.2.2 q.1.2)
      (encPair (encPair encScanPar encScanAcc) encTokIdx) encScanAcc := by
  let encQ := encPair (encPair encScanPar encScanAcc) encTokIdx
  have h1 := ComputableInPolyTime.fst (encPair encScanPar encScanAcc) encTokIdx
  have h2 := ComputableInPolyTime.snd (encPair encScanPar encScanAcc) encTokIdx
  have hpar := (ComputableInPolyTime.fst encScanPar encScanAcc).comp h1
  have hacc := (ComputableInPolyTime.snd encScanPar encScanAcc).comp h1
  have hLL := (ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat)) _).comp hpar
  have hL := (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp hLL
  have hL' := (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp hLL
  have hcd := (ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat)) _).comp hpar
  have hcc := (ComputableInPolyTime.fst (encPair encProdCfg encProdCfg) encBool).comp hcd
  have hdE := (ComputableInPolyTime.snd (encPair encProdCfg encProdCfg) encBool).comp hcd
  have hc := (ComputableInPolyTime.fst encProdCfg encProdCfg).comp hcc
  have hc' := (ComputableInPolyTime.snd encProdCfg encProdCfg).comp hcc
  have hst₁ := (ComputableInPolyTime.fst (encList encBool) _).comp hacc
  have hst₂ok := (ComputableInPolyTime.snd (encList encBool) _).comp hacc
  have hst₂ := (ComputableInPolyTime.fst (encList encBool) encBool).comp hst₂ok
  have hok := (ComputableInPolyTime.snd (encList encBool) encBool).comp hst₂ok
  have htok := (ComputableInPolyTime.fst encLTLToken encUnary).comp h2
  have hp := (ComputableInPolyTime.snd encLTLKind encNat).comp htok
  have hr := (ComputableInPolyTime.snd encLTLToken encUnary).comp h2
  have hxr := ComputableInPolyTime.bitsGetDWithInput (encProdCfg_xBits_polyTime hc) hr false
  have hur := ComputableInPolyTime.bitsGetDWithInput (encProdCfg_uBits_polyTime hc) hr false
  have hdr := ComputableInPolyTime.bitsGetDWithInput (encProdCfg_dBits_polyTime hc) hr false
  have hxr' := ComputableInPolyTime.bitsGetDWithInput (encProdCfg_xBits_polyTime hc') hr false
  have hur' := ComputableInPolyTime.bitsGetDWithInput (encProdCfg_uBits_polyTime hc') hr false
  have hdr' := ComputableInPolyTime.bitsGetDWithInput (encProdCfg_dBits_polyTime hc') hr false
  have hnxr := ComputableInPolyTime.bool_not.comp hxr
  have hnur := ComputableInPolyTime.bool_not.comp hur
  have hndr := ComputableInPolyTime.bool_not.comp hdr
  have hnxr' := ComputableInPolyTime.bool_not.comp hxr'
  have hnur' := ComputableInPolyTime.bool_not.comp hur'
  have hndr' := ComputableInPolyTime.bool_not.comp hdr'
  have hzeroAll :=
    (((((hok.bool_and' hnxr).bool_and' hnur).bool_and' hndr).bool_and' hnxr').bool_and'
      hnur').bool_and' hndr'
  have htail₁ := (ComputableInPolyTime.listTail encBool).comp hst₁
  have htail₁₂ := (ComputableInPolyTime.listTail encBool).comp htail₁
  have htail₂ := (ComputableInPolyTime.listTail encBool).comp hst₂
  have htail₂₂ := (ComputableInPolyTime.listTail encBool).comp htail₂
  have hhd₁ := ComputableInPolyTime.listHeadDWithInput hst₁ (ComputableInPolyTime.const false)
  have hhd₁₂ := ComputableInPolyTime.listHeadDWithInput htail₁ (ComputableInPolyTime.const false)
  have hhd₂ := ComputableInPolyTime.listHeadDWithInput hst₂ (ComputableInPolyTime.const false)
  have hhd₂₂ := ComputableInPolyTime.listHeadDWithInput htail₂ (ComputableInPolyTime.const false)
  have hcons := ComputableInPolyTime.cons encBool
  cases k
  · -- top
    exact (hcons.comp ((ComputableInPolyTime.const true).prod hst₁)).prod
      ((hcons.comp ((ComputableInPolyTime.const true).prod hst₂)).prod hzeroAll)
  · -- atom
    exact (hcons.comp ((ComputableInPolyTime.contains hL hp).prod hst₁)).prod
      ((hcons.comp ((ComputableInPolyTime.contains hL' hp).prod hst₂)).prod hzeroAll)
  · -- neg
    exact (hcons.comp ((ComputableInPolyTime.bool_not.comp hhd₁).prod htail₁)).prod
      ((hcons.comp ((ComputableInPolyTime.bool_not.comp hhd₂).prod htail₂)).prod hzeroAll)
  · -- and
    exact (hcons.comp ((hhd₁.bool_and' hhd₁₂).prod htail₁₂)).prod
      ((hcons.comp ((hhd₂.bool_and' hhd₂₂).prod htail₂₂)).prod hzeroAll)
  · -- next
    have heq := ComputableInPolyTime.beq hxr hhd₂
    have hokN :=
      ((((hok.bool_and' heq).bool_and' hnur).bool_and' hndr).bool_and' hnur').bool_and' hndr'
    exact (hcons.comp (hxr.prod htail₁)).prod ((hcons.comp (hxr'.prod htail₂)).prod hokN)
  · -- untilTok
    have hunf := ComputableInPolyTime.beq hur (hhd₁₂.bool_or' (hhd₁.bool_and' hur'))
    have hdebtRhs := ComputableInPolyTime.ite hdE hur'
      (hdr.bool_and' (ComputableInPolyTime.bool_not.comp hhd₁₂))
    have hdebt := ComputableInPolyTime.beq hdr' hdebtRhs
    have hokU := (((hok.bool_and' hnxr).bool_and' hnxr').bool_and' hunf).bool_and' hdebt
    exact (hcons.comp (hur.prod htail₁₂)).prod ((hcons.comp (hur'.prod htail₂₂)).prod hokU)

/-- Single token-scan step `scanStep` is polynomial-time. -/
theorem scanStep_polyTime :
    ComputableInPolyTime
      (fun q : (ScanPar × ScanAcc) × TokIdx =>
        let p := q.1.1
        scanStep p.1.1 p.1.2 p.2.1.1.xBits p.2.1.1.uBits p.2.1.1.dBits
          p.2.1.2.xBits p.2.1.2.uBits p.2.1.2.dBits p.2.2 q.1.2 q.2)
      (encPair (encPair encScanPar encScanAcc) encTokIdx) encScanAcc := by
  have htag : ComputableInPolyTime (fun q : (ScanPar × ScanAcc) × TokIdx => q.2.1.1)
      (encPair (encPair encScanPar encScanAcc) encTokIdx) encLTLKind :=
    (ComputableInPolyTime.fst encLTLKind encNat).comp
      ((ComputableInPolyTime.fst encLTLToken encUnary).comp (ComputableInPolyTime.snd _ _))
  exact ltlKind_cases_polyTime
    (tag := fun q : (ScanPar × ScanAcc) × TokIdx => q.2.1.1)
    (branch := fun k q =>
      let p := q.1.1
      scanStepAt p.1.1 p.1.2 p.2.1.1.xBits p.2.1.1.uBits p.2.1.1.dBits
        p.2.1.2.xBits p.2.1.2.uBits p.2.1.2.dBits p.2.2 k q.2.1.2 q.2.2 q.1.2)
    htag scanStepAt_polyTime

/-- Encoded `ScanAcc` grows by at most 12 bits per `scanStep`. -/
theorem length_scanStep_le (L L' : List ℕ) (x u d x' u' d' : List Bool) (dEmpty : Bool)
    (acc : ScanAcc) (item : TokIdx) :
    (encScanAcc (scanStep L L' x u d x' u' d' dEmpty acc item)).length ≤
      (encScanAcc acc).length + 12 := by
  have h1 := length_scanStep_fst_le L L' x u d x' u' d' dEmpty acc item
  have h2 := length_scanStep_snd_fst_le L L' x u d x' u' d' dEmpty acc item
  simp only [encScanAcc, length_encPair, length_encList_encBool, encBool_apply,
    List.length_singleton]
  omega

private abbrev StepArgs : Type := MCInstance × ProdCfg × ProdCfg
private abbrev encStepArgs : StepArgs ↪ List Bool :=
  encPair encMCInstance (encPair encProdCfg encProdCfg)

private theorem scanFold_polyTime :
    ComputableInPolyTime
      (fun q : StepArgs =>
        let P := q.1.1
        let φ := q.1.2
        let c := q.2.1
        let c' := q.2.2
        (φ.tokens.reverse.zipIdx).foldl
          (scanStep
            (P.labels.getD c.stateIdx []) (P.labels.getD c'.stateIdx [])
            c.xBits c.uBits c.dBits c'.xBits c'.uBits c'.dBits (c.dBits.all fun b => !b))
          ([], [], true))
      encStepArgs encScanAcc := by
  have hI := ComputableInPolyTime.fst encMCInstance (encPair encProdCfg encProdCfg)
  have hcc := ComputableInPolyTime.snd encMCInstance (encPair encProdCfg encProdCfg)
  have hP := (ComputableInPolyTime.fst encFinProcess encLTL).comp hI
  have hφ := (ComputableInPolyTime.snd encFinProcess encLTL).comp hI
  have hc := (ComputableInPolyTime.fst encProdCfg encProdCfg).comp hcc
  have hc' := (ComputableInPolyTime.snd encProdCfg encProdCfg).comp hcc
  have hLbls := encFinProcess_labels_polyTime hP
  have hL := ComputableInPolyTime.listGetDWithInput hLbls (encProdCfg_stateIdx_polyTime hc) []
  have hL' := ComputableInPolyTime.listGetDWithInput hLbls (encProdCfg_stateIdx_polyTime hc') []
  have hdE := bitsAllNot_polyTime (encProdCfg_dBits_polyTime hc)
  have hpar : ComputableInPolyTime
      (fun q : StepArgs =>
        ((q.1.1.labels.getD q.2.1.stateIdx [], q.1.1.labels.getD q.2.2.stateIdx []),
          (q.2.1, q.2.2), q.2.1.dBits.all fun b => !b))
      encStepArgs encScanPar :=
    (hL.prod hL').prod (hcc.prod hdE)
  have hlist : ComputableInPolyTime
      (fun q : StepArgs => q.1.2.tokens.reverse.zipIdx)
      encStepArgs (encList encTokIdx) :=
    (ComputableInPolyTime.zipIdx encLTLToken).comp
      ((ComputableInPolyTime.listReverse encLTLToken).comp (tokens_polyTime.comp hφ))
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encTokIdx) (encL := encList encTokIdx) (encP := encScanPar) (encB := encScanAcc)
    (step := fun p acc item =>
      scanStep p.1.1 p.1.2 p.2.1.1.xBits p.2.1.1.uBits p.2.1.1.dBits
        p.2.1.2.xBits p.2.1.2.uBits p.2.1.2.dBits p.2.2 acc item)
    hpar hlist (ComputableInPolyTime.const ([], [], true)) scanStep_polyTime
    (growth := fun _ => 12) (PolyBounded.const 12)
    fun _ acc item _ => length_scanStep_le _ _ _ _ _ _ _ _ _ acc item
  exact hfold.of_enc_eq fun _ => rfl

private theorem isAcceptCfg_polyTime :
    ComputableInPolyTime (fun q : MCInstance × ProdCfg => isAcceptCfg q.1 q.2)
      (encPair encMCInstance encProdCfg) encBool := by
  let encQ := encPair encMCInstance encProdCfg
  have hI := ComputableInPolyTime.fst encMCInstance encProdCfg
  have hc := ComputableInPolyTime.snd encMCInstance encProdCfg
  have hP := (ComputableInPolyTime.fst encFinProcess encLTL).comp hI
  have hφ := (ComputableInPolyTime.snd encFinProcess encLTL).comp hI
  have hN := (ComputableInPolyTime.length_list encLTLToken).comp (tokens_polyTime.comp hφ)
  have hLblLen := (ComputableInPolyTime.length_list (encList encNat)).comp
    (encFinProcess_labels_polyTime hP)
  have h1 := ComputableInPolyTime.bool_not.comp (encProdCfg_isInit_polyTime hc)
  have h2 := ComputableInPolyTime.unary_lt' (encProdCfg_stateIdx_polyTime hc) hLblLen
  have h3 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encProdCfg_xBits_polyTime hc)) hN
  have h4 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encProdCfg_uBits_polyTime hc)) hN
  have h5 := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encProdCfg_dBits_polyTime hc)) hN
  have h6 := bitsAllNot_polyTime (encProdCfg_dBits_polyTime hc)
  exact (((((h1.bool_and' h2).bool_and' h3).bool_and' h4).bool_and' h5).bool_and' h6).of_enc_eq
    fun _ => rfl

private theorem checkProdStep_polyTime :
    ComputableInPolyTime (fun q : StepArgs => checkProdStep q.1 q.2.1 q.2.2)
      encStepArgs encBool := by
  have hI := ComputableInPolyTime.fst encMCInstance (encPair encProdCfg encProdCfg)
  have hcc := ComputableInPolyTime.snd encMCInstance (encPair encProdCfg encProdCfg)
  have hP := (ComputableInPolyTime.fst encFinProcess encLTL).comp hI
  have hφ := (ComputableInPolyTime.snd encFinProcess encLTL).comp hI
  have hc := (ComputableInPolyTime.fst encProdCfg encProdCfg).comp hcc
  have hc' := (ComputableInPolyTime.snd encProdCfg encProdCfg).comp hcc
  have hN := (ComputableInPolyTime.length_list encLTLToken).comp (tokens_polyTime.comp hφ)
  have hLblLen := (ComputableInPolyTime.length_list (encList encNat)).comp
    (encFinProcess_labels_polyTime hP)
  have hInit := encFinProcess_init_polyTime hP
  have hNotInit' := ComputableInPolyTime.bool_not.comp (encProdCfg_isInit_polyTime hc')
  have hxLen := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encProdCfg_xBits_polyTime hc)) hN
  have huLen := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encProdCfg_uBits_polyTime hc)) hN
  have hdLen := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encProdCfg_dBits_polyTime hc)) hN
  have hxLen' := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encProdCfg_xBits_polyTime hc')) hN
  have huLen' := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encProdCfg_uBits_polyTime hc')) hN
  have hdLen' := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits.comp (encProdCfg_dBits_polyTime hc')) hN
  -- Branch 1: `c.isInit = true`
  have hEq0 := ComputableInPolyTime.decide_eq' hc (ComputableInPolyTime.const initCfg)
  have hInitEq := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.unary_to_binary.comp (encProdCfg_stateIdx_polyTime hc')) hInit
  have hInitLt := ComputableInPolyTime.binary_lt' hInit
    (ComputableInPolyTime.unary_to_binary.comp hLblLen)
  have hdE' := bitsAllNot_polyTime (encProdCfg_dBits_polyTime hc')
  have hInitFold := initScanFold_polyTime.comp (hI.prod hc')
  have hInitOk := ((ComputableInPolyTime.snd (encList encBool) encBool).comp hInitFold).bool_and'
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.listHeadDWithInput
        ((ComputableInPolyTime.fst (encList encBool) encBool).comp hInitFold)
        (ComputableInPolyTime.const false)))
  have hBranch1 :=
    (((((((hEq0.bool_and' hNotInit').bool_and' hInitEq).bool_and' hInitLt).bool_and'
      hxLen').bool_and' huLen').bool_and' hdLen').bool_and' hdE').bool_and' hInitOk
  -- Branch 2: `c.isInit = false`
  have hsLt := ComputableInPolyTime.unary_lt' (encProdCfg_stateIdx_polyTime hc) hLblLen
  have hsLt' := ComputableInPolyTime.unary_lt' (encProdCfg_stateIdx_polyTime hc') hLblLen
  have hTrAny : ComputableInPolyTime
      (fun q : StepArgs =>
        q.1.1.transitions.any fun t =>
          decide (t.1 = q.2.1.stateIdx) && decide (t.2.2 = q.2.2.stateIdx))
      encStepArgs encBool := by
    let encTr : (ℕ × Option ℕ × ℕ) ↪ List Bool :=
      encPair encNat (encPair (encOption encNat) encNat)
    let encQ := encPair encStepArgs encTr
    refine ComputableInPolyTime.anyWith (encA := encTr) (encP := encStepArgs)
      (test := fun p : StepArgs × (ℕ × Option ℕ × ℕ) =>
        decide (p.2.1 = p.1.2.1.stateIdx) && decide (p.2.2.2 = p.1.2.2.stateIdx))
      ?_ ComputableInPolyTime.id' (encFinProcess_transitions_polyTime hP)
    have hp1 := ComputableInPolyTime.fst encStepArgs encTr
    have hp2 := ComputableInPolyTime.snd encStepArgs encTr
    have ht1 := (ComputableInPolyTime.fst encNat _).comp hp2
    have ht2 := (ComputableInPolyTime.snd (encOption encNat) encNat).comp
      ((ComputableInPolyTime.snd encNat _).comp hp2)
    have h1 := ComputableInPolyTime.decide_eq' ht1
      (ComputableInPolyTime.unary_to_binary.comp ((encProdCfg_stateIdx_polyTime hc).comp hp1))
    have h2 := ComputableInPolyTime.decide_eq' ht2
      (ComputableInPolyTime.unary_to_binary.comp ((encProdCfg_stateIdx_polyTime hc').comp hp1))
    exact h1.bool_and' h2
  have hScanOk : ComputableInPolyTime
      (fun q : StepArgs =>
        ((q.1.2.tokens.reverse.zipIdx).foldl
          (scanStep
            (q.1.1.labels.getD q.2.1.stateIdx []) (q.1.1.labels.getD q.2.2.stateIdx [])
            q.2.1.xBits q.2.1.uBits q.2.1.dBits
            q.2.2.xBits q.2.2.uBits q.2.2.dBits (q.2.1.dBits.all fun b => !b))
          ([], [], true)).2.2)
      encStepArgs encBool :=
    (ComputableInPolyTime.snd (encList encBool) encBool).comp
      ((ComputableInPolyTime.snd (encList encBool) (encPair (encList encBool) encBool)).comp
        scanFold_polyTime)
  have hBranch2 :=
    (((((((((hNotInit'.bool_and' hsLt).bool_and' hsLt').bool_and' hTrAny).bool_and'
      hxLen).bool_and' huLen).bool_and' hdLen).bool_and' hxLen').bool_and' huLen').bool_and'
      hdLen').bool_and' hScanOk
  exact (ComputableInPolyTime.ite (encProdCfg_isInit_polyTime hc) hBranch1 hBranch2).of_enc_eq
    fun _ => rfl

end PolyTimeChecker

/-! ### Part 2: `PSPACE` Membership of LTL Model Checking via Savitch's Algorithm -/

section LTLModelCheckPSPACE

private def prodCfgDecoder : Decoder encProdCfg :=
  (Decoder.pair Decoder.bool
    (Decoder.pair Decoder.unary
      (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)))).map
    (fun t => ProdCfg.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
    (fun c => (c.isInit, c.stateIdx, c.xBits, c.uBits, c.dBits))
    (fun c => by cases c; rfl)
    (fun _ => rfl)

private def decodeCfg (w : List Bool) : ProdCfg :=
  prodCfgDecoder.decode (unframe w)

private def cfgWidth (I : MCInstance) : ℕ :=
  2 * cfgBudget I + 1

private def cfgWord (I : MCInstance) (c : ProdCfg) : List Bool :=
  Cslib.BitString.padWord (cfgBudget I) (encProdCfg c)

/-- Truncate or zero-pad a bit-string to exact width `w`. -/
@[expose] def fitWidth (w : ℕ) (bs : List Bool) : List Bool :=
  bs.take w ++ List.replicate (w - bs.length) false

/-- Length of `fitWidth w bs` equals `w`. -/
theorem length_fitWidth (w : ℕ) (bs : List Bool) : (fitWidth w bs).length = w := by
  simp only [fitWidth, List.length_append, List.length_take, List.length_replicate]
  omega

/-- `fitWidth w bs = bs` whenever `bs.length = w`. -/
theorem fitWidth_of_length_eq {w : ℕ} {bs : List Bool} (h : bs.length = w) :
    fitWidth w bs = bs := by
  simp [fitWidth, h]

private theorem decodeCfg_cfgWord (I : MCInstance) (c : ProdCfg) :
    decodeCfg (cfgWord I c) = c := by
  simp only [decodeCfg, cfgWord, Cslib.BitString.padWord, unframe_frame_append,
    prodCfgDecoder.decode_enc]

private theorem length_cfgWord {I : MCInstance} {c : ProdCfg}
    (hb : (encProdCfg c).length ≤ cfgBudget I) :
    (cfgWord I c).length = cfgWidth I := by
  simp only [cfgWord, cfgWidth, Cslib.BitString.length_padWord hb]

private def wordEdge (I : MCInstance) (a b : List Bool) : Bool :=
  decide (a = cfgWord I (decodeCfg a)) &&
    decide (b = cfgWord I (decodeCfg b)) &&
    checkProdStep I (decodeCfg a) (decodeCfg b)

private def cycleEdge (I : MCInstance) (a b : List Bool) : Bool :=
  !a.isEmpty && b.headD false && wordEdge I a.tail b.tail

private def WordStep (I : MCInstance) (a b : List Bool) : Prop :=
  a.length = cfgWidth I ∧ b.length = cfgWidth I ∧ wordEdge I a b = true

private def CycleStep (I : MCInstance) (a b : List Bool) : Prop :=
  a.length = cfgWidth I + 1 ∧ b.length = cfgWidth I + 1 ∧ cycleEdge I a b = true

private theorem wordEdge_cfgWord_iff (I : MCInstance) (c : ProdCfg) (b : List Bool) :
    wordEdge I (cfgWord I c) b = true ↔
      ∃ c', b = cfgWord I c' ∧ checkProdStep I c c' = true := by
  simp only [wordEdge, decodeCfg_cfgWord, decide_true, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hb, hs⟩
    exact ⟨decodeCfg b, hb, hs⟩
  · rintro ⟨c', rfl, hs⟩
    rw [decodeCfg_cfgWord]
    exact ⟨rfl, hs⟩

private theorem wordStep_cfgWord_iff (I : MCInstance) {c : ProdCfg}
    (hc : (encProdCfg c).length ≤ cfgBudget I) (b : List Bool) :
    WordStep I (cfgWord I c) b ↔
      ∃ c', b = cfgWord I c' ∧ checkProdStep I c c' = true := by
  constructor
  · intro h
    exact (wordEdge_cfgWord_iff I c b).mp h.2.2
  · rintro ⟨c', rfl, hs⟩
    exact ⟨length_cfgWord hc, length_cfgWord (length_encProdCfg_le_of_step hs).2,
      (wordEdge_cfgWord_iff I c _).mpr ⟨c', rfl, hs⟩⟩

private theorem reflTransGen_wordStep_iff (I : MCInstance) {c : ProdCfg}
    (hc : (encProdCfg c).length ≤ cfgBudget I) (w : List Bool) :
    Relation.ReflTransGen (WordStep I) (cfgWord I c) w ↔
      ∃ c', w = cfgWord I c' ∧
        Relation.ReflTransGen (fun a b => checkProdStep I a b = true) c c' := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨c, rfl, .refl⟩
    | @tail a b _ hab ih =>
      obtain ⟨c₁, rfl, hrc₁⟩ := ih
      have hc₁ : (encProdCfg c₁).length ≤ cfgBudget I := by
        cases hrc₁ with
        | refl => exact hc
        | tail _ hstep => exact (length_encProdCfg_le_of_step hstep).2
      obtain ⟨c₂, rfl, hstep⟩ := (wordStep_cfgWord_iff I hc₁ b).mp hab
      exact ⟨c₂, rfl, hrc₁.tail hstep⟩
  · rintro ⟨c', rfl, hr⟩
    induction hr with
    | refl => exact .refl
    | @tail c₁ c₂ hpre hstep ih =>
      have hc₁ : (encProdCfg c₁).length ≤ cfgBudget I := by
        cases hpre with
        | refl => exact hc
        | tail _ hs => exact (length_encProdCfg_le_of_step hs).2
      exact ih.tail ((wordStep_cfgWord_iff I hc₁ _).mpr ⟨c₂, rfl, hstep⟩)

private theorem transGen_wordStep_iff (I : MCInstance) {c : ProdCfg}
    (hc : (encProdCfg c).length ≤ cfgBudget I) :
    Relation.TransGen (WordStep I) (cfgWord I c) (cfgWord I c) ↔
      Relation.TransGen (fun a b => checkProdStep I a b = true) c c := by
  constructor
  · intro ht
    cases ht with
    | single h1 =>
      obtain ⟨c', heq, hstep⟩ := (wordStep_cfgWord_iff I hc _).mp h1
      have : c' = c := by
        have h := congrArg decodeCfg heq
        simpa only [decodeCfg_cfgWord] using h.symm
      subst this
      exact .single hstep
    | @tail b _ hcb hbc =>
      obtain ⟨c₁, rfl, hrc₁⟩ :=
        (reflTransGen_wordStep_iff I hc b).mp (Relation.TransGen.to_reflTransGen hcb)
      have hc₁ : (encProdCfg c₁).length ≤ cfgBudget I := by
        cases hrc₁ with
        | refl => exact hc
        | tail _ hs => exact (length_encProdCfg_le_of_step hs).2
      obtain ⟨c₂, heq, hstep⟩ := (wordStep_cfgWord_iff I hc₁ _).mp hbc
      have : c₂ = c := by
        have h := congrArg decodeCfg heq
        simpa only [decodeCfg_cfgWord] using h.symm
      subst this
      exact Relation.TransGen.tail' hrc₁ hstep
  · intro ht
    cases ht with
    | single hstep =>
      exact .single ((wordStep_cfgWord_iff I hc _).mpr ⟨c, rfl, hstep⟩)
    | @tail c₁ _ hpre hstep =>
      have hrt := (reflTransGen_wordStep_iff I hc (cfgWord I c₁)).mpr
        ⟨c₁, rfl, hpre.to_reflTransGen⟩
      have hc₁ : (encProdCfg c₁).length ≤ cfgBudget I := by
        cases hpre with
        | single hs => exact (length_encProdCfg_le_of_step hs).2
        | tail _ hs => exact (length_encProdCfg_le_of_step hs).2
      exact Relation.TransGen.tail' hrt ((wordStep_cfgWord_iff I hc₁ _).mpr ⟨c, rfl, hstep⟩)

private theorem cycleStep_iff (I : MCInstance) (u v : List Bool) :
    CycleStep I u v ↔
      ∃ (f : Bool) (a b : List Bool),
        u = f :: a ∧ v = true :: b ∧ WordStep I a b := by
  constructor
  · rintro ⟨hu, hv, hedge⟩
    cases u with
    | nil => simp [cycleEdge] at hedge
    | cons f a =>
      cases v with
      | nil => simp [cycleEdge] at hedge
      | cons g b =>
        simp only [cycleEdge, List.isEmpty_cons, Bool.not_false, List.headD_cons, Bool.true_and,
          List.tail_cons, Bool.and_eq_true] at hedge
        rcases hedge with ⟨rfl, hw⟩
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
        exact ⟨f, a, b, rfl, rfl, hu, hv, hw⟩
  · rintro ⟨f, a, b, rfl, rfl, ha, hb, hw⟩
    refine ⟨by simp [ha], by simp [hb], ?_⟩
    simp [cycleEdge, hw]

private theorem reflTransGen_cycleStep_iff (I : MCInstance) (w : List Bool) :
    Relation.ReflTransGen (CycleStep I) (false :: w) (true :: w) ↔
      Relation.TransGen (WordStep I) w w := by
  have hlift : ∀ a b, Relation.ReflTransGen (WordStep I) a b →
      Relation.ReflTransGen (CycleStep I) (true :: a) (true :: b) := by
    intro a b hr
    induction hr with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      exact ih.tail ((cycleStep_iff I _ _).mpr ⟨true, x, y, rfl, rfl, hxy⟩)
  have hproj : ∀ u v, Relation.ReflTransGen (CycleStep I) (true :: u) v →
      ∃ b, v = true :: b ∧ Relation.ReflTransGen (WordStep I) u b := by
    intro u v hr
    induction hr with
    | refl => exact ⟨u, rfl, .refl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨b₁, rfl, hrb₁⟩ := ih
      obtain ⟨f, a, b₂, hx, rfl, hab⟩ := (cycleStep_iff I _ _).mp hxy
      cases hx
      exact ⟨b₂, rfl, hrb₁.tail hab⟩
  constructor
  · intro hr
    rcases Relation.ReflTransGen.cases_head hr with heq | ⟨y, hstep, hrest⟩
    · cases heq
    · obtain ⟨f, a, b₁, hu, rfl, hwb₁⟩ := (cycleStep_iff I _ _).mp hstep
      cases hu
      obtain ⟨b₂, heq, hrb⟩ := hproj b₁ (true :: w) hrest
      cases heq
      exact Relation.TransGen.head' hwb₁ hrb
  · intro ht
    have hhead : ∃ b₁, WordStep I w b₁ ∧ Relation.ReflTransGen (WordStep I) b₁ w := by
      exact Relation.TransGen.head'_iff.mp ht
    obtain ⟨b₁, hwb₁, hb₁w⟩ := hhead
    exact Relation.ReflTransGen.head
      ((cycleStep_iff I _ _).mpr ⟨false, w, b₁, rfl, rfl, hwb₁⟩)
      (hlift b₁ w hb₁w)

private theorem savitch_wordEdge_iff (I : MCInstance) {u v : List Bool}
    (hu : u.length = cfgWidth I) (hv : v.length = cfgWidth I) :
    Cslib.Reachability.savitch (wordEdge I) (cfgWidth I) (cfgWidth I) u v = true ↔
      Relation.ReflTransGen (WordStep I) u v := by
  have hcard : {word | Relation.ReflTransGen (WordStep I) u word}.encard ≤ 2 ^ cfgWidth I + 1 :=
    (Set.encard_le_encard fun word hword => by
      induction hword with | refl => exact hu | tail _ hs _ => exact hs.2.1).trans
      ((Cslib.BitString.encard_setOf_length_eq _).le.trans le_self_add)
  rw [Cslib.Reachability.savitch_iff hu hv]
  exact (Relation.reflTransGen_iff_relatesWithinSteps_of_encard_le hcard).symm

private theorem savitch_cycleEdge_iff (I : MCInstance) {u v : List Bool}
    (hu : u.length = cfgWidth I + 1) (hv : v.length = cfgWidth I + 1) :
    Cslib.Reachability.savitch (cycleEdge I) (cfgWidth I + 1) (cfgWidth I + 1) u v = true ↔
      Relation.ReflTransGen (CycleStep I) u v := by
  have hcard : {word | Relation.ReflTransGen (CycleStep I) u word}.encard ≤
      2 ^ (cfgWidth I + 1) + 1 :=
    (Set.encard_le_encard fun word hword => by
      induction hword with | refl => exact hu | tail _ hs _ => exact hs.2.1).trans
      ((Cslib.BitString.encard_setOf_length_eq _).le.trans le_self_add)
  rw [Cslib.Reachability.savitch_iff hu hv]
  exact (Relation.reflTransGen_iff_relatesWithinSteps_of_encard_le hcard).symm

private theorem decodeCfg_polyTime : ComputableInPolyTime decodeCfg encBits encProdCfg := by
  unfold decodeCfg
  fun_prop

private theorem cfgBudget_polyTime : ComputableInPolyTime cfgBudget encMCInstance encUnary :=
  .unary_add' (.unary_mul' (.const 7)
    (ComputableInPolyTime.length_bits.comp (.of_eq fun _ => rfl))) (.const 7)

private theorem cfgWidth_polyTime : ComputableInPolyTime cfgWidth encMCInstance encUnary :=
  .unary_add' (.unary_mul' (.const 2) cfgBudget_polyTime) (.const 1)

private theorem cfgWord_polyTime :
    ComputableInPolyTime (fun p : MCInstance × ProdCfg => cfgWord p.1 p.2)
      (encPair encMCInstance encProdCfg) encBits :=
  ComputableInPolyTime.bitsPadWord
    (cfgBudget_polyTime.comp (ComputableInPolyTime.fst _ _))
    ((ComputableInPolyTime.of_eq (f := encProdCfg) fun _ => rfl).comp
      (ComputableInPolyTime.snd _ _))

/-- `fitWidth` is polynomial-time. -/
theorem fitWidth_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => fitWidth p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hw := ComputableInPolyTime.fst encUnary encBits
  have hbs := ComputableInPolyTime.snd encUnary encBits
  have htake := ComputableInPolyTime.bitsTakeWithInput hbs hw
  have hrep := (ComputableInPolyTime.bitsReplicate false).comp
    (ComputableInPolyTime.unary_sub' hw (ComputableInPolyTime.length_bits.comp hbs))
  unfold fitWidth
  exact ComputableInPolyTime.bitsAppend htake hrep

private theorem wordEdge_polyTime :
    ComputableInPolyTime (fun q : MCInstance × List Bool × List Bool => wordEdge q.1 q.2.1 q.2.2)
      (Cslib.Reachability.encEdgeArgs encMCInstance) encBool := by
  have hi := ComputableInPolyTime.fst encMCInstance (encPair encBits encBits)
  have hab := ComputableInPolyTime.snd encMCInstance (encPair encBits encBits)
  have ha := (ComputableInPolyTime.fst encBits encBits).comp hab
  have hb := (ComputableInPolyTime.snd encBits encBits).comp hab
  have hca := decodeCfg_polyTime.comp ha
  have hcb := decodeCfg_polyTime.comp hb
  exact ((ha.decide_eq' (cfgWord_polyTime.comp (hi.prod hca))).bool_and'
    (hb.decide_eq' (cfgWord_polyTime.comp (hi.prod hcb)))).bool_and'
    (checkProdStep_polyTime.comp (hi.prod (hca.prod hcb)))

private theorem cycleEdge_polyTime :
    ComputableInPolyTime (fun q : MCInstance × List Bool × List Bool => cycleEdge q.1 q.2.1 q.2.2)
      (Cslib.Reachability.encEdgeArgs encMCInstance) encBool := by
  have hi := ComputableInPolyTime.fst encMCInstance (encPair encBits encBits)
  have hab := ComputableInPolyTime.snd encMCInstance (encPair encBits encBits)
  have ha := (ComputableInPolyTime.fst encBits encBits).comp hab
  have hb := (ComputableInPolyTime.snd encBits encBits).comp hab
  have htailA := (ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp ha
  have htailB := (ComputableInPolyTime.tail (encA := encBool) (encL := encBits)).comp hb
  have hwe := wordEdge_polyTime.comp (hi.prod (htailA.prod htailB))
  have h1 := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bitsIsEmpty.comp ha)
  have h2 := ComputableInPolyTime.bitsHeadDWithInput hb (ComputableInPolyTime.const false)
  exact (h1.bool_and' h2).bool_and' hwe

private def acceptWordCheck (p : MCInstance × List Bool) : Bool :=
  p.1.1.checkWellFormed &&
    decide (p.2 = cfgWord p.1 (decodeCfg p.2)) &&
    isAcceptCfg p.1 (decodeCfg p.2)

private theorem acceptWordCheck_polyTime :
    ComputableInPolyTime acceptWordCheck (encPair encMCInstance encBits) encBool := by
  have hI := ComputableInPolyTime.fst encMCInstance encBits
  have hw := ComputableInPolyTime.snd encMCInstance encBits
  have hP := (ComputableInPolyTime.fst encFinProcess encLTL).comp hI
  have h1 := computableInPolyTime_checkWellFormed.comp hP
  have hdec := decodeCfg_polyTime.comp hw
  have h2 := ComputableInPolyTime.decide_eq' hw (cfgWord_polyTime.comp (hI.prod hdec))
  have h3 := isAcceptCfg_polyTime.comp (hI.prod hdec)
  exact (h1.bool_and' h2).bool_and' h3

/-- **LTL Model-Checking Violation is in `PSPACE`**: deciding whether an explicit finite-state
process `P` violates an LTL formula `φ` belongs to `Cslib.Complexity.PSPACE encMCInstance`. -/
theorem ltlModelCheckViolation_mem_PSPACE :
    LTLModelCheckViolation ∈ PSPACE encMCInstance := by
  let encPairIn : MCInstance × List Bool ↪ List Bool := encPair encMCInstance encBits
  have hI := ComputableInPolyTime.fst encMCInstance encBits
  have hwIn := ComputableInPolyTime.snd encMCInstance encBits
  -- 1. Acceptance and well-formedness check (`∈ P ⊆ PSPACE`).
  let A₁ : Set (MCInstance × List Bool) := { p | acceptWordCheck p = true }
  have hA₁ : A₁ ∈ PSPACE encPairIn :=
    P_subset_PSPACE ⟨acceptWordCheck, acceptWordCheck_polyTime, fun _ => Iff.rfl⟩
  -- 2. Reachability from `initCfg` to `w` via Savitch (`∈ PSPACE`).
  have hw := cfgWidth_polyTime.comp hI
  have hfit := fitWidth_polyTime.comp (hw.prod hwIn)
  have hinit := cfgWord_polyTime.comp (hI.prod (ComputableInPolyTime.const initCfg))
  have hReachArgs : ComputableInPolyTime
      (fun p : MCInstance × List Bool =>
        (p.1, cfgWidth p.1, cfgWidth p.1, cfgWord p.1 initCfg, fitWidth (cfgWidth p.1) p.2))
      encPairIn (Cslib.Reachability.encArgs encMCInstance) :=
    hI.prod (hw.prod (hw.prod (hinit.prod hfit)))
  obtain ⟨_, _, hSpaceR, hCompR⟩ := Cslib.Reachability.exists_polyBounded_space_savitch
    wordEdge_polyTime hReachArgs
    (fun p => length_cfgWord (length_encProdCfg_initCfg_le p.1))
    (fun p => length_fitWidth (cfgWidth p.1) p.2)
  let A₂ : Set (MCInstance × List Bool) :=
    { p | Cslib.Reachability.savitch (wordEdge p.1) (cfgWidth p.1) (cfgWidth p.1)
      (cfgWord p.1 initCfg) (fitWidth (cfgWidth p.1) p.2) = true }
  have hA₂ : A₂ ∈ PSPACE encPairIn :=
    mem_PSPACE_of_computableInTimeAndSpace hSpaceR hCompR fun _ => Iff.rfl
  -- 3. Non-empty cycle from `w` back to `w` via Savitch on `cycleEdge` (`∈ PSPACE`).
  have hw1 := hw.unary_add' (ComputableInPolyTime.const 1)
  have hsrc := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) hfit
  have hdst := ComputableInPolyTime.bitsCons (ComputableInPolyTime.const true) hfit
  have hCycArgs : ComputableInPolyTime
      (fun p : MCInstance × List Bool =>
        (p.1, cfgWidth p.1 + 1, cfgWidth p.1 + 1,
          false :: fitWidth (cfgWidth p.1) p.2, true :: fitWidth (cfgWidth p.1) p.2))
      encPairIn (Cslib.Reachability.encArgs encMCInstance) :=
    hI.prod (hw1.prod (hw1.prod (hsrc.prod hdst)))
  obtain ⟨_, _, hSpaceC, hCompC⟩ := Cslib.Reachability.exists_polyBounded_space_savitch
    cycleEdge_polyTime hCycArgs
    (fun p => by simp [length_fitWidth])
    (fun p => by simp [length_fitWidth])
  let A₃ : Set (MCInstance × List Bool) :=
    { p | Cslib.Reachability.savitch (cycleEdge p.1) (cfgWidth p.1 + 1) (cfgWidth p.1 + 1)
      (false :: fitWidth (cfgWidth p.1) p.2) (true :: fitWidth (cfgWidth p.1) p.2) = true }
  have hA₃ : A₃ ∈ PSPACE encPairIn :=
    mem_PSPACE_of_computableInTimeAndSpace hSpaceC hCompC fun _ => Iff.rfl
  -- 4. Combine via `inter_mem_PSPACE` and `setOf_exists_mem_PSPACE`.
  have hB : A₁ ∩ (A₂ ∩ A₃) ∈ PSPACE encPairIn :=
    inter_mem_PSPACE hA₁ (inter_mem_PSPACE hA₂ hA₃)
  have hEx := setOf_exists_mem_PSPACE hB cfgWidth_polyTime
  convert hEx using 1
  ext I
  rw [mem_ltlModelCheckViolation_iff_lasso]
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A₁, A₂, A₃, acceptWordCheck, Bool.and_eq_true,
    decide_eq_true_eq, FinProcess.checkWellFormed_eq_true_iff]
  constructor
  · rintro ⟨hWF, c, hacc, hreach, hcyc⟩
    have hc_le : (encProdCfg c).length ≤ cfgBudget I := length_encProdCfg_le_of_reachable hreach
    have hw_len : (cfgWord I c).length = cfgWidth I := length_cfgWord hc_le
    refine ⟨cfgWord I c, hw_len, ⟨⟨hWF, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [decodeCfg_cfgWord]
    · rwa [decodeCfg_cfgWord]
    · rw [fitWidth_of_length_eq hw_len,
        savitch_wordEdge_iff I (length_cfgWord (length_encProdCfg_initCfg_le I)) hw_len]
      exact (reflTransGen_wordStep_iff I (length_encProdCfg_initCfg_le I) _).mpr ⟨c, rfl, hreach⟩
    · rw [fitWidth_of_length_eq hw_len,
        savitch_cycleEdge_iff I (by simp [hw_len]) (by simp [hw_len]),
        reflTransGen_cycleStep_iff]
      exact (transGen_wordStep_iff I hc_le).mpr hcyc
  · rintro ⟨w, hw_len, ⟨⟨hWF, _⟩, hacc⟩, hreach, hcyc⟩
    let c := decodeCfg w
    have hwf_len : fitWidth (cfgWidth I) w = w := fitWidth_of_length_eq hw_len
    rw [hwf_len] at hreach hcyc
    rw [savitch_wordEdge_iff I (length_cfgWord (length_encProdCfg_initCfg_le I)) hw_len] at hreach
    rw [savitch_cycleEdge_iff I (by simp [hw_len]) (by simp [hw_len]),
      reflTransGen_cycleStep_iff] at hcyc
    obtain ⟨c', hw_c', hreach'⟩ :=
      (reflTransGen_wordStep_iff I (length_encProdCfg_initCfg_le I) w).mp hreach
    have hc_eq : c = c' := by
      simp only [c, hw_c', decodeCfg_cfgWord]
    subst hc_eq
    have hc_le : (encProdCfg c).length ≤ cfgBudget I := length_encProdCfg_le_of_reachable hreach'
    rw [hw_c'] at hcyc
    exact ⟨hWF, c, hacc, hreach', (transGen_wordStep_iff I hc_le).mp hcyc⟩

/-- **LTL Model-Checking Validity is in `PSPACE`**: deciding whether an explicit finite-state
process `P` satisfies an LTL formula `φ` belongs to `Cslib.Complexity.PSPACE encMCInstance`. -/
theorem ltlModelCheckValid_mem_PSPACE :
    LTLModelCheckValid ∈ PSPACE encMCInstance := by
  have hWF : { I : MCInstance | I.1.WellFormed } ∈ PSPACE encMCInstance :=
    P_subset_PSPACE ⟨fun I => I.1.checkWellFormed,
      computableInPolyTime_checkWellFormed.comp (ComputableInPolyTime.fst _ _),
      fun I => (FinProcess.checkWellFormed_eq_true_iff I.1).symm⟩
  have hInter := inter_mem_PSPACE hWF (compl_mem_PSPACE ltlModelCheckViolation_mem_PSPACE)
  convert hInter using 1
  ext I
  exact mem_ltlModelCheckValid_iff I

end LTLModelCheckPSPACE

end Papers.arxiv_2605_01721
