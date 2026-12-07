module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import Papers.arxiv_2601_12361.SuccinctDAG
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time Computability of `succinctDAG` (Sections 4 & 6)

This module proves that constructing `succinctDAG q r code withMatch blocks` from unary `(q, r)`,
De Morgan circuit code `code`, flag `withMatch`, and witness-block mask list `blocks` is
computable in polynomial time (`computableInPolyTime_succinctDAG`).

## Main definitions

* `SuccinctDAGInput`, `encSuccinctDAGInput`: packed input type and binary encoding for
  `succinctDAG`.

## Main results

* `computableInPolyTime_succinctDAG`: `succinctDAG` is computable in polynomial time.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-- Packed input tuple `(((q, r), code), (withMatch, blocks))` for `succinctDAG`. -/
abbrev SuccinctDAGInput :=
  ((ℕ × ℕ) × (List (Op × List ℕ) × List ℕ)) × (Bool × List (List (Bool × Bool)))

/-- Binary encoding of `SuccinctDAGInput` with `(q, r)` in unary and `code` via
`Cslib.Circuits.Boolean.encCode`. -/
@[expose]
def encSuccinctDAGInput : SuccinctDAGInput ↪ List Bool :=
  encPair
    (encPair (encPair encUnary encUnary) Boolean.encCode)
    (encPair encBool (encList (encList (encPair encBool encBool))))

private theorem computableInPolyTime_opToNat :
    ComputableInPolyTime Op.toNat Boolean.encOp encUnary :=
  ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_sdOpTag :
    ComputableInPolyTime sdOpTag Boolean.encOp (encList encNat) := by
  have hOp := computableInPolyTime_opToNat
  have h2 := ComputableInPolyTime.unary_beq hOp (ComputableInPolyTime.const 2)
  have h3 := ComputableInPolyTime.unary_beq hOp (ComputableInPolyTime.const 3)
  have h4 := ComputableInPolyTime.unary_beq hOp (ComputableInPolyTime.const 4)
  have h : ComputableInPolyTime
      (fun op : Op ↦
        if op.toNat == 2 then [sdApNot]
        else if op.toNat == 3 then [sdApAnd]
        else if op.toNat == 4 then [sdApOr] else [])
      Boolean.encOp (encList encNat) :=
    ComputableInPolyTime.ite' h2 (ComputableInPolyTime.const [sdApNot])
      (ComputableInPolyTime.ite' h3 (ComputableInPolyTime.const [sdApAnd])
        (ComputableInPolyTime.ite' h4 (ComputableInPolyTime.const [sdApOr])
          (ComputableInPolyTime.const [])))
  exact h.of_enc_eq fun op ↦ congrArg (encList encNat) (by
    cases op with | const b => cases b <;> rfl | _ => rfl)

private theorem computableInPolyTime_wireWidth :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ wireWidth p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have hSum := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.fst encUnary encUnary)
      (ComputableInPolyTime.snd encUnary encUnary))
    (ComputableInPolyTime.const 1)
  have hBits := ComputableInPolyTime.natBits.comp (ComputableInPolyTime.unary_to_binary.comp hSum)
  have hSize : ComputableInPolyTime (fun p : ℕ × ℕ ↦ Nat.size (p.1 + p.2 + 1))
      (encPair encUnary encUnary) encUnary :=
    (ComputableInPolyTime.length_bits.comp hBits).of_enc_eq fun p ↦
      congrArg encUnary (by simp [Nat.size_eq_bits_len])
  exact (ComputableInPolyTime.unary_max.comp
    ((ComputableInPolyTime.const 1).prod hSize)).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_varLayered :
    ComputableInPolyTime varLayered encUnary encLayeredDAG := by
  have hRep : ComputableInPolyTime (fun r : ℕ ↦ (List.range r).map fun _ ↦ [[], [sdApBit]])
      encUnary encLayeredDAG :=
    ComputableInPolyTime.mapWithInput ComputableInPolyTime.range
      (ComputableInPolyTime.const [[], [sdApBit]])
  exact (ComputableInPolyTime.cons'
    (ComputableInPolyTime.const [[sdApVar], [sdApVar, sdApSign]]) hRep).of_enc_eq fun r ↦
      congrArg encLayeredDAG (by simp [varLayered_eq, List.map_const', List.length_range])

private theorem computableInPolyTime_evalInputLayered (val isMatch : Bool) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦ evalInputLayered p.1.1 p.1.2 p.2 val isMatch)
      (encPair (encPair encUnary encUnary) encUnary) encLayeredDAG := by
  have hQW := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
  have hQ := (ComputableInPolyTime.fst encUnary encUnary).comp hQW
  have hW := (ComputableInPolyTime.snd encUnary encUnary).comp hQW
  have hMax := ComputableInPolyTime.unary_max.comp (hQ.prod hW)
  have hMap : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ ↦
        (List.range (max p.1.1 p.1.2)).map fun m ↦
          let wb := if m < p.1.2 ∧ (p.2 + 1).testBit m then [sdApWire] else []
          if m = p.2 then
            [(if (if isMatch then val else !val) then [sdApIdx] else []) ++ wb]
          else if m < p.1.1 then [wb, sdApIdx :: wb] else [wb])
      (encPair (encPair encUnary encUnary) encUnary) encLayeredDAG := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hMax) ?_
    have hP := ComputableInPolyTime.fst (encPair (encPair encUnary encUnary) encUnary) encUnary
    have hM := ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encUnary) encUnary
    have hQ' := hQ.comp hP
    have hW' := hW.comp hP
    have hWw := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp hP
    have hW1 := ComputableInPolyTime.unary_add' hWw (ComputableInPolyTime.const 1)
    have hCondW := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' hM hW')
      (ComputableInPolyTime.unary_testBit' hW1 hM)
    have hWb : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦
          if p.2 < p.1.1.2 ∧ (p.1.2 + 1).testBit p.2 then [sdApWire] else [])
        (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) (encList encNat) :=
      (ComputableInPolyTime.ite' hCondW (ComputableInPolyTime.const [sdApWire])
        (ComputableInPolyTime.const [])).of_enc_eq fun p ↦ congrArg (encList encNat) (by
          dsimp only [Function.comp_apply]
          by_cases h1 : p.2 < p.1.1.2 <;> by_cases h2 : (p.1.2 + 1).testBit p.2 = true <;>
            simp [h1, h2])
    have hEqW := ComputableInPolyTime.unary_beq hM hWw
    have hLtQ := ComputableInPolyTime.unary_lt' hM hQ'
    have hFixed := (ComputableInPolyTime.listAppend encNat).comp
      ((ComputableInPolyTime.const (encOut := encList encNat)
        (if (if isMatch then val else !val) then [sdApIdx] else [])).prod hWb)
    have hBranch1 : ComputableInPolyTime _ _ (encList (encList encNat)) :=
      ComputableInPolyTime.cons' hFixed (ComputableInPolyTime.const [])
    have hBranch2 : ComputableInPolyTime _ _ (encList (encList encNat)) :=
      ComputableInPolyTime.cons' hWb
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.cons' (ComputableInPolyTime.const sdApIdx) hWb)
          (ComputableInPolyTime.const []))
    have hBranch3 : ComputableInPolyTime _ _ (encList (encList encNat)) :=
      ComputableInPolyTime.cons' hWb (ComputableInPolyTime.const [])
    exact (ComputableInPolyTime.ite' hEqW hBranch1
      (ComputableInPolyTime.ite' hLtQ hBranch2 hBranch3)).of_enc_eq fun p ↦
        congrArg (encList (encList encNat)) (by
          dsimp only [Function.comp_apply]
          by_cases h1 : p.2 = p.1.2 <;> by_cases h2 : p.2 < p.1.1.1 <;> simp [h1, h2])
  exact (ComputableInPolyTime.cons'
    (ComputableInPolyTime.const
      [sdApEval :: (if val then [sdApVal] else []) ++ (if isMatch then [sdApInit] else [])])
    hMap).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_evalGateLayered (val : Bool) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Op ↦ evalGateLayered p.1.1.1 p.1.1.2 p.1.2 p.2 val)
      (encPair (encPair (encPair encUnary encUnary) encUnary) Boolean.encOp) encLayeredDAG := by
  have hA := ComputableInPolyTime.fst (encPair (encPair encUnary encUnary) encUnary) Boolean.encOp
  have hOp := ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encUnary) Boolean.encOp
  have hQW := (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary).comp hA
  have hQ := (ComputableInPolyTime.fst encUnary encUnary).comp hQW
  have hW := (ComputableInPolyTime.snd encUnary encUnary).comp hQW
  have hG := (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary).comp hA
  have hIsInit : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Op ↦ decide (p.2 = .const val))
      (encPair (encPair (encPair encUnary encUnary) encUnary) Boolean.encOp) encBool :=
    (ComputableInPolyTime.unary_beq (computableInPolyTime_opToNat.comp hOp)
      (ComputableInPolyTime.const (Op.const val).toNat)).of_enc_eq fun p ↦
        congrArg encBool (by
          rcases p with ⟨⟨⟨q, W⟩, g⟩, op⟩
          cases op with | const b => cases b <;> cases val <;> rfl | _ => cases val <;> rfl)
  have hHead : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Op ↦
        [sdApEval :: (if val then [sdApVal] else []) ++
          (if decide (p.2 = .const val) then [sdApInit] else [])])
      (encPair (encPair (encPair encUnary encUnary) encUnary) Boolean.encOp)
      (encList (encList encNat)) :=
    (ComputableInPolyTime.ite' hIsInit
      (ComputableInPolyTime.const
        [sdApEval :: (if val then [sdApVal] else []) ++ [sdApInit]])
      (ComputableInPolyTime.const
        [sdApEval :: (if val then [sdApVal] else [])])).of_enc_eq fun p ↦
          congrArg (encList (encList encNat)) (by by_cases h : p.2 = .const val <;> simp [h])
  have hMax := ComputableInPolyTime.unary_max.comp (hQ.prod hW)
  have hMap : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × Op ↦
        (List.range (max p.1.1.1 p.1.1.2)).map fun m ↦
          let wb := if m < p.1.1.2 ∧ (p.1.1.1 + p.1.2 + 1).testBit m then [sdApWire] else []
          if m < p.1.1.1 then [wb, sdApIdx :: wb] else [wb])
      (encPair (encPair (encPair encUnary encUnary) encUnary) Boolean.encOp) encLayeredDAG := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hMax) ?_
    have hP := ComputableInPolyTime.fst
      (encPair (encPair (encPair encUnary encUnary) encUnary) Boolean.encOp) encUnary
    have hM := ComputableInPolyTime.snd
      (encPair (encPair (encPair encUnary encUnary) encUnary) Boolean.encOp) encUnary
    have hQ' := hQ.comp hP
    have hW' := hW.comp hP
    have hG' := hG.comp hP
    have hQG1 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hQ' hG') (ComputableInPolyTime.const 1)
    have hCondW := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' hM hW')
      (ComputableInPolyTime.unary_testBit' hQG1 hM)
    have hWb : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × ℕ) × Op) × ℕ ↦
          if p.2 < p.1.1.1.2 ∧ (p.1.1.1.1 + p.1.1.2 + 1).testBit p.2 then [sdApWire] else [])
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) Boolean.encOp) encUnary)
        (encList encNat) :=
      (ComputableInPolyTime.ite' hCondW (ComputableInPolyTime.const [sdApWire])
        (ComputableInPolyTime.const [])).of_enc_eq fun p ↦ congrArg (encList encNat) (by
          dsimp only [Function.comp_apply]
          by_cases h1 : p.2 < p.1.1.1.2 <;>
            by_cases h2 : (p.1.1.1.1 + p.1.1.2 + 1).testBit p.2 = true <;> simp [h1, h2])
    have hLtQ := ComputableInPolyTime.unary_lt' hM hQ'
    have hB1 : ComputableInPolyTime _ _ (encList (encList encNat)) :=
      ComputableInPolyTime.cons' hWb
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.cons' (ComputableInPolyTime.const sdApIdx) hWb)
          (ComputableInPolyTime.const []))
    have hB2 : ComputableInPolyTime _ _ (encList (encList encNat)) :=
      ComputableInPolyTime.cons' hWb (ComputableInPolyTime.const [])
    exact (ComputableInPolyTime.ite' hLtQ hB1 hB2).of_enc_eq fun p ↦
      congrArg (encList (encList encNat)) (by
        dsimp only [Function.comp_apply]
        by_cases h1 : p.2 < p.1.1.1.1 <;> simp [h1])
  exact (ComputableInPolyTime.cons' hHead hMap).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_evalLayered :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (Op × List ℕ) ↦ evalLayered p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList Boolean.encGate))
      (encList encLayeredDAG) := by
  have hQW := ComputableInPolyTime.fst (encPair encUnary encUnary) (encList Boolean.encGate)
  have hGates := ComputableInPolyTime.snd (encPair encUnary encUnary) (encList Boolean.encGate)
  have hQ := (ComputableInPolyTime.fst encUnary encUnary).comp hQW
  have hInPart : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (Op × List ℕ) ↦
        (List.range p.1.1).flatMap fun w ↦
          [evalInputLayered p.1.1 p.1.2 w false false,
           evalInputLayered p.1.1 p.1.2 w false true,
           evalInputLayered p.1.1 p.1.2 w true false,
           evalInputLayered p.1.1 p.1.2 w true true])
      (encPair (encPair encUnary encUnary) (encList Boolean.encGate))
      (encList encLayeredDAG) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hQ) ?_
    have hP := ComputableInPolyTime.fst
      (encPair (encPair encUnary encUnary) (encList Boolean.encGate)) encUnary
    have hW := ComputableInPolyTime.snd
      (encPair (encPair encUnary encUnary) (encList Boolean.encGate)) encUnary
    have hArg := (hQW.comp hP).prod hW
    exact ComputableInPolyTime.cons' ((computableInPolyTime_evalInputLayered false false).comp hArg)
      (ComputableInPolyTime.cons' ((computableInPolyTime_evalInputLayered false true).comp hArg)
        (ComputableInPolyTime.cons' ((computableInPolyTime_evalInputLayered true false).comp hArg)
          (ComputableInPolyTime.cons' ((computableInPolyTime_evalInputLayered true true).comp hArg)
            (ComputableInPolyTime.const []))))
  have hGatePart : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (Op × List ℕ) ↦
        (List.range p.2.length).flatMap fun g ↦
          let op := (p.2.getD g (.const false, [])).1
          [evalGateLayered p.1.1 p.1.2 g op false,
           evalGateLayered p.1.1 p.1.2 g op true])
      (encPair (encPair encUnary encUnary) (encList Boolean.encGate))
      (encList encLayeredDAG) := by
    have hGLen := (ComputableInPolyTime.length_list Boolean.encGate).comp hGates
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hGLen) ?_
    have hP := ComputableInPolyTime.fst
      (encPair (encPair encUnary encUnary) (encList Boolean.encGate)) encUnary
    have hG := ComputableInPolyTime.snd
      (encPair (encPair encUnary encUnary) (encList Boolean.encGate)) encUnary
    have hGate := ComputableInPolyTime.listGetDWithInput (hGates.comp hP) hG (.const false, [])
    have hOp := (ComputableInPolyTime.fst Boolean.encOp (encList encNat)).comp hGate
    have hArg := ((hQW.comp hP).prod hG).prod hOp
    have hRes : ComputableInPolyTime _ _ (encList encLayeredDAG) :=
      ComputableInPolyTime.cons' ((computableInPolyTime_evalGateLayered false).comp hArg)
        (ComputableInPolyTime.cons' ((computableInPolyTime_evalGateLayered true).comp hArg)
          (ComputableInPolyTime.const []))
    exact hRes.of_enc_eq fun _ ↦ congrArg (encList encLayeredDAG) rfl
  exact ((ComputableInPolyTime.listAppend encLayeredDAG).comp
    (hInPart.prod hGatePart)).of_enc_eq fun _ ↦ congrArg (encList encLayeredDAG) rfl

private theorem computableInPolyTime_gateLayered :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (Op × List ℕ) ↦ gateLayered p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList Boolean.encGate))
      (encList encLayeredDAG) := by
  have hQW := ComputableInPolyTime.fst (encPair encUnary encUnary) (encList Boolean.encGate)
  have hGates := ComputableInPolyTime.snd (encPair encUnary encUnary) (encList Boolean.encGate)
  have hQ := (ComputableInPolyTime.fst encUnary encUnary).comp hQW
  have hW := (ComputableInPolyTime.snd encUnary encUnary).comp hQW
  have hGLen := (ComputableInPolyTime.length_list Boolean.encGate).comp hGates
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hGLen) ?_
  have hP := ComputableInPolyTime.fst
    (encPair (encPair encUnary encUnary) (encList Boolean.encGate)) encUnary
  have hG := ComputableInPolyTime.snd
    (encPair (encPair encUnary encUnary) (encList Boolean.encGate)) encUnary
  have hGate := ComputableInPolyTime.listGetDWithInput (hGates.comp hP) hG (.const false, [])
  have hOp := (ComputableInPolyTime.fst Boolean.encOp (encList encNat)).comp hGate
  have hHead : ComputableInPolyTime _ _ (encList (encList encNat)) :=
    ComputableInPolyTime.cons'
      (ComputableInPolyTime.cons' (ComputableInPolyTime.const sdApGate)
        (computableInPolyTime_sdOpTag.comp hOp))
      (ComputableInPolyTime.const [])
  have hMap : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (Op × List ℕ)) × ℕ ↦
        (List.range p.1.1.2).map fun m ↦
          let gate := p.1.2.getD p.2 (.const false, [])
          let outId := p.1.1.1 + p.2 + 1
          let in1Id := gate.2.getD 0 0 + 1
          let in2Id := gate.2.getD 1 0 + 1
          [(if outId.testBit m then [sdApOut] else []) ++
            (if in1Id.testBit m then [sdApIn1] else []) ++
            (if in2Id.testBit m then [sdApIn2] else [])])
      (encPair (encPair (encPair encUnary encUnary) (encList Boolean.encGate)) encUnary)
      encLayeredDAG := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hW.comp hP)) ?_
    have hP2 := ComputableInPolyTime.fst
      (encPair (encPair (encPair encUnary encUnary) (encList Boolean.encGate)) encUnary) encUnary
    have hM := ComputableInPolyTime.snd
      (encPair (encPair (encPair encUnary encUnary) (encList Boolean.encGate)) encUnary) encUnary
    have hOutId := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (hQ.comp (hP.comp hP2)) (hG.comp hP2))
      (ComputableInPolyTime.const 1)
    have hArgs := (ComputableInPolyTime.snd Boolean.encOp (encList encNat)).comp (hGate.comp hP2)
    have hIn1Id := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.listGetDWithInput hArgs (ComputableInPolyTime.const 0) 0)
      (ComputableInPolyTime.const 1)
    have hIn2Id := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.listGetDWithInput hArgs (ComputableInPolyTime.const 1) 0)
      (ComputableInPolyTime.const 1)
    have hPOut : ComputableInPolyTime _ _ (encList encNat) := ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_testBit' hOutId hM)
      (ComputableInPolyTime.const [sdApOut]) (ComputableInPolyTime.const [])
    have hPIn1 : ComputableInPolyTime _ _ (encList encNat) := ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_testBit hIn1Id hM)
      (ComputableInPolyTime.const [sdApIn1]) (ComputableInPolyTime.const [])
    have hPIn2 : ComputableInPolyTime _ _ (encList encNat) := ComputableInPolyTime.ite'
      (ComputableInPolyTime.binary_testBit hIn2Id hM)
      (ComputableInPolyTime.const [sdApIn2]) (ComputableInPolyTime.const [])
    have h12 := (ComputableInPolyTime.listAppend encNat).comp (hPOut.prod hPIn1)
    have h123 := (ComputableInPolyTime.listAppend encNat).comp (h12.prod hPIn2)
    exact (ComputableInPolyTime.cons' h123 (ComputableInPolyTime.const [])).of_enc_eq fun _ ↦
      congrArg (encList (encList encNat)) rfl
  exact (ComputableInPolyTime.cons' hHead hMap).of_enc_eq fun _ ↦ congrArg encLayeredDAG rfl

private theorem computableInPolyTime_sdLitAp :
    ComputableInPolyTime sdLitAp encUnary encNat := by
  have h0 := ComputableInPolyTime.unary_beq ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
  have h1 := ComputableInPolyTime.unary_beq ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
  have h : ComputableInPolyTime
      (fun j : ℕ ↦ if j == 0 then sdApLit0 else if j == 1 then sdApLit1 else sdApLit2)
      encUnary encNat :=
    ComputableInPolyTime.ite' h0 (ComputableInPolyTime.const sdApLit0)
      (ComputableInPolyTime.ite' h1 (ComputableInPolyTime.const sdApLit1)
        (ComputableInPolyTime.const sdApLit2))
  exact h.of_enc_eq fun j ↦ congrArg encNat (by
    by_cases hj0 : j = 0
    · subst hj0; rfl
    · by_cases hj1 : j = 1
      · subst hj1; rfl
      · simp [sdLitAp_eq, hj0, hj1])

private theorem computableInPolyTime_outMapLayered :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ ↦ outMapLayered p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encNat))
      (encList encLayeredDAG) := by
  have hRW := ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encNat)
  have hOuts := ComputableInPolyTime.snd (encPair encUnary encUnary) (encList encNat)
  have hR := (ComputableInPolyTime.fst encUnary encUnary).comp hRW
  have hW := (ComputableInPolyTime.snd encUnary encUnary).comp hRW
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 3)) ?_
  have hP := ComputableInPolyTime.fst
    (encPair (encPair encUnary encUnary) (encList encNat)) encUnary
  have hJ := ComputableInPolyTime.snd
    (encPair (encPair encUnary encUnary) (encList encNat)) encUnary
  have hR1 := ComputableInPolyTime.unary_add' (hR.comp hP) (ComputableInPolyTime.const 1)
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hR1) ?_
  have hQ := ComputableInPolyTime.fst
    (encPair (encPair (encPair encUnary encUnary) (encList encNat)) encUnary) encUnary
  have hM := ComputableInPolyTime.snd
    (encPair (encPair (encPair encUnary encUnary) (encList encNat)) encUnary) encUnary
  have hRq := hR.comp (hP.comp hQ)
  have hWq := hW.comp (hP.comp hQ)
  have hJq := hJ.comp hQ
  have hOutIdx := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul' hJq
      (ComputableInPolyTime.unary_add' hRq (ComputableInPolyTime.const 1))) hM
  have hOWire := ComputableInPolyTime.listGetDWithInput (hOuts.comp (hP.comp hQ)) hOutIdx 0
  have hHeadBase : ComputableInPolyTime _ _ (encList encNat) :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.const sdApOutMap)
      (ComputableInPolyTime.cons' (computableInPolyTime_sdLitAp.comp hJq)
        (ComputableInPolyTime.const []))
  have hHeadTag : ComputableInPolyTime _ _ (encList encNat) := ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_beq hM hRq)
    (ComputableInPolyTime.const [sdApSignMap]) (ComputableInPolyTime.const [])
  have hHead : ComputableInPolyTime _ _ (encList (encList encNat)) :=
    ComputableInPolyTime.cons'
      ((ComputableInPolyTime.listAppend encNat).comp (hHeadBase.prod hHeadTag))
      (ComputableInPolyTime.const [])
  have hMaxWR := ComputableInPolyTime.unary_max.comp (hWq.prod hRq)
  have hMap : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ ↦
        (List.range (max p.1.1.1.2 p.1.1.1.1)).map fun t ↦
          let oWire := p.1.1.2.getD (p.1.2 * (p.1.1.1.1 + 1) + p.2) 0
          [(if t < p.1.1.1.2 ∧ (oWire + 1).testBit t then [sdApWire] else []) ++
            (if p.2 < p.1.1.1.1 ∧ t = p.2 then [sdApPos] else [])])
      (encPair (encPair (encPair (encPair encUnary encUnary) (encList encNat)) encUnary) encUnary)
      encLayeredDAG := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hMaxWR) ?_
    have hP3 := ComputableInPolyTime.fst
      (encPair (encPair (encPair (encPair encUnary encUnary) (encList encNat)) encUnary) encUnary)
      encUnary
    have hT := ComputableInPolyTime.snd
      (encPair (encPair (encPair (encPair encUnary encUnary) (encList encNat)) encUnary) encUnary)
      encUnary
    have hOW1 := ComputableInPolyTime.binary_add' (hOWire.comp hP3) (ComputableInPolyTime.const 1)
    have hCondW := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' hT (hWq.comp hP3))
      (ComputableInPolyTime.binary_testBit hOW1 hT)
    have hCondP := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' (hM.comp hP3) (hRq.comp hP3))
      (ComputableInPolyTime.unary_beq hT (hM.comp hP3))
    have hPartW : ComputableInPolyTime _ _ (encList encNat) := ComputableInPolyTime.ite' hCondW
      (ComputableInPolyTime.const [sdApWire]) (ComputableInPolyTime.const [])
    have hPartP : ComputableInPolyTime _ _ (encList encNat) := ComputableInPolyTime.ite' hCondP
      (ComputableInPolyTime.const [sdApPos]) (ComputableInPolyTime.const [])
    exact (ComputableInPolyTime.cons'
      ((ComputableInPolyTime.listAppend encNat).comp (hPartW.prod hPartP))
      (ComputableInPolyTime.const [])).of_enc_eq fun p ↦ congrArg (encList (encList encNat)) (by
        dsimp only [Function.comp_apply]
        by_cases h1 : p.2 < p.1.1.1.1.2 <;>
          by_cases h3 : p.1.2 < p.1.1.1.1.1 <;> by_cases h4 : p.2 = p.1.2 <;>
          simp [h1, h3, h4])
  exact (ComputableInPolyTime.cons' hHead hMap).of_enc_eq fun p ↦ congrArg encLayeredDAG (by
    dsimp only [Function.comp_apply]
    by_cases h : p.2 = p.1.1.1.1 <;> simp [h])

private theorem computableInPolyTime_matchLayered :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ matchLayered p.1 p.2)
      (encPair encUnary encUnary) (encList encLayeredDAG) := by
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 3)) ?_
  have hQR := ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary
  have hJ := ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary
  have hQ := (ComputableInPolyTime.fst encUnary encUnary).comp hQR
  have hR := (ComputableInPolyTime.snd encUnary encUnary).comp hQR
  have hR2 := ComputableInPolyTime.unary_add' hR (ComputableInPolyTime.const 2)
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hR2) ?_
  have hP := ComputableInPolyTime.fst (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hK := ComputableInPolyTime.snd (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hQp := hQ.comp hP
  have hRp := hR.comp hP
  have hJp := hJ.comp hP
  have hHead (s : Bool) : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦
        [sdApMatch, sdLitAp p.1.2] ++ (if s then [sdApSign] else []) ++
          (if p.2 = p.1.1.2 then [sdApLast] else []) ++
          (if p.2 = p.1.1.2 + 1 then [sdApDone] else []))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) (encList encNat) := by
    have hBase : ComputableInPolyTime _ _ (encList encNat) :=
      ComputableInPolyTime.cons' (ComputableInPolyTime.const sdApMatch)
        (ComputableInPolyTime.cons' (computableInPolyTime_sdLitAp.comp hJp)
          (ComputableInPolyTime.const (if s then [sdApSign] else [])))
    have hLast : ComputableInPolyTime _ _ (encList encNat) := ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq hK hRp)
      (ComputableInPolyTime.const [sdApLast]) (ComputableInPolyTime.const [])
    have hDone : ComputableInPolyTime _ _ (encList encNat) := ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq hK
        (ComputableInPolyTime.unary_add' hRp (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const [sdApDone]) (ComputableInPolyTime.const [])
    have h1 := (ComputableInPolyTime.listAppend encNat).comp (hBase.prod hLast)
    exact ((ComputableInPolyTime.listAppend encNat).comp (h1.prod hDone)).of_enc_eq fun p ↦
      congrArg (encList encNat) (by
        dsimp only [Function.comp_apply]
        by_cases h1' : p.2 = p.1.1.2 <;> by_cases h2' : p.2 = p.1.1.2 + 1 <;>
          cases s <;> simp [h1', h2'])
  have hHeadLayer : ComputableInPolyTime _ _ (encList (encList encNat)) :=
    ComputableInPolyTime.cons' (hHead false)
      (ComputableInPolyTime.cons' (hHead true) (ComputableInPolyTime.const []))
  have hMax := ComputableInPolyTime.unary_max.comp
    (hQp.prod (ComputableInPolyTime.unary_add' hRp (ComputableInPolyTime.const 1)))
  have hMap : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦
        (List.range (max p.1.1.1 (p.1.1.2 + 1))).map fun t ↦
          let st := if p.2 ≤ p.1.1.2 ∧ t = p.2 then [sdApStep] else []
          let idxOpts : List (List ℕ) := if t < p.1.1.1 then [[], [sdApIdx]] else [[]]
          let bitOpts : List (List ℕ) := if t < p.1.1.2 then [[], [sdApBit]] else [[]]
          idxOpts.flatMap fun ib ↦ bitOpts.map fun vb ↦ ib ++ vb ++ st)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encLayeredDAG := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hMax) ?_
    have hP2 := ComputableInPolyTime.fst
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary
    have hT := ComputableInPolyTime.snd
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary
    have hCondSt := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_le' (hK.comp hP2) (hRp.comp hP2))
      (ComputableInPolyTime.unary_beq hT (hK.comp hP2))
    have hSt : ComputableInPolyTime _ _ (encList encNat) := ComputableInPolyTime.ite' hCondSt
      (ComputableInPolyTime.const [sdApStep]) (ComputableInPolyTime.const [])
    have hIdxOpts : ComputableInPolyTime _ _ (encList (encList encNat)) :=
      ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hT (hQp.comp hP2))
        (ComputableInPolyTime.const [[], [sdApIdx]]) (ComputableInPolyTime.const [[]])
    have hBitOpts : ComputableInPolyTime _ _ (encList (encList encNat)) :=
      ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hT (hRp.comp hP2))
        (ComputableInPolyTime.const [[], [sdApBit]]) (ComputableInPolyTime.const [[]])
    have hRes : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
          let st := if decide (p.1.2 ≤ p.1.1.1.2) && (p.2 == p.1.2) then [sdApStep] else []
          let idxOpts : List (List ℕ) := if decide (p.2 < p.1.1.1.1) then [[], [sdApIdx]] else [[]]
          let bitOpts : List (List ℕ) := if decide (p.2 < p.1.1.1.2) then [[], [sdApBit]] else [[]]
          idxOpts.flatMap fun ib ↦ bitOpts.map fun vb ↦ ib ++ vb ++ st)
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        (encList (encList encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput hIdxOpts ?_
      have hA := ComputableInPolyTime.fst
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        (encList encNat)
      have hIb := ComputableInPolyTime.snd
        (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary)
        (encList encNat)
      refine ComputableInPolyTime.mapWithInput (hBitOpts.comp hA) ?_
      have hB := ComputableInPolyTime.fst
        (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
          encUnary) (encList encNat)) (encList encNat)
      have hVb := ComputableInPolyTime.snd
        (encPair (encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
          encUnary) (encList encNat)) (encList encNat)
      have h1 := (ComputableInPolyTime.listAppend encNat).comp ((hIb.comp hB).prod hVb)
      exact (ComputableInPolyTime.listAppend encNat).comp (h1.prod (hSt.comp (hA.comp hB)))
    exact hRes.of_enc_eq fun p ↦ congrArg (encList (encList encNat)) (by
      by_cases h1 : p.1.2 ≤ p.1.1.1.2 <;> by_cases h2 : p.2 = p.1.2 <;>
        by_cases h3 : p.2 < p.1.1.1.1 <;> by_cases h4 : p.2 < p.1.1.1.2 <;>
        simp [h1, h2, h3, h4])
  exact (ComputableInPolyTime.cons' hHeadLayer hMap).of_enc_eq fun _ ↦ congrArg encLayeredDAG rfl

private theorem computableInPolyTime_blockLayered :
    ComputableInPolyTime
      (fun p : ℕ × List (List (Bool × Bool)) ↦ blockLayered p.1 p.2)
      (encPair encUnary (encList (encList (encPair encBool encBool))))
      (encList encLayeredDAG) := by
  have hR := ComputableInPolyTime.fst encUnary (encList (encList (encPair encBool encBool)))
  have hSpecs := ComputableInPolyTime.snd encUnary (encList (encList (encPair encBool encBool)))
  have hSLen := (ComputableInPolyTime.length_list (encList (encPair encBool encBool))).comp hSpecs
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hSLen) ?_
  have hP := ComputableInPolyTime.fst
    (encPair encUnary (encList (encList (encPair encBool encBool)))) encUnary
  have hB := ComputableInPolyTime.snd
    (encPair encUnary (encList (encList (encPair encBool encBool)))) encUnary
  have hRp := hR.comp hP
  have hSpec := ComputableInPolyTime.listGetDWithInput (hSpecs.comp hP) hB []
  have hHeadTag : ComputableInPolyTime _ _ (encList encNat) := ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_beq hB (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const [sdApBlockIdx]) (ComputableInPolyTime.const [])
  have hHead : ComputableInPolyTime _ _ (encList (encList encNat)) :=
    ComputableInPolyTime.cons'
      (ComputableInPolyTime.cons' (ComputableInPolyTime.const sdApBlock) hHeadTag)
      (ComputableInPolyTime.const [])
  have hLen := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.unary_add' hB (ComputableInPolyTime.const 1)).prod
        (ComputableInPolyTime.unary_add' hRp (ComputableInPolyTime.const 1))))
    (ComputableInPolyTime.const 1)
  have hMap : ComputableInPolyTime
      (fun p : (ℕ × List (List (Bool × Bool))) × ℕ ↦
        (List.range (max (p.2 + 1) (p.1.1 + 1) - 1)).map fun m ↦
          let pr := (p.1.2.getD p.2 []).getD m (false, false)
          [(if m + 1 = p.2 then [sdApBlockIdx] else []) ++
            (if m < p.1.1 ∧ pr.1 then [sdApMask] else []) ++
            (if m < p.1.1 ∧ pr.2 then [sdApBit] else [])])
      (encPair (encPair encUnary (encList (encList (encPair encBool encBool)))) encUnary)
      encLayeredDAG := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hLen) ?_
    have hP2 := ComputableInPolyTime.fst
      (encPair (encPair encUnary (encList (encList (encPair encBool encBool)))) encUnary) encUnary
    have hM := ComputableInPolyTime.snd
      (encPair (encPair encUnary (encList (encList (encPair encBool encBool)))) encUnary) encUnary
    have hPr := ComputableInPolyTime.listGetDWithInput (hSpec.comp hP2) hM (false, false)
    have hPr1 := (ComputableInPolyTime.fst encBool encBool).comp hPr
    have hPr2 := (ComputableInPolyTime.snd encBool encBool).comp hPr
    have hLtR := ComputableInPolyTime.unary_lt' hM (hRp.comp hP2)
    have hPartIdx : ComputableInPolyTime _ _ (encList encNat) := ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.unary_add' hM (ComputableInPolyTime.const 1)) (hB.comp hP2))
      (ComputableInPolyTime.const [sdApBlockIdx]) (ComputableInPolyTime.const [])
    have hPartMask : ComputableInPolyTime _ _ (encList encNat) := ComputableInPolyTime.ite'
      (ComputableInPolyTime.bool_and' hLtR hPr1)
      (ComputableInPolyTime.const [sdApMask]) (ComputableInPolyTime.const [])
    have hPartBit : ComputableInPolyTime _ _ (encList encNat) := ComputableInPolyTime.ite'
      (ComputableInPolyTime.bool_and' hLtR hPr2)
      (ComputableInPolyTime.const [sdApBit]) (ComputableInPolyTime.const [])
    have h12 := (ComputableInPolyTime.listAppend encNat).comp (hPartIdx.prod hPartMask)
    exact (ComputableInPolyTime.cons'
      ((ComputableInPolyTime.listAppend encNat).comp (h12.prod hPartBit))
      (ComputableInPolyTime.const [])).of_enc_eq fun p ↦ congrArg (encList (encList encNat)) (by
        dsimp only [Function.comp_apply]
        by_cases h1 : p.2 + 1 = p.1.2 <;> by_cases h2 : p.2 < p.1.1.1 <;>
          simp [h1, h2])
  exact (ComputableInPolyTime.cons' hHead hMap).of_enc_eq fun p ↦ congrArg encLayeredDAG (by
    dsimp only [Function.comp_apply]
    by_cases h : p.2 = 0 <;> simp [h])

/-- Polynomial-time computability of `succinctDAG`. -/
theorem computableInPolyTime_succinctDAG :
    ComputableInPolyTime
      (fun inp : SuccinctDAGInput ↦
        succinctDAG inp.1.1.1 inp.1.1.2 inp.1.2 inp.2.1 inp.2.2)
      encSuccinctDAGInput encKripke := by
  have hLayers : ComputableInPolyTime
      (fun inp : SuccinctDAGInput ↦
        succinctDAGLayers inp.1.1.1 inp.1.1.2 inp.1.2 inp.2.1 inp.2.2)
      encSuccinctDAGInput (encList encLayeredDAG) := by
    have hLeft := ComputableInPolyTime.fst
      (encPair (encPair encUnary encUnary) Boolean.encCode)
      (encPair encBool (encList (encList (encPair encBool encBool))))
    have hRight := ComputableInPolyTime.snd
      (encPair (encPair encUnary encUnary) Boolean.encCode)
      (encPair encBool (encList (encList (encPair encBool encBool))))
    have hQR := (ComputableInPolyTime.fst (encPair encUnary encUnary) Boolean.encCode).comp hLeft
    have hCode := (ComputableInPolyTime.snd (encPair encUnary encUnary) Boolean.encCode).comp hLeft
    have hQ := (ComputableInPolyTime.fst encUnary encUnary).comp hQR
    have hR := (ComputableInPolyTime.snd encUnary encUnary).comp hQR
    have hGates := (ComputableInPolyTime.fst (encList Boolean.encGate) (encList encNat)).comp hCode
    have hOuts := (ComputableInPolyTime.snd (encList Boolean.encGate) (encList encNat)).comp hCode
    have hWithMatch :=
      (ComputableInPolyTime.fst encBool (encList (encList (encPair encBool encBool)))).comp hRight
    have hBlocks :=
      (ComputableInPolyTime.snd encBool (encList (encList (encPair encBool encBool)))).comp hRight
    have hGLen := (ComputableInPolyTime.length_list Boolean.encGate).comp hGates
    have hW := computableInPolyTime_wireWidth.comp (hQ.prod hGLen)
    have hL1 : ComputableInPolyTime _ encSuccinctDAGInput (encList encLayeredDAG) :=
      ComputableInPolyTime.cons' (computableInPolyTime_varLayered.comp hR)
        (ComputableInPolyTime.const [])
    have hL2 := computableInPolyTime_evalLayered.comp ((hQ.prod hW).prod hGates)
    have hL3 := computableInPolyTime_gateLayered.comp ((hQ.prod hW).prod hGates)
    have hL4 := computableInPolyTime_outMapLayered.comp ((hR.prod hW).prod hOuts)
    have hL5 : ComputableInPolyTime _ encSuccinctDAGInput (encList encLayeredDAG) :=
      ComputableInPolyTime.ite' hWithMatch
        (computableInPolyTime_matchLayered.comp hQR) (ComputableInPolyTime.const [])
    have hL6 := computableInPolyTime_blockLayered.comp (hR.prod hBlocks)
    have app := ComputableInPolyTime.listAppend encLayeredDAG
    have h12 := app.comp (hL1.prod hL2)
    have h123 := app.comp (h12.prod hL3)
    have h1234 := app.comp (h123.prod hL4)
    have h12345 := app.comp (h1234.prod hL5)
    exact (app.comp (h12345.prod hL6)).of_enc_eq fun inp ↦
      congrArg (encList encLayeredDAG) (by
        rcases inp with ⟨⟨⟨q, r⟩, ⟨gates, outs⟩⟩, ⟨withMatch, blocks⟩⟩
        cases withMatch <;> rfl)
  exact (computableInPolyTime_assembleLayeredDAG.comp hLayers).of_enc_eq fun _ ↦ rfl

end Papers.arxiv_2601_12361
