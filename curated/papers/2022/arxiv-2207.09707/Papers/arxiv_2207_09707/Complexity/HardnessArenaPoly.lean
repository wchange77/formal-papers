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

public import Papers.arxiv_2207_09707.Complexity.HardnessArena
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Computability of the `ASPACE(2 ^ n)` Rosner Reduction

Proves that `w ↦ rosnerInstance M c₁ c₂ w` (`Complexity.HardnessArena`) is computable in
polynomial time (`computableInPolyTime_rosnerInstance`).

## Main results

* `Papers.arxiv_2207_09707.computableInPolyTime_rosnerInstance`: `rosnerInstance M c₁ c₂` is
  computable in polynomial time from binary inputs into `encBoundedCarefulInstance`.

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* A. Pnueli and R. Rosner, *On the Synthesis of a Reactive Module*, POPL 1989.
-/

public section

namespace Papers.arxiv_2207_09707

open Turing Turing.MultiTapeTM

/-! ### Polynomial-Time Computability of `rosnerInstance` -/

private theorem poly_congr {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encIn encOut := by
  rwa [show g = f from funext fun x => (h x).symm]

private theorem computableInPolyTime_rowOfPair :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => rowOfPair p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encBits := by
  let encIn := encPair encUnary (encPair encUnary encUnary)
  have hN : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have ha : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hb : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ => (q.2 == q.1.2.1) || (q.2 == q.1.2.2))
      (encPair encIn encUnary) encBool :=
    poly_congr
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd encIn encUnary)
          (ha.comp (ComputableInPolyTime.fst encIn encUnary)))
        (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd encIn encUnary)
          (hb.comp (ComputableInPolyTime.fst encIn encUnary))))
      fun _ => by simp only [Function.comp_apply]
  have hres := ComputableInPolyTime.mapToBitsWithInput
    (f := fun (p : ℕ × ℕ × ℕ) (v : ℕ) => (v == p.2.1) || (v == p.2.2))
    (list := fun (p : ℕ × ℕ × ℕ) => List.range p.1)
    (poly_congr (ComputableInPolyTime.range.comp hN) fun _ => by simp only [Function.comp_apply])
    hbody
  exact poly_congr hres fun _ => rfl

private theorem computableInPolyTime_rowOfRange :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => rowOfRange p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encBits := by
  let encIn := encPair encUnary (encPair encUnary encUnary)
  have hN : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hlo : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hhi : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ => decide (q.1.2.1 ≤ q.2) && decide (q.2 < q.1.2.2))
      (encPair encIn encUnary) encBool :=
    poly_congr
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_le.comp
          ((hlo.comp (ComputableInPolyTime.fst encIn encUnary)).prod
            (ComputableInPolyTime.snd encIn encUnary)))
        (ComputableInPolyTime.unary_lt.comp
          ((ComputableInPolyTime.snd encIn encUnary).prod
            (hhi.comp (ComputableInPolyTime.fst encIn encUnary)))))
      fun _ => by simp only [Function.comp_apply]
  have hres := ComputableInPolyTime.mapToBitsWithInput
    (f := fun (p : ℕ × ℕ × ℕ) (v : ℕ) => decide (p.2.1 ≤ v) && decide (v < p.2.2))
    (list := fun (p : ℕ × ℕ × ℕ) => List.range p.1)
    (poly_congr (ComputableInPolyTime.range.comp hN) fun _ => by simp only [Function.comp_apply])
    hbody
  exact poly_congr hres fun _ => rfl

private theorem poly_uadd {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => f x + g x) encIn encUnary :=
  ComputableInPolyTime.unary_add' hf hg

private theorem poly_umulConst {α : Type} {encIn : α ↪ List Bool} (c : ℕ) {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => c * f x) encIn encUnary :=
  poly_congr (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const c).prod hf))
    fun _ => rfl

private theorem poly_ltlAnd {α : Type} {encIn : α ↪ List Bool} {f g : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f encIn encLTLFormula)
    (hg : ComputableInPolyTime g encIn encLTLFormula) :
    ComputableInPolyTime (fun x => ltlAnd (f x) (g x)) encIn encLTLFormula :=
  poly_congr (computableInPolyTime_ltlAnd.comp (hf.prod hg)) fun _ => rfl

private theorem poly_ltlOr {α : Type} {encIn : α ↪ List Bool} {f g : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f encIn encLTLFormula)
    (hg : ComputableInPolyTime g encIn encLTLFormula) :
    ComputableInPolyTime (fun x => LTLFormula.or (f x) (g x)) encIn encLTLFormula :=
  poly_congr (computableInPolyTime_ltlOr.comp (hf.prod hg)) fun _ => rfl

private theorem poly_ltlNot {α : Type} {encIn : α ↪ List Bool} {f : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f encIn encLTLFormula) :
    ComputableInPolyTime (fun x => LTLFormula.not (f x)) encIn encLTLFormula :=
  poly_congr (computableInPolyTime_ltlNot.comp hf) fun _ => rfl

private theorem poly_ltlImp {α : Type} {encIn : α ↪ List Bool} {f g : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f encIn encLTLFormula)
    (hg : ComputableInPolyTime g encIn encLTLFormula) :
    ComputableInPolyTime (fun x => ltlImp (f x) (g x)) encIn encLTLFormula :=
  poly_congr (computableInPolyTime_ltlImp.comp (hf.prod hg)) fun _ => rfl

private theorem poly_ltlIff {α : Type} {encIn : α ↪ List Bool} {f g : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f encIn encLTLFormula)
    (hg : ComputableInPolyTime g encIn encLTLFormula) :
    ComputableInPolyTime (fun x => ltlIff (f x) (g x)) encIn encLTLFormula :=
  poly_congr (computableInPolyTime_ltlIff.comp (hf.prod hg)) fun _ => rfl

private theorem poly_ltlNextIter {α : Type} {encIn : α ↪ List Bool}
    {fn : α → ℕ} {fφ : α → LTLFormula ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hφ : ComputableInPolyTime fφ encIn encLTLFormula) :
    ComputableInPolyTime (fun x => ltlNextIter (fn x) (fφ x)) encIn encLTLFormula :=
  poly_congr (computableInPolyTime_ltlNextIter.comp (hn.prod hφ)) fun _ => rfl

private theorem poly_ltlAlways {α : Type} {encIn : α ↪ List Bool} {f : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f encIn encLTLFormula) :
    ComputableInPolyTime (fun x => ltlAlways (f x)) encIn encLTLFormula :=
  poly_congr (computableInPolyTime_ltlAlways.comp hf) fun _ => rfl

private theorem poly_ltlEventually {α : Type} {encIn : α ↪ List Bool} {f : α → LTLFormula ℕ}
    (hf : ComputableInPolyTime f encIn encLTLFormula) :
    ComputableInPolyTime (fun x => ltlEventually (f x)) encIn encLTLFormula :=
  poly_congr (computableInPolyTime_ltlEventually.comp hf) fun _ => rfl

private theorem poly_ltlAndConst {α ι : Type} {encIn : α ↪ List Bool}
    (l : List ι) (f : ι → α → LTLFormula ℕ)
    (hf : ∀ x ∈ l, ComputableInPolyTime (f x) encIn encLTLFormula) :
    ComputableInPolyTime (fun a => ltlAndList (l.map fun x => f x a)) encIn encLTLFormula :=
  poly_congr (computableInPolyTime_ltlAndList.comp (computableInPolyTime_mapConstList l f hf))
    fun _ => rfl

private theorem poly_bitsAppend {α : Type} {encIn : α ↪ List Bool}
    {f g : α → List Bool} (hf : ComputableInPolyTime f encIn encBits)
    (hg : ComputableInPolyTime g encIn encBits) :
    ComputableInPolyTime (fun x => f x ++ g x) encIn encBits :=
  ComputableInPolyTime.bitsAppend hf hg

private theorem poly_listAppend {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → List β} (hf : ComputableInPolyTime f encIn (encList encB))
    (hg : ComputableInPolyTime g encIn (encList encB)) :
    ComputableInPolyTime (fun x => f x ++ g x) encIn (encList encB) :=
  poly_congr ((ComputableInPolyTime.listAppend encB).comp (hf.prod hg)) fun _ => rfl

private theorem poly_replicateBits {α : Type} {encIn : α ↪ List Bool} {fn : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary) (b : Bool) :
    ComputableInPolyTime (fun x => List.replicate (fn x) b) encIn encBits := by
  have hmap := ComputableInPolyTime.mapToBitsWithInput
    (f := fun (_ : α) (_ : ℕ) => b)
    (list := fun x => List.range (fn x))
    (poly_congr (ComputableInPolyTime.range.comp hn) fun _ => by simp only [Function.comp_apply])
    (ComputableInPolyTime.const b)
  exact poly_congr hmap fun x => by
    apply List.ext_getElem <;> simp

private theorem computableInPolyTime_rosnerSysTurn {k : ℕ} (M : FinATMData k) :
    ComputableInPolyTime (fun m => rosnerSysTurn M m) encUnary encBits := by
  have hm : ComputableInPolyTime (fun m : ℕ => m) encUnary encUnary := ComputableInPolyTime.id'
  have h1 := poly_replicateBits (poly_umulConst 4 hm) true
  have h2 := poly_replicateBits (poly_uadd (ComputableInPolyTime.const 1) (poly_umulConst 2 hm))
    false
  let hctrl : List Bool :=
    List.replicate (M.numQ + 1) true ++
      (true :: (List.finRange M.numQ).map fun q => !M.isUniv q)
  exact poly_congr
    (poly_bitsAppend (ComputableInPolyTime.const [true]) <|
      poly_bitsAppend h1 <|
      poly_bitsAppend (ComputableInPolyTime.const hctrl) <|
      poly_bitsAppend (ComputableInPolyTime.const (List.replicate (14 + 9 * k) true)) <|
      poly_bitsAppend h2 (ComputableInPolyTime.const [true]))
    fun m => by simp [rosnerSysTurn_eq, hctrl, List.append_assoc]

private theorem computableInPolyTime_rosnerLabels (k numQ : ℕ) :
    ComputableInPolyTime (fun m => rosnerLabels k numQ m) encUnary (encList (encList encNat)) := by
  have hm : ComputableInPolyTime (fun m : ℕ => m) encUnary encUnary := ComputableInPolyTime.id'
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.range
  have hf1 := ComputableInPolyTime.flatMapWithInput
    (encB := encList encNat)
    (f := fun (_ : ℕ) (_ : ℕ) => ([[], [apBit1], [], [apBit1]] : List (List ℕ)))
    (list := List.range) hrange
    (ComputableInPolyTime.const (encOut := encList (encList encNat))
      ([[], [apBit1], [], [apBit1]] : List (List ℕ)))
  have hf2 := ComputableInPolyTime.flatMapWithInput
    (encB := encList encNat)
    (f := fun (_ : ℕ) (_ : ℕ) => ([[], [apBit1]] : List (List ℕ)))
    (list := List.range) hrange
    (ComputableInPolyTime.const (encOut := encList (encList encNat))
      ([[], [apBit1]] : List (List ℕ)))
  let cellSyms : List (List ℕ) :=
    [[apSym 0], [apSym 0, apHead], [apSym 1], [apSym 1, apHead], [apSym 2], [apSym 2, apHead]]
  let headSyms : List (List ℕ) := [[apSym 0], [apSym 1], [apSym 2]]
  let bCtrl : List (List ℕ) :=
    ((List.range (numQ + 1)).map fun q => [apQ q]) ++
      ((List.range (numQ + 1)).map fun q => [apQ q, apAddr0])
  let bMid : List (List ℕ) :=
    [[], [apBranch1]] ++ [[apOut 0], [apOut 1], [apOut 2]] ++ cellSyms ++
      ((List.range k).flatMap fun _ => cellSyms) ++ headSyms ++
      ((List.range k).flatMap fun _ => headSyms)
  exact poly_congr
    (poly_listAppend (ComputableInPolyTime.const [[apStart]]) <|
      poly_listAppend hf1 <|
      poly_listAppend (ComputableInPolyTime.const bCtrl) <|
      poly_listAppend (ComputableInPolyTime.const bMid) <|
      poly_listAppend (ComputableInPolyTime.const [[apEnd]]) <|
      poly_listAppend hf2 (ComputableInPolyTime.const [[]]))
    fun m => by simp [rosnerLabels_eq, bCtrl, bMid, cellSyms, headSyms, List.append_assoc]

private theorem poly_rowPair {α : Type} {encIn : α ↪ List Bool} {fN fa fb : α → ℕ}
    (hN : ComputableInPolyTime fN encIn encUnary)
    (ha : ComputableInPolyTime fa encIn encUnary)
    (hb : ComputableInPolyTime fb encIn encUnary) :
    ComputableInPolyTime (fun x => rowOfPair (fN x) (fa x) (fb x)) encIn encBits :=
  poly_congr (computableInPolyTime_rowOfPair.comp (hN.prod (ha.prod hb))) fun _ => rfl

private theorem poly_rowRange {α : Type} {encIn : α ↪ List Bool} {fN flo fhi : α → ℕ}
    (hN : ComputableInPolyTime fN encIn encUnary)
    (hlo : ComputableInPolyTime flo encIn encUnary)
    (hhi : ComputableInPolyTime fhi encIn encUnary) :
    ComputableInPolyTime (fun x => rowOfRange (fN x) (flo x) (fhi x)) encIn encBits :=
  poly_congr (computableInPolyTime_rowOfRange.comp (hN.prod (hlo.prod hhi))) fun _ => rfl

private theorem poly_replicateConst {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    (c : ℕ) {f : α → β} (hf : ComputableInPolyTime f encIn encB) :
    ComputableInPolyTime (fun x => List.replicate c (f x)) encIn (encList encB) :=
  ComputableInPolyTime.replicate (ComputableInPolyTime.const c) hf

private theorem computableInPolyTime_rosnerEdges {k : ℕ} (M : FinATMData k) :
    ComputableInPolyTime (fun m => rosnerEdges M m) encUnary (encList encBits) := by
  have hm : ComputableInPolyTime (fun m : ℕ => m) encUnary encUnary := ComputableInPolyTime.id'
  have hN : ComputableInPolyTime (fun m : ℕ => rosnerNumStates k M.numQ m) encUnary encUnary :=
    poly_congr
      (poly_uadd (poly_umulConst 6 hm) (ComputableInPolyTime.const (2 * M.numQ + 9 * k + 19)))
      fun m => by rw [rosnerNumStates_eq]; ring
  have hoffCtrl : ComputableInPolyTime (fun m : ℕ => offCtrl m) encUnary encUnary :=
    poly_uadd (ComputableInPolyTime.const 1) (poly_umulConst 4 hm)
  have hoffBranch : ComputableInPolyTime (fun m : ℕ => offBranch m M.numQ) encUnary encUnary :=
    poly_uadd hoffCtrl (ComputableInPolyTime.const (2 * (M.numQ + 1)))
  have hoffOut : ComputableInPolyTime (fun m : ℕ => offOut m M.numQ) encUnary encUnary :=
    poly_uadd hoffBranch (ComputableInPolyTime.const 2)
  have hoffInCell : ComputableInPolyTime (fun m : ℕ => offInCell m M.numQ) encUnary encUnary :=
    poly_uadd hoffOut (ComputableInPolyTime.const 3)
  have hoffWorkCell :
      ComputableInPolyTime (fun m : ℕ => offWorkCell m M.numQ) encUnary encUnary :=
    poly_uadd hoffInCell (ComputableInPolyTime.const 6)
  have hoffHeadIn :
      ComputableInPolyTime (fun m : ℕ => offHeadIn k m M.numQ) encUnary encUnary :=
    poly_uadd hoffWorkCell (ComputableInPolyTime.const (6 * k))
  have hoffHeadWork :
      ComputableInPolyTime (fun m : ℕ => offHeadWork k m M.numQ) encUnary encUnary :=
    poly_uadd hoffHeadIn (ComputableInPolyTime.const 3)
  have hoffEnd : ComputableInPolyTime (fun m : ℕ => offEnd k m M.numQ) encUnary encUnary :=
    poly_uadd hoffHeadWork (ComputableInPolyTime.const (3 * k))
  have hstSink : ComputableInPolyTime (fun m : ℕ => stSink k m M.numQ) encUnary encUnary :=
    poly_uadd (poly_uadd hoffEnd (ComputableInPolyTime.const 1)) (poly_umulConst 2 hm)
  have hbStart : ComputableInPolyTime
      (fun m : ℕ => [rowOfPair (rosnerNumStates k M.numQ m)
        (stAddr 0 true false) (stAddr 0 false true)]) encUnary (encList encBits) :=
    poly_replicateConst 1 (poly_rowPair hN (ComputableInPolyTime.const _)
      (ComputableInPolyTime.const _))
  have hbAddr : ComputableInPolyTime
      (fun m : ℕ => (List.range m).flatMap fun r =>
        if r + 1 < m then
          [ rowOfPair (rosnerNumStates k M.numQ m) (stAddr (r + 1) false false)
              (stAddr (r + 1) false true),
            rowOfPair (rosnerNumStates k M.numQ m) (stAddr (r + 1) false false)
              (stAddr (r + 1) false true),
            rowOfPair (rosnerNumStates k M.numQ m) (stAddr (r + 1) true false)
              (stAddr (r + 1) false true),
            rowOfPair (rosnerNumStates k M.numQ m) (stAddr (r + 1) true false)
              (stAddr (r + 1) false true) ]
        else
          [ rowOfRange (rosnerNumStates k M.numQ m) (stCtrl m M.numQ false 0)
              (stCtrl m M.numQ false 0 + (M.numQ + 1)),
            rowOfRange (rosnerNumStates k M.numQ m) (stCtrl m M.numQ false 0)
              (stCtrl m M.numQ false 0 + (M.numQ + 1)),
            rowOfRange (rosnerNumStates k M.numQ m) (stCtrl m M.numQ true 0)
              (stCtrl m M.numQ true 0 + (M.numQ + 1)),
            rowOfRange (rosnerNumStates k M.numQ m) (stCtrl m M.numQ true 0)
              (stCtrl m M.numQ true 0 + (M.numQ + 1)) ]) encUnary (encList encBits) := by
    let encP := encPair encUnary encUnary
    have hmp : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encP encUnary :=
      ComputableInPolyTime.fst _ _
    have hrp : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encP encUnary :=
      ComputableInPolyTime.snd _ _
    have hNp : ComputableInPolyTime (fun p : ℕ × ℕ => rosnerNumStates k M.numQ p.1)
        encP encUnary := poly_congr (hN.comp hmp) fun _ => rfl
    have hr1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1) encP encUnary :=
      poly_uadd hrp (ComputableInPolyTime.const 1)
    have hlt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 + 1 < p.1)) encP encBool :=
      poly_congr (ComputableInPolyTime.unary_lt.comp (hr1.prod hmp)) fun _ => rfl
    have hsFF : ComputableInPolyTime (fun p : ℕ × ℕ => stAddr (p.2 + 1) false false)
        encP encUnary :=
      poly_uadd (poly_uadd (poly_uadd (ComputableInPolyTime.const 1) (poly_umulConst 4 hr1))
        (ComputableInPolyTime.const 0)) (ComputableInPolyTime.const 0)
    have hsFT : ComputableInPolyTime (fun p : ℕ × ℕ => stAddr (p.2 + 1) false true)
        encP encUnary :=
      poly_uadd (poly_uadd (poly_uadd (ComputableInPolyTime.const 1) (poly_umulConst 4 hr1))
        (ComputableInPolyTime.const 0)) (ComputableInPolyTime.const 1)
    have hsTF : ComputableInPolyTime (fun p : ℕ × ℕ => stAddr (p.2 + 1) true false)
        encP encUnary :=
      poly_uadd (poly_uadd (poly_uadd (ComputableInPolyTime.const 1) (poly_umulConst 4 hr1))
        (ComputableInPolyTime.const 2)) (ComputableInPolyTime.const 0)
    have hT := poly_listAppend (poly_replicateConst 2 (poly_rowPair hNp hsFF hsFT))
      (poly_replicateConst 2 (poly_rowPair hNp hsTF hsFT))
    have hc0 : ComputableInPolyTime (fun p : ℕ × ℕ => stCtrl p.1 M.numQ false 0) encP encUnary :=
      poly_congr (hoffCtrl.comp hmp) fun p => by simp [stCtrl_eq]
    have hc1 : ComputableInPolyTime (fun p : ℕ × ℕ => stCtrl p.1 M.numQ true 0) encP encUnary :=
      poly_congr (poly_uadd (hoffCtrl.comp hmp) (ComputableInPolyTime.const (M.numQ + 1)))
        fun p => by simp [stCtrl_eq]
    have hE := poly_listAppend
      (poly_replicateConst 2
        (poly_rowRange hNp hc0 (poly_uadd hc0 (ComputableInPolyTime.const (M.numQ + 1)))))
      (poly_replicateConst 2
        (poly_rowRange hNp hc1 (poly_uadd hc1 (ComputableInPolyTime.const (M.numQ + 1)))))
    have hbody : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          if p.2 + 1 < p.1 then
            [ rowOfPair (rosnerNumStates k M.numQ p.1) (stAddr (p.2 + 1) false false)
                (stAddr (p.2 + 1) false true),
              rowOfPair (rosnerNumStates k M.numQ p.1) (stAddr (p.2 + 1) false false)
                (stAddr (p.2 + 1) false true),
              rowOfPair (rosnerNumStates k M.numQ p.1) (stAddr (p.2 + 1) true false)
                (stAddr (p.2 + 1) false true),
              rowOfPair (rosnerNumStates k M.numQ p.1) (stAddr (p.2 + 1) true false)
                (stAddr (p.2 + 1) false true) ]
          else
            [ rowOfRange (rosnerNumStates k M.numQ p.1) (stCtrl p.1 M.numQ false 0)
                (stCtrl p.1 M.numQ false 0 + (M.numQ + 1)),
              rowOfRange (rosnerNumStates k M.numQ p.1) (stCtrl p.1 M.numQ false 0)
                (stCtrl p.1 M.numQ false 0 + (M.numQ + 1)),
              rowOfRange (rosnerNumStates k M.numQ p.1) (stCtrl p.1 M.numQ true 0)
                (stCtrl p.1 M.numQ true 0 + (M.numQ + 1)),
              rowOfRange (rosnerNumStates k M.numQ p.1) (stCtrl p.1 M.numQ true 0)
                (stCtrl p.1 M.numQ true 0 + (M.numQ + 1)) ]) encP (encList encBits) :=
      poly_congr (hlt.ite' hT hE) fun p => by
        simp only [decide_eq_true_eq]
        split_ifs <;> rfl
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (m r : ℕ) =>
        if r + 1 < m then
          [ rowOfPair (rosnerNumStates k M.numQ m) (stAddr (r + 1) false false)
              (stAddr (r + 1) false true),
            rowOfPair (rosnerNumStates k M.numQ m) (stAddr (r + 1) false false)
              (stAddr (r + 1) false true),
            rowOfPair (rosnerNumStates k M.numQ m) (stAddr (r + 1) true false)
              (stAddr (r + 1) false true),
            rowOfPair (rosnerNumStates k M.numQ m) (stAddr (r + 1) true false)
              (stAddr (r + 1) false true) ]
        else
          [ rowOfRange (rosnerNumStates k M.numQ m) (stCtrl m M.numQ false 0)
              (stCtrl m M.numQ false 0 + (M.numQ + 1)),
            rowOfRange (rosnerNumStates k M.numQ m) (stCtrl m M.numQ false 0)
              (stCtrl m M.numQ false 0 + (M.numQ + 1)),
            rowOfRange (rosnerNumStates k M.numQ m) (stCtrl m M.numQ true 0)
              (stCtrl m M.numQ true 0 + (M.numQ + 1)),
            rowOfRange (rosnerNumStates k M.numQ m) (stCtrl m M.numQ true 0)
              (stCtrl m M.numQ true 0 + (M.numQ + 1)) ])
      (list := List.range) ComputableInPolyTime.range hbody
  have hbCtrl := poly_replicateConst (2 * (M.numQ + 1))
    (poly_rowRange hN hoffBranch (poly_uadd hoffBranch (ComputableInPolyTime.const 2)))
  have hbBranch := poly_replicateConst 2
    (poly_rowRange hN hoffOut (poly_uadd hoffOut (ComputableInPolyTime.const 3)))
  have hbOut := poly_replicateConst 3
    (poly_rowRange hN hoffInCell (poly_uadd hoffInCell (ComputableInPolyTime.const 6)))
  have hbInCell : ComputableInPolyTime
      (fun m : ℕ => List.replicate 6
        (if k = 0 then
          rowOfRange (rosnerNumStates k M.numQ m) (offHeadIn k m M.numQ)
            (offHeadIn k m M.numQ + 3)
         else
          rowOfRange (rosnerNumStates k M.numQ m) (offWorkCell m M.numQ)
            (offWorkCell m M.numQ + 6))) encUnary (encList encBits) := by
    by_cases hk : k = 0
    · simpa [hk] using poly_replicateConst 6
        (poly_rowRange hN hoffHeadIn (poly_uadd hoffHeadIn (ComputableInPolyTime.const 3)))
    · simpa [hk] using poly_replicateConst 6
        (poly_rowRange hN hoffWorkCell (poly_uadd hoffWorkCell (ComputableInPolyTime.const 6)))
  have hbWorkCell : ComputableInPolyTime
      (fun m : ℕ => (List.range k).flatMap fun j =>
        List.replicate 6
          (if j + 1 < k then
            rowOfRange (rosnerNumStates k M.numQ m) (offWorkCell m M.numQ + 6 * (j + 1))
              (offWorkCell m M.numQ + 6 * (j + 2))
           else
            rowOfRange (rosnerNumStates k M.numQ m) (offHeadIn k m M.numQ)
              (offHeadIn k m M.numQ + 3))) encUnary (encList encBits) := by
    have haux : ∀ l : List ℕ, ComputableInPolyTime
        (fun m : ℕ => l.flatMap fun j =>
          List.replicate 6
            (if j + 1 < k then
              rowOfRange (rosnerNumStates k M.numQ m) (offWorkCell m M.numQ + 6 * (j + 1))
                (offWorkCell m M.numQ + 6 * (j + 2))
             else
              rowOfRange (rosnerNumStates k M.numQ m) (offHeadIn k m M.numQ)
                (offHeadIn k m M.numQ + 3))) encUnary (encList encBits) := by
      intro l
      induction l with
      | nil => exact ComputableInPolyTime.const []
      | cons j js ih =>
        have hj : ComputableInPolyTime
            (fun m : ℕ => List.replicate 6
              (if j + 1 < k then
                rowOfRange (rosnerNumStates k M.numQ m) (offWorkCell m M.numQ + 6 * (j + 1))
                  (offWorkCell m M.numQ + 6 * (j + 2))
               else
                rowOfRange (rosnerNumStates k M.numQ m) (offHeadIn k m M.numQ)
                  (offHeadIn k m M.numQ + 3))) encUnary (encList encBits) := by
          split_ifs
          · exact poly_replicateConst 6
              (poly_rowRange hN (poly_uadd hoffWorkCell (ComputableInPolyTime.const _))
                (poly_uadd hoffWorkCell (ComputableInPolyTime.const _)))
          · exact poly_replicateConst 6
              (poly_rowRange hN hoffHeadIn (poly_uadd hoffHeadIn (ComputableInPolyTime.const 3)))
        exact poly_congr (poly_listAppend hj ih) fun _ => rfl
    exact haux (List.range k)
  have hbHeadIn : ComputableInPolyTime
      (fun m : ℕ => List.replicate 3
        (if k = 0 then
          rowOfPair (rosnerNumStates k M.numQ m) stStart (stEnd k m M.numQ)
         else
          rowOfRange (rosnerNumStates k M.numQ m) (offHeadWork k m M.numQ)
            (offHeadWork k m M.numQ + 3))) encUnary (encList encBits) := by
    by_cases hk : k = 0
    · subst hk
      exact poly_congr
        (poly_replicateConst 3 (poly_rowPair hN (ComputableInPolyTime.const stStart) hoffEnd))
        fun _ => by simp [stEnd_eq]
    · simpa [hk] using poly_replicateConst 3
        (poly_rowRange hN hoffHeadWork (poly_uadd hoffHeadWork (ComputableInPolyTime.const 3)))
  have hbHeadWork : ComputableInPolyTime
      (fun m : ℕ => (List.range k).flatMap fun j =>
        List.replicate 3
          (if j + 1 < k then
            rowOfRange (rosnerNumStates k M.numQ m) (offHeadWork k m M.numQ + 3 * (j + 1))
              (offHeadWork k m M.numQ + 3 * (j + 2))
           else
            rowOfPair (rosnerNumStates k M.numQ m) stStart (stEnd k m M.numQ)))
      encUnary (encList encBits) := by
    have haux : ∀ l : List ℕ, ComputableInPolyTime
        (fun m : ℕ => l.flatMap fun j =>
          List.replicate 3
            (if j + 1 < k then
              rowOfRange (rosnerNumStates k M.numQ m) (offHeadWork k m M.numQ + 3 * (j + 1))
                (offHeadWork k m M.numQ + 3 * (j + 2))
             else
              rowOfPair (rosnerNumStates k M.numQ m) stStart (stEnd k m M.numQ)))
        encUnary (encList encBits) := by
      intro l
      induction l with
      | nil => exact ComputableInPolyTime.const []
      | cons j js ih =>
        have hj : ComputableInPolyTime
            (fun m : ℕ => List.replicate 3
              (if j + 1 < k then
                rowOfRange (rosnerNumStates k M.numQ m) (offHeadWork k m M.numQ + 3 * (j + 1))
                  (offHeadWork k m M.numQ + 3 * (j + 2))
               else
                rowOfPair (rosnerNumStates k M.numQ m) stStart (stEnd k m M.numQ)))
            encUnary (encList encBits) := by
          split_ifs
          · exact poly_replicateConst 3
              (poly_rowRange hN (poly_uadd hoffHeadWork (ComputableInPolyTime.const _))
                (poly_uadd hoffHeadWork (ComputableInPolyTime.const _)))
          · exact poly_congr
              (poly_replicateConst 3 (poly_rowPair hN (ComputableInPolyTime.const stStart) hoffEnd))
              fun _ => rfl
        exact poly_congr (poly_listAppend hj ih) fun _ => rfl
    exact haux (List.range k)
  have hbEnd : ComputableInPolyTime
      (fun m : ℕ => [rowOfPair (rosnerNumStates k M.numQ m)
        (stTarget k m M.numQ 0 false) (stTarget k m M.numQ 0 true)]) encUnary (encList encBits) :=
    poly_replicateConst 1
      (poly_rowPair hN
        (poly_congr (poly_uadd hoffEnd (ComputableInPolyTime.const 1)) fun m => by
          simp [stTarget_eq])
        (poly_congr (poly_uadd hoffEnd (ComputableInPolyTime.const 2)) fun m => by
          simp [stTarget_eq]))
  have hbTarget : ComputableInPolyTime
      (fun m : ℕ => (List.range m).flatMap fun r =>
        if r + 1 < m then
          [ rowOfPair (rosnerNumStates k M.numQ m) (stTarget k m M.numQ (r + 1) false)
              (stTarget k m M.numQ (r + 1) true),
            rowOfPair (rosnerNumStates k M.numQ m) (stTarget k m M.numQ (r + 1) false)
              (stTarget k m M.numQ (r + 1) true) ]
        else
          [ rowOfPair (rosnerNumStates k M.numQ m) (stSink k m M.numQ) (stSink k m M.numQ),
            rowOfPair (rosnerNumStates k M.numQ m) (stSink k m M.numQ) (stSink k m M.numQ) ])
      encUnary (encList encBits) := by
    let encP := encPair encUnary encUnary
    have hmp : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encP encUnary :=
      ComputableInPolyTime.fst _ _
    have hrp : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encP encUnary :=
      ComputableInPolyTime.snd _ _
    have hNp : ComputableInPolyTime (fun p : ℕ × ℕ => rosnerNumStates k M.numQ p.1)
        encP encUnary := poly_congr (hN.comp hmp) fun _ => rfl
    have hr1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1) encP encUnary :=
      poly_uadd hrp (ComputableInPolyTime.const 1)
    have hlt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 + 1 < p.1)) encP encBool :=
      poly_congr (ComputableInPolyTime.unary_lt.comp (hr1.prod hmp)) fun _ => rfl
    have htF : ComputableInPolyTime (fun p : ℕ × ℕ => stTarget k p.1 M.numQ (p.2 + 1) false)
        encP encUnary :=
      poly_congr
        (poly_uadd (poly_uadd (hoffEnd.comp hmp) (ComputableInPolyTime.const 1))
          (poly_umulConst 2 hr1))
        fun p => by simp [stTarget_eq]
    have htT : ComputableInPolyTime (fun p : ℕ × ℕ => stTarget k p.1 M.numQ (p.2 + 1) true)
        encP encUnary :=
      poly_congr (poly_uadd htF (ComputableInPolyTime.const 1)) fun p => by simp [stTarget_eq]
    have hT := poly_replicateConst 2 (poly_rowPair hNp htF htT)
    have hSk : ComputableInPolyTime (fun p : ℕ × ℕ => stSink k p.1 M.numQ) encP encUnary :=
      poly_congr (hstSink.comp hmp) fun _ => rfl
    have hE := poly_replicateConst 2 (poly_rowPair hNp hSk hSk)
    have hbody : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          if p.2 + 1 < p.1 then
            [ rowOfPair (rosnerNumStates k M.numQ p.1) (stTarget k p.1 M.numQ (p.2 + 1) false)
                (stTarget k p.1 M.numQ (p.2 + 1) true),
              rowOfPair (rosnerNumStates k M.numQ p.1) (stTarget k p.1 M.numQ (p.2 + 1) false)
                (stTarget k p.1 M.numQ (p.2 + 1) true) ]
          else
            [ rowOfPair (rosnerNumStates k M.numQ p.1) (stSink k p.1 M.numQ) (stSink k p.1 M.numQ),
              rowOfPair (rosnerNumStates k M.numQ p.1) (stSink k p.1 M.numQ)
                (stSink k p.1 M.numQ) ]) encP (encList encBits) :=
      poly_congr (hlt.ite' hT hE) fun p => by
        simp only [decide_eq_true_eq]
        split_ifs <;> rfl
    exact ComputableInPolyTime.flatMapWithInput
      (f := fun (m r : ℕ) =>
        if r + 1 < m then
          [ rowOfPair (rosnerNumStates k M.numQ m) (stTarget k m M.numQ (r + 1) false)
              (stTarget k m M.numQ (r + 1) true),
            rowOfPair (rosnerNumStates k M.numQ m) (stTarget k m M.numQ (r + 1) false)
              (stTarget k m M.numQ (r + 1) true) ]
        else
          [ rowOfPair (rosnerNumStates k M.numQ m) (stSink k m M.numQ) (stSink k m M.numQ),
            rowOfPair (rosnerNumStates k M.numQ m) (stSink k m M.numQ) (stSink k m M.numQ) ])
      (list := List.range) ComputableInPolyTime.range hbody
  have hbSink : ComputableInPolyTime
      (fun m : ℕ => [rowOfPair (rosnerNumStates k M.numQ m)
        (stSink k m M.numQ) (stSink k m M.numQ)]) encUnary (encList encBits) :=
    poly_replicateConst 1 (poly_rowPair hN hstSink hstSink)
  exact poly_congr
    (poly_listAppend hbStart <| poly_listAppend hbAddr <| poly_listAppend hbCtrl <|
      poly_listAppend hbBranch <| poly_listAppend hbOut <| poly_listAppend hbInCell <|
      poly_listAppend hbWorkCell <| poly_listAppend hbHeadIn <| poly_listAppend hbHeadWork <|
      poly_listAppend hbEnd <| poly_listAppend hbTarget hbSink)
    fun m => by simp [rosnerEdges_eq, List.append_assoc]

private theorem computableInPolyTime_eqConstAt :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => eqConstAt p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encNat) encLTLFormula := by
  let encIn := encPair (encPair encUnary encUnary) encNat
  let encQ := encPair encIn encUnary
  have hoff : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hval : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encIn encNat :=
    ComputableInPolyTime.snd _ _
  have hbase := ComputableInPolyTime.fst encIn encUnary
  have hr : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd encIn encUnary
  have htest : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2.testBit q.2)
      encQ encBool :=
    poly_congr (ComputableInPolyTime.binary_testBit (hval.comp hbase) hr) fun _ => rfl
  have hbit : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => bitAt q.1.1.1 q.2)
      encQ encLTLFormula :=
    poly_ltlNextIter
      (poly_uadd (poly_uadd (poly_congr (hoff.comp hbase) fun _ => rfl)
        (ComputableInPolyTime.const 1)) hr)
      (ComputableInPolyTime.const (LTLFormula.atom apBit1))
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
        if q.1.2.testBit q.2 then bitAt q.1.1.1 q.2 else .not (bitAt q.1.1.1 q.2))
      encQ encLTLFormula :=
    poly_congr (htest.ite' hbit (poly_ltlNot hbit)) fun _ => rfl
  have hlist := ComputableInPolyTime.mapWithInput
    (f := fun (p : (ℕ × ℕ) × ℕ) (r : ℕ) =>
      if p.2.testBit r then bitAt p.1.1 r else .not (bitAt p.1.1 r))
    (list := fun (p : (ℕ × ℕ) × ℕ) => List.range p.1.2)
    (poly_congr (ComputableInPolyTime.range.comp hm) fun _ => by simp only [Function.comp_apply])
    hbody
  exact poly_congr (computableInPolyTime_ltlAndList.comp hlist) fun _ => rfl

private theorem computableInPolyTime_allOnesAt :
    ComputableInPolyTime (fun p : ℕ × ℕ => allOnesAt p.1 p.2)
      (encPair encUnary encUnary) encLTLFormula := by
  let encIn := encPair encUnary encUnary
  let encQ := encPair encIn encUnary
  have hbody : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => bitAt q.1.1 q.2)
      encQ encLTLFormula :=
    poly_ltlNextIter
      (poly_uadd
        (poly_uadd ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const (LTLFormula.atom apBit1))
  have hlist := ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × ℕ) (r : ℕ) => bitAt p.1 r)
    (list := fun (p : ℕ × ℕ) => List.range p.2)
    (poly_congr (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd _ _)) fun _ => by
      simp only [Function.comp_apply])
    hbody
  exact poly_congr (computableInPolyTime_ltlAndList.comp hlist) fun _ => rfl

private theorem computableInPolyTime_addrSucc :
    ComputableInPolyTime (fun p : ℕ × ℕ => addrSucc p.1 p.2)
      (encPair encUnary encUnary) encLTLFormula := by
  let encIn := encPair encUnary encUnary
  let encQ := encPair encIn encUnary
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hL : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hbase := ComputableInPolyTime.fst encIn encUnary
  have hr : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd encIn encUnary
  have hcarry : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => ltlAndList ((List.range q.2).map fun j => bitAt 0 j))
      encQ encLTLFormula :=
    poly_congr (computableInPolyTime_allOnesAt.comp ((ComputableInPolyTime.const 0).prod hr))
      fun _ => rfl
  have hb0 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => bitAt 0 q.2) encQ encLTLFormula :=
    poly_ltlNextIter (poly_uadd (ComputableInPolyTime.const 1) hr)
      (ComputableInPolyTime.const (LTLFormula.atom apBit1))
  have hbL : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => bitAt q.1.2 q.2) encQ encLTLFormula :=
    poly_ltlNextIter
      (poly_uadd (poly_uadd (poly_congr (hL.comp hbase) fun _ => rfl)
        (ComputableInPolyTime.const 1)) hr)
      (ComputableInPolyTime.const (LTLFormula.atom apBit1))
  have hbody := poly_ltlAnd
    (poly_ltlImp hcarry (poly_ltlIff hbL (poly_ltlNot hb0)))
    (poly_ltlImp (poly_ltlNot hcarry) (poly_ltlIff hbL hb0))
  have hlist := ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × ℕ) (r : ℕ) =>
      let carry := ltlAndList ((List.range r).map fun j => bitAt 0 j)
      ltlAnd
        (ltlImp carry (ltlIff (bitAt p.2 r) (.not (bitAt 0 r))))
        (ltlImp (.not carry) (ltlIff (bitAt p.2 r) (bitAt 0 r))))
    (list := fun (p : ℕ × ℕ) => List.range p.1)
    (poly_congr (ComputableInPolyTime.range.comp hm) fun _ => by simp only [Function.comp_apply])
    hbody
  exact poly_congr (computableInPolyTime_ltlAndList.comp hlist) fun _ => rfl

private theorem computableInPolyTime_isTargetAt :
    ComputableInPolyTime (fun p : ℕ × ℕ => isTargetAt p.1 p.2)
      (encPair encUnary encUnary) encLTLFormula := by
  let encIn := encPair encUnary encUnary
  let encQ := encPair encIn encUnary
  have hoff : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encIn encUnary :=
    ComputableInPolyTime.snd _ _
  have hbase := ComputableInPolyTime.fst encIn encUnary
  have hr : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd encIn encUnary
  have hbo : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => bitAt q.1.1 q.2) encQ encLTLFormula :=
    poly_ltlNextIter
      (poly_uadd (poly_uadd (poly_congr (hoff.comp hbase) fun _ => rfl)
        (ComputableInPolyTime.const 1)) hr)
      (ComputableInPolyTime.const (LTLFormula.atom apBit1))
  have hb0 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => bitAt 0 q.2) encQ encLTLFormula :=
    poly_ltlNextIter (poly_uadd (ComputableInPolyTime.const 1) hr)
      (ComputableInPolyTime.const (LTLFormula.atom apBit1))
  have hbody := poly_ltlIff hbo
    (poly_ltlEventually (poly_ltlAnd (ComputableInPolyTime.const (LTLFormula.atom apEnd)) hb0))
  have hlist := ComputableInPolyTime.mapWithInput
    (f := fun (p : ℕ × ℕ) (r : ℕ) =>
      ltlIff (bitAt p.1 r) (ltlEventually (ltlAnd (.atom apEnd) (bitAt 0 r))))
    (list := fun (p : ℕ × ℕ) => List.range p.2)
    (poly_congr (ComputableInPolyTime.range.comp hm) fun _ => by simp only [Function.comp_apply])
    hbody
  exact poly_congr (computableInPolyTime_ltlAndList.comp hlist) fun _ => rfl

private theorem computableInPolyTime_nextTargetFrom :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × LTLFormula ℕ => nextTargetFrom p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encLTLFormula) encLTLFormula := by
  let encIn := encPair (encPair encUnary encUnary) encLTLFormula
  have hoff : ComputableInPolyTime (fun p : (ℕ × ℕ) × LTLFormula ℕ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hm : ComputableInPolyTime (fun p : (ℕ × ℕ) × LTLFormula ℕ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hP : ComputableInPolyTime (fun p : (ℕ × ℕ) × LTLFormula ℕ => p.2) encIn encLTLFormula :=
    ComputableInPolyTime.snd _ _
  have htg : ComputableInPolyTime (fun p : (ℕ × ℕ) × LTLFormula ℕ => isTargetAt 0 p.1.2)
      encIn encLTLFormula :=
    poly_congr (computableInPolyTime_isTargetAt.comp ((ComputableInPolyTime.const 0).prod hm))
      fun _ => rfl
  have hlhs := poly_ltlAnd
    (poly_ltlNot (poly_ltlAnd (ComputableInPolyTime.const (LTLFormula.atom apStart)) htg))
    (ComputableInPolyTime.const (LTLFormula.not (LTLFormula.atom apEnd)))
  have hrhs := poly_ltlOr (ComputableInPolyTime.const (LTLFormula.atom apEnd))
    (poly_ltlAnd (ComputableInPolyTime.const (LTLFormula.atom apStart)) (poly_ltlAnd htg hP))
  have hunt := poly_congr (computableInPolyTime_ltlUntl.comp (hlhs.prod hrhs)) fun _ => rfl
  exact poly_ltlNextIter hoff hunt

private theorem poly_nextTarget {α : Type} {encIn : α ↪ List Bool}
    {foff fm : α → ℕ} {fP : α → LTLFormula ℕ}
    (hoff : ComputableInPolyTime foff encIn encUnary)
    (hm : ComputableInPolyTime fm encIn encUnary)
    (hP : ComputableInPolyTime fP encIn encLTLFormula) :
    ComputableInPolyTime (fun x => nextTargetFrom (foff x) (fm x) (fP x)) encIn encLTLFormula :=
  poly_congr (computableInPolyTime_nextTargetFrom.comp ((hoff.prod hm).prod hP)) fun _ => rfl

private theorem poly_targetIff {α : Type} {encIn : α ↪ List Bool}
    {foff fm : α → ℕ} {fC fP : α → LTLFormula ℕ}
    (hoff : ComputableInPolyTime foff encIn encUnary)
    (hm : ComputableInPolyTime fm encIn encUnary)
    (hC : ComputableInPolyTime fC encIn encLTLFormula)
    (hP : ComputableInPolyTime fP encIn encLTLFormula) :
    ComputableInPolyTime (fun x => targetIff (foff x) (fm x) (fC x) (fP x)) encIn encLTLFormula :=
  poly_ltlAnd (poly_ltlImp hC (poly_nextTarget hoff hm hP))
    (poly_ltlImp (poly_ltlNot hC) (poly_nextTarget hoff hm (poly_ltlNot hP)))

private theorem poly_matchCtxAt {k numQ : ℕ} (ctx : ActionCtx k numQ) :
    ComputableInPolyTime (fun m => matchCtxAt m ctx) encUnary encLTLFormula := by
  rcases ctx with ⟨q, br, hIn, hW⟩
  have hm : ComputableInPolyTime (fun m : ℕ => m) encUnary encUnary := ComputableInPolyTime.id'
  have h1 := poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const (LTLFormula.atom (apQ q.val)))
  have h2 : ComputableInPolyTime
      (fun m : ℕ => if br then ltlNextIter (m + 2) (.atom apBranch1)
        else .not (ltlNextIter (m + 2) (.atom apBranch1))) encUnary encLTLFormula := by
    cases br
    · exact poly_ltlNot (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 2))
        (ComputableInPolyTime.const (LTLFormula.atom apBranch1)))
    · exact poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 2))
        (ComputableInPolyTime.const (LTLFormula.atom apBranch1))
  have h3 := poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const (5 + k)))
    (ComputableInPolyTime.const (LTLFormula.atom (apSym hIn.val)))
  have h4 := poly_ltlAndConst (List.finRange k)
    (fun j m => ltlNextIter (m + 6 + k + j.val) (.atom (apSym (hW j).val)))
    fun j _ => poly_ltlNextIter
      (poly_uadd (poly_uadd (poly_uadd hm (ComputableInPolyTime.const 6))
        (ComputableInPolyTime.const k)) (ComputableInPolyTime.const j.val))
      (ComputableInPolyTime.const (LTLFormula.atom (apSym (hW j).val)))
  exact poly_congr (poly_ltlAnd h1 (poly_ltlAnd h2 (poly_ltlAnd h3 h4))) fun m => by
    simp only [matchCtxAt_eq, Nat.add_assoc]

private theorem computableInPolyTime_rosnerLTL {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) :
    ComputableInPolyTime (fun w => rosnerLTL M c₁ c₂ w) encBits encLTLFormula := by
  have hwLen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hm : ComputableInPolyTime (fun w : List Bool => rosnerAddrBits c₁ c₂ w.length)
      encBits encUnary :=
    poly_uadd (poly_uadd hwLen (ComputableInPolyTime.const (Nat.log2 (2 * c₁ + c₂ + 8))))
      (ComputableInPolyTime.const 4)
  have hL : ComputableInPolyTime
      (fun w : List Bool => rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
      encBits encUnary :=
    poly_uadd (poly_uadd hm (ComputableInPolyTime.const (2 * k))) (ComputableInPolyTime.const 6)
  have h1 : ComputableInPolyTime (fun _ : List Bool => ltlEndReached) encBits encLTLFormula :=
    ComputableInPolyTime.const ltlEndReached
  have h2 : ComputableInPolyTime (fun w => ltlEndLegal k (rosnerAddrBits c₁ c₂ w.length))
      encBits encLTLFormula :=
    poly_ltlAlways (poly_ltlImp (ComputableInPolyTime.const (LTLFormula.atom apStart))
      (poly_ltlImp (poly_ltlNextIter hL (ComputableInPolyTime.const (LTLFormula.atom apEnd)))
        (poly_ltlAnd
          (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.const (LTLFormula.atom (apQ 0))))
          (poly_ltlAnd
            (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 3))
              (ComputableInPolyTime.const (LTLFormula.atom (apOut 1))))
            (poly_congr
              (computableInPolyTime_allOnesAt.comp ((ComputableInPolyTime.const 0).prod hm))
              fun _ => rfl)))))
  have h3 : ComputableInPolyTime (fun w => ltlAddr k (rosnerAddrBits c₁ c₂ w.length))
      encBits encLTLFormula :=
    poly_ltlAnd
      (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const (LTLFormula.atom apAddr0)))
      (poly_ltlAlways (poly_ltlImp
        (poly_ltlAnd (ComputableInPolyTime.const (LTLFormula.atom apStart))
          (poly_ltlNot (poly_ltlNextIter hL (ComputableInPolyTime.const (LTLFormula.atom apEnd)))))
        (poly_congr (computableInPolyTime_addrSucc.comp (hm.prod hL)) fun _ => rfl)))
  have h4 : ComputableInPolyTime (fun w => ltlCtrlSame k M.numQ (rosnerAddrBits c₁ c₂ w.length))
      encBits encLTLFormula := by
    have hsameQ := poly_ltlAndConst (List.range (M.numQ + 1))
      (fun q (w : List Bool) =>
        ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 1) (.atom (apQ q)))
          (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
            rosnerAddrBits c₁ c₂ w.length + 1) (.atom (apQ q))))
      fun q _ => poly_ltlImp
        (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.const (LTLFormula.atom (apQ q))))
        (poly_ltlNextIter (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.const (LTLFormula.atom (apQ q))))
    have hsameBr := poly_ltlIff
      (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 2))
        (ComputableInPolyTime.const (LTLFormula.atom apBranch1)))
      (poly_ltlNextIter (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 2))
        (ComputableInPolyTime.const (LTLFormula.atom apBranch1)))
    have hsameOut := poly_ltlAndConst (List.range 3)
      (fun o (w : List Bool) =>
        ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 3) (.atom (apOut o)))
          (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
            rosnerAddrBits c₁ c₂ w.length + 3) (.atom (apOut o))))
      fun o _ => poly_ltlImp
        (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 3))
          (ComputableInPolyTime.const (LTLFormula.atom (apOut o))))
        (poly_ltlNextIter (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 3))
          (ComputableInPolyTime.const (LTLFormula.atom (apOut o))))
    have hsameHIn := poly_ltlAndConst (List.range 3)
      (fun s (w : List Bool) =>
        ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + k) (.atom (apSym s)))
          (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
            rosnerAddrBits c₁ c₂ w.length + 5 + k) (.atom (apSym s))))
      fun s _ => poly_ltlImp
        (poly_ltlNextIter
          (poly_uadd (poly_uadd hm (ComputableInPolyTime.const 5)) (ComputableInPolyTime.const k))
          (ComputableInPolyTime.const (LTLFormula.atom (apSym s))))
        (poly_ltlNextIter
          (poly_uadd (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 5))
            (ComputableInPolyTime.const k))
          (ComputableInPolyTime.const (LTLFormula.atom (apSym s))))
    have hsameHW := poly_ltlAndConst (List.finRange k)
      (fun j (w : List Bool) => ltlAndList ((List.range 3).map fun s =>
        ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val) (.atom (apSym s)))
          (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
            rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val) (.atom (apSym s)))))
      fun j _ => poly_ltlAndConst (List.range 3)
        (fun s (w : List Bool) =>
          ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val) (.atom (apSym s)))
            (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val) (.atom (apSym s))))
        fun s _ => poly_ltlImp
          (poly_ltlNextIter
            (poly_uadd (poly_uadd (poly_uadd hm (ComputableInPolyTime.const 6))
              (ComputableInPolyTime.const k)) (ComputableInPolyTime.const j.val))
            (ComputableInPolyTime.const (LTLFormula.atom (apSym s))))
          (poly_ltlNextIter
            (poly_uadd (poly_uadd (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 6))
              (ComputableInPolyTime.const k)) (ComputableInPolyTime.const j.val))
            (ComputableInPolyTime.const (LTLFormula.atom (apSym s))))
    exact poly_ltlAlways (poly_ltlImp
      (poly_ltlAnd (ComputableInPolyTime.const (LTLFormula.atom apStart))
        (poly_ltlAnd
          (poly_ltlNot (poly_ltlNextIter hL (ComputableInPolyTime.const (LTLFormula.atom apEnd))))
          (poly_ltlNot (poly_ltlNextIter
            (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.const (LTLFormula.atom apAddr0))))))
      (poly_ltlAnd hsameQ (poly_ltlAnd hsameBr (poly_ltlAnd hsameOut
        (poly_ltlAnd hsameHIn hsameHW)))))
  have h5 : ComputableInPolyTime (fun w => ltlHeadReadMatch k (rosnerAddrBits c₁ c₂ w.length))
      encBits encLTLFormula := by
    have hIn := poly_ltlAndConst (List.range 3)
      (fun s (w : List Bool) =>
        ltlImp
          (ltlAnd (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 4) (.atom apHead))
            (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 4) (.atom (apSym s))))
          (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + k) (.atom (apSym s))))
      fun s _ => poly_ltlImp
        (poly_ltlAnd
          (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 4))
            (ComputableInPolyTime.const (LTLFormula.atom apHead)))
          (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 4))
            (ComputableInPolyTime.const (LTLFormula.atom (apSym s)))))
        (poly_ltlNextIter
          (poly_uadd (poly_uadd hm (ComputableInPolyTime.const 5)) (ComputableInPolyTime.const k))
          (ComputableInPolyTime.const (LTLFormula.atom (apSym s))))
    have hW := poly_ltlAndConst (List.finRange k)
      (fun j (w : List Bool) => ltlAndList ((List.range 3).map fun s =>
        ltlImp
          (ltlAnd (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom apHead))
            (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom (apSym s))))
          (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val) (.atom (apSym s)))))
      fun j _ => poly_ltlAndConst (List.range 3)
        (fun s (w : List Bool) =>
          ltlImp
            (ltlAnd (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom apHead))
              (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom (apSym s))))
            (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 6 + k + j.val) (.atom (apSym s))))
        fun s _ => poly_ltlImp
          (poly_ltlAnd
            (poly_ltlNextIter
              (poly_uadd (poly_uadd hm (ComputableInPolyTime.const 5))
                (ComputableInPolyTime.const j.val))
              (ComputableInPolyTime.const (LTLFormula.atom apHead)))
            (poly_ltlNextIter
              (poly_uadd (poly_uadd hm (ComputableInPolyTime.const 5))
                (ComputableInPolyTime.const j.val))
              (ComputableInPolyTime.const (LTLFormula.atom (apSym s)))))
          (poly_ltlNextIter
            (poly_uadd (poly_uadd (poly_uadd hm (ComputableInPolyTime.const 6))
              (ComputableInPolyTime.const k)) (ComputableInPolyTime.const j.val))
            (ComputableInPolyTime.const (LTLFormula.atom (apSym s))))
    exact poly_ltlAlways (poly_ltlImp (ComputableInPolyTime.const (LTLFormula.atom apStart))
      (poly_ltlAnd hIn hW))
  have h6 : ComputableInPolyTime (fun w => ltlCtrlStep M (rosnerAddrBits c₁ c₂ w.length))
      encBits encLTLFormula := by
    have hbody := poly_ltlAndConst (allActionCtx k M.numQ)
      (fun ctx (w : List Bool) => ltlAndList ((List.finRange 3).map fun o =>
        let (q', o') := ctxNextQOut M ctx o
        ltlImp (ltlAnd (matchCtxAt (rosnerAddrBits c₁ c₂ w.length) ctx)
            (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 3) (.atom (apOut o.val))))
          (ltlAnd
            (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 1) (.atom (apQ q'.val)))
            (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 3) (.atom (apOut o'.val))))))
      fun ctx _ => poly_ltlAndConst (List.finRange 3)
        (fun o (w : List Bool) =>
          let (q', o') := ctxNextQOut M ctx o
          ltlImp (ltlAnd (matchCtxAt (rosnerAddrBits c₁ c₂ w.length) ctx)
              (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 3) (.atom (apOut o.val))))
            (ltlAnd
              (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                rosnerAddrBits c₁ c₂ w.length + 1) (.atom (apQ q'.val)))
              (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                rosnerAddrBits c₁ c₂ w.length + 3) (.atom (apOut o'.val)))))
        fun o _ =>
          poly_ltlImp
            (poly_ltlAnd (poly_congr ((poly_matchCtxAt ctx).comp hm) fun _ => rfl)
              (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 3))
                (ComputableInPolyTime.const (LTLFormula.atom (apOut o.val)))))
            (poly_ltlAnd
              (poly_ltlNextIter (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 1))
                (ComputableInPolyTime.const (LTLFormula.atom (apQ (ctxNextQOut M ctx o).1.val))))
              (poly_ltlNextIter (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 3))
                (ComputableInPolyTime.const (LTLFormula.atom (apOut (ctxNextQOut M ctx o).2.val)))))
    exact poly_ltlAlways (poly_ltlImp
      (poly_ltlAnd (ComputableInPolyTime.const (LTLFormula.atom apStart))
        (poly_ltlAnd
          (poly_ltlNot (poly_ltlNextIter hL (ComputableInPolyTime.const (LTLFormula.atom apEnd))))
          (poly_ltlNextIter (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.const (LTLFormula.atom apAddr0)))))
      hbody)
  have h7 : ComputableInPolyTime (fun w => ltlInit M c₁ c₂ w) encBits encLTLFormula := by
    have hshift : ComputableInPolyTime (fun w : List Bool => rosnerShift c₁ c₂ w.length)
        encBits encNat :=
      ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add'
          (poly_congr
            (ComputableInPolyTime.binary_mul.comp
              ((ComputableInPolyTime.const c₁).prod
                (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2) hwLen)))
            fun _ => rfl)
          (ComputableInPolyTime.const c₂))
        (ComputableInPolyTime.const 1)
    have hrangeW : ComputableInPolyTime (fun w : List Bool => List.range w.length)
        encBits (encList encUnary) :=
      poly_congr (ComputableInPolyTime.range.comp hwLen) fun _ => by simp only [Function.comp_apply]
    let encQ := encPair encBits encUnary
    have hbase := ComputableInPolyTime.fst encBits encUnary
    have hp : ComputableInPolyTime (fun q : List Bool × ℕ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd encBits encUnary
    have hm_q : ComputableInPolyTime (fun q : List Bool × ℕ => rosnerAddrBits c₁ c₂ q.1.length)
        encQ encUnary := poly_congr (hm.comp hbase) fun _ => rfl
    have h1p : ComputableInPolyTime (fun q : List Bool × ℕ => 1 + q.2) encQ encNat :=
      poly_congr (ComputableInPolyTime.unary_to_binary.comp
        (poly_uadd (ComputableInPolyTime.const 1) hp)) fun _ => rfl
    have heq1p : ComputableInPolyTime
        (fun q : List Bool × ℕ => eqConstAt 0 (rosnerAddrBits c₁ c₂ q.1.length) (1 + q.2))
        encQ encLTLFormula :=
      poly_congr
        (computableInPolyTime_eqConstAt.comp
          (((ComputableInPolyTime.const 0).prod hm_q).prod h1p))
        fun _ => rfl
    have hbitW : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.getD q.2 false)
        encQ encBool :=
      ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.bitsGetElem? hbase hp)
        (ComputableInPolyTime.const false)
    have hsymAtom : ComputableInPolyTime
        (fun q : List Bool × ℕ =>
          LTLFormula.atom (apSym (symToFin (some (q.1.getD q.2 false))).val))
        encQ encLTLFormula :=
      poly_congr
        (hbitW.ite' (ComputableInPolyTime.const (LTLFormula.atom (apSym 2)))
          (ComputableInPolyTime.const (LTLFormula.atom (apSym 1))))
        fun q => by cases q.1.getD q.2 false <;> rfl
    have hinCondBody := poly_ltlImp heq1p
      (poly_ltlNextIter (poly_uadd hm_q (ComputableInPolyTime.const 4)) hsymAtom)
    have hinPosConds := ComputableInPolyTime.mapWithInput
      (f := fun (w : List Bool) (p : ℕ) =>
        ltlImp (eqConstAt 0 (rosnerAddrBits c₁ c₂ w.length) (1 + p))
          (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 4)
            (.atom (apSym (symToFin (some (w.getD p false))).val))))
      (list := fun (w : List Bool) => List.range w.length)
      hrangeW hinCondBody
    have hinAnyList := ComputableInPolyTime.mapWithInput
      (f := fun (w : List Bool) (p : ℕ) => eqConstAt 0 (rosnerAddrBits c₁ c₂ w.length) (1 + p))
      (list := fun (w : List Bool) => List.range w.length)
      hrangeW heq1p
    have hinBlank := poly_ltlImp
      (poly_ltlNot (poly_congr (computableInPolyTime_ltlOrList.comp hinAnyList) fun _ => rfl))
      (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 4))
        (ComputableInPolyTime.const (LTLFormula.atom (apSym 0))))
    have heqShift : ComputableInPolyTime
        (fun w : List Bool =>
          eqConstAt 0 (rosnerAddrBits c₁ c₂ w.length) (rosnerShift c₁ c₂ w.length))
        encBits encLTLFormula :=
      poly_congr
        (computableInPolyTime_eqConstAt.comp
          (((ComputableInPolyTime.const 0).prod hm).prod hshift))
        fun _ => rfl
    have hworkConds := poly_ltlAndConst (List.finRange k)
      (fun j (w : List Bool) =>
        ltlAnd (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom (apSym 0)))
          (ltlIff (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom apHead))
            (eqConstAt 0 (rosnerAddrBits c₁ c₂ w.length) (rosnerShift c₁ c₂ w.length))))
      fun j _ => poly_ltlAnd
        (poly_ltlNextIter
          (poly_uadd (poly_uadd hm (ComputableInPolyTime.const 5))
            (ComputableInPolyTime.const j.val))
          (ComputableInPolyTime.const (LTLFormula.atom (apSym 0))))
        (poly_ltlIff
          (poly_ltlNextIter
            (poly_uadd (poly_uadd hm (ComputableInPolyTime.const 5))
              (ComputableInPolyTime.const j.val))
            (ComputableInPolyTime.const (LTLFormula.atom apHead)))
          heqShift)
    have hc0 : ComputableInPolyTime (fun w => initCellCond M c₁ c₂ w) encBits encLTLFormula :=
      poly_ltlAnd
        (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.const (LTLFormula.atom (apQ (1 + M.q₀.val))))) <|
      poly_ltlAnd
        (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 3))
          (ComputableInPolyTime.const (LTLFormula.atom (apOut 0)))) <|
      poly_ltlAnd
        (poly_ltlIff
          (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 4))
            (ComputableInPolyTime.const (LTLFormula.atom apHead)))
          (poly_congr
            (computableInPolyTime_eqConstAt.comp
              (((ComputableInPolyTime.const 0).prod hm).prod (ComputableInPolyTime.const 1)))
            fun _ => rfl)) <|
      poly_ltlAnd (poly_congr (computableInPolyTime_ltlAndList.comp hinPosConds) fun _ => rfl) <|
      poly_ltlAnd hinBlank hworkConds
    exact poly_ltlAnd hc0
      (poly_congr
        (computableInPolyTime_ltlNext.comp
          (computableInPolyTime_ltlUntl.comp
            ((poly_ltlImp (ComputableInPolyTime.const (LTLFormula.atom apStart)) hc0).prod
              (poly_ltlOr (ComputableInPolyTime.const (LTLFormula.atom apEnd))
                (poly_ltlAnd (ComputableInPolyTime.const (LTLFormula.atom apStart))
                  (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 1))
                    (ComputableInPolyTime.const (LTLFormula.atom apAddr0))))))))
        fun _ => rfl)
  have h8a : ComputableInPolyTime (fun w => ltlTargetStep0 M (rosnerAddrBits c₁ c₂ w.length))
      encBits encLTLFormula := by
    have hbody := poly_ltlAndConst (allActionCtx k M.numQ)
      (fun ctx (w : List Bool) => targetCtxStep0 M (rosnerAddrBits c₁ c₂ w.length) ctx)
      fun ctx _ => by
        have hinSym := poly_ltlAndConst (List.range 3)
          (fun s (w : List Bool) =>
            ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 4) (.atom (apSym s)))
              (nextTargetFrom 1 (rosnerAddrBits c₁ c₂ w.length)
                (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 4) (.atom (apSym s)))))
          fun s _ => poly_ltlImp
            (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 4))
              (ComputableInPolyTime.const (LTLFormula.atom (apSym s))))
            (poly_nextTarget (ComputableInPolyTime.const 1) hm
              (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 4))
                (ComputableInPolyTime.const (LTLFormula.atom (apSym s)))))
        have hinHeadCond : ComputableInPolyTime
            (fun w =>
              match ctxInDir M ctx with
              | .pos => ltlFF
              | .zero => ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 4) (.atom apHead)
              | .neg => .or (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 4) (.atom apHead))
                  (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                    rosnerAddrBits c₁ c₂ w.length + 4) (.atom apHead)))
            encBits encLTLFormula := by
          cases ctxInDir M ctx with
          | zero =>
            exact poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 4))
              (ComputableInPolyTime.const (LTLFormula.atom apHead))
          | neg =>
            exact poly_ltlOr
              (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 4))
                (ComputableInPolyTime.const (LTLFormula.atom apHead)))
              (poly_ltlNextIter (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 4))
                (ComputableInPolyTime.const (LTLFormula.atom apHead)))
          | pos => exact ComputableInPolyTime.const ltlFF
        have hinHead := poly_targetIff (ComputableInPolyTime.const 1) hm hinHeadCond
          (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 4))
            (ComputableInPolyTime.const (LTLFormula.atom apHead)))
        have hwork := poly_ltlAndConst (List.finRange k)
          (fun j (w : List Bool) =>
            let m := rosnerAddrBits c₁ c₂ w.length
            let L := rosnerPeriod k m
            let (wOpt, wDir) := ctxWorkAct M ctx j
            let keepSym := ltlAndList ((List.range 3).map fun s =>
              ltlImp (ltlNextIter (m + 5 + j.val) (.atom (apSym s)))
                (nextTargetFrom 1 m (ltlNextIter (m + 5 + j.val) (.atom (apSym s)))))
            let symCheck :=
              match wOpt with
              | none => keepSym
              | some wSym =>
                ltlAnd
                  (ltlImp (ltlNextIter (m + 5 + j.val) (.atom apHead))
                    (nextTargetFrom 1 m (ltlNextIter (m + 5 + j.val) (.atom (apSym wSym.val)))))
                  (ltlImp (.not (ltlNextIter (m + 5 + j.val) (.atom apHead))) keepSym)
            let wHeadCond : LTLFormula ℕ :=
              match wDir with
              | .pos => ltlFF
              | .zero => ltlNextIter (m + 5 + j.val) (.atom apHead)
              | .neg => ltlNextIter (L + m + 5 + j.val) (.atom apHead)
            ltlAnd symCheck (targetIff 1 m wHeadCond (ltlNextIter (m + 5 + j.val) (.atom apHead))))
          fun j _ => by
            have hmj := poly_uadd (poly_uadd hm (ComputableInPolyTime.const 5))
              (ComputableInPolyTime.const j.val)
            have hLmj := poly_uadd (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 5))
              (ComputableInPolyTime.const j.val)
            have hkeep := poly_ltlAndConst (List.range 3)
              (fun s (w : List Bool) =>
                ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom (apSym s)))
                  (nextTargetFrom 1 (rosnerAddrBits c₁ c₂ w.length)
                    (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom (apSym s)))))
              fun s _ => poly_ltlImp
                (poly_ltlNextIter hmj (ComputableInPolyTime.const (LTLFormula.atom (apSym s))))
                (poly_nextTarget (ComputableInPolyTime.const 1) hm
                  (poly_ltlNextIter hmj (ComputableInPolyTime.const (LTLFormula.atom (apSym s)))))
            have hsym : ComputableInPolyTime
                (fun w =>
                  match (ctxWorkAct M ctx j).1 with
                  | none => ltlAndList ((List.range 3).map fun s =>
                      ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val)
                          (.atom (apSym s)))
                        (nextTargetFrom 1 (rosnerAddrBits c₁ c₂ w.length)
                          (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val)
                            (.atom (apSym s)))))
                  | some wSym =>
                    ltlAnd
                      (ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val)
                          (.atom apHead))
                        (nextTargetFrom 1 (rosnerAddrBits c₁ c₂ w.length)
                          (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val)
                            (.atom (apSym wSym.val)))))
                      (ltlImp (.not (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val)
                          (.atom apHead)))
                        (ltlAndList ((List.range 3).map fun s =>
                          ltlImp (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val)
                              (.atom (apSym s)))
                            (nextTargetFrom 1 (rosnerAddrBits c₁ c₂ w.length)
                              (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val)
                                (.atom (apSym s))))))))
                encBits encLTLFormula := by
              cases (ctxWorkAct M ctx j).1 with
              | none => exact hkeep
              | some wSym =>
                exact poly_ltlAnd
                  (poly_ltlImp
                    (poly_ltlNextIter hmj (ComputableInPolyTime.const (LTLFormula.atom apHead)))
                    (poly_nextTarget (ComputableInPolyTime.const 1) hm
                      (poly_ltlNextIter hmj
                        (ComputableInPolyTime.const (LTLFormula.atom (apSym wSym.val))))))
                  (poly_ltlImp
                    (poly_ltlNot
                      (poly_ltlNextIter hmj (ComputableInPolyTime.const (LTLFormula.atom apHead))))
                    hkeep)
            have hwHeadCond : ComputableInPolyTime
                (fun w =>
                  match (ctxWorkAct M ctx j).2 with
                  | .pos => ltlFF
                  | .zero => ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom apHead)
                  | .neg => ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                      rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom apHead))
                encBits encLTLFormula := by
              cases (ctxWorkAct M ctx j).2 with
              | zero =>
                exact poly_ltlNextIter hmj (ComputableInPolyTime.const (LTLFormula.atom apHead))
              | neg =>
                exact poly_ltlNextIter hLmj (ComputableInPolyTime.const (LTLFormula.atom apHead))
              | pos => exact ComputableInPolyTime.const ltlFF
            exact poly_ltlAnd hsym
              (poly_targetIff (ComputableInPolyTime.const 1) hm hwHeadCond
                (poly_ltlNextIter hmj (ComputableInPolyTime.const (LTLFormula.atom apHead))))
        exact poly_ltlImp (poly_congr ((poly_matchCtxAt ctx).comp hm) fun _ => rfl)
          (poly_ltlAnd hinSym (poly_ltlAnd hinHead hwork))
    exact poly_ltlAlways (poly_ltlImp
      (poly_ltlAnd (ComputableInPolyTime.const (LTLFormula.atom apStart))
        (poly_ltlAnd
          (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.const (LTLFormula.atom apAddr0)))
          (poly_congr (computableInPolyTime_isTargetAt.comp
            ((ComputableInPolyTime.const 0).prod hm)) fun _ => rfl)))
      hbody)
  have h8b : ComputableInPolyTime
      (fun w => ltlTargetStepPos M w.length (rosnerAddrBits c₁ c₂ w.length))
      encBits encLTLFormula := by
    have hL1 := poly_uadd hL (ComputableInPolyTime.const 1)
    have h2L := poly_umulConst 2 hL
    have hw1 : ComputableInPolyTime (fun w : List Bool => w.length + 1) encBits encNat :=
      poly_congr (ComputableInPolyTime.unary_to_binary.comp
        (poly_uadd hwLen (ComputableInPolyTime.const 1))) fun _ => rfl
    have hw2 : ComputableInPolyTime (fun w : List Bool => w.length + 2) encBits encNat :=
      poly_congr (ComputableInPolyTime.unary_to_binary.comp
        (poly_uadd hwLen (ComputableInPolyTime.const 2))) fun _ => rfl
    have hRightBdy : ComputableInPolyTime
        (fun w : List Bool =>
          eqConstAt (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
            (rosnerAddrBits c₁ c₂ w.length) (w.length + 1))
        encBits encLTLFormula :=
      poly_congr (computableInPolyTime_eqConstAt.comp ((hL.prod hm).prod hw1)) fun _ => rfl
    have hPastRight : ComputableInPolyTime
        (fun w : List Bool =>
          eqConstAt (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
            (rosnerAddrBits c₁ c₂ w.length) (w.length + 2))
        encBits encLTLFormula :=
      poly_congr (computableInPolyTime_eqConstAt.comp ((hL.prod hm).prod hw2)) fun _ => rfl
    have hMax : ComputableInPolyTime
        (fun w : List Bool =>
          allOnesAt (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
            (rosnerAddrBits c₁ c₂ w.length))
        encBits encLTLFormula :=
      poly_congr (computableInPolyTime_allOnesAt.comp (hL.prod hm)) fun _ => rfl
    have hbody := poly_ltlAndConst (allActionCtx k M.numQ)
      (fun ctx (w : List Bool) => targetCtxStepPos M w.length (rosnerAddrBits c₁ c₂ w.length) ctx)
      fun ctx _ => by
        have hinSym := poly_ltlAndConst (List.range 3)
          (fun s (w : List Bool) =>
            ltlImp
              (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                rosnerAddrBits c₁ c₂ w.length + 4) (.atom (apSym s)))
              (nextTargetFrom (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1)
                (rosnerAddrBits c₁ c₂ w.length)
                (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 4) (.atom (apSym s)))))
          fun s _ => poly_ltlImp
            (poly_ltlNextIter (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 4))
              (ComputableInPolyTime.const (LTLFormula.atom (apSym s))))
            (poly_nextTarget hL1 hm
              (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 4))
                (ComputableInPolyTime.const (LTLFormula.atom (apSym s)))))
        have hinHeadCond : ComputableInPolyTime
            (fun w =>
              let m := rosnerAddrBits c₁ c₂ w.length
              let L := rosnerPeriod k m
              match ctxInDir M ctx with
              | .zero => ltlAnd (.not (eqConstAt L m (w.length + 2)))
                  (ltlNextIter (L + m + 4) (.atom apHead))
              | .pos =>
                ltlAnd (.not (eqConstAt L m (w.length + 2)))
                  (.or (ltlNextIter (m + 4) (.atom apHead))
                    (ltlAnd (eqConstAt L m (w.length + 1))
                      (ltlNextIter (L + m + 4) (.atom apHead))))
              | .neg => ltlAnd (.not (allOnesAt L m))
                  (ltlNextIter (2 * L + m + 4) (.atom apHead)))
            encBits encLTLFormula := by
          cases ctxInDir M ctx with
          | zero =>
            exact poly_ltlAnd (poly_ltlNot hPastRight)
              (poly_ltlNextIter (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 4))
                (ComputableInPolyTime.const (LTLFormula.atom apHead)))
          | neg =>
            exact poly_ltlAnd (poly_ltlNot hMax)
              (poly_ltlNextIter (poly_uadd (poly_uadd h2L hm) (ComputableInPolyTime.const 4))
                (ComputableInPolyTime.const (LTLFormula.atom apHead)))
          | pos =>
            exact poly_ltlAnd (poly_ltlNot hPastRight)
              (poly_ltlOr
                (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 4))
                  (ComputableInPolyTime.const (LTLFormula.atom apHead)))
                (poly_ltlAnd hRightBdy
                  (poly_ltlNextIter (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 4))
                    (ComputableInPolyTime.const (LTLFormula.atom apHead)))))
        have hinHead := poly_targetIff hL1 hm hinHeadCond
          (poly_ltlNextIter (poly_uadd hm (ComputableInPolyTime.const 4))
            (ComputableInPolyTime.const (LTLFormula.atom apHead)))
        have hwork := poly_ltlAndConst (List.finRange k)
          (fun j (w : List Bool) =>
            let m := rosnerAddrBits c₁ c₂ w.length
            let L := rosnerPeriod k m
            let (wOpt, wDir) := ctxWorkAct M ctx j
            let keepSym := ltlAndList ((List.range 3).map fun s =>
              ltlImp (ltlNextIter (L + m + 5 + j.val) (.atom (apSym s)))
                (nextTargetFrom (L + 1) m (ltlNextIter (m + 5 + j.val) (.atom (apSym s)))))
            let symCheck :=
              match wOpt with
              | none => keepSym
              | some wSym =>
                ltlAnd
                  (ltlImp (ltlNextIter (L + m + 5 + j.val) (.atom apHead))
                    (nextTargetFrom (L + 1) m
                      (ltlNextIter (m + 5 + j.val) (.atom (apSym wSym.val)))))
                  (ltlImp (.not (ltlNextIter (L + m + 5 + j.val) (.atom apHead))) keepSym)
            let wHeadCond : LTLFormula ℕ :=
              match wDir with
              | .pos => ltlNextIter (m + 5 + j.val) (.atom apHead)
              | .zero => ltlNextIter (L + m + 5 + j.val) (.atom apHead)
              | .neg => ltlAnd (.not (allOnesAt L m))
                  (ltlNextIter (2 * L + m + 5 + j.val) (.atom apHead))
            ltlAnd symCheck
              (targetIff (L + 1) m wHeadCond (ltlNextIter (m + 5 + j.val) (.atom apHead))))
          fun j _ => by
            have hmj := poly_uadd (poly_uadd hm (ComputableInPolyTime.const 5))
              (ComputableInPolyTime.const j.val)
            have hLmj := poly_uadd (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 5))
              (ComputableInPolyTime.const j.val)
            have h2Lmj := poly_uadd (poly_uadd (poly_uadd h2L hm) (ComputableInPolyTime.const 5))
              (ComputableInPolyTime.const j.val)
            have hkeep := poly_ltlAndConst (List.range 3)
              (fun s (w : List Bool) =>
                ltlImp
                  (ltlNextIter (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                    rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom (apSym s)))
                  (nextTargetFrom (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1)
                    (rosnerAddrBits c₁ c₂ w.length)
                    (ltlNextIter (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) (.atom (apSym s)))))
              fun s _ => poly_ltlImp
                (poly_ltlNextIter hLmj (ComputableInPolyTime.const (LTLFormula.atom (apSym s))))
                (poly_nextTarget hL1 hm
                  (poly_ltlNextIter hmj (ComputableInPolyTime.const (LTLFormula.atom (apSym s)))))
            have hsym : ComputableInPolyTime
                (fun w =>
                  let m := rosnerAddrBits c₁ c₂ w.length
                  let L := rosnerPeriod k m
                  match (ctxWorkAct M ctx j).1 with
                  | none => ltlAndList ((List.range 3).map fun s =>
                      ltlImp (ltlNextIter (L + m + 5 + j.val) (.atom (apSym s)))
                        (nextTargetFrom (L + 1) m (ltlNextIter (m + 5 + j.val) (.atom (apSym s)))))
                  | some wSym =>
                    ltlAnd
                      (ltlImp (ltlNextIter (L + m + 5 + j.val) (.atom apHead))
                        (nextTargetFrom (L + 1) m
                          (ltlNextIter (m + 5 + j.val) (.atom (apSym wSym.val)))))
                      (ltlImp (.not (ltlNextIter (L + m + 5 + j.val) (.atom apHead)))
                        (ltlAndList ((List.range 3).map fun s =>
                          ltlImp (ltlNextIter (L + m + 5 + j.val) (.atom (apSym s)))
                            (nextTargetFrom (L + 1) m
                              (ltlNextIter (m + 5 + j.val) (.atom (apSym s))))))))
                encBits encLTLFormula := by
              cases (ctxWorkAct M ctx j).1 with
              | none => exact hkeep
              | some wSym =>
                exact poly_ltlAnd
                  (poly_ltlImp
                    (poly_ltlNextIter hLmj (ComputableInPolyTime.const (LTLFormula.atom apHead)))
                    (poly_nextTarget hL1 hm
                      (poly_ltlNextIter hmj
                        (ComputableInPolyTime.const (LTLFormula.atom (apSym wSym.val))))))
                  (poly_ltlImp
                    (poly_ltlNot
                      (poly_ltlNextIter hLmj (ComputableInPolyTime.const (LTLFormula.atom apHead))))
                    hkeep)
            have hwHeadCond : ComputableInPolyTime
                (fun w =>
                  let m := rosnerAddrBits c₁ c₂ w.length
                  let L := rosnerPeriod k m
                  match (ctxWorkAct M ctx j).2 with
                  | .pos => ltlNextIter (m + 5 + j.val) (.atom apHead)
                  | .zero => ltlNextIter (L + m + 5 + j.val) (.atom apHead)
                  | .neg => ltlAnd (.not (allOnesAt L m))
                      (ltlNextIter (2 * L + m + 5 + j.val) (.atom apHead)))
                encBits encLTLFormula := by
              cases (ctxWorkAct M ctx j).2 with
              | zero =>
                exact poly_ltlNextIter hLmj (ComputableInPolyTime.const (LTLFormula.atom apHead))
              | neg =>
                exact poly_ltlAnd (poly_ltlNot hMax)
                  (poly_ltlNextIter h2Lmj (ComputableInPolyTime.const (LTLFormula.atom apHead)))
              | pos =>
                exact poly_ltlNextIter hmj (ComputableInPolyTime.const (LTLFormula.atom apHead))
            exact poly_ltlAnd hsym
              (poly_targetIff hL1 hm hwHeadCond
                (poly_ltlNextIter hmj (ComputableInPolyTime.const (LTLFormula.atom apHead))))
        exact poly_ltlImp (poly_congr ((poly_matchCtxAt ctx).comp hm) fun _ => rfl)
          (poly_ltlAnd hinSym (poly_ltlAnd hinHead hwork))
    exact poly_ltlAlways (poly_ltlImp
      (poly_ltlAnd (ComputableInPolyTime.const (LTLFormula.atom apStart))
        (poly_ltlAnd
          (poly_ltlNot (poly_ltlNextIter hL (ComputableInPolyTime.const (LTLFormula.atom apEnd))))
          (poly_ltlAnd
            (poly_ltlNot (poly_ltlNextIter
              (poly_uadd (poly_uadd hL hm) (ComputableInPolyTime.const 1))
              (ComputableInPolyTime.const (LTLFormula.atom apAddr0))))
            (poly_congr (computableInPolyTime_isTargetAt.comp (hL.prod hm)) fun _ => rfl))))
      hbody)
  exact poly_ltlAnd h1 <| poly_ltlAnd h2 <| poly_ltlAnd h3 <| poly_ltlAnd h4 <|
    poly_ltlAnd h5 <| poly_ltlAnd h6 <| poly_ltlAnd h7 <| poly_ltlAnd h8a h8b

/-- The reduction `w ↦ rosnerInstance M c₁ c₂ w` is computable in polynomial time. -/
theorem computableInPolyTime_rosnerInstance {k : ℕ} (M : FinATMData k) (c₁ c₂ : ℕ) :
    ComputableInPolyTime (fun w => rosnerInstance M c₁ c₂ w) encBits encBoundedCarefulInstance := by
  have hm : ComputableInPolyTime (fun w : List Bool => rosnerAddrBits c₁ c₂ w.length)
      encBits encUnary :=
    poly_uadd (poly_uadd ComputableInPolyTime.length_bits
      (ComputableInPolyTime.const (Nat.log2 (2 * c₁ + c₂ + 8))))
      (ComputableInPolyTime.const 4)
  have hN : ComputableInPolyTime (fun w : List Bool => rosnerNumStates k M.numQ
      (rosnerAddrBits c₁ c₂ w.length)) encBits encUnary :=
    poly_congr
      (poly_uadd (poly_umulConst 6 hm) (ComputableInPolyTime.const (2 * M.numQ + 9 * k + 19)))
      fun w => by rw [rosnerNumStates_eq]; ring
  have hturn := poly_congr ((computableInPolyTime_rosnerSysTurn M).comp hm) fun _ => rfl
  have hedges := poly_congr ((computableInPolyTime_rosnerEdges M).comp hm) fun _ => rfl
  have hlbls := poly_congr ((computableInPolyTime_rosnerLabels k M.numQ).comp hm) fun _ => rfl
  have hltl := computableInPolyTime_rosnerLTL M c₁ c₂
  exact poly_congr
    (computableInPolyTime_toCareful2P.comp
      ((hN.prod (ComputableInPolyTime.const stStart)).prod
        (hturn.prod (hedges.prod (hlbls.prod hltl)))))
    fun _ => rfl

end Papers.arxiv_2207_09707
