module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Navarro, Francisco Olivares,
   "Optimal-Time Contextual Pattern Matching in Compressed Space", arXiv:2606.31030,
   https://arxiv.org/abs/2606.31030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31030.DistPredMem
public import CslibFrontier.DataStructure.FusionTree.WordRAM.MSBProgram
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.WramOmega
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Word-RAM `O(log log Δ)` Query Program for Distance-Sensitive Predecessor

This module defines `queryCode w : Code .standard 1056` and proves `queryCode_spec`:
for any sorted `w`-bit key list `keys` (`4 ≤ w`) represented via `DistPred.Structure.Rep`,
finger queries `(t, j₀)` with `j₀ < keys.length` and `t ≤ keys[j₀]` return `predIndex keys t`
in `O(1 + log log(keys[j₀] - t + 2))` standard word-RAM instructions, preserving memory and inputs.

## Main definitions

* `Papers.arxiv_2606_31030.DistPred.Reg`: caller-visible register interface.
* `Papers.arxiv_2606_31030.DistPred.queryCode`: 1056-register standard word-RAM query program.

## Main results

* `Papers.arxiv_2606_31030.DistPred.queryCode_spec`: exact finger predecessor in
  `O(1 + log log(keys[j₀] - t + 2))` standard word-RAM instructions.
-/

public section

namespace Papers.arxiv_2606_31030.DistPred

open Cslib.WordRAM Cslib.DataStructure.FusionTree Cslib.DataStructure.FusionTree.WordRAM
open Cslib.WordRAM.Multiword
open Papers.arxiv_2606_31030.FKS Finset

/-! ## Word-RAM `O(log log Δ)` query program (`Code .standard 1056`) -/

/- Caller-visible register interface for `DistPred.queryCode w : Code .standard 1056`. -/
namespace Reg
/-- Input register: base address of the `DistPred.Structure` (preserved). -/
abbrev base : Fin 1056 := 0
/-- Input register: query threshold `t` (preserved). -/
abbrev query : Fin 1056 := 1
/-- Input register: finger index `j₀ < keys.length` with `t ≤ keys[j₀]` (preserved). -/
abbrev finger : Fin 1056 := 2
/-- Output register: `1` if a predecessor exists, `0` if none. -/
abbrev found : Fin 1056 := 3
/-- Output register: predecessor index `i` when `found = 1`. -/
abbrev index : Fin 1056 := 4
end Reg

private abbrev rZero : Fin 1056 := 5
private abbrev rOne : Fin 1056 := 6
private abbrev rW : Fin 1056 := 7
private abbrev rKeyToIdx : Fin 1056 := 8
private abbrev rBPtrBase : Fin 1056 := 9
private abbrev rRMinBase : Fin 1056 := 10
private abbrev rHPtrBase : Fin 1056 := 11
private abbrev rB0 : Fin 1056 := 12
private abbrev rR0 : Fin 1056 := 13
private abbrev rK : Fin 1056 := 14
private abbrev rQt : Fin 1056 := 15
private abbrev rLo : Fin 1056 := 16
private abbrev rHi : Fin 1056 := 17
private abbrev rMid : Fin 1056 := 18
private abbrev rB1 : Fin 1056 := 19
private abbrev rB2 : Fin 1056 := 20
private abbrev rFksFound : Fin 1056 := 21
private abbrev rTreePtr : Fin 1056 := 22
private abbrev rKeyAns : Fin 1056 := 23
private abbrev rFtFound : Fin 1056 := 24
private abbrev rHasBlock : Fin 1056 := 25
private abbrev rTmp : Fin 1056 := 26
private abbrev rTmp2 : Fin 1056 := 27

private def embedFKS : Fin 24 → Fin 1056 := fun i => ⟨32 + i.val, by omega⟩
private def embedMSB : Fin (Bank.capacity 44 + 4) → Fin 1056 := fun i =>
  ⟨32 + i.val, by dsimp [Bank.capacity]; omega⟩
private def embedFT : Fin QueryProgram.registers → Fin 1056 := fun i =>
  ⟨32 + i.val, by dsimp [QueryProgram.registers]; omega⟩

private theorem embedFKS_inj : Function.Injective embedFKS := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega

private theorem embedMSB_inj : Function.Injective embedMSB := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp [embedMSB] at this; omega

private theorem embedFT_inj : Function.Injective embedFT := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp [embedFT] at this; omega

private def callFKS (rTbl rKey rFoundOut rV1Out rV2Out : Fin 1056) : Code .standard 1056 :=
  .seq (.op (.copy (embedFKS FKS.Reg.base) rTbl)) <|
  .seq (.op (.copy (embedFKS FKS.Reg.key) rKey)) <|
  .seq (FKS.lookupCode.rename embedFKS) <|
  .seq (.op (.copy rFoundOut (embedFKS FKS.Reg.found))) <|
  .seq (.op (.copy rV1Out (embedFKS FKS.Reg.val1))) <|
  .op (.copy rV2Out (embedFKS FKS.Reg.val2))

private def callMSB (w : ℕ) (rIn rOut : Fin 1056) : Code .standard 1056 :=
  .seq (.op (.copy (embedMSB Bank.inputReg) rIn)) <|
  .seq ((MSB.Program.scalarCode w).rename embedMSB) <|
  .op (.copy rOut (embedMSB MSB.Program.output))

private def callFT (w : ℕ) (rPtr rQ rFoundOut rValOut : Fin 1056) : Code .standard 1056 :=
  .seq (.op (.copy (embedFT QueryProgram.pointer) rPtr)) <|
  .seq (.op (.copy (embedFT QueryProgram.query) rQ)) <|
  .seq ((QueryProgram.code w).rename embedFT) <|
  .seq (.op (.copy rFoundOut (embedFT QueryProgram.found))) <|
  .op (.copy rValOut (embedFT QueryProgram.value))

private theorem callMSB_spec {w v : ℕ} (hw : 4 ≤ w) (rIn rOut : Fin 1056)
    {x : Data 1056} (hx : x.regs rIn = v) (hv : Fits w v) :
    ∃ y, ExecWithin w (callMSB w rIn rOut) x y 200002 ∧
      y.mem = x.mem ∧
      y.regs rOut = v.log2 ∧
      (∀ i : Fin 1056, i.val < 32 → i ≠ rOut → y.regs i = x.regs i) := by
  let x1 := x.set (embedMSB Bank.inputReg) v
  have hex1 : ExecWithin (B := .standard) w (.op (.copy (embedMSB Bank.inputReg) rIn)) x x1 1 := by
    simpa [hx] using ExecWithin.copy (B := .standard) (w := w)
      (d := embedMSB Bank.inputReg) (s := rIn) (x := x)
  have hcin : (x1.comap embedMSB).regs Bank.inputReg = v := by
    change x1.regs (embedMSB Bank.inputReg) = v
    simp [x1]
  obtain ⟨yc, hexc, hyout, hycm⟩ := MSB.Program.exec_scalarCode (w := w) (by omega)
    (x1.comap embedMSB) (by rwa [hcin])
  rw [hcin] at hyout
  obtain ⟨x2, hex2, hcomap, hframe⟩ := ExecWithin.rename_post_of_exec embedMSB_inj hexc
  have hx2m : x2.mem = x.mem := by
    have := congrArg Data.mem hcomap; exact this.trans hycm
  have hx2out : x2.regs (embedMSB MSB.Program.output) = v.log2 :=
    (congrArg (fun d => d.regs MSB.Program.output) hcomap).trans hyout
  let y := x2.set rOut v.log2
  have hex3 : ExecWithin (B := .standard) w
      (.op (.copy rOut (embedMSB MSB.Program.output))) x2 y 1 := by
    simpa [hx2out] using ExecWithin.copy (B := .standard) (w := w)
      (d := rOut) (s := embedMSB MSB.Program.output) (x := x2)
  refine ⟨y, (hex1.seq (hex2.seq hex3)).mono (by omega), by simpa [y] using hx2m,
    by simp [y], fun i hi hne => ?_⟩
  have hnot : ∀ j, embedMSB j ≠ i := fun j h => by
    have := congrArg Fin.val h; dsimp [embedMSB] at this; omega
  have h1x : x1.regs i = x.regs i := by
    simp [x1, Data.set_regs, Function.update_of_ne (Ne.symm (hnot Bank.inputReg))]
  simp [y, Data.set_regs, Function.update_of_ne hne, hframe i hnot, h1x]

private theorem log_le_one_of_le {w n : ℕ} (hw : 2 ≤ w) (hn : n ≤ w) : Nat.log w n ≤ 1 := by
  by_cases h0 : n = 0
  · simp [h0]
  · have hlt : n < w ^ 2 := by nlinarith
    have := Nat.log_lt_of_lt_pow h0 hlt
    omega

private theorem callFT_spec {w p q : ℕ} (hw : 4 ≤ w) {xs : List ℕ}
    (hlen : xs.length ≤ w) (hs : xs.Pairwise (· < ·)) (hk : ∀ k ∈ xs, Fits w k)
    (rPtr rQ rF rV : Fin 1056)
    (hrQ : rQ.val < 32) (hrF : rF.val < 32) (hdisj : rF ≠ rV)
    {x : Data 1056}
    (hxp : x.regs rPtr = p) (hxq : x.regs rQ = q)
    (hr : WordRAM.Rep (parameterWords w) (Tree.build (branching w) xs) p x.mem)
    (ha : ArenaFits w p (Tree.build (branching w) xs)) (hq : Fits w q) :
    ∃ y, ExecWithin w (callFT w rPtr rQ rF rV) x y 6200004 ∧
      y.mem = x.mem ∧
      (∀ i : Fin 1056, i.val < 32 → i ≠ rF → i ≠ rV → y.regs i = x.regs i) ∧
      ((y.regs rF = 0 ∧ ∀ k ∈ xs, q < k) ∨
       (y.regs rF = 1 ∧ y.regs rV ∈ xs ∧ y.regs rV ≤ q ∧ ∀ k ∈ xs, k ≤ q → k ≤ y.regs rV)) := by
  let x1a := x.set (embedFT QueryProgram.pointer) p
  let x1 := x1a.set (embedFT QueryProgram.query) q
  have hex1a : ExecWithin (B := .standard) w
      (.op (.copy (embedFT QueryProgram.pointer) rPtr)) x x1a 1 := by
    simpa [x1a, hxp] using ExecWithin.copy (B := .standard) (w := w)
      (d := embedFT QueryProgram.pointer) (s := rPtr) (x := x)
  have hex1b : ExecWithin (B := .standard) w
      (.op (.copy (embedFT QueryProgram.query) rQ)) x1a x1 1 := by
    have hne : rQ ≠ embedFT QueryProgram.pointer := by
      intro h; have := congrArg Fin.val h; dsimp [embedFT] at this; omega
    have h2 := ExecWithin.copy (B := .standard) (w := w)
      (d := embedFT QueryProgram.query) (s := rQ) (x := x1a)
    simpa [x1, x1a, Data.set_regs, Function.update_of_ne hne, hxq] using h2
  have hcp : (x1.comap embedFT).regs QueryProgram.pointer = p := by
    change x1.regs (embedFT QueryProgram.pointer) = p
    simp [x1, x1a, embedFT, QueryProgram.pointer, QueryProgram.query]
  have hcq : (x1.comap embedFT).regs QueryProgram.query = q := by
    change x1.regs (embedFT QueryProgram.query) = q
    simp [x1, embedFT]
  obtain ⟨yc, hexc, hdone⟩ := QueryProgram.exec_build (by omega) hcq hcp hs hk hr ha hq
  have hlog := log_le_one_of_le (by omega) hlen
  have hexc' : ExecWithin w (QueryProgram.code w) (x1.comap embedFT) yc 6200000 :=
    hexc.mono (by omega)
  obtain ⟨x2, hex2, hcomap, hframe⟩ := ExecWithin.rename_post_of_exec embedFT_inj hexc'
  have hx2m : x2.mem = x.mem := (congrArg Data.mem hcomap).trans hdone.mem_eq
  have hx2f : x2.regs (embedFT QueryProgram.found) = yc.regs QueryProgram.found :=
    congrArg (fun d => d.regs QueryProgram.found) hcomap
  have hx2v : x2.regs (embedFT QueryProgram.value) = yc.regs QueryProgram.value :=
    congrArg (fun d => d.regs QueryProgram.value) hcomap
  let x3a := x2.set rF (yc.regs QueryProgram.found)
  let y := x3a.set rV (yc.regs QueryProgram.value)
  have hex3a : ExecWithin (B := .standard) w
      (.op (.copy rF (embedFT QueryProgram.found))) x2 x3a 1 := by
    simpa [x3a, hx2f] using ExecWithin.copy (B := .standard) (w := w)
      (d := rF) (s := embedFT QueryProgram.found) (x := x2)
  have hex3b : ExecWithin (B := .standard) w
      (.op (.copy rV (embedFT QueryProgram.value))) x3a y 1 := by
    have hne : embedFT QueryProgram.value ≠ rF := by
      intro h; have := congrArg Fin.val h; dsimp [embedFT] at this; omega
    have h2 := ExecWithin.copy (B := .standard) (w := w)
      (d := rV) (s := embedFT QueryProgram.value) (x := x3a)
    simpa [y, x3a, Data.set_regs, Function.update_of_ne hne, hx2v] using h2
  refine ⟨y, (hex1a.seq (hex1b.seq (hex2.seq (hex3a.seq hex3b)))).mono (by omega),
    by simpa [y, x3a] using hx2m, ?_, ?_⟩
  · intro i hi h1 h2
    have hnot : ∀ j, embedFT j ≠ i := fun j h => by
      have := congrArg Fin.val h; dsimp [embedFT] at this; omega
    have h1x : x1.regs i = x.regs i := by
      simp [x1, x1a, Data.set_regs, Function.update_of_ne (Ne.symm (hnot QueryProgram.query)),
        Function.update_of_ne (Ne.symm (hnot QueryProgram.pointer))]
    simp [y, x3a, Data.set_regs, Function.update_of_ne h2, Function.update_of_ne h1,
      hframe i hnot, h1x]
  · have hfle := hdone.found_le
    by_cases hf0 : yc.regs QueryProgram.found = 0
    · left
      have hans : QueryProgram.answer yc = none := by simp [QueryProgram.answer, hf0]
      exact ⟨by simp [y, x3a, Data.set_regs, Function.update_of_ne hdisj, hf0],
        (QueryProgram.answer_none_iff hs hdone).mp hans⟩
    · right
      have hf1 : yc.regs QueryProgram.found = 1 := by omega
      have hans : QueryProgram.answer yc = some (yc.regs QueryProgram.value) := by
        simp [QueryProgram.answer, hf0]
      have hspec := (QueryProgram.answer_some_iff hs hdone).mp hans
      exact ⟨by simp [y, x3a, Data.set_regs, Function.update_of_ne hdisj, hf1],
        by simpa [y] using hspec.1, by simpa [y] using hspec.2.1,
        by simpa [y] using hspec.2.2⟩

/-! ## Small-mode, binary-search, and blocked-mode query subroutines -/

private def querySmallCode (w : ℕ) : Code .standard 1056 :=
  .seq (callFT w rTreePtr Reg.query rFtFound rKeyAns) <|
  .branch (.eq rFtFound rOne)
    (callFKS rKeyToIdx rKeyAns Reg.found Reg.index rTmp)
    (ram[ Reg.found ← rZero ])

private def bsearchBody : Code .standard 1056 :=
  .seq (ram[
    rMid ← rLo + rHi;
    rMid ← rMid >>> rOne;
    rTmp ← rHPtrBase + rMid;
    rTmp ← *rTmp;
    rTmp2 ← Reg.query >>> rMid
  ]) <|
  .seq (callFKS rTmp rTmp2 rFksFound rB1 rB2) <|
  .branch (.eq rFksFound rOne)
    (ram[ rHi ← rMid ])
    (ram[ rLo ← rMid + rOne ])

private def bsearchLoop : Code .standard 1056 :=
  .loop (.lt rLo rHi) bsearchBody

private def bsearchAfterCode : Code .standard 1056 :=
  .seq (ram[
    rTmp ← rHPtrBase + rLo;
    rTmp ← *rTmp;
    rTmp2 ← Reg.query >>> rLo
  ]) <|
  .seq (callFKS rTmp rTmp2 rFksFound rB1 rB2) <|
  .seq (.branch (.eq rLo rZero)
    (ram[ rB0 ← rB1 ])
    (ram[
      rTmp ← rLo - rOne;
      rTmp2 ← Reg.query >>> rTmp;
      rTmp2 ← rTmp2 &&& rOne;
      if rTmp2 = rZero then [ rB0 ← rB1 - rOne ] else [ rB0 ← rB2 ]
    ])) <|
  ram[ rHasBlock ← rOne ]

private def caseQtPresentCode : Code .standard 1056 :=
  .seq (ram[
    rTmp ← rRMinBase + rB1;
    rR0 ← *rTmp
  ]) <|
  .branch (.lt Reg.query rR0)
    (ram[
      if rB1 = rZero then [ rHasBlock ← rZero ]
      else [ rB0 ← rB1 - rOne; rHasBlock ← rOne ]
    ])
    (.seq (ram[ rLo ← rZero; rHi ← rK ]) (.seq bsearchLoop bsearchAfterCode))

private def caseQtAbsentCode : Code .standard 1056 :=
  .seq (ram[ rTmp2 ← rQt + rOne ]) <|
  .seq (callFKS rTmp rTmp2 rFksFound rB1 rB2) <|
  ram[
    if rB1 = rZero then [ rHasBlock ← rZero ]
    else [ rB0 ← rB1 - rOne; rHasBlock ← rOne ]
  ]

private def caseDiffBlockCode (w : ℕ) : Code .standard 1056 :=
  .seq (ram[ rTmp ← rR0 - Reg.query ]) <|
  .seq (callMSB w rTmp rK) <|
  .seq (ram[
    rK ← rK + rOne;
    rQt ← Reg.query >>> rK;
    rTmp ← rHPtrBase + rK;
    rTmp ← *rTmp
  ]) <|
  .seq (callFKS rTmp rQt rFksFound rB1 rB2) <|
  .branch (.eq rFksFound rOne) caseQtPresentCode caseQtAbsentCode

private def finishBlockCode (w : ℕ) : Code .standard 1056 :=
  .branch (.eq rHasBlock rOne)
    (.seq (ram[
      rTmp ← rBPtrBase + rB0;
      rTreePtr ← *rTmp
    ]) <|
    .seq (callFT w rTreePtr Reg.query rFtFound rKeyAns) <|
    callFKS rKeyToIdx rKeyAns Reg.found Reg.index rTmp)
    (ram[ Reg.found ← rZero ])

private def queryBlockedCode (w : ℕ) : Code .standard 1056 :=
  .seq (ram[
    rB0 ← Reg.finger / rW;
    rTmp ← rRMinBase + rB0;
    rR0 ← *rTmp
  ]) <|
  .seq (.branch (.lt Reg.query rR0) (caseDiffBlockCode w) (ram[ rHasBlock ← rOne ])) <|
  finishBlockCode w

/-- Standard word-RAM query program for `DistPred.Structure`. Reads `(Reg.base, Reg.query,
Reg.finger)`, preserves memory and all three inputs, and writes `(Reg.found, Reg.index)`. -/
def queryCode (w : ℕ) : Code .standard 1056 :=
  .seq (ram[
    rZero ← #0;
    rOne ← #1;
    Reg.found ← rZero;
    Reg.index ← rZero;
    rHasBlock ← rZero;
    rTmp ← *Reg.base;
    rTmp2 ← Reg.base + rOne;
    rW ← *rTmp2;
    rTmp2 ← rTmp2 + rOne;
    rKeyToIdx ← *rTmp2;
    rTmp2 ← rTmp2 + rOne;
    rTreePtr ← *rTmp2;
    rTmp2 ← rTmp2 + rOne;
    rBPtrBase ← *rTmp2;
    rTmp2 ← rTmp2 + rOne;
    rRMinBase ← *rTmp2;
    rTmp2 ← rTmp2 + rOne;
    rHPtrBase ← *rTmp2
  ]) <|
  .branch (.eq rTmp rZero) (querySmallCode w) (queryBlockedCode w)

/-! ## Verification of `queryCode` -/

private theorem two_mul_lt_two_pow {w : ℕ} (hw : 4 ≤ w) : 2 * w < 2 ^ w := by
  induction w with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · have := ih hk; rw [pow_succ]; omega
    · have : k = 3 := by omega
      subst this; decide

private theorem callFKS_spec_lt32 {w tblAddr k : ℕ} (hw : 4 ≤ w) {entries : List Entry}
    (hnodup : (entries.map Entry.key).Nodup) (T : FKS.Table w entries)
    (rTbl rKey rF rV1 rV2 : Fin 1056)
    (hrK : rKey.val < 32)
    (hrF : rF.val < 32) (hrV1 : rV1.val < 32)
    (hdisj : rF ≠ rV1 ∧ rF ≠ rV2 ∧ rV1 ≠ rV2)
    {x : Data 1056}
    (hxt : x.regs rTbl = tblAddr) (hxk : x.regs rKey = k)
    (hk : Fits w k) (harena : Fits w (tblAddr + T.span)) (hrep : T.Rep tblAddr x.mem) :
    ∃ y, ExecWithin w (callFKS rTbl rKey rF rV1 rV2) x y 120 ∧
      y.mem = x.mem ∧
      (∀ i : Fin 1056, i.val < 32 → i ≠ rF → i ≠ rV1 → i ≠ rV2 → y.regs i = x.regs i) ∧
      (match listLookup entries k with
       | some (v1, v2) => y.regs rF = 1 ∧ y.regs rV1 = v1 ∧ y.regs rV2 = v2
       | none => y.regs rF = 0) := by
  let x1a := x.set (embedFKS FKS.Reg.base) tblAddr
  let x1 := x1a.set (embedFKS FKS.Reg.key) k
  have hex1a : ExecWithin (B := .standard) w
      (.op (.copy (embedFKS FKS.Reg.base) rTbl)) x x1a 1 := by
    simpa [x1a, hxt] using ExecWithin.copy (B := .standard) (w := w)
      (d := embedFKS FKS.Reg.base) (s := rTbl) (x := x)
  have hex1b : ExecWithin (B := .standard) w
      (.op (.copy (embedFKS FKS.Reg.key) rKey)) x1a x1 1 := by
    have hne : rKey ≠ embedFKS FKS.Reg.base := by
      intro h; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    have h2 := ExecWithin.copy (B := .standard) (w := w)
      (d := embedFKS FKS.Reg.key) (s := rKey) (x := x1a)
    simpa [x1, x1a, Data.set_regs, Function.update_of_ne hne, hxk] using h2
  have hcb : (x1.comap embedFKS).regs FKS.Reg.base = tblAddr := by
    change x1.regs (embedFKS FKS.Reg.base) = tblAddr
    have hne : embedFKS FKS.Reg.base ≠ embedFKS FKS.Reg.key := embedFKS_inj.ne (by decide)
    simp [x1, x1a, Data.set_regs, Function.update_of_ne hne]
  have hck : (x1.comap embedFKS).regs FKS.Reg.key = k := by
    change x1.regs (embedFKS FKS.Reg.key) = k
    simp [x1, embedFKS]
  have hcm : (x1.comap embedFKS).mem = x.mem := rfl
  obtain ⟨yc, hexc, hycm, _, _, hyres⟩ :=
    FKS.lookupCode_spec hw hnodup T hcb hck hk harena (by rwa [hcm])
  obtain ⟨x2, hex2, hcomap, hframe⟩ := ExecWithin.rename_post_of_exec embedFKS_inj hexc
  have hx2m : x2.mem = x.mem := (congrArg Data.mem hcomap).trans hycm
  have hx2f : x2.regs (embedFKS FKS.Reg.found) = yc.regs FKS.Reg.found :=
    congrArg (fun d => d.regs FKS.Reg.found) hcomap
  have hx2v1 : x2.regs (embedFKS FKS.Reg.val1) = yc.regs FKS.Reg.val1 :=
    congrArg (fun d => d.regs FKS.Reg.val1) hcomap
  have hx2v2 : x2.regs (embedFKS FKS.Reg.val2) = yc.regs FKS.Reg.val2 :=
    congrArg (fun d => d.regs FKS.Reg.val2) hcomap
  let x3a := x2.set rF (yc.regs FKS.Reg.found)
  let x3b := x3a.set rV1 (yc.regs FKS.Reg.val1)
  let y := x3b.set rV2 (yc.regs FKS.Reg.val2)
  have hex3a : ExecWithin (B := .standard) w
      (.op (.copy rF (embedFKS FKS.Reg.found))) x2 x3a 1 := by
    simpa [x3a, hx2f] using ExecWithin.copy (B := .standard) (w := w)
      (d := rF) (s := embedFKS FKS.Reg.found) (x := x2)
  have hex3b : ExecWithin (B := .standard) w
      (.op (.copy rV1 (embedFKS FKS.Reg.val1))) x3a x3b 1 := by
    have hne1 : embedFKS FKS.Reg.val1 ≠ rF := by
      intro h; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    have h2 := ExecWithin.copy (B := .standard) (w := w)
      (d := rV1) (s := embedFKS FKS.Reg.val1) (x := x3a)
    simpa [x3b, x3a, Data.set_regs, Function.update_of_ne hne1, hx2v1] using h2
  have hex3c : ExecWithin (B := .standard) w
      (.op (.copy rV2 (embedFKS FKS.Reg.val2))) x3b y 1 := by
    have hne2a : embedFKS FKS.Reg.val2 ≠ rV1 := by
      intro h; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    have hne2b : embedFKS FKS.Reg.val2 ≠ rF := by
      intro h; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    have h3 := ExecWithin.copy (B := .standard) (w := w)
      (d := rV2) (s := embedFKS FKS.Reg.val2) (x := x3b)
    simpa [y, x3b, x3a, Data.set_regs, Function.update_of_ne hne2a,
      Function.update_of_ne hne2b, hx2v2] using h3
  refine ⟨y,
    (hex1a.seq (hex1b.seq (hex2.seq (hex3a.seq (hex3b.seq hex3c))))).mono (by omega),
    by simpa [y, x3b, x3a] using hx2m, ?_, ?_⟩
  · intro i hi h1 h2 h3
    have hnot : ∀ j, embedFKS j ≠ i := fun j h => by
      have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    have h1x : x1.regs i = x.regs i := by
      simp [x1, x1a, Data.set_regs, Function.update_of_ne (Ne.symm (hnot FKS.Reg.key)),
        Function.update_of_ne (Ne.symm (hnot FKS.Reg.base))]
    simp [y, x3b, x3a, Data.set_regs, Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1, hframe i hnot, h1x]
  · cases hl : listLookup entries k with
    | none =>
      rw [hl] at hyres
      simp [y, x3b, x3a, Data.set_regs, Function.update_of_ne hdisj.2.1,
        Function.update_of_ne hdisj.1, hyres]
    | some pr =>
      rw [hl] at hyres
      refine ⟨?_, ?_, ?_⟩
      · simp [y, x3b, x3a, Data.set_regs, Function.update_of_ne hdisj.2.1,
          Function.update_of_ne hdisj.1, hyres.1]
      · simp [y, x3b, x3a, Data.set_regs, Function.update_of_ne hdisj.2.2, hyres.2.1]
      · simp [y, Data.set_regs, hyres.2.2]

private def bsearchBudget (d : ℕ) : ℕ :=
  if d = 0 then 2 else 135 * (Nat.log 2 d + 1) + 2

private theorem bsearchBudget_step {d d' : ℕ} (hd : 0 < d) (hdiv : d' ≤ d / 2) :
    135 + bsearchBudget d' ≤ bsearchBudget d := by
  unfold bsearchBudget
  have hdne : d ≠ 0 := by omega
  simp only [hdne, ↓reduceIte]
  by_cases h0 : d' = 0
  · simp only [h0, ↓reduceIte]; omega
  · simp only [h0, ↓reduceIte]
    have hd2 : 2 ≤ d := by omega
    have hlog1 : Nat.log 2 d' ≤ Nat.log 2 (d / 2) := Nat.log_mono_right hdiv
    have hlog2 : Nat.log 2 (d / 2) + 1 = Nat.log 2 d := by
      rw [Nat.log_of_one_lt_of_le (by omega) hd2]
    omega

private theorem bsearchLoop_spec {w baseAddr t : ℕ} (hw : 4 ≤ w) {keys : List ℕ}
    (hlarge : ¬ keys.length ≤ w)
    (S : Structure w keys (by omega))
    (ht : Fits w t) (harena : Fits w (baseAddr + S.span))
    (d : ℕ) :
    ∀ (x : Data 1056) (lo hi : ℕ),
      hi - lo = d → lo ≤ hi → hi ≤ w →
      x.regs rLo = lo → x.regs rHi = hi →
      x.regs Reg.query = t → x.regs rOne = 1 →
      x.regs rHPtrBase = S.hPtrBase baseAddr →
      S.Rep baseAddr x.mem →
      (listLookup (prefixEntries w keys (by omega) hi) (t >>> hi)).isSome →
      (0 < lo → listLookup (prefixEntries w keys (by omega) (lo - 1)) (t >>> (lo - 1)) = none) →
      ∃ y hstar, ExecWithin w bsearchLoop x y (bsearchBudget d) ∧
        y.mem = x.mem ∧
        y.regs rLo = hstar ∧ y.regs rHi = hstar ∧ hstar ≤ hi ∧
        (listLookup (prefixEntries w keys (by omega) hstar) (t >>> hstar)).isSome ∧
        (0 < hstar →
          listLookup (prefixEntries w keys (by omega) (hstar - 1)) (t >>> (hstar - 1)) = none) ∧
        (∀ i : Fin 1056, i.val < 32 →
          i ≠ rLo → i ≠ rHi → i ≠ rMid → i ≠ rTmp → i ≠ rTmp2 →
          i ≠ rFksFound → i ≠ rB1 → i ≠ rB2 → y.regs i = x.regs i) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x lo hi hd hle hhiw hxlo hxhi hxq hxo hxhp hrep hhi_some hlo_none
    by_cases hd0 : d = 0
    · have heq : lo = hi := by omega
      have hcond : ¬(Cond.lt rLo rHi).Holds x := by simp [Cond.holds_lt, hxlo, hxhi, heq]
      refine ⟨x, lo, (Exec.loop_exit hcond).within.mono (by simp [bsearchBudget, hd0]),
        rfl, hxlo, by rw [hxhi, heq], le_of_eq heq, by rwa [heq], hlo_none,
        fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
    · have hlt : lo < hi := by omega
      have hcond : (Cond.lt rLo rHi).Holds x := by simp [Cond.holds_lt, hxlo, hxhi, hlt]
      let mid := (lo + hi) / 2
      have hmid_lo : lo ≤ mid := by omega
      have hmid_hi : mid < hi := by omega
      have hmid_fin : mid < w + 1 := by omega
      have h2w := two_mul_lt_two_pow hw
      have hf_sum : Fits w (lo + hi) := by change lo + hi < 2 ^ w; omega
      have hf_mid : Fits w mid := by change mid < 2 ^ w; omega
      have hf_hp : Fits w (S.hPtrBase baseAddr + mid) :=
        harena.of_le (Nat.le_of_lt (S.hPtrBase_add_lt_span hlarge baseAddr (by omega)))
      have hf_qmid : Fits w (t >>> mid) := by
        rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) ht
      have hmid_shr : (lo + hi) >>> 1 = mid := by
        simp only [Nat.shiftRight_eq_div_pow, pow_one, mid]
      have hm_hp : x.mem (S.hPtrBase baseAddr + mid) = S.prefixTableBase baseAddr ⟨mid, hmid_fin⟩ :=
        hrep.hPtr_rep hlarge ⟨mid, hmid_fin⟩
      have hprep : ∃ x₁, ExecWithin (B := .standard) w (ram[
          rMid ← rLo + rHi; rMid ← rMid >>> rOne;
          rTmp ← rHPtrBase + rMid; rTmp ← *rTmp; rTmp2 ← Reg.query >>> rMid ]) x x₁ 5 ∧
          x₁.mem = x.mem ∧ x₁.regs rMid = mid ∧
          x₁.regs rTmp = S.prefixTableBase baseAddr ⟨mid, hmid_fin⟩ ∧
          x₁.regs rTmp2 = t >>> mid ∧
          (∀ i : Fin 1056, i ≠ rMid → i ≠ rTmp → i ≠ rTmp2 → x₁.regs i = x.regs i) := by
        refine WP.exists_execWithin ?_
        wram_exec [hxlo, hxhi, hxo, hxhp, hxq, hf_sum, hmid_shr, hf_mid, hf_hp, hm_hp, hf_qmid]
        refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun i h1 h2 h3 => ?_⟩
        simp [Data.set_regs, Function.update_of_ne h3, Function.update_of_ne h2,
          Function.update_of_ne h1]
      obtain ⟨x₁, hex1, hx1m, hx1mid, hx1tbl, hx1key, hx1pres⟩ := hprep
      have hmid_arena : Fits w (S.prefixTableBase baseAddr ⟨mid, hmid_fin⟩ +
          (S.prefixTables ⟨mid, hmid_fin⟩).span) :=
        harena.of_le (S.prefixTableBase_add_le hlarge baseAddr ⟨mid, hmid_fin⟩)
      obtain ⟨x₂, hex2, hx2m, hx2pres, hx2res⟩ := callFKS_spec_lt32 hw
        (prefixEntries_nodup w keys (by omega) mid) (S.prefixTables ⟨mid, hmid_fin⟩)
        rTmp rTmp2 rFksFound rB1 rB2 (by decide) (by decide) (by decide)
        ⟨by decide, by decide, by decide⟩ hx1tbl hx1key hf_qmid hmid_arena
        (by rw [hx1m]; exact hrep.prefixTable_rep hlarge ⟨mid, hmid_fin⟩)
      rw [hx1m] at hx2m
      have hx2mid : x₂.regs rMid = mid := by
        rw [hx2pres _ (by decide) (by decide) (by decide) (by decide), hx1mid]
      have hx2lo : x₂.regs rLo = lo := by
        rw [hx2pres _ (by decide) (by decide) (by decide) (by decide),
          hx1pres _ (by decide) (by decide) (by decide), hxlo]
      have hx2hi : x₂.regs rHi = hi := by
        rw [hx2pres _ (by decide) (by decide) (by decide) (by decide),
          hx1pres _ (by decide) (by decide) (by decide), hxhi]
      have hx2q : x₂.regs Reg.query = t := by
        rw [hx2pres _ (by decide) (by decide) (by decide) (by decide),
          hx1pres _ (by decide) (by decide) (by decide), hxq]
      have hx2o : x₂.regs rOne = 1 := by
        rw [hx2pres _ (by decide) (by decide) (by decide) (by decide),
          hx1pres _ (by decide) (by decide) (by decide), hxo]
      have hx2hp : x₂.regs rHPtrBase = S.hPtrBase baseAddr := by
        rw [hx2pres _ (by decide) (by decide) (by decide) (by decide),
          hx1pres _ (by decide) (by decide) (by decide), hxhp]
      cases hl : listLookup (prefixEntries w keys (by omega) mid) (t >>> mid) with
      | some pr =>
        rw [hl] at hx2res
        have hcbr : (Cond.eq rFksFound rOne).Holds x₂ := by
          simp [Cond.holds_eq, hx2res.1, hx2o]
        let x₃ := x₂.set rHi mid
        have hex3 : ExecWithin (B := .standard) w (.branch (.eq rFksFound rOne)
            (ram[ rHi ← rMid ]) (ram[ rLo ← rMid + rOne ])) x₂ x₃ 2 :=
          ExecWithin.branch_pos hcbr (by
            simpa [hx2mid] using ExecWithin.copy (B := .standard) (w := w)
              (d := rHi) (s := rMid) (x := x₂))
        have hbody : ExecWithin w bsearchBody x x₃ 127 :=
          (hex1.seq (hex2.seq hex3)).mono (by omega)
        have hd'_lt : mid - lo < d := by omega
        have hd'_div : mid - lo ≤ d / 2 := by omega
        obtain ⟨y, hstar, hexl, hym, hylo, hyhi, hstar_le, hstar_some, hstar_min, hypres⟩ :=
          ih (mid - lo) hd'_lt x₃ lo mid rfl hmid_lo (by omega)
            (by wram_simp [x₃, hx2lo]) (by simp [x₃])
            (by wram_simp [x₃, hx2q]) (by wram_simp [x₃, hx2o])
            (by wram_simp [x₃, hx2hp]) (by simpa [x₃, hx2m] using hrep)
            (by simp [hl]) hlo_none
        have htot : ExecWithin w bsearchLoop x y (bsearchBudget d) := by
          obtain ⟨m1, hm1, he1⟩ := hbody
          obtain ⟨m2, hm2, he2⟩ := hexl
          exact ⟨m1 + m2 + 2, by have := bsearchBudget_step (by omega) hd'_div; omega,
            Exec.loop_iter hcond he1 he2⟩
        refine ⟨y, hstar, htot, by simpa [x₃, hx2m] using hym, hylo, hyhi, by omega,
          hstar_some, hstar_min, fun i hi h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
        rw [hypres i hi h1 h2 h3 h4 h5 h6 h7 h8]
        simp only [x₃, Data.set_regs, Function.update_of_ne h2]
        rw [hx2pres i hi h6 h7 h8, hx1pres i h3 h4 h5]
      | none =>
        rw [hl] at hx2res
        have hcbr : ¬(Cond.eq rFksFound rOne).Holds x₂ := by
          simp [Cond.holds_eq, hx2res, hx2o]
        have hf_mid1 : Fits w (mid + 1) := by change mid + 1 < 2 ^ w; omega
        let x₃ := x₂.set rLo (mid + 1)
        have hex3 : ExecWithin (B := .standard) w (.branch (.eq rFksFound rOne)
            (ram[ rHi ← rMid ]) (ram[ rLo ← rMid + rOne ])) x₂ x₃ 3 :=
          ExecWithin.branch_neg hcbr (by
            have hadd := ExecWithin.bin (w := w) (f := .add)
              (d := rLo) (i := rMid) (j := rOne) (x := x₂) (by
                simp [BinOp.eval, hx2mid, hx2o, hf_mid1])
            simpa [x₃, BinOp.eval, hx2mid, hx2o] using hadd)
        have hbody : ExecWithin w bsearchBody x x₃ 128 :=
          (hex1.seq (hex2.seq hex3)).mono (by omega)
        have hd'_lt : hi - (mid + 1) < d := by omega
        have hd'_div : hi - (mid + 1) ≤ d / 2 := by omega
        obtain ⟨y, hstar, hexl, hym, hylo, hyhi, hstar_le, hstar_some, hstar_min, hypres⟩ :=
          ih (hi - (mid + 1)) hd'_lt x₃ (mid + 1) hi rfl (by omega) hhiw
            (by simp [x₃]) (by wram_simp [x₃, hx2hi])
            (by wram_simp [x₃, hx2q]) (by wram_simp [x₃, hx2o])
            (by wram_simp [x₃, hx2hp]) (by simpa [x₃, hx2m] using hrep)
            hhi_some (fun _ => by simpa using hl)
        have htot : ExecWithin w bsearchLoop x y (bsearchBudget d) := by
          obtain ⟨m1, hm1, he1⟩ := hbody
          obtain ⟨m2, hm2, he2⟩ := hexl
          exact ⟨m1 + m2 + 2, by have := bsearchBudget_step (by omega) hd'_div; omega,
            Exec.loop_iter hcond he1 he2⟩
        refine ⟨y, hstar, htot, by simpa [x₃, hx2m] using hym, hylo, hyhi, hstar_le,
          hstar_some, hstar_min, fun i hi h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
        rw [hypres i hi h1 h2 h3 h4 h5 h6 h7 h8]
        simp only [x₃, Data.set_regs, Function.update_of_ne h1]
        rw [hx2pres i hi h6 h7 h8, hx1pres i h3 h4 h5]

private theorem finishBlockCode_spec {w baseAddr t j₀ : ℕ} (hw : 4 ≤ w) {keys : List ℕ}
    (hsort : keys.Pairwise (· < ·)) (hfit : ∀ k ∈ keys, Fits w k)
    (hlarge : ¬ keys.length ≤ w) (S : Structure w keys (by omega))
    (ht : Fits w t) (harena : Fits w (baseAddr + S.span))
    {x : Data 1056}
    (hxb : x.regs Reg.base = baseAddr) (hxq : x.regs Reg.query = t) (hxf : x.regs Reg.finger = j₀)
    (hxz : x.regs rZero = 0) (hxo : x.regs rOne = 1)
    (hxki : x.regs rKeyToIdx = S.keyToIdxBase baseAddr)
    (hxbp : x.regs rBPtrBase = S.bPtrBase baseAddr)
    (hrep : S.Rep baseAddr x.mem)
    (hstate :
      (x.regs rHasBlock = 0 ∧ ∀ k ∈ keys, t < k) ∨
      (x.regs rHasBlock = 1 ∧ ∃ hb : x.regs rB0 < numBlocks w keys.length,
        blockMin w keys (x.regs rB0) (by omega) hb ≤ t ∧
        ∀ hb' : x.regs rB0 + 1 < numBlocks w keys.length,
          t < blockMin w keys (x.regs rB0 + 1) (by omega) hb')) :
    ∃ y, ExecWithin w (finishBlockCode w) x y 6200135 ∧
      y.mem = x.mem ∧
      y.regs Reg.base = baseAddr ∧ y.regs Reg.query = t ∧ y.regs Reg.finger = j₀ ∧
      (match predIndex keys t with
       | some i => y.regs Reg.found = 1 ∧ y.regs Reg.index = i
       | none => y.regs Reg.found = 0) := by
  unfold finishBlockCode
  rcases hstate with ⟨hh0, hall⟩ | ⟨hh1, hb, hlo, hhi⟩
  · have hcond : ¬(Cond.eq rHasBlock rOne).Holds x := by simp [Cond.holds_eq, hh0, hxo]
    have hbr : ExecWithin w (finishBlockCode w) x (x.set Reg.found 0) 3 := by
      unfold finishBlockCode
      exact ExecWithin.branch_neg hcond (by
        simpa [hxz] using ExecWithin.copy (B := .standard) (w := w)
          (d := Reg.found) (s := rZero) (x := x))
    refine ⟨x.set Reg.found 0, hbr.mono (by omega), rfl, by wram_simp [hxb], by wram_simp [hxq],
      by wram_simp [hxf], ?_⟩
    rw [predIndex_eq_none_iff.mpr hall]; simp
  · have hcond : (Cond.eq rHasBlock rOne).Holds x := by simp [Cond.holds_eq, hh1, hxo]
    let b : Fin (numBlocks w keys.length) := ⟨x.regs rB0, hb⟩
    have hf_bp : Fits w (S.bPtrBase baseAddr + x.regs rB0) :=
      harena.of_le (Nat.le_of_lt (S.bPtrBase_add_lt_span hlarge baseAddr hb))
    have hm_bp : x.mem (S.bPtrBase baseAddr + x.regs rB0) = S.blockTreeBase baseAddr b :=
      hrep.bPtr_rep hlarge b
    have hload : ∃ x₁, ExecWithin (B := .standard) w (ram[
        rTmp ← rBPtrBase + rB0; rTreePtr ← *rTmp ]) x x₁ 2 ∧
        x₁.mem = x.mem ∧ x₁.regs rTreePtr = S.blockTreeBase baseAddr b ∧
        x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.query = t ∧ x₁.regs Reg.finger = j₀ ∧
        x₁.regs rKeyToIdx = S.keyToIdxBase baseAddr := by
      refine WP.exists_execWithin ?_
      wram_exec [hxbp, hf_bp, hm_bp]
      exact ⟨rfl, by wram_simp, by wram_simp [hxb], by wram_simp [hxq],
        by wram_simp [hxf], by wram_simp [hxki]⟩
    obtain ⟨x₁, hex1, hx1m, hx1tp, hx1b, hx1q, hx1f, hx1ki⟩ := hload
    have hba : ArenaFits w (S.blockTreeBase baseAddr b) (blockFusionTree w keys b.val) := by
      have h1 := S.blockTreeBase_add_le baseAddr b
      have h2 := S.prefRegionBase_le_span hlarge baseAddr
      exact harena.of_le (by omega)
    obtain ⟨x₂, hex2, hx2m, hx2pres, hx2res⟩ := callFT_spec hw
      (blockKeys_length_le w keys b.val) (blockKeys_pairwise hsort b.val)
      (blockKeys_fits (by omega) hfit b.val) rTreePtr Reg.query rFtFound rKeyAns
      (by decide) (by decide) (by decide)
      hx1tp hx1q (by rw [hx1m]; exact hrep.blockTree_rep hlarge b) hba ht
    rw [hx1m] at hx2m
    rcases hx2res with ⟨_, hnone⟩ | ⟨_, ha_mem, ha_le, ha_max⟩
    · exact absurd (hnone _ (blockMin_mem_blockKeys (by omega) hb)) (by omega)
    · obtain ⟨i, hpred, hi, hkey_eq⟩ := block_pred_is_global_pred (by omega) hsort hb hlo hhi
        ha_mem ha_le ha_max
      have hx2ki : x₂.regs rKeyToIdx = S.keyToIdxBase baseAddr := by
        rw [hx2pres _ (by decide) (by decide) (by decide), hx1ki]
      have hx2b : x₂.regs Reg.base = baseAddr := by
        rw [hx2pres _ (by decide) (by decide) (by decide), hx1b]
      have hx2q : x₂.regs Reg.query = t := by
        rw [hx2pres _ (by decide) (by decide) (by decide), hx1q]
      have hx2f : x₂.regs Reg.finger = j₀ := by
        rw [hx2pres _ (by decide) (by decide) (by decide), hx1f]
      have hki_arena : Fits w (S.keyToIdxBase baseAddr + S.keyToIdx.span) :=
        harena.of_le (S.keyToIdxBase_add_le_span baseAddr)
      obtain ⟨y, hex3, hym, hypres, hyres⟩ := callFKS_spec_lt32 hw
        (keyToIdxEntries_nodup hsort) S.keyToIdx
        rKeyToIdx rKeyAns Reg.found Reg.index rTmp (by decide) (by decide) (by decide)
        ⟨by decide, by decide, by decide⟩ hx2ki rfl
        (hkey_eq ▸ hfit _ (List.getElem_mem hi)) hki_arena
        (by rw [hx2m]; exact hrep.keyToIdx_rep)
      rw [← hkey_eq, listLookup_keyToIdxEntries hsort hi] at hyres
      refine ⟨y, (ExecWithin.branch_pos hcond (hex1.seq (hex2.seq hex3))).mono (by omega),
        hym.trans hx2m,
        by rw [hypres _ (by decide) (by decide) (by decide) (by decide), hx2b],
        by rw [hypres _ (by decide) (by decide) (by decide) (by decide), hx2q],
        by rw [hypres _ (by decide) (by decide) (by decide) (by decide), hx2f], ?_⟩
      rw [hpred]; exact ⟨hyres.1, hyres.2.1⟩

/-- **Distance-sensitive predecessor query on the standard word RAM.**
For any `w ≥ 4`, strictly increasing `keys` of `w`-bit values, valid `Structure w keys` stored at
`baseAddr` inside a `w`-bit arena, and any finger query `(t, j₀)` with `j₀ < keys.length` and
`t ≤ keys[j₀]`: `queryCode w` executes within
`6500000 + 160 * (Nat.log 2 (Nat.log 2 (keys[j₀] - t + 2) + 2) + 1)` standard word-RAM
instructions, preserves memory and input registers, and returns the exact inclusive predecessor
index `predIndex keys t`. -/
theorem queryCode_spec {w baseAddr t j₀ : ℕ} (hw : 4 ≤ w) {keys : List ℕ}
    (hsort : keys.Pairwise (· < ·)) (hfit : ∀ k ∈ keys, Fits w k)
    (S : Structure w keys (by omega))
    {x : Data 1056}
    (hxb : x.regs Reg.base = baseAddr) (hxq : x.regs Reg.query = t) (hxf : x.regs Reg.finger = j₀)
    (hj₀ : j₀ < keys.length) (htle : t ≤ keys[j₀])
    (harena : Fits w (baseAddr + S.span)) (hrep : S.Rep baseAddr x.mem) :
    ∃ y, ExecWithin w (queryCode w) x y
        (6500000 + 160 * (Nat.log 2 (Nat.log 2 (keys[j₀] - t + 2) + 2) + 1)) ∧
      y.mem = x.mem ∧
      y.regs Reg.base = baseAddr ∧
      y.regs Reg.query = t ∧
      y.regs Reg.finger = j₀ ∧
      (match predIndex keys t with
       | some i => y.regs Reg.found = 1 ∧ y.regs Reg.index = i
       | none => y.regs Reg.found = 0) := by
  have hw_pos : 0 < w := by omega
  have ht : Fits w t := (hfit _ (List.getElem_mem hj₀)).of_le htle
  have h12 : 12 ≤ S.span := S.twelve_le_span
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := harena.of_le (by omega)
  have hf_b1 : Fits w (baseAddr + 1) := harena.of_le (by omega)
  have hf_b2 : Fits w (baseAddr + 1 + 1) := harena.of_le (by omega)
  have hf_b3 : Fits w (baseAddr + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b4 : Fits w (baseAddr + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b5 : Fits w (baseAddr + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b6 : Fits w (baseAddr + 1 + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hm0 := hrep.hdr_mode
  have hm1 := hrep.hdr_w
  have hm2 : x.mem (baseAddr + 1 + 1) = S.keyToIdxBase baseAddr := by
    simpa [Nat.add_assoc] using hrep.hdr_keyToIdx
  have hm3 : x.mem (baseAddr + 1 + 1 + 1) = S.smallTreeBase baseAddr := by
    simpa [Nat.add_assoc] using hrep.hdr_smallTree
  have hm4 : x.mem (baseAddr + 1 + 1 + 1 + 1) = S.bPtrBase baseAddr := by
    simpa [Nat.add_assoc] using hrep.hdr_bPtr
  have hm5 : x.mem (baseAddr + 1 + 1 + 1 + 1 + 1) = S.rMinBase baseAddr := by
    simpa [Nat.add_assoc] using hrep.hdr_rMin
  have hm6 : x.mem (baseAddr + 1 + 1 + 1 + 1 + 1 + 1) = S.hPtrBase baseAddr := by
    simpa [Nat.add_assoc] using hrep.hdr_hPtr
  have hinit : ∃ x₁, ExecWithin (B := .standard) w (ram[
      rZero ← #0; rOne ← #1; Reg.found ← rZero; Reg.index ← rZero; rHasBlock ← rZero;
      rTmp ← *Reg.base;
      rTmp2 ← Reg.base + rOne; rW ← *rTmp2;
      rTmp2 ← rTmp2 + rOne; rKeyToIdx ← *rTmp2;
      rTmp2 ← rTmp2 + rOne; rTreePtr ← *rTmp2;
      rTmp2 ← rTmp2 + rOne; rBPtrBase ← *rTmp2;
      rTmp2 ← rTmp2 + rOne; rRMinBase ← *rTmp2;
      rTmp2 ← rTmp2 + rOne; rHPtrBase ← *rTmp2 ]) x x₁ 18 ∧
      x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.query = t ∧
      x₁.regs Reg.finger = j₀ ∧ x₁.regs rZero = 0 ∧ x₁.regs rOne = 1 ∧
      x₁.regs rTmp = (if keys.length ≤ w then 0 else 1) ∧
      x₁.regs rW = w ∧ x₁.regs rKeyToIdx = S.keyToIdxBase baseAddr ∧
      x₁.regs rTreePtr = S.smallTreeBase baseAddr ∧
      x₁.regs rBPtrBase = S.bPtrBase baseAddr ∧
      x₁.regs rRMinBase = S.rMinBase baseAddr ∧
      x₁.regs rHPtrBase = S.hPtrBase baseAddr := by
    refine WP.exists_execWithin ?_
    wram_exec [hxb, hxq, hxf, hf0, hf1, hm0, hm1, hm2, hm3, hm4, hm5, hm6,
      hf_b1, hf_b2, hf_b3, hf_b4, hf_b5, hf_b6]
    exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxq], by wram_simp [hxf],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨x₁, hex1, hx1m, hx1b, hx1q, hx1f, hx1z, hx1o, hx1mode, hx1w, hx1ki, hx1tp,
    hx1bp, hx1rm, hx1hp⟩ := hinit
  unfold queryCode
  by_cases hsmall : keys.length ≤ w
  · have hcond : (Cond.eq rTmp rZero).Holds x₁ := by
      simp [Cond.holds_eq, hx1mode, hx1z, hsmall]
    have hsm_arena : ArenaFits w (S.smallTreeBase baseAddr) (smallFusionTree w keys) :=
      harena.of_le (S.smallTreeBase_add_le_span hsmall baseAddr)
    obtain ⟨x₂, hex2, hx2m, hx2pres, hx2res⟩ := callFT_spec hw hsmall hsort hfit
      rTreePtr Reg.query rFtFound rKeyAns (by decide) (by decide) (by decide) hx1tp hx1q
      (by rw [hx1m]; exact hrep.small_rep hsmall) hsm_arena ht
    rw [hx1m] at hx2m
    have hx2b : x₂.regs Reg.base = baseAddr := by
      rw [hx2pres _ (by decide) (by decide) (by decide), hx1b]
    have hx2q : x₂.regs Reg.query = t := by
      rw [hx2pres _ (by decide) (by decide) (by decide), hx1q]
    have hx2f : x₂.regs Reg.finger = j₀ := by
      rw [hx2pres _ (by decide) (by decide) (by decide), hx1f]
    have hx2z : x₂.regs rZero = 0 := by
      rw [hx2pres _ (by decide) (by decide) (by decide), hx1z]
    have hx2o : x₂.regs rOne = 1 := by
      rw [hx2pres _ (by decide) (by decide) (by decide), hx1o]
    have hx2ki : x₂.regs rKeyToIdx = S.keyToIdxBase baseAddr := by
      rw [hx2pres _ (by decide) (by decide) (by decide), hx1ki]
    rcases hx2res with ⟨hf0', hnone⟩ | ⟨hf1', ha_mem, ha_le, ha_max⟩
    · have hcond2 : ¬(Cond.eq rFtFound rOne).Holds x₂ := by simp [Cond.holds_eq, hf0', hx2o]
      have hbr2 : ExecWithin (B := .standard) w
          (.branch (.eq rFtFound rOne)
            (callFKS rKeyToIdx rKeyAns Reg.found Reg.index rTmp)
            (ram[ Reg.found ← rZero ])) x₂ (x₂.set Reg.found 0) 3 :=
        ExecWithin.branch_neg hcond2 (by
          simpa [hx2z] using ExecWithin.copy (B := .standard) (w := w)
            (d := Reg.found) (s := rZero) (x := x₂))
      have hqsm : ExecWithin w (querySmallCode w) x₁ (x₂.set Reg.found 0) (6200004 + 3) :=
        hex2.seq hbr2
      refine ⟨x₂.set Reg.found 0,
        (hex1.seq (ExecWithin.branch_pos hcond hqsm)).mono (by omega),
        by simpa using hx2m, by wram_simp [hx2b], by wram_simp [hx2q], by wram_simp [hx2f], ?_⟩
      rw [predIndex_eq_none_iff.mpr hnone]; simp
    · have hcond2 : (Cond.eq rFtFound rOne).Holds x₂ := by simp [Cond.holds_eq, hf1', hx2o]
      obtain ⟨i, hpred, hi, hkey_eq⟩ := predIndex_of_predKey hsort ha_mem ha_le ha_max
      have hki_arena : Fits w (S.keyToIdxBase baseAddr + S.keyToIdx.span) :=
        harena.of_le (S.keyToIdxBase_add_le_span baseAddr)
      obtain ⟨y, hex3, hym, hypres, hyres⟩ := callFKS_spec_lt32 hw
        (keyToIdxEntries_nodup hsort) S.keyToIdx
        rKeyToIdx rKeyAns Reg.found Reg.index rTmp (by decide) (by decide) (by decide)
        ⟨by decide, by decide, by decide⟩ hx2ki rfl
        (hkey_eq ▸ hfit _ (List.getElem_mem hi)) hki_arena
        (by rw [hx2m]; exact hrep.keyToIdx_rep)
      rw [← hkey_eq, listLookup_keyToIdxEntries hsort hi] at hyres
      have hqsm : ExecWithin w (querySmallCode w) x₁ y (6200004 + (120 + 1)) :=
        hex2.seq (ExecWithin.branch_pos hcond2 hex3)
      refine ⟨y, (hex1.seq (ExecWithin.branch_pos hcond hqsm)).mono (by omega),
        hym.trans hx2m,
        by rw [hypres _ (by decide) (by decide) (by decide) (by decide), hx2b],
        by rw [hypres _ (by decide) (by decide) (by decide) (by decide), hx2q],
        by rw [hypres _ (by decide) (by decide) (by decide) (by decide), hx2f], ?_⟩
      rw [hpred]; exact ⟨hyres.1, hyres.2.1⟩
  · have hcond : ¬(Cond.eq rTmp rZero).Holds x₁ := by
      simp [Cond.holds_eq, hx1mode, hx1z, hsmall]
    let b₀ : Fin (numBlocks w keys.length) := ⟨j₀ / w, div_lt_numBlocks hw_pos hj₀⟩
    have hf_b0 : Fits w (j₀ / w) := by
      have hb0lt : j₀ / w < numBlocks w keys.length := b₀.isLt
      have hsp := S.span_large hsmall; exact harena.of_le (by omega)
    have hf_rm0 : Fits w (S.rMinBase baseAddr + j₀ / w) :=
      harena.of_le (Nat.le_of_lt (S.rMinBase_add_lt_span hsmall baseAddr b₀.isLt))
    have hm_r0 : x₁.mem (S.rMinBase baseAddr + j₀ / w) =
        blockMin w keys b₀.val hw_pos b₀.isLt := by
      rw [hx1m]; exact hrep.rMin_rep hsmall b₀
    have hstep1 : ∃ x₂, ExecWithin (B := .standard) w (ram[
        rB0 ← Reg.finger / rW; rTmp ← rRMinBase + rB0; rR0 ← *rTmp ]) x₁ x₂ 3 ∧
        x₂.mem = x.mem ∧ x₂.regs Reg.base = baseAddr ∧ x₂.regs Reg.query = t ∧
        x₂.regs Reg.finger = j₀ ∧ x₂.regs rZero = 0 ∧ x₂.regs rOne = 1 ∧
        x₂.regs rKeyToIdx = S.keyToIdxBase baseAddr ∧
        x₂.regs rBPtrBase = S.bPtrBase baseAddr ∧
        x₂.regs rRMinBase = S.rMinBase baseAddr ∧
        x₂.regs rHPtrBase = S.hPtrBase baseAddr ∧
        x₂.regs rB0 = b₀.val ∧
        x₂.regs rR0 = blockMin w keys b₀.val hw_pos b₀.isLt := by
      refine WP.exists_execWithin ?_
      wram_exec [hx1f, hx1w, hx1rm, hf_b0, hf_rm0, hm_r0]
      exact ⟨hx1m, by wram_simp [hx1b], by wram_simp [hx1q], by wram_simp [hx1f],
        by wram_simp [hx1z], by wram_simp [hx1o], by wram_simp [hx1ki],
        by wram_simp [hx1bp], by wram_simp [hx1rm], by wram_simp [hx1hp],
        by wram_simp [b₀], by wram_simp⟩
    obtain ⟨x₂, hex2, hx2m, hx2b, hx2q, hx2f, hx2z, hx2o, hx2ki, hx2bp, hx2rm, hx2hp,
      hx2b0, hx2r0⟩ := hstep1
    by_cases hsame : blockMin w keys b₀.val hw_pos b₀.isLt ≤ t
    · have hcond2 : ¬(Cond.lt Reg.query rR0).Holds x₂ := by
        simp [Cond.holds_lt, hx2q, hx2r0]; omega
      let x₃ := x₂.set rHasBlock 1
      have hbr2 : ExecWithin (B := .standard) w (.branch (.lt Reg.query rR0)
          (caseDiffBlockCode w) (ram[ rHasBlock ← rOne ])) x₂ x₃ 3 :=
        ExecWithin.branch_neg hcond2 (by
          simpa [hx2o] using ExecWithin.copy (B := .standard) (w := w)
            (d := rHasBlock) (s := rOne) (x := x₂))
      have hstate : (x₃.regs rHasBlock = 0 ∧ ∀ k ∈ keys, t < k) ∨
          (x₃.regs rHasBlock = 1 ∧ ∃ hb : x₃.regs rB0 < numBlocks w keys.length,
            blockMin w keys (x₃.regs rB0) hw_pos hb ≤ t ∧
            ∀ hb' : x₃.regs rB0 + 1 < numBlocks w keys.length,
              t < blockMin w keys (x₃.regs rB0 + 1) hw_pos hb') := by
        have hx3b0 : x₃.regs rB0 = j₀ / w := by wram_simp [x₃, hx2b0, b₀]
        right
        refine ⟨by simp [x₃], by rw [hx3b0]; exact b₀.isLt, ?_, ?_⟩
        · simpa only [hx3b0] using hsame
        · intro hb'
          have hb'' : j₀ / w + 1 < numBlocks w keys.length := by rwa [hx3b0] at hb'
          simpa only [hx3b0] using finger_case_same_block hw_pos hsort hj₀ htle hb''
      obtain ⟨y, hex4, hym, hyb, hyq, hyf, hyres⟩ := finishBlockCode_spec hw hsort hfit hsmall S
        ht harena (j₀ := j₀) (x := x₃) (by wram_simp [x₃, hx2b]) (by wram_simp [x₃, hx2q])
        (by wram_simp [x₃, hx2f]) (by wram_simp [x₃, hx2z])
        (by wram_simp [x₃, hx2o]) (by wram_simp [x₃, hx2ki])
        (by wram_simp [x₃, hx2bp]) (by simpa [x₃, hx2m] using hrep) hstate
      have hblk : ExecWithin w (queryBlockedCode w) x₁ y (3 + (3 + 6200135)) :=
        hex2.seq (hbr2.seq hex4)
      exact ⟨y, (hex1.seq (ExecWithin.branch_neg hcond hblk)).mono (by omega),
        by simpa [x₃, hx2m] using hym, hyb, hyq, hyf, hyres⟩
    · have hlt_r0 : t < blockMin w keys b₀.val hw_pos b₀.isLt := by omega
      have hcond2 : (Cond.lt Reg.query rR0).Holds x₂ := by
        simp [Cond.holds_lt, hx2q, hx2r0, hlt_r0]
      let Δ := blockMin w keys b₀.val hw_pos b₀.isLt - t
      have hΔ_pos : 0 < Δ := by omega
      have hΔ_le : Δ ≤ keys[j₀] - t := by
        have h1 : blockMin w keys b₀.val hw_pos b₀.isLt ≤ keys[j₀] :=
          keys_mono hsort (Nat.div_mul_le_self j₀ w) hj₀
        omega
      have hΔ_fit : Fits w Δ := (hfit _ (List.getElem_mem hj₀)).of_le (by omega)
      let x₃ := x₂.set rTmp Δ
      have hex3 : ExecWithin (B := .standard) w (ram[ rTmp ← rR0 - Reg.query ]) x₂ x₃ 1 := by
        have := ExecWithin.bin (w := w) (f := .sub)
          (d := rTmp) (i := rR0) (j := Reg.query) (x := x₂)
          (by simpa [BinOp.eval, hx2r0, hx2q] using hΔ_fit)
        simpa [x₃, Δ, BinOp.eval, hx2r0, hx2q] using this
      obtain ⟨x₄, hex4, hx4m, hx4k0, hx4pres⟩ := callMSB_spec hw rTmp rK
        (x := x₃) (by simp [x₃]) hΔ_fit
      have hx4m' : x₄.mem = x.mem := hx4m.trans hx2m
      let k := Δ.log2 + 1
      have hk_le_w : k ≤ w := by
        have hlt : Δ.log2 < w := by
          rw [Nat.log2_eq_log_two]
          exact Nat.log_lt_of_lt_pow (by omega) hΔ_fit
        omega
      have hk_fin : k < w + 1 := by omega
      have h2w := two_mul_lt_two_pow hw
      have hf_k : Fits w k := by change k < 2 ^ w; omega
      have hf_qt : Fits w (t >>> k) := by
        rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) ht
      have hf_hpk : Fits w (S.hPtrBase baseAddr + k) :=
        harena.of_le (Nat.le_of_lt (S.hPtrBase_add_lt_span hsmall baseAddr (by omega)))
      have hm_hpk : x₄.mem (S.hPtrBase baseAddr + k) =
          S.prefixTableBase baseAddr ⟨k, hk_fin⟩ := by
        rw [hx4m']; exact hrep.hPtr_rep hsmall ⟨k, hk_fin⟩
      have hx4b : x₄.regs Reg.base = baseAddr := by
        rw [hx4pres _ (by decide) (by decide)]; wram_simp [x₃, hx2b]
      have hx4q : x₄.regs Reg.query = t := by
        rw [hx4pres _ (by decide) (by decide)]; wram_simp [x₃, hx2q]
      have hx4f : x₄.regs Reg.finger = j₀ := by
        rw [hx4pres _ (by decide) (by decide)]; wram_simp [x₃, hx2f]
      have hx4z : x₄.regs rZero = 0 := by
        rw [hx4pres _ (by decide) (by decide)]; wram_simp [x₃, hx2z]
      have hx4o : x₄.regs rOne = 1 := by
        rw [hx4pres _ (by decide) (by decide)]; wram_simp [x₃, hx2o]
      have hx4ki : x₄.regs rKeyToIdx = S.keyToIdxBase baseAddr := by
        rw [hx4pres _ (by decide) (by decide)]; wram_simp [x₃, hx2ki]
      have hx4bp : x₄.regs rBPtrBase = S.bPtrBase baseAddr := by
        rw [hx4pres _ (by decide) (by decide)]; wram_simp [x₃, hx2bp]
      have hx4rm : x₄.regs rRMinBase = S.rMinBase baseAddr := by
        rw [hx4pres _ (by decide) (by decide)]; wram_simp [x₃, hx2rm]
      have hx4hp : x₄.regs rHPtrBase = S.hPtrBase baseAddr := by
        rw [hx4pres _ (by decide) (by decide)]; wram_simp [x₃, hx2hp]
      have hprep5 : ∃ x₅, ExecWithin (B := .standard) w (ram[
          rK ← rK + rOne; rQt ← Reg.query >>> rK;
          rTmp ← rHPtrBase + rK; rTmp ← *rTmp ]) x₄ x₅ 4 ∧
          x₅.mem = x.mem ∧ x₅.regs rK = k ∧ x₅.regs rQt = t >>> k ∧
          x₅.regs rTmp = S.prefixTableBase baseAddr ⟨k, hk_fin⟩ ∧
          x₅.regs Reg.base = baseAddr ∧ x₅.regs Reg.query = t ∧ x₅.regs Reg.finger = j₀ ∧
          x₅.regs rZero = 0 ∧ x₅.regs rOne = 1 ∧
          x₅.regs rKeyToIdx = S.keyToIdxBase baseAddr ∧
          x₅.regs rBPtrBase = S.bPtrBase baseAddr ∧
          x₅.regs rRMinBase = S.rMinBase baseAddr ∧
          x₅.regs rHPtrBase = S.hPtrBase baseAddr := by
        have hm_hpk' : x₄.mem (S.hPtrBase baseAddr + (Δ.log2 + 1)) =
            S.prefixTableBase baseAddr ⟨k, hk_fin⟩ := hm_hpk
        refine WP.exists_execWithin ?_
        wram_exec [hx4k0, hx4o, hx4q, hx4hp, hf_k, hf_qt, hf_hpk, hm_hpk']
        exact ⟨hx4m', by wram_simp [k], by wram_simp [k], by wram_simp,
          by wram_simp [hx4b], by wram_simp [hx4q], by wram_simp [hx4f],
          by wram_simp [hx4z], by wram_simp [hx4o], by wram_simp [hx4ki],
          by wram_simp [hx4bp], by wram_simp [hx4rm], by wram_simp [hx4hp]⟩
      obtain ⟨x₅, hex5, hx5m, hx5k, hx5qt, hx5tbl, hx5b, hx5q, hx5f, hx5z, hx5o,
        hx5ki, hx5bp, hx5rm, hx5hp⟩ := hprep5
      have hk_arena : Fits w (S.prefixTableBase baseAddr ⟨k, hk_fin⟩ +
          (S.prefixTables ⟨k, hk_fin⟩).span) :=
        harena.of_le (S.prefixTableBase_add_le hsmall baseAddr ⟨k, hk_fin⟩)
      obtain ⟨x₆, hex6, hx6m, hx6pres, hx6res⟩ := callFKS_spec_lt32 hw
        (prefixEntries_nodup w keys hw_pos k) (S.prefixTables ⟨k, hk_fin⟩)
        rTmp rQt rFksFound rB1 rB2 (by decide) (by decide) (by decide)
        ⟨by decide, by decide, by decide⟩ hx5tbl hx5qt hf_qt hk_arena
        (by rw [hx5m]; exact hrep.prefixTable_rep hsmall ⟨k, hk_fin⟩)
      rw [hx5m] at hx6m
      have hx6b : x₆.regs Reg.base = baseAddr := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5b]
      have hx6q : x₆.regs Reg.query = t := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5q]
      have hx6f : x₆.regs Reg.finger = j₀ := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5f]
      have hx6z : x₆.regs rZero = 0 := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5z]
      have hx6o : x₆.regs rOne = 1 := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5o]
      have hx6ki : x₆.regs rKeyToIdx = S.keyToIdxBase baseAddr := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5ki]
      have hx6bp : x₆.regs rBPtrBase = S.bPtrBase baseAddr := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5bp]
      have hx6rm : x₆.regs rRMinBase = S.rMinBase baseAddr := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5rm]
      have hx6hp : x₆.regs rHPtrBase = S.hPtrBase baseAddr := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5hp]
      have hx6k : x₆.regs rK = k := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5k]
      have hx6qt : x₆.regs rQt = t >>> k := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5qt]
      have hx6tbl : x₆.regs rTmp = S.prefixTableBase baseAddr ⟨k, hk_fin⟩ := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5tbl]
      have hdiff_res : ∃ x₇, ExecWithin w (.branch (.eq rFksFound rOne)
            caseQtPresentCode caseQtAbsentCode) x₆ x₇
            (150 + 135 * (Nat.log 2 (Nat.log 2 (keys[j₀] - t + 2) + 2) + 1)) ∧
          x₇.mem = x.mem ∧ x₇.regs Reg.base = baseAddr ∧ x₇.regs Reg.query = t ∧
          x₇.regs Reg.finger = j₀ ∧ x₇.regs rZero = 0 ∧ x₇.regs rOne = 1 ∧
          x₇.regs rKeyToIdx = S.keyToIdxBase baseAddr ∧
          x₇.regs rBPtrBase = S.bPtrBase baseAddr ∧
          ((x₇.regs rHasBlock = 0 ∧ ∀ v ∈ keys, t < v) ∨
           (x₇.regs rHasBlock = 1 ∧ ∃ hb : x₇.regs rB0 < numBlocks w keys.length,
             blockMin w keys (x₇.regs rB0) hw_pos hb ≤ t ∧
             ∀ hb' : x₇.regs rB0 + 1 < numBlocks w keys.length,
               t < blockMin w keys (x₇.regs rB0 + 1) hw_pos hb')) := by
        cases hlk : listLookup (prefixEntries w keys hw_pos k) (t >>> k) with
        | none =>
          rw [hlk] at hx6res
          have hcf : ¬(Cond.eq rFksFound rOne).Holds x₆ := by simp [Cond.holds_eq, hx6res, hx6o]
          have hf_qt1 : Fits w (t >>> k + 1) := by
            change t >>> k + 1 < 2 ^ w
            rw [Nat.shiftRight_eq_div_pow]
            have h2k : 2 ≤ 2 ^ k := by
              have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
              simpa using this
            have hdiv : t / 2 ^ k < 2 ^ (w - 1) := by
              have hpow : 2 ^ w = 2 ^ (w - 1) * 2 := by
                rw [← pow_succ, Nat.sub_add_cancel hw_pos]
              have hle : t / 2 ^ k ≤ t / 2 := Nat.div_le_div_left h2k (by omega)
              have hlt2 : t / 2 < 2 ^ (w - 1) := Nat.div_lt_of_lt_mul (by
                have ht' : t < 2 ^ w := ht
                have : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [mul_comm, ← hpow]
                omega)
              omega
            have hpow2 : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
            omega
          let x6a := x₆.set rTmp2 (t >>> k + 1)
          have hex6a : ExecWithin (B := .standard) w (ram[ rTmp2 ← rQt + rOne ]) x₆ x6a 1 := by
            have := ExecWithin.bin (w := w) (f := .add)
              (d := rTmp2) (i := rQt) (j := rOne) (x := x₆)
              (by simp [BinOp.eval, hx6qt, hx6o, hf_qt1])
            simpa [x6a, BinOp.eval, hx6qt, hx6o] using this
          obtain ⟨x6b, hex6b, hx6bm, hx6bpres, hx6bres⟩ := callFKS_spec_lt32 hw
            (prefixEntries_nodup w keys hw_pos k) (S.prefixTables ⟨k, hk_fin⟩)
            rTmp rTmp2 rFksFound rB1 rB2 (by decide) (by decide) (by decide)
            ⟨by decide, by decide, by decide⟩ (x := x6a)
            (by wram_simp [x6a, hx6tbl]) (by simp [x6a])
            hf_qt1 hk_arena (by simpa [x6a, hx6m] using hrep.prefixTable_rep hsmall ⟨k, hk_fin⟩)
          obtain ⟨b₁, b₂, hlk1, hb1_zero, hb1_pos⟩ :=
            finger_case_qt_absent hw_pos hsort b₀.isLt hlt_r0 hlk
          rw [hlk1] at hx6bres
          have hx6bm' : x6b.mem = x.mem := hx6bm.trans hx6m
          have hx6bb : x6b.regs Reg.base = baseAddr := by
            rw [hx6bpres _ (by decide) (by decide) (by decide) (by decide)]; wram_simp [x6a, hx6b]
          have hx6bq : x6b.regs Reg.query = t := by
            rw [hx6bpres _ (by decide) (by decide) (by decide) (by decide)]; wram_simp [x6a, hx6q]
          have hx6bf : x6b.regs Reg.finger = j₀ := by
            rw [hx6bpres _ (by decide) (by decide) (by decide) (by decide)]; wram_simp [x6a, hx6f]
          have hx6bz : x6b.regs rZero = 0 := by
            rw [hx6bpres _ (by decide) (by decide) (by decide) (by decide)]; wram_simp [x6a, hx6z]
          have hx6bo : x6b.regs rOne = 1 := by
            rw [hx6bpres _ (by decide) (by decide) (by decide) (by decide)]; wram_simp [x6a, hx6o]
          have hx6bki : x6b.regs rKeyToIdx = S.keyToIdxBase baseAddr := by
            rw [hx6bpres _ (by decide) (by decide) (by decide) (by decide)]; wram_simp [x6a, hx6ki]
          have hx6bbp : x6b.regs rBPtrBase = S.bPtrBase baseAddr := by
            rw [hx6bpres _ (by decide) (by decide) (by decide) (by decide)]; wram_simp [x6a, hx6bp]
          by_cases hb10 : b₁ = 0
          · have hfin : ∃ x₇, ExecWithin (B := .standard) w (ram[
                if rB1 = rZero then [ rHasBlock ← rZero ]
                else [ rB0 ← rB1 - rOne; rHasBlock ← rOne ] ]) x6b x₇ 4 ∧
                x₇.mem = x.mem ∧ x₇.regs Reg.base = baseAddr ∧ x₇.regs Reg.query = t ∧
                x₇.regs Reg.finger = j₀ ∧ x₇.regs rZero = 0 ∧ x₇.regs rOne = 1 ∧
                x₇.regs rKeyToIdx = S.keyToIdxBase baseAddr ∧
                x₇.regs rBPtrBase = S.bPtrBase baseAddr ∧
                x₇.regs rHasBlock = 0 := by
              refine WP.exists_execWithin ?_
              wram_exec [hx6bres.2.1, hx6bz, hb10]
              exact ⟨hx6bm', by wram_simp [hx6bb], by wram_simp [hx6bq], by wram_simp [hx6bf],
                by wram_simp [hx6bz], by wram_simp [hx6bo], by wram_simp [hx6bki],
                by wram_simp [hx6bbp], by wram_simp⟩
            obtain ⟨x₇, hex7, hx7m, hx7b, hx7q, hx7f, hx7z, hx7o, hx7ki, hx7bp, hx7hb⟩ := hfin
            refine ⟨x₇, (ExecWithin.branch_neg hcf (hex6a.seq (hex6b.seq hex7))).mono (by omega),
              hx7m, hx7b, hx7q, hx7f, hx7z, hx7o, hx7ki, hx7bp, Or.inl ⟨hx7hb, hb1_zero hb10⟩⟩
          · obtain ⟨hb_prev, hlo_p, hhi_p⟩ := hb1_pos (Nat.pos_of_ne_zero hb10)
            have hf_b1m : Fits w (b₁ - 1) := by
              have hsp := S.span_large hsmall; exact harena.of_le (by omega)
            have hfin : ∃ x₇, ExecWithin (B := .standard) w (ram[
                if rB1 = rZero then [ rHasBlock ← rZero ]
                else [ rB0 ← rB1 - rOne; rHasBlock ← rOne ] ]) x6b x₇ 4 ∧
                x₇.mem = x.mem ∧ x₇.regs Reg.base = baseAddr ∧ x₇.regs Reg.query = t ∧
                x₇.regs Reg.finger = j₀ ∧ x₇.regs rZero = 0 ∧ x₇.regs rOne = 1 ∧
                x₇.regs rKeyToIdx = S.keyToIdxBase baseAddr ∧
                x₇.regs rBPtrBase = S.bPtrBase baseAddr ∧
                x₇.regs rHasBlock = 1 ∧ x₇.regs rB0 = b₁ - 1 := by
              refine WP.exists_execWithin ?_
              wram_exec [hx6bres.2.1, hx6bz, hx6bo, hb10, hf_b1m]
              exact ⟨hx6bm', by wram_simp [hx6bb], by wram_simp [hx6bq], by wram_simp [hx6bf],
                by wram_simp [hx6bz], by wram_simp [hx6bo], by wram_simp [hx6bki],
                by wram_simp [hx6bbp], by wram_simp, by wram_simp⟩
            obtain ⟨x₇, hex7, hx7m, hx7b, hx7q, hx7f, hx7z, hx7o, hx7ki, hx7bp, hx7hb, hx7b0⟩ :=
              hfin
            refine ⟨x₇, (ExecWithin.branch_neg hcf (hex6a.seq (hex6b.seq hex7))).mono (by omega),
              hx7m, hx7b, hx7q, hx7f, hx7z, hx7o, hx7ki, hx7bp, Or.inr ⟨hx7hb, ?_⟩⟩
            rw [hx7b0]; exact ⟨hb_prev, hlo_p, hhi_p⟩
        | some pr =>
          obtain ⟨b₁, b₂⟩ := pr
          rw [hlk] at hx6res
          have hcf : (Cond.eq rFksFound rOne).Holds x₆ := by simp [Cond.holds_eq, hx6res.1, hx6o]
          obtain ⟨hb1_lt, _, _, _⟩ :=
            (listLookup_prefixEntries_some_iff hw_pos hsort k _ b₁ b₂).mp hlk
          have hf_rm1 : Fits w (S.rMinBase baseAddr + b₁) :=
            harena.of_le (Nat.le_of_lt (S.rMinBase_add_lt_span hsmall baseAddr hb1_lt))
          have hm_r1 : x₆.mem (S.rMinBase baseAddr + b₁) = blockMin w keys b₁ hw_pos hb1_lt := by
            rw [hx6m]; exact hrep.rMin_rep hsmall ⟨b₁, hb1_lt⟩
          have hload1 : ∃ x6a, ExecWithin (B := .standard) w (ram[
              rTmp ← rRMinBase + rB1; rR0 ← *rTmp ]) x₆ x6a 2 ∧
              x6a.mem = x.mem ∧ x6a.regs rR0 = blockMin w keys b₁ hw_pos hb1_lt ∧
              x6a.regs Reg.base = baseAddr ∧ x6a.regs Reg.query = t ∧ x6a.regs Reg.finger = j₀ ∧
              x6a.regs rZero = 0 ∧ x6a.regs rOne = 1 ∧
              x6a.regs rKeyToIdx = S.keyToIdxBase baseAddr ∧
              x6a.regs rBPtrBase = S.bPtrBase baseAddr ∧
              x6a.regs rHPtrBase = S.hPtrBase baseAddr ∧
              x6a.regs rK = k ∧ x6a.regs rB1 = b₁ := by
            refine WP.exists_execWithin ?_
            wram_exec [hx6rm, hx6res.2.1, hf_rm1, hm_r1]
            exact ⟨hx6m, by wram_simp, by wram_simp [hx6b], by wram_simp [hx6q],
              by wram_simp [hx6f], by wram_simp [hx6z], by wram_simp [hx6o],
              by wram_simp [hx6ki], by wram_simp [hx6bp], by wram_simp [hx6hp],
              by wram_simp [hx6k], by wram_simp [hx6res.2.1]⟩
          obtain ⟨x6a, hex6a, hx6am, hx6ar0, hx6ab, hx6aq, hx6af, hx6az, hx6ao,
            hx6aki, hx6abp, hx6ahp, hx6ak, hx6ab1⟩ := hload1
          by_cases hgt1 : t < blockMin w keys b₁ hw_pos hb1_lt
          · have hcg : (Cond.lt Reg.query rR0).Holds x6a := by
              simp [Cond.holds_lt, hx6aq, hx6ar0, hgt1]
            obtain ⟨hb1_zero, hb1_pos⟩ :=
              finger_case_qt_gt hw_pos hsort hlk (fun _ => hgt1)
            by_cases hb10 : b₁ = 0
            · have hfin : ∃ x₇, ExecWithin (B := .standard) w (ram[
                  if rB1 = rZero then [ rHasBlock ← rZero ]
                  else [ rB0 ← rB1 - rOne; rHasBlock ← rOne ] ]) x6a x₇ 4 ∧
                  x₇.mem = x.mem ∧ x₇.regs Reg.base = baseAddr ∧ x₇.regs Reg.query = t ∧
                  x₇.regs Reg.finger = j₀ ∧ x₇.regs rZero = 0 ∧ x₇.regs rOne = 1 ∧
                  x₇.regs rKeyToIdx = S.keyToIdxBase baseAddr ∧
                  x₇.regs rBPtrBase = S.bPtrBase baseAddr ∧
                  x₇.regs rHasBlock = 0 := by
                refine WP.exists_execWithin ?_
                wram_exec [hx6ab1, hx6az, hb10]
                exact ⟨hx6am, by wram_simp [hx6ab], by wram_simp [hx6aq], by wram_simp [hx6af],
                  by wram_simp [hx6az], by wram_simp [hx6ao], by wram_simp [hx6aki],
                  by wram_simp [hx6abp], by wram_simp⟩
              obtain ⟨x₇, hex7, hx7m, hx7b, hx7q, hx7f, hx7z, hx7o, hx7ki, hx7bp, hx7hb⟩ := hfin
              have hpres : ExecWithin w caseQtPresentCode x₆ x₇ (2 + (4 + 1)) :=
                hex6a.seq (ExecWithin.branch_pos hcg hex7)
              refine ⟨x₇, (ExecWithin.branch_pos hcf hpres).mono (by omega),
                hx7m, hx7b, hx7q, hx7f, hx7z, hx7o, hx7ki, hx7bp, Or.inl ⟨hx7hb, hb1_zero hb10⟩⟩
            · obtain ⟨hb_prev, hlo_p, hhi_p⟩ := hb1_pos (Nat.pos_of_ne_zero hb10)
              have hf_b1m : Fits w (b₁ - 1) := by
                have hsp := S.span_large hsmall; exact harena.of_le (by omega)
              have hfin : ∃ x₇, ExecWithin (B := .standard) w (ram[
                  if rB1 = rZero then [ rHasBlock ← rZero ]
                  else [ rB0 ← rB1 - rOne; rHasBlock ← rOne ] ]) x6a x₇ 4 ∧
                  x₇.mem = x.mem ∧ x₇.regs Reg.base = baseAddr ∧ x₇.regs Reg.query = t ∧
                  x₇.regs Reg.finger = j₀ ∧ x₇.regs rZero = 0 ∧ x₇.regs rOne = 1 ∧
                  x₇.regs rKeyToIdx = S.keyToIdxBase baseAddr ∧
                  x₇.regs rBPtrBase = S.bPtrBase baseAddr ∧
                  x₇.regs rHasBlock = 1 ∧ x₇.regs rB0 = b₁ - 1 := by
                refine WP.exists_execWithin ?_
                wram_exec [hx6ab1, hx6az, hx6ao, hb10, hf_b1m]
                exact ⟨hx6am, by wram_simp [hx6ab], by wram_simp [hx6aq], by wram_simp [hx6af],
                  by wram_simp [hx6az], by wram_simp [hx6ao], by wram_simp [hx6aki],
                  by wram_simp [hx6abp], by wram_simp, by wram_simp⟩
              obtain ⟨x₇, hex7, hx7m, hx7b, hx7q, hx7f, hx7z, hx7o, hx7ki, hx7bp, hx7hb, hx7b0⟩ :=
                hfin
              have hpres : ExecWithin w caseQtPresentCode x₆ x₇ (2 + (4 + 1)) :=
                hex6a.seq (ExecWithin.branch_pos hcg hex7)
              refine ⟨x₇, (ExecWithin.branch_pos hcf hpres).mono (by omega),
                hx7m, hx7b, hx7q, hx7f, hx7z, hx7o, hx7ki, hx7bp, Or.inr ⟨hx7hb, ?_⟩⟩
              rw [hx7b0]; exact ⟨hb_prev, hlo_p, hhi_p⟩
          · have hle1 : blockMin w keys b₁ hw_pos hb1_lt ≤ t := by omega
            have h0_le : ∃ hb0 : 0 < numBlocks w keys.length,
                blockMin w keys 0 hw_pos hb0 ≤ t :=
              ⟨by omega,
                le_trans (blockMin_mono hw_pos hsort (by omega) hb1_lt (Nat.zero_le _)) hle1⟩
            have hcg : ¬(Cond.lt Reg.query rR0).Holds x6a := by
              simp [Cond.holds_lt, hx6aq, hx6ar0]; omega
            let x6b := (x6a.set rLo 0).set rHi k
            have hex6b : ExecWithin (B := .standard) w (ram[ rLo ← rZero; rHi ← rK ])
                x6a x6b 2 := by
              have hrun : ∃ y', ExecWithin (B := .standard) w (ram[ rLo ← rZero; rHi ← rK ])
                  x6a y' 2 ∧ y' = x6b := by
                refine WP.exists_execWithin ?_
                wram_exec [hx6az, hx6ak]
                rfl
              obtain ⟨_, hy', rfl⟩ := hrun; exact hy'
            obtain ⟨x6c, hstar, hex6c, hx6cm, hx6clo, _, hstar_le, hstar_some, hstar_min,
              hx6cpres⟩ := bsearchLoop_spec hw hsmall S ht harena k x6b 0 k (by omega)
                (Nat.zero_le _) hk_le_w (by wram_simp [x6b]) (by simp [x6b])
                (by wram_simp [x6b, hx6aq]) (by wram_simp [x6b, hx6ao])
                (by wram_simp [x6b, hx6ahp]) (by simpa [x6b, hx6am] using hrep) (by simp [hlk])
                (fun h => absurd h (by omega))
            have hx6cm' : x6c.mem = x.mem := hx6cm.trans hx6am
            have hx6cb : x6c.regs Reg.base = baseAddr := by
              rw [hx6cpres _ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)]
              wram_simp [x6b, hx6ab]
            have hx6cq : x6c.regs Reg.query = t := by
              rw [hx6cpres _ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)]
              wram_simp [x6b, hx6aq]
            have hx6cf : x6c.regs Reg.finger = j₀ := by
              rw [hx6cpres _ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)]
              wram_simp [x6b, hx6af]
            have hx6cz : x6c.regs rZero = 0 := by
              rw [hx6cpres _ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)]
              wram_simp [x6b, hx6az]
            have hx6co : x6c.regs rOne = 1 := by
              rw [hx6cpres _ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)]
              wram_simp [x6b, hx6ao]
            have hx6cki : x6c.regs rKeyToIdx = S.keyToIdxBase baseAddr := by
              rw [hx6cpres _ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)]
              wram_simp [x6b, hx6aki]
            have hx6cbp : x6c.regs rBPtrBase = S.bPtrBase baseAddr := by
              rw [hx6cpres _ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)]
              wram_simp [x6b, hx6abp]
            have hx6chp : x6c.regs rHPtrBase = S.hPtrBase baseAddr := by
              rw [hx6cpres _ (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide)]
              wram_simp [x6b, hx6ahp]
            have hstar_fin : hstar < w + 1 := by omega
            have hf_hps : Fits w (S.hPtrBase baseAddr + hstar) :=
              harena.of_le (Nat.le_of_lt (S.hPtrBase_add_lt_span hsmall baseAddr (by omega)))
            have hf_qs : Fits w (t >>> hstar) := by
              rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) ht
            have hm_hps : x6c.mem (S.hPtrBase baseAddr + hstar) =
                S.prefixTableBase baseAddr ⟨hstar, hstar_fin⟩ := by
              rw [hx6cm']; exact hrep.hPtr_rep hsmall ⟨hstar, hstar_fin⟩
            have ha1 : ∃ x6d, ExecWithin (B := .standard) w (ram[
                rTmp ← rHPtrBase + rLo; rTmp ← *rTmp; rTmp2 ← Reg.query >>> rLo ]) x6c x6d 3 ∧
                x6d.mem = x.mem ∧ x6d.regs rTmp = S.prefixTableBase baseAddr ⟨hstar, hstar_fin⟩ ∧
                x6d.regs rTmp2 = t >>> hstar ∧ x6d.regs rLo = hstar ∧
                x6d.regs Reg.base = baseAddr ∧ x6d.regs Reg.query = t ∧ x6d.regs Reg.finger = j₀ ∧
                x6d.regs rZero = 0 ∧ x6d.regs rOne = 1 ∧
                x6d.regs rKeyToIdx = S.keyToIdxBase baseAddr ∧
                x6d.regs rBPtrBase = S.bPtrBase baseAddr := by
              refine WP.exists_execWithin ?_
              wram_exec [hx6chp, hx6clo, hx6cq, hf_hps, hm_hps, hf_qs]
              exact ⟨hx6cm', by wram_simp, by wram_simp, by wram_simp [hx6clo],
                by wram_simp [hx6cb], by wram_simp [hx6cq], by wram_simp [hx6cf],
                by wram_simp [hx6cz], by wram_simp [hx6co], by wram_simp [hx6cki],
                by wram_simp [hx6cbp]⟩
            obtain ⟨x6d, hex6d, hx6dm, hx6dtbl, hx6dkey, hx6dlo, hx6db, hx6dq, hx6df,
              hx6dz, hx6do, hx6dki, hx6dbp⟩ := ha1
            have hs_arena : Fits w (S.prefixTableBase baseAddr ⟨hstar, hstar_fin⟩ +
                (S.prefixTables ⟨hstar, hstar_fin⟩).span) :=
              harena.of_le (S.prefixTableBase_add_le hsmall baseAddr ⟨hstar, hstar_fin⟩)
            obtain ⟨x6e, hex6e, hx6em, hx6epres, hx6eres⟩ := callFKS_spec_lt32 hw
              (prefixEntries_nodup w keys hw_pos hstar) (S.prefixTables ⟨hstar, hstar_fin⟩)
              rTmp rTmp2 rFksFound rB1 rB2 (by decide) (by decide) (by decide)
              ⟨by decide, by decide, by decide⟩ hx6dtbl hx6dkey hf_qs hs_arena
              (by rw [hx6dm]; exact hrep.prefixTable_rep hsmall ⟨hstar, hstar_fin⟩)
            rw [hx6dm] at hx6em
            cases hls : listLookup (prefixEntries w keys hw_pos hstar) (t >>> hstar) with
            | none => simp [hls] at hstar_some
            | some prs =>
              obtain ⟨bLo, bHi⟩ := prs
              rw [hls] at hx6eres
              obtain ⟨hbLo_pos_imp, hbStar_lt, hlo_s, hhi_s⟩ :=
                finger_case_bsearch_exit hw_pos hsort h0_le hls hstar_min
              have hx6elo : x6e.regs rLo = hstar := by
                rw [hx6epres _ (by decide) (by decide) (by decide) (by decide), hx6dlo]
              have hx6eb : x6e.regs Reg.base = baseAddr := by
                rw [hx6epres _ (by decide) (by decide) (by decide) (by decide), hx6db]
              have hx6eq : x6e.regs Reg.query = t := by
                rw [hx6epres _ (by decide) (by decide) (by decide) (by decide), hx6dq]
              have hx6ef : x6e.regs Reg.finger = j₀ := by
                rw [hx6epres _ (by decide) (by decide) (by decide) (by decide), hx6df]
              have hx6ez : x6e.regs rZero = 0 := by
                rw [hx6epres _ (by decide) (by decide) (by decide) (by decide), hx6dz]
              have hx6eo : x6e.regs rOne = 1 := by
                rw [hx6epres _ (by decide) (by decide) (by decide) (by decide), hx6do]
              have hx6eki : x6e.regs rKeyToIdx = S.keyToIdxBase baseAddr := by
                rw [hx6epres _ (by decide) (by decide) (by decide) (by decide), hx6dki]
              have hx6ebp : x6e.regs rBPtrBase = S.bPtrBase baseAddr := by
                rw [hx6epres _ (by decide) (by decide) (by decide) (by decide), hx6dbp]
              let bStar :=
                if hstar = 0 then bLo
                else if (t >>> (hstar - 1)) &&& 1 = 0 then bLo - 1
                else bHi
              have hfin_bs : ∃ x₇, ExecWithin (B := .standard) w (.seq (.branch (.eq rLo rZero)
                  (ram[ rB0 ← rB1 ])
                  (ram[
                    rTmp ← rLo - rOne;
                    rTmp2 ← Reg.query >>> rTmp;
                    rTmp2 ← rTmp2 &&& rOne;
                    if rTmp2 = rZero then [ rB0 ← rB1 - rOne ] else [ rB0 ← rB2 ]
                  ])) (ram[ rHasBlock ← rOne ])) x6e x₇ 10 ∧
                  x₇.mem = x.mem ∧ x₇.regs Reg.base = baseAddr ∧ x₇.regs Reg.query = t ∧
                  x₇.regs Reg.finger = j₀ ∧ x₇.regs rZero = 0 ∧ x₇.regs rOne = 1 ∧
                  x₇.regs rKeyToIdx = S.keyToIdxBase baseAddr ∧
                  x₇.regs rBPtrBase = S.bPtrBase baseAddr ∧
                  x₇.regs rHasBlock = 1 ∧ x₇.regs rB0 = bStar := by
                by_cases hhs0 : hstar = 0
                · have hcb0 : (Cond.eq rLo rZero).Holds x6e := by
                    simp [Cond.holds_eq, hx6elo, hx6ez, hhs0]
                  let x6f := x6e.set rB0 bLo
                  have hbr0 : ExecWithin (B := .standard) w (.branch (.eq rLo rZero)
                      (ram[ rB0 ← rB1 ])
                      (ram[
                        rTmp ← rLo - rOne;
                        rTmp2 ← Reg.query >>> rTmp;
                        rTmp2 ← rTmp2 &&& rOne;
                        if rTmp2 = rZero then [ rB0 ← rB1 - rOne ] else [ rB0 ← rB2 ]
                      ])) x6e x6f 2 :=
                    ExecWithin.branch_pos hcb0 (by
                      simpa [hx6eres.2.1] using ExecWithin.copy (B := .standard) (w := w)
                        (d := rB0) (s := rB1) (x := x6e))
                  let x₇ := x6f.set rHasBlock 1
                  have hset1 : ExecWithin (B := .standard) w (ram[ rHasBlock ← rOne ])
                      x6f x₇ 1 := by
                    have hx6fo : x6f.regs rOne = 1 := by wram_simp [x6f, hx6eo]
                    simpa [hx6fo] using ExecWithin.copy (B := .standard) (w := w)
                      (d := rHasBlock) (s := rOne) (x := x6f)
                  refine ⟨x₇, (hbr0.seq hset1).mono (by omega), by simpa [x₇, x6f] using hx6em,
                    by wram_simp [x₇, x6f, hx6eb], by wram_simp [x₇, x6f, hx6eq],
                    by wram_simp [x₇, x6f, hx6ef], by wram_simp [x₇, x6f, hx6ez],
                    by wram_simp [x₇, x6f, hx6eo], by wram_simp [x₇, x6f, hx6eki],
                    by wram_simp [x₇, x6f, hx6ebp], by simp [x₇],
                    by wram_simp [x₇, x6f, bStar, hhs0]⟩
                · have hcb0 : ¬(Cond.eq rLo rZero).Holds x6e := by
                    simp [Cond.holds_eq, hx6elo, hx6ez, hhs0]
                  have hf_sm1 : Fits w (hstar - 1) := by change hstar - 1 < 2 ^ w; omega
                  have hf_qsm1 : Fits w (t >>> (hstar - 1)) := by
                    rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) ht
                  have hf_bit : Fits w ((t >>> (hstar - 1)) &&& 1) :=
                    lt_of_le_of_lt Nat.and_le_right hf1
                  by_cases hbit : (t >>> (hstar - 1)) &&& 1 = 0
                  · have hf_bLo1 : Fits w (bLo - 1) := by
                      have : bLo - 1 < numBlocks w keys.length := by
                        have := hbStar_lt
                        simp only [hhs0, hbit, ite_false, ite_true] at this
                        exact this
                      have hsp := S.span_large hsmall; exact harena.of_le (by omega)
                    have hbr1 : ∃ x6f, ExecWithin (B := .standard) w (ram[
                        rTmp ← rLo - rOne;
                        rTmp2 ← Reg.query >>> rTmp;
                        rTmp2 ← rTmp2 &&& rOne;
                        if rTmp2 = rZero then [ rB0 ← rB1 - rOne ] else [ rB0 ← rB2 ] ])
                        x6e x6f 6 ∧
                        x6f.mem = x.mem ∧ x6f.regs Reg.base = baseAddr ∧ x6f.regs Reg.query = t ∧
                        x6f.regs Reg.finger = j₀ ∧ x6f.regs rZero = 0 ∧ x6f.regs rOne = 1 ∧
                        x6f.regs rKeyToIdx = S.keyToIdxBase baseAddr ∧
                        x6f.regs rBPtrBase = S.bPtrBase baseAddr ∧
                        x6f.regs rB0 = bStar := by
                      refine WP.exists_execWithin ?_
                      wram_exec [hx6elo, hx6eo, hx6eq, hx6ez, hx6eres.2.1, hf_sm1, hf_qsm1,
                        hf_bit, hbit, hf_bLo1]
                      exact ⟨hx6em, by wram_simp [hx6eb], by wram_simp [hx6eq],
                        by wram_simp [hx6ef], by wram_simp [hx6ez], by wram_simp [hx6eo],
                        by wram_simp [hx6eki], by wram_simp [hx6ebp],
                        by wram_simp [bStar, hhs0, hbit]⟩
                    obtain ⟨x6f, hex6f, hx6fm, hx6fb, hx6fq, hx6ff, hx6fz, hx6fo,
                      hx6fki, hx6fbp, hx6fb0⟩ := hbr1
                    let x₇ := x6f.set rHasBlock 1
                    have hset1 : ExecWithin (B := .standard) w (ram[ rHasBlock ← rOne ])
                        x6f x₇ 1 := by
                      simpa [hx6fo] using ExecWithin.copy (B := .standard) (w := w)
                        (d := rHasBlock) (s := rOne) (x := x6f)
                    refine ⟨x₇, ((ExecWithin.branch_neg hcb0 hex6f).seq hset1).mono (by omega),
                      by simpa [x₇] using hx6fm, by wram_simp [x₇, hx6fb],
                      by wram_simp [x₇, hx6fq], by wram_simp [x₇, hx6ff],
                      by wram_simp [x₇, hx6fz], by wram_simp [x₇, hx6fo],
                      by wram_simp [x₇, hx6fki], by wram_simp [x₇, hx6fbp], by simp [x₇],
                      by wram_simp [x₇, hx6fb0]⟩
                  · have hbr1 : ∃ x6f, ExecWithin (B := .standard) w (ram[
                        rTmp ← rLo - rOne;
                        rTmp2 ← Reg.query >>> rTmp;
                        rTmp2 ← rTmp2 &&& rOne;
                        if rTmp2 = rZero then [ rB0 ← rB1 - rOne ] else [ rB0 ← rB2 ] ])
                        x6e x6f 7 ∧
                        x6f.mem = x.mem ∧ x6f.regs Reg.base = baseAddr ∧ x6f.regs Reg.query = t ∧
                        x6f.regs Reg.finger = j₀ ∧ x6f.regs rZero = 0 ∧ x6f.regs rOne = 1 ∧
                        x6f.regs rKeyToIdx = S.keyToIdxBase baseAddr ∧
                        x6f.regs rBPtrBase = S.bPtrBase baseAddr ∧
                        x6f.regs rB0 = bStar := by
                      refine WP.exists_execWithin ?_
                      wram_exec [hx6elo, hx6eo, hx6eq, hx6ez, hx6eres.2.2, hf_sm1, hf_qsm1,
                        hf_bit, hbit]
                      exact ⟨hx6em, by wram_simp [hx6eb], by wram_simp [hx6eq],
                        by wram_simp [hx6ef], by wram_simp [hx6ez], by wram_simp [hx6eo],
                        by wram_simp [hx6eki], by wram_simp [hx6ebp],
                        by simp only [bStar, hhs0, hbit, ite_false]; wram_simp⟩
                    obtain ⟨x6f, hex6f, hx6fm, hx6fb, hx6fq, hx6ff, hx6fz, hx6fo,
                      hx6fki, hx6fbp, hx6fb0⟩ := hbr1
                    let x₇ := x6f.set rHasBlock 1
                    have hset1 : ExecWithin (B := .standard) w (ram[ rHasBlock ← rOne ])
                        x6f x₇ 1 := by
                      simpa [hx6fo] using ExecWithin.copy (B := .standard) (w := w)
                        (d := rHasBlock) (s := rOne) (x := x6f)
                    refine ⟨x₇, ((ExecWithin.branch_neg hcb0 hex6f).seq hset1).mono (by omega),
                      by simpa [x₇] using hx6fm, by wram_simp [x₇, hx6fb],
                      by wram_simp [x₇, hx6fq], by wram_simp [x₇, hx6ff],
                      by wram_simp [x₇, hx6fz], by wram_simp [x₇, hx6fo],
                      by wram_simp [x₇, hx6fki], by wram_simp [x₇, hx6fbp], by simp [x₇],
                      by wram_simp [x₇, hx6fb0]⟩
              obtain ⟨x₇, hex7, hx7m, hx7b, hx7q, hx7f, hx7z, hx7o, hx7ki, hx7bp, hx7hb, hx7b0⟩ :=
                hfin_bs
              have hlog_k : Nat.log 2 k ≤ Nat.log 2 (Nat.log 2 (keys[j₀] - t + 2) + 2) := by
                refine Nat.log_mono_right ?_
                have h1 : Δ.log2 = Nat.log 2 Δ := Nat.log2_eq_log_two
                have h2 : Nat.log 2 Δ ≤ Nat.log 2 (keys[j₀] - t + 2) :=
                  Nat.log_mono_right (by omega)
                omega
              have hbud : bsearchBudget k ≤
                  135 * (Nat.log 2 (Nat.log 2 (keys[j₀] - t + 2) + 2) + 1) + 2 := by
                have hk0 : k ≠ 0 := by omega
                simp only [bsearchBudget, hk0, ↓reduceIte]
                have := Nat.mul_le_mul_left 135 (Nat.add_le_add_right hlog_k 1)
                omega
              have hafter : ExecWithin w bsearchAfterCode x6c x₇ (3 + (120 + 10)) :=
                hex6d.seq (hex6e.seq hex7)
              have hpres : ExecWithin w caseQtPresentCode x₆ x₇
                  (2 + (2 + (bsearchBudget k + (3 + (120 + 10))) + 2)) :=
                hex6a.seq (ExecWithin.branch_neg hcg (hex6b.seq (hex6c.seq hafter)))
              refine ⟨x₇, (ExecWithin.branch_pos hcf hpres).mono (by omega),
                hx7m, hx7b, hx7q, hx7f, hx7z, hx7o, hx7ki, hx7bp, Or.inr ⟨hx7hb, ?_⟩⟩
              rw [hx7b0]; exact ⟨hbStar_lt, hlo_s, hhi_s⟩
      obtain ⟨x₇, hex7, hx7m, hx7b, hx7q, hx7f, hx7z, hx7o, hx7ki, hx7bp, hx7st⟩ := hdiff_res
      obtain ⟨y, hex8, hym, hyb, hyq, hyf, hyres⟩ := finishBlockCode_spec hw hsort hfit hsmall S
        ht harena hx7b hx7q hx7f hx7z hx7o hx7ki hx7bp (by rw [hx7m]; exact hrep) hx7st
      have hdiff : ExecWithin w (caseDiffBlockCode w) x₂ x₇
          (1 + (200002 + (4 + (120 +
            (150 + 135 * (Nat.log 2 (Nat.log 2 (keys[j₀] - t + 2) + 2) + 1)))))) :=
        hex3.seq (hex4.seq (hex5.seq (hex6.seq hex7)))
      have hblk : ExecWithin w (queryBlockedCode w) x₁ y
          (3 + ((1 + (200002 + (4 + (120 +
            (150 + 135 * (Nat.log 2 (Nat.log 2 (keys[j₀] - t + 2) + 2) + 1))))) + 1) +
            6200135)) :=
        hex2.seq ((ExecWithin.branch_pos hcond2 hdiff).seq hex8)
      exact ⟨y, (hex1.seq (ExecWithin.branch_neg hcond hblk)).mono (by omega),
        hym.trans hx7m, hyb, hyq, hyf, hyres⟩

end Papers.arxiv_2606_31030.DistPred

