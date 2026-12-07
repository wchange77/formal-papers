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

public import Papers.arxiv_2606_31030.CDAWGGrammarMem
public import Papers.arxiv_2606_31030.LevelAncestorProg
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.WramOmega

/-!
# Word-RAM `O(m)` Blind Search and Grammar Verification Program

This module implements `searchAndVerifyCode w : Code .standard 920` on the `O(e_T)`-space
`CDAWGIndex` (`CDAWGGrammarMem.lean`), executing:
1. **Phase 1 (Blind search)**: walks `≤ m` outgoing right-edges via `O(1)` FKS lookups
   (`HashTableProg.lean`), recording the edge indices in `O(m)` scratch memory.
2. **Phase 2 (Grammar verification)**: builds the `≤ m + 1`-node telescoping grammar stack
   (`pathGrammarNodes`) and extracts the first `m` characters in `O(1)` worst-case time per
   character via `≤ 2` `LevelAncestor.queryCode w` calls per character, comparing against
   `P[0..m-1]` without storing the text `T`.

## Main definitions

* `Papers.arxiv_2606_31030.CDAWGGrammar.SearchReg`: caller-visible register map on `Fin 920`.
* `Papers.arxiv_2606_31030.CDAWGGrammar.popCharCode`: `O(1)`-time grammar prefix character
  extraction step using `≤ 2` Level Ancestor queries.

## Main results

* `Papers.arxiv_2606_31030.CDAWGGrammar.popCharCode_spec`: worst-case `O(1)` (`≤ 400420`
  instructions) exact head-character extraction from the grammar extraction stack.
-/

public section

namespace Papers.arxiv_2606_31030.CDAWGGrammar

open Cslib.WordRAM
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.FKS
open Papers.arxiv_2606_31030.LevelAncestor

/-! ## Section 1: Calling convention and register map (`Fin 920`) -/

/- Caller-visible register interface for `searchAndVerifyCode w` on `Fin 920`. -/
namespace SearchReg
/-- Input: base address of `CDAWGIndex.Rep` (preserved). -/
@[expose] def base : Fin 920 := ⟨0, by decide⟩
/-- Input: base address of pattern array `P[0..m-1]` (preserved). -/
@[expose] def patPtr : Fin 920 := ⟨1, by decide⟩
/-- Input: pattern length `m = P.length` (`0 < m`, preserved). -/
@[expose] def patLen : Fin 920 := ⟨2, by decide⟩
/-- Input: mutable scratch buffer base address (`≥ 5 * m + 16` words, preserved). -/
@[expose] def scratch : Fin 920 := ⟨3, by decide⟩
/-- Output: `1` if `P` occurs in `S`, `0` otherwise. -/
@[expose] def found : Fin 920 := ⟨4, by decide⟩
/-- Output: locus vertex `u.val` when `found = 1`. -/
@[expose] def locus : Fin 920 := ⟨5, by decide⟩
/-- Output: path length `h` (`m ≤ h`) when `found = 1`. -/
@[expose] def pathLen : Fin 920 := ⟨6, by decide⟩
/-- Output: `1` if `u = sink`, `0` if `u ≠ sink` (when `found = 1`). -/
@[expose] def isSink : Fin 920 := ⟨7, by decide⟩
/-- Output: unique 0-indexed occurrence position `p₀` when `found = 1 ∧ isSink = 1`. -/
@[expose] def uniquePos : Fin 920 := ⟨8, by decide⟩
end SearchReg

/-- Constant `0` scratch register. -/
@[expose] def rZero : Fin 920 := ⟨9, by decide⟩
/-- Constant `1` scratch register. -/
@[expose] def rOne : Fin 920 := ⟨10, by decide⟩
/-- Constant `2` scratch register. -/
@[expose] def rTwo : Fin 920 := ⟨11, by decide⟩
/-- Current CDAWG vertex register. -/
@[expose] def rU : Fin 920 := ⟨12, by decide⟩
/-- Current matched path-length register. -/
@[expose] def rH : Fin 920 := ⟨13, by decide⟩
/-- Number of traversed blind-search edges. -/
@[expose] def rNEdges : Fin 920 := ⟨14, by decide⟩
/-- Index of last traversed right-edge. -/
@[expose] def rLastEdge : Fin 920 := ⟨15, by decide⟩
/-- Source vertex of last traversed right-edge. -/
@[expose] def rPrevU : Fin 920 := ⟨16, by decide⟩
/-- Path length before last traversed right-edge. -/
@[expose] def rPrevH : Fin 920 := ⟨17, by decide⟩
/-- Success flag (`1` while search/verification succeeds). -/
@[expose] def rOk : Fin 920 := ⟨18, by decide⟩
/-- Extracted character / query character register. -/
@[expose] def rChar : Fin 920 := ⟨19, by decide⟩
/-- FKS lookup found flag register. -/
@[expose] def rFksFound : Fin 920 := ⟨20, by decide⟩
/-- Current right-edge index register. -/
@[expose] def rEdgeIdx : Fin 920 := ⟨21, by decide⟩
/-- Unused FKS second payload register. -/
@[expose] def rDummy : Fin 920 := ⟨22, by decide⟩
/-- Extraction stack base address register. -/
@[expose] def rStkBase : Fin 920 := ⟨23, by decide⟩
/-- Extraction stack height register. -/
@[expose] def rSp : Fin 920 := ⟨24, by decide⟩
/-- Loop counter register. -/
@[expose] def rI : Fin 920 := ⟨25, by decide⟩
/-- Current grammar node register. -/
@[expose] def rNode : Fin 920 := ⟨26, by decide⟩
/-- Current grammar left-tree depth register. -/
@[expose] def rDep : Fin 920 := ⟨27, by decide⟩
/-- Level-Ancestor structure base address register. -/
@[expose] def rLaBase : Fin 920 := ⟨28, by decide⟩
/-- Temporary scratch register 1. -/
@[expose] def rTmp : Fin 920 := ⟨29, by decide⟩
/-- Temporary scratch register 2. -/
@[expose] def rTmp2 : Fin 920 := ⟨30, by decide⟩
/-- Temporary scratch register 3. -/
@[expose] def rTmp3 : Fin 920 := ⟨31, by decide⟩

private def embedFKS (i : Fin 24) : Fin 920 := ⟨32 + i.val, by omega⟩
private def embedLA (i : Fin 880) : Fin 920 := ⟨32 + i.val, by omega⟩

private theorem embedFKS_inj : Function.Injective embedFKS := fun a b h => by
  have := congrArg Fin.val h; dsimp [embedFKS] at this; exact Fin.ext (by omega)

private theorem embedLA_inj : Function.Injective embedLA := fun a b h => by
  have := congrArg Fin.val h; dsimp [embedLA] at this; exact Fin.ext (by omega)

/-! ## Section 2: Embedded FKS and Level-Ancestor calls -/

/-- Embedded call to `FKS.lookupCode` inside the 920-register frame. -/
def callFKS (rTbl rKey rFOut rV1Out rV2Out : Fin 920) : Code .standard 920 :=
  .seq (.op (.copy (embedFKS FKS.Reg.base) rTbl)) <|
  .seq (.op (.copy (embedFKS FKS.Reg.key) rKey)) <|
  .seq (FKS.lookupCode.rename embedFKS) <|
  .seq (.op (.copy rFOut (embedFKS FKS.Reg.found))) <|
  .seq (.op (.copy rV1Out (embedFKS FKS.Reg.val1))) <|
  .op (.copy rV2Out (embedFKS FKS.Reg.val2))

/-- Embedded call to `LevelAncestor.queryCode w` inside the 920-register frame. -/
def callLA (w : ℕ) (rBase rNd rD rAnsOut : Fin 920) : Code .standard 920 :=
  .seq (.op (.copy (embedLA LevelAncestor.Reg.base) rBase)) <|
  .seq (.op (.copy (embedLA LevelAncestor.Reg.node) rNd)) <|
  .seq (.op (.copy (embedLA LevelAncestor.Reg.depth) rD)) <|
  .seq ((LevelAncestor.queryCode w).rename embedLA) <|
  .op (.copy rAnsOut (embedLA LevelAncestor.Reg.ans))

/-- Specification for `callFKS` in the 920-register frame. -/
theorem callFKS_spec {w tblAddr k : ℕ} (hw : 4 ≤ w) {entries : List FKS.Entry}
    (hnodup : (entries.map FKS.Entry.key).Nodup) (T : FKS.Table w entries)
    (rTbl rKey rF rV1 rV2 : Fin 920)
    (hrK : rKey.val < 32) (hrF : rF.val < 32) (hrV1 : rV1.val < 32)
    (hdisj : rF ≠ rV1 ∧ rF ≠ rV2 ∧ rV1 ≠ rV2)
    {x : Data 920}
    (hxt : x.regs rTbl = tblAddr) (hxk : x.regs rKey = k)
    (hk : Fits w k) (harena : Fits w (tblAddr + T.span)) (hrep : T.Rep tblAddr x.mem) :
    ∃ y, ExecWithin w (callFKS rTbl rKey rF rV1 rV2) x y 120 ∧
      y.mem = x.mem ∧
      (∀ i : Fin 920, i.val < 32 → i ≠ rF → i ≠ rV1 → i ≠ rV2 → y.regs i = x.regs i) ∧
      (match listLookup entries k with
       | some (v1, v2) => y.regs rF = 1 ∧ y.regs rV1 = v1 ∧ y.regs rV2 = v2
       | none => y.regs rF = 0) := by
  let x1a := x.set (embedFKS FKS.Reg.base) tblAddr
  let x1 := x1a.set (embedFKS FKS.Reg.key) k
  have h1a : ExecWithin (B := .standard) w
      (.op (.copy (embedFKS FKS.Reg.base) rTbl)) x x1a 1 := by
    simpa [x1a, hxt] using ExecWithin.copy (B := .standard) (w := w)
      (d := embedFKS FKS.Reg.base) (s := rTbl) (x := x)
  have h1b : ExecWithin (B := .standard) w
      (.op (.copy (embedFKS FKS.Reg.key) rKey)) x1a x1 1 := by
    have hne : rKey ≠ embedFKS FKS.Reg.base := by
      intro h; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    simpa [x1, x1a, Data.set_regs, Function.update_of_ne hne, hxk] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := embedFKS FKS.Reg.key) (s := rKey) (x := x1a)
  have hcb : (x1.comap embedFKS).regs FKS.Reg.base = tblAddr := by
    change x1.regs (embedFKS FKS.Reg.base) = tblAddr
    have hne : embedFKS FKS.Reg.base ≠ embedFKS FKS.Reg.key := embedFKS_inj.ne (by decide)
    simp [x1, x1a, Data.set_regs, Function.update_of_ne hne]
  have hck : (x1.comap embedFKS).regs FKS.Reg.key = k := by
    change x1.regs (embedFKS FKS.Reg.key) = k; simp [x1, embedFKS]
  obtain ⟨yc, hexc, hycm, _, _, hyres⟩ :=
    FKS.lookupCode_spec hw hnodup T hcb hck hk harena hrep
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
  have h3a : ExecWithin (B := .standard) w
      (.op (.copy rF (embedFKS FKS.Reg.found))) x2 x3a 1 := by
    simpa [x3a, hx2f] using ExecWithin.copy (B := .standard) (w := w)
      (d := rF) (s := embedFKS FKS.Reg.found) (x := x2)
  have h3b : ExecWithin (B := .standard) w
      (.op (.copy rV1 (embedFKS FKS.Reg.val1))) x3a x3b 1 := by
    have hne1 : embedFKS FKS.Reg.val1 ≠ rF := by
      intro h; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    simpa [x3b, x3a, Data.set_regs, Function.update_of_ne hne1, hx2v1] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := rV1) (s := embedFKS FKS.Reg.val1) (x := x3a)
  have h3c : ExecWithin (B := .standard) w
      (.op (.copy rV2 (embedFKS FKS.Reg.val2))) x3b y 1 := by
    have hne2a : embedFKS FKS.Reg.val2 ≠ rV1 := by
      intro h; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    have hne2b : embedFKS FKS.Reg.val2 ≠ rF := by
      intro h; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    simpa [y, x3b, x3a, Data.set_regs, Function.update_of_ne hne2a,
      Function.update_of_ne hne2b, hx2v2] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := rV2) (s := embedFKS FKS.Reg.val2) (x := x3b)
  refine ⟨y, (h1a.seq (h1b.seq (hex2.seq (h3a.seq (h3b.seq h3c))))).mono (by omega),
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
    | some p =>
      rw [hl] at hyres
      refine ⟨?_, ?_, ?_⟩
      · simp [y, x3b, x3a, Data.set_regs, Function.update_of_ne hdisj.2.1,
          Function.update_of_ne hdisj.1, hyres.1]
      · simp [y, x3b, x3a, Data.set_regs, Function.update_of_ne hdisj.2.2, hyres.2.1]
      · simp [y, Data.set_regs, hyres.2.2]

private theorem callLA_spec {w N laAddr d : ℕ} (hw : 4 ≤ w)
    {T : RootedTree N} (u : Fin N) (hd : d ≤ T.depth u)
    (harena : Fits w (laAddr + LevelAncestor.span T))
    (rBase rNd rD rAns : Fin 920)
    (hrNd : rNd.val < 32) (hrD : rD.val < 32)
    {x : Data 920}
    (hxb : x.regs rBase = laAddr) (hxn : x.regs rNd = u.val) (hxd : x.regs rD = d)
    (hrep : LevelAncestor.Rep T laAddr x.mem) :
    ∃ y, ExecWithin w (callLA w rBase rNd rD rAns) x y 200184 ∧
      y.mem = x.mem ∧
      y.regs rAns = (T.levelAncestor u d).val ∧
      ∀ i : Fin 920, i.val < 32 → i ≠ rAns → y.regs i = x.regs i := by
  let x1a := x.set (embedLA LevelAncestor.Reg.base) laAddr
  let x1b := x1a.set (embedLA LevelAncestor.Reg.node) u.val
  let x1 := x1b.set (embedLA LevelAncestor.Reg.depth) d
  have h1a : ExecWithin (B := .standard) w
      (.op (.copy (embedLA LevelAncestor.Reg.base) rBase)) x x1a 1 := by
    simpa [x1a, hxb] using ExecWithin.copy (B := .standard) (w := w)
      (d := embedLA LevelAncestor.Reg.base) (s := rBase) (x := x)
  have h1b : ExecWithin (B := .standard) w
      (.op (.copy (embedLA LevelAncestor.Reg.node) rNd)) x1a x1b 1 := by
    have hne : rNd ≠ embedLA LevelAncestor.Reg.base := by
      intro h; have := congrArg Fin.val h; dsimp [embedLA] at this; omega
    simpa [x1b, x1a, Data.set_regs, Function.update_of_ne hne, hxn] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := embedLA LevelAncestor.Reg.node) (s := rNd) (x := x1a)
  have h1c : ExecWithin (B := .standard) w
      (.op (.copy (embedLA LevelAncestor.Reg.depth) rD)) x1b x1 1 := by
    have hne1 : rD ≠ embedLA LevelAncestor.Reg.node := by
      intro h; have := congrArg Fin.val h; dsimp [embedLA] at this; omega
    have hne2 : rD ≠ embedLA LevelAncestor.Reg.base := by
      intro h; have := congrArg Fin.val h; dsimp [embedLA] at this; omega
    simpa [x1, x1b, x1a, Data.set_regs, Function.update_of_ne hne1, Function.update_of_ne hne2,
      hxd] using ExecWithin.copy (B := .standard) (w := w)
        (d := embedLA LevelAncestor.Reg.depth) (s := rD) (x := x1b)
  have hcb : (x1.comap embedLA).regs LevelAncestor.Reg.base = laAddr := by
    change x1.regs (embedLA LevelAncestor.Reg.base) = laAddr
    have hne1 : embedLA LevelAncestor.Reg.base ≠ embedLA LevelAncestor.Reg.depth :=
      embedLA_inj.ne (by decide)
    have hne2 : embedLA LevelAncestor.Reg.base ≠ embedLA LevelAncestor.Reg.node :=
      embedLA_inj.ne (by decide)
    simp [x1, x1b, x1a, Data.set_regs, Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hcn : (x1.comap embedLA).regs LevelAncestor.Reg.node = u.val := by
    change x1.regs (embedLA LevelAncestor.Reg.node) = u.val
    have hne : embedLA LevelAncestor.Reg.node ≠ embedLA LevelAncestor.Reg.depth :=
      embedLA_inj.ne (by decide)
    simp [x1, x1b, Data.set_regs, Function.update_of_ne hne]
  have hcd : (x1.comap embedLA).regs LevelAncestor.Reg.depth = d := by
    change x1.regs (embedLA LevelAncestor.Reg.depth) = d; simp [x1, embedLA]
  obtain ⟨yc, hexc, hycm, _, _, _, hyans⟩ :=
    LevelAncestor.queryCode_spec hw u hd harena hcb hcn hcd hrep
  obtain ⟨x2, hex2, hcomap, hframe⟩ := ExecWithin.rename_post_of_exec embedLA_inj hexc
  have hx2m : x2.mem = x.mem := (congrArg Data.mem hcomap).trans hycm
  have hx2a : x2.regs (embedLA LevelAncestor.Reg.ans) = (T.levelAncestor u d).val :=
    (congrArg (fun d => d.regs LevelAncestor.Reg.ans) hcomap).trans hyans
  let y := x2.set rAns (T.levelAncestor u d).val
  have h3 : ExecWithin (B := .standard) w
      (.op (.copy rAns (embedLA LevelAncestor.Reg.ans))) x2 y 1 := by
    simpa [y, hx2a] using ExecWithin.copy (B := .standard) (w := w)
      (d := rAns) (s := embedLA LevelAncestor.Reg.ans) (x := x2)
  refine ⟨y, (h1a.seq (h1b.seq (h1c.seq (hex2.seq h3)))).mono (by omega),
    by simpa [y] using hx2m, by simp [y, Data.set_regs], fun i hi hne => ?_⟩
  have hnot : ∀ j, embedLA j ≠ i := fun j h => by
    have := congrArg Fin.val h; dsimp [embedLA] at this; omega
  have h1x : x1.regs i = x.regs i := by
    simp [x1, x1b, x1a, Data.set_regs,
      Function.update_of_ne (Ne.symm (hnot LevelAncestor.Reg.depth)),
      Function.update_of_ne (Ne.symm (hnot LevelAncestor.Reg.node)),
      Function.update_of_ne (Ne.symm (hnot LevelAncestor.Reg.base))]
  simp [y, Data.set_regs, Function.update_of_ne hne, hframe i hnot, h1x]

/-! ## Section 3: `O(1)` grammar head-character pop program (`popCharCode`) -/

/-- Pop one character from the non-empty extraction stack into `rChar` in `O(1)` time (`≤ 2` LA
calls), maintaining the non-empty-frame invariant. -/
def popCharCode (w : ℕ) : Code .standard 920 :=
  .seq (ram[
    rTmp ← rSp - rOne; rTmp ← rTmp + rTmp; rTmp ← rStkBase + rTmp;
    rNode ← *rTmp;
    rTmp ← rTmp + rOne; rDep ← *rTmp
  ]) <|
  .branch (.eq rDep rZero)
    (.seq (callLA w rLaBase rNode rOne rTmp2) <|
     .seq (ram[
       rTmp ← #12; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
       rTmp ← rTmp + rTmp2; rChar ← *rTmp;
       rTmp ← #14; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
       rTmp ← rTmp + rNode; rTmp3 ← *rTmp
     ]) <|
     .branch (.lt rTmp3 rTwo)
       (ram[ rSp ← rSp - rOne ])
       (ram[
         rTmp ← rSp - rOne; rTmp ← rTmp + rTmp; rTmp ← rStkBase + rTmp;
         rTmp ← rTmp + rOne; *rTmp ← rTwo
       ]))
    (.seq (callLA w rLaBase rNode rDep rTmp2) <|
     .seq (ram[
       rTmp ← #13; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
       rTmp ← rTmp + rTmp2; rTmp3 ← *rTmp;
       rTmp ← #14; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
       rTmp ← rTmp + rNode; rTmp2 ← *rTmp
     ]) <|
     .seq (.branch (.lt rDep rTmp2)
       (ram[
         rDep ← rDep + rOne;
         rTmp ← rSp - rOne; rTmp ← rTmp + rTmp; rTmp ← rStkBase + rTmp;
         rTmp ← rTmp + rOne; *rTmp ← rDep
       ])
       (ram[ rSp ← rSp - rOne ])) <|
     .seq (ram[ rNode ← rTmp3 ]) <|
     .seq (callLA w rLaBase rNode rOne rTmp2) <|
     .seq (ram[
       rTmp ← #12; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
       rTmp ← rTmp + rTmp2; rChar ← *rTmp;
       rTmp ← #14; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
       rTmp ← rTmp + rNode; rTmp3 ← *rTmp
     ]) <|
     .branch (.lt rTmp3 rTwo)
       (ram[ rZero ← rZero ])
       (ram[
         rTmp ← rSp + rSp; rTmp ← rStkBase + rTmp;
         *rTmp ← rNode;
         rTmp ← rTmp + rOne; *rTmp ← rTwo;
         rSp ← rSp + rOne
       ]))

/-! ## Section 4: Extraction-stack semantics and `popCharCode_spec` -/

/-- Exact string represented by an extraction stack (top = head of list). -/
@[expose] def stackEval {G : ℕ} (gr : BinarySLP G) : List (Fin G × ℕ) → List ℕ
  | [] => []
  | (A, d) :: rest => (if d = 0 then gr.eval A else gr.evalFrom A d) ++ stackEval gr rest

/-- Empty extraction stack evaluates to the empty string. -/
theorem stackEval_nil {G : ℕ} (gr : BinarySLP G) : stackEval gr [] = [] := rfl

/-- Evaluation equation for a cons frame on the extraction stack. -/
theorem stackEval_cons {G : ℕ} (gr : BinarySLP G) (A : Fin G) (d : ℕ)
    (rest : List (Fin G × ℕ)) :
    stackEval gr ((A, d) :: rest) =
      (if d = 0 then gr.eval A else gr.evalFrom A d) ++ stackEval gr rest := rfl

/-- Every frame on the extraction stack represents a non-empty string. -/
@[expose] def StackValid {G : ℕ} (gr : BinarySLP G) (stk : List (Fin G × ℕ)) : Prop :=
  ∀ p ∈ stk, (p.2 = 0 ∧ 1 ≤ gr.leftTree.depth p.1) ∨
    (2 ≤ p.2 ∧ p.2 ≤ gr.leftTree.depth p.1)

/-- Flat RAM representation of an extraction stack at `stkBase` (`stk.reverse` bottom-to-top,
2 words per frame). -/
@[expose] def StackRep {G : ℕ} (stkBase : ℕ) (stk : List (Fin G × ℕ)) (mem : ℕ → ℕ) : Prop :=
  ∀ k (hk : k < stk.length),
    let p := stk.reverse[k]'(by simp only [List.length_reverse]; exact hk)
    mem (stkBase + 2 * k) = p.1.val ∧ mem (stkBase + 2 * k + 1) = p.2

/-- A non-empty valid extraction stack represents a non-empty string. -/
theorem stackEval_cons_nonempty {G : ℕ} (gr : BinarySLP G) {p : Fin G × ℕ}
    {rest : List (Fin G × ℕ)} (hv : StackValid gr (p :: rest)) :
    0 < (stackEval gr (p :: rest)).length := by
  rcases hv p (by simp) with ⟨hd0, h1⟩ | ⟨h2, hle⟩
  · simp only [stackEval, hd0, ↓reduceIte, List.length_append]
    have := gr.eval_nonempty h1; omega
  · simp only [stackEval, show p.2 ≠ 0 by omega, ↓reduceIte, List.length_append]
    rw [gr.evalFrom_step h2 hle, List.length_append]
    have hanc_dep : gr.leftTree.depth (gr.leftTree.levelAncestor p.1 p.2) = p.2 :=
      gr.leftTree.depth_levelAncestor hle
    have hr_ne : gr.rightChild (gr.leftTree.levelAncestor p.1 p.2) ≠ gr.leftTree.root :=
      gr.rightChild_ne_root _ (by omega)
    have hr_pos : 1 ≤ gr.leftTree.depth (gr.rightChild (gr.leftTree.levelAncestor p.1 p.2)) := by
      have h0 : gr.leftTree.depth (gr.rightChild (gr.leftTree.levelAncestor p.1 p.2)) ≠ 0 :=
        fun h => hr_ne ((gr.leftTree.depth_eq_zero_iff _).mp h)
      omega
    have := gr.eval_nonempty hr_pos; omega

/-- Frame congruence for `StackRep`. -/
theorem stackRep_congr {G : ℕ} {stkBase : ℕ} {stk : List (Fin G × ℕ)}
    {mem₁ mem₂ : ℕ → ℕ} (h : StackRep stkBase stk mem₁)
    (heq : ∀ a, stkBase ≤ a → a < stkBase + 2 * stk.length → mem₂ a = mem₁ a) :
    StackRep stkBase stk mem₂ := fun k hk => by
  have ⟨h1, h2⟩ := h k hk
  exact ⟨(heq _ (by omega) (by omega)).trans h1, (heq _ (by omega) (by omega)).trans h2⟩

/-- Pushing a frame `(p.1, p.2)` onto the top of a valid `StackRep`. -/
theorem stackRep_push {G : ℕ} {stkBase : ℕ} {stk : List (Fin G × ℕ)}
    {p : Fin G × ℕ} {mem₁ mem₂ : ℕ → ℕ} (h : StackRep stkBase stk mem₁)
    (hold : ∀ a, stkBase ≤ a → a < stkBase + 2 * stk.length → mem₂ a = mem₁ a)
    (h1 : mem₂ (stkBase + 2 * stk.length) = p.1.val)
    (h2 : mem₂ (stkBase + 2 * stk.length + 1) = p.2) :
    StackRep stkBase (p :: stk) mem₂ := fun k hk => by
  simp only [List.length_cons] at hk
  by_cases hlt : k < stk.length
  · have hget :
        (p :: stk).reverse[k]'(by simp only [List.length_reverse, List.length_cons]; omega) =
        stk.reverse[k]'(by simp only [List.length_reverse]; exact hlt) := by
      simp only [List.reverse_cons]
      exact List.getElem_append_left (by simp only [List.length_reverse]; exact hlt)
    dsimp only; rw [hget]
    have ⟨ha, hb⟩ := h k hlt
    exact ⟨(hold _ (by omega) (by omega)).trans ha, (hold _ (by omega) (by omega)).trans hb⟩
  · have hk_eq : k = stk.length := by omega
    subst hk_eq
    have hget : (p :: stk).reverse[stk.length]'(by simp) = p := by
      simp [List.reverse_cons, List.getElem_append_right]
    dsimp only; rw [hget]; exact ⟨h1, h2⟩

private theorem stackRep_pop {G : ℕ} {stkBase : ℕ} {p : Fin G × ℕ} {rest : List (Fin G × ℕ)}
    {mem : ℕ → ℕ} (h : StackRep stkBase (p :: rest) mem) :
    StackRep stkBase rest mem := fun k hk => by
  have h1 := h k (by simp only [List.length_cons]; omega)
  have hget : (p :: rest).reverse[k]'(by simp only [List.length_reverse, List.length_cons]; omega) =
      rest.reverse[k]'(by simp only [List.length_reverse]; exact hk) := by
    simp only [List.reverse_cons]
    exact List.getElem_append_left (by simp only [List.length_reverse]; exact hk)
  simpa only [hget] using h1

private theorem stackRep_top {G : ℕ} {stkBase : ℕ} {p : Fin G × ℕ} {rest : List (Fin G × ℕ)}
    {mem : ℕ → ℕ} (h : StackRep stkBase (p :: rest) mem) :
    mem (stkBase + 2 * rest.length) = p.1.val ∧ mem (stkBase + 2 * rest.length + 1) = p.2 := by
  have h1 := h rest.length (by simp)
  have hget : (p :: rest).reverse[rest.length]'(by simp) = p := by
    simp [List.reverse_cons, List.getElem_append_right]
  simpa only [hget] using h1

/-- **`O(1)` grammar character extraction specification**: `popCharCode w` executes in `≤ 400420`
instructions, strips the exact head character of `stackEval (cdawgSLP hno hpos) stk` into `rChar`,
increases stack height by at most `1`, and preserves all memory outside
`[scratch + m, scratch + 5 * m + 16)`. -/
theorem popCharCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : CDAWGIndex w S sentinel hno hpos)
    {baseAddr patPtr m scratchAddr : ℕ}
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hstk_arena : Fits w (scratchAddr + 5 * m + 16))
    (hdisj_idx : baseAddr + idx.span ≤ scratchAddr ∨ scratchAddr + 5 * m + 16 ≤ baseAddr)
    {stk : List (Fin (grammarSize S sentinel) × ℕ)}
    (hstk_ne : stk ≠ []) (hstk_len : stk.length ≤ 2 * m + 1)
    (hvalid : StackValid (cdawgSLP hno hpos) stk)
    {x : Data 920}
    (hxb : x.regs SearchReg.base = baseAddr)
    (hxp : x.regs SearchReg.patPtr = patPtr)
    (hxm : x.regs SearchReg.patLen = m)
    (hxs : x.regs SearchReg.scratch = scratchAddr)
    (hxz : x.regs rZero = 0) (hxo : x.regs rOne = 1) (hx2 : x.regs rTwo = 2)
    (hxsb : x.regs rStkBase = scratchAddr + m)
    (hxsp : x.regs rSp = stk.length)
    (hxla : x.regs rLaBase = CDAWGIndex.laBase S sentinel baseAddr)
    (hrep : idx.Rep baseAddr x.mem)
    (hstk_rep : StackRep (scratchAddr + m) stk x.mem) :
    ∃ y stk', ExecWithin w (popCharCode w) x y 400420 ∧
      (∀ a, a < scratchAddr + m ∨ scratchAddr + 5 * m + 16 ≤ a → y.mem a = x.mem a) ∧
      idx.Rep baseAddr y.mem ∧
      StackValid (cdawgSLP hno hpos) stk' ∧
      StackRep (scratchAddr + m) stk' y.mem ∧
      stk'.length ≤ stk.length + 1 ∧
      stackEval (cdawgSLP hno hpos) stk = y.regs rChar :: stackEval (cdawgSLP hno hpos) stk' ∧
      y.regs SearchReg.base = baseAddr ∧ y.regs SearchReg.patPtr = patPtr ∧
      y.regs SearchReg.patLen = m ∧ y.regs SearchReg.scratch = scratchAddr ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧
      y.regs rU = x.regs rU ∧ y.regs rH = x.regs rH ∧ y.regs rLastEdge = x.regs rLastEdge ∧
      y.regs rPrevU = x.regs rPrevU ∧ y.regs rPrevH = x.regs rPrevH ∧
      y.regs rOk = x.regs rOk ∧ y.regs rI = x.regs rI ∧
      y.regs rStkBase = scratchAddr + m ∧ y.regs rSp = stk'.length ∧
      y.regs rLaBase = CDAWGIndex.laBase S sentinel baseAddr := by
  set gr := cdawgSLP hno hpos
  cases stk with
  | nil => exact absurd rfl hstk_ne
  | cons hd rest =>
    obtain ⟨A, d⟩ := hd
    simp only [List.length_cons] at hstk_len hxsp
    have htop := stackRep_top hstk_rep
    have hrest_rep := stackRep_pop hstk_rep
    have hrest_val : StackValid gr rest := fun p hp => hvalid p (List.mem_cons_of_mem _ hp)
    have hf12 : Fits w 12 := show 12 < 2 ^ w by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
    have hf13 : Fits w 13 := show 13 < 2 ^ w by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
    have hf14 : Fits w 14 := show 14 < 2 ^ w by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
    obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14, ho15⟩ :=
      idx.layout_eqs baseAddr
    have hf_b12 : Fits w (baseAddr + 12) := hidx_arena.of_le (by omega)
    have hf_b13 : Fits w (baseAddr + 13) := hidx_arena.of_le (by omega)
    have hf_b14 : Fits w (baseAddr + 14) := hidx_arena.of_le (by omega)
    have hf_top0 : Fits w (scratchAddr + m + (rest.length + rest.length)) :=
      hstk_arena.of_le (by omega)
    have hf_top1 : Fits w (scratchAddr + m + (rest.length + rest.length) + 1) :=
      hstk_arena.of_le (by omega)
    have hf_rsub : Fits w rest.length := hstk_arena.of_le (by omega)
    have hf_rdbl : Fits w (rest.length + rest.length) := hstk_arena.of_le (by omega)
    have htop0 : x.mem (scratchAddr + m + (rest.length + rest.length)) = A.val := by
      simpa [two_mul] using htop.1
    have htop1 : x.mem (scratchAddr + m + (rest.length + rest.length) + 1) = d := by
      simpa [two_mul] using htop.2
    have hload : ∃ x₁, ExecWithin (B := .standard) w (ram[
        rTmp ← rSp - rOne; rTmp ← rTmp + rTmp; rTmp ← rStkBase + rTmp;
        rNode ← *rTmp; rTmp ← rTmp + rOne; rDep ← *rTmp ]) x x₁ 6 ∧
        x₁.mem = x.mem ∧ x₁.regs rNode = A.val ∧ x₁.regs rDep = d ∧
        (∀ r : Fin 920, r ≠ rTmp → r ≠ rNode → r ≠ rDep → x₁.regs r = x.regs r) := by
      refine WP.exists_execWithin ?_
      wram_exec [hxsp, hxo, hxsb, hf_rsub, hf_rdbl, hf_top0, hf_top1, htop0, htop1]
      refine ⟨rfl, by wram_simp, by wram_simp, fun r h1 h2 h3 => ?_⟩
      simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3]
    obtain ⟨x₁, hex1, hx1m, hx1nd, hx1d, hx1pres⟩ := hload
    have hla_arena : Fits w (CDAWGIndex.laBase S sentinel baseAddr +
        LevelAncestor.span gr.leftTree) := by
      have hgr_eq : LevelAncestor.span gr.leftTree =
          LevelAncestor.span (cdawgSLP hno hpos).leftTree := rfl
      exact hidx_arena.of_le (by omega)
    unfold popCharCode
    rcases hvalid (A, d) (by simp) with ⟨hd0, hdep1⟩ | ⟨hd2, hdle⟩
    · -- Case `d = 0` (`1 ≤ depth A`)
      subst hd0
      have hcond0 : (Cond.eq rDep rZero).Holds x₁ := by
        simp [Cond.holds_eq, hx1d, hx1pres rZero (by decide) (by decide) (by decide), hxz]
      obtain ⟨x₂, hex2, hx2m, hx2t, hx2pres⟩ := callLA_spec hw A hdep1 hla_arena
        rLaBase rNode rOne rTmp2 (by decide) (by decide)
        ((hx1pres rLaBase (by decide) (by decide) (by decide)).trans hxla) hx1nd
        ((hx1pres rOne (by decide) (by decide) (by decide)).trans hxo)
        (by rw [hx1m]; exact hrep.la_rep)
      rw [hx1m] at hx2m
      set termNd := gr.leftTree.levelAncestor A 1
      have hf_ch : Fits w (CDAWGIndex.grCharBase S sentinel baseAddr + termNd.val) :=
        hidx_arena.of_le (by have := termNd.isLt; omega)
      have hf_dp : Fits w (CDAWGIndex.grDepthBase S sentinel baseAddr + A.val) :=
        hidx_arena.of_le (by have := A.isLt; omega)
      have hm12 : x₂.mem (baseAddr + 12) = CDAWGIndex.grCharBase S sentinel baseAddr := by
        rw [hx2m]; exact hrep.hdr12
      have hm14 : x₂.mem (baseAddr + 14) = CDAWGIndex.grDepthBase S sentinel baseAddr := by
        rw [hx2m]; exact hrep.hdr14
      have hmch : x₂.mem (CDAWGIndex.grCharBase S sentinel baseAddr + termNd.val) =
          gr.charOf termNd := by rw [hx2m]; exact hrep.grChar_rep termNd
      have hmdp : x₂.mem (CDAWGIndex.grDepthBase S sentinel baseAddr + A.val) =
          gr.leftTree.depth A := by rw [hx2m]; exact hrep.grDepth_rep A
      have hx2b : x₂.regs SearchReg.base = baseAddr :=
        (hx2pres _ (by decide) (by decide)).trans
          ((hx1pres _ (by decide) (by decide) (by decide)).trans hxb)
      have hx2nd : x₂.regs rNode = A.val :=
        (hx2pres _ (by decide) (by decide)).trans hx1nd
      have hld2 : ∃ x₃, ExecWithin (B := .standard) w (ram[
          rTmp ← #12; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
          rTmp ← rTmp + rTmp2; rChar ← *rTmp;
          rTmp ← #14; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
          rTmp ← rTmp + rNode; rTmp3 ← *rTmp ]) x₂ x₃ 10 ∧
          x₃.mem = x.mem ∧ x₃.regs rChar = gr.charOf termNd ∧
          x₃.regs rTmp3 = gr.leftTree.depth A ∧
          (∀ r : Fin 920, r ≠ rTmp → r ≠ rChar → r ≠ rTmp3 → x₃.regs r = x₂.regs r) := by
        refine WP.exists_execWithin ?_
        wram_exec [hx2b, hx2t, hx2nd, hf12, hf14, hf_b12, hf_b14, hf_ch, hf_dp,
          hm12, hm14, hmch, hmdp]
        refine ⟨hx2m, by wram_simp, by wram_simp, fun r h1 h2 h3 => ?_⟩
        simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3]
      obtain ⟨x₃, hex3, hx3m, hx3ch, hx3dp, hx3pres⟩ := hld2
      have hget3 : ∀ r : Fin 920, r.val < 32 → r ≠ rTmp → r ≠ rTmp2 → r ≠ rTmp3 →
          r ≠ rNode → r ≠ rDep → r ≠ rChar → x₃.regs r = x.regs r := fun r hr h1 h2 h3 h4 h5 h6 =>
        (hx3pres r h1 h6 h3).trans ((hx2pres r hr h2).trans (hx1pres r h1 h4 h5))
      have hx3sp : x₃.regs rSp = rest.length + 1 :=
        (hget3 rSp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hxsp
      have hx3o : x₃.regs rOne = 1 :=
        (hget3 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hxo
      have hx32 : x₃.regs rTwo = 2 :=
        (hget3 rTwo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hx2
      have hx3sb : x₃.regs rStkBase = scratchAddr + m :=
        (hget3 rStkBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hxsb
      by_cases hlt2 : gr.leftTree.depth A < 2
      · have hcond2 : (Cond.lt rTmp3 rTwo).Holds x₃ := by simp [Cond.holds_lt, hx3dp, hx32, hlt2]
        have hpop : ∃ y, ExecWithin (B := .standard) w (ram[ rSp ← rSp - rOne ]) x₃ y 1 ∧
            y.mem = x.mem ∧ y.regs rSp = rest.length ∧
            (∀ r : Fin 920, r ≠ rSp → y.regs r = x₃.regs r) := by
          refine WP.exists_execWithin ?_
          wram_exec [hx3sp, hx3o, hf_rsub]
          refine ⟨hx3m, by wram_simp, fun r hr => ?_⟩
          simp [Data.set_regs, Function.update_of_ne hr]
        obtain ⟨y, hex4, hym, hysp, hypres⟩ := hpop
        have hgety : ∀ r : Fin 920, r.val < 32 → r ≠ rTmp → r ≠ rTmp2 → r ≠ rTmp3 →
            r ≠ rNode → r ≠ rDep → r ≠ rChar → r ≠ rSp → y.regs r = x.regs r :=
          fun r hr h1 h2 h3 h4 h5 h6 h7 => (hypres r h7).trans (hget3 r hr h1 h2 h3 h4 h5 h6)
        refine ⟨y, rest, (hex1.seq (ExecWithin.branch_pos hcond0
            (hex2.seq (hex3.seq (ExecWithin.branch_pos hcond2 hex4))))).mono (by omega),
          fun a _ => congrFun hym a, by rw [hym]; exact hrep, hrest_val,
          by rw [hym]; exact hrest_rep, by simp; omega, ?_,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxb,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxp,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxm,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxs,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxz,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxo,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hx2,
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxsb,
          hysp,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxla⟩
        have hch_y : y.regs rChar = gr.charOf termNd := (hypres rChar (by decide)).trans hx3ch
        rw [hch_y]; simp only [stackEval, ↓reduceIte]
        rw [gr.eval_eq_head_append_evalFrom hdep1, gr.evalFrom_eq_nil_of_gt hlt2, List.append_nil]
        rfl
      · have hcond2 : ¬(Cond.lt rTmp3 rTwo).Holds x₃ := by simp [Cond.holds_lt, hx3dp, hx32, hlt2]
        have hge2 : 2 ≤ gr.leftTree.depth A := by omega
        have hov : ∃ y, ExecWithin (B := .standard) w (ram[
            rTmp ← rSp - rOne; rTmp ← rTmp + rTmp; rTmp ← rStkBase + rTmp;
            rTmp ← rTmp + rOne; *rTmp ← rTwo ]) x₃ y 5 ∧
            y.mem = Function.update x.mem (scratchAddr + m + (rest.length + rest.length) + 1) 2 ∧
            (∀ r : Fin 920, r ≠ rTmp → y.regs r = x₃.regs r) := by
          refine WP.exists_execWithin ?_
          wram_exec [hx3sp, hx3o, hx3sb, hx32, hf_rsub, hf_rdbl, hf_top0, hf_top1]
          refine ⟨by simp [Data.write, Data.set, hx3m], fun r hr => ?_⟩
          simp [Data.set_regs, Function.update_of_ne hr]
        obtain ⟨y, hex4, hym, hypres⟩ := hov
        have hgety : ∀ r : Fin 920, r.val < 32 → r ≠ rTmp → r ≠ rTmp2 → r ≠ rTmp3 →
            r ≠ rNode → r ≠ rDep → r ≠ rChar → y.regs r = x.regs r :=
          fun r hr h1 h2 h3 h4 h5 h6 => (hypres r h1).trans (hget3 r hr h1 h2 h3 h4 h5 h6)
        have hmem_out : ∀ a, a < scratchAddr + m ∨ scratchAddr + 5 * m + 16 ≤ a →
            y.mem a = x.mem a := fun a ha => by
          rw [hym]; exact Function.update_of_ne (by omega) _ _
        have hy_idx : idx.Rep baseAddr y.mem := hrep.congr fun a h1 h2 => hmem_out a (by omega)
        have hy_stk : StackRep (scratchAddr + m) ((A, 2) :: rest) y.mem := by
          refine stackRep_push hrest_rep (fun a h1 h2 => by
            rw [hym]; exact Function.update_of_ne (by omega) _ _) ?_ ?_
          · rw [hym, Function.update_of_ne (by omega)]; exact htop.1
          · rw [hym, show scratchAddr + m + 2 * rest.length + 1 =
              scratchAddr + m + (rest.length + rest.length) + 1 by omega, Function.update_self]
        have hy_val : StackValid gr ((A, 2) :: rest) := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hmr
          · exact Or.inr ⟨le_refl 2, hge2⟩
          · exact hrest_val p hmr
        refine ⟨y, (A, 2) :: rest, (hex1.seq (ExecWithin.branch_pos hcond0
            (hex2.seq (hex3.seq (ExecWithin.branch_neg hcond2 hex4))))).mono (by omega),
          hmem_out, hy_idx, hy_val, hy_stk, by simp, ?_,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hxb,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hxp,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hxm,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hxs,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hxz,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hxo,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hx2,
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide),
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hxsb,
          by simp [(hgety rSp (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxsp],
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hxla⟩
        have hch_y : y.regs rChar = gr.charOf termNd := (hypres rChar (by decide)).trans hx3ch
        rw [hch_y]; simp only [stackEval, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide]
        rw [gr.eval_eq_head_append_evalFrom hdep1]; rfl
    · -- Case `2 ≤ d ≤ depth A`
      have hcond0 : ¬(Cond.eq rDep rZero).Holds x₁ := by
        simp [Cond.holds_eq, hx1d, hx1pres rZero (by decide) (by decide) (by decide), hxz]; omega
      obtain ⟨x₂, hex2, hx2m, hx2anc, hx2pres⟩ := callLA_spec hw A hdle hla_arena
        rLaBase rNode rDep rTmp2 (by decide) (by decide)
        ((hx1pres rLaBase (by decide) (by decide) (by decide)).trans hxla) hx1nd hx1d
        (by rw [hx1m]; exact hrep.la_rep)
      rw [hx1m] at hx2m
      set anc := gr.leftTree.levelAncestor A d
      set B := gr.rightChild anc
      have hanc_dep : gr.leftTree.depth anc = d := gr.leftTree.depth_levelAncestor hdle
      have hB_ne : B ≠ gr.leftTree.root := gr.rightChild_ne_root anc (by omega)
      have hB_dep : 1 ≤ gr.leftTree.depth B := by
        have h0 : gr.leftTree.depth B ≠ 0 := fun h => hB_ne ((gr.leftTree.depth_eq_zero_iff _).mp h)
        omega
      have hf_rc : Fits w (CDAWGIndex.grRightBase S sentinel baseAddr + anc.val) :=
        hidx_arena.of_le (by have := anc.isLt; omega)
      have hf_dpA : Fits w (CDAWGIndex.grDepthBase S sentinel baseAddr + A.val) :=
        hidx_arena.of_le (by have := A.isLt; omega)
      have hm13 : x₂.mem (baseAddr + 13) = CDAWGIndex.grRightBase S sentinel baseAddr := by
        rw [hx2m]; exact hrep.hdr13
      have hm14 : x₂.mem (baseAddr + 14) = CDAWGIndex.grDepthBase S sentinel baseAddr := by
        rw [hx2m]; exact hrep.hdr14
      have hmrc : x₂.mem (CDAWGIndex.grRightBase S sentinel baseAddr + anc.val) = B.val := by
        rw [hx2m]; exact hrep.grRight_rep anc
      have hmdpA : x₂.mem (CDAWGIndex.grDepthBase S sentinel baseAddr + A.val) =
          gr.leftTree.depth A := by rw [hx2m]; exact hrep.grDepth_rep A
      have hx2b : x₂.regs SearchReg.base = baseAddr :=
        (hx2pres _ (by decide) (by decide)).trans
          ((hx1pres _ (by decide) (by decide) (by decide)).trans hxb)
      have hx2nd : x₂.regs rNode = A.val := (hx2pres _ (by decide) (by decide)).trans hx1nd
      have hld2 : ∃ x₃, ExecWithin (B := .standard) w (ram[
          rTmp ← #13; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
          rTmp ← rTmp + rTmp2; rTmp3 ← *rTmp;
          rTmp ← #14; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
          rTmp ← rTmp + rNode; rTmp2 ← *rTmp ]) x₂ x₃ 10 ∧
          x₃.mem = x.mem ∧ x₃.regs rTmp3 = B.val ∧ x₃.regs rTmp2 = gr.leftTree.depth A ∧
          (∀ r : Fin 920, r ≠ rTmp → r ≠ rTmp2 → r ≠ rTmp3 → x₃.regs r = x₂.regs r) := by
        refine WP.exists_execWithin ?_
        wram_exec [hx2b, hx2anc, hx2nd, hf13, hf14, hf_b13, hf_b14, hf_rc, hf_dpA,
          hm13, hm14, hmrc, hmdpA]
        refine ⟨hx2m, by wram_simp, by wram_simp, fun r h1 h2 h3 => ?_⟩
        simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3]
      obtain ⟨x₃, hex3, hx3m, hx3B, hx3dpA, hx3pres⟩ := hld2
      have hget3 : ∀ r : Fin 920, r.val < 32 → r ≠ rTmp → r ≠ rTmp2 → r ≠ rTmp3 →
          r ≠ rNode → r ≠ rDep → x₃.regs r = x.regs r := fun r hr h1 h2 h3 h4 h5 =>
        (hx3pres r h1 h2 h3).trans ((hx2pres r hr h2).trans (hx1pres r h1 h4 h5))
      have hx3d : x₃.regs rDep = d :=
        (hx3pres rDep (by decide) (by decide) (by decide)).trans
          ((hx2pres rDep (by decide) (by decide)).trans hx1d)
      have hx3sp : x₃.regs rSp = rest.length + 1 :=
        (hget3 rSp (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hxsp
      have hx3o : x₃.regs rOne = 1 :=
        (hget3 rOne (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hxo
      have hx3sb : x₃.regs rStkBase = scratchAddr + m :=
        (hget3 rStkBase (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hxsb
      -- Update top frame `(A, d)`: either `(A, d + 1) :: rest` if `d < depth A`, else `rest`
      have hupdA : ∃ x₄ stkMid, ExecWithin (B := .standard) w
          (.branch (.lt rDep rTmp2)
            (ram[
              rDep ← rDep + rOne;
              rTmp ← rSp - rOne; rTmp ← rTmp + rTmp; rTmp ← rStkBase + rTmp;
              rTmp ← rTmp + rOne; *rTmp ← rDep ])
            (ram[ rSp ← rSp - rOne ])) x₃ x₄ 8 ∧
          (∀ a, a < scratchAddr + m ∨ scratchAddr + 5 * m + 16 ≤ a → x₄.mem a = x.mem a) ∧
          StackValid gr stkMid ∧ StackRep (scratchAddr + m) stkMid x₄.mem ∧
          stkMid.length ≤ rest.length + 1 ∧
          stackEval gr stkMid = gr.evalFrom A (d + 1) ++ stackEval gr rest ∧
          x₄.regs rSp = stkMid.length ∧ x₄.regs rTmp3 = B.val ∧
          (∀ r : Fin 920, r ≠ rTmp → r ≠ rDep → r ≠ rSp → x₄.regs r = x₃.regs r) := by
        by_cases hltA : d < gr.leftTree.depth A
        · have hcondA : (Cond.lt rDep rTmp2).Holds x₃ := by simp [Cond.holds_lt, hx3d, hx3dpA, hltA]
          have hf_d1 : Fits w (d + 1) := hidx_arena.of_le (by
            have := gr.leftTree.depth_lt A; omega)
          have hstep : ∃ x₄, ExecWithin (B := .standard) w (ram[
              rDep ← rDep + rOne;
              rTmp ← rSp - rOne; rTmp ← rTmp + rTmp; rTmp ← rStkBase + rTmp;
              rTmp ← rTmp + rOne; *rTmp ← rDep ]) x₃ x₄ 6 ∧
              x₄.mem = Function.update x.mem (scratchAddr + m + (rest.length + rest.length) + 1)
                (d + 1) ∧
              (∀ r : Fin 920, r ≠ rTmp → r ≠ rDep → x₄.regs r = x₃.regs r) := by
            refine WP.exists_execWithin ?_
            wram_exec [hx3d, hx3o, hx3sp, hx3sb, hf_d1, hf_rsub, hf_rdbl, hf_top0, hf_top1]
            refine ⟨by simp [Data.write, Data.set, hx3m], fun r h1 h2 => ?_⟩
            simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]
          obtain ⟨x₄, hex4, hx4m, hx4pres⟩ := hstep
          refine ⟨x₄, (A, d + 1) :: rest, (ExecWithin.branch_pos hcondA hex4).mono (by omega),
            fun a ha => by rw [hx4m]; exact Function.update_of_ne (by omega) _ _,
            fun p hp => by
              rcases List.mem_cons.mp hp with rfl | hmr
              · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩
              · exact hrest_val p hmr,
            stackRep_push hrest_rep (fun a h1 h2 => by
              rw [hx4m]; exact Function.update_of_ne (by omega) _ _)
              (by rw [hx4m, Function.update_of_ne (by omega)]; exact htop.1)
              (by rw [hx4m, show scratchAddr + m + 2 * rest.length + 1 =
                scratchAddr + m + (rest.length + rest.length) + 1 by omega, Function.update_self]),
            by simp, by simp [stackEval],
            by simp [(hx4pres rSp (by decide) (by decide)).trans hx3sp],
            (hx4pres rTmp3 (by decide) (by decide)).trans hx3B,
            fun r h1 h2 _ => hx4pres r h1 h2⟩
        · have hcondA : ¬(Cond.lt rDep rTmp2).Holds x₃ := by
            simp [Cond.holds_lt, hx3d, hx3dpA, hltA]
          have hstep : ∃ x₄, ExecWithin (B := .standard) w (ram[ rSp ← rSp - rOne ]) x₃ x₄ 1 ∧
              x₄.mem = x.mem ∧ x₄.regs rSp = rest.length ∧
              (∀ r : Fin 920, r ≠ rSp → x₄.regs r = x₃.regs r) := by
            refine WP.exists_execWithin ?_
            wram_exec [hx3sp, hx3o, hf_rsub]
            refine ⟨hx3m, by wram_simp, fun r hr => ?_⟩
            simp [Data.set_regs, Function.update_of_ne hr]
          obtain ⟨x₄, hex4, hx4m, hx4sp, hx4pres⟩ := hstep
          have hef0 : gr.evalFrom A (d + 1) = [] := gr.evalFrom_eq_nil_of_gt (by omega)
          refine ⟨x₄, rest, (ExecWithin.branch_neg hcondA hex4).mono (by omega),
            fun a _ => congrFun hx4m a, hrest_val, by rw [hx4m]; exact hrest_rep, by omega,
            by rw [hef0, List.nil_append], hx4sp, (hx4pres rTmp3 (by decide)).trans hx3B,
            fun r _ _ h3 => hx4pres r h3⟩
      obtain ⟨x₄, stkMid, hex4, hx4out, hmid_val, hmid_rep, hmid_len, hmid_eval, hx4sp, hx4B,
        hx4pres⟩ := hupdA
      have hx4_idx : idx.Rep baseAddr x₄.mem := hrep.congr fun a h1 h2 => hx4out a (by omega)
      -- Copy `rNode ← rTmp3` (`B.val`)
      let x₅ := x₄.set rNode B.val
      have hex5 : ExecWithin (B := .standard) w (ram[ rNode ← rTmp3 ]) x₄ x₅ 1 := by
        simpa [x₅, hx4B] using ExecWithin.copy (B := .standard) (w := w)
          (d := rNode) (s := rTmp3) (x := x₄)
      have hget5 : ∀ r : Fin 920, r.val < 32 → r ≠ rTmp → r ≠ rTmp2 → r ≠ rTmp3 →
          r ≠ rNode → r ≠ rDep → r ≠ rSp → x₅.regs r = x.regs r :=
        fun r hr h1 h2 h3 h4 h5 h6 => by
          simp only [x₅, Data.set_regs, Function.update_of_ne h4]
          exact (hx4pres r h1 h5 h6).trans (hget3 r hr h1 h2 h3 h4 h5)
      obtain ⟨x₆, hex6, hx6m, hx6tB, hx6pres⟩ := callLA_spec hw B hB_dep hla_arena
        rLaBase rNode rOne rTmp2 (by decide) (by decide)
        ((hget5 rLaBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hxla)
        (by simp [x₅])
        ((hget5 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hxo)
        (by simpa [x₅] using hx4_idx.la_rep)
      have hx6m' : x₆.mem = x₄.mem := hx6m
      set termB := gr.leftTree.levelAncestor B 1
      have hf_chB : Fits w (CDAWGIndex.grCharBase S sentinel baseAddr + termB.val) :=
        hidx_arena.of_le (by have := termB.isLt; omega)
      have hf_dpB : Fits w (CDAWGIndex.grDepthBase S sentinel baseAddr + B.val) :=
        hidx_arena.of_le (by have := B.isLt; omega)
      have hm12' : x₆.mem (baseAddr + 12) = CDAWGIndex.grCharBase S sentinel baseAddr := by
        rw [hx6m']; exact hx4_idx.hdr12
      have hm14' : x₆.mem (baseAddr + 14) = CDAWGIndex.grDepthBase S sentinel baseAddr := by
        rw [hx6m']; exact hx4_idx.hdr14
      have hmchB : x₆.mem (CDAWGIndex.grCharBase S sentinel baseAddr + termB.val) =
          gr.charOf termB := by rw [hx6m']; exact hx4_idx.grChar_rep termB
      have hmdpB : x₆.mem (CDAWGIndex.grDepthBase S sentinel baseAddr + B.val) =
          gr.leftTree.depth B := by rw [hx6m']; exact hx4_idx.grDepth_rep B
      have hx6b : x₆.regs SearchReg.base = baseAddr :=
        (hx6pres _ (by decide) (by decide)).trans
          ((hget5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hxb)
      have hx6nd : x₆.regs rNode = B.val := by
        rw [hx6pres rNode (by decide) (by decide)]; simp [x₅]
      have hldB : ∃ x₇, ExecWithin (B := .standard) w (ram[
          rTmp ← #12; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
          rTmp ← rTmp + rTmp2; rChar ← *rTmp;
          rTmp ← #14; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
          rTmp ← rTmp + rNode; rTmp3 ← *rTmp ]) x₆ x₇ 10 ∧
          x₇.mem = x₄.mem ∧ x₇.regs rChar = gr.charOf termB ∧
          x₇.regs rTmp3 = gr.leftTree.depth B ∧
          (∀ r : Fin 920, r ≠ rTmp → r ≠ rChar → r ≠ rTmp3 → x₇.regs r = x₆.regs r) := by
        refine WP.exists_execWithin ?_
        wram_exec [hx6b, hx6tB, hx6nd, hf12, hf14, hf_b12, hf_b14, hf_chB, hf_dpB,
          hm12', hm14', hmchB, hmdpB]
        refine ⟨hx6m', by wram_simp, by wram_simp, fun r h1 h2 h3 => ?_⟩
        simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3]
      obtain ⟨x₇, hex7, hx7m, hx7ch, hx7dpB, hx7pres⟩ := hldB
      have hget7 : ∀ r : Fin 920, r.val < 32 → r ≠ rTmp → r ≠ rTmp2 → r ≠ rTmp3 →
          r ≠ rNode → r ≠ rDep → r ≠ rChar → r ≠ rSp → x₇.regs r = x.regs r :=
        fun r hr h1 h2 h3 h4 h5 h6 h7 =>
          (hx7pres r h1 h6 h3).trans ((hx6pres r hr h2).trans (hget5 r hr h1 h2 h3 h4 h5 h7))
      have hx7sp : x₇.regs rSp = stkMid.length := by
        rw [hx7pres rSp (by decide) (by decide) (by decide), hx6pres rSp (by decide) (by decide)]
        simp only [x₅, Data.set_regs, Function.update_of_ne (by decide : rSp ≠ rNode)]
        exact hx4sp
      have hx7nd : x₇.regs rNode = B.val :=
        (hx7pres rNode (by decide) (by decide) (by decide)).trans hx6nd
      have hx72 : x₇.regs rTwo = 2 :=
        (hget7 rTwo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hx2
      have hx7o : x₇.regs rOne = 1 :=
        (hget7 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hxo
      have hx7sb : x₇.regs rStkBase = scratchAddr + m :=
        (hget7 rStkBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hxsb
      by_cases hltB : gr.leftTree.depth B < 2
      · have hcondB : (Cond.lt rTmp3 rTwo).Holds x₇ := by simp [Cond.holds_lt, hx7dpB, hx72, hltB]
        have hnoop : ExecWithin (B := .standard) w (ram[ rZero ← rZero ]) x₇ x₇ 1 := by
          simpa [Data.set, Function.update_eq_self] using
            ExecWithin.copy (B := .standard) (w := w) (d := rZero) (s := rZero) (x := x₇)
        refine ⟨x₇, stkMid, (hex1.seq (ExecWithin.branch_neg hcond0
            (hex2.seq (hex3.seq (hex4.seq (hex5.seq (hex6.seq (hex7.seq
              (ExecWithin.branch_pos hcondB hnoop))))))))).mono (by omega),
          fun a ha => (congrFun hx7m a).trans (hx4out a ha),
          by rw [hx7m]; exact hx4_idx, hmid_val, by rw [hx7m]; exact hmid_rep,
          by simp; omega, ?_,
          (hget7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxb,
          (hget7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxp,
          (hget7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxm,
          (hget7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxs,
          (hget7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxz,
          hx7o, hx72,
          hget7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hget7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hget7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hget7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hget7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hget7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hget7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hx7sb, hx7sp,
          (hget7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxla⟩
        rw [hx7ch, hmid_eval]
        simp only [stackEval, show d ≠ 0 by omega, ↓reduceIte]
        rw [gr.evalFrom_step hd2 hdle, gr.eval_eq_head_append_evalFrom hB_dep,
          gr.evalFrom_eq_nil_of_gt hltB, List.append_nil]; rfl
      · have hcondB : ¬(Cond.lt rTmp3 rTwo).Holds x₇ := by
          simp [Cond.holds_lt, hx7dpB, hx72, hltB]
        have hf_dbl : Fits w (stkMid.length + stkMid.length) := hstk_arena.of_le (by omega)
        have hf_p0 : Fits w (scratchAddr + m + (stkMid.length + stkMid.length)) :=
          hstk_arena.of_le (by omega)
        have hf_p1 : Fits w (scratchAddr + m + (stkMid.length + stkMid.length) + 1) :=
          hstk_arena.of_le (by omega)
        have hf_sp1 : Fits w (stkMid.length + 1) := hstk_arena.of_le (by omega)
        have hpush : ∃ y, ExecWithin (B := .standard) w (ram[
            rTmp ← rSp + rSp; rTmp ← rStkBase + rTmp;
            *rTmp ← rNode;
            rTmp ← rTmp + rOne; *rTmp ← rTwo;
            rSp ← rSp + rOne ]) x₇ y 6 ∧
            y.mem = Function.update
              (Function.update x₄.mem (scratchAddr + m + (stkMid.length + stkMid.length)) B.val)
              (scratchAddr + m + (stkMid.length + stkMid.length) + 1) 2 ∧
            y.regs rSp = stkMid.length + 1 ∧
            (∀ r : Fin 920, r ≠ rTmp → r ≠ rSp → y.regs r = x₇.regs r) := by
          refine WP.exists_execWithin ?_
          wram_exec [hx7sp, hx7sb, hx7nd, hx7o, hx72, hf_dbl, hf_p0, hf_p1, hf_sp1]
          refine ⟨by simp [Data.write, Data.set, hx7m], by wram_simp, fun r h1 h2 => ?_⟩
          simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]
        obtain ⟨y, hex8, hym, hysp, hypres⟩ := hpush
        have hmem_out : ∀ a, a < scratchAddr + m ∨ scratchAddr + 5 * m + 16 ≤ a →
            y.mem a = x.mem a := fun a ha => by
          rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hx4out a ha
        have hy_idx : idx.Rep baseAddr y.mem := hrep.congr fun a h1 h2 => hmem_out a (by omega)
        have hy_stk : StackRep (scratchAddr + m) ((B, 2) :: stkMid) y.mem := by
          refine stackRep_push hmid_rep (fun a h1 h2 => by
            rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
            (by rw [hym, Function.update_of_ne (by omega),
              show scratchAddr + m + 2 * stkMid.length =
                scratchAddr + m + (stkMid.length + stkMid.length) by omega,
              Function.update_self])
            (by rw [hym, show scratchAddr + m + 2 * stkMid.length + 1 =
              scratchAddr + m + (stkMid.length + stkMid.length) + 1 by omega,
              Function.update_self])
        have hy_val : StackValid gr ((B, 2) :: stkMid) := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hmr
          · exact Or.inr ⟨le_refl 2, by dsimp only; omega⟩
          · exact hmid_val p hmr
        have hgety : ∀ r : Fin 920, r.val < 32 → r ≠ rTmp → r ≠ rTmp2 → r ≠ rTmp3 →
            r ≠ rNode → r ≠ rDep → r ≠ rChar → r ≠ rSp → y.regs r = x.regs r :=
          fun r hr h1 h2 h3 h4 h5 h6 h7 => (hypres r h1 h7).trans (hget7 r hr h1 h2 h3 h4 h5 h6 h7)
        refine ⟨y, (B, 2) :: stkMid, (hex1.seq (ExecWithin.branch_neg hcond0
            (hex2.seq (hex3.seq (hex4.seq (hex5.seq (hex6.seq (hex7.seq
              (ExecWithin.branch_neg hcondB hex8))))))))).mono (by omega),
          hmem_out, hy_idx, hy_val, hy_stk, by simp; omega, ?_,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxb,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxp,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxm,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxs,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxz,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxo,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hx2,
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide),
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxsb,
          by simpa using hysp,
          (hgety _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hxla⟩
        have hch_y : y.regs rChar = gr.charOf termB :=
          (hypres rChar (by decide) (by decide)).trans hx7ch
        rw [hch_y]; simp only [stackEval, show d ≠ 0 by omega, show (2 : ℕ) ≠ 0 by decide,
          ↓reduceIte, hmid_eval]
        rw [gr.evalFrom_step hd2 hdle, gr.eval_eq_head_append_evalFrom hB_dep, List.append_assoc]
        rfl

end Papers.arxiv_2606_31030.CDAWGGrammar
