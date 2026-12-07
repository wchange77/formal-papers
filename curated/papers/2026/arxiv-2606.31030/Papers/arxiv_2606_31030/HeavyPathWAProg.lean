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

public import Papers.arxiv_2606_31030.HeavyPathWA
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.WramOmega
import Mathlib.Data.Nat.Log

/-!
# Word-RAM Query Program for Heavy-Path Weighted Ancestors

This module defines `HeavyPathWA.queryCode w : Code .standard 1088` and proves `queryCode_spec`:
given any `HeavyPathWA.Structure` laid out at `base` for `(T, wt, toGlobal)`, querying `(u, t)`
returns `found = 1, ans = toGlobal a` (where `a` is the exact weighted ancestor of `u` for `t`)
or `found = 0` (when `t < wt T.root`), within
`13000000 + 160 * (Nat.log 2 (Nat.log 2 (wt u - t + 2) + 2) + 1)` standard word-RAM instructions,
preserving memory and all caller input registers.

## Main definitions

* `Papers.arxiv_2606_31030.HeavyPathWA.Reg`: caller-visible register interface.
* `Papers.arxiv_2606_31030.HeavyPathWA.queryCode`: 1088-register standard word-RAM query.

## Main results

* `Papers.arxiv_2606_31030.HeavyPathWA.queryCode_spec`: exact weighted-ancestor specification
  and `O(1 + log log (wt u - t + 2))` instruction bound.
-/

public section

namespace Papers.arxiv_2606_31030.HeavyPathWA

open Cslib.WordRAM Cslib.DataStructure.FusionTree Cslib.DataStructure.FusionTree.WordRAM
open Papers.arxiv_2606_31030.RootedTree
open Papers.arxiv_2606_31030.FKS
open Papers.arxiv_2606_31030.DistPred

/- Caller-visible register interface for `HeavyPathWA.queryCode w : Code .standard 1088`. -/
namespace Reg
/-- Input register: base address of `HeavyPathWA.Structure` (preserved). -/
abbrev base : Fin 1088 := 0
/-- Input register: local vertex index `u.val` (preserved). -/
abbrev node : Fin 1088 := 1
/-- Input register: threshold `t` (preserved). -/
abbrev target : Fin 1088 := 2
/-- Output register: `1` if a weighted ancestor exists, `0` otherwise. -/
abbrev found : Fin 1088 := 3
/-- Output register: translated global vertex id `toGlobal a` when `found = 1`. -/
abbrev ans : Fin 1088 := 4
end Reg

private abbrev rZero : Fin 1088 := 5
private abbrev rOne : Fin 1088 := 6
private abbrev rNodeWt : Fin 1088 := 7
private abbrev rNodeGlobal : Fin 1088 := 8
private abbrev rNodePathId : Fin 1088 := 9
private abbrev rNodeFinger : Fin 1088 := 10
private abbrev rPathTopWt : Fin 1088 := 11
private abbrev rPathDpPtr : Fin 1088 := 12
private abbrev rPathNodesPtr : Fin 1088 := 13
private abbrev rPathAncFtPtr : Fin 1088 := 14
private abbrev rPathAncFksPtr : Fin 1088 := 15
private abbrev rPathId : Fin 1088 := 16
private abbrev rFinger : Fin 1088 := 17
private abbrev rVal : Fin 1088 := 18
private abbrev rPtr : Fin 1088 := 19
private abbrev rFound : Fin 1088 := 20
private abbrev rExit : Fin 1088 := 21
private abbrev rTmp : Fin 1088 := 22
private abbrev rTmp2 : Fin 1088 := 23

private def embedDP : Fin 1056 → Fin 1088 := fun i => ⟨32 + i.val, by omega⟩
private def embedFT : Fin QueryProgram.registers → Fin 1088 := fun i =>
  ⟨32 + i.val, by dsimp [QueryProgram.registers]; omega⟩
private def embedFKS : Fin 24 → Fin 1088 := fun i => ⟨32 + i.val, by omega⟩

private theorem embedDP_inj : Function.Injective embedDP := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp [embedDP] at this; omega

private theorem embedFT_inj : Function.Injective embedFT := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp [embedFT] at this; omega

private theorem embedFKS_inj : Function.Injective embedFKS := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega

private def callDP (w : ℕ) (rBase rQ rFingerIn rFOut rIdxOut : Fin 1088) : Code .standard 1088 :=
  .seq (.op (.copy (embedDP DistPred.Reg.base) rBase)) <|
  .seq (.op (.copy (embedDP DistPred.Reg.query) rQ)) <|
  .seq (.op (.copy (embedDP DistPred.Reg.finger) rFingerIn)) <|
  .seq ((DistPred.queryCode w).rename embedDP) <|
  .seq (.op (.copy rFOut (embedDP DistPred.Reg.found))) <|
  .op (.copy rIdxOut (embedDP DistPred.Reg.index))

private def callFT (w : ℕ) (rPtr rQ rFOut rVOut : Fin 1088) : Code .standard 1088 :=
  .seq (.op (.copy (embedFT QueryProgram.pointer) rPtr)) <|
  .seq (.op (.copy (embedFT QueryProgram.query) rQ)) <|
  .seq ((QueryProgram.code w).rename embedFT) <|
  .seq (.op (.copy rFOut (embedFT QueryProgram.found))) <|
  .op (.copy rVOut (embedFT QueryProgram.value))

private def callFKS (rTbl rKey rFOut rV1Out rV2Out : Fin 1088) : Code .standard 1088 :=
  .seq (.op (.copy (embedFKS FKS.Reg.base) rTbl)) <|
  .seq (.op (.copy (embedFKS FKS.Reg.key) rKey)) <|
  .seq (FKS.lookupCode.rename embedFKS) <|
  .seq (.op (.copy rFOut (embedFKS FKS.Reg.found))) <|
  .seq (.op (.copy rV1Out (embedFKS FKS.Reg.val1))) <|
  .op (.copy rV2Out (embedFKS FKS.Reg.val2))

/-- Query a specific path `rPathId` with finger node `rExit`
(knowing `wt top ≤ target < wt exit`). -/
private def finishOnPathCode (w : ℕ) : Code .standard 1088 :=
  .seq (ram[
    rTmp ← rPathDpPtr + rPathId;
    rPtr ← *rTmp;
    rTmp ← rNodeFinger + rExit;
    rFinger ← *rTmp
  ]) <|
  .seq (callDP w rPtr Reg.target rFinger rFound rVal) <|
  ram[
    rTmp ← rPathNodesPtr + rPathId;
    rPtr ← *rTmp;
    rTmp ← rPtr + rVal;
    Reg.ans ← *rTmp;
    Reg.found ← rOne
  ]

private def crossPathCode (w : ℕ) : Code .standard 1088 :=
  .seq (ram[
    rTmp ← rPathAncFtPtr + rPathId;
    rPtr ← *rTmp
  ]) <|
  .seq (callFT w rPtr Reg.target rFound rVal) <|
  .branch (.eq rFound rZero)
    (ram[ Reg.found ← rZero ])
    (.seq (ram[
      rTmp ← rPathAncFksPtr + rPathId;
      rPtr ← *rTmp
    ]) <|
    .seq (callFKS rPtr rVal rFound rPathId rExit) <|
    .seq (ram[
      rTmp ← rNodeWt + rExit;
      rTmp ← *rTmp
    ]) <|
    .branch (.lt Reg.target rTmp)
      (finishOnPathCode w)
      (ram[
        rTmp ← rNodeGlobal + rExit;
        Reg.ans ← *rTmp;
        Reg.found ← rOne
      ]))

private def strictAboveCode (w : ℕ) : Code .standard 1088 :=
  .seq (ram[
    rTmp ← rNodePathId + Reg.node;
    rPathId ← *rTmp;
    rTmp ← rPathTopWt + rPathId;
    rTmp ← *rTmp
  ]) <|
  .branch (.lt Reg.target rTmp)
    (crossPathCode w)
    (.seq (ram[ rExit ← Reg.node ]) (finishOnPathCode w))

/-- Standard word-RAM query program for `HeavyPathWA.Structure`. -/
def queryCode (w : ℕ) : Code .standard 1088 :=
  .seq (ram[
    rZero ← #0;
    rOne ← #1;
    Reg.found ← rZero;
    Reg.ans ← rZero;
    rNodeWt ← *Reg.base;
    rTmp ← Reg.base + rOne;
    rNodeGlobal ← *rTmp;
    rTmp ← rTmp + rOne;
    rNodePathId ← *rTmp;
    rTmp ← rTmp + rOne;
    rNodeFinger ← *rTmp;
    rTmp ← rTmp + rOne;
    rPathTopWt ← *rTmp;
    rTmp ← rTmp + rOne;
    rPathDpPtr ← *rTmp;
    rTmp ← rTmp + rOne;
    rPathNodesPtr ← *rTmp;
    rTmp ← rTmp + rOne;
    rPathAncFtPtr ← *rTmp;
    rTmp ← rTmp + rOne;
    rPathAncFksPtr ← *rTmp;
    rTmp ← rNodeWt + Reg.node;
    rTmp ← *rTmp
  ]) <|
  .branch (.lt Reg.target rTmp)
    (strictAboveCode w)
    (ram[
      rTmp ← rNodeGlobal + Reg.node;
      Reg.ans ← *rTmp;
      Reg.found ← rOne
    ])

/-! ## Callee specifications for `callDP`, `callFT`, `callFKS` -/

private theorem log_le_one_of_le {w n : ℕ} (hw : 2 ≤ w) (hn : n ≤ w) : Nat.log w n ≤ 1 := by
  by_cases h0 : n = 0
  · simp [h0]
  · have hlt : n < w ^ 2 := by nlinarith
    have := Nat.log_lt_of_lt_pow h0 hlt
    omega

private theorem callDP_spec {w dpBase t j₀ : ℕ} (hw : 4 ≤ w) {keys : List ℕ}
    (hsort : keys.Pairwise (· < ·)) (hfit : ∀ k ∈ keys, Fits w k)
    (D : DistPred.Structure w keys (by omega))
    (rBase rQ rFIn rFOut rIdxOut : Fin 1088)
    (hrQ : rQ.val < 32) (hrFIn : rFIn.val < 32) (hrFOut : rFOut.val < 32)
    (hdisj : rFOut ≠ rIdxOut)
    {x : Data 1088}
    (hxb : x.regs rBase = dpBase) (hxq : x.regs rQ = t) (hxf : x.regs rFIn = j₀)
    (hj₀ : j₀ < keys.length) (htle : t ≤ keys[j₀])
    (harena : Fits w (dpBase + D.span)) (hrep : D.Rep dpBase x.mem) :
    ∃ y, ExecWithin w (callDP w rBase rQ rFIn rFOut rIdxOut) x y
        (6500005 + 160 * (Nat.log 2 (Nat.log 2 (keys[j₀] - t + 2) + 2) + 1)) ∧
      y.mem = x.mem ∧
      (∀ i : Fin 1088, i.val < 32 → i ≠ rFOut → i ≠ rIdxOut → y.regs i = x.regs i) ∧
      (match predIndex keys t with
       | some i => y.regs rFOut = 1 ∧ y.regs rIdxOut = i
       | none => y.regs rFOut = 0) := by
  let x1a := x.set (embedDP DistPred.Reg.base) dpBase
  let x1b := x1a.set (embedDP DistPred.Reg.query) t
  let x1 := x1b.set (embedDP DistPred.Reg.finger) j₀
  have h1a : ExecWithin (B := .standard) w
      (.op (.copy (embedDP DistPred.Reg.base) rBase)) x x1a 1 := by
    simpa [x1a, hxb] using ExecWithin.copy (B := .standard) (w := w)
      (d := embedDP DistPred.Reg.base) (s := rBase) (x := x)
  have h1b : ExecWithin (B := .standard) w
      (.op (.copy (embedDP DistPred.Reg.query) rQ)) x1a x1b 1 := by
    have hne : rQ ≠ embedDP DistPred.Reg.base := by
      intro h; have := congrArg Fin.val h; dsimp [embedDP] at this; omega
    simpa [x1b, x1a, Data.set_regs, Function.update_of_ne hne, hxq] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := embedDP DistPred.Reg.query) (s := rQ) (x := x1a)
  have h1c : ExecWithin (B := .standard) w
      (.op (.copy (embedDP DistPred.Reg.finger) rFIn)) x1b x1 1 := by
    have hne1 : rFIn ≠ embedDP DistPred.Reg.query := by
      intro h; have := congrArg Fin.val h; dsimp [embedDP] at this; omega
    have hne2 : rFIn ≠ embedDP DistPred.Reg.base := by
      intro h; have := congrArg Fin.val h; dsimp [embedDP] at this; omega
    simpa [x1, x1b, x1a, Data.set_regs, Function.update_of_ne hne1,
      Function.update_of_ne hne2, hxf] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := embedDP DistPred.Reg.finger) (s := rFIn) (x := x1b)
  have hcb : (x1.comap embedDP).regs DistPred.Reg.base = dpBase := by
    change x1.regs (embedDP DistPred.Reg.base) = dpBase
    have hne1 : embedDP DistPred.Reg.base ≠ embedDP DistPred.Reg.finger :=
      embedDP_inj.ne (by decide)
    have hne2 : embedDP DistPred.Reg.base ≠ embedDP DistPred.Reg.query :=
      embedDP_inj.ne (by decide)
    simp [x1, x1b, x1a, Data.set_regs, Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hcq : (x1.comap embedDP).regs DistPred.Reg.query = t := by
    change x1.regs (embedDP DistPred.Reg.query) = t
    have hne : embedDP DistPred.Reg.query ≠ embedDP DistPred.Reg.finger :=
      embedDP_inj.ne (by decide)
    simp [x1, x1b, Data.set_regs, Function.update_of_ne hne]
  have hcf : (x1.comap embedDP).regs DistPred.Reg.finger = j₀ := by
    change x1.regs (embedDP DistPred.Reg.finger) = j₀
    simp [x1, embedDP]
  obtain ⟨yc, hexc, hycm, _, _, _, hyres⟩ := DistPred.queryCode_spec hw hsort hfit D
    hcb hcq hcf hj₀ htle harena hrep
  obtain ⟨x2, hex2, hcomap, hframe⟩ := ExecWithin.rename_post_of_exec embedDP_inj hexc
  have hx2m : x2.mem = x.mem := (congrArg Data.mem hcomap).trans hycm
  have hx2f : x2.regs (embedDP DistPred.Reg.found) = yc.regs DistPred.Reg.found :=
    congrArg (fun d => d.regs DistPred.Reg.found) hcomap
  have hx2i : x2.regs (embedDP DistPred.Reg.index) = yc.regs DistPred.Reg.index :=
    congrArg (fun d => d.regs DistPred.Reg.index) hcomap
  let x3a := x2.set rFOut (yc.regs DistPred.Reg.found)
  let y := x3a.set rIdxOut (yc.regs DistPred.Reg.index)
  have h3a : ExecWithin (B := .standard) w
      (.op (.copy rFOut (embedDP DistPred.Reg.found))) x2 x3a 1 := by
    simpa [x3a, hx2f] using ExecWithin.copy (B := .standard) (w := w)
      (d := rFOut) (s := embedDP DistPred.Reg.found) (x := x2)
  have h3b : ExecWithin (B := .standard) w
      (.op (.copy rIdxOut (embedDP DistPred.Reg.index))) x3a y 1 := by
    have hne : embedDP DistPred.Reg.index ≠ rFOut := by
      intro h; have := congrArg Fin.val h; dsimp [embedDP] at this; omega
    simpa [y, x3a, Data.set_regs, Function.update_of_ne hne, hx2i] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := rIdxOut) (s := embedDP DistPred.Reg.index) (x := x3a)
  refine ⟨y, (h1a.seq (h1b.seq (h1c.seq (hex2.seq (h3a.seq h3b))))).mono (by omega),
    by simpa [y, x3a] using hx2m, ?_, ?_⟩
  · intro i hi h1 h2
    have hnot : ∀ j, embedDP j ≠ i := fun j h => by
      have := congrArg Fin.val h; dsimp [embedDP] at this; omega
    have h1x : x1.regs i = x.regs i := by
      simp [x1, x1b, x1a, Data.set_regs, Function.update_of_ne (Ne.symm (hnot DistPred.Reg.finger)),
        Function.update_of_ne (Ne.symm (hnot DistPred.Reg.query)),
        Function.update_of_ne (Ne.symm (hnot DistPred.Reg.base))]
    simp [y, x3a, Data.set_regs, Function.update_of_ne h2, Function.update_of_ne h1,
      hframe i hnot, h1x]
  · cases hp : predIndex keys t with
    | none =>
      rw [hp] at hyres
      simp [y, x3a, Data.set_regs, Function.update_of_ne hdisj, hyres]
    | some idx =>
      rw [hp] at hyres
      exact ⟨by simp [y, x3a, Data.set_regs, Function.update_of_ne hdisj, hyres.1],
        by simp [y, Data.set_regs, hyres.2]⟩

private theorem callFT_spec {w p q : ℕ} (hw : 4 ≤ w) {xs : List ℕ}
    (hlen : xs.length ≤ w) (hs : xs.Pairwise (· < ·)) (hk : ∀ k ∈ xs, Fits w k)
    (rPtr rQ rF rV : Fin 1088)
    (hrQ : rQ.val < 32) (hrF : rF.val < 32) (hdisj : rF ≠ rV)
    {x : Data 1088}
    (hxp : x.regs rPtr = p) (hxq : x.regs rQ = q)
    (hr : WordRAM.Rep (parameterWords w) (Tree.build (branching w) xs) p x.mem)
    (ha : ArenaFits w p (Tree.build (branching w) xs)) (hq : Fits w q) :
    ∃ y, ExecWithin w (callFT w rPtr rQ rF rV) x y 6200004 ∧
      y.mem = x.mem ∧
      (∀ i : Fin 1088, i.val < 32 → i ≠ rF → i ≠ rV → y.regs i = x.regs i) ∧
      ((y.regs rF = 0 ∧ ∀ k ∈ xs, q < k) ∨
       (y.regs rF = 1 ∧ y.regs rV ∈ xs ∧ y.regs rV ≤ q ∧ ∀ k ∈ xs, k ≤ q → k ≤ y.regs rV)) := by
  let x1a := x.set (embedFT QueryProgram.pointer) p
  let x1 := x1a.set (embedFT QueryProgram.query) q
  have h1a : ExecWithin (B := .standard) w
      (.op (.copy (embedFT QueryProgram.pointer) rPtr)) x x1a 1 := by
    simpa [x1a, hxp] using ExecWithin.copy (B := .standard) (w := w)
      (d := embedFT QueryProgram.pointer) (s := rPtr) (x := x)
  have h1b : ExecWithin (B := .standard) w
      (.op (.copy (embedFT QueryProgram.query) rQ)) x1a x1 1 := by
    have hne : rQ ≠ embedFT QueryProgram.pointer := by
      intro h; have := congrArg Fin.val h; dsimp [embedFT] at this; omega
    simpa [x1, x1a, Data.set_regs, Function.update_of_ne hne, hxq] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := embedFT QueryProgram.query) (s := rQ) (x := x1a)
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
  have h3a : ExecWithin (B := .standard) w
      (.op (.copy rF (embedFT QueryProgram.found))) x2 x3a 1 := by
    simpa [x3a, hx2f] using ExecWithin.copy (B := .standard) (w := w)
      (d := rF) (s := embedFT QueryProgram.found) (x := x2)
  have h3b : ExecWithin (B := .standard) w
      (.op (.copy rV (embedFT QueryProgram.value))) x3a y 1 := by
    have hne : embedFT QueryProgram.value ≠ rF := by
      intro h; have := congrArg Fin.val h; dsimp [embedFT] at this; omega
    simpa [y, x3a, Data.set_regs, Function.update_of_ne hne, hx2v] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := rV) (s := embedFT QueryProgram.value) (x := x3a)
  refine ⟨y, (h1a.seq (h1b.seq (hex2.seq (h3a.seq h3b)))).mono (by omega),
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

private theorem callFKS_spec {w tblAddr k : ℕ} (hw : 4 ≤ w) {entries : List Entry}
    (hnodup : (entries.map Entry.key).Nodup) (F : FKS.Table w entries)
    (rTbl rKey rF rV1 rV2 : Fin 1088)
    (hrK : rKey.val < 32) (hrF : rF.val < 32) (hrV1 : rV1.val < 32)
    (hdisj : rF ≠ rV1 ∧ rF ≠ rV2 ∧ rV1 ≠ rV2)
    {x : Data 1088}
    (hxt : x.regs rTbl = tblAddr) (hxk : x.regs rKey = k)
    (hk : Fits w k) (harena : Fits w (tblAddr + F.span)) (hrep : F.Rep tblAddr x.mem) :
    ∃ y, ExecWithin w (callFKS rTbl rKey rF rV1 rV2) x y 120 ∧
      y.mem = x.mem ∧
      (∀ i : Fin 1088, i.val < 32 → i ≠ rF → i ≠ rV1 → i ≠ rV2 → y.regs i = x.regs i) ∧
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
    change x1.regs (embedFKS FKS.Reg.key) = k
    simp [x1, embedFKS]
  obtain ⟨yc, hexc, hycm, _, _, hyres⟩ :=
    FKS.lookupCode_spec hw hnodup F hcb hck hk harena hrep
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
    | some pr =>
      rw [hl] at hyres
      exact ⟨by simp [y, x3b, x3a, Data.set_regs, Function.update_of_ne hdisj.2.1,
          Function.update_of_ne hdisj.1, hyres.1],
        by simp [y, x3b, x3a, Data.set_regs, Function.update_of_ne hdisj.2.2, hyres.2.1],
        by simp [y, Data.set_regs, hyres.2.2]⟩

/-! ## Verification of `finishOnPathCode` and `queryCode` -/

private theorem finishOnPathCode_spec {w m baseAddr t : ℕ} (hw : 4 ≤ w)
    {T : RootedTree m} {wt : Fin m → ℕ} {toGlobal : Fin m → ℕ}
    (hmono : T.WeaklyIncreasing wt) (hwt_fit : ∀ v : Fin m, Fits w (wt v))
    (S : Structure w T wt (by omega))
    (u v : Fin m) (harena : Fits w (baseAddr + S.span))
    (htop : wt (T.pathTop v) ≤ t) (hlt : t < wt v)
    {x : Data 1088}
    (hxb : x.regs Reg.base = baseAddr) (hxn : x.regs Reg.node = u.val)
    (hxt : x.regs Reg.target = t) (hxo : x.regs rOne = 1)
    (hxfg : x.regs rNodeFinger = S.nodeFingerBase baseAddr)
    (hxdp : x.regs rPathDpPtr = S.pathDpPtrBase baseAddr)
    (hxnd : x.regs rPathNodesPtr = S.pathNodesPtrBase baseAddr)
    (hxpid : x.regs rPathId = pathIdOf T v) (hxex : x.regs rExit = v.val)
    (hrep : S.Rep toGlobal baseAddr x.mem) :
    ∃ y a, ExecWithin w (finishOnPathCode w) x y
        (6500020 + 160 * (Nat.log 2 (Nat.log 2 (wt v - t + 2) + 2) + 1)) ∧
      y.mem = x.mem ∧
      y.regs Reg.base = baseAddr ∧ y.regs Reg.node = u.val ∧ y.regs Reg.target = t ∧
      y.regs Reg.found = 1 ∧ y.regs Reg.ans = toGlobal a ∧
      T.IsWeightedAncestor wt v t a := by
  set p : Fin (numPaths T) := ⟨pathIdOf T v, pathIdOf_lt T v⟩
  have hab := S.array_bounds baseAddr
  have hf_dp_ptr : Fits w (S.pathDpPtrBase baseAddr + pathIdOf T v) := by
    have := pathIdOf_lt T v; exact harena.of_le (by omega)
  have hf_fg : Fits w (S.nodeFingerBase baseAddr + v.val) := harena.of_le (by omega)
  have hm_dp : x.mem (S.pathDpPtrBase baseAddr + pathIdOf T v) = S.pathDpBase baseAddr p :=
    hrep.pathDpPtr_rep p
  have hm_fg : x.mem (S.nodeFingerBase baseAddr + v.val) = fingerOf T wt v :=
    hrep.nodeFinger_rep v
  have hprep : ∃ x₁, ExecWithin (B := .standard) w (ram[
      rTmp ← rPathDpPtr + rPathId; rPtr ← *rTmp;
      rTmp ← rNodeFinger + rExit; rFinger ← *rTmp ]) x x₁ 4 ∧
      x₁.mem = x.mem ∧ x₁.regs rPtr = S.pathDpBase baseAddr p ∧
      x₁.regs rFinger = fingerOf T wt v ∧ x₁.regs Reg.base = baseAddr ∧
      x₁.regs Reg.node = u.val ∧ x₁.regs Reg.target = t ∧ x₁.regs rOne = 1 ∧
      x₁.regs rPathNodesPtr = S.pathNodesPtrBase baseAddr ∧
      x₁.regs rPathId = pathIdOf T v := by
    refine WP.exists_execWithin ?_
    wram_exec [hxdp, hxpid, hf_dp_ptr, hm_dp, hxfg, hxex, hf_fg, hm_fg]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp [hxb], by wram_simp [hxn],
      by wram_simp [hxt], by wram_simp [hxo], by wram_simp [hxnd], by wram_simp [hxpid]⟩
  obtain ⟨x₁, hex1, hx1m, hx1ptr, hx1fg, hx1b, hx1n, hx1t, hx1o, hx1nd, hx1pid⟩ := hprep
  have hpf : ∀ k ∈ dedupPathWeights T wt p, Fits w k := fun k hk => by
    obtain ⟨w', rfl⟩ := mem_dedupPathWeights_exists T wt hk; exact hwt_fit w'
  have hdp_arena : Fits w (S.pathDpBase baseAddr p + (S.pathDP p).span) :=
    harena.of_le (S.pathDpBase_add_le baseAddr p)
  have hj₀ : fingerOf T wt v < (dedupPathWeights T wt p).length := fingerOf_lt T wt v
  have hwt_fg : (dedupPathWeights T wt p)[fingerOf T wt v]'hj₀ = wt v :=
    dedupPathWeights_fingerOf T wt v
  obtain ⟨x₂, hex2, hx2m, hx2pres, hx2res⟩ := callDP_spec hw
    (dedupPathWeights_pairwise_lt T wt hmono p) hpf (S.pathDP p)
    rPtr Reg.target rFinger rFound rVal (by decide) (by decide) (by decide) (by decide)
    hx1ptr hx1t hx1fg hj₀ (by omega) hdp_arena (by rw [hx1m]; exact hrep.pathDp_rep p)
  rw [hx1m] at hx2m
  cases hp : predIndex (dedupPathWeights T wt p) t with
  | none =>
    have hall := predIndex_eq_none_iff.mp hp
    exact absurd (hall _ (pathTop_wt_mem_dedupPathWeights T wt v)) (by omega)
  | some idx =>
    rw [hp] at hx2res
    obtain ⟨hidx, hwa⟩ := dedupPath_pred_isWeightedAncestor T wt hmono hlt hp
    change idx < (dedupPathNodes T wt p).length at hidx
    have hx2b : x₂.regs Reg.base = baseAddr := by
      rw [hx2pres _ (by decide) (by decide) (by decide), hx1b]
    have hx2n : x₂.regs Reg.node = u.val := by
      rw [hx2pres _ (by decide) (by decide) (by decide), hx1n]
    have hx2t : x₂.regs Reg.target = t := by
      rw [hx2pres _ (by decide) (by decide) (by decide), hx1t]
    have hx2o : x₂.regs rOne = 1 := by
      rw [hx2pres _ (by decide) (by decide) (by decide), hx1o]
    have hx2nd : x₂.regs rPathNodesPtr = S.pathNodesPtrBase baseAddr := by
      rw [hx2pres _ (by decide) (by decide) (by decide), hx1nd]
    have hx2pid : x₂.regs rPathId = pathIdOf T v := by
      rw [hx2pres _ (by decide) (by decide) (by decide), hx1pid]
    have hf_ndp : Fits w (S.pathNodesPtrBase baseAddr + pathIdOf T v) := by
      have := pathIdOf_lt T v; exact harena.of_le (by omega)
    have hm_ndp : x₂.mem (S.pathNodesPtrBase baseAddr + pathIdOf T v) =
        S.pathNodesBase baseAddr p := by
      rw [hx2m]; exact hrep.pathNodesPtr_rep p
    have hf_ndi : Fits w (S.pathNodesBase baseAddr p + idx) :=
      harena.of_le (by have := S.pathNodesBase_add_le baseAddr p; omega)
    have hm_ndi : x₂.mem (S.pathNodesBase baseAddr p + idx) =
        toGlobal ((dedupPathNodes T wt p)[idx]'hidx) := by
      rw [hx2m]; exact hrep.pathNodes_rep p ⟨idx, hidx⟩
    have hfin : ∃ y, ExecWithin (B := .standard) w (ram[
        rTmp ← rPathNodesPtr + rPathId; rPtr ← *rTmp;
        rTmp ← rPtr + rVal; Reg.ans ← *rTmp; Reg.found ← rOne ]) x₂ y 5 ∧
        y.mem = x.mem ∧ y.regs Reg.base = baseAddr ∧ y.regs Reg.node = u.val ∧
        y.regs Reg.target = t ∧ y.regs Reg.found = 1 ∧
        y.regs Reg.ans = toGlobal ((dedupPathNodes T wt p)[idx]'hidx) := by
      refine WP.exists_execWithin ?_
      wram_exec [hx2nd, hx2pid, hf_ndp, hm_ndp, hx2res.2, hf_ndi, hm_ndi, hx2o]
      exact ⟨hx2m, by wram_simp [hx2b], by wram_simp [hx2n], by wram_simp [hx2t],
        by wram_simp, by wram_simp⟩
    obtain ⟨y, hex3, hym, hyb, hyn, hyt, hyf, hya⟩ := hfin
    rw [hwt_fg] at hex2
    exact ⟨y, (dedupPathNodes T wt p)[idx]'hidx,
      (hex1.seq (hex2.seq hex3)).mono (by omega), hym, hyb, hyn, hyt, hyf, hya, hwa⟩

/-- **Heavy-path weighted ancestor query on the standard word RAM.**
Returns `found = 1, ans = toGlobal a` for the exact weighted ancestor `a` (or `found = 0` when
`t < wt T.root`), preserving memory and input registers, in
`13000000 + 160 * (Nat.log 2 (Nat.log 2 (wt u - t + 2) + 2) + 1)` standard instructions. -/
theorem queryCode_spec {w m baseAddr t : ℕ} (hw : 4 ≤ w)
    {T : RootedTree m} {wt : Fin m → ℕ} {toGlobal : Fin m → ℕ}
    (hmono : T.WeaklyIncreasing wt) (hwt_fit : ∀ v : Fin m, Fits w (wt v))
    (hlogw : Nat.log 2 m + 1 ≤ w)
    (S : Structure w T wt (by omega))
    (u : Fin m) (ht : Fits w t) (harena : Fits w (baseAddr + S.span))
    {x : Data 1088}
    (hxb : x.regs Reg.base = baseAddr) (hxn : x.regs Reg.node = u.val)
    (hxt : x.regs Reg.target = t)
    (hrep : S.Rep toGlobal baseAddr x.mem) :
    ∃ y, ExecWithin w (queryCode w) x y
        (13000000 + 160 * (Nat.log 2 (Nat.log 2 (wt u - t + 2) + 2) + 1)) ∧
      y.mem = x.mem ∧
      y.regs Reg.base = baseAddr ∧ y.regs Reg.node = u.val ∧ y.regs Reg.target = t ∧
      (match T.weightedAncestor wt u t with
       | some a => y.regs Reg.found = 1 ∧ y.regs Reg.ans = toGlobal a
       | none => y.regs Reg.found = 0) := by
  have hab := S.array_bounds baseAddr
  have h10 : 10 ≤ S.span := hab.1
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := harena.of_le (by omega)
  have hf_b1 : Fits w (baseAddr + 1) := harena.of_le (by omega)
  have hf_b2 : Fits w (baseAddr + 1 + 1) := harena.of_le (by omega)
  have hf_b3 : Fits w (baseAddr + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b4 : Fits w (baseAddr + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b5 : Fits w (baseAddr + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b6 : Fits w (baseAddr + 1 + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b7 : Fits w (baseAddr + 1 + 1 + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b8 : Fits w (baseAddr + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hm0 := hrep.hdr0
  have hm1 := hrep.hdr1
  have hm2 : x.mem (baseAddr + 1 + 1) = S.nodePathIdBase baseAddr := by
    simpa [Nat.add_assoc] using hrep.hdr2
  have hm3 : x.mem (baseAddr + 1 + 1 + 1) = S.nodeFingerBase baseAddr := by
    simpa [Nat.add_assoc] using hrep.hdr3
  have hm4 : x.mem (baseAddr + 1 + 1 + 1 + 1) = S.pathTopWtBase baseAddr := by
    simpa [Nat.add_assoc] using hrep.hdr4
  have hm5 : x.mem (baseAddr + 1 + 1 + 1 + 1 + 1) = S.pathDpPtrBase baseAddr := by
    simpa [Nat.add_assoc] using hrep.hdr5
  have hm6 : x.mem (baseAddr + 1 + 1 + 1 + 1 + 1 + 1) = S.pathNodesPtrBase baseAddr := by
    simpa [Nat.add_assoc] using hrep.hdr6
  have hm7 : x.mem (baseAddr + 1 + 1 + 1 + 1 + 1 + 1 + 1) = S.pathAncFtPtrBase baseAddr := by
    simpa [Nat.add_assoc] using hrep.hdr7
  have hm8 : x.mem (baseAddr + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = S.pathAncFksPtrBase baseAddr := by
    simpa [Nat.add_assoc] using hrep.hdr8
  have hf_wu : Fits w (S.nodeWtBase baseAddr + u.val) := harena.of_le (by omega)
  have hm_wu : x.mem (S.nodeWtBase baseAddr + u.val) = wt u := hrep.nodeWt_rep u
  have hinit : ∃ x₁, ExecWithin (B := .standard) w (ram[
      rZero ← #0; rOne ← #1; Reg.found ← rZero; Reg.ans ← rZero;
      rNodeWt ← *Reg.base;
      rTmp ← Reg.base + rOne; rNodeGlobal ← *rTmp;
      rTmp ← rTmp + rOne; rNodePathId ← *rTmp;
      rTmp ← rTmp + rOne; rNodeFinger ← *rTmp;
      rTmp ← rTmp + rOne; rPathTopWt ← *rTmp;
      rTmp ← rTmp + rOne; rPathDpPtr ← *rTmp;
      rTmp ← rTmp + rOne; rPathNodesPtr ← *rTmp;
      rTmp ← rTmp + rOne; rPathAncFtPtr ← *rTmp;
      rTmp ← rTmp + rOne; rPathAncFksPtr ← *rTmp;
      rTmp ← rNodeWt + Reg.node; rTmp ← *rTmp ]) x x₁ 23 ∧
      x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.node = u.val ∧
      x₁.regs Reg.target = t ∧ x₁.regs rZero = 0 ∧ x₁.regs rOne = 1 ∧
      x₁.regs rNodeWt = S.nodeWtBase baseAddr ∧ x₁.regs rNodeGlobal = S.nodeGlobalBase baseAddr ∧
      x₁.regs rNodePathId = S.nodePathIdBase baseAddr ∧
      x₁.regs rNodeFinger = S.nodeFingerBase baseAddr ∧
      x₁.regs rPathTopWt = S.pathTopWtBase baseAddr ∧
      x₁.regs rPathDpPtr = S.pathDpPtrBase baseAddr ∧
      x₁.regs rPathNodesPtr = S.pathNodesPtrBase baseAddr ∧
      x₁.regs rPathAncFtPtr = S.pathAncFtPtrBase baseAddr ∧
      x₁.regs rPathAncFksPtr = S.pathAncFksPtrBase baseAddr ∧
      x₁.regs rTmp = wt u := by
    refine WP.exists_execWithin ?_
    wram_exec [hxb, hxn, hxt, hf0, hf1, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8,
      hf_b1, hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_wu, hm_wu]
    exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨x₁, hex1, hx1m, hx1b, hx1n, hx1t, hx1z, hx1o, hx1nw, hx1ng, hx1np, hx1nf,
    hx1tw, hx1dp, hx1nd, hx1ft, hx1fks, hx1wu⟩ := hinit
  unfold queryCode
  by_cases hwu : t < wt u
  · have hcond1 : (Cond.lt Reg.target rTmp).Holds x₁ := by simp [Cond.holds_lt, hx1t, hx1wu, hwu]
    set p : Fin (numPaths T) := ⟨pathIdOf T u, pathIdOf_lt T u⟩
    have hf_pid : Fits w (S.nodePathIdBase baseAddr + u.val) := harena.of_le (by omega)
    have hm_pid : x₁.mem (S.nodePathIdBase baseAddr + u.val) = pathIdOf T u := by
      rw [hx1m]; exact hrep.nodePathId_rep u
    have hf_tw : Fits w (S.pathTopWtBase baseAddr + pathIdOf T u) := by
      have := pathIdOf_lt T u; exact harena.of_le (by omega)
    have hm_tw : x₁.mem (S.pathTopWtBase baseAddr + pathIdOf T u) = wt (T.pathTop u) := by
      rw [hx1m, ← pathTopOf_pathIdOf T u]; exact hrep.pathTopWt_rep p
    have hst1 : ∃ x₂, ExecWithin (B := .standard) w (ram[
        rTmp ← rNodePathId + Reg.node; rPathId ← *rTmp;
        rTmp ← rPathTopWt + rPathId; rTmp ← *rTmp ]) x₁ x₂ 4 ∧
        x₂.mem = x.mem ∧ x₂.regs Reg.base = baseAddr ∧ x₂.regs Reg.node = u.val ∧
        x₂.regs Reg.target = t ∧ x₂.regs rZero = 0 ∧ x₂.regs rOne = 1 ∧
        x₂.regs rNodeWt = S.nodeWtBase baseAddr ∧ x₂.regs rNodeGlobal = S.nodeGlobalBase baseAddr ∧
        x₂.regs rNodeFinger = S.nodeFingerBase baseAddr ∧
        x₂.regs rPathDpPtr = S.pathDpPtrBase baseAddr ∧
        x₂.regs rPathNodesPtr = S.pathNodesPtrBase baseAddr ∧
        x₂.regs rPathAncFtPtr = S.pathAncFtPtrBase baseAddr ∧
        x₂.regs rPathAncFksPtr = S.pathAncFksPtrBase baseAddr ∧
        x₂.regs rPathId = pathIdOf T u ∧ x₂.regs rTmp = wt (T.pathTop u) := by
      refine WP.exists_execWithin ?_
      wram_exec [hx1np, hx1n, hf_pid, hm_pid, hx1tw, hf_tw, hm_tw]
      exact ⟨hx1m, by wram_simp [hx1b], by wram_simp [hx1n], by wram_simp [hx1t],
        by wram_simp [hx1z], by wram_simp [hx1o], by wram_simp [hx1nw], by wram_simp [hx1ng],
        by wram_simp [hx1nf], by wram_simp [hx1dp], by wram_simp [hx1nd], by wram_simp [hx1ft],
        by wram_simp [hx1fks], by wram_simp, by wram_simp⟩
    obtain ⟨x₂, hex2, hx2m, hx2b, hx2n, hx2t, hx2z, hx2o, hx2nw, hx2ng, hx2nf,
      hx2dp, hx2nd, hx2ft, hx2fks, hx2pid, hx2tw⟩ := hst1
    by_cases htw : t < wt (T.pathTop u)
    · have hcond2 : (Cond.lt Reg.target rTmp).Holds x₂ := by
        simp [Cond.holds_lt, hx2t, hx2tw, htw]
      have hf_ftp : Fits w (S.pathAncFtPtrBase baseAddr + pathIdOf T u) := by
        have := pathIdOf_lt T u; exact harena.of_le (by omega)
      have hm_ftp : x₂.mem (S.pathAncFtPtrBase baseAddr + pathIdOf T u) =
          S.pathAncFtBase baseAddr p := by
        rw [hx2m]; exact hrep.pathAncFtPtr_rep p
      have hload_ft : ∃ x₃, ExecWithin (B := .standard) w (ram[
          rTmp ← rPathAncFtPtr + rPathId; rPtr ← *rTmp ]) x₂ x₃ 2 ∧
          x₃.mem = x.mem ∧ x₃.regs rPtr = S.pathAncFtBase baseAddr p ∧
          x₃.regs Reg.base = baseAddr ∧ x₃.regs Reg.node = u.val ∧ x₃.regs Reg.target = t ∧
          x₃.regs rZero = 0 ∧ x₃.regs rOne = 1 ∧
          x₃.regs rNodeWt = S.nodeWtBase baseAddr ∧
          x₃.regs rNodeGlobal = S.nodeGlobalBase baseAddr ∧
          x₃.regs rNodeFinger = S.nodeFingerBase baseAddr ∧
          x₃.regs rPathDpPtr = S.pathDpPtrBase baseAddr ∧
          x₃.regs rPathNodesPtr = S.pathNodesPtrBase baseAddr ∧
          x₃.regs rPathAncFksPtr = S.pathAncFksPtrBase baseAddr ∧
          x₃.regs rPathId = pathIdOf T u := by
        refine WP.exists_execWithin ?_
        wram_exec [hx2ft, hx2pid, hf_ftp, hm_ftp]
        exact ⟨hx2m, by wram_simp, by wram_simp [hx2b], by wram_simp [hx2n], by wram_simp [hx2t],
          by wram_simp [hx2z], by wram_simp [hx2o], by wram_simp [hx2nw], by wram_simp [hx2ng],
          by wram_simp [hx2nf], by wram_simp [hx2dp], by wram_simp [hx2nd], by wram_simp [hx2fks],
          by wram_simp [hx2pid]⟩
      obtain ⟨x₃, hex3, hx3m, hx3ptr, hx3b, hx3n, hx3t, hx3z, hx3o, hx3nw, hx3ng, hx3nf,
        hx3dp, hx3nd, hx3fks, hx3pid⟩ := hload_ft
      have haft_len : (strictAncTopWts T wt p).length ≤ w :=
        le_trans (strictAncTopWts_length_le T wt p) hlogw
      have haft_fit : ∀ k ∈ strictAncTopWts T wt p, Fits w k := fun k hk => by
        obtain ⟨v', rfl⟩ := mem_strictAncTopWts_exists T wt hk; exact hwt_fit v'
      have haft_arena : ArenaFits w (S.pathAncFtBase baseAddr p)
          (strictAncFusionTree w T wt p) :=
        harena.of_le (S.pathAncFtBase_add_le baseAddr p)
      obtain ⟨x₄, hex4, hx4m, hx4pres, hx4res⟩ := callFT_spec hw haft_len
        (strictAncTopWts_pairwise_lt T wt hmono p) haft_fit
        rPtr Reg.target rFound rVal (by decide) (by decide) (by decide) hx3ptr hx3t
        (by rw [hx3m]; exact hrep.pathAncFt_rep p) haft_arena ht
      rw [hx3m] at hx4m
      have hx4b : x₄.regs Reg.base = baseAddr := by
        rw [hx4pres _ (by decide) (by decide) (by decide), hx3b]
      have hx4n : x₄.regs Reg.node = u.val := by
        rw [hx4pres _ (by decide) (by decide) (by decide), hx3n]
      have hx4t : x₄.regs Reg.target = t := by
        rw [hx4pres _ (by decide) (by decide) (by decide), hx3t]
      have hx4z : x₄.regs rZero = 0 := by
        rw [hx4pres _ (by decide) (by decide) (by decide), hx3z]
      have hx4o : x₄.regs rOne = 1 := by
        rw [hx4pres _ (by decide) (by decide) (by decide), hx3o]
      have hx4nw : x₄.regs rNodeWt = S.nodeWtBase baseAddr := by
        rw [hx4pres _ (by decide) (by decide) (by decide), hx3nw]
      have hx4ng : x₄.regs rNodeGlobal = S.nodeGlobalBase baseAddr := by
        rw [hx4pres _ (by decide) (by decide) (by decide), hx3ng]
      have hx4nf : x₄.regs rNodeFinger = S.nodeFingerBase baseAddr := by
        rw [hx4pres _ (by decide) (by decide) (by decide), hx3nf]
      have hx4dp : x₄.regs rPathDpPtr = S.pathDpPtrBase baseAddr := by
        rw [hx4pres _ (by decide) (by decide) (by decide), hx3dp]
      have hx4nd : x₄.regs rPathNodesPtr = S.pathNodesPtrBase baseAddr := by
        rw [hx4pres _ (by decide) (by decide) (by decide), hx3nd]
      have hx4fks : x₄.regs rPathAncFksPtr = S.pathAncFksPtrBase baseAddr := by
        rw [hx4pres _ (by decide) (by decide) (by decide), hx3fks]
      have hx4pid : x₄.regs rPathId = pathIdOf T u := by
        rw [hx4pres _ (by decide) (by decide) (by decide), hx3pid]
      rcases hx4res with ⟨hf0', hnone⟩ | ⟨hf1', hw_mem, hw_le, hw_max⟩
      · have hcond3 : (Cond.eq rFound rZero).Holds x₄ := by simp [Cond.holds_eq, hf0', hx4z]
        have hlt_root : t < wt T.root := strictAnc_none_implies_lt_root T wt htw hnone
        have hcopy : ExecWithin (B := .standard) w (ram[ Reg.found ← rZero ])
            x₄ (x₄.set Reg.found 0) 1 := by
          simpa [hx4z] using ExecWithin.copy (B := .standard) (w := w)
            (d := Reg.found) (s := rZero) (x := x₄)
        have hcross : ExecWithin w (crossPathCode w) x₂ (x₄.set Reg.found 0)
            (2 + (6200004 + (1 + 1))) :=
          hex3.seq (hex4.seq (ExecWithin.branch_pos hcond3 hcopy))
        have habove : ExecWithin w (strictAboveCode w) x₁ (x₄.set Reg.found 0)
            (4 + ((2 + (6200004 + (1 + 1))) + 1)) :=
          hex2.seq (ExecWithin.branch_pos hcond2 hcross)
        refine ⟨x₄.set Reg.found 0, (hex1.seq (ExecWithin.branch_pos hcond1 habove)).mono
          (by omega), by simpa using hx4m, by wram_simp [hx4b], by wram_simp [hx4n],
          by wram_simp [hx4t], ?_⟩
        rw [(T.weightedAncestor_eq_none_iff hmono).mpr hlt_root]; simp
      · have hcond3 : ¬(Cond.eq rFound rZero).Holds x₄ := by simp [Cond.holds_eq, hf1', hx4z]
        obtain ⟨pr, _, hlu, hpr_top, hpr_wt, hpr_anc, hpr_iff⟩ :=
          strictAnc_pred_spec T wt hmono htw hw_mem hw_le hw_max
        have hf_fksp : Fits w (S.pathAncFksPtrBase baseAddr + pathIdOf T u) := by
          have := pathIdOf_lt T u; exact harena.of_le (by omega)
        have hm_fksp : x₄.mem (S.pathAncFksPtrBase baseAddr + pathIdOf T u) =
            S.pathAncFksBase baseAddr p := by
          rw [hx4m]; exact hrep.pathAncFksPtr_rep p
        have hload_fks : ∃ x₅, ExecWithin (B := .standard) w (ram[
            rTmp ← rPathAncFksPtr + rPathId; rPtr ← *rTmp ]) x₄ x₅ 2 ∧
            x₅.mem = x.mem ∧ x₅.regs rPtr = S.pathAncFksBase baseAddr p ∧
            x₅.regs rVal = x₄.regs rVal ∧
            x₅.regs Reg.base = baseAddr ∧ x₅.regs Reg.node = u.val ∧ x₅.regs Reg.target = t ∧
            x₅.regs rOne = 1 ∧ x₅.regs rNodeWt = S.nodeWtBase baseAddr ∧
            x₅.regs rNodeGlobal = S.nodeGlobalBase baseAddr ∧
            x₅.regs rNodeFinger = S.nodeFingerBase baseAddr ∧
            x₅.regs rPathDpPtr = S.pathDpPtrBase baseAddr ∧
            x₅.regs rPathNodesPtr = S.pathNodesPtrBase baseAddr := by
          refine WP.exists_execWithin ?_
          wram_exec [hx4fks, hx4pid, hf_fksp, hm_fksp]
          exact ⟨hx4m, by wram_simp, by wram_simp, by wram_simp [hx4b], by wram_simp [hx4n],
            by wram_simp [hx4t], by wram_simp [hx4o], by wram_simp [hx4nw], by wram_simp [hx4ng],
            by wram_simp [hx4nf], by wram_simp [hx4dp], by wram_simp [hx4nd]⟩
        obtain ⟨x₅, hex5, hx5m, hx5ptr, hx5val, hx5b, hx5n, hx5t, hx5o, hx5nw, hx5ng, hx5nf,
          hx5dp, hx5nd⟩ := hload_fks
        have hfks_arena : Fits w (S.pathAncFksBase baseAddr p + (S.ancFKS p).span) :=
          harena.of_le (S.pathAncFksBase_add_le baseAddr p)
        obtain ⟨x₆, hex6, hx6m, hx6pres, hx6res⟩ := callFKS_spec hw
          (strictAncEntries_nodup T wt hmono p) (S.ancFKS p)
          rPtr rVal rFound rPathId rExit (by decide) (by decide) (by decide)
          ⟨by decide, by decide, by decide⟩ hx5ptr hx5val (ht.of_le hw_le) hfks_arena
          (by rw [hx5m]; exact hrep.pathAncFks_rep p)
        rw [hx5m] at hx6m
        rw [hlu] at hx6res
        have hx6b : x₆.regs Reg.base = baseAddr := by
          rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5b]
        have hx6n : x₆.regs Reg.node = u.val := by
          rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5n]
        have hx6t : x₆.regs Reg.target = t := by
          rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5t]
        have hx6o : x₆.regs rOne = 1 := by
          rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5o]
        have hx6nw : x₆.regs rNodeWt = S.nodeWtBase baseAddr := by
          rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5nw]
        have hx6ng : x₆.regs rNodeGlobal = S.nodeGlobalBase baseAddr := by
          rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5ng]
        have hx6nf : x₆.regs rNodeFinger = S.nodeFingerBase baseAddr := by
          rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5nf]
        have hx6dp : x₆.regs rPathDpPtr = S.pathDpPtrBase baseAddr := by
          rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5dp]
        have hx6nd : x₆.regs rPathNodesPtr = S.pathNodesPtrBase baseAddr := by
          rw [hx6pres _ (by decide) (by decide) (by decide) (by decide), hx5nd]
        have hf_exw : Fits w (S.nodeWtBase baseAddr + pr.2.val) := harena.of_le (by omega)
        have hm_exw : x₆.mem (S.nodeWtBase baseAddr + pr.2.val) = wt pr.2 := by
          rw [hx6m]; exact hrep.nodeWt_rep pr.2
        have hload_ew : ∃ x₇, ExecWithin (B := .standard) w (ram[
            rTmp ← rNodeWt + rExit; rTmp ← *rTmp ]) x₆ x₇ 2 ∧
            x₇.mem = x.mem ∧ x₇.regs rTmp = wt pr.2 ∧
            x₇.regs Reg.base = baseAddr ∧ x₇.regs Reg.node = u.val ∧ x₇.regs Reg.target = t ∧
            x₇.regs rOne = 1 ∧ x₇.regs rNodeGlobal = S.nodeGlobalBase baseAddr ∧
            x₇.regs rNodeFinger = S.nodeFingerBase baseAddr ∧
            x₇.regs rPathDpPtr = S.pathDpPtrBase baseAddr ∧
            x₇.regs rPathNodesPtr = S.pathNodesPtrBase baseAddr ∧
            x₇.regs rPathId = pathIdOf T pr.2 ∧ x₇.regs rExit = pr.2.val := by
          have hpid_eq : pathIdOf T pr.1 = pathIdOf T pr.2 :=
            pathIdOf_eq_of_pathTop_eq T
              (by rw [hpr_top, T.pathTop_of_isPathTop (T.isPathTop_pathTop _)])
          refine WP.exists_execWithin ?_
          wram_exec [hx6nw, hx6res.2.2, hf_exw, hm_exw]
          exact ⟨hx6m, by wram_simp, by wram_simp [hx6b], by wram_simp [hx6n],
            by wram_simp [hx6t], by wram_simp [hx6o], by wram_simp [hx6ng],
            by wram_simp [hx6nf], by wram_simp [hx6dp], by wram_simp [hx6nd],
            by wram_simp [hx6res.2.1, hpid_eq], by wram_simp [hx6res.2.2]⟩
        obtain ⟨x₇, hex7, hx7m, hx7ew, hx7b, hx7n, hx7t, hx7o, hx7ng, hx7nf, hx7dp, hx7nd,
          hx7pid, hx7ex⟩ := hload_ew
        by_cases hew : t < wt pr.2
        · have hcond4 : (Cond.lt Reg.target rTmp).Holds x₇ := by
            simp [Cond.holds_lt, hx7t, hx7ew, hew]
          obtain ⟨y, a, hex8, hym, hyb, hyn, hyt, hyf, hya, hwa_pr⟩ := finishOnPathCode_spec hw
            hmono hwt_fit S u pr.2 harena (by rwa [← hpr_top]) hew hx7b hx7n hx7t hx7o hx7nf
            hx7dp hx7nd hx7pid hx7ex (by rw [hx7m]; exact hrep)
          have hwa_u : T.IsWeightedAncestor wt u t a := (hpr_iff a).mp hwa_pr
          have hlog_mono : Nat.log 2 (Nat.log 2 (wt pr.2 - t + 2) + 2) ≤
              Nat.log 2 (Nat.log 2 (wt u - t + 2) + 2) := by
            have hle_wt : wt pr.2 ≤ wt u := hmono.ancestor_le hpr_anc
            exact Nat.log_mono_right (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2)
          have hcross : ExecWithin w (crossPathCode w) x₂ y
              (2 + (6200004 + ((2 + (120 + (2 + ((6500020 + 160 *
                (Nat.log 2 (Nat.log 2 (wt pr.2 - t + 2) + 2) + 1)) + 1)))) + 2))) :=
            hex3.seq (hex4.seq (ExecWithin.branch_neg hcond3
              (hex5.seq (hex6.seq (hex7.seq (ExecWithin.branch_pos hcond4 hex8))))))
          have habove : ExecWithin w (strictAboveCode w) x₁ y
              (4 + ((2 + (6200004 + ((2 + (120 + (2 + ((6500020 + 160 *
                (Nat.log 2 (Nat.log 2 (wt pr.2 - t + 2) + 2) + 1)) + 1)))) + 2))) + 1)) :=
            hex2.seq (ExecWithin.branch_pos hcond2 hcross)
          refine ⟨y, (hex1.seq (ExecWithin.branch_pos hcond1 habove)).mono (by omega),
            hym.trans hx7m, hyb, hyn, hyt, ?_⟩
          rw [(T.weightedAncestor_eq_some_iff hmono).mpr hwa_u]; exact ⟨hyf, hya⟩
        · have hcond4 : ¬(Cond.lt Reg.target rTmp).Holds x₇ := by
            simp [Cond.holds_lt, hx7t, hx7ew]; omega
          have hf_exg : Fits w (S.nodeGlobalBase baseAddr + pr.2.val) := harena.of_le (by omega)
          have hm_exg : x₇.mem (S.nodeGlobalBase baseAddr + pr.2.val) = toGlobal pr.2 := by
            rw [hx7m]; exact hrep.nodeGlobal_rep pr.2
          have hfin : ∃ y, ExecWithin (B := .standard) w (ram[
              rTmp ← rNodeGlobal + rExit; Reg.ans ← *rTmp; Reg.found ← rOne ]) x₇ y 3 ∧
              y.mem = x.mem ∧ y.regs Reg.base = baseAddr ∧ y.regs Reg.node = u.val ∧
              y.regs Reg.target = t ∧ y.regs Reg.found = 1 ∧ y.regs Reg.ans = toGlobal pr.2 := by
            refine WP.exists_execWithin ?_
            wram_exec [hx7ng, hx7ex, hf_exg, hm_exg, hx7o]
            exact ⟨hx7m, by wram_simp [hx7b], by wram_simp [hx7n], by wram_simp [hx7t],
              by wram_simp, by wram_simp⟩
          obtain ⟨y, hex8, hym, hyb, hyn, hyt, hyf, hya⟩ := hfin
          have hwa_pr : T.IsWeightedAncestor wt pr.2 t pr.2 :=
            ⟨T.isAncestor_refl _, by omega, fun b hb _ => hb⟩
          have hwa_u : T.IsWeightedAncestor wt u t pr.2 := (hpr_iff pr.2).mp hwa_pr
          have hcross : ExecWithin w (crossPathCode w) x₂ y
              (2 + (6200004 + ((2 + (120 + (2 + (3 + 2)))) + 2))) :=
            hex3.seq (hex4.seq (ExecWithin.branch_neg hcond3
              (hex5.seq (hex6.seq (hex7.seq (ExecWithin.branch_neg hcond4 hex8))))))
          have habove : ExecWithin w (strictAboveCode w) x₁ y
              (4 + ((2 + (6200004 + ((2 + (120 + (2 + (3 + 2)))) + 2))) + 1)) :=
            hex2.seq (ExecWithin.branch_pos hcond2 hcross)
          refine ⟨y, (hex1.seq (ExecWithin.branch_pos hcond1 habove)).mono (by omega),
            hym, hyb, hyn, hyt, ?_⟩
          rw [(T.weightedAncestor_eq_some_iff hmono).mpr hwa_u]; exact ⟨hyf, hya⟩
    · have hcond2 : ¬(Cond.lt Reg.target rTmp).Holds x₂ := by
        simp [Cond.holds_lt, hx2t, hx2tw]; omega
      let x₃ := x₂.set rExit u.val
      have hex3 : ExecWithin (B := .standard) w (ram[ rExit ← Reg.node ]) x₂ x₃ 1 := by
        simpa [x₃, hx2n] using ExecWithin.copy (B := .standard) (w := w)
          (d := rExit) (s := Reg.node) (x := x₂)
      obtain ⟨y, a, hex4, hym, hyb, hyn, hyt, hyf, hya, hwa⟩ := finishOnPathCode_spec (x := x₃) hw
        hmono hwt_fit S u u harena (by omega) hwu
        (by wram_simp [x₃, hx2b]) (by wram_simp [x₃, hx2n]) (by wram_simp [x₃, hx2t])
        (by wram_simp [x₃, hx2o]) (by wram_simp [x₃, hx2nf]) (by wram_simp [x₃, hx2dp])
        (by wram_simp [x₃, hx2nd]) (by wram_simp [x₃, hx2pid]) (by simp [x₃])
        (by simpa [x₃, hx2m] using hrep)
      have habove : ExecWithin w (strictAboveCode w) x₁ y
          (4 + ((1 + (6500020 + 160 *
            (Nat.log 2 (Nat.log 2 (wt u - t + 2) + 2) + 1))) + 2)) :=
        hex2.seq (ExecWithin.branch_neg hcond2 (hex3.seq hex4))
      refine ⟨y, (hex1.seq (ExecWithin.branch_pos hcond1 habove)).mono (by omega),
        by simpa [x₃, hx2m] using hym, hyb, hyn, hyt, ?_⟩
      rw [(T.weightedAncestor_eq_some_iff hmono).mpr hwa]; exact ⟨hyf, hya⟩
  · have hcond1 : ¬(Cond.lt Reg.target rTmp).Holds x₁ := by
      simp [Cond.holds_lt, hx1t, hx1wu]; omega
    have hf_ug : Fits w (S.nodeGlobalBase baseAddr + u.val) := harena.of_le (by omega)
    have hm_ug : x₁.mem (S.nodeGlobalBase baseAddr + u.val) = toGlobal u := by
      rw [hx1m]; exact hrep.nodeGlobal_rep u
    have hfin : ∃ y, ExecWithin (B := .standard) w (ram[
        rTmp ← rNodeGlobal + Reg.node; Reg.ans ← *rTmp; Reg.found ← rOne ]) x₁ y 3 ∧
        y.mem = x.mem ∧ y.regs Reg.base = baseAddr ∧ y.regs Reg.node = u.val ∧
        y.regs Reg.target = t ∧ y.regs Reg.found = 1 ∧ y.regs Reg.ans = toGlobal u := by
      refine WP.exists_execWithin ?_
      wram_exec [hx1ng, hx1n, hf_ug, hm_ug, hx1o]
      exact ⟨hx1m, by wram_simp [hx1b], by wram_simp [hx1n], by wram_simp [hx1t],
        by wram_simp, by wram_simp⟩
    obtain ⟨y, hex2, hym, hyb, hyn, hyt, hyf, hya⟩ := hfin
    have hwa : T.IsWeightedAncestor wt u t u :=
      ⟨T.isAncestor_refl _, by omega, fun b hb _ => hb⟩
    refine ⟨y, (hex1.seq (ExecWithin.branch_neg hcond1 hex2)).mono (by omega),
      hym, hyb, hyn, hyt, ?_⟩
    rw [(T.weightedAncestor_eq_some_iff hmono).mpr hwa]; exact ⟨hyf, hya⟩

end Papers.arxiv_2606_31030.HeavyPathWA
