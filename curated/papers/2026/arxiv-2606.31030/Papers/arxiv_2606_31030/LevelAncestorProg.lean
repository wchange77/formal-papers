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

public import Papers.arxiv_2606_31030.LevelAncestor
public import CslibFrontier.DataStructure.FusionTree.WordRAM.MSBProgram
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.WramOmega
import Mathlib.Data.Nat.Log

/-!
# Constant-Time Word-RAM Query Program for Level Ancestor

This module defines `LevelAncestor.queryCode w : Code .standard 880` and proves
`LevelAncestor.queryCode_spec`: for any rooted tree `T : RootedTree N` stored in `≤ 46 * N + 20`
words via `LevelAncestor.Rep`, `queryCode w` answers `T.levelAncestor u d` for any `u : Fin N` and
`d ≤ T.depth u` in `≤ 200180` (`O(1)`) worst-case standard word-RAM instructions.

## Main definitions

* `Papers.arxiv_2606_31030.LevelAncestor.Reg`: calling convention (`base`, `node`, `depth`,
  `ans`).
* `Papers.arxiv_2606_31030.LevelAncestor.queryCode`: 880-register standard Word-RAM level
  ancestor query program.

## Main results

* `Papers.arxiv_2606_31030.LevelAncestor.queryCode_spec`: `O(1)`-time correctness of
  `LevelAncestor.queryCode`.
-/

public section

namespace Papers.arxiv_2606_31030.LevelAncestor

open Cslib.WordRAM Cslib.WordRAM.Multiword
open Cslib.DataStructure.FusionTree Cslib.DataStructure.FusionTree.WordRAM
open Papers.arxiv_2606_31030.WeightedAncestor

/-! ## Calling convention and register map (`Fin 880`) -/

/- Calling convention for `LevelAncestor.queryCode w` on `Fin 880`. -/
namespace Reg
/-- Input: base address of `LevelAncestor.Rep T`. -/
@[expose] def base : Fin 880 := ⟨0, by decide⟩
/-- Input: query vertex `u.val` (`u : Fin N`). -/
@[expose] def node : Fin 880 := ⟨1, by decide⟩
/-- Input: target depth `d` (`d ≤ T.depth u`). -/
@[expose] def depth : Fin 880 := ⟨2, by decide⟩
/-- Output: `(T.levelAncestor u d).val`. -/
@[expose] def ans : Fin 880 := ⟨3, by decide⟩
end Reg

private def rZero : Fin 880 := ⟨4, by decide⟩
private def rOne : Fin 880 := ⟨5, by decide⟩
private def rTwo : Fin 880 := ⟨6, by decide⟩
private def rThree : Fin 880 := ⟨7, by decide⟩
private def rMode : Fin 880 := ⟨8, by decide⟩
private def rL0 : Fin 880 := ⟨9, by decide⟩
private def rCallKind : Fin 880 := ⟨10, by decide⟩
private def rCallBase : Fin 880 := ⟨11, by decide⟩
private def rCallNode : Fin 880 := ⟨12, by decide⟩
private def rCallDepth : Fin 880 := ⟨13, by decide⟩
private def rTmp : Fin 880 := ⟨14, by decide⟩
private def rTmp2 : Fin 880 := ⟨15, by decide⟩
private def rTmp3 : Fin 880 := ⟨16, by decide⟩
private def rTmp4 : Fin 880 := ⟨17, by decide⟩
private def rTmp5 : Fin 880 := ⟨18, by decide⟩
private def rTmp6 : Fin 880 := ⟨19, by decide⟩
private def rTmp7 : Fin 880 := ⟨20, by decide⟩
private def rTmp8 : Fin 880 := ⟨21, by decide⟩
private def rKind : Fin 880 := ⟨22, by decide⟩
private def rT1 : Fin 880 := ⟨23, by decide⟩
private def rT2 : Fin 880 := ⟨24, by decide⟩
private def rN0 : Fin 880 := ⟨25, by decide⟩
private def rB1 : Fin 880 := ⟨26, by decide⟩
private def rN1 : Fin 880 := ⟨27, by decide⟩
private def rB2 : Fin 880 := ⟨28, by decide⟩
private def rN2 : Fin 880 := ⟨29, by decide⟩

private def embedMSB (j : Fin (Bank.capacity 44 + 4)) : Fin 880 :=
  ⟨32 + j.val, by have := j.isLt; dsimp [Bank.capacity] at this; omega⟩

private theorem embedMSB_inj : Function.Injective embedMSB := fun a b h => by
  have := congrArg Fin.val h; dsimp [embedMSB] at this; exact Fin.ext (by omega)

/-! ## Subroutines: `callMSB`, `tinyLACode`, `ladderJumpCode`, and `largeLADispatchCode` -/

private def callMSB (w : ℕ) (rIn rOut : Fin 880) : Code .standard 880 :=
  .seq (.op (.copy (embedMSB Bank.inputReg) rIn)) <|
  .seq ((MSB.Program.scalarCode w).rename embedMSB) <|
  .op (.copy rOut (embedMSB MSB.Program.output))

private def tinyWalkBody : Code .standard 880 :=
  ram[
    rTmp6 ← rTmp3 + rTmp5;
    rTmp5 ← *rTmp6;
    rTmp4 ← rTmp4 - rOne
  ]

private def tinyLACode : Code .standard 880 :=
  .seq (ram[
    rTmp ← *rCallBase;
    rTmp2 ← rCallBase + rOne; rTmp2 ← *rTmp2;
    rTmp3 ← rCallBase + rTwo; rTmp7 ← *rTmp3;
    rTmp3 ← rCallBase + rThree; rTmp3 ← *rTmp3;
    rTmp4 ← rTmp2 + rCallNode; rTmp4 ← *rTmp4;
    rTmp4 ← rTmp4 - rCallDepth
  ]) <|
  .branch (.eq rTmp rZero)
    (.seq (ram[ rTmp5 ← rCallNode ]) <|
     .seq (.loop (.lt rZero rTmp4) tinyWalkBody) <|
     ram[ rTmp6 ← rTmp7 + rTmp5; Reg.ans ← *rTmp6 ])
    (ram[
      rTmp5 ← #4; rTmp5 ← rCallBase + rTmp5; rTmp5 ← *rTmp5;
      rTmp6 ← rCallNode * rTmp5;
      rTmp6 ← rTmp6 + rTmp4;
      rTmp6 ← rTmp3 + rTmp6;
      rTmp5 ← *rTmp6;
      rTmp6 ← rTmp7 + rTmp5;
      Reg.ans ← *rTmp6
    ])

private def ladderJumpCode (w : ℕ) : Code .standard 880 :=
  .seq (ram[
    rTmp ← *rCallBase;
    rTmp2 ← rCallBase + rOne; rTmp2 ← *rTmp2;
    rTmp3 ← rTmp + rCallNode; rTmp3 ← *rTmp3
  ]) <|
  .branch (.eq rCallDepth rTmp3)
    (ram[ rTmp4 ← rTmp2 + rCallNode; Reg.ans ← *rTmp4 ])
    (.seq (ram[
      rTmp4 ← rCallBase + rTwo; rTmp4 ← *rTmp4;
      rTmp4 ← rTmp4 + rCallNode; rTmp4 ← *rTmp4;
      rTmp5 ← rTmp4 - rCallDepth
    ]) <|
     .seq (callMSB w rTmp5 rTmp6) <|
     ram[
       rTmp4 ← rCallBase + rThree; rTmp4 ← *rTmp4;
       rTmp4 ← rTmp4 + rCallNode; rTmp4 ← *rTmp4;
       rTmp4 ← rTmp4 + rTmp6; rTmp5 ← *rTmp4;
       rTmp4 ← #4; rTmp4 ← rCallBase + rTmp4; rTmp4 ← *rTmp4;
       rTmp4 ← rTmp4 + rTmp5; rTmp6 ← *rTmp4;
       rTmp4 ← #5; rTmp4 ← rCallBase + rTmp4; rTmp4 ← *rTmp4;
       rTmp4 ← rTmp4 + rTmp5; rTmp4 ← *rTmp4;
       rTmp7 ← rCallDepth - rTmp4;
       rTmp6 ← rTmp6 + rTmp7;
       Reg.ans ← *rTmp6
     ])

private def largeLADispatchCode : Code .standard 880 :=
  .seq (ram[
    rTmp ← rTwo; rTmp ← Reg.base + rTmp; rKind ← *rTmp;
    rTmp ← rThree; rTmp ← Reg.base + rTmp; rT1 ← *rTmp;
    rTmp ← #4; rTmp ← Reg.base + rTmp; rT2 ← *rTmp;
    rTmp ← #5; rTmp ← Reg.base + rTmp; rN0 ← *rTmp;
    rTmp ← #6; rTmp ← Reg.base + rTmp; rB1 ← *rTmp;
    rTmp ← #7; rTmp ← Reg.base + rTmp; rN1 ← *rTmp;
    rTmp ← #8; rTmp ← Reg.base + rTmp; rB2 ← *rTmp;
    rTmp ← #9; rTmp ← Reg.base + rTmp; rN2 ← *rTmp;
    rTmp ← rKind + Reg.node; rKind ← *rTmp
  ]) <|
  .branch (.eq rKind rOne)
    (ram[
      rCallKind ← rOne; rCallBase ← rL0;
      rTmp ← rN0 + Reg.node; rCallNode ← *rTmp;
      rCallDepth ← Reg.depth
    ])
    (.branch (.eq rKind rTwo)
      (.seq (ram[ rTmp ← rT1 + Reg.node; rTmp ← *rTmp ]) <|
       .branch (.lt Reg.depth rTmp)
        (ram[
          rCallKind ← rOne; rCallBase ← rL0;
          rTmp2 ← rN0 + Reg.node; rCallNode ← *rTmp2;
          rCallDepth ← Reg.depth
        ])
        (ram[
          rCallKind ← rOne;
          rTmp2 ← rB1 + Reg.node; rCallBase ← *rTmp2;
          rTmp2 ← rN1 + Reg.node; rCallNode ← *rTmp2;
          rCallDepth ← Reg.depth - rTmp
        ]))
      (.seq (ram[ rTmp ← rT2 + Reg.node; rTmp ← *rTmp ]) <|
       .branch (.lt Reg.depth rTmp)
        (.branch (.eq rKind rThree)
          (ram[
            rCallKind ← rOne; rCallBase ← rL0;
            rTmp2 ← rN0 + Reg.node; rCallNode ← *rTmp2;
            rCallDepth ← Reg.depth
          ])
          (.seq (ram[ rTmp2 ← rT1 + Reg.node; rTmp2 ← *rTmp2 ]) <|
           .branch (.lt Reg.depth rTmp2)
            (ram[
              rCallKind ← rOne; rCallBase ← rL0;
              rTmp3 ← rN0 + Reg.node; rCallNode ← *rTmp3;
              rCallDepth ← Reg.depth
            ])
            (ram[
              rCallKind ← rOne;
              rTmp3 ← rB1 + Reg.node; rCallBase ← *rTmp3;
              rTmp3 ← rN1 + Reg.node; rCallNode ← *rTmp3;
              rCallDepth ← Reg.depth - rTmp2
            ])))
        (ram[
          rCallKind ← rZero;
          rTmp2 ← rB2 + Reg.node; rCallBase ← *rTmp2;
          rTmp2 ← rN2 + Reg.node; rCallNode ← *rTmp2;
          rCallDepth ← Reg.depth - rTmp
        ])))

/-- **Constant-time Level Ancestor query program** on the standard word RAM (`Fin 880`).
Given `Reg.base` (base of `LevelAncestor.Rep T`), `Reg.node = u.val`, and `Reg.depth = d`
(`d ≤ T.depth u`), stores `(T.levelAncestor u d).val` in `Reg.ans` within `≤ 200180` steps. -/
def queryCode (w : ℕ) : Code .standard 880 :=
  .seq (ram[
    rZero ← #0; rOne ← #1; rTwo ← #2; rThree ← #3;
    Reg.ans ← rZero;
    rMode ← *Reg.base;
    rTmp ← Reg.base + rOne; rL0 ← *rTmp
  ]) <|
  .seq (.branch (.eq rMode rZero)
    (ram[ rCallKind ← rZero; rCallBase ← rL0; rCallNode ← Reg.node; rCallDepth ← Reg.depth ])
    largeLADispatchCode) <|
  .branch (.eq rCallKind rZero) tinyLACode (ladderJumpCode w)

/-! ## Subroutine specifications -/

private theorem callMSB_spec {w v : ℕ} (hw : 4 ≤ w) (rIn rOut : Fin 880)
    {x : Data 880} (hx : x.regs rIn = v) (hv : Fits w v) :
    ∃ y, ExecWithin w (callMSB w rIn rOut) x y 200002 ∧
      y.mem = x.mem ∧ y.regs rOut = v.log2 ∧
      ∀ r : Fin 880, r.val < 32 → r ≠ rOut → y.regs r = x.regs r := by
  let x1 := x.set (embedMSB Bank.inputReg) v
  have hex1 : ExecWithin (B := .standard) w
      (.op (.copy (embedMSB Bank.inputReg) rIn)) x x1 1 := by
    simpa [x1, hx] using ExecWithin.copy (B := .standard) (w := w)
      (d := embedMSB Bank.inputReg) (s := rIn) (x := x)
  have hcin : (x1.comap embedMSB).regs Bank.inputReg = v := by
    change x1.regs (embedMSB Bank.inputReg) = v
    simp [x1]
  obtain ⟨yc, hexc, hyout, hycm⟩ := MSB.Program.exec_scalarCode (w := w) (by omega)
    (x1.comap embedMSB) (by rwa [hcin])
  rw [hcin] at hyout
  obtain ⟨x2, hex2, hcomap, hframe⟩ := ExecWithin.rename_post_of_exec embedMSB_inj hexc
  have hx2m : x2.mem = x.mem := (congrArg Data.mem hcomap).trans hycm
  have hx2out : x2.regs (embedMSB MSB.Program.output) = v.log2 :=
    (congrArg (fun d => d.regs MSB.Program.output) hcomap).trans hyout
  let y := x2.set rOut v.log2
  have hex3 : ExecWithin (B := .standard) w
      (.op (.copy rOut (embedMSB MSB.Program.output))) x2 y 1 := by
    simpa [y, hx2out] using ExecWithin.copy (B := .standard) (w := w)
      (d := rOut) (s := embedMSB MSB.Program.output) (x := x2)
  refine ⟨y, (hex1.seq (hex2.seq hex3)).mono (by omega),
    by simpa [y] using hx2m, by simp [y, Data.set_regs], fun r hr hne => ?_⟩
  have hnot : ∀ j, embedMSB j ≠ r := fun j h => by
    have := congrArg Fin.val h; dsimp [embedMSB] at this; omega
  have h1x : x1.regs r = x.regs r := by
    simp [x1, Data.set_regs, Function.update_of_ne (Ne.symm (hnot Bank.inputReg))]
  simp [y, Data.set_regs, Function.update_of_ne hne, hframe r hnot, h1x]

private theorem tinyWalkLoop_spec {w k subBase : ℕ} {M : RootedTree k}
    (hfit_par : ∀ v : Fin k, Fits w (tinyLAParentBase k subBase + v.val))
    (hfit_st : ∀ s ≤ k, Fits w s) :
    ∀ steps, steps ≤ k → ∀ (v : Fin k) {x : Data 880},
      (∀ u : Fin k, x.mem (tinyLAParentBase k subBase + u.val) = (M.parent u).val) →
      x.regs rZero = 0 → x.regs rOne = 1 →
      x.regs rTmp3 = tinyLAParentBase k subBase →
      x.regs rTmp4 = steps → x.regs rTmp5 = v.val →
      ∃ y, ExecWithin w (.loop (.lt rZero rTmp4) tinyWalkBody) x y (5 * steps + 2) ∧
        y.mem = x.mem ∧
        y.regs Reg.base = x.regs Reg.base ∧ y.regs Reg.node = x.regs Reg.node ∧
        y.regs Reg.depth = x.regs Reg.depth ∧ y.regs rTmp7 = x.regs rTmp7 ∧
        y.regs rTmp5 = (M.ancestor steps v).val := by
  intro steps
  induction steps with
  | zero =>
    intro _ v x _ hxz _ _ hx4 hx5
    have hcond : ¬(Cond.lt rZero rTmp4).Holds x := by simp [Cond.holds_lt, hx4, hxz]
    exact ⟨x, (Exec.loop_exit hcond).within.mono (by omega), rfl, rfl, rfl, rfl, rfl,
      by rw [RootedTree.ancestor_zero]; exact hx5⟩
  | succ s ih =>
    intro hs_le v x hpar_mem hxz hxo hx3 hx4 hx5
    have hcond : (Cond.lt rZero rTmp4).Holds x := by simp [Cond.holds_lt, hx4, hxz]
    have hfp := hfit_par v
    have hpm := hpar_mem v
    have hf_s : Fits w s := hfit_st s (by omega)
    have hstep : ∃ x₁, ExecWithin (B := .standard) w tinyWalkBody x x₁ 3 ∧
        x₁.mem = x.mem ∧ x₁.regs Reg.base = x.regs Reg.base ∧
        x₁.regs Reg.node = x.regs Reg.node ∧ x₁.regs Reg.depth = x.regs Reg.depth ∧
        x₁.regs rZero = 0 ∧ x₁.regs rOne = 1 ∧
        x₁.regs rTmp3 = tinyLAParentBase k subBase ∧ x₁.regs rTmp7 = x.regs rTmp7 ∧
        x₁.regs rTmp4 = s ∧ x₁.regs rTmp5 = (M.parent v).val := by
      refine WP.exists_execWithin ?_; unfold tinyWalkBody
      wram_exec [hxz, hxo, hx3, hx4, hx5, hfp, hpm, hf_s]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hxz],
        by wram_simp [hxo], by wram_simp [hx3], by wram_simp, by wram_simp, by wram_simp⟩
    obtain ⟨x₁, hex1, hx1m, hx1b, hx1n, hx1d, hx1z, hx1o, hx13, hx17, hx14, hx15⟩ := hstep
    obtain ⟨y, hex2, hym, hyb, hyn, hyd, hy7, hy5⟩ := ih (by omega) (M.parent v)
      (fun u => by rw [hx1m]; exact hpar_mem u) hx1z hx1o hx13 hx14 hx15
    obtain ⟨m1, hm1, he1⟩ := hex1
    obtain ⟨m2, hm2, he2⟩ := hex2
    refine ⟨y, ⟨m1 + m2 + 2, by omega, Exec.loop_iter hcond he1 he2⟩,
      hym.trans hx1m, hyb.trans hx1b, hyn.trans hx1n, hyd.trans hx1d, hy7.trans hx17, ?_⟩
    rw [RootedTree.ancestor_succ]; exact hy5

private theorem tinyLACode_spec {w cap k uTableBase subBase d : ℕ} (hw : 4 ≤ w)
    (hk : k ≤ cap) {M : RootedTree k} {toGlobal : Fin k → ℕ}
    (u : Fin k) (hd : d ≤ M.depth u)
    (harena : Fits w (subBase + tinyLASpan cap k))
    (hut_arena : ¬ cap ≤ 10 → Fits w (uTableBase + universalLATableSize cap))
    {x : Data 880} {baseAddr uVal dVal : ℕ}
    (hxb : x.regs Reg.base = baseAddr) (hxn : x.regs Reg.node = uVal)
    (hxd : x.regs Reg.depth = dVal)
    (hxz : x.regs rZero = 0) (hxo : x.regs rOne = 1)
    (hx2 : x.regs rTwo = 2) (hx3 : x.regs rThree = 3)
    (hcb : x.regs rCallBase = subBase) (hcn : x.regs rCallNode = u.val)
    (hcd : x.regs rCallDepth = d)
    (hrep : TinyLARep cap M toGlobal uTableBase subBase x.mem)
    (hut : ¬ cap ≤ 10 → UniversalLARep cap uTableBase x.mem) :
    ∃ y, ExecWithin w tinyLACode x y 80 ∧
      y.mem = x.mem ∧
      y.regs Reg.base = baseAddr ∧ y.regs Reg.node = uVal ∧ y.regs Reg.depth = dVal ∧
      y.regs Reg.ans = toGlobal (M.levelAncestor u d) := by
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 u)
  have htab := tinyLA_array_bounds cap k subBase
  have h8 : 8 ≤ tinyLASpan cap k := htab.1
  have hf_b1 : Fits w (subBase + 1) := harena.of_le (by omega)
  have hf_b2 : Fits w (subBase + 2) := harena.of_le (by omega)
  have hf_b3 : Fits w (subBase + 3) := harena.of_le (by omega)
  have hf_du : Fits w (tinyLADepthBase subBase + u.val) := harena.of_le (by omega)
  have hm0 := hrep.hdr_mode
  have hm1 := hrep.hdr1
  have hm2 := hrep.hdr2
  have hm3 := hrep.hdr3
  have hmd := hrep.depth_rep u
  have hf_sub : Fits w (M.depth u - d) := harena.of_le (by have := M.depth_lt u; omega)
  have hpre : ∃ x₁, ExecWithin (B := .standard) w (ram[
      rTmp ← *rCallBase;
      rTmp2 ← rCallBase + rOne; rTmp2 ← *rTmp2;
      rTmp3 ← rCallBase + rTwo; rTmp7 ← *rTmp3;
      rTmp3 ← rCallBase + rThree; rTmp3 ← *rTmp3;
      rTmp4 ← rTmp2 + rCallNode; rTmp4 ← *rTmp4;
      rTmp4 ← rTmp4 - rCallDepth ]) x x₁ 11 ∧
      x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.node = uVal ∧
      x₁.regs Reg.depth = dVal ∧ x₁.regs rZero = 0 ∧ x₁.regs rOne = 1 ∧
      x₁.regs rCallBase = subBase ∧ x₁.regs rCallNode = u.val ∧
      x₁.regs rTmp = (if cap ≤ 10 then 0 else 1) ∧
      x₁.regs rTmp7 = tinyLAGlobalBase k subBase ∧
      x₁.regs rTmp3 = (if cap ≤ 10 then tinyLAParentBase k subBase
        else uTableBase + encodeTinyLA cap M * (cap + 1) ^ 2) ∧
      x₁.regs rTmp4 = M.depth u - d := by
    refine WP.exists_execWithin ?_
    wram_exec [hxb, hxn, hxd, hxz, hxo, hx2, hx3, hcb, hcn, hcd,
      hf_b1, hf_b2, hf_b3, hf_du, hf_sub, hm0, hm1, hm2, hm3, hmd]
    exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxd],
      by wram_simp [hxz], by wram_simp [hxo], by wram_simp [hcb], by wram_simp [hcn],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨x₁, hex1, hx1m, hx1b, hx1n, hx1d, hx1z, hx1o, hx1cb, hx1cn,
    hx1mode, hx1g, hx1p, hx1st⟩ := hpre
  unfold tinyLACode
  by_cases hc : cap ≤ 10
  · rw [ite_eq_left hc] at hx1mode hx1p
    have hcond : (Cond.eq rTmp rZero).Holds x₁ := by simp [Cond.holds_eq, hx1mode, hx1z]
    have hinit5 : ∃ x₂, ExecWithin (B := .standard) w (ram[ rTmp5 ← rCallNode ]) x₁ x₂ 1 ∧
        x₂.mem = x.mem ∧ x₂.regs Reg.base = baseAddr ∧ x₂.regs Reg.node = uVal ∧
        x₂.regs Reg.depth = dVal ∧ x₂.regs rZero = 0 ∧ x₂.regs rOne = 1 ∧
        x₂.regs rTmp3 = tinyLAParentBase k subBase ∧ x₂.regs rTmp7 = tinyLAGlobalBase k subBase ∧
        x₂.regs rTmp4 = M.depth u - d ∧ x₂.regs rTmp5 = u.val := by
      refine WP.exists_execWithin ?_
      wram_exec [hx1cn]
      exact ⟨hx1m, by wram_simp [hx1b], by wram_simp [hx1n], by wram_simp [hx1d],
        by wram_simp [hx1z], by wram_simp [hx1o], by wram_simp [hx1p], by wram_simp [hx1g],
        by wram_simp [hx1st], by wram_simp⟩
    obtain ⟨x₂, hex2, hx2m, hx2b, hx2n, hx2d, hx2z, hx2o, hx2p, hx2g, hx2st, hx25⟩ := hinit5
    have hfit_par : ∀ v : Fin k, Fits w (tinyLAParentBase k subBase + v.val) := fun v =>
      harena.of_le (by have := htab.2.2.2.2 hc; omega)
    have hfit_st : ∀ s ≤ k, Fits w s := fun s hs => harena.of_le (by omega)
    obtain ⟨x₃, hex3, hx3m, hx3b, hx3n, hx3d, hx3g, hx35⟩ :=
      tinyWalkLoop_spec hfit_par hfit_st (M.depth u - d) (by have := M.depth_lt u; omega) u
        (fun v => by rw [hx2m]; exact hrep.parent_rep hc v) hx2z hx2o hx2p hx2st hx25
    rw [hx2m] at hx3m; rw [hx2b] at hx3b; rw [hx2n] at hx3n; rw [hx2d] at hx3d; rw [hx2g] at hx3g
    set a := M.levelAncestor u d
    have ha_eq : M.ancestor (M.depth u - d) u = a := by
      have hanc := M.isAncestor_ancestor (M.depth u - d) u
      have hdep := M.depth_ancestor_of_le (k := M.depth u - d) (u := u) (Nat.sub_le _ _)
      have heq := M.isAncestor_eq_levelAncestor hanc
      rw [show M.depth (M.ancestor (M.depth u - d) u) = d by omega] at heq
      exact heq.symm
    rw [ha_eq] at hx35
    have hf_ga : Fits w (tinyLAGlobalBase k subBase + a.val) := harena.of_le (by omega)
    have hmg : x₃.mem (tinyLAGlobalBase k subBase + a.val) = toGlobal a := by
      rw [hx3m]; exact hrep.global_rep a
    have hfin : ∃ y, ExecWithin (B := .standard) w
        (ram[ rTmp6 ← rTmp7 + rTmp5; Reg.ans ← *rTmp6 ]) x₃ y 2 ∧
        y.mem = x.mem ∧ y.regs Reg.base = baseAddr ∧ y.regs Reg.node = uVal ∧
        y.regs Reg.depth = dVal ∧ y.regs Reg.ans = toGlobal a := by
      refine WP.exists_execWithin ?_
      wram_exec [hx3g, hx35, hf_ga, hmg]
      exact ⟨hx3m, by wram_simp [hx3b], by wram_simp [hx3n], by wram_simp [hx3d], by wram_simp⟩
    obtain ⟨y, hex4, hym, hyb, hyn, hyd, hya⟩ := hfin
    have hsteps_le : M.depth u - d ≤ 10 := by have := M.depth_lt u; omega
    exact ⟨y, (hex1.seq (ExecWithin.branch_pos hcond
      (hex2.seq (hex3.seq hex4)))).mono (by omega), hym, hyb, hyn, hyd, hya⟩
  · rw [ite_eq_right hc] at hx1mode hx1p
    have hcond : ¬(Cond.eq rTmp rZero).Holds x₁ := by simp [Cond.holds_eq, hx1mode, hx1z]
    have h4 : Fits w 4 := show 4 < 2 ^ w by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
    have hf_b4 : Fits w (subBase + 4) := harena.of_le (by omega)
    have hm4 : x₁.mem (subBase + 4) = cap + 1 := by
      rw [hx1m, hrep.hdr4, ite_eq_right hc]
    have hcode_lt : encodeTinyLA cap M < numLACodes cap := encodeTinyLA_lt hk M
    have hsteps_lt : M.depth u - d < cap + 1 := by have := M.depth_lt u; omega
    have hu_lt : u.val < cap + 1 := by omega
    have hidx_eq := universalLATableIdx_eq cap (encodeTinyLA cap M) u.val (M.depth u - d)
    have hidx_lt := universalLATableIdx_lt_size hcode_lt hu_lt hsteps_lt
    have hut_fit := hut_arena hc
    have hf_mul : Fits w (u.val * (cap + 1)) := hut_fit.of_le (by omega)
    have hf_add1 : Fits w (u.val * (cap + 1) + (M.depth u - d)) := hut_fit.of_le (by omega)
    have hf_addr : Fits w ((uTableBase + encodeTinyLA cap M * (cap + 1) ^ 2) +
        (u.val * (cap + 1) + (M.depth u - d))) := hut_fit.of_le (by omega)
    have htbl_val : x₁.mem ((uTableBase + encodeTinyLA cap M * (cap + 1) ^ 2) +
        (u.val * (cap + 1) + (M.depth u - d))) = (M.levelAncestor u d).val := by
      rw [hx1m]
      have haddr : (uTableBase + encodeTinyLA cap M * (cap + 1) ^ 2) +
          (u.val * (cap + 1) + (M.depth u - d)) =
          uTableBase + universalLATableIdx cap (encodeTinyLA cap M) u.val (M.depth u - d) := by
        omega
      rw [haddr, hut hc _ hidx_lt, universalLATableAt_idx hu_lt hsteps_lt,
        universalLATableEval_encodeTinyLA hk M]
      have hanc := M.isAncestor_ancestor (M.depth u - d) u
      have hdep := M.depth_ancestor_of_le (k := M.depth u - d) (u := u) (Nat.sub_le _ _)
      have heq := M.isAncestor_eq_levelAncestor hanc
      rw [show M.depth (M.ancestor (M.depth u - d) u) = d by omega] at heq
      exact congrArg Fin.val heq.symm
    set a := M.levelAncestor u d
    have hf_ga : Fits w (tinyLAGlobalBase k subBase + a.val) := harena.of_le (by omega)
    have hmg : x₁.mem (tinyLAGlobalBase k subBase + a.val) = toGlobal a := by
      rw [hx1m]; exact hrep.global_rep a
    have hmode1 : ∃ y, ExecWithin (B := .standard) w (ram[
        rTmp5 ← #4; rTmp5 ← rCallBase + rTmp5; rTmp5 ← *rTmp5;
        rTmp6 ← rCallNode * rTmp5;
        rTmp6 ← rTmp6 + rTmp4;
        rTmp6 ← rTmp3 + rTmp6;
        rTmp5 ← *rTmp6;
        rTmp6 ← rTmp7 + rTmp5;
        Reg.ans ← *rTmp6 ]) x₁ y 9 ∧
        y.mem = x.mem ∧ y.regs Reg.base = baseAddr ∧ y.regs Reg.node = uVal ∧
        y.regs Reg.depth = dVal ∧ y.regs Reg.ans = toGlobal a := by
      refine WP.exists_execWithin ?_
      wram_exec [hx1cb, hx1cn, hx1st, hx1p, hx1g, h4, hf_b4, hm4, hf_mul, hf_add1, hf_addr,
        htbl_val, hf_ga, hmg]
      exact ⟨hx1m, by wram_simp [hx1b], by wram_simp [hx1n], by wram_simp [hx1d], by wram_simp⟩
    obtain ⟨y, hex2, hym, hyb, hyn, hyd, hya⟩ := hmode1
    exact ⟨y, (hex1.seq (ExecWithin.branch_neg hcond hex2)).mono (by omega),
      hym, hyb, hyn, hyd, hya⟩

private theorem ladderJumpCode_spec {w m subBase d : ℕ} (hw : 4 ≤ w)
    {T : RootedTree m} {toGlobal : Fin m → ℕ}
    (u : Fin m) (hd : d ≤ T.depth u) (harena : Fits w (subBase + ljSpan T))
    {x : Data 880} {baseAddr uVal dVal : ℕ}
    (hxb : x.regs Reg.base = baseAddr) (hxn : x.regs Reg.node = uVal)
    (hxd : x.regs Reg.depth = dVal)
    (hxo : x.regs rOne = 1) (hx2 : x.regs rTwo = 2) (hx3 : x.regs rThree = 3)
    (hcb : x.regs rCallBase = subBase) (hcn : x.regs rCallNode = u.val)
    (hcd : x.regs rCallDepth = d)
    (hrep : LJRep T toGlobal subBase x.mem) :
    ∃ y, ExecWithin w (ladderJumpCode w) x y 200040 ∧
      y.mem = x.mem ∧
      y.regs Reg.base = baseAddr ∧ y.regs Reg.node = uVal ∧ y.regs Reg.depth = dVal ∧
      y.regs Reg.ans = toGlobal (T.levelAncestor u d) := by
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 u)
  have hljb := lj_array_bounds T subBase
  have hf_b1 : Fits w (subBase + 1) := harena.of_le (by omega)
  have hf_du : Fits w (ljDepthBase subBase + u.val) := harena.of_le (by omega)
  have hm0 := hrep.hdr0; have hm1 := hrep.hdr1; have hmd := hrep.depth_rep u
  have hpre : ∃ x₁, ExecWithin (B := .standard) w (ram[
      rTmp ← *rCallBase;
      rTmp2 ← rCallBase + rOne; rTmp2 ← *rTmp2;
      rTmp3 ← rTmp + rCallNode; rTmp3 ← *rTmp3 ]) x x₁ 5 ∧
      x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.node = uVal ∧
      x₁.regs Reg.depth = dVal ∧ x₁.regs rTwo = 2 ∧ x₁.regs rThree = 3 ∧
      x₁.regs rCallBase = subBase ∧ x₁.regs rCallNode = u.val ∧ x₁.regs rCallDepth = d ∧
      x₁.regs rTmp2 = ljGlobalBase m subBase ∧ x₁.regs rTmp3 = T.depth u := by
    refine WP.exists_execWithin ?_
    wram_exec [hxb, hxn, hxd, hxo, hx2, hx3, hcb, hcn, hcd, hf_b1, hf_du, hm0, hm1, hmd]
    exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxd],
      by wram_simp [hx2], by wram_simp [hx3], by wram_simp [hcb], by wram_simp [hcn],
      by wram_simp [hcd], by wram_simp, by wram_simp⟩
  obtain ⟨x₁, hex1, hx1m, hx1b, hx1n, hx1d, hx12, hx13, hx1cb, hx1cn, hx1cd, hx1g, hx1du⟩ := hpre
  unfold ladderJumpCode
  by_cases hdeq : d = T.depth u
  · have hcond : (Cond.eq rCallDepth rTmp3).Holds x₁ := by
      simp [Cond.holds_eq, hx1cd, hx1du, hdeq]
    have hf_gu : Fits w (ljGlobalBase m subBase + u.val) := harena.of_le (by omega)
    have hmg : x₁.mem (ljGlobalBase m subBase + u.val) = toGlobal u := by
      rw [hx1m]; exact hrep.global_rep u
    have heq_br : ∃ y, ExecWithin (B := .standard) w
        (ram[ rTmp4 ← rTmp2 + rCallNode; Reg.ans ← *rTmp4 ]) x₁ y 2 ∧
        y.mem = x.mem ∧ y.regs Reg.base = baseAddr ∧ y.regs Reg.node = uVal ∧
        y.regs Reg.depth = dVal ∧ y.regs Reg.ans = toGlobal u := by
      refine WP.exists_execWithin ?_
      wram_exec [hx1g, hx1cn, hf_gu, hmg]
      exact ⟨hx1m, by wram_simp [hx1b], by wram_simp [hx1n], by wram_simp [hx1d], by wram_simp⟩
    obtain ⟨y, hex2, hym, hyb, hyn, hyd, hya⟩ := heq_br
    refine ⟨y, (hex1.seq (ExecWithin.branch_pos hcond hex2)).mono (by omega),
      hym, hyb, hyn, hyd, ?_⟩
    rw [hdeq, T.levelAncestor_self]; exact hya
  · have hlt : d < T.depth u := by omega
    have hcond : ¬(Cond.eq rCallDepth rTmp3).Holds x₁ := by
      simp [Cond.holds_eq, hx1cd, hx1du, hdeq]
    have hcor := ladder_jump_correct T toGlobal hlt
    dsimp only at hcor
    set ℓ := longBot T u
    set k := T.depth ℓ - d
    set j := k.log2
    set wNode := T.ancestor (2 ^ j) ℓ
    set p : Fin (numLongPaths T) := ⟨longPathIdOf T wNode, longPathIdOf_lt T wNode⟩
    set top := longTopOf T p
    have hf_b2 : Fits w (subBase + 2) := harena.of_le (by omega)
    have hf_ld : Fits w (ljLeafDepthBase m subBase + u.val) := harena.of_le (by omega)
    have hm2 : x₁.mem (subBase + 2) = ljLeafDepthBase m subBase := by rw [hx1m]; exact hrep.hdr2
    have hmld : x₁.mem (ljLeafDepthBase m subBase + u.val) = T.depth ℓ := by
      rw [hx1m]; exact hrep.leafDepth_rep u
    have hk_fit : Fits w (T.depth ℓ - d) := harena.of_le (by have := T.depth_lt ℓ; omega)
    have hstep1 : ∃ x₂, ExecWithin (B := .standard) w (ram[
        rTmp4 ← rCallBase + rTwo; rTmp4 ← *rTmp4;
        rTmp4 ← rTmp4 + rCallNode; rTmp4 ← *rTmp4;
        rTmp5 ← rTmp4 - rCallDepth ]) x₁ x₂ 5 ∧
        x₂.mem = x.mem ∧ x₂.regs Reg.base = baseAddr ∧ x₂.regs Reg.node = uVal ∧
        x₂.regs Reg.depth = dVal ∧ x₂.regs rThree = 3 ∧
        x₂.regs rCallBase = subBase ∧ x₂.regs rCallNode = u.val ∧ x₂.regs rCallDepth = d ∧
        x₂.regs rTmp5 = k := by
      refine WP.exists_execWithin ?_
      wram_exec [hx1cb, hx12, hx1cn, hx1cd, hf_b2, hf_ld, hm2, hmld, hk_fit]
      exact ⟨hx1m, by wram_simp [hx1b], by wram_simp [hx1n], by wram_simp [hx1d],
        by wram_simp [hx13], by wram_simp [hx1cb], by wram_simp [hx1cn], by wram_simp [hx1cd],
        by wram_simp [k]⟩
    obtain ⟨x₂, hex2, hx2m, hx2b, hx2n, hx2d, hx23, hx2cb, hx2cn, hx2cd, hx2k⟩ := hstep1
    obtain ⟨x₃, hex3, hx3m, hx3j, hx3pres⟩ := callMSB_spec hw rTmp5 rTmp6 hx2k hk_fit
    change x₃.regs rTmp6 = j at hx3j
    rw [hx2m] at hx3m
    have hx3b : x₃.regs Reg.base = baseAddr :=
      (hx3pres Reg.base (by decide) (by decide)).trans hx2b
    have hx3n : x₃.regs Reg.node = uVal :=
      (hx3pres Reg.node (by decide) (by decide)).trans hx2n
    have hx3d : x₃.regs Reg.depth = dVal :=
      (hx3pres Reg.depth (by decide) (by decide)).trans hx2d
    have hx33 : x₃.regs rThree = 3 := (hx3pres rThree (by decide) (by decide)).trans hx23
    have hx3cb : x₃.regs rCallBase = subBase :=
      (hx3pres rCallBase (by decide) (by decide)).trans hx2cb
    have hx3cn : x₃.regs rCallNode = u.val :=
      (hx3pres rCallNode (by decide) (by decide)).trans hx2cn
    have hx3cd : x₃.regs rCallDepth = d :=
      (hx3pres rCallDepth (by decide) (by decide)).trans hx2cd
    have hf4 : Fits w 4 := show 4 < 2 ^ w by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
    have hf5 : Fits w 5 := show 5 < 2 ^ w by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
    have hf_b3 : Fits w (subBase + 3) := harena.of_le (by omega)
    have hf_b4 : Fits w (subBase + 4) := harena.of_le (by omega)
    have hf_b5 : Fits w (subBase + 5) := harena.of_le (by omega)
    have hf_jru : Fits w (ljJumpRowBase m subBase + u.val) := harena.of_le (by omega)
    have hli_lt := leafIdOf_lt T u
    have hf_jcell : Fits w (ljJumpRowAddr m subBase (leafIdOf T u) + j) :=
      harena.of_le (Nat.le_of_lt (ljJumpRowAddr_add_lt_span T subBase hli_lt hcor.2.1))
    have hf_lpw : Fits w (ljLadPtrBase m subBase + wNode.val) := harena.of_le (by omega)
    have hf_lmw : Fits w (ljLadMinBase m subBase + wNode.val) := harena.of_le (by omega)
    have htop_eq : top = longTop T wNode := longTopOf_longPathIdOf T wNode
    have hf_dsub : Fits w (d - ladMinDepth T (longTop T wNode)) :=
      harena.of_le (by have := T.depth_lt u; omega)
    have hf_ladcell : Fits w (ljLadBase T subBase p + (d - ladMinDepth T (longTop T wNode))) := by
      have hlt_len : d - ladMinDepth T (longTop T wNode) < ladLen T (longTopOf T p) := by
        rw [← htop_eq]; exact hcor.2.2.2.1
      exact harena.of_le (Nat.le_of_lt (ljLadBase_add_lt_span T subBase p hlt_len))
    have hm3 : x₃.mem (subBase + 3) = ljJumpRowBase m subBase := by rw [hx3m]; exact hrep.hdr3
    have hm4 : x₃.mem (subBase + 4) = ljLadPtrBase m subBase := by rw [hx3m]; exact hrep.hdr4
    have hm5 : x₃.mem (subBase + 5) = ljLadMinBase m subBase := by rw [hx3m]; exact hrep.hdr5
    have hmjru : x₃.mem (ljJumpRowBase m subBase + u.val) =
        ljJumpRowAddr m subBase (leafIdOf T u) := by rw [hx3m]; exact hrep.jumpRow_rep u
    have hmjcell : x₃.mem (ljJumpRowAddr m subBase (leafIdOf T u) + j) = wNode.val := by
      rw [hx3m]
      have h1 := hrep.jump_rep ⟨leafIdOf T u, hli_lt⟩ ⟨j, hcor.2.1⟩
      simpa [leafOf_leafIdOf T u] using h1
    have hmlpw : x₃.mem (ljLadPtrBase m subBase + wNode.val) = ljLadBase T subBase p := by
      rw [hx3m]; exact hrep.ladPtr_rep wNode
    have hmlmw : x₃.mem (ljLadMinBase m subBase + wNode.val) = ladMinDepth T (longTop T wNode) := by
      rw [hx3m]; exact hrep.ladMin_rep wNode
    have hmlad : x₃.mem (ljLadBase T subBase p + (d - ladMinDepth T (longTop T wNode))) =
        toGlobal (T.levelAncestor u d) := by
      rw [hx3m, ← htop_eq]
      have h1 := hrep.lad_rep p ⟨d - ladMinDepth T top, hcor.2.2.2.1⟩
      exact h1.trans (hcor.2.2.2.2 hcor.2.2.2.1)
    have hstep3 : ∃ y, ExecWithin (B := .standard) w (ram[
        rTmp4 ← rCallBase + rThree; rTmp4 ← *rTmp4;
        rTmp4 ← rTmp4 + rCallNode; rTmp4 ← *rTmp4;
        rTmp4 ← rTmp4 + rTmp6; rTmp5 ← *rTmp4;
        rTmp4 ← #4; rTmp4 ← rCallBase + rTmp4; rTmp4 ← *rTmp4;
        rTmp4 ← rTmp4 + rTmp5; rTmp6 ← *rTmp4;
        rTmp4 ← #5; rTmp4 ← rCallBase + rTmp4; rTmp4 ← *rTmp4;
        rTmp4 ← rTmp4 + rTmp5; rTmp4 ← *rTmp4;
        rTmp7 ← rCallDepth - rTmp4;
        rTmp6 ← rTmp6 + rTmp7;
        Reg.ans ← *rTmp6 ]) x₃ y 19 ∧
        y.mem = x.mem ∧ y.regs Reg.base = baseAddr ∧ y.regs Reg.node = uVal ∧
        y.regs Reg.depth = dVal ∧ y.regs Reg.ans = toGlobal (T.levelAncestor u d) := by
      refine WP.exists_execWithin ?_
      wram_exec [hx3cb, hx33, hx3cn, hx3j, hx3cd, hf4, hf5, hf_b3, hf_b4, hf_b5, hf_jru,
        hf_jcell, hf_lpw, hf_lmw, hf_dsub, hf_ladcell, hm3, hm4, hm5, hmjru, hmjcell, hmlpw, hmlmw,
        hmlad]
      exact ⟨hx3m, by wram_simp [hx3b], by wram_simp [hx3n], by wram_simp [hx3d], by wram_simp⟩
    obtain ⟨y, hex4, hym, hyb, hyn, hyd, hya⟩ := hstep3
    exact ⟨y, (hex1.seq (ExecWithin.branch_neg hcond (hex2.seq (hex3.seq hex4)))).mono (by omega),
      hym, hyb, hyn, hyd, hya⟩

/-! ## Mathematical level-ancestor transfer helper for Level 1 -/

private theorem l1_la_correct {N : ℕ} (T : RootedTree N) (hn : 10 < N) {v : Fin N}
    (hv1 : T.isMacro (thresh1 N) v = false) (hv2 : T.isMacro (thresh2 N) v = true)
    {d : ℕ} (hge : T.depth (T.microRoot (thresh1 N) v) ≤ d) (hle : d ≤ T.depth v) :
    let i : Fin (l1Roots T).length := ⟨l1TreeIdxOf T v, l1TreeIdxOf_lt hn hv1 hv2⟩
    let r₁ := l1Root T i
    let hanc : T.IsAncestor r₁ v := by
      dsimp only [r₁]; rw [l1Root_l1TreeIdxOf hn hv1 hv2]
      exact (T.microRoot_spec (thresh1_lt hn) hv1).1
    let v_sub : Fin (T.subtreeList r₁).length := ⟨T.subIdx r₁ v, T.subIdx_lt hanc⟩
    let hv_mac : (T.subTree r₁).isMacro (thresh2 N) v_sub = true := by
      rw [subTree_isMacro_eq, T.subNode_subIdx hanc]; exact hv2
    let v_pr : Fin ((T.subTree r₁).macroCount (thresh2 N)) :=
      ⟨(T.subTree r₁).macroIdx (thresh2 N) v_sub,
        (T.subTree r₁).macroIdx_lt (((T.subTree r₁).mem_macroList_iff _ _).mpr
          (((T.subTree r₁).isMacro_eq_true_iff _ _).mp hv_mac))⟩
    v_pr.val = l1LocalIdxOf T v ∧
    d - T.depth r₁ ≤ (l1PrunedTree T i).depth v_pr ∧
    l1PrunedToGlobal T i ((l1PrunedTree T i).levelAncestor v_pr (d - T.depth r₁)) =
      (T.levelAncestor v d).val := by
  intro i r₁ hanc v_sub hv_mac v_pr
  have hr₁_eq : r₁ = T.microRoot (thresh1 N) v := l1Root_l1TreeIdxOf hn hv1 hv2
  have hv_pr_val : v_pr.val = l1LocalIdxOf T v := by
    have hanc' : T.IsAncestor (T.microRoot (thresh1 N) v) v :=
      (T.microRoot_spec (thresh1_lt hn) hv1).1
    rw [l1LocalIdxOf_of_isAncestor hanc']
    have hgen : ∀ (r : Fin N) (ha : T.IsAncestor r v),
        r = T.microRoot (thresh1 N) v →
        (T.subTree r).macroIdx (thresh2 N) ⟨T.subIdx r v, T.subIdx_lt ha⟩ =
        (T.subTree (T.microRoot (thresh1 N) v)).macroIdx (thresh2 N)
          ⟨T.subIdx (T.microRoot (thresh1 N) v) v, T.subIdx_lt hanc'⟩ := by
      intro r ha hr; subst hr; rfl
    exact hgen r₁ hanc hr₁_eq
  have ⟨hsub_le, hsub_eq⟩ := levelAncestor_subTree_of_ge T hanc (by rw [hr₁_eq]; exact hge) hle
  have ⟨hpr_le, hpr_eq⟩ := levelAncestor_pruned_of_macro (T.subTree r₁) (l1Root_size_gt T i)
    hv_mac hsub_le
  refine ⟨hv_pr_val, hpr_le, ?_⟩
  rw [l1PrunedToGlobal_eq]
  exact congrArg Fin.val ((congrArg (T.subNode r₁) hpr_eq).trans hsub_eq)

/-! ## Verification of `largeLADispatchCode` and `LevelAncestor.queryCode` -/

private theorem largeLADispatch_spec {w N baseAddr d : ℕ} (hw : 4 ≤ w)
    {T : RootedTree N} (hn : 10 < N) (u : Fin N) (hd : d ≤ T.depth u)
    (harena : Fits w (baseAddr + laLargeSpan T hn))
    {x : Data 880}
    (hxb : x.regs Reg.base = baseAddr) (hxn : x.regs Reg.node = u.val)
    (hxd : x.regs Reg.depth = d)
    (hxz : x.regs rZero = 0) (hxo : x.regs rOne = 1)
    (hx2 : x.regs rTwo = 2) (hx3 : x.regs rThree = 3)
    (hxl0 : x.regs rL0 = laL0Base N baseAddr)
    (hrep : LargeLARep T hn baseAddr x.mem) :
    ∃ x₂, ExecWithin w largeLADispatchCode x x₂ 65 ∧
      x₂.mem = x.mem ∧ x₂.regs Reg.base = baseAddr ∧ x₂.regs Reg.node = u.val ∧
      x₂.regs Reg.depth = d ∧ x₂.regs rZero = 0 ∧ x₂.regs rOne = 1 ∧
      x₂.regs rTwo = 2 ∧ x₂.regs rThree = 3 ∧
      ((x₂.regs rCallKind = 0 ∧
        ∃ (i : Fin (l2Roots T).length) (u₂ : Fin (T.subtreeList (l2Root T i)).length) (d₂ : ℕ),
          d₂ ≤ (l2SubTree T i).depth u₂ ∧
          x₂.regs rCallBase = laL2Base T hn baseAddr i ∧
          x₂.regs rCallNode = u₂.val ∧ x₂.regs rCallDepth = d₂ ∧
          l2SubToGlobal T i ((l2SubTree T i).levelAncestor u₂ d₂) = (T.levelAncestor u d).val) ∨
       (x₂.regs rCallKind = 1 ∧
        ∃ (u₀ : Fin (T.macroCount (thresh1 N))) (d₀ : ℕ),
          d₀ ≤ (T.prunedTree (thresh1 N) (thresh1_lt hn)).depth u₀ ∧
          x₂.regs rCallBase = laL0Base N baseAddr ∧
          x₂.regs rCallNode = u₀.val ∧ x₂.regs rCallDepth = d₀ ∧
          (T.macroNode (thresh1 N)
            ((T.prunedTree (thresh1 N) (thresh1_lt hn)).levelAncestor u₀ d₀)).val =
            (T.levelAncestor u d).val) ∨
       (x₂.regs rCallKind = 1 ∧
        ∃ (i : Fin (l1Roots T).length)
          (u₁ : Fin ((T.subTree (l1Root T i)).macroCount (thresh2 N))) (d₁ : ℕ),
          d₁ ≤ (l1PrunedTree T i).depth u₁ ∧
          x₂.regs rCallBase = laL1Base T hn baseAddr i ∧
          x₂.regs rCallNode = u₁.val ∧ x₂.regs rCallDepth = d₁ ∧
          l1PrunedToGlobal T i ((l1PrunedTree T i).levelAncestor u₁ d₁) =
            (T.levelAncestor u d).val)) := by
  have hlab := la_array_bounds T hn baseAddr
  have h10 : 10 ≤ laLargeSpan T hn := hlab.1
  have hf_k : ∀ k ≤ 9, Fits w k := fun k hk =>
    show k < 2 ^ w by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
  have hf_dsub : ∀ t, Fits w (d - t) := fun t =>
    harena.of_le (by have := T.depth_lt u; omega)
  have hf4 := hf_k 4 (by omega); have hf5 := hf_k 5 (by omega); have hf6 := hf_k 6 (by omega)
  have hf7 := hf_k 7 (by omega); have hf8 := hf_k 8 (by omega); have hf9 := hf_k 9 (by omega)
  have hf_b2 : Fits w (baseAddr + 2) := harena.of_le (by omega)
  have hf_b3 : Fits w (baseAddr + 3) := harena.of_le (by omega)
  have hf_b4 : Fits w (baseAddr + 4) := harena.of_le (by omega)
  have hf_b5 : Fits w (baseAddr + 5) := harena.of_le (by omega)
  have hf_b6 : Fits w (baseAddr + 6) := harena.of_le (by omega)
  have hf_b7 : Fits w (baseAddr + 7) := harena.of_le (by omega)
  have hf_b8 : Fits w (baseAddr + 8) := harena.of_le (by omega)
  have hf_b9 : Fits w (baseAddr + 9) := harena.of_le (by omega)
  have hf_ku : Fits w (laKindBase baseAddr + u.val) := harena.of_le (by omega)
  have hf_t1u : Fits w (laT1Base N baseAddr + u.val) := harena.of_le (by omega)
  have hf_t2u : Fits w (laT2Base N baseAddr + u.val) := harena.of_le (by omega)
  have hf_n0u : Fits w (laN0Base N baseAddr + u.val) := harena.of_le (by omega)
  have hf_b1u : Fits w (laB1Base N baseAddr + u.val) := harena.of_le (by omega)
  have hf_n1u : Fits w (laN1Base N baseAddr + u.val) := harena.of_le (by omega)
  have hf_b2u : Fits w (laB2Base N baseAddr + u.val) := harena.of_le (by omega)
  have hf_n2u : Fits w (laN2Base N baseAddr + u.val) := harena.of_le (by omega)
  have hm2 := hrep.hdr_kind; have hm3 := hrep.hdr_t1; have hm4 := hrep.hdr_t2
  have hm5 := hrep.hdr_n0; have hm6 := hrep.hdr_b1; have hm7 := hrep.hdr_n1
  have hm8 := hrep.hdr_b2; have hm9 := hrep.hdr_n2
  have hm_k := hrep.kind_rep u; have hm_t1 := hrep.t1_rep u; have hm_t2 := hrep.t2_rep u
  have hm_n0 := hrep.n0_rep u; have hm_b1 := hrep.b1_rep u; have hm_n1 := hrep.n1_rep u
  have hm_b2 := hrep.b2_rep u; have hm_n2 := hrep.n2_rep u
  by_cases h1 : T.isMacro (thresh1 N) u = true
  · obtain ⟨hk, hn0⟩ := dispatch_case1 h1
    rw [hk] at hm_k; rw [hn0] at hm_n0
    refine WP.exists_execWithin ?_; unfold largeLADispatchCode
    wram_exec [hxb, hxn, hxd, hxz, hxo, hx2, hx3, hxl0,
      hf4, hf5, hf6, hf7, hf8, hf9, hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
      hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_n0u, hm_n0]
    refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxd],
      by wram_simp [hxz], by wram_simp [hxo], by wram_simp [hx2], by wram_simp [hx3],
      Or.inr (Or.inl ⟨by wram_simp, ?_⟩)⟩
    have ⟨hd0, hmap⟩ := levelAncestor_pruned_of_macro T (thresh1_lt hn) h1 hd
    refine ⟨⟨T.macroIdx (thresh1 N) u, T.macroIdx_lt ((T.mem_macroList_iff _ _).mpr
      ((T.isMacro_eq_true_iff _ _).mp h1))⟩, d, hd0, by wram_simp, by wram_simp, by wram_simp,
      congrArg Fin.val hmap⟩
  · have h1f : T.isMacro (thresh1 N) u = false := Bool.eq_false_iff.mpr h1
    by_cases h2 : T.isMacro (thresh2 N) u = true
    · obtain ⟨hk, ht1, hn0, hn1⟩ := node_dispatch_case2 (wt := T.depth) h1f h2
      have hb1 := laNodeL1Base_case2 T hn baseAddr h1f h2
      rw [hk] at hm_k; rw [ht1] at hm_t1; rw [hn0] at hm_n0; rw [hb1] at hm_b1; rw [hn1] at hm_n1
      set r₁ := T.microRoot (thresh1 N) u
      have hsp1 := T.microRoot_spec (thresh1_lt hn) h1f
      have hr₁_ne : r₁ ≠ T.root := by
        intro heq; have hrm : T.isMacro (thresh1 N) T.root = true :=
          (T.isMacro_eq_true_iff _ _).mpr (by rw [T.subtreeSize_root]; exact thresh1_lt hn)
        have hf : T.isMacro (thresh1 N) r₁ = false := hsp1.2.1
        rw [heq, hrm] at hf; exact Bool.noConfusion hf
      set p₁ := T.parent r₁
      have hi1_lt := l1TreeIdxOf_lt hn h1f h2
      by_cases hlt1 : d < T.depth r₁
      · refine WP.exists_execWithin ?_; unfold largeLADispatchCode
        wram_exec [hxb, hxn, hxd, hxz, hxo, hx2, hx3, hxl0,
          hf4, hf5, hf6, hf7, hf8, hf9, hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
          hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t1u, hm_t1, hlt1, hf_n0u, hm_n0]
        refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxd],
          by wram_simp [hxz], by wram_simp [hxo], by wram_simp [hx2], by wram_simp [hx3],
          Or.inr (Or.inl ⟨by wram_simp, ?_⟩)⟩
        have ⟨hdp1, heq_la⟩ := levelAncestor_eq_parent_of_lt T hsp1.1 hr₁_ne hlt1
        have ⟨hd0, hmap⟩ := levelAncestor_pruned_of_macro T (thresh1_lt hn) hsp1.2.2 hdp1
        refine ⟨⟨T.macroIdx (thresh1 N) p₁, T.macroIdx_lt ((T.mem_macroList_iff _ _).mpr
          ((T.isMacro_eq_true_iff _ _).mp hsp1.2.2))⟩, d, hd0, by wram_simp, by wram_simp,
          by wram_simp, congrArg Fin.val (hmap.trans heq_la)⟩
      · have hfs := hf_dsub (T.depth r₁)
        refine WP.exists_execWithin ?_; unfold largeLADispatchCode
        wram_exec [hxb, hxn, hxd, hxz, hxo, hx2, hx3, hxl0,
          hf4, hf5, hf6, hf7, hf8, hf9, hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
          hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t1u, hm_t1, hlt1,
          hf_b1u, hm_b1, hf_n1u, hm_n1, hfs]
        refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxd],
          by wram_simp [hxz], by wram_simp [hxo], by wram_simp [hx2], by wram_simp [hx3],
          Or.inr (Or.inr ⟨by wram_simp, ?_⟩)⟩
        have hcor := l1_la_correct T hn h1f h2 (show T.depth r₁ ≤ d by omega) hd
        dsimp only at hcor
        have hr₁_eq : l1Root T ⟨l1TreeIdxOf T u, hi1_lt⟩ = r₁ := l1Root_l1TreeIdxOf hn h1f h2
        refine ⟨⟨l1TreeIdxOf T u, hi1_lt⟩, _, d - T.depth r₁, by rw [← hr₁_eq]; exact hcor.2.1,
          by wram_simp, by wram_simp [hcor.1], by wram_simp, by rw [← hr₁_eq]; exact hcor.2.2⟩
    · have h2f : T.isMacro (thresh2 N) u = false := Bool.eq_false_iff.mpr h2
      set r₂ := T.microRoot (thresh2 N) u
      have hsp2 := T.microRoot_spec (thresh2_lt hn) h2f
      have hr₂_ne : r₂ ≠ T.root := by
        intro heq; have hrm : T.isMacro (thresh2 N) T.root = true :=
          (T.isMacro_eq_true_iff _ _).mpr (by rw [T.subtreeSize_root]; exact thresh2_lt hn)
        have hf : T.isMacro (thresh2 N) r₂ = false := hsp2.2.1
        rw [heq, hrm] at hf; exact Bool.noConfusion hf
      set p₂ := T.parent r₂
      have hi2_lt := l2TreeIdxOf_lt hn h2f
      have hb2 := laNodeL2Base_of_not_macro2 T hn baseAddr h2f
      rw [hb2] at hm_b2
      by_cases hp₂m : T.isMacro (thresh1 N) p₂ = true
      · obtain ⟨hk, ht2, hn2, hn0⟩ := node_dispatch_case3 (wt := T.depth) h1f h2f hp₂m
        change nodeThresh2 T T.depth u = T.depth r₂ at ht2
        change nodeL2Idx T u = T.subIdx r₂ u at hn2
        change nodeL0Idx T u = T.macroIdx (thresh1 N) p₂ at hn0
        rw [hk] at hm_k; rw [ht2] at hm_t2; rw [hn2] at hm_n2; rw [hn0] at hm_n0
        by_cases hlt2 : d < T.depth r₂
        · refine WP.exists_execWithin ?_; unfold largeLADispatchCode
          wram_exec [hxb, hxn, hxd, hxz, hxo, hx2, hx3, hxl0,
            hf4, hf5, hf6, hf7, hf8, hf9, hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
            hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t2u, hm_t2, hlt2, hf_n0u, hm_n0]
          refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxd],
            by wram_simp [hxz], by wram_simp [hxo], by wram_simp [hx2], by wram_simp [hx3],
            Or.inr (Or.inl ⟨by wram_simp, ?_⟩)⟩
          have ⟨hdp2, heq_la⟩ := levelAncestor_eq_parent_of_lt T hsp2.1 hr₂_ne hlt2
          have ⟨hd0, hmap⟩ := levelAncestor_pruned_of_macro T (thresh1_lt hn) hp₂m hdp2
          refine ⟨⟨T.macroIdx (thresh1 N) p₂, T.macroIdx_lt ((T.mem_macroList_iff _ _).mpr
            ((T.isMacro_eq_true_iff _ _).mp hp₂m))⟩, d, hd0, by wram_simp, by wram_simp,
            by wram_simp, congrArg Fin.val (hmap.trans heq_la)⟩
        · have hfs := hf_dsub (T.depth r₂)
          refine WP.exists_execWithin ?_; unfold largeLADispatchCode
          wram_exec [hxb, hxn, hxd, hxz, hxo, hx2, hx3, hxl0,
            hf4, hf5, hf6, hf7, hf8, hf9, hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
            hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t2u, hm_t2, hlt2,
            hf_b2u, hm_b2, hf_n2u, hm_n2, hfs]
          refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxd],
            by wram_simp [hxz], by wram_simp [hxo], by wram_simp [hx2], by wram_simp [hx3],
            Or.inl ⟨by wram_simp, ?_⟩⟩
          set i₂ : Fin (l2Roots T).length := ⟨l2TreeIdxOf T u, hi2_lt⟩
          have hr₂_eq : l2Root T i₂ = r₂ := l2Root_l2TreeIdxOf hn h2f
          have hanc₂ : T.IsAncestor (l2Root T i₂) u := by rw [hr₂_eq]; exact hsp2.1
          have ⟨hd2, hmap⟩ := levelAncestor_subTree_of_ge T hanc₂ (by rw [hr₂_eq]; omega) hd
          refine ⟨i₂, ⟨T.subIdx (l2Root T i₂) u, T.subIdx_lt hanc₂⟩, d - T.depth (l2Root T i₂),
            hd2, by wram_simp, by wram_simp [hr₂_eq], by wram_simp [hr₂_eq],
            by rw [l2SubToGlobal_eq]; exact congrArg Fin.val hmap⟩
      · have hp₂f : T.isMacro (thresh1 N) p₂ = false := Bool.eq_false_iff.mpr hp₂m
        set r₁ := T.microRoot (thresh1 N) p₂
        have hsp1 := T.microRoot_spec (thresh1_lt hn) hp₂f
        have hr₁_ne : r₁ ≠ T.root := by
          intro heq; have hrm : T.isMacro (thresh1 N) T.root = true :=
            (T.isMacro_eq_true_iff _ _).mpr (by rw [T.subtreeSize_root]; exact thresh1_lt hn)
          have hf : T.isMacro (thresh1 N) r₁ = false := hsp1.2.1
          rw [heq, hrm] at hf; exact Bool.noConfusion hf
        set p₁ := T.parent r₁
        have hi1_lt := l1TreeIdxOf_lt hn hp₂f hsp2.2.2
        obtain ⟨hk, ht2, hn2, ht1, hn0, hn1⟩ := node_dispatch_case4 (wt := T.depth) h1f h2f hp₂f
        have hb1 := laNodeL1Base_case4 T hn baseAddr h1f h2f hp₂f hsp2.2.2
        change nodeThresh2 T T.depth u = T.depth r₂ at ht2
        change nodeL2Idx T u = T.subIdx r₂ u at hn2
        change nodeThresh1 T T.depth u = T.depth r₁ at ht1
        change nodeL0Idx T u = T.macroIdx (thresh1 N) p₁ at hn0
        change laNodeL1Base T hn baseAddr u = laL1Base T hn baseAddr ⟨l1TreeIdxOf T p₂, hi1_lt⟩
          at hb1
        change nodeL1Idx T u = l1LocalIdxOf T p₂ at hn1
        rw [hk] at hm_k; rw [ht2] at hm_t2; rw [hn2] at hm_n2
        rw [ht1] at hm_t1; rw [hn0] at hm_n0; rw [hb1] at hm_b1; rw [hn1] at hm_n1
        by_cases hlt2 : d < T.depth r₂
        · have ⟨hdp2, heq_la2⟩ := levelAncestor_eq_parent_of_lt T hsp2.1 hr₂_ne hlt2
          by_cases hlt1 : d < T.depth r₁
          · refine WP.exists_execWithin ?_; unfold largeLADispatchCode
            wram_exec [hxb, hxn, hxd, hxz, hxo, hx2, hx3, hxl0,
              hf4, hf5, hf6, hf7, hf8, hf9, hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
              hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t2u, hm_t2, hlt2,
              hf_t1u, hm_t1, hlt1, hf_n0u, hm_n0]
            refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxd],
              by wram_simp [hxz], by wram_simp [hxo], by wram_simp [hx2], by wram_simp [hx3],
              Or.inr (Or.inl ⟨by wram_simp, ?_⟩)⟩
            have ⟨hdp1, heq_la1⟩ := levelAncestor_eq_parent_of_lt T hsp1.1 hr₁_ne hlt1
            have ⟨hd0, hmap⟩ := levelAncestor_pruned_of_macro T (thresh1_lt hn) hsp1.2.2 hdp1
            refine ⟨⟨T.macroIdx (thresh1 N) p₁, T.macroIdx_lt ((T.mem_macroList_iff _ _).mpr
              ((T.isMacro_eq_true_iff _ _).mp hsp1.2.2))⟩, d, hd0, by wram_simp, by wram_simp,
              by wram_simp, congrArg Fin.val (hmap.trans (heq_la1.trans heq_la2))⟩
          · have hfs := hf_dsub (T.depth r₁)
            refine WP.exists_execWithin ?_; unfold largeLADispatchCode
            wram_exec [hxb, hxn, hxd, hxz, hxo, hx2, hx3, hxl0,
              hf4, hf5, hf6, hf7, hf8, hf9, hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
              hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t2u, hm_t2, hlt2,
              hf_t1u, hm_t1, hlt1, hf_b1u, hm_b1, hf_n1u, hm_n1, hfs]
            refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxd],
              by wram_simp [hxz], by wram_simp [hxo], by wram_simp [hx2], by wram_simp [hx3],
              Or.inr (Or.inr ⟨by wram_simp, ?_⟩)⟩
            have hcor := l1_la_correct T hn hp₂f hsp2.2.2 (show T.depth r₁ ≤ d by omega) hdp2
            dsimp only at hcor
            have hr₁_eq : l1Root T ⟨l1TreeIdxOf T p₂, hi1_lt⟩ = r₁ :=
              l1Root_l1TreeIdxOf hn hp₂f hsp2.2.2
            refine ⟨⟨l1TreeIdxOf T p₂, hi1_lt⟩, _, d - T.depth r₁,
              by rw [← hr₁_eq]; exact hcor.2.1, by wram_simp, by wram_simp [hcor.1], by wram_simp,
              by rw [← hr₁_eq]; exact hcor.2.2.trans (congrArg Fin.val heq_la2)⟩
        · have hfs := hf_dsub (T.depth r₂)
          refine WP.exists_execWithin ?_; unfold largeLADispatchCode
          wram_exec [hxb, hxn, hxd, hxz, hxo, hx2, hx3, hxl0,
            hf4, hf5, hf6, hf7, hf8, hf9, hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
            hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t2u, hm_t2, hlt2,
            hf_b2u, hm_b2, hf_n2u, hm_n2, hfs]
          refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxd],
            by wram_simp [hxz], by wram_simp [hxo], by wram_simp [hx2], by wram_simp [hx3],
            Or.inl ⟨by wram_simp, ?_⟩⟩
          set i₂ : Fin (l2Roots T).length := ⟨l2TreeIdxOf T u, hi2_lt⟩
          have hr₂_eq : l2Root T i₂ = r₂ := l2Root_l2TreeIdxOf hn h2f
          have hanc₂ : T.IsAncestor (l2Root T i₂) u := by rw [hr₂_eq]; exact hsp2.1
          have ⟨hd2, hmap⟩ := levelAncestor_subTree_of_ge T hanc₂ (by rw [hr₂_eq]; omega) hd
          refine ⟨i₂, ⟨T.subIdx (l2Root T i₂) u, T.subIdx_lt hanc₂⟩, d - T.depth (l2Root T i₂),
            hd2, by wram_simp, by wram_simp [hr₂_eq], by wram_simp [hr₂_eq],
            by rw [l2SubToGlobal_eq]; exact congrArg Fin.val hmap⟩

/-- **Main constant-time Level Ancestor specification on the standard word RAM.**
For any rooted tree `T : RootedTree N` represented via `LevelAncestor.Rep T baseAddr mem`
(occupying `span T ≤ 46 * N + 20` words), `LevelAncestor.queryCode w` answers `T.levelAncestor u d`
for any `u : Fin N` and `d ≤ T.depth u` in `≤ 200180` (`O(1)`) worst-case instructions, preserving
memory and input registers. -/
theorem queryCode_spec {w N baseAddr d : ℕ} (hw : 4 ≤ w)
    {T : RootedTree N} (u : Fin N) (hd : d ≤ T.depth u)
    (harena : Fits w (baseAddr + span T))
    {x : Data 880}
    (hxb : x.regs Reg.base = baseAddr) (hxn : x.regs Reg.node = u.val)
    (hxd : x.regs Reg.depth = d)
    (hrep : Rep T baseAddr x.mem) :
    ∃ y, ExecWithin w (queryCode w) x y 200180 ∧
      y.mem = x.mem ∧
      y.regs Reg.base = baseAddr ∧ y.regs Reg.node = u.val ∧ y.regs Reg.depth = d ∧
      y.regs Reg.ans = (T.levelAncestor u d).val := by
  have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 u)
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := show 1 < 2 ^ w by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
  have hf2 : Fits w 2 := show 2 < 2 ^ w by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
  have hf3 : Fits w 3 := show 3 < 2 ^ w by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
  unfold queryCode
  by_cases hn : 10 < N
  · rw [span_of_gt hn] at harena
    rw [rep_of_gt_iff hn] at hrep
    have hlab := la_array_bounds T hn baseAddr
    have hf_b1 : Fits w (baseAddr + 1) := harena.of_le (by omega)
    have hm0 := hrep.hdr_mode; have hm1 := hrep.hdr_l0
    have hinit : ∃ x₁, ExecWithin (B := .standard) w (ram[
        rZero ← #0; rOne ← #1; rTwo ← #2; rThree ← #3;
        Reg.ans ← rZero;
        rMode ← *Reg.base;
        rTmp ← Reg.base + rOne; rL0 ← *rTmp ]) x x₁ 8 ∧
        x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.node = u.val ∧
        x₁.regs Reg.depth = d ∧ x₁.regs rZero = 0 ∧ x₁.regs rOne = 1 ∧
        x₁.regs rTwo = 2 ∧ x₁.regs rThree = 3 ∧ x₁.regs rMode = 1 ∧
        x₁.regs rL0 = laL0Base N baseAddr := by
      refine WP.exists_execWithin ?_
      wram_exec [hxb, hxn, hxd, hf0, hf1, hf2, hf3, hf_b1, hm0, hm1]
      exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxd],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    obtain ⟨x₁, hex1, hx1m, hx1b, hx1n, hx1d, hx1z, hx1o, hx12, hx13, hx1m0, hx1l0⟩ := hinit
    have hcond1 : ¬(Cond.eq rMode rZero).Holds x₁ := by simp [Cond.holds_eq, hx1m0, hx1z]
    obtain ⟨x₂, hex2, hx2m, hx2b, hx2n, hx2d, hx2z, hx2o, hx22, hx23, hpost⟩ :=
      largeLADispatch_spec hw hn u hd harena hx1b hx1n hx1d hx1z hx1o hx12 hx13 hx1l0
        (by rw [hx1m]; exact hrep)
    rw [hx1m] at hx2m
    rcases hpost with ⟨hck, i, u₂, d₂, hd2, hcb, hcn, hcd, hval⟩ |
      ⟨hck, u₀, d₀, hd0, hcb, hcn, hcd, hval⟩ |
      ⟨hck, i, u₁, d₁, hd1, hcb, hcn, hcd, hval⟩
    · have hcond2 : (Cond.eq rCallKind rZero).Holds x₂ := by simp [Cond.holds_eq, hck, hx2z]
      obtain ⟨y, hex3, hym, hyb, hyn, hyd, hya⟩ := tinyLACode_spec hw (l2Root_size_le T i)
        u₂ hd2 (harena.of_le (laL2Base_add_le T hn baseAddr i))
        (fun hc => harena.of_le (laUTableBase_add_universal_le T hn baseAddr hc))
        hx2b hx2n hx2d hx2z hx2o hx22 hx23 hcb hcn hcd
        (by rw [hx2m]; exact hrep.l2_rep i) (fun hc => by rw [hx2m]; exact hrep.ut_rep hc)
      exact ⟨y, (hex1.seq ((ExecWithin.branch_neg hcond1 hex2).seq
          (ExecWithin.branch_pos hcond2 hex3))).mono (by omega),
        hym.trans hx2m, hyb, hyn, hyd, hya.trans hval⟩
    · have hcond2 : ¬(Cond.eq rCallKind rZero).Holds x₂ := by simp [Cond.holds_eq, hck, hx2z]
      obtain ⟨y, hex3, hym, hyb, hyn, hyd, hya⟩ := ladderJumpCode_spec hw u₀ hd0
        (harena.of_le (laL0Base_add_le T hn baseAddr))
        hx2b hx2n hx2d hx2o hx22 hx23 hcb hcn hcd (by rw [hx2m]; exact hrep.l0_rep)
      exact ⟨y, (hex1.seq ((ExecWithin.branch_neg hcond1 hex2).seq
          (ExecWithin.branch_neg hcond2 hex3))).mono (by omega),
        hym.trans hx2m, hyb, hyn, hyd, hya.trans hval⟩
    · have hcond2 : ¬(Cond.eq rCallKind rZero).Holds x₂ := by simp [Cond.holds_eq, hck, hx2z]
      obtain ⟨y, hex3, hym, hyb, hyn, hyd, hya⟩ := ladderJumpCode_spec hw u₁ hd1
        (harena.of_le (laL1Base_add_le T hn baseAddr i))
        hx2b hx2n hx2d hx2o hx22 hx23 hcb hcn hcd (by rw [hx2m]; exact hrep.l1_rep i)
      exact ⟨y, (hex1.seq ((ExecWithin.branch_neg hcond1 hex2).seq
          (ExecWithin.branch_neg hcond2 hex3))).mono (by omega),
        hym.trans hx2m, hyb, hyn, hyd, hya.trans hval⟩
  · rw [span_of_le hn] at harena
    rw [rep_of_le_iff hn] at hrep
    obtain ⟨hm0, hm1, htrep⟩ := hrep
    have hf_b1 : Fits w (baseAddr + 1) := harena.of_le (by omega)
    have hinit : ∃ x₁, ExecWithin (B := .standard) w (ram[
        rZero ← #0; rOne ← #1; rTwo ← #2; rThree ← #3;
        Reg.ans ← rZero;
        rMode ← *Reg.base;
        rTmp ← Reg.base + rOne; rL0 ← *rTmp ]) x x₁ 8 ∧
        x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.node = u.val ∧
        x₁.regs Reg.depth = d ∧ x₁.regs rZero = 0 ∧ x₁.regs rOne = 1 ∧
        x₁.regs rTwo = 2 ∧ x₁.regs rThree = 3 ∧ x₁.regs rMode = 0 ∧
        x₁.regs rL0 = baseAddr + 10 := by
      refine WP.exists_execWithin ?_
      wram_exec [hxb, hxn, hxd, hf0, hf1, hf2, hf3, hf_b1, hm0, hm1]
      exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxd],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    obtain ⟨x₁, hex1, hx1m, hx1b, hx1n, hx1d, hx1z, hx1o, hx12, hx13, hx1m0, hx1l0⟩ := hinit
    have hcond1 : (Cond.eq rMode rZero).Holds x₁ := by simp [Cond.holds_eq, hx1m0, hx1z]
    have hset : ∃ x₂, ExecWithin (B := .standard) w (ram[
        rCallKind ← rZero; rCallBase ← rL0; rCallNode ← Reg.node; rCallDepth ← Reg.depth ])
        x₁ x₂ 4 ∧
        x₂.mem = x.mem ∧ x₂.regs Reg.base = baseAddr ∧ x₂.regs Reg.node = u.val ∧
        x₂.regs Reg.depth = d ∧ x₂.regs rZero = 0 ∧ x₂.regs rOne = 1 ∧
        x₂.regs rTwo = 2 ∧ x₂.regs rThree = 3 ∧ x₂.regs rCallKind = 0 ∧
        x₂.regs rCallBase = baseAddr + 10 ∧ x₂.regs rCallNode = u.val ∧
        x₂.regs rCallDepth = d := by
      refine WP.exists_execWithin ?_
      wram_exec [hx1z, hx1l0, hx1n, hx1d]
      exact ⟨hx1m, by wram_simp [hx1b], by wram_simp [hx1n], by wram_simp [hx1d],
        by wram_simp [hx1z], by wram_simp [hx1o], by wram_simp [hx12], by wram_simp [hx13],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    obtain ⟨x₂, hex2, hx2m, hx2b, hx2n, hx2d, hx2z, hx2o, hx22, hx23, hx2ck,
      hx2cb, hx2cn, hx2cd⟩ := hset
    have hcond2 : (Cond.eq rCallKind rZero).Holds x₂ := by simp [Cond.holds_eq, hx2ck, hx2z]
    obtain ⟨y, hex3, hym, hyb, hyn, hyd, hya⟩ := tinyLACode_spec hw (by omega) u hd
      (harena.of_le (by omega)) (fun h => absurd (le_refl 10) h)
      hx2b hx2n hx2d hx2z hx2o hx22 hx23 hx2cb hx2cn hx2cd (by rw [hx2m]; exact htrep)
      (fun h => absurd (le_refl 10) h)
    exact ⟨y, (hex1.seq ((ExecWithin.branch_pos hcond1 hex2).seq
        (ExecWithin.branch_pos hcond2 hex3))).mono (by omega),
      hym.trans hx2m, hyb, hyn, hyd, hya⟩

end Papers.arxiv_2606_31030.LevelAncestor
