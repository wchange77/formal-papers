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

public import Papers.arxiv_2606_31030.WeightedAncestor
public import Papers.arxiv_2606_31030.HeavyPathWAProg
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.WramOmega

/-!
# Optimal Linear-Space Distance-Sensitive Weighted Ancestor Query Program (Theorem 3)

This module implements and verifies the standard word-RAM query program
`WeightedAncestor.queryCode w : Code .standard 1120` operating on
`WeightedAncestor.Structure` (`O(n)` words), proving both:

* `WeightedAncestor.queryCode_spec`: exact `ℕ`-weighted ancestor query in
  `13000100 + 160 * (Nat.log 2 (Nat.log 2 (wt u - t + 2) + 2) + 1)` standard instructions
  (reused directly by the Section 4 enumerator trees `𝒯` and `𝒯'`).
* `WeightedAncestor.weighted_ancestor_theorem` (**Theorem 3**, `thm:weighted`, `main.tex:585-587`):
  weighted ancestor queries `(u, t)` on any `n`-node rooted tree with weakly increasing integer
  weights `w : Fin n → ℤ` in `O(1 + log log((w(u) - t)₊ + 2))` worst-case time and `O(n)` space.
* `WeightedAncestor.weighted_ancestor_witness`: unconditional non-degenerate joint witness on a
  concrete 12-node `ℤ`-weighted tree exercising the full 3-level `LargeStructure` decomposition.

## Main definitions

* `Papers.arxiv_2606_31030.WeightedAncestor.Reg`: caller-visible register interface (`base`,
  `node`, `target`, `found`, `ans`).
* `Papers.arxiv_2606_31030.WeightedAncestor.queryCode`: 1120-register standard word-RAM program.
* `Papers.arxiv_2606_31030.WeightedAncestor.shiftIntWeightPos`, `shiftIntTarget`: order-preserving
  `ℤ → ℕ` shift handling both `t ≥ wt root` and `t < wt root`.

## Main results

* `Papers.arxiv_2606_31030.WeightedAncestor.queryCode_spec`: `ℕ`-weighted query bound.
* `Papers.arxiv_2606_31030.WeightedAncestor.weighted_ancestor_theorem`: Theorem 3 (`thm:weighted`)
  for `ℤ`-weighted trees.
* `Papers.arxiv_2606_31030.WeightedAncestor.weighted_ancestor_witness`: non-degenerate witness.
-/

public section

namespace Papers.arxiv_2606_31030.WeightedAncestor

open Cslib.WordRAM
open Papers.arxiv_2606_31030.DistPred

/-! ## Register layout and embedded subroutine callers -/

namespace Reg
/-- Input register: base address of `WeightedAncestor.Structure` (preserved). -/
abbrev base : Fin 1120 := 0
/-- Input register: vertex index `u.val` in `Fin n` (preserved). -/
abbrev node : Fin 1120 := 1
/-- Input register: query target weight `t` (preserved). -/
abbrev target : Fin 1120 := 2
/-- Output register: `1` if a weighted ancestor exists, `0` otherwise. -/
abbrev found : Fin 1120 := 3
/-- Output register: weighted ancestor vertex id `a.val` in `Fin n` when `found = 1`. -/
abbrev ans : Fin 1120 := 4
end Reg

private abbrev rZero : Fin 1120 := 5
private abbrev rOne : Fin 1120 := 6
private abbrev rTwo : Fin 1120 := 7
private abbrev rThree : Fin 1120 := 8
private abbrev rMode : Fin 1120 := 9
private abbrev rL0 : Fin 1120 := 10
private abbrev rKindArr : Fin 1120 := 11
private abbrev rT1Arr : Fin 1120 := 12
private abbrev rT2Arr : Fin 1120 := 13
private abbrev rN0Arr : Fin 1120 := 14
private abbrev rB1Arr : Fin 1120 := 15
private abbrev rN1Arr : Fin 1120 := 16
private abbrev rB2Arr : Fin 1120 := 17
private abbrev rN2Arr : Fin 1120 := 18
private abbrev rKind : Fin 1120 := 19
private abbrev rCallKind : Fin 1120 := 20
private abbrev rCallBase : Fin 1120 := 21
private abbrev rCallNode : Fin 1120 := 22
private abbrev rTmp : Fin 1120 := 23

private def embedSub : Fin 1088 → Fin 1120 := fun i => ⟨32 + i.val, by omega⟩

private theorem embedSub_inj : Function.Injective embedSub := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp [embedSub] at this; omega

private def callTiny (w : ℕ) : Code .standard 1120 :=
  .seq (.op (.copy (embedSub TinyWA.Reg.base) rCallBase)) <|
  .seq (.op (.copy (embedSub TinyWA.Reg.node) rCallNode)) <|
  .seq (.op (.copy (embedSub TinyWA.Reg.target) Reg.target)) <|
  .seq ((TinyWA.queryCode w).rename embedSub) <|
  .seq (.op (.copy Reg.found (embedSub TinyWA.Reg.found))) <|
  .op (.copy Reg.ans (embedSub TinyWA.Reg.ans))

private def callHeavy (w : ℕ) : Code .standard 1120 :=
  .seq (.op (.copy (embedSub HeavyPathWA.Reg.base) rCallBase)) <|
  .seq (.op (.copy (embedSub HeavyPathWA.Reg.node) rCallNode)) <|
  .seq (.op (.copy (embedSub HeavyPathWA.Reg.target) Reg.target)) <|
  .seq ((HeavyPathWA.queryCode w).rename embedSub) <|
  .seq (.op (.copy Reg.found (embedSub HeavyPathWA.Reg.found))) <|
  .op (.copy Reg.ans (embedSub HeavyPathWA.Reg.ans))

private def largeDispatchCode : Code .standard 1120 := ram[
  rTmp ← Reg.base + rTwo; rKindArr ← *rTmp;
  rTmp ← rTmp + rOne; rT1Arr ← *rTmp;
  rTmp ← rTmp + rOne; rT2Arr ← *rTmp;
  rTmp ← rTmp + rOne; rN0Arr ← *rTmp;
  rTmp ← rTmp + rOne; rB1Arr ← *rTmp;
  rTmp ← rTmp + rOne; rN1Arr ← *rTmp;
  rTmp ← rTmp + rOne; rB2Arr ← *rTmp;
  rTmp ← rTmp + rOne; rN2Arr ← *rTmp;
  rTmp ← rKindArr + Reg.node; rKind ← *rTmp;
  if rKind = rOne then [
    rCallKind ← rOne;
    rCallBase ← rL0;
    rTmp ← rN0Arr + Reg.node;
    rCallNode ← *rTmp
  ] else [
    if rKind = rTwo then [
      rTmp ← rT1Arr + Reg.node; rTmp ← *rTmp;
      if Reg.target < rTmp then [
        rCallKind ← rOne; rCallBase ← rL0;
        rTmp ← rN0Arr + Reg.node; rCallNode ← *rTmp
      ] else [
        rCallKind ← rOne;
        rTmp ← rB1Arr + Reg.node; rCallBase ← *rTmp;
        rTmp ← rN1Arr + Reg.node; rCallNode ← *rTmp
      ]
    ] else [
      if rKind = rThree then [
        rTmp ← rT2Arr + Reg.node; rTmp ← *rTmp;
        if Reg.target < rTmp then [
          rCallKind ← rOne; rCallBase ← rL0;
          rTmp ← rN0Arr + Reg.node; rCallNode ← *rTmp
        ] else [
          rCallKind ← rZero;
          rTmp ← rB2Arr + Reg.node; rCallBase ← *rTmp;
          rTmp ← rN2Arr + Reg.node; rCallNode ← *rTmp
        ]
      ] else [
        rTmp ← rT2Arr + Reg.node; rTmp ← *rTmp;
        if Reg.target < rTmp then [
          rTmp ← rT1Arr + Reg.node; rTmp ← *rTmp;
          if Reg.target < rTmp then [
            rCallKind ← rOne; rCallBase ← rL0;
            rTmp ← rN0Arr + Reg.node; rCallNode ← *rTmp
          ] else [
            rCallKind ← rOne;
            rTmp ← rB1Arr + Reg.node; rCallBase ← *rTmp;
            rTmp ← rN1Arr + Reg.node; rCallNode ← *rTmp
          ]
        ] else [
          rCallKind ← rZero;
          rTmp ← rB2Arr + Reg.node; rCallBase ← *rTmp;
          rTmp ← rN2Arr + Reg.node; rCallNode ← *rTmp
        ]
      ]
    ]
  ]
]

/-- 1120-register standard word-RAM program answering weighted ancestor queries on
`WeightedAncestor.Structure` in `O(1 + log log(wt u - t + 2))` worst-case time. -/
def queryCode (w : ℕ) : Code .standard 1120 :=
  .seq (ram[
    rZero ← #0; rOne ← #1; rTwo ← #2; rThree ← #3;
    Reg.found ← rZero; Reg.ans ← rZero;
    rMode ← *Reg.base;
    rTmp ← Reg.base + rOne; rL0 ← *rTmp
  ]) <|
  .seq (.branch (.eq rMode rZero)
    (ram[ rCallKind ← rZero; rCallBase ← rL0; rCallNode ← Reg.node ])
    largeDispatchCode) <|
  .branch (.eq rCallKind rZero) (callTiny w) (callHeavy w)

/-! ## Embedded subroutine call specifications -/

private theorem callTiny_spec {w cap k uTableBase subBase t : ℕ} (hw : 4 ≤ w)
    (hk : k ≤ cap) (hcapw : ¬ cap ≤ 10 → cap ≤ w)
    {M : RootedTree k} {wt toGlobal : Fin k → ℕ}
    (hmono : M.WeaklyIncreasing wt) (hwt_fit : ∀ v : Fin k, Fits w (wt v))
    (S : TinyWA.Structure w cap M wt) (u : Fin k) (ht : Fits w t)
    (harena : Fits w (subBase + S.span))
    (hu_arena : ¬ cap ≤ 10 → Fits w (uTableBase + TinyWA.universalTableSize cap))
    {x : Data 1120} {baseAddr uVal : ℕ}
    (hxb : x.regs Reg.base = baseAddr) (hxn : x.regs Reg.node = uVal)
    (hxt : x.regs Reg.target = t)
    (hcb : x.regs rCallBase = subBase) (hcn : x.regs rCallNode = u.val)
    (hrep : S.Rep toGlobal uTableBase subBase x.mem)
    (hurep : ¬ cap ≤ 10 → TinyWA.UniversalTableRep cap uTableBase x.mem) :
    ∃ y, ExecWithin w (callTiny w) x y 6250006 ∧
      y.mem = x.mem ∧
      y.regs Reg.base = baseAddr ∧ y.regs Reg.node = uVal ∧ y.regs Reg.target = t ∧
      (match M.weightedAncestor wt u t with
       | some a => y.regs Reg.found = 1 ∧ y.regs Reg.ans = toGlobal a
       | none => y.regs Reg.found = 0) := by
  let x1a := x.set (embedSub TinyWA.Reg.base) subBase
  let x1b := x1a.set (embedSub TinyWA.Reg.node) u.val
  let x1 := x1b.set (embedSub TinyWA.Reg.target) t
  have h1a : ExecWithin (B := .standard) w
      (.op (.copy (embedSub TinyWA.Reg.base) rCallBase)) x x1a 1 := by
    simpa [x1a, hcb] using ExecWithin.copy (B := .standard) (w := w)
      (d := embedSub TinyWA.Reg.base) (s := rCallBase) (x := x)
  have h1b : ExecWithin (B := .standard) w
      (.op (.copy (embedSub TinyWA.Reg.node) rCallNode)) x1a x1b 1 := by
    have hne : rCallNode ≠ embedSub TinyWA.Reg.base := by decide
    simpa [x1b, x1a, Data.set_regs, Function.update_of_ne hne, hcn] using
      ExecWithin.copy (B := .standard) (w := w) (d := embedSub TinyWA.Reg.node) (s := rCallNode)
        (x := x1a)
  have h1c : ExecWithin (B := .standard) w
      (.op (.copy (embedSub TinyWA.Reg.target) Reg.target)) x1b x1 1 := by
    have hne1 : Reg.target ≠ embedSub TinyWA.Reg.node := by decide
    have hne2 : Reg.target ≠ embedSub TinyWA.Reg.base := by decide
    simpa [x1, x1b, x1a, Data.set_regs, Function.update_of_ne hne1, Function.update_of_ne hne2,
      hxt] using ExecWithin.copy (B := .standard) (w := w)
        (d := embedSub TinyWA.Reg.target) (s := Reg.target) (x := x1b)
  let xc : Data 1088 := ⟨x1.regs ∘ embedSub, x1.mem⟩
  have hxc_b : xc.regs TinyWA.Reg.base = subBase := by
    change x1.regs (embedSub TinyWA.Reg.base) = subBase
    have h1 : embedSub TinyWA.Reg.base ≠ embedSub TinyWA.Reg.target := by decide
    have h2 : embedSub TinyWA.Reg.base ≠ embedSub TinyWA.Reg.node := by decide
    simp [x1, x1b, x1a, Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]
  have hxc_n : xc.regs TinyWA.Reg.node = u.val := by
    change x1.regs (embedSub TinyWA.Reg.node) = u.val
    have h1 : embedSub TinyWA.Reg.node ≠ embedSub TinyWA.Reg.target := by decide
    simp [x1, x1b, x1a, Data.set_regs, Function.update_of_ne h1]
  have hxc_t : xc.regs TinyWA.Reg.target = t := by
    change x1.regs (embedSub TinyWA.Reg.target) = t; simp [x1]
  obtain ⟨yc, hexc, hycm, _, _, _, hyres⟩ := TinyWA.queryCode_spec hw hk hcapw hmono hwt_fit
    S u ht harena hu_arena hxc_b hxc_n hxc_t hrep hurep
  obtain ⟨x2, hex2, hcomap, hframe⟩ := ExecWithin.rename_post_of_exec embedSub_inj hexc
  have hx2m : x2.mem = x.mem := (congrArg Data.mem hcomap).trans hycm
  have hx2f : x2.regs (embedSub TinyWA.Reg.found) = yc.regs TinyWA.Reg.found :=
    congrArg (fun d => d.regs TinyWA.Reg.found) hcomap
  have hx2a : x2.regs (embedSub TinyWA.Reg.ans) = yc.regs TinyWA.Reg.ans :=
    congrArg (fun d => d.regs TinyWA.Reg.ans) hcomap
  let x3 := x2.set Reg.found (yc.regs TinyWA.Reg.found)
  let y := x3.set Reg.ans (yc.regs TinyWA.Reg.ans)
  have h3a : ExecWithin (B := .standard) w
      (.op (.copy Reg.found (embedSub TinyWA.Reg.found))) x2 x3 1 := by
    simpa [x3, hx2f] using ExecWithin.copy (B := .standard) (w := w)
      (d := Reg.found) (s := embedSub TinyWA.Reg.found) (x := x2)
  have h3b : ExecWithin (B := .standard) w
      (.op (.copy Reg.ans (embedSub TinyWA.Reg.ans))) x3 y 1 := by
    have hne : embedSub TinyWA.Reg.ans ≠ Reg.found := by decide
    simpa [y, x3, Data.set_regs, Function.update_of_ne hne, hx2a] using
      ExecWithin.copy (B := .standard) (w := w) (d := Reg.ans) (s := embedSub TinyWA.Reg.ans)
        (x := x3)
  have hpres : ∀ r : Fin 1120, r.val < 3 → y.regs r = x.regs r := fun r hr => by
    have hnot : ∀ j, embedSub j ≠ r := fun j h => by
      have := congrArg Fin.val h; dsimp [embedSub] at this; omega
    have hne_f : r ≠ Reg.found := fun h => by rw [h] at hr; exact absurd hr (by decide)
    have hne_a : r ≠ Reg.ans := fun h => by rw [h] at hr; exact absurd hr (by decide)
    have h1x : x1.regs r = x.regs r := by
      simp [x1, x1b, x1a, Data.set_regs, Function.update_of_ne (Ne.symm (hnot TinyWA.Reg.target)),
        Function.update_of_ne (Ne.symm (hnot TinyWA.Reg.node)),
        Function.update_of_ne (Ne.symm (hnot TinyWA.Reg.base))]
    simp [y, x3, Data.set_regs, Function.update_of_ne hne_a, Function.update_of_ne hne_f,
      hframe r hnot, h1x]
  refine ⟨y, (h1a.seq (h1b.seq (h1c.seq (hex2.seq (h3a.seq h3b))))).mono (by omega),
    by simpa [y, x3] using hx2m,
    (hpres Reg.base (by decide)).trans hxb,
    (hpres Reg.node (by decide)).trans hxn,
    (hpres Reg.target (by decide)).trans hxt, ?_⟩
  cases hm : M.weightedAncestor wt u t with
  | none =>
    rw [hm] at hyres
    have hne : Reg.found ≠ Reg.ans := by decide
    simp [y, x3, Data.set_regs, Function.update_of_ne hne, hyres]
  | some a =>
    rw [hm] at hyres
    have hne : Reg.found ≠ Reg.ans := by decide
    exact ⟨by simp [y, x3, Data.set_regs, Function.update_of_ne hne, hyres.1],
      by simp [y, Data.set_regs, hyres.2]⟩

private theorem callHeavy_spec {w m subBase t : ℕ} (hw : 4 ≤ w)
    {T : RootedTree m} {wt toGlobal : Fin m → ℕ}
    (hmono : T.WeaklyIncreasing wt) (hwt_fit : ∀ v : Fin m, Fits w (wt v))
    (hlogw : Nat.log 2 m + 1 ≤ w)
    (S : HeavyPathWA.Structure w T wt (by omega)) (u : Fin m) (ht : Fits w t)
    (harena : Fits w (subBase + S.span))
    {x : Data 1120} {baseAddr uVal : ℕ}
    (hxb : x.regs Reg.base = baseAddr) (hxn : x.regs Reg.node = uVal)
    (hxt : x.regs Reg.target = t)
    (hcb : x.regs rCallBase = subBase) (hcn : x.regs rCallNode = u.val)
    (hrep : S.Rep toGlobal subBase x.mem) :
    ∃ y, ExecWithin w (callHeavy w) x y
        (13000006 + 160 * (Nat.log 2 (Nat.log 2 (wt u - t + 2) + 2) + 1)) ∧
      y.mem = x.mem ∧
      y.regs Reg.base = baseAddr ∧ y.regs Reg.node = uVal ∧ y.regs Reg.target = t ∧
      (match T.weightedAncestor wt u t with
       | some a => y.regs Reg.found = 1 ∧ y.regs Reg.ans = toGlobal a
       | none => y.regs Reg.found = 0) := by
  let x1a := x.set (embedSub HeavyPathWA.Reg.base) subBase
  let x1b := x1a.set (embedSub HeavyPathWA.Reg.node) u.val
  let x1 := x1b.set (embedSub HeavyPathWA.Reg.target) t
  have h1a : ExecWithin (B := .standard) w
      (.op (.copy (embedSub HeavyPathWA.Reg.base) rCallBase)) x x1a 1 := by
    simpa [x1a, hcb] using ExecWithin.copy (B := .standard) (w := w)
      (d := embedSub HeavyPathWA.Reg.base) (s := rCallBase) (x := x)
  have h1b : ExecWithin (B := .standard) w
      (.op (.copy (embedSub HeavyPathWA.Reg.node) rCallNode)) x1a x1b 1 := by
    have hne : rCallNode ≠ embedSub HeavyPathWA.Reg.base := by decide
    simpa [x1b, x1a, Data.set_regs, Function.update_of_ne hne, hcn] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := embedSub HeavyPathWA.Reg.node) (s := rCallNode) (x := x1a)
  have h1c : ExecWithin (B := .standard) w
      (.op (.copy (embedSub HeavyPathWA.Reg.target) Reg.target)) x1b x1 1 := by
    have hne1 : Reg.target ≠ embedSub HeavyPathWA.Reg.node := by decide
    have hne2 : Reg.target ≠ embedSub HeavyPathWA.Reg.base := by decide
    simpa [x1, x1b, x1a, Data.set_regs, Function.update_of_ne hne1, Function.update_of_ne hne2,
      hxt] using ExecWithin.copy (B := .standard) (w := w)
        (d := embedSub HeavyPathWA.Reg.target) (s := Reg.target) (x := x1b)
  let xc : Data 1088 := ⟨x1.regs ∘ embedSub, x1.mem⟩
  have hxc_b : xc.regs HeavyPathWA.Reg.base = subBase := by
    change x1.regs (embedSub HeavyPathWA.Reg.base) = subBase
    have h1 : embedSub HeavyPathWA.Reg.base ≠ embedSub HeavyPathWA.Reg.target := by decide
    have h2 : embedSub HeavyPathWA.Reg.base ≠ embedSub HeavyPathWA.Reg.node := by decide
    simp [x1, x1b, x1a, Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]
  have hxc_n : xc.regs HeavyPathWA.Reg.node = u.val := by
    change x1.regs (embedSub HeavyPathWA.Reg.node) = u.val
    have h1 : embedSub HeavyPathWA.Reg.node ≠ embedSub HeavyPathWA.Reg.target := by decide
    simp [x1, x1b, x1a, Data.set_regs, Function.update_of_ne h1]
  have hxc_t : xc.regs HeavyPathWA.Reg.target = t := by
    change x1.regs (embedSub HeavyPathWA.Reg.target) = t; simp [x1]
  obtain ⟨yc, hexc, hycm, _, _, _, hyres⟩ := HeavyPathWA.queryCode_spec hw hmono hwt_fit hlogw
    S u ht harena hxc_b hxc_n hxc_t hrep
  obtain ⟨x2, hex2, hcomap, hframe⟩ := ExecWithin.rename_post_of_exec embedSub_inj hexc
  have hx2m : x2.mem = x.mem := (congrArg Data.mem hcomap).trans hycm
  have hx2f : x2.regs (embedSub HeavyPathWA.Reg.found) = yc.regs HeavyPathWA.Reg.found :=
    congrArg (fun d => d.regs HeavyPathWA.Reg.found) hcomap
  have hx2a : x2.regs (embedSub HeavyPathWA.Reg.ans) = yc.regs HeavyPathWA.Reg.ans :=
    congrArg (fun d => d.regs HeavyPathWA.Reg.ans) hcomap
  let x3 := x2.set Reg.found (yc.regs HeavyPathWA.Reg.found)
  let y := x3.set Reg.ans (yc.regs HeavyPathWA.Reg.ans)
  have h3a : ExecWithin (B := .standard) w
      (.op (.copy Reg.found (embedSub HeavyPathWA.Reg.found))) x2 x3 1 := by
    simpa [x3, hx2f] using ExecWithin.copy (B := .standard) (w := w)
      (d := Reg.found) (s := embedSub HeavyPathWA.Reg.found) (x := x2)
  have h3b : ExecWithin (B := .standard) w
      (.op (.copy Reg.ans (embedSub HeavyPathWA.Reg.ans))) x3 y 1 := by
    have hne : embedSub HeavyPathWA.Reg.ans ≠ Reg.found := by decide
    simpa [y, x3, Data.set_regs, Function.update_of_ne hne, hx2a] using
      ExecWithin.copy (B := .standard) (w := w) (d := Reg.ans) (s := embedSub HeavyPathWA.Reg.ans)
        (x := x3)
  have hpres : ∀ r : Fin 1120, r.val < 3 → y.regs r = x.regs r := fun r hr => by
    have hnot : ∀ j, embedSub j ≠ r := fun j h => by
      have := congrArg Fin.val h; dsimp [embedSub] at this; omega
    have hne_f : r ≠ Reg.found := fun h => by rw [h] at hr; exact absurd hr (by decide)
    have hne_a : r ≠ Reg.ans := fun h => by rw [h] at hr; exact absurd hr (by decide)
    have h1x : x1.regs r = x.regs r := by
      simp [x1, x1b, x1a, Data.set_regs,
        Function.update_of_ne (Ne.symm (hnot HeavyPathWA.Reg.target)),
        Function.update_of_ne (Ne.symm (hnot HeavyPathWA.Reg.node)),
        Function.update_of_ne (Ne.symm (hnot HeavyPathWA.Reg.base))]
    simp [y, x3, Data.set_regs, Function.update_of_ne hne_a, Function.update_of_ne hne_f,
      hframe r hnot, h1x]
  refine ⟨y, (h1a.seq (h1b.seq (h1c.seq (hex2.seq (h3a.seq h3b))))).mono (by omega),
    by simpa [y, x3] using hx2m,
    (hpres Reg.base (by decide)).trans hxb,
    (hpres Reg.node (by decide)).trans hxn,
    (hpres Reg.target (by decide)).trans hxt, ?_⟩
  cases hm : T.weightedAncestor wt u t with
  | none =>
    rw [hm] at hyres
    have hne : Reg.found ≠ Reg.ans := by decide
    simp [y, x3, Data.set_regs, Function.update_of_ne hne, hyres]
  | some a =>
    rw [hm] at hyres
    have hne : Reg.found ≠ Reg.ans := by decide
    exact ⟨by simp [y, x3, Data.set_regs, Function.update_of_ne hne, hyres.1],
      by simp [y, Data.set_regs, hyres.2]⟩

/-! ## Helper lemmas for the 4-way dispatch in `LargeStructure` -/

private theorem log_log_mono_wt {a b t : ℕ} (h : a ≤ b) :
    Nat.log 2 (Nat.log 2 (a - t + 2) + 2) ≤ Nat.log 2 (Nat.log 2 (b - t + 2) + 2) :=
  Nat.log_mono_right (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2)

private theorem l1_call_correct {n : ℕ} {T : RootedTree n} {wt : Fin n → ℕ}
    (hmono : T.WeaklyIncreasing wt) (hn : 10 < n) {v : Fin n}
    (hv1 : T.isMacro (thresh1 n) v = false) (hv2 : T.isMacro (thresh2 n) v = true)
    {t : ℕ} (hge : wt (T.microRoot (thresh1 n) v) ≤ t) :
    let i : Fin (l1Roots T).length := ⟨l1TreeIdxOf T v, l1TreeIdxOf_lt hn hv1 hv2⟩
    let r₁ := l1Root T i
    let hanc : T.IsAncestor r₁ v := by
      dsimp only [r₁]; rw [l1Root_l1TreeIdxOf hn hv1 hv2]
      exact (T.microRoot_spec (thresh1_lt hn) hv1).1
    let v_sub : Fin (T.subtreeList r₁).length := ⟨T.subIdx r₁ v, T.subIdx_lt hanc⟩
    let hv_mac : (T.subTree r₁).isMacro (thresh2 n) v_sub = true := by
      rw [subTree_isMacro_eq, T.subNode_subIdx hanc]; exact hv2
    let v_pr : Fin ((T.subTree r₁).macroCount (thresh2 n)) :=
      ⟨(T.subTree r₁).macroIdx (thresh2 n) v_sub,
        (T.subTree r₁).macroIdx_lt (((T.subTree r₁).mem_macroList_iff _ _).mpr
          (((T.subTree r₁).isMacro_eq_true_iff _ _).mp hv_mac))⟩
    v_pr.val = l1LocalIdxOf T v ∧
    l1PrunedWt T wt i v_pr = wt v ∧
    ((l1PrunedTree T i).weightedAncestor (l1PrunedWt T wt i) v_pr t).map
      (fun j => T.subNode r₁ ((T.subTree r₁).macroNode (thresh2 n) j)) =
      T.weightedAncestor wt v t := by
  intro i r₁ hanc v_sub hv_mac v_pr
  have hr₁_eq : r₁ = T.microRoot (thresh1 n) v := l1Root_l1TreeIdxOf hn hv1 hv2
  have hv_pr_val : v_pr.val = l1LocalIdxOf T v := by
    have hanc' : T.IsAncestor (T.microRoot (thresh1 n) v) v :=
      (T.microRoot_spec (thresh1_lt hn) hv1).1
    rw [l1LocalIdxOf_of_isAncestor hanc']
    have hgen : ∀ (r : Fin n) (ha : T.IsAncestor r v),
        r = T.microRoot (thresh1 n) v →
        (T.subTree r).macroIdx (thresh2 n) ⟨T.subIdx r v, T.subIdx_lt ha⟩ =
        (T.subTree (T.microRoot (thresh1 n) v)).macroIdx (thresh2 n)
          ⟨T.subIdx (T.microRoot (thresh1 n) v) v, T.subIdx_lt hanc'⟩ := by
      intro r ha hr; subst hr; rfl
    exact hgen r₁ hanc hr₁_eq
  have hwt_eq : l1PrunedWt T wt i v_pr = wt v := by
    rw [l1PrunedWt_eq_wt]
    have hm : v_sub ∈ (T.subTree r₁).macroList (thresh2 n) :=
      ((T.subTree r₁).mem_macroList_iff _ _).mpr
        (((T.subTree r₁).isMacro_eq_true_iff _ _).mp hv_mac)
    rw [(T.subTree r₁).macroNode_macroIdx hm, T.subNode_subIdx hanc]
  have hmap : ((l1PrunedTree T i).weightedAncestor (l1PrunedWt T wt i) v_pr t).map
      (fun j => T.subNode r₁ ((T.subTree r₁).macroNode (thresh2 n) j)) =
      T.weightedAncestor wt v t := by
    have h1 := weightedAncestor_pruned_of_macro (T.subTree r₁) (fun k => wt (T.subNode r₁ k))
      (subTree_weaklyIncreasing T wt hmono r₁) (l1Root_size_gt T i) hv_mac t
    have h2 := weightedAncestor_subTree_of_ge T wt hmono hanc (t := t) (by rw [hr₁_eq]; exact hge)
    calc ((l1PrunedTree T i).weightedAncestor (l1PrunedWt T wt i) v_pr t).map
          (fun j => T.subNode r₁ ((T.subTree r₁).macroNode (thresh2 n) j))
        = (((l1PrunedTree T i).weightedAncestor (l1PrunedWt T wt i) v_pr t).map
            ((T.subTree r₁).macroNode (thresh2 n))).map (T.subNode r₁) := by
          rw [Option.map_map]; rfl
      _ = ((T.subTree r₁).weightedAncestor (fun k => wt (T.subNode r₁ k)) v_sub t).map
            (T.subNode r₁) := congrArg (Option.map (T.subNode r₁)) h1
      _ = T.weightedAncestor wt v t := h2
  exact ⟨hv_pr_val, hwt_eq, hmap⟩

private theorem l0_call_correct {n : ℕ} {T : RootedTree n} {wt : Fin n → ℕ}
    (hmono : T.WeaklyIncreasing wt) (hn : 10 < n) {v : Fin n}
    (hv1 : T.isMacro (thresh1 n) v = true) (t : ℕ) :
    let v_pr : Fin (T.macroCount (thresh1 n)) :=
      ⟨T.macroIdx (thresh1 n) v,
        T.macroIdx_lt ((T.mem_macroList_iff _ _).mpr ((T.isMacro_eq_true_iff _ _).mp hv1))⟩
    wt (T.macroNode (thresh1 n) v_pr) = wt v ∧
    ((T.prunedTree (thresh1 n) (thresh1_lt hn)).weightedAncestor
      (fun i => wt (T.macroNode (thresh1 n) i)) v_pr t).map (T.macroNode (thresh1 n)) =
      T.weightedAncestor wt v t := by
  intro v_pr
  have hm : v ∈ T.macroList (thresh1 n) :=
    (T.mem_macroList_iff _ _).mpr ((T.isMacro_eq_true_iff _ _).mp hv1)
  exact ⟨congrArg wt (T.macroNode_macroIdx hm),
    weightedAncestor_pruned_of_macro T wt hmono (thresh1_lt hn) hv1 t⟩

/-- Dispatch target returned by `largeDispatchCode`: either a Level-2 tiny tree, Level-0 tree,
or a Level-1 tree, carrying exact semantic equivalence and `wt v ≤ wt u`. -/
private def DispatchPost {w n : ℕ} {T : RootedTree n} {wt : Fin n → ℕ} {hw_pos : 0 < w}
    {hn : 10 < n} (B : LargeStructure w T wt hw_pos hn) (baseAddr t : ℕ) (u : Fin n)
    (ck cb cn : ℕ) : Prop :=
  (ck = 0 ∧ ∃ (i : Fin (l2Roots T).length) (u₂ : Fin (T.subtreeList (l2Root T i)).length),
    cb = B.l2Base baseAddr i ∧ cn = u₂.val ∧
    ((l2SubTree T i).weightedAncestor (l2SubWt T wt i) u₂ t).map (T.subNode (l2Root T i)) =
      T.weightedAncestor wt u t) ∨
  (ck = 1 ∧ ∃ u₀ : Fin (T.macroCount (thresh1 n)),
    cb = B.l0Base baseAddr ∧ cn = u₀.val ∧
    wt (T.macroNode (thresh1 n) u₀) ≤ wt u ∧
    ((T.prunedTree (thresh1 n) (thresh1_lt hn)).weightedAncestor
      (fun j => wt (T.macroNode (thresh1 n) j)) u₀ t).map (T.macroNode (thresh1 n)) =
      T.weightedAncestor wt u t) ∨
  (ck = 1 ∧ ∃ (i : Fin (l1Roots T).length)
      (u₁ : Fin ((T.subTree (l1Root T i)).macroCount (thresh2 n))),
    cb = B.l1Base baseAddr i ∧ cn = u₁.val ∧
    l1PrunedWt T wt i u₁ ≤ wt u ∧
    ((l1PrunedTree T i).weightedAncestor (l1PrunedWt T wt i) u₁ t).map
      (fun j => T.subNode (l1Root T i) ((T.subTree (l1Root T i)).macroNode (thresh2 n) j)) =
      T.weightedAncestor wt u t)

private theorem largeDispatch_spec {w n baseAddr t : ℕ} {T : RootedTree n} {wt : Fin n → ℕ}
    {hw_pos : 0 < w} {hn : 10 < n} (hmono : T.WeaklyIncreasing wt)
    (B : LargeStructure w T wt hw_pos hn) (u : Fin n)
    (harena : Fits w (baseAddr + B.span))
    {x : Data 1120}
    (hxb : x.regs Reg.base = baseAddr) (hxn : x.regs Reg.node = u.val)
    (hxt : x.regs Reg.target = t) (hxz : x.regs rZero = 0) (hxo : x.regs rOne = 1)
    (hx2 : x.regs rTwo = 2) (hx3 : x.regs rThree = 3) (hxl0 : x.regs rL0 = B.l0Base baseAddr)
    (hrep : B.Rep baseAddr x.mem) :
    ∃ y, ExecWithin w largeDispatchCode x y 45 ∧
      y.mem = x.mem ∧
      y.regs Reg.base = baseAddr ∧ y.regs Reg.node = u.val ∧ y.regs Reg.target = t ∧
      y.regs rZero = 0 ∧
      DispatchPost B baseAddr t u (y.regs rCallKind) (y.regs rCallBase) (y.regs rCallNode) := by
  have hab := B.array_bounds baseAddr
  have h10 : 10 ≤ B.span := hab.1
  have hf_b2 : Fits w (baseAddr + 2) := harena.of_le (by omega)
  have hf_b3 : Fits w (baseAddr + 2 + 1) := harena.of_le (by omega)
  have hf_b4 : Fits w (baseAddr + 2 + 1 + 1) := harena.of_le (by omega)
  have hf_b5 : Fits w (baseAddr + 2 + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b6 : Fits w (baseAddr + 2 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b7 : Fits w (baseAddr + 2 + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b8 : Fits w (baseAddr + 2 + 1 + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b9 : Fits w (baseAddr + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hm2 := hrep.hdr_kind
  have hm3 := hrep.hdr_t1; rw [show baseAddr + 3 = baseAddr + 2 + 1 by omega] at hm3
  have hm4 := hrep.hdr_t2; rw [show baseAddr + 4 = baseAddr + 2 + 1 + 1 by omega] at hm4
  have hm5 := hrep.hdr_n0; rw [show baseAddr + 5 = baseAddr + 2 + 1 + 1 + 1 by omega] at hm5
  have hm6 := hrep.hdr_b1; rw [show baseAddr + 6 = baseAddr + 2 + 1 + 1 + 1 + 1 by omega] at hm6
  have hm7 := hrep.hdr_n1
  rw [show baseAddr + 7 = baseAddr + 2 + 1 + 1 + 1 + 1 + 1 by omega] at hm7
  have hm8 := hrep.hdr_b2
  rw [show baseAddr + 8 = baseAddr + 2 + 1 + 1 + 1 + 1 + 1 + 1 by omega] at hm8
  have hm9 := hrep.hdr_n2
  rw [show baseAddr + 9 = baseAddr + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega] at hm9
  have hf_ku : Fits w (B.kindBase baseAddr + u.val) := harena.of_le (by omega)
  have hf_t1u : Fits w (B.thresh1ArrBase baseAddr + u.val) := harena.of_le (by omega)
  have hf_t2u : Fits w (B.thresh2ArrBase baseAddr + u.val) := harena.of_le (by omega)
  have hf_n0u : Fits w (B.node0ArrBase baseAddr + u.val) := harena.of_le (by omega)
  have hf_b1u : Fits w (B.base1ArrBase baseAddr + u.val) := harena.of_le (by omega)
  have hf_n1u : Fits w (B.node1ArrBase baseAddr + u.val) := harena.of_le (by omega)
  have hf_b2u : Fits w (B.base2ArrBase baseAddr + u.val) := harena.of_le (by omega)
  have hf_n2u : Fits w (B.node2ArrBase baseAddr + u.val) := harena.of_le (by omega)
  have hm_k := hrep.kind_rep u
  have hm_t1 := hrep.t1_rep u
  have hm_t2 := hrep.t2_rep u
  have hm_n0 := hrep.n0_rep u
  have hm_b1 := hrep.b1_rep u
  have hm_n1 := hrep.n1_rep u
  have hm_b2 := hrep.b2_rep u
  have hm_n2 := hrep.n2_rep u
  by_cases h1 : T.isMacro (thresh1 n) u = true
  · obtain ⟨hk, hn0⟩ := dispatch_case1 h1
    rw [hk] at hm_k; rw [hn0] at hm_n0
    refine WP.exists_execWithin ?_; unfold largeDispatchCode
    wram_exec [hxb, hxn, hxt, hxz, hxo, hx2, hx3, hxl0,
      hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
      hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_n0u, hm_n0]
    refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt], by wram_simp [hxz],
      Or.inr (Or.inl ⟨by wram_simp, ?_⟩)⟩
    have ⟨hwt, hmap⟩ := l0_call_correct hmono hn h1 t
    refine ⟨⟨T.macroIdx (thresh1 n) u, T.macroIdx_lt ((T.mem_macroList_iff _ _).mpr
      ((T.isMacro_eq_true_iff _ _).mp h1))⟩, by wram_simp, by wram_simp, by omega, hmap⟩
  · have h1f : T.isMacro (thresh1 n) u = false := Bool.eq_false_iff.mpr h1
    by_cases h2 : T.isMacro (thresh2 n) u = true
    · obtain ⟨hk, ht1, hn0, hb1, hn1⟩ := B.dispatch_case2 baseAddr h1f h2
      rw [hk] at hm_k; rw [ht1] at hm_t1; rw [hn0] at hm_n0; rw [hb1] at hm_b1; rw [hn1] at hm_n1
      set r₁ := T.microRoot (thresh1 n) u
      have hsp1 := T.microRoot_spec (thresh1_lt hn) h1f
      have hr₁_ne : r₁ ≠ T.root := by
        intro heq; have hrm : T.isMacro (thresh1 n) T.root = true :=
          (T.isMacro_eq_true_iff _ _).mpr (by rw [T.subtreeSize_root]; exact thresh1_lt hn)
        have hf : T.isMacro (thresh1 n) r₁ = false := hsp1.2.1
        rw [heq, hrm] at hf; exact Bool.noConfusion hf
      set p₁ := T.parent r₁
      have hp₁_anc : T.IsAncestor p₁ u := T.isAncestor_trans (T.isAncestor_parent r₁) hsp1.1
      have hi1_lt := l1TreeIdxOf_lt hn h1f h2
      by_cases hlt1 : t < wt r₁
      · refine WP.exists_execWithin ?_; unfold largeDispatchCode
        wram_exec [hxb, hxn, hxt, hxz, hxo, hx2, hx3, hxl0,
          hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
          hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t1u, hm_t1, hlt1, hf_n0u, hm_n0]
        refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt], by wram_simp [hxz],
          Or.inr (Or.inl ⟨by wram_simp, ?_⟩)⟩
        have ⟨hwt, hmap⟩ := l0_call_correct hmono hn hsp1.2.2 t
        have heq_wa := weightedAncestor_eq_parent_of_lt T wt hmono hsp1.1 hr₁_ne hlt1
        have hle_wt : wt p₁ ≤ wt u := hmono.ancestor_le hp₁_anc
        refine ⟨⟨T.macroIdx (thresh1 n) p₁, T.macroIdx_lt ((T.mem_macroList_iff _ _).mpr
          ((T.isMacro_eq_true_iff _ _).mp hsp1.2.2))⟩, by wram_simp, by wram_simp,
          by omega, hmap.trans heq_wa.symm⟩
      · refine WP.exists_execWithin ?_; unfold largeDispatchCode
        wram_exec [hxb, hxn, hxt, hxz, hxo, hx2, hx3, hxl0,
          hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
          hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t1u, hm_t1, hlt1,
          hf_b1u, hm_b1, hf_n1u, hm_n1]
        refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt], by wram_simp [hxz],
          Or.inr (Or.inr ⟨by wram_simp, ?_⟩)⟩
        have hcor := l1_call_correct hmono hn h1f h2 (show wt r₁ ≤ t by omega)
        dsimp only at hcor
        refine ⟨⟨l1TreeIdxOf T u, hi1_lt⟩, _, by wram_simp, by wram_simp [hcor.1],
          by omega, hcor.2.2⟩
    · have h2f : T.isMacro (thresh2 n) u = false := Bool.eq_false_iff.mpr h2
      set r₂ := T.microRoot (thresh2 n) u
      have hsp2 := T.microRoot_spec (thresh2_lt hn) h2f
      have hr₂_ne : r₂ ≠ T.root := by
        intro heq; have hrm : T.isMacro (thresh2 n) T.root = true :=
          (T.isMacro_eq_true_iff _ _).mpr (by rw [T.subtreeSize_root]; exact thresh2_lt hn)
        have hf : T.isMacro (thresh2 n) r₂ = false := hsp2.2.1
        rw [heq, hrm] at hf; exact Bool.noConfusion hf
      set p₂ := T.parent r₂
      have hp₂_anc : T.IsAncestor p₂ u := T.isAncestor_trans (T.isAncestor_parent r₂) hsp2.1
      have hi2_lt := l2TreeIdxOf_lt hn h2f
      by_cases hp₂m : T.isMacro (thresh1 n) p₂ = true
      · obtain ⟨hk, ht2, hb2, hn2, hn0⟩ := B.dispatch_case3 baseAddr h1f h2f hp₂m
        change nodeThresh2 T wt u = wt r₂ at ht2
        change nodeL2Idx T u = T.subIdx r₂ u at hn2
        change nodeL0Idx T u = T.macroIdx (thresh1 n) p₂ at hn0
        rw [hk] at hm_k; rw [ht2] at hm_t2; rw [hb2] at hm_b2; rw [hn2] at hm_n2; rw [hn0] at hm_n0
        by_cases hlt2 : t < wt r₂
        · refine WP.exists_execWithin ?_; unfold largeDispatchCode
          wram_exec [hxb, hxn, hxt, hxz, hxo, hx2, hx3, hxl0,
            hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
            hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t2u, hm_t2, hlt2, hf_n0u, hm_n0]
          refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt],
            by wram_simp [hxz], Or.inr (Or.inl ⟨by wram_simp, ?_⟩)⟩
          have ⟨hwt, hmap⟩ := l0_call_correct hmono hn hp₂m t
          have heq_wa := weightedAncestor_eq_parent_of_lt T wt hmono hsp2.1 hr₂_ne hlt2
          have hle_wt : wt p₂ ≤ wt u := hmono.ancestor_le hp₂_anc
          refine ⟨⟨T.macroIdx (thresh1 n) p₂, T.macroIdx_lt ((T.mem_macroList_iff _ _).mpr
            ((T.isMacro_eq_true_iff _ _).mp hp₂m))⟩, by wram_simp, by wram_simp,
            by omega, hmap.trans heq_wa.symm⟩
        · refine WP.exists_execWithin ?_; unfold largeDispatchCode
          wram_exec [hxb, hxn, hxt, hxz, hxo, hx2, hx3, hxl0,
            hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
            hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t2u, hm_t2, hlt2,
            hf_b2u, hm_b2, hf_n2u, hm_n2]
          refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt],
            by wram_simp [hxz], Or.inl ⟨by wram_simp, ?_⟩⟩
          set i₂ : Fin (l2Roots T).length := ⟨l2TreeIdxOf T u, hi2_lt⟩
          have hr₂_eq : l2Root T i₂ = r₂ := l2Root_l2TreeIdxOf hn h2f
          have hanc₂ : T.IsAncestor (l2Root T i₂) u := by rw [hr₂_eq]; exact hsp2.1
          have hmap := weightedAncestor_subTree_of_ge T wt hmono hanc₂ (t := t)
            (by rw [hr₂_eq]; omega)
          refine ⟨i₂, ⟨T.subIdx (l2Root T i₂) u, T.subIdx_lt hanc₂⟩, by wram_simp,
            by wram_simp [hr₂_eq], hmap⟩
      · have hp₂f : T.isMacro (thresh1 n) p₂ = false := Bool.eq_false_iff.mpr hp₂m
        set r₁ := T.microRoot (thresh1 n) p₂
        have hsp1 := T.microRoot_spec (thresh1_lt hn) hp₂f
        have hr₁_ne : r₁ ≠ T.root := by
          intro heq; have hrm : T.isMacro (thresh1 n) T.root = true :=
            (T.isMacro_eq_true_iff _ _).mpr (by rw [T.subtreeSize_root]; exact thresh1_lt hn)
          have hf : T.isMacro (thresh1 n) r₁ = false := hsp1.2.1
          rw [heq, hrm] at hf; exact Bool.noConfusion hf
        set p₁ := T.parent r₁
        have hp₁_anc : T.IsAncestor p₁ u :=
          T.isAncestor_trans (T.isAncestor_trans (T.isAncestor_parent r₁) hsp1.1) hp₂_anc
        have hi1_lt := l1TreeIdxOf_lt hn hp₂f hsp2.2.2
        obtain ⟨hk, ht2, hb2, hn2, ht1, hn0, hb1, hn1⟩ :=
          B.dispatch_case4 baseAddr h1f h2f hp₂f hsp2.2.2
        change nodeThresh2 T wt u = wt r₂ at ht2
        change nodeL2Idx T u = T.subIdx r₂ u at hn2
        change nodeThresh1 T wt u = wt r₁ at ht1
        change nodeL0Idx T u = T.macroIdx (thresh1 n) p₁ at hn0
        change B.nodeL1Base baseAddr u = B.l1Base baseAddr ⟨l1TreeIdxOf T p₂, hi1_lt⟩ at hb1
        change nodeL1Idx T u = l1LocalIdxOf T p₂ at hn1
        rw [hk] at hm_k; rw [ht2] at hm_t2; rw [hb2] at hm_b2; rw [hn2] at hm_n2
        rw [ht1] at hm_t1; rw [hn0] at hm_n0; rw [hb1] at hm_b1; rw [hn1] at hm_n1
        by_cases hlt2 : t < wt r₂
        · have heq_wa2 := weightedAncestor_eq_parent_of_lt T wt hmono hsp2.1 hr₂_ne hlt2
          by_cases hlt1 : t < wt r₁
          · refine WP.exists_execWithin ?_; unfold largeDispatchCode
            wram_exec [hxb, hxn, hxt, hxz, hxo, hx2, hx3, hxl0,
              hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
              hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t2u, hm_t2, hlt2,
              hf_t1u, hm_t1, hlt1, hf_n0u, hm_n0]
            refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt],
              by wram_simp [hxz], Or.inr (Or.inl ⟨by wram_simp, ?_⟩)⟩
            have ⟨hwt, hmap⟩ := l0_call_correct hmono hn hsp1.2.2 t
            have heq_wa1 := weightedAncestor_eq_parent_of_lt T wt hmono hsp1.1 hr₁_ne hlt1
            have hle_wt : wt p₁ ≤ wt u := hmono.ancestor_le hp₁_anc
            refine ⟨⟨T.macroIdx (thresh1 n) p₁, T.macroIdx_lt ((T.mem_macroList_iff _ _).mpr
              ((T.isMacro_eq_true_iff _ _).mp hsp1.2.2))⟩, by wram_simp, by wram_simp,
              by omega, hmap.trans (heq_wa1.symm.trans heq_wa2.symm)⟩
          · refine WP.exists_execWithin ?_; unfold largeDispatchCode
            wram_exec [hxb, hxn, hxt, hxz, hxo, hx2, hx3, hxl0,
              hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
              hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t2u, hm_t2, hlt2,
              hf_t1u, hm_t1, hlt1, hf_b1u, hm_b1, hf_n1u, hm_n1]
            refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt],
              by wram_simp [hxz], Or.inr (Or.inr ⟨by wram_simp, ?_⟩)⟩
            have hcor := l1_call_correct hmono hn hp₂f hsp2.2.2 (show wt r₁ ≤ t by omega)
            dsimp only at hcor
            have hle_wt : wt p₂ ≤ wt u := hmono.ancestor_le hp₂_anc
            refine ⟨⟨l1TreeIdxOf T p₂, hi1_lt⟩, _, by wram_simp, by wram_simp [hcor.1],
              by omega, hcor.2.2.trans heq_wa2.symm⟩
        · refine WP.exists_execWithin ?_; unfold largeDispatchCode
          wram_exec [hxb, hxn, hxt, hxz, hxo, hx2, hx3, hxl0,
            hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hf_b9,
            hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hf_ku, hm_k, hf_t2u, hm_t2, hlt2,
            hf_b2u, hm_b2, hf_n2u, hm_n2]
          refine ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt],
            by wram_simp [hxz], Or.inl ⟨by wram_simp, ?_⟩⟩
          set i₂ : Fin (l2Roots T).length := ⟨l2TreeIdxOf T u, hi2_lt⟩
          have hr₂_eq : l2Root T i₂ = r₂ := l2Root_l2TreeIdxOf hn h2f
          have hanc₂ : T.IsAncestor (l2Root T i₂) u := by rw [hr₂_eq]; exact hsp2.1
          have hmap := weightedAncestor_subTree_of_ge T wt hmono hanc₂ (t := t)
            (by rw [hr₂_eq]; omega)
          refine ⟨i₂, ⟨T.subIdx (l2Root T i₂) u, T.subIdx_lt hanc₂⟩, by wram_simp,
            by wram_simp [hr₂_eq], hmap⟩

/-! ## Verification of `WeightedAncestor.queryCode` (`ℕ`-weighted trees) -/

/-- **Main `ℕ`-weighted ancestor specification on the standard word RAM.**
Given `S : WeightedAncestor.Structure w T wt` at `baseAddr` (`S.span ≤ 1630 * n + 40`),
`WeightedAncestor.queryCode w` answers any query `(u, t)` in at most
`13000100 + 160 * (Nat.log 2 (Nat.log 2 (wt u - t + 2) + 2) + 1)` standard word-RAM instructions,
preserving memory and input registers. -/
theorem queryCode_spec {w n baseAddr t : ℕ} (hw : 4 ≤ w)
    {T : RootedTree n} {wt : Fin n → ℕ}
    (hmono : T.WeaklyIncreasing wt) (hwt_fit : ∀ v : Fin n, Fits w (wt v))
    (S : Structure w T wt (by omega)) (u : Fin n) (ht : Fits w t)
    (harena : Fits w (baseAddr + S.span))
    {x : Data 1120}
    (hxb : x.regs Reg.base = baseAddr) (hxn : x.regs Reg.node = u.val)
    (hxt : x.regs Reg.target = t)
    (hrep : S.Rep baseAddr x.mem) :
    ∃ y, ExecWithin w (queryCode w) x y
        (13000100 + 160 * (Nat.log 2 (Nat.log 2 (wt u - t + 2) + 2) + 1)) ∧
      y.mem = x.mem ∧
      y.regs Reg.base = baseAddr ∧ y.regs Reg.node = u.val ∧ y.regs Reg.target = t ∧
      (match T.weightedAncestor wt u t with
       | some a => y.regs Reg.found = 1 ∧ y.regs Reg.ans = a.val
       | none => y.regs Reg.found = 0) := by
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 u)
  unfold queryCode
  cases S with
  | small hn tiny =>
    rw [Structure.span_small] at harena
    rw [Structure.rep_small_iff] at hrep
    obtain ⟨hm0, hm1, htrep⟩ := hrep
    have hsp_tiny := tiny.span_of_le (le_refl 10)
    have hf0 : Fits w 0 := fits_zero w
    have hf1 : Fits w 1 := harena.of_le (by omega)
    have hf2 : Fits w 2 := harena.of_le (by omega)
    have hf3 : Fits w 3 := harena.of_le (by omega)
    have hf_b1 : Fits w (baseAddr + 1) := harena.of_le (by omega)
    have hinit : ∃ x₁, ExecWithin (B := .standard) w (ram[
        rZero ← #0; rOne ← #1; rTwo ← #2; rThree ← #3;
        Reg.found ← rZero; Reg.ans ← rZero;
        rMode ← *Reg.base;
        rTmp ← Reg.base + rOne; rL0 ← *rTmp ]) x x₁ 9 ∧
        x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.node = u.val ∧
        x₁.regs Reg.target = t ∧ x₁.regs rZero = 0 ∧ x₁.regs rMode = 0 ∧
        x₁.regs rL0 = baseAddr + 10 := by
      refine WP.exists_execWithin ?_
      wram_exec [hxb, hxn, hxt, hf0, hf1, hf2, hf3, hf_b1, hm0, hm1]
      exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt],
        by wram_simp, by wram_simp, by wram_simp⟩
    obtain ⟨x₁, hex1, hx1m, hx1b, hx1n, hx1t, hx1z, hx1m0, hx1l0⟩ := hinit
    have hcond1 : (Cond.eq rMode rZero).Holds x₁ := by simp [Cond.holds_eq, hx1m0, hx1z]
    have hset : ∃ x₂, ExecWithin (B := .standard) w
        (ram[ rCallKind ← rZero; rCallBase ← rL0; rCallNode ← Reg.node ]) x₁ x₂ 3 ∧
        x₂.mem = x.mem ∧ x₂.regs Reg.base = baseAddr ∧ x₂.regs Reg.node = u.val ∧
        x₂.regs Reg.target = t ∧ x₂.regs rZero = 0 ∧ x₂.regs rCallKind = 0 ∧
        x₂.regs rCallBase = baseAddr + 10 ∧ x₂.regs rCallNode = u.val := by
      refine WP.exists_execWithin ?_
      wram_exec [hx1z, hx1l0, hx1n]
      exact ⟨hx1m, by wram_simp [hx1b], by wram_simp [hx1n], by wram_simp [hx1t],
        by wram_simp [hx1z], by wram_simp, by wram_simp, by wram_simp⟩
    obtain ⟨x₂, hex2, hx2m, hx2b, hx2n, hx2t, hx2z, hx2ck, hx2cb, hx2cn⟩ := hset
    have hcond2 : (Cond.eq rCallKind rZero).Holds x₂ := by simp [Cond.holds_eq, hx2ck, hx2z]
    obtain ⟨y, hex3, hym, hyb, hyn, hyt, hyres⟩ :=
      callTiny_spec hw hn (fun h => absurd (le_refl 10) h)
      hmono hwt_fit tiny u ht (harena.of_le (by omega))
      (fun h => absurd (le_refl 10) h) hx2b hx2n hx2t hx2cb hx2cn (by rw [hx2m]; exact htrep)
      (fun h => absurd (le_refl 10) h)
    exact ⟨y, (hex1.seq ((ExecWithin.branch_pos hcond1 hex2).seq
        (ExecWithin.branch_pos hcond2 hex3))).mono (by omega),
      hym.trans hx2m, hyb, hyn, hyt, hyres⟩
  | large hn B =>
    rw [Structure.span_large] at harena
    rw [Structure.rep_large_iff] at hrep
    have hab := B.array_bounds baseAddr
    have h10 : 10 ≤ B.span := hab.1
    have hn_fit : Fits w n := harena.of_le (by omega)
    have hlogw_n : Nat.log 2 n + 1 ≤ w := thresh1_le_w_of_fits hn_pos hn_fit
    have hf0 : Fits w 0 := fits_zero w
    have hf1 : Fits w 1 := harena.of_le (by omega)
    have hf2 : Fits w 2 := harena.of_le (by omega)
    have hf3 : Fits w 3 := harena.of_le (by omega)
    have hf_b1 : Fits w (baseAddr + 1) := harena.of_le (by omega)
    have hm0 := hrep.hdr_mode; have hm1 := hrep.hdr_l0
    have hinit : ∃ x₁, ExecWithin (B := .standard) w (ram[
        rZero ← #0; rOne ← #1; rTwo ← #2; rThree ← #3;
        Reg.found ← rZero; Reg.ans ← rZero;
        rMode ← *Reg.base;
        rTmp ← Reg.base + rOne; rL0 ← *rTmp ]) x x₁ 9 ∧
        x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.node = u.val ∧
        x₁.regs Reg.target = t ∧ x₁.regs rZero = 0 ∧ x₁.regs rOne = 1 ∧
        x₁.regs rTwo = 2 ∧ x₁.regs rThree = 3 ∧ x₁.regs rMode = 1 ∧
        x₁.regs rL0 = B.l0Base baseAddr := by
      refine WP.exists_execWithin ?_
      wram_exec [hxb, hxn, hxt, hf0, hf1, hf2, hf3, hf_b1, hm0, hm1]
      exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    obtain ⟨x₁, hex1, hx1m, hx1b, hx1n, hx1t, hx1z, hx1o, hx12, hx13, hx1m0, hx1l0⟩ := hinit
    have hcond1 : ¬(Cond.eq rMode rZero).Holds x₁ := by simp [Cond.holds_eq, hx1m0, hx1z]
    obtain ⟨x₂, hex2, hx2m, hx2b, hx2n, hx2t, hx2z, hpost⟩ := largeDispatch_spec hmono B u harena
      hx1b hx1n hx1t hx1z hx1o hx12 hx13 hx1l0 (by rw [hx1m]; exact hrep)
    rw [hx1m] at hx2m
    rcases hpost with ⟨hck, i, u₂, hcb, hcn, hmap⟩ | ⟨hck, u₀, hcb, hcn, hwt_le, hmap⟩ |
      ⟨hck, i, u₁, hcb, hcn, hwt_le, hmap⟩
    · have hcond2 : (Cond.eq rCallKind rZero).Holds x₂ := by simp [Cond.holds_eq, hck, hx2z]
      obtain ⟨y, hex3, hym, hyb, hyn, hyt, hyres⟩ := callTiny_spec hw (l2Root_size_le T i)
        (fun _ => thresh2_le_w_of_fits hn_pos hn_fit) (l2SubTree_weaklyIncreasing T wt hmono i)
        (fun j => hwt_fit _) (B.l2 i) u₂ ht (harena.of_le (B.l2Base_add_le baseAddr i))
        (fun hc => harena.of_le (B.uTableBase_add_universal_le baseAddr hc))
        hx2b hx2n hx2t hcb hcn (by rw [hx2m]; exact hrep.l2_rep i)
        (fun hc => by rw [hx2m]; exact hrep.ut_rep hc)
      exact ⟨y, (hex1.seq ((ExecWithin.branch_neg hcond1 hex2).seq
          (ExecWithin.branch_pos hcond2 hex3))).mono (by omega),
        hym.trans hx2m, hyb, hyn, hyt, by
          rw [← hmap]
          cases hm : (l2SubTree T i).weightedAncestor (l2SubWt T wt i) u₂ t <;>
            rw [hm] at hyres <;> simpa [l2SubToGlobal_eq] using hyres⟩
    · have hcond2 : ¬(Cond.eq rCallKind rZero).Holds x₂ := by simp [Cond.holds_eq, hck, hx2z]
      have hm0_le : T.macroCount (thresh1 n) ≤ n := T.macroCount_le _
      obtain ⟨y, hex3, hym, hyb, hyn, hyt, hyres⟩ := callHeavy_spec hw
        (prunedTree_weaklyIncreasing T wt hmono (thresh1_lt hn)) (fun j => hwt_fit _)
        (le_trans (Nat.add_le_add_right (Nat.log_mono_right hm0_le) 1) hlogw_n)
        B.l0 u₀ ht (harena.of_le (B.l0Base_add_le baseAddr))
        hx2b hx2n hx2t hcb hcn (by rw [hx2m]; exact hrep.l0_rep)
      have hlog := log_log_mono_wt (t := t) hwt_le
      exact ⟨y, (hex1.seq ((ExecWithin.branch_neg hcond1 hex2).seq
          (ExecWithin.branch_neg hcond2 hex3))).mono (by omega),
        hym.trans hx2m, hyb, hyn, hyt, by
          rw [← hmap]
          cases hm : (T.prunedTree (thresh1 n) (thresh1_lt hn)).weightedAncestor
            (fun j => wt (T.macroNode (thresh1 n) j)) u₀ t <;>
            rw [hm] at hyres <;> simpa using hyres⟩
    · have hcond2 : ¬(Cond.eq rCallKind rZero).Holds x₂ := by simp [Cond.holds_eq, hck, hx2z]
      have hm1_le : (T.subTree (l1Root T i)).macroCount (thresh2 n) ≤ n := by
        have h1 := (T.subTree (l1Root T i)).macroCount_le (thresh2 n)
        have h2 : (T.subtreeList (l1Root T i)).length ≤ n := by
          rw [T.subtreeList_length]; exact T.subtreeSize_le _
        omega
      obtain ⟨y, hex3, hym, hyb, hyn, hyt, hyres⟩ := callHeavy_spec hw
        (l1PrunedTree_weaklyIncreasing T wt hmono i) (fun j => hwt_fit _)
        (le_trans (Nat.add_le_add_right (Nat.log_mono_right hm1_le) 1) hlogw_n)
        (B.l1 i) u₁ ht (harena.of_le (B.l1Base_add_le baseAddr i))
        hx2b hx2n hx2t hcb hcn (by rw [hx2m]; exact hrep.l1_rep i)
      have hlog := log_log_mono_wt (t := t) hwt_le
      exact ⟨y, (hex1.seq ((ExecWithin.branch_neg hcond1 hex2).seq
          (ExecWithin.branch_neg hcond2 hex3))).mono (by omega),
        hym.trans hx2m, hyb, hyn, hyt, by
          rw [← hmap]
          cases hm : (l1PrunedTree T i).weightedAncestor (l1PrunedWt T wt i) u₁ t <;>
            rw [hm] at hyres <;> simpa [l1PrunedToGlobal_eq] using hyres⟩

/-! ## Theorem 3 (`thm:weighted`, `main.tex:585-587`) for `ℤ`-weighted trees -/

/-- Order-preserving positive shift `ℤ → ℕ` mapping `wt root ↦ 1`, so `0` acts as a sentinel for
targets strictly below `wt root`. -/
def shiftIntWeightPos {n : ℕ} (T : RootedTree n) (wt : Fin n → ℤ) (u : Fin n) : ℕ :=
  (wt u - wt T.root).toNat + 1

/-- Corresponding query-target shift `ℤ → ℕ`: `0` when `t < wt root`, else `(t - wt root) + 1`. -/
def shiftIntTarget {n : ℕ} (T : RootedTree n) (wt : Fin n → ℤ) (t : ℤ) : ℕ :=
  if t < wt T.root then 0 else (t - wt T.root).toNat + 1

theorem shiftIntWeightPos_weaklyIncreasing {n : ℕ} (T : RootedTree n) {wt : Fin n → ℤ}
    (hw : T.WeaklyIncreasing wt) :
    T.WeaklyIncreasing (shiftIntWeightPos T wt) := by
  intro u hne
  have h1 := hw.ancestor_le (T.isAncestor_root (T.parent u))
  have h2 := hw u hne
  unfold shiftIntWeightPos; omega

theorem shiftIntWeightPos_sub_le {n : ℕ} (T : RootedTree n) {wt : Fin n → ℤ}
    (hw : T.WeaklyIncreasing wt) (u : Fin n) (t : ℤ) :
    shiftIntWeightPos T wt u - shiftIntTarget T wt t ≤ (wt u - t).toNat := by
  have hru := hw.ancestor_le (T.isAncestor_root u)
  unfold shiftIntWeightPos shiftIntTarget
  split_ifs <;> omega

theorem isWeightedAncestor_int_iff_shiftPos {n : ℕ} (T : RootedTree n) {wt : Fin n → ℤ}
    (hw : T.WeaklyIncreasing wt) (u a : Fin n) (t : ℤ) :
    T.IsWeightedAncestor wt u t a ↔
      T.IsWeightedAncestor (shiftIntWeightPos T wt) u (shiftIntTarget T wt t) a := by
  have hle : ∀ v : Fin n, wt v ≤ t ↔ shiftIntWeightPos T wt v ≤ shiftIntTarget T wt t := by
    intro v
    have hrv := hw.ancestor_le (T.isAncestor_root v)
    unfold shiftIntWeightPos shiftIntTarget
    split_ifs <;> omega
  exact T.isWeightedAncestor_iff_of_le_iff hle

/-- **Theorem 3 (`thm:weighted`, Navarro & Olivares, `arXiv:2606.31030`, `main.tex:585-587`)**:
Weighted ancestor queries `(u, t)` on any `n`-node rooted tree with weakly increasing integer
weights `wt : Fin n → ℤ` are solved on the standard word RAM in `O(1 + log log((wt u - t)₊ + 2))`
worst-case time (`≤ 13000100 + 160 * (Nat.log 2 (Nat.log 2 ((wt u - t).toNat + 2) + 2) + 1)`
instructions) using an `O(n)`-space data structure (`≤ 1630 * n + 40` machine words). -/
theorem weighted_ancestor_theorem {w n baseAddr : ℕ} (hw : 4 ≤ w)
    (T : RootedTree n) (wt : Fin n → ℤ) (hmono : T.WeaklyIncreasing wt)
    (hwt_fit : ∀ v : Fin n, Fits w (shiftIntWeightPos T wt v))
    (harena_bound : Fits w (baseAddr + (1630 * n + 40)))
    (bg : ℕ → ℕ) (hbg : ∀ a, Fits w (bg a)) :
    ∃ (span : ℕ) (mem : ℕ → ℕ),
      span ≤ 1630 * n + 40 ∧
      (∀ a, a < baseAddr ∨ baseAddr + span ≤ a → mem a = bg a) ∧
      (∀ a, Fits w (mem a)) ∧
      ∀ (u : Fin n) (t : ℤ), Fits w (shiftIntTarget T wt t) →
        ∀ (x : Data 1120),
          x.mem = mem → x.regs Reg.base = baseAddr →
          x.regs Reg.node = u.val → x.regs Reg.target = shiftIntTarget T wt t →
          ∃ y, ExecWithin w (queryCode w) x y
              (13000100 + 160 * (Nat.log 2 (Nat.log 2 ((wt u - t).toNat + 2) + 2) + 1)) ∧
            y.mem = mem ∧
            y.regs Reg.base = baseAddr ∧ y.regs Reg.node = u.val ∧
            y.regs Reg.target = shiftIntTarget T wt t ∧
            ((∃ a : Fin n, T.IsWeightedAncestor wt u t a ∧
                y.regs Reg.found = 1 ∧ y.regs Reg.ans = a.val) ∨
             ((∀ a : Fin n, ¬ T.IsWeightedAncestor wt u t a) ∧ y.regs Reg.found = 0)) := by
  have hmono' := shiftIntWeightPos_weaklyIncreasing T hmono
  have hsize : 6 * n ≤ 2 ^ w := by unfold Fits at harena_bound; omega
  obtain ⟨S⟩ := exists_structure hw T (shiftIntWeightPos T wt) hmono' hwt_fit hsize
  have hsp := S.span_le
  have harena : Fits w (baseAddr + S.span) := harena_bound.of_le (by omega)
  refine ⟨S.span, S.writeMem baseAddr bg, hsp,
    fun a ha => S.writeMem_outside baseAddr bg ha,
    S.writeMem_fits hw hbg hwt_fit harena, ?_⟩
  intro u t ht x hxm hxb hxn hxt
  obtain ⟨y, hex, hym, hyb, hyn, hyt, hyres⟩ := queryCode_spec hw hmono' hwt_fit S u ht harena
    hxb hxn hxt (by rw [hxm]; exact S.rep_writeMem baseAddr bg)
  have hsub := shiftIntWeightPos_sub_le T hmono u t
  have hlog : Nat.log 2 (Nat.log 2 (shiftIntWeightPos T wt u - shiftIntTarget T wt t + 2) + 2) ≤
      Nat.log 2 (Nat.log 2 ((wt u - t).toNat + 2) + 2) :=
    Nat.log_mono_right (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2)
  refine ⟨y, hex.mono (by omega), hym.trans hxm, hyb, hyn, hyt, ?_⟩
  cases hwa : T.weightedAncestor (shiftIntWeightPos T wt) u (shiftIntTarget T wt t) with
  | none =>
    rw [hwa] at hyres
    right; refine ⟨fun a ha => ?_, hyres⟩
    have ha' := (isWeightedAncestor_int_iff_shiftPos T hmono u a t).mp ha
    have hsome := (T.weightedAncestor_eq_some_iff hmono').mpr ha'
    rw [hwa] at hsome; exact absurd hsome (by simp)
  | some a =>
    rw [hwa] at hyres
    left
    have ha' := (T.weightedAncestor_eq_some_iff hmono').mp hwa
    exact ⟨a, (isWeightedAncestor_int_iff_shiftPos T hmono u a t).mpr ha', hyres.1, hyres.2⟩

/-! ## Unconditional non-degenerate joint witness for Theorem 3 -/

private def witnessTree12 : RootedTree 12 where
  root := ⟨0, by decide⟩
  parent := fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨(i.val - 1) / 2, by omega⟩
  depth := fun i => Nat.log 2 (i.val + 1)
  parent_root := by decide
  depth_root := by decide
  depth_parent := by
    intro i hi
    have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp only [hne, ↓reduceIte]
    have heq : (i.val - 1) / 2 + 1 = (i.val + 1) / 2 := by omega
    rw [heq, Nat.log_div_base 2 (i.val + 1)]
    have hpos : 1 ≤ Nat.log 2 (i.val + 1) :=
      Nat.le_log_of_pow_le (by omega) (by omega)
    omega

private def witnessWt12 (i : Fin 12) : ℤ :=
  if i.val = 9 then 3 else (Nat.log 2 (i.val + 1) : ℤ) * 5 - 7

/-- **Non-degenerate joint witness for `weighted_ancestor_theorem`**: on a concrete 12-node
branching binary tree (`10 < 12`, exercising the full 3-level `LargeStructure`) with negative
integer weights and equal-weight plateaus (`wt 4 = wt 9 = 3`), all hypotheses of
`weighted_ancestor_theorem` hold unconditionally and queries return the exact weighted ancestors
(including both interior match `u = 10, t = 4 ↦ 4` and below-root miss `t = -10 ↦ found = 0`). -/
theorem weighted_ancestor_witness :
    ∃ (span : ℕ) (mem : ℕ → ℕ),
      span ≤ 1630 * 12 + 40 ∧
      (∀ a, Fits 16 (mem a)) ∧
      (∀ x : Data 1120, x.mem = mem → x.regs Reg.base = 100 →
        x.regs Reg.node = 10 → x.regs Reg.target = 12 →
        ∃ y, ExecWithin 16 (queryCode 16) x y 13000700 ∧
          y.regs Reg.found = 1 ∧ y.regs Reg.ans = 4) ∧
      (∀ x : Data 1120, x.mem = mem → x.regs Reg.base = 100 →
        x.regs Reg.node = 10 → x.regs Reg.target = 0 →
        ∃ y, ExecWithin 16 (queryCode 16) x y 13000700 ∧
          y.regs Reg.found = 0) := by
  have hmono : witnessTree12.WeaklyIncreasing witnessWt12 := by
    intro u hu
    fin_cases u <;> first | exact absurd rfl hu | decide
  have hwt_fit : ∀ v : Fin 12, Fits 16 (shiftIntWeightPos witnessTree12 witnessWt12 v) := by
    intro v; fin_cases v <;> decide
  obtain ⟨span, mem, hsp, _, hmem_fit, hq⟩ := weighted_ancestor_theorem (w := 16) (baseAddr := 100)
    (by decide) witnessTree12 witnessWt12 hmono hwt_fit (by decide)
    (fun _ => 0) (fun _ => by decide)
  refine ⟨span, mem, hsp, hmem_fit, ?_, ?_⟩
  · intro x hxm hxb hxn hxt
    have ht12 : shiftIntTarget witnessTree12 witnessWt12 4 = 12 := by decide
    obtain ⟨y, hex, _, _, _, _, hres⟩ :=
      hq ⟨10, by decide⟩ 4 (by decide) x hxm hxb hxn (hxt.trans ht12.symm)
    have hwa4 : witnessTree12.IsWeightedAncestor witnessWt12 ⟨10, by decide⟩ 4 ⟨4, by decide⟩ := by
      have hp10 : witnessTree12.parent ⟨10, by decide⟩ = ⟨4, by decide⟩ := by decide
      refine ⟨hp10 ▸ witnessTree12.isAncestor_parent ⟨10, by decide⟩, by decide, fun b hb hbt => ?_⟩
      by_cases h10 : b = ⟨10, by decide⟩
      · subst h10; exact absurd hbt (by decide)
      · exact hp10 ▸ witnessTree12.isAncestor_parent_of_strict hb h10
    rcases hres with ⟨a, ha, hf, hans⟩ | ⟨hnone, _⟩
    · have ha4 : a = ⟨4, by decide⟩ := ha.unique hwa4
      exact ⟨y, hex.mono (by decide), hf, by simpa [ha4] using hans⟩
    · exact absurd hwa4 (hnone ⟨4, by decide⟩)
  · intro x hxm hxb hxn hxt
    have ht0 : shiftIntTarget witnessTree12 witnessWt12 (-10) = 0 := by decide
    obtain ⟨y, hex, _, _, _, _, hres⟩ :=
      hq ⟨10, by decide⟩ (-10) (by decide) x hxm hxb hxn (hxt.trans ht0.symm)
    rcases hres with ⟨a, ha, _, _⟩ | ⟨_, hf⟩
    · have hle : witnessWt12 witnessTree12.root ≤ witnessWt12 a :=
        hmono.ancestor_le (witnessTree12.isAncestor_root a)
      have hlt : witnessWt12 a ≤ -10 := ha.2.1
      have hrt : witnessWt12 witnessTree12.root = -7 := by decide
      omega
    · exact ⟨y, hex.mono (by decide), hf⟩

end Papers.arxiv_2606_31030.WeightedAncestor
