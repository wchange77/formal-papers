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

public import Papers.arxiv_2606_31030.CDAWGBlindProg
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.WramOmega

/-!
# Complete `O(m)` Word-RAM Blind Search and Grammar Verification (`searchAndVerifyCode`)

This module combines Phase 1 (`CDAWGBlindProg.lean`) with Phase 2 (extraction-stack
initialization from `pathGrammarNodes`), Phase 3 (`O(m)` prefix verification via
`popCharCode` in `CDAWGGrammarProg.lean`), and Phase 4 (locus / unique-position output),
completing Section 3.2 of the paper (`main.tex:387-411`) in `≤ 400700 * m + 200` standard
Word-RAM instructions on the `O(e_T)`-space `CDAWGIndex` without storing `T`.

## Main definitions

* `Papers.arxiv_2606_31030.CDAWGGrammar.searchAndVerifyCode`: complete `Code .standard 920`
  program performing `O(m)` blind search and grammar verification.

## Main results

* `Papers.arxiv_2606_31030.CDAWGGrammar.searchAndVerifyCode_spec`: exact correctness,
  `≤ 400700 * m + 200` worst-case instruction bound, and scratch-memory frame preservation.
-/

public section

namespace Papers.arxiv_2606_31030.CDAWGGrammar

open Cslib.WordRAM
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.FKS
open Papers.arxiv_2606_31030.LevelAncestor

/-! ## Section 1: Phases 2–4 and full program (`Code .standard 920`) -/

/-- Push `(rNode, 0)` onto the extraction stack iff `0 < grDepth[rNode]`. -/
def pushZeroIfPos : Code .standard 920 :=
  .seq (ram[
    rTmp ← #14; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
    rTmp ← rTmp + rNode; rTmp3 ← *rTmp
  ]) <|
  .branch (.lt rZero rTmp3)
    (ram[
      rTmp ← rSp + rSp; rTmp ← rStkBase + rTmp;
      *rTmp ← rNode;
      rTmp ← rTmp + rOne; *rTmp ← rZero;
      rSp ← rSp + rOne
    ])
    (ram[ rZero ← rZero ])

/-- Initialize the extraction stack from the `rNEdges` edge indices recorded in
`[scratch, scratch + rNEdges)`, pushing `pathGrammarNodes` in reverse order and skipping
empty (depth-`0`) grammar nodes. -/
def initStackCode : Code .standard 920 :=
  .seq (ram[
    rStkBase ← SearchReg.scratch + SearchReg.patLen;
    rSp ← #0;
    rTmp ← #15; rTmp ← SearchReg.base + rTmp; rLaBase ← *rTmp;
    rTmp ← #5; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
    rTmp ← rTmp + rU; rNode ← *rTmp
  ]) <|
  .seq pushZeroIfPos <|
  .seq (ram[ rI ← rNEdges ]) <|
  .seq (.loop (.lt rOne rI)
    (.seq (ram[
      rI ← rI - rOne;
      rTmp ← SearchReg.scratch + rI; rEdgeIdx ← *rTmp;
      rTmp ← #11; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
      rTmp ← rTmp + rEdgeIdx; rNode ← *rTmp
    ]) pushZeroIfPos)) <|
  .seq (ram[
    rEdgeIdx ← *SearchReg.scratch;
    rTmp ← #10; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
    rTmp ← rTmp + rEdgeIdx; rNode ← *rTmp
  ]) pushZeroIfPos

/-- Verify the first `m = SearchReg.patLen` characters of the extraction stack against
`P[0..m-1]`, clearing `rOk ← 0` on any mismatch. -/
def verifyLoop (w : ℕ) : Code .standard 920 :=
  .seq (ram[ rI ← #0 ]) <|
  .loop (.lt rI SearchReg.patLen)
    (.seq (popCharCode w) <|
     .seq (ram[ rTmp ← SearchReg.patPtr + rI; rTmp2 ← *rTmp ]) <|
     .seq (.branch (.eq rChar rTmp2)
       (ram[ rZero ← rZero ])
       (ram[ rOk ← #0 ])) <|
     (ram[ rI ← rI + rOne ]))

/-- Write caller-visible search results (`found`, `locus`, `pathLen`, `isSink`, `uniquePos`). -/
def finishCode : Code .standard 920 :=
  .seq (ram[ SearchReg.found ← rOk ]) <|
  .branch (.eq rOk rOne)
    (.seq (ram[
      SearchReg.locus ← rU;
      SearchReg.pathLen ← rH;
      rTmp ← SearchReg.base + rTwo; rTmp2 ← *rTmp
    ]) <|
     .branch (.eq rU rTmp2)
       (ram[
         SearchReg.isSink ← #1;
         rTmp ← #9; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
         rTmp ← rTmp + rLastEdge; rTmp2 ← *rTmp;
         rTmp ← #3; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
         rTmp ← rTmp + rPrevU; rTmp3 ← *rTmp;
         rTmp3 ← rTmp3 - rPrevH;
         SearchReg.uniquePos ← rTmp2 + rTmp3
       ])
       (ram[ SearchReg.isSink ← #0; SearchReg.uniquePos ← #0 ]))
    (ram[
      SearchReg.locus ← #0; SearchReg.pathLen ← #0;
      SearchReg.isSink ← #0; SearchReg.uniquePos ← #0
    ])

/-- Complete `O(m)` Word-RAM blind search + grammar verification on `CDAWGIndex`. -/
def searchAndVerifyCode (w : ℕ) : Code .standard 920 :=
  .seq (ram[
    rZero ← #0; rOne ← #1; rTwo ← #2;
    rTmp ← SearchReg.base + rOne; rU ← *rTmp;
    rH ← #0; rNEdges ← #0; rLastEdge ← #0; rPrevU ← #0; rPrevH ← #0; rOk ← #1
  ]) <|
  .seq setBlindCond <|
  .seq (.loop (.eq rI rOne) (.seq blindStepBody setBlindCond)) <|
  .seq (.branch (.eq rOk rOne)
    (.seq initStackCode (verifyLoop w))
    (ram[ rZero ← rZero ])) <|
  finishCode

/-! ## Section 2: Filtered non-empty stack frames -/

private def filterPosFrames {G : ℕ} (gr : BinarySLP G) (nodes : List (Fin G)) :
    List (Fin G × ℕ) :=
  (nodes.filter (fun A => decide (0 < gr.leftTree.depth A))).map (fun A => (A, 0))

private theorem filterPosFrames_cons {G : ℕ} (gr : BinarySLP G) (A : Fin G)
    (ns : List (Fin G)) :
    filterPosFrames gr (A :: ns) =
      if 0 < gr.leftTree.depth A then (A, 0) :: filterPosFrames gr ns
      else filterPosFrames gr ns := by
  unfold filterPosFrames
  by_cases h : 0 < gr.leftTree.depth A <;> simp [h]

private theorem filterPosFrames_valid {G : ℕ} (gr : BinarySLP G) (nodes : List (Fin G)) :
    StackValid gr (filterPosFrames gr nodes) := by
  intro p hp
  simp only [filterPosFrames, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨A, ⟨_, hpos⟩, rfl⟩ := hp
  exact Or.inl ⟨rfl, hpos⟩

private theorem filterPosFrames_length_le {G : ℕ} (gr : BinarySLP G) (nodes : List (Fin G)) :
    (filterPosFrames gr nodes).length ≤ nodes.length := by
  unfold filterPosFrames; rw [List.length_map]; exact List.length_filter_le _ _

private theorem stackEval_filterPosFrames {G : ℕ} (gr : BinarySLP G) (nodes : List (Fin G)) :
    stackEval gr (filterPosFrames gr nodes) = (nodes.map gr.eval).flatten := by
  induction nodes with
  | nil => simp [filterPosFrames, stackEval_nil]
  | cons A ns ih =>
    rw [filterPosFrames_cons]
    by_cases h : 0 < gr.leftTree.depth A
    · rw [ite_eq_left h]
      simp [stackEval_cons, ih]
    · rw [ite_eq_right h]
      have h0 : gr.leftTree.depth A = 0 := by omega
      have hroot : A = gr.leftTree.root := (gr.leftTree.depth_eq_zero_iff A).mp h0
      simp [ih, hroot, gr.eval_root]

/-! ## Section 3: Phase 2 — Grammar extraction stack initialization -/

private theorem pushZeroIfPos_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : CDAWGIndex w S sentinel hno hpos)
    {baseAddr m scratchAddr : ℕ}
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hscr_arena : Fits w (scratchAddr + 5 * m + 16))
    (hdisj_idx : baseAddr + idx.span ≤ scratchAddr ∨ scratchAddr + 5 * m + 16 ≤ baseAddr)
    {A : Fin (grammarSize S sentinel)} {nodes : List (Fin (grammarSize S sentinel))}
    (hlen : (filterPosFrames (cdawgSLP hno hpos) nodes).length ≤ m)
    {x : Data 920}
    (hxb : x.regs SearchReg.base = baseAddr)
    (hxz : x.regs rZero = 0) (hxo : x.regs rOne = 1)
    (hxsb : x.regs rStkBase = scratchAddr + m)
    (hxsp : x.regs rSp = (filterPosFrames (cdawgSLP hno hpos) nodes).length)
    (hxnd : x.regs rNode = A.val)
    (hrep : idx.Rep baseAddr x.mem)
    (hstk : StackRep (scratchAddr + m) (filterPosFrames (cdawgSLP hno hpos) nodes) x.mem) :
    ∃ y, ExecWithin w pushZeroIfPos x y 15 ∧
      (∀ a, a < scratchAddr + m ∨ scratchAddr + 5 * m + 16 ≤ a → y.mem a = x.mem a) ∧
      idx.Rep baseAddr y.mem ∧
      StackRep (scratchAddr + m) (filterPosFrames (cdawgSLP hno hpos) (A :: nodes)) y.mem ∧
      y.regs rSp = (filterPosFrames (cdawgSLP hno hpos) (A :: nodes)).length ∧
      (∀ r : Fin 920, r ∉ ([rTmp, rTmp3, rSp] : List (Fin 920)) → y.regs r = x.regs r) := by
  set gr := cdawgSLP hno hpos
  set stk := filterPosFrames gr nodes
  have hstk_len : stk.length ≤ m := hlen
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14, ho15⟩ :=
    idx.layout_eqs baseAddr
  have hf14 : Fits w 14 := fits_small hw (by omega)
  have hf_b14 : Fits w (baseAddr + 14) := hidx_arena.of_le (by omega)
  have hf_gdp : Fits w (CDAWGIndex.grDepthBase S sentinel baseAddr + A.val) :=
    hidx_arena.of_le (by have := A.isLt; omega)
  have hload : ∃ x₁, ExecWithin (B := .standard) w (ram[
      rTmp ← #14; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
      rTmp ← rTmp + rNode; rTmp3 ← *rTmp ]) x x₁ 5 ∧
      x₁.mem = x.mem ∧ x₁.regs rTmp3 = gr.leftTree.depth A ∧
      (∀ r : Fin 920, r ≠ rTmp → r ≠ rTmp3 → x₁.regs r = x.regs r) := by
    refine WP.exists_execWithin ?_
    have hb14 := hrep.hdr14
    have hgd : x.mem (CDAWGIndex.grDepthBase S sentinel baseAddr + A.val) = gr.leftTree.depth A :=
      hrep.grDepth_rep A
    wram_exec [hf14, hxb, hf_b14, hb14, hxnd, hf_gdp, hgd]
    refine ⟨rfl, by wram_simp, fun r h1 h2 => ?_⟩
    simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]
  obtain ⟨x₁, hex1, hx1m, hx1dp, hx1pres⟩ := hload
  have hx1z : x₁.regs rZero = 0 := (hx1pres rZero (by decide) (by decide)).trans hxz
  rw [filterPosFrames_cons]
  by_cases hposA : 0 < gr.leftTree.depth A
  · rw [ite_eq_left hposA]
    have hcond : (Cond.lt rZero rTmp3).Holds x₁ := by simp [Cond.holds_lt, hx1z, hx1dp, hposA]
    have hx1sp : x₁.regs rSp = stk.length := (hx1pres rSp (by decide) (by decide)).trans hxsp
    have hx1sb : x₁.regs rStkBase = scratchAddr + m :=
      (hx1pres rStkBase (by decide) (by decide)).trans hxsb
    have hx1nd : x₁.regs rNode = A.val := (hx1pres rNode (by decide) (by decide)).trans hxnd
    have hx1o : x₁.regs rOne = 1 := (hx1pres rOne (by decide) (by decide)).trans hxo
    have hf_dbl : Fits w (stk.length + stk.length) := hscr_arena.of_le (by omega)
    have hf_p0 : Fits w (scratchAddr + m + (stk.length + stk.length)) :=
      hscr_arena.of_le (by omega)
    have hf_p1 : Fits w (scratchAddr + m + (stk.length + stk.length) + 1) :=
      hscr_arena.of_le (by omega)
    have hf_sp1 : Fits w (stk.length + 1) := hscr_arena.of_le (by omega)
    have hpush : ∃ y, ExecWithin (B := .standard) w (ram[
        rTmp ← rSp + rSp; rTmp ← rStkBase + rTmp;
        *rTmp ← rNode; rTmp ← rTmp + rOne; *rTmp ← rZero;
        rSp ← rSp + rOne ]) x₁ y 6 ∧
        y.mem = Function.update
          (Function.update x.mem (scratchAddr + m + (stk.length + stk.length)) A.val)
          (scratchAddr + m + (stk.length + stk.length) + 1) 0 ∧
        y.regs rSp = stk.length + 1 ∧
        (∀ r : Fin 920, r ≠ rTmp → r ≠ rSp → y.regs r = x₁.regs r) := by
      refine WP.exists_execWithin ?_
      wram_exec [hx1sp, hf_dbl, hx1sb, hf_p0, hx1nd, hx1o, hf_p1, hx1z, hf_sp1]
      refine ⟨by simp [Data.write, Data.set, hx1m], by wram_simp, fun r h1 h2 => ?_⟩
      simp [Data.set_regs, Data.write, Function.update_of_ne h1, Function.update_of_ne h2]
    obtain ⟨y, hex2, hym, hysp, hypres⟩ := hpush
    refine ⟨y, (hex1.seq (ExecWithin.branch_pos hcond hex2)).mono (by omega),
      fun a ha => by
        rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
      hrep.congr (fun a ha1 ha2 => by
        rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]),
      stackRep_push (stk := stk) hstk
        (fun a ha1 ha2 => by
          rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
        (by rw [hym, Function.update_of_ne (by omega), two_mul, Function.update_self])
        (by rw [hym, two_mul, Function.update_self]),
      by simpa [stk] using hysp,
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        exact (hypres r hr.1 hr.2.2).trans (hx1pres r hr.1 hr.2.1)⟩
  · rw [ite_eq_right hposA]
    have hcond : ¬ (Cond.lt rZero rTmp3).Holds x₁ := by simp [Cond.holds_lt, hx1z, hx1dp, hposA]
    refine ⟨x₁, (hex1.seq (ExecWithin.branch_neg hcond (noop_exec x₁))).mono (by omega),
      fun a _ => congrFun hx1m a, by rw [hx1m]; exact hrep, by rw [hx1m]; exact hstk,
      (hx1pres rSp (by decide) (by decide)).trans hxsp,
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        exact hx1pres r hr.1 hr.2.1⟩

private theorem initStackCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : CDAWGIndex w S sentinel hno hpos)
    {baseAddr patPtr m scratchAddr : ℕ}
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hscr_arena : Fits w (scratchAddr + 5 * m + 16))
    (hdisj_idx : baseAddr + idx.span ≤ scratchAddr ∨ scratchAddr + 5 * m + 16 ≤ baseAddr)
    {u_end : Fin (numNodes S sentinel)}
    {edges : List (RightEdge (numNodes S sentinel))}
    (hp : IsRightPath S sentinel edges) (hedges_le : edges.length ≤ m)
    (hlast_dst : (edges.getLast hp.1).dst = u_end)
    {x : Data 920}
    (hxb : x.regs SearchReg.base = baseAddr)
    (hxp : x.regs SearchReg.patPtr = patPtr)
    (hxm : x.regs SearchReg.patLen = m)
    (hxs : x.regs SearchReg.scratch = scratchAddr)
    (hxz : x.regs rZero = 0) (hxo : x.regs rOne = 1) (hx2 : x.regs rTwo = 2)
    (hxu : x.regs rU = u_end.val) (hxn : x.regs rNEdges = edges.length)
    (hrep : idx.Rep baseAddr x.mem)
    (hearr : ∀ k (hk : k < edges.length),
      x.mem (scratchAddr + k) = rightEdgeIdx S sentinel (edges[k]'hk)) :
    let stk := filterPosFrames (cdawgSLP hno hpos) (pathGrammarNodes S sentinel edges)
    ∃ y, ExecWithin w initStackCode x y (35 * m + 55) ∧
      (∀ a, a < scratchAddr + m ∨ scratchAddr + 5 * m + 16 ≤ a → y.mem a = x.mem a) ∧
      idx.Rep baseAddr y.mem ∧
      StackRep (scratchAddr + m) stk y.mem ∧
      y.regs SearchReg.base = baseAddr ∧ y.regs SearchReg.patPtr = patPtr ∧
      y.regs SearchReg.patLen = m ∧ y.regs SearchReg.scratch = scratchAddr ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧
      y.regs rU = u_end.val ∧ y.regs rH = x.regs rH ∧ y.regs rLastEdge = x.regs rLastEdge ∧
      y.regs rPrevU = x.regs rPrevU ∧ y.regs rPrevH = x.regs rPrevH ∧
      y.regs rOk = x.regs rOk ∧
      y.regs rStkBase = scratchAddr + m ∧ y.regs rSp = stk.length ∧
      y.regs rLaBase = CDAWGIndex.laBase S sentinel baseAddr := by
  set gr := cdawgSLP hno hpos
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14, ho15⟩ :=
    idx.layout_eqs baseAddr
  have hf5 : Fits w 5 := fits_small hw (by omega)
  have hf10 : Fits w 10 := fits_small hw (by omega)
  have hf11 : Fits w 11 := fits_small hw (by omega)
  have hf15 : Fits w 15 := fits_small hw (by omega)
  have hf_sb : Fits w (scratchAddr + m) := hscr_arena.of_le (by omega)
  have hf_b5 : Fits w (baseAddr + 5) := hidx_arena.of_le (by omega)
  have hf_b10 : Fits w (baseAddr + 10) := hidx_arena.of_le (by omega)
  have hf_b11 : Fits w (baseAddr + 11) := hidx_arena.of_le (by omega)
  have hf_b15 : Fits w (baseAddr + 15) := hidx_arena.of_le (by omega)
  have hf_sl : Fits w (CDAWGIndex.nodeSlinkLBase S sentinel baseAddr + u_end.val) :=
    hidx_arena.of_le (by have := u_end.isLt; omega)
  have hinit1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      rStkBase ← SearchReg.scratch + SearchReg.patLen;
      rSp ← #0;
      rTmp ← #15; rTmp ← SearchReg.base + rTmp; rLaBase ← *rTmp;
      rTmp ← #5; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
      rTmp ← rTmp + rU; rNode ← *rTmp ]) x x₁ 10 ∧
      x₁.mem = x.mem ∧ x₁.regs rStkBase = scratchAddr + m ∧ x₁.regs rSp = 0 ∧
      x₁.regs rLaBase = CDAWGIndex.laBase S sentinel baseAddr ∧
      x₁.regs rNode = (lId S sentinel (slink S sentinel u_end)).val ∧
      (∀ r : Fin 920, r ∉ ([rStkBase, rSp, rTmp, rLaBase, rNode] : List (Fin 920)) →
        x₁.regs r = x.regs r) := by
    refine WP.exists_execWithin ?_
    have hb15 := hrep.hdr15
    have hb5 := hrep.hdr5
    have hsl := hrep.nodeSlinkL_rep u_end
    wram_exec [hxs, hxm, hf_sb, fits_zero w, hf15, hxb, hf_b15, hb15, hf5, hf_b5, hb5,
      hxu, hf_sl, hsl]
    refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
      Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
      Function.update_of_ne hr.2.2.2.2]
  obtain ⟨x₁, hex1, hx1m, hx1sb, hx1sp, hx1la, hx1nd, hx1pres⟩ := hinit1
  have hstk0 : StackRep (scratchAddr + m) (filterPosFrames gr []) x₁.mem := fun k hk => by
    simp [filterPosFrames] at hk
  obtain ⟨x₂, hex2, hx2out, hx2rep, hx2stk, hx2sp, hx2pres⟩ :=
    pushZeroIfPos_spec hw idx hidx_arena hscr_arena hdisj_idx (nodes := [])
      (by simp [filterPosFrames])
      ((hx1pres _ (by decide)).trans hxb) ((hx1pres _ (by decide)).trans hxz)
      ((hx1pres _ (by decide)).trans hxo) hx1sb (by simpa [filterPosFrames] using hx1sp) hx1nd
      (by rw [hx1m]; exact hrep) hstk0
  let x₃ := x₂.set rI edges.length
  have hex3 : ExecWithin (B := .standard) w (ram[ rI ← rNEdges ]) x₂ x₃ 1 := by
    have hx2n : x₂.regs rNEdges = edges.length :=
      (hx2pres _ (by decide)).trans ((hx1pres _ (by decide)).trans hxn)
    simpa [x₃, hx2n] using
      ExecWithin.copy (B := .standard) (w := w) (d := rI) (s := rNEdges) (x := x₂)
  let tailNodes (k : ℕ) : List (Fin (grammarSize S sentinel)) :=
    (edges.drop k).map (tailAfter S sentinel) ++ [lId S sentinel (slink S sentinel u_end)]
  have hloop : ∀ k, 1 ≤ k → k ≤ edges.length →
      ∀ s : Data 920,
        s.regs SearchReg.base = baseAddr → s.regs SearchReg.scratch = scratchAddr →
        s.regs rZero = 0 → s.regs rOne = 1 →
        s.regs rStkBase = scratchAddr + m → s.regs rI = k →
        s.regs rSp = (filterPosFrames gr (tailNodes k)).length →
        idx.Rep baseAddr s.mem →
        (∀ j (hj : j < edges.length),
          s.mem (scratchAddr + j) = rightEdgeIdx S sentinel (edges[j]'hj)) →
        StackRep (scratchAddr + m) (filterPosFrames gr (tailNodes k)) s.mem →
        ∃ t, ExecWithin w (.loop (.lt rOne rI)
            (.seq (ram[
              rI ← rI - rOne;
              rTmp ← SearchReg.scratch + rI; rEdgeIdx ← *rTmp;
              rTmp ← #11; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
              rTmp ← rTmp + rEdgeIdx; rNode ← *rTmp
            ]) pushZeroIfPos)) s t (28 * (k - 1) + 2) ∧
          (∀ a, a < scratchAddr + m ∨ scratchAddr + 5 * m + 16 ≤ a → t.mem a = s.mem a) ∧
          idx.Rep baseAddr t.mem ∧
          StackRep (scratchAddr + m) (filterPosFrames gr (tailNodes 1)) t.mem ∧
          t.regs rSp = (filterPosFrames gr (tailNodes 1)).length ∧
          (∀ r : Fin 920, r ∉ ([rI, rTmp, rEdgeIdx, rNode, rTmp3, rSp] : List (Fin 920)) →
            t.regs r = s.regs r) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k' ih =>
      intro _ hkle s hsb hss hsz hso hssb hsi hssp hsrep hsearr hsstk
      by_cases hk1 : k' = 0
      · subst hk1
        have hcond : ¬ (Cond.lt rOne rI).Holds s := by simp [Cond.holds_lt, hso, hsi]
        exact ⟨s, (ExecWithin.loop_exit hcond).mono (by omega), fun _ _ => rfl, hsrep, hsstk,
          hssp, fun _ _ => rfl⟩
      · have hcond : (Cond.lt rOne rI).Holds s := by simp [Cond.holds_lt, hso, hsi]; omega
        have hklt : k' < edges.length := by omega
        set e := edges[k']'hklt
        have he_all : e ∈ allRightEdges S sentinel := hp.2.1 e (List.getElem_mem hklt)
        have he_idx_lt : rightEdgeIdx S sentinel e < eRight S sentinel := rightEdgeIdx_lt he_all
        have he_get : (allRightEdges S sentinel)[rightEdgeIdx S sentinel e]'he_idx_lt = e :=
          allRightEdges_getElem_rightEdgeIdx he_all
        have hf_k' : Fits w k' := hscr_arena.of_le (by omega)
        have hf_sck : Fits w (scratchAddr + k') := hscr_arena.of_le (by omega)
        have hf_ta : Fits w (CDAWGIndex.edgeTailAfterBase S sentinel baseAddr +
            rightEdgeIdx S sentinel e) := hidx_arena.of_le (by omega)
        have hload : ∃ s₁, ExecWithin (B := .standard) w (ram[
            rI ← rI - rOne;
            rTmp ← SearchReg.scratch + rI; rEdgeIdx ← *rTmp;
            rTmp ← #11; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
            rTmp ← rTmp + rEdgeIdx; rNode ← *rTmp ]) s s₁ 8 ∧
            s₁.mem = s.mem ∧ s₁.regs rI = k' ∧
            s₁.regs rNode = (tailAfter S sentinel e).val ∧
            (∀ r : Fin 920, r ∉ ([rI, rTmp, rEdgeIdx, rNode] : List (Fin 920)) →
              s₁.regs r = s.regs r) := by
          refine WP.exists_execWithin ?_
          have hse := hsearr k' hklt
          have hb11 := hsrep.hdr11
          have hta : s.mem (CDAWGIndex.edgeTailAfterBase S sentinel baseAddr +
              rightEdgeIdx S sentinel e) = (tailAfter S sentinel e).val := by
            have := hsrep.edgeTailAfter_rep ⟨rightEdgeIdx S sentinel e, he_idx_lt⟩
            simpa only [he_get] using this
          have hsub : k' + 1 - 1 = k' := by omega
          wram_exec [hsi, hso, hsub, hf_k', hss, hf_sck, hse, hf11, hsb, hf_b11, hb11, hf_ta, hta]
          refine ⟨rfl, by wram_simp [hsub],
            by wram_simp [hsub, hse, hb11]; exact hta, fun r hr => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
            Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2]
        obtain ⟨s₁, hex_l, hs1m, hs1i, hs1nd, hs1pres⟩ := hload
        have hlen_succ : (filterPosFrames gr (tailNodes (k' + 1))).length ≤ m := by
          have h1 := filterPosFrames_length_le gr (tailNodes (k' + 1))
          have h2 : (tailNodes (k' + 1)).length = edges.length - (k' + 1) + 1 := by simp [tailNodes]
          omega
        obtain ⟨s₂, hex_p, hs2out, hs2rep, hs2stk, hs2sp, hs2pres⟩ :=
          pushZeroIfPos_spec hw idx hidx_arena hscr_arena hdisj_idx (nodes := tailNodes (k' + 1))
            hlen_succ
            ((hs1pres _ (by decide)).trans hsb) ((hs1pres _ (by decide)).trans hsz)
            ((hs1pres _ (by decide)).trans hso) ((hs1pres _ (by decide)).trans hssb)
            ((hs1pres _ (by decide)).trans hssp) hs1nd (by rw [hs1m]; exact hsrep)
            (by rw [hs1m]; exact hsstk)
        have hdrop_eq : tailNodes k' = tailAfter S sentinel e :: tailNodes (k' + 1) := by
          dsimp only [tailNodes]
          rw [← List.cons_getElem_drop_succ (h := hklt)]; rfl
        have hs2earr : ∀ j (hj : j < edges.length),
            s₂.mem (scratchAddr + j) = rightEdgeIdx S sentinel (edges[j]'hj) := fun j hj =>
          (hs2out _ (Or.inl (by omega))).trans (by rw [hs1m]; exact hsearr j hj)
        obtain ⟨t, hext, htout, htrep, htstk, htsp, htpres⟩ :=
          ih (by omega) (by omega) s₂
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hsb))
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hss))
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hsz))
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hso))
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hssb))
            ((hs2pres _ (by decide)).trans hs1i)
            (by rw [hdrop_eq]; exact hs2sp) hs2rep hs2earr (by rw [hdrop_eq]; exact hs2stk)
        refine ⟨t, (ExecWithin.loop_iter hcond (hex_l.seq hex_p) hext).mono (by omega),
          fun a ha => (htout a ha).trans ((hs2out a ha).trans (congrFun hs1m a)),
          htrep, htstk, htsp, fun r hr => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        exact (htpres r (by simp [hr])).trans
          ((hs2pres r (by simp [hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2])).trans
            (hs1pres r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1])))
  have hedges_pos : 1 ≤ edges.length := List.length_pos_of_ne_nil hp.1
  have hdrop_all : tailNodes edges.length = [lId S sentinel (slink S sentinel u_end)] := by
    simp [tailNodes]
  have hx3earr : ∀ j (hj : j < edges.length),
      x₃.mem (scratchAddr + j) = rightEdgeIdx S sentinel (edges[j]'hj) := fun j hj =>
    (hx2out _ (Or.inl (by omega))).trans (by rw [hx1m]; exact hearr j hj)
  obtain ⟨x₄, hex4, hx4out, hx4rep, hx4stk, hx4sp, hx4pres⟩ :=
    hloop edges.length hedges_pos (le_refl _) x₃
      (by simp only [x₃, Data.set_regs, Function.update_of_ne (by decide : SearchReg.base ≠ rI)]
          exact (hx2pres _ (by decide)).trans ((hx1pres _ (by decide)).trans hxb))
      (by simp only [x₃, Data.set_regs,
            Function.update_of_ne (by decide : SearchReg.scratch ≠ rI)]
          exact (hx2pres _ (by decide)).trans ((hx1pres _ (by decide)).trans hxs))
      (by simp only [x₃, Data.set_regs, Function.update_of_ne (by decide : rZero ≠ rI)]
          exact (hx2pres _ (by decide)).trans ((hx1pres _ (by decide)).trans hxz))
      (by simp only [x₃, Data.set_regs, Function.update_of_ne (by decide : rOne ≠ rI)]
          exact (hx2pres _ (by decide)).trans ((hx1pres _ (by decide)).trans hxo))
      (by simp only [x₃, Data.set_regs, Function.update_of_ne (by decide : rStkBase ≠ rI)]
          exact (hx2pres _ (by decide)).trans hx1sb)
      (by simp [x₃, Data.set_regs])
      (by rw [hdrop_all]
          simp only [x₃, Data.set_regs, Function.update_of_ne (by decide : rSp ≠ rI)]
          exact hx2sp)
      (by simpa [x₃] using hx2rep) hx3earr (by rw [hdrop_all]; simpa [x₃] using hx2stk)
  cases edges with
  | nil => exact absurd rfl hp.1
  | cons e₁ rest =>
    have he1_all : e₁ ∈ allRightEdges S sentinel := hp.2.1 e₁ (by simp)
    have he1_idx_lt : rightEdgeIdx S sentinel e₁ < eRight S sentinel := rightEdgeIdx_lt he1_all
    have he1_get : (allRightEdges S sentinel)[rightEdgeIdx S sentinel e₁]'he1_idx_lt = e₁ :=
      allRightEdges_getElem_rightEdgeIdx he1_all
    have hf_ts : Fits w (CDAWGIndex.edgeTailStartBase S sentinel baseAddr +
        rightEdgeIdx S sentinel e₁) := hidx_arena.of_le (by omega)
    have hget4 : ∀ r : Fin 920,
        r ∉ ([rI, rTmp, rEdgeIdx, rNode, rTmp3, rSp, rStkBase, rLaBase] : List (Fin 920)) →
        x₄.regs r = x.regs r := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hx4pres r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1])]
      simp only [x₃, Data.set_regs, Function.update_of_ne hr.1]
      exact (hx2pres r (by simp [hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1])).trans
        (hx1pres r (by simp [hr.2.1, hr.2.2.2.1, hr.2.2.2.2.2.1,
          hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2]))
    have hx4s : x₄.regs SearchReg.scratch = scratchAddr := (hget4 _ (by decide)).trans hxs
    have hx4b : x₄.regs SearchReg.base = baseAddr := (hget4 _ (by decide)).trans hxb
    have hx4_e0 : x₄.mem scratchAddr = rightEdgeIdx S sentinel e₁ := by
      have h1 := hx4out scratchAddr (Or.inl (by simp only [List.length_cons] at hedges_le; omega))
      have h2 := hx3earr 0 (by simp)
      simpa using h1.trans h2
    have hload0 : ∃ x₅, ExecWithin (B := .standard) w (ram[
        rEdgeIdx ← *SearchReg.scratch;
        rTmp ← #10; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
        rTmp ← rTmp + rEdgeIdx; rNode ← *rTmp ]) x₄ x₅ 6 ∧
        x₅.mem = x₄.mem ∧ x₅.regs rNode = (tailStart S sentinel e₁).val ∧
        (∀ r : Fin 920,
          r ≠ rEdgeIdx → r ≠ rTmp → r ≠ rNode → x₅.regs r = x₄.regs r) := by
      refine WP.exists_execWithin ?_
      have hb10 := hx4rep.hdr10
      have hts : x₄.mem (CDAWGIndex.edgeTailStartBase S sentinel baseAddr +
          rightEdgeIdx S sentinel e₁) = (tailStart S sentinel e₁).val := by
        have := hx4rep.edgeTailStart_rep ⟨rightEdgeIdx S sentinel e₁, he1_idx_lt⟩
        simpa only [he1_get] using this
      wram_exec [hx4s, hx4_e0, hf10, hx4b, hf_b10, hb10, hf_ts, hts]
      refine ⟨rfl, by wram_simp, fun r h1 h2 h3 => ?_⟩
      simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3]
    obtain ⟨x₅, hex5, hx5m, hx5nd, hx5pres⟩ := hload0
    have hlen_1 : (filterPosFrames gr (tailNodes 1)).length ≤ m := by
      have h1 := filterPosFrames_length_le gr (tailNodes 1)
      have h2 : (tailNodes 1).length = rest.length + 1 := by simp [tailNodes]
      simp only [List.length_cons] at hedges_le; omega
    have hx4sb : x₄.regs rStkBase = scratchAddr + m := by
      rw [hx4pres rStkBase (by decide)]
      simp only [x₃, Data.set_regs, Function.update_of_ne (by decide : rStkBase ≠ rI)]
      exact (hx2pres _ (by decide)).trans hx1sb
    have hx4la : x₄.regs rLaBase = CDAWGIndex.laBase S sentinel baseAddr := by
      rw [hx4pres rLaBase (by decide)]
      simp only [x₃, Data.set_regs, Function.update_of_ne (by decide : rLaBase ≠ rI)]
      exact (hx2pres _ (by decide)).trans hx1la
    obtain ⟨y, hex6, hyout, hyrep, hystk, hysp, hypres⟩ :=
      pushZeroIfPos_spec hw idx hidx_arena hscr_arena hdisj_idx (nodes := tailNodes 1) hlen_1
        ((hx5pres _ (by decide) (by decide) (by decide)).trans hx4b)
        ((hx5pres _ (by decide) (by decide) (by decide)).trans ((hget4 _ (by decide)).trans hxz))
        ((hx5pres _ (by decide) (by decide) (by decide)).trans ((hget4 _ (by decide)).trans hxo))
        ((hx5pres _ (by decide) (by decide) (by decide)).trans hx4sb)
        ((hx5pres _ (by decide) (by decide) (by decide)).trans hx4sp)
        hx5nd (by rw [hx5m]; exact hx4rep) (by rw [hx5m]; exact hx4stk)
    have hpg : pathGrammarNodes S sentinel (e₁ :: rest) =
        tailStart S sentinel e₁ :: tailNodes 1 := by
      rw [pathGrammarNodes_cons, hlast_dst]; rfl
    have hgety : ∀ r : Fin 920,
        r ∉ ([rI, rTmp, rEdgeIdx, rNode, rTmp3, rSp, rStkBase, rLaBase] : List (Fin 920)) →
        y.regs r = x.regs r := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact (hypres r (by simp [hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1])).trans
        ((hx5pres r hr.2.2.1 hr.2.1 hr.2.2.2.1).trans (hget4 r (by simp [hr])))
    have hbudget : 10 + (15 + (1 + (28 * ((e₁ :: rest).length - 1) + 2 + (6 + 15)))) ≤
        35 * m + 55 := by
      simp only [List.length_cons] at hedges_le ⊢; omega
    refine ⟨y, (hex1.seq (hex2.seq (hex3.seq (hex4.seq (hex5.seq hex6))))).mono hbudget,
      fun a ha => (hyout a ha).trans ((congrFun hx5m a).trans
        ((hx4out a ha).trans ((hx2out a ha).trans (congrFun hx1m a)))),
      hyrep, by rw [hpg]; exact hystk,
      (hgety _ (by decide)).trans hxb, (hgety _ (by decide)).trans hxp,
      (hgety _ (by decide)).trans hxm, (hgety _ (by decide)).trans hxs,
      (hgety _ (by decide)).trans hxz, (hgety _ (by decide)).trans hxo,
      (hgety _ (by decide)).trans hx2, (hgety _ (by decide)).trans hxu,
      hgety _ (by decide), hgety _ (by decide), hgety _ (by decide), hgety _ (by decide),
      hgety _ (by decide),
      (hypres _ (by decide)).trans ((hx5pres _ (by decide) (by decide) (by decide)).trans hx4sb),
      by rw [hpg]; exact hysp,
      (hypres _ (by decide)).trans ((hx5pres _ (by decide) (by decide) (by decide)).trans hx4la)⟩

/-! ## Section 4: Phase 3 — Verification loop specification -/

private theorem verifyLoop_spec {w : ℕ} (hw : 4 ≤ w)
    {S P W : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : CDAWGIndex w S sentinel hno hpos)
    {baseAddr patPtr scratchAddr : ℕ}
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hpat_arena : Fits w (patPtr + P.length))
    (hscr_arena : Fits w (scratchAddr + 5 * P.length + 16))
    (hdisj_idx : baseAddr + idx.span ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ baseAddr)
    (hdisj_pat : patPtr + P.length ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ patPtr)
    (hWlen : P.length ≤ W.length)
    {stk₀ : List (Fin (grammarSize S sentinel) × ℕ)}
    (hstk0_len : stk₀.length ≤ P.length + 1)
    (hstk0_val : StackValid (cdawgSLP hno hpos) stk₀)
    (hstk0_eval : stackEval (cdawgSLP hno hpos) stk₀ = W)
    {x : Data 920}
    (hxb : x.regs SearchReg.base = baseAddr)
    (hxp : x.regs SearchReg.patPtr = patPtr)
    (hxm : x.regs SearchReg.patLen = P.length)
    (hxs : x.regs SearchReg.scratch = scratchAddr)
    (hxz : x.regs rZero = 0) (hxo : x.regs rOne = 1) (hx2 : x.regs rTwo = 2)
    (hxok : x.regs rOk = 1)
    (hxsb : x.regs rStkBase = scratchAddr + P.length)
    (hxsp : x.regs rSp = stk₀.length)
    (hxla : x.regs rLaBase = CDAWGIndex.laBase S sentinel baseAddr)
    (hrep : idx.Rep baseAddr x.mem)
    (hpat : ∀ i (hi : i < P.length), x.mem (patPtr + i) = P[i]'hi)
    (hstk0_rep : StackRep (scratchAddr + P.length) stk₀ x.mem) :
    ∃ y, ExecWithin w (verifyLoop w) x y (400435 * P.length + 15) ∧
      (∀ a, a < scratchAddr + P.length ∨ scratchAddr + 5 * P.length + 16 ≤ a →
        y.mem a = x.mem a) ∧
      idx.Rep baseAddr y.mem ∧
      y.regs SearchReg.base = baseAddr ∧ y.regs SearchReg.patPtr = patPtr ∧
      y.regs SearchReg.patLen = P.length ∧ y.regs SearchReg.scratch = scratchAddr ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧
      y.regs rU = x.regs rU ∧ y.regs rH = x.regs rH ∧ y.regs rLastEdge = x.regs rLastEdge ∧
      y.regs rPrevU = x.regs rPrevU ∧ y.regs rPrevH = x.regs rPrevH ∧
      y.regs rOk = (if W.take P.length = P then 1 else 0) := by
  set gr := cdawgSLP hno hpos
  let x₀ := x.set rI 0
  have hex0 : ExecWithin (B := .standard) w (ram[ rI ← #0 ]) x x₀ 1 := by
    simpa [x₀, Data.set] using
      ExecWithin.const (B := .standard) (w := w) (d := rI) (x := x) (fits_zero w)
  have hloop : ∀ k i (stk : List (Fin (grammarSize S sentinel) × ℕ)) (s : Data 920),
      i + k = P.length →
      stk.length ≤ P.length + 1 + i →
      StackValid gr stk →
      stackEval gr stk = W.drop i →
      s.regs SearchReg.base = baseAddr → s.regs SearchReg.patPtr = patPtr →
      s.regs SearchReg.patLen = P.length → s.regs SearchReg.scratch = scratchAddr →
      s.regs rZero = 0 → s.regs rOne = 1 → s.regs rTwo = 2 →
      s.regs rI = i →
      s.regs rOk = (if W.take i = P.take i then 1 else 0) →
      s.regs rStkBase = scratchAddr + P.length → s.regs rSp = stk.length →
      s.regs rLaBase = CDAWGIndex.laBase S sentinel baseAddr →
      idx.Rep baseAddr s.mem →
      (∀ j (hj : j < P.length), s.mem (patPtr + j) = P[j]'hj) →
      StackRep (scratchAddr + P.length) stk s.mem →
      ∃ t, ExecWithin w (.loop (.lt rI SearchReg.patLen)
          (.seq (popCharCode w) <|
           .seq (ram[ rTmp ← SearchReg.patPtr + rI; rTmp2 ← *rTmp ]) <|
           .seq (.branch (.eq rChar rTmp2)
             (ram[ rZero ← rZero ])
             (ram[ rOk ← #0 ])) <|
           (ram[ rI ← rI + rOne ]))) s t (400435 * k + 2) ∧
        (∀ a, a < scratchAddr + P.length ∨ scratchAddr + 5 * P.length + 16 ≤ a →
          t.mem a = s.mem a) ∧
        idx.Rep baseAddr t.mem ∧
        t.regs SearchReg.base = baseAddr ∧ t.regs SearchReg.patPtr = patPtr ∧
        t.regs SearchReg.patLen = P.length ∧ t.regs SearchReg.scratch = scratchAddr ∧
        t.regs rZero = 0 ∧ t.regs rOne = 1 ∧ t.regs rTwo = 2 ∧
        t.regs rU = s.regs rU ∧ t.regs rH = s.regs rH ∧ t.regs rLastEdge = s.regs rLastEdge ∧
        t.regs rPrevU = s.regs rPrevU ∧ t.regs rPrevH = s.regs rPrevH ∧
        t.regs rOk = (if W.take P.length = P then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro i stk s hik _ _ _ hsb hsp hsm hss hsz hso hs2 hsi hsok _ _ _ hsrep _ _
      have hi_eq : i = P.length := by omega
      subst hi_eq
      have hc : ¬ (Cond.lt rI SearchReg.patLen).Holds s := by simp [Cond.holds_lt, hsi, hsm]
      exact ⟨s, (ExecWithin.loop_exit hc).mono (by omega), fun _ _ => rfl, hsrep,
        hsb, hsp, hsm, hss, hsz, hso, hs2, rfl, rfl, rfl, rfl, rfl, by simpa using hsok⟩
    | succ k' ih =>
      intro i stk s hik hstk_le hstk_val hstk_eval hsb hsp hsm hss hsz hso hs2 hsi hsok hssb hssp
        hsla hsrep hspat hsstk
      have hilt : i < P.length := by omega
      have hc : (Cond.lt rI SearchReg.patLen).Holds s := by simp [Cond.holds_lt, hsi, hsm, hilt]
      have hstk_ne : stk ≠ [] := by
        intro hnil
        rw [hnil] at hstk_eval
        have h1 : (W.drop i).length = 0 := by rw [← hstk_eval]; rfl
        simp only [List.length_drop] at h1; omega
      obtain ⟨s₁, stk', hex1, hs1out, hs1rep, hstk'_val, hstk'_rep, hstk'_le, hpop_eq,
          hs1b, hs1p, hs1m, hs1s, hs1z, hs1o, hs12, hs1u, hs1h, hs1le, hs1pu, hs1ph, hs1ok,
          hs1i, hs1sb, hs1sp, hs1la⟩ :=
        popCharCode_spec hw idx hidx_arena hscr_arena hdisj_idx hstk_ne (by omega) hstk_val
          hsb hsp hsm hss hsz hso hs2 hssb hssp hsla hsrep hsstk
      have hdrop_cons : W.drop i = (W[i]'(by omega)) :: W.drop (i + 1) :=
        (List.cons_getElem_drop_succ (h := by omega)).symm
      rw [hstk_eval, hdrop_cons] at hpop_eq
      have hch_eq : s₁.regs rChar = W[i]'(by omega) := (List.cons.inj hpop_eq).1.symm
      have hstk'_eval : stackEval gr stk' = W.drop (i + 1) := (List.cons.inj hpop_eq).2.symm
      have hs1pat : ∀ j (hj : j < P.length), s₁.mem (patPtr + j) = P[j]'hj := fun j hj =>
        (hs1out _ (by rcases hdisj_pat with h | h <;> [left; right] <;> omega)).trans (hspat j hj)
      have hf_pi : Fits w (patPtr + i) := hpat_arena.of_le (by omega)
      have hloadp : ∃ s₂, ExecWithin (B := .standard) w (ram[
          rTmp ← SearchReg.patPtr + rI; rTmp2 ← *rTmp ]) s₁ s₂ 2 ∧
          s₂.mem = s₁.mem ∧ s₂.regs rTmp2 = P[i]'hilt ∧
          (∀ r : Fin 920, r ≠ rTmp → r ≠ rTmp2 → s₂.regs r = s₁.regs r) := by
        refine WP.exists_execWithin ?_
        have hpi := hs1pat i hilt
        wram_exec [hs1p, hs1i, hsi, hf_pi, hpi]
        refine ⟨rfl, by wram_simp, fun r h1 h2 => ?_⟩
        simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]
      obtain ⟨s₂, hex2, hs2m, hs2p, hs2pres⟩ := hloadp
      have hs2ch : s₂.regs rChar = W[i]'(by omega) :=
        (hs2pres rChar (by decide) (by decide)).trans hch_eq
      have hs2ok : s₂.regs rOk = (if W.take i = P.take i then 1 else 0) :=
        (hs2pres rOk (by decide) (by decide)).trans (hs1ok.trans hsok)
      have htake_eq : (W.take (i + 1) = P.take (i + 1)) ↔
          (W.take i = P.take i ∧ W[i]'(by omega) = P[i]'hilt) := by
        rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem hilt]
        constructor
        · intro h
          have hinj := List.append_inj h (by simp [List.length_take]; omega)
          exact ⟨hinj.1, by simpa using hinj.2⟩
        · rintro ⟨h1, h2⟩; rw [h1, h2]
      have hcmp : ∃ s₃, ExecWithin (B := .standard) w
          (.branch (.eq rChar rTmp2) (ram[ rZero ← rZero ]) (ram[ rOk ← #0 ])) s₂ s₃ 3 ∧
          s₃.mem = s₂.mem ∧
          s₃.regs rOk = (if W.take (i + 1) = P.take (i + 1) then 1 else 0) ∧
          (∀ r : Fin 920, r ≠ rOk → s₃.regs r = s₂.regs r) := by
        by_cases heqc : W[i]'(by omega) = P[i]'hilt
        · have hc_eq : (Cond.eq rChar rTmp2).Holds s₂ := by
            simp [Cond.holds_eq, hs2ch, hs2p, heqc]
          refine ⟨s₂, (ExecWithin.branch_pos hc_eq (noop_exec s₂)).mono (by omega), rfl, ?_,
            fun _ _ => rfl⟩
          rw [hs2ok]; simp [htake_eq, heqc]
        · have hc_eq : ¬ (Cond.eq rChar rTmp2).Holds s₂ := by
            simp [Cond.holds_eq, hs2ch, hs2p, heqc]
          let s₃ := s₂.set rOk 0
          have hc_ex : ExecWithin (B := .standard) w (ram[ rOk ← #0 ]) s₂ s₃ 1 := by
            simpa [s₃, Data.set] using
              ExecWithin.const (B := .standard) (w := w) (d := rOk) (x := s₂) (fits_zero w)
          refine ⟨s₃, (ExecWithin.branch_neg hc_eq hc_ex).mono (by omega), rfl, ?_,
            fun r hr => by simp [s₃, Data.set_regs, Function.update_of_ne hr]⟩
          simp [s₃, Data.set_regs, htake_eq, heqc]
      obtain ⟨s₃, hex3, hs3m, hs3ok, hs3pres⟩ := hcmp
      have hf_i1 : Fits w (i + 1) := hpat_arena.of_le (by omega)
      have hs3i : s₃.regs rI = i :=
        (hs3pres rI (by decide)).trans ((hs2pres rI (by decide) (by decide)).trans (hs1i.trans hsi))
      have hs3o : s₃.regs rOne = 1 :=
        (hs3pres rOne (by decide)).trans ((hs2pres rOne (by decide) (by decide)).trans hs1o)
      have hinc : ∃ s₄, ExecWithin (B := .standard) w (ram[ rI ← rI + rOne ]) s₃ s₄ 1 ∧
          s₄.mem = s₃.mem ∧ s₄.regs rI = i + 1 ∧
          (∀ r : Fin 920, r ≠ rI → s₄.regs r = s₃.regs r) := by
        refine WP.exists_execWithin ?_
        wram_exec [hs3i, hs3o, hf_i1]
        exact ⟨rfl, by wram_simp, fun r hr => by simp [Data.set_regs, Function.update_of_ne hr]⟩
      obtain ⟨s₄, hex4, hs4m', hs4i, hs4pres⟩ := hinc
      have hs4m : s₄.mem = s₁.mem := hs4m'.trans (hs3m.trans hs2m)
      have hget4 : ∀ r : Fin 920, r ∉ ([rTmp, rTmp2, rOk, rI] : List (Fin 920)) →
          s₄.regs r = s₁.regs r := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        exact (hs4pres r hr.2.2.2).trans ((hs3pres r hr.2.2.1).trans (hs2pres r hr.1 hr.2.1))
      obtain ⟨t, hext, htout, htrep, htb, htp, htm, hts, htz, hto, ht2, htu, hth, htle, htpu,
          htph, htok⟩ :=
        ih (i + 1) stk' s₄ (by omega) (by omega) hstk'_val hstk'_eval
          ((hget4 _ (by decide)).trans hs1b) ((hget4 _ (by decide)).trans hs1p)
          ((hget4 _ (by decide)).trans hs1m) ((hget4 _ (by decide)).trans hs1s)
          ((hget4 _ (by decide)).trans hs1z) ((hget4 _ (by decide)).trans hs1o)
          ((hget4 _ (by decide)).trans hs12) hs4i
          ((hs4pres rOk (by decide)).trans hs3ok)
          ((hget4 _ (by decide)).trans hs1sb) ((hget4 _ (by decide)).trans hs1sp)
          ((hget4 _ (by decide)).trans hs1la)
          (by rw [hs4m]; exact hs1rep) (by rw [hs4m]; exact hs1pat)
          (by rw [hs4m]; exact hstk'_rep)
      exact ⟨t, (ExecWithin.loop_iter hc
          (hex1.seq (hex2.seq (hex3.seq hex4))) hext).mono (by omega),
        fun a ha => (htout a ha).trans ((congrFun hs4m a).trans (hs1out a ha)),
        htrep, htb, htp, htm, hts, htz, hto, ht2,
        htu.trans ((hget4 _ (by decide)).trans hs1u),
        hth.trans ((hget4 _ (by decide)).trans hs1h),
        htle.trans ((hget4 _ (by decide)).trans hs1le),
        htpu.trans ((hget4 _ (by decide)).trans hs1pu),
        htph.trans ((hget4 _ (by decide)).trans hs1ph), htok⟩
  have hx0_ne : ∀ r : Fin 920, r ≠ rI → x₀.regs r = x.regs r := fun r hr => by
    simp [x₀, Data.set_regs, Function.update_of_ne hr]
  obtain ⟨y, hexy, hyout, hyrep, hyb, hyp, hym, hys, hyz, hyo, hy2, hyu, hyh, hyle, hypu, hyph,
      hyok⟩ :=
    hloop P.length 0 stk₀ x₀ (by omega) (by omega) hstk0_val (by simpa using hstk0_eval)
      ((hx0_ne _ (by decide)).trans hxb) ((hx0_ne _ (by decide)).trans hxp)
      ((hx0_ne _ (by decide)).trans hxm) ((hx0_ne _ (by decide)).trans hxs)
      ((hx0_ne _ (by decide)).trans hxz) ((hx0_ne _ (by decide)).trans hxo)
      ((hx0_ne _ (by decide)).trans hx2) (by simp [x₀, Data.set_regs])
      (by simpa using (hx0_ne rOk (by decide)).trans hxok)
      ((hx0_ne _ (by decide)).trans hxsb) ((hx0_ne _ (by decide)).trans hxsp)
      ((hx0_ne _ (by decide)).trans hxla) hrep hpat hstk0_rep
  refine ⟨y, (hex0.seq hexy).mono (by omega), hyout, hyrep, hyb, hyp, hym, hys, hyz, hyo, hy2,
    hyu.trans (hx0_ne _ (by decide)), hyh.trans (hx0_ne _ (by decide)),
    hyle.trans (hx0_ne _ (by decide)), hypu.trans (hx0_ne _ (by decide)),
    hyph.trans (hx0_ne _ (by decide)), hyok⟩

/-! ## Section 5: Complete `searchAndVerifyCode_spec` -/

/-- **Main `O(m)` blind-search & grammar-verification specification** (`main.tex:387-411`):
on any sentinel-free non-empty body `S` and non-empty pattern `P` (`sentinel ∉ P`),
`searchAndVerifyCode w` executes in `≤ 400700 * P.length + 200` standard Word-RAM instructions
using `CDAWGIndex` (`≤ 220 * e_T + 85` static words, without storing `T`) and `5 * P.length + 16`
words of mutable scratch space, returning:
* `found = 0` when `occursPos S P = ∅`,
* `found = 1`, `locus = u.val`, `pathLen = h ≥ P.length`, and either `isSink = 1` with the unique
  position `uniquePos`, or `isSink = 0` with the exact internal CDAWG locus `(u, h)`. -/
theorem searchAndVerifyCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (hPpos : 0 < P.length) (hPno : sentinel ∉ P) (hPfit : ∀ c ∈ P, Fits w c)
    (idx : CDAWGIndex w S sentinel hno hpos)
    {baseAddr patPtr scratchAddr : ℕ}
    (hSfit_len : Fits w (P.length + S.length + 1))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hpat_arena : Fits w (patPtr + P.length))
    (hscr_arena : Fits w (scratchAddr + 5 * P.length + 16))
    (hdisj_idx : baseAddr + idx.span ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ baseAddr)
    (hdisj_pat : patPtr + P.length ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ patPtr)
    {x : Data 920}
    (hxb : x.regs SearchReg.base = baseAddr)
    (hxp : x.regs SearchReg.patPtr = patPtr)
    (hxm : x.regs SearchReg.patLen = P.length)
    (hxs : x.regs SearchReg.scratch = scratchAddr)
    (hrep : idx.Rep baseAddr x.mem)
    (hpat : ∀ i (hi : i < P.length), x.mem (patPtr + i) = P[i]'hi) :
    ∃ y, ExecWithin w (searchAndVerifyCode w) x y (400700 * P.length + 200) ∧
      (∀ a, a < scratchAddr ∨ scratchAddr + 5 * P.length + 16 ≤ a → y.mem a = x.mem a) ∧
      y.regs SearchReg.base = baseAddr ∧ y.regs SearchReg.patPtr = patPtr ∧
      y.regs SearchReg.patLen = P.length ∧ y.regs SearchReg.scratch = scratchAddr ∧
      (if occursPos S P = ∅ then y.regs SearchReg.found = 0
       else y.regs SearchReg.found = 1 ∧
         ∃ (u : Fin (numNodes S sentinel)) (h : ℕ),
           y.regs SearchReg.locus = u.val ∧ y.regs SearchReg.pathLen = h ∧ P.length ≤ h ∧
           (if u = sinkNode S sentinel then
              y.regs SearchReg.isSink = 1 ∧ occursPos S P = {y.regs SearchReg.uniquePos}
            else
              y.regs SearchReg.isSink = 0 ∧
              h ≤ (nodeLabel S sentinel u).length ∧
              P <+: suf (nodeLabel S sentinel u) h ∧
              occursPos S P = occursPos S (suf (nodeLabel S sentinel u) h) ∧
              endPos S (suf (nodeLabel S sentinel u) h) = endPos S (nodeLabel S sentinel u) ∧
              occursPos S P = (occursPos S (nodeLabel S sentinel u)).image
                (fun j => j + ((nodeLabel S sentinel u).length - h)))) := by
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14, ho15⟩ :=
    idx.layout_eqs baseAddr
  have hf1 : Fits w 1 := fits_small hw (by omega)
  have hf2 : Fits w 2 := fits_small hw (by omega)
  have hf3 : Fits w 3 := fits_small hw (by omega)
  have hf9 : Fits w 9 := fits_small hw (by omega)
  have hf_b1 : Fits w (baseAddr + 1) := hidx_arena.of_le (by omega)
  have hf_b2 : Fits w (baseAddr + 2) := hidx_arena.of_le (by omega)
  have hf_b3 : Fits w (baseAddr + 3) := hidx_arena.of_le (by omega)
  have hf_b9 : Fits w (baseAddr + 9) := hidx_arena.of_le (by omega)
  have hinit : ∃ x₁, ExecWithin (B := .standard) w (ram[
      rZero ← #0; rOne ← #1; rTwo ← #2;
      rTmp ← SearchReg.base + rOne; rU ← *rTmp;
      rH ← #0; rNEdges ← #0; rLastEdge ← #0; rPrevU ← #0; rPrevH ← #0;
      rOk ← #1 ]) x x₁ 11 ∧
      x₁.mem = x.mem ∧
      x₁.regs SearchReg.base = baseAddr ∧ x₁.regs SearchReg.patPtr = patPtr ∧
      x₁.regs SearchReg.patLen = P.length ∧ x₁.regs SearchReg.scratch = scratchAddr ∧
      x₁.regs rZero = 0 ∧ x₁.regs rOne = 1 ∧ x₁.regs rTwo = 2 ∧
      x₁.regs rU = (rootNode S sentinel).val ∧ x₁.regs rH = 0 ∧ x₁.regs rNEdges = 0 ∧
      x₁.regs rOk = 1 := by
    refine WP.exists_execWithin ?_
    have hb1 := hrep.hdr1
    wram_exec [fits_zero w, hf1, hf2, hxb, hf_b1, hb1]
    exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxp], by wram_simp [hxm], by wram_simp [hxs],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp⟩
  obtain ⟨x₁, hex1, hx1m, hx1b, hx1p, hx1ml, hx1s, hx1z, hx1o, hx12, hx1u, hx1h, hx1n,
      hx1ok⟩ := hinit
  obtain ⟨x₂, hex2, hx2m, hx2i, hx2pres⟩ := setBlindCond_spec hw hx1o hx1ok hx1h hx1ml
  have hx2m' : x₂.mem = x.mem := hx2m.trans hx1m
  obtain ⟨x₃, hex3, hx3out, hx3b, hx3p, hx3ml, hx3s, hx3z, hx3o, hx32, hx3res⟩ :=
    blindPhase_spec hw hPfit idx hSfit_len hidx_arena hpat_arena hscr_arena hdisj_idx hdisj_pat
      (P.length + 1) (rootNode S sentinel) 0 [] x₂
      (fun _ => by omega) (by simp) (fun _ => hPpos)
      ((hx2pres _ (by decide)).trans hx1b) ((hx2pres _ (by decide)).trans hx1p)
      ((hx2pres _ (by decide)).trans hx1ml) ((hx2pres _ (by decide)).trans hx1s)
      ((hx2pres _ (by decide)).trans hx1z) ((hx2pres _ (by decide)).trans hx1o)
      ((hx2pres _ (by decide)).trans hx12) ((hx2pres _ (by decide)).trans hx1u)
      ((hx2pres _ (by decide)).trans hx1h) ((hx2pres _ (by decide)).trans hx1n)
      ((hx2pres _ (by decide)).trans hx1ok) (by simpa using hx2i)
      (fun h => absurd rfl h) (by rw [hx2m']; exact hrep) (by rw [hx2m']; exact hpat)
      (fun k hk => by simp at hk)
  have hfin_zero : ∀ s : Data 920,
      s.regs rOk = 0 → s.regs rOne = 1 →
      s.regs SearchReg.base = baseAddr → s.regs SearchReg.patPtr = patPtr →
      s.regs SearchReg.patLen = P.length → s.regs SearchReg.scratch = scratchAddr →
      ∃ y, ExecWithin (B := .standard) w finishCode s y 10 ∧
        y.mem = s.mem ∧ y.regs SearchReg.found = 0 ∧
        y.regs SearchReg.base = baseAddr ∧ y.regs SearchReg.patPtr = patPtr ∧
        y.regs SearchReg.patLen = P.length ∧ y.regs SearchReg.scratch = scratchAddr := by
    intro s hsok hso hsb hsp hsml hss
    let s₁ := s.set SearchReg.found 0
    have hs1_ne : ∀ r : Fin 920, r ≠ SearchReg.found → s₁.regs r = s.regs r :=
      fun r hr => by simp [s₁, Data.set_regs, Function.update_of_ne hr]
    have hex_f1 : ExecWithin (B := .standard) w (ram[ SearchReg.found ← rOk ]) s s₁ 1 := by
      simpa [s₁, hsok] using
        ExecWithin.copy (B := .standard) (w := w) (d := SearchReg.found) (s := rOk) (x := s)
    have hcf1 : ¬ (Cond.eq rOk rOne).Holds s₁ := by
      rw [Cond.holds_eq, hs1_ne rOk (by decide), hs1_ne rOne (by decide), hsok, hso]; omega
    have hclr : ∃ y, ExecWithin (B := .standard) w (ram[
        SearchReg.locus ← #0; SearchReg.pathLen ← #0;
        SearchReg.isSink ← #0; SearchReg.uniquePos ← #0 ]) s₁ y 4 ∧
        y.mem = s.mem ∧ y.regs SearchReg.found = 0 ∧
        y.regs SearchReg.base = baseAddr ∧ y.regs SearchReg.patPtr = patPtr ∧
        y.regs SearchReg.patLen = P.length ∧ y.regs SearchReg.scratch = scratchAddr := by
      refine WP.exists_execWithin ?_
      wram_exec [fits_zero w]
      have h1f : s₁.regs SearchReg.found = 0 := by simp [s₁, Data.set_regs]
      have h1b : s₁.regs SearchReg.base = baseAddr := (hs1_ne _ (by decide)).trans hsb
      have h1p : s₁.regs SearchReg.patPtr = patPtr := (hs1_ne _ (by decide)).trans hsp
      have h1ml : s₁.regs SearchReg.patLen = P.length := (hs1_ne _ (by decide)).trans hsml
      have h1s : s₁.regs SearchReg.scratch = scratchAddr := (hs1_ne _ (by decide)).trans hss
      exact ⟨rfl, by wram_simp [h1f], by wram_simp [h1b], by wram_simp [h1p],
        by wram_simp [h1ml], by wram_simp [h1s]⟩
    obtain ⟨y, hex_f2, hym, hyf, hyb, hyp, hyml, hys⟩ := hclr
    exact ⟨y, (hex_f1.seq (ExecWithin.branch_neg hcf1 hex_f2)).mono (by omega),
      hym, hyf, hyb, hyp, hyml, hys⟩
  have hspec := blindSearch_spec hno hpos hPpos hPno
  rw [blindSearch_eq_aux] at hspec
  cases hbs : blindSearchAux S sentinel P (P.length + 1) (rootNode S sentinel) 0 [] with
  | none =>
    rw [hbs] at hx3res hspec
    have hcok : ¬ (Cond.eq rOk rOne).Holds x₃ := by simp [Cond.holds_eq, hx3res, hx3o]
    obtain ⟨y, hex_f, hym_f, hyf, hyb, hyp, hyml, hys⟩ :=
      hfin_zero x₃ hx3res hx3o hx3b hx3p hx3ml hx3s
    refine ⟨y, (hex1.seq (hex2.seq (hex3.seq ((ExecWithin.branch_neg hcok (noop_exec x₃)).seq
        hex_f)))).mono (by omega),
      fun a ha => (congrFun hym_f a).trans
        ((hx3out a (by rcases ha with h | h <;> [left; right] <;> omega)).trans (congrFun hx2m' a)),
      hyb, hyp, hyml, hys, by rw [ite_eq_left hspec]; exact hyf⟩
  | some res =>
    rcases res with ⟨u_end, h_end, edges⟩
    rw [hbs] at hx3res hspec
    obtain ⟨hx3ok, hx3u, hx3h, hx3n, hx3earr, hx3last⟩ := hx3res
    obtain ⟨hp, hedges_le, hWlen, hPlen_le, hne, hlast_dst, hmatch⟩ := hspec
    have hx3rep : idx.Rep baseAddr x₃.mem := hrep.congr fun a ha1 ha2 =>
      (hx3out a (by rcases hdisj_idx with h | h <;> [left; right] <;> omega)).trans
        (congrFun hx2m' a)
    have hx3pat : ∀ i (hi : i < P.length), x₃.mem (patPtr + i) = P[i]'hi := fun i hi =>
      (hx3out _ (by rcases hdisj_pat with h | h <;> [left; right] <;> omega)).trans
        (by rw [hx2m']; exact hpat i hi)
    have hcok3 : (Cond.eq rOk rOne).Holds x₃ := by simp [Cond.holds_eq, hx3ok, hx3o]
    obtain ⟨x₄, hex4, hx4out, hx4rep, hx4stk, hx4b, hx4p, hx4ml, hx4s, hx4z, hx4o, hx42,
        hx4u, hx4h, hx4le, hx4pu, hx4ph, hx4ok, hx4sb, hx4sp, hx4la⟩ :=
      initStackCode_spec hw idx hidx_arena hscr_arena hdisj_idx hp hedges_le hlast_dst
        hx3b hx3p hx3ml hx3s hx3z hx3o hx32 hx3u hx3n hx3rep hx3earr
    have hx4pat : ∀ i (hi : i < P.length), x₄.mem (patPtr + i) = P[i]'hi := fun i hi =>
      (hx4out _ (by rcases hdisj_pat with h | h <;> [left; right] <;> omega)).trans (hx3pat i hi)
    set stk₀ := filterPosFrames (cdawgSLP hno hpos) (pathGrammarNodes S sentinel edges)
    set W_end := (edges.map RightEdge.label).flatten
    have hstk0_len : stk₀.length ≤ P.length + 1 := by
      have h1 := filterPosFrames_length_le (cdawgSLP hno hpos) (pathGrammarNodes S sentinel edges)
      have h2 : (pathGrammarNodes S sentinel edges).length = edges.length + 1 := by
        cases edges with
        | nil => exact absurd rfl hp.1
        | cons e₁ rest => rw [pathGrammarNodes_cons]; simp
      dsimp only [stk₀]; omega
    have hstk0_eval : stackEval (cdawgSLP hno hpos) stk₀ = W_end :=
      (stackEval_filterPosFrames _ _).trans (path_grammar_eval hno hpos hp)
    obtain ⟨x₅, hex5, hx5out, hx5rep, hx5b, hx5p, hx5ml, hx5s, hx5z, hx5o, hx52,
        hx5u, hx5h, hx5le, hx5pu, hx5ph, hx5ok⟩ :=
      verifyLoop_spec hw idx hidx_arena hpat_arena hscr_arena hdisj_idx hdisj_pat
        (by omega : P.length ≤ W_end.length) hstk0_len
        (filterPosFrames_valid _ _) hstk0_eval
        hx4b hx4p hx4ml hx4s hx4z hx4o hx42 (hx4ok.trans hx3ok) hx4sb hx4sp hx4la
        hx4rep hx4pat hx4stk
    have hx5u' : x₅.regs rU = u_end.val := hx5u.trans hx4u
    have hx5h' : x₅.regs rH = h_end := hx5h.trans (hx4h.trans hx3h)
    have ⟨hlast_e, hlast_u, hlast_h⟩ := hx3last hne
    have hx5le' : x₅.regs rLastEdge = rightEdgeIdx S sentinel (edges.getLast hne) :=
      hx5le.trans (hx4le.trans hlast_e)
    have hx5pu' : x₅.regs rPrevU = (edges.getLast hne).src.val :=
      hx5pu.trans (hx4pu.trans hlast_u)
    have hx5ph' : x₅.regs rPrevH + (edges.getLast hne).label.length = h_end := by
      rw [hx5ph, hx4ph]; exact hlast_h
    have hx5mem_out : ∀ a, a < scratchAddr ∨ scratchAddr + 5 * P.length + 16 ≤ a →
        x₅.mem a = x.mem a := fun a ha =>
      (hx5out a (by rcases ha with h | h <;> [left; right] <;> omega)).trans
        ((hx4out a (by rcases ha with h | h <;> [left; right] <;> omega)).trans
          ((hx3out a (by rcases ha with h | h <;> [left; right] <;> omega)).trans
            (congrFun hx2m' a)))
    by_cases hWmatch : W_end.take P.length = P
    · rw [ite_eq_left hWmatch] at hx5ok hmatch
      let x₆ := x₅.set SearchReg.found 1
      have hx6_ne : ∀ r : Fin 920, r ≠ SearchReg.found → x₆.regs r = x₅.regs r :=
        fun r hr => by simp [x₆, Data.set_regs, Function.update_of_ne hr]
      have hex6 : ExecWithin (B := .standard) w (ram[ SearchReg.found ← rOk ]) x₅ x₆ 1 := by
        simpa [x₆, hx5ok] using
          ExecWithin.copy (B := .standard) (w := w) (d := SearchReg.found) (s := rOk) (x := x₅)
      have hc6 : (Cond.eq rOk rOne).Holds x₆ := by
        rw [Cond.holds_eq, hx6_ne rOk (by decide), hx6_ne rOne (by decide), hx5ok, hx5o]
      have hld_s : ∃ x₇, ExecWithin (B := .standard) w (ram[
          SearchReg.locus ← rU; SearchReg.pathLen ← rH;
          rTmp ← SearchReg.base + rTwo; rTmp2 ← *rTmp ]) x₆ x₇ 4 ∧
          x₇.mem = x₅.mem ∧
          x₇.regs SearchReg.found = 1 ∧ x₇.regs SearchReg.locus = u_end.val ∧
          x₇.regs SearchReg.pathLen = h_end ∧
          x₇.regs rU = u_end.val ∧ x₇.regs rTmp2 = (sinkNode S sentinel).val ∧
          x₇.regs SearchReg.base = baseAddr ∧ x₇.regs SearchReg.patPtr = patPtr ∧
          x₇.regs SearchReg.patLen = P.length ∧ x₇.regs SearchReg.scratch = scratchAddr ∧
          x₇.regs rLastEdge = rightEdgeIdx S sentinel (edges.getLast hne) ∧
          x₇.regs rPrevU = (edges.getLast hne).src.val ∧
          x₇.regs rPrevH = x₅.regs rPrevH := by
        refine WP.exists_execWithin ?_
        have h6f : x₆.regs SearchReg.found = 1 := by simp [x₆, Data.set_regs]
        have h6u : x₆.regs rU = u_end.val := (hx6_ne _ (by decide)).trans hx5u'
        have h6h : x₆.regs rH = h_end := (hx6_ne _ (by decide)).trans hx5h'
        have h6b : x₆.regs SearchReg.base = baseAddr := (hx6_ne _ (by decide)).trans hx5b
        have h6p : x₆.regs SearchReg.patPtr = patPtr := (hx6_ne _ (by decide)).trans hx5p
        have h6ml : x₆.regs SearchReg.patLen = P.length := (hx6_ne _ (by decide)).trans hx5ml
        have h6s : x₆.regs SearchReg.scratch = scratchAddr := (hx6_ne _ (by decide)).trans hx5s
        have h62 : x₆.regs rTwo = 2 := (hx6_ne _ (by decide)).trans hx52
        have h6le : x₆.regs rLastEdge = rightEdgeIdx S sentinel (edges.getLast hne) :=
          (hx6_ne _ (by decide)).trans hx5le'
        have h6pu : x₆.regs rPrevU = (edges.getLast hne).src.val :=
          (hx6_ne _ (by decide)).trans hx5pu'
        have h6ph : x₆.regs rPrevH = x₅.regs rPrevH := hx6_ne _ (by decide)
        have hb2 : x₆.mem (baseAddr + 2) = (sinkNode S sentinel).val := hx5rep.hdr2
        wram_exec [h6u, h6h, h6b, h62, hf_b2, hb2]
        exact ⟨rfl, by wram_simp [h6f], by wram_simp, by wram_simp, by wram_simp [h6u],
          by wram_simp, by wram_simp [h6b], by wram_simp [h6p], by wram_simp [h6ml],
          by wram_simp [h6s], by wram_simp [h6le], by wram_simp [h6pu], by wram_simp [h6ph]⟩
      obtain ⟨x₇, hex7, hx7m, hx7f, hx7loc, hx7pl, hx7u, hx7s2, hx7b, hx7p, hx7ml, hx7s, hx7le,
          hx7pu, hx7ph⟩ := hld_s
      by_cases husink : u_end = sinkNode S sentinel
      · rw [ite_eq_left husink] at hmatch
        obtain ⟨hprev_lt, hprev_le, hocc_sing⟩ := hmatch
        have hne_occ : occursPos S P ≠ ∅ := by rw [hocc_sing]; simp
        have hcs : (Cond.eq rU rTmp2).Holds x₇ := by simp [Cond.holds_eq, hx7u, hx7s2, husink]
        set eLast := edges.getLast hne
        have hel_all : eLast ∈ allRightEdges S sentinel := hp.2.1 eLast (List.getLast_mem hne)
        have hel_idx_lt : rightEdgeIdx S sentinel eLast < eRight S sentinel :=
          rightEdgeIdx_lt hel_all
        have hel_get :
            (allRightEdges S sentinel)[rightEdgeIdx S sentinel eLast]'hel_idx_lt = eLast :=
          allRightEdges_getElem_rightEdgeIdx hel_all
        have hph_eq : x₅.regs rPrevH = h_end - eLast.label.length := by omega
        have hf_eocc : Fits w (CDAWGIndex.edgeOccBase S sentinel baseAddr +
            rightEdgeIdx S sentinel eLast) := hidx_arena.of_le (by omega)
        have hf_nlen : Fits w (CDAWGIndex.nodeLenBase baseAddr + eLast.src.val) :=
          hidx_arena.of_le (by have := eLast.src.isLt; omega)
        have hpos_mem : eLast.occPos + ((nodeLabel S sentinel eLast.src).length -
            (h_end - eLast.label.length)) ∈ occursPos S P := by rw [hocc_sing]; simp
        have hpos_le_S := (mem_occursPos.mp hpos_mem).1
        have hf_diff : Fits w ((nodeLabel S sentinel eLast.src).length -
            (h_end - eLast.label.length)) := hSfit_len.of_le (by omega)
        have hf_sum : Fits w (eLast.occPos + ((nodeLabel S sentinel eLast.src).length -
            (h_end - eLast.label.length))) := hSfit_len.of_le (by omega)
        have hsink_comp : ∃ y, ExecWithin (B := .standard) w (ram[
            SearchReg.isSink ← #1;
            rTmp ← #9; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
            rTmp ← rTmp + rLastEdge; rTmp2 ← *rTmp;
            rTmp ← #3; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
            rTmp ← rTmp + rPrevU; rTmp3 ← *rTmp;
            rTmp3 ← rTmp3 - rPrevH;
            SearchReg.uniquePos ← rTmp2 + rTmp3 ]) x₇ y 13 ∧
            y.mem = x₅.mem ∧
            y.regs SearchReg.base = baseAddr ∧ y.regs SearchReg.patPtr = patPtr ∧
            y.regs SearchReg.patLen = P.length ∧ y.regs SearchReg.scratch = scratchAddr ∧
            y.regs SearchReg.found = 1 ∧ y.regs SearchReg.locus = u_end.val ∧
            y.regs SearchReg.pathLen = h_end ∧ y.regs SearchReg.isSink = 1 ∧
            y.regs SearchReg.uniquePos = eLast.occPos +
              ((nodeLabel S sentinel eLast.src).length - (h_end - eLast.label.length)) := by
          refine WP.exists_execWithin ?_
          have hb9 : x₇.mem (baseAddr + 9) = CDAWGIndex.edgeOccBase S sentinel baseAddr := by
            rw [hx7m]; exact hx5rep.hdr9
          have hb3 : x₇.mem (baseAddr + 3) = CDAWGIndex.nodeLenBase baseAddr := by
            rw [hx7m]; exact hx5rep.hdr3
          have heocc : x₇.mem (CDAWGIndex.edgeOccBase S sentinel baseAddr +
              rightEdgeIdx S sentinel eLast) = eLast.occPos := by
            rw [hx7m]
            have := hx5rep.edgeOcc_rep ⟨rightEdgeIdx S sentinel eLast, hel_idx_lt⟩
            simpa only [hel_get] using this
          have hnlen : x₇.mem (CDAWGIndex.nodeLenBase baseAddr + eLast.src.val) =
              (nodeLabel S sentinel eLast.src).length := by
            rw [hx7m]; exact hx5rep.nodeLen_rep eLast.src
          have h7ph : x₇.regs rPrevH = h_end - eLast.label.length := hx7ph.trans hph_eq
          wram_exec [hf1, hf9, hx7b, hf_b9, hb9, hx7le, hf_eocc, heocc,
            hf3, hf_b3, hb3, hx7pu, hf_nlen, hnlen, h7ph, hf_diff, hf_sum]
          exact ⟨hx7m, by wram_simp [hx7b], by wram_simp [hx7p], by wram_simp [hx7ml],
            by wram_simp [hx7s], by wram_simp [hx7f], by wram_simp [hx7loc], by wram_simp [hx7pl],
            by wram_simp, by wram_simp⟩
        obtain ⟨y, hex8, hym, hyb, hyp, hyml, hys, hyf, hyloc, hypl, hysink,
            hyupos⟩ := hsink_comp
        refine ⟨y, (hex1.seq (hex2.seq (hex3.seq ((ExecWithin.branch_pos hcok3
            (hex4.seq hex5)).seq (hex6.seq (ExecWithin.branch_pos hc6
              (hex7.seq (ExecWithin.branch_pos hcs hex8)))))))).mono (by omega),
          fun a ha => (congrFun hym a).trans (hx5mem_out a ha),
          hyb, hyp, hyml, hys, ?_⟩
        rw [ite_eq_right hne_occ]
        refine ⟨hyf, u_end, h_end, hyloc, hypl, hPlen_le, ?_⟩
        rw [ite_eq_left husink]
        exact ⟨hysink, by rw [hyupos]; exact hocc_sing⟩
      · rw [ite_eq_right husink] at hmatch
        obtain ⟨hle_u, hW_suf, hP_pref, hocc_W, hend_W, hocc_img⟩ := hmatch
        have hne_occ : occursPos S P ≠ ∅ := by
          rw [hocc_img]
          have hne_u : (occursPos S (nodeLabel S sentinel u_end)).Nonempty :=
            ⟨nodeOcc S sentinel u_end, nodeOcc_mem_occursPos husink⟩
          exact Finset.Nonempty.ne_empty (hne_u.image _)
        have hcs : ¬ (Cond.eq rU rTmp2).Holds x₇ := by
          simp only [Cond.holds_eq, hx7u, hx7s2]
          intro heq; exact husink (Fin.ext heq)
        have hns_comp : ∃ y, ExecWithin (B := .standard) w
            (ram[ SearchReg.isSink ← #0; SearchReg.uniquePos ← #0 ]) x₇ y 2 ∧
            y.mem = x₅.mem ∧
            y.regs SearchReg.base = baseAddr ∧ y.regs SearchReg.patPtr = patPtr ∧
            y.regs SearchReg.patLen = P.length ∧ y.regs SearchReg.scratch = scratchAddr ∧
            y.regs SearchReg.found = 1 ∧ y.regs SearchReg.locus = u_end.val ∧
            y.regs SearchReg.pathLen = h_end ∧ y.regs SearchReg.isSink = 0 := by
          refine WP.exists_execWithin ?_
          wram_exec [fits_zero w]
          exact ⟨hx7m, by wram_simp [hx7b], by wram_simp [hx7p], by wram_simp [hx7ml],
            by wram_simp [hx7s], by wram_simp [hx7f], by wram_simp [hx7loc], by wram_simp [hx7pl],
            by wram_simp⟩
        obtain ⟨y, hex8, hym, hyb, hyp, hyml, hys, hyf, hyloc, hypl, hysink⟩ := hns_comp
        refine ⟨y, (hex1.seq (hex2.seq (hex3.seq ((ExecWithin.branch_pos hcok3
            (hex4.seq hex5)).seq (hex6.seq (ExecWithin.branch_pos hc6
              (hex7.seq (ExecWithin.branch_neg hcs hex8)))))))).mono (by omega),
          fun a ha => (congrFun hym a).trans (hx5mem_out a ha),
          hyb, hyp, hyml, hys, ?_⟩
        rw [ite_eq_right hne_occ]
        refine ⟨hyf, u_end, h_end, hyloc, hypl, hPlen_le, ?_⟩
        rw [ite_eq_right husink]
        exact ⟨hysink, hle_u, by rwa [← hW_suf], by rwa [← hW_suf],
          by rwa [← hW_suf], hocc_img⟩
    · rw [ite_eq_right hWmatch] at hx5ok hmatch
      obtain ⟨y, hex_f, hym_f, hyf, hyb, hyp, hyml, hys⟩ :=
        hfin_zero x₅ hx5ok hx5o hx5b hx5p hx5ml hx5s
      refine ⟨y, (hex1.seq (hex2.seq (hex3.seq ((ExecWithin.branch_pos hcok3
          (hex4.seq hex5)).seq hex_f)))).mono (by omega),
        fun a ha => (congrFun hym_f a).trans (hx5mem_out a ha),
        hyb, hyp, hyml, hys, by rw [ite_eq_left hmatch]; exact hyf⟩

end Papers.arxiv_2606_31030.CDAWGGrammar
