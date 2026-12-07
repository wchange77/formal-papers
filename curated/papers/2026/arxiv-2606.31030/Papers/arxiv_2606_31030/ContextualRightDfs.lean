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

public import Papers.arxiv_2606_31030.ContextualLeftDfs
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.WramOmega

/-!
# Explicit-Stack Word-RAM Right-Context DFS (`rightDfsCode`) for Algorithm 1

This module implements and verifies the iterative explicit-stack Word-RAM right-context DFS
(`rightDfsCode : Code .standard 960`) corresponding to `contextual(u, h)` in Algorithm 1
(`main.tex:436-445`). Whenever a right-context locus `(v, h)` reaches `h ≥ m + λ`, it invokes
`leftDfsCode` (`ContextualLeftDfs.lean`) on `(v, |ℓ(v)| - h)`, writing `rightOut` verbatim into
the caller's output buffer in `≤ 80 * rightWork + 55 * totalLeftWork + 45` instructions.

## Main definitions

* `Papers.arxiv_2606_31030.Contextual.rightDfsCode`: iterative Word-RAM `contextual(lrU, lrH)`.

## Main results

* `Papers.arxiv_2606_31030.Contextual.rightDfsCode_spec`: exact output equality with `rightOut`,
  `O(rightWork + totalLeftWork + 1)` instruction bound, and frame preservation.
-/

public section

namespace Papers.arxiv_2606_31030.Contextual

open Cslib.WordRAM
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.CDAWGGrammar

/-! ## Section 1: Program components (`Code .standard 960`) -/

/-- Compute `lrHp ← |ℓ(lrV)| - lrH` and execute `leftDfsCode`. -/
def runLeftFromRight : Code .standard 960 :=
  .seq (ram[
    lrTmp ← #2; lrTmp ← ListReg.base + lrTmp; lrTmp ← *lrTmp;
    lrTmp ← lrTmp + lrV; lrHp ← *lrTmp;
    lrHp ← lrHp - lrH
  ]) leftDfsCode

/-- Push right-DFS frame `(lrU, lrH, rStart[lrU], rStart[lrU + 1])` onto right-stack. -/
def pushRightFrame : Code .standard 960 :=
  ram[
    lrTmp ← #4; lrTmp ← ListReg.base + lrTmp; lrTmp ← *lrTmp;
    lrTmp ← lrTmp + lrU; lrCurIdx ← *lrTmp;
    lrTmp ← lrTmp + lrOne; lrEndIdx ← *lrTmp;
    lrTmp ← lrRSp + lrRSp; lrTmp ← lrTmp + lrTmp; lrTmp ← lrRStkBase + lrTmp;
    *lrTmp ← lrU;
    lrTmp ← lrTmp + lrOne; *lrTmp ← lrH;
    lrTmp ← lrTmp + lrOne; *lrTmp ← lrCurIdx;
    lrTmp ← lrTmp + lrOne; *lrTmp ← lrEndIdx;
    lrRSp ← lrRSp + lrOne
  ]

private def peekRightFrame : Code .standard 960 :=
  ram[
    lrTmp ← lrRSp - lrOne; lrTmp ← lrTmp + lrTmp; lrTmp ← lrTmp + lrTmp;
    lrTmp ← lrRStkBase + lrTmp;
    lrU ← *lrTmp;
    lrTmp ← lrTmp + lrOne; lrH ← *lrTmp;
    lrTmp ← lrTmp + lrOne; lrCurIdx ← *lrTmp;
    lrTmp ← lrTmp + lrOne; lrEndIdx ← *lrTmp
  ]

private def advRightFrame : Code .standard 960 :=
  ram[
    lrTmp ← lrRSp - lrOne; lrTmp ← lrTmp + lrTmp; lrTmp ← lrTmp + lrTmp;
    lrTmp ← lrRStkBase + lrTmp; lrTmp ← lrTmp + lrOne; lrTmp ← lrTmp + lrOne;
    lrTmp2 ← lrCurIdx + lrOne; *lrTmp ← lrTmp2;
    lrTmp ← #5; lrTmp ← ListReg.base + lrTmp; lrTmp ← *lrTmp;
    lrTmp ← lrTmp + lrCurIdx; lrDst ← *lrTmp;
    lrTmp ← #6; lrTmp ← ListReg.base + lrTmp; lrTmp ← *lrTmp;
    lrTmp ← lrTmp + lrCurIdx; lrELen ← *lrTmp;
    lrTmp ← #7; lrTmp ← ListReg.base + lrTmp; lrTmp ← *lrTmp;
    lrTmp ← lrTmp + lrCurIdx; lrEOcc ← *lrTmp
  ]

private def emitRightLeaf : Code .standard 960 :=
  ram[
    lrTmp ← #2; lrTmp ← ListReg.base + lrTmp; lrTmp ← *lrTmp;
    lrTmp ← lrTmp + lrU; lrTmp2 ← *lrTmp;
    lrTmp2 ← lrTmp2 - lrH;
    lrTmp2 ← lrEOcc + lrTmp2;
    lrTmp ← ListReg.outPtr + ListReg.outLen; *lrTmp ← lrTmp2;
    ListReg.outLen ← ListReg.outLen + lrOne
  ]

private def addRightLen : Code .standard 960 :=
  ram[ lrH ← lrH + lrELen ]

private def popRightFrame : Code .standard 960 :=
  ram[ lrRSp ← lrRSp - lrOne ]

private def rightDfsLoop : Code .standard 960 :=
  .loop (.lt lrZero lrRSp)
    (.seq peekRightFrame <|
     .branch (.lt lrCurIdx lrEndIdx)
       (.seq advRightFrame <|
        .branch (.eq lrDst lrSink) emitRightLeaf
          (.seq addRightLen <|
           .branch (.lt lrH lrTargetR)
             (.seq (ram[ lrU ← lrDst ]) pushRightFrame)
             (.seq (ram[ lrV ← lrDst ]) runLeftFromRight)))
       popRightFrame)

/-- Iterative Word-RAM `contextual(lrU, lrH)` (`main.tex:436-445`). -/
def rightDfsCode : Code .standard 960 :=
  .branch (.lt lrH lrTargetR)
    (.seq (ram[ lrRSp ← #0 ]) <| .seq pushRightFrame rightDfsLoop)
    (.seq (ram[ lrV ← lrU ]) runLeftFromRight)

/-! ## Section 2: Helper specs and `rightDfsCode_spec` -/

private theorem fits_small_r {w k : ℕ} (hw : 4 ≤ w) (hk : k < 16) : Fits w k := by
  change k < 2 ^ w
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega

private def rightFrameOut (S : List ℕ) (sentinel m lam : ℕ)
    (f : Fin (numNodes S sentinel) × ℕ × ℕ) : List ℕ :=
  ((rightEdgesFrom S sentinel f.1).drop f.2.2).flatMap fun e =>
    if e.dst = sinkNode S sentinel then [e.occPos + ((nodeLabel S sentinel f.1).length - f.2.1)]
    else rightOut S sentinel m lam (lam + 1) e.dst (f.2.1 + e.label.length)

private def rightFrameRPot (S : List ℕ) (sentinel m lam : ℕ)
    (f : Fin (numNodes S sentinel) × ℕ × ℕ) : ℕ :=
  1 + (((rightEdgesFrom S sentinel f.1).drop f.2.2).map fun e =>
    1 + if e.dst = sinkNode S sentinel then 0
        else rightWork S sentinel m lam (lam + 1) e.dst (f.2.1 + e.label.length)).sum

private def rightFrameLPot (S : List ℕ) (sentinel m lam : ℕ)
    (f : Fin (numNodes S sentinel) × ℕ × ℕ) : ℕ :=
  (((rightEdgesFrom S sentinel f.1).drop f.2.2).map fun e =>
    if e.dst = sinkNode S sentinel then 0
    else totalLeftWork S sentinel m lam (lam + 1) e.dst (f.2.1 + e.label.length)).sum

private def rightStackValid (S : List ℕ) (sentinel : ℕ) (P : List ℕ)
    (stk : List (Fin (numNodes S sentinel) × ℕ × ℕ)) : Prop :=
  ∀ f ∈ stk, RightInv S sentinel P f.1 f.2.1 ∧
    f.2.2 ≤ (rightEdgesFrom S sentinel f.1).length

private theorem runLeftFromRight_spec {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel lam : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : SCDAWGIndex w S sentinel hno hpos)
    {baseAddr lStkBase outPtr outMax : ℕ}
    (hSlen : Fits w (P.length + lam + S.length + 2))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hlstk_arena : Fits w (lStkBase + 4 * lam + 8))
    (hout_arena : Fits w (outPtr + outMax))
    (hdisj_il : baseAddr + idx.span ≤ lStkBase ∨ lStkBase + 4 * lam + 8 ≤ baseAddr)
    (hdisj_io : baseAddr + idx.span ≤ outPtr ∨ outPtr + outMax ≤ baseAddr)
    (hdisj_lo : lStkBase + 4 * lam + 8 ≤ outPtr ∨ outPtr + outMax ≤ lStkBase)
    {v : Fin (numNodes S sentinel)} {h : ℕ} (hR : RightInv S sentinel P v h)
    {outBuf : List ℕ}
    (hout_cap : outBuf.length +
      (leftOut S sentinel lam (lam + 1) v ((nodeLabel S sentinel v).length - h)).length ≤ outMax)
    {x : Data 960}
    (hxb : x.regs ListReg.base = baseAddr)
    (hxlam : x.regs ListReg.lam = lam)
    (hxop : x.regs ListReg.outPtr = outPtr)
    (hxol : x.regs ListReg.outLen = outBuf.length)
    (hxz : x.regs lrZero = 0) (hxo : x.regs lrOne = 1)
    (hxsink : x.regs lrSink = (sinkNode S sentinel).val)
    (hxsb : x.regs lrLStkBase = lStkBase)
    (hxv : x.regs lrV = v.val) (hxh : x.regs lrH = h)
    (hrep : idx.Rep baseAddr x.mem)
    (hob : OutBufRep outPtr outBuf x.mem) :
    let h' := (nodeLabel S sentinel v).length - h
    let out := leftOut S sentinel lam (lam + 1) v h'
    ∃ y, ExecWithin w runLeftFromRight x y
        (64 * leftWork S sentinel lam (lam + 1) v h' + 36) ∧
      (∀ a, (a < lStkBase ∨ lStkBase + 4 * lam + 8 ≤ a) →
        (a < outPtr + outBuf.length ∨ outPtr + outBuf.length + out.length ≤ a) →
        y.mem a = x.mem a) ∧
      idx.Rep baseAddr y.mem ∧
      OutBufRep outPtr (outBuf ++ out) y.mem ∧
      y.regs ListReg.outLen = outBuf.length + out.length ∧
      (∀ r : Fin 960,
        r ∉ ([ListReg.outLen, lrLSp, lrV, lrHp, lrCurIdx, lrEndIdx,
              lrDst, lrELen, lrEOcc, lrTmp, lrTmp2, lrTmp3] : List (Fin 960)) →
        y.regs r = x.regs r) := by
  have hf2 : Fits w 2 := fits_small_r hw (by omega)
  have hf_b2 : Fits w (baseAddr + 2) := hidx_arena.of_le (by
    obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ :=
      idx.layout_eqs baseAddr
    omega)
  have hf_nl : Fits w (SCDAWGIndex.nodeLenBase baseAddr + v.val) := hidx_arena.of_le (by
    obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ :=
      idx.layout_eqs baseAddr
    have := v.isLt; omega)
  have hlen_le_S : (nodeLabel S sentinel v).length ≤ S.length := by
    have := (mem_occursPos.mp (nodeOcc_mem_occursPos hR.1)).1; omega
  have hf_diff : Fits w ((nodeLabel S sentinel v).length - h) := hSlen.of_le (by omega)
  have hprep : ∃ x₁, ExecWithin (B := .standard) w (ram[
      lrTmp ← #2; lrTmp ← ListReg.base + lrTmp; lrTmp ← *lrTmp;
      lrTmp ← lrTmp + lrV; lrHp ← *lrTmp; lrHp ← lrHp - lrH ]) x x₁ 6 ∧
      x₁.mem = x.mem ∧ x₁.regs lrHp = (nodeLabel S sentinel v).length - h ∧
      (∀ r : Fin 960, r ≠ lrTmp → r ≠ lrHp → x₁.regs r = x.regs r) := by
    refine WP.exists_execWithin ?_
    have hb2 := hrep.hdr2
    have hnl := hrep.nodeLen_rep v
    wram_exec [hf2, hxb, hf_b2, hb2, hxv, hf_nl, hnl, hxh, hf_diff]
    exact ⟨rfl, by wram_simp, fun r h1 h2 => by
      simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]⟩
  obtain ⟨x₁, hex1, hx1m, hx1hp, hx1pres⟩ := hprep
  obtain ⟨y, hex2, hyout, hyrep, hyob, hyol, hypres⟩ :=
    leftDfsCode_spec hw idx hSlen hidx_arena hlstk_arena hout_arena hdisj_il hdisj_io hdisj_lo
      (LeftInv.of_rightInv hR).1 hout_cap
      ((hx1pres _ (by decide) (by decide)).trans hxb)
      ((hx1pres _ (by decide) (by decide)).trans hxlam)
      ((hx1pres _ (by decide) (by decide)).trans hxop)
      ((hx1pres _ (by decide) (by decide)).trans hxol)
      ((hx1pres _ (by decide) (by decide)).trans hxz)
      ((hx1pres _ (by decide) (by decide)).trans hxo)
      ((hx1pres _ (by decide) (by decide)).trans hxsink)
      ((hx1pres _ (by decide) (by decide)).trans hxsb)
      ((hx1pres _ (by decide) (by decide)).trans hxv)
      hx1hp (by rw [hx1m]; exact hrep) (by rw [hx1m]; exact hob)
  refine ⟨y, (hex1.seq hex2).mono (by omega),
    fun a ha1 ha2 => (hyout a ha1 ha2).trans (congrFun hx1m a), hyrep, hyob, hyol, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  exact (hypres r (by simp [hr])).trans (hx1pres r hr.2.2.2.2.2.2.2.2.2.1 hr.2.2.2.1)

private theorem pushRightFrame_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel lam : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : SCDAWGIndex w S sentinel hno hpos)
    {baseAddr rStkBase : ℕ}
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hrstk_arena : Fits w (rStkBase + 4 * lam + 8))
    (hdisj_ir : baseAddr + idx.span ≤ rStkBase ∨ rStkBase + 4 * lam + 8 ≤ baseAddr)
    {u : Fin (numNodes S sentinel)} {h : ℕ}
    {stk : List (Fin (numNodes S sentinel) × ℕ × ℕ)} (hlen : stk.length ≤ lam)
    {x : Data 960}
    (hxb : x.regs ListReg.base = baseAddr)
    (hxo : x.regs lrOne = 1)
    (hxsb : x.regs lrRStkBase = rStkBase)
    (hxsp : x.regs lrRSp = stk.length)
    (hxu : x.regs lrU = u.val) (hxh : x.regs lrH = h)
    (hrep : idx.Rep baseAddr x.mem)
    (hstk : DfsStackRep (rCsrStart S sentinel) rStkBase stk x.mem) :
    ∃ y, ExecWithin w pushRightFrame x y 18 ∧
      (∀ a, a < rStkBase + 4 * stk.length ∨ rStkBase + 4 * stk.length + 4 ≤ a →
        y.mem a = x.mem a) ∧
      idx.Rep baseAddr y.mem ∧
      DfsStackRep (rCsrStart S sentinel) rStkBase ((u, h, 0) :: stk) y.mem ∧
      y.regs lrRSp = stk.length + 1 ∧
      (∀ r : Fin 960, r ∉ ([lrTmp, lrCurIdx, lrEndIdx, lrRSp] : List (Fin 960)) →
        y.regs r = x.regs r) := by
  have hf4 : Fits w 4 := fits_small_r hw (by omega)
  have ⟨hf_b4_le, hf_rs0_le, hf_rs1_le⟩ :
      baseAddr + 4 ≤ baseAddr + idx.span ∧
      SCDAWGIndex.rStartBase S sentinel baseAddr + u.val ≤ baseAddr + idx.span ∧
      SCDAWGIndex.rStartBase S sentinel baseAddr + u.val + 1 ≤ baseAddr + idx.span := by
    obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ :=
      idx.layout_eqs baseAddr
    have := u.isLt; omega
  have hf_b4 : Fits w (baseAddr + 4) := hidx_arena.of_le hf_b4_le
  have hf_rs0 : Fits w (SCDAWGIndex.rStartBase S sentinel baseAddr + u.val) :=
    hidx_arena.of_le hf_rs0_le
  have hf_rs1 : Fits w (SCDAWGIndex.rStartBase S sentinel baseAddr + u.val + 1) :=
    hidx_arena.of_le hf_rs1_le
  have hf_2s : Fits w (stk.length + stk.length) := hrstk_arena.of_le (by omega)
  have hf_4s : Fits w (stk.length + stk.length + (stk.length + stk.length)) :=
    hrstk_arena.of_le (by omega)
  have hf_p0 : Fits w (rStkBase + (stk.length + stk.length + (stk.length + stk.length))) :=
    hrstk_arena.of_le (by omega)
  have hf_p1 : Fits w (rStkBase + (stk.length + stk.length + (stk.length + stk.length)) + 1) :=
    hrstk_arena.of_le (by omega)
  have hf_p2 :
      Fits w (rStkBase + (stk.length + stk.length + (stk.length + stk.length)) + 1 + 1) :=
    hrstk_arena.of_le (by omega)
  have hf_p3 :
      Fits w (rStkBase + (stk.length + stk.length + (stk.length + stk.length)) + 1 + 1 + 1) :=
    hrstk_arena.of_le (by omega)
  have hf_sp1 : Fits w (stk.length + 1) := hrstk_arena.of_le (by omega)
  have hrun : ∃ y, ExecWithin (B := .standard) w pushRightFrame x y 18 ∧
      y.mem = Function.update
        (Function.update
          (Function.update
            (Function.update x.mem (rStkBase + 4 * stk.length) u.val)
            (rStkBase + 4 * stk.length + 1) h)
          (rStkBase + 4 * stk.length + 2) (rCsrStart S sentinel u.val))
        (rStkBase + 4 * stk.length + 3) (rCsrStart S sentinel (u.val + 1)) ∧
      y.regs lrRSp = stk.length + 1 ∧
      (∀ r : Fin 960, r ∉ ([lrTmp, lrCurIdx, lrEndIdx, lrRSp] : List (Fin 960)) →
        y.regs r = x.regs r) := by
    refine WP.exists_execWithin ?_
    unfold pushRightFrame
    have hb4 := hrep.hdr4
    have hrs0 := hrep.rStart_rep u.val (Nat.le_of_lt u.isLt)
    have hrs1 : x.mem (SCDAWGIndex.rStartBase S sentinel baseAddr + u.val + 1) =
        rCsrStart S sentinel (u.val + 1) := by
      have := hrep.rStart_rep (u.val + 1) u.isLt
      simpa [Nat.add_assoc] using this
    wram_exec [hf4, hxb, hf_b4, hb4, hxu, hf_rs0, hrs0, hxo, hf_rs1, hrs1, hxsp, hf_2s, hf_4s,
      hxsb, hf_p0, hxh, hf_p1, hf_p2, hf_p3, hf_sp1]
    refine ⟨?_, by wram_simp, fun r hr => ?_⟩
    · have h4 : stk.length + stk.length + (stk.length + stk.length) = 4 * stk.length := by omega
      have h2' : rStkBase + 4 * stk.length + 1 + 1 = rStkBase + 4 * stk.length + 2 := by omega
      have h3' : rStkBase + 4 * stk.length + 2 + 1 = rStkBase + 4 * stk.length + 3 := by omega
      simp only [Data.write, Data.set, h4, h2', h3']
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [Data.set_regs, Data.write, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
        Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2]
  obtain ⟨y, hex, hym, hysp, hypres⟩ := hrun
  have hout_m : ∀ a, a < rStkBase + 4 * stk.length ∨ rStkBase + 4 * stk.length + 4 ≤ a →
      y.mem a = x.mem a := fun a ha => by
    rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨y, hex.mono (by omega), hout_m,
    hrep.congr (fun a ha1 ha2 =>
      hout_m a (by rcases hdisj_ir with h | h <;> [left; right] <;> omega)),
    dfsStackRep_push hstk (fun a ha1 ha2 => hout_m a (Or.inl (by omega)))
      (by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self])
      (by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self])
      (by rw [hym, Function.update_of_ne (by omega), Function.update_self]; dsimp only; omega)
      (by rw [hym, Function.update_self]),
    hysp, hypres⟩

private theorem peekRightFrame_spec {w : ℕ}
    {S : List ℕ} {sentinel lam : ℕ} {rStkBase : ℕ}
    (hrstk_arena : Fits w (rStkBase + 4 * lam + 8))
    {v : Fin (numNodes S sentinel)} {hv k : ℕ}
    {rest : List (Fin (numNodes S sentinel) × ℕ × ℕ)} (hlen : rest.length + 1 ≤ lam)
    {s : Data 960}
    (hso : s.regs lrOne = 1) (hsrsb : s.regs lrRStkBase = rStkBase)
    (hssp : s.regs lrRSp = rest.length + 1)
    (htop : s.mem (rStkBase + 4 * rest.length) = v.val ∧
      s.mem (rStkBase + 4 * rest.length + 1) = hv ∧
      s.mem (rStkBase + 4 * rest.length + 2) = rCsrStart S sentinel v.val + k ∧
      s.mem (rStkBase + 4 * rest.length + 3) = rCsrStart S sentinel (v.val + 1)) :
    ∃ s₁, ExecWithin (B := .standard) w peekRightFrame s s₁ 11 ∧
      s₁.mem = s.mem ∧
      s₁.regs lrU = v.val ∧ s₁.regs lrH = hv ∧
      s₁.regs lrCurIdx = rCsrStart S sentinel v.val + k ∧
      s₁.regs lrEndIdx = rCsrStart S sentinel (v.val + 1) ∧
      (∀ r : Fin 960, r ∉ ([lrTmp, lrU, lrH, lrCurIdx, lrEndIdx] : List (Fin 960)) →
        s₁.regs r = s.regs r) := by
  refine WP.exists_execWithin ?_
  unfold peekRightFrame
  have hsub : (rest.length + 1) - 1 = rest.length := by omega
  have hf_r : Fits w rest.length := hrstk_arena.of_le (by omega)
  have hf_2r : Fits w (rest.length + rest.length) := hrstk_arena.of_le (by omega)
  have hf_4r : Fits w (rest.length + rest.length + (rest.length + rest.length)) :=
    hrstk_arena.of_le (by omega)
  have h4r : rest.length + rest.length + (rest.length + rest.length) = 4 * rest.length := by omega
  have hf_p0 : Fits w (rStkBase + 4 * rest.length) := hrstk_arena.of_le (by omega)
  have hf_p1 : Fits w (rStkBase + 4 * rest.length + 1) := hrstk_arena.of_le (by omega)
  have hf_p2 : Fits w (rStkBase + 4 * rest.length + 1 + 1) := hrstk_arena.of_le (by omega)
  have hf_p3 : Fits w (rStkBase + 4 * rest.length + 1 + 1 + 1) := hrstk_arena.of_le (by omega)
  have ht0 := htop.1
  have ht1 := htop.2.1
  have ht2 : s.mem (rStkBase + 4 * rest.length + 1 + 1) = rCsrStart S sentinel v.val + k := by
    simpa [Nat.add_assoc] using htop.2.2.1
  have ht3 : s.mem (rStkBase + 4 * rest.length + 1 + 1 + 1) = rCsrStart S sentinel (v.val + 1) := by
    simpa [Nat.add_assoc] using htop.2.2.2
  wram_exec [hssp, hso, hsub, hf_r, hf_2r, hf_4r, h4r, hsrsb, hf_p0, ht0, hf_p1, ht1,
    hf_p2, ht2, hf_p3, ht3]
  refine ⟨rfl, by wram_simp [hsub, h4r, ht0], by wram_simp [hsub, h4r, ht1],
    by wram_simp [hsub, h4r, ht2], by wram_simp [hsub, h4r, ht3], fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
    Function.update_of_ne hr.2.2.2.2]

private theorem advRightFrame_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel lam : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : SCDAWGIndex w S sentinel hno hpos)
    {baseAddr rStkBase : ℕ}
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hrstk_arena : Fits w (rStkBase + 4 * lam + 8))
    (hdisj_ir : baseAddr + idx.span ≤ rStkBase ∨ rStkBase + 4 * lam + 8 ≤ baseAddr)
    {v : Fin (numNodes S sentinel)} {k : ℕ} (hklt : k < (rightEdgesFrom S sentinel v).length)
    {rest : List (Fin (numNodes S sentinel) × ℕ × ℕ)} (hlen : rest.length + 1 ≤ lam)
    {s₁ : Data 960}
    (h1b : s₁.regs ListReg.base = baseAddr)
    (h1o : s₁.regs lrOne = 1) (h1sb : s₁.regs lrRStkBase = rStkBase)
    (h1sp : s₁.regs lrRSp = rest.length + 1)
    (h1cur : s₁.regs lrCurIdx = rCsrStart S sentinel v.val + k)
    (hrep : idx.Rep baseAddr s₁.mem) :
    let e := (rightEdgesFrom S sentinel v)[k]'hklt
    ∃ s₂, ExecWithin (B := .standard) w advRightFrame s₁ s₂ 23 ∧
      s₂.mem = Function.update s₁.mem (rStkBase + 4 * rest.length + 2)
        (rCsrStart S sentinel v.val + (k + 1)) ∧
      s₂.regs lrDst = e.dst.val ∧ s₂.regs lrELen = e.label.length ∧
      s₂.regs lrEOcc = e.occPos ∧
      (∀ r : Fin 960, r ∉ ([lrTmp, lrTmp2, lrDst, lrELen, lrEOcc] : List (Fin 960)) →
        s₂.regs r = s₁.regs r) := by
  dsimp only
  set e := (rightEdgesFrom S sentinel v)[k]'hklt
  have hcsr_succ := rCsrStart_succ S sentinel v
  have he_csr_lt : rCsrStart S sentinel v.val + k < eRight S sentinel := by
    have := rCsrStart_le_eRight S sentinel (v.val + 1); omega
  have he_csr_get : (csrRightEdges S sentinel)[rCsrStart S sentinel v.val + k]'(by
      rw [csrRightEdges_length]; exact he_csr_lt) = e :=
    csrRightEdges_getElem_csr S sentinel v hklt
  have hsub : (rest.length + 1) - 1 = rest.length := by omega
  have hf_r : Fits w rest.length := hrstk_arena.of_le (by omega)
  have hf_2r : Fits w (rest.length + rest.length) := hrstk_arena.of_le (by omega)
  have hf_4r : Fits w (rest.length + rest.length + (rest.length + rest.length)) :=
    hrstk_arena.of_le (by omega)
  have h4r : rest.length + rest.length + (rest.length + rest.length) = 4 * rest.length := by omega
  have hf_p0 : Fits w (rStkBase + 4 * rest.length) := hrstk_arena.of_le (by omega)
  have hf_p1 : Fits w (rStkBase + 4 * rest.length + 1) := hrstk_arena.of_le (by omega)
  have hf_p2 : Fits w (rStkBase + 4 * rest.length + 1 + 1) := hrstk_arena.of_le (by omega)
  have hwr_addr : rStkBase + 4 * rest.length + 1 + 1 = rStkBase + 4 * rest.length + 2 := by omega
  have hf5 : Fits w 5 := fits_small_r hw (by omega)
  have hf6 : Fits w 6 := fits_small_r hw (by omega)
  have hf7 : Fits w 7 := fits_small_r hw (by omega)
  have ⟨h16, hcur1_le, hidx_edst_lt, hidx_elen_lt, hidx_eocc_lt, hbase_le_edst, hbase_le_elen,
      hbase_le_eocc⟩ :
      16 ≤ idx.span ∧
      rCsrStart S sentinel v.val + k + 1 ≤ baseAddr + idx.span ∧
      SCDAWGIndex.rEdgeDstBase S sentinel baseAddr + (rCsrStart S sentinel v.val + k) <
        baseAddr + idx.span ∧
      SCDAWGIndex.rEdgeLenBase S sentinel baseAddr + (rCsrStart S sentinel v.val + k) <
        baseAddr + idx.span ∧
      SCDAWGIndex.rEdgeOccBase S sentinel baseAddr + (rCsrStart S sentinel v.val + k) <
        baseAddr + idx.span ∧
      baseAddr ≤ SCDAWGIndex.rEdgeDstBase S sentinel baseAddr + (rCsrStart S sentinel v.val + k) ∧
      baseAddr ≤ SCDAWGIndex.rEdgeLenBase S sentinel baseAddr + (rCsrStart S sentinel v.val + k) ∧
      baseAddr ≤ SCDAWGIndex.rEdgeOccBase S sentinel baseAddr +
        (rCsrStart S sentinel v.val + k) := by
    obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ :=
      idx.layout_eqs baseAddr
    omega
  have hf_cur1 : Fits w (rCsrStart S sentinel v.val + k + 1) := hidx_arena.of_le hcur1_le
  have hf_b5 : Fits w (baseAddr + 5) := hidx_arena.of_le (by omega)
  have hf_b6 : Fits w (baseAddr + 6) := hidx_arena.of_le (by omega)
  have hf_b7 : Fits w (baseAddr + 7) := hidx_arena.of_le (by omega)
  have hne_b5 : baseAddr + 5 ≠ rStkBase + 4 * rest.length + 2 := by omega
  have hne_b6 : baseAddr + 6 ≠ rStkBase + 4 * rest.length + 2 := by omega
  have hne_b7 : baseAddr + 7 ≠ rStkBase + 4 * rest.length + 2 := by omega
  have hne_dst : SCDAWGIndex.rEdgeDstBase S sentinel baseAddr +
      (rCsrStart S sentinel v.val + k) ≠ rStkBase + 4 * rest.length + 2 := by omega
  have hne_len : SCDAWGIndex.rEdgeLenBase S sentinel baseAddr +
      (rCsrStart S sentinel v.val + k) ≠ rStkBase + 4 * rest.length + 2 := by omega
  have hne_occ : SCDAWGIndex.rEdgeOccBase S sentinel baseAddr +
      (rCsrStart S sentinel v.val + k) ≠ rStkBase + 4 * rest.length + 2 := by omega
  have hf_edst : Fits w (SCDAWGIndex.rEdgeDstBase S sentinel baseAddr +
      (rCsrStart S sentinel v.val + k)) := hidx_arena.of_le (by omega)
  have hf_elen : Fits w (SCDAWGIndex.rEdgeLenBase S sentinel baseAddr +
      (rCsrStart S sentinel v.val + k)) := hidx_arena.of_le (by omega)
  have hf_eocc : Fits w (SCDAWGIndex.rEdgeOccBase S sentinel baseAddr +
      (rCsrStart S sentinel v.val + k)) := hidx_arena.of_le (by omega)
  have hb5 := hrep.hdr5
  have hb6 := hrep.hdr6
  have hb7 := hrep.hdr7
  have hedst : s₁.mem (SCDAWGIndex.rEdgeDstBase S sentinel baseAddr +
      (rCsrStart S sentinel v.val + k)) = e.dst.val := by
    have := hrep.rEdgeDst_rep (rCsrStart S sentinel v.val + k) he_csr_lt
    simpa only [he_csr_get] using this
  have helen : s₁.mem (SCDAWGIndex.rEdgeLenBase S sentinel baseAddr +
      (rCsrStart S sentinel v.val + k)) = e.label.length := by
    have := hrep.rEdgeLen_rep (rCsrStart S sentinel v.val + k) he_csr_lt
    simpa only [he_csr_get] using this
  have heocc : s₁.mem (SCDAWGIndex.rEdgeOccBase S sentinel baseAddr +
      (rCsrStart S sentinel v.val + k)) = e.occPos := by
    have := hrep.rEdgeOcc_rep (rCsrStart S sentinel v.val + k) he_csr_lt
    simpa only [he_csr_get] using this
  refine WP.exists_execWithin ?_
  unfold advRightFrame
  wram_exec [h1sp, h1o, hsub, hf_r, hf_2r, hf_4r, h4r, h1sb, hf_p0, hf_p1, hf_p2,
    hwr_addr, h1cur, hf_cur1, hf5, h1b, hf_b5, Function.update_of_ne hne_b5, hb5,
    hf_edst, Function.update_of_ne hne_dst, hedst, hf6, hf_b6,
    Function.update_of_ne hne_b6, hb6, hf_elen, Function.update_of_ne hne_len, helen,
    hf7, hf_b7, Function.update_of_ne hne_b7, hb7, hf_eocc,
    Function.update_of_ne hne_occ, heocc]
  refine ⟨by simp [Data.write, Data.set, Nat.add_assoc],
    by wram_simp [Function.update_of_ne hne_b5, hb5, Function.update_of_ne hne_dst, hedst],
    by wram_simp [Function.update_of_ne hne_b6, hb6, Function.update_of_ne hne_len, helen],
    by wram_simp [Function.update_of_ne hne_b7, hb7, Function.update_of_ne hne_occ, heocc],
    fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Data.write, Function.update_of_ne hr.1,
    Function.update_of_ne hr.2.1, Function.update_of_ne hr.2.2.1,
    Function.update_of_ne hr.2.2.2.1, Function.update_of_ne hr.2.2.2.2]

private theorem emitRightLeaf_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : SCDAWGIndex w S sentinel hno hpos)
    {baseAddr outPtr outLen hv occVal : ℕ}
    {v : Fin (numNodes S sentinel)}
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hf_diff : Fits w ((nodeLabel S sentinel v).length - hv))
    (hf_sum : Fits w (occVal + ((nodeLabel S sentinel v).length - hv)))
    (hf_op : Fits w (outPtr + outLen))
    (hf_ol1 : Fits w (outLen + 1))
    {s₂ : Data 960}
    (h2b : s₂.regs ListReg.base = baseAddr)
    (h2op : s₂.regs ListReg.outPtr = outPtr) (h2ol : s₂.regs ListReg.outLen = outLen)
    (h2o : s₂.regs lrOne = 1) (h2u : s₂.regs lrU = v.val) (h2h : s₂.regs lrH = hv)
    (h2occ : s₂.regs lrEOcc = occVal)
    (hrep : idx.Rep baseAddr s₂.mem) :
    ∃ s₃, ExecWithin (B := .standard) w emitRightLeaf s₂ s₃ 10 ∧
      s₃.mem = Function.update s₂.mem (outPtr + outLen)
        (occVal + ((nodeLabel S sentinel v).length - hv)) ∧
      s₃.regs ListReg.outLen = outLen + 1 ∧
      (∀ r : Fin 960, r ∉ ([lrTmp, lrTmp2, ListReg.outLen] : List (Fin 960)) →
        s₃.regs r = s₂.regs r) := by
  have hf2 : Fits w 2 := fits_small_r hw (by omega)
  have hf_b2 : Fits w (baseAddr + 2) := hidx_arena.of_le (by
    obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ :=
      idx.layout_eqs baseAddr
    omega)
  have hf_nl : Fits w (SCDAWGIndex.nodeLenBase baseAddr + v.val) := hidx_arena.of_le (by
    obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ :=
      idx.layout_eqs baseAddr
    have := v.isLt; omega)
  have hb2 := hrep.hdr2
  have hnl := hrep.nodeLen_rep v
  refine WP.exists_execWithin ?_
  unfold emitRightLeaf
  wram_exec [hf2, h2b, hf_b2, hb2, h2u, hf_nl, hnl, h2h, hf_diff, h2occ, hf_sum,
    h2op, h2ol, hf_op, h2o, hf_ol1]
  refine ⟨by simp [Data.write, Data.set], by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Data.write, Function.update_of_ne hr.1,
    Function.update_of_ne hr.2.1, Function.update_of_ne hr.2.2]

private theorem addRightLen_spec {w : ℕ}
    {hv elenVal : ℕ} (hf_hnext : Fits w (hv + elenVal))
    {s₂ : Data 960} (h2h : s₂.regs lrH = hv) (h2len : s₂.regs lrELen = elenVal) :
    ∃ s₃, ExecWithin (B := .standard) w addRightLen s₂ s₃ 1 ∧
      s₃.mem = s₂.mem ∧ s₃.regs lrH = hv + elenVal ∧
      (∀ r : Fin 960, r ≠ lrH → s₃.regs r = s₂.regs r) := by
  refine WP.exists_execWithin ?_
  unfold addRightLen
  wram_exec [h2h, h2len, hf_hnext]
  exact ⟨rfl, by wram_simp, fun r hr => by simp [Data.set_regs, Function.update_of_ne hr]⟩

private theorem popRightFrame_spec {w : ℕ}
    {rlen : ℕ} (hf_r : Fits w rlen)
    {s₁ : Data 960} (h1sp : s₁.regs lrRSp = rlen + 1) (h1o : s₁.regs lrOne = 1) :
    ∃ s₂, ExecWithin (B := .standard) w popRightFrame s₁ s₂ 1 ∧
      s₂.mem = s₁.mem ∧ s₂.regs lrRSp = rlen ∧
      (∀ r : Fin 960, r ≠ lrRSp → s₂.regs r = s₁.regs r) := by
  refine WP.exists_execWithin ?_
  unfold popRightFrame
  have hsub : (rlen + 1) - 1 = rlen := by omega
  wram_exec [h1sp, h1o, hsub, hf_r]
  exact ⟨rfl, by wram_simp [hsub], fun r hr => by
    simp [Data.set_regs, Function.update_of_ne hr]⟩

private theorem rightDfsLoop_spec {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel lam : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : SCDAWGIndex w S sentinel hno hpos)
    {baseAddr rStkBase outPtr outMax : ℕ}
    (hSlen : Fits w (P.length + lam + S.length + 2))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hstk_arena : Fits w (rStkBase + 8 * lam + 16))
    (hout_arena : Fits w (outPtr + outMax))
    (hdisj_is : baseAddr + idx.span ≤ rStkBase ∨ rStkBase + 8 * lam + 16 ≤ baseAddr)
    (hdisj_io : baseAddr + idx.span ≤ outPtr ∨ outPtr + outMax ≤ baseAddr)
    (hdisj_so : rStkBase + 8 * lam + 16 ≤ outPtr ∨ outPtr + outMax ≤ rStkBase) :
    ∀ rPot (stk : List (Fin (numNodes S sentinel) × ℕ × ℕ)) (buf : List ℕ) (s : Data 960),
      rPot = (stk.map (rightFrameRPot S sentinel P.length lam)).sum →
      StackOrdered P.length (P.length + lam) stk →
      rightStackValid S sentinel P stk →
      buf.length + (stk.flatMap (rightFrameOut S sentinel P.length lam)).length ≤ outMax →
      s.regs ListReg.base = baseAddr → s.regs ListReg.lam = lam →
      s.regs ListReg.outPtr = outPtr → s.regs ListReg.outLen = buf.length →
      s.regs lrZero = 0 → s.regs lrOne = 1 →
      s.regs lrSink = (sinkNode S sentinel).val →
      s.regs lrTargetR = P.length + lam →
      s.regs lrRStkBase = rStkBase → s.regs lrLStkBase = rStkBase + 4 * lam + 8 →
      s.regs lrRSp = stk.length →
      idx.Rep baseAddr s.mem → OutBufRep outPtr buf s.mem →
      DfsStackRep (rCsrStart S sentinel) rStkBase stk s.mem →
      let rem := stk.flatMap (rightFrameOut S sentinel P.length lam)
      let lPot := (stk.map (rightFrameLPot S sentinel P.length lam)).sum
      ∃ t, ExecWithin w rightDfsLoop s t (96 * rPot + 64 * lPot + 2) ∧
        (∀ a, (a < rStkBase ∨ rStkBase + 8 * lam + 16 ≤ a) →
          (a < outPtr + buf.length ∨ outPtr + buf.length + rem.length ≤ a) →
          t.mem a = s.mem a) ∧
        OutBufRep outPtr (buf ++ rem) t.mem ∧
        t.regs ListReg.outLen = buf.length + rem.length ∧
        (∀ r : Fin 960, r ∈ ([ListReg.base, ListReg.patPtr, ListReg.patLen, ListReg.lam,
            ListReg.scratch, ListReg.outPtr] : List (Fin 960)) → t.regs r = s.regs r) := by
  set lStkBase := rStkBase + 4 * lam + 8
  have hrstk_arena : Fits w (rStkBase + 4 * lam + 8) := hstk_arena.of_le (by omega)
  have hlstk_arena : Fits w (lStkBase + 4 * lam + 8) := hstk_arena.of_le (by omega)
  have hdisj_ir : baseAddr + idx.span ≤ rStkBase ∨ rStkBase + 4 * lam + 8 ≤ baseAddr := by
    rcases hdisj_is with h1 | h1 <;> [left; right] <;> omega
  have hdisj_il : baseAddr + idx.span ≤ lStkBase ∨ lStkBase + 4 * lam + 8 ≤ baseAddr := by
    rcases hdisj_is with h1 | h1 <;> [left; right] <;> omega
  have hdisj_lo : lStkBase + 4 * lam + 8 ≤ outPtr ∨ outPtr + outMax ≤ lStkBase := by
    rcases hdisj_so with h1 | h1 <;> [left; right] <;> omega
  intro rPot
  induction rPot with
  | zero =>
    intro stk buf s hrpot _ _ _ _ _ _ hsol hsz _ _ _ _ _ hssp _ hsob _
    have hstk_nil : stk = [] := by
      cases stk with
      | nil => rfl
      | cons f rest =>
        simp only [List.map_cons, List.sum_cons, rightFrameRPot] at hrpot; omega
    subst hstk_nil
    have hc : ¬ (Cond.lt lrZero lrRSp).Holds s := by simp [Cond.holds_lt, hsz, hssp]
    exact ⟨s, (ExecWithin.loop_exit hc).mono (by omega), fun _ _ _ => rfl,
      by simpa using hsob, by simpa using hsol, fun _ _ => rfl⟩
  | succ rp ih =>
    intro stk buf s hrpot hord hval hcap hsb hslam hsop hsol hsz hso hssink hstgt hsrsb
      hslsb hssp hsrep hsob hsstk
    cases stk with
    | nil => simp at hrpot
    | cons f rest =>
      obtain ⟨v, hv, k⟩ := f
      have hstk_len : rest.length + 1 ≤ lam := by
        have := hord.length_le; simp only [List.length_cons] at this; omega
      have ⟨hRv, hk_le⟩ := hval (v, hv, k) (by simp)
      dsimp only at hRv hk_le hord
      have hhv_ge : P.length ≤ hv := hord.1
      have hhv_lt : hv < P.length + lam := hord.2.1
      have hrest_val : rightStackValid S sentinel P rest :=
        fun g hg => hval g (List.mem_cons_of_mem _ hg)
      have htop := dfsStackRep_top hsstk
      have hrest_stk := dfsStackRep_pop hsstk
      have hc_loop : (Cond.lt lrZero lrRSp).Holds s := by
        simp only [Cond.holds_lt, hsz, hssp, List.length_cons]; omega
      have hf_r : Fits w rest.length := hrstk_arena.of_le (by omega)
      obtain ⟨s₁, hex_pk, hs1m, hs1u, hs1h, hs1cur, hs1end, hs1pres⟩ :=
        peekRightFrame_spec hrstk_arena hstk_len hso hsrsb (by simpa using hssp) htop
      have hcsr_succ := rCsrStart_succ S sentinel v
      by_cases hklt : k < (rightEdgesFrom S sentinel v).length
      · have hc_cur : (Cond.lt lrCurIdx lrEndIdx).Holds s₁ := by
          simp only [Cond.holds_lt, hs1cur, hs1end, hcsr_succ]; omega
        set e := (rightEdgesFrom S sentinel v)[k]'hklt
        obtain ⟨_, c, hc, he_mk⟩ := mem_rightEdgesFrom_iff.mp (List.getElem_mem hklt)
        have hstep_e := rightEdge_step hno hRv hc
        have he_lpos : 0 < e.label.length := by
          change 0 < ((rightEdgesFrom S sentinel v)[k]'hklt).label.length
          rw [he_mk]; exact mkRightEdge_label_pos hno v c
        obtain ⟨s₂, hex_adv, hs2m, hs2dst, hs2len, hs2occ, hs2pres⟩ :=
          advRightFrame_spec hw idx hidx_arena hrstk_arena hdisj_ir hklt hstk_len
            ((hs1pres _ (by decide)).trans hsb) ((hs1pres _ (by decide)).trans hso)
            ((hs1pres _ (by decide)).trans hsrsb)
            (by simpa using (hs1pres _ (by decide)).trans hssp) hs1cur
            (by rw [hs1m]; exact hsrep)
        rw [hs1m] at hs2m
        have hrep2 : idx.Rep baseAddr s₂.mem := hsrep.congr fun a ha1 ha2 => by
          rw [hs2m, Function.update_of_ne (by rcases hdisj_is with h | h <;> omega)]
        have hob2 : OutBufRep outPtr buf s₂.mem := outBufRep_congr hsob fun a ha1 ha2 => by
          have hcap_b : buf.length ≤ outMax := by omega
          rw [hs2m, Function.update_of_ne (by rcases hdisj_so with h | h <;> omega)]
        have hstk2 : DfsStackRep (rCsrStart S sentinel) rStkBase ((v, hv, k + 1) :: rest)
            s₂.mem :=
          dfsStackRep_push hrest_stk
            (fun a ha1 ha2 => by rw [hs2m, Function.update_of_ne (by omega)])
            (by rw [hs2m, Function.update_of_ne (by omega)]; exact htop.1)
            (by rw [hs2m, Function.update_of_ne (by omega)]; exact htop.2.1)
            (by rw [hs2m, Function.update_self])
            (by rw [hs2m, Function.update_of_ne (by omega)]; exact htop.2.2.2)
        have hdrop_cons : (rightEdgesFrom S sentinel v).drop k =
            e :: (rightEdgesFrom S sentinel v).drop (k + 1) :=
          (List.cons_getElem_drop_succ (h := hklt)).symm
        have hget2 : ∀ r : Fin 960,
            r ∉ ([lrTmp, lrTmp2, lrU, lrH, lrCurIdx, lrEndIdx,
                  lrDst, lrELen, lrEOcc] : List (Fin 960)) →
            s₂.regs r = s.regs r := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          exact (hs2pres r (by simp [hr.1, hr.2.1, hr.2.2.2.2.2.2])).trans
            (hs1pres r (by simp [hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1]))
        have hs2sink : s₂.regs lrSink = (sinkNode S sentinel).val :=
          (hget2 lrSink (by decide)).trans hssink
        have hs2u : s₂.regs lrU = v.val := (hs2pres lrU (by decide)).trans hs1u
        have hs2h : s₂.regs lrH = hv := (hs2pres lrH (by decide)).trans hs1h
        have hval_adv : rightStackValid S sentinel P ((v, hv, k + 1) :: rest) := by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hmem
          · exact ⟨hRv, by dsimp only; omega⟩
          · exact hrest_val g hmem
        -- Branch on e.dst = sink
        by_cases hdsink : e.dst = sinkNode S sentinel
        · have hc_s : (Cond.eq lrDst lrSink).Holds s₂ := by
            rw [Cond.holds_eq, hs2dst, hs2sink]; exact congrArg Fin.val hdsink
          have he_occ_mem : e.occPos ∈ occursPos S (nodeLabel S sentinel v) := by
            change ((rightEdgesFrom S sentinel v)[k]'hklt).occPos ∈ _
            rw [he_mk]; exact (hstep_e.1 (by rw [← he_mk]; exact hdsink)).1
          have hval_le : e.occPos + ((nodeLabel S sentinel v).length - hv) ≤ S.length := by
            have := (hRv.occursAt he_occ_mem).1; omega
          have hrem_eq : ((v, hv, k) :: rest).flatMap (rightFrameOut S sentinel P.length lam) =
              (e.occPos + ((nodeLabel S sentinel v).length - hv)) ::
                ((v, hv, k + 1) :: rest).flatMap (rightFrameOut S sentinel P.length lam) := by
            simp only [List.flatMap_cons, rightFrameOut, hdrop_cons, hdsink, ↓reduceIte,
              List.cons_append, List.nil_append]
          have hrpot_eq : rp = (((v, hv, k + 1) :: rest).map
              (rightFrameRPot S sentinel P.length lam)).sum := by
            simp only [List.map_cons, List.sum_cons, rightFrameRPot, hdrop_cons, hdsink,
              ↓reduceIte] at hrpot ⊢; omega
          have hlpot_eq : (((v, hv, k) :: rest).map
              (rightFrameLPot S sentinel P.length lam)).sum =
              (((v, hv, k + 1) :: rest).map
                (rightFrameLPot S sentinel P.length lam)).sum := by
            simp [rightFrameLPot, hdrop_cons, hdsink]
          have hf_diff : Fits w ((nodeLabel S sentinel v).length - hv) := hSlen.of_le (by omega)
          have hf_sum : Fits w (e.occPos + ((nodeLabel S sentinel v).length - hv)) :=
            hSlen.of_le (by omega)
          have hf_op : Fits w (outPtr + buf.length) := hout_arena.of_le (by
            rw [hrem_eq] at hcap; simp only [List.length_cons] at hcap; omega)
          have hf_ol1 : Fits w (buf.length + 1) := hout_arena.of_le (by
            rw [hrem_eq] at hcap; simp only [List.length_cons] at hcap; omega)
          obtain ⟨s₃, hex_em, hs3m, hs3ol, hs3pres⟩ :=
            emitRightLeaf_spec hw idx hidx_arena hf_diff hf_sum hf_op hf_ol1
              ((hget2 ListReg.base (by decide)).trans hsb)
              ((hget2 ListReg.outPtr (by decide)).trans hsop)
              ((hget2 ListReg.outLen (by decide)).trans hsol)
              ((hget2 lrOne (by decide)).trans hso) hs2u hs2h hs2occ hrep2
          have hrep3 : idx.Rep baseAddr s₃.mem := hrep2.congr fun a ha1 ha2 => by
            rw [hs3m, Function.update_of_ne (by
              rw [hrem_eq] at hcap; simp only [List.length_cons] at hcap
              rcases hdisj_io with h | h <;> omega)]
          have hob3 : OutBufRep outPtr (buf ++ [e.occPos +
            ((nodeLabel S sentinel v).length - hv)])
              s₃.mem := by rw [hs3m]; exact outBufRep_append_singleton hob2
          have hstk3 : DfsStackRep (rCsrStart S sentinel) rStkBase ((v, hv, k + 1) :: rest)
              s₃.mem := dfsStackRep_congr hstk2 fun a ha1 ha2 => by
            rw [hs3m, Function.update_of_ne (by
              rw [hrem_eq] at hcap; simp only [List.length_cons] at hcap ha2
              rcases hdisj_so with h | h <;> omega)]
          obtain ⟨t, hext, htout, htob, htol, htpres⟩ :=
            ih ((v, hv, k + 1) :: rest)
              (buf ++ [e.occPos + ((nodeLabel S sentinel v).length - hv)]) s₃ hrpot_eq hord
              hval_adv
              (by rw [hrem_eq] at hcap; simp only [List.length_append, List.length_cons,
                List.length_nil] at hcap ⊢; omega)
              ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsb))
              ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hslam))
              ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsop))
              (by simpa using hs3ol)
              ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsz))
              ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hso))
              ((hs3pres _ (by decide)).trans hs2sink)
              ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hstgt))
              ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsrsb))
              ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hslsb))
              ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hssp))
              hrep3 hob3 hstk3
          refine ⟨t, (ExecWithin.loop_iter hc_loop
              (hex_pk.seq (ExecWithin.branch_pos hc_cur
                (hex_adv.seq (ExecWithin.branch_pos hc_s hex_em)))) hext).mono
              (by rw [hlpot_eq]; omega),
            fun a ha1 ha2 => ?_,
            by rw [hrem_eq]; simpa [List.append_assoc] using htob,
            by rw [hrem_eq]; simp only [List.length_append, List.length_cons,
              List.length_nil] at htol ⊢; omega,
            fun r hr => ?_⟩
          · rw [htout a ha1 (by
              rw [hrem_eq] at ha2
              simp only [List.length_append, List.length_cons, List.length_nil] at ha2 ⊢
              rcases ha2 with h | h <;> [left; right] <;> omega)]
            rw [hs3m, Function.update_of_ne (by
              rw [hrem_eq] at ha2; simp only [List.length_cons] at ha2
              rcases ha2 with h | h <;> omega)]
            rw [hs2m, Function.update_of_ne (by rcases ha1 with h | h <;> omega)]
          · have hr' : r ∉ ([lrTmp, lrTmp2, lrU, lrH, lrCurIdx, lrEndIdx, lrDst, lrELen,
                lrEOcc, ListReg.outLen] : List (Fin 960)) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
            exact (htpres r hr).trans ((hs3pres r (by simp [hr'.1, hr'.2.1,
              hr'.2.2.2.2.2.2.2.2.2])).trans (hget2 r (by simp [hr'.1, hr'.2.1, hr'.2.2.1,
              hr'.2.2.2.1, hr'.2.2.2.2.1, hr'.2.2.2.2.2.1, hr'.2.2.2.2.2.2.1,
              hr'.2.2.2.2.2.2.2.1, hr'.2.2.2.2.2.2.2.2.1])))
        · have hc_s : ¬ (Cond.eq lrDst lrSink).Holds s₂ := by
            simp only [Cond.holds_eq, hs2dst, hs2sink]
            intro heq; exact hdsink (Fin.ext heq)
          have hR_dst : RightInv S sentinel P e.dst (hv + e.label.length) := by
            change RightInv S sentinel P ((rightEdgesFrom S sentinel v)[k]'hklt).dst
              (hv + ((rightEdgesFrom S sentinel v)[k]'hklt).label.length)
            rw [he_mk]; exact (hstep_e.2 (by rw [← he_mk]; exact hdsink)).1
          have he_len_le : e.label.length ≤ S.length + 1 := by
            have hocc := (mem_occursPos.mp (nodeOcc_mem_occursPos hR_dst.1)).1
            have := hR_dst.2.2.1; omega
          have hf_hnext : Fits w (hv + e.label.length) :=
            hSlen.of_le (by omega)
          obtain ⟨s₃, hex_ah, hs3m, hs3h, hs3pres⟩ :=
            addRightLen_spec hf_hnext hs2h hs2len
          have hs3tgt : s₃.regs lrTargetR = P.length + lam :=
            (hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hstgt)
          have hs3dst : s₃.regs lrDst = e.dst.val := (hs3pres _ (by decide)).trans hs2dst
          by_cases hnext_lt : hv + e.label.length < P.length + lam
          · have hc_nh : (Cond.lt lrH lrTargetR).Holds s₃ := by
              simp [Cond.holds_lt, hs3h, hs3tgt, hnext_lt]
            have hord_next : StackOrdered P.length (P.length + lam)
                ((e.dst, hv + e.label.length, 0) :: (v, hv, k + 1) :: rest) :=
              ⟨Nat.le_trans hhv_ge (Nat.le_add_right _ _), hnext_lt,
                ⟨hhv_ge, Nat.lt_add_of_pos_right he_lpos, hord.2.2⟩⟩
            have hval_next : rightStackValid S sentinel P
                ((e.dst, hv + e.label.length, 0) :: (v, hv, k + 1) :: rest) := by
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hmem
              · exact ⟨hR_dst, Nat.zero_le _⟩
              · exact hval_adv g hmem
            have hrem_eq : ((v, hv,
              k) :: rest).flatMap (rightFrameOut S sentinel P.length lam) =
                ((e.dst, hv + e.label.length, 0) :: (v, hv, k + 1) :: rest).flatMap
                  (rightFrameOut S sentinel P.length lam) := by
              simp only [List.flatMap_cons, rightFrameOut, hdrop_cons, ite_eq_right hdsink,
                List.drop_zero, List.append_assoc]
              congr 1
              rw [rightOut_succ_of_lt _ _ _ _ _ _ hnext_lt]
              refine List.flatMap_congr fun e' he' => ?_
              obtain ⟨_, c', _, rfl⟩ := mem_rightEdgesFrom_iff.mp he'
              have hlp' := mkRightEdge_label_pos hno e.dst c'
              by_cases hs' : (mkRightEdge S sentinel e.dst c').dst = sinkNode S sentinel
              · simp [hs']
              · simp only [ite_eq_right hs']
                exact (rightOut_work_fuel_irrel (m := P.length) (lam := lam) hno lam (lam + 1)
                  (mkRightEdge S sentinel e.dst c').dst
                  (hv + e.label.length + (mkRightEdge S sentinel e.dst c').label.length)
                  (by omega) (by omega)).1
            have hrpot_eq : rp =
                (((e.dst, hv + e.label.length, 0) :: (v, hv, k + 1) :: rest).map
                  (rightFrameRPot S sentinel P.length lam)).sum := by
              simp only [List.map_cons, List.sum_cons, rightFrameRPot, hdrop_cons,
                ite_eq_right hdsink, List.drop_zero] at hrpot ⊢
              have hrw : rightWork S sentinel P.length lam (lam + 1) e.dst (hv +
                e.label.length) =
                  1 + ((rightEdgesFrom S sentinel e.dst).map fun e' =>
                    1 + if e'.dst = sinkNode S sentinel then 0
                        else rightWork S sentinel P.length lam (lam + 1) e'.dst
                          (hv + e.label.length + e'.label.length)).sum := by
                rw [rightWork_succ_of_lt _ _ _ _ _ _ hnext_lt]
                congr 1; apply congrArg List.sum; refine List.map_congr_left fun e' he' => ?_
                obtain ⟨_, c', _, rfl⟩ := mem_rightEdgesFrom_iff.mp he'
                have hlp' := mkRightEdge_label_pos hno e.dst c'
                by_cases hs' : (mkRightEdge S sentinel e.dst c').dst = sinkNode S sentinel
                · simp [hs']
                · simp only [ite_eq_right hs']; congr 1
                  exact (rightOut_work_fuel_irrel (m := P.length) (lam := lam) hno lam (lam + 1)
                    (mkRightEdge S sentinel e.dst c').dst
                    (hv + e.label.length + (mkRightEdge S sentinel e.dst c').label.length)
                    (by omega) (by omega)).2.1
              rw [hrw] at hrpot; omega
            have hlpot_eq : (((v, hv, k) :: rest).map
                (rightFrameLPot S sentinel P.length lam)).sum =
                (((e.dst, hv + e.label.length, 0) :: (v, hv, k + 1) :: rest).map
                  (rightFrameLPot S sentinel P.length lam)).sum := by
              simp only [List.map_cons, List.sum_cons, rightFrameLPot, hdrop_cons,
                ite_eq_right hdsink, List.drop_zero]
              have hlw : totalLeftWork S sentinel P.length lam (lam + 1) e.dst
                    (hv + e.label.length) =
                  ((rightEdgesFrom S sentinel e.dst).map fun e' =>
                    if e'.dst = sinkNode S sentinel then 0
                    else totalLeftWork S sentinel P.length lam (lam + 1) e'.dst
                      (hv + e.label.length + e'.label.length)).sum := by
                rw [totalLeftWork_succ_of_lt _ _ _ _ _ _ hnext_lt]
                apply congrArg List.sum; refine List.map_congr_left fun e' he' => ?_
                obtain ⟨_, c', _, rfl⟩ := mem_rightEdgesFrom_iff.mp he'
                have hlp' := mkRightEdge_label_pos hno e.dst c'
                by_cases hs' : (mkRightEdge S sentinel e.dst c').dst = sinkNode S sentinel
                · simp [hs']
                · simp only [ite_eq_right hs']
                  exact (rightOut_work_fuel_irrel (m := P.length) (lam := lam) hno lam (lam + 1)
                    (mkRightEdge S sentinel e.dst c').dst
                    (hv + e.label.length + (mkRightEdge S sentinel e.dst c').label.length)
                    (by omega) (by omega)).2.2
              rw [hlw]; omega
            let s₃u := s₃.set lrU e.dst.val
            have hex_u : ExecWithin (B := .standard) w (ram[ lrU ← lrDst ]) s₃ s₃u 1 := by
              simpa [s₃u, hs3dst] using
                ExecWithin.copy (B := .standard) (w := w) (d := lrU) (s := lrDst) (x := s₃)
            have hs3u_ne : ∀ r : Fin 960, r ≠ lrU → s₃u.regs r = s₃.regs r :=
              fun r hr => by simp [s₃u, Data.set_regs, Function.update_of_ne hr]
            obtain ⟨s₄, hex_ps, hs4out, hs4rep, hs4stk, hs4sp, hs4pres⟩ :=
              pushRightFrame_spec hw idx hidx_arena hrstk_arena hdisj_ir (u := e.dst)
                (stk := (v, hv, k + 1) :: rest) (by simpa using hstk_len)
                ((hs3u_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans
                  ((hget2 _ (by decide)).trans hsb)))
                ((hs3u_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans
                  ((hget2 _ (by decide)).trans hso)))
                ((hs3u_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans
                  ((hget2 _ (by decide)).trans hsrsb)))
                ((hs3u_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans
                  (by simpa using (hget2 _ (by decide)).trans hssp)))
                (by simp [s₃u, Data.set_regs])
                ((hs3u_ne _ (by decide)).trans hs3h)
                (by rw [show s₃u.mem = s₂.mem from hs3m]; exact hrep2)
                (by rw [show s₃u.mem = s₂.mem from hs3m]; exact hstk2)
            have hob4 : OutBufRep outPtr buf s₄.mem :=
              outBufRep_congr (mem₁ := s₃u.mem)
                (by rw [show s₃u.mem = s₂.mem from hs3m]; exact hob2)
                fun a ha1 ha2 => hs4out a (by
                  simp only [List.length_cons]
                  rcases hdisj_so with h1 | h1 <;> [right; left] <;> omega)
            obtain ⟨t, hext, htout, htob, htol, htpres⟩ :=
              ih ((e.dst, hv + e.label.length, 0) :: (v, hv, k + 1) :: rest) buf s₄
                hrpot_eq hord_next hval_next (by rw [← hrem_eq]; exact hcap)
                ((hs4pres _ (by decide)).trans ((hs3u_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsb))))
                ((hs4pres _ (by decide)).trans ((hs3u_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hslam))))
                ((hs4pres _ (by decide)).trans ((hs3u_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsop))))
                ((hs4pres _ (by decide)).trans ((hs3u_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsol))))
                ((hs4pres _ (by decide)).trans ((hs3u_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsz))))
                ((hs4pres _ (by decide)).trans ((hs3u_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hso))))
                ((hs4pres _ (by decide)).trans ((hs3u_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans hs2sink)))
                ((hs4pres _ (by decide)).trans ((hs3u_ne _ (by decide)).trans hs3tgt))
                ((hs4pres _ (by decide)).trans ((hs3u_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsrsb))))
                ((hs4pres _ (by decide)).trans ((hs3u_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hslsb))))
                (by simpa using hs4sp) hs4rep hob4 hs4stk
            refine ⟨t, (ExecWithin.loop_iter hc_loop
                (hex_pk.seq (ExecWithin.branch_pos hc_cur
                  (hex_adv.seq (ExecWithin.branch_neg hc_s
                    (hex_ah.seq (ExecWithin.branch_pos hc_nh (hex_u.seq hex_ps))))))) hext).mono
                (by rw [hlpot_eq]; omega),
              fun a ha1 ha2 => ?_, by rw [hrem_eq]; exact htob, by rw [hrem_eq]; exact htol,
              fun r hr => ?_⟩
            · rw [htout a ha1 (by rw [← hrem_eq]; exact ha2)]
              rw [hs4out a (by
                simp only [List.length_cons]
                rcases ha1 with h1 | h1 <;> [left; right] <;> omega)]
              rw [show s₃u.mem = s₂.mem from hs3m, hs2m,
                Function.update_of_ne (by rcases ha1 with h | h <;> omega)]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact (htpres _ (by simp)).trans ((hs4pres _ (by decide)).trans
                  ((hs3u_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans
                    (hget2 _ (by decide)))))
          · -- Right frontier reached (`hv + e.label.length ≥ P.length + lam`)
            have hc_nh : ¬ (Cond.lt lrH lrTargetR).Holds s₃ := by
              simp [Cond.holds_lt, hs3h, hs3tgt, hnext_lt]
            have hnext_ge : P.length + lam ≤ hv + e.label.length := by omega
            let lOut := leftOut S sentinel lam (lam + 1) e.dst
              ((nodeLabel S sentinel e.dst).length - (hv + e.label.length))
            have hlOut_len : lOut.length = (leftOut S sentinel lam (lam + 1) e.dst
              ((nodeLabel S sentinel e.dst).length - (hv + e.label.length))).length := rfl
            let lWk := leftWork S sentinel lam (lam + 1) e.dst
              ((nodeLabel S sentinel e.dst).length - (hv + e.label.length))
            have hrem_eq : ((v, hv,
              k) :: rest).flatMap (rightFrameOut S sentinel P.length lam) =
                lOut ++ ((v, hv, k +
                  1) :: rest).flatMap (rightFrameOut S sentinel P.length lam) := by
              simp only [List.flatMap_cons, rightFrameOut, hdrop_cons, ite_eq_right hdsink,
                rightOut_of_ge _ _ _ _ _ _ hnext_ge, List.append_assoc]; rfl
            have hrpot_eq : rp = (((v, hv, k + 1) :: rest).map
                (rightFrameRPot S sentinel P.length lam)).sum := by
              simp only [List.map_cons, List.sum_cons, rightFrameRPot, hdrop_cons,
                ite_eq_right hdsink, rightWork_of_ge _ _ _ _ _ _ hnext_ge] at hrpot ⊢; omega
            have hlpot_eq : (((v, hv, k) :: rest).map
                (rightFrameLPot S sentinel P.length lam)).sum =
                lWk + (((v, hv, k + 1) :: rest).map
                  (rightFrameLPot S sentinel P.length lam)).sum := by
              simp only [List.map_cons, List.sum_cons, rightFrameLPot, hdrop_cons,
                ite_eq_right hdsink, totalLeftWork_of_ge _ _ _ _ _ _ hnext_ge]; omega
            let s₃v := s₃.set lrV e.dst.val
            have hex_v : ExecWithin (B := .standard) w (ram[ lrV ← lrDst ]) s₃ s₃v 1 := by
              simpa [s₃v, hs3dst] using
                ExecWithin.copy (B := .standard) (w := w) (d := lrV) (s := lrDst) (x := s₃)
            have hs3v_ne : ∀ r : Fin 960, r ≠ lrV → s₃v.regs r = s₃.regs r :=
              fun r hr => by simp [s₃v, Data.set_regs, Function.update_of_ne hr]
            obtain ⟨s₄, hex_lf, hs4out, hs4rep, hs4ob, hs4ol, hs4pres⟩ :=
              runLeftFromRight_spec hw idx hSlen hidx_arena hlstk_arena hout_arena
                hdisj_il hdisj_io hdisj_lo hR_dst
                (by rw [hrem_eq] at hcap; simp only [List.length_append] at hcap; omega)
                ((hs3v_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans
                  ((hget2 _ (by decide)).trans hsb)))
                ((hs3v_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans
                  ((hget2 _ (by decide)).trans hslam)))
                ((hs3v_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans
                  ((hget2 _ (by decide)).trans hsop)))
                ((hs3v_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans
                  ((hget2 _ (by decide)).trans hsol)))
                ((hs3v_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans
                  ((hget2 _ (by decide)).trans hsz)))
                ((hs3v_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans
                  ((hget2 _ (by decide)).trans hso)))
                ((hs3v_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans hs2sink))
                ((hs3v_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans
                  ((hget2 _ (by decide)).trans hslsb)))
                (by simp [s₃v, Data.set_regs])
                ((hs3v_ne _ (by decide)).trans hs3h)
                (by rw [show s₃v.mem = s₂.mem from hs3m]; exact hrep2)
                (by rw [show s₃v.mem = s₂.mem from hs3m]; exact hob2)
            have hstk4 : DfsStackRep (rCsrStart S sentinel) rStkBase ((v, hv, k + 1) :: rest)
                s₄.mem :=
              dfsStackRep_congr (mem₁ := s₃v.mem)
                (by rw [show s₃v.mem = s₂.mem from hs3m]; exact hstk2)
                fun a ha1 ha2 =>
                  hs4out a (Or.inl (by simp only [List.length_cons] at ha2; omega))
                    (by rw [hrem_eq] at hcap; simp only [List.length_append, List.length_cons]
                          at hcap ha2
                        rcases hdisj_so with h1 | h1 <;> [left; right] <;> omega)
            obtain ⟨t, hext, htout, htob, htol, htpres⟩ :=
              ih ((v, hv, k + 1) :: rest) (buf ++ lOut) s₄ hrpot_eq hord hval_adv
                (by rw [hrem_eq] at hcap; simp only [List.length_append] at hcap ⊢; omega)
                ((hs4pres _ (by decide)).trans ((hs3v_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsb))))
                ((hs4pres _ (by decide)).trans ((hs3v_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hslam))))
                ((hs4pres _ (by decide)).trans ((hs3v_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsop))))
                (by simpa using hs4ol)
                ((hs4pres _ (by decide)).trans ((hs3v_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsz))))
                ((hs4pres _ (by decide)).trans ((hs3v_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hso))))
                ((hs4pres _ (by decide)).trans ((hs3v_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans hs2sink)))
                ((hs4pres _ (by decide)).trans ((hs3v_ne _ (by decide)).trans hs3tgt))
                ((hs4pres _ (by decide)).trans ((hs3v_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsrsb))))
                ((hs4pres _ (by decide)).trans ((hs3v_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hslsb))))
                ((hs4pres _ (by decide)).trans ((hs3v_ne _ (by decide)).trans
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hssp))))
                hs4rep hs4ob hstk4
            refine ⟨t, (ExecWithin.loop_iter hc_loop
                (hex_pk.seq (ExecWithin.branch_pos hc_cur
                  (hex_adv.seq (ExecWithin.branch_neg hc_s
                    (hex_ah.seq (ExecWithin.branch_neg hc_nh (hex_v.seq hex_lf)))))))
                hext).mono (by rw [hlpot_eq]; omega),
              fun a ha1 ha2 => ?_,
              by rw [hrem_eq]; simpa [List.append_assoc] using htob,
              by rw [hrem_eq]; simp only [List.length_append] at htol ⊢; omega,
              fun r hr => ?_⟩
            · rw [htout a ha1 (by
                rw [hrem_eq] at ha2; simp only [List.length_append] at ha2 ⊢; omega)]
              rw [hs4out a (by rcases ha1 with h1 | h1 <;> [left; right] <;> omega)
                (by rw [hrem_eq] at ha2; simp only [List.length_append] at ha2
                    rcases ha2 with h1 | h1 <;> [left; right] <;> omega)]
              rw [show s₃v.mem = s₂.mem from hs3m, hs2m,
                Function.update_of_ne (by rcases ha1 with h | h <;> omega)]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact (htpres _ (by simp)).trans ((hs4pres _ (by decide)).trans
                  ((hs3v_ne _ (by decide)).trans ((hs3pres _ (by decide)).trans
                    (hget2 _ (by decide)))))
      · -- k = (rightEdgesFrom v).length: pop frame
        have hk_eq : k = (rightEdgesFrom S sentinel v).length := by omega
        have hc_cur : ¬ (Cond.lt lrCurIdx lrEndIdx).Holds s₁ := by
          simp only [Cond.holds_lt, hs1cur, hs1end, hcsr_succ, hk_eq]; omega
        have hdrop_nil : (rightEdgesFrom S sentinel v).drop k = [] :=
          List.drop_eq_nil_of_le (by omega)
        have hrem_eq : ((v, hv, k) :: rest).flatMap (rightFrameOut S sentinel P.length lam) =
            rest.flatMap (rightFrameOut S sentinel P.length lam) := by
          simp [rightFrameOut, hdrop_nil]
        have hrpot_eq : rp = (rest.map (rightFrameRPot S sentinel P.length lam)).sum := by
          simp only [List.map_cons, List.sum_cons, rightFrameRPot, hdrop_nil,
            List.map_nil, List.sum_nil] at hrpot; omega
        have hlpot_eq : (((v, hv, k) :: rest).map
            (rightFrameLPot S sentinel P.length lam)).sum =
            (rest.map (rightFrameLPot S sentinel P.length lam)).sum := by
          simp [rightFrameLPot, hdrop_nil]
        obtain ⟨s₂, hex_pop, hs2m, hs2sp, hs2pres⟩ :=
          popRightFrame_spec hf_r
            (by simpa using (hs1pres lrRSp (by decide)).trans hssp)
            ((hs1pres lrOne (by decide)).trans hso)
        have hs2m' : s₂.mem = s.mem := hs2m.trans hs1m
        obtain ⟨t, hext, htout, htob, htol, htpres⟩ :=
          ih rest buf s₂ hrpot_eq (hord.2.2.mono (le_of_lt hhv_lt)) hrest_val
            (by rw [← hrem_eq]; exact hcap)
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hsb))
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hslam))
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hsop))
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hsol))
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hsz))
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hso))
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hssink))
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hstgt))
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hsrsb))
            ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hslsb))
            hs2sp (by rw [hs2m']; exact hsrep) (by rw [hs2m']; exact hsob)
            (by rw [hs2m']; exact hrest_stk)
        refine ⟨t, (ExecWithin.loop_iter hc_loop
            (hex_pk.seq (ExecWithin.branch_neg hc_cur hex_pop)) hext).mono
            (by rw [hlpot_eq]; omega),
          fun a ha1 ha2 => (htout a ha1 (by rw [← hrem_eq]; exact ha2)).trans
            (congrFun hs2m' a),
          by rw [hrem_eq]; exact htob, by rw [hrem_eq]; exact htol, fun r hr => ?_⟩
        have hne_r : r ≠ lrRSp ∧
          r ∉ ([lrTmp, lrU, lrH, lrCurIdx, lrEndIdx] : List (Fin 960)) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (htpres r hr).trans ((hs2pres r hne_r.1).trans (hs1pres r hne_r.2))

/-- **Main right-context DFS specification** (`main.tex:436-445`): `rightDfsCode` executes in
`≤ 96 * rightWork + 64 * totalLeftWork + 45` standard Word-RAM instructions, writes
`rightOut S sentinel P.length lam (lam + 1) u h` into `[outPtr, outPtr + out.length)`, modifies
ONLY `[rStkBase, rStkBase + 8 * lam + 16)` and `[outPtr, outPtr + out.length)`, and preserves all
caller input registers. -/
theorem rightDfsCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel lam : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : SCDAWGIndex w S sentinel hno hpos)
    {baseAddr rStkBase outPtr outMax : ℕ}
    (hSlen : Fits w (P.length + lam + S.length + 2))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hstk_arena : Fits w (rStkBase + 8 * lam + 16))
    (hout_arena : Fits w (outPtr + outMax))
    (hdisj_is : baseAddr + idx.span ≤ rStkBase ∨ rStkBase + 8 * lam + 16 ≤ baseAddr)
    (hdisj_io : baseAddr + idx.span ≤ outPtr ∨ outPtr + outMax ≤ baseAddr)
    (hdisj_so : rStkBase + 8 * lam + 16 ≤ outPtr ∨ outPtr + outMax ≤ rStkBase)
    {u : Fin (numNodes S sentinel)} {h : ℕ} (hR : RightInv S sentinel P u h)
    (hout_cap : (rightOut S sentinel P.length lam (lam + 1) u h).length ≤ outMax)
    {x : Data 960}
    (hxb : x.regs ListReg.base = baseAddr)
    (hxlam : x.regs ListReg.lam = lam)
    (hxop : x.regs ListReg.outPtr = outPtr)
    (hxol : x.regs ListReg.outLen = 0)
    (hxz : x.regs lrZero = 0) (hxo : x.regs lrOne = 1)
    (hxsink : x.regs lrSink = (sinkNode S sentinel).val)
    (hxtgt : x.regs lrTargetR = P.length + lam)
    (hxrsb : x.regs lrRStkBase = rStkBase)
    (hxlsb : x.regs lrLStkBase = rStkBase + 4 * lam + 8)
    (hxu : x.regs lrU = u.val) (hxh : x.regs lrH = h)
    (hrep : idx.Rep baseAddr x.mem) :
    let out := rightOut S sentinel P.length lam (lam + 1) u h
    ∃ y, ExecWithin w rightDfsCode x y
        (96 * rightWork S sentinel P.length lam (lam + 1) u h +
          64 * totalLeftWork S sentinel P.length lam (lam + 1) u h + 45) ∧
      (∀ a, (a < rStkBase ∨ rStkBase + 8 * lam + 16 ≤ a) →
        (a < outPtr ∨ outPtr + out.length ≤ a) → y.mem a = x.mem a) ∧
      OutBufRep outPtr out y.mem ∧
      y.regs ListReg.outLen = out.length ∧
      (∀ r : Fin 960, r ∈ ([ListReg.base, ListReg.patPtr, ListReg.patLen, ListReg.lam,
          ListReg.scratch, ListReg.outPtr] : List (Fin 960)) → y.regs r = x.regs r) := by
  set lStkBase := rStkBase + 4 * lam + 8
  have hrstk_arena : Fits w (rStkBase + 4 * lam + 8) := hstk_arena.of_le (by omega)
  have hlstk_arena : Fits w (lStkBase + 4 * lam + 8) := hstk_arena.of_le (by omega)
  have hdisj_ir : baseAddr + idx.span ≤ rStkBase ∨ rStkBase + 4 * lam + 8 ≤ baseAddr := by
    rcases hdisj_is with h1 | h1 <;> [left; right] <;> omega
  have hdisj_il : baseAddr + idx.span ≤ lStkBase ∨ lStkBase + 4 * lam + 8 ≤ baseAddr := by
    rcases hdisj_is with h1 | h1 <;> [left; right] <;> omega
  have hdisj_lo : lStkBase + 4 * lam + 8 ≤ outPtr ∨ outPtr + outMax ≤ lStkBase := by
    rcases hdisj_so with h1 | h1 <;> [left; right] <;> omega
  have hob0 : OutBufRep outPtr [] x.mem := fun i hi => by simp at hi
  by_cases hlt : h < P.length + lam
  · have hc0 : (Cond.lt lrH lrTargetR).Holds x := by simp [Cond.holds_lt, hxh, hxtgt, hlt]
    let x₀ := x.set lrRSp 0
    have hex0 : ExecWithin (B := .standard) w (ram[ lrRSp ← #0 ]) x x₀ 1 := by
      simpa [x₀, Data.set] using
        ExecWithin.const (B := .standard) (w := w) (d := lrRSp) (x := x) (fits_zero w)
    have hx0_ne : ∀ r : Fin 960, r ≠ lrRSp → x₀.regs r = x.regs r := fun r hr => by
      simp [x₀, Data.set_regs, Function.update_of_ne hr]
    obtain ⟨x₁, hex1, hx1out, hx1rep, hx1stk, hx1sp, hx1pres⟩ :=
      pushRightFrame_spec hw idx hidx_arena hrstk_arena hdisj_ir (stk := []) (by simp)
        ((hx0_ne _ (by decide)).trans hxb) ((hx0_ne _ (by decide)).trans hxo)
        ((hx0_ne _ (by decide)).trans hxrsb) (by simp [x₀, Data.set_regs])
        ((hx0_ne _ (by decide)).trans hxu) ((hx0_ne _ (by decide)).trans hxh)
        hrep (fun i hi => by simp at hi)
    -- Apply rightDfsLoop_spec to initial singleton stack [(u, h, 0)]
    have hrem0 : [(u, h, 0)].flatMap (rightFrameOut S sentinel P.length lam) =
        rightOut S sentinel P.length lam (lam + 1) u h := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rightFrameOut,
        List.drop_zero]
      rw [rightOut_succ_of_lt _ _ _ _ _ _ hlt]
      refine (List.flatMap_congr fun e he => ?_).symm
      obtain ⟨_, c, _, rfl⟩ := mem_rightEdgesFrom_iff.mp he
      have hlp := mkRightEdge_label_pos hno u c
      by_cases hs : (mkRightEdge S sentinel u c).dst = sinkNode S sentinel
      · simp [hs]
      · simp only [ite_eq_right hs]
        exact (rightOut_work_fuel_irrel (m := P.length) (lam := lam) hno lam (lam + 1)
          (mkRightEdge S sentinel u c).dst (h + (mkRightEdge S sentinel u c).label.length)
          (by have := hR.2.1; omega) (by have := hR.2.1; omega)).1
    have hrpot0 : ([(u, h, 0)].map (rightFrameRPot S sentinel P.length lam)).sum =
        rightWork S sentinel P.length lam (lam + 1) u h := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        rightFrameRPot, List.drop_zero]
      rw [rightWork_succ_of_lt _ _ _ _ _ _ hlt]
      congr 1; apply congrArg List.sum; refine (List.map_congr_left fun e he => ?_).symm
      obtain ⟨_, c, _, rfl⟩ := mem_rightEdgesFrom_iff.mp he
      have hlp := mkRightEdge_label_pos hno u c
      by_cases hs : (mkRightEdge S sentinel u c).dst = sinkNode S sentinel
      · simp [hs]
      · simp only [ite_eq_right hs]; congr 1
        exact (rightOut_work_fuel_irrel (m := P.length) (lam := lam) hno lam (lam + 1)
          (mkRightEdge S sentinel u c).dst (h + (mkRightEdge S sentinel u c).label.length)
          (by have := hR.2.1; omega) (by have := hR.2.1; omega)).2.1
    have hlpot0 : ([(u, h, 0)].map (rightFrameLPot S sentinel P.length lam)).sum =
        totalLeftWork S sentinel P.length lam (lam + 1) u h := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        rightFrameLPot, List.drop_zero]
      rw [totalLeftWork_succ_of_lt _ _ _ _ _ _ hlt]
      apply congrArg List.sum; refine (List.map_congr_left fun e he => ?_).symm
      obtain ⟨_, c, _, rfl⟩ := mem_rightEdgesFrom_iff.mp he
      have hlp := mkRightEdge_label_pos hno u c
      by_cases hs : (mkRightEdge S sentinel u c).dst = sinkNode S sentinel
      · simp [hs]
      · simp only [ite_eq_right hs]
        exact (rightOut_work_fuel_irrel (m := P.length) (lam := lam) hno lam (lam + 1)
          (mkRightEdge S sentinel u c).dst (h + (mkRightEdge S sentinel u c).label.length)
          (by have := hR.2.1; omega) (by have := hR.2.1; omega)).2.2
    obtain ⟨y, hexy, hyout, hyob, hyol, hypres⟩ :=
      rightDfsLoop_spec hw idx hSlen hidx_arena hstk_arena hout_arena hdisj_is hdisj_io hdisj_so
        (rightWork S sentinel P.length lam (lam + 1) u h) [(u, h, 0)] [] x₁ hrpot0.symm
        ⟨hR.2.1, hlt, trivial⟩
        (fun g hg => by
          simp only [List.mem_singleton] at hg; subst hg; exact ⟨hR, Nat.zero_le _⟩)
        (by rw [hrem0]; simpa using hout_cap)
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxb))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxlam))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxop))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxol))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxz))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxo))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxsink))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxtgt))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxrsb))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxlsb))
        (by simpa using hx1sp) hx1rep (fun i hi => by simp at hi) hx1stk
    refine ⟨y, (ExecWithin.branch_pos hc0 (hex0.seq (hex1.seq hexy))).mono
        (by rw [hlpot0]; omega),
      fun a ha1 ha2 => (hyout a ha1 (by rw [hrem0]; simpa using ha2)).trans
        (hx1out a (by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
                      rcases ha1 with h1 | h1 <;> [left; right] <;> omega)),
      by rw [← hrem0]; simpa using hyob, by rw [← hrem0]; simpa using hyol, fun r hr => ?_⟩
    have hne_r : r ≠ lrRSp ∧ r ∉ ([lrTmp, lrCurIdx, lrEndIdx, lrRSp] : List (Fin 960)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hypres r hr).trans ((hx1pres r hne_r.2).trans (hx0_ne r hne_r.1))
  · have hge : P.length + lam ≤ h := by omega
    have hc0 : ¬ (Cond.lt lrH lrTargetR).Holds x := by simp [Cond.holds_lt, hxh, hxtgt, hlt]
    have hout_eq : rightOut S sentinel P.length lam (lam + 1) u h =
        leftOut S sentinel lam (lam + 1) u ((nodeLabel S sentinel u).length - h) :=
      rightOut_of_ge _ _ _ _ _ _ hge
    have hrw_eq : rightWork S sentinel P.length lam (lam + 1) u h = 0 :=
      rightWork_of_ge _ _ _ _ _ _ hge
    have hlw_eq : totalLeftWork S sentinel P.length lam (lam + 1) u h =
        leftWork S sentinel lam (lam + 1) u ((nodeLabel S sentinel u).length - h) :=
      totalLeftWork_of_ge _ _ _ _ _ _ hge
    let x₀ := x.set lrV u.val
    have hex0 : ExecWithin (B := .standard) w (ram[ lrV ← lrU ]) x x₀ 1 := by
      simpa [x₀, hxu] using
        ExecWithin.copy (B := .standard) (w := w) (d := lrV) (s := lrU) (x := x)
    have hx0_ne : ∀ r : Fin 960, r ≠ lrV → x₀.regs r = x.regs r := fun r hr => by
      simp [x₀, Data.set_regs, Function.update_of_ne hr]
    obtain ⟨y, hex1, hyout, _, hyob, hyol, hypres⟩ :=
      runLeftFromRight_spec hw idx hSlen hidx_arena hlstk_arena hout_arena hdisj_il hdisj_io
        hdisj_lo hR (outBuf := []) (by rw [← hout_eq]; simpa using hout_cap)
        ((hx0_ne _ (by decide)).trans hxb) ((hx0_ne _ (by decide)).trans hxlam)
        ((hx0_ne _ (by decide)).trans hxop) ((hx0_ne _ (by decide)).trans hxol)
        ((hx0_ne _ (by decide)).trans hxz) ((hx0_ne _ (by decide)).trans hxo)
        ((hx0_ne _ (by decide)).trans hxsink) ((hx0_ne _ (by decide)).trans hxlsb)
        (by simp [x₀, Data.set_regs]) ((hx0_ne _ (by decide)).trans hxh) hrep hob0
    refine ⟨y, (ExecWithin.branch_neg hc0 (hex0.seq hex1)).mono
        (by rw [hrw_eq, hlw_eq]; omega),
      fun a ha1 ha2 => hyout a (by rcases ha1 with h1 | h1 <;> [left; right] <;> omega)
        (by rw [← hout_eq]; simpa using ha2),
      by rw [hout_eq]; simpa using hyob, by rw [hout_eq]; simpa using hyol, fun r hr => ?_⟩
    have hne_r : r ≠ lrV ∧ r ∉ ([ListReg.outLen, lrLSp, lrV, lrHp, lrCurIdx, lrEndIdx,
        lrDst, lrELen, lrEOcc, lrTmp, lrTmp2, lrTmp3] : List (Fin 960)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hypres r hne_r.2).trans (hx0_ne r hne_r.1)

end Papers.arxiv_2606_31030.Contextual
