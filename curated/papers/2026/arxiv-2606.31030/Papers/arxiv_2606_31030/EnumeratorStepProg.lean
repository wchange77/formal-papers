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

public import Papers.arxiv_2606_31030.EnumeratorEnterProg
import CslibFrontier.Tactic.WramOmega

/-!
# Worst-Case `O(log log λ)` Left-Stack Iterator Step (`stepLeftStkCode`, Section 4)

This module implements the tail-call-eliminated, zero-pop-cascade left-stack step
`stepLeftStkCode w` for Algorithm 2 (`arXiv:2606.31030`, Section 4, `main.tex:523-566`): when the
left enumerator stack `lStk` is non-empty, it peeks the top frame, advances it in `O(1)`
(increment cursor, replace in-place with the default left-parent, or pop upon reaching `stop`), and
yields the next occurrence in `≤ 1` weighted-ancestor query via `enterLeftCode w`.

## Main definitions

* `Papers.arxiv_2606_31030.Enumerator.stepLeftStkCode`: left-stack `O(1 + log log(λ + 2))` step.

## Main results

* `Papers.arxiv_2606_31030.Enumerator.stepLeftStkCode_spec`: worst-case delay, stack-isolation,
  and `List.Perm` transition specification for `stepLeftStkCode w`.
-/

public section

namespace Papers.arxiv_2606_31030.Enumerator

open Cslib.WordRAM
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.CDAWGGrammar
open Papers.arxiv_2606_31030.Contextual

/-! ## Section 1: Micro-programs for `stepLeftStkCode` -/

private def peekLeftFrameCode : Code .standard 1200 :=
  ram[
    erTmp ← erLSp - erOne;
    erTmp2 ← erTmp + erTmp;
    erTmp2 ← erTmp2 + erTmp2;
    erTmp2 ← erTmp2 + erTmp;
    erTmp4 ← erLStkBase + erTmp2;
    erV ← *erTmp4;
    erTmp ← erTmp4 + erOne; erHp ← *erTmp;
    erTmp ← erTmp + erOne; erCurIdx ← *erTmp;
    erTmp ← erTmp + erOne; erEndIdx ← *erTmp;
    erTmp ← erTmp + erOne; erStop ← *erTmp
  ]

private def loadLeftEdgeCode : Code .standard 1200 :=
  ram[
    erTmp3 ← #9; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erCurIdx; erDst ← *erTmp3;
    erTmp3 ← #10; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erCurIdx; erELen ← *erTmp3;
    erTmp3 ← #11; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erCurIdx; erEOcc ← *erTmp3
  ]

private def loadLeftDefParentCode : Code .standard 1200 :=
  ram[
    erTmp3 ← #8; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erV; erTmp ← *erTmp3;
    erTmp3 ← #9; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erTmp; erTmp2 ← *erTmp3;
    erTmp3 ← #10; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erTmp; erTmp3 ← *erTmp3
  ]

private def replaceLeftTopCode : Code .standard 1200 :=
  ram[
    erCurIdx ← #8; erCurIdx ← erScBase + erCurIdx; erCurIdx ← *erCurIdx;
    erCurIdx ← erCurIdx + erTmp2; erTmp ← *erCurIdx;
    erCurIdx ← erCurIdx + erOne; erEndIdx ← *erCurIdx;
    erCurIdx ← erTmp + erOne;
    erTmp3 ← erHp + erTmp3;
    *erTmp4 ← erTmp2;
    erTmp ← erTmp4 + erOne; *erTmp ← erTmp3;
    erTmp ← erTmp + erOne; *erTmp ← erCurIdx;
    erTmp ← erTmp + erOne; *erTmp ← erEndIdx
  ]

private def advLeftTopCode : Code .standard 1200 :=
  .seq (ram[ erTmp ← erCurIdx + erOne ]) <|
  .branch (.lt erTmp erEndIdx)
    (ram[ erTmp2 ← erTmp4 + erTwo; *erTmp2 ← erTmp ])
    (.seq loadLeftDefParentCode <|
     .branch (.eq erTmp2 erStop)
       (ram[ erLSp ← erLSp - erOne ])
       replaceLeftTopCode)

/-- Left-stack `O(1 + log log(λ + 2))` enumerator step (`lSp > 0`). -/
def stepLeftStkCode (w : ℕ) : Code .standard 1200 :=
  .seq peekLeftFrameCode <|
  .seq loadLeftEdgeCode <|
  .seq advLeftTopCode <|
  .branch (.eq erDst erSink)
    (ram[ EnumReg.outPos ← erEOcc + erHp; EnumReg.hasNext ← erOne ])
    (.seq (ram[ erV ← erDst; erHp ← erHp + erELen ]) (enterLeftCode w))

/-! ## Section 2: Specifications of left-stack helpers and `stepLeftStkCode_spec` -/

private theorem peekLeftFrameCode_spec {w : ℕ}
    {S : List ℕ} {sentinel lam statePtr : ℕ}
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    {f : EnumFrame (numNodes S sentinel)} {lRest : List (EnumFrame (numNodes S sentinel))}
    (hlen : lRest.length + 1 ≤ lam)
    {x : Data 1200}
    (hx1 : x.regs erOne = 1)
    (hxlsb : x.regs erLStkBase = statePtr + 16 + 5 * lam + 8)
    (hxlsp : x.regs erLSp = lRest.length + 1)
    (hstk : EnumStackRep (lCsrStart S sentinel) (statePtr + 16 + 5 * lam + 8)
      (f :: lRest) x.mem) :
    let lStkBase := statePtr + 16 + 5 * lam + 8
    ∃ y, ExecWithin (B := .standard) w peekLeftFrameCode x y 14 ∧
      y.mem = x.mem ∧
      y.regs erTmp4 = lStkBase + 5 * lRest.length ∧
      y.regs erV = f.1.val ∧ y.regs erHp = f.2.1 ∧
      y.regs erCurIdx = lCsrStart S sentinel f.1.val + f.2.2.1 ∧
      y.regs erEndIdx = lCsrStart S sentinel (f.1.val + 1) ∧
      y.regs erStop = f.2.2.2.1.val ∧
      (∀ r : Fin 1200, r ∉ ([erTmp, erTmp2, erTmp4, erV, erHp, erCurIdx, erEndIdx, erStop] :
          List (Fin 1200)) → y.regs r = x.regs r) := by
  set lStkBase := statePtr + 16 + 5 * lam + 8
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  have htop := enumStackRep_top hstk
  have hf_sub : Fits w (lRest.length + 1 - 1) := hst_arena.of_le (by omega)
  have hsub : lRest.length + 1 - 1 = lRest.length := by omega
  have hf_2 : Fits w (lRest.length + lRest.length) := hst_arena.of_le (by omega)
  have hf_4 : Fits w (lRest.length + lRest.length + (lRest.length + lRest.length)) :=
    hst_arena.of_le (by omega)
  have hf_5 : Fits w (lRest.length + lRest.length +
      (lRest.length + lRest.length) + lRest.length) :=
    hst_arena.of_le (by omega)
  have h5s : lStkBase + (lRest.length + lRest.length + (lRest.length + lRest.length) +
      lRest.length) = lStkBase + 5 * lRest.length := by omega
  have hf_a0 : Fits w (lStkBase + 5 * lRest.length) := hst_arena.of_le (by omega)
  have hf_a1 : Fits w (lStkBase + 5 * lRest.length + 1) := hst_arena.of_le (by omega)
  have hf_a2 : Fits w (lStkBase + 5 * lRest.length + 1 + 1) := hst_arena.of_le (by omega)
  have hf_a3 : Fits w (lStkBase + 5 * lRest.length + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hf_a4 : Fits w (lStkBase + 5 * lRest.length + 1 + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hm0 := htop.1
  have hm1 := htop.2.1
  have hm2 : x.mem (lStkBase + 5 * lRest.length + 1 + 1) =
      lCsrStart S sentinel f.1.val + f.2.2.1 := by
    have h2 : lStkBase + 5 * lRest.length + 1 + 1 = lStkBase + 5 * lRest.length + 2 := by omega
    rw [h2]; exact htop.2.2.1
  have hm3 : x.mem (lStkBase + 5 * lRest.length + 1 + 1 + 1) =
      lCsrStart S sentinel (f.1.val + 1) := by
    have h3 : lStkBase + 5 * lRest.length + 1 + 1 + 1 = lStkBase + 5 * lRest.length + 3 := by omega
    rw [h3]; exact htop.2.2.2.1
  have hm4 : x.mem (lStkBase + 5 * lRest.length + 1 + 1 + 1 + 1) = f.2.2.2.1.val := by
    have h4 : lStkBase + 5 * lRest.length + 1 + 1 + 1 + 1 =
        lStkBase + 5 * lRest.length + 4 := by omega
    rw [h4]; exact htop.2.2.2.2
  refine WP.exists_execWithin ?_
  unfold peekLeftFrameCode
  wram_exec [hxlsp, hx1, hf_sub, hsub, hf_2, hf_4, hf_5, hxlsb, h5s, hf_a0, hm0, hf_a1, hm1,
    hf_a2, hm2, hf_a3, hm3, hf_a4, hm4]
  refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
    Function.update_of_ne hr.2.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2.1,
    Function.update_of_ne hr.2.2.2.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2.2.2]

private theorem loadLeftEdgeCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel baseAddr k : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    {v : Fin (numNodes S sentinel)} (hklt : k < (leftEdgesFrom S sentinel v).length)
    {x : Data 1200}
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxcur : x.regs erCurIdx = lCsrStart S sentinel v.val + k)
    (hrep : idx.Rep baseAddr x.mem) :
    let e := (leftEdgesFrom S sentinel v)[k]'hklt
    ∃ y, ExecWithin (B := .standard) w loadLeftEdgeCode x y 15 ∧
      y.mem = x.mem ∧
      y.regs erDst = e.dst.val ∧ y.regs erELen = e.label.length ∧ y.regs erEOcc = e.occPos ∧
      (∀ r : Fin 1200, r ∉ ([erTmp3, erDst, erELen, erEOcc] : List (Fin 1200)) →
        y.regs r = x.regs r) := by
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hsucc := lCsrStart_succ S sentinel v
  have hle_e := lCsrStart_le_eLeft S sentinel (v.val + 1)
  have hlt_e : lCsrStart S sentinel v.val + k < eLeft S sentinel := by omega
  have hget := csrLeftEdges_getElem_csr S sentinel v hklt
  have hf9 : Fits w 9 := fits_small_enum hw (by omega)
  have hf10 : Fits w 10 := fits_small_enum hw (by omega)
  have hf11 : Fits w 11 := fits_small_enum hw (by omega)
  have hf_sc9 : Fits w (scBase + 9) := hidx_arena.of_le (by omega)
  have hf_sc10 : Fits w (scBase + 10) := hidx_arena.of_le (by omega)
  have hf_sc11 : Fits w (scBase + 11) := hidx_arena.of_le (by omega)
  have hf_d : Fits w (SCDAWGIndex.lEdgeDstBase S sentinel scBase +
      (lCsrStart S sentinel v.val + k)) := hidx_arena.of_le (by omega)
  have hf_l : Fits w (SCDAWGIndex.lEdgeLenBase S sentinel scBase +
      (lCsrStart S sentinel v.val + k)) := hidx_arena.of_le (by omega)
  have hf_o : Fits w (SCDAWGIndex.lEdgeOccBase S sentinel scBase +
      (lCsrStart S sentinel v.val + k)) := hidx_arena.of_le (by omega)
  have hhdr9 : x.mem (scBase + 9) = SCDAWGIndex.lEdgeDstBase S sentinel scBase :=
    hrep.scdawg_rep.hdr9
  have hhdr10 : x.mem (scBase + 10) = SCDAWGIndex.lEdgeLenBase S sentinel scBase :=
    hrep.scdawg_rep.hdr10
  have hhdr11 : x.mem (scBase + 11) = SCDAWGIndex.lEdgeOccBase S sentinel scBase :=
    hrep.scdawg_rep.hdr11
  have hmd : x.mem (SCDAWGIndex.lEdgeDstBase S sentinel scBase +
      (lCsrStart S sentinel v.val + k)) = ((leftEdgesFrom S sentinel v)[k]'hklt).dst.val := by
    rw [hrep.scdawg_rep.lEdgeDst_rep _ hlt_e, hget]
  have hml : x.mem (SCDAWGIndex.lEdgeLenBase S sentinel scBase +
      (lCsrStart S sentinel v.val + k)) = ((leftEdgesFrom S sentinel v)[k]'hklt).label.length := by
    rw [hrep.scdawg_rep.lEdgeLen_rep _ hlt_e, hget]
  have hmo : x.mem (SCDAWGIndex.lEdgeOccBase S sentinel scBase +
      (lCsrStart S sentinel v.val + k)) = ((leftEdgesFrom S sentinel v)[k]'hklt).occPos := by
    rw [hrep.scdawg_rep.lEdgeOcc_rep _ hlt_e, hget]
  refine WP.exists_execWithin ?_
  unfold loadLeftEdgeCode
  wram_exec [hf9, hxsc, hf_sc9, hhdr9, hxcur, hf_d, hmd, hf10, hf_sc10, hhdr10, hf_l, hml,
    hf11, hf_sc11, hhdr11, hf_o, hmo]
  refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2]

private theorem loadLeftDefParentCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel baseAddr : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    {v : Fin (numNodes S sentinel)} (hv_ns : v ≠ sinkNode S sentinel)
    {x : Data 1200}
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxv : x.regs erV = v.val) (hrep : idx.Rep baseAddr x.mem) :
    let D := csrLeftDefault S sentinel
    ∃ y, ExecWithin (B := .standard) w loadLeftDefParentCode x y 15 ∧
      y.mem = x.mem ∧
      y.regs erTmp2 = (D.edge v hv_ns).dst.val ∧
      y.regs erTmp3 = (D.edge v hv_ns).label.length ∧
      (∀ r : Fin 1200, r ∉ ([erTmp, erTmp2, erTmp3] : List (Fin 1200)) →
        y.regs r = x.regs r) := by
  let D := csrLeftDefault S sentinel
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hdeg := outDegLeft_ge_two hv_ns
  have hsucc := lCsrStart_succ S sentinel v
  have hle_e := lCsrStart_le_eLeft S sentinel (v.val + 1)
  have hlt_e : lCsrStart S sentinel v.val < eLeft S sentinel := by omega
  have hget := csrLeftEdges_getElem_csr S sentinel v (j := 0) (by omega)
  simp only [Nat.add_zero] at hget
  have hf8 : Fits w 8 := fits_small_enum hw (by omega)
  have hf9 : Fits w 9 := fits_small_enum hw (by omega)
  have hf10 : Fits w 10 := fits_small_enum hw (by omega)
  have hf_sc8 : Fits w (scBase + 8) := hidx_arena.of_le (by omega)
  have hf_sc9 : Fits w (scBase + 9) := hidx_arena.of_le (by omega)
  have hf_sc10 : Fits w (scBase + 10) := hidx_arena.of_le (by omega)
  have hf_ls : Fits w (SCDAWGIndex.lStartBase S sentinel scBase + v.val) :=
    hidx_arena.of_le (by have := v.isLt; omega)
  have hf_d : Fits w (SCDAWGIndex.lEdgeDstBase S sentinel scBase + lCsrStart S sentinel v.val) :=
    hidx_arena.of_le (by omega)
  have hf_l : Fits w (SCDAWGIndex.lEdgeLenBase S sentinel scBase + lCsrStart S sentinel v.val) :=
    hidx_arena.of_le (by omega)
  have hhdr8 : x.mem (scBase + 8) = SCDAWGIndex.lStartBase S sentinel scBase :=
    hrep.scdawg_rep.hdr8
  have hls : x.mem (SCDAWGIndex.lStartBase S sentinel scBase + v.val) =
      lCsrStart S sentinel v.val := hrep.scdawg_rep.lStart_rep v.val (by have := v.isLt; omega)
  have hhdr9 : x.mem (scBase + 9) = SCDAWGIndex.lEdgeDstBase S sentinel scBase :=
    hrep.scdawg_rep.hdr9
  have hhdr10 : x.mem (scBase + 10) = SCDAWGIndex.lEdgeLenBase S sentinel scBase :=
    hrep.scdawg_rep.hdr10
  have hmd : x.mem (SCDAWGIndex.lEdgeDstBase S sentinel scBase + lCsrStart S sentinel v.val) =
      (D.edge v hv_ns).dst.val := by
    rw [hrep.scdawg_rep.lEdgeDst_rep _ hlt_e, hget, csrLeftDefault_edge]
  have hml : x.mem (SCDAWGIndex.lEdgeLenBase S sentinel scBase + lCsrStart S sentinel v.val) =
      (D.edge v hv_ns).label.length := by
    rw [hrep.scdawg_rep.lEdgeLen_rep _ hlt_e, hget, csrLeftDefault_edge]
  refine WP.exists_execWithin ?_
  unfold loadLeftDefParentCode
  wram_exec [hf8, hxsc, hf_sc8, hhdr8, hxv, hf_ls, hls, hf9, hf_sc9, hhdr9, hf_d, hmd,
    hf10, hf_sc10, hhdr10, hf_l, hml]
  refine ⟨rfl, by wram_simp; rfl, by wram_simp; rfl, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2]

private theorem replaceLeftTopCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel lam baseAddr statePtr hy plen b : ℕ} {hno : sentinel ∉ S}
    {hpos : 0 < S.length} {hw_pos : 0 < w}
    (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    (hSlen : Fits w (lam + S.length + 2))
    {f : EnumFrame (numNodes S sentinel)} {lRest : List (EnumFrame (numNodes S sentinel))}
    {par : Fin (numNodes S sentinel)}
    (hpar_ns : par ≠ sinkNode S sentinel) (hlen : lRest.length + 1 ≤ lam)
    (hhyp : hy + plen < lam)
    {x : Data 1200}
    (hx1 : x.regs erOne = 1)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxt4 : x.regs erTmp4 = statePtr + 16 + 5 * lam + 8 + 5 * lRest.length)
    (hxhp : x.regs erHp = hy) (hxt2 : x.regs erTmp2 = par.val) (hxt3 : x.regs erTmp3 = plen)
    (hrep : idx.Rep baseAddr x.mem)
    (hstk : EnumStackRep (lCsrStart S sentinel) (statePtr + 16 + 5 * lam + 8)
      (f :: lRest) x.mem) :
    let lStkBase := statePtr + 16 + 5 * lam + 8
    ∃ y, ExecWithin (B := .standard) w replaceLeftTopCode x y 16 ∧
      (∀ a, a < lStkBase + 5 * lRest.length ∨ lStkBase + 5 * lRest.length + 4 ≤ a →
        y.mem a = x.mem a) ∧
      EnumStackRep (lCsrStart S sentinel) lStkBase ((par, hy + plen, 1, f.2.2.2.1, b) :: lRest)
        y.mem ∧
      (∀ r : Fin 1200, r ∉ ([erCurIdx, erEndIdx, erTmp, erTmp3] : List (Fin 1200)) →
        y.regs r = x.regs r) := by
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  set lStkBase := statePtr + 16 + 5 * lam + 8
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  have hdeg := outDegLeft_ge_two hpar_ns
  have hsucc := lCsrStart_succ S sentinel par
  have hle_e := lCsrStart_le_eLeft S sentinel (par.val + 1)
  have hf8 : Fits w 8 := fits_small_enum hw (by omega)
  have hf_sc8 : Fits w (scBase + 8) := hidx_arena.of_le (by omega)
  have hf_ls0 : Fits w (SCDAWGIndex.lStartBase S sentinel scBase + par.val) :=
    hidx_arena.of_le (by have := par.isLt; omega)
  have hf_ls1 : Fits w (SCDAWGIndex.lStartBase S sentinel scBase + par.val + 1) :=
    hidx_arena.of_le (by have := par.isLt; omega)
  have hf_cur1 : Fits w (lCsrStart S sentinel par.val + 1) := hidx_arena.of_le (by omega)
  have hf_hyp : Fits w (hy + plen) := hSlen.of_le (by omega)
  have hf_a1 : Fits w (lStkBase + 5 * lRest.length + 1) := hst_arena.of_le (by omega)
  have hf_a2 : Fits w (lStkBase + 5 * lRest.length + 1 + 1) := hst_arena.of_le (by omega)
  have hf_a3 : Fits w (lStkBase + 5 * lRest.length + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hhdr8 : x.mem (scBase + 8) = SCDAWGIndex.lStartBase S sentinel scBase :=
    hrep.scdawg_rep.hdr8
  have hls0 : x.mem (SCDAWGIndex.lStartBase S sentinel scBase + par.val) =
      lCsrStart S sentinel par.val :=
    hrep.scdawg_rep.lStart_rep par.val (by have := par.isLt; omega)
  have hls1 : x.mem (SCDAWGIndex.lStartBase S sentinel scBase + par.val + 1) =
      lCsrStart S sentinel (par.val + 1) := by
    have ha : SCDAWGIndex.lStartBase S sentinel scBase + par.val + 1 =
        SCDAWGIndex.lStartBase S sentinel scBase + (par.val + 1) := by omega
    rw [ha]; exact hrep.scdawg_rep.lStart_rep (par.val + 1) (by have := par.isLt; omega)
  have htop4 := (enumStackRep_top hstk).2.2.2.2
  have hrest := enumStackRep_pop hstk
  refine WP.exists_execWithin ?_
  unfold replaceLeftTopCode
  wram_exec [hf8, hxsc, hf_sc8, hhdr8, hxt2, hf_ls0, hls0, hx1, hf_ls1, hls1, hf_cur1,
    hxhp, hxt3, hf_hyp, hxt4, hf_a1, hf_a2, hf_a3]
  have hout : ∀ a, a < lStkBase + 5 * lRest.length ∨ lStkBase + 5 * lRest.length + 4 ≤ a →
      Function.update (Function.update (Function.update (Function.update x.mem
        (lStkBase + 5 * lRest.length) par.val)
        (lStkBase + 5 * lRest.length + 1) (hy + plen))
        (lStkBase + 5 * lRest.length + 1 + 1) (lCsrStart S sentinel par.val + 1))
        (lStkBase + 5 * lRest.length + 1 + 1 + 1) (lCsrStart S sentinel (par.val + 1)) a =
        x.mem a := fun a ha => by
    simp only [Function.update_of_ne (by omega : a ≠ lStkBase + 5 * lRest.length + 1 + 1 + 1),
      Function.update_of_ne (by omega : a ≠ lStkBase + 5 * lRest.length + 1 + 1),
      Function.update_of_ne (by omega : a ≠ lStkBase + 5 * lRest.length + 1),
      Function.update_of_ne (by omega : a ≠ lStkBase + 5 * lRest.length)]
  refine ⟨fun a ha => by simpa [Data.write, Data.set] using hout a ha,
    enumStackRep_push hrest
      (fun a _ ha2 => by simpa [Data.write, Data.set] using hout a (Or.inl ha2))
      (by simp only [Data.write, Data.set,
            Function.update_of_ne
              (by omega : lStkBase + 5 * lRest.length ≠ lStkBase + 5 * lRest.length + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : lStkBase + 5 * lRest.length ≠ lStkBase + 5 * lRest.length + 1 + 1),
            Function.update_of_ne
              (by omega : lStkBase + 5 * lRest.length ≠ lStkBase + 5 * lRest.length + 1),
            Function.update_self])
      (by simp only [Data.write, Data.set,
            Function.update_of_ne
              (by omega : lStkBase + 5 * lRest.length + 1 ≠
                lStkBase + 5 * lRest.length + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : lStkBase + 5 * lRest.length + 1 ≠
                lStkBase + 5 * lRest.length + 1 + 1),
            Function.update_self])
      (by have h2 : lStkBase + 5 * lRest.length + 2 =
              lStkBase + 5 * lRest.length + 1 + 1 := by omega
          simp only [Data.write, Data.set, h2,
            Function.update_of_ne
              (by omega : lStkBase + 5 * lRest.length + 1 + 1 ≠
                lStkBase + 5 * lRest.length + 1 + 1 + 1),
            Function.update_self])
      (by have h3 : lStkBase + 5 * lRest.length + 3 =
              lStkBase + 5 * lRest.length + 1 + 1 + 1 := by omega
          simp only [Data.write, Data.set, h3, Function.update_self])
      (by simpa [Data.write, Data.set] using
            (hout (lStkBase + 5 * lRest.length + 4) (Or.inr (by omega))).trans htop4),
    fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Data.write, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2]

/-- Worst-case `O(1 + log log(λ + 2))` specification of `stepLeftStkCode w`: advances a non-empty
left stack `f :: lRest` by one occurrence, writing only inside `[lStkBase, lStkBase + 5 * λ + 5)`,
preserving `enumKeepRegs` and `erRSp`, and maintaining `EnumStackRep`, `EnumStackOrdered`,
`LeftFrameValid`, and exact `List.Perm` output equivalence. -/
theorem stepLeftStkCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel lam baseAddr statePtr : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hSlen : Fits w (P.length + lam + S.length + 2))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    (hdisj_ist : baseAddr + idx.span ≤ statePtr ∨ statePtr + enumStateSize lam ≤ baseAddr)
    {f : EnumFrame (numNodes S sentinel)} {lRest : List (EnumFrame (numNodes S sentinel))}
    (hlOrd : EnumStackOrdered 0 lam (f :: lRest))
    (hlVal : ∀ g ∈ f :: lRest, LeftFrameValid hno P lam g)
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr)
    (hx1 : x.regs erOne = 1) (hx2 : x.regs erTwo = 2) (hx3 : x.regs erThree = 3)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxsink : x.regs erSink = (sinkNode S sentinel).val)
    (hxlam : x.regs erLam = lam)
    (hxlsb : x.regs erLStkBase = statePtr + 16 + 5 * lam + 8)
    (hxlsp : x.regs erLSp = lRest.length + 1)
    (hrep : idx.Rep baseAddr x.mem)
    (hstk : EnumStackRep (lCsrStart S sentinel) (statePtr + 16 + 5 * lam + 8)
      (f :: lRest) x.mem) :
    let lStkBase := statePtr + 16 + 5 * lam + 8
    ∃ (y : Data 1200) (lStk' : List (EnumFrame (numNodes S sentinel))),
      ExecWithin w (stepLeftStkCode w) x y
        (13000280 + 160 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)) ∧
      (∀ a, a < lStkBase ∨ lStkBase + 5 * lam + 5 ≤ a → y.mem a = x.mem a) ∧
      y.regs EnumReg.hasNext = 1 ∧
      y.regs erLSp = lStk'.length ∧
      y.regs erRSp = x.regs erRSp ∧
      (∀ r ∈ enumKeepRegs, y.regs r = x.regs r) ∧
      EnumStackRep (lCsrStart S sentinel) lStkBase lStk' y.mem ∧
      EnumStackOrdered 0 lam lStk' ∧
      (∀ g ∈ lStk', LeftFrameValid hno P lam g) ∧
      ((f :: lRest).flatMap (lEnumFrameOut hno lam)).Perm
        (y.regs EnumReg.outPos :: lStk'.flatMap (lEnumFrameOut hno lam)) := by
  obtain ⟨v, hy, k, stop, b⟩ := f
  set D := csrLeftDefault S sentinel
  set T := leftEnumTree hno D
  set lStkBase := statePtr + 16 + 5 * lam + 8
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  have hlen : lRest.length + 1 ≤ lam := by have := hlOrd.length_le; simpa using this
  have hfv : LeftFrameValid hno P lam (v, hy, k, stop, b) := hlVal _ (by simp)
  have hrest_val : ∀ g ∈ lRest, LeftFrameValid hno P lam g :=
    fun g hg => hlVal g (List.mem_cons_of_mem _ hg)
  obtain ⟨⟨W, hLv⟩, hanc, hne, hk1, hklt, hmid⟩ := hfv
  have hb_lt : b < lam := hlOrd.2.1
  have hb_le : b ≤ hy := hlOrd.2.2.1
  have hrest_ord : EnumStackOrdered 0 b lRest := hlOrd.2.2.2
  have hhy_lt : hy < lam := by
    have := (hmid v (T.isAncestor_refl v) hanc hne.symm).2
    simpa [Nat.sub_self, Nat.add_zero] using this
  -- 1. Peek frame and load current edge
  obtain ⟨x₁, hex1, hx1m, hx1t4, hx1v, hx1hp, hx1cur, hx1end, hx1stop, hx1pres⟩ :=
    peekLeftFrameCode_spec hst_arena hlen hx1 hxlsb hxlsp hstk
  dsimp only at hx1v hx1hp hx1cur hx1end hx1stop
  obtain ⟨x₂, hex2, hx2m, hx2dst, hx2len, hx2occ, hx2pres⟩ :=
    loadLeftEdgeCode_spec hw idx hidx_arena hklt
      ((hx1pres _ (by decide)).trans hxsc) hx1cur (by rw [hx1m]; exact hrep)
  have hx2m' : x₂.mem = x.mem := hx2m.trans hx1m
  have hx2_get : ∀ r : Fin 1200,
      r ∉ ([erTmp, erTmp2, erTmp3, erTmp4, erV, erHp, erCurIdx, erEndIdx, erStop,
        erDst, erELen, erEOcc] : List (Fin 1200)) → x₂.regs r = x.regs r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (hx2pres r (by simp [hr.2.2.1, hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.2.2.2.2])).trans (hx1pres r (by simp [hr.1, hr.2.1, hr.2.2.2.1,
      hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.2.1]))
  set e := (leftEdgesFrom S sentinel v)[k]'hklt
  obtain ⟨_, c, hc, he_mk⟩ := mem_leftEdgesFrom_iff.mp (List.getElem_mem hklt)
  have he_lpos : 0 < e.label.length := (leftEdge_label_bounds hno (List.getElem_mem hklt)).2.1
  -- 2. Advance top frame in O(1)
  have hsucc_v := lCsrStart_succ S sentinel v
  have hle_e := lCsrStart_le_eLeft S sentinel (v.val + 1)
  have hf_cur1 : Fits w (lCsrStart S sentinel v.val + k + 1) := hidx_arena.of_le (by
    have hif := idxFields_le_enum idx baseAddr
    have hscf := scFields_le_enum idx.scdawg (EnumeratorIndex.scdawgBase S sentinel baseAddr)
    omega)
  have hstep_adv : ∃ (x₃ : Data 1200) (lStk' : List (EnumFrame (numNodes S sentinel))),
      ExecWithin w advLeftTopCode x₂ x₃ 38 ∧
      (∀ a, a < lStkBase + 5 * lRest.length ∨ lStkBase + 5 * lRest.length + 4 ≤ a →
        x₃.mem a = x.mem a) ∧
      x₃.regs erLSp = lStk'.length ∧
      EnumStackRep (lCsrStart S sentinel) lStkBase lStk' x₃.mem ∧
      EnumStackOrdered 0 lam lStk' ∧
      EnumStackOrdered 0 (hy + e.label.length) lStk' ∧
      (∀ g ∈ lStk', LeftFrameValid hno P lam g) ∧
      ((v, hy, k, stop, b) :: lRest).flatMap (lEnumFrameOut hno lam) =
        lEdgeOut S sentinel lam hy e ++ lStk'.flatMap (lEnumFrameOut hno lam) ∧
      (∀ r : Fin 1200, r ∉ ([erTmp, erTmp2, erTmp3, erCurIdx, erEndIdx, erLSp] :
          List (Fin 1200)) → x₃.regs r = x₂.regs r) := by
    have hx2cur : x₂.regs erCurIdx = lCsrStart S sentinel v.val + k :=
      (hx2pres _ (by decide)).trans hx1cur
    have hx2end : x₂.regs erEndIdx = lCsrStart S sentinel (v.val + 1) :=
      (hx2pres _ (by decide)).trans hx1end
    have hx21 : x₂.regs erOne = 1 := (hx2_get _ (by decide)).trans hx1
    have hinc : ∃ x₂a, ExecWithin (B := .standard) w (ram[ erTmp ← erCurIdx + erOne ]) x₂ x₂a 1 ∧
        x₂a.mem = x₂.mem ∧ x₂a.regs erTmp = lCsrStart S sentinel v.val + k + 1 ∧
        (∀ r : Fin 1200, r ≠ erTmp → x₂a.regs r = x₂.regs r) := by
      refine WP.exists_execWithin ?_
      wram_exec [hx2cur, hx21, hf_cur1]
      exact ⟨rfl, by wram_simp, fun r hr => by simp [Data.set_regs, Function.update_of_ne hr]⟩
    obtain ⟨x₂a, hex_a, hx2am, hx2at, hx2a_ne⟩ := hinc
    have hstep_eq := lEnumFrameOut_step (lam := lam) (hy := hy) (b := b) hno hLv.1 hanc hne hklt
    by_cases hnext : k + 1 < (leftEdgesFrom S sentinel v).length
    · have hc_n : (Cond.lt erTmp erEndIdx).Holds x₂a := by
        rw [Cond.holds_lt, hx2at, hx2a_ne _ (by decide), hx2end, hsucc_v]; omega
      have hx2at4 : x₂a.regs erTmp4 = lStkBase + 5 * lRest.length :=
        (hx2a_ne _ (by decide)).trans ((hx2pres _ (by decide)).trans hx1t4)
      have hx2a2 : x₂a.regs erTwo = 2 :=
        (hx2a_ne _ (by decide)).trans ((hx2_get _ (by decide)).trans hx2)
      have hf_a2 : Fits w (lStkBase + 5 * lRest.length + 2) := hst_arena.of_le (by omega)
      have hupd : ∃ x₃, ExecWithin (B := .standard) w
            (ram[ erTmp2 ← erTmp4 + erTwo; *erTmp2 ← erTmp ]) x₂a x₃ 2 ∧
          x₃.mem = Function.update x.mem (lStkBase + 5 * lRest.length + 2)
            (lCsrStart S sentinel v.val + (k + 1)) ∧
          (∀ r : Fin 1200, r ≠ erTmp2 → x₃.regs r = x₂a.regs r) := by
        refine WP.exists_execWithin ?_
        wram_exec [hx2at4, hx2a2, hf_a2, hx2at]
        exact ⟨by rw [← hx2m', ← hx2am]; simp [Data.write, Data.set, Nat.add_assoc],
          fun r hr => by simp [Data.set_regs, Data.write, Function.update_of_ne hr]⟩
      obtain ⟨x₃, hex_u, hx3m, hx3pres⟩ := hupd
      have htop := enumStackRep_top hstk
      have hstk' : EnumStackRep (lCsrStart S sentinel) lStkBase
          ((v, hy, k + 1, stop, b) :: lRest) x₃.mem :=
        enumStackRep_push (enumStackRep_pop hstk)
          (fun a _ ha2 => by rw [hx3m, Function.update_of_ne (by omega)])
          (by rw [hx3m, Function.update_of_ne (by omega)]; exact htop.1)
          (by rw [hx3m, Function.update_of_ne (by omega)]; exact htop.2.1)
          (by rw [hx3m, Function.update_self])
          (by rw [hx3m, Function.update_of_ne (by omega)]; exact htop.2.2.2.1)
          (by rw [hx3m, Function.update_of_ne (by omega)]; exact htop.2.2.2.2)
      refine ⟨x₃, (v, hy, k + 1, stop, b) :: lRest,
        (hex_a.seq (ExecWithin.branch_pos hc_n hex_u)).mono (by omega),
        fun a ha => by rw [hx3m, Function.update_of_ne (by rcases ha with h | h <;> omega)],
        by
          have hlsp' := (hx3pres erLSp (by decide)).trans
            ((hx2a_ne erLSp (by decide)).trans ((hx2_get erLSp (by decide)).trans hxlsp))
          simpa using hlsp',
        hstk', hlOrd, ⟨Nat.zero_le _, by dsimp only; omega, hb_le, hrest_ord⟩,
        fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hm
          · exact ⟨⟨W, hLv⟩, hanc, hne, by omega, hnext, hmid⟩
          · exact hrest_val g hm,
        by
          dsimp only [e]
          simp only [List.flatMap_cons, hstep_eq, ite_eq_left hnext, List.append_assoc],
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          exact (hx3pres r hr.2.1).trans (hx2a_ne r hr.1)⟩
    · have hc_n : ¬ (Cond.lt erTmp erEndIdx).Holds x₂a := by
        rw [Cond.holds_lt, hx2at, hx2a_ne _ (by decide), hx2end, hsucc_v]; omega
      obtain ⟨x₂b, hex_dp, hx2bm, hx2bt2, hx2bt3, hx2bpres⟩ :=
        loadLeftDefParentCode_spec hw idx hidx_arena hLv.1
          ((hx2a_ne _ (by decide)).trans ((hx2_get _ (by decide)).trans hxsc))
          ((hx2a_ne _ (by decide)).trans ((hx2pres _ (by decide)).trans hx1v))
          (by rw [hx2am, hx2m']; exact hrep)
      have hx2b_stop : x₂b.regs erStop = stop.val :=
        (hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans
          ((hx2pres _ (by decide)).trans hx1stop))
      have hpar_eq : T.parent v = (D.edge v hLv.1).dst := leftEnumTree_parent_nonSink hno D hLv.1
      by_cases hps : T.parent v = stop
      · have hc_p : (Cond.eq erTmp2 erStop).Holds x₂b := by
          rw [Cond.holds_eq, hx2bt2, hx2b_stop, ← hpar_eq]; exact congrArg Fin.val hps
        have hlsp2b : x₂b.regs erLSp = lRest.length + 1 :=
          (hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans
            ((hx2_get _ (by decide)).trans hxlsp))
        have h12b : x₂b.regs erOne = 1 :=
          (hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans hx21)
        have hf_pop : Fits w (lRest.length + 1 - 1) := hst_arena.of_le (by omega)
        have hsub_pop : lRest.length + 1 - 1 = lRest.length := by omega
        have hpop : ∃ x₃, ExecWithin (B := .standard) w (ram[ erLSp ← erLSp - erOne ]) x₂b x₃ 1 ∧
            x₃.mem = x₂b.mem ∧ x₃.regs erLSp = lRest.length ∧
            (∀ r : Fin 1200, r ≠ erLSp → x₃.regs r = x₂b.regs r) := by
          refine WP.exists_execWithin ?_
          wram_exec [hlsp2b, h12b, hf_pop, hsub_pop]
          exact ⟨rfl, by wram_simp, fun r hr => by simp [Data.set_regs, Function.update_of_ne hr]⟩
        obtain ⟨x₃, hex_pop, hx3m2b, hx3lsp, hx3pres⟩ := hpop
        have hx3m : x₃.mem = x.mem := hx3m2b.trans (hx2bm.trans (hx2am.trans hx2m'))
        refine ⟨x₃, lRest,
          (hex_a.seq (ExecWithin.branch_neg hc_n
            (hex_dp.seq (ExecWithin.branch_pos hc_p hex_pop)))).mono (by omega),
          fun a _ => congrFun hx3m a, hx3lsp,
          by rw [hx3m]; exact enumStackRep_pop hstk,
          hrest_ord.mono (le_of_lt hb_lt), hrest_ord.mono (by omega), hrest_val,
          by
            dsimp only [T, D, e] at hps ⊢
            simp only [List.flatMap_cons, hstep_eq, ite_eq_right hnext, ite_eq_left hps,
              List.append_nil],
          fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            exact (hx3pres r hr.2.2.2.2.2).trans
              ((hx2bpres r (by simp [hr.1, hr.2.1, hr.2.2.1])).trans (hx2a_ne r hr.1))⟩
      · have hc_p : ¬ (Cond.eq erTmp2 erStop).Holds x₂b := by
          rw [Cond.holds_eq, hx2bt2, hx2b_stop, ← hpar_eq]; intro h; exact hps (Fin.ext h)
        have hpar_anc : T.IsAncestor stop (T.parent v) := T.isAncestor_parent_of_strict hanc hne
        have hpm := hmid (T.parent v) (T.isAncestor_parent v) hpar_anc hps
        have hpar_ns : (D.edge v hLv.1).dst ≠ sinkNode S sentinel := by rw [← hpar_eq]; exact hpm.1
        have hwt_v := lWeight_nonSink hno D hLv.1
        have hhyp : hy + (D.edge v hLv.1).label.length < lam := by
          have h2 := hpm.2
          dsimp only [T, D] at hpar_eq hwt_v ⊢
          rw [hpar_eq, hwt_v] at h2; omega
        obtain ⟨x₃, hex_rep, hx3out, hx3stk, hx3pres⟩ :=
          replaceLeftTopCode_spec hw idx hidx_arena hst_arena (hSlen.of_le (by omega))
            (b := b) hpar_ns hlen hhyp
            ((hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans hx21))
            ((hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans
              ((hx2_get _ (by decide)).trans hxsc)))
            ((hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans
              ((hx2pres _ (by decide)).trans hx1t4)))
            ((hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans
              ((hx2pres _ (by decide)).trans hx1hp)))
            hx2bt2 hx2bt3 (by rw [hx2bm, hx2am, hx2m']; exact hrep)
            (by rw [hx2bm, hx2am, hx2m']; exact hstk)
        have hLpar : LeftInv S sentinel P (D.edge v hLv.1).dst
            (hy + (D.edge v hLv.1).label.length) W := by
          have h1 := leftInv_along_tree hno hLv (hpar_eq ▸ T.isAncestor_parent v) hpar_ns
          have har : hy + (lWeight D v - lWeight D (D.edge v hLv.1).dst) =
              hy + (D.edge v hLv.1).label.length := by rw [hwt_v]; omega
          rwa [har] at h1
        have hdeg_par := outDegLeft_ge_two hpar_ns
        have hfv_par : LeftFrameValid hno P lam
            ((D.edge v hLv.1).dst, hy + (D.edge v hLv.1).label.length, 1, stop, b) := by
          refine ⟨⟨W, hLpar⟩, hpar_eq ▸ hpar_anc, fun heq => hps (hpar_eq.trans heq.symm),
            le_rfl, by omega, fun z hzp hsz hzne => ?_⟩
          have hz_v : T.IsAncestor z v :=
            T.isAncestor_trans (hpar_eq ▸ hzp) (T.isAncestor_parent v)
          have hzm := hmid z hz_v hsz hzne
          have hle_z := (lWeight_weaklyIncreasing hno D).ancestor_le hzp
          refine ⟨hzm.1, ?_⟩
          have h2 := hzm.2
          dsimp only [D] at hwt_v hle_z h2 ⊢
          rw [hwt_v] at h2; omega
        refine ⟨x₃, ((D.edge v hLv.1).dst, hy + (D.edge v hLv.1).label.length, 1, stop, b) :: lRest,
          (hex_a.seq (ExecWithin.branch_neg hc_n
            (hex_dp.seq (ExecWithin.branch_neg hc_p hex_rep)))).mono (by omega),
          fun a ha => (hx3out a ha).trans (congrFun (hx2bm.trans (hx2am.trans hx2m')) a),
          by
            have hlsp' := (hx3pres erLSp (by decide)).trans ((hx2bpres erLSp (by decide)).trans
              ((hx2a_ne erLSp (by decide)).trans ((hx2_get erLSp (by decide)).trans hxlsp)))
            simpa using hlsp',
          hx3stk, ⟨Nat.zero_le _, hb_lt, by dsimp only; omega, hrest_ord⟩,
          ⟨Nat.zero_le _, by dsimp only; omega, by dsimp only; omega, hrest_ord⟩,
          fun g hg => by
            rcases List.mem_cons.mp hg with rfl | hm
            · exact hfv_par
            · exact hrest_val g hm,
          by
            dsimp only [T, D, e] at hps hpar_eq ⊢
            rw [List.flatMap_cons, List.flatMap_cons, hstep_eq, ite_eq_right hnext,
              ite_eq_right hps, hpar_eq, List.append_assoc],
          fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            exact (hx3pres r (by simp [hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1])).trans
              ((hx2bpres r (by simp [hr.1, hr.2.1, hr.2.2.1])).trans (hx2a_ne r hr.1))⟩
  obtain ⟨x₃, lStk', hex3, hx3out, hx3lsp, hx3stk, hx3ord_lam, hx3ord_nxt, hx3val, hrem_eq,
    hx3pres⟩ := hstep_adv
  have hx3_get : ∀ r : Fin 1200, r ∈ erRSp :: enumKeepRegs → x₃.regs r = x.regs r := by
    intro r hr
    simp only [List.mem_cons, mem_enumKeepRegs_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> exact (hx3pres _ (by decide)).trans (hx2_get _ (by decide))
  have hx3dst : x₃.regs erDst = e.dst.val := (hx3pres _ (by decide)).trans hx2dst
  have hx3len : x₃.regs erELen = e.label.length := (hx3pres _ (by decide)).trans hx2len
  have hx3occ : x₃.regs erEOcc = e.occPos := (hx3pres _ (by decide)).trans hx2occ
  have hx3hp : x₃.regs erHp = hy :=
    (hx3pres _ (by decide)).trans ((hx2pres _ (by decide)).trans hx1hp)
  have hx3sink : x₃.regs erSink = (sinkNode S sentinel).val :=
    (hx3_get erSink (by simp [mem_enumKeepRegs_iff])).trans hxsink
  have hx31 : x₃.regs erOne = 1 := (hx3_get erOne (by simp [mem_enumKeepRegs_iff])).trans hx1
  -- 3. Emit sink leaf or enter child subtree via enterLeftCode w
  by_cases hds : e.dst = sinkNode S sentinel
  · have hc_s : (Cond.eq erDst erSink).Holds x₃ := by
      rw [Cond.holds_eq, hx3dst, hx3sink]; exact congrArg Fin.val hds
    have hocc_le : e.occPos + hy ≤ S.length := by
      have hst := leftEdge_step hno hLv hc
      have hmem : e.occPos ∈ occursPos S (nodeLabel S sentinel v) := by
        change ((leftEdgesFrom S sentinel v)[k]'hklt).occPos ∈ _
        rw [he_mk]; exact (hst.1 (by rw [← he_mk]; exact hds)).1
      have := (hLv.occursAt hmem).1.1; omega
    have hf_out : Fits w (e.occPos + hy) := hSlen.of_le (by omega)
    have hem : ∃ y, ExecWithin (B := .standard) w
          (ram[ EnumReg.outPos ← erEOcc + erHp; EnumReg.hasNext ← erOne ]) x₃ y 2 ∧
        y.mem = x₃.mem ∧ y.regs EnumReg.outPos = e.occPos + hy ∧ y.regs EnumReg.hasNext = 1 ∧
        (∀ r : Fin 1200, r ≠ EnumReg.outPos → r ≠ EnumReg.hasNext → y.regs r = x₃.regs r) := by
      refine WP.exists_execWithin ?_
      wram_exec [hx3occ, hx3hp, hf_out, hx31]
      exact ⟨rfl, by wram_simp, by wram_simp, fun r h1 h2 => by
        simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]⟩
    obtain ⟨y, hex4, hym, hyout, hyhas, hypres⟩ := hem
    refine ⟨y, lStk', (hex1.seq (hex2.seq (hex3.seq (ExecWithin.branch_pos hc_s hex4)))).mono
        (by omega),
      fun a ha => (congrFun hym a).trans
        (hx3out a (by rcases ha with h | h <;> [left; right] <;> omega)),
      hyhas, (hypres _ (by decide) (by decide)).trans hx3lsp,
      (hypres _ (by decide) (by decide)).trans (hx3_get erRSp (by simp)),
      fun r hr => (hypres r (by
        simp only [mem_enumKeepRegs_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> decide) (by
        simp only [mem_enumKeepRegs_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> decide)).trans (hx3_get r (by simp [hr])),
      by rw [hym]; exact hx3stk, hx3ord_lam, hx3val, ?_⟩
    rw [hrem_eq, lEdgeOut_of_sink hds, hyout]; exact List.Perm.refl _
  · have hc_s : ¬ (Cond.eq erDst erSink).Holds x₃ := by
      rw [Cond.holds_eq, hx3dst, hx3sink]; intro h; exact hds (Fin.ext h)
    have hLdst : LeftInv S sentinel P e.dst (hy + e.label.length) W := by
      have hst := leftEdge_step hno hLv hc
      change LeftInv S sentinel P ((leftEdgesFrom S sentinel v)[k]'hklt).dst
        (hy + ((leftEdgesFrom S sentinel v)[k]'hklt).label.length) W
      rw [he_mk]; exact (hst.2 (by rw [← he_mk]; exact hds)).1
    have helen_le : e.label.length ≤ S.length + 1 := by
      have hlb := (leftEdge_label_bounds hno (List.getElem_mem hklt)).2.2.2 hds
      change ((leftEdgesFrom S sentinel v)[k]'hklt).label.length ≤ S.length + 1; omega
    have hf_hn : Fits w (hy + e.label.length) := hSlen.of_le (by omega)
    have hprep : ∃ x₄, ExecWithin (B := .standard) w
          (ram[ erV ← erDst; erHp ← erHp + erELen ]) x₃ x₄ 2 ∧
        x₄.mem = x₃.mem ∧ x₄.regs erV = e.dst.val ∧ x₄.regs erHp = hy + e.label.length ∧
        (∀ r : Fin 1200, r ≠ erV → r ≠ erHp → x₄.regs r = x₃.regs r) := by
      refine WP.exists_execWithin ?_
      wram_exec [hx3dst, hx3hp, hx3len, hf_hn]
      exact ⟨rfl, by wram_simp, by wram_simp, fun r h1 h2 => by
        simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]⟩
    obtain ⟨x₄, hex4, hx4m, hx4v, hx4hp, hx4pres⟩ := hprep
    have hx4rep : idx.Rep baseAddr x₄.mem := hrep.congr fun a ha1 ha2 =>
      (congrFun hx4m a).trans (hx3out a (by
        rcases hdisj_ist with h1 | h1 <;> [left; right] <;> omega))
    obtain ⟨y, lStk'', hex5, hy5out, hyhas, hylsp, hyrsp, hykeep, hystk, hyord, hyval, hperm5⟩ :=
      enterLeftCode_spec hw idx hSlen hidx_arena hst_arena hLdst hx3ord_nxt hx3ord_lam hx3val
        ((hx4pres _ (by decide) (by decide)).trans
          ((hx3_get _ (by simp [mem_enumKeepRegs_iff])).trans hxb))
        ((hx4pres _ (by decide) (by decide)).trans hx31)
        ((hx4pres _ (by decide) (by decide)).trans
          ((hx3_get _ (by simp [mem_enumKeepRegs_iff])).trans hx2))
        ((hx4pres _ (by decide) (by decide)).trans
          ((hx3_get _ (by simp [mem_enumKeepRegs_iff])).trans hx3))
        ((hx4pres _ (by decide) (by decide)).trans
          ((hx3_get _ (by simp [mem_enumKeepRegs_iff])).trans hxsc))
        ((hx4pres _ (by decide) (by decide)).trans hx3sink)
        ((hx4pres _ (by decide) (by decide)).trans
          ((hx3_get _ (by simp [mem_enumKeepRegs_iff])).trans hxlam))
        ((hx4pres _ (by decide) (by decide)).trans
          ((hx3_get _ (by simp [mem_enumKeepRegs_iff])).trans hxlsb))
        ((hx4pres _ (by decide) (by decide)).trans hx3lsp)
        hx4v hx4hp hx4rep (by rw [hx4m]; exact hx3stk)
    have hl'_le : lStk'.length ≤ lam := by have := hx3ord_lam.length_le; omega
    have hperm : ((v, hy, k, stop, b) :: lRest).flatMap (lEnumFrameOut hno lam) |>.Perm
        (y.regs EnumReg.outPos :: lStk''.flatMap (lEnumFrameOut hno lam)) := by
      rw [hrem_eq, lEdgeOut_of_nonSink hds]; exact hperm5
    refine ⟨y, lStk'', (hex1.seq (hex2.seq (hex3.seq (ExecWithin.branch_neg hc_s
        (hex4.seq hex5))))).mono (by omega),
      fun a ha => (hy5out a (by rcases ha with h | h <;> [left; right] <;> omega)).trans
        ((congrFun hx4m a).trans
          (hx3out a (by rcases ha with h | h <;> [left; right] <;> omega))),
      hyhas, hylsp,
      hyrsp.trans ((hx4pres _ (by decide) (by decide)).trans (hx3_get erRSp (by simp))),
      fun r hr => (hykeep r hr).trans ((hx4pres r (by
        simp only [mem_enumKeepRegs_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> decide) (by
        simp only [mem_enumKeepRegs_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> decide)).trans (hx3_get r (by simp [hr]))),
      hystk, hyord, hyval, hperm⟩

end Papers.arxiv_2606_31030.Enumerator
