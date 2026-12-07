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

public import Papers.arxiv_2606_31030.EnumeratorStepProg
import CslibFrontier.Tactic.WramOmega

/-!
# Worst-Case `O(log log λ)` Right-Stack Step & Complete Enumerator Iterator (Section 4)

This module completes the Word-RAM implementation of Algorithm 2's enumerator iterator
(`arXiv:2606.31030`, Section 4, Theorem 2, `main.tex:523-566`):

* `stepRightStkCode w`: advances the top right-enumerator frame in `O(1)` when `lStk = []`
  (increment cursor, replace in-place with the default right-parent, or pop upon reaching `stop`),
  and yields the next occurrence in `≤ 2` weighted-ancestor queries via `enterRightCode w`.
* `enumNextCode w`: dispatches on the 4-mode persistent state (`done`, `unique`, `pending`,
  `active`) stored in `[statePtr, statePtr + 10 * λ + 32)`, achieving
  `≤ 26000600 + 320 * (Nat.log 2 (Nat.log 2 (λ + 2) + 2) + 1)` worst-case delay per occurrence.

## Main definitions

* `Papers.arxiv_2606_31030.Enumerator.stepRightStkCode`: right-stack `O(1 + log log(λ + 2))` step.
* `Papers.arxiv_2606_31030.Enumerator.enumNextCode`: complete worst-case-delay iterator program.

## Main results

* `Papers.arxiv_2606_31030.Enumerator.stepRightStkCode_spec`: right-stack step specification.
* `Papers.arxiv_2606_31030.Enumerator.enumNextCode_spec`: complete `enumNextCode w` specification.
-/

public section

namespace Papers.arxiv_2606_31030.Enumerator

open Cslib.WordRAM
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.CDAWGGrammar
open Papers.arxiv_2606_31030.Contextual

/-! ## Section 1: Right-stack step and `enumNextCode` programs -/

private def peekRightFrameCode : Code .standard 1200 :=
  ram[
    erTmp ← erRSp - erOne;
    erTmp2 ← erTmp + erTmp;
    erTmp2 ← erTmp2 + erTmp2;
    erTmp2 ← erTmp2 + erTmp;
    erTmp4 ← erRStkBase + erTmp2;
    erU ← *erTmp4;
    erTmp ← erTmp4 + erOne; erH ← *erTmp;
    erTmp ← erTmp + erOne; erCurIdx ← *erTmp;
    erTmp ← erTmp + erOne; erEndIdx ← *erTmp;
    erTmp ← erTmp + erOne; erStop ← *erTmp
  ]

private def loadRightEdgeCode : Code .standard 1200 :=
  ram[
    erTmp3 ← #5; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erCurIdx; erDst ← *erTmp3;
    erTmp3 ← #6; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erCurIdx; erELen ← *erTmp3;
    erTmp3 ← #7; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erCurIdx; erEOcc ← *erTmp3
  ]

private def loadRightDefParentCode : Code .standard 1200 :=
  ram[
    erTmp3 ← #4; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erU; erTmp ← *erTmp3;
    erTmp3 ← #5; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erTmp; erTmp2 ← *erTmp3;
    erTmp3 ← #6; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erTmp; erTmp3 ← *erTmp3
  ]

private def replaceRightTopCode : Code .standard 1200 :=
  ram[
    erCurIdx ← #4; erCurIdx ← erScBase + erCurIdx; erCurIdx ← *erCurIdx;
    erCurIdx ← erCurIdx + erTmp2; erTmp ← *erCurIdx;
    erCurIdx ← erCurIdx + erOne; erEndIdx ← *erCurIdx;
    erCurIdx ← erTmp + erOne;
    erTmp3 ← erH + erTmp3;
    *erTmp4 ← erTmp2;
    erTmp ← erTmp4 + erOne; *erTmp ← erTmp3;
    erTmp ← erTmp + erOne; *erTmp ← erCurIdx;
    erTmp ← erTmp + erOne; *erTmp ← erEndIdx
  ]

private def advRightTopCode : Code .standard 1200 :=
  .seq (ram[ erTmp ← erCurIdx + erOne ]) <|
  .branch (.lt erTmp erEndIdx)
    (ram[ erTmp2 ← erTmp4 + erTwo; *erTmp2 ← erTmp ])
    (.seq loadRightDefParentCode <|
     .branch (.eq erTmp2 erStop)
       (ram[ erRSp ← erRSp - erOne ])
       replaceRightTopCode)

private def emitRightSinkEdgeCode : Code .standard 1200 :=
  ram[
    erTmp3 ← erScBase + erTwo; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erU; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 - erH;
    EnumReg.outPos ← erEOcc + erTmp3;
    EnumReg.hasNext ← erOne
  ]

/-- Right-stack `O(1 + log log(λ + 2))` enumerator step (`lSp = 0`, `rSp > 0`). -/
def stepRightStkCode (w : ℕ) : Code .standard 1200 :=
  .seq peekRightFrameCode <|
  .seq loadRightEdgeCode <|
  .seq advRightTopCode <|
  .branch (.eq erDst erSink)
    emitRightSinkEdgeCode
    (.seq (ram[ erU ← erDst; erH ← erH + erELen ]) (enterRightCode w))

private def loadEnumStateCode : Code .standard 1200 :=
  ram[
    erZero ← #0; erOne ← #1; erTwo ← #2; erThree ← #3;
    erScBase ← *EnumReg.base;
    erTmp ← erScBase + erOne; erSink ← *erTmp;
    erMode ← *EnumReg.statePtr;
    erTmp ← EnumReg.statePtr + erThree; erLam ← *erTmp;
    erTmp ← erTmp + erOne; erTargetR ← *erTmp;
    erTmp ← erTmp + erOne; erRSp ← *erTmp;
    erTmp ← erTmp + erOne; erLSp ← *erTmp;
    erTmp ← erTmp + erOne; erRStkBase ← *erTmp;
    erTmp ← erTmp + erOne; erLStkBase ← *erTmp
  ]

private def saveSpCode : Code .standard 1200 :=
  ram[
    erTmp ← #5; erTmp ← EnumReg.statePtr + erTmp; *erTmp ← erRSp;
    erTmp ← erTmp + erOne; *erTmp ← erLSp
  ]

private def mode1Code : Code .standard 1200 :=
  ram[
    erTmp ← EnumReg.statePtr + erOne; EnumReg.outPos ← *erTmp;
    EnumReg.hasNext ← erOne;
    *EnumReg.statePtr ← erZero
  ]

private def loadPendingCode : Code .standard 1200 :=
  ram[
    erTmp ← EnumReg.statePtr + erOne; erU ← *erTmp;
    erTmp ← erTmp + erOne; erH ← *erTmp
  ]

/-- **Complete `O(1 + log log(λ + 2))` worst-case-delay enumerator step program**
(`arXiv:2606.31030`, Section 4, Theorem 2, `main.tex:523-566`): reads the persistent state at
`EnumReg.statePtr`, advances by exactly one occurrence (if any remains) using at most two Theorem 3
weighted-ancestor queries, and writes back the updated state header and stack slots within
`[statePtr, statePtr + enumStateSize lam)`. -/
def enumNextCode (w : ℕ) : Code .standard 1200 :=
  .seq loadEnumStateCode <|
  .branch (.eq erMode erZero)
    (ram[ EnumReg.hasNext ← erZero ])
    (.branch (.eq erMode erOne)
      mode1Code
      (.branch (.eq erMode erTwo)
        (.seq loadPendingCode <|
         .seq (enterRightCode w) <|
         .seq (ram[ *EnumReg.statePtr ← erThree ]) saveSpCode)
        (.branch (.lt erZero erLSp)
          (.seq (stepLeftStkCode w) saveSpCode)
          (.branch (.lt erZero erRSp)
            (.seq (stepRightStkCode w) saveSpCode)
            (ram[ *EnumReg.statePtr ← erZero; EnumReg.hasNext ← erZero ])))))

/-! ## Section 2: Specifications of right-stack step helpers and `stepRightStkCode_spec` -/

private theorem peekRightFrameCode_spec {w : ℕ}
    {S : List ℕ} {sentinel lam statePtr : ℕ}
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    {f : EnumFrame (numNodes S sentinel)} {rRest : List (EnumFrame (numNodes S sentinel))}
    (hlen : rRest.length + 1 ≤ lam)
    {x : Data 1200}
    (hx1 : x.regs erOne = 1)
    (hxrsb : x.regs erRStkBase = statePtr + 16)
    (hxrsp : x.regs erRSp = rRest.length + 1)
    (hstk : EnumStackRep (rCsrStart S sentinel) (statePtr + 16) (f :: rRest) x.mem) :
    let rStkBase := statePtr + 16
    ∃ y, ExecWithin (B := .standard) w peekRightFrameCode x y 14 ∧
      y.mem = x.mem ∧
      y.regs erTmp4 = rStkBase + 5 * rRest.length ∧
      y.regs erU = f.1.val ∧ y.regs erH = f.2.1 ∧
      y.regs erCurIdx = rCsrStart S sentinel f.1.val + f.2.2.1 ∧
      y.regs erEndIdx = rCsrStart S sentinel (f.1.val + 1) ∧
      y.regs erStop = f.2.2.2.1.val ∧
      (∀ r : Fin 1200, r ∉ ([erTmp, erTmp2, erTmp4, erU, erH, erCurIdx, erEndIdx, erStop] :
          List (Fin 1200)) → y.regs r = x.regs r) := by
  set rStkBase := statePtr + 16
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  have htop := enumStackRep_top hstk
  have hf_sub : Fits w (rRest.length + 1 - 1) := hst_arena.of_le (by omega)
  have hsub : rRest.length + 1 - 1 = rRest.length := by omega
  have hf_2 : Fits w (rRest.length + rRest.length) := hst_arena.of_le (by omega)
  have hf_4 : Fits w (rRest.length + rRest.length + (rRest.length + rRest.length)) :=
    hst_arena.of_le (by omega)
  have hf_5 : Fits w (rRest.length + rRest.length +
      (rRest.length + rRest.length) + rRest.length) :=
    hst_arena.of_le (by omega)
  have h5s : rStkBase + (rRest.length + rRest.length + (rRest.length + rRest.length) +
      rRest.length) = rStkBase + 5 * rRest.length := by omega
  have hf_a0 : Fits w (rStkBase + 5 * rRest.length) := hst_arena.of_le (by omega)
  have hf_a1 : Fits w (rStkBase + 5 * rRest.length + 1) := hst_arena.of_le (by omega)
  have hf_a2 : Fits w (rStkBase + 5 * rRest.length + 1 + 1) := hst_arena.of_le (by omega)
  have hf_a3 : Fits w (rStkBase + 5 * rRest.length + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hf_a4 : Fits w (rStkBase + 5 * rRest.length + 1 + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hm0 := htop.1
  have hm1 := htop.2.1
  have hm2 : x.mem (rStkBase + 5 * rRest.length + 1 + 1) =
      rCsrStart S sentinel f.1.val + f.2.2.1 := by
    have h2 : rStkBase + 5 * rRest.length + 1 + 1 = rStkBase + 5 * rRest.length + 2 := by omega
    rw [h2]; exact htop.2.2.1
  have hm3 : x.mem (rStkBase + 5 * rRest.length + 1 + 1 + 1) =
      rCsrStart S sentinel (f.1.val + 1) := by
    have h3 : rStkBase + 5 * rRest.length + 1 + 1 + 1 = rStkBase + 5 * rRest.length + 3 := by omega
    rw [h3]; exact htop.2.2.2.1
  have hm4 : x.mem (rStkBase + 5 * rRest.length + 1 + 1 + 1 + 1) = f.2.2.2.1.val := by
    have h4 : rStkBase + 5 * rRest.length + 1 + 1 + 1 + 1 =
        rStkBase + 5 * rRest.length + 4 := by omega
    rw [h4]; exact htop.2.2.2.2
  refine WP.exists_execWithin ?_
  unfold peekRightFrameCode
  wram_exec [hxrsp, hx1, hf_sub, hsub, hf_2, hf_4, hf_5, hxrsb, h5s, hf_a0, hm0, hf_a1, hm1,
    hf_a2, hm2, hf_a3, hm3, hf_a4, hm4]
  refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
    Function.update_of_ne hr.2.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2.1,
    Function.update_of_ne hr.2.2.2.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2.2.2]

private theorem loadRightEdgeCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel baseAddr k : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    {u : Fin (numNodes S sentinel)} (hklt : k < (rightEdgesFrom S sentinel u).length)
    {x : Data 1200}
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxcur : x.regs erCurIdx = rCsrStart S sentinel u.val + k)
    (hrep : idx.Rep baseAddr x.mem) :
    let e := (rightEdgesFrom S sentinel u)[k]'hklt
    ∃ y, ExecWithin (B := .standard) w loadRightEdgeCode x y 15 ∧
      y.mem = x.mem ∧
      y.regs erDst = e.dst.val ∧ y.regs erELen = e.label.length ∧ y.regs erEOcc = e.occPos ∧
      (∀ r : Fin 1200, r ∉ ([erTmp3, erDst, erELen, erEOcc] : List (Fin 1200)) →
        y.regs r = x.regs r) := by
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hsucc := rCsrStart_succ S sentinel u
  have hle_e := rCsrStart_le_eRight S sentinel (u.val + 1)
  have hlt_e : rCsrStart S sentinel u.val + k < eRight S sentinel := by omega
  have hget := csrRightEdges_getElem_csr S sentinel u hklt
  have hf5 : Fits w 5 := fits_small_enum hw (by omega)
  have hf6 : Fits w 6 := fits_small_enum hw (by omega)
  have hf7 : Fits w 7 := fits_small_enum hw (by omega)
  have hf_sc5 : Fits w (scBase + 5) := hidx_arena.of_le (by omega)
  have hf_sc6 : Fits w (scBase + 6) := hidx_arena.of_le (by omega)
  have hf_sc7 : Fits w (scBase + 7) := hidx_arena.of_le (by omega)
  have hf_d : Fits w (SCDAWGIndex.rEdgeDstBase S sentinel scBase +
      (rCsrStart S sentinel u.val + k)) := hidx_arena.of_le (by omega)
  have hf_l : Fits w (SCDAWGIndex.rEdgeLenBase S sentinel scBase +
      (rCsrStart S sentinel u.val + k)) := hidx_arena.of_le (by omega)
  have hf_o : Fits w (SCDAWGIndex.rEdgeOccBase S sentinel scBase +
      (rCsrStart S sentinel u.val + k)) := hidx_arena.of_le (by omega)
  have hhdr5 : x.mem (scBase + 5) = SCDAWGIndex.rEdgeDstBase S sentinel scBase :=
    hrep.scdawg_rep.hdr5
  have hhdr6 : x.mem (scBase + 6) = SCDAWGIndex.rEdgeLenBase S sentinel scBase :=
    hrep.scdawg_rep.hdr6
  have hhdr7 : x.mem (scBase + 7) = SCDAWGIndex.rEdgeOccBase S sentinel scBase :=
    hrep.scdawg_rep.hdr7
  have hmd : x.mem (SCDAWGIndex.rEdgeDstBase S sentinel scBase +
      (rCsrStart S sentinel u.val + k)) = ((rightEdgesFrom S sentinel u)[k]'hklt).dst.val := by
    rw [hrep.scdawg_rep.rEdgeDst_rep _ hlt_e, hget]
  have hml : x.mem (SCDAWGIndex.rEdgeLenBase S sentinel scBase +
      (rCsrStart S sentinel u.val + k)) =
      ((rightEdgesFrom S sentinel u)[k]'hklt).label.length := by
    rw [hrep.scdawg_rep.rEdgeLen_rep _ hlt_e, hget]
  have hmo : x.mem (SCDAWGIndex.rEdgeOccBase S sentinel scBase +
      (rCsrStart S sentinel u.val + k)) = ((rightEdgesFrom S sentinel u)[k]'hklt).occPos := by
    rw [hrep.scdawg_rep.rEdgeOcc_rep _ hlt_e, hget]
  refine WP.exists_execWithin ?_
  unfold loadRightEdgeCode
  wram_exec [hf5, hxsc, hf_sc5, hhdr5, hxcur, hf_d, hmd, hf6, hf_sc6, hhdr6, hf_l, hml,
    hf7, hf_sc7, hhdr7, hf_o, hmo]
  refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2]

private theorem loadRightDefParentCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel baseAddr : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    {u : Fin (numNodes S sentinel)} (hu_ns : u ≠ sinkNode S sentinel)
    {x : Data 1200}
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxu : x.regs erU = u.val) (hrep : idx.Rep baseAddr x.mem) :
    let D := csrRightDefault S sentinel
    ∃ y, ExecWithin (B := .standard) w loadRightDefParentCode x y 15 ∧
      y.mem = x.mem ∧
      y.regs erTmp2 = (D.edge u hu_ns).dst.val ∧
      y.regs erTmp3 = (D.edge u hu_ns).label.length ∧
      (∀ r : Fin 1200, r ∉ ([erTmp, erTmp2, erTmp3] : List (Fin 1200)) →
        y.regs r = x.regs r) := by
  let D := csrRightDefault S sentinel
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hdeg := outDegRight_ge_two hu_ns
  have hsucc := rCsrStart_succ S sentinel u
  have hle_e := rCsrStart_le_eRight S sentinel (u.val + 1)
  have hlt_e : rCsrStart S sentinel u.val < eRight S sentinel := by omega
  have hget := csrRightEdges_getElem_csr S sentinel u (j := 0) (by omega)
  simp only [Nat.add_zero] at hget
  have hf4 : Fits w 4 := fits_small_enum hw (by omega)
  have hf5 : Fits w 5 := fits_small_enum hw (by omega)
  have hf6 : Fits w 6 := fits_small_enum hw (by omega)
  have hf_sc4 : Fits w (scBase + 4) := hidx_arena.of_le (by omega)
  have hf_sc5 : Fits w (scBase + 5) := hidx_arena.of_le (by omega)
  have hf_sc6 : Fits w (scBase + 6) := hidx_arena.of_le (by omega)
  have hf_rs : Fits w (SCDAWGIndex.rStartBase S sentinel scBase + u.val) :=
    hidx_arena.of_le (by have := u.isLt; omega)
  have hf_d : Fits w (SCDAWGIndex.rEdgeDstBase S sentinel scBase + rCsrStart S sentinel u.val) :=
    hidx_arena.of_le (by omega)
  have hf_l : Fits w (SCDAWGIndex.rEdgeLenBase S sentinel scBase + rCsrStart S sentinel u.val) :=
    hidx_arena.of_le (by omega)
  have hhdr4 : x.mem (scBase + 4) = SCDAWGIndex.rStartBase S sentinel scBase :=
    hrep.scdawg_rep.hdr4
  have hrs : x.mem (SCDAWGIndex.rStartBase S sentinel scBase + u.val) =
      rCsrStart S sentinel u.val := hrep.scdawg_rep.rStart_rep u.val (by have := u.isLt; omega)
  have hhdr5 : x.mem (scBase + 5) = SCDAWGIndex.rEdgeDstBase S sentinel scBase :=
    hrep.scdawg_rep.hdr5
  have hhdr6 : x.mem (scBase + 6) = SCDAWGIndex.rEdgeLenBase S sentinel scBase :=
    hrep.scdawg_rep.hdr6
  have hmd : x.mem (SCDAWGIndex.rEdgeDstBase S sentinel scBase + rCsrStart S sentinel u.val) =
      (D.edge u hu_ns).dst.val := by
    rw [hrep.scdawg_rep.rEdgeDst_rep _ hlt_e, hget, csrRightDefault_edge]
  have hml : x.mem (SCDAWGIndex.rEdgeLenBase S sentinel scBase + rCsrStart S sentinel u.val) =
      (D.edge u hu_ns).label.length := by
    rw [hrep.scdawg_rep.rEdgeLen_rep _ hlt_e, hget, csrRightDefault_edge]
  refine WP.exists_execWithin ?_
  unfold loadRightDefParentCode
  wram_exec [hf4, hxsc, hf_sc4, hhdr4, hxu, hf_rs, hrs, hf5, hf_sc5, hhdr5, hf_d, hmd,
    hf6, hf_sc6, hhdr6, hf_l, hml]
  refine ⟨rfl, by wram_simp; rfl, by wram_simp; rfl, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2]

private theorem replaceRightTopCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel m lam baseAddr statePtr hu plen b : ℕ} {hno : sentinel ∉ S}
    {hpos : 0 < S.length} {hw_pos : 0 < w}
    (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    (hSlen : Fits w (m + lam + S.length + 2))
    {f : EnumFrame (numNodes S sentinel)} {rRest : List (EnumFrame (numNodes S sentinel))}
    {par : Fin (numNodes S sentinel)}
    (hpar_ns : par ≠ sinkNode S sentinel) (hlen : rRest.length + 1 ≤ lam)
    (hhup : hu + plen < m + lam)
    {x : Data 1200}
    (hx1 : x.regs erOne = 1)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxt4 : x.regs erTmp4 = statePtr + 16 + 5 * rRest.length)
    (hxh : x.regs erH = hu) (hxt2 : x.regs erTmp2 = par.val) (hxt3 : x.regs erTmp3 = plen)
    (hrep : idx.Rep baseAddr x.mem)
    (hstk : EnumStackRep (rCsrStart S sentinel) (statePtr + 16) (f :: rRest) x.mem) :
    let rStkBase := statePtr + 16
    ∃ y, ExecWithin (B := .standard) w replaceRightTopCode x y 16 ∧
      (∀ a, a < rStkBase + 5 * rRest.length ∨ rStkBase + 5 * rRest.length + 4 ≤ a →
        y.mem a = x.mem a) ∧
      EnumStackRep (rCsrStart S sentinel) rStkBase ((par, hu + plen, 1, f.2.2.2.1, b) :: rRest)
        y.mem ∧
      (∀ r : Fin 1200, r ∉ ([erCurIdx, erEndIdx, erTmp, erTmp3] : List (Fin 1200)) →
        y.regs r = x.regs r) := by
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  set rStkBase := statePtr + 16
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  have hdeg := outDegRight_ge_two hpar_ns
  have hsucc := rCsrStart_succ S sentinel par
  have hle_e := rCsrStart_le_eRight S sentinel (par.val + 1)
  have hf4 : Fits w 4 := fits_small_enum hw (by omega)
  have hf_sc4 : Fits w (scBase + 4) := hidx_arena.of_le (by omega)
  have hf_rs0 : Fits w (SCDAWGIndex.rStartBase S sentinel scBase + par.val) :=
    hidx_arena.of_le (by have := par.isLt; omega)
  have hf_rs1 : Fits w (SCDAWGIndex.rStartBase S sentinel scBase + par.val + 1) :=
    hidx_arena.of_le (by have := par.isLt; omega)
  have hf_cur1 : Fits w (rCsrStart S sentinel par.val + 1) := hidx_arena.of_le (by omega)
  have hf_hup : Fits w (hu + plen) := hSlen.of_le (by omega)
  have hf_a1 : Fits w (rStkBase + 5 * rRest.length + 1) := hst_arena.of_le (by omega)
  have hf_a2 : Fits w (rStkBase + 5 * rRest.length + 1 + 1) := hst_arena.of_le (by omega)
  have hf_a3 : Fits w (rStkBase + 5 * rRest.length + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hhdr4 : x.mem (scBase + 4) = SCDAWGIndex.rStartBase S sentinel scBase :=
    hrep.scdawg_rep.hdr4
  have hrs0 : x.mem (SCDAWGIndex.rStartBase S sentinel scBase + par.val) =
      rCsrStart S sentinel par.val :=
    hrep.scdawg_rep.rStart_rep par.val (by have := par.isLt; omega)
  have hrs1 : x.mem (SCDAWGIndex.rStartBase S sentinel scBase + par.val + 1) =
      rCsrStart S sentinel (par.val + 1) := by
    have ha : SCDAWGIndex.rStartBase S sentinel scBase + par.val + 1 =
        SCDAWGIndex.rStartBase S sentinel scBase + (par.val + 1) := by omega
    rw [ha]; exact hrep.scdawg_rep.rStart_rep (par.val + 1) (by have := par.isLt; omega)
  have htop4 := (enumStackRep_top hstk).2.2.2.2
  have hrest := enumStackRep_pop hstk
  refine WP.exists_execWithin ?_
  unfold replaceRightTopCode
  wram_exec [hf4, hxsc, hf_sc4, hhdr4, hxt2, hf_rs0, hrs0, hx1, hf_rs1, hrs1, hf_cur1,
    hxh, hxt3, hf_hup, hxt4, hf_a1, hf_a2, hf_a3]
  have hout : ∀ a, a < rStkBase + 5 * rRest.length ∨ rStkBase + 5 * rRest.length + 4 ≤ a →
      Function.update (Function.update (Function.update (Function.update x.mem
        (rStkBase + 5 * rRest.length) par.val)
        (rStkBase + 5 * rRest.length + 1) (hu + plen))
        (rStkBase + 5 * rRest.length + 1 + 1) (rCsrStart S sentinel par.val + 1))
        (rStkBase + 5 * rRest.length + 1 + 1 + 1) (rCsrStart S sentinel (par.val + 1)) a =
        x.mem a := fun a ha => by
    simp only [Function.update_of_ne (by omega : a ≠ rStkBase + 5 * rRest.length + 1 + 1 + 1),
      Function.update_of_ne (by omega : a ≠ rStkBase + 5 * rRest.length + 1 + 1),
      Function.update_of_ne (by omega : a ≠ rStkBase + 5 * rRest.length + 1),
      Function.update_of_ne (by omega : a ≠ rStkBase + 5 * rRest.length)]
  refine ⟨fun a ha => by simpa [Data.write, Data.set] using hout a ha,
    enumStackRep_push hrest
      (fun a _ ha2 => by simpa [Data.write, Data.set] using hout a (Or.inl ha2))
      (by simp only [Data.write, Data.set,
            Function.update_of_ne
              (by omega : rStkBase + 5 * rRest.length ≠ rStkBase + 5 * rRest.length + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : rStkBase + 5 * rRest.length ≠ rStkBase + 5 * rRest.length + 1 + 1),
            Function.update_of_ne
              (by omega : rStkBase + 5 * rRest.length ≠ rStkBase + 5 * rRest.length + 1),
            Function.update_self])
      (by simp only [Data.write, Data.set,
            Function.update_of_ne
              (by omega : rStkBase + 5 * rRest.length + 1 ≠
                rStkBase + 5 * rRest.length + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : rStkBase + 5 * rRest.length + 1 ≠
                rStkBase + 5 * rRest.length + 1 + 1),
            Function.update_self])
      (by have h2 : rStkBase + 5 * rRest.length + 2 =
              rStkBase + 5 * rRest.length + 1 + 1 := by omega
          simp only [Data.write, Data.set, h2,
            Function.update_of_ne
              (by omega : rStkBase + 5 * rRest.length + 1 + 1 ≠
                rStkBase + 5 * rRest.length + 1 + 1 + 1),
            Function.update_self])
      (by have h3 : rStkBase + 5 * rRest.length + 3 =
              rStkBase + 5 * rRest.length + 1 + 1 + 1 := by omega
          simp only [Data.write, Data.set, h3, Function.update_self])
      (by simpa [Data.write, Data.set] using
            (hout (rStkBase + 5 * rRest.length + 4) (Or.inr (by omega))).trans htop4),
    fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Data.write, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2]

private theorem emitRightSinkEdgeCode_spec {w : ℕ}
    {S : List ℕ} {sentinel baseAddr hu eocc : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hSlen : Fits w (S.length + 1))
    {u : Fin (numNodes S sentinel)} (hu_ns : u ≠ sinkNode S sentinel)
    (hocc_le : eocc + ((nodeLabel S sentinel u).length - hu) ≤ S.length)
    {x : Data 1200}
    (hx1 : x.regs erOne = 1) (hx2 : x.regs erTwo = 2)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxu : x.regs erU = u.val) (hxh : x.regs erH = hu) (hxeo : x.regs erEOcc = eocc)
    (hrep : idx.Rep baseAddr x.mem) :
    ∃ y, ExecWithin (B := .standard) w emitRightSinkEdgeCode x y 7 ∧
      y.mem = x.mem ∧
      y.regs EnumReg.outPos = eocc + ((nodeLabel S sentinel u).length - hu) ∧
      y.regs EnumReg.hasNext = 1 ∧
      (∀ r : Fin 1200, r ∉ ([erTmp3, EnumReg.outPos, EnumReg.hasNext] : List (Fin 1200)) →
        y.regs r = x.regs r) := by
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hu_len : (nodeLabel S sentinel u).length ≤ S.length := by
    have := (mem_occursPos.mp (nodeOcc_mem_occursPos hu_ns)).1; omega
  have hf_sc2 : Fits w (scBase + 2) := hidx_arena.of_le (by omega)
  have hf_nl : Fits w (SCDAWGIndex.nodeLenBase scBase + u.val) :=
    hidx_arena.of_le (by have := u.isLt; omega)
  have hf_diff : Fits w ((nodeLabel S sentinel u).length - hu) := hSlen.of_le (by omega)
  have hf_out : Fits w (eocc + ((nodeLabel S sentinel u).length - hu)) := hSlen.of_le (by omega)
  have hhdr2 : x.mem (scBase + 2) = SCDAWGIndex.nodeLenBase scBase := hrep.scdawg_rep.hdr2
  have hnl : x.mem (SCDAWGIndex.nodeLenBase scBase + u.val) = (nodeLabel S sentinel u).length :=
    hrep.scdawg_rep.nodeLen_rep u
  refine WP.exists_execWithin ?_
  unfold emitRightSinkEdgeCode
  wram_exec [hxsc, hx2, hf_sc2, hhdr2, hxu, hf_nl, hnl, hxh, hf_diff, hxeo, hf_out, hx1]
  refine ⟨rfl, by wram_simp, by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2]

/-- Worst-case `O(1 + log log(λ + 2))` specification of `stepRightStkCode w`: advances a non-empty
right stack `f :: rRest` (with empty left stack `lSp = 0`) by one occurrence, writing only inside
`[rStkBase, rStkBase + 5 * λ + 5)` and `[lStkBase, lStkBase + 5)`, preserving `enumKeepRegs`, and
maintaining both stack representations, orderings, validity invariants, and exact `List.Perm`
output equivalence. -/
theorem stepRightStkCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel lam baseAddr statePtr : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hSlen : Fits w (P.length + lam + S.length + 2))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    (hdisj_ist : baseAddr + idx.span ≤ statePtr ∨ statePtr + enumStateSize lam ≤ baseAddr)
    {f : EnumFrame (numNodes S sentinel)} {rRest : List (EnumFrame (numNodes S sentinel))}
    (hrOrd : EnumStackOrdered P.length (P.length + lam) (f :: rRest))
    (hrVal : ∀ g ∈ f :: rRest, RightFrameValid hno P lam g)
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr)
    (hx1 : x.regs erOne = 1) (hx2 : x.regs erTwo = 2) (hx3 : x.regs erThree = 3)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxsink : x.regs erSink = (sinkNode S sentinel).val)
    (hxlam : x.regs erLam = lam) (hxtgt : x.regs erTargetR = P.length + lam)
    (hxrsb : x.regs erRStkBase = statePtr + 16)
    (hxlsb : x.regs erLStkBase = statePtr + 16 + 5 * lam + 8)
    (hxrsp : x.regs erRSp = rRest.length + 1) (hxlsp : x.regs erLSp = 0)
    (hrep : idx.Rep baseAddr x.mem)
    (hrstk : EnumStackRep (rCsrStart S sentinel) (statePtr + 16) (f :: rRest) x.mem) :
    let rStkBase := statePtr + 16
    let lStkBase := statePtr + 16 + 5 * lam + 8
    ∃ (y : Data 1200) (rStk' lStk' : List (EnumFrame (numNodes S sentinel))),
      ExecWithin w (stepRightStkCode w) x y
        (26000530 + 320 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)) ∧
      (∀ a, (a < rStkBase ∨ rStkBase + 5 * lam + 5 ≤ a) →
        (a < lStkBase ∨ lStkBase + 5 ≤ a) → y.mem a = x.mem a) ∧
      y.regs EnumReg.hasNext = 1 ∧
      y.regs erRSp = rStk'.length ∧ y.regs erLSp = lStk'.length ∧
      (∀ r ∈ enumKeepRegs, y.regs r = x.regs r) ∧
      EnumStackRep (rCsrStart S sentinel) rStkBase rStk' y.mem ∧
      EnumStackRep (lCsrStart S sentinel) lStkBase lStk' y.mem ∧
      EnumStackOrdered P.length (P.length + lam) rStk' ∧
      (∀ g ∈ rStk', RightFrameValid hno P lam g) ∧
      EnumStackOrdered 0 lam lStk' ∧
      (∀ g ∈ lStk', LeftFrameValid hno P lam g) ∧
      ((f :: rRest).flatMap (rEnumFrameOut hno P.length lam)).Perm
        (y.regs EnumReg.outPos ::
          (lStk'.flatMap (lEnumFrameOut hno lam) ++
            rStk'.flatMap (rEnumFrameOut hno P.length lam))) := by
  obtain ⟨u, hu, k, stop, b⟩ := f
  set D := csrRightDefault S sentinel
  set T := rightEnumTree hno D
  set rStkBase := statePtr + 16
  set lStkBase := statePtr + 16 + 5 * lam + 8
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  have hlen : rRest.length + 1 ≤ lam := by
    have := hrOrd.length_le; simp only [List.length_cons] at this; omega
  have hfv : RightFrameValid hno P lam (u, hu, k, stop, b) := hrVal _ (by simp)
  have hrest_val : ∀ g ∈ rRest, RightFrameValid hno P lam g :=
    fun g hg => hrVal g (List.mem_cons_of_mem _ hg)
  obtain ⟨hRu, hanc, hne, hk1, hklt, hmid⟩ := hfv
  have hb_lo : P.length ≤ b := hrOrd.1
  have hb_lt : b < P.length + lam := hrOrd.2.1
  have hb_le : b ≤ hu := hrOrd.2.2.1
  have hrest_ord : EnumStackOrdered P.length b rRest := hrOrd.2.2.2
  have hhu_lt : hu < P.length + lam := by
    have := (hmid u (T.isAncestor_refl u) hanc hne.symm).2
    simpa [Nat.sub_self, Nat.add_zero] using this
  -- 1. Peek right frame and load current edge
  obtain ⟨x₁, hex1, hx1m, hx1t4, hx1u, hx1h, hx1cur, hx1end, hx1stop, hx1pres⟩ :=
    peekRightFrameCode_spec hst_arena hlen hx1 hxrsb hxrsp hrstk
  dsimp only at hx1u hx1h hx1cur hx1end hx1stop
  obtain ⟨x₂, hex2, hx2m, hx2dst, hx2len, hx2occ, hx2pres⟩ :=
    loadRightEdgeCode_spec hw idx hidx_arena hklt
      ((hx1pres _ (by decide)).trans hxsc) hx1cur (by rw [hx1m]; exact hrep)
  have hx2m' : x₂.mem = x.mem := hx2m.trans hx1m
  have hx2_get : ∀ r : Fin 1200,
      r ∉ ([erTmp, erTmp2, erTmp3, erTmp4, erU, erH, erCurIdx, erEndIdx, erStop,
        erDst, erELen, erEOcc] : List (Fin 1200)) → x₂.regs r = x.regs r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (hx2pres r (by simp [hr.2.2.1, hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.2.2.2.2])).trans (hx1pres r (by simp [hr.1, hr.2.1, hr.2.2.2.1,
      hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.2.1]))
  set e := (rightEdgesFrom S sentinel u)[k]'hklt
  obtain ⟨_, c, hc, he_mk⟩ := mem_rightEdgesFrom_iff.mp (List.getElem_mem hklt)
  have he_lpos : 0 < e.label.length := (rightEdge_label_bounds hno (List.getElem_mem hklt)).2.1
  -- 2. Advance top right frame in O(1)
  have hsucc_u := rCsrStart_succ S sentinel u
  have hle_e := rCsrStart_le_eRight S sentinel (u.val + 1)
  have hf_cur1 : Fits w (rCsrStart S sentinel u.val + k + 1) := hidx_arena.of_le (by
    have hif := idxFields_le_enum idx baseAddr
    have hscf := scFields_le_enum idx.scdawg (EnumeratorIndex.scdawgBase S sentinel baseAddr)
    omega)
  have hstep_adv : ∃ (x₃ : Data 1200) (rStk' : List (EnumFrame (numNodes S sentinel))),
      ExecWithin w advRightTopCode x₂ x₃ 38 ∧
      (∀ a, a < rStkBase + 5 * rRest.length ∨ rStkBase + 5 * rRest.length + 4 ≤ a →
        x₃.mem a = x.mem a) ∧
      x₃.regs erRSp = rStk'.length ∧
      EnumStackRep (rCsrStart S sentinel) rStkBase rStk' x₃.mem ∧
      EnumStackOrdered P.length (P.length + lam) rStk' ∧
      EnumStackOrdered P.length (hu + e.label.length) rStk' ∧
      (∀ g ∈ rStk', RightFrameValid hno P lam g) ∧
      ((u, hu, k, stop, b) :: rRest).flatMap (rEnumFrameOut hno P.length lam) =
        rEdgeOut S sentinel P.length lam u hu e ++
          rStk'.flatMap (rEnumFrameOut hno P.length lam) ∧
      (∀ r : Fin 1200, r ∉ ([erTmp, erTmp2, erTmp3, erCurIdx, erEndIdx, erRSp] :
          List (Fin 1200)) → x₃.regs r = x₂.regs r) := by
    have hx2cur : x₂.regs erCurIdx = rCsrStart S sentinel u.val + k :=
      (hx2pres _ (by decide)).trans hx1cur
    have hx2end : x₂.regs erEndIdx = rCsrStart S sentinel (u.val + 1) :=
      (hx2pres _ (by decide)).trans hx1end
    have hx21 : x₂.regs erOne = 1 := (hx2_get _ (by decide)).trans hx1
    have hinc : ∃ x₂a, ExecWithin (B := .standard) w (ram[ erTmp ← erCurIdx + erOne ]) x₂ x₂a 1 ∧
        x₂a.mem = x₂.mem ∧ x₂a.regs erTmp = rCsrStart S sentinel u.val + k + 1 ∧
        (∀ r : Fin 1200, r ≠ erTmp → x₂a.regs r = x₂.regs r) := by
      refine WP.exists_execWithin ?_
      wram_exec [hx2cur, hx21, hf_cur1]
      exact ⟨rfl, by wram_simp, fun r hr => by simp [Data.set_regs, Function.update_of_ne hr]⟩
    obtain ⟨x₂a, hex_a, hx2am, hx2at, hx2a_ne⟩ := hinc
    have hstep_eq := rEnumFrameOut_step (m := P.length) (lam := lam) (hx := hu) (b := b) hno hRu.1
      hanc hne hklt
    by_cases hnext : k + 1 < (rightEdgesFrom S sentinel u).length
    · have hc_n : (Cond.lt erTmp erEndIdx).Holds x₂a := by
        rw [Cond.holds_lt, hx2at, hx2a_ne _ (by decide), hx2end, hsucc_u]; omega
      have hx2at4 : x₂a.regs erTmp4 = rStkBase + 5 * rRest.length :=
        (hx2a_ne _ (by decide)).trans ((hx2pres _ (by decide)).trans hx1t4)
      have hx2a2 : x₂a.regs erTwo = 2 :=
        (hx2a_ne _ (by decide)).trans ((hx2_get _ (by decide)).trans hx2)
      have hf_a2 : Fits w (rStkBase + 5 * rRest.length + 2) := hst_arena.of_le (by omega)
      have hupd : ∃ x₃, ExecWithin (B := .standard) w
            (ram[ erTmp2 ← erTmp4 + erTwo; *erTmp2 ← erTmp ]) x₂a x₃ 2 ∧
          x₃.mem = Function.update x.mem (rStkBase + 5 * rRest.length + 2)
            (rCsrStart S sentinel u.val + (k + 1)) ∧
          (∀ r : Fin 1200, r ≠ erTmp2 → x₃.regs r = x₂a.regs r) := by
        refine WP.exists_execWithin ?_
        wram_exec [hx2at4, hx2a2, hf_a2, hx2at]
        exact ⟨by rw [← hx2m', ← hx2am]; simp [Data.write, Data.set, Nat.add_assoc],
          fun r hr => by simp [Data.set_regs, Data.write, Function.update_of_ne hr]⟩
      obtain ⟨x₃, hex_u, hx3m, hx3pres⟩ := hupd
      have htop := enumStackRep_top hrstk
      have hstk' : EnumStackRep (rCsrStart S sentinel) rStkBase
          ((u, hu, k + 1, stop, b) :: rRest) x₃.mem :=
        enumStackRep_push (enumStackRep_pop hrstk)
          (fun a _ ha2 => by rw [hx3m, Function.update_of_ne (by omega)])
          (by rw [hx3m, Function.update_of_ne (by omega)]; exact htop.1)
          (by rw [hx3m, Function.update_of_ne (by omega)]; exact htop.2.1)
          (by rw [hx3m, Function.update_self])
          (by rw [hx3m, Function.update_of_ne (by omega)]; exact htop.2.2.2.1)
          (by rw [hx3m, Function.update_of_ne (by omega)]; exact htop.2.2.2.2)
      refine ⟨x₃, (u, hu, k + 1, stop, b) :: rRest,
        (hex_a.seq (ExecWithin.branch_pos hc_n hex_u)).mono (by omega),
        fun a ha => by rw [hx3m, Function.update_of_ne (by rcases ha with h | h <;> omega)],
        by
          have hrsp' := (hx3pres erRSp (by decide)).trans
            ((hx2a_ne erRSp (by decide)).trans ((hx2_get erRSp (by decide)).trans hxrsp))
          simpa using hrsp',
        hstk', hrOrd, ⟨hb_lo, by dsimp only; omega, hb_le, hrest_ord⟩,
        fun g hg => by
          rcases List.mem_cons.mp hg with rfl | hm
          · exact ⟨hRu, hanc, hne, by omega, hnext, hmid⟩
          · exact hrest_val g hm,
        by
          dsimp only [e]
          simp only [List.flatMap_cons, hstep_eq, ite_eq_left hnext, List.append_assoc],
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          exact (hx3pres r hr.2.1).trans (hx2a_ne r hr.1)⟩
    · have hc_n : ¬ (Cond.lt erTmp erEndIdx).Holds x₂a := by
        rw [Cond.holds_lt, hx2at, hx2a_ne _ (by decide), hx2end, hsucc_u]; omega
      obtain ⟨x₂b, hex_dp, hx2bm, hx2bt2, hx2bt3, hx2bpres⟩ :=
        loadRightDefParentCode_spec hw idx hidx_arena hRu.1
          ((hx2a_ne _ (by decide)).trans ((hx2_get _ (by decide)).trans hxsc))
          ((hx2a_ne _ (by decide)).trans ((hx2pres _ (by decide)).trans hx1u))
          (by rw [hx2am, hx2m']; exact hrep)
      have hx2b_stop : x₂b.regs erStop = stop.val :=
        (hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans
          ((hx2pres _ (by decide)).trans hx1stop))
      have hpar_eq : T.parent u = (D.edge u hRu.1).dst := rightEnumTree_parent_nonSink hno D hRu.1
      by_cases hps : T.parent u = stop
      · have hc_p : (Cond.eq erTmp2 erStop).Holds x₂b := by
          rw [Cond.holds_eq, hx2bt2, hx2b_stop, ← hpar_eq]; exact congrArg Fin.val hps
        have hrsp2b : x₂b.regs erRSp = rRest.length + 1 :=
          (hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans
            ((hx2_get _ (by decide)).trans hxrsp))
        have h12b : x₂b.regs erOne = 1 :=
          (hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans hx21)
        have hf_pop : Fits w (rRest.length + 1 - 1) := hst_arena.of_le (by omega)
        have hsub_pop : rRest.length + 1 - 1 = rRest.length := by omega
        have hpop : ∃ x₃, ExecWithin (B := .standard) w (ram[ erRSp ← erRSp - erOne ]) x₂b x₃ 1 ∧
            x₃.mem = x₂b.mem ∧ x₃.regs erRSp = rRest.length ∧
            (∀ r : Fin 1200, r ≠ erRSp → x₃.regs r = x₂b.regs r) := by
          refine WP.exists_execWithin ?_
          wram_exec [hrsp2b, h12b, hf_pop, hsub_pop]
          exact ⟨rfl, by wram_simp, fun r hr => by simp [Data.set_regs, Function.update_of_ne hr]⟩
        obtain ⟨x₃, hex_pop, hx3m2b, hx3rsp, hx3pres⟩ := hpop
        have hx3m : x₃.mem = x.mem := hx3m2b.trans (hx2bm.trans (hx2am.trans hx2m'))
        refine ⟨x₃, rRest,
          (hex_a.seq (ExecWithin.branch_neg hc_n
            (hex_dp.seq (ExecWithin.branch_pos hc_p hex_pop)))).mono (by omega),
          fun a _ => congrFun hx3m a, hx3rsp,
          by rw [hx3m]; exact enumStackRep_pop hrstk,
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
        have hpar_anc : T.IsAncestor stop (T.parent u) := T.isAncestor_parent_of_strict hanc hne
        have hpm := hmid (T.parent u) (T.isAncestor_parent u) hpar_anc hps
        have hpar_ns : (D.edge u hRu.1).dst ≠ sinkNode S sentinel := by rw [← hpar_eq]; exact hpm.1
        have hwt_u := rWeight_nonSink hno D hRu.1
        have hhup : hu + (D.edge u hRu.1).label.length < P.length + lam := by
          have h2 := hpm.2
          dsimp only [T, D] at hpar_eq hwt_u ⊢
          rw [hpar_eq, hwt_u] at h2; omega
        obtain ⟨x₃, hex_rep, hx3out, hx3stk, hx3pres⟩ :=
          replaceRightTopCode_spec hw idx hidx_arena hst_arena hSlen (b := b) hpar_ns hlen hhup
            ((hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans hx21))
            ((hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans
              ((hx2_get _ (by decide)).trans hxsc)))
            ((hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans
              ((hx2pres _ (by decide)).trans hx1t4)))
            ((hx2bpres _ (by decide)).trans ((hx2a_ne _ (by decide)).trans
              ((hx2pres _ (by decide)).trans hx1h)))
            hx2bt2 hx2bt3 (by rw [hx2bm, hx2am, hx2m']; exact hrep)
            (by rw [hx2bm, hx2am, hx2m']; exact hrstk)
        have hRpar : RightInv S sentinel P (D.edge u hRu.1).dst
            (hu + (D.edge u hRu.1).label.length) := by
          have h1 := rightInv_along_tree hno hRu (hpar_eq ▸ T.isAncestor_parent u) hpar_ns
          have har : hu + (rWeight D u - rWeight D (D.edge u hRu.1).dst) =
              hu + (D.edge u hRu.1).label.length := by rw [hwt_u]; omega
          rwa [har] at h1
        have hdeg_par := outDegRight_ge_two hpar_ns
        have hfv_par : RightFrameValid hno P lam
            ((D.edge u hRu.1).dst, hu + (D.edge u hRu.1).label.length, 1, stop, b) := by
          refine ⟨hRpar, hpar_eq ▸ hpar_anc, fun heq => hps (hpar_eq.trans heq.symm),
            le_rfl, by omega, fun z hzp hsz hzne => ?_⟩
          have hz_u : T.IsAncestor z u :=
            T.isAncestor_trans (hpar_eq ▸ hzp) (T.isAncestor_parent u)
          have hzm := hmid z hz_u hsz hzne
          have hle_z := (rWeight_weaklyIncreasing hno D).ancestor_le hzp
          refine ⟨hzm.1, ?_⟩
          have h2 := hzm.2
          dsimp only [D] at hwt_u hle_z h2 ⊢
          rw [hwt_u] at h2; omega
        refine ⟨x₃, ((D.edge u hRu.1).dst, hu + (D.edge u hRu.1).label.length, 1, stop, b) :: rRest,
          (hex_a.seq (ExecWithin.branch_neg hc_n
            (hex_dp.seq (ExecWithin.branch_neg hc_p hex_rep)))).mono (by omega),
          fun a ha => (hx3out a ha).trans (congrFun (hx2bm.trans (hx2am.trans hx2m')) a),
          by
            have hrsp' := (hx3pres erRSp (by decide)).trans ((hx2bpres erRSp (by decide)).trans
              ((hx2a_ne erRSp (by decide)).trans ((hx2_get erRSp (by decide)).trans hxrsp)))
            simpa using hrsp',
          hx3stk, ⟨hb_lo, hb_lt, by dsimp only; omega, hrest_ord⟩,
          ⟨hb_lo, by dsimp only; omega, by dsimp only; omega, hrest_ord⟩,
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
  obtain ⟨x₃, rStk', hex3, hx3out, hx3rsp, hx3stk, hx3ord_lam, hx3ord_nxt, hx3val, hrem_eq,
    hx3pres⟩ := hstep_adv
  have hx3_get : ∀ r : Fin 1200, r ∈ erLSp :: enumKeepRegs → x₃.regs r = x.regs r := by
    intro r hr
    simp only [List.mem_cons, mem_enumKeepRegs_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> exact (hx3pres _ (by decide)).trans (hx2_get _ (by decide))
  have hx3dst : x₃.regs erDst = e.dst.val := (hx3pres _ (by decide)).trans hx2dst
  have hx3len : x₃.regs erELen = e.label.length := (hx3pres _ (by decide)).trans hx2len
  have hx3occ : x₃.regs erEOcc = e.occPos := (hx3pres _ (by decide)).trans hx2occ
  have hx3u : x₃.regs erU = u.val :=
    (hx3pres _ (by decide)).trans ((hx2pres _ (by decide)).trans hx1u)
  have hx3h : x₃.regs erH = hu :=
    (hx3pres _ (by decide)).trans ((hx2pres _ (by decide)).trans hx1h)
  have hx3sink : x₃.regs erSink = (sinkNode S sentinel).val :=
    (hx3_get erSink (by simp [mem_enumKeepRegs_iff])).trans hxsink
  have hx31 : x₃.regs erOne = 1 := (hx3_get erOne (by simp [mem_enumKeepRegs_iff])).trans hx1
  have hx32 : x₃.regs erTwo = 2 := (hx3_get erTwo (by simp [mem_enumKeepRegs_iff])).trans hx2
  have hx3sc : x₃.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr :=
    (hx3_get erScBase (by simp [mem_enumKeepRegs_iff])).trans hxsc
  have hx3rep : idx.Rep baseAddr x₃.mem := hrep.congr fun a ha1 ha2 =>
    hx3out a (by rcases hdisj_ist with h1 | h1 <;> [left; right] <;> omega)
  -- 3. Emit sink leaf or enter child subtree via enterRightCode w
  by_cases hds : e.dst = sinkNode S sentinel
  · have hc_s : (Cond.eq erDst erSink).Holds x₃ := by
      rw [Cond.holds_eq, hx3dst, hx3sink]; exact congrArg Fin.val hds
    have hocc_le : e.occPos + ((nodeLabel S sentinel u).length - hu) ≤ S.length := by
      have hst := rightEdge_step hno hRu hc
      have hmem : e.occPos ∈ occursPos S (nodeLabel S sentinel u) := by
        change ((rightEdgesFrom S sentinel u)[k]'hklt).occPos ∈ _
        rw [he_mk]; exact (hst.1 (by rw [← he_mk]; exact hds)).1
      have := (hRu.occursAt hmem).1; omega
    obtain ⟨y, hex4, hym, hyout, hyhas, hypres⟩ :=
      emitRightSinkEdgeCode_spec idx hidx_arena (hSlen.of_le (by omega)) hRu.1 hocc_le
        hx31 hx32 hx3sc hx3u hx3h hx3occ hx3rep
    refine ⟨y, rStk', [],
      (hex1.seq (hex2.seq (hex3.seq (ExecWithin.branch_pos hc_s hex4)))).mono (by omega),
      fun a ha1 _ => (congrFun hym a).trans
        (hx3out a (by rcases ha1 with h | h <;> [left; right] <;> omega)),
      hyhas, (hypres erRSp (by decide)).trans hx3rsp,
      (hypres erLSp (by decide)).trans ((hx3_get erLSp (by simp)).trans hxlsp),
      fun r hr => (hypres r (by
        simp only [mem_enumKeepRegs_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> decide)).trans (hx3_get r (by simp [hr])),
      by rw [hym]; exact hx3stk, enumStackRep_nil _ _ _,
      hx3ord_lam, hx3val, trivial, fun _ hm => by simp at hm, ?_⟩
    rw [hrem_eq, rEdgeOut_of_sink hds, hyout]
    simp only [List.flatMap_nil, List.nil_append, List.singleton_append]
    exact List.Perm.refl _
  · have hc_s : ¬ (Cond.eq erDst erSink).Holds x₃ := by
      rw [Cond.holds_eq, hx3dst, hx3sink]; intro h; exact hds (Fin.ext h)
    have hRdst : RightInv S sentinel P e.dst (hu + e.label.length) := by
      have hst := rightEdge_step hno hRu hc
      change RightInv S sentinel P ((rightEdgesFrom S sentinel u)[k]'hklt).dst
        (hu + ((rightEdgesFrom S sentinel u)[k]'hklt).label.length)
      rw [he_mk]; exact (hst.2 (by rw [← he_mk]; exact hds)).1
    have helen_le : e.label.length ≤ S.length + 1 := by
      have hlb := (rightEdge_label_bounds hno (List.getElem_mem hklt)).2.2.2 hds
      change ((rightEdgesFrom S sentinel u)[k]'hklt).label.length ≤ S.length + 1; omega
    have hf_hn : Fits w (hu + e.label.length) := hSlen.of_le (by omega)
    have hprep : ∃ x₄, ExecWithin (B := .standard) w
          (ram[ erU ← erDst; erH ← erH + erELen ]) x₃ x₄ 2 ∧
        x₄.mem = x₃.mem ∧ x₄.regs erU = e.dst.val ∧ x₄.regs erH = hu + e.label.length ∧
        (∀ r : Fin 1200, r ≠ erU → r ≠ erH → x₄.regs r = x₃.regs r) := by
      refine WP.exists_execWithin ?_
      wram_exec [hx3dst, hx3h, hx3len, hf_hn]
      exact ⟨rfl, by wram_simp, by wram_simp, fun r h1 h2 => by
        simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]⟩
    obtain ⟨x₄, hex4, hx4m, hx4u, hx4h, hx4pres⟩ := hprep
    obtain ⟨y, rStk'', lStk'', hex5, hy5out, hyhas, hyrsp, hylsp, hykeep, hyrstk, hylstk,
        hyrord, hyrval, hylord, hylval, hperm5⟩ :=
      enterRightCode_spec hw idx hSlen hidx_arena hst_arena hdisj_ist hRdst hx3ord_nxt hx3ord_lam
        hx3val
        ((hx4pres _ (by decide) (by decide)).trans
          ((hx3_get _ (by simp [mem_enumKeepRegs_iff])).trans hxb))
        ((hx4pres _ (by decide) (by decide)).trans hx31)
        ((hx4pres _ (by decide) (by decide)).trans hx32)
        ((hx4pres _ (by decide) (by decide)).trans
          ((hx3_get _ (by simp [mem_enumKeepRegs_iff])).trans hx3))
        ((hx4pres _ (by decide) (by decide)).trans hx3sc)
        ((hx4pres _ (by decide) (by decide)).trans hx3sink)
        ((hx4pres _ (by decide) (by decide)).trans
          ((hx3_get _ (by simp [mem_enumKeepRegs_iff])).trans hxlam))
        ((hx4pres _ (by decide) (by decide)).trans
          ((hx3_get _ (by simp [mem_enumKeepRegs_iff])).trans hxtgt))
        ((hx4pres _ (by decide) (by decide)).trans
          ((hx3_get _ (by simp [mem_enumKeepRegs_iff])).trans hxrsb))
        ((hx4pres _ (by decide) (by decide)).trans
          ((hx3_get _ (by simp [mem_enumKeepRegs_iff])).trans hxlsb))
        ((hx4pres _ (by decide) (by decide)).trans hx3rsp)
        ((hx4pres _ (by decide) (by decide)).trans ((hx3_get erLSp (by simp)).trans hxlsp))
        hx4u hx4h (by rw [hx4m]; exact hx3rep) (by rw [hx4m]; exact hx3stk)
    have hr'_le : rStk'.length ≤ lam := by have := hx3ord_lam.length_le; omega
    have hperm : ((u, hu, k, stop, b) :: rRest).flatMap (rEnumFrameOut hno P.length lam) |>.Perm
        (y.regs EnumReg.outPos ::
          (lStk''.flatMap (lEnumFrameOut hno lam) ++
            rStk''.flatMap (rEnumFrameOut hno P.length lam))) := by
      rw [hrem_eq, rEdgeOut_of_nonSink hds]; exact hperm5
    refine ⟨y, rStk'', lStk'', (hex1.seq (hex2.seq (hex3.seq (ExecWithin.branch_neg hc_s
        (hex4.seq hex5))))).mono (by omega),
      fun a ha1 ha2 => (hy5out a (by rcases ha1 with h | h <;> [left; right] <;> omega) ha2).trans
        ((congrFun hx4m a).trans
          (hx3out a (by rcases ha1 with h | h <;> [left; right] <;> omega))),
      hyhas, hyrsp, hylsp,
      fun r hr => (hykeep r hr).trans ((hx4pres r (by
        simp only [mem_enumKeepRegs_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> decide) (by
        simp only [mem_enumKeepRegs_iff] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;> decide)).trans (hx3_get r (by simp [hr]))),
      hyrstk, hylstk, hyrord, hyrval, hylord, hylval, hperm⟩

/-! ## Section 3: Header micro-program specs and `enumNextCode_spec` -/

private theorem loadEnumStateCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel m lam baseAddr statePtr : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    {st : EnumModelState S sentinel}
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr)
    (hxst : x.regs EnumReg.statePtr = statePtr)
    (hrep : idx.Rep baseAddr x.mem)
    (hsrep : EnumStateRep m lam statePtr st x.mem) :
    ∃ y, ExecWithin (B := .standard) w loadEnumStateCode x y 20 ∧
      y.mem = x.mem ∧
      y.regs EnumReg.base = baseAddr ∧ y.regs EnumReg.statePtr = statePtr ∧
      y.regs erZero = 0 ∧ y.regs erOne = 1 ∧ y.regs erTwo = 2 ∧ y.regs erThree = 3 ∧
      y.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr ∧
      y.regs erSink = (sinkNode S sentinel).val ∧
      y.regs erMode = x.mem statePtr ∧
      y.regs erLam = lam ∧ y.regs erTargetR = m + lam ∧
      y.regs erRSp = x.mem (statePtr + 5) ∧ y.regs erLSp = x.mem (statePtr + 6) ∧
      y.regs erRStkBase = statePtr + 16 ∧
      y.regs erLStkBase = statePtr + 16 + 5 * lam + 8 := by
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  have hf0 : Fits w 0 := fits_small_enum hw (by omega)
  have hf1 : Fits w 1 := fits_small_enum hw (by omega)
  have hf2 : Fits w 2 := fits_small_enum hw (by omega)
  have hf3 : Fits w 3 := fits_small_enum hw (by omega)
  have hf_sc1 : Fits w (scBase + 1) := hidx_arena.of_le (by omega)
  have hf_s3 : Fits w (statePtr + 3) := hst_arena.of_le (by omega)
  have hf_s4 : Fits w (statePtr + 3 + 1) := hst_arena.of_le (by omega)
  have hf_s5 : Fits w (statePtr + 3 + 1 + 1) := hst_arena.of_le (by omega)
  have hf_s6 : Fits w (statePtr + 3 + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hf_s7 : Fits w (statePtr + 3 + 1 + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hf_s8 : Fits w (statePtr + 3 + 1 + 1 + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hhdr0 : x.mem baseAddr = scBase := hrep.hdr0
  have hshdr1 : x.mem (scBase + 1) = (sinkNode S sentinel).val := hrep.scdawg_rep.hdr1
  have hlam : x.mem (statePtr + 3) = lam := hsrep.lam_rep
  have htgt : x.mem (statePtr + 3 + 1) = m + lam := by
    have h4 : statePtr + 3 + 1 = statePtr + 4 := by omega
    rw [h4]; exact hsrep.tgt_rep
  have hrsb : x.mem (statePtr + 3 + 1 + 1 + 1 + 1) = statePtr + 16 := by
    have h7 : statePtr + 3 + 1 + 1 + 1 + 1 = statePtr + 7 := by omega
    rw [h7]; exact hsrep.rsb_rep
  have hlsb : x.mem (statePtr + 3 + 1 + 1 + 1 + 1 + 1) = statePtr + 16 + 5 * lam + 8 := by
    have h8 : statePtr + 3 + 1 + 1 + 1 + 1 + 1 = statePtr + 8 := by omega
    rw [h8]; exact hsrep.lsb_rep
  have h5 : statePtr + 3 + 1 + 1 = statePtr + 5 := by omega
  have h6 : statePtr + 3 + 1 + 1 + 1 = statePtr + 6 := by omega
  refine WP.exists_execWithin ?_
  unfold loadEnumStateCode
  wram_exec [hf0, hf1, hf2, hf3, hxb, hhdr0, hf_sc1, hshdr1, hxst, hf_s3, hlam, hf_s4, htgt,
    hf_s5, hf_s6, hf_s7, hrsb, hf_s8, hlsb]
  exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxst], by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp [h5], by wram_simp [h6], by wram_simp, by wram_simp⟩

private theorem saveSpCode_spec {w : ℕ} (hw : 4 ≤ w)
    {lam statePtr rsp lsp : ℕ}
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    {x : Data 1200}
    (hxst : x.regs EnumReg.statePtr = statePtr)
    (hx1 : x.regs erOne = 1)
    (hxrsp : x.regs erRSp = rsp) (hxlsp : x.regs erLSp = lsp) :
    ∃ y, ExecWithin (B := .standard) w saveSpCode x y 5 ∧
      (∀ a, a ≠ statePtr + 5 → a ≠ statePtr + 6 → y.mem a = x.mem a) ∧
      y.mem (statePtr + 5) = rsp ∧ y.mem (statePtr + 6) = lsp ∧
      (∀ r : Fin 1200, r ≠ erTmp → y.regs r = x.regs r) := by
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  have hf5 : Fits w 5 := fits_small_enum hw (by omega)
  have hf_s5 : Fits w (statePtr + 5) := hst_arena.of_le (by omega)
  have hf_s6 : Fits w (statePtr + 5 + 1) := hst_arena.of_le (by omega)
  have h6 : statePtr + 5 + 1 = statePtr + 6 := by omega
  refine WP.exists_execWithin ?_
  unfold saveSpCode
  wram_exec [hf5, hxst, hf_s5, hxrsp, hx1, hf_s6, hxlsp]
  exact ⟨fun a h5 h6' => by
      simp [Data.write, Data.set, h6, Function.update_of_ne h6', Function.update_of_ne h5],
    by simp [Data.write, Data.set, h6],
    by simp [Data.write, Data.set, h6],
    fun r hr => by simp [Data.set_regs, Data.write, Function.update_of_ne hr]⟩

private theorem mode1Code_spec {w : ℕ}
    {lam statePtr p₀ : ℕ}
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    {x : Data 1200}
    (hxst : x.regs EnumReg.statePtr = statePtr)
    (hx0 : x.regs erZero = 0) (hx1 : x.regs erOne = 1)
    (hp₀ : x.mem (statePtr + 1) = p₀) :
    ∃ y, ExecWithin (B := .standard) w mode1Code x y 4 ∧
      (∀ a, a ≠ statePtr → y.mem a = x.mem a) ∧
      y.mem statePtr = 0 ∧
      y.regs EnumReg.outPos = p₀ ∧ y.regs EnumReg.hasNext = 1 ∧
      (∀ r : Fin 1200, r ∉ ([erTmp, EnumReg.outPos, EnumReg.hasNext] : List (Fin 1200)) →
        y.regs r = x.regs r) := by
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  have hf_s1 : Fits w (statePtr + 1) := hst_arena.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold mode1Code
  wram_exec [hxst, hx1, hf_s1, hp₀, hx0]
  refine ⟨fun a ha => by simp [Data.write, Data.set, Function.update_of_ne ha],
    by simp [Data.write, Data.set], by wram_simp, by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Data.write, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2]

private theorem loadPendingCode_spec {w : ℕ}
    {lam statePtr uVal hVal : ℕ}
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    {x : Data 1200}
    (hxst : x.regs EnumReg.statePtr = statePtr)
    (hx1 : x.regs erOne = 1)
    (hmu : x.mem (statePtr + 1) = uVal) (hmh : x.mem (statePtr + 2) = hVal) :
    ∃ y, ExecWithin (B := .standard) w loadPendingCode x y 4 ∧
      y.mem = x.mem ∧ y.regs erU = uVal ∧ y.regs erH = hVal ∧
      (∀ r : Fin 1200, r ∉ ([erTmp, erU, erH] : List (Fin 1200)) → y.regs r = x.regs r) := by
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  have hf_s1 : Fits w (statePtr + 1) := hst_arena.of_le (by omega)
  have hf_s2 : Fits w (statePtr + 1 + 1) := hst_arena.of_le (by omega)
  have hmh' : x.mem (statePtr + 1 + 1) = hVal := by
    have h2 : statePtr + 1 + 1 = statePtr + 2 := by omega
    rw [h2]; exact hmh
  refine WP.exists_execWithin ?_
  unfold loadPendingCode
  wram_exec [hxst, hx1, hf_s1, hmu, hf_s2, hmh']
  refine ⟨rfl, by wram_simp, by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2]

/-- **Complete `O(1 + log log(λ + 2))` worst-case-delay specification of `enumNextCode w`**
(`arXiv:2606.31030`, Section 4, Theorem 2, `main.tex:523-566`): given any valid persistent
enumerator state `st` represented at `statePtr`, executes in
`≤ 26000600 + 320 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)` instructions, writes ONLY inside
`[statePtr, statePtr + enumStateSize lam)`, preserves `EnumReg.base`, `EnumReg.statePtr`, and
`idx.Rep baseAddr`, produces a valid successor state `st'` with `EnumStateRep`, and either signals
exhaustion (`hasNext = 0`, `st' = .done`) when `st.remOut = []`, or yields one occurrence
`y.regs EnumReg.outPos` (`hasNext = 1`) with `(st.remOut).Perm (outPos :: st'.remOut)`. -/
theorem enumNextCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel lam baseAddr statePtr : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hSlen : Fits w (P.length + lam + S.length + 2))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    (hdisj_ist : baseAddr + idx.span ≤ statePtr ∨ statePtr + enumStateSize lam ≤ baseAddr)
    {st : EnumModelState S sentinel}
    (hst_val : st.Valid hno P lam)
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr)
    (hxst : x.regs EnumReg.statePtr = statePtr)
    (hrep : idx.Rep baseAddr x.mem)
    (hsrep : EnumStateRep P.length lam statePtr st x.mem) :
    ∃ (y : Data 1200) (st' : EnumModelState S sentinel),
      ExecWithin w (enumNextCode w) x y
        (26000600 + 320 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)) ∧
      (∀ a, a < statePtr ∨ statePtr + enumStateSize lam ≤ a → y.mem a = x.mem a) ∧
      y.regs EnumReg.base = baseAddr ∧
      y.regs EnumReg.statePtr = statePtr ∧
      idx.Rep baseAddr y.mem ∧
      EnumStateRep P.length lam statePtr st' y.mem ∧
      st'.Valid hno P lam ∧
      (st.remOut hno P.length lam = [] →
        y.regs EnumReg.hasNext = 0 ∧ st' = .done) ∧
      (st.remOut hno P.length lam ≠ [] →
        y.regs EnumReg.hasNext = 1 ∧
        (st.remOut hno P.length lam).Perm
          (y.regs EnumReg.outPos :: st'.remOut hno P.length lam)) := by
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  obtain ⟨x₁, hex1, hx1m, hx1b, hx1st, hx10, hx11, hx12, hx13, hx1sc, hx1sink, hx1mode, hx1lam,
    hx1tgt, hx1rsp, hx1lsp, hx1rsb, hx1lsb⟩ :=
    loadEnumStateCode_spec hw idx hidx_arena hst_arena hxb hxst hrep hsrep
  have hx1rep : idx.Rep baseAddr x₁.mem := by rw [hx1m]; exact hrep
  cases st with
  | done =>
    have hmode0 : x₁.regs erMode = 0 := hx1mode.trans hsrep.mode_rep
    have hc0 : (Cond.eq erMode erZero).Holds x₁ := by rw [Cond.holds_eq, hmode0, hx10]
    let y := x₁.set EnumReg.hasNext 0
    have hex2 : ExecWithin (B := .standard) w (ram[ EnumReg.hasNext ← erZero ]) x₁ y 1 := by
      simpa [y, hx10] using
        ExecWithin.copy (B := .standard) (w := w) (d := EnumReg.hasNext) (s := erZero) (x := x₁)
    have hym : y.mem = x.mem := hx1m
    refine ⟨y, .done, (hex1.seq (ExecWithin.branch_pos hc0 hex2)).mono (by omega),
      fun a _ => congrFun hym a,
      by simp [y, Data.set_regs, Function.update_of_ne (by decide : EnumReg.base ≠ EnumReg.hasNext),
        hx1b],
      by simp [y, Data.set_regs,
        Function.update_of_ne (by decide : EnumReg.statePtr ≠ EnumReg.hasNext), hx1st],
      by rw [hym]; exact hrep, by rw [hym]; exact hsrep, trivial,
      fun _ => ⟨by simp [y, Data.set_regs], rfl⟩,
      fun hne => absurd rfl hne⟩
  | unique p₀ =>
    have hmode1 : x₁.regs erMode = 1 := hx1mode.trans hsrep.mode_rep.1
    have hc0 : ¬ (Cond.eq erMode erZero).Holds x₁ := by rw [Cond.holds_eq, hmode1, hx10]; omega
    have hc1 : (Cond.eq erMode erOne).Holds x₁ := by rw [Cond.holds_eq, hmode1, hx11]
    obtain ⟨y, hex2, hyout, hym0, hyoutpos, hyhas, hypres⟩ :=
      mode1Code_spec (p₀ := p₀) hst_arena hx1st hx10 hx11 (by rw [hx1m]; exact hsrep.mode_rep.2)
    have hym_out : ∀ a, a < statePtr ∨ statePtr + enumStateSize lam ≤ a → y.mem a = x.mem a :=
      fun a ha => (hyout a (by omega)).trans (congrFun hx1m a)
    have hyrep : idx.Rep baseAddr y.mem := hrep.congr fun a ha1 ha2 =>
      hym_out a (by rcases hdisj_ist with h1 | h1 <;> [left; right] <;> omega)
    have hysrep : EnumStateRep (S := S) (sentinel := sentinel) P.length lam statePtr .done y.mem :=
      ⟨(hyout _ (by omega)).trans (hx1m ▸ hsrep.lam_rep),
       (hyout _ (by omega)).trans (hx1m ▸ hsrep.tgt_rep),
       (hyout _ (by omega)).trans (hx1m ▸ hsrep.rsb_rep),
       (hyout _ (by omega)).trans (hx1m ▸ hsrep.lsb_rep), hym0⟩
    refine ⟨y, .done,
      (hex1.seq (ExecWithin.branch_neg hc0 (ExecWithin.branch_pos hc1 hex2))).mono (by omega),
      hym_out, (hypres _ (by decide)).trans hx1b, (hypres _ (by decide)).trans hx1st,
      hyrep, hysrep, trivial,
      fun hn => by simp [EnumModelState.remOut_unique] at hn,
      fun _ => ⟨hyhas, by simp [EnumModelState.remOut_unique, EnumModelState.remOut_done,
        hyoutpos]⟩⟩
  | pending u h =>
    have hm := hsrep.mode_rep
    have hmode2 : x₁.regs erMode = 2 := hx1mode.trans hm.1
    have hc0 : ¬ (Cond.eq erMode erZero).Holds x₁ := by rw [Cond.holds_eq, hmode2, hx10]; omega
    have hc1 : ¬ (Cond.eq erMode erOne).Holds x₁ := by rw [Cond.holds_eq, hmode2, hx11]; omega
    have hc2 : (Cond.eq erMode erTwo).Holds x₁ := by rw [Cond.holds_eq, hmode2, hx12]
    obtain ⟨x₂, hex2, hx2m, hx2u, hx2h, hx2pres⟩ :=
      loadPendingCode_spec (uVal := u.val) (hVal := h) hst_arena hx1st hx11
        (by rw [hx1m]; exact hm.2.1) (by rw [hx1m]; exact hm.2.2.1)
    obtain ⟨x₃, rStk', lStk', hex3, hx3out, hx3has, hx3rsp, hx3lsp, hx3keep, hx3rstk, hx3lstk,
        hx3rord, hx3rval, hx3lord, hx3lval, hperm3⟩ :=
      enterRightCode_spec hw idx hSlen hidx_arena hst_arena hdisj_ist (rStk := []) hst_val
        trivial trivial (fun _ h => by simp at h)
        ((hx2pres _ (by decide)).trans hx1b)
        ((hx2pres _ (by decide)).trans hx11)
        ((hx2pres _ (by decide)).trans hx12)
        ((hx2pres _ (by decide)).trans hx13)
        ((hx2pres _ (by decide)).trans hx1sc)
        ((hx2pres _ (by decide)).trans hx1sink)
        ((hx2pres _ (by decide)).trans hx1lam)
        ((hx2pres _ (by decide)).trans hx1tgt)
        ((hx2pres _ (by decide)).trans hx1rsb)
        ((hx2pres _ (by decide)).trans hx1lsb)
        ((hx2pres _ (by decide)).trans (hx1rsp.trans hm.2.2.2.1))
        ((hx2pres _ (by decide)).trans (hx1lsp.trans hm.2.2.2.2))
        hx2u hx2h (by rw [hx2m]; exact hx1rep) (enumStackRep_nil _ _ _)
    have hx3st : x₃.regs EnumReg.statePtr = statePtr :=
      (hx3keep _ (by simp [mem_enumKeepRegs_iff])).trans ((hx2pres _ (by decide)).trans hx1st)
    have hx33 : x₃.regs erThree = 3 :=
      (hx3keep _ (by simp [mem_enumKeepRegs_iff])).trans ((hx2pres _ (by decide)).trans hx13)
    have hx31 : x₃.regs erOne = 1 :=
      (hx3keep _ (by simp [mem_enumKeepRegs_iff])).trans ((hx2pres _ (by decide)).trans hx11)
    let x₄ := x₃.write statePtr 3
    have hex4 : ExecWithin (B := .standard) w (ram[ *EnumReg.statePtr ← erThree ]) x₃ x₄ 1 := by
      simpa [x₄, hx3st, hx33] using
        ExecWithin.store (B := .standard) (w := w) (a := EnumReg.statePtr) (s := erThree) (x := x₃)
    obtain ⟨y, hex5, hy5out, hym5, hym6, hy5pres⟩ :=
      saveSpCode_spec hw hst_arena (x := x₄) hx3st hx31 hx3rsp hx3lsp
    have hym_out : ∀ a, a < statePtr ∨ statePtr + enumStateSize lam ≤ a → y.mem a = x.mem a := by
      intro a ha
      have ha5 : a ≠ statePtr + 5 := by omega
      have ha6 : a ≠ statePtr + 6 := by omega
      have ha0 : a ≠ statePtr := by omega
      have h1 := hy5out a ha5 ha6
      have h2 : x₄.mem a = x₃.mem a := by simp [x₄, Data.write, Function.update_of_ne ha0]
      have h3 := hx3out a (by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; omega)
        (by omega)
      exact h1.trans (h2.trans (h3.trans (congrFun (hx2m.trans hx1m) a)))
    have hym_hdr : ∀ a, statePtr + 1 ≤ a → a < statePtr + 16 → a ≠ statePtr + 5 →
        a ≠ statePtr + 6 → y.mem a = x.mem a := by
      intro a ha1 ha2 ha5 ha6
      have ha0 : a ≠ statePtr := by omega
      have h1 := hy5out a ha5 ha6
      have h2 : x₄.mem a = x₃.mem a := by simp [x₄, Data.write, Function.update_of_ne ha0]
      have h3 := hx3out a (Or.inl (by omega)) (Or.inl (by omega))
      exact h1.trans (h2.trans (h3.trans (congrFun (hx2m.trans hx1m) a)))
    have hr'_le : rStk'.length ≤ lam := by have := hx3rord.length_le; omega
    have hl'_le : lStk'.length ≤ lam := by have := hx3lord.length_le; omega
    have hysrep : EnumStateRep P.length lam statePtr (.active rStk' lStk') y.mem := by
      refine ⟨(hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hsrep.lam_rep,
        (hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hsrep.tgt_rep,
        (hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hsrep.rsb_rep,
        (hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hsrep.lsb_rep,
        ?_, hym5, hym6,
        enumStackRep_congr hx3rstk fun a ha1 ha2 =>
          (hy5out a (by omega) (by omega)).trans
            (by simp [x₄, Data.write, Function.update_of_ne (by omega : a ≠ statePtr)]),
        enumStackRep_congr hx3lstk fun a ha1 ha2 =>
          (hy5out a (by omega) (by omega)).trans
            (by simp [x₄, Data.write, Function.update_of_ne (by omega : a ≠ statePtr)])⟩
      rw [hy5out statePtr (by omega) (by omega)]; simp [x₄, Data.write]
    have hyrep : idx.Rep baseAddr y.mem := hrep.congr fun a ha1 ha2 =>
      hym_out a (by rcases hdisj_ist with h1 | h1 <;> [left; right] <;> omega)
    have hyout : y.regs EnumReg.outPos = x₃.regs EnumReg.outPos := hy5pres _ (by decide)
    have hperm : (EnumModelState.remOut hno P.length lam (.pending u h)).Perm
        (y.regs EnumReg.outPos ::
          EnumModelState.remOut hno P.length lam (.active rStk' lStk')) := by
      simp only [EnumModelState.remOut_pending, EnumModelState.remOut_active, hyout]
      simpa only [List.flatMap_nil, List.append_nil] using hperm3
    refine ⟨y, .active rStk' lStk',
      (hex1.seq (ExecWithin.branch_neg hc0 (ExecWithin.branch_neg hc1
        (ExecWithin.branch_pos hc2 (hex2.seq (hex3.seq (hex4.seq hex5))))))).mono (by omega),
      hym_out,
      (hy5pres _ (by decide)).trans
        ((hx3keep _ (by simp [mem_enumKeepRegs_iff])).trans ((hx2pres _ (by decide)).trans hx1b)),
      (hy5pres _ (by decide)).trans hx3st,
      hyrep, hysrep, ⟨hx3rord, hx3rval, hx3lord, hx3lval⟩,
      fun hn => by have := hperm.length_eq; rw [hn] at this; simp at this,
      fun _ => ⟨(hy5pres _ (by decide)).trans hx3has, hperm⟩⟩
  | active rStk lStk =>
    have hm := hsrep.mode_rep
    obtain ⟨hrOrd, hrVal, hlOrd, hlVal⟩ := hst_val
    have hmode3 : x₁.regs erMode = 3 := hx1mode.trans hm.1
    have hc0 : ¬ (Cond.eq erMode erZero).Holds x₁ := by rw [Cond.holds_eq, hmode3, hx10]; omega
    have hc1 : ¬ (Cond.eq erMode erOne).Holds x₁ := by rw [Cond.holds_eq, hmode3, hx11]; omega
    have hc2 : ¬ (Cond.eq erMode erTwo).Holds x₁ := by rw [Cond.holds_eq, hmode3, hx12]; omega
    have hx1rsp' : x₁.regs erRSp = rStk.length := hx1rsp.trans hm.2.1
    have hx1lsp' : x₁.regs erLSp = lStk.length := hx1lsp.trans hm.2.2.1
    have hr_le : rStk.length ≤ lam := by have := hrOrd.length_le; omega
    have hl_le : lStk.length ≤ lam := by have := hlOrd.length_le; omega
    cases lStk with
    | cons lf lRest =>
      have hcl : (Cond.lt erZero erLSp).Holds x₁ := by
        rw [Cond.holds_lt, hx10, hx1lsp']; simp
      obtain ⟨x₂, lStk', hex2, hx2out, hx2has, hx2lsp, hx2rsp, hx2keep, hx2lstk, hx2lord, hx2lval,
          hpermL⟩ :=
        stepLeftStkCode_spec hw idx hSlen hidx_arena hst_arena hdisj_ist hlOrd hlVal
          hx1b hx11 hx12 hx13 hx1sc hx1sink hx1lam hx1lsb (by simpa using hx1lsp')
          hx1rep (by rw [hx1m]; exact hm.2.2.2.2)
      have hx2st : x₂.regs EnumReg.statePtr = statePtr :=
        (hx2keep _ (by simp [mem_enumKeepRegs_iff])).trans hx1st
      have hx21 : x₂.regs erOne = 1 := (hx2keep _ (by simp [mem_enumKeepRegs_iff])).trans hx11
      obtain ⟨y, hex3, hy3out, hym5, hym6, hy3pres⟩ :=
        saveSpCode_spec hw hst_arena hx2st hx21 (hx2rsp.trans hx1rsp') hx2lsp
      have hym_out : ∀ a, a < statePtr ∨ statePtr + enumStateSize lam ≤ a → y.mem a = x.mem a :=
        fun a ha => (hy3out a (by omega) (by omega)).trans
          ((hx2out a (by rcases ha with h | h <;> [left; right] <;> omega)).trans (congrFun hx1m a))
      have hym_hdr : ∀ a, statePtr ≤ a → a < statePtr + 16 → a ≠ statePtr + 5 →
          a ≠ statePtr + 6 → y.mem a = x.mem a := fun a ha1 ha2 ha5 ha6 =>
        (hy3out a ha5 ha6).trans ((hx2out a (Or.inl (by omega))).trans (congrFun hx1m a))
      have hysrep : EnumStateRep P.length lam statePtr (.active rStk lStk') y.mem :=
        ⟨(hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hsrep.lam_rep,
         (hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hsrep.tgt_rep,
         (hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hsrep.rsb_rep,
         (hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hsrep.lsb_rep,
         (hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hm.1, hym5, hym6,
         enumStackRep_congr hm.2.2.2.1 fun a ha1 ha2 =>
           (hy3out a (by omega) (by omega)).trans
             ((hx2out a (Or.inl (by omega))).trans (congrFun hx1m a)),
         enumStackRep_congr hx2lstk fun a ha1 ha2 => hy3out a (by omega) (by omega)⟩
      have hyrep : idx.Rep baseAddr y.mem := hrep.congr fun a ha1 ha2 =>
        hym_out a (by rcases hdisj_ist with h1 | h1 <;> [left; right] <;> omega)
      have hyout : y.regs EnumReg.outPos = x₂.regs EnumReg.outPos := hy3pres _ (by decide)
      have hperm : (EnumModelState.remOut hno P.length lam (.active rStk (lf :: lRest))).Perm
          (y.regs EnumReg.outPos ::
            EnumModelState.remOut hno P.length lam (.active rStk lStk')) := by
        simp only [EnumModelState.remOut_active, hyout, ← List.cons_append]
        exact hpermL.append_right _
      refine ⟨y, .active rStk lStk',
        (hex1.seq (ExecWithin.branch_neg hc0 (ExecWithin.branch_neg hc1
          (ExecWithin.branch_neg hc2 (ExecWithin.branch_pos hcl (hex2.seq hex3)))))).mono
          (by omega),
        hym_out,
        (hy3pres _ (by decide)).trans ((hx2keep _ (by simp [mem_enumKeepRegs_iff])).trans hx1b),
        (hy3pres _ (by decide)).trans hx2st,
        hyrep, hysrep, ⟨hrOrd, hrVal, hx2lord, hx2lval⟩,
        fun hn => by have := hperm.length_eq; rw [hn] at this; simp at this,
        fun _ => ⟨(hy3pres _ (by decide)).trans hx2has, hperm⟩⟩
    | nil =>
      have hcl : ¬ (Cond.lt erZero erLSp).Holds x₁ := by
        rw [Cond.holds_lt, hx10, hx1lsp']; simp
      cases rStk with
      | cons rf rRest =>
        have hcr : (Cond.lt erZero erRSp).Holds x₁ := by
          rw [Cond.holds_lt, hx10, hx1rsp']; simp
        obtain ⟨x₂, rStk', lStk', hex2, hx2out, hx2has, hx2rsp, hx2lsp, hx2keep, hx2rstk, hx2lstk,
            hx2rord, hx2rval, hx2lord, hx2lval, hpermR⟩ :=
          stepRightStkCode_spec hw idx hSlen hidx_arena hst_arena hdisj_ist hrOrd hrVal
            hx1b hx11 hx12 hx13 hx1sc hx1sink hx1lam hx1tgt hx1rsb hx1lsb
            (by simpa using hx1rsp') (by simpa using hx1lsp')
            hx1rep (by rw [hx1m]; exact hm.2.2.2.1)
        have hx2st : x₂.regs EnumReg.statePtr = statePtr :=
          (hx2keep _ (by simp [mem_enumKeepRegs_iff])).trans hx1st
        have hx21 : x₂.regs erOne = 1 := (hx2keep _ (by simp [mem_enumKeepRegs_iff])).trans hx11
        obtain ⟨y, hex3, hy3out, hym5, hym6, hy3pres⟩ :=
          saveSpCode_spec hw hst_arena hx2st hx21 hx2rsp hx2lsp
        have hym_out : ∀ a, a < statePtr ∨ statePtr + enumStateSize lam ≤ a →
            y.mem a = x.mem a := fun a ha =>
          (hy3out a (by omega) (by omega)).trans
            ((hx2out a (by rcases ha with h | h <;> [left; right] <;> omega)
              (by rcases ha with h | h <;> [left; right] <;> omega)).trans (congrFun hx1m a))
        have hym_hdr : ∀ a, statePtr ≤ a → a < statePtr + 16 → a ≠ statePtr + 5 →
            a ≠ statePtr + 6 → y.mem a = x.mem a := fun a ha1 ha2 ha5 ha6 =>
          (hy3out a ha5 ha6).trans
            ((hx2out a (Or.inl (by omega)) (Or.inl (by omega))).trans (congrFun hx1m a))
        have hysrep : EnumStateRep P.length lam statePtr (.active rStk' lStk') y.mem :=
          ⟨(hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hsrep.lam_rep,
           (hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hsrep.tgt_rep,
           (hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hsrep.rsb_rep,
           (hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hsrep.lsb_rep,
           (hym_hdr _ (by omega) (by omega) (by omega) (by omega)).trans hm.1, hym5, hym6,
           enumStackRep_congr hx2rstk fun a ha1 ha2 => hy3out a (by omega) (by omega),
           enumStackRep_congr hx2lstk fun a ha1 ha2 => hy3out a (by omega) (by omega)⟩
        have hyrep : idx.Rep baseAddr y.mem := hrep.congr fun a ha1 ha2 =>
          hym_out a (by rcases hdisj_ist with h1 | h1 <;> [left; right] <;> omega)
        have hyout : y.regs EnumReg.outPos = x₂.regs EnumReg.outPos := hy3pres _ (by decide)
        have hperm : (EnumModelState.remOut hno P.length lam (.active (rf :: rRest) [])).Perm
            (y.regs EnumReg.outPos ::
              EnumModelState.remOut hno P.length lam (.active rStk' lStk')) := by
          simp only [EnumModelState.remOut_active, List.flatMap_nil, List.nil_append, hyout]
          exact hpermR
        refine ⟨y, .active rStk' lStk',
          (hex1.seq (ExecWithin.branch_neg hc0 (ExecWithin.branch_neg hc1
            (ExecWithin.branch_neg hc2 (ExecWithin.branch_neg hcl
              (ExecWithin.branch_pos hcr (hex2.seq hex3))))))).mono (by omega),
          hym_out,
          (hy3pres _ (by decide)).trans ((hx2keep _ (by simp [mem_enumKeepRegs_iff])).trans hx1b),
          (hy3pres _ (by decide)).trans hx2st,
          hyrep, hysrep, ⟨hx2rord, hx2rval, hx2lord, hx2lval⟩,
          fun hn => by have := hperm.length_eq; rw [hn] at this; simp at this,
          fun _ => ⟨(hy3pres _ (by decide)).trans hx2has, hperm⟩⟩
      | nil =>
        have hcr : ¬ (Cond.lt erZero erRSp).Holds x₁ := by
          rw [Cond.holds_lt, hx10, hx1rsp']; simp
        have hfin : ∃ y, ExecWithin (B := .standard) w
              (ram[ *EnumReg.statePtr ← erZero; EnumReg.hasNext ← erZero ]) x₁ y 2 ∧
            (∀ a, a ≠ statePtr → y.mem a = x₁.mem a) ∧ y.mem statePtr = 0 ∧
            y.regs EnumReg.hasNext = 0 ∧
            (∀ r : Fin 1200, r ≠ EnumReg.hasNext → y.regs r = x₁.regs r) := by
          refine WP.exists_execWithin ?_
          wram_exec [hx1st, hx10]
          exact ⟨fun a ha => by simp [Data.write, Data.set, Function.update_of_ne ha],
            by simp [Data.write, Data.set], by wram_simp,
            fun r hr => by simp [Data.set_regs, Data.write, Function.update_of_ne hr]⟩
        obtain ⟨y, hex2, hy2out, hym0, hyhas, hy2pres⟩ := hfin
        have hym_out : ∀ a, a < statePtr ∨ statePtr + enumStateSize lam ≤ a →
            y.mem a = x.mem a := fun a ha => (hy2out a (by omega)).trans (congrFun hx1m a)
        have hyrep : idx.Rep baseAddr y.mem := hrep.congr fun a ha1 ha2 =>
          hym_out a (by rcases hdisj_ist with h1 | h1 <;> [left; right] <;> omega)
        have hysrep : EnumStateRep (S := S) (sentinel := sentinel) P.length lam statePtr .done
            y.mem :=
          ⟨(hy2out _ (by omega)).trans (hx1m ▸ hsrep.lam_rep),
           (hy2out _ (by omega)).trans (hx1m ▸ hsrep.tgt_rep),
           (hy2out _ (by omega)).trans (hx1m ▸ hsrep.rsb_rep),
           (hy2out _ (by omega)).trans (hx1m ▸ hsrep.lsb_rep), hym0⟩
        refine ⟨y, .done,
          (hex1.seq (ExecWithin.branch_neg hc0 (ExecWithin.branch_neg hc1
            (ExecWithin.branch_neg hc2 (ExecWithin.branch_neg hcl
              (ExecWithin.branch_neg hcr hex2)))))).mono (by omega),
          hym_out, (hy2pres _ (by decide)).trans hx1b, (hy2pres _ (by decide)).trans hx1st,
          hyrep, hysrep, trivial,
          fun _ => ⟨hyhas, rfl⟩,
          fun hne => absurd (by simp [EnumModelState.remOut_active]) hne⟩

end Papers.arxiv_2606_31030.Enumerator
