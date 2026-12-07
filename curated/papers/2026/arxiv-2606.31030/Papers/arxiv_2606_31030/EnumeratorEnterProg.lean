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

public import Papers.arxiv_2606_31030.EnumeratorLeftEnter
import CslibFrontier.Tactic.WramOmega

/-!
# Worst-Case `O(log log λ)` Right-Tree Frontier Entry (`enterRightCode`, Section 4)

This module implements Algorithm 2's right-enumerator-tree weighted-ancestor jump entry subroutine
`enterRightCode w` (`arXiv:2606.31030`, Section 4, `main.tex:523-566`): given a right-context locus
`(u, h)` on `𝒯` with `lStk = []`, it executes at most one Theorem 3 weighted-ancestor query on
`rWA` plus at most one `enterLeftCode w` call (`O(1 + log log(λ + 2))` time), pushes at most one
right frame and one left frame, and yields the first contextual occurrence into `EnumReg.outPos`.

## Main definitions

* `Papers.arxiv_2606_31030.Enumerator.enterRightCode`: right-tree WA-jump entry program.

## Main results

* `Papers.arxiv_2606_31030.Enumerator.enterRightCode_spec`: exact `List.Perm` & `O(log log λ)`
  specification of `enterRightCode w`.
-/

public section

namespace Papers.arxiv_2606_31030.Enumerator

open Cslib.WordRAM
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.CDAWGGrammar
open Papers.arxiv_2606_31030.Contextual

/-! ## Section 1: Micro-programs for `enterRightCode` -/

private def pushRightEnumFrameCode : Code .standard 1200 :=
  ram[
    erTmp3 ← #4; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erU; erCurIdx ← *erTmp3;
    erTmp3 ← erTmp3 + erOne; erEndIdx ← *erTmp3;
    erCurIdx ← erCurIdx + erOne;
    erTmp ← erRSp + erRSp;
    erTmp ← erTmp + erTmp;
    erTmp ← erTmp + erRSp;
    erTmp ← erRStkBase + erTmp;
    *erTmp ← erU;
    erTmp ← erTmp + erOne; *erTmp ← erH;
    erTmp ← erTmp + erOne; *erTmp ← erCurIdx;
    erTmp ← erTmp + erOne; *erTmp ← erEndIdx;
    erTmp ← erTmp + erOne; *erTmp ← erStar;
    erRSp ← erRSp + erOne
  ]

private def prepRightJumpCode : Code .standard 1200 :=
  ram[
    erTmp ← erTargetR - erH;
    erTmp3 ← EnumReg.base + erThree; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erU; erTmp2 ← *erTmp3
  ]

private def prepRightWaCode : Code .standard 1200 :=
  ram[
    erWaTarget ← erTmp2 - erTmp;
    erTmp3 ← EnumReg.base + erOne; erWaBase ← *erTmp3;
    erWaNode ← erU
  ]

private def emitRightJumpSinkCode : Code .standard 1200 :=
  ram[
    erTmp3 ← #4; erTmp3 ← EnumReg.base + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erU; erTmp4 ← *erTmp3;
    erTmp3 ← EnumReg.base + erThree; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erTmp4; erTmp3 ← *erTmp3;
    erTmp2 ← erTmp2 - erTmp3;
    erTmp2 ← erH + erTmp2;
    erTmp3 ← erScBase + erTwo; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erTmp4; erTmp3 ← *erTmp3;
    erTmp2 ← erTmp3 - erTmp2;
    erTmp3 ← #4; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erTmp4; erTmp3 ← *erTmp3;
    erTmp4 ← #7; erTmp4 ← erScBase + erTmp4; erTmp4 ← *erTmp4;
    erTmp4 ← erTmp4 + erTmp3; erTmp4 ← *erTmp4;
    EnumReg.outPos ← erTmp4 + erTmp2;
    EnumReg.hasNext ← erOne
  ]

private def prepRightToLeftJumpCode : Code .standard 1200 :=
  ram[
    erTmp3 ← EnumReg.base + erThree; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erStar; erTmp3 ← *erTmp3;
    erTmp2 ← erTmp2 - erTmp3;
    erTmp2 ← erH + erTmp2;
    erTmp3 ← erScBase + erTwo; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erStar; erTmp3 ← *erTmp3;
    erHp ← erTmp3 - erTmp2;
    erV ← erStar
  ]

private def prepRightToLeftBaseCode : Code .standard 1200 :=
  ram[
    erTmp3 ← erScBase + erTwo; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erU; erTmp3 ← *erTmp3;
    erHp ← erTmp3 - erH;
    erV ← erU
  ]

/-- **Right-tree WA-jump entry program** (`main.tex:528-560`): given `(erU = u, erH = h)` with
`RightInv`, `EnumStackOrdered P.length h rStk`, and `lStk = []`, executes at most one Theorem 3
weighted-ancestor query on `rWA` plus at most one `enterLeftCode w` call, pushes at most one right
frame and one left frame, and yields the first contextual occurrence into `EnumReg.outPos`. -/
def enterRightCode (w : ℕ) : Code .standard 1200 :=
  .branch (.lt erH erTargetR)
    (.seq prepRightJumpCode <|
     .seq (.branch (.lt erTmp2 erTmp)
       (ram[ erStar ← erSink ])
       (.seq prepRightWaCode (.seq (callWA w) (ram[ erStar ← erWaAns ])))) <|
     .seq pushRightEnumFrameCode <|
     .branch (.eq erStar erSink)
       emitRightJumpSinkCode
       (.seq prepRightToLeftJumpCode (enterLeftCode w)))
    (.seq prepRightToLeftBaseCode (enterLeftCode w))

/-! ## Section 2: Micro-program specs and `enterRightCode_spec` -/

private theorem pushRightEnumFrameCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel lam baseAddr statePtr : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    {rStk : List (EnumFrame (numNodes S sentinel))}
    {u stop : Fin (numNodes S sentinel)} {h b : ℕ}
    (hu_ns : u ≠ sinkNode S sentinel) (hlen : rStk.length + 1 ≤ lam)
    {x : Data 1200}
    (hx1 : x.regs erOne = 1)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxrsb : x.regs erRStkBase = statePtr + 16)
    (hxrsp : x.regs erRSp = rStk.length)
    (hxu : x.regs erU = u.val) (hxh : x.regs erH = h) (hxst : x.regs erStar = stop.val)
    (hrep : idx.Rep baseAddr x.mem)
    (hstk : EnumStackRep (rCsrStart S sentinel) (statePtr + 16) rStk x.mem) :
    let rStkBase := statePtr + 16
    ∃ y, ExecWithin (B := .standard) w pushRightEnumFrameCode x y 23 ∧
      (∀ a, a < rStkBase + 5 * rStk.length ∨ rStkBase + 5 * rStk.length + 5 ≤ a →
        y.mem a = x.mem a) ∧
      EnumStackRep (rCsrStart S sentinel) rStkBase ((u, h, 1, stop, b) :: rStk) y.mem ∧
      y.regs erRSp = rStk.length + 1 ∧
      (∀ r : Fin 1200, r ∉ ([erTmp, erTmp3, erCurIdx, erEndIdx, erRSp] : List (Fin 1200)) →
        y.regs r = x.regs r) := by
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  set rStkBase := statePtr + 16
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  have hul := u.isLt
  have hdeg := outDegRight_ge_two hu_ns
  have hsucc := rCsrStart_succ S sentinel u
  have hle_e := rCsrStart_le_eRight S sentinel (u.val + 1)
  have hf4 : Fits w 4 := fits_small_enum hw (by omega)
  have hf_sc4 : Fits w (scBase + 4) := hidx_arena.of_le (by omega)
  have hf_rs0 : Fits w (SCDAWGIndex.rStartBase S sentinel scBase + u.val) :=
    hidx_arena.of_le (by omega)
  have hf_rs1 : Fits w (SCDAWGIndex.rStartBase S sentinel scBase + u.val + 1) :=
    hidx_arena.of_le (by omega)
  have hf_cur1 : Fits w (rCsrStart S sentinel u.val + 1) := hidx_arena.of_le (by omega)
  have hf_2s : Fits w (rStk.length + rStk.length) := hst_arena.of_le (by omega)
  have hf_4s : Fits w (rStk.length + rStk.length + (rStk.length + rStk.length)) :=
    hst_arena.of_le (by omega)
  have hf_5s : Fits w (rStk.length + rStk.length + (rStk.length + rStk.length) + rStk.length) :=
    hst_arena.of_le (by omega)
  have hf_a0 : Fits w (rStkBase + (rStk.length + rStk.length +
      (rStk.length + rStk.length) + rStk.length)) := hst_arena.of_le (by omega)
  have hf_a1 : Fits w (rStkBase + (rStk.length + rStk.length +
      (rStk.length + rStk.length) + rStk.length) + 1) := hst_arena.of_le (by omega)
  have hf_a2 : Fits w (rStkBase + (rStk.length + rStk.length +
      (rStk.length + rStk.length) + rStk.length) + 1 + 1) := hst_arena.of_le (by omega)
  have hf_a3 : Fits w (rStkBase + (rStk.length + rStk.length +
      (rStk.length + rStk.length) + rStk.length) + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hf_a4 : Fits w (rStkBase + (rStk.length + rStk.length +
      (rStk.length + rStk.length) + rStk.length) + 1 + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hf_sp1 : Fits w (rStk.length + 1) := hst_arena.of_le (by omega)
  have hhdr4 : x.mem (scBase + 4) = SCDAWGIndex.rStartBase S sentinel scBase := hrep.scdawg_rep.hdr4
  have hrs0 : x.mem (SCDAWGIndex.rStartBase S sentinel scBase + u.val) =
      rCsrStart S sentinel u.val :=
    hrep.scdawg_rep.rStart_rep u.val (by omega)
  have hrs1 : x.mem (SCDAWGIndex.rStartBase S sentinel scBase + u.val + 1) =
      rCsrStart S sentinel (u.val + 1) := by
    have ha : SCDAWGIndex.rStartBase S sentinel scBase + u.val + 1 =
        SCDAWGIndex.rStartBase S sentinel scBase + (u.val + 1) := by omega
    rw [ha]; exact hrep.scdawg_rep.rStart_rep (u.val + 1) (by omega)
  refine WP.exists_execWithin ?_
  unfold pushRightEnumFrameCode
  wram_exec [hf4, hxsc, hf_sc4, hhdr4, hxu, hf_rs0, hrs0, hx1, hf_rs1, hrs1, hf_cur1, hxrsp,
    hf_2s, hf_4s, hf_5s, hxrsb, hf_a0, hf_a1, hxh, hf_a2, hf_a3, hf_a4, hxst, hf_sp1]
  have h5s : rStkBase + (rStk.length + rStk.length +
      (rStk.length + rStk.length) + rStk.length) = rStkBase + 5 * rStk.length := by omega
  have hout : ∀ a, a < rStkBase + 5 * rStk.length ∨ rStkBase + 5 * rStk.length + 5 ≤ a →
      Function.update (Function.update (Function.update (Function.update
        (Function.update x.mem (rStkBase + 5 * rStk.length) u.val)
        (rStkBase + 5 * rStk.length + 1) h)
        (rStkBase + 5 * rStk.length + 1 + 1) (rCsrStart S sentinel u.val + 1))
        (rStkBase + 5 * rStk.length + 1 + 1 + 1) (rCsrStart S sentinel (u.val + 1)))
        (rStkBase + 5 * rStk.length + 1 + 1 + 1 + 1) stop.val a = x.mem a := fun a ha => by
    simp only [Function.update_of_ne (by omega : a ≠ rStkBase + 5 * rStk.length + 1 + 1 + 1 + 1),
      Function.update_of_ne (by omega : a ≠ rStkBase + 5 * rStk.length + 1 + 1 + 1),
      Function.update_of_ne (by omega : a ≠ rStkBase + 5 * rStk.length + 1 + 1),
      Function.update_of_ne (by omega : a ≠ rStkBase + 5 * rStk.length + 1),
      Function.update_of_ne (by omega : a ≠ rStkBase + 5 * rStk.length)]
  refine ⟨fun a ha => by simpa [Data.write, Data.set, h5s] using hout a ha,
    enumStackRep_push hstk
      (fun a _ ha2 => by simpa [Data.write, Data.set, h5s] using hout a (Or.inl ha2))
      (by simp only [Data.write, Data.set, h5s,
            Function.update_of_ne
              (by omega : rStkBase + 5 * rStk.length ≠
                rStkBase + 5 * rStk.length + 1 + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : rStkBase + 5 * rStk.length ≠ rStkBase + 5 * rStk.length + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : rStkBase + 5 * rStk.length ≠ rStkBase + 5 * rStk.length + 1 + 1),
            Function.update_of_ne
              (by omega : rStkBase + 5 * rStk.length ≠ rStkBase + 5 * rStk.length + 1),
            Function.update_self])
      (by simp only [Data.write, Data.set, h5s,
            Function.update_of_ne
              (by omega : rStkBase + 5 * rStk.length + 1 ≠
                rStkBase + 5 * rStk.length + 1 + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : rStkBase + 5 * rStk.length + 1 ≠
                rStkBase + 5 * rStk.length + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : rStkBase + 5 * rStk.length + 1 ≠ rStkBase + 5 * rStk.length + 1 + 1),
            Function.update_self])
      (by have h2 : rStkBase + 5 * rStk.length + 2 = rStkBase + 5 * rStk.length + 1 + 1 := by omega
          simp only [Data.write, Data.set, h5s, h2,
            Function.update_of_ne
              (by omega : rStkBase + 5 * rStk.length + 1 + 1 ≠
                rStkBase + 5 * rStk.length + 1 + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : rStkBase + 5 * rStk.length + 1 + 1 ≠
                rStkBase + 5 * rStk.length + 1 + 1 + 1),
            Function.update_self])
      (by have h3 : rStkBase + 5 * rStk.length + 3 =
              rStkBase + 5 * rStk.length + 1 + 1 + 1 := by omega
          simp only [Data.write, Data.set, h5s, h3,
            Function.update_of_ne
              (by omega : rStkBase + 5 * rStk.length + 1 + 1 + 1 ≠
                rStkBase + 5 * rStk.length + 1 + 1 + 1 + 1),
            Function.update_self])
      (by have h4 : rStkBase + 5 * rStk.length + 4 =
              rStkBase + 5 * rStk.length + 1 + 1 + 1 + 1 := by omega
          simp only [Data.write, Data.set, h5s, h4, Function.update_self]),
    by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Data.write, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
    Function.update_of_ne hr.2.2.2.2]

private theorem prepRightJumpCode_spec {w : ℕ}
    {S : List ℕ} {sentinel m lam baseAddr h : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (htgt_fit : Fits w (m + lam))
    {u : Fin (numNodes S sentinel)}
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr) (hx3 : x.regs erThree = 3)
    (hxtgt : x.regs erTargetR = m + lam) (hxu : x.regs erU = u.val) (hxh : x.regs erH = h)
    (hrep : idx.Rep baseAddr x.mem) :
    ∃ y, ExecWithin (B := .standard) w prepRightJumpCode x y 5 ∧
      y.mem = x.mem ∧
      y.regs erTmp = m + lam - h ∧
      y.regs erTmp2 = rWeight (csrRightDefault S sentinel) u ∧
      (∀ r : Fin 1200, r ∉ ([erTmp, erTmp2, erTmp3] : List (Fin 1200)) → y.regs r = x.regs r) := by
  have hif := idxFields_le_enum idx baseAddr
  have hf_sub : Fits w (m + lam - h) := htgt_fit.of_le (Nat.sub_le _ _)
  have hf_b3 : Fits w (baseAddr + 3) := hidx_arena.of_le (by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs baseAddr; omega)
  have hf_rw : Fits w (EnumeratorIndex.rWeightBase baseAddr + u.val) :=
    hidx_arena.of_le (by have := u.isLt; omega)
  have hhdr3 : x.mem (baseAddr + 3) = EnumeratorIndex.rWeightBase baseAddr := hrep.hdr3
  have hrw : x.mem (EnumeratorIndex.rWeightBase baseAddr + u.val) =
      rWeight (csrRightDefault S sentinel) u := hrep.rWeight_rep u
  refine WP.exists_execWithin ?_
  unfold prepRightJumpCode
  wram_exec [hxtgt, hxh, hf_sub, hxb, hx3, hf_b3, hhdr3, hxu, hf_rw, hrw]
  refine ⟨rfl, by wram_simp, by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2]

private theorem emitRightJumpSinkCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel baseAddr h : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hSlen : Fits w (S.length + 1))
    {u : Fin (numNodes S sentinel)} (hu_ns : u ≠ sinkNode S sentinel)
    (hocc_le :
      h + (rWeight (csrRightDefault S sentinel) u -
        rWeight (csrRightDefault S sentinel) (rLeafParent hno (csrRightDefault S sentinel) u)) ≤
        (nodeLabel S sentinel (rLeafParent hno (csrRightDefault S sentinel) u)).length ∧
      (csrRightDefault S sentinel |>.edge (rLeafParent hno (csrRightDefault S sentinel) u)
        (rLeafParent_ne_sink hno (csrRightDefault S sentinel) hu_ns)).occPos +
        ((nodeLabel S sentinel (rLeafParent hno (csrRightDefault S sentinel) u)).length -
          (h + (rWeight (csrRightDefault S sentinel) u -
            rWeight (csrRightDefault S sentinel)
              (rLeafParent hno (csrRightDefault S sentinel) u)))) ≤ S.length)
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr)
    (hx1 : x.regs erOne = 1) (hx2 : x.regs erTwo = 2) (hx3 : x.regs erThree = 3)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxu : x.regs erU = u.val) (hxh : x.regs erH = h)
    (hxt2 : x.regs erTmp2 = rWeight (csrRightDefault S sentinel) u)
    (hrep : idx.Rep baseAddr x.mem) :
    let D := csrRightDefault S sentinel
    let p := rLeafParent hno D u
    let hp_ns := rLeafParent_ne_sink hno D hu_ns
    ∃ y, ExecWithin (B := .standard) w emitRightJumpSinkCode x y 28 ∧
      y.mem = x.mem ∧
      y.regs EnumReg.outPos = (D.edge p hp_ns).occPos +
        ((nodeLabel S sentinel p).length - (h + (rWeight D u - rWeight D p))) ∧
      y.regs EnumReg.hasNext = 1 ∧
      (∀ r : Fin 1200, r ∉ ([erTmp2, erTmp3, erTmp4, EnumReg.outPos, EnumReg.hasNext] :
          List (Fin 1200)) → y.regs r = x.regs r) := by
  let D := csrRightDefault S sentinel
  let p := rLeafParent hno D u
  have hp_ns : p ≠ sinkNode S sentinel := rLeafParent_ne_sink hno D hu_ns
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hdeg : 2 ≤ (rightEdgesFrom S sentinel p).length := outDegRight_ge_two hp_ns
  have hsucc := rCsrStart_succ S sentinel p
  have hle_e := rCsrStart_le_eRight S sentinel (p.val + 1)
  have hplen_le : (nodeLabel S sentinel p).length ≤ S.length := by
    have := (mem_occursPos.mp (nodeOcc_mem_occursPos hp_ns)).1; omega
  have hf4 : Fits w 4 := fits_small_enum hw (by omega)
  have hf7 : Fits w 7 := fits_small_enum hw (by omega)
  have hf_b3 : Fits w (baseAddr + 3) := hidx_arena.of_le (by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs baseAddr; omega)
  have hf_b4 : Fits w (baseAddr + 4) := hidx_arena.of_le (by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs baseAddr; omega)
  have hf_rp : Fits w (EnumeratorIndex.rLeafParBase S sentinel baseAddr + u.val) :=
    hidx_arena.of_le (by have := u.isLt; omega)
  have hf_rwp : Fits w (EnumeratorIndex.rWeightBase baseAddr + p.val) :=
    hidx_arena.of_le (by have := p.isLt; omega)
  have hf_wdiff : Fits w (rWeight D u - rWeight D p) :=
    hSlen.of_le (by have := rWeight_le hno D u; omega)
  have hf_hp : Fits w (h + (rWeight D u - rWeight D p)) :=
    hSlen.of_le (by dsimp only [D, p] at hocc_le hplen_le ⊢; omega)
  have hf_sc2 : Fits w (scBase + 2) := hidx_arena.of_le (by omega)
  have hf_nl : Fits w (SCDAWGIndex.nodeLenBase scBase + p.val) :=
    hidx_arena.of_le (by have := p.isLt; omega)
  have hf_diff : Fits w ((nodeLabel S sentinel p).length - (h + (rWeight D u - rWeight D p))) :=
    hSlen.of_le (by dsimp only [D, p] at hocc_le hplen_le ⊢; omega)
  have hf_sc4 : Fits w (scBase + 4) := hidx_arena.of_le (by omega)
  have hf_sc7 : Fits w (scBase + 7) := hidx_arena.of_le (by omega)
  have hf_rsp : Fits w (SCDAWGIndex.rStartBase S sentinel scBase + p.val) :=
    hidx_arena.of_le (by have := p.isLt; omega)
  have hf_reo : Fits w (SCDAWGIndex.rEdgeOccBase S sentinel scBase + rCsrStart S sentinel p.val) :=
    hidx_arena.of_le (by omega)
  have hf_out : Fits w ((D.edge p hp_ns).occPos +
      ((nodeLabel S sentinel p).length - (h + (rWeight D u - rWeight D p)))) :=
    hSlen.of_le (by dsimp only [D, p] at hocc_le hplen_le ⊢; omega)
  have hhdr4 : x.mem (baseAddr + 4) = EnumeratorIndex.rLeafParBase S sentinel baseAddr := hrep.hdr4
  have hrp : x.mem (EnumeratorIndex.rLeafParBase S sentinel baseAddr + u.val) = p.val :=
    hrep.rLeafPar_rep u
  have hhdr3 : x.mem (baseAddr + 3) = EnumeratorIndex.rWeightBase baseAddr := hrep.hdr3
  have hrwp : x.mem (EnumeratorIndex.rWeightBase baseAddr + p.val) = rWeight D p :=
    hrep.rWeight_rep p
  have hshdr2 : x.mem (scBase + 2) = SCDAWGIndex.nodeLenBase scBase := hrep.scdawg_rep.hdr2
  have hnl : x.mem (SCDAWGIndex.nodeLenBase scBase + p.val) = (nodeLabel S sentinel p).length :=
    hrep.scdawg_rep.nodeLen_rep p
  have hshdr4 : x.mem (scBase + 4) = SCDAWGIndex.rStartBase S sentinel scBase :=
    hrep.scdawg_rep.hdr4
  have hrsp : x.mem (SCDAWGIndex.rStartBase S sentinel scBase + p.val) =
      rCsrStart S sentinel p.val := hrep.scdawg_rep.rStart_rep p.val (by have := p.isLt; omega)
  have hshdr7 : x.mem (scBase + 7) = SCDAWGIndex.rEdgeOccBase S sentinel scBase :=
    hrep.scdawg_rep.hdr7
  have hreo : x.mem (SCDAWGIndex.rEdgeOccBase S sentinel scBase + rCsrStart S sentinel p.val) =
      (D.edge p hp_ns).occPos := by
    have hlt : rCsrStart S sentinel p.val < eRight S sentinel := by omega
    have h1 := hrep.scdawg_rep.rEdgeOcc_rep _ hlt
    have hget := csrRightEdges_getElem_csr S sentinel p (j := 0) (by omega)
    simp only [Nat.add_zero] at hget
    change x.mem _ = _; rw [h1, hget, csrRightDefault_edge]
  refine WP.exists_execWithin ?_
  unfold emitRightJumpSinkCode
  wram_exec [hf4, hxb, hf_b4, hhdr4, hxu, hf_rp, hrp, hx3, hf_b3, hhdr3, hf_rwp, hrwp,
    hxt2, hf_wdiff, hxh, hf_hp, hxsc, hx2, hf_sc2, hshdr2, hf_nl, hnl, hf_diff,
    hf_sc4, hshdr4, hf_rsp, hrsp, hf7, hf_sc7, hshdr7, hf_reo, hreo, hf_out, hx1]
  refine ⟨rfl, by wram_simp; rfl, by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
    Function.update_of_ne hr.2.2.2.2]

private theorem prepRightToLeftJumpCode_spec {w : ℕ}
    {S : List ℕ} {sentinel baseAddr h : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hSlen : Fits w (S.length + 1))
    {u uStar : Fin (numNodes S sentinel)} (hus_ns : uStar ≠ sinkNode S sentinel)
    (hh_le : h + (rWeight (csrRightDefault S sentinel) u -
      rWeight (csrRightDefault S sentinel) uStar) ≤ (nodeLabel S sentinel uStar).length)
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr)
    (hx2 : x.regs erTwo = 2) (hx3 : x.regs erThree = 3)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxh : x.regs erH = h) (hxst : x.regs erStar = uStar.val)
    (hxt2 : x.regs erTmp2 = rWeight (csrRightDefault S sentinel) u)
    (hrep : idx.Rep baseAddr x.mem) :
    ∃ y, ExecWithin (B := .standard) w prepRightToLeftJumpCode x y 12 ∧
      y.mem = x.mem ∧
      y.regs erV = uStar.val ∧
      y.regs erHp = (nodeLabel S sentinel uStar).length -
        (h + (rWeight (csrRightDefault S sentinel) u -
          rWeight (csrRightDefault S sentinel) uStar)) ∧
      (∀ r : Fin 1200, r ∉ ([erTmp2, erTmp3, erHp, erV] : List (Fin 1200)) →
        y.regs r = x.regs r) := by
  set D := csrRightDefault S sentinel
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hus_len : (nodeLabel S sentinel uStar).length ≤ S.length := by
    have := (mem_occursPos.mp (nodeOcc_mem_occursPos hus_ns)).1; omega
  have hf_b3 : Fits w (baseAddr + 3) := hidx_arena.of_le (by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs baseAddr; omega)
  have hf_rws : Fits w (EnumeratorIndex.rWeightBase baseAddr + uStar.val) :=
    hidx_arena.of_le (by have := uStar.isLt; omega)
  have hf_wdiff : Fits w (rWeight D u - rWeight D uStar) :=
    hSlen.of_le (by have := rWeight_le hno D u; omega)
  have hf_hs : Fits w (h + (rWeight D u - rWeight D uStar)) := hSlen.of_le (by omega)
  have hf_sc2 : Fits w (scBase + 2) := hidx_arena.of_le (by omega)
  have hf_nl : Fits w (SCDAWGIndex.nodeLenBase scBase + uStar.val) :=
    hidx_arena.of_le (by have := uStar.isLt; omega)
  have hf_hp : Fits w ((nodeLabel S sentinel uStar).length -
      (h + (rWeight D u - rWeight D uStar))) := hSlen.of_le (by omega)
  have hhdr3 : x.mem (baseAddr + 3) = EnumeratorIndex.rWeightBase baseAddr := hrep.hdr3
  have hrws : x.mem (EnumeratorIndex.rWeightBase baseAddr + uStar.val) = rWeight D uStar :=
    hrep.rWeight_rep uStar
  have hshdr2 : x.mem (scBase + 2) = SCDAWGIndex.nodeLenBase scBase := hrep.scdawg_rep.hdr2
  have hnl : x.mem (SCDAWGIndex.nodeLenBase scBase + uStar.val) =
      (nodeLabel S sentinel uStar).length := hrep.scdawg_rep.nodeLen_rep uStar
  refine WP.exists_execWithin ?_
  unfold prepRightToLeftJumpCode
  wram_exec [hxb, hx3, hf_b3, hhdr3, hxst, hf_rws, hrws, hxt2, hf_wdiff, hxh, hf_hs,
    hxsc, hx2, hf_sc2, hshdr2, hf_nl, hnl, hf_hp]
  refine ⟨rfl, by wram_simp, by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2]

private theorem prepRightToLeftBaseCode_spec {w : ℕ}
    {S : List ℕ} {sentinel baseAddr h : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hSlen : Fits w (S.length + 1))
    {u : Fin (numNodes S sentinel)} (hu_ns : u ≠ sinkNode S sentinel)
    {x : Data 1200}
    (hx2 : x.regs erTwo = 2)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxu : x.regs erU = u.val) (hxh : x.regs erH = h)
    (hrep : idx.Rep baseAddr x.mem) :
    ∃ y, ExecWithin (B := .standard) w prepRightToLeftBaseCode x y 6 ∧
      y.mem = x.mem ∧
      y.regs erV = u.val ∧
      y.regs erHp = (nodeLabel S sentinel u).length - h ∧
      (∀ r : Fin 1200, r ∉ ([erTmp3, erHp, erV] : List (Fin 1200)) → y.regs r = x.regs r) := by
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hu_len : (nodeLabel S sentinel u).length ≤ S.length := by
    have := (mem_occursPos.mp (nodeOcc_mem_occursPos hu_ns)).1; omega
  have hf_sc2 : Fits w (scBase + 2) := hidx_arena.of_le (by omega)
  have hf_nl : Fits w (SCDAWGIndex.nodeLenBase scBase + u.val) :=
    hidx_arena.of_le (by have := u.isLt; omega)
  have hf_hp : Fits w ((nodeLabel S sentinel u).length - h) := hSlen.of_le (by omega)
  have hshdr2 : x.mem (scBase + 2) = SCDAWGIndex.nodeLenBase scBase := hrep.scdawg_rep.hdr2
  have hnl : x.mem (SCDAWGIndex.nodeLenBase scBase + u.val) = (nodeLabel S sentinel u).length :=
    hrep.scdawg_rep.nodeLen_rep u
  refine WP.exists_execWithin ?_
  unfold prepRightToLeftBaseCode
  wram_exec [hxsc, hx2, hf_sc2, hshdr2, hxu, hf_nl, hnl, hxh, hf_hp]
  refine ⟨rfl, by wram_simp, by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2]

/-- **Exact `O(1 + log log(λ + 2))` specification of `enterRightCode w`** (`main.tex:528-560`):
given `(u, h)` satisfying `RightInv`, `EnumStackOrdered P.length h rStk`, and `lStk = []`
(`erLSp = 0`), executes in `≤ 26000450 + 320 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)`
instructions, modifies ONLY `[rStkBase + 5 * rStk.length, rStkBase + 5 * rStk.length + 5)` and
`[lStkBase, lStkBase + 5)`, preserves `enumKeepRegs`, sets `hasNext = 1`, yields
`p = y.regs EnumReg.outPos`, and produces valid stacks `(rStk', lStk')` with
`(rightOut S sentinel P.length lam (lam + 1) u h ++ rStk.flatMap (rEnumFrameOut hno P.length lam))`
a permutation of `p :: (lStk'.flatMap (lEnumFrameOut hno lam) ++`
`rStk'.flatMap (rEnumFrameOut hno P.length lam))`. -/
theorem enterRightCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel lam baseAddr statePtr : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hSlen : Fits w (P.length + lam + S.length + 2))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    (hdisj_ist : baseAddr + idx.span ≤ statePtr ∨ statePtr + enumStateSize lam ≤ baseAddr)
    {u : Fin (numNodes S sentinel)} {h : ℕ}
    {rStk : List (EnumFrame (numNodes S sentinel))}
    (hR : RightInv S sentinel P u h)
    (hrOrd_h : EnumStackOrdered P.length h rStk)
    (hrOrd_lam : EnumStackOrdered P.length (P.length + lam) rStk)
    (hrVal : ∀ f ∈ rStk, RightFrameValid hno P lam f)
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr)
    (hx1 : x.regs erOne = 1) (hx2 : x.regs erTwo = 2) (hx3 : x.regs erThree = 3)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxsink : x.regs erSink = (sinkNode S sentinel).val)
    (hxlam : x.regs erLam = lam) (hxtgt : x.regs erTargetR = P.length + lam)
    (hxrsb : x.regs erRStkBase = statePtr + 16)
    (hxlsb : x.regs erLStkBase = statePtr + 16 + 5 * lam + 8)
    (hxrsp : x.regs erRSp = rStk.length) (hxlsp : x.regs erLSp = 0)
    (hxu : x.regs erU = u.val) (hxh : x.regs erH = h)
    (hrep : idx.Rep baseAddr x.mem)
    (hrstk : EnumStackRep (rCsrStart S sentinel) (statePtr + 16) rStk x.mem) :
    let rStkBase := statePtr + 16
    let lStkBase := statePtr + 16 + 5 * lam + 8
    ∃ (y : Data 1200) (rStk' lStk' : List (EnumFrame (numNodes S sentinel))),
      ExecWithin w (enterRightCode w) x y
        (26000450 + 320 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)) ∧
      (∀ a, (a < rStkBase + 5 * rStk.length ∨ rStkBase + 5 * rStk.length + 5 ≤ a) →
        (a < lStkBase ∨ lStkBase + 5 ≤ a) → y.mem a = x.mem a) ∧
      y.regs EnumReg.hasNext = 1 ∧
      y.regs erRSp = rStk'.length ∧ y.regs erLSp = lStk'.length ∧
      (∀ r ∈ enumKeepRegs, y.regs r = x.regs r) ∧
      EnumStackRep (rCsrStart S sentinel) rStkBase rStk' y.mem ∧
      EnumStackRep (lCsrStart S sentinel) lStkBase lStk' y.mem ∧
      EnumStackOrdered P.length (P.length + lam) rStk' ∧
      (∀ f ∈ rStk', RightFrameValid hno P lam f) ∧
      EnumStackOrdered 0 lam lStk' ∧
      (∀ f ∈ lStk', LeftFrameValid hno P lam f) ∧
      (rightOut S sentinel P.length lam (lam + 1) u h ++
          rStk.flatMap (rEnumFrameOut hno P.length lam)).Perm
        (y.regs EnumReg.outPos ::
          (lStk'.flatMap (lEnumFrameOut hno lam) ++
            rStk'.flatMap (rEnumFrameOut hno P.length lam))) := by
  set D := csrRightDefault S sentinel
  set T := rightEnumTree hno D
  set rStkBase := statePtr + 16
  set lStkBase := statePtr + 16 + 5 * lam + 8
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  by_cases hlt : h < P.length + lam
  · have hc_h : (Cond.lt erH erTargetR).Holds x := by simp [Cond.holds_lt, hxh, hxtgt, hlt]
    have hlen_lt : rStk.length + 1 ≤ lam := by
      have := hrOrd_h.length_le; have := hR.2.1; omega
    obtain ⟨x₁, hex1, hx1m, hx1t, hx1t2, hx1pres⟩ :=
      prepRightJumpCode_spec idx hidx_arena (hSlen.of_le (by omega)) hxb hx3 hxtgt hxu hxh hrep
    have hx1t2' : x₁.regs erTmp2 = rWeight D u := hx1t2
    set uStar := rJump hno D P.length lam u h
    have hsp := rJump_spec (m := P.length) (lam := lam) hno D hR.1 hlt
    -- Step 1: compute erStar = uStar.val
    have hstep_wa : ∃ x₂,
        ExecWithin w (.branch (.lt erTmp2 erTmp)
          (ram[ erStar ← erSink ])
          (.seq prepRightWaCode (.seq (callWA w) (ram[ erStar ← erWaAns ])))) x₁ x₂
          (13000115 + 160 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)) ∧
        x₂.mem = x.mem ∧
        x₂.regs erStar = uStar.val ∧
        x₂.regs erTmp2 = rWeight D u ∧
        (∀ r : Fin 1200, r.val < 40 →
          r ∉ ([erStar, erWaBase, erWaNode, erWaTarget, erWaAns, erTmp3] : List (Fin 1200)) →
          x₂.regs r = x₁.regs r) := by
      by_cases hsm : rWeight D u < P.length + lam - h
      · have hc_sm : (Cond.lt erTmp2 erTmp).Holds x₁ := by
          rw [Cond.holds_lt, hx1t, hx1t2']; exact hsm
        have hus_eq : uStar = sinkNode S sentinel := rJump_of_lt hno D hsm
        let x₂ := x₁.set erStar (sinkNode S sentinel).val
        have hex2 : ExecWithin (B := .standard) w (ram[ erStar ← erSink ]) x₁ x₂ 1 := by
          have hs1 : x₁.regs erSink = (sinkNode S sentinel).val :=
            (hx1pres erSink (by decide)).trans hxsink
          simpa [x₂, hs1] using
            ExecWithin.copy (B := .standard) (w := w) (d := erStar) (s := erSink) (x := x₁)
        refine ⟨x₂, (ExecWithin.branch_pos hc_sm hex2).mono (by omega), hx1m,
          by simp [x₂, Data.set_regs, hus_eq],
          by simp [x₂, Data.set_regs, Function.update_of_ne (by decide : erTmp2 ≠ erStar), hx1t2'],
          fun r _ hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            simp [x₂, Data.set_regs, Function.update_of_ne hr.1]⟩
      · have hc_sm : ¬ (Cond.lt erTmp2 erTmp).Holds x₁ := by
          rw [Cond.holds_lt, hx1t, hx1t2']; exact hsm
        have hif := idxFields_le_enum idx baseAddr
        have hf_b1 : Fits w (baseAddr + 1) := hidx_arena.of_le (by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs baseAddr; omega)
        have hwt_fit : ∀ z : Fin (numNodes S sentinel), Fits w (rWeight D z) :=
          fun z => hSlen.of_le (by have := rWeight_le hno D z; omega)
        set t := rWeight D u - (P.length + lam - h)
        have ht_fit : Fits w t := (hwt_fit u).of_le (Nat.sub_le _ _)
        have hx1b : x₁.regs EnumReg.base = baseAddr := (hx1pres _ (by decide)).trans hxb
        have hx11 : x₁.regs erOne = 1 := (hx1pres _ (by decide)).trans hx1
        have hx1u : x₁.regs erU = u.val := (hx1pres _ (by decide)).trans hxu
        have hhdr1 : x₁.mem (baseAddr + 1) = idx.rWaBase baseAddr := by rw [hx1m]; exact hrep.hdr1
        have hprep : ∃ x₁', ExecWithin (B := .standard) w prepRightWaCode x₁ x₁' 4 ∧
            x₁'.mem = x₁.mem ∧
            x₁'.regs erWaBase = idx.rWaBase baseAddr ∧
            x₁'.regs erWaNode = u.val ∧
            x₁'.regs erWaTarget = t ∧
            (∀ r : Fin 1200, r ∉ ([erWaTarget, erTmp3, erWaBase, erWaNode] : List (Fin 1200)) →
              x₁'.regs r = x₁.regs r) := by
          refine WP.exists_execWithin ?_
          unfold prepRightWaCode
          wram_exec [hx1t2', hx1t, ht_fit, hx1b, hx11, hf_b1, hhdr1, hx1u]
          refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp [t], fun r hr => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
            Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2]
        obtain ⟨x₁', hex_p, hx1'm, hx1'b, hx1'n, hx1't, hx1'pres⟩ := hprep
        obtain ⟨x₁'', hex_wa, hx1''m, hx1''pres, hx1''res⟩ :=
          callWA_spec hw (rWeight_weaklyIncreasing hno D) hwt_fit idx.rWA u ht_fit
            (hidx_arena.of_le hif.2.2.2.2.2.1) hx1'b hx1'n hx1't
            (by rw [hx1'm, hx1m]; exact hrep.rWA_rep)
        have hwa_ne : T.weightedAncestor (rWeight D) u t ≠ none := by
          intro hn
          have hlt0 := (T.weightedAncestor_eq_none_iff (rWeight_weaklyIncreasing hno D)).mp hn
          rw [rightEnumTree_root, rWeight_sink] at hlt0; omega
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hwa_ne
        rw [ha] at hx1''res
        have hus_eq : uStar = a := by
          unfold uStar; rw [rJump_of_ge hno D hsm]
          change (T.weightedAncestor (rWeight D) u t).getD _ = a; rw [ha]; rfl
        let x₂ := x₁''.set erStar a.val
        have hex_cp : ExecWithin (B := .standard) w (ram[ erStar ← erWaAns ]) x₁'' x₂ 1 := by
          simpa [x₂, hx1''res] using
            ExecWithin.copy (B := .standard) (w := w) (d := erStar) (s := erWaAns) (x := x₁'')
        have hll : Nat.log 2 (Nat.log 2 (rWeight D u - t + 2) + 2) + 1 ≤
            Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1 :=
          loglog_mono_enum (by have := hR.2.1; omega)
        refine ⟨x₂, (ExecWithin.branch_neg hc_sm (hex_p.seq (hex_wa.seq hex_cp))).mono (by omega),
          hx1''m.trans (hx1'm.trans hx1m),
          by simp [x₂, Data.set_regs, hus_eq],
          by simp only [x₂, Data.set_regs, Function.update_of_ne (by decide : erTmp2 ≠ erStar)]
             exact (hx1''pres erTmp2 (by decide) (by decide)).trans
               ((hx1'pres erTmp2 (by decide)).trans hx1t2'),
          fun r hrlt hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            simp only [x₂, Data.set_regs, Function.update_of_ne hr.1]
            exact (hx1''pres r hrlt hr.2.2.2.2.1).trans
              (hx1'pres r (by simp [hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2]))⟩
    obtain ⟨x₂, hex2, hx2m, hx2star, hx2t2, hx2pres⟩ := hstep_wa
    have hx2_get : ∀ r : Fin 1200, r.val < 40 →
        r ∉ ([erTmp, erTmp2, erTmp3, erStar, erWaBase, erWaNode, erWaTarget, erWaAns] :
          List (Fin 1200)) → x₂.regs r = x.regs r := fun r hrlt hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact (hx2pres r hrlt (by simp [hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
        hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2])).trans (hx1pres r (by simp [hr.1, hr.2.1, hr.2.2.1]))
    -- Step 2: push right frame (u, h, 1, uStar, h) onto rStk
    obtain ⟨x₃, hex3, hx3out, hx3rstk, hx3rsp, hx3pres⟩ :=
      pushRightEnumFrameCode_spec hw idx hidx_arena hst_arena (b := h) hR.1 hlen_lt
        ((hx2_get _ (by decide) (by decide)).trans hx1)
        ((hx2_get _ (by decide) (by decide)).trans hxsc)
        ((hx2_get _ (by decide) (by decide)).trans hxrsb)
        ((hx2_get _ (by decide) (by decide)).trans hxrsp)
        ((hx2_get _ (by decide) (by decide)).trans hxu)
        ((hx2_get _ (by decide) (by decide)).trans hxh)
        hx2star (by rw [hx2m]; exact hrep) (by rw [hx2m]; exact hrstk)
    have hx3rep : idx.Rep baseAddr x₃.mem := hrep.congr fun a ha1 ha2 =>
      (hx3out a (by rcases hdisj_ist with h1 | h1 <;> [left; right] <;> omega)).trans
        (congrFun hx2m a)
    have hx3_get : ∀ r : Fin 1200, r.val < 40 →
        r ∉ ([erTmp, erTmp2, erTmp3, erCurIdx, erEndIdx, erRSp, erStar, erWaBase, erWaNode,
          erWaTarget, erWaAns] : List (Fin 1200)) → x₃.regs r = x.regs r := fun r hrlt hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact (hx3pres r (by simp [hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
        hr.2.2.2.2.2.1])).trans (hx2_get r hrlt (by simp [hr.1, hr.2.1, hr.2.2.1,
        hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1,
        hr.2.2.2.2.2.2.2.2.2.2]))
    have hx3star : x₃.regs erStar = uStar.val := (hx3pres erStar (by decide)).trans hx2star
    have hx3t2 : x₃.regs erTmp2 = rWeight D u := (hx3pres erTmp2 (by decide)).trans hx2t2
    have hx3sink : x₃.regs erSink = (sinkNode S sentinel).val :=
      (hx3_get erSink (by decide) (by decide)).trans hxsink
    have hperm_jump := rightOut_perm_rJump (m := P.length) (lam := lam) hno D
      (T.depth u - T.depth uStar) u h hR.1 hR.2.1 hlt rfl
    have hchain := rEnumFrameOut_eq_chain (m := P.length) (lam := lam) (h := h) (b := h) hno
      hsp.1 hsp.2.1 (fun z hzu hsz hne => (hsp.2.2.1 z hzu hsz hne).1)
    have hdeg_u := outDegRight_ge_two hR.1
    have hrfv : RightFrameValid hno P lam (u, h, 1, uStar, h) :=
      ⟨hR, hsp.1, hsp.2.1, le_rfl, by omega, hsp.2.2.1⟩
    have hrOrd' : EnumStackOrdered P.length (P.length + lam) ((u, h, 1, uStar, h) :: rStk) :=
      ⟨hR.2.1, hlt, le_rfl, hrOrd_h⟩
    have hrVal' : ∀ f ∈ (u, h, 1, uStar, h) :: rStk, RightFrameValid hno P lam f := fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact hrfv
      · exact hrVal f hm
    -- Step 3: branch on uStar = sinkNode
    by_cases hus : uStar = sinkNode S sentinel
    · have hc_s : (Cond.eq erStar erSink).Holds x₃ := by
        rw [Cond.holds_eq, hx3star, hx3sink]; exact congrArg Fin.val hus
      let p := rLeafParent hno D u
      have hp_ns := rLeafParent_ne_sink hno D hR.1
      have hps := rLeafParent_spec hno D hR.1
      have hRp := rightInv_along_tree hno hR hps.1 hp_ns
      have hocc_le : h + (rWeight D u - rWeight D p) ≤ (nodeLabel S sentinel p).length ∧
          (D.edge p hp_ns).occPos +
            ((nodeLabel S sentinel p).length - (h + (rWeight D u - rWeight D p))) ≤ S.length := by
        refine ⟨hRp.2.2.1, ?_⟩
        obtain ⟨_, c, hc, he_mk⟩ := mem_rightEdgesFrom_iff.mp (D.mem_edges p hp_ns)
        have hst := rightEdge_step hno hRp hc
        have hmem : (D.edge p hp_ns).occPos ∈ occursPos S (nodeLabel S sentinel p) := by
          rw [he_mk]; exact (hst.1 (by rw [← he_mk]; exact hps.2.2)).1
        have hle := (hRp.occursAt hmem).1
        dsimp only [D, p] at hle ⊢; omega
      obtain ⟨y, hex4, hym, hyout, hyhas, hypres⟩ :=
        emitRightJumpSinkCode_spec hw idx hidx_arena (hSlen.of_le (by omega)) hR.1 hocc_le
          ((hx3_get _ (by decide) (by decide)).trans hxb)
          ((hx3_get _ (by decide) (by decide)).trans hx1)
          ((hx3_get _ (by decide) (by decide)).trans hx2)
          ((hx3_get _ (by decide) (by decide)).trans hx3)
          ((hx3_get _ (by decide) (by decide)).trans hxsc)
          ((hx3_get _ (by decide) (by decide)).trans hxu)
          ((hx3_get _ (by decide) (by decide)).trans hxh)
          hx3t2 hx3rep
      have hperm : (rightOut S sentinel P.length lam (lam + 1) u h ++
          rStk.flatMap (rEnumFrameOut hno P.length lam)).Perm
          (y.regs EnumReg.outPos ::
            (([] : List _).flatMap (lEnumFrameOut hno lam) ++
              ((u, h, 1, uStar, h) :: rStk).flatMap (rEnumFrameOut hno P.length lam))) := by
        have hf1 : [y.regs EnumReg.outPos] = rJumpFirstOut hno D P.length lam u h := by
          rw [rJumpFirstOut_of_sink hno D hR.1 hus]; exact congrArg (fun a => [a]) hyout
        simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons]
        rw [← List.cons_append, ← List.singleton_append, hf1]
        dsimp only [uStar] at hchain ⊢
        rw [hchain]
        exact hperm_jump.append_right _
      refine ⟨y, (u, h, 1, uStar, h) :: rStk, [],
        (ExecWithin.branch_pos hc_h
          (hex1.seq (hex2.seq (hex3.seq (ExecWithin.branch_pos hc_s hex4))))).mono (by omega),
        fun a ha1 _ => (congrFun hym a).trans ((hx3out a ha1).trans (congrFun hx2m a)),
        hyhas, by simpa using (hypres erRSp (by decide)).trans hx3rsp,
        (hypres erLSp (by decide)).trans ((hx3_get erLSp (by decide) (by decide)).trans hxlsp),
        fun r hr => ?_, by rw [hym]; exact hx3rstk, enumStackRep_nil _ _ _,
        hrOrd', hrVal', trivial, fun _ hm => by simp at hm, hperm⟩
      simp only [mem_enumKeepRegs_iff] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (hypres _ (by decide)).trans (hx3_get _ (by decide) (by decide))
    · have hc_s : ¬ (Cond.eq erStar erSink).Holds x₃ := by
        rw [Cond.holds_eq, hx3star, hx3sink]; intro h; exact hus (Fin.ext h)
      have hRstar := rightInv_along_tree hno hR hsp.1 hus
      obtain ⟨x₄, hex4, hx4m, hx4v, hx4hp, hx4pres⟩ :=
        prepRightToLeftJumpCode_spec idx hidx_arena (hSlen.of_le (by omega)) hus hRstar.2.2.1
          ((hx3_get _ (by decide) (by decide)).trans hxb)
          ((hx3_get _ (by decide) (by decide)).trans hx2)
          ((hx3_get _ (by decide) (by decide)).trans hx3)
          ((hx3_get _ (by decide) (by decide)).trans hxsc)
          ((hx3_get _ (by decide) (by decide)).trans hxh)
          hx3star hx3t2 hx3rep
      have hLstar := (LeftInv.of_rightInv hRstar).1
      obtain ⟨y, lStk', hex5, hyout5, hyhas, hylsp, hyrsp, hykeep, hylstk, hylord, hylval,
          hpermL⟩ :=
        enterLeftCode_spec hw idx hSlen hidx_arena hst_arena (lStk := []) hLstar
          trivial trivial (fun _ hm => by simp at hm)
          ((hx4pres _ (by decide)).trans ((hx3_get _ (by decide) (by decide)).trans hxb))
          ((hx4pres _ (by decide)).trans ((hx3_get _ (by decide) (by decide)).trans hx1))
          ((hx4pres _ (by decide)).trans ((hx3_get _ (by decide) (by decide)).trans hx2))
          ((hx4pres _ (by decide)).trans ((hx3_get _ (by decide) (by decide)).trans hx3))
          ((hx4pres _ (by decide)).trans ((hx3_get _ (by decide) (by decide)).trans hxsc))
          ((hx4pres _ (by decide)).trans hx3sink)
          ((hx4pres _ (by decide)).trans ((hx3_get _ (by decide) (by decide)).trans hxlam))
          ((hx4pres _ (by decide)).trans ((hx3_get _ (by decide) (by decide)).trans hxlsb))
          ((hx4pres _ (by decide)).trans ((hx3_get _ (by decide) (by decide)).trans hxlsp))
          hx4v hx4hp (by rw [hx4m]; exact hx3rep) (enumStackRep_nil _ _ _)
      have hyrstk : EnumStackRep (rCsrStart S sentinel) rStkBase ((u, h, 1, uStar, h) :: rStk)
          y.mem :=
        enumStackRep_congr (mem₁ := x₃.mem) hx3rstk fun a _ ha2 =>
          (hyout5 a (Or.inl (by
            simp only [List.length_cons, List.length_nil] at ha2 ⊢; omega))).trans
            (congrFun hx4m a)
      have hperm : (rightOut S sentinel P.length lam (lam + 1) u h ++
          rStk.flatMap (rEnumFrameOut hno P.length lam)).Perm
          (y.regs EnumReg.outPos ::
            (lStk'.flatMap (lEnumFrameOut hno lam) ++
              ((u, h, 1, uStar, h) :: rStk).flatMap (rEnumFrameOut hno P.length lam))) := by
        simp only [List.flatMap_nil, List.append_nil] at hpermL
        have hstep1 : (rightOut S sentinel P.length lam (lam + 1) u h ++
            rStk.flatMap (rEnumFrameOut hno P.length lam)).Perm
            (leftOut S sentinel lam (lam + 1) uStar
                ((nodeLabel S sentinel uStar).length - (h + (rWeight D u - rWeight D uStar))) ++
              ((u, h, 1, uStar, h) :: rStk).flatMap (rEnumFrameOut hno P.length lam)) := by
          rw [List.flatMap_cons, ← List.append_assoc]
          dsimp only [uStar] at hchain ⊢
          rw [hchain, ← rJumpFirstOut_of_nonSink hno D hus]
          exact hperm_jump.append_right _
        exact hstep1.trans (hpermL.append_right _)
      refine ⟨y, (u, h, 1, uStar, h) :: rStk, lStk',
        (ExecWithin.branch_pos hc_h
          (hex1.seq (hex2.seq (hex3.seq (ExecWithin.branch_neg hc_s (hex4.seq hex5)))))).mono
            (by omega),
        fun a ha1 ha2 => (hyout5 a (by simpa using ha2)).trans
          ((congrFun hx4m a).trans ((hx3out a ha1).trans (congrFun hx2m a))),
        hyhas, by simpa using hyrsp.trans ((hx4pres erRSp (by decide)).trans hx3rsp),
        hylsp, fun r hr => ?_, hyrstk, hylstk, hrOrd', hrVal', hylord, hylval, hperm⟩
      have h1 := hykeep r hr
      simp only [mem_enumKeepRegs_iff] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact h1.trans ((hx4pres _ (by decide)).trans (hx3_get _ (by decide) (by decide)))
  · have hc_h : ¬ (Cond.lt erH erTargetR).Holds x := by simp [Cond.holds_lt, hxh, hxtgt, hlt]
    have hge : P.length + lam ≤ h := by omega
    obtain ⟨x₁, hex1, hx1m, hx1v, hx1hp, hx1pres⟩ :=
      prepRightToLeftBaseCode_spec idx hidx_arena (hSlen.of_le (by omega)) hR.1
        hx2 hxsc hxu hxh hrep
    have hLu := (LeftInv.of_rightInv hR).1
    obtain ⟨y, lStk', hex2, hyout2, hyhas, hylsp, hyrsp, hykeep, hylstk, hylord, hylval, hpermL⟩ :=
      enterLeftCode_spec hw idx hSlen hidx_arena hst_arena (lStk := []) hLu
        trivial trivial (fun _ hm => by simp at hm)
        ((hx1pres _ (by decide)).trans hxb)
        ((hx1pres _ (by decide)).trans hx1)
        ((hx1pres _ (by decide)).trans hx2)
        ((hx1pres _ (by decide)).trans hx3)
        ((hx1pres _ (by decide)).trans hxsc)
        ((hx1pres _ (by decide)).trans hxsink)
        ((hx1pres _ (by decide)).trans hxlam)
        ((hx1pres _ (by decide)).trans hxlsb)
        ((hx1pres _ (by decide)).trans hxlsp)
        hx1v hx1hp (by rw [hx1m]; exact hrep) (enumStackRep_nil _ _ _)
    have hlen_r : rStk.length ≤ lam := by have := hrOrd_lam.length_le; omega
    have hyrstk : EnumStackRep (rCsrStart S sentinel) rStkBase rStk y.mem :=
      enumStackRep_congr (mem₁ := x.mem) hrstk fun a _ ha2 =>
        (hyout2 a (Or.inl (by
          simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; omega))).trans
          (congrFun hx1m a)
    have hperm : (rightOut S sentinel P.length lam (lam + 1) u h ++
        rStk.flatMap (rEnumFrameOut hno P.length lam)).Perm
        (y.regs EnumReg.outPos ::
          (lStk'.flatMap (lEnumFrameOut hno lam) ++
            rStk.flatMap (rEnumFrameOut hno P.length lam))) := by
      rw [rightOut_of_ge _ _ _ _ _ _ hge]
      simp only [List.flatMap_nil, List.append_nil] at hpermL
      exact hpermL.append_right _
    refine ⟨y, rStk, lStk', (ExecWithin.branch_neg hc_h (hex1.seq hex2)).mono (by omega),
      fun a _ ha2 => (hyout2 a (by simpa using ha2)).trans (congrFun hx1m a),
      hyhas, hyrsp.trans ((hx1pres erRSp (by decide)).trans hxrsp), hylsp,
      fun r hr => ?_, hyrstk, hylstk, hrOrd_lam, hrVal, hylord, hylval, hperm⟩
    have h1 := hykeep r hr
    simp only [mem_enumKeepRegs_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact h1.trans (hx1pres _ (by decide))

end Papers.arxiv_2606_31030.Enumerator
