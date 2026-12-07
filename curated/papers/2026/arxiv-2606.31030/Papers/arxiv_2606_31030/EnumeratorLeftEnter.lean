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

public import Papers.arxiv_2606_31030.EnumeratorState
import CslibFrontier.Tactic.WramOmega

/-!
# Worst-Case `O(log log λ)` Left-Tree Frontier Entry (`enterLeftCode`, Section 4)

This module proves tree-path invariant propagation along `𝒯` and `𝒯'` (`rightInv_along_tree`,
`leftInv_along_tree`) and implements Algorithm 2's left-enumerator-tree weighted-ancestor jump
entry subroutine `enterLeftCode w` (`arXiv:2606.31030`, Section 4, `main.tex:560-566`), executing
at most one Theorem 3 weighted-ancestor query on `lWA` (`O(1 + log log(λ + 2))` time), pushing at
most one frame onto `lStk`, and immediately yielding the first contextual occurrence.

## Main definitions

* `Papers.arxiv_2606_31030.Enumerator.enumKeepRegs`: invariant registers preserved across entry
  and step subroutines.
* `Papers.arxiv_2606_31030.Enumerator.enterLeftCode`: left-tree WA-jump entry program.

## Main results

* `Papers.arxiv_2606_31030.Enumerator.rightInv_along_tree`,
  `Papers.arxiv_2606_31030.Enumerator.leftInv_along_tree`: invariant propagation along `𝒯`/`𝒯'`.
* `Papers.arxiv_2606_31030.Enumerator.loglog_mono_enum` (`loglog_mono_enum`): monotonicity of the
  `log₂(log₂(· + 2) + 2) + 1` delay bound.
* `Papers.arxiv_2606_31030.Enumerator.enterLeftCode_spec`: exact `List.Perm` & `O(log log λ)`
  specification of `enterLeftCode w`.
-/

public section

namespace Papers.arxiv_2606_31030.Enumerator

open Cslib.WordRAM
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.CDAWGGrammar
open Papers.arxiv_2606_31030.Contextual

/-! ## Section 1: Invariant propagation along enumerator trees `𝒯` and `𝒯'` -/

/-- `RightInv` propagates upward along default right-edges in `𝒯` to any non-sink ancestor. -/
theorem rightInv_along_tree {S P : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {u z : Fin (numNodes S sentinel)} {h : ℕ}
    (hR : RightInv S sentinel P u h)
    (hanc : (rightEnumTree hno (csrRightDefault S sentinel)).IsAncestor z u)
    (hz_ns : z ≠ sinkNode S sentinel) :
    RightInv S sentinel P z
      (h + (rWeight (csrRightDefault S sentinel) u - rWeight (csrRightDefault S sentinel) z)) := by
  set D := csrRightDefault S sentinel
  set T := rightEnumTree hno D
  have hroot : T.root = sinkNode S sentinel := rightEnumTree_root hno D
  have hgen : ∀ k (u : Fin (numNodes S sentinel)) (h : ℕ),
      RightInv S sentinel P u h → T.IsAncestor z u → T.depth u - T.depth z = k →
      RightInv S sentinel P z (h + (rWeight D u - rWeight D z)) := by
    intro k; induction k with
    | zero =>
      intro u h hR hanc hd
      have hle := hanc.1
      have heq : T.depth u = T.depth z := by omega
      have hzu : z = u := by
        have h2 := hanc.2; rw [heq, Nat.sub_self, T.ancestor_zero] at h2; exact h2.symm
      subst hzu; simpa using hR
    | succ k ih =>
      intro u h hR hanc hd
      have hne : z ≠ u := by intro heq; subst heq; omega
      have hpar_anc : T.IsAncestor z (T.parent u) := T.isAncestor_parent_of_strict hanc hne
      have hdp := T.depth_parent u (by rw [hroot]; exact hR.1)
      have hpar_eq : T.parent u = (D.edge u hR.1).dst := rightEnumTree_parent_nonSink hno D hR.1
      have hp_ns : (D.edge u hR.1).dst ≠ sinkNode S sentinel := by
        intro hs; rw [hpar_eq, hs] at hpar_anc
        have h1 := hpar_anc.1; rw [← hroot, T.depth_root] at h1
        exact hz_ns (hroot ▸ (T.depth_eq_zero_iff z).mp (by omega))
      obtain ⟨_, c, hc, he_mk⟩ := mem_rightEdgesFrom_iff.mp (D.mem_edges u hR.1)
      have hstep := rightEdge_step hno hR hc
      have hR' : RightInv S sentinel P (D.edge u hR.1).dst (h + (D.edge u hR.1).label.length) := by
        rw [he_mk]; exact (hstep.2 (by rw [← he_mk]; exact hp_ns)).1
      have hrec := ih (D.edge u hR.1).dst (h + (D.edge u hR.1).label.length) hR'
        (hpar_eq ▸ hpar_anc) (by rw [← hpar_eq]; omega)
      have hwt_u := rWeight_nonSink hno D hR.1
      have hle_z := (rWeight_weaklyIncreasing hno D).ancestor_le (hpar_eq ▸ hpar_anc)
      have har : h + (D.edge u hR.1).label.length + (rWeight D (D.edge u hR.1).dst - rWeight D z) =
          h + (rWeight D u - rWeight D z) := by rw [hwt_u]; omega
      rwa [har] at hrec
  exact hgen (T.depth u - T.depth z) u h hR hanc rfl

/-- `LeftInv` propagates upward along default left-edges in `𝒯'` to any non-sink ancestor. -/
theorem leftInv_along_tree {S P W : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {v z : Fin (numNodes S sentinel)} {hp : ℕ}
    (hL : LeftInv S sentinel P v hp W)
    (hanc : (leftEnumTree hno (csrLeftDefault S sentinel)).IsAncestor z v)
    (hz_ns : z ≠ sinkNode S sentinel) :
    LeftInv S sentinel P z
      (hp + (lWeight (csrLeftDefault S sentinel) v - lWeight (csrLeftDefault S sentinel) z)) W := by
  set D := csrLeftDefault S sentinel
  set T := leftEnumTree hno D
  have hroot : T.root = sinkNode S sentinel := leftEnumTree_root hno D
  have hgen : ∀ k (v : Fin (numNodes S sentinel)) (hp : ℕ),
      LeftInv S sentinel P v hp W → T.IsAncestor z v → T.depth v - T.depth z = k →
      LeftInv S sentinel P z (hp + (lWeight D v - lWeight D z)) W := by
    intro k; induction k with
    | zero =>
      intro v hp hL hanc hd
      have hle := hanc.1
      have heq : T.depth v = T.depth z := by omega
      have hzv : z = v := by
        have h2 := hanc.2; rw [heq, Nat.sub_self, T.ancestor_zero] at h2; exact h2.symm
      subst hzv; simpa using hL
    | succ k ih =>
      intro v hp hL hanc hd
      have hne : z ≠ v := by intro heq; subst heq; omega
      have hpar_anc : T.IsAncestor z (T.parent v) := T.isAncestor_parent_of_strict hanc hne
      have hdp := T.depth_parent v (by rw [hroot]; exact hL.1)
      have hpar_eq : T.parent v = (D.edge v hL.1).dst := leftEnumTree_parent_nonSink hno D hL.1
      have hp_ns : (D.edge v hL.1).dst ≠ sinkNode S sentinel := by
        intro hs; rw [hpar_eq, hs] at hpar_anc
        have h1 := hpar_anc.1; rw [← hroot, T.depth_root] at h1
        exact hz_ns (hroot ▸ (T.depth_eq_zero_iff z).mp (by omega))
      obtain ⟨_, c, hc, he_mk⟩ := mem_leftEdgesFrom_iff.mp (D.mem_edges v hL.1)
      have hstep := leftEdge_step hno hL hc
      have hL' : LeftInv S sentinel P (D.edge v hL.1).dst (hp + (D.edge v hL.1).label.length) W :=
        by rw [he_mk]; exact (hstep.2 (by rw [← he_mk]; exact hp_ns)).1
      have hrec := ih (D.edge v hL.1).dst (hp + (D.edge v hL.1).label.length) hL'
        (hpar_eq ▸ hpar_anc) (by rw [← hpar_eq]; omega)
      have hwt_v := lWeight_nonSink hno D hL.1
      have hle_z := (lWeight_weaklyIncreasing hno D).ancestor_le (hpar_eq ▸ hpar_anc)
      have har : hp + (D.edge v hL.1).label.length +
          (lWeight D (D.edge v hL.1).dst - lWeight D z) =
          hp + (lWeight D v - lWeight D z) := by rw [hwt_v]; omega
      rwa [har] at hrec
  exact hgen (T.depth v - T.depth z) v hp hL hanc rfl

/-- Small constants `< 16` fit in `w ≥ 4` bits. -/
theorem fits_small_enum {w k : ℕ} (hw : 4 ≤ w) (hk : k < 16) : Fits w k := by
  change k < 2 ^ w
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega

/-- Monotonicity of `log₂(log₂(x + 2) + 2) + 1`. -/
theorem loglog_mono_enum {a b : ℕ} (h : a ≤ b) :
    Nat.log 2 (Nat.log 2 (a + 2) + 2) + 1 ≤ Nat.log 2 (Nat.log 2 (b + 2) + 2) + 1 :=
  Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2))
    1

/-- Upper bounds for all sub-regions of `EnumeratorIndex` in `[baseAddr, baseAddr + idx.span)`. -/
theorem idxFields_le_enum {w : ℕ} {S : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S}
    {hpos : 0 < S.length} {hw_pos : 0 < w}
    (idx : EnumeratorIndex w S sentinel hno hpos hw_pos) (baseAddr : ℕ) :
    EnumeratorIndex.rWeightBase baseAddr + numNodes S sentinel ≤ baseAddr + idx.span ∧
    EnumeratorIndex.rLeafParBase S sentinel baseAddr + numNodes S sentinel ≤ baseAddr + idx.span ∧
    EnumeratorIndex.lWeightBase S sentinel baseAddr + numNodes S sentinel ≤ baseAddr + idx.span ∧
    EnumeratorIndex.lLeafParBase S sentinel baseAddr + numNodes S sentinel ≤ baseAddr + idx.span ∧
    EnumeratorIndex.scdawgBase S sentinel baseAddr + idx.scdawg.span ≤ baseAddr + idx.span ∧
    idx.rWaBase baseAddr + idx.rWA.span ≤ baseAddr + idx.span ∧
    idx.lWaBase baseAddr + idx.lWA.span ≤ baseAddr + idx.span := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs baseAddr
  omega

/-- Upper bounds for all sub-regions of `SCDAWGIndex` within `[scBase, scBase + sc.span)`. -/
theorem scFields_le_enum {w : ℕ} {S : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S}
    {hpos : 0 < S.length}
    (sc : SCDAWGIndex w S sentinel hno hpos) (scBase : ℕ) :
    SCDAWGIndex.nodeLenBase scBase + numNodes S sentinel ≤ scBase + sc.span ∧
    SCDAWGIndex.nodeOccBase S sentinel scBase + numNodes S sentinel ≤ scBase + sc.span ∧
    SCDAWGIndex.rStartBase S sentinel scBase + (numNodes S sentinel + 1) ≤ scBase + sc.span ∧
    SCDAWGIndex.rEdgeDstBase S sentinel scBase + eRight S sentinel ≤ scBase + sc.span ∧
    SCDAWGIndex.rEdgeLenBase S sentinel scBase + eRight S sentinel ≤ scBase + sc.span ∧
    SCDAWGIndex.rEdgeOccBase S sentinel scBase + eRight S sentinel ≤ scBase + sc.span ∧
    SCDAWGIndex.lStartBase S sentinel scBase + (numNodes S sentinel + 1) ≤ scBase + sc.span ∧
    SCDAWGIndex.lEdgeDstBase S sentinel scBase + eLeft S sentinel ≤ scBase + sc.span ∧
    SCDAWGIndex.lEdgeLenBase S sentinel scBase + eLeft S sentinel ≤ scBase + sc.span ∧
    SCDAWGIndex.lEdgeOccBase S sentinel scBase + eLeft S sentinel ≤ scBase + sc.span ∧
    scBase + 16 ≤ scBase + sc.span := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hsp⟩ := sc.layout_eqs scBase
  omega

/-! ## Section 2: Micro-programs for `enterLeftCode` -/

/-- Preserved invariant registers across `enterLeftCode w`, `enterRightCode w`, and stack steps. -/
@[expose] def enumKeepRegs : List (Fin 1200) :=
  [EnumReg.base, EnumReg.statePtr, erZero, erOne, erTwo, erThree, erScBase, erSink,
   erMode, erLam, erTargetR, erRStkBase, erLStkBase]

/-- Explicit membership characterization for `enumKeepRegs`. -/
theorem mem_enumKeepRegs_iff (r : Fin 1200) :
    r ∈ enumKeepRegs ↔
      r = EnumReg.base ∨ r = EnumReg.statePtr ∨ r = erZero ∨ r = erOne ∨ r = erTwo ∨
      r = erThree ∨ r = erScBase ∨ r = erSink ∨ r = erMode ∨ r = erLam ∨ r = erTargetR ∨
      r = erRStkBase ∨ r = erLStkBase := by
  simp [enumKeepRegs]

private def pushLeftEnumFrameCode : Code .standard 1200 :=
  ram[
    erTmp3 ← #8; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erV; erCurIdx ← *erTmp3;
    erTmp3 ← erTmp3 + erOne; erEndIdx ← *erTmp3;
    erCurIdx ← erCurIdx + erOne;
    erTmp ← erLSp + erLSp;
    erTmp ← erTmp + erTmp;
    erTmp ← erTmp + erLSp;
    erTmp ← erLStkBase + erTmp;
    *erTmp ← erV;
    erTmp ← erTmp + erOne; *erTmp ← erHp;
    erTmp ← erTmp + erOne; *erTmp ← erCurIdx;
    erTmp ← erTmp + erOne; *erTmp ← erEndIdx;
    erTmp ← erTmp + erOne; *erTmp ← erStar;
    erLSp ← erLSp + erOne
  ]

private def prepLeftJumpCode : Code .standard 1200 :=
  ram[
    erTmp ← erLam - erHp;
    erTmp3 ← #5; erTmp3 ← EnumReg.base + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erV; erTmp2 ← *erTmp3
  ]

private def prepLeftWaCode : Code .standard 1200 :=
  ram[
    erWaTarget ← erTmp2 - erTmp;
    erTmp3 ← EnumReg.base + erTwo; erWaBase ← *erTmp3;
    erWaNode ← erV
  ]

private def emitLeftJumpSinkCode : Code .standard 1200 :=
  ram[
    erTmp3 ← #6; erTmp3 ← EnumReg.base + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erV; erTmp4 ← *erTmp3;
    erTmp3 ← #5; erTmp3 ← EnumReg.base + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erTmp4; erTmp3 ← *erTmp3;
    erTmp2 ← erTmp2 - erTmp3;
    erTmp2 ← erHp + erTmp2;
    erTmp3 ← #8; erTmp3 ← erScBase + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erTmp4; erTmp3 ← *erTmp3;
    erTmp4 ← #11; erTmp4 ← erScBase + erTmp4; erTmp4 ← *erTmp4;
    erTmp4 ← erTmp4 + erTmp3; erTmp4 ← *erTmp4;
    EnumReg.outPos ← erTmp4 + erTmp2;
    EnumReg.hasNext ← erOne
  ]

private def emitLeftJumpNonSinkCode : Code .standard 1200 :=
  ram[
    erTmp3 ← #5; erTmp3 ← EnumReg.base + erTmp3; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erStar; erTmp3 ← *erTmp3;
    erTmp2 ← erTmp2 - erTmp3;
    erTmp2 ← erHp + erTmp2;
    erTmp3 ← erScBase + erThree; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erStar; erTmp3 ← *erTmp3;
    EnumReg.outPos ← erTmp3 + erTmp2;
    EnumReg.hasNext ← erOne
  ]

private def emitLeftBaseCode : Code .standard 1200 :=
  ram[
    erTmp3 ← erScBase + erThree; erTmp3 ← *erTmp3;
    erTmp3 ← erTmp3 + erV; erTmp3 ← *erTmp3;
    EnumReg.outPos ← erTmp3 + erHp;
    EnumReg.hasNext ← erOne
  ]

/-- **Left-tree WA-jump entry program** (`main.tex:560`): given `(erV = v, erHp = hp)` with
`LeftInv` and `EnumStackOrdered 0 hp lStk`, executes at most one Theorem 3 weighted-ancestor query
on `lWA`, pushes at most one frame `(v, hp, 1, v*, hp)` onto `lStk`, and yields the first
contextual occurrence into `EnumReg.outPos` (`EnumReg.hasNext ← 1`). -/
def enterLeftCode (w : ℕ) : Code .standard 1200 :=
  .branch (.lt erHp erLam)
    (.seq prepLeftJumpCode <|
     .seq (.branch (.lt erTmp2 erTmp)
       (ram[ erStar ← erSink ])
       (.seq prepLeftWaCode (.seq (callWA w) (ram[ erStar ← erWaAns ])))) <|
     .seq (.branch (.eq erStar erSink) emitLeftJumpSinkCode emitLeftJumpNonSinkCode) <|
     pushLeftEnumFrameCode)
    emitLeftBaseCode

/-! ## Section 3: Micro-program specs and `enterLeftCode_spec` -/

private theorem pushLeftEnumFrameCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel lam baseAddr statePtr : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    {lStk : List (EnumFrame (numNodes S sentinel))}
    {v stop : Fin (numNodes S sentinel)} {hp b : ℕ}
    (hv_ns : v ≠ sinkNode S sentinel) (hlen : lStk.length + 1 ≤ lam)
    {x : Data 1200}
    (hx1 : x.regs erOne = 1)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxlsb : x.regs erLStkBase = statePtr + 16 + 5 * lam + 8)
    (hxlsp : x.regs erLSp = lStk.length)
    (hxv : x.regs erV = v.val) (hxhp : x.regs erHp = hp) (hxst : x.regs erStar = stop.val)
    (hrep : idx.Rep baseAddr x.mem)
    (hstk : EnumStackRep (lCsrStart S sentinel) (statePtr + 16 + 5 * lam + 8) lStk x.mem) :
    let lStkBase := statePtr + 16 + 5 * lam + 8
    ∃ y, ExecWithin (B := .standard) w pushLeftEnumFrameCode x y 23 ∧
      (∀ a, a < lStkBase + 5 * lStk.length ∨ lStkBase + 5 * lStk.length + 5 ≤ a →
        y.mem a = x.mem a) ∧
      EnumStackRep (lCsrStart S sentinel) lStkBase ((v, hp, 1, stop, b) :: lStk) y.mem ∧
      y.regs erLSp = lStk.length + 1 ∧
      (∀ r : Fin 1200, r ∉ ([erTmp, erTmp3, erCurIdx, erEndIdx, erLSp] : List (Fin 1200)) →
        y.regs r = x.regs r) := by
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  set lStkBase := statePtr + 16 + 5 * lam + 8
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hsz : enumStateSize lam = 10 * lam + 32 := rfl
  have hvl := v.isLt
  have hdeg := outDegLeft_ge_two hv_ns
  have hsucc := lCsrStart_succ S sentinel v
  have hle_e := lCsrStart_le_eLeft S sentinel (v.val + 1)
  have hf8 : Fits w 8 := fits_small_enum hw (by omega)
  have hf_sc8 : Fits w (scBase + 8) := hidx_arena.of_le (by omega)
  have hf_ls0 : Fits w (SCDAWGIndex.lStartBase S sentinel scBase + v.val) :=
    hidx_arena.of_le (by omega)
  have hf_ls1 : Fits w (SCDAWGIndex.lStartBase S sentinel scBase + v.val + 1) :=
    hidx_arena.of_le (by omega)
  have hf_cur1 : Fits w (lCsrStart S sentinel v.val + 1) := hidx_arena.of_le (by omega)
  have hf_2s : Fits w (lStk.length + lStk.length) := hst_arena.of_le (by omega)
  have hf_4s : Fits w (lStk.length + lStk.length + (lStk.length + lStk.length)) :=
    hst_arena.of_le (by omega)
  have hf_5s : Fits w (lStk.length + lStk.length + (lStk.length + lStk.length) + lStk.length) :=
    hst_arena.of_le (by omega)
  have hf_a0 : Fits w (lStkBase + (lStk.length + lStk.length +
      (lStk.length + lStk.length) + lStk.length)) := hst_arena.of_le (by omega)
  have hf_a1 : Fits w (lStkBase + (lStk.length + lStk.length +
      (lStk.length + lStk.length) + lStk.length) + 1) := hst_arena.of_le (by omega)
  have hf_a2 : Fits w (lStkBase + (lStk.length + lStk.length +
      (lStk.length + lStk.length) + lStk.length) + 1 + 1) := hst_arena.of_le (by omega)
  have hf_a3 : Fits w (lStkBase + (lStk.length + lStk.length +
      (lStk.length + lStk.length) + lStk.length) + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hf_a4 : Fits w (lStkBase + (lStk.length + lStk.length +
      (lStk.length + lStk.length) + lStk.length) + 1 + 1 + 1 + 1) := hst_arena.of_le (by omega)
  have hf_sp1 : Fits w (lStk.length + 1) := hst_arena.of_le (by omega)
  have hhdr8 : x.mem (scBase + 8) = SCDAWGIndex.lStartBase S sentinel scBase := hrep.scdawg_rep.hdr8
  have hls0 : x.mem (SCDAWGIndex.lStartBase S sentinel scBase + v.val) =
      lCsrStart S sentinel v.val :=
    hrep.scdawg_rep.lStart_rep v.val (by omega)
  have hls1 : x.mem (SCDAWGIndex.lStartBase S sentinel scBase + v.val + 1) =
      lCsrStart S sentinel (v.val + 1) := by
    have ha : SCDAWGIndex.lStartBase S sentinel scBase + v.val + 1 =
        SCDAWGIndex.lStartBase S sentinel scBase + (v.val + 1) := by omega
    rw [ha]; exact hrep.scdawg_rep.lStart_rep (v.val + 1) (by omega)
  refine WP.exists_execWithin ?_
  unfold pushLeftEnumFrameCode
  wram_exec [hf8, hxsc, hf_sc8, hhdr8, hxv, hf_ls0, hls0, hx1, hf_ls1, hls1, hf_cur1, hxlsp,
    hf_2s, hf_4s, hf_5s, hxlsb, hf_a0, hf_a1, hxhp, hf_a2, hf_a3, hf_a4, hxst, hf_sp1]
  have h5s : lStkBase + (lStk.length + lStk.length +
      (lStk.length + lStk.length) + lStk.length) = lStkBase + 5 * lStk.length := by omega
  have hout : ∀ a, a < lStkBase + 5 * lStk.length ∨ lStkBase + 5 * lStk.length + 5 ≤ a →
      Function.update (Function.update (Function.update (Function.update
        (Function.update x.mem (lStkBase + 5 * lStk.length) v.val)
        (lStkBase + 5 * lStk.length + 1) hp)
        (lStkBase + 5 * lStk.length + 1 + 1) (lCsrStart S sentinel v.val + 1))
        (lStkBase + 5 * lStk.length + 1 + 1 + 1) (lCsrStart S sentinel (v.val + 1)))
        (lStkBase + 5 * lStk.length + 1 + 1 + 1 + 1) stop.val a = x.mem a := fun a ha => by
    simp only [Function.update_of_ne (by omega : a ≠ lStkBase + 5 * lStk.length + 1 + 1 + 1 + 1),
      Function.update_of_ne (by omega : a ≠ lStkBase + 5 * lStk.length + 1 + 1 + 1),
      Function.update_of_ne (by omega : a ≠ lStkBase + 5 * lStk.length + 1 + 1),
      Function.update_of_ne (by omega : a ≠ lStkBase + 5 * lStk.length + 1),
      Function.update_of_ne (by omega : a ≠ lStkBase + 5 * lStk.length)]
  refine ⟨fun a ha => by simpa [Data.write, Data.set, h5s] using hout a ha,
    enumStackRep_push hstk
      (fun a _ ha2 => by simpa [Data.write, Data.set, h5s] using hout a (Or.inl ha2))
      (by simp only [Data.write, Data.set, h5s,
            Function.update_of_ne
              (by omega : lStkBase + 5 * lStk.length ≠
                lStkBase + 5 * lStk.length + 1 + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : lStkBase + 5 * lStk.length ≠ lStkBase + 5 * lStk.length + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : lStkBase + 5 * lStk.length ≠ lStkBase + 5 * lStk.length + 1 + 1),
            Function.update_of_ne
              (by omega : lStkBase + 5 * lStk.length ≠ lStkBase + 5 * lStk.length + 1),
            Function.update_self])
      (by simp only [Data.write, Data.set, h5s,
            Function.update_of_ne
              (by omega : lStkBase + 5 * lStk.length + 1 ≠
                lStkBase + 5 * lStk.length + 1 + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : lStkBase + 5 * lStk.length + 1 ≠
                lStkBase + 5 * lStk.length + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : lStkBase + 5 * lStk.length + 1 ≠ lStkBase + 5 * lStk.length + 1 + 1),
            Function.update_self])
      (by have h2 : lStkBase + 5 * lStk.length + 2 = lStkBase + 5 * lStk.length + 1 + 1 := by omega
          simp only [Data.write, Data.set, h5s, h2,
            Function.update_of_ne
              (by omega : lStkBase + 5 * lStk.length + 1 + 1 ≠
                lStkBase + 5 * lStk.length + 1 + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : lStkBase + 5 * lStk.length + 1 + 1 ≠
                lStkBase + 5 * lStk.length + 1 + 1 + 1),
            Function.update_self])
      (by have h3 : lStkBase + 5 * lStk.length + 3 =
              lStkBase + 5 * lStk.length + 1 + 1 + 1 := by omega
          simp only [Data.write, Data.set, h5s, h3,
            Function.update_of_ne
              (by omega : lStkBase + 5 * lStk.length + 1 + 1 + 1 ≠
                lStkBase + 5 * lStk.length + 1 + 1 + 1 + 1),
            Function.update_self])
      (by have h4 : lStkBase + 5 * lStk.length + 4 =
              lStkBase + 5 * lStk.length + 1 + 1 + 1 + 1 := by omega
          simp only [Data.write, Data.set, h5s, h4, Function.update_self]),
    by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Data.write, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
    Function.update_of_ne hr.2.2.2.2]

private theorem prepLeftJumpCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel lam baseAddr hp : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hlam_fit : Fits w lam)
    {v : Fin (numNodes S sentinel)}
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr)
    (hxlam : x.regs erLam = lam) (hxv : x.regs erV = v.val) (hxhp : x.regs erHp = hp)
    (hrep : idx.Rep baseAddr x.mem) :
    ∃ y, ExecWithin (B := .standard) w prepLeftJumpCode x y 6 ∧
      y.mem = x.mem ∧
      y.regs erTmp = lam - hp ∧
      y.regs erTmp2 = lWeight (csrLeftDefault S sentinel) v ∧
      (∀ r : Fin 1200, r ∉ ([erTmp, erTmp2, erTmp3] : List (Fin 1200)) → y.regs r = x.regs r) := by
  have hif := idxFields_le_enum idx baseAddr
  have hf_sub : Fits w (lam - hp) := hlam_fit.of_le (Nat.sub_le _ _)
  have hf5 : Fits w 5 := fits_small_enum hw (by omega)
  have hf_b5 : Fits w (baseAddr + 5) := hidx_arena.of_le (by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs baseAddr; omega)
  have hf_lw : Fits w (EnumeratorIndex.lWeightBase S sentinel baseAddr + v.val) :=
    hidx_arena.of_le (by have := v.isLt; omega)
  have hhdr5 : x.mem (baseAddr + 5) = EnumeratorIndex.lWeightBase S sentinel baseAddr := hrep.hdr5
  have hlw : x.mem (EnumeratorIndex.lWeightBase S sentinel baseAddr + v.val) =
      lWeight (csrLeftDefault S sentinel) v := hrep.lWeight_rep v
  refine WP.exists_execWithin ?_
  unfold prepLeftJumpCode
  wram_exec [hxlam, hxhp, hf_sub, hf5, hxb, hf_b5, hhdr5, hxv, hf_lw, hlw]
  refine ⟨rfl, by wram_simp, by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2]

private theorem emitLeftJumpSinkCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel baseAddr hp : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hSlen : Fits w (S.length + 1))
    {v : Fin (numNodes S sentinel)} (hv_ns : v ≠ sinkNode S sentinel)
    (hocc_le :
      (csrLeftDefault S sentinel |>.edge (lLeafParent hno (csrLeftDefault S sentinel) v)
        (lLeafParent_ne_sink hno (csrLeftDefault S sentinel) hv_ns)).occPos +
      (hp + (lWeight (csrLeftDefault S sentinel) v -
        lWeight (csrLeftDefault S sentinel) (lLeafParent hno (csrLeftDefault S sentinel) v))) ≤
      S.length)
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr)
    (hx1 : x.regs erOne = 1)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxv : x.regs erV = v.val) (hxhp : x.regs erHp = hp)
    (hxt2 : x.regs erTmp2 = lWeight (csrLeftDefault S sentinel) v)
    (hrep : idx.Rep baseAddr x.mem) :
    let D := csrLeftDefault S sentinel
    let p := lLeafParent hno D v
    let hp_ns := lLeafParent_ne_sink hno D hv_ns
    ∃ y, ExecWithin (B := .standard) w emitLeftJumpSinkCode x y 24 ∧
      y.mem = x.mem ∧
      y.regs EnumReg.outPos = (D.edge p hp_ns).occPos + (hp + (lWeight D v - lWeight D p)) ∧
      y.regs EnumReg.hasNext = 1 ∧
      (∀ r : Fin 1200, r ∉ ([erTmp2, erTmp3, erTmp4, EnumReg.outPos, EnumReg.hasNext] :
          List (Fin 1200)) → y.regs r = x.regs r) := by
  let D := csrLeftDefault S sentinel
  let p := lLeafParent hno D v
  have hp_ns : p ≠ sinkNode S sentinel := lLeafParent_ne_sink hno D hv_ns
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hdeg : 2 ≤ (leftEdgesFrom S sentinel p).length := outDegLeft_ge_two hp_ns
  have hsucc := lCsrStart_succ S sentinel p
  have hle_e := lCsrStart_le_eLeft S sentinel (p.val + 1)
  have hf5 : Fits w 5 := fits_small_enum hw (by omega)
  have hf6 : Fits w 6 := fits_small_enum hw (by omega)
  have hf8 : Fits w 8 := fits_small_enum hw (by omega)
  have hf11 : Fits w 11 := fits_small_enum hw (by omega)
  have hf_b5 : Fits w (baseAddr + 5) := hidx_arena.of_le (by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs baseAddr; omega)
  have hf_b6 : Fits w (baseAddr + 6) := hidx_arena.of_le (by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs baseAddr; omega)
  have hf_lp : Fits w (EnumeratorIndex.lLeafParBase S sentinel baseAddr + v.val) :=
    hidx_arena.of_le (by have := v.isLt; omega)
  have hf_lwp : Fits w (EnumeratorIndex.lWeightBase S sentinel baseAddr + p.val) :=
    hidx_arena.of_le (by have := p.isLt; omega)
  have hf_wdiff : Fits w (lWeight D v - lWeight D p) :=
    hSlen.of_le (by have := lWeight_le hno D v; omega)
  have hf_hpp : Fits w (hp + (lWeight D v - lWeight D p)) :=
    hSlen.of_le (by dsimp only [D, p] at hocc_le ⊢; omega)
  have hf_sc8 : Fits w (scBase + 8) := hidx_arena.of_le (by omega)
  have hf_sc11 : Fits w (scBase + 11) := hidx_arena.of_le (by omega)
  have hf_lsp : Fits w (SCDAWGIndex.lStartBase S sentinel scBase + p.val) :=
    hidx_arena.of_le (by have := p.isLt; omega)
  have hf_leo : Fits w (SCDAWGIndex.lEdgeOccBase S sentinel scBase + lCsrStart S sentinel p.val) :=
    hidx_arena.of_le (by omega)
  have hf_out : Fits w ((D.edge p hp_ns).occPos + (hp + (lWeight D v - lWeight D p))) :=
    hSlen.of_le (by dsimp only [D, p] at hocc_le ⊢; omega)
  have hhdr6 : x.mem (baseAddr + 6) = EnumeratorIndex.lLeafParBase S sentinel baseAddr := hrep.hdr6
  have hlp : x.mem (EnumeratorIndex.lLeafParBase S sentinel baseAddr + v.val) = p.val :=
    hrep.lLeafPar_rep v
  have hhdr5 : x.mem (baseAddr + 5) = EnumeratorIndex.lWeightBase S sentinel baseAddr := hrep.hdr5
  have hlwp : x.mem (EnumeratorIndex.lWeightBase S sentinel baseAddr + p.val) = lWeight D p :=
    hrep.lWeight_rep p
  have hhdr8 : x.mem (scBase + 8) = SCDAWGIndex.lStartBase S sentinel scBase := hrep.scdawg_rep.hdr8
  have hlsp : x.mem (SCDAWGIndex.lStartBase S sentinel scBase + p.val) =
      lCsrStart S sentinel p.val := hrep.scdawg_rep.lStart_rep p.val (by have := p.isLt; omega)
  have hhdr11 : x.mem (scBase + 11) = SCDAWGIndex.lEdgeOccBase S sentinel scBase :=
    hrep.scdawg_rep.hdr11
  have hleo : x.mem (SCDAWGIndex.lEdgeOccBase S sentinel scBase + lCsrStart S sentinel p.val) =
      (D.edge p hp_ns).occPos := by
    have hlt : lCsrStart S sentinel p.val < eLeft S sentinel := by omega
    have h1 := hrep.scdawg_rep.lEdgeOcc_rep _ hlt
    have hget := csrLeftEdges_getElem_csr S sentinel p (j := 0) (by omega)
    simp only [Nat.add_zero] at hget
    change x.mem _ = _; rw [h1, hget, csrLeftDefault_edge]
  refine WP.exists_execWithin ?_
  unfold emitLeftJumpSinkCode
  wram_exec [hf6, hxb, hf_b6, hhdr6, hxv, hf_lp, hlp, hf5, hf_b5, hhdr5, hf_lwp, hlwp,
    hxt2, hf_wdiff, hxhp, hf_hpp, hf8, hxsc, hf_sc8, hhdr8, hf_lsp, hlsp, hf11, hf_sc11, hhdr11,
    hf_leo, hleo, hf_out, hx1]
  refine ⟨rfl, by wram_simp [D, p], by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
    Function.update_of_ne hr.2.2.2.2]

private theorem emitLeftJumpNonSinkCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel baseAddr hp : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hSlen : Fits w (S.length + 1))
    {v vStar : Fin (numNodes S sentinel)} (hvs_ns : vStar ≠ sinkNode S sentinel)
    (hocc_le : nodeOcc S sentinel vStar +
      (hp + (lWeight (csrLeftDefault S sentinel) v - lWeight (csrLeftDefault S sentinel) vStar)) ≤
      S.length)
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr)
    (hx1 : x.regs erOne = 1) (hx3 : x.regs erThree = 3)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxhp : x.regs erHp = hp) (hxst : x.regs erStar = vStar.val)
    (hxt2 : x.regs erTmp2 = lWeight (csrLeftDefault S sentinel) v)
    (hrep : idx.Rep baseAddr x.mem) :
    ∃ y, ExecWithin (B := .standard) w emitLeftJumpNonSinkCode x y 13 ∧
      y.mem = x.mem ∧
      y.regs EnumReg.outPos = nodeOcc S sentinel vStar +
        (hp + (lWeight (csrLeftDefault S sentinel) v - lWeight (csrLeftDefault S sentinel) vStar)) ∧
      y.regs EnumReg.hasNext = 1 ∧
      (∀ r : Fin 1200, r ∉ ([erTmp2, erTmp3, EnumReg.outPos, EnumReg.hasNext] : List (Fin 1200)) →
        y.regs r = x.regs r) := by
  set D := csrLeftDefault S sentinel
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hf5 : Fits w 5 := fits_small_enum hw (by omega)
  have hf_b5 : Fits w (baseAddr + 5) := hidx_arena.of_le (by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs baseAddr; omega)
  have hf_lws : Fits w (EnumeratorIndex.lWeightBase S sentinel baseAddr + vStar.val) :=
    hidx_arena.of_le (by have := vStar.isLt; omega)
  have hf_wdiff : Fits w (lWeight D v - lWeight D vStar) :=
    hSlen.of_le (by have := lWeight_le hno D v; omega)
  have hf_hps : Fits w (hp + (lWeight D v - lWeight D vStar)) := hSlen.of_le (by omega)
  have hf_sc3 : Fits w (scBase + 3) := hidx_arena.of_le (by omega)
  have hf_no : Fits w (SCDAWGIndex.nodeOccBase S sentinel scBase + vStar.val) :=
    hidx_arena.of_le (by have := vStar.isLt; omega)
  have hf_out : Fits w (nodeOcc S sentinel vStar + (hp + (lWeight D v - lWeight D vStar))) :=
    hSlen.of_le (by omega)
  have hhdr5 : x.mem (baseAddr + 5) = EnumeratorIndex.lWeightBase S sentinel baseAddr := hrep.hdr5
  have hlws : x.mem (EnumeratorIndex.lWeightBase S sentinel baseAddr + vStar.val) =
      lWeight D vStar := hrep.lWeight_rep vStar
  have hhdr3 : x.mem (scBase + 3) = SCDAWGIndex.nodeOccBase S sentinel scBase :=
    hrep.scdawg_rep.hdr3
  have hno_rep : x.mem (SCDAWGIndex.nodeOccBase S sentinel scBase + vStar.val) =
      nodeOcc S sentinel vStar := hrep.scdawg_rep.nodeOcc_rep vStar hvs_ns
  refine WP.exists_execWithin ?_
  unfold emitLeftJumpNonSinkCode
  wram_exec [hf5, hxb, hf_b5, hhdr5, hxst, hf_lws, hlws, hxt2, hf_wdiff, hxhp, hf_hps,
    hxsc, hx3, hf_sc3, hhdr3, hf_no, hno_rep, hf_out, hx1]
  refine ⟨rfl, by wram_simp, by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2]

private theorem emitLeftBaseCode_spec {w : ℕ}
    {S : List ℕ} {sentinel baseAddr hp : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hSlen : Fits w (S.length + 1))
    {v : Fin (numNodes S sentinel)} (hv_ns : v ≠ sinkNode S sentinel)
    (hocc_le : nodeOcc S sentinel v + hp ≤ S.length)
    {x : Data 1200}
    (hx1 : x.regs erOne = 1) (hx3 : x.regs erThree = 3)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxv : x.regs erV = v.val) (hxhp : x.regs erHp = hp)
    (hrep : idx.Rep baseAddr x.mem) :
    ∃ y, ExecWithin (B := .standard) w emitLeftBaseCode x y 6 ∧
      y.mem = x.mem ∧
      y.regs EnumReg.outPos = nodeOcc S sentinel v + hp ∧
      y.regs EnumReg.hasNext = 1 ∧
      (∀ r : Fin 1200, r ∉ ([erTmp3, EnumReg.outPos, EnumReg.hasNext] : List (Fin 1200)) →
        y.regs r = x.regs r) := by
  set scBase := EnumeratorIndex.scdawgBase S sentinel baseAddr
  have hif := idxFields_le_enum idx baseAddr
  have hscf := scFields_le_enum idx.scdawg scBase
  have hf_sc3 : Fits w (scBase + 3) := hidx_arena.of_le (by omega)
  have hf_no : Fits w (SCDAWGIndex.nodeOccBase S sentinel scBase + v.val) :=
    hidx_arena.of_le (by have := v.isLt; omega)
  have hf_out : Fits w (nodeOcc S sentinel v + hp) := hSlen.of_le (by omega)
  have hhdr3 : x.mem (scBase + 3) = SCDAWGIndex.nodeOccBase S sentinel scBase :=
    hrep.scdawg_rep.hdr3
  have hno_rep : x.mem (SCDAWGIndex.nodeOccBase S sentinel scBase + v.val) =
      nodeOcc S sentinel v := hrep.scdawg_rep.nodeOcc_rep v hv_ns
  refine WP.exists_execWithin ?_
  unfold emitLeftBaseCode
  wram_exec [hxsc, hx3, hf_sc3, hhdr3, hxv, hf_no, hno_rep, hxhp, hf_out, hx1]
  refine ⟨rfl, by wram_simp, by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2]

/-- **Exact `O(1 + log log(λ + 2))` specification of `enterLeftCode w`** (`main.tex:560`):
given `(v, hp)` satisfying `LeftInv` and `EnumStackOrdered 0 hp lStk`, executes in
`≤ 13000200 + 160 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)` instructions, modifies ONLY
`[lStkBase + 5 * lStk.length, lStkBase + 5 * lStk.length + 5)`, preserves `erRSp` and
`enumKeepRegs`, sets `hasNext = 1`, yields `p = y.regs EnumReg.outPos`, and produces `lStk'` with
`EnumStackOrdered 0 lam lStk'`, `∀ f ∈ lStk', LeftFrameValid hno P lam f`, and
`(leftOut S sentinel lam (lam + 1) v hp ++ lStk.flatMap (lEnumFrameOut hno lam)).Perm
  (p :: lStk'.flatMap (lEnumFrameOut hno lam))`. -/
theorem enterLeftCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S P W : List ℕ} {sentinel lam baseAddr statePtr : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    {hw_pos : 0 < w} (idx : EnumeratorIndex w S sentinel hno hpos hw_pos)
    (hSlen : Fits w (P.length + lam + S.length + 2))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hst_arena : Fits w (statePtr + enumStateSize lam))
    {v : Fin (numNodes S sentinel)} {hp : ℕ}
    {lStk : List (EnumFrame (numNodes S sentinel))}
    (hL : LeftInv S sentinel P v hp W)
    (hlOrd_hp : EnumStackOrdered 0 hp lStk)
    (hlOrd_lam : EnumStackOrdered 0 lam lStk)
    (hlVal : ∀ f ∈ lStk, LeftFrameValid hno P lam f)
    {x : Data 1200}
    (hxb : x.regs EnumReg.base = baseAddr)
    (hx1 : x.regs erOne = 1) (hx2 : x.regs erTwo = 2) (hx3 : x.regs erThree = 3)
    (hxsc : x.regs erScBase = EnumeratorIndex.scdawgBase S sentinel baseAddr)
    (hxsink : x.regs erSink = (sinkNode S sentinel).val)
    (hxlam : x.regs erLam = lam)
    (hxlsb : x.regs erLStkBase = statePtr + 16 + 5 * lam + 8)
    (hxlsp : x.regs erLSp = lStk.length)
    (hxv : x.regs erV = v.val) (hxhp : x.regs erHp = hp)
    (hrep : idx.Rep baseAddr x.mem)
    (hstk : EnumStackRep (lCsrStart S sentinel) (statePtr + 16 + 5 * lam + 8) lStk x.mem) :
    let lStkBase := statePtr + 16 + 5 * lam + 8
    ∃ (y : Data 1200) (lStk' : List (EnumFrame (numNodes S sentinel))),
      ExecWithin w (enterLeftCode w) x y
        (13000200 + 160 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)) ∧
      (∀ a, a < lStkBase + 5 * lStk.length ∨ lStkBase + 5 * lStk.length + 5 ≤ a →
        y.mem a = x.mem a) ∧
      y.regs EnumReg.hasNext = 1 ∧
      y.regs erLSp = lStk'.length ∧
      y.regs erRSp = x.regs erRSp ∧
      (∀ r ∈ enumKeepRegs, y.regs r = x.regs r) ∧
      EnumStackRep (lCsrStart S sentinel) lStkBase lStk' y.mem ∧
      EnumStackOrdered 0 lam lStk' ∧
      (∀ f ∈ lStk', LeftFrameValid hno P lam f) ∧
      (leftOut S sentinel lam (lam + 1) v hp ++ lStk.flatMap (lEnumFrameOut hno lam)).Perm
        (y.regs EnumReg.outPos :: lStk'.flatMap (lEnumFrameOut hno lam)) := by
  set D := csrLeftDefault S sentinel
  set T := leftEnumTree hno D
  set lStkBase := statePtr + 16 + 5 * lam + 8
  by_cases hlt : hp < lam
  · have hc_hp : (Cond.lt erHp erLam).Holds x := by simp [Cond.holds_lt, hxhp, hxlam, hlt]
    have hlen_lt : lStk.length + 1 ≤ lam := by have := hlOrd_hp.length_le; omega
    obtain ⟨x₁, hex1, hx1m, hx1t, hx1t2, hx1pres⟩ :=
      prepLeftJumpCode_spec hw idx hidx_arena (hSlen.of_le (by omega)) hxb hxlam hxv hxhp hrep
    have hx1t2' : x₁.regs erTmp2 = lWeight D v := hx1t2
    set vStar := lJump hno D lam v hp
    have hsp := lJump_spec (lam := lam) hno D hL.1 hlt
    -- Step 1: compute erStar = vStar.val
    have hstep_wa : ∃ x₂,
        ExecWithin w (.branch (.lt erTmp2 erTmp)
          (ram[ erStar ← erSink ])
          (.seq prepLeftWaCode (.seq (callWA w) (ram[ erStar ← erWaAns ])))) x₁ x₂
          (13000115 + 160 * (Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1)) ∧
        x₂.mem = x.mem ∧
        x₂.regs erStar = vStar.val ∧
        x₂.regs erTmp2 = lWeight D v ∧
        (∀ r : Fin 1200, r.val < 40 →
          r ∉ ([erStar, erWaBase, erWaNode, erWaTarget, erWaAns, erTmp3] : List (Fin 1200)) →
          x₂.regs r = x₁.regs r) := by
      by_cases hsm : lWeight D v < lam - hp
      · have hc_sm : (Cond.lt erTmp2 erTmp).Holds x₁ := by
          rw [Cond.holds_lt, hx1t, hx1t2']; exact hsm
        have hvs_eq : vStar = sinkNode S sentinel := lJump_of_lt hno D hsm
        let x₂ := x₁.set erStar (sinkNode S sentinel).val
        have hex2 : ExecWithin (B := .standard) w (ram[ erStar ← erSink ]) x₁ x₂ 1 := by
          have hs1 : x₁.regs erSink = (sinkNode S sentinel).val :=
            (hx1pres erSink (by decide)).trans hxsink
          simpa [x₂, hs1] using
            ExecWithin.copy (B := .standard) (w := w) (d := erStar) (s := erSink) (x := x₁)
        refine ⟨x₂, (ExecWithin.branch_pos hc_sm hex2).mono (by omega), hx1m,
          by simp [x₂, Data.set_regs, hvs_eq],
          by simp [x₂, Data.set_regs, Function.update_of_ne (by decide : erTmp2 ≠ erStar), hx1t2'],
          fun r _ hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            simp [x₂, Data.set_regs, Function.update_of_ne hr.1]⟩
      · have hc_sm : ¬ (Cond.lt erTmp2 erTmp).Holds x₁ := by
          rw [Cond.holds_lt, hx1t, hx1t2']; exact hsm
        have hif := idxFields_le_enum idx baseAddr
        have hf_b2 : Fits w (baseAddr + 2) := hidx_arena.of_le (by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsp⟩ := idx.layout_eqs baseAddr; omega)
        have hwt_fit : ∀ z : Fin (numNodes S sentinel), Fits w (lWeight D z) :=
          fun z => hSlen.of_le (by have := lWeight_le hno D z; omega)
        set t := lWeight D v - (lam - hp)
        have ht_fit : Fits w t := (hwt_fit v).of_le (Nat.sub_le _ _)
        have hx1b : x₁.regs EnumReg.base = baseAddr := (hx1pres _ (by decide)).trans hxb
        have hx12 : x₁.regs erTwo = 2 := (hx1pres _ (by decide)).trans hx2
        have hx1v : x₁.regs erV = v.val := (hx1pres _ (by decide)).trans hxv
        have hhdr2 : x₁.mem (baseAddr + 2) = idx.lWaBase baseAddr := by rw [hx1m]; exact hrep.hdr2
        have hprep : ∃ x₁', ExecWithin (B := .standard) w prepLeftWaCode x₁ x₁' 4 ∧
            x₁'.mem = x₁.mem ∧
            x₁'.regs erWaBase = idx.lWaBase baseAddr ∧
            x₁'.regs erWaNode = v.val ∧
            x₁'.regs erWaTarget = t ∧
            (∀ r : Fin 1200, r ∉ ([erWaTarget, erTmp3, erWaBase, erWaNode] : List (Fin 1200)) →
              x₁'.regs r = x₁.regs r) := by
          refine WP.exists_execWithin ?_
          unfold prepLeftWaCode
          wram_exec [hx1t2', hx1t, ht_fit, hx1b, hx12, hf_b2, hhdr2, hx1v]
          refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp [t], fun r hr => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
            Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2]
        obtain ⟨x₁', hex_p, hx1'm, hx1'b, hx1'n, hx1't, hx1'pres⟩ := hprep
        obtain ⟨x₁'', hex_wa, hx1''m, hx1''pres, hx1''res⟩ :=
          callWA_spec hw (lWeight_weaklyIncreasing hno D) hwt_fit idx.lWA v ht_fit
            (hidx_arena.of_le hif.2.2.2.2.2.2) hx1'b hx1'n hx1't
            (by rw [hx1'm, hx1m]; exact hrep.lWA_rep)
        have hwa_ne : T.weightedAncestor (lWeight D) v t ≠ none := by
          intro hn
          have hlt0 := (T.weightedAncestor_eq_none_iff (lWeight_weaklyIncreasing hno D)).mp hn
          rw [leftEnumTree_root, lWeight_sink] at hlt0; omega
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hwa_ne
        rw [ha] at hx1''res
        have hvs_eq : vStar = a := by
          unfold vStar; rw [lJump_of_ge hno D hsm]
          change (T.weightedAncestor (lWeight D) v t).getD _ = a; rw [ha]; rfl
        let x₂ := x₁''.set erStar a.val
        have hex_cp : ExecWithin (B := .standard) w (ram[ erStar ← erWaAns ]) x₁'' x₂ 1 := by
          simpa [x₂, hx1''res] using
            ExecWithin.copy (B := .standard) (w := w) (d := erStar) (s := erWaAns) (x := x₁'')
        have hll : Nat.log 2 (Nat.log 2 (lWeight D v - t + 2) + 2) + 1 ≤
            Nat.log 2 (Nat.log 2 (lam + 2) + 2) + 1 :=
          loglog_mono_enum (by omega)
        refine ⟨x₂, (ExecWithin.branch_neg hc_sm (hex_p.seq (hex_wa.seq hex_cp))).mono (by omega),
          hx1''m.trans (hx1'm.trans hx1m),
          by simp [x₂, Data.set_regs, hvs_eq],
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
    have hx2sink : x₂.regs erSink = (sinkNode S sentinel).val :=
      (hx2_get erSink (by decide) (by decide)).trans hxsink
    -- Step 2: emit lJumpFirstOut
    have hstep_em : ∃ x₃,
        ExecWithin w (.branch (.eq erStar erSink)
          emitLeftJumpSinkCode emitLeftJumpNonSinkCode) x₂ x₃ 25 ∧
        x₃.mem = x.mem ∧
        [x₃.regs EnumReg.outPos] = lJumpFirstOut hno D lam v hp ∧
        x₃.regs EnumReg.hasNext = 1 ∧
        (∀ r : Fin 1200, r ∉ ([erTmp2, erTmp3, erTmp4, EnumReg.outPos, EnumReg.hasNext] :
            List (Fin 1200)) → x₃.regs r = x₂.regs r) := by
      by_cases hvs : vStar = sinkNode S sentinel
      · have hc_s : (Cond.eq erStar erSink).Holds x₂ := by
          rw [Cond.holds_eq, hx2star, hx2sink]; exact congrArg Fin.val hvs
        let p := lLeafParent hno D v
        have hp_ns := lLeafParent_ne_sink hno D hL.1
        have hps := lLeafParent_spec hno D hL.1
        have hLp := leftInv_along_tree hno hL hps.1 hp_ns
        have hocc_le : (D.edge p hp_ns).occPos + (hp + (lWeight D v - lWeight D p)) ≤ S.length := by
          obtain ⟨_, c, hc, he_mk⟩ := mem_leftEdgesFrom_iff.mp (D.mem_edges p hp_ns)
          have hst := leftEdge_step hno hLp hc
          have hmem : (D.edge p hp_ns).occPos ∈ occursPos S (nodeLabel S sentinel p) := by
            rw [he_mk]; exact (hst.1 (by rw [← he_mk]; exact hps.2.2)).1
          have hle := (hLp.occursAt hmem).1.1
          dsimp only [D, p] at hle ⊢; omega
        obtain ⟨x₃, hex3, hx3m, hx3out, hx3has, hx3pres⟩ :=
          emitLeftJumpSinkCode_spec hw idx hidx_arena (hSlen.of_le (by omega)) hL.1 hocc_le
            ((hx2_get _ (by decide) (by decide)).trans hxb)
            ((hx2_get _ (by decide) (by decide)).trans hx1)
            ((hx2_get _ (by decide) (by decide)).trans hxsc)
            ((hx2_get _ (by decide) (by decide)).trans hxv)
            ((hx2_get _ (by decide) (by decide)).trans hxhp)
            hx2t2 (by rw [hx2m]; exact hrep)
        refine ⟨x₃, (ExecWithin.branch_pos hc_s hex3).mono (by omega), hx3m.trans hx2m, ?_,
          hx3has, hx3pres⟩
        rw [lJumpFirstOut_of_sink hno D hL.1 hvs]; exact congrArg (fun a => [a]) hx3out
      · have hc_s : ¬ (Cond.eq erStar erSink).Holds x₂ := by
          rw [Cond.holds_eq, hx2star, hx2sink]; intro h; exact hvs (Fin.ext h)
        have hLstar := leftInv_along_tree hno hL hsp.1 hvs
        have hocc_le : nodeOcc S sentinel vStar + (hp + (lWeight D v - lWeight D vStar)) ≤
            S.length := by
          have hle := (hLstar.occursAt (nodeOcc_mem_occursPos hvs)).1.1
          dsimp only [D, vStar] at hle ⊢; omega
        obtain ⟨x₃, hex3, hx3m, hx3out, hx3has, hx3pres⟩ :=
          emitLeftJumpNonSinkCode_spec hw idx hidx_arena (hSlen.of_le (by omega)) hvs hocc_le
            ((hx2_get _ (by decide) (by decide)).trans hxb)
            ((hx2_get _ (by decide) (by decide)).trans hx1)
            ((hx2_get _ (by decide) (by decide)).trans hx3)
            ((hx2_get _ (by decide) (by decide)).trans hxsc)
            ((hx2_get _ (by decide) (by decide)).trans hxhp)
            hx2star hx2t2 (by rw [hx2m]; exact hrep)
        refine ⟨x₃, (ExecWithin.branch_neg hc_s hex3).mono (by omega), hx3m.trans hx2m, ?_,
          hx3has, fun r hr => hx3pres r (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢
            exact ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2⟩)⟩
        rw [lJumpFirstOut_of_nonSink hno D hvs]; exact congrArg (fun a => [a]) hx3out
    obtain ⟨x₃, hex3, hx3m, hx3out, hx3has, hx3pres⟩ := hstep_em
    -- Step 3: push (v, hp, 1, vStar, hp) onto lStk
    obtain ⟨y, hex4, hyout, hystk, hylsp, hypres⟩ :=
      pushLeftEnumFrameCode_spec hw idx hidx_arena hst_arena (b := hp) hL.1 hlen_lt
        ((hx3pres _ (by decide)).trans ((hx2_get _ (by decide) (by decide)).trans hx1))
        ((hx3pres _ (by decide)).trans ((hx2_get _ (by decide) (by decide)).trans hxsc))
        ((hx3pres _ (by decide)).trans ((hx2_get _ (by decide) (by decide)).trans hxlsb))
        ((hx3pres _ (by decide)).trans ((hx2_get _ (by decide) (by decide)).trans hxlsp))
        ((hx3pres _ (by decide)).trans ((hx2_get _ (by decide) (by decide)).trans hxv))
        ((hx3pres _ (by decide)).trans ((hx2_get _ (by decide) (by decide)).trans hxhp))
        ((hx3pres _ (by decide)).trans hx2star)
        (by rw [hx3m]; exact hrep) (by rw [hx3m]; exact hstk)
    have hperm_jump := leftOut_perm_lJump (lam := lam) hno D (T.depth v - T.depth vStar) v hp
      hL.1 hlt rfl
    have hchain := lEnumFrameOut_eq_chain (lam := lam) (h' := hp) (b := hp) hno hsp.1 hsp.2.1
      (fun z hzv hsz hne => (hsp.2.2.1 z hzv hsz hne).1)
    have hperm : (leftOut S sentinel lam (lam + 1) v hp ++
        lStk.flatMap (lEnumFrameOut hno lam)).Perm
        (y.regs EnumReg.outPos ::
          ((v, hp, 1, vStar, hp) :: lStk).flatMap (lEnumFrameOut hno lam)) := by
      rw [hypres EnumReg.outPos (by decide)]
      rw [List.flatMap_cons, ← List.cons_append, ← List.singleton_append, hx3out]
      dsimp only [vStar] at hchain ⊢
      rw [hchain]
      exact hperm_jump.append_right _
    have hdeg_v := outDegLeft_ge_two hL.1
    have hfv : LeftFrameValid hno P lam (v, hp, 1, vStar, hp) :=
      ⟨⟨W, hL⟩, hsp.1, hsp.2.1, le_rfl, by omega, hsp.2.2.1⟩
    refine ⟨y, (v, hp, 1, vStar, hp) :: lStk,
      (ExecWithin.branch_pos hc_hp (hex1.seq (hex2.seq (hex3.seq hex4)))).mono (by omega),
      fun a ha => (hyout a ha).trans (congrFun hx3m a),
      (hypres EnumReg.hasNext (by decide)).trans hx3has,
      by simpa using hylsp,
      (hypres erRSp (by decide)).trans ((hx3pres erRSp (by decide)).trans
        (hx2_get erRSp (by decide) (by decide))),
      fun r hr => ?_, hystk, ⟨Nat.zero_le _, hlt, le_rfl, hlOrd_hp⟩,
      fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hm
        · exact hfv
        · exact hlVal f hm, hperm⟩
    simp only [enumKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hypres _ (by decide)).trans ((hx3pres _ (by decide)).trans
        (hx2_get _ (by decide) (by decide)))
  · have hc_hp : ¬ (Cond.lt erHp erLam).Holds x := by simp [Cond.holds_lt, hxhp, hxlam, hlt]
    have hge : lam ≤ hp := by omega
    have hocc_le : nodeOcc S sentinel v + hp ≤ S.length := by
      have := (hL.occursAt (nodeOcc_mem_occursPos hL.1)).1.1; omega
    obtain ⟨y, hex1, hym, hyout, hyhas, hypres⟩ :=
      emitLeftBaseCode_spec idx hidx_arena (hSlen.of_le (by omega)) hL.1 hocc_le
        hx1 hx3 hxsc hxv hxhp hrep
    refine ⟨y, lStk, (ExecWithin.branch_neg hc_hp hex1).mono (by omega),
      fun a _ => congrFun hym a, hyhas,
      (hypres erLSp (by decide)).trans hxlsp, hypres erRSp (by decide),
      fun r hr => ?_, by rw [hym]; exact hstk, hlOrd_lam, hlVal, ?_⟩
    · simp only [enumKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hypres _ (by decide)
    · rw [leftOut_of_ge _ _ _ _ _ hge, hyout]; exact List.Perm.refl _

end Papers.arxiv_2606_31030.Enumerator
