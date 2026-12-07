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

public import Papers.arxiv_2606_31030.CDAWGGrammarProg
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.WramOmega

/-!
# Phase 1 Word-RAM Program: `O(m)` Blind Search on `CDAWGIndex`

This module implements and verifies Phase 1 of the Belazzougui–Cunial blind search
(`main.tex:387-411`): walking `≤ m` outgoing right-edges of `CDAWG(S)` via `O(1)` FKS dictionary
lookups (`HashTableProg.lean`) and recording the traversed right-edge indices in `[scratch,
scratch + m)`.

## Main definitions

* `Papers.arxiv_2606_31030.CDAWGGrammar.setBlindCond`: updates loop continuation flag `rI`.
* `Papers.arxiv_2606_31030.CDAWGGrammar.blindStepBody`: single FKS outgoing right-edge step.
* `Papers.arxiv_2606_31030.CDAWGGrammar.EdgeArrRep`: scratch array invariant for recorded
  edge indices.

## Main results

* `Papers.arxiv_2606_31030.CDAWGGrammar.blindPhase_spec`: exact correspondence between the
  Word-RAM blind-search loop (`≤ 165 * (m - h) + 10` instructions) and `blindSearchAux`.
-/

public section

namespace Papers.arxiv_2606_31030.CDAWGGrammar

open Cslib.WordRAM
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.FKS
open Papers.arxiv_2606_31030.LevelAncestor

/-- Set `rI ← 1` iff `rOk = 1 ∧ rH < SearchReg.patLen`, else `0`. -/
def setBlindCond : Code .standard 920 :=
  .branch (.eq rOk rOne)
    (.branch (.lt rH SearchReg.patLen) (ram[ rI ← #1 ]) (ram[ rI ← #0 ]))
    (ram[ rI ← #0 ])

/-- One blind-search step: look up outgoing right-edge from `rU` labeled by `P[rH]`. -/
def blindStepBody : Code .standard 920 :=
  .seq (ram[
    rTmp ← SearchReg.patPtr + rH; rChar ← *rTmp;
    rTmp ← #6; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
    rTmp ← rTmp + rU; rTmp2 ← *rTmp
  ]) <|
  .seq (callFKS rTmp2 rChar rFksFound rEdgeIdx rDummy) <|
  .branch (.eq rFksFound rOne)
    (ram[
      rTmp ← SearchReg.scratch + rNEdges; *rTmp ← rEdgeIdx;
      rPrevU ← rU; rPrevH ← rH; rLastEdge ← rEdgeIdx;
      rNEdges ← rNEdges + rOne;
      rTmp ← #7; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
      rTmp ← rTmp + rEdgeIdx; rU ← *rTmp;
      rTmp ← #8; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
      rTmp ← rTmp + rEdgeIdx; rTmp3 ← *rTmp;
      rH ← rH + rTmp3
    ])
    (ram[ rOk ← #0 ])

/-- Single-instruction no-op (`rZero ← rZero`) preserving all registers and memory. -/
theorem noop_exec {w : ℕ} (x : Data 920) :
    ExecWithin (B := .standard) w (ram[ rZero ← rZero ]) x x 1 := by
  simpa [Data.set, Function.update_eq_self] using
    ExecWithin.copy (B := .standard) (w := w) (d := rZero) (s := rZero) (x := x)

/-- Small constants `< 16` fit in every word width `w ≥ 4`. -/
theorem fits_small {w k : ℕ} (hw : 4 ≤ w) (hk : k < 16) : Fits w k := by
  change k < 2 ^ w
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega

private theorem edge_length_pos_and_le {S : List ℕ} {sentinel : ℕ} (hno : sentinel ∉ S)
    {e : RightEdge (numNodes S sentinel)} (he : e ∈ allRightEdges S sentinel) :
    0 < e.label.length ∧ e.label.length ≤ S.length + 1 := by
  obtain ⟨u, hns, c, hc, rfl⟩ := mem_allRightEdges_iff.mp he
  have hsp := mkRightEdge_spec hno hns hc
  refine ⟨hsp.2.1, ?_⟩
  by_cases hdst : (mkRightEdge S sentinel u c).dst = sinkNode S sentinel
  · have hsink := hsp.2.2.2.1 hdst; omega
  · have hns' := hsp.2.2.2.2 hdst
    have hocc := (mem_occursPos.mp hns'.2.2.2.2.2.2).1
    simp only [List.length_append] at hocc; omega

/-- Specification of `setBlindCond`: updates `rI` in `≤ 4` instructions. -/
theorem setBlindCond_spec {w m h ok : ℕ} (hw : 4 ≤ w) {x : Data 920}
    (hxo : x.regs rOne = 1) (hxok : x.regs rOk = ok) (hxh : x.regs rH = h)
    (hxm : x.regs SearchReg.patLen = m) :
    ∃ y, ExecWithin w setBlindCond x y 4 ∧
      y.mem = x.mem ∧
      y.regs rI = (if ok = 1 ∧ h < m then 1 else 0) ∧
      (∀ r : Fin 920, r ≠ rI → y.regs r = x.regs r) := by
  have hf1 : Fits w 1 := fits_small hw (by omega)
  by_cases hok1 : ok = 1
  · have hc1 : (Cond.eq rOk rOne).Holds x := by simp [Cond.holds_eq, hxok, hxo, hok1]
    by_cases hlt : h < m
    · have hc2 : (Cond.lt rH SearchReg.patLen).Holds x := by simp [Cond.holds_lt, hxh, hxm, hlt]
      refine ⟨x.set rI 1, (ExecWithin.branch_pos hc1 (ExecWithin.branch_pos hc2
          (by simpa [Data.set] using
            ExecWithin.const (B := .standard) (w := w) (d := rI) (x := x) hf1))).mono (by omega),
        rfl, by simp [Data.set_regs, hok1, hlt],
        fun r hr => by simp [Data.set_regs, Function.update_of_ne hr]⟩
    · have hc2 : ¬ (Cond.lt rH SearchReg.patLen).Holds x := by simp [Cond.holds_lt, hxh, hxm, hlt]
      refine ⟨x.set rI 0, (ExecWithin.branch_pos hc1 (ExecWithin.branch_neg hc2
          (by simpa [Data.set] using
            ExecWithin.const (B := .standard) (w := w) (d := rI) (x := x) (fits_zero w)))).mono
          (by omega),
        rfl, by simp [Data.set_regs, hok1, hlt],
        fun r hr => by simp [Data.set_regs, Function.update_of_ne hr]⟩
  · have hc1 : ¬ (Cond.eq rOk rOne).Holds x := by simp [Cond.holds_eq, hxok, hxo, hok1]
    refine ⟨x.set rI 0, (ExecWithin.branch_neg hc1
        (by simpa [Data.set] using
          ExecWithin.const (B := .standard) (w := w) (d := rI) (x := x) (fits_zero w))).mono
        (by omega),
      rfl, by simp [Data.set_regs, hok1],
      fun r hr => by simp [Data.set_regs, Function.update_of_ne hr]⟩

/-- Scratch RAM invariant for recorded blind-search right-edge indices (`acc.reverse`). -/
@[expose] def EdgeArrRep (S : List ℕ) (sentinel : ℕ) (scratchAddr : ℕ)
    (acc : List (RightEdge (numNodes S sentinel))) (mem : ℕ → ℕ) : Prop :=
  ∀ k (hk : k < acc.length),
    mem (scratchAddr + k) =
      rightEdgeIdx S sentinel (acc.reverse[k]'(by simp only [List.length_reverse]; exact hk))

/-- **Phase 1 blind-search specification**: executes the `O(m)` FKS blind-search loop in
`≤ 165 * (P.length - h) + 10` instructions, faithfully matching `blindSearchAux`. -/
theorem blindPhase_spec {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (hPfit : ∀ c ∈ P, Fits w c)
    (idx : CDAWGIndex w S sentinel hno hpos)
    {baseAddr patPtr scratchAddr : ℕ}
    (hSfit_len : Fits w (P.length + S.length + 1))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hpat_arena : Fits w (patPtr + P.length))
    (hscr_arena : Fits w (scratchAddr + 5 * P.length + 16))
    (hdisj_idx : baseAddr + idx.span ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ baseAddr)
    (hdisj_pat : patPtr + P.length ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ patPtr) :
    ∀ fuel (u : Fin (numNodes S sentinel)) (h : ℕ)
      (acc : List (RightEdge (numNodes S sentinel))) (x : Data 920),
      (h < P.length → P.length ≤ h + fuel) →
      acc.length ≤ h →
      (h < P.length → acc.length < P.length) →
      x.regs SearchReg.base = baseAddr →
      x.regs SearchReg.patPtr = patPtr →
      x.regs SearchReg.patLen = P.length →
      x.regs SearchReg.scratch = scratchAddr →
      x.regs rZero = 0 → x.regs rOne = 1 → x.regs rTwo = 2 →
      x.regs rU = u.val → x.regs rH = h → x.regs rNEdges = acc.length →
      x.regs rOk = 1 →
      x.regs rI = (if h < P.length then 1 else 0) →
      (∀ hne : acc ≠ [],
        x.regs rLastEdge = rightEdgeIdx S sentinel (acc.head hne) ∧
        x.regs rPrevU = (acc.head hne).src.val ∧
        x.regs rPrevH + (acc.head hne).label.length = h) →
      idx.Rep baseAddr x.mem →
      (∀ i (hi : i < P.length), x.mem (patPtr + i) = P[i]'hi) →
      EdgeArrRep S sentinel scratchAddr acc x.mem →
      ∃ y, ExecWithin w (.loop (.eq rI rOne) (.seq blindStepBody setBlindCond))
          x y (165 * (P.length - h) + 10) ∧
        (∀ a, a < scratchAddr ∨ scratchAddr + P.length ≤ a → y.mem a = x.mem a) ∧
        y.regs SearchReg.base = baseAddr ∧ y.regs SearchReg.patPtr = patPtr ∧
        y.regs SearchReg.patLen = P.length ∧ y.regs SearchReg.scratch = scratchAddr ∧
        y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧
        match blindSearchAux S sentinel P fuel u h acc with
        | none => y.regs rOk = 0
        | some (u_end, h_end, edges) =>
          y.regs rOk = 1 ∧ y.regs rU = u_end.val ∧ y.regs rH = h_end ∧
          y.regs rNEdges = edges.length ∧
          (∀ k (hk : k < edges.length),
            y.mem (scratchAddr + k) = rightEdgeIdx S sentinel (edges[k]'hk)) ∧
          (∀ hne : edges ≠ [],
            y.regs rLastEdge = rightEdgeIdx S sentinel (edges.getLast hne) ∧
            y.regs rPrevU = (edges.getLast hne).src.val ∧
            y.regs rPrevH + (edges.getLast hne).label.length = h_end) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u h acc x hfuel _ _ hxb hxp hxm hxs hxz hxo hx2 hxu hxh hxn hxok hxi hlast _ _ hear
    have hge : P.length ≤ h := by by_contra hlt; push Not at hlt; have := hfuel hlt; omega
    have hxi0 : x.regs rI = 0 := by rw [hxi, ite_eq_right (by omega)]
    have hc : ¬ (Cond.eq rI rOne).Holds x := by simp [Cond.holds_eq, hxi0, hxo]
    refine ⟨x, (ExecWithin.loop_exit hc).mono (by omega), fun _ _ => rfl,
      hxb, hxp, hxm, hxs, hxz, hxo, hx2, ?_⟩
    rw [blindSearchAux_of_ge_public S sentinel P 0 u acc hge]
    refine ⟨hxok, hxu, hxh, by simpa using hxn, fun k hk => hear k (by simpa using hk), ?_⟩
    intro hne
    have hne_acc : acc ≠ [] := fun h0 => hne (by simp [h0])
    have hgl : acc.reverse.getLast hne = acc.head hne_acc := by
      cases acc with
      | nil => exact absurd rfl hne_acc
      | cons a as => simp [List.reverse_cons]
    rw [hgl]; exact hlast hne_acc
  | succ f ih =>
    intro u h acc x hfuel hacc_le hacc_lt hxb hxp hxm hxs hxz hxo hx2 hxu hxh hxn hxok hxi hlast
      hrep hpat hear
    by_cases hlt : h < P.length
    · have hxi1 : x.regs rI = 1 := by rw [hxi, ite_eq_left hlt]
      have hcond_loop : (Cond.eq rI rOne).Holds x := by simp [Cond.holds_eq, hxi1, hxo]
      have hf6 : Fits w 6 := fits_small hw (by omega)
      have hf7 : Fits w 7 := fits_small hw (by omega)
      have hf8 : Fits w 8 := fits_small hw (by omega)
      have hf_ph : Fits w (patPtr + h) := hpat_arena.of_le (by omega)
      have hf_b6 : Fits w (baseAddr + 6) := hidx_arena.of_le (by
        obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14,
          ho15⟩ := idx.layout_eqs baseAddr; omega)
      have hf_fks_ptr : Fits w (CDAWGIndex.nodeFksBase S sentinel baseAddr + u.val) :=
        hidx_arena.of_le (by
          obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14,
            ho15⟩ := idx.layout_eqs baseAddr
          have := u.isLt; omega)
      have hload1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
          rTmp ← SearchReg.patPtr + rH; rChar ← *rTmp;
          rTmp ← #6; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
          rTmp ← rTmp + rU; rTmp2 ← *rTmp ]) x x₁ 7 ∧
          x₁.mem = x.mem ∧ x₁.regs rChar = P[h]'hlt ∧
          x₁.regs rTmp2 = idx.fksTableBase baseAddr u ∧
          (∀ r : Fin 920,
            r ∉ ([rTmp, rChar, rTmp2] : List (Fin 920)) → x₁.regs r = x.regs r) := by
        refine WP.exists_execWithin ?_
        have hph := hpat h hlt
        have hb6 := hrep.hdr6
        have hnf := hrep.nodeFks_rep u
        wram_exec [hxp, hxh, hf_ph, hph, hf6, hxb, hf_b6, hb6, hxu, hf_fks_ptr, hnf]
        refine ⟨rfl, by wram_simp, by wram_simp, fun r hr => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
          Function.update_of_ne hr.2.2]
      obtain ⟨x₁, hex1, hx1m, hx1c, hx1t2, hx1pres⟩ := hload1
      have hPch_fit : Fits w (P[h]'hlt) := hPfit _ (List.getElem_mem hlt)
      have hfks_arena : Fits w (idx.fksTableBase baseAddr u + (idx.fksTables u).span) :=
        hidx_arena.of_le (idx.fksTableBase_add_le baseAddr u)
      obtain ⟨x₂, hex2, hx2m, hx2pres, hx2res⟩ :=
        callFKS_spec hw (rightEdgeEntries_nodup hno u)
          (idx.fksTables u) rTmp2 rChar rFksFound rEdgeIdx rDummy
          (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩
          hx1t2 hx1c hPch_fit hfks_arena (by rw [hx1m]; exact hrep.fks_rep u)
      have hx2m' : x₂.mem = x.mem := hx2m.trans hx1m
      have hget2 : ∀ r : Fin 920, r.val < 32 →
          r ∉ ([rTmp, rChar, rTmp2, rFksFound, rEdgeIdx, rDummy] : List (Fin 920)) →
          x₂.regs r = x.regs r := fun r hr hmem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
        exact (hx2pres r hr hmem.2.2.2.1 hmem.2.2.2.2.1 hmem.2.2.2.2.2).trans
          (hx1pres r (by simp [hmem.1, hmem.2.1, hmem.2.2.1]))
      have hx2o : x₂.regs rOne = 1 := (hget2 rOne (by decide) (by decide)).trans hxo
      rw [listLookup_rightEdgeEntries hno u (P[h]'hlt)] at hx2res
      rw [blindSearchAux_succ_of_lt S sentinel P f u hlt acc]
      cases hfind : findRightEdge S sentinel u (P[h]'hlt) with
      | none =>
        rw [hfind] at hx2res
        simp only [Option.map_none] at hx2res
        have hcf : ¬ (Cond.eq rFksFound rOne).Holds x₂ := by simp [Cond.holds_eq, hx2res, hx2o]
        let x₃ := x₂.set rOk 0
        have hex3 : ExecWithin (B := .standard) w (ram[ rOk ← #0 ]) x₂ x₃ 1 := by
          simpa [x₃, Data.set] using
            ExecWithin.const (B := .standard) (w := w) (d := rOk) (x := x₂) (fits_zero w)
        have hx3o : x₃.regs rOne = 1 := by
          simpa [x₃, Data.set_regs, Function.update_of_ne (by decide : rOne ≠ rOk)] using hx2o
        have hx3h : x₃.regs rH = h := by
          simpa [x₃, Data.set_regs, Function.update_of_ne (by decide : rH ≠ rOk)] using
            (hget2 rH (by decide) (by decide)).trans hxh
        have hx3ml : x₃.regs SearchReg.patLen = P.length := by
          simpa [x₃, Data.set_regs, Function.update_of_ne (by decide : SearchReg.patLen ≠ rOk)]
            using (hget2 SearchReg.patLen (by decide) (by decide)).trans hxm
        obtain ⟨x₄, hex4, hx4m, hx4i, hx4pres⟩ :=
          setBlindCond_spec hw hx3o (by simp [x₃, Data.set_regs] : x₃.regs rOk = 0) hx3h hx3ml
        have hx4i0 : x₄.regs rI = 0 := by simpa using hx4i
        have hx4o : x₄.regs rOne = 1 := (hx4pres rOne (by decide)).trans hx3o
        have hce : ¬ (Cond.eq rI rOne).Holds x₄ := by simp [Cond.holds_eq, hx4i0, hx4o]
        have hexit : ExecWithin (B := .standard) w
            (.loop (.eq rI rOne) (.seq blindStepBody setBlindCond)) x₄ x₄ 2 :=
          ExecWithin.loop_exit hce
        have hget4 : ∀ r : Fin 920, r.val < 32 →
            r ∉ ([rTmp, rChar, rTmp2, rFksFound, rEdgeIdx, rDummy, rOk, rI] : List (Fin 920)) →
            x₄.regs r = x.regs r := fun r hr hmem => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
          rw [hx4pres r hmem.2.2.2.2.2.2.2]
          simp only [x₃, Data.set_regs, Function.update_of_ne hmem.2.2.2.2.2.2.1]
          exact hget2 r hr (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1,
            hmem.2.2.2.2.1, hmem.2.2.2.2.2.1])
        have hstep := ExecWithin.loop_iter hcond_loop
          ((hex1.seq (hex2.seq (ExecWithin.branch_neg hcf hex3))).seq hex4) hexit
        refine ⟨x₄, hstep.mono (by omega), fun a _ => congrFun (hx4m.trans hx2m') a,
          (hget4 _ (by decide) (by decide)).trans hxb, (hget4 _ (by decide) (by decide)).trans hxp,
          (hget4 _ (by decide) (by decide)).trans hxm, (hget4 _ (by decide) (by decide)).trans hxs,
          (hget4 _ (by decide) (by decide)).trans hxz, hx4o,
          (hget4 _ (by decide) (by decide)).trans hx2,
          (hx4pres rOk (by decide)).trans (by simp [x₃, Data.set_regs])⟩
      | some e =>
        rw [hfind] at hx2res
        simp only [Option.map_some] at hx2res
        have he_spec := (findRightEdge_eq_some_iff hno).mp hfind
        have he_all : e ∈ allRightEdges S sentinel :=
          mem_allRightEdges_iff.mpr ⟨u, he_spec.1, P[h]'hlt, he_spec.2.1, he_spec.2.2⟩
        have he_idx_lt : rightEdgeIdx S sentinel e < eRight S sentinel := rightEdgeIdx_lt he_all
        have he_get : (allRightEdges S sentinel)[rightEdgeIdx S sentinel e]'he_idx_lt = e :=
          allRightEdges_getElem_rightEdgeIdx he_all
        have ⟨he_lpos, he_lle⟩ := edge_length_pos_and_le hno he_all
        have hcf : (Cond.eq rFksFound rOne).Holds x₂ := by
          simp [Cond.holds_eq, hx2res.1, hx2o]
        have hacc_lt_P : acc.length < P.length := hacc_lt hlt
        have hf_sc_acc : Fits w (scratchAddr + acc.length) := hscr_arena.of_le (by omega)
        have hf_acc1 : Fits w (acc.length + 1) := hscr_arena.of_le (by omega)
        have ⟨hspan_ge16, hspan_edst, hspan_elen, hbase_le_edst, hbase_le_elen⟩ :
            16 ≤ idx.span ∧
            CDAWGIndex.edgeDstBase S sentinel baseAddr + rightEdgeIdx S sentinel e <
              baseAddr + idx.span ∧
            CDAWGIndex.edgeLenBase S sentinel baseAddr + rightEdgeIdx S sentinel e <
              baseAddr + idx.span ∧
            baseAddr ≤ CDAWGIndex.edgeDstBase S sentinel baseAddr + rightEdgeIdx S sentinel e ∧
            baseAddr ≤ CDAWGIndex.edgeLenBase S sentinel baseAddr + rightEdgeIdx S sentinel e := by
          obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, ho12, ho13, ho14,
            ho15⟩ := idx.layout_eqs baseAddr
          omega
        have hf_b7 : Fits w (baseAddr + 7) := hidx_arena.of_le (by omega)
        have hf_b8 : Fits w (baseAddr + 8) := hidx_arena.of_le (by omega)
        have hf_edst : Fits w (CDAWGIndex.edgeDstBase S sentinel baseAddr +
            rightEdgeIdx S sentinel e) := hidx_arena.of_le (by omega)
        have hf_elen : Fits w (CDAWGIndex.edgeLenBase S sentinel baseAddr +
            rightEdgeIdx S sentinel e) := hidx_arena.of_le (by omega)
        have hf_hnext : Fits w (h + e.label.length) := hSfit_len.of_le (by omega)
        have hwr_ne_b7 : baseAddr + 7 ≠ scratchAddr + acc.length := by omega
        have hwr_ne_b8 : baseAddr + 8 ≠ scratchAddr + acc.length := by omega
        have hwr_ne_edst : CDAWGIndex.edgeDstBase S sentinel baseAddr +
            rightEdgeIdx S sentinel e ≠ scratchAddr + acc.length := by omega
        have hwr_ne_elen : CDAWGIndex.edgeLenBase S sentinel baseAddr +
            rightEdgeIdx S sentinel e ≠ scratchAddr + acc.length := by omega
        have hx2s : x₂.regs SearchReg.scratch = scratchAddr :=
          (hget2 _ (by decide) (by decide)).trans hxs
        have hx2n : x₂.regs rNEdges = acc.length := (hget2 _ (by decide) (by decide)).trans hxn
        have hx2u : x₂.regs rU = u.val := (hget2 _ (by decide) (by decide)).trans hxu
        have hx2h : x₂.regs rH = h := (hget2 _ (by decide) (by decide)).trans hxh
        have hx2b : x₂.regs SearchReg.base = baseAddr :=
          (hget2 _ (by decide) (by decide)).trans hxb
        have hx2_b7 : x₂.mem (baseAddr + 7) = CDAWGIndex.edgeDstBase S sentinel baseAddr := by
          rw [hx2m']; exact hrep.hdr7
        have hx2_b8 : x₂.mem (baseAddr + 8) = CDAWGIndex.edgeLenBase S sentinel baseAddr := by
          rw [hx2m']; exact hrep.hdr8
        have hx2_edst : x₂.mem (CDAWGIndex.edgeDstBase S sentinel baseAddr +
            rightEdgeIdx S sentinel e) = e.dst.val := by
          rw [hx2m']
          have := hrep.edgeDst_rep ⟨rightEdgeIdx S sentinel e, he_idx_lt⟩
          simpa only [he_get] using this
        have hx2_elen : x₂.mem (CDAWGIndex.edgeLenBase S sentinel baseAddr +
            rightEdgeIdx S sentinel e) = e.label.length := by
          rw [hx2m']
          have := hrep.edgeLen_rep ⟨rightEdgeIdx S sentinel e, he_idx_lt⟩
          simpa only [he_get] using this
        have hx2e : x₂.regs rEdgeIdx = rightEdgeIdx S sentinel e := hx2res.2.1
        have hupd : ∃ x₃, ExecWithin (B := .standard) w (ram[
            rTmp ← SearchReg.scratch + rNEdges; *rTmp ← rEdgeIdx;
            rPrevU ← rU; rPrevH ← rH; rLastEdge ← rEdgeIdx;
            rNEdges ← rNEdges + rOne;
            rTmp ← #7; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
            rTmp ← rTmp + rEdgeIdx; rU ← *rTmp;
            rTmp ← #8; rTmp ← SearchReg.base + rTmp; rTmp ← *rTmp;
            rTmp ← rTmp + rEdgeIdx; rTmp3 ← *rTmp;
            rH ← rH + rTmp3 ]) x₂ x₃ 17 ∧
            x₃.mem = Function.update x.mem (scratchAddr + acc.length)
              (rightEdgeIdx S sentinel e) ∧
            x₃.regs rPrevU = u.val ∧ x₃.regs rPrevH = h ∧
            x₃.regs rLastEdge = rightEdgeIdx S sentinel e ∧
            x₃.regs rNEdges = acc.length + 1 ∧ x₃.regs rU = e.dst.val ∧
            x₃.regs rH = h + e.label.length ∧
            (∀ r : Fin 920,
              r ∉ ([rTmp, rPrevU, rPrevH, rLastEdge, rNEdges, rU, rTmp3, rH] : List (Fin 920)) →
              x₃.regs r = x₂.regs r) := by
          refine WP.exists_execWithin ?_
          wram_exec [hx2s, hx2n, hf_sc_acc, hx2e, hx2u, hx2h, hx2o, hf_acc1, hf7, hx2b, hf_b7,
            hf_edst, hf8, hf_b8, hf_elen, hf_hnext,
            Function.update_of_ne hwr_ne_b7, hx2_b7,
            Function.update_of_ne hwr_ne_edst, hx2_edst,
            Function.update_of_ne hwr_ne_b8, hx2_b8,
            Function.update_of_ne hwr_ne_elen, hx2_elen]
          refine ⟨by simp [Data.write, Data.set, hx2m'], by wram_simp, by wram_simp, by wram_simp,
            by wram_simp, by wram_simp, by wram_simp, fun r hr => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [Data.set_regs, Data.write, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
            Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
            Function.update_of_ne hr.2.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2.1,
            Function.update_of_ne hr.2.2.2.2.2.2.1, Function.update_of_ne hr.2.2.2.2.2.2.2]
        obtain ⟨x₃, hex3, hx3m, hx3pu, hx3ph, hx3le, hx3ne, hx3u, hx3h, hx3pres⟩ := hupd
        have hget3 : ∀ r : Fin 920, r.val < 32 →
            r ∉ ([rTmp, rChar, rTmp2, rFksFound, rEdgeIdx, rDummy,
                  rPrevU, rPrevH, rLastEdge, rNEdges, rU, rTmp3, rH] : List (Fin 920)) →
            x₃.regs r = x.regs r := fun r hr hmem => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
          exact (hx3pres r (by simp [hmem.1, hmem.2.2.2.2.2.2])).trans
            (hget2 r hr (by simp [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2.1,
              hmem.2.2.2.2.1, hmem.2.2.2.2.2.1]))
        have hx3o : x₃.regs rOne = 1 := (hget3 rOne (by decide) (by decide)).trans hxo
        have hx3ok : x₃.regs rOk = 1 := (hget3 rOk (by decide) (by decide)).trans hxok
        have hx3ml : x₃.regs SearchReg.patLen = P.length :=
          (hget3 SearchReg.patLen (by decide) (by decide)).trans hxm
        obtain ⟨x₄, hex4, hx4m, hx4i, hx4pres⟩ :=
          setBlindCond_spec hw hx3o hx3ok hx3h hx3ml
        have hx4m' : x₄.mem =
            Function.update x.mem (scratchAddr + acc.length) (rightEdgeIdx S sentinel e) :=
          hx4m.trans hx3m
        have hrep4 : idx.Rep baseAddr x₄.mem := hrep.congr fun a ha1 ha2 => by
          rw [hx4m', Function.update_of_ne (by omega)]
        have hpat4 : ∀ i (hi : i < P.length), x₄.mem (patPtr + i) = P[i]'hi := fun i hi => by
          rw [hx4m', Function.update_of_ne (by omega)]; exact hpat i hi
        have hear4 : EdgeArrRep S sentinel scratchAddr (e :: acc) x₄.mem := fun k hk => by
          simp only [List.length_cons] at hk
          rw [hx4m']
          by_cases hklt : k < acc.length
          · rw [Function.update_of_ne (by omega)]
            have hget : (e :: acc).reverse[k]'(by
                simp only [List.length_reverse, List.length_cons]; omega) =
                acc.reverse[k]'(by simp only [List.length_reverse]; exact hklt) := by
              simp only [List.reverse_cons]
              exact List.getElem_append_left (by simp only [List.length_reverse]; exact hklt)
            rw [hget]; exact hear k hklt
          · have hkeq : k = acc.length := by omega
            subst hkeq; rw [Function.update_self]
            have hget : (e :: acc).reverse[acc.length]'(by simp) = e := by
              simp [List.reverse_cons, List.getElem_append_right]
            rw [hget]
        have hlast4 : ∀ hne : e :: acc ≠ [],
            x₄.regs rLastEdge = rightEdgeIdx S sentinel ((e :: acc).head hne) ∧
            x₄.regs rPrevU = ((e :: acc).head hne).src.val ∧
            x₄.regs rPrevH + ((e :: acc).head hne).label.length = h + e.label.length := by
          intro _
          simp only [List.head_cons]
          refine ⟨(hx4pres rLastEdge (by decide)).trans hx3le,
            (hx4pres rPrevU (by decide)).trans (by rw [hx3pu, he_spec.2.2, mkRightEdge_src]),
            by rw [hx4pres rPrevH (by decide), hx3ph]⟩
        obtain ⟨y, hexy, hym_out, hyb, hyp, hym, hys, hyz, hyo, hy2, hyres⟩ :=
          ih e.dst (h + e.label.length) (e :: acc) x₄
            (fun _ => by have := hfuel hlt; omega) (by simp; omega) (fun _ => by simp; omega)
            ((hx4pres _ (by decide)).trans ((hget3 _ (by decide) (by decide)).trans hxb))
            ((hx4pres _ (by decide)).trans ((hget3 _ (by decide) (by decide)).trans hxp))
            ((hx4pres _ (by decide)).trans hx3ml)
            ((hx4pres _ (by decide)).trans ((hget3 _ (by decide) (by decide)).trans hxs))
            ((hx4pres _ (by decide)).trans ((hget3 _ (by decide) (by decide)).trans hxz))
            ((hx4pres _ (by decide)).trans hx3o)
            ((hx4pres _ (by decide)).trans ((hget3 _ (by decide) (by decide)).trans hx2))
            ((hx4pres _ (by decide)).trans hx3u)
            ((hx4pres _ (by decide)).trans hx3h)
            ((hx4pres _ (by decide)).trans (by simpa using hx3ne))
            ((hx4pres _ (by decide)).trans hx3ok)
            (by simpa using hx4i) hlast4 hrep4 hpat4 hear4
        refine ⟨y, (ExecWithin.loop_iter hcond_loop
            ((hex1.seq (hex2.seq (ExecWithin.branch_pos hcf hex3))).seq hex4) hexy).mono
            (by omega),
          fun a ha => (hym_out a ha).trans (by rw [hx4m', Function.update_of_ne (by omega)]),
          hyb, hyp, hym, hys, hyz, hyo, hy2, hyres⟩
    · have hxi0 : x.regs rI = 0 := by rw [hxi, ite_eq_right hlt]
      have hc : ¬ (Cond.eq rI rOne).Holds x := by simp [Cond.holds_eq, hxi0, hxo]
      refine ⟨x, (ExecWithin.loop_exit hc).mono (by omega), fun _ _ => rfl,
        hxb, hxp, hxm, hxs, hxz, hxo, hx2, ?_⟩
      rw [blindSearchAux_of_ge_public S sentinel P (f + 1) u acc (by omega)]
      refine ⟨hxok, hxu, hxh, by simpa using hxn, fun k hk => hear k (by simpa using hk), ?_⟩
      intro hne
      have hne_acc : acc ≠ [] := fun h0 => hne (by simp [h0])
      have hgl : acc.reverse.getLast hne = acc.head hne_acc := by
        cases acc with
        | nil => exact absurd rfl hne_acc
        | cons a as => simp [List.reverse_cons]
      rw [hgl]; exact hlast hne_acc

end Papers.arxiv_2606_31030.CDAWGGrammar
