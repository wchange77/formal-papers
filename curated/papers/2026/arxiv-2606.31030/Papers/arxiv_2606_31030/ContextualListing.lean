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

public import Papers.arxiv_2606_31030.ContextualRightDfs
public import Papers.arxiv_2606_31030.CDAWGSearchProg
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.WramOmega

/-!
# Optimal-Time Compressed-Space Contextual Pattern Matching Listing (Algorithm 1 & Theorem 1)

This module assembles the complete Section 3 Word-RAM algorithm `listContextualCode w` combining
the `O(m)` CDAWG blind-search & grammar-verification program (`searchAndVerifyCode w`) with the
iterative explicit-stack right/left contextual DFS (`rightDfsCode`) over the `O(ē_T)`-space
`SCDAWGIndex` without storing the text `T`.

## Main definitions

* `Papers.arxiv_2606_31030.Contextual.listContextualCode`: complete Word-RAM Algorithm 1
  (`Code .standard 960`).

## Main results

* `Papers.arxiv_2606_31030.Contextual.listContextualCode_spec`: exact listing correctness and
  `O(m + occ)` worst-case instruction bound (`≤ 400700 * m + 576 * occ + 300`).
* `Papers.arxiv_2606_31030.Contextual.contextual_pattern_matching_optimal`: **Theorem 1**
  (`thm:cpm`, `main.tex:473-475`): all `occ` contextual occurrences of `P[1..m]` are listed in
  optimal `O(m + occ)` worst-case time on a static compressed index of size `O(ē_T)` words.
* `Papers.arxiv_2606_31030.Contextual.contextual_pattern_matching_witness`: unconditional
  non-degenerate joint witness on `"alabaralalabarda$"` (`P = "a"`, `λ = 2`, `occ = 7 < 8`).
-/

public section

namespace Papers.arxiv_2606_31030.Contextual

open Cslib.WordRAM
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.CDAWGGrammar

/-! ## Section 1: Embedded blind-search caller and `listContextualCode` -/

private def embedSearch : Fin 920 → Fin 960 := fun i => ⟨40 + i.val, by omega⟩

private theorem embedSearch_inj : Function.Injective embedSearch := by
  intro i j h; apply Fin.ext
  have := congrArg Fin.val h; dsimp [embedSearch] at this; omega

private def callSearch (w : ℕ) : Code .standard 960 :=
  .seq
    (.seq (.op (.load lrTmp ListReg.base)) <|
     .seq (.op (.copy (embedSearch SearchReg.base) lrTmp)) <|
     .seq (.op (.copy (embedSearch SearchReg.patPtr) ListReg.patPtr)) <|
     .seq (.op (.copy (embedSearch SearchReg.patLen) ListReg.patLen)) <|
     .op (.copy (embedSearch SearchReg.scratch) ListReg.scratch)) <|
  .seq ((searchAndVerifyCode w).rename embedSearch) <|
    (.seq (.op (.copy lrFound (embedSearch SearchReg.found))) <|
     .seq (.op (.copy lrU (embedSearch SearchReg.locus))) <|
     .seq (.op (.copy lrH (embedSearch SearchReg.pathLen))) <|
     .seq (.op (.copy lrIsSink (embedSearch SearchReg.isSink))) <|
     .op (.copy lrUniquePos (embedSearch SearchReg.uniquePos)))

private def setupListCode : Code .standard 960 :=
  ram[
    lrZero ← #0; lrOne ← #1;
    lrTmp ← ListReg.base + lrOne; lrSink ← *lrTmp;
    lrTargetR ← ListReg.patLen + ListReg.lam;
    lrTmp ← ListReg.patLen + ListReg.patLen;
    lrTmp ← lrTmp + lrTmp;
    lrTmp ← lrTmp + ListReg.patLen;
    lrRStkBase ← ListReg.scratch + lrTmp;
    lrTmp ← #8;
    lrRStkBase ← lrRStkBase + lrTmp;
    lrRStkBase ← lrRStkBase + lrTmp;
    lrTmp2 ← ListReg.lam + ListReg.lam;
    lrTmp2 ← lrTmp2 + lrTmp2;
    lrLStkBase ← lrRStkBase + lrTmp2;
    lrLStkBase ← lrLStkBase + lrTmp
  ]

private def emitUniquePosCode : Code .standard 960 :=
  ram[
    *ListReg.outPtr ← lrUniquePos;
    ListReg.outLen ← lrOne
  ]

/-- Complete `O(m + occ)`-time Word-RAM Algorithm 1 (`main.tex:433-475`) operating on
`SCDAWGIndex` (`O(ē_T)` static words) and `5 * m + 8 * lam + 32` words of scratch space. -/
def listContextualCode (w : ℕ) : Code .standard 960 :=
  .seq setupListCode <|
  .seq (callSearch w) <|
  .branch (.eq lrFound lrZero)
    (ram[ ListReg.outLen ← lrZero ])
    (.branch (.eq lrIsSink lrOne)
      emitUniquePosCode
      (.seq (ram[ ListReg.outLen ← lrZero ]) rightDfsCode))

/-! ## Section 2: Component specs and `listContextualCode_spec` -/

private theorem fits_small_l {w k : ℕ} (hw : 4 ≤ w) (hk : k < 16) : Fits w k := by
  change k < 2 ^ w
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega

private theorem setupListCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel m lam : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : SCDAWGIndex w S sentinel hno hpos)
    {baseAddr scratchAddr : ℕ}
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hscr_arena : Fits w (scratchAddr + 5 * m + 8 * lam + 32))
    (hTargetFit : Fits w (m + lam))
    {x : Data 960}
    (hxb : x.regs ListReg.base = baseAddr)
    (hxm : x.regs ListReg.patLen = m)
    (hxlam : x.regs ListReg.lam = lam)
    (hxs : x.regs ListReg.scratch = scratchAddr)
    (hrep : idx.Rep baseAddr x.mem) :
    ∃ x₁, ExecWithin (B := .standard) w setupListCode x x₁ 16 ∧
      x₁.mem = x.mem ∧
      x₁.regs lrZero = 0 ∧ x₁.regs lrOne = 1 ∧
      x₁.regs lrSink = (sinkNode S sentinel).val ∧
      x₁.regs lrTargetR = m + lam ∧
      x₁.regs lrRStkBase = scratchAddr + 5 * m + 16 ∧
      x₁.regs lrLStkBase = (scratchAddr + 5 * m + 16) + 4 * lam + 8 ∧
      (∀ r : Fin 960, r ∈ ([ListReg.base, ListReg.patPtr, ListReg.patLen, ListReg.lam,
          ListReg.scratch, ListReg.outPtr] : List (Fin 960)) → x₁.regs r = x.regs r) := by
  have hf1 : Fits w 1 := fits_small_l hw (by omega)
  have hf8 : Fits w 8 := fits_small_l hw (by omega)
  have hf_b1 : Fits w (baseAddr + 1) := hidx_arena.of_le (by
    obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ :=
      idx.layout_eqs baseAddr
    omega)
  have hf_2m : Fits w (m + m) := hscr_arena.of_le (by omega)
  have hf_4m : Fits w (m + m + (m + m)) := hscr_arena.of_le (by omega)
  have hf_5m : Fits w (m + m + (m + m) + m) := hscr_arena.of_le (by omega)
  have hf_s5m : Fits w (scratchAddr + (m + m + (m + m) + m)) := hscr_arena.of_le (by omega)
  have hf_s5m8 : Fits w (scratchAddr + (m + m + (m + m) + m) + 8) := hscr_arena.of_le (by omega)
  have hf_s5m16 : Fits w (scratchAddr + (m + m + (m + m) + m) + 8 + 8) :=
    hscr_arena.of_le (by omega)
  have hf_2l : Fits w (lam + lam) := hscr_arena.of_le (by omega)
  have hf_4l : Fits w (lam + lam + (lam + lam)) := hscr_arena.of_le (by omega)
  have hf_lsb0 : Fits w (scratchAddr + (m + m + (m + m) + m) + 8 + 8 +
      (lam + lam + (lam + lam))) := hscr_arena.of_le (by omega)
  have hf_lsb1 : Fits w (scratchAddr + (m + m + (m + m) + m) + 8 + 8 +
      (lam + lam + (lam + lam)) + 8) := hscr_arena.of_le (by omega)
  have hb1 := hrep.hdr1
  refine WP.exists_execWithin ?_
  unfold setupListCode
  wram_exec [fits_zero w, hf1, hxb, hf_b1, hb1, hxm, hxlam, hTargetFit, hf_2m, hf_4m, hf_5m,
    hxs, hf_s5m, hf8, hf_s5m8, hf_s5m16, hf_2l, hf_4l, hf_lsb0, hf_lsb1]
  refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp; omega, by wram_simp; omega, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> wram_simp

private theorem callSearch_spec {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (hPpos : 0 < P.length) (hPno : sentinel ∉ P) (hPfit : ∀ c ∈ P, Fits w c)
    (idx : SCDAWGIndex w S sentinel hno hpos)
    {baseAddr patPtr scratchAddr : ℕ}
    (hSfit_len : Fits w (P.length + S.length + 1))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hpat_arena : Fits w (patPtr + P.length))
    (hscr_arena : Fits w (scratchAddr + 5 * P.length + 16))
    (hdisj_idx : baseAddr + idx.span ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ baseAddr)
    (hdisj_pat : patPtr + P.length ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ patPtr)
    {x : Data 960}
    (hxb : x.regs ListReg.base = baseAddr)
    (hxp : x.regs ListReg.patPtr = patPtr)
    (hxm : x.regs ListReg.patLen = P.length)
    (hxs : x.regs ListReg.scratch = scratchAddr)
    (hrep : idx.Rep baseAddr x.mem)
    (hpat : ∀ i (hi : i < P.length), x.mem (patPtr + i) = P[i]'hi) :
    ∃ y, ExecWithin w (callSearch w) x y (400700 * P.length + 210) ∧
      (∀ a, a < scratchAddr ∨ scratchAddr + 5 * P.length + 16 ≤ a → y.mem a = x.mem a) ∧
      (∀ r : Fin 960, r.val < 40 →
        r ∉ ([lrTmp, lrFound, lrU, lrH, lrIsSink, lrUniquePos] : List (Fin 960)) →
        y.regs r = x.regs r) ∧
      (if occursPos S P = ∅ then y.regs lrFound = 0
       else y.regs lrFound = 1 ∧
         ∃ (u : Fin (numNodes S sentinel)) (h : ℕ),
           y.regs lrU = u.val ∧ y.regs lrH = h ∧ P.length ≤ h ∧
           (if u = sinkNode S sentinel then
              y.regs lrIsSink = 1 ∧ occursPos S P = {y.regs lrUniquePos}
            else
              y.regs lrIsSink = 0 ∧
              h ≤ (nodeLabel S sentinel u).length ∧
              P <+: suf (nodeLabel S sentinel u) h ∧
              occursPos S P = occursPos S (suf (nodeLabel S sentinel u) h) ∧
              endPos S (suf (nodeLabel S sentinel u) h) = endPos S (nodeLabel S sentinel u) ∧
              occursPos S P = (occursPos S (nodeLabel S sentinel u)).image
                (fun j => j + ((nodeLabel S sentinel u).length - h)))) := by
  have ⟨hcb_le, hcb_ge⟩ :
      SCDAWGIndex.cdawgBase S sentinel baseAddr + idx.cdawgIdx.span = baseAddr + idx.span ∧
      baseAddr ≤ SCDAWGIndex.cdawgBase S sentinel baseAddr := by
    obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ :=
      idx.layout_eqs baseAddr
    omega
  have hcdawg_arena : Fits w (SCDAWGIndex.cdawgBase S sentinel baseAddr + idx.cdawgIdx.span) := by
    rw [hcb_le]; exact hidx_arena
  have hdisj_cd : SCDAWGIndex.cdawgBase S sentinel baseAddr + idx.cdawgIdx.span ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 16 ≤ SCDAWGIndex.cdawgBase S sentinel baseAddr := by
    rcases hdisj_idx with h | h <;> [left; right] <;> omega
  -- 5 setup ops
  let x₁ := x.set lrTmp (SCDAWGIndex.cdawgBase S sentinel baseAddr)
  let x₂ := x₁.set (embedSearch SearchReg.base) (SCDAWGIndex.cdawgBase S sentinel baseAddr)
  let x₃ := x₂.set (embedSearch SearchReg.patPtr) patPtr
  let x₄ := x₃.set (embedSearch SearchReg.patLen) P.length
  let x₅ := x₄.set (embedSearch SearchReg.scratch) scratchAddr
  have hex_in : ExecWithin (B := .standard) w
      (.seq (.op (.load lrTmp ListReg.base)) <|
       .seq (.op (.copy (embedSearch SearchReg.base) lrTmp)) <|
       .seq (.op (.copy (embedSearch SearchReg.patPtr) ListReg.patPtr)) <|
       .seq (.op (.copy (embedSearch SearchReg.patLen) ListReg.patLen)) <|
       .op (.copy (embedSearch SearchReg.scratch) ListReg.scratch)) x x₅ 5 := by
    have h1 : ExecWithin (B := .standard) w (.op (.load lrTmp ListReg.base)) x x₁ 1 := by
      have hm0 := hrep.hdr0
      simpa [x₁, hxb, hm0] using
        ExecWithin.load (B := .standard) (w := w) (d := lrTmp) (a := ListReg.base) (x := x)
    have h2 : ExecWithin (B := .standard) w
        (.op (.copy (embedSearch SearchReg.base) lrTmp)) x₁ x₂ 1 := by
      simpa [x₂, x₁, Data.set_regs] using
        ExecWithin.copy (B := .standard) (w := w) (d := embedSearch SearchReg.base)
          (s := lrTmp) (x := x₁)
    have h3 : ExecWithin (B := .standard) w
        (.op (.copy (embedSearch SearchReg.patPtr) ListReg.patPtr)) x₂ x₃ 1 := by
      have hne1 : ListReg.patPtr ≠ embedSearch SearchReg.base := by decide
      have hne2 : ListReg.patPtr ≠ lrTmp := by decide
      simpa [x₃, x₂, x₁, Data.set_regs, Function.update_of_ne hne1,
        Function.update_of_ne hne2, hxp] using
        ExecWithin.copy (B := .standard) (w := w) (d := embedSearch SearchReg.patPtr)
          (s := ListReg.patPtr) (x := x₂)
    have h4 : ExecWithin (B := .standard) w
        (.op (.copy (embedSearch SearchReg.patLen) ListReg.patLen)) x₃ x₄ 1 := by
      have hne1 : ListReg.patLen ≠ embedSearch SearchReg.patPtr := by decide
      have hne2 : ListReg.patLen ≠ embedSearch SearchReg.base := by decide
      have hne3 : ListReg.patLen ≠ lrTmp := by decide
      simpa [x₄, x₃, x₂, x₁, Data.set_regs, Function.update_of_ne hne1,
        Function.update_of_ne hne2, Function.update_of_ne hne3, hxm] using
        ExecWithin.copy (B := .standard) (w := w) (d := embedSearch SearchReg.patLen)
          (s := ListReg.patLen) (x := x₃)
    have h5 : ExecWithin (B := .standard) w
        (.op (.copy (embedSearch SearchReg.scratch) ListReg.scratch)) x₄ x₅ 1 := by
      have hne1 : ListReg.scratch ≠ embedSearch SearchReg.patLen := by decide
      have hne2 : ListReg.scratch ≠ embedSearch SearchReg.patPtr := by decide
      have hne3 : ListReg.scratch ≠ embedSearch SearchReg.base := by decide
      have hne4 : ListReg.scratch ≠ lrTmp := by decide
      simpa [x₅, x₄, x₃, x₂, x₁, Data.set_regs, Function.update_of_ne hne1,
        Function.update_of_ne hne2, Function.update_of_ne hne3,
        Function.update_of_ne hne4, hxs] using
        ExecWithin.copy (B := .standard) (w := w) (d := embedSearch SearchReg.scratch)
          (s := ListReg.scratch) (x := x₄)
    exact h1.seq (h2.seq (h3.seq (h4.seq h5)))
  have hx5m : x₅.mem = x.mem := rfl
  have hx5_low : ∀ r : Fin 960, r.val < 40 → r ≠ lrTmp → x₅.regs r = x.regs r := by
    intro r hr hne
    have hne_emb : ∀ i : Fin 920, r ≠ embedSearch i := fun i h => by
      have := congrArg Fin.val h; dsimp [embedSearch] at this; omega
    simp only [x₅, x₄, x₃, x₂, x₁, Data.set_regs,
      Function.update_of_ne (hne_emb _), Function.update_of_ne hne]
  let subIn : Data 920 := ⟨x₅.regs ∘ embedSearch, x₅.mem⟩
  have hsub_b : subIn.regs SearchReg.base = SCDAWGIndex.cdawgBase S sentinel baseAddr := by
    change x₅.regs (embedSearch SearchReg.base) = _
    have h1 : embedSearch SearchReg.base ≠ embedSearch SearchReg.scratch :=
      embedSearch_inj.ne (by decide)
    have h2 : embedSearch SearchReg.base ≠ embedSearch SearchReg.patLen :=
      embedSearch_inj.ne (by decide)
    have h3 : embedSearch SearchReg.base ≠ embedSearch SearchReg.patPtr :=
      embedSearch_inj.ne (by decide)
    simp [x₅, x₄, x₃, x₂, Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3]
  have hsub_p : subIn.regs SearchReg.patPtr = patPtr := by
    change x₅.regs (embedSearch SearchReg.patPtr) = patPtr
    have h1 : embedSearch SearchReg.patPtr ≠ embedSearch SearchReg.scratch :=
      embedSearch_inj.ne (by decide)
    have h2 : embedSearch SearchReg.patPtr ≠ embedSearch SearchReg.patLen :=
      embedSearch_inj.ne (by decide)
    simp [x₅, x₄, x₃, Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]
  have hsub_m : subIn.regs SearchReg.patLen = P.length := by
    change x₅.regs (embedSearch SearchReg.patLen) = P.length
    have h1 : embedSearch SearchReg.patLen ≠ embedSearch SearchReg.scratch :=
      embedSearch_inj.ne (by decide)
    simp [x₅, x₄, Data.set_regs, Function.update_of_ne h1]
  have hsub_s : subIn.regs SearchReg.scratch = scratchAddr := by
    change x₅.regs (embedSearch SearchReg.scratch) = scratchAddr
    simp [x₅, Data.set_regs]
  obtain ⟨subOut, hex_sub, hsub_mem, _, _, _, _, hsub_res⟩ :=
    searchAndVerifyCode_spec hw hPpos hPno hPfit idx.cdawgIdx hSfit_len hcdawg_arena
      hpat_arena hscr_arena hdisj_cd hdisj_pat hsub_b hsub_p hsub_m hsub_s
      hrep.cdawg_rep hpat
  obtain ⟨x₆, hex_ren, hcomap, hx6_out⟩ :=
    ExecWithin.rename_post_of_exec embedSearch_inj hex_sub
  have hx6_emb : ∀ i, x₆.regs (embedSearch i) = subOut.regs i :=
    fun i => congrArg (fun d => d.regs i) hcomap
  have hx6_mem : x₆.mem = subOut.mem := congrArg Data.mem hcomap
  let y₁ := x₆.set lrFound (subOut.regs SearchReg.found)
  let y₂ := y₁.set lrU (subOut.regs SearchReg.locus)
  let y₃ := y₂.set lrH (subOut.regs SearchReg.pathLen)
  let y₄ := y₃.set lrIsSink (subOut.regs SearchReg.isSink)
  let y₅ := y₄.set lrUniquePos (subOut.regs SearchReg.uniquePos)
  have hex_out : ExecWithin (B := .standard) w
      (.seq (.op (.copy lrFound (embedSearch SearchReg.found))) <|
       .seq (.op (.copy lrU (embedSearch SearchReg.locus))) <|
       .seq (.op (.copy lrH (embedSearch SearchReg.pathLen))) <|
       .seq (.op (.copy lrIsSink (embedSearch SearchReg.isSink))) <|
       .op (.copy lrUniquePos (embedSearch SearchReg.uniquePos))) x₆ y₅ 5 := by
    have h1 : ExecWithin (B := .standard) w
        (.op (.copy lrFound (embedSearch SearchReg.found))) x₆ y₁ 1 := by
      simpa [y₁, hx6_emb] using
        ExecWithin.copy (B := .standard) (w := w) (d := lrFound)
          (s := embedSearch SearchReg.found) (x := x₆)
    have h2 : ExecWithin (B := .standard) w
        (.op (.copy lrU (embedSearch SearchReg.locus))) y₁ y₂ 1 := by
      have hne : embedSearch SearchReg.locus ≠ lrFound := by decide
      simpa [y₂, y₁, Data.set_regs, Function.update_of_ne hne, hx6_emb] using
        ExecWithin.copy (B := .standard) (w := w) (d := lrU)
          (s := embedSearch SearchReg.locus) (x := y₁)
    have h3 : ExecWithin (B := .standard) w
        (.op (.copy lrH (embedSearch SearchReg.pathLen))) y₂ y₃ 1 := by
      have hne1 : embedSearch SearchReg.pathLen ≠ lrU := by decide
      have hne2 : embedSearch SearchReg.pathLen ≠ lrFound := by decide
      simpa [y₃, y₂, y₁, Data.set_regs, Function.update_of_ne hne1,
        Function.update_of_ne hne2, hx6_emb] using
        ExecWithin.copy (B := .standard) (w := w) (d := lrH)
          (s := embedSearch SearchReg.pathLen) (x := y₂)
    have h4 : ExecWithin (B := .standard) w
        (.op (.copy lrIsSink (embedSearch SearchReg.isSink))) y₃ y₄ 1 := by
      have hne1 : embedSearch SearchReg.isSink ≠ lrH := by decide
      have hne2 : embedSearch SearchReg.isSink ≠ lrU := by decide
      have hne3 : embedSearch SearchReg.isSink ≠ lrFound := by decide
      simpa [y₄, y₃, y₂, y₁, Data.set_regs, Function.update_of_ne hne1,
        Function.update_of_ne hne2, Function.update_of_ne hne3, hx6_emb] using
        ExecWithin.copy (B := .standard) (w := w) (d := lrIsSink)
          (s := embedSearch SearchReg.isSink) (x := y₃)
    have h5 : ExecWithin (B := .standard) w
        (.op (.copy lrUniquePos (embedSearch SearchReg.uniquePos))) y₄ y₅ 1 := by
      have hne1 : embedSearch SearchReg.uniquePos ≠ lrIsSink := by decide
      have hne2 : embedSearch SearchReg.uniquePos ≠ lrH := by decide
      have hne3 : embedSearch SearchReg.uniquePos ≠ lrU := by decide
      have hne4 : embedSearch SearchReg.uniquePos ≠ lrFound := by decide
      simpa [y₅, y₄, y₃, y₂, y₁, Data.set_regs, Function.update_of_ne hne1,
        Function.update_of_ne hne2, Function.update_of_ne hne3,
        Function.update_of_ne hne4, hx6_emb] using
        ExecWithin.copy (B := .standard) (w := w) (d := lrUniquePos)
          (s := embedSearch SearchReg.uniquePos) (x := y₄)
    exact h1.seq (h2.seq (h3.seq (h4.seq h5)))
  refine ⟨y₅, (hex_in.seq (hex_ren.seq hex_out)).mono (by omega),
    fun a ha => (congrFun hx6_mem a).trans (hsub_mem a ha), fun r hr hnot => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
    have hnot_emb : ∀ i : Fin 920, embedSearch i ≠ r := fun i h => by
      have := congrArg Fin.val h; dsimp [embedSearch] at this; omega
    have h1 : y₅.regs r = x₆.regs r := by
      simp only [y₅, y₄, y₃, y₂, y₁, Data.set_regs,
        Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2.1,
        Function.update_of_ne hnot.2.2.2.1, Function.update_of_ne hnot.2.2.2.2.1,
        Function.update_of_ne hnot.2.2.2.2.2]
    exact h1.trans ((hx6_out r hnot_emb).trans (hx5_low r hr hnot.1))
  · have hf : y₅.regs lrFound = subOut.regs SearchReg.found := by
      simp [y₅, y₄, y₃, y₂, y₁, Data.set_regs,
        Function.update_of_ne (by decide : lrFound ≠ lrUniquePos),
        Function.update_of_ne (by decide : lrFound ≠ lrIsSink),
        Function.update_of_ne (by decide : lrFound ≠ lrH),
        Function.update_of_ne (by decide : lrFound ≠ lrU)]
    have hu : y₅.regs lrU = subOut.regs SearchReg.locus := by
      simp [y₅, y₄, y₃, y₂, y₁, Data.set_regs,
        Function.update_of_ne (by decide : lrU ≠ lrUniquePos),
        Function.update_of_ne (by decide : lrU ≠ lrIsSink),
        Function.update_of_ne (by decide : lrU ≠ lrH)]
    have hh : y₅.regs lrH = subOut.regs SearchReg.pathLen := by
      simp [y₅, y₄, y₃, y₂, y₁, Data.set_regs,
        Function.update_of_ne (by decide : lrH ≠ lrUniquePos),
        Function.update_of_ne (by decide : lrH ≠ lrIsSink)]
    have his : y₅.regs lrIsSink = subOut.regs SearchReg.isSink := by
      simp [y₅, y₄, y₃, y₂, y₁, Data.set_regs,
        Function.update_of_ne (by decide : lrIsSink ≠ lrUniquePos)]
    have hup : y₅.regs lrUniquePos = subOut.regs SearchReg.uniquePos := by
      simp [y₅, y₄, y₃, y₂, y₁, Data.set_regs]
    simpa only [hf, hu, hh, his, hup] using hsub_res

/-- **Complete specification of `listContextualCode w`**: on any `SCDAWGIndex` (`O(ē_T)` static
words) and any non-empty sentinel-free pattern `P`, `listContextualCode w` executes in at most
`400700 * P.length + 576 * occ (S ++ [sentinel]) P sentinel lam + 300` standard Word-RAM
instructions, writes a list `out` satisfying `SolvesContextualPM (S ++ [sentinel]) P sentinel lam
out` (with `out.length = occ`) into `[outPtr, outPtr + out.length)`, modifies ONLY the scratch
buffer `[scratchAddr, scratchAddr + 5 * P.length + 8 * lam + 32)` and output buffer
`[outPtr, outPtr + out.length)`, and preserves all caller input registers. -/
theorem listContextualCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S P : List ℕ} {sentinel lam : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (hPpos : 0 < P.length) (hPno : sentinel ∉ P) (hPfit : ∀ c ∈ P, Fits w c)
    (idx : SCDAWGIndex w S sentinel hno hpos)
    {baseAddr patPtr scratchAddr outPtr outMax : ℕ}
    (hSlen : Fits w (P.length + lam + S.length + 2))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hpat_arena : Fits w (patPtr + P.length))
    (hscr_arena : Fits w (scratchAddr + 5 * P.length + 8 * lam + 32))
    (hout_arena : Fits w (outPtr + outMax))
    (hout_cap : occ (S ++ [sentinel]) P sentinel lam ≤ outMax)
    (hdisj_is : baseAddr + idx.span ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 8 * lam + 32 ≤ baseAddr)
    (hdisj_ps : patPtr + P.length ≤ scratchAddr ∨
      scratchAddr + 5 * P.length + 8 * lam + 32 ≤ patPtr)
    (hdisj_io : baseAddr + idx.span ≤ outPtr ∨ outPtr + outMax ≤ baseAddr)
    (hdisj_so : scratchAddr + 5 * P.length + 8 * lam + 32 ≤ outPtr ∨
      outPtr + outMax ≤ scratchAddr)
    {x : Data 960}
    (hxb : x.regs ListReg.base = baseAddr)
    (hxp : x.regs ListReg.patPtr = patPtr)
    (hxm : x.regs ListReg.patLen = P.length)
    (hxlam : x.regs ListReg.lam = lam)
    (hxs : x.regs ListReg.scratch = scratchAddr)
    (hxop : x.regs ListReg.outPtr = outPtr)
    (hrep : idx.Rep baseAddr x.mem)
    (hpat : ∀ i (hi : i < P.length), x.mem (patPtr + i) = P[i]'hi) :
    ∃ (y : Data 960) (out : List ℕ),
      ExecWithin w (listContextualCode w) x y
        (400700 * P.length + 576 * occ (S ++ [sentinel]) P sentinel lam + 300) ∧
      (∀ a, (a < scratchAddr ∨ scratchAddr + 5 * P.length + 8 * lam + 32 ≤ a) →
        (a < outPtr ∨ outPtr + out.length ≤ a) → y.mem a = x.mem a) ∧
      OutBufRep outPtr out y.mem ∧
      y.regs ListReg.outLen = out.length ∧
      (∀ r : Fin 960, r ∈ ([ListReg.base, ListReg.patPtr, ListReg.patLen, ListReg.lam,
          ListReg.scratch, ListReg.outPtr] : List (Fin 960)) → y.regs r = x.regs r) ∧
      SolvesContextualPM (S ++ [sentinel]) P sentinel lam out ∧
      out.length = occ (S ++ [sentinel]) P sentinel lam := by
  obtain ⟨x₁, hex1, hx1m, hx1z, hx1o, hx1sink, hx1tgt, hx1rsb, hx1lsb, hx1pres⟩ :=
    setupListCode_spec hw idx hidx_arena hscr_arena (hSlen.of_le (by omega))
      hxb hxm hxlam hxs hrep
  obtain ⟨x₂, hex2, hx2out, hx2low, hx2res⟩ :=
    callSearch_spec hw hPpos hPno hPfit idx (hSlen.of_le (by omega)) hidx_arena hpat_arena
      (hscr_arena.of_le (by omega))
      (by rcases hdisj_is with h | h <;> [left; right] <;> omega)
      (by rcases hdisj_ps with h | h <;> [left; right] <;> omega)
      ((hx1pres _ (by decide)).trans hxb) ((hx1pres _ (by decide)).trans hxp)
      ((hx1pres _ (by decide)).trans hxm) ((hx1pres _ (by decide)).trans hxs)
      (by rw [hx1m]; exact hrep) (by rw [hx1m]; exact hpat)
  have hx2z : x₂.regs lrZero = 0 := (hx2low lrZero (by decide) (by decide)).trans hx1z
  have hx2o : x₂.regs lrOne = 1 := (hx2low lrOne (by decide) (by decide)).trans hx1o
  have hx2sink : x₂.regs lrSink = (sinkNode S sentinel).val :=
    (hx2low lrSink (by decide) (by decide)).trans hx1sink
  have hx2tgt : x₂.regs lrTargetR = P.length + lam :=
    (hx2low lrTargetR (by decide) (by decide)).trans hx1tgt
  have hx2rsb : x₂.regs lrRStkBase = scratchAddr + 5 * P.length + 16 :=
    (hx2low lrRStkBase (by decide) (by decide)).trans hx1rsb
  have hx2lsb : x₂.regs lrLStkBase = (scratchAddr + 5 * P.length + 16) + 4 * lam + 8 :=
    (hx2low lrLStkBase (by decide) (by decide)).trans hx1lsb
  have hx2call : ∀ r : Fin 960, r ∈ ([ListReg.base, ListReg.patPtr, ListReg.patLen, ListReg.lam,
      ListReg.scratch, ListReg.outPtr] : List (Fin 960)) → x₂.regs r = x.regs r := by
    intro r hr
    have hlt : r.val < 40 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hnot : r ∉ ([lrTmp, lrFound, lrU, lrH, lrIsSink, lrUniquePos] : List (Fin 960)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hx2low r hlt hnot).trans (hx1pres r hr)
  have hx2mem_out : ∀ a, a < scratchAddr ∨ scratchAddr + 5 * P.length + 8 * lam + 32 ≤ a →
      x₂.mem a = x.mem a := fun a ha =>
    (hx2out a (by rcases ha with h | h <;> [left; right] <;> omega)).trans (congrFun hx1m a)
  by_cases hempty : occursPos S P = ∅
  · rw [ite_eq_left hempty] at hx2res
    have hc_f : (Cond.eq lrFound lrZero).Holds x₂ := by simp [Cond.holds_eq, hx2res, hx2z]
    let y := x₂.set ListReg.outLen 0
    have hex3 : ExecWithin (B := .standard) w (ram[ ListReg.outLen ← lrZero ]) x₂ y 1 := by
      simpa [y, hx2z] using
        ExecWithin.copy (B := .standard) (w := w) (d := ListReg.outLen) (s := lrZero) (x := x₂)
    have ⟨hsol, hocc0⟩ := solvesContextualPM_nil (lam := lam) hno hPpos hPno hempty
    refine ⟨y, [], (hex1.seq (hex2.seq (ExecWithin.branch_pos hc_f hex3))).mono (by omega),
      fun a ha _ => hx2mem_out a ha, fun i hi => by simp at hi, by simp [y, Data.set_regs],
      fun r hr => ?_, hsol, by simp [hocc0]⟩
    have hne : r ≠ ListReg.outLen := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [y, Data.set_regs, Function.update_of_ne hne]; exact hx2call r hr
  · rw [ite_eq_right hempty] at hx2res
    obtain ⟨hx2f, u, h, hx2u, hx2h, hPlen_le, hcase⟩ := hx2res
    have hc_f : ¬ (Cond.eq lrFound lrZero).Holds x₂ := by simp [Cond.holds_eq, hx2f, hx2z]
    by_cases husink : u = sinkNode S sentinel
    · rw [ite_eq_left husink] at hcase
      obtain ⟨hx2is, hsing⟩ := hcase
      have hc_s : (Cond.eq lrIsSink lrOne).Holds x₂ := by simp [Cond.holds_eq, hx2is, hx2o]
      have ⟨hsol, hocc1⟩ := solvesContextualPM_singleton (lam := lam) hno hPpos hPno hsing
      have hemit : ∃ y, ExecWithin (B := .standard) w emitUniquePosCode x₂ y 2 ∧
          y.mem = Function.update x₂.mem outPtr (x₂.regs lrUniquePos) ∧
          y.regs ListReg.outLen = 1 ∧
          (∀ r : Fin 960, r ≠ ListReg.outLen → y.regs r = x₂.regs r) := by
        refine WP.exists_execWithin ?_
        unfold emitUniquePosCode
        have h2op : x₂.regs ListReg.outPtr = outPtr := (hx2call _ (by decide)).trans hxop
        wram_exec [h2op, hx2o]
        exact ⟨by simp [Data.write, Data.set], by wram_simp, fun r hr => by
          simp [Data.set_regs, Data.write, Function.update_of_ne hr]⟩
      obtain ⟨y, hex3, hym, hyol, hypres⟩ := hemit
      refine ⟨y, [x₂.regs lrUniquePos],
        (hex1.seq (hex2.seq (ExecWithin.branch_neg hc_f
          (ExecWithin.branch_pos hc_s hex3)))).mono (by omega),
        fun a ha1 ha2 => ?_,
        fun i hi => by
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; simp [hym],
        by simpa using hyol, fun r hr => ?_, hsol, by simp [hocc1]⟩
      · rw [hym, Function.update_of_ne (by simp at ha2; omega)]
        exact hx2mem_out a ha1
      · have hne : r ≠ ListReg.outLen := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hypres r hne).trans (hx2call r hr)
    · rw [ite_eq_right husink] at hcase
      obtain ⟨hx2is, hle_u, hP_pref, hocc_suf, hend_suf, hocc_img⟩ := hcase
      have hc_s : ¬ (Cond.eq lrIsSink lrOne).Holds x₂ := by simp [Cond.holds_eq, hx2is, hx2o]
      have hR : RightInv S sentinel P u h :=
        ⟨husink, hPlen_le, hle_u, hP_pref, hend_suf⟩
      have ⟨hsol, hlen_occ, hwk_occ⟩ := rightOut_solvesContextualPM (lam := lam) hno hPpos hPno
        hR hocc_img
      let x₃ := x₂.set ListReg.outLen 0
      have hex3a : ExecWithin (B := .standard) w (ram[ ListReg.outLen ← lrZero ]) x₂ x₃ 1 := by
        simpa [x₃, hx2z] using
          ExecWithin.copy (B := .standard) (w := w) (d := ListReg.outLen) (s := lrZero) (x := x₂)
      have hx3_ne : ∀ r : Fin 960, r ≠ ListReg.outLen → x₃.regs r = x₂.regs r := fun r hr => by
        simp [x₃, Data.set_regs, Function.update_of_ne hr]
      have hx3rep : idx.Rep baseAddr x₃.mem := hrep.congr fun a ha1 ha2 =>
        hx2mem_out a (by rcases hdisj_is with h1 | h1 <;> [left; right] <;> omega)
      set rStkBase := scratchAddr + 5 * P.length + 16
      obtain ⟨y, hex3b, hyout, hyob, hyol, hypres⟩ :=
        rightDfsCode_spec hw idx hSlen hidx_arena (hscr_arena.of_le (by omega)) hout_arena
          (by rcases hdisj_is with h1 | h1 <;> [left; right] <;> omega) hdisj_io
          (by rcases hdisj_so with h1 | h1 <;> [left; right] <;> omega)
          hR (by rw [hlen_occ]; exact hout_cap)
          ((hx3_ne _ (by decide)).trans ((hx2call _ (by decide)).trans hxb))
          ((hx3_ne _ (by decide)).trans ((hx2call _ (by decide)).trans hxlam))
          ((hx3_ne _ (by decide)).trans ((hx2call _ (by decide)).trans hxop))
          (by simp [x₃, Data.set_regs])
          ((hx3_ne _ (by decide)).trans hx2z) ((hx3_ne _ (by decide)).trans hx2o)
          ((hx3_ne _ (by decide)).trans hx2sink) ((hx3_ne _ (by decide)).trans hx2tgt)
          ((hx3_ne _ (by decide)).trans hx2rsb) ((hx3_ne _ (by decide)).trans hx2lsb)
          ((hx3_ne _ (by decide)).trans hx2u) ((hx3_ne _ (by decide)).trans hx2h)
          hx3rep
      refine ⟨y, rightOut S sentinel P.length lam (lam + 1) u h,
        (hex1.seq (hex2.seq (ExecWithin.branch_neg hc_f
          (ExecWithin.branch_neg hc_s (hex3a.seq hex3b))))).mono (by omega),
        fun a ha1 ha2 => (hyout a (by rcases ha1 with h1 | h1 <;> [left; right] <;> omega)
          ha2).trans (hx2mem_out a ha1),
        hyob, hyol, fun r hr => ?_, hsol, hlen_occ⟩
      have hne : r ≠ ListReg.outLen := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hypres r hr).trans ((hx3_ne r hne).trans (hx2call r hr))

/-! ## Section 3: Theorem 1 (`thm:cpm`, `main.tex:473-475`) -/

/-- **Theorem 1 (`thm:cpm`, Navarro & Olivares, `arXiv:2606.31030`, `main.tex:473-475`)**:
For any sentinel-terminated text `T` (`1 < T.length`), there exists a static compressed index of
size `span ≤ 227 * eBar (body T) sentinel + 105` machine words (`O(ē_T)` space, without storing
`T`) such that for every non-empty sentinel-free pattern `P[1..m]` and context length `λ`, the
standard Word-RAM program `listContextualCode w` lists all `occ` contextual occurrences of `P` in
optimal `O(m + occ)` worst-case time (`≤ 400700 * m + 576 * occ + 300` instructions) using
`5 * m + 8 * λ + 32` words of scratch space. -/
theorem contextual_pattern_matching_optimal {w baseAddr sentinel : ℕ} (hw : 4 ≤ w)
    (T : List ℕ) (hT : HasSentinel T sentinel) (hbody_pos : 0 < (body T).length)
    (hTfit : ∀ c ∈ T, Fits w c) (hTlen : Fits w (T.length + 1))
    (hidx_bound : Fits w (baseAddr + (227 * eBar (body T) sentinel + 105)))
    (bg : ℕ → ℕ) (hbg : ∀ a, Fits w (bg a)) :
    ∃ (span : ℕ) (mem : ℕ → ℕ),
      span ≤ 227 * eBar (body T) sentinel + 105 ∧
      (∀ a, a < baseAddr ∨ baseAddr + span ≤ a → mem a = bg a) ∧
      (∀ a, Fits w (mem a)) ∧
      ∀ (P : List ℕ) (lam patPtr scratchAddr outPtr outMax : ℕ),
        0 < P.length → sentinel ∉ P → (∀ c ∈ P, Fits w c) →
        Fits w (P.length + lam + T.length + 1) →
        Fits w (patPtr + P.length) →
        Fits w (scratchAddr + 5 * P.length + 8 * lam + 32) →
        Fits w (outPtr + outMax) →
        occ T P sentinel lam ≤ outMax →
        (baseAddr + span ≤ scratchAddr ∨
          scratchAddr + 5 * P.length + 8 * lam + 32 ≤ baseAddr) →
        (patPtr + P.length ≤ scratchAddr ∨
          scratchAddr + 5 * P.length + 8 * lam + 32 ≤ patPtr) →
        (baseAddr + span ≤ outPtr ∨ outPtr + outMax ≤ baseAddr) →
        (scratchAddr + 5 * P.length + 8 * lam + 32 ≤ outPtr ∨
          outPtr + outMax ≤ scratchAddr) →
        ∀ (x : Data 960),
          (∀ a, baseAddr ≤ a → a < baseAddr + span → x.mem a = mem a) →
          (∀ i (hi : i < P.length), x.mem (patPtr + i) = P[i]'hi) →
          x.regs ListReg.base = baseAddr →
          x.regs ListReg.patPtr = patPtr →
          x.regs ListReg.patLen = P.length →
          x.regs ListReg.lam = lam →
          x.regs ListReg.scratch = scratchAddr →
          x.regs ListReg.outPtr = outPtr →
          ∃ (y : Data 960) (out : List ℕ),
            ExecWithin w (listContextualCode w) x y
              (400700 * P.length + 576 * occ T P sentinel lam + 300) ∧
            (∀ a, (a < scratchAddr ∨ scratchAddr + 5 * P.length + 8 * lam + 32 ≤ a) →
              (a < outPtr ∨ outPtr + out.length ≤ a) → y.mem a = x.mem a) ∧
            OutBufRep outPtr out y.mem ∧
            y.regs ListReg.outLen = out.length ∧
            (∀ r : Fin 960, r ∈ ([ListReg.base, ListReg.patPtr, ListReg.patLen, ListReg.lam,
                ListReg.scratch, ListReg.outPtr] : List (Fin 960)) → y.regs r = x.regs r) ∧
            SolvesContextualPM T P sentinel lam out ∧
            out.length = occ T P sentinel lam := by
  have hno : sentinel ∉ body T := sentinel_not_mem_body hT
  have happ : body T ++ [sentinel] = T := body_append_sentinel hT
  have hSfit : ∀ c ∈ body T, Fits w c := fun c hc => hTfit c (by rw [← happ]; simp [hc])
  have hSentFit : Fits w sentinel := hTfit sentinel (by rw [← happ]; simp)
  have h6 : 6 * eRight (body T) sentinel ≤ 2 ^ w := by
    have h1 : eRight (body T) sentinel ≤ eBar (body T) sentinel := eRight_le_eBar _ _
    unfold Fits at hidx_bound; omega
  obtain ⟨idx⟩ := SCDAWGIndex.exists_index (w := w) (hno := hno) (hpos := hbody_pos)
    hw h6 hSfit hSentFit
  have hsp : idx.span ≤ 227 * eBar (body T) sentinel + 105 := idx.span_le
  have hidx_arena : Fits w (baseAddr + idx.span) := hidx_bound.of_le (by omega)
  have hSlen_fit : Fits w ((body T).length + 1) := by
    have := body_length T; have := hT.1; exact hTlen.of_le (by omega)
  refine ⟨idx.span, idx.writeMem baseAddr bg, hsp,
    fun a ha => idx.writeMem_outside baseAddr bg ha,
    idx.writeMem_fits hw baseAddr bg hbg hidx_arena hSlen_fit hSfit hSentFit, ?_⟩
  intro P lam patPtr scratchAddr outPtr outMax hPpos hPno hPfit hQlen hpat_arena hscr_arena
    hout_arena hout_cap hdisj_is hdisj_ps hdisj_io hdisj_so x hxmem hxpat hxb hxp hxm hxlam
    hxs hxop
  have hrep : idx.Rep baseAddr x.mem :=
    (idx.rep_writeMem baseAddr bg).congr fun a ha1 ha2 => hxmem a ha1 ha2
  have hbl := body_length T
  have hT1 := hT.1
  have hSlen' : Fits w (P.length + lam + (body T).length + 2) := hQlen.of_le (by omega)
  obtain ⟨y, out, hex, hyout, hyob, hyol, hypres, hsol, hlen⟩ :=
    listContextualCode_spec hw hPpos hPno hPfit idx hSlen' hidx_arena hpat_arena hscr_arena
      hout_arena (by rw [happ]; exact hout_cap) hdisj_is hdisj_ps hdisj_io hdisj_so
      hxb hxp hxm hxlam hxs hxop hrep hxpat
  rw [happ] at hex hsol hlen
  exact ⟨y, out, hex, hyout, hyob, hyol, hypres, hsol, hlen⟩

/-! ## Section 4: Unconditional non-degenerate joint witness for Theorem 1 -/

/-- **Non-degenerate joint witness for `contextual_pattern_matching_optimal`**: on the paper's
running example `T = "alabaralalabarda$"` (`ex1Text`, length 17) with `P = "a"` (`[1]`) and
`λ = 2`, the 8 raw occurrences of `"a"` collapse to `occ = 7` distinct 2-contexts (positions 2 and
10 share `"al·a·ba"`), all hypotheses of `contextual_pattern_matching_optimal` hold
unconditionally under `w = 24`, and `listContextualCode 24` produces a verified contextual listing
`out` of length `7`. -/
theorem contextual_pattern_matching_witness :
    occ ex1Text [1] 0 2 = 7 ∧
    ∃ (span : ℕ) (mem : ℕ → ℕ),
      span ≤ 227 * eBar ex1Body 0 + 105 ∧
      (∀ a, Fits 24 (mem a)) ∧
      ∃ (y : Data 960) (out : List ℕ),
        let initMem := Function.update mem 1000000 1
        let x : Data 960 :=
          { regs := fun r =>
              if r = ListReg.base then 100
              else if r = ListReg.patPtr then 1000000
              else if r = ListReg.patLen then 1
              else if r = ListReg.lam then 2
              else if r = ListReg.scratch then 2000000
              else if r = ListReg.outPtr then 3000000
              else 0
            mem := initMem }
        ExecWithin 24 (listContextualCode 24) x y (400700 * 1 + 576 * 7 + 300) ∧
        OutBufRep 3000000 out y.mem ∧
        y.regs ListReg.outLen = 7 ∧
        SolvesContextualPM ex1Text [1] 0 2 out ∧
        out.length = 7 := by
  have hocc7 : occ ex1Text [1] 0 2 = 7 := by decide
  have hT : HasSentinel ex1Text 0 := example1_alabaralalabarda.1
  have hbody : body ex1Text = ex1Body := body_append_sentinel_eq ex1Body 0
  have hmcard : (maximalFinset ex1Body 0).card ≤ 289 := by
    have h1 : (maximalFinset ex1Body 0).card ≤ (allSubstrings ex1Body).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (allSubstrings ex1Body).card ≤
        (Finset.range (ex1Body.length + 1) ×ˢ Finset.range (ex1Body.length + 1)).card :=
      Finset.card_image_le
    rw [Finset.card_product, Finset.card_range] at h2
    have hlen : ex1Body.length = 16 := rfl
    rw [hlen] at h2
    omega
  have hall_alph : ∀ c ∈ ex1Body, c ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ) := by decide
  have heBar_le : eBar (body ex1Text) 0 ≤ 3500 := by
    rw [hbody, eBar_eq, eRight_eq_sum_maximal, eLeft_eq_sum_maximal]
    have hR : ∑ w ∈ maximalFinset ex1Body 0, (rightExts ex1Body 0 w).card ≤ 289 * 6 := by
      have hle : ∀ w ∈ maximalFinset ex1Body 0, (rightExts ex1Body 0 w).card ≤ 6 := by
        intro w _
        have hsub : rightExts ex1Body 0 w ⊆ {0, 1, 2, 3, 4, 5} := by
          intro c hc
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
          rw [rightExtChar_eq_dite]
          split_ifs with hlt
          · exact hall_alph _ (List.getElem_mem hlt)
          · decide
        exact le_trans (Finset.card_le_card hsub) (by decide)
      calc ∑ w ∈ maximalFinset ex1Body 0, (rightExts ex1Body 0 w).card
          ≤ ∑ _w ∈ maximalFinset ex1Body 0, 6 := Finset.sum_le_sum hle
        _ = (maximalFinset ex1Body 0).card * 6 := by simp
        _ ≤ 289 * 6 := Nat.mul_le_mul_right 6 hmcard
    have hL : ∑ w ∈ maximalFinset ex1Body 0, (leftExts ex1Body 0 w).card ≤ 289 * 6 := by
      have hle : ∀ w ∈ maximalFinset ex1Body 0, (leftExts ex1Body 0 w).card ≤ 6 := by
        intro w _
        have hsub : leftExts ex1Body 0 w ⊆ {0, 1, 2, 3, 4, 5} := by
          intro c hc
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
          rw [leftExtChar_eq_dite]
          split_ifs with hpos
          · exact hall_alph _ (List.getElem_mem (by have := (mem_occursPos.mp hj).1; omega))
          · decide
        exact le_trans (Finset.card_le_card hsub) (by decide)
      calc ∑ w ∈ maximalFinset ex1Body 0, (leftExts ex1Body 0 w).card
          ≤ ∑ _w ∈ maximalFinset ex1Body 0, 6 := Finset.sum_le_sum hle
        _ = (maximalFinset ex1Body 0).card * 6 := by simp
        _ ≤ 289 * 6 := Nat.mul_le_mul_right 6 hmcard
    omega
  have hidx_bound : Fits 24 (100 + (227 * eBar (body ex1Text) 0 + 105)) := by
    unfold Fits; omega
  have hTfit : ∀ c ∈ ex1Text, Fits 24 c := by decide
  obtain ⟨span, mem, hsp, _, hmem_fit, hq⟩ :=
    contextual_pattern_matching_optimal (w := 24) (baseAddr := 100) (by decide) ex1Text hT
      (by rw [hbody]; decide) hTfit (by decide) hidx_bound (fun _ => 0) (fun _ => by decide)
  have hsp_lt : 100 + span ≤ 1000000 := by omega
  let initMem := Function.update mem 1000000 1
  let x : Data 960 :=
    { regs := fun r =>
        if r = ListReg.base then 100
        else if r = ListReg.patPtr then 1000000
        else if r = ListReg.patLen then 1
        else if r = ListReg.lam then 2
        else if r = ListReg.scratch then 2000000
        else if r = ListReg.outPtr then 3000000
        else 0
      mem := initMem }
  obtain ⟨y, out, hex, _, hyob, hyol, _, hsol, hlen⟩ :=
    hq [1] 2 1000000 2000000 3000000 16 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by rw [hocc7]; omega)
      (Or.inl (by omega)) (Or.inl (by decide)) (Or.inl (by omega)) (Or.inl (by decide)) x
      (fun a ha1 ha2 => by
        change Function.update mem 1000000 1 a = mem a
        exact Function.update_of_ne (by omega : a ≠ 1000000) 1 mem)
      (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simp [x, initMem])
      (by dsimp only [x]; rw [ite_eq_left rfl])
      (by dsimp only [x]; rw [ite_eq_right (by decide), ite_eq_left rfl])
      (by dsimp only [x]; rw [ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl]; rfl)
      (by dsimp only [x]; rw [ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_left rfl])
      (by dsimp only [x]; rw [ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl])
      (by dsimp only [x]; rw [ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
        ite_eq_left rfl])
  rw [hocc7] at hex hlen
  exact ⟨hocc7, span, mem, by rwa [hbody] at hsp, hmem_fit, y, out, hex, hyob,
    hyol.trans hlen, hsol, hlen⟩

end Papers.arxiv_2606_31030.Contextual
