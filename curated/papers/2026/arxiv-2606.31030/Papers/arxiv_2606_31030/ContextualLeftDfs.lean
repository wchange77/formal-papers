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

public import Papers.arxiv_2606_31030.ContextualFrontier
public import Papers.arxiv_2606_31030.SCDAWGMem
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.WramOmega

/-!
# Explicit-Stack Word-RAM Left-Context DFS (`leftDfsCode`) for Algorithm 1

This module defines the `Fin 960` register frame (`ListReg` and scratch registers) for Algorithm 1
(`main.tex:433-475`), proves fuel-irrelevance of `leftOut`/`rightOut` and work potentials, and
verifies the iterative explicit-stack Word-RAM left-context DFS (`leftDfsCode`), which appends
`leftOut S sentinel lam (lam + 1) v h'` into the caller's output buffer in
`≤ 55 * leftWork S sentinel lam (lam + 1) v h' + 30` standard Word-RAM instructions using
`4 * lam + 8` words of mutable left-stack memory.

## Main definitions

* `Papers.arxiv_2606_31030.Contextual.ListReg`: caller-visible register interface on `Fin 960`.
* `Papers.arxiv_2606_31030.Contextual.leftDfsCode`: iterative Word-RAM `leftContextual(v, h')`.
* `Papers.arxiv_2606_31030.Contextual.StackOrdered`: strict height invariant bounding explicit
  DFS stack depth by `lam`.

## Main results

* `Papers.arxiv_2606_31030.Contextual.leftDfsCode_spec`: exact output, `O(leftWork + 1)`
  worst-case instruction bound, and frame preservation.
-/

public section

namespace Papers.arxiv_2606_31030.Contextual

open Cslib.WordRAM
open Papers.arxiv_2606_31030
open Papers.arxiv_2606_31030.Strings
open Papers.arxiv_2606_31030.CDAWGGrammar

/-! ## Section 1: Calling convention and register map (`Fin 960`) -/

-- Caller-visible register interface for `listContextualCode w` on `Fin 960`.
namespace ListReg
/-- Input: base address of `SCDAWGIndex.Rep` (preserved). -/
@[expose] def base : Fin 960 := ⟨0, by decide⟩
/-- Input: base address of pattern array `P[0..m-1]` (preserved). -/
@[expose] def patPtr : Fin 960 := ⟨1, by decide⟩
/-- Input: pattern length `m = P.length > 0` (preserved). -/
@[expose] def patLen : Fin 960 := ⟨2, by decide⟩
/-- Input: context length `λ` (preserved). -/
@[expose] def lam : Fin 960 := ⟨3, by decide⟩
/-- Input: mutable scratch buffer base address (`≥ 5 * m + 8 * λ + 32` words, preserved). -/
@[expose] def scratch : Fin 960 := ⟨4, by decide⟩
/-- Input: caller output buffer base address (`≥ occ` words, preserved). -/
@[expose] def outPtr : Fin 960 := ⟨5, by decide⟩
/-- Output: number of reported contextual occurrences (`= occ`). -/
@[expose] def outLen : Fin 960 := ⟨6, by decide⟩
end ListReg

/-- Constant `0` register. -/
@[expose] def lrZero : Fin 960 := ⟨7, by decide⟩
/-- Constant `1` register. -/
@[expose] def lrOne : Fin 960 := ⟨8, by decide⟩
/-- Cached `sinkNode.val` register. -/
@[expose] def lrSink : Fin 960 := ⟨9, by decide⟩
/-- Cached `m + lam` right-context target length register. -/
@[expose] def lrTargetR : Fin 960 := ⟨10, by decide⟩
/-- Right-DFS stack base address (`scratch + 5 * m + 16`). -/
@[expose] def lrRStkBase : Fin 960 := ⟨11, by decide⟩
/-- Left-DFS stack base address (`scratch + 5 * m + 4 * lam + 24`). -/
@[expose] def lrLStkBase : Fin 960 := ⟨12, by decide⟩
/-- Right-DFS stack height. -/
@[expose] def lrRSp : Fin 960 := ⟨13, by decide⟩
/-- Left-DFS stack height. -/
@[expose] def lrLSp : Fin 960 := ⟨14, by decide⟩
/-- Current right-DFS vertex register. -/
@[expose] def lrU : Fin 960 := ⟨15, by decide⟩
/-- Current right-DFS matched length register. -/
@[expose] def lrH : Fin 960 := ⟨16, by decide⟩
/-- Current left-DFS vertex register. -/
@[expose] def lrV : Fin 960 := ⟨17, by decide⟩
/-- Current left-DFS offset `h'` register. -/
@[expose] def lrHp : Fin 960 := ⟨18, by decide⟩
/-- Blind-search `found` output capture register. -/
@[expose] def lrFound : Fin 960 := ⟨19, by decide⟩
/-- Blind-search `isSink` output capture register. -/
@[expose] def lrIsSink : Fin 960 := ⟨20, by decide⟩
/-- Blind-search `uniquePos` output capture register. -/
@[expose] def lrUniquePos : Fin 960 := ⟨21, by decide⟩
/-- Current CSR edge index register. -/
@[expose] def lrCurIdx : Fin 960 := ⟨22, by decide⟩
/-- End CSR edge index register. -/
@[expose] def lrEndIdx : Fin 960 := ⟨23, by decide⟩
/-- Current edge destination vertex register. -/
@[expose] def lrDst : Fin 960 := ⟨24, by decide⟩
/-- Current edge label length register. -/
@[expose] def lrELen : Fin 960 := ⟨25, by decide⟩
/-- Current edge occurrence position register. -/
@[expose] def lrEOcc : Fin 960 := ⟨26, by decide⟩
/-- Scratch temporary register 1. -/
@[expose] def lrTmp : Fin 960 := ⟨27, by decide⟩
/-- Scratch temporary register 2. -/
@[expose] def lrTmp2 : Fin 960 := ⟨28, by decide⟩
/-- Scratch temporary register 3. -/
@[expose] def lrTmp3 : Fin 960 := ⟨29, by decide⟩

/-! ## Section 2: Fuel-irrelevance and stack-height invariants -/

/-- `leftOut` and `leftWork` are independent of `fuel` once `lam ≤ h' + fuel`. -/
theorem leftOut_work_fuel_irrel {S : List ℕ} {sentinel lam : ℕ} (hno : sentinel ∉ S) :
    ∀ f₁ f₂ (v : Fin (numNodes S sentinel)) (h' : ℕ),
      lam ≤ h' + f₁ → lam ≤ h' + f₂ →
      leftOut S sentinel lam f₁ v h' = leftOut S sentinel lam f₂ v h' ∧
      leftWork S sentinel lam f₁ v h' = leftWork S sentinel lam f₂ v h' := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ v h' h1 _
    have hge : lam ≤ h' := by omega
    rw [leftOut_of_ge _ _ _ _ _ hge, leftOut_of_ge _ _ _ _ _ hge,
      leftWork_of_ge _ _ _ _ _ hge, leftWork_of_ge _ _ _ _ _ hge]
    exact ⟨rfl, rfl⟩
  | succ f₁' ih =>
    intro f₂ v h' h1 h2
    by_cases hge : lam ≤ h'
    · rw [leftOut_of_ge _ _ _ _ _ hge, leftOut_of_ge _ _ _ _ _ hge,
        leftWork_of_ge _ _ _ _ _ hge, leftWork_of_ge _ _ _ _ _ hge]
      exact ⟨rfl, rfl⟩
    · have hlt : h' < lam := by omega
      cases f₂ with
      | zero => omega
      | succ f₂' =>
        rw [leftOut_succ_of_lt _ _ _ _ _ hlt, leftOut_succ_of_lt _ _ _ _ _ hlt,
          leftWork_succ_of_lt _ _ _ _ _ hlt, leftWork_succ_of_lt _ _ _ _ _ hlt]
        have hpt : ∀ e ∈ leftEdgesFrom S sentinel v,
            (if e.dst = sinkNode S sentinel then [e.occPos + h']
             else leftOut S sentinel lam f₁' e.dst (h' + e.label.length)) =
            (if e.dst = sinkNode S sentinel then [e.occPos + h']
             else leftOut S sentinel lam f₂' e.dst (h' + e.label.length)) ∧
            (1 + if e.dst = sinkNode S sentinel then 0
             else leftWork S sentinel lam f₁' e.dst (h' + e.label.length)) =
            (1 + if e.dst = sinkNode S sentinel then 0
             else leftWork S sentinel lam f₂' e.dst (h' + e.label.length)) := by
          intro e he
          obtain ⟨_, c, _, rfl⟩ := mem_leftEdgesFrom_iff.mp he
          have hlp := mkLeftEdge_label_pos hno v c
          by_cases hs : (mkLeftEdge S sentinel v c).dst = sinkNode S sentinel
          · simp [hs]
          · simp only [ite_eq_right hs]
            have hrec := ih f₂' (mkLeftEdge S sentinel v c).dst
              (h' + (mkLeftEdge S sentinel v c).label.length) (by omega) (by omega)
            exact ⟨hrec.1, by rw [hrec.2]⟩
        refine ⟨List.flatMap_congr (fun e he => (hpt e he).1), ?_⟩
        congr 1; exact congrArg List.sum (List.map_congr_left (fun e he => (hpt e he).2))

/-- `rightOut`, `rightWork`, and `totalLeftWork` are independent of `fuel` once
`m + lam ≤ h + fuel`. -/
theorem rightOut_work_fuel_irrel {S : List ℕ} {sentinel m lam : ℕ} (hno : sentinel ∉ S) :
    ∀ f₁ f₂ (u : Fin (numNodes S sentinel)) (h : ℕ),
      m + lam ≤ h + f₁ → m + lam ≤ h + f₂ →
      rightOut S sentinel m lam f₁ u h = rightOut S sentinel m lam f₂ u h ∧
      rightWork S sentinel m lam f₁ u h = rightWork S sentinel m lam f₂ u h ∧
      totalLeftWork S sentinel m lam f₁ u h = totalLeftWork S sentinel m lam f₂ u h := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ u h h1 _
    have hge : m + lam ≤ h := by omega
    rw [rightOut_of_ge _ _ _ _ _ _ hge, rightOut_of_ge _ _ _ _ _ _ hge,
      rightWork_of_ge _ _ _ _ _ _ hge, rightWork_of_ge _ _ _ _ _ _ hge,
      totalLeftWork_of_ge _ _ _ _ _ _ hge, totalLeftWork_of_ge _ _ _ _ _ _ hge]
    exact ⟨rfl, rfl, rfl⟩
  | succ f₁' ih =>
    intro f₂ u h h1 h2
    by_cases hge : m + lam ≤ h
    · rw [rightOut_of_ge _ _ _ _ _ _ hge, rightOut_of_ge _ _ _ _ _ _ hge,
        rightWork_of_ge _ _ _ _ _ _ hge, rightWork_of_ge _ _ _ _ _ _ hge,
        totalLeftWork_of_ge _ _ _ _ _ _ hge, totalLeftWork_of_ge _ _ _ _ _ _ hge]
      exact ⟨rfl, rfl, rfl⟩
    · have hlt : h < m + lam := by omega
      cases f₂ with
      | zero => omega
      | succ f₂' =>
        rw [rightOut_succ_of_lt _ _ _ _ _ _ hlt, rightOut_succ_of_lt _ _ _ _ _ _ hlt,
          rightWork_succ_of_lt _ _ _ _ _ _ hlt, rightWork_succ_of_lt _ _ _ _ _ _ hlt,
          totalLeftWork_succ_of_lt _ _ _ _ _ _ hlt, totalLeftWork_succ_of_lt _ _ _ _ _ _ hlt]
        have hpt : ∀ e ∈ rightEdgesFrom S sentinel u,
            (if e.dst = sinkNode S sentinel then [e.occPos + ((nodeLabel S sentinel u).length - h)]
             else rightOut S sentinel m lam f₁' e.dst (h + e.label.length)) =
            (if e.dst = sinkNode S sentinel then [e.occPos + ((nodeLabel S sentinel u).length - h)]
             else rightOut S sentinel m lam f₂' e.dst (h + e.label.length)) ∧
            (1 + if e.dst = sinkNode S sentinel then 0
             else rightWork S sentinel m lam f₁' e.dst (h + e.label.length)) =
            (1 + if e.dst = sinkNode S sentinel then 0
             else rightWork S sentinel m lam f₂' e.dst (h + e.label.length)) ∧
            (if e.dst = sinkNode S sentinel then 0
             else totalLeftWork S sentinel m lam f₁' e.dst (h + e.label.length)) =
            (if e.dst = sinkNode S sentinel then 0
             else totalLeftWork S sentinel m lam f₂' e.dst (h + e.label.length)) := by
          intro e he
          obtain ⟨_, c, _, rfl⟩ := mem_rightEdgesFrom_iff.mp he
          have hlp := mkRightEdge_label_pos hno u c
          by_cases hs : (mkRightEdge S sentinel u c).dst = sinkNode S sentinel
          · simp [hs]
          · simp only [ite_eq_right hs]
            have hrec := ih f₂' (mkRightEdge S sentinel u c).dst
              (h + (mkRightEdge S sentinel u c).label.length) (by omega) (by omega)
            exact ⟨hrec.1, by rw [hrec.2.1], hrec.2.2⟩
        refine ⟨List.flatMap_congr (fun e he => (hpt e he).1), ?_, ?_⟩
        · congr 1; exact congrArg List.sum (List.map_congr_left (fun e he => (hpt e he).2.1))
        · exact congrArg List.sum (List.map_congr_left (fun e he => (hpt e he).2.2))

/-- Strictly decreasing height invariant for a DFS frame stack (`(node, depthVal, cursor)`),
with all `depthVal` strictly inside `[low, bound)`. -/
@[expose] def StackOrdered {V : ℕ} (low bound : ℕ) : List (Fin V × ℕ × ℕ) → Prop
  | [] => True
  | f :: rest => low ≤ f.2.1 ∧ f.2.1 < bound ∧ StackOrdered low f.2.1 rest

theorem StackOrdered.length_le {V : ℕ} {low bound : ℕ} {stk : List (Fin V × ℕ × ℕ)}
    (h : StackOrdered low bound stk) : stk.length ≤ bound - low := by
  induction stk generalizing bound with
  | nil => simp
  | cons f rest ih =>
    rcases h with ⟨hlo, hhi, hrest⟩
    have := ih hrest
    simp only [List.length_cons]; omega

theorem StackOrdered.mono {V : ℕ} {low b₁ b₂ : ℕ} {stk : List (Fin V × ℕ × ℕ)}
    (h : StackOrdered low b₁ stk) (hle : b₁ ≤ b₂) : StackOrdered low b₂ stk := by
  cases stk with
  | nil => trivial
  | cons f rest => exact ⟨h.1, lt_of_lt_of_le h.2.1 hle, h.2.2⟩

/-- Flat 4-word RAM representation of a DFS frame stack (`stk.reverse` bottom-to-top) at `stkBase`:
each frame `(u, d, k)` is stored as `(u.val, d, csrStart u.val + k, csrStart (u.val + 1))`. -/
@[expose] def DfsStackRep {V : ℕ} (csrStart : ℕ → ℕ) (stkBase : ℕ)
    (stk : List (Fin V × ℕ × ℕ)) (mem : ℕ → ℕ) : Prop :=
  ∀ i (hi : i < stk.length),
    let f := stk.reverse[i]'(by simp only [List.length_reverse]; exact hi)
    mem (stkBase + 4 * i) = f.1.val ∧
    mem (stkBase + 4 * i + 1) = f.2.1 ∧
    mem (stkBase + 4 * i + 2) = csrStart f.1.val + f.2.2 ∧
    mem (stkBase + 4 * i + 3) = csrStart (f.1.val + 1)

theorem dfsStackRep_congr {V : ℕ} {csrStart : ℕ → ℕ} {stkBase : ℕ}
    {stk : List (Fin V × ℕ × ℕ)} {mem₁ mem₂ : ℕ → ℕ}
    (h : DfsStackRep csrStart stkBase stk mem₁)
    (heq : ∀ a, stkBase ≤ a → a < stkBase + 4 * stk.length → mem₂ a = mem₁ a) :
    DfsStackRep csrStart stkBase stk mem₂ := fun i hi => by
  have ⟨h1, h2, h3, h4⟩ := h i hi
  exact ⟨(heq _ (by omega) (by omega)).trans h1, (heq _ (by omega) (by omega)).trans h2,
    (heq _ (by omega) (by omega)).trans h3, (heq _ (by omega) (by omega)).trans h4⟩

theorem dfsStackRep_push {V : ℕ} {csrStart : ℕ → ℕ} {stkBase : ℕ}
    {stk : List (Fin V × ℕ × ℕ)} {f : Fin V × ℕ × ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : DfsStackRep csrStart stkBase stk mem₁)
    (hold : ∀ a, stkBase ≤ a → a < stkBase + 4 * stk.length → mem₂ a = mem₁ a)
    (h1 : mem₂ (stkBase + 4 * stk.length) = f.1.val)
    (h2 : mem₂ (stkBase + 4 * stk.length + 1) = f.2.1)
    (h3 : mem₂ (stkBase + 4 * stk.length + 2) = csrStart f.1.val + f.2.2)
    (h4 : mem₂ (stkBase + 4 * stk.length + 3) = csrStart (f.1.val + 1)) :
    DfsStackRep csrStart stkBase (f :: stk) mem₂ := fun i hi => by
  simp only [List.length_cons] at hi
  by_cases hlt : i < stk.length
  · have hget : (f :: stk).reverse[i]'(by
        simp only [List.length_reverse, List.length_cons]; omega) =
        stk.reverse[i]'(by simp only [List.length_reverse]; exact hlt) := by
      simp only [List.reverse_cons]
      exact List.getElem_append_left (by simp only [List.length_reverse]; exact hlt)
    dsimp only; rw [hget]
    have ⟨ha, hb, hc, hd⟩ := h i hlt
    exact ⟨(hold _ (by omega) (by omega)).trans ha, (hold _ (by omega) (by omega)).trans hb,
      (hold _ (by omega) (by omega)).trans hc, (hold _ (by omega) (by omega)).trans hd⟩
  · have hi_eq : i = stk.length := by omega
    subst hi_eq
    have hget : (f :: stk).reverse[stk.length]'(by simp) = f := by
      simp [List.reverse_cons, List.getElem_append_right]
    dsimp only; rw [hget]; exact ⟨h1, h2, h3, h4⟩

theorem dfsStackRep_pop {V : ℕ} {csrStart : ℕ → ℕ} {stkBase : ℕ}
    {f : Fin V × ℕ × ℕ} {rest : List (Fin V × ℕ × ℕ)} {mem : ℕ → ℕ}
    (h : DfsStackRep csrStart stkBase (f :: rest) mem) :
    DfsStackRep csrStart stkBase rest mem := fun i hi => by
  have h1 := h i (by simp only [List.length_cons]; omega)
  have hget : (f :: rest).reverse[i]'(by
      simp only [List.length_reverse, List.length_cons]; omega) =
      rest.reverse[i]'(by simp only [List.length_reverse]; exact hi) := by
    simp only [List.reverse_cons]
    exact List.getElem_append_left (by simp only [List.length_reverse]; exact hi)
  simpa only [hget] using h1

theorem dfsStackRep_top {V : ℕ} {csrStart : ℕ → ℕ} {stkBase : ℕ}
    {f : Fin V × ℕ × ℕ} {rest : List (Fin V × ℕ × ℕ)} {mem : ℕ → ℕ}
    (h : DfsStackRep csrStart stkBase (f :: rest) mem) :
    mem (stkBase + 4 * rest.length) = f.1.val ∧
    mem (stkBase + 4 * rest.length + 1) = f.2.1 ∧
    mem (stkBase + 4 * rest.length + 2) = csrStart f.1.val + f.2.2 ∧
    mem (stkBase + 4 * rest.length + 3) = csrStart (f.1.val + 1) := by
  have h1 := h rest.length (by simp)
  have hget : (f :: rest).reverse[rest.length]'(by simp) = f := by
    simp [List.reverse_cons, List.getElem_append_right]
  simpa only [hget] using h1

/-- Output buffer invariant: `outBuf` is stored verbatim at `[outPtr, outPtr + outBuf.length)`. -/
@[expose] def OutBufRep (outPtr : ℕ) (outBuf : List ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i (hi : i < outBuf.length), mem (outPtr + i) = outBuf[i]'hi

theorem outBufRep_append_singleton {outPtr p : ℕ} {outBuf : List ℕ} {mem : ℕ → ℕ}
    (h : OutBufRep outPtr outBuf mem) :
    OutBufRep outPtr (outBuf ++ [p]) (Function.update mem (outPtr + outBuf.length) p) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < outBuf.length
  · rw [Function.update_of_ne (by omega), List.getElem_append_left hlt]
    exact h i hlt
  · have hi_eq : i = outBuf.length := by omega
    subst hi_eq
    rw [Function.update_self, List.getElem_append_right (le_refl _)]
    simp

theorem outBufRep_congr {outPtr : ℕ} {outBuf : List ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : OutBufRep outPtr outBuf mem₁)
    (heq : ∀ a, outPtr ≤ a → a < outPtr + outBuf.length → mem₂ a = mem₁ a) :
    OutBufRep outPtr outBuf mem₂ := fun i hi =>
  (heq _ (by omega) (by omega)).trans (h i hi)

/-! ## Section 3: Word-RAM `leftDfsCode` program -/

/-- Emit `nodeOcc[lrV] + lrHp` into `outPtr[outLen]` and increment `outLen`. -/
def emitNodeOccPlusHp : Code .standard 960 :=
  ram[
    lrTmp ← #3; lrTmp ← ListReg.base + lrTmp; lrTmp ← *lrTmp;
    lrTmp ← lrTmp + lrV; lrTmp2 ← *lrTmp;
    lrTmp2 ← lrTmp2 + lrHp;
    lrTmp ← ListReg.outPtr + ListReg.outLen; *lrTmp ← lrTmp2;
    ListReg.outLen ← ListReg.outLen + lrOne
  ]

/-- Push left-DFS frame `(lrV, lrHp, lStart[lrV], lStart[lrV + 1])` onto left-stack. -/
def pushLeftFrame : Code .standard 960 :=
  ram[
    lrTmp ← #8; lrTmp ← ListReg.base + lrTmp; lrTmp ← *lrTmp;
    lrTmp ← lrTmp + lrV; lrCurIdx ← *lrTmp;
    lrTmp ← lrTmp + lrOne; lrEndIdx ← *lrTmp;
    lrTmp ← lrLSp + lrLSp; lrTmp ← lrTmp + lrTmp; lrTmp ← lrLStkBase + lrTmp;
    *lrTmp ← lrV;
    lrTmp ← lrTmp + lrOne; *lrTmp ← lrHp;
    lrTmp ← lrTmp + lrOne; *lrTmp ← lrCurIdx;
    lrTmp ← lrTmp + lrOne; *lrTmp ← lrEndIdx;
    lrLSp ← lrLSp + lrOne
  ]

private def peekLeftFrame : Code .standard 960 :=
  ram[
    lrTmp ← lrLSp - lrOne; lrTmp ← lrTmp + lrTmp; lrTmp ← lrTmp + lrTmp;
    lrTmp ← lrLStkBase + lrTmp;
    lrV ← *lrTmp;
    lrTmp ← lrTmp + lrOne; lrHp ← *lrTmp;
    lrTmp ← lrTmp + lrOne; lrCurIdx ← *lrTmp;
    lrTmp ← lrTmp + lrOne; lrEndIdx ← *lrTmp
  ]

private def advLeftFrame : Code .standard 960 :=
  ram[
    lrTmp ← lrLSp - lrOne; lrTmp ← lrTmp + lrTmp; lrTmp ← lrTmp + lrTmp;
    lrTmp ← lrLStkBase + lrTmp; lrTmp ← lrTmp + lrOne; lrTmp ← lrTmp + lrOne;
    lrTmp2 ← lrCurIdx + lrOne; *lrTmp ← lrTmp2;
    lrTmp ← #9; lrTmp ← ListReg.base + lrTmp; lrTmp ← *lrTmp;
    lrTmp ← lrTmp + lrCurIdx; lrDst ← *lrTmp;
    lrTmp ← #10; lrTmp ← ListReg.base + lrTmp; lrTmp ← *lrTmp;
    lrTmp ← lrTmp + lrCurIdx; lrELen ← *lrTmp;
    lrTmp ← #11; lrTmp ← ListReg.base + lrTmp; lrTmp ← *lrTmp;
    lrTmp ← lrTmp + lrCurIdx; lrEOcc ← *lrTmp
  ]

private def emitLeftLeaf : Code .standard 960 :=
  ram[
    lrTmp2 ← lrEOcc + lrHp;
    lrTmp ← ListReg.outPtr + ListReg.outLen; *lrTmp ← lrTmp2;
    ListReg.outLen ← ListReg.outLen + lrOne
  ]

private def stepLeftChild : Code .standard 960 :=
  ram[ lrV ← lrDst; lrHp ← lrHp + lrELen ]

private def popLeftFrame : Code .standard 960 :=
  ram[ lrLSp ← lrLSp - lrOne ]

/-- Iterative Word-RAM `leftContextual(lrV, lrHp)` (`main.tex:448-457`). -/
def leftDfsCode : Code .standard 960 :=
  .branch (.lt lrHp ListReg.lam)
    (.seq (ram[ lrLSp ← #0 ]) <|
     .seq pushLeftFrame <|
     .loop (.lt lrZero lrLSp)
       (.seq peekLeftFrame <|
        .branch (.lt lrCurIdx lrEndIdx)
          (.seq advLeftFrame <|
           .branch (.eq lrDst lrSink) emitLeftLeaf
             (.seq stepLeftChild <|
              .branch (.lt lrHp ListReg.lam) pushLeftFrame emitNodeOccPlusHp))
          popLeftFrame))
    emitNodeOccPlusHp

/-! ## Section 4: `leftDfsCode_spec` -/

private theorem fits_small960 {w k : ℕ} (hw : 4 ≤ w) (hk : k < 16) : Fits w k := by
  change k < 2 ^ w
  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega

private def leftFrameOut (S : List ℕ) (sentinel lam : ℕ)
    (f : Fin (numNodes S sentinel) × ℕ × ℕ) : List ℕ :=
  ((leftEdgesFrom S sentinel f.1).drop f.2.2).flatMap fun e =>
    if e.dst = sinkNode S sentinel then [e.occPos + f.2.1]
    else leftOut S sentinel lam (lam + 1) e.dst (f.2.1 + e.label.length)

private def leftFramePot (S : List ℕ) (sentinel lam : ℕ)
    (f : Fin (numNodes S sentinel) × ℕ × ℕ) : ℕ :=
  1 + (((leftEdgesFrom S sentinel f.1).drop f.2.2).map fun e =>
    1 + if e.dst = sinkNode S sentinel then 0
        else leftWork S sentinel lam (lam + 1) e.dst (f.2.1 + e.label.length)).sum

private def leftStackValid (S : List ℕ) (sentinel : ℕ) (P W : List ℕ)
    (stk : List (Fin (numNodes S sentinel) × ℕ × ℕ)) : Prop :=
  ∀ f ∈ stk, LeftInv S sentinel P f.1 f.2.1 W ∧
    f.2.2 ≤ (leftEdgesFrom S sentinel f.1).length

private theorem emitNodeOccPlusHp_spec {w : ℕ} (hw : 4 ≤ w)
    {S P W : List ℕ} {sentinel : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : SCDAWGIndex w S sentinel hno hpos)
    {baseAddr outPtr outMax : ℕ}
    (hSlen : Fits w (S.length + 1))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hout_arena : Fits w (outPtr + outMax))
    (hdisj_io : baseAddr + idx.span ≤ outPtr ∨ outPtr + outMax ≤ baseAddr)
    {v : Fin (numNodes S sentinel)} {h' : ℕ} (hL : LeftInv S sentinel P v h' W)
    {outBuf : List ℕ} (hout_lt : outBuf.length < outMax)
    {x : Data 960}
    (hxb : x.regs ListReg.base = baseAddr)
    (hxop : x.regs ListReg.outPtr = outPtr)
    (hxol : x.regs ListReg.outLen = outBuf.length)
    (hxo : x.regs lrOne = 1)
    (hxv : x.regs lrV = v.val) (hxhp : x.regs lrHp = h')
    (hrep : idx.Rep baseAddr x.mem)
    (hob : OutBufRep outPtr outBuf x.mem) :
    ∃ y, ExecWithin w emitNodeOccPlusHp x y 10 ∧
      y.mem = Function.update x.mem (outPtr + outBuf.length) (nodeOcc S sentinel v + h') ∧
      idx.Rep baseAddr y.mem ∧
      OutBufRep outPtr (outBuf ++ [nodeOcc S sentinel v + h']) y.mem ∧
      y.regs ListReg.outLen = outBuf.length + 1 ∧
      (∀ r : Fin 960, r ∉ ([lrTmp, lrTmp2, ListReg.outLen] : List (Fin 960)) →
        y.regs r = x.regs r) := by
  have hf3 : Fits w 3 := fits_small960 hw (by omega)
  have hf_b3 : Fits w (baseAddr + 3) := hidx_arena.of_le (by
    obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ :=
      idx.layout_eqs baseAddr
    omega)
  have hf_no : Fits w (SCDAWGIndex.nodeOccBase S sentinel baseAddr + v.val) :=
    hidx_arena.of_le (by
      obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ :=
        idx.layout_eqs baseAddr
      have := v.isLt; omega)
  have hpos_le : nodeOcc S sentinel v + h' ≤ S.length := by
    have := (hL.occursAt (nodeOcc_mem_occursPos hL.1)).1.1; omega
  have hf_val : Fits w (nodeOcc S sentinel v + h') := hSlen.of_le (by omega)
  have hf_op : Fits w (outPtr + outBuf.length) := hout_arena.of_le (by omega)
  have hf_ol1 : Fits w (outBuf.length + 1) := hout_arena.of_le (by omega)
  have hrun : ∃ y, ExecWithin (B := .standard) w emitNodeOccPlusHp x y 9 ∧
      y.mem = Function.update x.mem (outPtr + outBuf.length) (nodeOcc S sentinel v + h') ∧
      y.regs ListReg.outLen = outBuf.length + 1 ∧
      (∀ r : Fin 960, r ∉ ([lrTmp, lrTmp2, ListReg.outLen] : List (Fin 960)) →
        y.regs r = x.regs r) := by
    refine WP.exists_execWithin ?_
    unfold emitNodeOccPlusHp
    have hb3 := hrep.hdr3
    have hno_v := hrep.nodeOcc_rep v hL.1
    wram_exec [hf3, hxb, hf_b3, hb3, hxv, hf_no, hno_v, hxhp, hf_val, hxop, hxol, hf_op, hxo,
      hf_ol1]
    refine ⟨by simp [Data.write, Data.set], by wram_simp, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [Data.set_regs, Data.write, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
      Function.update_of_ne hr.2.2]
  obtain ⟨y, hex, hym, hyol, hypres⟩ := hrun
  refine ⟨y, hex.mono (by omega), hym,
    hrep.congr (fun a ha1 ha2 => by rw [hym, Function.update_of_ne (by omega)]),
    by rw [hym]; exact outBufRep_append_singleton hob, hyol, hypres⟩

private theorem pushLeftFrame_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel lam : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : SCDAWGIndex w S sentinel hno hpos)
    {baseAddr lStkBase : ℕ}
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hlstk_arena : Fits w (lStkBase + 4 * lam + 8))
    (hdisj_il : baseAddr + idx.span ≤ lStkBase ∨ lStkBase + 4 * lam + 8 ≤ baseAddr)
    {v : Fin (numNodes S sentinel)} {h' : ℕ}
    {stk : List (Fin (numNodes S sentinel) × ℕ × ℕ)} (hlen : stk.length ≤ lam)
    {x : Data 960}
    (hxb : x.regs ListReg.base = baseAddr)
    (hxo : x.regs lrOne = 1)
    (hxsb : x.regs lrLStkBase = lStkBase)
    (hxsp : x.regs lrLSp = stk.length)
    (hxv : x.regs lrV = v.val) (hxhp : x.regs lrHp = h')
    (hrep : idx.Rep baseAddr x.mem)
    (hstk : DfsStackRep (lCsrStart S sentinel) lStkBase stk x.mem) :
    ∃ y, ExecWithin w pushLeftFrame x y 18 ∧
      (∀ a, a < lStkBase + 4 * stk.length ∨ lStkBase + 4 * stk.length + 4 ≤ a →
        y.mem a = x.mem a) ∧
      idx.Rep baseAddr y.mem ∧
      DfsStackRep (lCsrStart S sentinel) lStkBase ((v, h', 0) :: stk) y.mem ∧
      y.regs lrLSp = stk.length + 1 ∧
      (∀ r : Fin 960, r ∉ ([lrTmp, lrCurIdx, lrEndIdx, lrLSp] : List (Fin 960)) →
        y.regs r = x.regs r) := by
  have hf8 : Fits w 8 := fits_small960 hw (by omega)
  have ⟨hf_b8_le, hf_ls0_le, hf_ls1_le⟩ :
      baseAddr + 8 ≤ baseAddr + idx.span ∧
      SCDAWGIndex.lStartBase S sentinel baseAddr + v.val ≤ baseAddr + idx.span ∧
      SCDAWGIndex.lStartBase S sentinel baseAddr + v.val + 1 ≤ baseAddr + idx.span := by
    obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ :=
      idx.layout_eqs baseAddr
    have := v.isLt; omega
  have hf_b8 : Fits w (baseAddr + 8) := hidx_arena.of_le hf_b8_le
  have hf_ls0 : Fits w (SCDAWGIndex.lStartBase S sentinel baseAddr + v.val) :=
    hidx_arena.of_le hf_ls0_le
  have hf_ls1 : Fits w (SCDAWGIndex.lStartBase S sentinel baseAddr + v.val + 1) :=
    hidx_arena.of_le hf_ls1_le
  have hf_2s : Fits w (stk.length + stk.length) := hlstk_arena.of_le (by omega)
  have hf_4s : Fits w (stk.length + stk.length + (stk.length + stk.length)) :=
    hlstk_arena.of_le (by omega)
  have hf_p0 : Fits w (lStkBase + (stk.length + stk.length + (stk.length + stk.length))) :=
    hlstk_arena.of_le (by omega)
  have hf_p1 : Fits w (lStkBase + (stk.length + stk.length + (stk.length + stk.length)) + 1) :=
    hlstk_arena.of_le (by omega)
  have hf_p2 : Fits w (lStkBase + (stk.length + stk.length + (stk.length + stk.length)) + 1 + 1) :=
    hlstk_arena.of_le (by omega)
  have hf_p3 :
      Fits w (lStkBase + (stk.length + stk.length + (stk.length + stk.length)) + 1 + 1 + 1) :=
    hlstk_arena.of_le (by omega)
  have hf_sp1 : Fits w (stk.length + 1) := hlstk_arena.of_le (by omega)
  have hrun : ∃ y, ExecWithin (B := .standard) w pushLeftFrame x y 18 ∧
      y.mem = Function.update
        (Function.update
          (Function.update
            (Function.update x.mem (lStkBase + 4 * stk.length) v.val)
            (lStkBase + 4 * stk.length + 1) h')
          (lStkBase + 4 * stk.length + 2) (lCsrStart S sentinel v.val))
        (lStkBase + 4 * stk.length + 3) (lCsrStart S sentinel (v.val + 1)) ∧
      y.regs lrLSp = stk.length + 1 ∧
      (∀ r : Fin 960, r ∉ ([lrTmp, lrCurIdx, lrEndIdx, lrLSp] : List (Fin 960)) →
        y.regs r = x.regs r) := by
    refine WP.exists_execWithin ?_
    unfold pushLeftFrame
    have hb8 := hrep.hdr8
    have hls0 := hrep.lStart_rep v.val (Nat.le_of_lt v.isLt)
    have hls1 : x.mem (SCDAWGIndex.lStartBase S sentinel baseAddr + v.val + 1) =
        lCsrStart S sentinel (v.val + 1) := by
      have := hrep.lStart_rep (v.val + 1) v.isLt
      simpa [Nat.add_assoc] using this
    wram_exec [hf8, hxb, hf_b8, hb8, hxv, hf_ls0, hls0, hxo, hf_ls1, hls1, hxsp, hf_2s, hf_4s,
      hxsb, hf_p0, hxhp, hf_p1, hf_p2, hf_p3, hf_sp1]
    refine ⟨?_, by wram_simp, fun r hr => ?_⟩
    · have h4 : stk.length + stk.length + (stk.length + stk.length) = 4 * stk.length := by omega
      have h2' : lStkBase + 4 * stk.length + 1 + 1 = lStkBase + 4 * stk.length + 2 := by omega
      have h3' : lStkBase + 4 * stk.length + 2 + 1 = lStkBase + 4 * stk.length + 3 := by omega
      simp only [Data.write, Data.set, h4, h2', h3']
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [Data.set_regs, Data.write, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
        Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2]
  obtain ⟨y, hex, hym, hysp, hypres⟩ := hrun
  have hout_m : ∀ a, a < lStkBase + 4 * stk.length ∨ lStkBase + 4 * stk.length + 4 ≤ a →
      y.mem a = x.mem a := fun a ha => by
    rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine ⟨y, hex.mono (by omega), hout_m,
    hrep.congr (fun a ha1 ha2 =>
      hout_m a (by rcases hdisj_il with h | h <;> [left; right] <;> omega)),
    dfsStackRep_push hstk (fun a ha1 ha2 => hout_m a (Or.inl (by omega)))
      (by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self])
      (by rw [hym, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self])
      (by rw [hym, Function.update_of_ne (by omega), Function.update_self]; dsimp only; omega)
      (by rw [hym, Function.update_self]),
    hysp, hypres⟩

private theorem peekLeftFrame_spec {w : ℕ}
    {S : List ℕ} {sentinel lam : ℕ} {lStkBase : ℕ}
    (hlstk_arena : Fits w (lStkBase + 4 * lam + 8))
    {u : Fin (numNodes S sentinel)} {hu k : ℕ}
    {rest : List (Fin (numNodes S sentinel) × ℕ × ℕ)} (hlen : rest.length + 1 ≤ lam)
    {s : Data 960}
    (hso : s.regs lrOne = 1) (hssb : s.regs lrLStkBase = lStkBase)
    (hssp : s.regs lrLSp = rest.length + 1)
    (htop : s.mem (lStkBase + 4 * rest.length) = u.val ∧
      s.mem (lStkBase + 4 * rest.length + 1) = hu ∧
      s.mem (lStkBase + 4 * rest.length + 2) = lCsrStart S sentinel u.val + k ∧
      s.mem (lStkBase + 4 * rest.length + 3) = lCsrStart S sentinel (u.val + 1)) :
    ∃ s₁, ExecWithin (B := .standard) w peekLeftFrame s s₁ 11 ∧
      s₁.mem = s.mem ∧
      s₁.regs lrV = u.val ∧ s₁.regs lrHp = hu ∧
      s₁.regs lrCurIdx = lCsrStart S sentinel u.val + k ∧
      s₁.regs lrEndIdx = lCsrStart S sentinel (u.val + 1) ∧
      (∀ r : Fin 960, r ∉ ([lrTmp, lrV, lrHp, lrCurIdx, lrEndIdx] : List (Fin 960)) →
        s₁.regs r = s.regs r) := by
  refine WP.exists_execWithin ?_
  unfold peekLeftFrame
  have hsub : (rest.length + 1) - 1 = rest.length := by omega
  have hf_r : Fits w rest.length := hlstk_arena.of_le (by omega)
  have hf_2r : Fits w (rest.length + rest.length) := hlstk_arena.of_le (by omega)
  have hf_4r : Fits w (rest.length + rest.length + (rest.length + rest.length)) :=
    hlstk_arena.of_le (by omega)
  have h4r : rest.length + rest.length + (rest.length + rest.length) = 4 * rest.length := by omega
  have hf_p0 : Fits w (lStkBase + 4 * rest.length) := hlstk_arena.of_le (by omega)
  have hf_p1 : Fits w (lStkBase + 4 * rest.length + 1) := hlstk_arena.of_le (by omega)
  have hf_p2 : Fits w (lStkBase + 4 * rest.length + 1 + 1) := hlstk_arena.of_le (by omega)
  have hf_p3 : Fits w (lStkBase + 4 * rest.length + 1 + 1 + 1) := hlstk_arena.of_le (by omega)
  have ht0 := htop.1
  have ht1 := htop.2.1
  have ht2 : s.mem (lStkBase + 4 * rest.length + 1 + 1) = lCsrStart S sentinel u.val + k := by
    simpa [Nat.add_assoc] using htop.2.2.1
  have ht3 : s.mem (lStkBase + 4 * rest.length + 1 + 1 + 1) = lCsrStart S sentinel (u.val + 1) := by
    simpa [Nat.add_assoc] using htop.2.2.2
  wram_exec [hssp, hso, hsub, hf_r, hf_2r, hf_4r, h4r, hssb, hf_p0, ht0, hf_p1, ht1,
    hf_p2, ht2, hf_p3, ht3]
  refine ⟨rfl, by wram_simp [hsub, h4r, ht0], by wram_simp [hsub, h4r, ht1],
    by wram_simp [hsub, h4r, ht2], by wram_simp [hsub, h4r, ht3], fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Function.update_of_ne hr.1, Function.update_of_ne hr.2.1,
    Function.update_of_ne hr.2.2.1, Function.update_of_ne hr.2.2.2.1,
    Function.update_of_ne hr.2.2.2.2]

private theorem advLeftFrame_spec {w : ℕ} (hw : 4 ≤ w)
    {S : List ℕ} {sentinel lam : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : SCDAWGIndex w S sentinel hno hpos)
    {baseAddr lStkBase : ℕ}
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hlstk_arena : Fits w (lStkBase + 4 * lam + 8))
    (hdisj_il : baseAddr + idx.span ≤ lStkBase ∨ lStkBase + 4 * lam + 8 ≤ baseAddr)
    {u : Fin (numNodes S sentinel)} {k : ℕ} (hklt : k < (leftEdgesFrom S sentinel u).length)
    {rest : List (Fin (numNodes S sentinel) × ℕ × ℕ)} (hlen : rest.length + 1 ≤ lam)
    {s₁ : Data 960}
    (h1b : s₁.regs ListReg.base = baseAddr)
    (h1o : s₁.regs lrOne = 1) (h1sb : s₁.regs lrLStkBase = lStkBase)
    (h1sp : s₁.regs lrLSp = rest.length + 1)
    (h1cur : s₁.regs lrCurIdx = lCsrStart S sentinel u.val + k)
    (hrep : idx.Rep baseAddr s₁.mem) :
    let e := (leftEdgesFrom S sentinel u)[k]'hklt
    ∃ s₂, ExecWithin (B := .standard) w advLeftFrame s₁ s₂ 23 ∧
      s₂.mem = Function.update s₁.mem (lStkBase + 4 * rest.length + 2)
        (lCsrStart S sentinel u.val + (k + 1)) ∧
      s₂.regs lrDst = e.dst.val ∧ s₂.regs lrELen = e.label.length ∧
      s₂.regs lrEOcc = e.occPos ∧
      (∀ r : Fin 960, r ∉ ([lrTmp, lrTmp2, lrDst, lrELen, lrEOcc] : List (Fin 960)) →
        s₂.regs r = s₁.regs r) := by
  dsimp only
  set e := (leftEdgesFrom S sentinel u)[k]'hklt
  have hcsr_succ := lCsrStart_succ S sentinel u
  have he_csr_lt : lCsrStart S sentinel u.val + k < eLeft S sentinel := by
    have := lCsrStart_le_eLeft S sentinel (u.val + 1); omega
  have he_csr_get : (csrLeftEdges S sentinel)[lCsrStart S sentinel u.val + k]'(by
      rw [csrLeftEdges_length]; exact he_csr_lt) = e :=
    csrLeftEdges_getElem_csr S sentinel u hklt
  have hsub : (rest.length + 1) - 1 = rest.length := by omega
  have hf_r : Fits w rest.length := hlstk_arena.of_le (by omega)
  have hf_2r : Fits w (rest.length + rest.length) := hlstk_arena.of_le (by omega)
  have hf_4r : Fits w (rest.length + rest.length + (rest.length + rest.length)) :=
    hlstk_arena.of_le (by omega)
  have h4r : rest.length + rest.length + (rest.length + rest.length) = 4 * rest.length := by omega
  have hf_p0 : Fits w (lStkBase + 4 * rest.length) := hlstk_arena.of_le (by omega)
  have hf_p1 : Fits w (lStkBase + 4 * rest.length + 1) := hlstk_arena.of_le (by omega)
  have hf_p2 : Fits w (lStkBase + 4 * rest.length + 1 + 1) := hlstk_arena.of_le (by omega)
  have hwr_addr : lStkBase + 4 * rest.length + 1 + 1 = lStkBase + 4 * rest.length + 2 := by omega
  have hf9 : Fits w 9 := fits_small960 hw (by omega)
  have hf10 : Fits w 10 := fits_small960 hw (by omega)
  have hf11 : Fits w 11 := fits_small960 hw (by omega)
  have ⟨hspan_ge, hcur1_le, hidx_edst_lt, hidx_elen_lt, hidx_eocc_lt, hbase_le_edst, hbase_le_elen,
      hbase_le_eocc⟩ :
      16 ≤ idx.span ∧
      lCsrStart S sentinel u.val + k + 1 ≤ baseAddr + idx.span ∧
      SCDAWGIndex.lEdgeDstBase S sentinel baseAddr + (lCsrStart S sentinel u.val + k) <
        baseAddr + idx.span ∧
      SCDAWGIndex.lEdgeLenBase S sentinel baseAddr + (lCsrStart S sentinel u.val + k) <
        baseAddr + idx.span ∧
      SCDAWGIndex.lEdgeOccBase S sentinel baseAddr + (lCsrStart S sentinel u.val + k) <
        baseAddr + idx.span ∧
      baseAddr ≤ SCDAWGIndex.lEdgeDstBase S sentinel baseAddr + (lCsrStart S sentinel u.val + k) ∧
      baseAddr ≤ SCDAWGIndex.lEdgeLenBase S sentinel baseAddr + (lCsrStart S sentinel u.val + k) ∧
      baseAddr ≤ SCDAWGIndex.lEdgeOccBase S sentinel baseAddr +
        (lCsrStart S sentinel u.val + k) := by
    obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, hsp⟩ :=
      idx.layout_eqs baseAddr
    omega
  have hf_cur1 : Fits w (lCsrStart S sentinel u.val + k + 1) := hidx_arena.of_le hcur1_le
  have hf_b9 : Fits w (baseAddr + 9) := hidx_arena.of_le (by omega)
  have hf_b10 : Fits w (baseAddr + 10) := hidx_arena.of_le (by omega)
  have hf_b11 : Fits w (baseAddr + 11) := hidx_arena.of_le (by omega)
  have hne_b9 : baseAddr + 9 ≠ lStkBase + 4 * rest.length + 2 := by omega
  have hne_b10 : baseAddr + 10 ≠ lStkBase + 4 * rest.length + 2 := by omega
  have hne_b11 : baseAddr + 11 ≠ lStkBase + 4 * rest.length + 2 := by omega
  have hne_dst : SCDAWGIndex.lEdgeDstBase S sentinel baseAddr +
      (lCsrStart S sentinel u.val + k) ≠ lStkBase + 4 * rest.length + 2 := by omega
  have hne_len : SCDAWGIndex.lEdgeLenBase S sentinel baseAddr +
      (lCsrStart S sentinel u.val + k) ≠ lStkBase + 4 * rest.length + 2 := by omega
  have hne_occ : SCDAWGIndex.lEdgeOccBase S sentinel baseAddr +
      (lCsrStart S sentinel u.val + k) ≠ lStkBase + 4 * rest.length + 2 := by omega
  have hf_edst : Fits w (SCDAWGIndex.lEdgeDstBase S sentinel baseAddr +
      (lCsrStart S sentinel u.val + k)) := hidx_arena.of_le (by omega)
  have hf_elen : Fits w (SCDAWGIndex.lEdgeLenBase S sentinel baseAddr +
      (lCsrStart S sentinel u.val + k)) := hidx_arena.of_le (by omega)
  have hf_eocc : Fits w (SCDAWGIndex.lEdgeOccBase S sentinel baseAddr +
      (lCsrStart S sentinel u.val + k)) := hidx_arena.of_le (by omega)
  have hb9 := hrep.hdr9
  have hb10 := hrep.hdr10
  have hb11 := hrep.hdr11
  have hedst : s₁.mem (SCDAWGIndex.lEdgeDstBase S sentinel baseAddr +
      (lCsrStart S sentinel u.val + k)) = e.dst.val := by
    have := hrep.lEdgeDst_rep (lCsrStart S sentinel u.val + k) he_csr_lt
    simpa only [he_csr_get] using this
  have helen : s₁.mem (SCDAWGIndex.lEdgeLenBase S sentinel baseAddr +
      (lCsrStart S sentinel u.val + k)) = e.label.length := by
    have := hrep.lEdgeLen_rep (lCsrStart S sentinel u.val + k) he_csr_lt
    simpa only [he_csr_get] using this
  have heocc : s₁.mem (SCDAWGIndex.lEdgeOccBase S sentinel baseAddr +
      (lCsrStart S sentinel u.val + k)) = e.occPos := by
    have := hrep.lEdgeOcc_rep (lCsrStart S sentinel u.val + k) he_csr_lt
    simpa only [he_csr_get] using this
  refine WP.exists_execWithin ?_
  unfold advLeftFrame
  wram_exec [h1sp, h1o, hsub, hf_r, hf_2r, hf_4r, h4r, h1sb, hf_p0, hf_p1, hf_p2,
    hwr_addr, h1cur, hf_cur1, hf9, h1b, hf_b9, Function.update_of_ne hne_b9, hb9,
    hf_edst, Function.update_of_ne hne_dst, hedst, hf10, hf_b10,
    Function.update_of_ne hne_b10, hb10, hf_elen, Function.update_of_ne hne_len, helen,
    hf11, hf_b11, Function.update_of_ne hne_b11, hb11, hf_eocc,
    Function.update_of_ne hne_occ, heocc]
  refine ⟨by simp [Data.write, Data.set, Nat.add_assoc],
    by wram_simp [Function.update_of_ne hne_b9, hb9, Function.update_of_ne hne_dst, hedst],
    by wram_simp [Function.update_of_ne hne_b10, hb10, Function.update_of_ne hne_len, helen],
    by wram_simp [Function.update_of_ne hne_b11, hb11, Function.update_of_ne hne_occ, heocc],
    fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Data.write, Function.update_of_ne hr.1,
    Function.update_of_ne hr.2.1, Function.update_of_ne hr.2.2.1,
    Function.update_of_ne hr.2.2.2.1, Function.update_of_ne hr.2.2.2.2]

private theorem emitLeftLeaf_spec {w : ℕ}
    {outPtr outLen occVal hpVal : ℕ}
    (hf_sum : Fits w (occVal + hpVal))
    (hf_op : Fits w (outPtr + outLen))
    (hf_ol1 : Fits w (outLen + 1))
    {s₂ : Data 960}
    (h2occ : s₂.regs lrEOcc = occVal) (h2hp : s₂.regs lrHp = hpVal)
    (h2op : s₂.regs ListReg.outPtr = outPtr) (h2ol : s₂.regs ListReg.outLen = outLen)
    (h2o : s₂.regs lrOne = 1) :
    ∃ s₃, ExecWithin (B := .standard) w emitLeftLeaf s₂ s₃ 4 ∧
      s₃.mem = Function.update s₂.mem (outPtr + outLen) (occVal + hpVal) ∧
      s₃.regs ListReg.outLen = outLen + 1 ∧
      (∀ r : Fin 960, r ∉ ([lrTmp, lrTmp2, ListReg.outLen] : List (Fin 960)) →
        s₃.regs r = s₂.regs r) := by
  refine WP.exists_execWithin ?_
  unfold emitLeftLeaf
  wram_exec [h2occ, h2hp, hf_sum, h2op, h2ol, hf_op, h2o, hf_ol1]
  refine ⟨by simp [Data.write, Data.set], by wram_simp, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Data.set_regs, Data.write, Function.update_of_ne hr.1,
    Function.update_of_ne hr.2.1, Function.update_of_ne hr.2.2]

private theorem stepLeftChild_spec {w : ℕ}
    {dstVal hpVal elenVal : ℕ} (hf_hnext : Fits w (hpVal + elenVal))
    {s₂ : Data 960}
    (h2dst : s₂.regs lrDst = dstVal) (h2hp : s₂.regs lrHp = hpVal)
    (h2len : s₂.regs lrELen = elenVal) :
    ∃ s₃, ExecWithin (B := .standard) w stepLeftChild s₂ s₃ 2 ∧
      s₃.mem = s₂.mem ∧ s₃.regs lrV = dstVal ∧ s₃.regs lrHp = hpVal + elenVal ∧
      (∀ r : Fin 960, r ≠ lrV → r ≠ lrHp → s₃.regs r = s₂.regs r) := by
  refine WP.exists_execWithin ?_
  unfold stepLeftChild
  wram_exec [h2dst, h2hp, h2len, hf_hnext]
  exact ⟨rfl, by wram_simp, by wram_simp, fun r h1 h2 => by
    simp [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2]⟩

private theorem popLeftFrame_spec {w : ℕ}
    {rlen : ℕ} (hf_r : Fits w rlen)
    {s₁ : Data 960}
    (h1sp : s₁.regs lrLSp = rlen + 1) (h1o : s₁.regs lrOne = 1) :
    ∃ s₂, ExecWithin (B := .standard) w popLeftFrame s₁ s₂ 1 ∧
      s₂.mem = s₁.mem ∧ s₂.regs lrLSp = rlen ∧
      (∀ r : Fin 960, r ≠ lrLSp → s₂.regs r = s₁.regs r) := by
  refine WP.exists_execWithin ?_
  unfold popLeftFrame
  have hsub : (rlen + 1) - 1 = rlen := by omega
  wram_exec [h1sp, h1o, hsub, hf_r]
  exact ⟨rfl, by wram_simp [hsub], fun r hr => by
    simp [Data.set_regs, Function.update_of_ne hr]⟩

/-- **Main left-context DFS specification**: `leftDfsCode` executes in
`≤ 64 * leftWork S sentinel lam (lam + 1) v h' + 30` instructions, appends
`leftOut S sentinel lam (lam + 1) v h'` to `[outPtr, outPtr + outLen)`, modifies ONLY memory in
`[lStkBase, lStkBase + 4 * lam + 8)` and `[outPtr + outBuf.length, outPtr + outBuf.length +
out.length)`, and preserves all caller and right-DFS registers. -/
theorem leftDfsCode_spec {w : ℕ} (hw : 4 ≤ w)
    {S P W : List ℕ} {sentinel lam : ℕ} {hno : sentinel ∉ S} {hpos : 0 < S.length}
    (idx : SCDAWGIndex w S sentinel hno hpos)
    {baseAddr lStkBase outPtr outMax : ℕ}
    (hSlen : Fits w (P.length + lam + S.length + 2))
    (hidx_arena : Fits w (baseAddr + idx.span))
    (hlstk_arena : Fits w (lStkBase + 4 * lam + 8))
    (hout_arena : Fits w (outPtr + outMax))
    (hdisj_il : baseAddr + idx.span ≤ lStkBase ∨ lStkBase + 4 * lam + 8 ≤ baseAddr)
    (hdisj_io : baseAddr + idx.span ≤ outPtr ∨ outPtr + outMax ≤ baseAddr)
    (hdisj_lo : lStkBase + 4 * lam + 8 ≤ outPtr ∨ outPtr + outMax ≤ lStkBase)
    {v : Fin (numNodes S sentinel)} {h' : ℕ} (hL : LeftInv S sentinel P v h' W)
    {outBuf : List ℕ}
    (hout_cap : outBuf.length + (leftOut S sentinel lam (lam + 1) v h').length ≤ outMax)
    {x : Data 960}
    (hxb : x.regs ListReg.base = baseAddr)
    (hxlam : x.regs ListReg.lam = lam)
    (hxop : x.regs ListReg.outPtr = outPtr)
    (hxol : x.regs ListReg.outLen = outBuf.length)
    (hxz : x.regs lrZero = 0) (hxo : x.regs lrOne = 1)
    (hxsink : x.regs lrSink = (sinkNode S sentinel).val)
    (hxsb : x.regs lrLStkBase = lStkBase)
    (hxv : x.regs lrV = v.val) (hxhp : x.regs lrHp = h')
    (hrep : idx.Rep baseAddr x.mem)
    (hob : OutBufRep outPtr outBuf x.mem) :
    let out := leftOut S sentinel lam (lam + 1) v h'
    ∃ y, ExecWithin w leftDfsCode x y (64 * leftWork S sentinel lam (lam + 1) v h' + 30) ∧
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
  have hSlen1 : Fits w (S.length + 1) := hSlen.of_le (by omega)
  by_cases hlt : h' < lam
  · have hc0 : (Cond.lt lrHp ListReg.lam).Holds x := by simp [Cond.holds_lt, hxhp, hxlam, hlt]
    let x₀ := x.set lrLSp 0
    have hex0 : ExecWithin (B := .standard) w (ram[ lrLSp ← #0 ]) x x₀ 1 := by
      simpa [x₀, Data.set] using
        ExecWithin.const (B := .standard) (w := w) (d := lrLSp) (x := x) (fits_zero w)
    have hx0_ne : ∀ r : Fin 960, r ≠ lrLSp → x₀.regs r = x.regs r := fun r hr => by
      simp [x₀, Data.set_regs, Function.update_of_ne hr]
    obtain ⟨x₁, hex1, hx1out, hx1rep, hx1stk, hx1sp, hx1pres⟩ :=
      pushLeftFrame_spec hw idx hidx_arena hlstk_arena hdisj_il (stk := []) (by simp)
        ((hx0_ne _ (by decide)).trans hxb) ((hx0_ne _ (by decide)).trans hxo)
        ((hx0_ne _ (by decide)).trans hxsb) (by simp [x₀, Data.set_regs])
        ((hx0_ne _ (by decide)).trans hxv) ((hx0_ne _ (by decide)).trans hxhp)
        hrep (fun i hi => by simp at hi)
    -- Main loop induction on total remaining potential `pot`
    have hloop : ∀ pot (stk : List (Fin (numNodes S sentinel) × ℕ × ℕ)) (buf : List ℕ)
        (s : Data 960),
        pot = (stk.map (leftFramePot S sentinel lam)).sum →
        StackOrdered 0 lam stk →
        leftStackValid S sentinel P W stk →
        buf.length + (stk.flatMap (leftFrameOut S sentinel lam)).length ≤ outMax →
        s.regs ListReg.base = baseAddr → s.regs ListReg.lam = lam →
        s.regs ListReg.outPtr = outPtr → s.regs ListReg.outLen = buf.length →
        s.regs lrZero = 0 → s.regs lrOne = 1 →
        s.regs lrSink = (sinkNode S sentinel).val → s.regs lrLStkBase = lStkBase →
        s.regs lrLSp = stk.length →
        idx.Rep baseAddr s.mem → OutBufRep outPtr buf s.mem →
        DfsStackRep (lCsrStart S sentinel) lStkBase stk s.mem →
        let rem := stk.flatMap (leftFrameOut S sentinel lam)
        ∃ t, ExecWithin w (.loop (.lt lrZero lrLSp)
            (.seq peekLeftFrame <|
             .branch (.lt lrCurIdx lrEndIdx)
               (.seq advLeftFrame <|
                .branch (.eq lrDst lrSink) emitLeftLeaf
                  (.seq stepLeftChild <|
                   .branch (.lt lrHp ListReg.lam) pushLeftFrame emitNodeOccPlusHp))
               popLeftFrame)) s t (64 * pot + 2) ∧
          (∀ a, (a < lStkBase ∨ lStkBase + 4 * lam + 8 ≤ a) →
            (a < outPtr + buf.length ∨ outPtr + buf.length + rem.length ≤ a) →
            t.mem a = s.mem a) ∧
          idx.Rep baseAddr t.mem ∧
          OutBufRep outPtr (buf ++ rem) t.mem ∧
          t.regs ListReg.outLen = buf.length + rem.length ∧
          (∀ r : Fin 960,
            r ∉ ([ListReg.outLen, lrLSp, lrV, lrHp, lrCurIdx, lrEndIdx,
                  lrDst, lrELen, lrEOcc, lrTmp, lrTmp2, lrTmp3] : List (Fin 960)) →
            t.regs r = s.regs r) := by
      intro pot
      induction pot with
      | zero =>
        intro stk buf s hpot _ _ _ _ _ _ hsol hsz _ _ _ hssp hsrep hsob _
        have hstk_nil : stk = [] := by
          cases stk with
          | nil => rfl
          | cons f rest =>
            simp only [List.map_cons, List.sum_cons, leftFramePot] at hpot; omega
        subst hstk_nil
        have hc : ¬ (Cond.lt lrZero lrLSp).Holds s := by simp [Cond.holds_lt, hsz, hssp]
        exact ⟨s, (ExecWithin.loop_exit hc).mono (by omega), fun _ _ _ => rfl, hsrep,
          by simpa using hsob, by simpa using hsol, fun _ _ => rfl⟩
      | succ p ih =>
        intro stk buf s hpot hord hval hcap hsb hslam hsop hsol hsz hso hssink hssb hssp
          hsrep hsob hsstk
        cases stk with
        | nil => simp at hpot
        | cons f rest =>
          obtain ⟨u, hu, k⟩ := f
          have hord_f : hu < lam := hord.2.1
          have hstk_len : (rest.length + 1) ≤ lam := by
            have := hord.length_le; simp only [List.length_cons] at this; omega
          have ⟨hLu, hk_le⟩ := hval (u, hu, k) (by simp)
          dsimp only at hLu hk_le hord
          have hrest_val : leftStackValid S sentinel P W rest :=
            fun g hg => hval g (List.mem_cons_of_mem _ hg)
          have htop := dfsStackRep_top hsstk
          have hrest_stk := dfsStackRep_pop hsstk
          have hc_loop : (Cond.lt lrZero lrLSp).Holds s := by
            simp only [Cond.holds_lt, hsz, hssp, List.length_cons]; omega
          -- Peek top frame
          have hf_r : Fits w rest.length := hlstk_arena.of_le (by omega)
          obtain ⟨s₁, hex_pk, hs1m, hs1v, hs1hp, hs1cur, hs1end, hs1pres⟩ :=
            peekLeftFrame_spec hlstk_arena hstk_len hso hssb (by simpa using hssp) htop
          have hcsr_succ := lCsrStart_succ S sentinel u
          by_cases hklt : k < (leftEdgesFrom S sentinel u).length
          · have hc_cur : (Cond.lt lrCurIdx lrEndIdx).Holds s₁ := by
              simp only [Cond.holds_lt, hs1cur, hs1end, hcsr_succ]; omega
            set e := (leftEdgesFrom S sentinel u)[k]'hklt
            obtain ⟨_, c, hc, he_mk⟩ := mem_leftEdgesFrom_iff.mp (List.getElem_mem hklt)
            have hstep_e := leftEdge_step hno hLu hc
            have he_lpos : 0 < e.label.length := by
              change 0 < ((leftEdgesFrom S sentinel u)[k]'hklt).label.length
              rw [he_mk]; exact mkLeftEdge_label_pos hno u c
            obtain ⟨s₂, hex_adv, hs2m, hs2dst, hs2len, hs2occ, hs2pres⟩ :=
              advLeftFrame_spec hw idx hidx_arena hlstk_arena hdisj_il hklt hstk_len
                ((hs1pres _ (by decide)).trans hsb) ((hs1pres _ (by decide)).trans hso)
                ((hs1pres _ (by decide)).trans hssb)
                (by simpa using (hs1pres _ (by decide)).trans hssp) hs1cur
                (by rw [hs1m]; exact hsrep)
            rw [hs1m] at hs2m
            have hrep2 : idx.Rep baseAddr s₂.mem := hsrep.congr fun a ha1 ha2 => by
              rw [hs2m, Function.update_of_ne (by omega)]
            have hob2 : OutBufRep outPtr buf s₂.mem := outBufRep_congr hsob fun a ha1 ha2 => by
              rw [hs2m, Function.update_of_ne (by omega)]
            have hstk2 : DfsStackRep (lCsrStart S sentinel) lStkBase ((u, hu, k + 1) :: rest)
                s₂.mem :=
              dfsStackRep_push hrest_stk
                (fun a ha1 ha2 => by rw [hs2m, Function.update_of_ne (by omega)])
                (by rw [hs2m, Function.update_of_ne (by omega)]; exact htop.1)
                (by rw [hs2m, Function.update_of_ne (by omega)]; exact htop.2.1)
                (by rw [hs2m, Function.update_self])
                (by rw [hs2m, Function.update_of_ne (by omega)]; exact htop.2.2.2)
            have hdrop_cons : (leftEdgesFrom S sentinel u).drop k =
                e :: (leftEdgesFrom S sentinel u).drop (k + 1) :=
              (List.cons_getElem_drop_succ (h := hklt)).symm
            have hget2 : ∀ r : Fin 960,
                r ∉ ([lrTmp, lrTmp2, lrV, lrHp, lrCurIdx, lrEndIdx,
                      lrDst, lrELen, lrEOcc] : List (Fin 960)) →
                s₂.regs r = s.regs r := fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
              exact (hs2pres r (by simp [hr.1, hr.2.1, hr.2.2.2.2.2.2])).trans
                (hs1pres r (by simp [hr.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1]))
            have hs2sink : s₂.regs lrSink = (sinkNode S sentinel).val :=
              (hget2 lrSink (by decide)).trans hssink
            have hs2hp : s₂.regs lrHp = hu := (hs2pres lrHp (by decide)).trans hs1hp
            have hval_adv : leftStackValid S sentinel P W ((u, hu, k + 1) :: rest) := by
              intro g hg
              rcases List.mem_cons.mp hg with rfl | hmem
              · exact ⟨hLu, by dsimp only; omega⟩
              · exact hrest_val g hmem
            -- Branch on e.dst = sink
            by_cases hdsink : e.dst = sinkNode S sentinel
            · have hc_s : (Cond.eq lrDst lrSink).Holds s₂ := by
                rw [Cond.holds_eq, hs2dst, hs2sink]; exact congrArg Fin.val hdsink
              have he_occ_mem : e.occPos ∈ occursPos S (nodeLabel S sentinel u) := by
                change ((leftEdgesFrom S sentinel u)[k]'hklt).occPos ∈ _
                rw [he_mk]; exact (hstep_e.1 (by rw [← he_mk]; exact hdsink)).1
              have hval_le : e.occPos + hu ≤ S.length := by
                have := (hLu.occursAt he_occ_mem).1.1; omega
              have hrem_eq : ((u, hu, k) :: rest).flatMap (leftFrameOut S sentinel lam) =
                  (e.occPos + hu) ::
                    ((u, hu, k + 1) :: rest).flatMap (leftFrameOut S sentinel lam) := by
                simp only [List.flatMap_cons, leftFrameOut, hdrop_cons, hdsink, ↓reduceIte,
                  List.cons_append, List.nil_append]
              have hpot_eq : p =
                (((u, hu, k + 1) :: rest).map (leftFramePot S sentinel lam)).sum := by
                simp only [List.map_cons, List.sum_cons, leftFramePot, hdrop_cons, hdsink,
                  ↓reduceIte] at hpot ⊢; omega
              have hf_sum : Fits w (e.occPos + hu) := hSlen.of_le (by omega)
              have hf_op : Fits w (outPtr + buf.length) := hout_arena.of_le (by
                rw [hrem_eq] at hcap; simp only [List.length_cons] at hcap; omega)
              have hf_ol1 : Fits w (buf.length + 1) := hout_arena.of_le (by
                rw [hrem_eq] at hcap; simp only [List.length_cons] at hcap; omega)
              obtain ⟨s₃, hex_em, hs3m, hs3ol, hs3pres⟩ :=
                emitLeftLeaf_spec hf_sum hf_op hf_ol1 hs2occ hs2hp
                  ((hget2 ListReg.outPtr (by decide)).trans hsop)
                  ((hget2 ListReg.outLen (by decide)).trans hsol)
                  ((hget2 lrOne (by decide)).trans hso)
              have hrep3 : idx.Rep baseAddr s₃.mem := hrep2.congr fun a ha1 ha2 => by
                rw [hs3m, Function.update_of_ne (by
                  rw [hrem_eq] at hcap; simp only [List.length_cons] at hcap; omega)]
              have hob3 : OutBufRep outPtr (buf ++ [e.occPos + hu]) s₃.mem := by
                rw [hs3m]; exact outBufRep_append_singleton hob2
              have hstk3 : DfsStackRep (lCsrStart S sentinel) lStkBase ((u, hu, k + 1) :: rest)
                  s₃.mem := dfsStackRep_congr hstk2 fun a ha1 ha2 => by
                rw [hs3m, Function.update_of_ne (by
                  rw [hrem_eq] at hcap; simp only [List.length_cons] at hcap ha2
                  omega)]
              obtain ⟨t, hext, htout, htrep, htob, htol, htpres⟩ :=
                ih ((u, hu, k + 1) :: rest) (buf ++ [e.occPos + hu]) s₃ hpot_eq hord hval_adv
                  (by rw [hrem_eq] at hcap; simp only [List.length_append, List.length_cons,
                    List.length_nil] at hcap ⊢; omega)
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsb))
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hslam))
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsop))
                  (by simpa using hs3ol)
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hsz))
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hso))
                  ((hs3pres _ (by decide)).trans hs2sink)
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hssb))
                  ((hs3pres _ (by decide)).trans ((hget2 _ (by decide)).trans hssp))
                  hrep3 hob3 hstk3
              refine ⟨t, (ExecWithin.loop_iter hc_loop
                  (hex_pk.seq (ExecWithin.branch_pos hc_cur
                    (hex_adv.seq (ExecWithin.branch_pos hc_s hex_em)))) hext).mono (by omega),
                fun a ha1 ha2 => ?_, htrep,
                by rw [hrem_eq]; simpa [List.append_assoc] using htob,
                by rw [hrem_eq]; simp only [List.length_append, List.length_cons,
                  List.length_nil] at htol ⊢; omega,
                fun r hr => ?_⟩
              · rw [htout a ha1 (by rw [hrem_eq] at ha2; simp only [List.length_append,
                  List.length_cons, List.length_nil] at ha2 ⊢; omega)]
                rw [hs3m, Function.update_of_ne (by rw [hrem_eq] at ha2; simp at ha2; omega)]
                rw [hs2m, Function.update_of_ne (by omega)]
              · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                exact (htpres r (by simp [hr])).trans ((hs3pres r (by
                  simp [hr.1, hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.1])).trans
                  (hget2 r (by simp [hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
                    hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1,
                    hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.1])))
            · have hc_s : ¬ (Cond.eq lrDst lrSink).Holds s₂ := by
                simp only [Cond.holds_eq, hs2dst, hs2sink]
                intro heq; exact hdsink (Fin.ext heq)
              have hL_dst : LeftInv S sentinel P e.dst (hu + e.label.length) W := by
                change LeftInv S sentinel P ((leftEdgesFrom S sentinel u)[k]'hklt).dst
                  (hu + ((leftEdgesFrom S sentinel u)[k]'hklt).label.length) W
                rw [he_mk]; exact (hstep_e.2 (by rw [← he_mk]; exact hdsink)).1
              have he_len_le : e.label.length ≤ S.length + 1 := by
                have hocc := (mem_occursPos.mp (nodeOcc_mem_occursPos hL_dst.1)).1
                have := hL_dst.2.2.1; omega
              have hf_hnext : Fits w (hu + e.label.length) := hSlen.of_le (by omega)
              obtain ⟨s₃, hex_sv, hs3m, hs3v, hs3hp, hs3pres⟩ :=
                stepLeftChild_spec hf_hnext hs2dst hs2hp hs2len
              have hs3lam : s₃.regs ListReg.lam = lam :=
                (hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hslam)
              by_cases hnext_lt : hu + e.label.length < lam
              · have hc_nh : (Cond.lt lrHp ListReg.lam).Holds s₃ := by
                  simp [Cond.holds_lt, hs3hp, hs3lam, hnext_lt]
                have hord_next : StackOrdered 0 lam
                    ((e.dst, hu + e.label.length, 0) :: (u, hu, k + 1) :: rest) :=
                  ⟨Nat.zero_le _, hnext_lt, ⟨hord.1, by dsimp only; omega, hord.2.2⟩⟩
                have hval_next : leftStackValid S sentinel P W
                    ((e.dst, hu + e.label.length, 0) :: (u, hu, k + 1) :: rest) := by
                  intro g hg
                  rcases List.mem_cons.mp hg with rfl | hmem
                  · exact ⟨hL_dst, Nat.zero_le _⟩
                  · exact hval_adv g hmem
                have hchild_irrel := leftOut_work_fuel_irrel (lam := lam) hno (lam + 1) lam
                  e.dst (hu + e.label.length) (by omega) (by omega)
                have hrem_eq : ((u, hu, k) :: rest).flatMap (leftFrameOut S sentinel lam) =
                    ((e.dst, hu + e.label.length, 0) :: (u, hu, k + 1) :: rest).flatMap
                      (leftFrameOut S sentinel lam) := by
                  simp only [List.flatMap_cons, leftFrameOut, hdrop_cons, ite_eq_right hdsink,
                    List.drop_zero, List.append_assoc]
                  congr 1
                  rw [leftOut_succ_of_lt _ _ _ _ _ hnext_lt]
                  refine List.flatMap_congr fun e' he' => ?_
                  obtain ⟨_, c', _, rfl⟩ := mem_leftEdgesFrom_iff.mp he'
                  have hlp' := mkLeftEdge_label_pos hno e.dst c'
                  by_cases hs' : (mkLeftEdge S sentinel e.dst c').dst = sinkNode S sentinel
                  · simp [hs']
                  · simp only [ite_eq_right hs']
                    exact (leftOut_work_fuel_irrel (lam := lam) hno lam (lam + 1)
                      (mkLeftEdge S sentinel e.dst c').dst
                      (hu + e.label.length + (mkLeftEdge S sentinel e.dst c').label.length)
                      (by omega) (by omega)).1
                have hpot_eq : p = (((e.dst, hu + e.label.length, 0) :: (u, hu, k + 1) :: rest).map
                    (leftFramePot S sentinel lam)).sum := by
                  simp only [List.map_cons, List.sum_cons, leftFramePot, hdrop_cons,
                    ite_eq_right hdsink, List.drop_zero] at hpot ⊢
                  have hlw : leftWork S sentinel lam (lam + 1) e.dst (hu + e.label.length) =
                      1 + ((leftEdgesFrom S sentinel e.dst).map fun e' =>
                        1 + if e'.dst = sinkNode S sentinel then 0
                            else leftWork S sentinel lam (lam + 1) e'.dst
                              (hu + e.label.length + e'.label.length)).sum := by
                    rw [leftWork_succ_of_lt _ _ _ _ _ hnext_lt]
                    congr 1; apply congrArg List.sum; refine List.map_congr_left fun e' he' => ?_
                    obtain ⟨_, c', _, rfl⟩ := mem_leftEdgesFrom_iff.mp he'
                    have hlp' := mkLeftEdge_label_pos hno e.dst c'
                    by_cases hs' : (mkLeftEdge S sentinel e.dst c').dst = sinkNode S sentinel
                    · simp [hs']
                    · simp only [ite_eq_right hs']; congr 1
                      exact (leftOut_work_fuel_irrel (lam := lam) hno lam (lam + 1)
                        (mkLeftEdge S sentinel e.dst c').dst
                        (hu + e.label.length + (mkLeftEdge S sentinel e.dst c').label.length)
                        (by omega) (by omega)).2
                  rw [hlw] at hpot; omega
                obtain ⟨s₄, hex_ps, hs4out, hs4rep, hs4stk, hs4sp, hs4pres⟩ :=
                  pushLeftFrame_spec hw idx hidx_arena hlstk_arena hdisj_il
                    (stk := (u, hu, k + 1) :: rest) (by simpa using hstk_len)
                    ((hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hsb))
                    ((hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hso))
                    ((hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hssb))
                    ((hs3pres _ (by decide) (by decide)).trans
                      (by simpa using (hget2 _ (by decide)).trans hssp))
                    hs3v hs3hp (by rw [hs3m]; exact hrep2) (by rw [hs3m]; exact hstk2)
                have hob4 : OutBufRep outPtr buf s₄.mem :=
                  outBufRep_congr (by rw [hs3m]; exact hob2) fun a ha1 ha2 =>
                    hs4out a (by
                      simp only [List.length_cons]
                      rcases hdisj_lo with h | h
                      · right; omega
                      · left; omega)
                obtain ⟨t, hext, htout, htrep, htob, htol, htpres⟩ :=
                  ih ((e.dst, hu + e.label.length, 0) :: (u, hu, k + 1) :: rest) buf s₄
                    hpot_eq hord_next hval_next (by rw [← hrem_eq]; exact hcap)
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hsb)))
                    ((hs4pres _ (by decide)).trans hs3lam)
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide)
                        (by decide)).trans ((hget2 _ (by decide)).trans hsop)))
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide)
                        (by decide)).trans ((hget2 _ (by decide)).trans hsol)))
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hsz)))
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hso)))
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide) (by decide)).trans hs2sink))
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide)
                        (by decide)).trans ((hget2 _ (by decide)).trans hssb)))
                    (by simpa using hs4sp) hs4rep hob4 hs4stk
                refine ⟨t, (ExecWithin.loop_iter hc_loop
                    (hex_pk.seq (ExecWithin.branch_pos hc_cur
                      (hex_adv.seq (ExecWithin.branch_neg hc_s
                        (hex_sv.seq (ExecWithin.branch_pos hc_nh hex_ps)))))) hext).mono
                    (by omega),
                  fun a ha1 ha2 => ?_, htrep, by rw [hrem_eq]; exact htob,
                  by rw [hrem_eq]; exact htol, fun r hr => ?_⟩
                · rw [htout a ha1 (by rw [← hrem_eq]; exact ha2)]
                  rw [hs4out a (by
                    simp only [List.length_cons]
                    rcases ha1 with h | h <;> [left; right] <;> omega)]
                  rw [hs3m, hs2m, Function.update_of_ne (by omega)]
                · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                  exact (htpres r (by simp [hr])).trans
                    ((hs4pres r (by simp [hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
                      hr.2.2.2.2.2.2.2.2.2.1])).trans
                      ((hs3pres r hr.2.2.1 hr.2.2.2.1).trans
                        (hget2 r (by simp [hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
                          hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1,
                          hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.1]))))
              · have hc_nh : ¬ (Cond.lt lrHp ListReg.lam).Holds s₃ := by
                  simp [Cond.holds_lt, hs3hp, hs3lam, hnext_lt]
                have hnext_ge : lam ≤ hu + e.label.length := by omega
                have hrem_eq : ((u, hu, k) :: rest).flatMap (leftFrameOut S sentinel lam) =
                    (nodeOcc S sentinel e.dst + (hu + e.label.length)) ::
                      ((u, hu, k + 1) :: rest).flatMap (leftFrameOut S sentinel lam) := by
                  simp only [List.flatMap_cons, leftFrameOut, hdrop_cons, ite_eq_right hdsink,
                    leftOut_of_ge _ _ _ _ _ hnext_ge, List.cons_append, List.nil_append]
                have hpot_eq : p =
                  (((u, hu, k + 1) :: rest).map (leftFramePot S sentinel lam)).sum := by
                  simp only [List.map_cons, List.sum_cons, leftFramePot, hdrop_cons,
                    ite_eq_right hdsink, leftWork_of_ge _ _ _ _ _ hnext_ge] at hpot ⊢; omega
                obtain ⟨s₄, hex_em, hs4m, hs4rep, hs4ob, hs4ol, hs4pres⟩ :=
                  emitNodeOccPlusHp_spec hw idx hSlen1 hidx_arena hout_arena hdisj_io hL_dst
                    (by rw [hrem_eq] at hcap; simp only [List.length_cons] at hcap; omega)
                    ((hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hsb))
                    ((hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hsop))
                    ((hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hsol))
                    ((hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hso))
                    hs3v hs3hp (by rw [hs3m]; exact hrep2) (by rw [hs3m]; exact hob2)
                have hstk4 : DfsStackRep (lCsrStart S sentinel) lStkBase ((u, hu, k + 1) :: rest)
                    s₄.mem :=
                  dfsStackRep_congr (mem₁ := s₃.mem) (by rw [hs3m]; exact hstk2) fun a ha1 ha2 => by
                    rw [hs4m, Function.update_of_ne (by
                      rw [hrem_eq] at hcap; simp only [List.length_cons] at hcap ha2; omega)]
                obtain ⟨t, hext, htout, htrep, htob, htol, htpres⟩ :=
                  ih ((u, hu, k + 1) :: rest)
                    (buf ++ [nodeOcc S sentinel e.dst + (hu + e.label.length)]) s₄ hpot_eq hord
                    hval_adv
                    (by rw [hrem_eq] at hcap; simp only [List.length_append, List.length_cons,
                      List.length_nil] at hcap ⊢; omega)
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hsb)))
                    ((hs4pres _ (by decide)).trans hs3lam)
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide)
                        (by decide)).trans ((hget2 _ (by decide)).trans hsop)))
                    (by simpa using hs4ol)
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hsz)))
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide) (by decide)).trans ((hget2 _ (by decide)).trans hso)))
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide) (by decide)).trans hs2sink))
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide)
                        (by decide)).trans ((hget2 _ (by decide)).trans hssb)))
                    ((hs4pres _ (by decide)).trans
                      ((hs3pres _ (by decide)
                        (by decide)).trans ((hget2 _ (by decide)).trans hssp)))
                    hs4rep hs4ob hstk4
                refine ⟨t, (ExecWithin.loop_iter hc_loop
                    (hex_pk.seq (ExecWithin.branch_pos hc_cur
                      (hex_adv.seq (ExecWithin.branch_neg hc_s
                        (hex_sv.seq (ExecWithin.branch_neg hc_nh hex_em)))))) hext).mono
                    (by omega),
                  fun a ha1 ha2 => ?_, htrep,
                  by rw [hrem_eq]; simpa [List.append_assoc] using htob,
                  by rw [hrem_eq]; simp only [List.length_append, List.length_cons,
                    List.length_nil] at htol ⊢; omega,
                  fun r hr => ?_⟩
                · rw [htout a ha1 (by rw [hrem_eq] at ha2; simp only [List.length_append,
                    List.length_cons, List.length_nil] at ha2 ⊢; omega)]
                  rw [hs4m, Function.update_of_ne (by rw [hrem_eq] at ha2; simp at ha2; omega)]
                  rw [hs3m, hs2m, Function.update_of_ne (by omega)]
                · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                  exact (htpres r (by simp [hr])).trans
                    ((hs4pres r (by simp [hr.1, hr.2.2.2.2.2.2.2.2.2.1,
                      hr.2.2.2.2.2.2.2.2.2.2.1])).trans
                      ((hs3pres r hr.2.2.1 hr.2.2.2.1).trans
                        (hget2 r (by simp [hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
                          hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1,
                          hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.1]))))
          · -- k = (leftEdgesFrom u).length: pop frame
            have hk_eq : k = (leftEdgesFrom S sentinel u).length := by omega
            have hc_cur : ¬ (Cond.lt lrCurIdx lrEndIdx).Holds s₁ := by
              simp only [Cond.holds_lt, hs1cur, hs1end, hcsr_succ, hk_eq]; omega
            have hdrop_nil : (leftEdgesFrom S sentinel u).drop k = [] :=
              List.drop_eq_nil_of_le (by omega)
            have hrem_eq : ((u, hu, k) :: rest).flatMap (leftFrameOut S sentinel lam) =
                rest.flatMap (leftFrameOut S sentinel lam) := by
              simp [leftFrameOut, hdrop_nil]
            have hpot_eq : p = (rest.map (leftFramePot S sentinel lam)).sum := by
              simp only [List.map_cons, List.sum_cons, leftFramePot, hdrop_nil,
                List.map_nil, List.sum_nil] at hpot; omega
            obtain ⟨s₂, hex_pop, hs2m, hs2sp, hs2pres⟩ :=
              popLeftFrame_spec hf_r
                (by simpa using (hs1pres lrLSp (by decide)).trans hssp)
                ((hs1pres lrOne (by decide)).trans hso)
            have hs2m' : s₂.mem = s.mem := hs2m.trans hs1m
            obtain ⟨t, hext, htout, htrep, htob, htol, htpres⟩ :=
              ih rest buf s₂ hpot_eq (hord.2.2.mono (by dsimp only; omega)) hrest_val
                (by rw [← hrem_eq]; exact hcap)
                ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hsb))
                ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hslam))
                ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hsop))
                ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hsol))
                ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hsz))
                ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hso))
                ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hssink))
                ((hs2pres _ (by decide)).trans ((hs1pres _ (by decide)).trans hssb))
                hs2sp (by rw [hs2m']; exact hsrep) (by rw [hs2m']; exact hsob)
                (by rw [hs2m']; exact hrest_stk)
            refine ⟨t, (ExecWithin.loop_iter hc_loop
                (hex_pk.seq (ExecWithin.branch_neg hc_cur hex_pop)) hext).mono (by omega),
              fun a ha1 ha2 => (htout a ha1 (by rw [← hrem_eq]; exact ha2)).trans
                (congrFun hs2m' a),
              htrep, by rw [hrem_eq]; exact htob, by rw [hrem_eq]; exact htol, fun r hr => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
            exact (htpres r (by simp [hr])).trans
              ((hs2pres r hr.2.1).trans
                (hs1pres r (by simp [hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
                  hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1])))
    -- Apply hloop to initial singleton stack [(v, h', 0)]
    have hrem0 : [(v, h', 0)].flatMap (leftFrameOut S sentinel lam) =
        leftOut S sentinel lam (lam + 1) v h' := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, leftFrameOut, List.drop_zero]
      rw [leftOut_succ_of_lt _ _ _ _ _ hlt]
      refine (List.flatMap_congr fun e he => ?_).symm
      obtain ⟨_, c, _, rfl⟩ := mem_leftEdgesFrom_iff.mp he
      have hlp := mkLeftEdge_label_pos hno v c
      by_cases hs : (mkLeftEdge S sentinel v c).dst = sinkNode S sentinel
      · simp [hs]
      · simp only [ite_eq_right hs]
        exact (leftOut_work_fuel_irrel (lam := lam) hno lam (lam + 1)
          (mkLeftEdge S sentinel v c).dst (h' + (mkLeftEdge S sentinel v c).label.length)
          (by omega) (by omega)).1
    have hpot0 : ([(v, h', 0)].map (leftFramePot S sentinel lam)).sum =
        leftWork S sentinel lam (lam + 1) v h' := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        leftFramePot, List.drop_zero]
      rw [leftWork_succ_of_lt _ _ _ _ _ hlt]
      congr 1; apply congrArg List.sum; refine (List.map_congr_left fun e he => ?_).symm
      obtain ⟨_, c, _, rfl⟩ := mem_leftEdgesFrom_iff.mp he
      have hlp := mkLeftEdge_label_pos hno v c
      by_cases hs : (mkLeftEdge S sentinel v c).dst = sinkNode S sentinel
      · simp [hs]
      · simp only [ite_eq_right hs]; congr 1
        exact (leftOut_work_fuel_irrel (lam := lam) hno lam (lam + 1)
          (mkLeftEdge S sentinel v c).dst (h' + (mkLeftEdge S sentinel v c).label.length)
          (by omega) (by omega)).2
    have hob1 : OutBufRep outPtr outBuf x₁.mem := outBufRep_congr hob fun a ha1 ha2 =>
      hx1out a (by simp only [List.length_nil, Nat.mul_zero,
        Nat.add_zero]; rcases hdisj_lo with h | h <;> [right; left] <;> omega)
    obtain ⟨y, hexy, hyout, hyrep, hyob, hyol, hypres⟩ :=
      hloop (leftWork S sentinel lam (lam + 1) v h') [(v, h', 0)] outBuf x₁ hpot0.symm
        ⟨Nat.zero_le _, hlt, trivial⟩
        (fun g hg => by
          simp only [List.mem_singleton] at hg; subst hg; exact ⟨hL, Nat.zero_le _⟩)
        (by rw [hrem0]; exact hout_cap)
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxb))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxlam))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxop))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxol))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxz))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxo))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxsink))
        ((hx1pres _ (by decide)).trans ((hx0_ne _ (by decide)).trans hxsb))
        (by simpa using hx1sp) hx1rep hob1 hx1stk
    refine ⟨y, (ExecWithin.branch_pos hc0 (hex0.seq (hex1.seq hexy))).mono (by omega),
      fun a ha1 ha2 => (hyout a ha1 (by rw [hrem0]; exact ha2)).trans
        (hx1out a (by simp only [List.length_nil, Nat.mul_zero,
          Nat.add_zero]; rcases ha1 with h | h <;> [left; right] <;> omega)),
      hyrep, by rw [← hrem0]; exact hyob, by rw [← hrem0]; exact hyol, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (hypres r (by simp [hr])).trans
      ((hx1pres r (by simp [hr.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1])).trans
        (hx0_ne r hr.2.1))
  · have hge : lam ≤ h' := by omega
    have hc0 : ¬ (Cond.lt lrHp ListReg.lam).Holds x := by simp [Cond.holds_lt, hxhp, hxlam, hlt]
    have hout_eq : leftOut S sentinel lam (lam + 1) v h' = [nodeOcc S sentinel v + h'] :=
      leftOut_of_ge _ _ _ _ _ hge
    have hwk_eq : leftWork S sentinel lam (lam + 1) v h' = 0 := leftWork_of_ge _ _ _ _ _ hge
    obtain ⟨y, hex, hym, hyrep, hyob, hyol, hypres⟩ :=
      emitNodeOccPlusHp_spec hw idx hSlen1 hidx_arena hout_arena hdisj_io hL
        (by rw [hout_eq] at hout_cap; simp at hout_cap; omega) hxb hxop hxol hxo hxv hxhp hrep hob
    refine ⟨y, (ExecWithin.branch_neg hc0 hex).mono (by rw [hwk_eq]; omega),
      fun a _ ha2 => by
        rw [hym, Function.update_of_ne (by rw [hout_eq] at ha2; simp at ha2; omega)],
      hyrep, by rw [hout_eq]; exact hyob, by rw [hout_eq]; simpa using hyol, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact hypres r (by simp [hr.1, hr.2.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.2.1])

end Papers.arxiv_2606_31030.Contextual
