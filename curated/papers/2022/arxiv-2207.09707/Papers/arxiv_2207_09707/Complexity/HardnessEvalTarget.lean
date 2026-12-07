module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodica Condurache, Catalin Dima, Madalina
   Jitaru, Youssouf Oualhadj, Nicolas Troquard, "Careful Autonomous Agents in Environments With
   Multiple Common Resources", arXiv:2207.09707, https://arxiv.org/abs/2207.09707, DOI:
   https://doi.org/10.4204/EPTCS.362.3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09707.Complexity.HardnessEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact LTL Evaluation for Delayed Cell-Transition Checks (`ltlTargetStep0`, `ltlTargetStepPos`)

Proves the exact `↔` characterizations of the delayed target-cell transition formulas
`ltlTargetStep0` and `ltlTargetStepPos` along any address-modular decomposed play `RosnerDecomp`.

## Main definitions

* `Papers.arxiv_2207_09707.RosnerDecomp.CellStep0Spec`: exact cell-transition predicate for
  target cell `a* = 0`.
* `Papers.arxiv_2207_09707.RosnerDecomp.CellStepPosSpec`: exact cell-transition predicate for
  target cell `a* > 0`.

## Main results

* `Papers.arxiv_2207_09707.RosnerDecomp.eval_ltlTargetStep0_iff`
* `Papers.arxiv_2207_09707.RosnerDecomp.eval_ltlTargetStepPos_iff`

## References

* R. Condurache, C. Dima, M. Jitaru, Y. Oualhadj, N. Troquard, *Careful Autonomous Agents in
  Environments With Multiple Common Resources*, AREA 2022, EPTCS 362, pp. 17–28,
  `arXiv:2207.09707`, DOI `10.4204/EPTCS.362.3`.
* A. Pnueli and R. Rosner, *On the Synthesis of a Reactive Module*, POPL 1989.
-/

public section

namespace Papers.arxiv_2207_09707

namespace RosnerDecomp

variable {k : ℕ} {M : FinATMData k} {c₁ c₂ : ℕ} {w : List Bool}
variable {π : ℕ → Fin (rosnerNumStates k M.numQ (rosnerAddrBits c₁ c₂ w.length))}

/-- Semantic step specification for target cell `a* = 0` from cell `i` (with neighbor `i + 1`)
to cell `i + 2 ^ m`. -/
@[expose] def CellStep0Spec {k : ℕ} (M : FinATMData k)
    (c0 c1 cNext : PlayCell k M.numQ) : Prop :=
  cNext.inSym = c0.inSym ∧
  (cNext.inHead = true ↔ match ctxInDir M c0.ctx with
    | .pos => False
    | .zero => c0.inHead = true
    | .neg => c0.inHead = true ∨ c1.inHead = true) ∧
  ∀ j : Fin k,
    (match (ctxWorkAct M c0.ctx j).1 with
      | none => cNext.wSym j = c0.wSym j
      | some wSym =>
        (c0.wHead j = true → cNext.wSym j = wSym) ∧
        (c0.wHead j = false → cNext.wSym j = c0.wSym j)) ∧
    (cNext.wHead j = true ↔ match (ctxWorkAct M c0.ctx j).2 with
      | .pos => False
      | .zero => c0.wHead j = true
      | .neg => c1.wHead j = true)

theorem eval_ltlTargetStep0_iff (D : RosnerDecomp M c₁ c₂ w π)
    (hmod : ∀ i < D.numCells, (D.cells i).addr = i % 2 ^ rosnerAddrBits c₁ c₂ w.length) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label π
      (ltlTargetStep0 M (rosnerAddrBits c₁ c₂ w.length)) ↔
      ∀ i, i + 2 ^ rosnerAddrBits c₁ c₂ w.length < D.numCells →
        i % 2 ^ rosnerAddrBits c₁ c₂ w.length = 0 → D.aStar = 0 →
        CellStep0Spec M (D.cells i) (D.cells (i + 1))
          (D.cells (i + 2 ^ rosnerAddrBits c₁ c₂ w.length)) := by
  have hm4 : 4 ≤ rosnerAddrBits c₁ c₂ w.length := rosnerAddrBits_ge_four c₁ c₂ w.length
  have h2m_ge : 2 ≤ 2 ^ rosnerAddrBits c₁ c₂ w.length :=
    le_trans (by decide : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hm4)
  rw [ltlTargetStep0_eq, eval_ltlAlways]
  have hbody_iff : ∀ i (hi : i < D.numCells) (haddr : (D.cells i).addr = D.aStar),
      LTLFormula.eval (rosnerArena M c₁ c₂ w).label
        (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
        (ltlAndList ((allActionCtx k M.numQ).map fun ctx =>
          targetCtxStep0 M (rosnerAddrBits c₁ c₂ w.length) ctx)) ↔
        (i + 2 ^ rosnerAddrBits c₁ c₂ w.length < D.numCells →
          CellStep0Spec M (D.cells i) (D.cells (i + 1))
            (D.cells (i + 2 ^ rosnerAddrBits c₁ c₂ w.length))) := by
    intro i hi haddr
    rw [eval_ltlAndList]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro hall hnext
      have hi1 : i + 1 < D.numCells := by omega
      have hctx := hall (D.cells i).ctx (mem_allActionCtx _)
      rw [targetCtxStep0_eq, eval_ltlImp, D.eval_matchCtxAt hi] at hctx
      have hres := hctx rfl
      rw [eval_ltlAnd, eval_ltlAnd, eval_ltlAndList, eval_ltlAndList] at hres
      obtain ⟨hinSym, hinHead, hwork⟩ := hres
      have hInS : (D.cells (i + 2 ^ rosnerAddrBits c₁ c₂ w.length)).inSym = (D.cells i).inSym := by
        have h := hinSym _ (List.mem_map_of_mem (List.mem_range.mpr (D.cells i).inSym.isLt))
        rw [eval_ltlImp, D.eval_inSym hi,
          D.eval_nextTargetFrom_of_mod hmod hi haddr rfl] at h
        exact Fin.ext ((D.eval_inSym hnext).mp (h rfl hnext))
      have hInH : (D.cells (i + 2 ^ rosnerAddrBits c₁ c₂ w.length)).inHead = true ↔
          match ctxInDir M (D.cells i).ctx with
          | .pos => False
          | .zero => (D.cells i).inHead = true
          | .neg => (D.cells i).inHead = true ∨ (D.cells (i + 1)).inHead = true := by
        rw [D.eval_targetIff_of_mod hmod hi haddr rfl] at hinHead
        have h := (hinHead hnext).symm
        rw [D.eval_inHead hnext] at h
        cases hdir : ctxInDir M (D.cells i).ctx with
        | pos => simp only [hdir, eval_ltlFF] at h; exact h
        | zero => simp only [hdir, D.eval_inHead hi] at h; exact h
        | neg =>
          simp only [hdir] at h
          rw [LTLFormula.eval_or, D.eval_inHead hi,
            show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 4 =
              1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                (rosnerAddrBits c₁ c₂ w.length + 4) by omega,
            D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 4),
            D.eval_inHead hi1] at h
          exact h
      refine ⟨hInS, hInH, fun j => ?_⟩
      have hj := hwork _ (List.mem_map_of_mem (List.mem_finRange j))
      rw [eval_ltlAnd] at hj
      obtain ⟨hwsym, hwhead⟩ := hj
      have hWS : match (ctxWorkAct M (D.cells i).ctx j).1 with
          | none =>
            (D.cells (i + 2 ^ rosnerAddrBits c₁ c₂ w.length)).wSym j = (D.cells i).wSym j
          | some wSym =>
            ((D.cells i).wHead j = true →
              (D.cells (i + 2 ^ rosnerAddrBits c₁ c₂ w.length)).wSym j = wSym) ∧
            ((D.cells i).wHead j = false →
              (D.cells (i + 2 ^ rosnerAddrBits c₁ c₂ w.length)).wSym j = (D.cells i).wSym j) := by
        cases hopt : (ctxWorkAct M (D.cells i).ctx j).1 with
        | none =>
          simp only [hopt] at hwsym
          rw [eval_ltlAndList] at hwsym
          have h := hwsym _ (List.mem_map_of_mem (List.mem_range.mpr ((D.cells i).wSym j).isLt))
          rw [eval_ltlImp, D.eval_wSym hi j, D.eval_nextTargetFrom_of_mod hmod hi haddr rfl] at h
          exact Fin.ext ((D.eval_wSym hnext j).mp (h rfl hnext))
        | some wSym =>
          simp only [hopt, eval_ltlAnd, eval_ltlImp, LTLFormula.eval_not, D.eval_wHead hi j,
            D.eval_nextTargetFrom_of_mod hmod hi haddr rfl] at hwsym
          refine ⟨fun hh => Fin.ext ((D.eval_wSym hnext j).mp (hwsym.1 hh hnext)), fun hf => ?_⟩
          have hkeep := hwsym.2 (by simp [hf])
          rw [eval_ltlAndList] at hkeep
          have h := hkeep _ (List.mem_map_of_mem (List.mem_range.mpr ((D.cells i).wSym j).isLt))
          rw [eval_ltlImp, D.eval_wSym hi j, D.eval_nextTargetFrom_of_mod hmod hi haddr rfl] at h
          exact Fin.ext ((D.eval_wSym hnext j).mp (h rfl hnext))
      have hWH : (D.cells (i + 2 ^ rosnerAddrBits c₁ c₂ w.length)).wHead j = true ↔
          match (ctxWorkAct M (D.cells i).ctx j).2 with
          | .pos => False
          | .zero => (D.cells i).wHead j = true
          | .neg => (D.cells (i + 1)).wHead j = true := by
        rw [D.eval_targetIff_of_mod hmod hi haddr rfl] at hwhead
        have h := (hwhead hnext).symm
        rw [D.eval_wHead hnext j] at h
        cases hdir : (ctxWorkAct M (D.cells i).ctx j).2 with
        | pos => simp only [hdir, eval_ltlFF] at h; exact h
        | zero => simp only [hdir, D.eval_wHead hi j] at h; exact h
        | neg =>
          simp only [hdir] at h
          rw [show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 5 + j.val =
              1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) by omega,
            D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 5 + j.val),
            D.eval_wHead hi1 j] at h
          exact h
      exact ⟨hWS, hWH⟩
    · intro hspec ctx _
      rw [targetCtxStep0_eq, eval_ltlImp, D.eval_matchCtxAt hi]
      intro hctx
      rw [← hctx, eval_ltlAnd, eval_ltlAnd, eval_ltlAndList, eval_ltlAndList]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, eval_ltlImp, D.eval_inSym hi,
          D.eval_nextTargetFrom_of_mod hmod hi haddr rfl]
        intro s _ hs hnext
        rw [D.eval_inSym hnext, (hspec hnext).1, hs]
      · rw [D.eval_targetIff_of_mod hmod hi haddr rfl]
        intro hnext
        have hi1 : i + 1 < D.numCells := by omega
        rw [D.eval_inHead hnext, (hspec hnext).2.1]
        cases ctxInDir M (D.cells i).ctx with
        | pos => simp [eval_ltlFF]
        | zero => exact D.eval_inHead hi
        | neg =>
          rw [LTLFormula.eval_or, D.eval_inHead hi,
            show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 4 =
              1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                (rosnerAddrBits c₁ c₂ w.length + 4) by omega,
            D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 4),
            D.eval_inHead hi1]
      · simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
          forall_apply_eq_imp_iff, eval_ltlAnd]
        intro j
        refine ⟨?_, ?_⟩
        · cases hopt : (ctxWorkAct M (D.cells i).ctx j).1 with
          | none =>
            simp only [eval_ltlAndList, List.mem_map, List.mem_range, forall_exists_index, and_imp,
              forall_apply_eq_imp_iff₂, eval_ltlImp, D.eval_wSym hi j,
              D.eval_nextTargetFrom_of_mod hmod hi haddr rfl]
            intro s _ hs hnext
            have hws := ((hspec hnext).2.2 j).1
            simp only [hopt] at hws
            rw [D.eval_wSym hnext j, hws, hs]
          | some wSym =>
            rw [eval_ltlAnd, eval_ltlImp, eval_ltlImp, LTLFormula.eval_not, D.eval_wHead hi j,
              D.eval_nextTargetFrom_of_mod hmod hi haddr rfl, eval_ltlAndList]
            refine ⟨fun hh hnext => ?_, fun hnh => ?_⟩
            · have hws := ((hspec hnext).2.2 j).1
              simp only [hopt] at hws
              rw [D.eval_wSym hnext j, hws.1 hh]
            · simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
                forall_apply_eq_imp_iff₂, eval_ltlImp, D.eval_wSym hi j,
                D.eval_nextTargetFrom_of_mod hmod hi haddr rfl]
              intro s _ hs hnext
              have hws := ((hspec hnext).2.2 j).1
              simp only [hopt] at hws
              rw [D.eval_wSym hnext j, hws.2 (Bool.eq_false_iff.mpr hnh), hs]
        · rw [D.eval_targetIff_of_mod hmod hi haddr rfl]
          intro hnext
          have hi1 : i + 1 < D.numCells := by omega
          rw [D.eval_wHead hnext j, ((hspec hnext).2.2 j).2]
          cases (ctxWorkAct M (D.cells i).ctx j).2 with
          | pos => simp [eval_ltlFF]
          | zero => exact D.eval_wHead hi j
          | neg =>
            rw [show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                rosnerAddrBits c₁ c₂ w.length + 5 + j.val =
                1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                  (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) by omega,
              D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 5 + j.val),
              D.eval_wHead hi1 j]
  constructor
  · intro hall i hnext hmod0 ha0
    have hi : i < D.numCells := by omega
    have h := hall (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
    have haddr : (D.cells i).addr = D.aStar := by rw [hmod i hi, hmod0, ha0]
    rw [eval_ltlImp, eval_ltlAnd, eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_apply,
      Nat.add_zero, D.eval_apStart_iff, D.eval_apAddr0 hi, hmod i hi,
      show isTargetAt 0 (rosnerAddrBits c₁ c₂ w.length) =
        isTargetAt (0 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
          (rosnerAddrBits c₁ c₂ w.length) by simp,
      D.eval_isTargetAt (by simpa using hi), hbody_iff i hi haddr] at h
    exact h ⟨⟨i, hi, rfl⟩, hmod0, by simpa using haddr⟩ hnext
  · intro hspec u
    rw [eval_ltlImp, eval_ltlAnd, eval_ltlAnd, LTLFormula.eval_atom, LTLFormula.shift_apply,
      Nat.add_zero, D.eval_apStart_iff]
    rintro ⟨⟨i, hi, rfl⟩, ha0, htarg⟩
    rw [D.eval_apAddr0 hi, hmod i hi] at ha0
    have haddr : (D.cells i).addr = D.aStar :=
      (D.eval_isTargetAt (d := 0) (by simpa using hi)).mp (by simpa using htarg)
    have haStar0 : D.aStar = 0 := by rw [← haddr, hmod i hi, ha0]
    exact (hbody_iff i hi haddr).mpr fun hnext => hspec i hnext ha0 haStar0

/-- Semantic step specification for target cell `a* > 0` from cells `cL = cells i` (`a* - 1`),
`cM = cells (i + 1)` (`a*`), `cR = cells (i + 2)` (`a* + 1`) to `cNext = cells (i + 1 + 2 ^ m)`. -/
@[expose] def CellStepPosSpec {k : ℕ} (M : FinATMData k) (wLen m : ℕ)
    (cL cM cR cNext : PlayCell k M.numQ) : Prop :=
  cNext.inSym = cM.inSym ∧
  (cNext.inHead = true ↔ match ctxInDir M cL.ctx with
    | .zero => cM.addr ≠ wLen + 2 ∧ cM.inHead = true
    | .pos => cM.addr ≠ wLen + 2 ∧
        (cL.inHead = true ∨ (cM.addr = wLen + 1 ∧ cM.inHead = true))
    | .neg => cM.addr ≠ 2 ^ m - 1 ∧ cR.inHead = true) ∧
  ∀ j : Fin k,
    (match (ctxWorkAct M cL.ctx j).1 with
      | none => cNext.wSym j = cM.wSym j
      | some wSym =>
        (cM.wHead j = true → cNext.wSym j = wSym) ∧
        (cM.wHead j = false → cNext.wSym j = cM.wSym j)) ∧
    (cNext.wHead j = true ↔ match (ctxWorkAct M cL.ctx j).2 with
      | .pos => cL.wHead j = true
      | .zero => cM.wHead j = true
      | .neg => cM.addr ≠ 2 ^ m - 1 ∧ cR.wHead j = true)

theorem eval_ltlTargetStepPos_iff (D : RosnerDecomp M c₁ c₂ w π)
    (hmod : ∀ i < D.numCells, (D.cells i).addr = i % 2 ^ rosnerAddrBits c₁ c₂ w.length) :
    LTLFormula.eval (rosnerArena M c₁ c₂ w).label π
      (ltlTargetStepPos M w.length (rosnerAddrBits c₁ c₂ w.length)) ↔
      ∀ i, i + 1 + 2 ^ rosnerAddrBits c₁ c₂ w.length < D.numCells →
        (i + 1) % 2 ^ rosnerAddrBits c₁ c₂ w.length ≠ 0 →
        (i + 1) % 2 ^ rosnerAddrBits c₁ c₂ w.length = D.aStar →
        CellStepPosSpec M w.length (rosnerAddrBits c₁ c₂ w.length)
          (D.cells i) (D.cells (i + 1)) (D.cells (i + 2))
          (D.cells (i + 1 + 2 ^ rosnerAddrBits c₁ c₂ w.length)) := by
  have hm4 : 4 ≤ rosnerAddrBits c₁ c₂ w.length := rosnerAddrBits_ge_four c₁ c₂ w.length
  have h2m_ge : 16 ≤ 2 ^ rosnerAddrBits c₁ c₂ w.length :=
    le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hm4)
  have h2m := two_pow_rosnerAddrBits_ge c₁ c₂ w.length
  have hLpos : 0 < rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) := by
    rw [rosnerPeriod_eq]; omega
  rw [ltlTargetStepPos_eq, eval_ltlAlways]
  have hbody_iff : ∀ i (hi1 : i + 1 < D.numCells) (haddr1 : (D.cells (i + 1)).addr = D.aStar),
      LTLFormula.eval (rosnerArena M c₁ c₂ w).label
        (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
        (ltlAndList ((allActionCtx k M.numQ).map fun ctx =>
          targetCtxStepPos M w.length (rosnerAddrBits c₁ c₂ w.length) ctx)) ↔
        (i + 1 + 2 ^ rosnerAddrBits c₁ c₂ w.length < D.numCells →
          CellStepPosSpec M w.length (rosnerAddrBits c₁ c₂ w.length)
            (D.cells i) (D.cells (i + 1)) (D.cells (i + 2))
            (D.cells (i + 1 + 2 ^ rosnerAddrBits c₁ c₂ w.length))) := by
    intro i hi1 haddr1
    have hi0 : i < D.numCells := by omega
    have htoff : i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
        (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1) =
        (i + 1) * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + 1 := by ring
    have heqRB : LTLFormula.eval (rosnerArena M c₁ c₂ w).label
        (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
        (eqConstAt (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
          (rosnerAddrBits c₁ c₂ w.length) (w.length + 1)) ↔
        (D.cells (i + 1)).addr = w.length + 1 := by
      simpa [one_mul] using D.eval_eqConstAt (i := i) (d := 1) hi1 (by omega)
    have heqPR : LTLFormula.eval (rosnerArena M c₁ c₂ w).label
        (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
        (eqConstAt (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
          (rosnerAddrBits c₁ c₂ w.length) (w.length + 2)) ↔
        (D.cells (i + 1)).addr = w.length + 2 := by
      simpa [one_mul] using D.eval_eqConstAt (i := i) (d := 1) hi1 (by omega)
    have heqMax : LTLFormula.eval (rosnerArena M c₁ c₂ w).label
        (LTLFormula.shift π (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length)))
        (allOnesAt (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
          (rosnerAddrBits c₁ c₂ w.length)) ↔
        (D.cells (i + 1)).addr = 2 ^ rosnerAddrBits c₁ c₂ w.length - 1 := by
      simpa [one_mul] using D.eval_allOnesAt (i := i) (d := 1) hi1
    rw [eval_ltlAndList]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro hall hnext
      have hi2 : i + 2 < D.numCells := by omega
      have hctx := hall (D.cells i).ctx (mem_allActionCtx _)
      rw [targetCtxStepPos_eq, eval_ltlImp, D.eval_matchCtxAt hi0] at hctx
      have hres := hctx rfl
      rw [eval_ltlAnd, eval_ltlAnd, eval_ltlAndList, eval_ltlAndList] at hres
      obtain ⟨hinSym, hinHead, hwork⟩ := hres
      have hInS : (D.cells (i + 1 + 2 ^ rosnerAddrBits c₁ c₂ w.length)).inSym =
          (D.cells (i + 1)).inSym := by
        have h := hinSym _ (List.mem_map_of_mem (List.mem_range.mpr (D.cells (i + 1)).inSym.isLt))
        rw [eval_ltlImp,
          show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
            rosnerAddrBits c₁ c₂ w.length + 4 =
            1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              (rosnerAddrBits c₁ c₂ w.length + 4) by omega,
          D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 4), D.eval_inSym hi1,
          D.eval_nextTargetFrom_of_mod hmod hi1 haddr1 htoff] at h
        exact Fin.ext ((D.eval_inSym hnext).mp (h rfl hnext))
      have hInH : (D.cells (i + 1 + 2 ^ rosnerAddrBits c₁ c₂ w.length)).inHead = true ↔
          match ctxInDir M (D.cells i).ctx with
          | .zero => (D.cells (i + 1)).addr ≠ w.length + 2 ∧ (D.cells (i + 1)).inHead = true
          | .pos => (D.cells (i + 1)).addr ≠ w.length + 2 ∧
              ((D.cells i).inHead = true ∨
                ((D.cells (i + 1)).addr = w.length + 1 ∧ (D.cells (i + 1)).inHead = true))
          | .neg => (D.cells (i + 1)).addr ≠ 2 ^ rosnerAddrBits c₁ c₂ w.length - 1 ∧
              (D.cells (i + 2)).inHead = true := by
        rw [D.eval_targetIff_of_mod hmod hi1 haddr1 htoff] at hinHead
        have h := (hinHead hnext).symm
        rw [D.eval_inHead hnext] at h
        cases hdir : ctxInDir M (D.cells i).ctx with
        | zero =>
          simp only [hdir] at h
          rw [eval_ltlAnd, LTLFormula.eval_not, heqPR,
            show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 4 =
              1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                (rosnerAddrBits c₁ c₂ w.length + 4) by omega,
            D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 4),
            D.eval_inHead hi1] at h
          exact h
        | pos =>
          simp only [hdir] at h
          rw [eval_ltlAnd, LTLFormula.eval_not, heqPR, LTLFormula.eval_or, D.eval_inHead hi0,
            eval_ltlAnd, heqRB,
            show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 4 =
              1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                (rosnerAddrBits c₁ c₂ w.length + 4) by omega,
            D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 4),
            D.eval_inHead hi1] at h
          exact h
        | neg =>
          simp only [hdir] at h
          rw [eval_ltlAnd, LTLFormula.eval_not, heqMax,
            show 2 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 4 =
              2 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                (rosnerAddrBits c₁ c₂ w.length + 4) by omega,
            D.eval_next_block_shift i 2 (rosnerAddrBits c₁ c₂ w.length + 4),
            D.eval_inHead hi2] at h
          exact h
      refine ⟨hInS, hInH, fun j => ?_⟩
      have hj := hwork _ (List.mem_map_of_mem (List.mem_finRange j))
      rw [eval_ltlAnd] at hj
      obtain ⟨hwsym, hwhead⟩ := hj
      have hWS : match (ctxWorkAct M (D.cells i).ctx j).1 with
          | none =>
            (D.cells (i + 1 + 2 ^ rosnerAddrBits c₁ c₂ w.length)).wSym j =
              (D.cells (i + 1)).wSym j
          | some wSym =>
            ((D.cells (i + 1)).wHead j = true →
              (D.cells (i + 1 + 2 ^ rosnerAddrBits c₁ c₂ w.length)).wSym j = wSym) ∧
            ((D.cells (i + 1)).wHead j = false →
              (D.cells (i + 1 + 2 ^ rosnerAddrBits c₁ c₂ w.length)).wSym j =
                (D.cells (i + 1)).wSym j) := by
        cases hopt : (ctxWorkAct M (D.cells i).ctx j).1 with
        | none =>
          simp only [hopt] at hwsym
          rw [eval_ltlAndList] at hwsym
          have h := hwsym _ (List.mem_map_of_mem
            (List.mem_range.mpr ((D.cells (i + 1)).wSym j).isLt))
          rw [eval_ltlImp,
            show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 5 + j.val =
              1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) by omega,
            D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 5 + j.val),
            D.eval_wSym hi1 j, D.eval_nextTargetFrom_of_mod hmod hi1 haddr1 htoff] at h
          exact Fin.ext ((D.eval_wSym hnext j).mp (h rfl hnext))
        | some wSym =>
          simp only [hopt, eval_ltlAnd, eval_ltlImp, LTLFormula.eval_not,
            show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 5 + j.val =
              1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) by omega,
            D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 5 + j.val),
            D.eval_wHead hi1 j, D.eval_nextTargetFrom_of_mod hmod hi1 haddr1 htoff] at hwsym
          refine ⟨fun hh => Fin.ext ((D.eval_wSym hnext j).mp (hwsym.1 hh hnext)), fun hf => ?_⟩
          have hkeep := hwsym.2 (by simp [hf])
          rw [eval_ltlAndList] at hkeep
          have h := hkeep _ (List.mem_map_of_mem
            (List.mem_range.mpr ((D.cells (i + 1)).wSym j).isLt))
          rw [eval_ltlImp, D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 5 + j.val),
            D.eval_wSym hi1 j, D.eval_nextTargetFrom_of_mod hmod hi1 haddr1 htoff] at h
          exact Fin.ext ((D.eval_wSym hnext j).mp (h rfl hnext))
      have hWH : (D.cells (i + 1 + 2 ^ rosnerAddrBits c₁ c₂ w.length)).wHead j = true ↔
          match (ctxWorkAct M (D.cells i).ctx j).2 with
          | .pos => (D.cells i).wHead j = true
          | .zero => (D.cells (i + 1)).wHead j = true
          | .neg => (D.cells (i + 1)).addr ≠ 2 ^ rosnerAddrBits c₁ c₂ w.length - 1 ∧
              (D.cells (i + 2)).wHead j = true := by
        rw [D.eval_targetIff_of_mod hmod hi1 haddr1 htoff] at hwhead
        have h := (hwhead hnext).symm
        rw [D.eval_wHead hnext j] at h
        cases hdir : (ctxWorkAct M (D.cells i).ctx j).2 with
        | pos => simp only [hdir, D.eval_wHead hi0 j] at h; exact h
        | zero =>
          simp only [hdir] at h
          rw [show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 5 + j.val =
              1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) by omega,
            D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 5 + j.val),
            D.eval_wHead hi1 j] at h
          exact h
        | neg =>
          simp only [hdir] at h
          rw [eval_ltlAnd, LTLFormula.eval_not, heqMax,
            show 2 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 5 + j.val =
              2 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) by omega,
            D.eval_next_block_shift i 2 (rosnerAddrBits c₁ c₂ w.length + 5 + j.val),
            D.eval_wHead hi2 j] at h
          exact h
      exact ⟨hWS, hWH⟩
    · intro hspec ctx _
      rw [targetCtxStepPos_eq, eval_ltlImp, D.eval_matchCtxAt hi0]
      intro hctx
      rw [← hctx, eval_ltlAnd, eval_ltlAnd, eval_ltlAndList, eval_ltlAndList]
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, eval_ltlImp,
          show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
            rosnerAddrBits c₁ c₂ w.length + 4 =
            1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              (rosnerAddrBits c₁ c₂ w.length + 4) by omega,
          D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 4), D.eval_inSym hi1,
          D.eval_nextTargetFrom_of_mod hmod hi1 haddr1 htoff]
        intro s _ hs hnext
        rw [D.eval_inSym hnext, (hspec hnext).1, hs]
      · rw [D.eval_targetIff_of_mod hmod hi1 haddr1 htoff]
        intro hnext
        have hi2 : i + 2 < D.numCells := by omega
        rw [D.eval_inHead hnext, (hspec hnext).2.1]
        cases ctxInDir M (D.cells i).ctx with
        | zero =>
          rw [eval_ltlAnd, LTLFormula.eval_not, heqPR,
            show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 4 =
              1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                (rosnerAddrBits c₁ c₂ w.length + 4) by omega,
            D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 4), D.eval_inHead hi1]
        | pos =>
          rw [eval_ltlAnd, LTLFormula.eval_not, heqPR, LTLFormula.eval_or, D.eval_inHead hi0,
            eval_ltlAnd, heqRB,
            show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 4 =
              1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                (rosnerAddrBits c₁ c₂ w.length + 4) by omega,
            D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 4), D.eval_inHead hi1]
        | neg =>
          rw [eval_ltlAnd, LTLFormula.eval_not, heqMax,
            show 2 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
              rosnerAddrBits c₁ c₂ w.length + 4 =
              2 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                (rosnerAddrBits c₁ c₂ w.length + 4) by omega,
            D.eval_next_block_shift i 2 (rosnerAddrBits c₁ c₂ w.length + 4), D.eval_inHead hi2]
      · simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
          forall_apply_eq_imp_iff, eval_ltlAnd]
        intro j
        refine ⟨?_, ?_⟩
        · cases hopt : (ctxWorkAct M (D.cells i).ctx j).1 with
          | none =>
            simp only [eval_ltlAndList, List.mem_map, List.mem_range, forall_exists_index, and_imp,
              forall_apply_eq_imp_iff₂, eval_ltlImp,
              show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                rosnerAddrBits c₁ c₂ w.length + 5 + j.val =
                1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                  (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) by omega,
              D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 5 + j.val),
              D.eval_wSym hi1 j, D.eval_nextTargetFrom_of_mod hmod hi1 haddr1 htoff]
            intro s _ hs hnext
            have hws := ((hspec hnext).2.2 j).1
            simp only [hopt] at hws
            rw [D.eval_wSym hnext j, hws, hs]
          | some wSym =>
            rw [eval_ltlAnd, eval_ltlImp, eval_ltlImp, LTLFormula.eval_not,
              show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                rosnerAddrBits c₁ c₂ w.length + 5 + j.val =
                1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                  (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) by omega,
              D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 5 + j.val),
              D.eval_wHead hi1 j, D.eval_nextTargetFrom_of_mod hmod hi1 haddr1 htoff,
              eval_ltlAndList]
            refine ⟨fun hh hnext => ?_, fun hnh => ?_⟩
            · have hws := ((hspec hnext).2.2 j).1
              simp only [hopt] at hws
              rw [D.eval_wSym hnext j, hws.1 hh]
            · simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
                forall_apply_eq_imp_iff₂, eval_ltlImp,
                D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 5 + j.val),
                D.eval_wSym hi1 j, D.eval_nextTargetFrom_of_mod hmod hi1 haddr1 htoff]
              intro s _ hs hnext
              have hws := ((hspec hnext).2.2 j).1
              simp only [hopt] at hws
              rw [D.eval_wSym hnext j, hws.2 (Bool.eq_false_iff.mpr hnh), hs]
        · rw [D.eval_targetIff_of_mod hmod hi1 haddr1 htoff]
          intro hnext
          have hi2 : i + 2 < D.numCells := by omega
          rw [D.eval_wHead hnext j, ((hspec hnext).2.2 j).2]
          cases (ctxWorkAct M (D.cells i).ctx j).2 with
          | pos => exact D.eval_wHead hi0 j
          | zero =>
            rw [show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                rosnerAddrBits c₁ c₂ w.length + 5 + j.val =
                1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                  (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) by omega,
              D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 5 + j.val),
              D.eval_wHead hi1 j]
          | neg =>
            rw [eval_ltlAnd, LTLFormula.eval_not, heqMax,
              show 2 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                rosnerAddrBits c₁ c₂ w.length + 5 + j.val =
                2 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) +
                  (rosnerAddrBits c₁ c₂ w.length + 5 + j.val) by omega,
              D.eval_next_block_shift i 2 (rosnerAddrBits c₁ c₂ w.length + 5 + j.val),
              D.eval_wHead hi2 j]
  constructor
  · intro hall i hnext hnz haStar
    have hi0 : i < D.numCells := by omega
    have hi1 : i + 1 < D.numCells := by omega
    have haddr1 : (D.cells (i + 1)).addr = D.aStar := by rw [hmod (i + 1) hi1, haStar]
    have h := hall (i * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
    rw [eval_ltlImp, eval_ltlAnd, eval_ltlAnd, eval_ltlAnd, LTLFormula.eval_atom,
      LTLFormula.shift_apply, Nat.add_zero, D.eval_apStart_iff, LTLFormula.eval_not,
      eval_ltlNextIter, LTLFormula.eval_atom, LTLFormula.shift_shift, LTLFormula.shift_apply,
      Nat.add_zero, D.eval_apEnd_iff, LTLFormula.eval_not,
      show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + rosnerAddrBits c₁ c₂ w.length + 1 =
        1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 1)
          by omega,
      D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 1),
      D.eval_apAddr0 hi1, hmod (i + 1) hi1,
      show isTargetAt (rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
          (rosnerAddrBits c₁ c₂ w.length) =
        isTargetAt (1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length))
          (rosnerAddrBits c₁ c₂ w.length) by simp,
      D.eval_isTargetAt hi1, hbody_iff i hi1 haddr1] at h
    exact h ⟨⟨i, hi0, rfl⟩, by nlinarith, hnz, haddr1⟩ hnext
  · intro hspec u
    rw [eval_ltlImp, eval_ltlAnd, eval_ltlAnd, eval_ltlAnd, LTLFormula.eval_atom,
      LTLFormula.shift_apply, Nat.add_zero, D.eval_apStart_iff]
    rintro ⟨⟨i, hi0, rfl⟩, hneEnd, hnz, htarg⟩
    rw [LTLFormula.eval_not, eval_ltlNextIter, LTLFormula.eval_atom, LTLFormula.shift_shift,
      LTLFormula.shift_apply, Nat.add_zero, D.eval_apEnd_iff] at hneEnd
    have hi1 : i + 1 < D.numCells := by
      by_contra hge
      have : i + 1 = D.numCells := by omega
      exact hneEnd (by rw [← this]; ring)
    rw [LTLFormula.eval_not,
      show rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + rosnerAddrBits c₁ c₂ w.length + 1 =
        1 * rosnerPeriod k (rosnerAddrBits c₁ c₂ w.length) + (rosnerAddrBits c₁ c₂ w.length + 1)
          by omega,
      D.eval_next_block_shift i 1 (rosnerAddrBits c₁ c₂ w.length + 1),
      D.eval_apAddr0 hi1, hmod (i + 1) hi1] at hnz
    have haddr1 : (D.cells (i + 1)).addr = D.aStar :=
      (D.eval_isTargetAt (d := 1) hi1).mp (by simpa using htarg)
    have haStar : (i + 1) % 2 ^ rosnerAddrBits c₁ c₂ w.length = D.aStar := by
      rw [← hmod (i + 1) hi1, haddr1]
    exact (hbody_iff i hi1 haddr1).mpr fun hnext => hspec i hnext hnz haStar

end RosnerDecomp

end Papers.arxiv_2207_09707
