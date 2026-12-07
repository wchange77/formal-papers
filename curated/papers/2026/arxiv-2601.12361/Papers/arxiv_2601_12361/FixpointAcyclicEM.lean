module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Finkbeiner, Hadar Frenkel, Tim Rohde,
   "Complexity of Model Checking Second-Order Hyperproperties on Finite Structures",
   arXiv:2601.12361, https://arxiv.org/abs/2601.12361. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2601_12361.SuccinctDAGProps
import CslibFrontier.Computability.Circuit.Encoding.Evaluation

/-!
# Evaluation and Literal-Matching Fixpoints on `succinctDAG` (Section 4)

This module defines the fixed `Hyper²LTL_fp` formula `phiExpHard` and proves exact least-fixpoint
characterizations for its first two fixpoints: circuit evaluation (`fixpointLfp_expSetE_eq`) and
bit-by-bit literal matching (`fixpointLfp_expSetM_eq`).

## Main definitions

* `expSetE`, `expSetM`, `expSetU`, `expEvalRules`, `expMatchRules`, `expUpRules`, `phiExpHard`:
  fixed formula for `EXP`-completeness of `MCFixpointAcyclic`.
* `sdTargetE`, `sdTargetM`: exact target trace sets of the evaluation and matching fixpoints.

## Main results

* `phiExpHard_closed`: `phiExpHard` is closed.
* `fixpointLfp_expSetE_eq`, `fixpointLfp_expSetM_eq`: exact least-fixpoint characterizations.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Set variable `E` for evaluated circuit wires. -/
@[expose] def expSetE : ℕ := 1
/-- Set variable `M` for matched clause-literal prefixes. -/
@[expose] def expSetM : ℕ := 2
/-- Set variable `U` for unit-propagated literals. -/
@[expose] def expSetU : ℕ := 3

/-- Evaluation fixpoint initializer rule (inputs and constant gates). -/
@[expose] def expEvalInitRule : FixpointRule where
  binders := [(0, globalSetVar)]
  step := QFFormula.and (sdAt1 0 sdApEval) (sdAt1 0 sdApInit)
  targetIdx := 0

/-- Evaluation fixpoint gate propagation rule (`not`, `and`, `or`). -/
@[expose] def expEvalGateRule : FixpointRule where
  binders := [(0, globalSetVar), (1, expSetE), (2, expSetE), (3, globalSetVar)]
  step :=
    QFFormula.and (sdAt1 0 sdApEval)
    (QFFormula.and (sdAt1 3 sdApGate)
    (QFFormula.and (sdSameIdx 0 1)
    (QFFormula.and (sdSameIdx 0 2)
    (QFFormula.and (sdApEq 0 sdApWire 3 sdApOut)
    (QFFormula.and (sdApEq 1 sdApWire 3 sdApIn1)
    (QFFormula.and (sdApEq 2 sdApWire 3 sdApIn2)
      (.or
        (QFFormula.and (sdAt1 3 sdApNot)
          (QFFormula.iff (sdAt1 0 sdApVal) (.neg (sdAt1 1 sdApVal))))
        (.or
          (QFFormula.and (sdAt1 3 sdApAnd)
            (QFFormula.iff (sdAt1 0 sdApVal)
              (QFFormula.and (sdAt1 1 sdApVal) (sdAt1 2 sdApVal))))
          (QFFormula.and (sdAt1 3 sdApOr)
            (QFFormula.iff (sdAt1 0 sdApVal)
              (.or (sdAt1 1 sdApVal) (sdAt1 2 sdApVal))))))))))))
  targetIdx := 0

/-- Fixpoint rules for circuit wire evaluation `E`. -/
@[expose] def expEvalRules : List FixpointRule :=
  [expEvalInitRule, expEvalGateRule]

/-- Literal-matching fixpoint base rule (`k = 0`). -/
@[expose] def expMatchBaseRule : FixpointRule where
  binders := [(0, globalSetVar)]
  step := QFFormula.and (sdAt1 0 sdApMatch) (sdAt2 0 sdApStep)
  targetIdx := 0

/-- Literal-matching fixpoint bit-step rule (`k → k + 1` for `k < r`). -/
@[expose] def expMatchStepRule : FixpointRule where
  binders := [(0, globalSetVar), (1, expSetM), (2, globalSetVar), (3, expSetE)]
  step :=
    QFFormula.and (sdAt1 0 sdApMatch)
    (QFFormula.and (sdAt1 2 sdApOutMap)
    (QFFormula.and (sdSameLitTag 0 1)
    (QFFormula.and (sdSameLitTag 0 2)
    (QFFormula.and (sdSameIdx 0 1)
    (QFFormula.and (sdSameIdx 0 3)
    (QFFormula.and (sdSameBit 0 1)
    (QFFormula.and (QFFormula.iff (sdAt1 0 sdApSign) (sdAt1 1 sdApSign))
    (QFFormula.and (sdApEq 2 sdApWire 3 sdApWire)
    (QFFormula.and
      (QFFormula.eventually 0
        (QFFormula.and (.atom sdApStep 1)
          (QFFormula.and (.atom sdApPos 2) (.next (.atom sdApStep 0)))))
      (QFFormula.iff
        (QFFormula.eventually 0 (QFFormula.and (.atom sdApPos 2) (.atom sdApBit 0)))
        (sdAt1 3 sdApVal)))))))))))
  targetIdx := 0

/-- Literal-matching fixpoint final sign-matching rule (`k = r → r + 1`). -/
@[expose] def expMatchDoneRule : FixpointRule where
  binders := [(0, globalSetVar), (1, expSetM), (2, globalSetVar), (3, expSetE)]
  step :=
    QFFormula.and (sdAt1 0 sdApMatch)
    (QFFormula.and (sdAt1 0 sdApDone)
    (QFFormula.and (sdAt1 1 sdApLast)
    (QFFormula.and (sdAt1 2 sdApOutMap)
    (QFFormula.and (sdAt1 2 sdApSignMap)
    (QFFormula.and (sdSameLitTag 0 1)
    (QFFormula.and (sdSameLitTag 0 2)
    (QFFormula.and (sdSameIdx 0 1)
    (QFFormula.and (sdSameIdx 0 3)
    (QFFormula.and (sdSameBit 0 1)
    (QFFormula.and (sdApEq 2 sdApWire 3 sdApWire)
      (QFFormula.iff (sdAt1 0 sdApSign) (sdAt1 3 sdApVal))))))))))))
  targetIdx := 0

/-- Fixpoint rules for bit-by-bit literal matching `M`. -/
@[expose] def expMatchRules : List FixpointRule :=
  [expMatchBaseRule, expMatchStepRule, expMatchDoneRule]

/-- Shared clause-matching premise for unit-propagation fixpoint rules. -/
@[expose] def expUpClauseHeader : QFFormula :=
  QFFormula.and (sdAt1 0 sdApVar)
  (QFFormula.and (sdAt1 1 sdApDone)
  (QFFormula.and (sdAt1 1 sdApLit0)
  (QFFormula.and (sdAt1 2 sdApDone)
  (QFFormula.and (sdAt1 2 sdApLit1)
  (QFFormula.and (sdAt1 3 sdApDone)
  (QFFormula.and (sdAt1 3 sdApLit2)
  (QFFormula.and (sdSameIdx 1 2) (sdSameIdx 1 3))))))))

/-- Unit-propagation fixpoint rule for pure unit clauses `(l ∨ l ∨ l)`. -/
@[expose] def expUpUnitRule : FixpointRule where
  binders := [(0, globalSetVar), (1, expSetM), (2, expSetM), (3, expSetM)]
  step :=
    QFFormula.and expUpClauseHeader
      (QFFormula.and (sdEqVar 1 0) (QFFormula.and (sdEqVar 2 0) (sdEqVar 3 0)))
  targetIdx := 0

/-- Unit-propagation fixpoint rule for clauses with up to two falsified literals. -/
@[expose] def expUpPropRule : FixpointRule where
  binders := [(0, globalSetVar), (1, expSetM), (2, expSetM), (3, expSetM),
              (4, expSetU), (5, expSetU)]
  step :=
    QFFormula.and expUpClauseHeader
    (QFFormula.and (.or (sdEqVar 1 0) (.or (sdEqVar 2 0) (sdEqVar 3 0)))
    (QFFormula.and (.or (sdEqVar 1 0) (.or (sdNegVar 1 4) (sdNegVar 1 5)))
    (QFFormula.and (.or (sdEqVar 2 0) (.or (sdNegVar 2 4) (sdNegVar 2 5)))
      (.or (sdEqVar 3 0) (.or (sdNegVar 3 4) (sdNegVar 3 5))))))
  targetIdx := 0

/-- Fixpoint rules for 3-CNF unit propagation `U`. -/
@[expose] def expUpRules : List FixpointRule :=
  [expUpUnitRule, expUpPropRule]

/-- Fixed closed `Hyper²LTL_fp` formula for `EXP`-completeness on acyclic Kripke structures
(Section 4, Theorem `proofs:fpexpcomplete:complete`). -/
@[expose]
def phiExpHard : FpFormula :=
  .fixpoint expSetE expEvalRules
    (.fixpoint expSetM expMatchRules
      (.fixpoint expSetU expUpRules
        (.forallTrace 0 expSetU
          (.forallTrace 1 expSetU
            (.qf (.neg (QFFormula.and (sdSameBit 0 1)
              (QFFormula.iff (sdAt1 0 sdApSign) (.neg (sdAt1 1 sdApSign))))))))))

/-- Value of `expSetE`. -/
theorem expSetE_eq : expSetE = 1 := rfl
/-- Value of `expSetM`. -/
theorem expSetM_eq : expSetM = 2 := rfl
/-- Value of `expSetU`. -/
theorem expSetU_eq : expSetU = 3 := rfl

/-- Satisfaction characterization of `expUpClauseHeader`. -/
theorem satisfies_expUpClauseHeader_iff (ρ : ℕ → Trace) :
    QFFormula.satisfies ρ expUpClauseHeader ↔
      sdApVar ∈ ρ 0 1 ∧
      sdApDone ∈ ρ 1 1 ∧ sdApLit0 ∈ ρ 1 1 ∧
      sdApDone ∈ ρ 2 1 ∧ sdApLit1 ∈ ρ 2 1 ∧
      sdApDone ∈ ρ 3 1 ∧ sdApLit2 ∈ ρ 3 1 ∧
      (∀ i, sdApIdx ∈ ρ 1 i ↔ sdApIdx ∈ ρ 2 i) ∧
      (∀ i, sdApIdx ∈ ρ 1 i ↔ sdApIdx ∈ ρ 3 i) := by
  simp only [expUpClauseHeader, QFFormula.satisfies_and, satisfies_sdAt1_iff,
    satisfies_sdSameIdx_iff]

/-- Binders of `expUpUnitRule`. -/
theorem expUpUnitRule_binders :
    expUpUnitRule.binders = [(0, globalSetVar), (1, expSetM), (2, expSetM), (3, expSetM)] := rfl
/-- Step formula of `expUpUnitRule`. -/
theorem expUpUnitRule_step :
    expUpUnitRule.step =
      QFFormula.and expUpClauseHeader
        (QFFormula.and (sdEqVar 1 0) (QFFormula.and (sdEqVar 2 0) (sdEqVar 3 0))) := rfl
/-- Target index of `expUpUnitRule`. -/
theorem expUpUnitRule_targetIdx : expUpUnitRule.targetIdx = 0 := rfl
/-- Binders of `expUpPropRule`. -/
theorem expUpPropRule_binders :
    expUpPropRule.binders =
      [(0, globalSetVar), (1, expSetM), (2, expSetM), (3, expSetM),
       (4, expSetU), (5, expSetU)] := rfl
/-- Step formula of `expUpPropRule`. -/
theorem expUpPropRule_step :
    expUpPropRule.step =
      QFFormula.and expUpClauseHeader
      (QFFormula.and (.or (sdEqVar 1 0) (.or (sdEqVar 2 0) (sdEqVar 3 0)))
      (QFFormula.and (.or (sdEqVar 1 0) (.or (sdNegVar 1 4) (sdNegVar 1 5)))
      (QFFormula.and (.or (sdEqVar 2 0) (.or (sdNegVar 2 4) (sdNegVar 2 5)))
        (.or (sdEqVar 3 0) (.or (sdNegVar 3 4) (sdNegVar 3 5)))))) := rfl
/-- Target index of `expUpPropRule`. -/
theorem expUpPropRule_targetIdx : expUpPropRule.targetIdx = 0 := rfl
/-- Explicit list of unit-propagation rules. -/
theorem expUpRules_eq : expUpRules = [expUpUnitRule, expUpPropRule] := rfl
/-- Explicit formula structure of `phiExpHard`. -/
theorem phiExpHard_eq :
    phiExpHard =
      .fixpoint expSetE expEvalRules
        (.fixpoint expSetM expMatchRules
          (.fixpoint expSetU expUpRules
            (.forallTrace 0 expSetU
              (.forallTrace 1 expSetU
                (.qf (.neg (QFFormula.and (sdSameBit 0 1)
                  (QFFormula.iff (sdAt1 0 sdApSign) (.neg (sdAt1 1 sdApSign)))))))))) := rfl

/-- `phiExpHard` is a closed `Hyper²LTL_fp` formula. -/
theorem phiExpHard_closed : phiExpHard.Closed := by
  simp only [FpFormula.closed_iff, phiExpHard, FpFormula.wellFormedIn_fixpoint,
    FpFormula.wellFormedIn_forallTrace, FpFormula.wellFormedIn_qf, expEvalRules, expMatchRules,
    expUpRules]
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_, by simp [expSetU], by simp [expSetU],
    fun π hπ ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨by decide, fun b hb ↦ ?_, fun π hπ ↦ ?_⟩
      · simp only [expEvalInitRule, List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb; simp [globalSetVar_eq]
      · simp only [expEvalInitRule, QFFormula.freeTraceVars_and, freeTraceVars_sdAt1,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hπ
        rcases hπ with rfl | rfl <;> simp [expEvalInitRule]
    · refine ⟨by decide, fun b hb ↦ ?_, fun π hπ ↦ ?_⟩
      · simp only [expEvalGateRule, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> simp [globalSetVar_eq, expSetE]
      · simp only [expEvalGateRule, QFFormula.freeTraceVars_and, QFFormula.freeTraceVars_or,
          QFFormula.freeTraceVars_iff, QFFormula.freeTraceVars_neg, freeTraceVars_sdAt1,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hπ
        have h : π = 0 ∨ π = 1 ∨ π = 2 ∨ π = 3 := by
          rcases hπ with h | h | h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · rcases mem_freeTraceVars_sdSameIdx h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdSameIdx h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdApEq h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdApEq h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdApEq h with rfl | rfl <;> tauto
          · tauto
        rcases h with rfl | rfl | rfl | rfl <;> simp [expEvalGateRule]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨by decide, fun b hb ↦ ?_, fun π hπ ↦ ?_⟩
      · simp only [expMatchBaseRule, List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb; simp [globalSetVar_eq]
      · simp only [expMatchBaseRule, QFFormula.freeTraceVars_and, freeTraceVars_sdAt1,
          freeTraceVars_sdAt2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hπ
        rcases hπ with rfl | rfl <;> simp [expMatchBaseRule]
    · refine ⟨by decide, fun b hb ↦ ?_, fun π hπ ↦ ?_⟩
      · simp only [expMatchStepRule, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> simp [globalSetVar_eq, expSetE, expSetM]
      · simp only [expMatchStepRule, QFFormula.freeTraceVars_and, QFFormula.freeTraceVars_iff,
          QFFormula.freeTraceVars_eventually, QFFormula.freeTraceVars_next,
          QFFormula.freeTraceVars_atom, freeTraceVars_sdAt1, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hπ
        have h : π = 0 ∨ π = 1 ∨ π = 2 ∨ π = 3 := by
          rcases hπ with h | h | h | h | h | h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · rcases mem_freeTraceVars_sdSameLitTag h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdSameLitTag h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdSameIdx h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdSameIdx h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdSameBit h with rfl | rfl <;> tauto
          · tauto
          · rcases mem_freeTraceVars_sdApEq h with rfl | rfl <;> tauto
          · tauto
          · tauto
        rcases h with rfl | rfl | rfl | rfl <;> simp [expMatchStepRule]
    · refine ⟨by decide, fun b hb ↦ ?_, fun π hπ ↦ ?_⟩
      · simp only [expMatchDoneRule, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> simp [globalSetVar_eq, expSetE, expSetM]
      · simp only [expMatchDoneRule, QFFormula.freeTraceVars_and, QFFormula.freeTraceVars_iff,
          freeTraceVars_sdAt1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hπ
        have h : π = 0 ∨ π = 1 ∨ π = 2 ∨ π = 3 := by
          rcases hπ with h | h | h | h | h | h | h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inl h))
          · rcases mem_freeTraceVars_sdSameLitTag h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdSameLitTag h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdSameIdx h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdSameIdx h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdSameBit h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdApEq h with rfl | rfl <;> tauto
          · tauto
        rcases h with rfl | rfl | rfl | rfl <;> simp [expMatchDoneRule]
  · have hhdr : ∀ π ∈ expUpClauseHeader.freeTraceVars, π = 0 ∨ π = 1 ∨ π = 2 ∨ π = 3 := by
      intro π hπ
      simp only [expUpClauseHeader, QFFormula.freeTraceVars_and, freeTraceVars_sdAt1,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hπ
      rcases hπ with h | h | h | h | h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))
      · rcases mem_freeTraceVars_sdSameIdx h with rfl | rfl <;> tauto
      · rcases mem_freeTraceVars_sdSameIdx h with rfl | rfl <;> tauto
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨by decide, fun b hb ↦ ?_, fun π hπ ↦ ?_⟩
      · simp only [expUpUnitRule, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> simp [globalSetVar_eq, expSetM]
      · simp only [expUpUnitRule, QFFormula.freeTraceVars_and, List.mem_append] at hπ
        have h : π = 0 ∨ π = 1 ∨ π = 2 ∨ π = 3 := by
          rcases hπ with h | h | h | h
          · exact hhdr _ h
          · rcases mem_freeTraceVars_sdEqVar h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdEqVar h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdEqVar h with rfl | rfl <;> tauto
        rcases h with rfl | rfl | rfl | rfl <;> simp [expUpUnitRule]
    · refine ⟨by decide, fun b hb ↦ ?_, fun π hπ ↦ ?_⟩
      · simp only [expUpPropRule, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [globalSetVar_eq, expSetM, expSetU]
      · simp only [expUpPropRule, QFFormula.freeTraceVars_and, QFFormula.freeTraceVars_or,
          List.mem_append] at hπ
        have h : π = 0 ∨ π = 1 ∨ π = 2 ∨ π = 3 ∨ π = 4 ∨ π = 5 := by
          rcases hπ with h | (h | h | h) | (h | h | h) | (h | h | h) | (h | h | h)
          · have := hhdr _ h; tauto
          · rcases mem_freeTraceVars_sdEqVar h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdEqVar h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdEqVar h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdEqVar h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdNegVar h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdNegVar h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdEqVar h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdNegVar h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdNegVar h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdEqVar h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdNegVar h with rfl | rfl <;> tauto
          · rcases mem_freeTraceVars_sdNegVar h with rfl | rfl <;> tauto
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [expUpPropRule]
  · simp only [QFFormula.freeTraceVars_neg, QFFormula.freeTraceVars_and,
      QFFormula.freeTraceVars_iff, freeTraceVars_sdAt1, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hπ
    rcases hπ with h | h
    · rcases mem_freeTraceVars_sdSameBit h with rfl | rfl <;> simp
    · have : π = 0 ∨ π = 1 := by tauto
      rcases this with rfl | rfl <;> simp

/-- Helper evaluating `assignBinders` on a 4-binder rule without unfolding concrete traces. -/
theorem assignBinders_four (s0 s1 s2 s3 : ℕ) (ts : Fin 4 → Trace) :
    assignBinders Formula.emptyTraceEnv [(0, s0), (1, s1), (2, s2), (3, s3)] ts 0 = ts 0 ∧
    assignBinders Formula.emptyTraceEnv [(0, s0), (1, s1), (2, s2), (3, s3)] ts 1 = ts 1 ∧
    assignBinders Formula.emptyTraceEnv [(0, s0), (1, s1), (2, s2), (3, s3)] ts 2 = ts 2 ∧
    assignBinders Formula.emptyTraceEnv [(0, s0), (1, s1), (2, s2), (3, s3)] ts 3 = ts 3 := by
  simp [assignBinders_cons, assignBinders_nil, Function.update]

/-- Helper evaluating `assignBinders` on a 6-binder rule without unfolding concrete traces. -/
theorem assignBinders_six (s0 s1 s2 s3 s4 s5 : ℕ) (ts : Fin 6 → Trace) :
    assignBinders Formula.emptyTraceEnv
      [(0, s0), (1, s1), (2, s2), (3, s3), (4, s4), (5, s5)] ts 0 = ts 0 ∧
    assignBinders Formula.emptyTraceEnv
      [(0, s0), (1, s1), (2, s2), (3, s3), (4, s4), (5, s5)] ts 1 = ts 1 ∧
    assignBinders Formula.emptyTraceEnv
      [(0, s0), (1, s1), (2, s2), (3, s3), (4, s4), (5, s5)] ts 2 = ts 2 ∧
    assignBinders Formula.emptyTraceEnv
      [(0, s0), (1, s1), (2, s2), (3, s3), (4, s4), (5, s5)] ts 3 = ts 3 ∧
    assignBinders Formula.emptyTraceEnv
      [(0, s0), (1, s1), (2, s2), (3, s3), (4, s4), (5, s5)] ts 4 = ts 4 ∧
    assignBinders Formula.emptyTraceEnv
      [(0, s0), (1, s1), (2, s2), (3, s3), (4, s4), (5, s5)] ts 5 = ts 5 := by
  have h3 : (Fin.succ (2 : Fin 5) : Fin 6) = 3 := rfl
  have h4 : (Fin.succ (Fin.succ (2 : Fin 4)) : Fin 6) = 4 := rfl
  simp [assignBinders_cons, assignBinders_nil, Function.update, h3, h4]

section EvalMatchFixpoints

variable {q r : ℕ}

/-- Exact target trace set for circuit evaluation fixpoint `E`. -/
@[expose]
def sdTargetE (c : Circuit signature q (3 * (r + 1))) : Set Trace :=
  let W := wireWidth q c.code.1.length
  { t | ∃ idx < 2 ^ q, ∃ w < q + c.code.1.length,
      t = sdEvalTrace q W idx w (sdValOf c idx w)
        (evalIsInit q c.code.1 idx w (sdValOf c idx w)) }

/-- Exact target trace set for literal-matching fixpoint `M`. -/
@[expose]
def sdTargetM (c : Circuit signature q (3 * (r + 1))) : Set Trace :=
  { t | ∃ j < 3, ∃ k ≤ r + 1, ∃ idx < 2 ^ q, ∃ v < 2 ^ r, ∃ s : Bool,
      t = sdMatchTrace q r j k idx v s ∧
      (∀ m < min k r, v.testBit m = sdValOf c idx (c.code.2.getD (j * (r + 1) + m) 0)) ∧
      (k = r + 1 → s = sdValOf c idx (c.code.2.getD (j * (r + 1) + r) 0)) }

/-- Exact least-fixpoint characterization of `expEvalRules` on `succinctDAG`. -/
theorem fixpointLfp_expSetE_eq (hq : 1 ≤ q) (c : Circuit signature q (3 * (r + 1))) :
    let K := succinctDAG q r c.code true []
    fixpointLfp K.traces Formula.emptyTraceEnv (Formula.initSetEnv K.traces) expSetE expEvalRules =
      sdTargetE c := by
  intro K
  set W := wireWidth q c.code.1.length
  set L := fixpointLfp K.traces Formula.emptyTraceEnv (Formula.initSetEnv K.traces)
    expSetE expEvalRules
  have hcode : Program.IsCodeFrom signature q 0 c.code.1 :=
    Program.isSome_ofCode_iff.mp (by simp [Circuit.code])
  have hsubK : sdTargetE c ⊆ K.traces := by
    rintro t ⟨idx, hidx, w, hw, rfl⟩
    rw [mem_traces_succinctDAG_iff]
    exact Or.inr (Or.inl ⟨idx, hidx, w, hw, sdValOf c idx w, rfl⟩)
  have hrules_target : rulesHold Formula.emptyTraceEnv (Formula.initSetEnv K.traces)
      expSetE (sdTargetE c) expEvalRules := by
    intro rule hrule ts hts hsat hM
    simp only [expEvalRules, List.mem_cons, List.not_mem_nil, or_false] at hrule
    rcases hrule with rfl | rfl
    · dsimp only [expEvalInitRule] at ts hts hsat ⊢
      have ht0 : ts 0 ∈ K.traces := by
        have h0 : ts 0 ∈ Function.update (Formula.initSetEnv K.traces) expSetE (sdTargetE c)
            globalSetVar := hts 0
        simpa [Formula.initSetEnv_apply, expSetE, globalSetVar_eq] using h0
      rw [assignBinders_cons, assignBinders_nil] at hsat
      simp only [QFFormula.satisfies_and, satisfies_sdAt1_iff, Function.update_self] at hsat
      obtain ⟨idx, hidx, w, hw, val, hteq⟩ := (sd_traces_eval_iff ht0).mp hsat.1
      have hinit : evalIsInit q c.code.1 idx w val = true := by
        rw [hteq] at hsat
        exact (sdEvalTrace_mem_at1 _ _ _ _ _ _).2.2.mp hsat.2
      have hval_eq : val = sdValOf c idx w := by
        by_cases hwq : w < q
        · simp only [evalIsInit_eq, hwq, ↓reduceIte, decide_eq_true_eq] at hinit
          rw [hinit, sdValOf_lt_q c idx hwq]
        · set g := w - q
          have hg : g < c.code.1.length := by omega
          have hwg : w = q + g := by omega
          have hget : c.code.1[w - q]? = some (c.code.1[g]'hg) := List.getElem?_eq_getElem hg
          simp only [evalIsInit_eq, hwq, ↓reduceIte, hget] at hinit
          have hgv := sdValOf_gate c idx hg
          dsimp only at hgv
          rw [hwg, hgv]
          rcases hgate : c.code.1[g]'hg with ⟨op, args⟩
          rw [hgate] at hinit
          cases op with
          | const b =>
            simp only [decide_eq_true_eq] at hinit
            exact hinit
          | not => simp at hinit
          | and => simp at hinit
          | or => simp at hinit
      subst val
      exact ⟨idx, hidx, w, hw, hteq⟩
    · dsimp only [expEvalGateRule] at ts hts hsat ⊢
      have ht0 : ts 0 ∈ K.traces := by
        have h0 : ts 0 ∈ Function.update (Formula.initSetEnv K.traces) expSetE (sdTargetE c)
            globalSetVar := hts 0
        simpa [Formula.initSetEnv_apply, expSetE, globalSetVar_eq] using h0
      have ht1 : ts 1 ∈ sdTargetE c := by
        have h1 : ts 1 ∈ Function.update (Formula.initSetEnv K.traces) expSetE (sdTargetE c)
            expSetE := hts 1
        simpa using h1
      have ht2 : ts 2 ∈ sdTargetE c := by
        have h2 : ts 2 ∈ Function.update (Formula.initSetEnv K.traces) expSetE (sdTargetE c)
            expSetE := hts 2
        simpa using h2
      have ht3 : ts 3 ∈ K.traces := by
        have h3 : ts 3 ∈ Function.update (Formula.initSetEnv K.traces) expSetE (sdTargetE c)
            globalSetVar := hts 3
        simpa [Formula.initSetEnv_apply, expSetE, globalSetVar_eq] using h3
      obtain ⟨ha0, ha1, ha2, ha3⟩ := assignBinders_four globalSetVar expSetE expSetE globalSetVar ts
      simp only [QFFormula.satisfies_and, QFFormula.satisfies_or,
        QFFormula.satisfies_iff, QFFormula.satisfies_neg, satisfies_sdAt1_iff,
        satisfies_sdSameIdx_iff, satisfies_sdApEq_iff, ha0, ha1, ha2, ha3] at hsat
      rcases hsat with ⟨he0, hg3, hidx01, hidx02, hout, hin1, hin2, hopf⟩
      obtain ⟨idx, hidx, w, hw, val, ht0eq⟩ := (sd_traces_eval_iff ht0).mp he0
      obtain ⟨idx1, hidx1, w1, hw1, ht1eq⟩ := ht1
      obtain ⟨idx2, hidx2, w2, hw2, ht2eq⟩ := ht2
      obtain ⟨g, hg, ht3eq⟩ := (sd_traces_gate_iff ht3).mp hg3
      have heq_idx1 : idx1 = idx := nat_eq_of_testBit_lt hidx1 hidx fun m hm ↦ by
        have h := hidx01 (m + 2)
        rw [ht0eq, ht1eq, sdEvalTrace_mem_idx, sdEvalTrace_mem_idx] at h
        have h' : idx.testBit m = true ↔ idx1.testBit m = true := by simpa [hm] using h
        cases h1 : idx.testBit m <;> cases h2 : idx1.testBit m <;> simp_all
      have heq_idx2 : idx2 = idx := nat_eq_of_testBit_lt hidx2 hidx fun m hm ↦ by
        have h := hidx02 (m + 2)
        rw [ht0eq, ht2eq, sdEvalTrace_mem_idx, sdEvalTrace_mem_idx] at h
        have h' : idx.testBit m = true ↔ idx2.testBit m = true := by simpa [hm] using h
        cases h1 : idx.testBit m <;> cases h2 : idx2.testBit m <;> simp_all
      subst idx1; subst idx2
      have hw_eq : w = q + g := by
        have h1 : w + 1 = q + g + 1 := nat_eq_of_testBit_lt
          (lt_two_pow_wireWidth hw) (lt_two_pow_wireWidth (by omega)) fun m hm ↦ by
            have h := hout (m + 2)
            rw [ht0eq, ht3eq, sdEvalTrace_mem_wire, (sdGateTrace_mem_wires _ _ _ _ _).1] at h
            have h' : (w + 1).testBit m = true ↔ (q + g + 1).testBit m = true := by
              simpa [hm] using h
            cases h1 : (w + 1).testBit m <;> cases h2 : (q + g + 1).testBit m <;> simp_all
        omega
      have hargs_lt := (hcode.getElem g hg).2
      have hin1_lt : (c.code.1[g]'hg).2.getD 0 0 < q + c.code.1.length := by
        rw [List.getD_eq_getElem?_getD]
        cases h0 : (c.code.1[g]'hg).2[0]? with
        | none => simp; omega
        | some a =>
          have := hargs_lt a (List.mem_of_getElem? h0)
          simp; omega
      have hin2_lt : (c.code.1[g]'hg).2.getD 1 0 < q + c.code.1.length := by
        rw [List.getD_eq_getElem?_getD]
        cases h1 : (c.code.1[g]'hg).2[1]? with
        | none => simp; omega
        | some a =>
          have := hargs_lt a (List.mem_of_getElem? h1)
          simp; omega
      have hw1_eq : w1 = (c.code.1[g]'hg).2.getD 0 0 := by
        have h1 : w1 + 1 = (c.code.1[g]'hg).2.getD 0 0 + 1 := nat_eq_of_testBit_lt
          (lt_two_pow_wireWidth hw1) (lt_two_pow_wireWidth hin1_lt) fun m hm ↦ by
            have h := hin1 (m + 2)
            rw [ht1eq, ht3eq, sdEvalTrace_mem_wire, (sdGateTrace_mem_wires _ _ _ _ _).2.1] at h
            have h' : (w1 + 1).testBit m = true ↔
                ((c.code.1[g]'hg).2.getD 0 0 + 1).testBit m = true := by simpa [hm] using h
            cases h1 : (w1 + 1).testBit m <;>
              cases h2 : ((c.code.1[g]'hg).2.getD 0 0 + 1).testBit m <;> simp_all
        omega
      have hw2_eq : w2 = (c.code.1[g]'hg).2.getD 1 0 := by
        have h1 : w2 + 1 = (c.code.1[g]'hg).2.getD 1 0 + 1 := nat_eq_of_testBit_lt
          (lt_two_pow_wireWidth hw2) (lt_two_pow_wireWidth hin2_lt) fun m hm ↦ by
            have h := hin2 (m + 2)
            rw [ht2eq, ht3eq, sdEvalTrace_mem_wire, (sdGateTrace_mem_wires _ _ _ _ _).2.2] at h
            have h' : (w2 + 1).testBit m = true ↔
                ((c.code.1[g]'hg).2.getD 1 0 + 1).testBit m = true := by simpa [hm] using h
            cases h1 : (w2 + 1).testBit m <;>
              cases h2 : ((c.code.1[g]'hg).2.getD 1 0 + 1).testBit m <;> simp_all
        omega
      subst w; subst w1; subst w2
      rw [ht0eq, ht1eq, ht2eq, ht3eq,
        (sdEvalTrace_mem_at1 _ _ _ _ _ _).2.1,
        (sdEvalTrace_mem_at1 _ _ _ _ _ _).2.1,
        (sdEvalTrace_mem_at1 _ _ _ _ _ _).2.1,
        (sdGateTrace_op_at1 _ _ _ _).2.1,
        (sdGateTrace_op_at1 _ _ _ _).2.2.1,
        (sdGateTrace_op_at1 _ _ _ _).2.2.2] at hopf
      have hgv := sdValOf_gate c idx hg
      dsimp only at hgv
      have hval_eq : val = sdValOf c idx (q + g) := by
        rw [hgv]
        rcases hopf with ⟨hnot, hiff⟩ | ⟨hand, hiff⟩ | ⟨hor, hiff⟩
        · rw [hnot]
          generalize sdValOf c idx ((c.code.1[g]'hg).2.getD 0 0) = a1 at hiff ⊢
          cases val <;> cases a1 <;> simp at hiff ⊢
        · rw [hand]
          generalize sdValOf c idx ((c.code.1[g]'hg).2.getD 0 0) = a1 at hiff ⊢
          generalize sdValOf c idx ((c.code.1[g]'hg).2.getD 1 0) = a2 at hiff ⊢
          cases val <;> cases a1 <;> cases a2 <;> simp at hiff ⊢
        · rw [hor]
          generalize sdValOf c idx ((c.code.1[g]'hg).2.getD 0 0) = a1 at hiff ⊢
          generalize sdValOf c idx ((c.code.1[g]'hg).2.getD 1 0) = a2 at hiff ⊢
          cases val <;> cases a1 <;> cases a2 <;> simp at hiff ⊢
      subst val
      exact ⟨idx, hidx, q + g, hw, ht0eq⟩
  apply Set.Subset.antisymm
  · exact Set.sInter_subset_of_mem ⟨hsubK, hrules_target⟩
  · have hL_rules := rulesHold_fixpointLfp K.traces Formula.emptyTraceEnv
      (Formula.initSetEnv K.traces) expSetE expEvalRules
    have hmem_all : ∀ idx < 2 ^ q, ∀ w < q + c.code.1.length,
        sdEvalTrace q W idx w (sdValOf c idx w)
          (evalIsInit q c.code.1 idx w (sdValOf c idx w)) ∈ L := by
      intro idx hidx w
      induction w using Nat.strong_induction_on with
      | _ w ih =>
        intro hw
        by_cases hwq : w < q
        · have hinit : evalIsInit q c.code.1 idx w (sdValOf c idx w) = true := by
            simp [evalIsInit_eq, hwq, sdValOf_lt_q c idx hwq]
          have hmemK : sdEvalTrace q W idx w (sdValOf c idx w) true ∈ K.traces := by
            rw [mem_traces_succinctDAG_iff]
            exact Or.inr (Or.inl ⟨idx, hidx, w, hw, sdValOf c idx w, by rw [hinit]⟩)
          have hr0 := hL_rules expEvalInitRule List.mem_cons_self
            (fun _ ↦ sdEvalTrace q W idx w (sdValOf c idx w) true)
            (fun i ↦ by
              fin_cases i
              change sdEvalTrace q W idx w (sdValOf c idx w) true ∈
                Function.update (Formula.initSetEnv K.traces) expSetE L globalSetVar
              simpa [Formula.initSetEnv_apply, expSetE, globalSetVar_eq] using hmemK)
            (by
              simp only [expEvalInitRule, QFFormula.satisfies_and, satisfies_sdAt1_iff,
                assignBinders_cons, assignBinders_nil, Function.update_self]
              exact ⟨(sdEvalTrace_mem_at1 _ _ _ _ _ _).1,
                (sdEvalTrace_mem_at1 _ _ _ _ _ _).2.2.mpr rfl⟩)
            (by decide)
          simpa [hinit] using hr0
        · set g := w - q
          have hg : g < c.code.1.length := by omega
          have hwg : w = q + g := by omega
          have hgv := sdValOf_gate c idx hg
          dsimp only at hgv
          have hargs_lt := (hcode.getElem g hg).2
          have hget : c.code.1[w - q]? = some (c.code.1[g]'hg) := List.getElem?_eq_getElem hg
          rcases hgate : c.code.1[g]'hg with ⟨op, args⟩
          rw [hgate] at hget hgv hargs_lt
          cases op with
          | const b =>
            have hvalb : sdValOf c idx w = b := by rw [hwg, hgv]
            have hinit : evalIsInit q c.code.1 idx w (sdValOf c idx w) = true := by
              simp [evalIsInit_eq, hwq, hget, hvalb]
            have hmemK : sdEvalTrace q W idx w (sdValOf c idx w) true ∈ K.traces := by
              rw [mem_traces_succinctDAG_iff]
              exact Or.inr (Or.inl ⟨idx, hidx, w, hw, sdValOf c idx w, by rw [hinit]⟩)
            have hr0 := hL_rules expEvalInitRule List.mem_cons_self
              (fun _ ↦ sdEvalTrace q W idx w (sdValOf c idx w) true)
              (fun i ↦ by
                fin_cases i
                change sdEvalTrace q W idx w (sdValOf c idx w) true ∈
                  Function.update (Formula.initSetEnv K.traces) expSetE L globalSetVar
                simpa [Formula.initSetEnv_apply, expSetE, globalSetVar_eq] using hmemK)
              (by
                simp only [expEvalInitRule, QFFormula.satisfies_and, satisfies_sdAt1_iff,
                  assignBinders_cons, assignBinders_nil, Function.update_self]
                exact ⟨(sdEvalTrace_mem_at1 _ _ _ _ _ _).1,
                  (sdEvalTrace_mem_at1 _ _ _ _ _ _).2.2.mpr rfl⟩)
              (by decide)
            simpa [hinit] using hr0
          | not | and | or =>
            have hin1_lt : args.getD 0 0 < w := by
              rw [List.getD_eq_getElem?_getD]
              cases h0 : args[0]? with
              | none => simp; omega
              | some a => have := hargs_lt a (List.mem_of_getElem? h0); simp; omega
            have hin2_lt : args.getD 1 0 < w := by
              rw [List.getD_eq_getElem?_getD]
              cases h1 : args[1]? with
              | none => simp; omega
              | some a => have := hargs_lt a (List.mem_of_getElem? h1); simp; omega
            let t0 := sdEvalTrace q W idx w (sdValOf c idx w)
              (evalIsInit q c.code.1 idx w (sdValOf c idx w))
            let t1 := sdEvalTrace q W idx (args.getD 0 0)
              (sdValOf c idx (args.getD 0 0))
              (evalIsInit q c.code.1 idx (args.getD 0 0)
                (sdValOf c idx (args.getD 0 0)))
            let t2 := sdEvalTrace q W idx (args.getD 1 0)
              (sdValOf c idx (args.getD 1 0))
              (evalIsInit q c.code.1 idx (args.getD 1 0)
                (sdValOf c idx (args.getD 1 0)))
            let t3 := sdGateTrace q W g (c.code.1[g]'hg)
            have ht0K : t0 ∈ K.traces := by
              rw [mem_traces_succinctDAG_iff]
              exact Or.inr (Or.inl ⟨idx, hidx, w, hw, sdValOf c idx w, rfl⟩)
            have ht1L : t1 ∈ L := ih _ hin1_lt (by omega)
            have ht2L : t2 ∈ L := ih _ hin2_lt (by omega)
            have ht3K : t3 ∈ K.traces := by
              rw [mem_traces_succinctDAG_iff]
              exact Or.inr (Or.inr (Or.inl ⟨g, hg, rfl⟩))
            let ts : Fin 4 → Trace := ![t0, t1, t2, t3]
            have hr1 := hL_rules expEvalGateRule (List.mem_cons_of_mem _ List.mem_cons_self) ts
              (fun i ↦ by
                fin_cases i
                · change t0 ∈ Function.update (Formula.initSetEnv K.traces) expSetE L globalSetVar
                  simpa [Formula.initSetEnv_apply, expSetE, globalSetVar_eq] using ht0K
                · change t1 ∈ Function.update (Formula.initSetEnv K.traces) expSetE L expSetE
                  simpa using ht1L
                · change t2 ∈ Function.update (Formula.initSetEnv K.traces) expSetE L expSetE
                  simpa using ht2L
                · change t3 ∈ Function.update (Formula.initSetEnv K.traces) expSetE L globalSetVar
                  simpa [Formula.initSetEnv_apply, expSetE, globalSetVar_eq] using ht3K)
              (by
                obtain ⟨ha0, ha1, ha2, ha3⟩ :=
                  assignBinders_four globalSetVar expSetE expSetE globalSetVar ts
                simp only [expEvalGateRule, QFFormula.satisfies_and, QFFormula.satisfies_or,
                  QFFormula.satisfies_iff, QFFormula.satisfies_neg, satisfies_sdAt1_iff,
                  satisfies_sdSameIdx_iff, satisfies_sdApEq_iff, ha0, ha1, ha2, ha3]
                have hts0 : ts 0 = t0 := rfl
                have hts1 : ts 1 = t1 := rfl
                have hts2 : ts 2 = t2 := rfl
                have hts3 : ts 3 = t3 := rfl
                rw [hts0, hts1, hts2, hts3]
                refine ⟨(sdEvalTrace_mem_at1 _ _ _ _ _ _).1, (sdGateTrace_op_at1 _ _ _ _).1,
                  fun n ↦ by simp only [t0, t1, sdEvalTrace_mem_idx],
                  fun n ↦ by simp only [t0, t2, sdEvalTrace_mem_idx],
                  fun n ↦ by simp only [t0, t3, sdEvalTrace_mem_wire,
                    (sdGateTrace_mem_wires _ _ _ _ _).1, hwg],
                  fun n ↦ by simp only [t1, t3, sdEvalTrace_mem_wire,
                    (sdGateTrace_mem_wires _ _ _ _ _).2.1, hgate],
                  fun n ↦ by simp only [t2, t3, sdEvalTrace_mem_wire,
                    (sdGateTrace_mem_wires _ _ _ _ _).2.2, hgate], ?_⟩
                simp only [t0, t1, t2, t3,
                  (sdEvalTrace_mem_at1 _ _ _ _ _ _).2.1,
                  (sdGateTrace_op_at1 _ _ _ _).2.1,
                  (sdGateTrace_op_at1 _ _ _ _).2.2.1,
                  (sdGateTrace_op_at1 _ _ _ _).2.2.2, hwg, hgv, hgate]
                first
                | (left; refine ⟨trivial, ?_⟩
                   cases sdValOf c idx (args.getD 0 0) <;> simp)
                | (right; left; refine ⟨trivial, ?_⟩
                   cases sdValOf c idx (args.getD 0 0) <;>
                     cases sdValOf c idx (args.getD 1 0) <;> simp)
                | (right; right; refine ⟨trivial, ?_⟩
                   cases sdValOf c idx (args.getD 0 0) <;>
                     cases sdValOf c idx (args.getD 1 0) <;> simp))
              (by decide)
            exact hr1
    rintro t ⟨idx, hidx, w, hw, rfl⟩
    exact hmem_all idx hidx w hw

/-- Exact least-fixpoint characterization of `expMatchRules` on `succinctDAG`. -/
theorem fixpointLfp_expSetM_eq (c : Circuit signature q (3 * (r + 1))) :
    let K := succinctDAG q r c.code true []
    let ΔE := Function.update (Formula.initSetEnv K.traces) expSetE (sdTargetE c)
    fixpointLfp K.traces Formula.emptyTraceEnv ΔE expSetM expMatchRules = sdTargetM c := by
  intro K ΔE
  set W := wireWidth q c.code.1.length
  set L := fixpointLfp K.traces Formula.emptyTraceEnv ΔE expSetM expMatchRules
  have hsubK : sdTargetM c ⊆ K.traces := by
    rintro t ⟨j, hj, k, hk, idx, hidx, v, hv, s, rfl, _, _⟩
    rw [mem_traces_succinctDAG_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, j, hj, k, hk, idx, hidx, v, hv, s, rfl⟩))))
  have hrules_target : rulesHold Formula.emptyTraceEnv ΔE expSetM (sdTargetM c) expMatchRules := by
    intro rule hrule ts hts hsat hM
    simp only [expMatchRules, List.mem_cons, List.not_mem_nil, or_false] at hrule
    rcases hrule with rfl | rfl | rfl
    · dsimp only [expMatchBaseRule] at ts hts hsat ⊢
      have ht0 : ts 0 ∈ K.traces := by
        have h0 : ts 0 ∈ Function.update ΔE expSetM (sdTargetM c) globalSetVar := hts 0
        simpa [ΔE, Formula.initSetEnv_apply, expSetE, expSetM, globalSetVar_eq] using h0
      rw [assignBinders_cons, assignBinders_nil] at hsat
      simp only [QFFormula.satisfies_and, satisfies_sdAt1_iff, satisfies_sdAt2_iff,
        Function.update_self] at hsat
      obtain ⟨_, j, hj, k, hk, idx, hidx, v, hv, s, ht0eq⟩ := (sd_traces_match_iff ht0).mp hsat.1
      have hk0 : k = 0 := by
        rw [ht0eq, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.2] at hsat
        omega
      subst k
      exact ⟨j, hj, 0, by omega, idx, hidx, v, hv, s, ht0eq, fun m hm ↦ by omega, fun h ↦ by omega⟩
    · dsimp only [expMatchStepRule] at ts hts hsat ⊢
      have ht0 : ts 0 ∈ K.traces := by
        have h0 : ts 0 ∈ Function.update ΔE expSetM (sdTargetM c) globalSetVar := hts 0
        simpa [ΔE, Formula.initSetEnv_apply, expSetE, expSetM, globalSetVar_eq] using h0
      have ht1 : ts 1 ∈ sdTargetM c := by
        have h1 : ts 1 ∈ Function.update ΔE expSetM (sdTargetM c) expSetM := hts 1
        simpa using h1
      have ht2 : ts 2 ∈ K.traces := by
        have h2 : ts 2 ∈ Function.update ΔE expSetM (sdTargetM c) globalSetVar := hts 2
        simpa [ΔE, Formula.initSetEnv_apply, expSetE, expSetM, globalSetVar_eq] using h2
      have ht3 : ts 3 ∈ sdTargetE c := by
        have h3 : ts 3 ∈ Function.update ΔE expSetM (sdTargetM c) expSetE := hts 3
        simpa [ΔE, expSetE, expSetM] using h3
      obtain ⟨ha0, ha1, ha2, ha3⟩ := assignBinders_four globalSetVar expSetM globalSetVar expSetE ts
      simp only [QFFormula.satisfies_and, QFFormula.satisfies_iff,
        QFFormula.satisfies_eventually, QFFormula.satisfies_next,
        QFFormula.satisfies_atom, satisfies_sdAt1_iff, satisfies_sdSameLitTag_iff,
        satisfies_sdSameIdx_iff, satisfies_sdSameBit_iff, satisfies_sdApEq_iff, shiftEnv_apply,
        shiftTrace_apply, Nat.zero_add, ha0, ha1, ha2, ha3] at hsat
      rcases hsat with ⟨hm0, hom2, hlt01, hlt02, hidx01, hidx03, hbit01, hsign01, hwire23,
        ⟨nStep, hst1, hpos2, hst0⟩, hbit_iff⟩
      obtain ⟨_, j, hj, k, hk, idx, hidx, v, hv, s, ht0eq⟩ := (sd_traces_match_iff ht0).mp hm0
      obtain ⟨j1, hj1, k1, hk1, idx1, hidx1, v1, hv1, s1, ht1eq, hprev_bits, _⟩ := ht1
      obtain ⟨j2, hj2, m, hm, ht2eq⟩ := (sd_traces_outMap_iff ht2).mp hom2
      obtain ⟨idx3, hidx3, w3, hw3, ht3eq⟩ := ht3
      have hj1_eq : j1 = j := by
        rw [ht0eq, ht1eq] at hlt01
        have ha := sdMatchTrace_at1 q r j k idx v s hj
        have hb := sdMatchTrace_at1 q r j1 k1 idx1 v1 s1 hj1
        rw [ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2,
          hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2] at hlt01
        omega
      have hj2_eq : j2 = j := by
        rw [ht0eq, ht2eq] at hlt02
        have ha := sdMatchTrace_at1 q r j k idx v s hj
        have hb := sdOutMapTrace_at1 r W j2 m (c.code.2.getD (j2 * (r + 1) + m) 0) hj2
        rw [ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2,
          hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2] at hlt02
        omega
      subst j1; subst j2
      have hidx1_eq : idx1 = idx := nat_eq_of_testBit_lt hidx1 hidx fun t ht ↦ by
        have h := hidx01 (t + 2)
        rw [ht0eq, ht1eq, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).1,
          (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).1] at h
        exact Bool.eq_iff_iff.mpr (by simpa [ht] using h.symm)
      have hidx3_eq : idx3 = idx := nat_eq_of_testBit_lt hidx3 hidx fun t ht ↦ by
        have h := hidx03 (t + 2)
        rw [ht0eq, ht3eq, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).1, sdEvalTrace_mem_idx] at h
        exact Bool.eq_iff_iff.mpr (by simpa [ht] using h.symm)
      have hv1_eq : v1 = v := nat_eq_of_testBit_lt hv1 hv fun t ht ↦ by
        have h := hbit01 (t + 2)
        rw [ht0eq, ht1eq, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.1,
          (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.1] at h
        exact Bool.eq_iff_iff.mpr (by simpa [ht] using h.symm)
      subst idx1; subst idx3; subst v1
      rw [ht1eq, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.2] at hst1
      rw [ht2eq, (sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).2] at hpos2
      rw [ht0eq, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.2] at hst0
      have hmk : m = k1 := by omega
      have hkk : k = k1 + 1 := by omega
      have hk1_lt : k1 < r := by omega
      subst m; subst k
      have hout_lt : c.code.2.getD (j * (r + 1) + k1) 0 < q + c.code.1.length :=
        sd_output_lt c (by
          have : j * (r + 1) + k1 < 3 * (r + 1) := by nlinarith
          exact this)
      have hw3_eq : w3 = c.code.2.getD (j * (r + 1) + k1) 0 := by
        have h1 : c.code.2.getD (j * (r + 1) + k1) 0 + 1 = w3 + 1 := nat_eq_of_testBit_lt
          (lt_two_pow_wireWidth hout_lt) (lt_two_pow_wireWidth hw3) fun t ht ↦ by
            have h := hwire23 (t + 2)
            rw [ht2eq, ht3eq, (sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).1,
              sdEvalTrace_mem_wire] at h
            exact Bool.eq_iff_iff.mpr (by simpa [ht] using h)
        omega
      subst w3
      have hbit_k1 : v.testBit k1 = sdValOf c idx (c.code.2.getD (j * (r + 1) + k1) 0) := by
        rw [ht0eq, ht2eq, ht3eq, (sdEvalTrace_mem_at1 _ _ _ _ _ _).2.1] at hbit_iff
        have hlhs : (∃ i, sdApPos ∈ sdOutMapTrace r W j k1 (c.code.2.getD (j * (r + 1) + k1) 0) i ∧
            sdApBit ∈ sdMatchTrace q r j (k1 + 1) idx v s i) ↔ v.testBit k1 = true := by
          constructor
          · rintro ⟨i, hp, hb⟩
            rw [(sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).2] at hp
            rw [(sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.1] at hb
            simpa [hp.2] using hb.2.2
          · intro htb
            refine ⟨k1 + 2, (sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).2.mpr ⟨hk1_lt, rfl⟩,
              (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.1.mpr ⟨by omega, by omega, by simpa⟩⟩
        rw [hlhs] at hbit_iff
        exact Bool.eq_iff_iff.mpr hbit_iff
      refine ⟨j, hj, k1 + 1, hk, idx, hidx, v, hv, s, ht0eq, fun t ht ↦ ?_, fun h ↦ by omega⟩
      by_cases htk : t < k1
      · exact hprev_bits t (by omega)
      · have hteq : t = k1 := by omega
        subst t; exact hbit_k1
    · dsimp only [expMatchDoneRule] at ts hts hsat ⊢
      have ht0 : ts 0 ∈ K.traces := by
        have h0 : ts 0 ∈ Function.update ΔE expSetM (sdTargetM c) globalSetVar := hts 0
        simpa [ΔE, Formula.initSetEnv_apply, expSetE, expSetM, globalSetVar_eq] using h0
      have ht1 : ts 1 ∈ sdTargetM c := by
        have h1 : ts 1 ∈ Function.update ΔE expSetM (sdTargetM c) expSetM := hts 1
        simpa using h1
      have ht2 : ts 2 ∈ K.traces := by
        have h2 : ts 2 ∈ Function.update ΔE expSetM (sdTargetM c) globalSetVar := hts 2
        simpa [ΔE, Formula.initSetEnv_apply, expSetE, expSetM, globalSetVar_eq] using h2
      have ht3 : ts 3 ∈ sdTargetE c := by
        have h3 : ts 3 ∈ Function.update ΔE expSetM (sdTargetM c) expSetE := hts 3
        simpa [ΔE, expSetE, expSetM] using h3
      obtain ⟨ha0, ha1, ha2, ha3⟩ := assignBinders_four globalSetVar expSetM globalSetVar expSetE ts
      simp only [QFFormula.satisfies_and, QFFormula.satisfies_iff, satisfies_sdAt1_iff,
        satisfies_sdSameLitTag_iff, satisfies_sdSameIdx_iff, satisfies_sdSameBit_iff,
        satisfies_sdApEq_iff, ha0, ha1, ha2, ha3] at hsat
      rcases hsat with ⟨hm0, hdone0, hlast1, hom2, hsmap2, hlt01, hlt02, hidx01, hidx03,
        hbit01, hwire23, hsign_iff⟩
      obtain ⟨_, j, hj, k, hk, idx, hidx, v, hv, s, ht0eq⟩ := (sd_traces_match_iff ht0).mp hm0
      obtain ⟨j1, hj1, k1, hk1, idx1, hidx1, v1, hv1, s1, ht1eq, hprev_bits, _⟩ := ht1
      obtain ⟨j2, hj2, m, hm, ht2eq⟩ := (sd_traces_outMap_iff ht2).mp hom2
      obtain ⟨idx3, hidx3, w3, hw3, ht3eq⟩ := ht3
      have hk_eq : k = r + 1 := by
        rw [ht0eq] at hdone0; exact (sdMatchTrace_at1 _ _ _ _ _ _ _ hj).2.2.2.1.mp hdone0
      have hk1_eq : k1 = r := by
        rw [ht1eq] at hlast1; exact (sdMatchTrace_at1 _ _ _ _ _ _ _ hj1).2.2.1.mp hlast1
      have hm_eq : m = r := by
        rw [ht2eq] at hsmap2; exact (sdOutMapTrace_at1 _ _ _ _ _ hj2).2.1.mp hsmap2
      subst k; subst k1; subst m
      have hj1_eq : j1 = j := by
        rw [ht0eq, ht1eq] at hlt01
        have ha := sdMatchTrace_at1 q r j (r + 1) idx v s hj
        have hb := sdMatchTrace_at1 q r j1 r idx1 v1 s1 hj1
        rw [ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2,
          hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2] at hlt01
        omega
      have hj2_eq : j2 = j := by
        rw [ht0eq, ht2eq] at hlt02
        have ha := sdMatchTrace_at1 q r j (r + 1) idx v s hj
        have hb := sdOutMapTrace_at1 r W j2 r (c.code.2.getD (j2 * (r + 1) + r) 0) hj2
        rw [ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2,
          hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2] at hlt02
        omega
      subst j1; subst j2
      have hidx1_eq : idx1 = idx := nat_eq_of_testBit_lt hidx1 hidx fun t ht ↦ by
        have h := hidx01 (t + 2)
        rw [ht0eq, ht1eq, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).1,
          (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).1] at h
        exact Bool.eq_iff_iff.mpr (by simpa [ht] using h.symm)
      have hidx3_eq : idx3 = idx := nat_eq_of_testBit_lt hidx3 hidx fun t ht ↦ by
        have h := hidx03 (t + 2)
        rw [ht0eq, ht3eq, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).1, sdEvalTrace_mem_idx] at h
        exact Bool.eq_iff_iff.mpr (by simpa [ht] using h.symm)
      have hv1_eq : v1 = v := nat_eq_of_testBit_lt hv1 hv fun t ht ↦ by
        have h := hbit01 (t + 2)
        rw [ht0eq, ht1eq, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.1,
          (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.1] at h
        exact Bool.eq_iff_iff.mpr (by simpa [ht] using h.symm)
      subst idx1; subst idx3; subst v1
      have hout_lt : c.code.2.getD (j * (r + 1) + r) 0 < q + c.code.1.length :=
        sd_output_lt c (by nlinarith)
      have hw3_eq : w3 = c.code.2.getD (j * (r + 1) + r) 0 := by
        have h1 : c.code.2.getD (j * (r + 1) + r) 0 + 1 = w3 + 1 := nat_eq_of_testBit_lt
          (lt_two_pow_wireWidth hout_lt) (lt_two_pow_wireWidth hw3) fun t ht ↦ by
            have h := hwire23 (t + 2)
            rw [ht2eq, ht3eq, (sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).1,
              sdEvalTrace_mem_wire] at h
            exact Bool.eq_iff_iff.mpr (by simpa [ht] using h)
        omega
      subst w3
      have hs_eq : s = sdValOf c idx (c.code.2.getD (j * (r + 1) + r) 0) := by
        rw [ht0eq, ht3eq, (sdMatchTrace_at1 _ _ _ _ _ _ _ hj).2.1,
          (sdEvalTrace_mem_at1 _ _ _ _ _ _).2.1] at hsign_iff
        exact Bool.eq_iff_iff.mpr hsign_iff
      exact ⟨j, hj, r + 1, le_rfl, idx, hidx, v, hv, s, ht0eq,
        fun t ht ↦ hprev_bits t (by omega), fun _ ↦ hs_eq⟩
  apply Set.Subset.antisymm
  · exact Set.sInter_subset_of_mem ⟨hsubK, hrules_target⟩
  · have hL_rules := rulesHold_fixpointLfp K.traces Formula.emptyTraceEnv ΔE expSetM expMatchRules
    have hmem_all : ∀ k ≤ r + 1, ∀ j < 3, ∀ idx < 2 ^ q, ∀ v < 2 ^ r, ∀ s : Bool,
        (∀ m < min k r, v.testBit m = sdValOf c idx (c.code.2.getD (j * (r + 1) + m) 0)) →
        (k = r + 1 → s = sdValOf c idx (c.code.2.getD (j * (r + 1) + r) 0)) →
        sdMatchTrace q r j k idx v s ∈ L := by
      intro k
      induction k with
      | zero =>
        intro _ j hj idx hidx v hv s _ _
        let t0 := sdMatchTrace q r j 0 idx v s
        have ht0K : t0 ∈ K.traces := by
          rw [mem_traces_succinctDAG_iff]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, j, hj, 0, by omega, idx, hidx,
            v, hv, s, rfl⟩))))
        exact hL_rules expMatchBaseRule List.mem_cons_self (fun _ ↦ t0)
          (fun i ↦ by
            fin_cases i
            change t0 ∈ Function.update ΔE expSetM L globalSetVar
            simpa [ΔE, Formula.initSetEnv_apply, expSetE, expSetM, globalSetVar_eq] using ht0K)
          (by
            simp only [expMatchBaseRule, QFFormula.satisfies_and, satisfies_sdAt1_iff,
              satisfies_sdAt2_iff, assignBinders_cons, assignBinders_nil, Function.update_self]
            exact ⟨(sdMatchTrace_at1 _ _ _ _ _ _ _ hj).1,
              (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.2.mpr ⟨Nat.zero_le _, rfl⟩⟩)
          (by decide)
      | succ k ih =>
        intro hk j hj idx hidx v hv s hbits hsign
        by_cases hkr : k < r
        · have hprev := ih (by omega) j hj idx hidx v hv s
            (fun m hm ↦ hbits m (by omega)) (fun h ↦ by omega)
          let oWire := c.code.2.getD (j * (r + 1) + k) 0
          have ho_lt : oWire < q + c.code.1.length := sd_output_lt c (by nlinarith)
          let t0 := sdMatchTrace q r j (k + 1) idx v s
          let t1 := sdMatchTrace q r j k idx v s
          let t2 := sdOutMapTrace r W j k oWire
          let t3 := sdEvalTrace q W idx oWire (sdValOf c idx oWire)
            (evalIsInit q c.code.1 idx oWire (sdValOf c idx oWire))
          have ht0K : t0 ∈ K.traces := by
            rw [mem_traces_succinctDAG_iff]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, j, hj, k + 1, hk, idx, hidx,
              v, hv, s, rfl⟩))))
          have ht2K : t2 ∈ K.traces := by
            rw [mem_traces_succinctDAG_iff]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, k, by omega, rfl⟩)))
          have ht3E : t3 ∈ sdTargetE c := ⟨idx, hidx, oWire, ho_lt, rfl⟩
          let ts : Fin 4 → Trace := ![t0, t1, t2, t3]
          exact hL_rules expMatchStepRule (List.mem_cons_of_mem _ List.mem_cons_self) ts
            (fun i ↦ by
              fin_cases i
              · change t0 ∈ Function.update ΔE expSetM L globalSetVar
                simpa [ΔE, Formula.initSetEnv_apply, expSetE, expSetM, globalSetVar_eq] using ht0K
              · change t1 ∈ Function.update ΔE expSetM L expSetM
                simpa using hprev
              · change t2 ∈ Function.update ΔE expSetM L globalSetVar
                simpa [ΔE, Formula.initSetEnv_apply, expSetE, expSetM, globalSetVar_eq] using ht2K
              · change t3 ∈ Function.update ΔE expSetM L expSetE
                simpa [ΔE, expSetE, expSetM] using ht3E)
            (by
              obtain ⟨ha0, ha1, ha2, ha3⟩ :=
                assignBinders_four globalSetVar expSetM globalSetVar expSetE ts
              simp only [expMatchStepRule, QFFormula.satisfies_and, QFFormula.satisfies_iff,
                QFFormula.satisfies_eventually, QFFormula.satisfies_next,
                QFFormula.satisfies_atom, satisfies_sdAt1_iff, satisfies_sdSameLitTag_iff,
                satisfies_sdSameIdx_iff, satisfies_sdSameBit_iff, satisfies_sdApEq_iff,
                shiftEnv_apply, shiftTrace_apply, Nat.zero_add, ha0, ha1, ha2, ha3]
              have hts0 : ts 0 = t0 := rfl
              have hts1 : ts 1 = t1 := rfl
              have hts2 : ts 2 = t2 := rfl
              have hts3 : ts 3 = t3 := rfl
              rw [hts0, hts1, hts2, hts3]
              have ha := sdMatchTrace_at1 q r j (k + 1) idx v s hj
              have hb := sdMatchTrace_at1 q r j k idx v s hj
              have hc := sdOutMapTrace_at1 r W j k oWire hj
              refine ⟨ha.1, hc.1,
                ⟨by rw [ha.2.2.2.2.1, hb.2.2.2.2.1],
                  ⟨by rw [ha.2.2.2.2.2.1, hb.2.2.2.2.2.1],
                    by rw [ha.2.2.2.2.2.2, hb.2.2.2.2.2.2]⟩⟩,
                ⟨by rw [ha.2.2.2.2.1, hc.2.2.1],
                  ⟨by rw [ha.2.2.2.2.2.1, hc.2.2.2.1],
                    by rw [ha.2.2.2.2.2.2, hc.2.2.2.2]⟩⟩,
                fun n ↦ by simp only [t0, t1, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).1],
                fun n ↦ by simp only [t0, t3, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).1,
                  sdEvalTrace_mem_idx],
                fun n ↦ by simp only [t0, t1, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.1],
                by rw [ha.2.1, hb.2.1],
                fun n ↦ by simp only [t2, t3, (sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).1,
                  sdEvalTrace_mem_wire],
                ⟨k + 2,
                  (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.2.mpr ⟨by omega, rfl⟩,
                  (sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).2.mpr ⟨hkr, rfl⟩,
                  (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.2.mpr ⟨by omega, by omega⟩⟩, ?_⟩
              rw [(sdEvalTrace_mem_at1 _ _ _ _ _ _).2.1]
              have hbk := hbits k (by omega)
              constructor
              · rintro ⟨i, hp, hbt⟩
                rw [(sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).2] at hp
                rw [(sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.1] at hbt
                have : v.testBit k = true := by simpa [hp.2] using hbt.2.2
                rwa [← hbk]
              · intro hv_t
                refine ⟨k + 2,
                  (sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).2.mpr ⟨hkr, rfl⟩,
                  (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.1.mpr
                    ⟨by omega, by omega, by simpa [oWire, hbk] using hv_t⟩⟩)
            (by decide)
        · have hkeq : k = r := by omega
          subst k
          have hprev := ih (by omega) j hj idx hidx v hv s
            (fun m hm ↦ hbits m (by omega)) (fun h ↦ by omega)
          let oWire := c.code.2.getD (j * (r + 1) + r) 0
          have ho_lt : oWire < q + c.code.1.length := sd_output_lt c (by nlinarith)
          let t0 := sdMatchTrace q r j (r + 1) idx v s
          let t1 := sdMatchTrace q r j r idx v s
          let t2 := sdOutMapTrace r W j r oWire
          let t3 := sdEvalTrace q W idx oWire (sdValOf c idx oWire)
            (evalIsInit q c.code.1 idx oWire (sdValOf c idx oWire))
          have ht0K : t0 ∈ K.traces := by
            rw [mem_traces_succinctDAG_iff]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, j, hj, r + 1, le_rfl, idx, hidx,
              v, hv, s, rfl⟩))))
          have ht2K : t2 ∈ K.traces := by
            rw [mem_traces_succinctDAG_iff]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, r, le_rfl, rfl⟩)))
          have ht3E : t3 ∈ sdTargetE c := ⟨idx, hidx, oWire, ho_lt, rfl⟩
          let ts : Fin 4 → Trace := ![t0, t1, t2, t3]
          exact hL_rules expMatchDoneRule
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ts
            (fun i ↦ by
              fin_cases i
              · change t0 ∈ Function.update ΔE expSetM L globalSetVar
                simpa [ΔE, Formula.initSetEnv_apply, expSetE, expSetM, globalSetVar_eq] using ht0K
              · change t1 ∈ Function.update ΔE expSetM L expSetM
                simpa using hprev
              · change t2 ∈ Function.update ΔE expSetM L globalSetVar
                simpa [ΔE, Formula.initSetEnv_apply, expSetE, expSetM, globalSetVar_eq] using ht2K
              · change t3 ∈ Function.update ΔE expSetM L expSetE
                simpa [ΔE, expSetE, expSetM] using ht3E)
            (by
              obtain ⟨ha0, ha1, ha2, ha3⟩ :=
                assignBinders_four globalSetVar expSetM globalSetVar expSetE ts
              simp only [expMatchDoneRule, QFFormula.satisfies_and, QFFormula.satisfies_iff,
                satisfies_sdAt1_iff, satisfies_sdSameLitTag_iff, satisfies_sdSameIdx_iff,
                satisfies_sdSameBit_iff, satisfies_sdApEq_iff, ha0, ha1, ha2, ha3]
              have hts0 : ts 0 = t0 := rfl
              have hts1 : ts 1 = t1 := rfl
              have hts2 : ts 2 = t2 := rfl
              have hts3 : ts 3 = t3 := rfl
              rw [hts0, hts1, hts2, hts3]
              have ha := sdMatchTrace_at1 q r j (r + 1) idx v s hj
              have hb := sdMatchTrace_at1 q r j r idx v s hj
              have hc := sdOutMapTrace_at1 r W j r oWire hj
              refine ⟨ha.1, ha.2.2.2.1.mpr rfl, hb.2.2.1.mpr rfl, hc.1, hc.2.1.mpr rfl,
                ⟨by rw [ha.2.2.2.2.1, hb.2.2.2.2.1],
                  ⟨by rw [ha.2.2.2.2.2.1, hb.2.2.2.2.2.1],
                    by rw [ha.2.2.2.2.2.2, hb.2.2.2.2.2.2]⟩⟩,
                ⟨by rw [ha.2.2.2.2.1, hc.2.2.1],
                  ⟨by rw [ha.2.2.2.2.2.1, hc.2.2.2.1],
                    by rw [ha.2.2.2.2.2.2, hc.2.2.2.2]⟩⟩,
                fun n ↦ by simp only [t0, t1, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).1],
                fun n ↦ by simp only [t0, t3, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).1,
                  sdEvalTrace_mem_idx],
                fun n ↦ by simp only [t0, t1, (sdMatchTrace_mem_aps _ _ _ _ _ _ _ hj _).2.1],
                fun n ↦ by simp only [t2, t3, (sdOutMapTrace_mem_wire_pos _ _ _ _ _ hj _).1,
                  sdEvalTrace_mem_wire], ?_⟩
              rw [ha.2.1, (sdEvalTrace_mem_at1 _ _ _ _ _ _).2.1, hsign rfl])
            (by decide)
    rintro t ⟨j, hj, k, hk, idx, hidx, v, hv, s, rfl, hbits, hsign⟩
    exact hmem_all k hk j hj idx hidx v hv s hbits hsign

end EvalMatchFixpoints

end Papers.arxiv_2601_12361
