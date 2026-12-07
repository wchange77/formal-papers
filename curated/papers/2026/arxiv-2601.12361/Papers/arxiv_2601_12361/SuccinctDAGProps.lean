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

public import Papers.arxiv_2601_12361.SuccinctDAG
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import Mathlib.Data.Nat.Bitwise

/-!
# Trace-Family Properties and Formula Combinators for `succinctDAG` (Sections 4 & 6)

This module collects reusable `QFFormula` combinators (`sdAt1`, `sdAt2`, `sdApEq`, `sdSameIdx`,
`sdSameBit`, `sdSameLitTag`, `sdEqVar`, `sdNegVar`), exact AP-membership characterizations for all
six trace families of `succinctDAG`, and circuit wire-value helpers `sdValOf`.

## Main definitions

* `sdAt1`, `sdAt2`, `sdApEq`, `sdSameIdx`, `sdSameBit`, `sdSameLitTag`, `sdEqVar`, `sdNegVar`:
  quantifier-free temporal formula combinators for matching bit streams and tags across traces.
* `sdValOf`: wire values computed by a De Morgan circuit on a clause index `idx`.

## Main results

* `nat_eq_of_testBit_lt`: equality of natural numbers `< 2 ^ W` from low `W` bits.
* `sd_traces_var_iff`, `sd_traces_eval_iff`, `sd_traces_gate_iff`, `sd_traces_outMap_iff`,
  `sd_traces_match_iff`, `sd_traces_block_iff`: exact trace-family discrimination on `succinctDAG`.
* `sdValOf_lt_q`, `sdValOf_gate`, `sd_output_lt`, `sdValOf_output`: circuit wire evaluation laws.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Reusable Quantifier-Free Formula Combinators -/

/-- Shorthand `X (a_π)` checking atomic proposition `a` at step 1 of trace `π`. -/
@[expose] def sdAt1 (π a : ℕ) : QFFormula := .next (.atom a π)

/-- Shorthand `X X (a_π)` checking atomic proposition `a` at step 2 of trace `π`. -/
@[expose] def sdAt2 (π a : ℕ) : QFFormula := .next (.next (.atom a π))

/-- Shorthand `G (a₁_{π₁} ↔ a₂_{π₂})` matching atomic propositions across all timestamps. -/
@[expose] def sdApEq (π₁ a₁ π₂ a₂ : ℕ) : QFFormula :=
  QFFormula.globally π₁ (QFFormula.iff (.atom a₁ π₁) (.atom a₂ π₂))

/-- Shorthand matching clause-index bit streams `sdApIdx` between traces `π₁` and `π₂`. -/
@[expose] def sdSameIdx (π₁ π₂ : ℕ) : QFFormula := sdApEq π₁ sdApIdx π₂ sdApIdx

/-- Shorthand matching variable-index bit streams `sdApBit` between traces `π₁` and `π₂`. -/
@[expose] def sdSameBit (π₁ π₂ : ℕ) : QFFormula := sdApEq π₁ sdApBit π₂ sdApBit

/-- Shorthand matching the literal-position tags (`sdApLit0`, `sdApLit1`, `sdApLit2`) at step 1. -/
@[expose] def sdSameLitTag (π₁ π₂ : ℕ) : QFFormula :=
  QFFormula.and
    (QFFormula.iff (sdAt1 π₁ sdApLit0) (sdAt1 π₂ sdApLit0))
    (QFFormula.and
      (QFFormula.iff (sdAt1 π₁ sdApLit1) (sdAt1 π₂ sdApLit1))
      (QFFormula.iff (sdAt1 π₁ sdApLit2) (sdAt1 π₂ sdApLit2)))

/-- Shorthand asserting that match trace `mVar` and variable trace `targetVar` encode the same
literal `(v, s)`. -/
@[expose] def sdEqVar (mVar targetVar : ℕ) : QFFormula :=
  QFFormula.and (sdSameBit mVar targetVar)
    (QFFormula.iff (sdAt1 mVar sdApSign) (sdAt1 targetVar sdApSign))

/-- Shorthand asserting that match trace `mVar` and variable trace `uVar` encode complementary
literals `(v, s)` and `(v, !s)`. -/
@[expose] def sdNegVar (mVar uVar : ℕ) : QFFormula :=
  QFFormula.and (sdSameBit mVar uVar)
    (QFFormula.iff (sdAt1 mVar sdApSign) (.neg (sdAt1 uVar sdApSign)))

/-- Satisfaction characterization of `sdAt1`. -/
theorem satisfies_sdAt1_iff (ρ : ℕ → Trace) (π a : ℕ) :
    QFFormula.satisfies ρ (sdAt1 π a) ↔ a ∈ ρ π 1 := by
  simp [sdAt1, QFFormula.satisfies_next, QFFormula.satisfies_atom, shiftEnv_apply,
    shiftTrace_apply]

/-- Satisfaction characterization of `sdAt2`. -/
theorem satisfies_sdAt2_iff (ρ : ℕ → Trace) (π a : ℕ) :
    QFFormula.satisfies ρ (sdAt2 π a) ↔ a ∈ ρ π 2 := by
  simp [sdAt2, QFFormula.satisfies_next, QFFormula.satisfies_atom, shiftEnv_apply,
    shiftTrace_apply]

/-- Satisfaction characterization of `sdApEq`. -/
theorem satisfies_sdApEq_iff (ρ : ℕ → Trace) (π₁ a₁ π₂ a₂ : ℕ) :
    QFFormula.satisfies ρ (sdApEq π₁ a₁ π₂ a₂) ↔ ∀ i, a₁ ∈ ρ π₁ i ↔ a₂ ∈ ρ π₂ i := by
  simp [sdApEq, QFFormula.satisfies_globally, QFFormula.satisfies_iff, QFFormula.satisfies_atom,
    shiftEnv_apply, shiftTrace_apply]

/-- Satisfaction characterization of `sdSameIdx`. -/
theorem satisfies_sdSameIdx_iff (ρ : ℕ → Trace) (π₁ π₂ : ℕ) :
    QFFormula.satisfies ρ (sdSameIdx π₁ π₂) ↔ ∀ i, sdApIdx ∈ ρ π₁ i ↔ sdApIdx ∈ ρ π₂ i :=
  satisfies_sdApEq_iff ρ π₁ sdApIdx π₂ sdApIdx

/-- Satisfaction characterization of `sdSameBit`. -/
theorem satisfies_sdSameBit_iff (ρ : ℕ → Trace) (π₁ π₂ : ℕ) :
    QFFormula.satisfies ρ (sdSameBit π₁ π₂) ↔ ∀ i, sdApBit ∈ ρ π₁ i ↔ sdApBit ∈ ρ π₂ i :=
  satisfies_sdApEq_iff ρ π₁ sdApBit π₂ sdApBit

/-- Satisfaction characterization of `sdSameLitTag`. -/
theorem satisfies_sdSameLitTag_iff (ρ : ℕ → Trace) (π₁ π₂ : ℕ) :
    QFFormula.satisfies ρ (sdSameLitTag π₁ π₂) ↔
      (sdApLit0 ∈ ρ π₁ 1 ↔ sdApLit0 ∈ ρ π₂ 1) ∧
      (sdApLit1 ∈ ρ π₁ 1 ↔ sdApLit1 ∈ ρ π₂ 1) ∧
      (sdApLit2 ∈ ρ π₁ 1 ↔ sdApLit2 ∈ ρ π₂ 1) := by
  simp [sdSameLitTag, satisfies_sdAt1_iff]

/-- Satisfaction characterization of `sdEqVar`. -/
theorem satisfies_sdEqVar_iff (ρ : ℕ → Trace) (mVar targetVar : ℕ) :
    QFFormula.satisfies ρ (sdEqVar mVar targetVar) ↔
      (∀ i, sdApBit ∈ ρ mVar i ↔ sdApBit ∈ ρ targetVar i) ∧
      (sdApSign ∈ ρ mVar 1 ↔ sdApSign ∈ ρ targetVar 1) := by
  simp [sdEqVar, satisfies_sdSameBit_iff, satisfies_sdAt1_iff]

/-- Satisfaction characterization of `sdNegVar`. -/
theorem satisfies_sdNegVar_iff (ρ : ℕ → Trace) (mVar uVar : ℕ) :
    QFFormula.satisfies ρ (sdNegVar mVar uVar) ↔
      (∀ i, sdApBit ∈ ρ mVar i ↔ sdApBit ∈ ρ uVar i) ∧
      (sdApSign ∈ ρ mVar 1 ↔ sdApSign ∉ ρ uVar 1) := by
  simp [sdNegVar, satisfies_sdSameBit_iff, satisfies_sdAt1_iff]

/-- Free trace variables of `sdAt1`. -/
theorem freeTraceVars_sdAt1 (π a : ℕ) : (sdAt1 π a).freeTraceVars = [π] := rfl
/-- Free trace variables of `sdAt2`. -/
theorem freeTraceVars_sdAt2 (π a : ℕ) : (sdAt2 π a).freeTraceVars = [π] := rfl
/-- Free trace variables of `sdApEq`. -/
theorem mem_freeTraceVars_sdApEq {π₁ a₁ π₂ a₂ x : ℕ}
    (hx : x ∈ (sdApEq π₁ a₁ π₂ a₂).freeTraceVars) : x = π₁ ∨ x = π₂ := by
  simp only [sdApEq, QFFormula.freeTraceVars_globally, QFFormula.freeTraceVars_iff,
    QFFormula.freeTraceVars_atom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  tauto
/-- Free trace variables of `sdSameIdx`. -/
theorem mem_freeTraceVars_sdSameIdx {π₁ π₂ x : ℕ}
    (hx : x ∈ (sdSameIdx π₁ π₂).freeTraceVars) : x = π₁ ∨ x = π₂ :=
  mem_freeTraceVars_sdApEq hx
/-- Free trace variables of `sdSameBit`. -/
theorem mem_freeTraceVars_sdSameBit {π₁ π₂ x : ℕ}
    (hx : x ∈ (sdSameBit π₁ π₂).freeTraceVars) : x = π₁ ∨ x = π₂ :=
  mem_freeTraceVars_sdApEq hx
/-- Free trace variables of `sdSameLitTag`. -/
theorem mem_freeTraceVars_sdSameLitTag {π₁ π₂ x : ℕ}
    (hx : x ∈ (sdSameLitTag π₁ π₂).freeTraceVars) : x = π₁ ∨ x = π₂ := by
  simp only [sdSameLitTag, QFFormula.freeTraceVars_and, QFFormula.freeTraceVars_iff,
    freeTraceVars_sdAt1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  tauto
/-- Free trace variables of `sdEqVar`. -/
theorem mem_freeTraceVars_sdEqVar {π₁ π₂ x : ℕ}
    (hx : x ∈ (sdEqVar π₁ π₂).freeTraceVars) : x = π₁ ∨ x = π₂ := by
  simp only [sdEqVar, QFFormula.freeTraceVars_and, QFFormula.freeTraceVars_iff,
    freeTraceVars_sdAt1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h
  · exact mem_freeTraceVars_sdSameBit h
  · tauto
/-- Free trace variables of `sdNegVar`. -/
theorem mem_freeTraceVars_sdNegVar {π₁ π₂ x : ℕ}
    (hx : x ∈ (sdNegVar π₁ π₂).freeTraceVars) : x = π₁ ∨ x = π₂ := by
  simp only [sdNegVar, QFFormula.freeTraceVars_and, QFFormula.freeTraceVars_iff,
    QFFormula.freeTraceVars_neg, freeTraceVars_sdAt1, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with h | h
  · exact mem_freeTraceVars_sdSameBit h
  · tauto

/-! ### Bit-Equality and Trace-Family Discrimination -/

/-- Two natural numbers below `2 ^ W` agreeing on all bit positions `< W` are equal. -/
theorem nat_eq_of_testBit_lt {W a b : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W)
    (h : ∀ m < W, a.testBit m = b.testBit m) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < W
  · exact h m hm
  · rw [Nat.testBit_eq_false_of_lt (ha.trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_eq_false_of_lt (hb.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem sdVarTrace_tag_ne {r v : ℕ} {s : Bool} {a : ℕ}
    (ha : a ∈ [sdApEval, sdApGate, sdApOutMap, sdApMatch, sdApBlock]) :
    a ∉ sdVarTrace r v s 1 := by
  simp only [sdVarTrace_apply, ↓reduceIte, Set.mem_ofPred_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> cases s <;> decide

theorem sdEvalTrace_tag_ne {q W idx w : ℕ} {val isInit : Bool} {a : ℕ}
    (ha : a ∈ [sdApVar, sdApGate, sdApOutMap, sdApMatch, sdApBlock]) :
    a ∉ sdEvalTrace q W idx w val isInit 1 := by
  simp only [sdEvalTrace_apply, ↓reduceIte, Set.mem_ofPred_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> cases val <;> cases isInit <;> decide

theorem sdGateTrace_tag_ne {q W g : ℕ} {gate : Op × List ℕ} {a : ℕ}
    (ha : a ∈ [sdApVar, sdApEval, sdApOutMap, sdApMatch, sdApBlock]) :
    a ∉ sdGateTrace q W g gate 1 := by
  simp only [sdGateTrace_apply, ↓reduceIte, Set.mem_ofPred_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    cases gate.1 with | const b => cases b <;> decide | _ => decide

theorem sdOutMapTrace_tag_ne {r W j m oWire : ℕ} {a : ℕ}
    (hj : j < 3) (ha : a ∈ [sdApVar, sdApEval, sdApGate, sdApMatch, sdApBlock]) :
    a ∉ sdOutMapTrace r W j m oWire 1 := by
  simp only [sdOutMapTrace_apply, ↓reduceIte, Set.mem_ofPred_eq]
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
    · simp only [sdLitAp_eq]; split_ifs <;> decide

theorem sdMatchTrace_tag_ne {q r j k idx v : ℕ} {s : Bool} {a : ℕ}
    (hj : j < 3) (ha : a ∈ [sdApVar, sdApEval, sdApGate, sdApOutMap, sdApBlock]) :
    a ∉ sdMatchTrace q r j k idx v s 1 := by
  simp only [sdMatchTrace_apply, ↓reduceIte, Set.mem_ofPred_eq]
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
    cases s <;> (simp only [sdLitAp_eq, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> decide)

theorem sdBlockTrace_tag_ne {r b : ℕ} {spec : List (Bool × Bool)} {a : ℕ}
    (ha : a ∈ [sdApVar, sdApEval, sdApGate, sdApOutMap, sdApMatch]) :
    a ∉ sdBlockTrace r b spec 1 := by
  simp only [sdBlockTrace_apply, ↓reduceIte, Set.mem_ofPred_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> (split_ifs <;> decide)

theorem sdEvalTrace_mem_at1 (q W idx w : ℕ) (val isInit : Bool) :
    sdApEval ∈ sdEvalTrace q W idx w val isInit 1 ∧
    (sdApVal ∈ sdEvalTrace q W idx w val isInit 1 ↔ val = true) ∧
    (sdApInit ∈ sdEvalTrace q W idx w val isInit 1 ↔ isInit = true) := by
  simp only [sdEvalTrace_apply, ↓reduceIte, Set.mem_ofPred_eq]
  cases val <;> cases isInit <;> decide

theorem sdGateTrace_op_at1 (q W g : ℕ) (gate : Op × List ℕ) :
    sdApGate ∈ sdGateTrace q W g gate 1 ∧
    (sdApNot ∈ sdGateTrace q W g gate 1 ↔ gate.1 = .not) ∧
    (sdApAnd ∈ sdGateTrace q W g gate 1 ↔ gate.1 = .and) ∧
    (sdApOr ∈ sdGateTrace q W g gate 1 ↔ gate.1 = .or) := by
  simp only [sdGateTrace_apply, ↓reduceIte, Set.mem_ofPred_eq]
  cases gate.1 with
  | const b => cases b <;> decide
  | not => decide
  | and => decide
  | or => decide

theorem sdVarTrace_sign_at1 (r v : ℕ) (s : Bool) :
    sdApVar ∈ sdVarTrace r v s 1 ∧
    (sdApSign ∈ sdVarTrace r v s 1 ↔ s = true) := by
  simp only [sdVarTrace_apply, ↓reduceIte, Set.mem_ofPred_eq]
  cases s <;> decide

theorem sdOutMapTrace_at1 (r W j m oWire : ℕ) (hj : j < 3) :
    sdApOutMap ∈ sdOutMapTrace r W j m oWire 1 ∧
    (sdApSignMap ∈ sdOutMapTrace r W j m oWire 1 ↔ m = r) ∧
    (sdApLit0 ∈ sdOutMapTrace r W j m oWire 1 ↔ j = 0) ∧
    (sdApLit1 ∈ sdOutMapTrace r W j m oWire 1 ↔ j = 1) ∧
    (sdApLit2 ∈ sdOutMapTrace r W j m oWire 1 ↔ j = 2) := by
  simp only [sdOutMapTrace_apply, ↓reduceIte, Set.mem_ofPred_eq]
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl <;>
    (by_cases hmr : m = r <;>
      simp only [hmr, ↓reduceIte, sdLitAp_eq, iff_true, iff_false] <;> decide)

private theorem mem_ite_singleton {a b : ℕ} {p : Prop} [Decidable p] :
    a ∈ (if p then [b] else []) ↔ p ∧ a = b := by
  split_ifs with h <;> simp [h]

theorem sdMatchTrace_at1 (q r j k idx v : ℕ) (s : Bool) (hj : j < 3) :
    sdApMatch ∈ sdMatchTrace q r j k idx v s 1 ∧
    (sdApSign ∈ sdMatchTrace q r j k idx v s 1 ↔ s = true) ∧
    (sdApLast ∈ sdMatchTrace q r j k idx v s 1 ↔ k = r) ∧
    (sdApDone ∈ sdMatchTrace q r j k idx v s 1 ↔ k = r + 1) ∧
    (sdApLit0 ∈ sdMatchTrace q r j k idx v s 1 ↔ j = 0) ∧
    (sdApLit1 ∈ sdMatchTrace q r j k idx v s 1 ↔ j = 1) ∧
    (sdApLit2 ∈ sdMatchTrace q r j k idx v s 1 ↔ j = 2) := by
  simp only [sdMatchTrace_apply, ↓reduceIte, Set.mem_ofPred_eq]
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl <;> cases s <;>
    · by_cases hkr : k = r
      · subst hkr
        have hkr1 : ¬(k = k + 1) := by omega
        simp only [↓reduceIte, hkr1, Bool.false_eq_true, sdLitAp_eq, iff_true, iff_false]
        decide
      · by_cases hkr1 : k = r + 1
        · subst hkr1
          simp only [hkr, ↓reduceIte, Bool.false_eq_true, sdLitAp_eq, iff_true, iff_false]
          decide
        · simp only [hkr, hkr1, ↓reduceIte, Bool.false_eq_true, sdLitAp_eq, iff_true, iff_false]
          decide

theorem sdBlockTrace_at1 (r b : ℕ) (spec : List (Bool × Bool)) :
    sdApBlock ∈ sdBlockTrace r b spec 1 ∧
    (sdApBlockIdx ∈ sdBlockTrace r b spec 1 ↔ b = 0) := by
  simp only [sdBlockTrace_apply, ↓reduceIte, Set.mem_ofPred_eq]
  by_cases hb : b = 0 <;> simp only [hb, ↓reduceIte, iff_true, iff_false] <;> decide

theorem sdEvalTrace_mem_idx (q W idx w : ℕ) (val isInit : Bool) (n : ℕ) :
    sdApIdx ∈ sdEvalTrace q W idx w val isInit n ↔
      2 ≤ n ∧ n < q + 2 ∧ idx.testBit (n - 2) = true := by
  simp only [sdEvalTrace_apply]
  by_cases hn1 : n = 1
  · subst hn1
    have h2 : ¬(2 ≤ (1 : ℕ)) := by omega
    simp only [↓reduceIte, Set.mem_ofPred_eq, h2, false_and, iff_false]
    cases val <;> cases isInit <;> decide
  · by_cases hnr : 2 ≤ n ∧ n < max q W + 2
    · have hne : sdApIdx ≠ sdApWire := by decide
      simp only [hn1, ↓reduceIte, hnr, and_self, Set.mem_ofPred_eq, List.mem_append,
        mem_ite_singleton, hne, and_true, and_false, or_false]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨trivial, by omega, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
    · simp only [hn1, ↓reduceIte, hnr, Set.mem_empty_iff_false, false_iff]
      omega

theorem sdEvalTrace_mem_wire (q W idx w : ℕ) (val isInit : Bool) (n : ℕ) :
    sdApWire ∈ sdEvalTrace q W idx w val isInit n ↔
      2 ≤ n ∧ n < W + 2 ∧ (w + 1).testBit (n - 2) = true := by
  simp only [sdEvalTrace_apply]
  by_cases hn1 : n = 1
  · subst hn1
    have h2 : ¬(2 ≤ (1 : ℕ)) := by omega
    simp only [↓reduceIte, Set.mem_ofPred_eq, h2, false_and, iff_false]
    cases val <;> cases isInit <;> decide
  · by_cases hnr : 2 ≤ n ∧ n < max q W + 2
    · have hne : sdApWire ≠ sdApIdx := by decide
      simp only [hn1, ↓reduceIte, hnr, and_self, Set.mem_ofPred_eq, List.mem_append,
        mem_ite_singleton, hne, and_true, and_false, false_or]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨trivial, by omega, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
    · simp only [hn1, ↓reduceIte, hnr, Set.mem_empty_iff_false, false_iff]
      omega

theorem sdGateTrace_mem_wires (q W g : ℕ) (gate : Op × List ℕ) (n : ℕ) :
    (sdApOut ∈ sdGateTrace q W g gate n ↔
      2 ≤ n ∧ n < W + 2 ∧ (q + g + 1).testBit (n - 2) = true) ∧
    (sdApIn1 ∈ sdGateTrace q W g gate n ↔
      2 ≤ n ∧ n < W + 2 ∧ (gate.2.getD 0 0 + 1).testBit (n - 2) = true) ∧
    (sdApIn2 ∈ sdGateTrace q W g gate n ↔
      2 ≤ n ∧ n < W + 2 ∧ (gate.2.getD 1 0 + 1).testBit (n - 2) = true) := by
  simp only [sdGateTrace_apply]
  by_cases hn1 : n = 1
  · subst hn1
    have h2 : ¬(2 ≤ (1 : ℕ)) := by omega
    simp only [↓reduceIte, Set.mem_ofPred_eq, h2, false_and, iff_false]
    cases gate.1 with | const b => cases b <;> decide | _ => decide
  · by_cases hnr : 2 ≤ n ∧ n < W + 2
    · simp only [hn1, ↓reduceIte, hnr, and_self, Set.mem_ofPred_eq, List.mem_append, true_and]
      have h12 : sdApOut ≠ sdApIn1 := by decide
      have h13 : sdApOut ≠ sdApIn2 := by decide
      have h23 : sdApIn1 ≠ sdApIn2 := by decide
      cases (q + g + 1).testBit (n - 2) <;>
        cases (gate.2.getD 0 0 + 1).testBit (n - 2) <;>
        cases (gate.2.getD 1 0 + 1).testBit (n - 2) <;>
        simp [h12, h13, h23, h12.symm, h13.symm, h23.symm]
    · simp only [hn1, ↓reduceIte, hnr, Set.mem_empty_iff_false, false_iff]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ hnr ⟨h1, h2⟩, fun ⟨h1, h2, _⟩ ↦ hnr ⟨h1, h2⟩,
        fun ⟨h1, h2, _⟩ ↦ hnr ⟨h1, h2⟩⟩

theorem sdOutMapTrace_mem_wire_pos (r W j m oWire : ℕ) (hj : j < 3) (n : ℕ) :
    (sdApWire ∈ sdOutMapTrace r W j m oWire n ↔
      2 ≤ n ∧ n < W + 2 ∧ (oWire + 1).testBit (n - 2) = true) ∧
    (sdApPos ∈ sdOutMapTrace r W j m oWire n ↔ m < r ∧ n = m + 2) := by
  simp only [sdOutMapTrace_apply]
  by_cases hn1 : n = 1
  · subst hn1
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    have h2 : ¬(2 ≤ (1 : ℕ)) := by omega
    have hm2 : ¬(1 = m + 2) := by omega
    rcases hj' with rfl | rfl | rfl <;>
      · simp only [↓reduceIte, Set.mem_ofPred_eq, sdLitAp_eq, h2, hm2, false_and, and_false,
          iff_false]
        constructor <;> (split_ifs <;> decide)
  · by_cases hnr : 2 ≤ n ∧ n < max W r + 2
    · have hne : sdApWire ≠ sdApPos := by decide
      simp only [hn1, ↓reduceIte, hnr, and_self, Set.mem_ofPred_eq, List.mem_append,
        mem_ite_singleton, hne, hne.symm, and_true, and_false, or_false, false_or]
      exact ⟨⟨fun ⟨h1, h2⟩ ↦ ⟨trivial, by omega, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨by omega, h2⟩⟩,
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩⟩
    · simp only [hn1, ↓reduceIte, hnr, Set.mem_empty_iff_false, false_iff]
      constructor <;> omega

theorem sdMatchTrace_mem_aps (q r j k idx v : ℕ) (s : Bool) (hj : j < 3) (n : ℕ) :
    (sdApIdx ∈ sdMatchTrace q r j k idx v s n ↔
      2 ≤ n ∧ n < q + 2 ∧ idx.testBit (n - 2) = true) ∧
    (sdApBit ∈ sdMatchTrace q r j k idx v s n ↔
      2 ≤ n ∧ n < r + 2 ∧ v.testBit (n - 2) = true) ∧
    (sdApStep ∈ sdMatchTrace q r j k idx v s n ↔ k ≤ r ∧ n = k + 2) := by
  simp only [sdMatchTrace_apply]
  by_cases hn1 : n = 1
  · subst hn1
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    have h2 : ¬(2 ≤ (1 : ℕ)) := by omega
    have hk2 : ¬(1 = k + 2) := by omega
    rcases hj' with rfl | rfl | rfl <;> cases s <;>
      · simp only [↓reduceIte, Set.mem_ofPred_eq, sdLitAp_eq, Bool.false_eq_true, h2, hk2,
          false_and, and_false, iff_false]
        refine ⟨?_, ?_, ?_⟩ <;> (split_ifs <;> decide)
  · by_cases hnr : 2 ≤ n ∧ n < max q (r + 1) + 2
    · have h12 : sdApIdx ≠ sdApBit := by decide
      have h13 : sdApIdx ≠ sdApStep := by decide
      have h23 : sdApBit ≠ sdApStep := by decide
      simp only [hn1, ↓reduceIte, hnr, and_self, Set.mem_ofPred_eq, List.mem_append,
        mem_ite_singleton, h12, h13, h23, h12.symm, h13.symm, h23.symm,
        and_true, and_false, or_false, false_or]
      exact ⟨⟨fun ⟨h1, h2⟩ ↦ ⟨trivial, by omega, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨by omega, h2⟩⟩,
        ⟨fun ⟨h1, h2⟩ ↦ ⟨trivial, by omega, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨by omega, h2⟩⟩,
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩⟩
    · simp only [hn1, ↓reduceIte, hnr, Set.mem_empty_iff_false, false_iff]
      refine ⟨by omega, by omega, by omega⟩

theorem sdVarTrace_mem_bit (r v : ℕ) (s : Bool) (n : ℕ) :
    sdApBit ∈ sdVarTrace r v s n ↔ 2 ≤ n ∧ n < r + 2 ∧ v.testBit (n - 2) = true := by
  simp only [sdVarTrace_apply]
  by_cases hn1 : n = 1
  · subst hn1
    have h2 : ¬(2 ≤ (1 : ℕ)) := by omega
    simp only [↓reduceIte, Set.mem_ofPred_eq, h2, false_and, iff_false]
    cases s <;> decide
  · by_cases hnr : 2 ≤ n ∧ n < r + 2
    · simp only [hn1, ↓reduceIte, hnr, and_self, true_and]
      cases v.testBit (n - 2) <;> simp
    · simp only [hn1, ↓reduceIte, hnr, Set.mem_empty_iff_false, false_iff]
      intro ⟨h1, h2, _⟩; exact hnr ⟨h1, h2⟩

theorem sdBlockTrace_mem_aps (r b : ℕ) (spec : List (Bool × Bool)) (n : ℕ) :
    (sdApBlockIdx ∈ sdBlockTrace r b spec n ↔ n = b + 1) ∧
    (sdApMask ∈ sdBlockTrace r b spec n ↔
      2 ≤ n ∧ n < r + 2 ∧ (spec.getD (n - 2) (false, false)).1 = true) ∧
    (sdApBit ∈ sdBlockTrace r b spec n ↔
      2 ≤ n ∧ n < r + 2 ∧ (spec.getD (n - 2) (false, false)).2 = true) := by
  simp only [sdBlockTrace_apply]
  by_cases hn1 : n = 1
  · subst hn1
    have h2 : ¬(2 ≤ (1 : ℕ)) := by omega
    refine ⟨?_, ?_, ?_⟩
    · by_cases hb : b = 0
      · subst hb; simp only [↓reduceIte, Set.mem_ofPred_eq, iff_true]; decide
      · have hne : (1 : ℕ) ≠ b + 1 := by omega
        simp only [hb, hne, ↓reduceIte, Set.mem_ofPred_eq, iff_false]; decide
    · simp only [↓reduceIte, Set.mem_ofPred_eq, h2, false_and, iff_false]
      split_ifs <;> decide
    · simp only [↓reduceIte, Set.mem_ofPred_eq, h2, false_and, iff_false]
      split_ifs <;> decide
  · by_cases hnr : 2 ≤ n ∧ n < max (b + 1) (r + 1) + 1
    · have h12 : sdApBlockIdx ≠ sdApMask := by decide
      have h13 : sdApBlockIdx ≠ sdApBit := by decide
      have h23 : sdApMask ≠ sdApBit := by decide
      simp only [hn1, ↓reduceIte, hnr, and_self, Set.mem_ofPred_eq, List.mem_append,
        mem_ite_singleton, h12, h13, h23, h12.symm, h13.symm, h23.symm,
        and_true, and_false, or_false, false_or]
      exact ⟨⟨fun h ↦ by omega, fun h ↦ by omega⟩,
        ⟨fun ⟨h1, h2⟩ ↦ ⟨trivial, by omega, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨by omega, h2⟩⟩,
        ⟨fun ⟨h1, h2⟩ ↦ ⟨trivial, by omega, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨by omega, h2⟩⟩⟩
    · simp only [hn1, ↓reduceIte, hnr, Set.mem_empty_iff_false, false_iff]
      refine ⟨by omega, by omega, by omega⟩

/-! ### Circuit Wire-Value Helpers and Trace-Set Discrimination -/

/-- Value of wire `w` when evaluating circuit `c` on the low `q` bits of `idx`. -/
@[expose]
def sdValOf {q m : ℕ} (c : Circuit signature q m) (idx w : ℕ) : Bool :=
  (evalCode interpretation false (List.ofFn fun i : Fin q ↦ idx.testBit i) c.code.1).getD w false

theorem sdValOf_lt_q {q m : ℕ} (c : Circuit signature q m) (idx : ℕ) {w : ℕ} (hw : w < q) :
    sdValOf c idx w = idx.testBit w := by
  simp only [sdValOf]
  rw [getD_evalCode_of_lt _ _ _ _ (by simp [hw])]
  simp [List.getD_eq_getElem?_getD, hw]

theorem sdValOf_gate {q m : ℕ} (c : Circuit signature q m) (idx : ℕ) {g : ℕ}
    (hg : g < c.code.1.length) :
    let gate := c.code.1[g]'hg
    sdValOf c idx (q + g) =
      match gate.1 with
      | .const b => b
      | .not => !sdValOf c idx (gate.2.getD 0 0)
      | .and => sdValOf c idx (gate.2.getD 0 0) && sdValOf c idx (gate.2.getD 1 0)
      | .or => sdValOf c idx (gate.2.getD 0 0) || sdValOf c idx (gate.2.getD 1 0) := by
  have hcode : Program.IsCodeFrom signature q 0 c.code.1 :=
    Program.isSome_ofCode_iff.mp (by simp [Circuit.code])
  have hlen : (List.ofFn fun i : Fin q ↦ idx.testBit i).length = q := by simp
  have hg' : c.code.1[g]? = some (c.code.1[g]'hg) := List.getElem?_eq_getElem hg
  have hev := getD_evalCode interpretation false (List.ofFn fun i : Fin q ↦ idx.testBit i)
    (hlen.symm ▸ hcode) hg'
  simp only [sdValOf, hlen] at hev ⊢
  rw [hev]
  have harity := (hcode.getElem g hg).1
  have hinterp_not : ∀ f : Fin 1 → Bool, interpretation .not f = !f 0 := fun _ ↦ rfl
  have hinterp_and : ∀ f : Fin 2 → Bool, interpretation .and f = (f 0 && f 1) := fun _ ↦ rfl
  have hinterp_or : ∀ f : Fin 2 → Bool, interpretation .or f = (f 0 || f 1) := fun _ ↦ rfl
  cases hop : (c.code.1[g]'hg).1 with
  | const b => rfl
  | not =>
    rw [hop] at harity
    have harity' : (c.code.1[g]'hg).2.length = 1 := harity
    rw [hinterp_not]
    simp only [Fin.val_zero]
    rw [List.getD_eq_getElem?_getD]
    rcases h0 : (c.code.1[g]'hg).2[0]? with _ | w0
    · exfalso; rw [List.getElem?_eq_none_iff] at h0; omega
    · simp [h0]
  | and =>
    rw [hop] at harity
    have harity' : (c.code.1[g]'hg).2.length = 2 := harity
    rw [hinterp_and]
    simp only [Fin.val_zero, Fin.val_one]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rcases h0 : (c.code.1[g]'hg).2[0]? with _ | w0
    · exfalso; rw [List.getElem?_eq_none_iff] at h0; omega
    · rcases h1 : (c.code.1[g]'hg).2[1]? with _ | w1
      · exfalso; rw [List.getElem?_eq_none_iff] at h1; omega
      · simp [h1]
  | or =>
    rw [hop] at harity
    have harity' : (c.code.1[g]'hg).2.length = 2 := harity
    rw [hinterp_or]
    simp only [Fin.val_zero, Fin.val_one]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rcases h0 : (c.code.1[g]'hg).2[0]? with _ | w0
    · exfalso; rw [List.getElem?_eq_none_iff] at h0; omega
    · rcases h1 : (c.code.1[g]'hg).2[1]? with _ | w1
      · exfalso; rw [List.getElem?_eq_none_iff] at h1; omega
      · simp [h1]

theorem sd_output_lt {q m : ℕ} (c : Circuit signature q m) {o : ℕ} (ho : o < m) :
    c.code.2.getD o 0 < q + c.code.1.length := by
  simp only [Circuit.code, List.getD_eq_getElem?_getD, List.getElem?_ofFn, ho,
    ↓reduceDIte, Option.getD_some]
  rw [Program.length_code]
  exact Wire.toNat_lt _

theorem sdValOf_output {q m : ℕ} (c : Circuit signature q m) (idx : ℕ) {o : ℕ} (ho : o < m) :
    sdValOf c idx (c.code.2.getD o 0) =
      c.eval interpretation (fun i : Fin q ↦ idx.testBit i) ⟨o, ho⟩ := by
  simp only [sdValOf, Circuit.code, List.getD_eq_getElem?_getD, List.getElem?_ofFn, ho,
    ↓reduceDIte, Option.getD_some]
  exact (Circuit.eval_eq_getD c interpretation false _ ⟨o, ho⟩).symm

theorem sd_traces_var_iff {q r : ℕ} {code : List (Op × List ℕ) × List ℕ} {withMatch : Bool}
    {blocks : List (List (Bool × Bool))} {t : Trace}
    (ht : t ∈ (succinctDAG q r code withMatch blocks).traces) :
    sdApVar ∈ t 1 ↔ ∃ v < 2 ^ r, ∃ s : Bool, t = sdVarTrace r v s := by
  rw [mem_traces_succinctDAG_iff] at ht
  constructor
  · intro hv
    rcases ht with h | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨j, hj, _, _, rfl⟩ |
      ⟨_, j, hj, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact h
    · exact absurd hv (sdEvalTrace_tag_ne (by simp))
    · exact absurd hv (sdGateTrace_tag_ne (by simp))
    · exact absurd hv (sdOutMapTrace_tag_ne hj (by simp))
    · exact absurd hv (sdMatchTrace_tag_ne hj (by simp))
    · exact absurd hv (sdBlockTrace_tag_ne (by simp))
  · rintro ⟨v, _, s, rfl⟩
    exact (sdVarTrace_sign_at1 _ _ _).1

theorem sd_traces_eval_iff {q r : ℕ} {code : List (Op × List ℕ) × List ℕ} {withMatch : Bool}
    {blocks : List (List (Bool × Bool))} {t : Trace}
    (ht : t ∈ (succinctDAG q r code withMatch blocks).traces) :
    sdApEval ∈ t 1 ↔
      ∃ idx < 2 ^ q, ∃ w < q + code.1.length, ∃ val : Bool,
        t = sdEvalTrace q (wireWidth q code.1.length) idx w val
          (evalIsInit q code.1 idx w val) := by
  rw [mem_traces_succinctDAG_iff] at ht
  constructor
  · intro hev
    rcases ht with ⟨_, _, _, rfl⟩ | h | ⟨_, _, rfl⟩ | ⟨j, hj, _, _, rfl⟩ |
      ⟨_, j, hj, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact absurd hev (sdVarTrace_tag_ne (by simp))
    · exact h
    · exact absurd hev (sdGateTrace_tag_ne (by simp))
    · exact absurd hev (sdOutMapTrace_tag_ne hj (by simp))
    · exact absurd hev (sdMatchTrace_tag_ne hj (by simp))
    · exact absurd hev (sdBlockTrace_tag_ne (by simp))
  · rintro ⟨_, _, _, _, _, rfl⟩
    exact (sdEvalTrace_mem_at1 _ _ _ _ _ _).1

theorem sd_traces_gate_iff {q r : ℕ} {code : List (Op × List ℕ) × List ℕ} {withMatch : Bool}
    {blocks : List (List (Bool × Bool))} {t : Trace}
    (ht : t ∈ (succinctDAG q r code withMatch blocks).traces) :
    sdApGate ∈ t 1 ↔
      ∃ (g : ℕ) (hg : g < code.1.length),
        t = sdGateTrace q (wireWidth q code.1.length) g code.1[g] := by
  rw [mem_traces_succinctDAG_iff] at ht
  constructor
  · intro hg
    rcases ht with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | h | ⟨j, hj, _, _, rfl⟩ |
      ⟨_, j, hj, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact absurd hg (sdVarTrace_tag_ne (by simp))
    · exact absurd hg (sdEvalTrace_tag_ne (by simp))
    · exact h
    · exact absurd hg (sdOutMapTrace_tag_ne hj (by simp))
    · exact absurd hg (sdMatchTrace_tag_ne hj (by simp))
    · exact absurd hg (sdBlockTrace_tag_ne (by simp))
  · rintro ⟨_, _, rfl⟩
    exact (sdGateTrace_op_at1 _ _ _ _).1

theorem sd_traces_outMap_iff {q r : ℕ} {code : List (Op × List ℕ) × List ℕ} {withMatch : Bool}
    {blocks : List (List (Bool × Bool))} {t : Trace}
    (ht : t ∈ (succinctDAG q r code withMatch blocks).traces) :
    sdApOutMap ∈ t 1 ↔
      ∃ j < 3, ∃ m ≤ r,
        t = sdOutMapTrace r (wireWidth q code.1.length) j m (code.2.getD (j * (r + 1) + m) 0) := by
  rw [mem_traces_succinctDAG_iff] at ht
  constructor
  · intro hom
    rcases ht with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | h |
      ⟨_, j, hj, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact absurd hom (sdVarTrace_tag_ne (by simp))
    · exact absurd hom (sdEvalTrace_tag_ne (by simp))
    · exact absurd hom (sdGateTrace_tag_ne (by simp))
    · exact h
    · exact absurd hom (sdMatchTrace_tag_ne hj (by simp))
    · exact absurd hom (sdBlockTrace_tag_ne (by simp))
  · rintro ⟨_, hj, _, _, rfl⟩
    exact (sdOutMapTrace_at1 _ _ _ _ _ hj).1

theorem sd_traces_match_iff {q r : ℕ} {code : List (Op × List ℕ) × List ℕ} {withMatch : Bool}
    {blocks : List (List (Bool × Bool))} {t : Trace}
    (ht : t ∈ (succinctDAG q r code withMatch blocks).traces) :
    sdApMatch ∈ t 1 ↔
      withMatch = true ∧
      ∃ j < 3, ∃ k ≤ r + 1, ∃ idx < 2 ^ q, ∃ v < 2 ^ r, ∃ s : Bool,
        t = sdMatchTrace q r j k idx v s := by
  rw [mem_traces_succinctDAG_iff] at ht
  constructor
  · intro hm
    rcases ht with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨j, hj, _, _, rfl⟩ |
      h | ⟨_, _, rfl⟩
    · exact absurd hm (sdVarTrace_tag_ne (by simp))
    · exact absurd hm (sdEvalTrace_tag_ne (by simp))
    · exact absurd hm (sdGateTrace_tag_ne (by simp))
    · exact absurd hm (sdOutMapTrace_tag_ne hj (by simp))
    · exact h
    · exact absurd hm (sdBlockTrace_tag_ne (by simp))
  · rintro ⟨_, _, hj, _, _, _, _, _, _, _, rfl⟩
    exact (sdMatchTrace_at1 _ _ _ _ _ _ _ hj).1

theorem sd_traces_block_iff {q r : ℕ} {code : List (Op × List ℕ) × List ℕ} {withMatch : Bool}
    {blocks : List (List (Bool × Bool))} {t : Trace}
    (ht : t ∈ (succinctDAG q r code withMatch blocks).traces) :
    sdApBlock ∈ t 1 ↔
      ∃ (b : ℕ) (hb : b < blocks.length), t = sdBlockTrace r b blocks[b] := by
  rw [mem_traces_succinctDAG_iff] at ht
  constructor
  · intro hb
    rcases ht with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨j, hj, _, _, rfl⟩ |
      ⟨_, j, hj, _, _, _, _, _, _, _, rfl⟩ | h
    · exact absurd hb (sdVarTrace_tag_ne (by simp))
    · exact absurd hb (sdEvalTrace_tag_ne (by simp))
    · exact absurd hb (sdGateTrace_tag_ne (by simp))
    · exact absurd hb (sdOutMapTrace_tag_ne hj (by simp))
    · exact absurd hb (sdMatchTrace_tag_ne hj (by simp))
    · exact h
  · rintro ⟨_, _, rfl⟩
    exact (sdBlockTrace_at1 _ _ _).1

end Papers.arxiv_2601_12361
