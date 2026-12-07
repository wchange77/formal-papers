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

public import Papers.arxiv_2601_12361.CombinedHyper2Upper
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixpoint Rule Evaluation and Closedness for Combined Complexity (Section 7)

This module proves that `MCFixpointTreeCombined` belongs to `PSPACE` in the combined size of the
tree-shaped Kripke structure `K` and Fixpoint Hyper²LTL_fp formula `φ` (the upper-bound half of
**Theorem `proofs:pspacecomplete:fpfp`**, `main.tex:865-867`).

Because a fixpoint rule `(∀ π₁ ∈ X₁. ... ∀ π_r ∈ X_r. ψ_step → π_M ▷ X)` may have non-constant
binder arity `r` in combined complexity, we evaluate least fixpoints via an alternating polynomial-
time game (`AP = PSPACE`) directly characterizing `A = fixpointLfp` by closure and minimality:
the existential player proposes a bitmask `A`, and the universal player either continues into the
body, challenges closure of `A` on a rule instance, or proposes a mask `B` for which the
existential player must exhibit either `A ⊆ B` (tested via exact semantic stuttering-trace
equality `finTraceEqBool`) or a rule witness refuting closure of `B`.

## Main definitions

* `apSetEqBool`, `finTraceEqBool`, `memMaskFin`, `subsetMask`: exact semantic trace equality and
  bitmask inclusion tests on finite stuttering traces.
* `fpFormulaClosedBool`: polynomial-time checker for `FpFormula.Closed`.
* `fpEvalRuleFrom`, `fpGameStep`, `fpTreeGameEval`: polynomial-time alternating game verifier
  for `MCFixpointTreeCombined`.

## Main results

* `mcFixpointTreeCombined_mem_PSPACE`: `MCFixpointTreeCombined ∈ PSPACE` in combined input
  `(K, φ)`.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Exact Semantic Stuttering-Trace Equality and Bitmask Inclusion -/

/-- Boolean extensional equality of two lists of atomic propositions. -/
@[expose]
def apSetEqBool (l₁ l₂ : List ℕ) : Bool :=
  l₁.all (fun a ↦ l₂.any fun b ↦ decide (a = b)) &&
  l₂.all (fun a ↦ l₁.any fun b ↦ decide (a = b))

theorem apSetEqBool_eq_true_iff (l₁ l₂ : List ℕ) :
    apSetEqBool l₁ l₂ = true ↔ ∀ a, a ∈ l₁ ↔ a ∈ l₂ := by
  simp only [apSetEqBool, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩ a
    exact ⟨fun ha ↦ by obtain ⟨b, hb, rfl⟩ := h1 a ha; exact hb,
      fun ha ↦ by obtain ⟨b, hb, rfl⟩ := h2 a ha; exact hb⟩
  · intro h
    exact ⟨fun a ha ↦ ⟨a, (h a).mp ha, rfl⟩, fun a ha ↦ ⟨a, (h a).mpr ha, rfl⟩⟩

/-- Exact semantic equality test for two finite stuttering traces: returns `true` iff
`w₁.toTrace = w₂.toTrace`. -/
@[expose]
def finTraceEqBool (w₁ w₂ : FinTrace) : Bool :=
  (List.range (w₁.length + w₂.length + 1)).all fun t ↦
    apSetEqBool (w₁.getD (min t (w₁.length - 1)) []) (w₂.getD (min t (w₂.length - 1)) [])

theorem finTraceEqBool_eq_true_iff (w₁ w₂ : FinTrace) :
    finTraceEqBool w₁ w₂ = true ↔ w₁.toTrace = w₂.toTrace := by
  simp only [finTraceEqBool, List.all_eq_true, List.mem_range, apSetEqBool_eq_true_iff]
  constructor
  · intro h
    funext t
    ext a
    let L := w₁.length + w₂.length
    by_cases ht : t ≤ L
    · exact h t (by omega) a
    · have h1 := w₁.toTrace_eq_at_bound (by omega : w₁.length ≤ L + 1) (by omega : L ≤ t)
      have h2 := w₂.toTrace_eq_at_bound (by omega : w₂.length ≤ L + 1) (by omega : L ≤ t)
      have hL : w₁.toTrace L = w₂.toTrace L := by
        ext x; exact h L (by omega) x
      rw [h1, h2, hL]
  · intro heq t _ a
    have ht := congrArg (fun tr : Trace ↦ a ∈ tr t) heq
    simpa only [FinTrace.mem_toTrace_iff] using iff_of_eq ht

/-- Check whether the infinite trace `w.toTrace` belongs to `setOfMask T mask`. -/
@[expose]
def memMaskFin (T : List FinTrace) (mask : List Bool) (w : FinTrace) : Bool :=
  (List.range T.length).any fun j ↦ mask.getD j false && finTraceEqBool (T.getD j []) w

theorem memMaskFin_eq_true_iff (T : List FinTrace) (mask : List Bool) (w : FinTrace) :
    memMaskFin T mask w = true ↔ w.toTrace ∈ setOfMask T mask := by
  simp only [memMaskFin, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    finTraceEqBool_eq_true_iff, mem_setOfMask_iff]
  exact exists_congr fun j ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- Check whether `setOfMask T m₁ ⊆ setOfMask T m₂`. -/
@[expose]
def subsetMask (T : List FinTrace) (m₁ m₂ : List Bool) : Bool :=
  (List.range T.length).all fun j ↦ !(m₁.getD j false) || memMaskFin T m₂ (T.getD j [])

theorem subsetMask_eq_true_iff (T : List FinTrace) (m₁ m₂ : List Bool) :
    subsetMask T m₁ m₂ = true ↔ setOfMask T m₁ ⊆ setOfMask T m₂ := by
  simp only [subsetMask, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    memMaskFin_eq_true_iff]
  constructor
  · rintro h t ⟨j, hj, hm1, rfl⟩
    rcases h j hj with hfalse | hmem
    · rw [hm1] at hfalse; cases hfalse
    · exact hmem
  · intro hsub j hj
    by_cases hm1 : m₁.getD j false = true
    · exact Or.inr (hsub ⟨j, hj, hm1, rfl⟩)
    · exact Or.inl (Bool.eq_false_iff.mpr hm1)

private theorem computableInPolyTime_apSetEqBool :
    ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ apSetEqBool p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  let encL := encList encNat
  have h1 := ComputableInPolyTime.fst encL encL
  have h2 := ComputableInPolyTime.snd encL encL
  have hsub : ∀ (f g : List ℕ × List ℕ → List ℕ),
      ComputableInPolyTime f (encPair encL encL) encL →
      ComputableInPolyTime g (encPair encL encL) encL →
      ComputableInPolyTime (fun p ↦ (f p).all fun a ↦ (g p).any fun b ↦ decide (a = b))
        (encPair encL encL) encBool := by
    intro f g hf hg
    refine ComputableInPolyTime.allWithInput hf ?_
    have hP := ComputableInPolyTime.fst (encPair encL encL) encNat
    have hA := ComputableInPolyTime.snd (encPair encL encL) encNat
    refine ComputableInPolyTime.anyWithInput (hg.comp hP) ?_
    exact ComputableInPolyTime.decide_eq'
      (hA.comp (ComputableInPolyTime.fst (encPair (encPair encL encL) encNat) encNat))
      (ComputableInPolyTime.snd (encPair (encPair encL encL) encNat) encNat)
  exact (ComputableInPolyTime.bool_and' (hsub _ _ h1 h2) (hsub _ _ h2 h1)).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_finTraceEqBool :
    ComputableInPolyTime (fun p : FinTrace × FinTrace ↦ finTraceEqBool p.1 p.2)
      (encPair encFinTrace encFinTrace) encBool := by
  have h1 := ComputableInPolyTime.fst encFinTrace encFinTrace
  have h2 := ComputableInPolyTime.snd encFinTrace encFinTrace
  have hL1 := (ComputableInPolyTime.length_list (encList encNat)).comp h1
  have hL2 := (ComputableInPolyTime.length_list (encList encNat)).comp h2
  have hBound := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hL1 hL2) (ComputableInPolyTime.const 1)
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hBound) ?_
  have hP := ComputableInPolyTime.fst (encPair encFinTrace encFinTrace) encUnary
  have hT := ComputableInPolyTime.snd (encPair encFinTrace encFinTrace) encUnary
  have hIdx1 := ComputableInPolyTime.unary_min' hT
    (ComputableInPolyTime.unary_sub' (hL1.comp hP) (ComputableInPolyTime.const 1))
  have hIdx2 := ComputableInPolyTime.unary_min' hT
    (ComputableInPolyTime.unary_sub' (hL2.comp hP) (ComputableInPolyTime.const 1))
  have hAt1 := ComputableInPolyTime.listGetDWithInput (h1.comp hP) hIdx1 []
  have hAt2 := ComputableInPolyTime.listGetDWithInput (h2.comp hP) hIdx2 []
  exact (computableInPolyTime_apSetEqBool.comp (hAt1.prod hAt2)).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_memMaskFin :
    ComputableInPolyTime
      (fun p : (List FinTrace × List Bool) × FinTrace ↦ memMaskFin p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encFinTrace) encBits) encFinTrace) encBool := by
  let encTM := encPair (encList encFinTrace) encBits
  let encIn := encPair encTM encFinTrace
  have hTM := ComputableInPolyTime.fst encTM encFinTrace
  have hW := ComputableInPolyTime.snd encTM encFinTrace
  have hT := (ComputableInPolyTime.fst (encList encFinTrace) encBits).comp hTM
  have hM := (ComputableInPolyTime.snd (encList encFinTrace) encBits).comp hTM
  have hRange := ComputableInPolyTime.unary_range'
    ((ComputableInPolyTime.length_list encFinTrace).comp hT)
  refine ComputableInPolyTime.anyWithInput hRange ?_
  have hP := ComputableInPolyTime.fst encIn encUnary
  have hJ := ComputableInPolyTime.snd encIn encUnary
  have hBit := ComputableInPolyTime.bitsGetDWithInput (hM.comp hP) hJ false
  have hTj := ComputableInPolyTime.listGetDWithInput (hT.comp hP) hJ []
  have hEq := computableInPolyTime_finTraceEqBool.comp (hTj.prod (hW.comp hP))
  exact (ComputableInPolyTime.bool_and' hBit hEq).of_enc_eq fun _ ↦ rfl

theorem computableInPolyTime_subsetMask :
    ComputableInPolyTime
      (fun p : (List FinTrace × List Bool) × List Bool ↦ subsetMask p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encFinTrace) encBits) encBits) encBool := by
  let encTM := encPair (encList encFinTrace) encBits
  let encIn := encPair encTM encBits
  have hTM := ComputableInPolyTime.fst encTM encBits
  have hM2 := ComputableInPolyTime.snd encTM encBits
  have hT := (ComputableInPolyTime.fst (encList encFinTrace) encBits).comp hTM
  have hM1 := (ComputableInPolyTime.snd (encList encFinTrace) encBits).comp hTM
  have hRange := ComputableInPolyTime.unary_range'
    ((ComputableInPolyTime.length_list encFinTrace).comp hT)
  refine ComputableInPolyTime.allWithInput hRange ?_
  have hP := ComputableInPolyTime.fst encIn encUnary
  have hJ := ComputableInPolyTime.snd encIn encUnary
  have hNot1 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsGetDWithInput (hM1.comp hP) hJ false)
  have hTj := ComputableInPolyTime.listGetDWithInput (hT.comp hP) hJ []
  have hMem := computableInPolyTime_memMaskFin.comp (((hT.comp hP).prod (hM2.comp hP)).prod hTj)
  exact (ComputableInPolyTime.bool_or' hNot1 hMem).of_enc_eq fun _ ↦ rfl

/-! ### Polynomial-Time Closedness Checker for `FpFormula` -/

/-- Boolean check for `FixpointRule.WellFormed bt bs X r`. -/
@[expose]
def fpRuleWellFormedBool (bt bs : List ℕ) (X : ℕ) (r : FixpointRule) : Bool :=
  decide (r.targetIdx < r.binders.length) &&
  r.binders.all (fun b ↦ decide (b.2 = X) || bs.any (fun s ↦ decide (s = b.2))) &&
  qfTraceClosedBool (bt ++ r.binders.map Prod.fst) r.step.tokens

theorem fpRuleWellFormedBool_eq_true_iff (bt bs : List ℕ) (X : ℕ) (r : FixpointRule) :
    fpRuleWellFormedBool bt bs X r = true ↔ r.WellFormed bt bs X := by
  simp only [fpRuleWellFormedBool, FixpointRule.wellFormed_iff, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true, List.any_eq_true, qfTraceClosedBool_eq_true_iff,
    List.mem_append]
  constructor
  · rintro ⟨⟨ht, hb⟩, hs⟩
    refine ⟨ht, fun b hbm ↦ ?_, hs⟩
    rcases hb b hbm with hX | ⟨s, hs', rfl⟩
    · exact Or.inl hX
    · exact Or.inr hs'
  · rintro ⟨ht, hb, hs⟩
    refine ⟨⟨ht, fun b hbm ↦ ?_⟩, hs⟩
    rcases hb b hbm with hX | hs'
    · exact Or.inl hX
    · exact Or.inr ⟨b.2, hs', rfl⟩

/-- Single fold step for checking `FpFormula.Closed`. -/
@[expose]
def fpFormulaClosedStep (st : (List ℕ × List ℕ) × Bool)
    (item : (ℕ × ℕ × ℕ) × List FixpointRule) : (List ℕ × List ℕ) × Bool :=
  let q := item.1
  if decide (q.1 = 0) then
    let rulesOk := item.2.all (fpRuleWellFormedBool st.1.1 st.1.2 q.2.1)
    ((st.1.1, q.2.1 :: st.1.2), st.2 && rulesOk)
  else
    ((q.2.1 :: st.1.1, st.1.2), st.2 && st.1.2.any (fun s ↦ decide (s = q.2.2)))

/-- Polynomial-time Boolean decision procedure for `FpFormula.Closed`. -/
@[expose]
def fpFormulaClosedBool (φ : FpFormula) : Bool :=
  let res := φ.quantPrefix.foldl fpFormulaClosedStep (([], [globalSetVar]), true)
  res.2 && qfTraceClosedBool res.1.1 φ.matrix.tokens

private theorem fpFormulaClosedStep_foldl_eq (φ : FpFormula) (bt bs : List ℕ) (ok : Bool) :
    ((φ.quantPrefix.foldl fpFormulaClosedStep ((bt, bs), ok)).2 &&
        qfTraceClosedBool (φ.quantPrefix.foldl fpFormulaClosedStep ((bt, bs), ok)).1.1
          φ.matrix.tokens) = true ↔
      ok = true ∧ φ.WellFormedIn bt bs := by
  induction φ generalizing bt bs ok with
  | qf ψ =>
    simp only [FpFormula.quantPrefix_qf, FpFormula.matrix_qf, List.foldl_nil, Bool.and_eq_true,
      qfTraceClosedBool_eq_true_iff, FpFormula.wellFormedIn_qf]
  | fixpoint X rules φ ih =>
    simp only [FpFormula.quantPrefix_fixpoint, FpFormula.matrix_fixpoint, List.foldl_cons,
      fpFormulaClosedStep, decide_true, ↓reduceIte, FpFormula.wellFormedIn_fixpoint]
    rw [ih bt (X :: bs) (ok && rules.all (fpRuleWellFormedBool bt bs X))]
    simp only [Bool.and_eq_true, List.all_eq_true, fpRuleWellFormedBool_eq_true_iff]
    tauto
  | forallTrace π X φ ih =>
    simp only [FpFormula.quantPrefix_forallTrace, FpFormula.matrix_forallTrace, List.foldl_cons,
      fpFormulaClosedStep, show ¬ ((1 : ℕ) = 0) by decide, decide_false, Bool.false_eq_true,
      ↓reduceIte, FpFormula.wellFormedIn_forallTrace]
    rw [ih (π :: bt) bs (ok && bs.any fun s ↦ decide (s = X))]
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hok, s, hs, rfl⟩, hwf⟩; exact ⟨hok, hs, hwf⟩
    · rintro ⟨hok, hs, hwf⟩; exact ⟨⟨hok, X, hs, rfl⟩, hwf⟩
  | existsTrace π X φ ih =>
    simp only [FpFormula.quantPrefix_existsTrace, FpFormula.matrix_existsTrace, List.foldl_cons,
      fpFormulaClosedStep, show ¬ ((2 : ℕ) = 0) by decide, decide_false, Bool.false_eq_true,
      ↓reduceIte, FpFormula.wellFormedIn_existsTrace]
    rw [ih (π :: bt) bs (ok && bs.any fun s ↦ decide (s = X))]
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hok, s, hs, rfl⟩, hwf⟩; exact ⟨hok, hs, hwf⟩
    · rintro ⟨hok, hs, hwf⟩; exact ⟨⟨hok, X, hs, rfl⟩, hwf⟩

theorem fpFormulaClosedBool_eq_true_iff (φ : FpFormula) :
    fpFormulaClosedBool φ = true ↔ φ.Closed := by
  rw [fpFormulaClosedBool, fpFormulaClosedStep_foldl_eq]
  simp only [true_and, FpFormula.closed_iff]

private theorem computableInPolyTime_fpRuleWellFormedBool :
    ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × FixpointRule ↦
        fpRuleWellFormedBool p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encNat) (encList encNat)) encNat) encFixpointRule)
      encBool := by
  let encCtx := encPair (encPair (encList encNat) (encList encNat)) encNat
  let encIn := encPair encCtx encFixpointRule
  let encTok := encPair encNat (encPair encNat encNat)
  have hCtx := ComputableInPolyTime.fst encCtx encFixpointRule
  have hR := ComputableInPolyTime.snd encCtx encFixpointRule
  have hBtBs := (ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat)) encNat).comp
    hCtx
  have hX := (ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat)) encNat).comp
    hCtx
  have hBt := (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp hBtBs
  have hBs := (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp hBtBs
  have hRUnpack : ComputableInPolyTime
      (fun r : FixpointRule ↦ (r.binders, (r.step, r.targetIdx)))
      encFixpointRule
      (encPair (encList (encPair encNat encNat)) (encPair encQFFormula encNat)) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hBinders := ((ComputableInPolyTime.fst (encList (encPair encNat encNat))
    (encPair encQFFormula encNat)).comp hRUnpack).comp hR
  have hST := ((ComputableInPolyTime.snd (encList (encPair encNat encNat))
    (encPair encQFFormula encNat)).comp hRUnpack).comp hR
  have hTokens : ComputableInPolyTime QFFormula.tokens encQFFormula (encList encTok) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hStepToks := (hTokens.comp (ComputableInPolyTime.fst encQFFormula encNat)).comp hST
  have hTarget := (ComputableInPolyTime.snd encQFFormula encNat).comp hST
  have hLenB := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp hBinders)
  have hC1 := ComputableInPolyTime.binary_lt' hTarget hLenB
  have hC2 : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × FixpointRule ↦
        p.2.binders.all fun b ↦ decide (b.2 = p.1.2) || p.1.1.2.any fun s ↦ decide (s = b.2))
      encIn encBool := by
    refine ComputableInPolyTime.allWithInput hBinders ?_
    have hP := ComputableInPolyTime.fst encIn (encPair encNat encNat)
    have hB := ComputableInPolyTime.snd encIn (encPair encNat encNat)
    have hB2 := (ComputableInPolyTime.snd encNat encNat).comp hB
    have hEqX := ComputableInPolyTime.decide_eq' hB2 (hX.comp hP)
    have hInBs : ComputableInPolyTime
        (fun q : ((((List ℕ × List ℕ) × ℕ) × FixpointRule) × (ℕ × ℕ)) ↦
          q.1.1.1.2.any fun s ↦ decide (s = q.2.2))
        (encPair encIn (encPair encNat encNat)) encBool := by
      refine ComputableInPolyTime.anyWithInput (hBs.comp hP) ?_
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.snd (encPair encIn (encPair encNat encNat)) encNat)
        (hB2.comp (ComputableInPolyTime.fst (encPair encIn (encPair encNat encNat)) encNat))
    exact (ComputableInPolyTime.bool_or' hEqX hInBs).of_enc_eq fun _ ↦ rfl
  have hBFirsts : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × ℕ) × FixpointRule ↦ p.2.binders.map Prod.fst)
      encIn (encList encNat) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encNat)).comp hBinders
  have hAllBt := ComputableInPolyTime.listAppend' hBt hBFirsts
  have hC3 := computableInPolyTime_qfTraceClosedBool hAllBt hStepToks
  exact (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hC1 hC2) hC3).of_enc_eq
    fun _ ↦ rfl

theorem computableInPolyTime_fpFormulaClosedBool :
    ComputableInPolyTime fpFormulaClosedBool encFpFormula encBool := by
  let encTok := encPair encNat (encPair encNat encNat)
  let encItem := encPair encTok (encList encFixpointRule)
  let encSt := encPair (encPair (encList encNat) (encList encNat)) encBool
  have hUnpack : ComputableInPolyTime (fun φ : FpFormula ↦ (φ.quantPrefix, φ.matrix))
      encFpFormula (encPair (encList encItem) encQFFormula) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hPref : ComputableInPolyTime FpFormula.quantPrefix encFpFormula (encList encItem) :=
    ((ComputableInPolyTime.fst (encList encItem) encQFFormula).comp hUnpack).of_enc_eq fun _ ↦ rfl
  have hMat : ComputableInPolyTime (fun φ : FpFormula ↦ φ.matrix.tokens)
      encFpFormula (encList encTok) :=
    ((ComputableInPolyTime.of_eq (f := QFFormula.tokens) fun _ ↦ rfl).comp
      ((ComputableInPolyTime.snd (encList encItem) encQFFormula).comp hUnpack)).of_enc_eq
      fun _ ↦ rfl
  have hStep : ComputableInPolyTime
      (fun p : ((Bool × ((List ℕ × List ℕ) × Bool)) × ((ℕ × ℕ × ℕ) × List FixpointRule)) ↦
        fpFormulaClosedStep p.1.2 p.2)
      (encPair (encPair encBool encSt) encItem) encSt := by
    let encS := encPair (encPair encBool encSt) encItem
    have hP1 := ComputableInPolyTime.fst (encPair encBool encSt) encItem
    have hSt := (ComputableInPolyTime.snd encBool encSt).comp hP1
    have hIt := ComputableInPolyTime.snd (encPair encBool encSt) encItem
    have hBtBs := (ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat))
      encBool).comp hSt
    have hOk := (ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat))
      encBool).comp hSt
    have hBt := (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp hBtBs
    have hBs := (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp hBtBs
    have hQ := (ComputableInPolyTime.fst encTok (encList encFixpointRule)).comp hIt
    have hRs := (ComputableInPolyTime.snd encTok (encList encFixpointRule)).comp hIt
    have hTag := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp hQ
    have hV1 := (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hQ)
    have hV2 := (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hQ)
    have hEq0 := ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 0)
    have hRulesOk : ComputableInPolyTime
        (fun p : ((Bool × ((List ℕ × List ℕ) × Bool)) × ((ℕ × ℕ × ℕ) × List FixpointRule)) ↦
          p.2.2.all (fpRuleWellFormedBool p.1.2.1.1 p.1.2.1.2 p.2.1.2.1))
        encS encBool := by
      refine ComputableInPolyTime.allWithInput hRs ?_
      have hA := ComputableInPolyTime.fst encS encFixpointRule
      have hB := ComputableInPolyTime.snd encS encFixpointRule
      exact (computableInPolyTime_fpRuleWellFormedBool.comp
        ((((hBtBs.comp hA).prod (hV1.comp hA))).prod hB)).of_enc_eq fun _ ↦ rfl
    have hInBs : ComputableInPolyTime
        (fun p : ((Bool × ((List ℕ × List ℕ) × Bool)) × ((ℕ × ℕ × ℕ) × List FixpointRule)) ↦
          p.1.2.1.2.any fun s ↦ decide (s = p.2.1.2.2))
        encS encBool := by
      refine ComputableInPolyTime.anyWithInput hBs ?_
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.snd encS encNat)
        (hV2.comp (ComputableInPolyTime.fst encS encNat))
    exact (ComputableInPolyTime.ite hEq0
      ((hBt.prod (ComputableInPolyTime.cons' hV1 hBs)).prod
        (ComputableInPolyTime.bool_and' hOk hRulesOk))
      (((ComputableInPolyTime.cons' hV1 hBt).prod hBs).prod
        (ComputableInPolyTime.bool_and' hOk hInBs))).of_enc_eq fun _ ↦ rfl
  have hFold : ComputableInPolyTime
      (fun φ : FpFormula ↦ φ.quantPrefix.foldl fpFormulaClosedStep (([], [globalSetVar]), true))
      encFpFormula encSt := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encItem) (encL := encList encItem) (encP := encBool) (encB := encSt)
      (par := fun _ : FpFormula ↦ false) (list := FpFormula.quantPrefix)
      (init := fun _ : FpFormula ↦ (([], [globalSetVar]), true))
      (step := fun (_ : Bool) st it ↦ fpFormulaClosedStep st it)
      (ComputableInPolyTime.const false) hPref
      (ComputableInPolyTime.const (([], [globalSetVar]), true)) hStep
      (growth := fun φ ↦ 8 * (encFpFormula φ).length + 16)
      (PolyBounded.of_forall_le 16 1 fun φ ↦ by simp only [pow_one]; omega)
      fun φ st it hit ↦ ?_
    have hq_le : (encNat it.1.2.1).length ≤ (encFpFormula φ).length := by
      have h1 := length_le_encPair_left encNat encNat (it.1.2.1, it.1.2.2)
      have h2 := length_le_encPair_right encNat (encPair encNat encNat) it.1
      have h3 := length_le_encPair_left encTok (encList encFixpointRule) it
      have h4 := length_encElem_le_encList encItem hit
      have h5 := length_le_encPair_left (encList encItem) encQFFormula
        (φ.quantPrefix, φ.matrix)
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
    have hlen_bool : ∀ b : Bool, (encBool b).length = 1 := fun b ↦ by cases b <;> rfl
    rcases st with ⟨⟨bt, bs⟩, ok⟩
    dsimp only [fpFormulaClosedStep]
    split_ifs <;>
      simp only [encSt, length_encPair, length_encList_cons_eq, hlen_bool] <;>
      omega
  have hResOk := (ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat))
    encBool).comp hFold
  have hResBt := (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp
    ((ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat)) encBool).comp hFold)
  exact (ComputableInPolyTime.bool_and' hResOk
    (computableInPolyTime_qfTraceClosedBool hResBt hMat)).of_enc_eq fun _ ↦ rfl

/-! ### Rule-Instance Evaluation in the Alternating Fixpoint Game -/

/-- Maximum binder arity across a list of fixpoint rules. -/
@[expose]
def maxBinders (rules : List FixpointRule) : ℕ :=
  rules.foldl (fun acc r ↦ max acc r.binders.length) 0

theorem binders_length_le_maxBinders {rules : List FixpointRule} {r : FixpointRule}
    (hr : r ∈ rules) : r.binders.length ≤ maxBinders rules := by
  have hgen : ∀ (rs : List FixpointRule) (acc : ℕ),
      (acc ≤ rs.foldl (fun a x ↦ max a x.binders.length) acc) ∧
      (r ∈ rs → r.binders.length ≤ rs.foldl (fun a x ↦ max a x.binders.length) acc) := by
    intro rs
    induction rs with
    | nil => intro acc; exact ⟨le_rfl, fun h ↦ by cases h⟩
    | cons r0 rs ih =>
      intro acc
      simp only [List.foldl_cons]
      have h1 := (ih (max acc r0.binders.length)).1
      refine ⟨(le_max_left _ _).trans h1, fun h ↦ ?_⟩
      rcases List.mem_cons.mp h with rfl | hmem
      · exact (le_max_right _ _).trans h1
      · exact (ih (max acc r0.binders.length)).2 hmem
  exact (hgen rules 0).2 hr

/-- One binder step reading a trace index from `w` at stride `2` starting at
`baseOff + 2 * (j * m) + parity`. -/
@[expose]
def fpBinderStep (T : List FinTrace) (Δ : List (ℕ × List Bool)) (w : List Bool)
    (baseOff parity targetIdx : ℕ)
    (st : (List (ℕ × FinTrace) × FinTrace) × (ℕ × Bool)) (b : ℕ × ℕ) :
    (List (ℕ × FinTrace) × FinTrace) × (ℕ × Bool) :=
  let m := T.length
  let j := st.2.1
  let u := evenBitsFrom w (baseOff + 2 * (j * m) + parity) m
  let idx := firstTrue u
  let ok := decide (idx < m) && (lookupMask Δ b.2).getD idx false
  let tr := T.getD idx []
  let tgt := if decide (j = targetIdx) then tr else st.1.2
  (((b.1, tr) :: st.1.1, tgt), (j + 1, st.2.2 && ok))

/-- Evaluate a single fixpoint rule `r` against binder moves encoded in `w` starting at `baseOff`
with player parity `parity` (`0` for existential, `1` for universal).
Returns `(triggered, target)`. -/
@[expose]
def fpEvalRuleFrom (T : List FinTrace) (ρ : List (ℕ × FinTrace)) (Δ : List (ℕ × List Bool))
    (w : List Bool) (baseOff parity : ℕ) (r : FixpointRule) : Bool × FinTrace :=
  let res := r.binders.foldl (fpBinderStep T Δ w baseOff parity r.targetIdx) ((ρ, []), (0, true))
  (res.2.2 && decide (r.targetIdx < r.binders.length) && evalQFAuto res.1.1 r.step, res.1.2)

/-- Explicit step equation for `fpBinderStep`. -/
theorem fpBinderStep_eq (T : List FinTrace) (Δ : List (ℕ × List Bool)) (w : List Bool)
    (baseOff parity targetIdx : ℕ)
    (st : (List (ℕ × FinTrace) × FinTrace) × (ℕ × Bool)) (b : ℕ × ℕ) :
    fpBinderStep T Δ w baseOff parity targetIdx st b =
      (let m := T.length
       let j := st.2.1
       let u := evenBitsFrom w (baseOff + 2 * (j * m) + parity) m
       let idx := firstTrue u
       let ok := decide (idx < m) && (lookupMask Δ b.2).getD idx false
       let tr := T.getD idx []
       let tgt := if decide (j = targetIdx) then tr else st.1.2
       (((b.1, tr) :: st.1.1, tgt), (j + 1, st.2.2 && ok))) := rfl

private theorem fpBinderStep_take (T : List FinTrace) (Δ : List (ℕ × List Bool))
    (w : List Bool) (baseOff parity targetIdx n : ℕ) (hp : parity ≤ 1)
    (bs : List (ℕ × ℕ)) (st : (List (ℕ × FinTrace) × FinTrace) × (ℕ × Bool))
    (hn : baseOff + 2 * ((st.2.1 + bs.length) * T.length) ≤ n) :
    bs.foldl (fpBinderStep T Δ (w.take n) baseOff parity targetIdx) st =
      bs.foldl (fpBinderStep T Δ w baseOff parity targetIdx) st := by
  induction bs generalizing st with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons] at hn ⊢
    have hmul : (st.2.1 + (bs.length + 1)) * T.length =
        st.2.1 * T.length + T.length + bs.length * T.length := by ring
    have hle : baseOff + 2 * (st.2.1 * T.length) + parity + 2 * T.length ≤ n + 1 := by omega
    have hstep : fpBinderStep T Δ (w.take n) baseOff parity targetIdx st b =
        fpBinderStep T Δ w baseOff parity targetIdx st b := by
      dsimp only [fpBinderStep]
      rw [evenBitsFrom_take hle]
    rw [hstep]
    have hj : (fpBinderStep T Δ w baseOff parity targetIdx st b).2.1 = st.2.1 + 1 := rfl
    exact ih _ (by rw [hj]; have : st.2.1 + 1 + bs.length = st.2.1 + (bs.length + 1) := by omega
                   rw [this]; exact hn)

theorem fpBinderStep_drop (T : List FinTrace) (Δ : List (ℕ × List Bool))
    (w : List Bool) (d baseOff parity targetIdx : ℕ) (bs : List (ℕ × ℕ))
    (st : (List (ℕ × FinTrace) × FinTrace) × (ℕ × Bool)) :
    bs.foldl (fpBinderStep T Δ (w.drop d) baseOff parity targetIdx) st =
      bs.foldl (fpBinderStep T Δ w (d + baseOff) parity targetIdx) st := by
  induction bs generalizing st with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    have hstep : fpBinderStep T Δ (w.drop d) baseOff parity targetIdx st b =
        fpBinderStep T Δ w (d + baseOff) parity targetIdx st b := by
      dsimp only [fpBinderStep]
      rw [evenBitsFrom_drop]
      have h : d + (baseOff + 2 * (st.2.1 * T.length) + parity) =
          d + baseOff + 2 * (st.2.1 * T.length) + parity := by omega
      rw [h]
    rw [hstep]
    exact ih _

private theorem fpBinderStep_foldl_eq (T : List FinTrace) (Δ : List (ℕ × List Bool))
    (w : List Bool) (baseOff parity targetIdx : ℕ) (bs : List (ℕ × ℕ))
    (ρ : List (ℕ × FinTrace)) (tgt : FinTrace) (j0 : ℕ) (valid : Bool) :
    envOfFin (bs.foldl (fpBinderStep T Δ w baseOff parity targetIdx)
        ((ρ, tgt), (j0, valid))).1.1 =
      assignBinders (envOfFin ρ) bs (fun k ↦
        (T.getD (firstTrue (evenBitsFrom w (baseOff + 2 * ((j0 + k.1) * T.length) + parity)
          T.length)) []).toTrace) ∧
    ((bs.foldl (fpBinderStep T Δ w baseOff parity targetIdx)
        ((ρ, tgt), (j0, valid))).2.2 = true ↔
      valid = true ∧
      ∀ k : Fin bs.length,
        let idx := firstTrue (evenBitsFrom w (baseOff + 2 * ((j0 + k.1) * T.length) + parity)
          T.length)
        idx < T.length ∧ (lookupMask Δ bs[k].2).getD idx false = true) ∧
    (bs.foldl (fpBinderStep T Δ w baseOff parity targetIdx) ((ρ, tgt), (j0, valid))).1.2 =
      if j0 ≤ targetIdx ∧ targetIdx < j0 + bs.length then
        T.getD (firstTrue (evenBitsFrom w (baseOff + 2 * (targetIdx * T.length) + parity)
          T.length)) []
      else tgt := by
  induction bs generalizing ρ tgt j0 valid with
  | nil =>
    simp only [List.foldl_nil, assignBinders_nil, List.length_nil, Nat.add_zero]
    refine ⟨trivial, ⟨fun h ↦ ⟨h, fun k ↦ Fin.elim0 k⟩, fun h ↦ h.1⟩, ?_⟩
    simp only [show ¬(j0 ≤ targetIdx ∧ targetIdx < j0) by omega, ↓reduceIte]
  | cons b bs ih =>
    rcases b with ⟨π, Y⟩
    simp only [List.foldl_cons, fpBinderStep]
    set idx0 := firstTrue (evenBitsFrom w (baseOff + 2 * (j0 * T.length) + parity) T.length)
    set ok0 := decide (idx0 < T.length) && (lookupMask Δ Y).getD idx0 false
    set tr0 := T.getD idx0 []
    set tgt0 := if decide (j0 = targetIdx) then tr0 else tgt
    have hrec := ih ((π, tr0) :: ρ) tgt0 (j0 + 1) (valid && ok0)
    refine ⟨?_, ?_, ?_⟩
    · rw [hrec.1, assignBinders_cons, envOfFin_cons]
      congr 1
      funext k
      simp only [Fin.val_succ]
      have h : j0 + 1 + k.1 = j0 + (k.1 + 1) := by omega
      rw [h]
    · rw [hrec.2.1]
      simp only [Bool.and_eq_true, ok0, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hv, hlt0, hm0⟩, hall⟩
        refine ⟨hv, fun k ↦ ?_⟩
        cases k using Fin.cases with
        | zero => simpa [idx0] using ⟨hlt0, hm0⟩
        | succ k' =>
          have h := hall k'
          have hadd : j0 + 1 + k'.1 = j0 + (k'.1 + 1) := by omega
          simpa [hadd] using h
      · rintro ⟨hv, hall⟩
        have h0 := hall 0
        refine ⟨⟨hv, by simpa [idx0] using h0⟩, fun k' ↦ ?_⟩
        have h := hall k'.succ
        have hadd : j0 + 1 + k'.1 = j0 + (k'.1 + 1) := by omega
        simpa [hadd] using h
    · rw [hrec.2.2]
      by_cases hgt : j0 + 1 ≤ targetIdx ∧ targetIdx < j0 + 1 + bs.length
      · simp only [hgt, and_self, ↓reduceIte, List.length_cons,
          show j0 ≤ targetIdx ∧ targetIdx < j0 + (bs.length + 1) by omega]
      · simp only [hgt, ↓reduceIte]
        by_cases heq : j0 = targetIdx
        · subst heq
          simp only [tgt0, decide_true, ↓reduceIte, le_refl, List.length_cons,
            show j0 < j0 + (bs.length + 1) by omega, and_self, tr0, idx0]
        · simp only [tgt0, heq, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons,
            show ¬(j0 ≤ targetIdx ∧ targetIdx < j0 + (bs.length + 1)) by omega]

private theorem alternation_blocks_odd (n m : ℕ) (P : (Fin n → List Bool) → Prop) :
    Alternation true (List.replicate (2 * (n * m)) 1)
        (fun w ↦ P (fun k ↦ evenBitsFrom w (2 * (k.1 * m) + 1) m)) ↔
      ∀ f : Fin n → List Bool, (∀ k, (f k).length = m) → P f := by
  induction n with
  | zero =>
    simp only [Nat.zero_mul, Nat.mul_zero, List.replicate_zero, alternation_nil]
    constructor
    · intro h f _
      have heq : f = fun k ↦ evenBitsFrom [] (2 * (k.1 * m) + 1) m := funext fun k ↦ Fin.elim0 k
      rwa [heq]
    · intro h
      exact h _ fun k ↦ Fin.elim0 k
  | succ n ih =>
    have hrep : List.replicate (2 * ((n + 1) * m)) 1 =
        List.replicate (2 * m) 1 ++ List.replicate (2 * (n * m)) 1 := by
      have h : 2 * ((n + 1) * m) = 2 * m + 2 * (n * m) := by ring
      rw [h, List.replicate_add]
    rw [hrep]
    have hcongr : ∀ w,
        P (fun k : Fin (n + 1) ↦ evenBitsFrom w (2 * (k.1 * m) + 1) m) ↔
        P (Fin.cons (evenBitsFrom w 1 m)
          (fun k : Fin n ↦ evenBitsFrom (w.drop (2 * m)) (2 * (k.1 * m) + 1) m)) := by
      intro w
      apply iff_of_eq
      congr 1
      funext k
      cases k using Fin.cases with
      | zero => simp
      | succ k' =>
        simp only [Fin.cons_succ, evenBitsFrom_drop, Fin.val_succ]
        congr 1
        ring
    rw [alternation_congr hcongr,
      alternation_odd_block m _ (fun u z ↦
        P (Fin.cons u (fun k : Fin n ↦ evenBitsFrom z (2 * (k.1 * m) + 1) m)))]
    constructor
    · intro h f hf
      have h1 := (ih (fun g ↦ P (Fin.cons (f 0) g))).mp (h (f 0) (hf 0))
        (fun k ↦ f k.succ) (fun k ↦ hf k.succ)
      have heq : Fin.cons (f 0) (fun k ↦ f k.succ) = f := by
        funext k; cases k using Fin.cases <;> rfl
      rwa [heq] at h1
    · intro h u hu
      exact (ih (fun g ↦ P (Fin.cons u g))).mpr fun g hg ↦
        h (Fin.cons u g) fun k ↦ by
          cases k using Fin.cases with | zero => exact hu | succ j => exact hg j

private theorem alternation_blocks_even (n m : ℕ) (P : (Fin n → List Bool) → Prop) :
    Alternation true (List.replicate (2 * (n * m)) 1)
        (fun w ↦ P (fun k ↦ evenBitsFrom w (2 * (k.1 * m)) m)) ↔
      ∃ f : Fin n → List Bool, (∀ k, (f k).length = m) ∧ P f := by
  induction n with
  | zero =>
    simp only [Nat.zero_mul, Nat.mul_zero, List.replicate_zero, alternation_nil]
    constructor
    · intro h
      exact ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, by
        have heq : (fun k : Fin 0 ↦ evenBitsFrom [] (2 * (k.1 * m)) m) = fun k ↦ Fin.elim0 k :=
          funext fun k ↦ Fin.elim0 k
        rwa [← heq]⟩
    · rintro ⟨f, _, hP⟩
      have heq : f = fun k ↦ evenBitsFrom [] (2 * (k.1 * m)) m := funext fun k ↦ Fin.elim0 k
      rwa [← heq]
  | succ n ih =>
    have hrep : List.replicate (2 * ((n + 1) * m)) 1 =
        List.replicate (2 * m) 1 ++ List.replicate (2 * (n * m)) 1 := by
      have h : 2 * ((n + 1) * m) = 2 * m + 2 * (n * m) := by ring
      rw [h, List.replicate_add]
    rw [hrep]
    have hcongr : ∀ w,
        P (fun k : Fin (n + 1) ↦ evenBitsFrom w (2 * (k.1 * m)) m) ↔
        P (Fin.cons (evenBitsFrom w 0 m)
          (fun k : Fin n ↦ evenBitsFrom (w.drop (2 * m)) (2 * (k.1 * m)) m)) := by
      intro w
      apply iff_of_eq
      congr 1
      funext k
      cases k using Fin.cases with
      | zero => simp
      | succ k' =>
        simp only [Fin.cons_succ, evenBitsFrom_drop, Fin.val_succ]
        congr 1
        ring
    rw [alternation_congr hcongr,
      alternation_even_block m _ (fun u z ↦
        P (Fin.cons u (fun k : Fin n ↦ evenBitsFrom z (2 * (k.1 * m)) m)))]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨g, hg, hP⟩ := (ih (fun g ↦ P (Fin.cons u g))).mp h
      exact ⟨Fin.cons u g,
        fun k ↦ by cases k using Fin.cases with | zero => exact hu | succ j => exact hg j, hP⟩
    · rintro ⟨f, hf, hP⟩
      refine ⟨f 0, hf 0, (ih (fun g ↦ P (Fin.cons (f 0) g))).mpr
        ⟨fun k ↦ f k.succ, fun k ↦ hf k.succ, ?_⟩⟩
      have heq : Fin.cons (f 0) (fun k ↦ f k.succ) = f := by
        funext k; cases k using Fin.cases <;> rfl
      rwa [heq]

private theorem alternation_fpRule_odd (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (A : List Bool) (r : FixpointRule) :
    Alternation true (List.replicate (2 * (r.binders.length * T.length)) 1)
        (fun w ↦
          (!(fpEvalRuleFrom T ρ ((X, A) :: Δ) w 0 1 r).1 ||
            memMaskFin T A (fpEvalRuleFrom T ρ ((X, A) :: Δ) w 0 1 r).2) = true) ↔
      r.Holds (envOfFin ρ) (setEnvOfMask T Δ) X (setOfMask T A) := by
  let P : (Fin r.binders.length → List Bool) → Prop := fun f ↦
    ∀ (hM : r.targetIdx < r.binders.length),
      (∀ k : Fin r.binders.length,
        firstTrue (f k) < T.length ∧
        (lookupMask ((X, A) :: Δ) r.binders[k].2).getD (firstTrue (f k)) false = true) →
      QFFormula.satisfies (assignBinders (envOfFin ρ) r.binders
        (fun k ↦ (T.getD (firstTrue (f k)) []).toTrace)) r.step →
      (T.getD (firstTrue (f ⟨r.targetIdx, hM⟩)) []).toTrace ∈ setOfMask T A
  have hpred : ∀ w,
      ((!(fpEvalRuleFrom T ρ ((X, A) :: Δ) w 0 1 r).1 ||
          memMaskFin T A (fpEvalRuleFrom T ρ ((X, A) :: Δ) w 0 1 r).2) = true) ↔
        P (fun k ↦ evenBitsFrom w (2 * (k.1 * T.length) + 1) T.length) := by
    intro w
    have hfold := fpBinderStep_foldl_eq T ((X, A) :: Δ) w 0 1 r.targetIdx r.binders ρ [] 0 true
    simp only [Nat.zero_add, true_and, Nat.zero_le] at hfold
    dsimp only [fpEvalRuleFrom, P]
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
      decide_eq_true_eq, evalQFAuto_eq_true_iff, memMaskFin_eq_true_iff,
      hfold.1, hfold.2.1, hfold.2.2]
    constructor
    · intro h hM hts hsat
      rcases h with hnot | hmem
      · exact absurd ⟨⟨hts, hM⟩, hsat⟩ hnot
      · simp only [hM, ↓reduceIte] at hmem
        exact hmem
    · intro h
      by_cases hcond : (∀ k : Fin r.binders.length,
          firstTrue (evenBitsFrom w (2 * (k.1 * T.length) + 1) T.length) < T.length ∧
          (lookupMask ((X, A) :: Δ) r.binders[k].2).getD
            (firstTrue (evenBitsFrom w (2 * (k.1 * T.length) + 1) T.length)) false = true) ∧
          r.targetIdx < r.binders.length ∧
          QFFormula.satisfies (assignBinders (envOfFin ρ) r.binders
            (fun k ↦ (T.getD (firstTrue (evenBitsFrom w (2 * (k.1 * T.length) + 1)
              T.length)) []).toTrace))
            r.step
      · right
        simp only [hcond.2.1, ↓reduceIte]
        exact h hcond.2.1 hcond.1 hcond.2.2
      · left
        rintro ⟨⟨hts, hM⟩, hsat⟩
        exact hcond ⟨hts, hM, hsat⟩
  rw [alternation_congr hpred, alternation_blocks_odd (P := P)]
  dsimp only [P]
  constructor
  · intro hall ts hts hsat hM
    have hidx : ∀ k : Fin r.binders.length,
        ∃ i < T.length, (lookupMask ((X, A) :: Δ) r.binders[k].2).getD i false = true ∧
          ts k = (T.getD i []).toTrace := by
      intro k
      have hk := hts k
      rw [← setEnvOfMask_cons] at hk
      exact hk
    choose idx hidxLt hidxMask hidxEq using hidx
    have hu : ∀ k : Fin r.binders.length,
        ∃ u : List Bool, u.length = T.length ∧ firstTrue u = idx k :=
      fun k ↦ exists_firstTrue_eq (hidxLt k)
    choose f hfLen hfFt using hu
    have hres := hall f hfLen hM
      (fun k ↦ by rw [hfFt k]; exact ⟨hidxLt k, hidxMask k⟩)
      (by
        have htsEq : (fun k ↦ (T.getD (firstTrue (f k)) []).toTrace) = ts := by
          funext k; rw [hfFt k, hidxEq k]
        rwa [htsEq])
    rw [hfFt ⟨r.targetIdx, hM⟩, ← hidxEq ⟨r.targetIdx, hM⟩] at hres
    exact hres
  · intro hholds f _ hM hvalid hsat
    refine hholds (fun k ↦ (T.getD (firstTrue (f k)) []).toTrace) (fun k ↦ ?_) hsat hM
    rw [← setEnvOfMask_cons]
    exact ⟨firstTrue (f k), (hvalid k).1, (hvalid k).2, rfl⟩

private theorem alternation_fpRule_even (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (B : List Bool) (r : FixpointRule) :
    Alternation true (List.replicate (2 * (r.binders.length * T.length)) 1)
        (fun w ↦
          ((fpEvalRuleFrom T ρ ((X, B) :: Δ) w 0 0 r).1 &&
            !(memMaskFin T B (fpEvalRuleFrom T ρ ((X, B) :: Δ) w 0 0 r).2)) = true) ↔
      ¬ r.Holds (envOfFin ρ) (setEnvOfMask T Δ) X (setOfMask T B) := by
  let P : (Fin r.binders.length → List Bool) → Prop := fun f ↦
    ∃ (hM : r.targetIdx < r.binders.length),
      (∀ k : Fin r.binders.length,
        firstTrue (f k) < T.length ∧
        (lookupMask ((X, B) :: Δ) r.binders[k].2).getD (firstTrue (f k)) false = true) ∧
      QFFormula.satisfies (assignBinders (envOfFin ρ) r.binders
        (fun k ↦ (T.getD (firstTrue (f k)) []).toTrace)) r.step ∧
      (T.getD (firstTrue (f ⟨r.targetIdx, hM⟩)) []).toTrace ∉ setOfMask T B
  have hpred : ∀ w,
      (((fpEvalRuleFrom T ρ ((X, B) :: Δ) w 0 0 r).1 &&
          !(memMaskFin T B (fpEvalRuleFrom T ρ ((X, B) :: Δ) w 0 0 r).2)) = true) ↔
        P (fun k ↦ evenBitsFrom w (2 * (k.1 * T.length)) T.length) := by
    intro w
    have hfold := fpBinderStep_foldl_eq T ((X, B) :: Δ) w 0 0 r.targetIdx r.binders ρ [] 0 true
    simp only [Nat.zero_add, Nat.add_zero, true_and, Nat.zero_le] at hfold
    dsimp only [fpEvalRuleFrom, P]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      decide_eq_true_eq, evalQFAuto_eq_true_iff, memMaskFin_eq_true_iff,
      hfold.1, hfold.2.1, hfold.2.2]
    constructor
    · rintro ⟨⟨⟨hts, hM⟩, hsat⟩, hnot⟩
      simp only [hM, ↓reduceIte] at hnot
      exact ⟨hM, hts, hsat, hnot⟩
    · rintro ⟨hM, hts, hsat, hnot⟩
      refine ⟨⟨⟨hts, hM⟩, hsat⟩, ?_⟩
      simp only [hM, ↓reduceIte]
      exact hnot
  rw [alternation_congr hpred, alternation_blocks_even (P := P)]
  dsimp only [P]
  constructor
  · rintro ⟨f, _, hM, hvalid, hsat, hnot⟩ hholds
    refine hnot (hholds (fun k ↦ (T.getD (firstTrue (f k)) []).toTrace) (fun k ↦ ?_) hsat hM)
    rw [← setEnvOfMask_cons]
    exact ⟨firstTrue (f k), (hvalid k).1, (hvalid k).2, rfl⟩
  · intro hnotHolds
    rw [FixpointRule.holds_iff] at hnotHolds
    push Not at hnotHolds
    obtain ⟨ts, hts, hsat, hM, hnotMem⟩ := hnotHolds
    have hidx : ∀ k : Fin r.binders.length,
        ∃ i < T.length, (lookupMask ((X, B) :: Δ) r.binders[k].2).getD i false = true ∧
          ts k = (T.getD i []).toTrace := by
      intro k
      have hk := hts k
      rw [← setEnvOfMask_cons] at hk
      exact hk
    choose idx hidxLt hidxMask hidxEq using hidx
    have hu : ∀ k : Fin r.binders.length,
        ∃ u : List Bool, u.length = T.length ∧ firstTrue u = idx k :=
      fun k ↦ exists_firstTrue_eq (hidxLt k)
    choose f hfLen hfFt using hu
    refine ⟨f, hfLen, hM, fun k ↦ by rw [hfFt k]; exact ⟨hidxLt k, hidxMask k⟩, ?_, ?_⟩
    · have htsEq : (fun k ↦ (T.getD (firstTrue (f k)) []).toTrace) = ts := by
        funext k; rw [hfFt k, hidxEq k]
      rwa [htsEq]
    · rw [hfFt ⟨r.targetIdx, hM⟩, ← hidxEq ⟨r.targetIdx, hM⟩]
      exact hnotMem

/-- Closure challenge predicate evaluated from `w` starting at offset `chalOff` for candidate
mask `A`. -/
@[expose]
def fpClosureChallenge (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (rules : List FixpointRule)
    (A : List Bool) (w : List Bool) (chalOff : ℕ) : Bool :=
  let numR := rules.length
  let rIdx := firstTrue (evenBitsFrom w (chalOff + 1) numR)
  if decide (rIdx < numR) then
    let r := rules.getD rIdx default
    let res := fpEvalRuleFrom T ρ ((X, A) :: Δ) w (chalOff + 2 * numR) 1 r
    !(res.1) || memMaskFin T A res.2
  else true

/-- Minimality challenge predicate evaluated from `w` starting at offset `chalOff` for candidate
mask `A` and challenger mask `B`. -/
@[expose]
def fpMinChallenge (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (rules : List FixpointRule)
    (A B : List Bool) (w : List Bool) (chalOff : ℕ) : Bool :=
  if subsetMask T A B then true
  else
    let numR := rules.length
    let rIdx := firstTrue (evenBitsFrom w chalOff numR)
    if decide (rIdx < numR) then
      let r := rules.getD rIdx default
      let res := fpEvalRuleFrom T ρ ((X, B) :: Δ) w (chalOff + 2 * numR) 0 r
      res.1 && !(memMaskFin T B res.2)
    else false

theorem fpClosureChallenge_take (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (rules : List FixpointRule)
    (A : List Bool) (w : List Bool) (chalOff n : ℕ)
    (hn : chalOff + 2 * (rules.length + maxBinders rules * T.length) ≤ n) :
    fpClosureChallenge T ρ Δ X rules A (w.take n) chalOff =
      fpClosureChallenge T ρ Δ X rules A w chalOff := by
  dsimp only [fpClosureChallenge]
  rw [evenBitsFrom_take (by omega)]
  split_ifs with hr
  · simp only [decide_eq_true_eq] at hr
    have hrMem : rules.getD (firstTrue (evenBitsFrom w (chalOff + 1) rules.length)) default ∈
        rules := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
      exact List.getElem_mem hr
    have hble := binders_length_le_maxBinders hrMem
    have hmul : (rules.getD (firstTrue (evenBitsFrom w (chalOff + 1) rules.length))
        default).binders.length * T.length ≤ maxBinders rules * T.length :=
      Nat.mul_le_mul_right _ hble
    dsimp only [fpEvalRuleFrom]
    rw [fpBinderStep_take (hp := le_rfl) (hn := by simp only [Nat.zero_add]; omega)]
  · rfl

/-- Dropping `d` bits from `w` shifts the offset of `fpClosureChallenge` by `d`. -/
theorem fpClosureChallenge_drop (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (rules : List FixpointRule)
    (A : List Bool) (w : List Bool) (d chalOff : ℕ) :
    fpClosureChallenge T ρ Δ X rules A (w.drop d) chalOff =
      fpClosureChallenge T ρ Δ X rules A w (d + chalOff) := by
  simp only [fpClosureChallenge, fpEvalRuleFrom, evenBitsFrom_drop, fpBinderStep_drop,
    Nat.add_assoc]

/-- Dropping `d` bits from `w` shifts the offset of `fpMinChallenge` by `d`. -/
theorem fpMinChallenge_drop (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (rules : List FixpointRule)
    (A B : List Bool) (w : List Bool) (d chalOff : ℕ) :
    fpMinChallenge T ρ Δ X rules A B (w.drop d) chalOff =
      fpMinChallenge T ρ Δ X rules A B w (d + chalOff) := by
  simp only [fpMinChallenge, fpEvalRuleFrom, evenBitsFrom_drop, fpBinderStep_drop,
    Nat.add_assoc]

theorem fpMinChallenge_take (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (rules : List FixpointRule)
    (A B : List Bool) (w : List Bool) (chalOff n : ℕ)
    (hn : chalOff + 2 * (rules.length + maxBinders rules * T.length) ≤ n) :
    fpMinChallenge T ρ Δ X rules A B (w.take n) chalOff =
      fpMinChallenge T ρ Δ X rules A B w chalOff := by
  dsimp only [fpMinChallenge]
  by_cases hsub : subsetMask T A B = true
  · simp only [hsub, ↓reduceIte]
  · simp only [Bool.eq_false_iff.mpr hsub, Bool.false_eq_true, ↓reduceIte]
    rw [evenBitsFrom_take (by omega)]
    split_ifs with hr
    · simp only [decide_eq_true_eq] at hr
      have hrMem : rules.getD (firstTrue (evenBitsFrom w chalOff rules.length)) default ∈
          rules := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
        exact List.getElem_mem hr
      have hble := binders_length_le_maxBinders hrMem
      have hmul : (rules.getD (firstTrue (evenBitsFrom w chalOff rules.length))
          default).binders.length * T.length ≤ maxBinders rules * T.length :=
        Nat.mul_le_mul_right _ hble
      dsimp only [fpEvalRuleFrom]
      rw [fpBinderStep_take (hp := by omega) (hn := by simp only [Nat.zero_add]; omega)]
    · rfl

theorem alternation_fpClosureChallenge (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (rules : List FixpointRule) (A : List Bool) :
    Alternation true (List.replicate (2 * (rules.length + maxBinders rules * T.length)) 1)
        (fun w ↦ fpClosureChallenge T ρ Δ X rules A w 0 = true) ↔
      rulesHold (envOfFin ρ) (setEnvOfMask T Δ) X (setOfMask T A) rules := by
  have hrep : List.replicate (2 * (rules.length + maxBinders rules * T.length)) 1 =
      List.replicate (2 * rules.length) 1 ++
        List.replicate (2 * (maxBinders rules * T.length)) 1 := by
    rw [Nat.mul_add, List.replicate_add]
  rw [hrep]
  have hdrop_eq : ∀ w,
      fpClosureChallenge T ρ Δ X rules A w 0 =
        let rIdx := firstTrue (evenBitsFrom w 1 rules.length)
        if decide (rIdx < rules.length) then
          let r := rules.getD rIdx default
          let res := fpEvalRuleFrom T ρ ((X, A) :: Δ) (w.drop (2 * rules.length)) 0 1 r
          !(res.1) || memMaskFin T A res.2
        else true := by
    intro w
    simp only [fpClosureChallenge, Nat.zero_add, fpEvalRuleFrom, fpBinderStep_drop, Nat.add_zero]
  rw [alternation_congr fun w ↦ by rw [hdrop_eq w],
    alternation_odd_block rules.length _ (fun u z ↦
      (let rIdx := firstTrue u
       if decide (rIdx < rules.length) then
         let r := rules.getD rIdx default
         let res := fpEvalRuleFrom T ρ ((X, A) :: Δ) z 0 1 r
         !(res.1) || memMaskFin T A res.2
       else true) = true)]
  constructor
  · intro hall r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨u, hu, hft⟩ := exists_firstTrue_eq hi
    have h := hall u hu
    have hget : rules.getD i default = rules[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [hft, hi, decide_true, ↓reduceIte, hget] at h
    have hble := binders_length_le_maxBinders (List.getElem_mem hi)
    have hle : 2 * (rules[i].binders.length * T.length) ≤ 2 * (maxBinders rules * T.length) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hble)
    rw [← Nat.add_sub_cancel' hle, List.replicate_add,
      alternation_append_iff fun z ↦ by
        simp only [List.sum_replicate, smul_eq_mul, mul_one, fpEvalRuleFrom]
        rw [fpBinderStep_take (hp := le_rfl) (hn := by simp only [Nat.zero_add]; omega)]] at h
    exact (alternation_fpRule_odd T ρ Δ X A rules[i]).mp h
  · intro hholds u _
    by_cases hr : firstTrue u < rules.length
    · simp only [hr, decide_true, ↓reduceIte]
      have hrMem : rules.getD (firstTrue u) default ∈ rules := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
        exact List.getElem_mem hr
      have hble := binders_length_le_maxBinders hrMem
      have hle : 2 * ((rules.getD (firstTrue u) default).binders.length * T.length) ≤
          2 * (maxBinders rules * T.length) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hble)
      rw [← Nat.add_sub_cancel' hle, List.replicate_add,
        alternation_append_iff fun z ↦ by
          simp only [List.sum_replicate, smul_eq_mul, mul_one, fpEvalRuleFrom]
          rw [fpBinderStep_take (hp := le_rfl) (hn := by simp only [Nat.zero_add]; omega)]]
      exact (alternation_fpRule_odd T ρ Δ X A _).mpr (hholds _ hrMem)
    · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, alternation_const]

theorem alternation_fpMinChallenge (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (rules : List FixpointRule) (A B : List Bool) :
    Alternation true (List.replicate (2 * (rules.length + maxBinders rules * T.length)) 1)
        (fun w ↦ fpMinChallenge T ρ Δ X rules A B w 0 = true) ↔
      (rulesHold (envOfFin ρ) (setEnvOfMask T Δ) X (setOfMask T B) rules →
        setOfMask T A ⊆ setOfMask T B) := by
  by_cases hsub : subsetMask T A B = true
  · simp only [fpMinChallenge, hsub, ↓reduceIte, alternation_const, true_iff]
    intro _
    exact (subsetMask_eq_true_iff T A B).mp hsub
  · have hsubF : subsetMask T A B = false := Bool.eq_false_iff.mpr hsub
    have hnotSub : ¬ (setOfMask T A ⊆ setOfMask T B) :=
      fun h ↦ hsub ((subsetMask_eq_true_iff T A B).mpr h)
    have hrep : List.replicate (2 * (rules.length + maxBinders rules * T.length)) 1 =
        List.replicate (2 * rules.length) 1 ++
          List.replicate (2 * (maxBinders rules * T.length)) 1 := by
      rw [Nat.mul_add, List.replicate_add]
    rw [hrep]
    have hdrop_eq : ∀ w,
        fpMinChallenge T ρ Δ X rules A B w 0 =
          let rIdx := firstTrue (evenBitsFrom w 0 rules.length)
          if decide (rIdx < rules.length) then
            let r := rules.getD rIdx default
            let res := fpEvalRuleFrom T ρ ((X, B) :: Δ) (w.drop (2 * rules.length)) 0 0 r
            res.1 && !(memMaskFin T B res.2)
          else false := by
      intro w
      simp only [fpMinChallenge, hsubF, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
        fpEvalRuleFrom, fpBinderStep_drop, Nat.add_zero]
    rw [alternation_congr fun w ↦ by rw [hdrop_eq w],
      alternation_even_block rules.length _ (fun u z ↦
        (let rIdx := firstTrue u
         if decide (rIdx < rules.length) then
           let r := rules.getD rIdx default
           let res := fpEvalRuleFrom T ρ ((X, B) :: Δ) z 0 0 r
           res.1 && !(memMaskFin T B res.2)
         else false) = true)]
    constructor
    · rintro ⟨u, _, h⟩ hholds
      by_cases hr : firstTrue u < rules.length
      · simp only [hr, decide_true, ↓reduceIte] at h
        have hrMem : rules.getD (firstTrue u) default ∈ rules := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
          exact List.getElem_mem hr
        have hble := binders_length_le_maxBinders hrMem
        have hle : 2 * ((rules.getD (firstTrue u) default).binders.length * T.length) ≤
            2 * (maxBinders rules * T.length) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hble)
        rw [← Nat.add_sub_cancel' hle, List.replicate_add,
          alternation_append_iff fun z ↦ by
            simp only [List.sum_replicate, smul_eq_mul, mul_one, fpEvalRuleFrom]
            rw [fpBinderStep_take (hp := by omega) (hn := by simp only [Nat.zero_add]; omega)]] at h
        exact absurd (hholds _ hrMem) ((alternation_fpRule_even T ρ Δ X B _).mp h)
      · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, alternation_const] at h
    · intro himp
      have hnotH : ¬ rulesHold (envOfFin ρ) (setEnvOfMask T Δ) X (setOfMask T B) rules :=
        fun h ↦ hnotSub (himp h)
      rw [rulesHold_iff] at hnotH
      push Not at hnotH
      obtain ⟨r, hr, hnotR⟩ := hnotH
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨u, hu, hft⟩ := exists_firstTrue_eq hi
      have hget : rules.getD i default = rules[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      refine ⟨u, hu, ?_⟩
      simp only [hft, hi, decide_true, ↓reduceIte, hget]
      have hble := binders_length_le_maxBinders (List.getElem_mem hi)
      have hle : 2 * (rules[i].binders.length * T.length) ≤ 2 * (maxBinders rules * T.length) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hble)
      rw [← Nat.add_sub_cancel' hle, List.replicate_add,
        alternation_append_iff fun z ↦ by
          simp only [List.sum_replicate, smul_eq_mul, mul_one, fpEvalRuleFrom]
          rw [fpBinderStep_take (hp := by omega) (hn := by simp only [Nat.zero_add]; omega)]]
      exact (alternation_fpRule_even T ρ Δ X B rules[i]).mpr hnotR


end Papers.arxiv_2601_12361
