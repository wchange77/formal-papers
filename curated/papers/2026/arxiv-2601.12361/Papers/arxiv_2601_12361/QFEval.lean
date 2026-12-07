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

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2601_12361.StructureCheck
public import Papers.arxiv_2601_12361.Traces
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time Quantifier-Free Hyper²LTL Evaluation

This module formalizes polynomial-time evaluation of quantifier-free Hyper²LTL / HyperLTL formulas
on finite stuttering trace assignments and tree-shaped Kripke structures, proving:

* Lemma `lemma:noquantifiershyperltl` (`main.tex:380-383`)
* Corollary `lemma:noquantifiers` (`main.tex:385-388`)
* Corollary `cor:noquantifiers` (`main.tex:393-396`)

Moreover, our stack-based evaluator `evalQF` is certified `ComputableInPolyTime` jointly in the
horizon `L`, finite trace assignment `ρ`, and formula `ψ`, so it serves both data complexity
(Sections 3–6) and combined complexity (Section 7).

## Main definitions

* `lookupTrace`, `envOfFin`, `horizon`: finite stuttering trace environments and their horizon.
* `evalQF`, `evalQFAuto`: polynomial-time bottom-up stack evaluators matching `QFFormula.eval`.

## Main results

* `evalQF_eq_eval`, `evalQFAuto_eq_true_iff`: exact soundness and completeness.
* `computableInPolyTime_evalQF`, `computableInPolyTime_evalQFAuto`: combined polynomial-time
  certificates.
* `evalQF_on_tree_mem_P`, `evalQF_on_tree_with_sets_mem_P`, `evalQF_on_finTraces_mem_P`:
  Lemma `lemma:noquantifiershyperltl`, Corollary `lemma:noquantifiers`, and
  Corollary `cor:noquantifiers`.
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Finite Trace Environments and Uniform Horizon -/

/-- Look up the finite stuttering trace assigned to variable `π` in an association list `ρ`,
defaulting to the empty trace `[]`. -/
@[expose]
def lookupTrace (ρ : List (ℕ × FinTrace)) (π : ℕ) : FinTrace :=
  ((ρ.find? fun p ↦ decide (p.1 = π)).map Prod.snd).getD []

/-- Lift a finite association-list trace assignment `ρ` to an infinite-trace assignment. -/
@[expose]
def envOfFin (ρ : List (ℕ × FinTrace)) : ℕ → Trace :=
  fun π ↦ (lookupTrace ρ π).toTrace

/-- Lookup in the empty finite trace association list returns the empty trace. -/
theorem lookupTrace_nil (π : ℕ) : lookupTrace [] π = [] := rfl

/-- Evaluation of `envOfFin` at a trace variable `π`. -/
theorem envOfFin_apply (ρ : List (ℕ × FinTrace)) (π : ℕ) :
    envOfFin ρ π = (lookupTrace ρ π).toTrace := rfl

/-- The empty association list lifts to the everywhere-empty infinite trace assignment. -/
theorem envOfFin_nil_apply (π t : ℕ) : envOfFin [] π t = ∅ := by
  ext a
  simp [envOfFin, lookupTrace, FinTrace.mem_toTrace_iff]

/-- Maximum trace length occurring in `ρ`. -/
@[expose]
def horizon (ρ : List (ℕ × FinTrace)) : ℕ :=
  ρ.foldl (fun acc p ↦ max acc p.2.length) 0

theorem lookupTrace_cons (π : ℕ) (w : FinTrace) (ρ : List (ℕ × FinTrace)) (v : ℕ) :
    lookupTrace ((π, w) :: ρ) v = if v = π then w else lookupTrace ρ v := by
  unfold lookupTrace
  by_cases hv : v = π
  · subst hv
    simp
  · have hne : π ≠ v := Ne.symm hv
    simp [hv, hne]

theorem envOfFin_cons (π : ℕ) (w : FinTrace) (ρ : List (ℕ × FinTrace)) :
    envOfFin ((π, w) :: ρ) = Function.update (envOfFin ρ) π w.toTrace := by
  funext v
  simp only [envOfFin, lookupTrace_cons, Function.update]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem length_lookupTrace_le_horizon (ρ : List (ℕ × FinTrace)) (π : ℕ) :
    (lookupTrace ρ π).length ≤ horizon ρ := by
  have hfold : ∀ (l : List (ℕ × FinTrace)) (init : ℕ),
      init ≤ l.foldl (fun acc p ↦ max acc p.2.length) init ∧
      ∀ p ∈ l, p.2.length ≤ l.foldl (fun acc p ↦ max acc p.2.length) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_rfl, fun _ h ↦ by cases h⟩
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons]
      have ⟨h1, h2⟩ := ih (max init a.2.length)
      refine ⟨(le_max_left _ _).trans h1, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact (le_max_right _ _).trans h1
      · exact h2 p hmem
  unfold lookupTrace horizon
  cases hfind : ρ.find? (fun p ↦ decide (p.1 = π)) with
  | none => simp
  | some p =>
    simp only [Option.map_some, Option.getD_some]
    exact (hfold ρ 0).2 p (List.mem_of_find?_eq_some hfind)

theorem length_lookupTrace_le_horizon_succ (ρ : List (ℕ × FinTrace)) (π : ℕ) :
    (lookupTrace ρ π).length ≤ horizon ρ + 1 :=
  (length_lookupTrace_le_horizon ρ π).trans (Nat.le_succ _)

/-! ### Stack-Based Quantifier-Free Evaluator -/

/-- One backward step computing the `until` time-table from time `L` down to `0`. -/
@[expose]
def untilRevStep (p : List Bool × List Bool) (acc : List Bool) (idx : ℕ) : List Bool :=
  (p.2.getD idx false || (p.1.getD idx false && acc.headD false)) :: acc

/-- Dynamic-programming `until` time-table computed via a left fold over
`(List.range (L + 1)).reverse`. -/
@[expose]
def untilTable (L : ℕ) (v₁ v₂ : List Bool) : List Bool :=
  (List.range (L + 1)).reverse.foldl (untilRevStep (v₁, v₂)) []

/-- Dynamic-programming `next` time-table on a length-`(L + 1)` Boolean vector. -/
@[expose]
def nextTable (L : ℕ) (v : List Bool) : List Bool :=
  (List.range (L + 1)).map fun t ↦ v.getD (min (t + 1) L) false

/-- Pointwise disjunction of two length-`(L + 1)` Boolean vectors. -/
@[expose]
def orTable (L : ℕ) (v₁ v₂ : List Bool) : List Bool :=
  (List.range (L + 1)).map fun t ↦ v₁.getD t false || v₂.getD t false

/-- Pointwise negation of a length-`(L + 1)` Boolean vector. -/
@[expose]
def negTable (L : ℕ) (v : List Bool) : List Bool :=
  (List.range (L + 1)).map fun t ↦ !(v.getD t false)

/-- Atomic proposition time-table `a_π` for `t = 0, ..., L`. -/
@[expose]
def atomTable (L : ℕ) (ρ : List (ℕ × FinTrace)) (a π : ℕ) : List Bool :=
  let w := lookupTrace ρ π
  (List.range (L + 1)).map fun t ↦ (w.getD (min t (w.length - 1)) []).contains a

/-- One bottom-up stack step for a serialized token `(tag, a, π)` of a `QFFormula`. -/
@[expose]
def qfStackStep (par : ℕ × List (ℕ × FinTrace)) (stack : List (List Bool))
    (tok : ℕ × ℕ × ℕ) : List (List Bool) :=
  let L := par.1
  let ρ := par.2
  if tok.1 = 0 then
    atomTable L ρ tok.2.1 tok.2.2 :: stack
  else if tok.1 = 1 then
    negTable L (stack.headD []) :: stack.tail
  else if tok.1 = 2 then
    orTable L (stack.headD []) (stack.tail.headD []) :: stack.tail.tail
  else if tok.1 = 3 then
    untilTable L (stack.headD []) (stack.tail.headD []) :: stack.tail.tail
  else
    nextTable L (stack.headD []) :: stack.tail

/-- Bottom-up stack evaluator returning the truth value of `ψ` at time `0` under horizon `L`
and finite trace assignment `ρ`. -/
@[expose]
def evalQF (L : ℕ) (ρ : List (ℕ × FinTrace)) (ψ : QFFormula) : Bool :=
  ((ψ.tokens.reverse.foldl (qfStackStep (L, ρ)) []).headD []).headD false

/-- Bottom-up stack evaluator using the automatic horizon `horizon ρ`. -/
@[expose]
def evalQFAuto (ρ : List (ℕ × FinTrace)) (ψ : QFFormula) : Bool :=
  evalQF (horizon ρ) ρ ψ

private theorem length_untilTable (L : ℕ) (v₁ v₂ : List Bool) :
    (untilTable L v₁ v₂).length = L + 1 := by
  have hfold : ∀ (l : List ℕ) (acc : List Bool),
      (l.foldl (untilRevStep (v₁, v₂)) acc).length = acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a as ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      rw [ih]
      simp [untilRevStep]
      omega
  simpa [untilTable] using hfold (List.range (L + 1)).reverse []

private theorem untilTable_eq_untilFold {L : ℕ} {v₁ v₂ : List Bool}
    (h1 : v₁.length = L + 1) (h2 : v₂.length = L + 1) :
    untilTable L v₁ v₂ = QFFormula.untilFold (List.zip v₁ v₂) := by
  have htake : ∀ k ≤ L + 1,
      ((List.range (L + 1)).reverse.take k).foldl (untilRevStep (v₁, v₂)) [] =
        QFFormula.untilFold ((List.zip v₁ v₂).drop (L + 1 - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hdrop : (v₁.zip v₂).drop (L + 1) = [] := List.drop_eq_nil_of_le (by simp [h1, h2])
      simp [hdrop, QFFormula.untilFold_nil]
    | succ k ih =>
      intro hk
      have hlen_rev : (List.range (L + 1)).reverse.length = L + 1 := by simp
      have hlt : k < (List.range (L + 1)).reverse.length := by omega
      have htk : (List.range (L + 1)).reverse.take (k + 1) =
          (List.range (L + 1)).reverse.take k ++ [(List.range (L + 1)).reverse[k]'hlt] :=
        List.take_succ_eq_append_getElem hlt
      have hidx : (List.range (L + 1)).reverse[k]'hlt = L - k := by
        rw [List.getElem_reverse]
        simp only [List.length_range, List.getElem_range]
        omega
      rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, hidx, ih (by omega)]
      have hzlen : (List.zip v₁ v₂).length = L + 1 := by simp [h1, h2]
      have hsub : L + 1 - (k + 1) = L - k := by omega
      have hdrop : (List.zip v₁ v₂).drop (L + 1 - (k + 1)) =
          (v₁[L - k]'(by omega), v₂[L - k]'(by omega)) :: (List.zip v₁ v₂).drop (L + 1 - k) := by
        have hltz : L + 1 - (k + 1) < (List.zip v₁ v₂).length := by omega
        rw [List.drop_eq_getElem_cons hltz]
        congr 1
        · rw [List.getElem_zip]
          congr 1 <;> simp [hsub]
        · congr 1
          omega
      rw [hdrop, QFFormula.untilFold_cons]
      simp only [untilRevStep, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : L - k < v₁.length),
        List.getElem?_eq_getElem (by omega : L - k < v₂.length), Option.getD_some]
  have hfull := htake (L + 1) le_rfl
  simp only [List.take_of_length_le (by simp : (List.range (L + 1)).reverse.length ≤ L + 1),
    Nat.sub_self, List.drop_zero] at hfull
  exact hfull

private theorem negTable_eq_map {L : ℕ} {v : List Bool} (hv : v.length = L + 1) :
    negTable L v = v.map (!·) := by
  apply List.ext_getElem
  · simp [negTable, hv]
  · intro i hi1 hi2
    simp only [negTable, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using hi2 : i < v.length), Option.getD_some]

private theorem orTable_eq_zipWith {L : ℕ} {v₁ v₂ : List Bool}
    (h1 : v₁.length = L + 1) (h2 : v₂.length = L + 1) :
    orTable L v₁ v₂ = List.zipWith (· || ·) v₁ v₂ := by
  apply List.ext_getElem
  · simp [orTable, h1, h2]
  · intro i hi1 hi2
    simp only [orTable, List.length_map, List.length_range] at hi1
    simp only [orTable, List.getElem_map, List.getElem_range, List.getElem_zipWith,
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < v₁.length),
      List.getElem?_eq_getElem (by omega : i < v₂.length), Option.getD_some]

private theorem nextTable_eq_tail_append {L : ℕ} {v : List Bool} (hv : v.length = L + 1) :
    nextTable L v = v.tail ++ [v.getLastD false] := by
  apply List.ext_getElem
  · simp [nextTable, hv]
  · intro i hi1 hi2
    simp only [nextTable, List.length_map, List.length_range] at hi1
    simp only [nextTable, List.getElem_map, List.getElem_range]
    by_cases hlt : i < L
    · have hmin : min (i + 1) L = i + 1 := min_eq_left (by omega)
      rw [hmin, List.getElem_append_left (by simp [hv]; omega), List.getElem_tail,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i + 1 < v.length),
        Option.getD_some]
    · have hieq : i = L := by omega
      subst hieq
      have hmin : min (i + 1) i = i := min_eq_right (by omega)
      rw [hmin, List.getElem_append_right (by simp [hv])]
      have hidx : i - v.tail.length = 0 := by simp [hv]
      simp only [hidx, List.getElem_singleton, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i < v.length), Option.getD_some,
        List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : v.length - 1 < v.length)]
      congr 1
      omega

private theorem foldl_qfStackStep (L : ℕ) (ρ : List (ℕ × FinTrace)) (ψ : QFFormula)
    (stack : List (List Bool)) :
    ψ.tokens.reverse.foldl (qfStackStep (L, ρ)) stack =
      QFFormula.evalTable L (lookupTrace ρ) ψ :: stack := by
  induction ψ generalizing stack with
  | atom a π =>
    simp [QFFormula.tokens_atom, qfStackStep, atomTable, QFFormula.evalTable_atom]
  | neg ψ ih =>
    simp only [QFFormula.tokens_neg, List.reverse_cons, List.foldl_append, ih, List.foldl_cons,
      List.foldl_nil, qfStackStep]
    simp [QFFormula.evalTable_neg, negTable_eq_map (QFFormula.length_evalTable L _ ψ)]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [QFFormula.tokens_or, List.cons_append, List.reverse_cons, List.reverse_append,
      List.foldl_append, ih₂, ih₁, List.foldl_cons, List.foldl_nil, qfStackStep]
    simp [QFFormula.evalTable_or,
      orTable_eq_zipWith (QFFormula.length_evalTable L _ ψ₁) (QFFormula.length_evalTable L _ ψ₂)]
  | untilOp ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [QFFormula.tokens_untilOp, List.cons_append, List.reverse_cons, List.reverse_append,
      List.foldl_append, ih₂, ih₁, List.foldl_cons, List.foldl_nil, qfStackStep]
    simp [QFFormula.evalTable_untilOp,
      untilTable_eq_untilFold (QFFormula.length_evalTable L _ ψ₁)
        (QFFormula.length_evalTable L _ ψ₂)]
  | next ψ ih =>
    simp only [QFFormula.tokens_next, List.reverse_cons, List.foldl_append, ih, List.foldl_cons,
      List.foldl_nil, qfStackStep]
    simp [QFFormula.evalTable_next, nextTable_eq_tail_append (QFFormula.length_evalTable L _ ψ)]

/-- `evalQF` agrees identically with `QFFormula.eval`. -/
theorem evalQF_eq_eval (L : ℕ) (ρ : List (ℕ × FinTrace)) (ψ : QFFormula) :
    evalQF L ρ ψ = QFFormula.eval L (lookupTrace ρ) ψ := by
  rw [QFFormula.eval_eq_headD]
  unfold evalQF
  rw [foldl_qfStackStep]
  rfl

/-- Soundness and completeness of `evalQF` for any horizon `L` bounding every free trace of `ψ`. -/
theorem evalQF_eq_true_iff {L : ℕ} {ρ : List (ℕ × FinTrace)} {ψ : QFFormula}
    (hlen : ∀ π ∈ ψ.freeTraceVars, (lookupTrace ρ π).length ≤ L + 1) :
    evalQF L ρ ψ = true ↔ QFFormula.satisfies (envOfFin ρ) ψ := by
  rw [evalQF_eq_eval]
  exact QFFormula.eval_eq_true_iff hlen

/-- Unconditional soundness and completeness of `evalQFAuto`. -/
theorem evalQFAuto_eq_true_iff (ρ : List (ℕ × FinTrace)) (ψ : QFFormula) :
    evalQFAuto ρ ψ = true ↔ QFFormula.satisfies (envOfFin ρ) ψ :=
  evalQF_eq_true_iff fun π _ ↦ length_lookupTrace_le_horizon_succ ρ π

/-! ### Polynomial-Time Certificates for `evalQF` and `evalQFAuto` -/

private theorem length_qfStackStep_head_eq (par : ℕ × List (ℕ × FinTrace))
    (stack : List (List Bool)) (tok : ℕ × ℕ × ℕ) :
    (qfStackStep par stack tok).length ≤ stack.length + 1 ∧
    ∀ v ∈ qfStackStep par stack tok,
      (∀ u ∈ stack, u.length = par.1 + 1) → v.length = par.1 + 1 := by
  unfold qfStackStep
  split_ifs
  · refine ⟨by simp, fun v hv hall ↦ ?_⟩
    rcases List.mem_cons.mp hv with rfl | hmem
    · simp [atomTable]
    · exact hall v hmem
  · refine ⟨by simp only [List.length_cons, List.length_tail]; omega, fun v hv hall ↦ ?_⟩
    rcases List.mem_cons.mp hv with rfl | hmem
    · simp [negTable]
    · exact hall v (List.mem_of_mem_tail hmem)
  · refine ⟨by simp only [List.length_cons, List.length_tail]; omega, fun v hv hall ↦ ?_⟩
    rcases List.mem_cons.mp hv with rfl | hmem
    · simp [orTable]
    · exact hall v (List.mem_of_mem_tail (List.mem_of_mem_tail hmem))
  · refine ⟨by simp only [List.length_cons, List.length_tail]; omega, fun v hv hall ↦ ?_⟩
    rcases List.mem_cons.mp hv with rfl | hmem
    · exact length_untilTable _ _ _
    · exact hall v (List.mem_of_mem_tail (List.mem_of_mem_tail hmem))
  · refine ⟨by simp only [List.length_cons, List.length_tail]; omega, fun v hv hall ↦ ?_⟩
    rcases List.mem_cons.mp hv with rfl | hmem
    · simp [nextTable]
    · exact hall v (List.mem_of_mem_tail hmem)

private theorem length_encList_bits_le {L : ℕ} {stack : List (List Bool)}
    (h : ∀ v ∈ stack, v.length = L + 1) :
    (encList encBits stack).length ≤ stack.length * (2 * (L + 1) + 1) := by
  induction stack with
  | nil => simp
  | cons a as ih =>
    have ha : a.length = L + 1 := h a (List.mem_cons_self ..)
    have has := ih fun v hv ↦ h v (List.mem_cons_of_mem _ hv)
    simp only [encList_cons, List.length_append, length_frame, encBits_apply, ha,
      List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Polynomial-time computability of `lookupTrace`. -/
theorem computableInPolyTime_lookupTrace :
    ComputableInPolyTime (fun p : List (ℕ × FinTrace) × ℕ ↦ lookupTrace p.1 p.2)
      (encPair (encList (encPair encNat encFinTrace)) encNat) encFinTrace := by
  have hR := ComputableInPolyTime.fst (encList (encPair encNat encFinTrace)) encNat
  have hP := ComputableInPolyTime.snd (encList (encPair encNat encFinTrace)) encNat
  have hFind : ComputableInPolyTime
      (fun p : List (ℕ × FinTrace) × ℕ ↦ p.1.find? fun q ↦ decide (q.1 = p.2))
      (encPair (encList (encPair encNat encFinTrace)) encNat)
      (encOption (encPair encNat encFinTrace)) := by
    refine ComputableInPolyTime.findWithInput hR ?_
    have hRP := ComputableInPolyTime.fst
      (encPair (encList (encPair encNat encFinTrace)) encNat) (encPair encNat encFinTrace)
    have hQ := ComputableInPolyTime.snd
      (encPair (encList (encPair encNat encFinTrace)) encNat) (encPair encNat encFinTrace)
    exact ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.fst encNat encFinTrace).comp hQ) (hP.comp hRP)
  have hMap : ComputableInPolyTime
      (fun p : List (ℕ × FinTrace) × ℕ ↦
        (p.1.find? fun q ↦ decide (q.1 = p.2)).map Prod.snd)
      (encPair (encList (encPair encNat encFinTrace)) encNat) (encOption encFinTrace) :=
    ComputableInPolyTime.optionMapWithInput hFind
      ((ComputableInPolyTime.snd encNat encFinTrace).comp
        (ComputableInPolyTime.snd
          (encPair (encList (encPair encNat encFinTrace)) encNat)
          (encPair encNat encFinTrace)))
  exact ComputableInPolyTime.optionGetDWithInput hMap (ComputableInPolyTime.const [])

/-- Polynomial-time computability of `horizon`. -/
theorem computableInPolyTime_horizon :
    ComputableInPolyTime horizon (encList (encPair encNat encFinTrace)) encUnary := by
  refine ComputableInPolyTime.foldl'
    (encA := encPair encNat encFinTrace) (encB := encUnary)
    (encL := encList (encPair encNat encFinTrace))
    (list := id) (init := fun _ ↦ 0) (step := fun acc p ↦ max acc p.2.length)
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0) ?_
    (B := fun ρ ↦ (encList (encPair encNat encFinTrace) ρ).length)
    PolyBounded.self ?_
  · have hAcc := ComputableInPolyTime.fst encUnary (encPair encNat encFinTrace)
    have hEl := ComputableInPolyTime.snd encUnary (encPair encNat encFinTrace)
    have hLen : ComputableInPolyTime (fun p : ℕ × (ℕ × FinTrace) ↦ p.2.2.length)
        (encPair encUnary (encPair encNat encFinTrace)) encUnary :=
      (ComputableInPolyTime.length_list (encList encNat)).comp
        ((ComputableInPolyTime.snd encNat encFinTrace).comp hEl)
    exact ComputableInPolyTime.unary_max.comp (hAcc.prod hLen)
  · intro ρ i _
    simp only [encUnary_apply, List.length_replicate]
    have hmem_le :
        ∀ p ∈ ρ.take i, p.2.length ≤ (encList (encPair encNat encFinTrace) ρ).length := by
      intro p hp
      have hp' := List.mem_of_mem_take hp
      have h1 : p.2.length ≤ (encFinTrace p.2).length := by
        generalize p.2 = w
        induction w with
        | nil => simp
        | cons x xs ih =>
          simp only [encFinTrace_apply] at ih ⊢
          simp only [List.length_cons, encList_cons, List.length_append, length_frame]
          omega
      have h2 : (encFinTrace p.2).length ≤ (encPair encNat encFinTrace p).length :=
        length_le_encPair_right encNat encFinTrace p
      have h3 : (encPair encNat encFinTrace p).length ≤
          (encList (encPair encNat encFinTrace) ρ).length := by
        generalize ρ = xs at hp'
        induction xs with
        | nil => cases hp'
        | cons x xs ih =>
          simp only [List.mem_cons] at hp'
          simp only [encList_cons, List.length_append, length_frame]
          rcases hp' with rfl | hxs
          · omega
          · have := ih hxs; omega
      exact h1.trans (h2.trans h3)
    have hfold_le : ∀ (l : List (ℕ × FinTrace)) (acc : ℕ) (B : ℕ),
        acc ≤ B → (∀ p ∈ l, p.2.length ≤ B) →
        l.foldl (fun a p ↦ max a p.2.length) acc ≤ B := by
      intro l
      induction l with
      | nil => intro acc B hacc _; exact hacc
      | cons x xs ih =>
        intro acc B hacc hall
        exact ih (max acc x.2.length) B
          (max_le hacc (hall x (List.mem_cons_self ..)))
          (fun p hp ↦ hall p (List.mem_cons_of_mem _ hp))
    exact hfold_le (ρ.take i) 0 _ (Nat.zero_le _) hmem_le

private theorem computableInPolyTime_atomTable :
    ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × FinTrace)) × (ℕ × ℕ) ↦ atomTable q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encUnary (encList (encPair encNat encFinTrace))) (encPair encNat encNat))
      encBits := by
  let encPar := encPair encUnary (encList (encPair encNat encFinTrace))
  let encIn := encPair encPar (encPair encNat encNat)
  have hPar := ComputableInPolyTime.fst encPar (encPair encNat encNat)
  have hAP := ComputableInPolyTime.snd encPar (encPair encNat encNat)
  have hL := (ComputableInPolyTime.fst encUnary (encList (encPair encNat encFinTrace))).comp hPar
  have hR := (ComputableInPolyTime.snd encUnary (encList (encPair encNat encFinTrace))).comp hPar
  have hA := (ComputableInPolyTime.fst encNat encNat).comp hAP
  have hPi := (ComputableInPolyTime.snd encNat encNat).comp hAP
  have hL1 := ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1)
  refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hL1) ?_
  have hQ := ComputableInPolyTime.fst encIn encUnary
  have hT := ComputableInPolyTime.snd encIn encUnary
  have hW : ComputableInPolyTime (fun x : ((ℕ × List (ℕ × FinTrace)) × (ℕ × ℕ)) × ℕ ↦
      lookupTrace x.1.1.2 x.1.2.2) (encPair encIn encUnary) encFinTrace :=
    computableInPolyTime_lookupTrace.comp ((hR.comp hQ).prod (hPi.comp hQ))
  have hWlen : ComputableInPolyTime (fun x : ((ℕ × List (ℕ × FinTrace)) × (ℕ × ℕ)) × ℕ ↦
      (lookupTrace x.1.1.2 x.1.2.2).length - 1) (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.unary_sub'
      ((ComputableInPolyTime.length_list (encList encNat)).comp hW)
      (ComputableInPolyTime.const 1)
  have hIdx := ComputableInPolyTime.unary_min.comp (hT.prod hWlen)
  have hState := ComputableInPolyTime.listGetDWithInput hW hIdx []
  exact ComputableInPolyTime.contains hState (hA.comp hQ)

private theorem computableInPolyTime_negTable :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ negTable p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hL := ComputableInPolyTime.fst encUnary encBits
  have hV := ComputableInPolyTime.snd encUnary encBits
  have hL1 := ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1)
  refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hL1) ?_
  have hP := ComputableInPolyTime.fst (encPair encUnary encBits) encUnary
  have hT := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.bitsGetDWithInput (hV.comp hP) hT false)

private theorem computableInPolyTime_orTable :
    ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) ↦ orTable p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  let encIn := encPair encUnary (encPair encBits encBits)
  have hL := ComputableInPolyTime.fst encUnary (encPair encBits encBits)
  have hVs := ComputableInPolyTime.snd encUnary (encPair encBits encBits)
  have hV1 := (ComputableInPolyTime.fst encBits encBits).comp hVs
  have hV2 := (ComputableInPolyTime.snd encBits encBits).comp hVs
  have hL1 := ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1)
  refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hL1) ?_
  have hP := ComputableInPolyTime.fst encIn encUnary
  have hT := ComputableInPolyTime.snd encIn encUnary
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bitsGetDWithInput (hV1.comp hP) hT false)
    (ComputableInPolyTime.bitsGetDWithInput (hV2.comp hP) hT false)

private theorem computableInPolyTime_nextTable :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ nextTable p.1 p.2)
      (encPair encUnary encBits) encBits := by
  have hL := ComputableInPolyTime.fst encUnary encBits
  have hV := ComputableInPolyTime.snd encUnary encBits
  have hL1 := ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1)
  refine ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hL1) ?_
  have hP := ComputableInPolyTime.fst (encPair encUnary encBits) encUnary
  have hT := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
  have hIdx := ComputableInPolyTime.unary_min.comp
    ((ComputableInPolyTime.unary_add' hT (ComputableInPolyTime.const 1)).prod (hL.comp hP))
  exact ComputableInPolyTime.bitsGetDWithInput (hV.comp hP) hIdx false

private theorem computableInPolyTime_untilTable :
    ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) ↦ untilTable p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  let encIn := encPair encUnary (encPair encBits encBits)
  have hL := ComputableInPolyTime.fst encUnary (encPair encBits encBits)
  have hVs := ComputableInPolyTime.snd encUnary (encPair encBits encBits)
  have hL1 := ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.const 1)
  have hRev : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) ↦
      (List.range (p.1 + 1)).reverse) encIn (encList encUnary) :=
    (ComputableInPolyTime.listReverse encUnary).comp (ComputableInPolyTime.range.comp hL1)
  refine ComputableInPolyTime.foldlWith
    (encA := encUnary) (encB := encBits) (encL := encList encUnary)
    (encP := encPair encBits encBits)
    (par := Prod.snd) (list := fun p ↦ (List.range (p.1 + 1)).reverse)
    (init := fun _ ↦ []) (step := untilRevStep)
    hVs hRev (ComputableInPolyTime.const []) ?_
    (B := fun p ↦ p.1 + 1) ?_ ?_
  · let encQ := encPair (encPair (encPair encBits encBits) encBits) encUnary
    have hPA := ComputableInPolyTime.fst (encPair (encPair encBits encBits) encBits) encUnary
    have hIdx := ComputableInPolyTime.snd (encPair (encPair encBits encBits) encBits) encUnary
    have hP := (ComputableInPolyTime.fst (encPair encBits encBits) encBits).comp hPA
    have hAcc := (ComputableInPolyTime.snd (encPair encBits encBits) encBits).comp hPA
    have hV1 := (ComputableInPolyTime.fst encBits encBits).comp hP
    have hV2 := (ComputableInPolyTime.snd encBits encBits).comp hP
    have hB1 := ComputableInPolyTime.bitsGetDWithInput hV1 hIdx false
    have hB2 := ComputableInPolyTime.bitsGetDWithInput hV2 hIdx false
    have hHead : ComputableInPolyTime
        (fun q : ((List Bool × List Bool) × List Bool) × ℕ ↦ q.1.2.headD false) encQ encBool :=
      (ComputableInPolyTime.bitsGetDWithInput hAcc (ComputableInPolyTime.const 0) false).of_enc_eq
        fun q ↦ by
          simp only [Function.comp_apply]
          cases q.1.2 <;> rfl
    have hBit := ComputableInPolyTime.bool_or' hB2 (ComputableInPolyTime.bool_and' hB1 hHead)
    have hSing : ComputableInPolyTime (fun b : Bool ↦ [b]) encBool encBits :=
      ComputableInPolyTime.of_finite _
    exact (ComputableInPolyTime.bitsAppend (hSing.comp hBit) hAcc).of_enc_eq fun _ ↦ rfl
  · exact (ComputableInPolyTime.polyBounded hL).add (.const 1)
  · intro p i hi
    simp only [encBits_apply]
    have hfold : ∀ (l : List ℕ) (acc : List Bool),
        (l.foldl (untilRevStep p.2) acc).length = acc.length + l.length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons a as ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        rw [ih]
        simp [untilRevStep]
        omega
    rw [hfold]
    simp only [List.length_nil, Nat.zero_add, List.length_take, List.length_reverse,
      List.length_range]
    exact Nat.min_le_right _ _

private theorem computableInPolyTime_qfStackStep :
    ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × FinTrace)) × List (List Bool)) × (ℕ × ℕ × ℕ) ↦
        qfStackStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (encList (encPair encNat encFinTrace))) (encList encBits))
        (encPair encNat (encPair encNat encNat)))
      (encList encBits) := by
  let encPar := encPair encUnary (encList (encPair encNat encFinTrace))
  let encTok := encPair encNat (encPair encNat encNat)
  let encQ := encPair (encPair encPar (encList encBits)) encTok
  have hPS := ComputableInPolyTime.fst (encPair encPar (encList encBits)) encTok
  have hTok := ComputableInPolyTime.snd (encPair encPar (encList encBits)) encTok
  have hPar := (ComputableInPolyTime.fst encPar (encList encBits)).comp hPS
  have hSt := (ComputableInPolyTime.snd encPar (encList encBits)).comp hPS
  have hL := (ComputableInPolyTime.fst encUnary (encList (encPair encNat encFinTrace))).comp hPar
  have hTag := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp hTok
  have hAP := (ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hTok
  have hTop := ComputableInPolyTime.listHeadDWithInput hSt (ComputableInPolyTime.const [])
  have hTail := (ComputableInPolyTime.listTail encBits).comp hSt
  have hTop2 := ComputableInPolyTime.listHeadDWithInput hTail (ComputableInPolyTime.const [])
  have hTail2 := (ComputableInPolyTime.listTail encBits).comp hTail
  have h0 := ComputableInPolyTime.cons' (computableInPolyTime_atomTable.comp (hPar.prod hAP)) hSt
  have h1 := ComputableInPolyTime.cons' (computableInPolyTime_negTable.comp (hL.prod hTop)) hTail
  have h2 := ComputableInPolyTime.cons'
    (computableInPolyTime_orTable.comp (hL.prod (hTop.prod hTop2))) hTail2
  have h3 := ComputableInPolyTime.cons'
    (computableInPolyTime_untilTable.comp (hL.prod (hTop.prod hTop2))) hTail2
  have h4 := ComputableInPolyTime.cons' (computableInPolyTime_nextTable.comp (hL.prod hTop)) hTail
  have hc0 := ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 0)
  have hc1 := ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 1)
  have hc2 := ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 2)
  have hc3 := ComputableInPolyTime.decide_eq' hTag (ComputableInPolyTime.const 3)
  exact (ComputableInPolyTime.ite hc0 h0
    (ComputableInPolyTime.ite hc1 h1
      (ComputableInPolyTime.ite hc2 h2
        (ComputableInPolyTime.ite hc3 h3 h4)))).of_enc_eq fun q ↦ by
    simp only [qfStackStep, Function.comp_apply, decide_eq_true_eq]

/-- **Combined polynomial-time certificate for `evalQF`**: evaluating a quantifier-free formula
`ψ` on finite trace assignment `ρ` with horizon `L` is computable in polynomial time jointly in
`(L, ρ, ψ)`. -/
theorem computableInPolyTime_evalQF :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × FinTrace)) × QFFormula ↦ evalQF p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encNat encFinTrace))) encQFFormula)
      encBool := by
  let encPar := encPair encUnary (encList (encPair encNat encFinTrace))
  let encTok := encPair encNat (encPair encNat encNat)
  let encIn := encPair encPar encQFFormula
  have hPar := ComputableInPolyTime.fst encPar encQFFormula
  have hPsi := ComputableInPolyTime.snd encPar encQFFormula
  have hL := (ComputableInPolyTime.fst encUnary (encList (encPair encNat encFinTrace))).comp hPar
  have hToks : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × FinTrace)) × QFFormula ↦ p.2.tokens)
      encIn (encList encTok) :=
    (ComputableInPolyTime.of_eq (encIn := encQFFormula) (encOut := encList encTok)
      (f := QFFormula.tokens) fun _ ↦ rfl).comp hPsi
  have hRev := (ComputableInPolyTime.listReverse encTok).comp hToks
  have hFold : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × FinTrace)) × QFFormula ↦
        p.2.tokens.reverse.foldl (qfStackStep p.1) [])
      encIn (encList encBits) := by
    refine ComputableInPolyTime.foldlWith
      (encA := encTok) (encB := encList encBits) (encL := encList encTok) (encP := encPar)
      (par := Prod.fst) (list := fun p ↦ p.2.tokens.reverse)
      (init := fun _ ↦ []) (step := qfStackStep)
      hPar hRev (ComputableInPolyTime.const []) computableInPolyTime_qfStackStep
      (B := fun p ↦ p.2.tokens.length * (2 * (p.1.1 + 1) + 1)) ?_ ?_
    · have hTokLen : PolyBounded (fun p : (ℕ × List (ℕ × FinTrace)) × QFFormula ↦ (encIn p).length)
          (fun p ↦ p.2.tokens.length) :=
        ((ComputableInPolyTime.length_list encTok).comp hToks).polyBounded
      have hLBound : PolyBounded (fun p : (ℕ × List (ℕ × FinTrace)) × QFFormula ↦ (encIn p).length)
          (fun p ↦ 2 * (p.1.1 + 1) + 1) :=
        (((ComputableInPolyTime.polyBounded hL).add (.const 1)).mul (.const 2)).add (.const 1)
          |>.mono fun _ ↦ by simp only [Function.comp_apply]; omega
      exact hTokLen.mul hLBound
    · intro p i hi
      have hinv : ∀ (l : List (ℕ × ℕ × ℕ)) (st : List (List Bool)),
          (∀ v ∈ st, v.length = p.1.1 + 1) →
          (l.foldl (qfStackStep p.1) st).length ≤ st.length + l.length ∧
          ∀ v ∈ l.foldl (qfStackStep p.1) st, v.length = p.1.1 + 1 := by
        intro l
        induction l with
        | nil => intro st hst; exact ⟨le_rfl, hst⟩
        | cons t ts ih =>
          intro st hst
          simp only [List.foldl_cons, List.length_cons]
          have ⟨hl1, hv1⟩ := length_qfStackStep_head_eq p.1 st t
          have ⟨hl2, hv2⟩ := ih _ fun v hv ↦ hv1 v hv hst
          exact ⟨by omega, hv2⟩
      have ⟨hlen_st, hall_st⟩ := hinv (p.2.tokens.reverse.take i) [] (fun _ h ↦ by cases h)
      have hlen_le : ((p.2.tokens.reverse.take i).foldl (qfStackStep p.1) []).length ≤
          p.2.tokens.length := by
        simp only [List.length_nil, Nat.zero_add, List.length_take, List.length_reverse] at hlen_st
        omega
      exact (length_encList_bits_le hall_st).trans (Nat.mul_le_mul_right _ hlen_le)
  have hHeadList := ComputableInPolyTime.listHeadDWithInput hFold (ComputableInPolyTime.const [])
  exact (ComputableInPolyTime.bitsGetDWithInput hHeadList
    (ComputableInPolyTime.const 0) false).of_enc_eq fun p ↦ by
      simp only [evalQF]
      cases ((p.2.tokens.reverse.foldl (qfStackStep p.1) []).headD []) <;> rfl

/-- Combined polynomial-time certificate for `evalQFAuto`. -/
theorem computableInPolyTime_evalQFAuto :
    ComputableInPolyTime
      (fun p : List (ℕ × FinTrace) × QFFormula ↦ evalQFAuto p.1 p.2)
      (encPair (encList (encPair encNat encFinTrace)) encQFFormula)
      encBool := by
  have h1 := ComputableInPolyTime.fst (encList (encPair encNat encFinTrace)) encQFFormula
  have h2 := ComputableInPolyTime.snd (encList (encPair encNat encFinTrace)) encQFFormula
  exact (computableInPolyTime_evalQF.comp
    (((computableInPolyTime_horizon.comp h1).prod h1).prod h2)).of_enc_eq fun _ ↦ rfl

/-! ### Lemma `lemma:noquantifiershyperltl`, Cor. `lemma:noquantifiers`, Cor. `cor:noquantifiers` -/

/-- Build the finite trace assignment corresponding to a mapping `assign` from trace variables to
leaf states of a tree-shaped Kripke structure `K`. -/
@[expose]
def treeFinEnv (K : KripkeStructure) (assign : List (ℕ × ℕ)) : List (ℕ × FinTrace) :=
  assign.map fun p ↦ (p.1, treeTraceOfState K p.2)

/-- Build the finite trace assignment corresponding to a mapping `assign` from trace variables to
indices into a finite list of stuttering traces `T`. -/
@[expose]
def finTracesEnv (T : List FinTrace) (assign : List (ℕ × ℕ)) : List (ℕ × FinTrace) :=
  assign.map fun p ↦ (p.1, T.getD p.2 [])

/-- Empty assignment case of `finTracesEnv`. -/
theorem finTracesEnv_nil (T : List FinTrace) : finTracesEnv T [] = [] := rfl

/-- Cons case of `finTracesEnv`. -/
theorem finTracesEnv_cons (T : List FinTrace) (p : ℕ × ℕ) (assign : List (ℕ × ℕ)) :
    finTracesEnv T (p :: assign) = (p.1, T.getD p.2 []) :: finTracesEnv T assign := rfl

/-- **Lemma `lemma:noquantifiershyperltl` (`main.tex:380-383`)**: On a tree-shaped Kripke structure
`K`, under a fixed trace assignment mapping trace variables to leaves of `K`, any fixed
quantifier-free HyperLTL formula `ψ` can be evaluated in polynomial time in the size of `K` (and
in fact jointly in `(K, assign, ψ)`). -/
theorem evalQF_on_tree_combined_mem_P :
    { p : (KripkeStructure × List (ℕ × ℕ)) × QFFormula |
        p.1.1.IsTreeShaped ∧
        (∀ kv ∈ p.1.2, p.1.1.IsLeaf kv.2) ∧
        QFFormula.satisfies (envOfFin (treeFinEnv p.1.1 p.1.2)) p.2 } ∈
      P (encPair (encPair encKripke (encList (encPair encNat encNat))) encQFFormula) := by
  let encKA := encPair encKripke (encList (encPair encNat encNat))
  let encIn := encPair encKA encQFFormula
  let dec : (KripkeStructure × List (ℕ × ℕ)) × QFFormula → Bool := fun p ↦
    isTreeShapedBool p.1.1 &&
    (p.1.2.all fun kv ↦ decide (kv.2 < p.1.1.numStates) && p.1.1.edges.contains (kv.2, kv.2)) &&
    evalQFAuto (treeFinEnv p.1.1 p.1.2) p.2
  refine ⟨dec, ?_, ?_⟩
  · have hKA := ComputableInPolyTime.fst encKA encQFFormula
    have hPsi := ComputableInPolyTime.snd encKA encQFFormula
    have hK := (ComputableInPolyTime.fst encKripke (encList (encPair encNat encNat))).comp hKA
    have hA := (ComputableInPolyTime.snd encKripke (encList (encPair encNat encNat))).comp hKA
    have h1 := computableInPolyTime_isTreeShapedBool.comp hK
    have h2 : ComputableInPolyTime
        (fun p : (KripkeStructure × List (ℕ × ℕ)) × QFFormula ↦
          p.1.2.all fun kv ↦ decide (kv.2 < p.1.1.numStates) && p.1.1.edges.contains (kv.2, kv.2))
        encIn encBool := by
      refine ComputableInPolyTime.allWithInput hA ?_
      have hIn := ComputableInPolyTime.fst encIn (encPair encNat encNat)
      have hKV := ComputableInPolyTime.snd encIn (encPair encNat encNat)
      have hV := (ComputableInPolyTime.snd encNat encNat).comp hKV
      have hK' := hK.comp hIn
      have hN := (ComputableInPolyTime.unary_to_binary.comp
        computableInPolyTime_kripke_numStates).comp hK'
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.binary_lt' hV hN)
        (ComputableInPolyTime.contains (computableInPolyTime_kripke_edges.comp hK') (hV.prod hV))
    have hEnv : ComputableInPolyTime
        (fun p : (KripkeStructure × List (ℕ × ℕ)) × QFFormula ↦
          p.1.2.map fun kv ↦
            (kv.1, if kv.2 < p.1.1.numStates then treeTraceOfState p.1.1 kv.2 else []))
        encIn (encList (encPair encNat encFinTrace)) := by
      refine ComputableInPolyTime.mapWithInput hA ?_
      have hIn := ComputableInPolyTime.fst encIn (encPair encNat encNat)
      have hKV := ComputableInPolyTime.snd encIn (encPair encNat encNat)
      have hVar := (ComputableInPolyTime.fst encNat encNat).comp hKV
      have hState := (ComputableInPolyTime.snd encNat encNat).comp hKV
      have hK' := hK.comp hIn
      have hStateU : ComputableInPolyTime
          (fun q : ((KripkeStructure × List (ℕ × ℕ)) × QFFormula) × (ℕ × ℕ) ↦
            min q.1.1.1.numStates q.2.2)
          (encPair encIn (encPair encNat encNat)) encUnary :=
        ComputableInPolyTime.binary_min_unary'
          (computableInPolyTime_kripke_numStates.comp hK') hState
      have hTrace : ComputableInPolyTime
          (fun q : ((KripkeStructure × List (ℕ × ℕ)) × QFFormula) × (ℕ × ℕ) ↦
            treeTraceOfState q.1.1.1 (min q.1.1.1.numStates q.2.2))
          (encPair encIn (encPair encNat encNat)) encFinTrace := by
        have hPath : ComputableInPolyTime
            (fun q : ((KripkeStructure × List (ℕ × ℕ)) × QFFormula) × (ℕ × ℕ) ↦
              treeStatePath q.1.1.1 (min q.1.1.1.numStates q.2.2))
            (encPair encIn (encPair encNat encNat)) (encList encNat) :=
          computableInPolyTime_treeStatePath.comp (hK'.prod hStateU)
        refine ComputableInPolyTime.mapWithInput hPath ?_
        have hOuter := ComputableInPolyTime.fst (encPair encIn (encPair encNat encNat)) encNat
        have hV := ComputableInPolyTime.snd (encPair encIn (encPair encNat encNat)) encNat
        have hK'' := hK'.comp hOuter
        exact ComputableInPolyTime.listGetD_binary (encA := encList encNat) []
          (computableInPolyTime_kripke_labels.comp hK'') hV
      have hTraceFull : ComputableInPolyTime
          (fun q : ((KripkeStructure × List (ℕ × ℕ)) × QFFormula) × (ℕ × ℕ) ↦
            if q.2.2 < q.1.1.1.numStates then treeTraceOfState q.1.1.1 q.2.2 else [])
          (encPair encIn (encPair encNat encNat)) encFinTrace := by
        have hLt := ComputableInPolyTime.binary_lt' hState
          ((ComputableInPolyTime.unary_to_binary.comp
            computableInPolyTime_kripke_numStates).comp hK')
        exact (ComputableInPolyTime.ite hLt hTrace (ComputableInPolyTime.const [])).of_enc_eq
          fun q ↦ by
            simp only [Function.comp_apply, decide_eq_true_eq]
            split_ifs with hlt
            · rw [min_eq_right (Nat.le_of_lt hlt)]
            · rfl
      exact hVar.prod hTraceFull
    have h3 : ComputableInPolyTime
        (fun p : (KripkeStructure × List (ℕ × ℕ)) × QFFormula ↦
          evalQFAuto (p.1.2.map fun kv ↦
            (kv.1, if kv.2 < p.1.1.numStates then treeTraceOfState p.1.1 kv.2 else [])) p.2)
        encIn encBool :=
      (computableInPolyTime_evalQFAuto.comp (hEnv.prod hPsi)).of_enc_eq fun _ ↦ rfl
    have hFull := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3
    exact hFull.of_enc_eq fun p ↦ by
      simp only [dec, Function.comp_apply]
      congr 1
      by_cases hall : (p.1.2.all fun kv ↦
          decide (kv.2 < p.1.1.numStates) && p.1.1.edges.contains (kv.2, kv.2)) = true
      · have hmap : (p.1.2.map fun kv ↦
            (kv.1, if kv.2 < p.1.1.numStates then treeTraceOfState p.1.1 kv.2 else [])) =
            treeFinEnv p.1.1 p.1.2 := by
          apply List.map_congr_left
          intro kv hkv
          have hkv' := List.all_eq_true.mp hall kv hkv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hkv'
          simp [hkv'.1]
        rw [hmap]
      · have hf : (p.1.2.all fun kv ↦
            decide (kv.2 < p.1.1.numStates) && p.1.1.edges.contains (kv.2, kv.2)) = false :=
          Bool.eq_false_iff.mpr hall
        rw [hf]
        simp
  · intro p
    simp only [dec, Set.mem_ofPred_eq, Bool.and_eq_true, isTreeShapedBool_eq_true_iff,
      List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem, evalQFAuto_eq_true_iff,
      KripkeStructure.isLeaf_iff, and_assoc]

/-- **Lemma `lemma:noquantifiershyperltl` (`main.tex:380-383`)** (data complexity): for any fixed
quantifier-free HyperLTL formula `ψ`, evaluating `ψ` on a tree-shaped Kripke structure `K` under a
given leaf trace assignment is in `P`. -/
theorem evalQF_on_tree_mem_P (ψ : QFFormula) :
    { p : KripkeStructure × List (ℕ × ℕ) |
        p.1.IsTreeShaped ∧
        (∀ kv ∈ p.2, p.1.IsLeaf kv.2) ∧
        QFFormula.satisfies (envOfFin (treeFinEnv p.1 p.2)) ψ } ∈
      P (encPair encKripke (encList (encPair encNat encNat))) := by
  obtain ⟨dec, hdec, hiff⟩ := evalQF_on_tree_combined_mem_P
  refine ⟨fun p ↦ dec (p, ψ), hdec.comp (ComputableInPolyTime.id'.prod (.const ψ)), fun p ↦ ?_⟩
  exact hiff (p, ψ)

/-- **Corollary `lemma:noquantifiers` (`main.tex:385-388`)**: on a tree-shaped Kripke structure `K`,
under fixed trace and trace-set assignments, a quantifier-free Hyper²LTL formula `Formula.qf ψ`
can be evaluated in polynomial time in the size of `K` (and jointly in `(K, assign, sets, ψ)`). -/
theorem evalQF_on_tree_with_sets_mem_P (ψ : QFFormula) :
    { p : (KripkeStructure × List (ℕ × ℕ)) × List (ℕ × List ℕ) |
        p.1.1.IsTreeShaped ∧
        (∀ kv ∈ p.1.2, p.1.1.IsLeaf kv.2) ∧
        Formula.satisfies p.1.1.traces (envOfFin (treeFinEnv p.1.1 p.1.2))
          (fun X ↦ { t | ∃ s ∈ ((p.2.find? fun q ↦ decide (q.1 = X)).map Prod.snd).getD [],
            t = (treeTraceOfState p.1.1 s).toTrace }) (.qf ψ) } ∈
      P (encPair (encPair encKripke (encList (encPair encNat encNat)))
          (encList (encPair encNat (encList encNat)))) := by
  obtain ⟨dec, hdec, hiff⟩ := evalQF_on_tree_mem_P ψ
  refine ⟨fun p ↦ dec p.1,
    hdec.comp (ComputableInPolyTime.fst _ _), fun p ↦ ?_⟩
  exact hiff p.1

/-- **Corollary `cor:noquantifiers` (`main.tex:393-396`)**: given a finite list of stuttering traces
`T` and a trace assignment indexing into `T`, a quantifier-free Hyper²LTL formula `ψ` can be
evaluated in polynomial time in the size of `T` (and jointly in `(T, assign, ψ)`). -/
theorem evalQF_on_finTraces_mem_P :
    { p : (List FinTrace × List (ℕ × ℕ)) × QFFormula |
        (∀ kv ∈ p.1.2, kv.2 < p.1.1.length) ∧
        QFFormula.satisfies (envOfFin (finTracesEnv p.1.1 p.1.2)) p.2 } ∈
      P (encPair (encPair (encList encFinTrace) (encList (encPair encNat encNat)))
        encQFFormula) := by
  let encTA := encPair (encList encFinTrace) (encList (encPair encNat encNat))
  let encIn := encPair encTA encQFFormula
  let dec : (List FinTrace × List (ℕ × ℕ)) × QFFormula → Bool := fun p ↦
    (p.1.2.all fun kv ↦ decide (kv.2 < p.1.1.length)) &&
    evalQFAuto (finTracesEnv p.1.1 p.1.2) p.2
  refine ⟨dec, ?_, ?_⟩
  · have hTA := ComputableInPolyTime.fst encTA encQFFormula
    have hPsi := ComputableInPolyTime.snd encTA encQFFormula
    have hT := (ComputableInPolyTime.fst (encList encFinTrace)
      (encList (encPair encNat encNat))).comp hTA
    have hA := (ComputableInPolyTime.snd (encList encFinTrace)
      (encList (encPair encNat encNat))).comp hTA
    have hTlenU := (ComputableInPolyTime.length_list encFinTrace).comp hT
    have hTlenB := ComputableInPolyTime.unary_to_binary.comp hTlenU
    have h1 : ComputableInPolyTime
        (fun p : (List FinTrace × List (ℕ × ℕ)) × QFFormula ↦
          p.1.2.all fun kv ↦ decide (kv.2 < p.1.1.length))
        encIn encBool := by
      refine ComputableInPolyTime.allWithInput hA ?_
      have hIn := ComputableInPolyTime.fst encIn (encPair encNat encNat)
      have hKV := ComputableInPolyTime.snd encIn (encPair encNat encNat)
      exact ComputableInPolyTime.binary_lt'
        ((ComputableInPolyTime.snd encNat encNat).comp hKV) (hTlenB.comp hIn)
    have hEnv : ComputableInPolyTime
        (fun p : (List FinTrace × List (ℕ × ℕ)) × QFFormula ↦ finTracesEnv p.1.1 p.1.2)
        encIn (encList (encPair encNat encFinTrace)) := by
      refine ComputableInPolyTime.mapWithInput hA ?_
      have hIn := ComputableInPolyTime.fst encIn (encPair encNat encNat)
      have hKV := ComputableInPolyTime.snd encIn (encPair encNat encNat)
      have hVar := (ComputableInPolyTime.fst encNat encNat).comp hKV
      have hIdx := (ComputableInPolyTime.snd encNat encNat).comp hKV
      have hGet := ComputableInPolyTime.listGetD_binary (encA := encFinTrace) [] (hT.comp hIn) hIdx
      exact hVar.prod hGet
    exact (ComputableInPolyTime.bool_and' h1
      (computableInPolyTime_evalQFAuto.comp (hEnv.prod hPsi))).of_enc_eq fun _ ↦ rfl
  · intro p
    simp only [dec, Set.mem_ofPred_eq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      evalQFAuto_eq_true_iff]

end Papers.arxiv_2601_12361
