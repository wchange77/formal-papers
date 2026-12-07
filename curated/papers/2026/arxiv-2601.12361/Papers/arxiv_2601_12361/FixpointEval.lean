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
public import Papers.arxiv_2601_12361.QFEval
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Polynomial-Time Model Checking of Fixpoint Hyper²LTL_fp on Finite Trace Lists and Trees

This module constructs a polynomial-time evaluator `evalFp` for any fixed Fixpoint Hyper²LTL_fp
formula `φ` over an arbitrary finite list of stuttering traces `T : List FinTrace`, using bitmask
Kleene iteration for least fixpoints. Composing `evalFp` with `extractTreeTraces` proves
Lemma `proofs:fppcomplete:inp` (`MC[Fixpoint, Tree] ∈ P`). The same `evalFp` also powers
Lemma `proofs:fpexpcomplete:inexp` (`MC[Fixpoint, Acyclic] ∈ EXP`) in Section 4.

## Main definitions

* `setOfTraces`, `setOfMask`, `lookupMask`, `setEnvOfMask`: bitmask representation of trace sets.
* `evalRuleBinders`, `fpMaskStep`, `fpLfpMask`, `evalFp`: finite Kleene fixpoint evaluator.

## Main results

* `evalFp_eq_true_iff`: exact soundness and completeness of `evalFp`.
* `computableInPolyTime_evalFp`: polynomial-time computability of `evalFp` for every fixed `φ`.
* `mcFixpointTree_mem_P`: **Lemma `proofs:fppcomplete:inp`** (`MC[Fixpoint, Tree] ∈ P`).
-/

public section

namespace Papers.arxiv_2601_12361

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Bitmask Representation of Finite Trace Sets -/

/-- The set of infinite traces represented by a finite list of stuttering traces `T`. -/
@[expose]
def setOfTraces (T : List FinTrace) : Set Trace :=
  { t | ∃ w ∈ T, t = w.toTrace }

/-- The subset of `setOfTraces T` selected by a Boolean bitmask `mask`. -/
@[expose]
def setOfMask (T : List FinTrace) (mask : List Bool) : Set Trace :=
  { t | ∃ i < T.length, mask.getD i false = true ∧ t = (T.getD i []).toTrace }

/-- Look up the bitmask assigned to trace-set variable `X` in an association list `Δ`. -/
@[expose]
def lookupMask (Δ : List (ℕ × List Bool)) (X : ℕ) : List Bool :=
  ((Δ.find? fun p ↦ decide (p.1 = X)).map Prod.snd).getD []

/-- Lift a finite bitmask trace-set assignment `Δ` to a semantic trace-set assignment over `T`. -/
@[expose]
def setEnvOfMask (T : List FinTrace) (Δ : List (ℕ × List Bool)) : ℕ → Set Trace :=
  fun X ↦ setOfMask T (lookupMask Δ X)

/-- Membership characterization for `setOfMask`. -/
theorem mem_setOfMask_iff (T : List FinTrace) (mask : List Bool) (t : Trace) :
    t ∈ setOfMask T mask ↔
      ∃ i < T.length, mask.getD i false = true ∧ t = (T.getD i []).toTrace := Iff.rfl

/-- Evaluation of `setEnvOfMask` at a trace-set variable `X`. -/
theorem setEnvOfMask_apply (T : List FinTrace) (Δ : List (ℕ × List Bool)) (X : ℕ) :
    setEnvOfMask T Δ X = setOfMask T (lookupMask Δ X) := rfl

theorem setOfTraces_finite (T : List FinTrace) : (setOfTraces T).Finite := by
  have heq : setOfTraces T = FinTrace.toTrace '' (T.toFinset : Set FinTrace) := by
    ext t
    simp [setOfTraces, eq_comm]
  rw [heq]
  exact (Finset.finite_toSet _).image _

theorem setOfTraces_ncard_le (T : List FinTrace) : (setOfTraces T).ncard ≤ T.length := by
  have heq : setOfTraces T = FinTrace.toTrace '' (T.toFinset : Set FinTrace) := by
    ext t
    simp [setOfTraces, eq_comm]
  rw [heq]
  calc
    (FinTrace.toTrace '' (T.toFinset : Set FinTrace)).ncard
        ≤ (T.toFinset : Set FinTrace).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = T.toFinset.card := Set.ncard_coe_finset _
    _ ≤ T.length := List.toFinset_card_le _

theorem setOfMask_subset_setOfTraces (T : List FinTrace) (mask : List Bool) :
    setOfMask T mask ⊆ setOfTraces T := by
  rintro t ⟨i, hi, _, rfl⟩
  refine ⟨T.getD i [], ?_, rfl⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem setOfMask_replicate_true (T : List FinTrace) :
    setOfMask T (List.replicate T.length true) = setOfTraces T := by
  ext t
  simp only [setOfMask, setOfTraces, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, _, rfl⟩
    refine ⟨T[i], List.getElem_mem hi, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    refine ⟨i, hi, ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
        List.getElem_replicate]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem setOfMask_replicate_false (T : List FinTrace) :
    setOfMask T (List.replicate T.length false) = ∅ := by
  ext t
  simp only [setOfMask, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro i hi htrue
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
    List.getElem_replicate] at htrue
  cases htrue

theorem lookupMask_cons (X : ℕ) (mask : List Bool) (Δ : List (ℕ × List Bool)) (Y : ℕ) :
    lookupMask ((X, mask) :: Δ) Y = if Y = X then mask else lookupMask Δ Y := by
  unfold lookupMask
  by_cases hYX : Y = X
  · subst hYX
    simp
  · have hne : X ≠ Y := Ne.symm hYX
    simp [hYX, hne]

theorem setEnvOfMask_cons (T : List FinTrace) (X : ℕ) (mask : List Bool)
    (Δ : List (ℕ × List Bool)) :
    setEnvOfMask T ((X, mask) :: Δ) = Function.update (setEnvOfMask T Δ) X (setOfMask T mask) := by
  funext Y
  simp only [setEnvOfMask, lookupMask_cons, Function.update]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem setEnvOfMask_init (T : List FinTrace) :
    setEnvOfMask T [(globalSetVar, List.replicate T.length true)] =
      Formula.initSetEnv (setOfTraces T) := by
  funext Y
  simp only [setEnvOfMask, lookupMask_cons, Formula.initSetEnv_apply]
  split_ifs with h
  · exact setOfMask_replicate_true T
  · ext t
    simp [setOfMask, lookupMask]

/-! ### Finite Fixpoint Rule Evaluator and Kleene Iteration -/

/-- Check whether there exists an instantiation of the remaining rule binders `bs` (starting at
index `offset`) from `Δ` that binds binder `targetIdx` to trace index `j` and satisfies `step`. -/
@[expose]
def evalRuleBinders (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (step : QFFormula) (targetIdx j : ℕ) :
    ℕ → List (ℕ × ℕ) → Bool
  | _, [] => evalQFAuto ρ step
  | offset, (π, Y) :: rest =>
      if offset = targetIdx then
        (lookupMask Δ Y).getD j false &&
        evalRuleBinders T ((π, T.getD j []) :: ρ) Δ step targetIdx j (offset + 1) rest
      else
        (List.range T.length).any fun i ↦
          (lookupMask Δ Y).getD i false &&
          evalRuleBinders T ((π, T.getD i []) :: ρ) Δ step targetIdx j (offset + 1) rest

/-- One Kleene bitmask iteration step for a fixpoint quantifier `(X, ∨, rules)`. -/
@[expose]
def fpMaskStep (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (rules : List FixpointRule) (mask : List Bool) :
    List Bool :=
  (List.range T.length).map fun j ↦
    mask.getD j false ||
    rules.any fun r ↦
      decide (r.targetIdx < r.binders.length) &&
      evalRuleBinders T ρ ((X, mask) :: Δ) r.step r.targetIdx j 0 r.binders

/-- Compute the least-fixpoint bitmask by iterating `fpMaskStep` `T.length` times from the all-false
bitmask. -/
@[expose]
def fpLfpMask (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (rules : List FixpointRule) : List Bool :=
  (fpMaskStep T ρ Δ X rules)^[T.length] (List.replicate T.length false)

/-- Evaluate a Fixpoint Hyper²LTL_fp formula `φ` over a finite list of stuttering traces `T`. -/
@[expose]
def evalFp (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) : FpFormula → Bool
  | .fixpoint X rules φ =>
      evalFp T ρ ((X, fpLfpMask T ρ Δ X rules) :: Δ) φ
  | .forallTrace π X φ =>
      (List.range T.length).all fun i ↦
        !((lookupMask Δ X).getD i false) || evalFp T ((π, T.getD i []) :: ρ) Δ φ
  | .existsTrace π X φ =>
      (List.range T.length).any fun i ↦
        (lookupMask Δ X).getD i false && evalFp T ((π, T.getD i []) :: ρ) Δ φ
  | .qf ψ => evalQFAuto ρ ψ

private theorem evalRuleBinders_eq_true_iff (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (step : QFFormula) (targetIdx j : ℕ) (hj : j < T.length)
    (offset : ℕ) (bs : List (ℕ × ℕ)) :
    evalRuleBinders T ρ Δ step targetIdx j offset bs = true ↔
      ∃ (idxFn : Fin bs.length → ℕ),
        (∀ i, idxFn i < T.length ∧ (lookupMask Δ (bs[i].2)).getD (idxFn i) false = true) ∧
        (∀ i, offset + i.1 = targetIdx → idxFn i = j) ∧
        QFFormula.satisfies
          (assignBinders (envOfFin ρ) bs (fun i ↦ (T.getD (idxFn i) []).toTrace)) step := by
  induction bs generalizing ρ offset with
  | nil =>
    simp only [evalRuleBinders, evalQFAuto_eq_true_iff, assignBinders_nil]
    constructor
    · intro h
      exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, h⟩
    · rintro ⟨_, _, _, h⟩
      exact h
  | cons b rest ih =>
    rcases b with ⟨π, Y⟩
    simp only [evalRuleBinders]
    split_ifs with hEq
    · simp only [Bool.and_eq_true, ih ((π, T.getD j []) :: ρ) (offset + 1)]
      constructor
      · rintro ⟨hmask, idxRest, hrest_ok, hrest_eq, hsat⟩
        let idxFn : Fin (rest.length + 1) → ℕ := Fin.cases j idxRest
        refine ⟨idxFn, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact ⟨hj, hmask⟩
          · intro k; exact hrest_ok k
        · intro i
          refine Fin.cases (fun _ ↦ rfl) (fun k hi ↦ ?_) i
          simp only [Fin.val_succ] at hi
          omega
        · simp only [assignBinders_cons, idxFn, Fin.cases_zero, Fin.cases_succ, ← envOfFin_cons]
          exact hsat
      · rintro ⟨idxFn, hok, heq, hsat⟩
        have h0 : idxFn 0 = j := heq 0 (by simp [hEq])
        refine ⟨by simpa [h0] using (hok 0).2, fun k ↦ idxFn k.succ,
          fun k ↦ hok k.succ, fun k hk ↦ by omega, ?_⟩
        simp only [assignBinders_cons, h0, ← envOfFin_cons] at hsat
        exact hsat
    · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true,
        ih _ (offset + 1)]
      constructor
      · rintro ⟨i0, hi0, hmask, idxRest, hrest_ok, hrest_eq, hsat⟩
        let idxFn : Fin (rest.length + 1) → ℕ := Fin.cases i0 idxRest
        refine ⟨idxFn, ?_, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact ⟨hi0, hmask⟩
          · intro k; exact hrest_ok k
        · intro i
          refine Fin.cases (fun hi ↦ ?_) (fun k hi ↦ ?_) i
          · simp only [Fin.val_zero, Nat.add_zero] at hi
            exact (hEq hi).elim
          · simp only [Fin.val_succ] at hi
            exact hrest_eq k (by omega)
        · simp only [assignBinders_cons, idxFn, Fin.cases_zero, Fin.cases_succ, ← envOfFin_cons]
          exact hsat
      · rintro ⟨idxFn, hok, heq, hsat⟩
        refine ⟨idxFn 0, (hok 0).1, (hok 0).2, fun k ↦ idxFn k.succ,
          fun k ↦ hok k.succ, fun k hk ↦ heq k.succ (by simp only [Fin.val_succ]; omega), ?_⟩
        simp only [assignBinders_cons, ← envOfFin_cons] at hsat
        exact hsat

private theorem setOfMask_fpMaskStep (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (rules : List FixpointRule) (mask : List Bool) :
    setOfMask T (fpMaskStep T ρ Δ X rules mask) =
      fixpointStep (envOfFin ρ) (setEnvOfMask T Δ) X rules (setOfMask T mask) := by
  ext t
  simp only [fixpointStep_eq, Set.mem_union, Set.mem_iUnion, FixpointRule.mem_stepSet_iff]
  constructor
  · rintro ⟨j, hj, hstep, rfl⟩
    simp only [fpMaskStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
    rcases hstep with hprev | ⟨r, hr, hM, htrig⟩
    · left
      exact ⟨j, hj, hprev, rfl⟩
    · right
      obtain ⟨idxFn, hok, heq, hsat⟩ :=
        (evalRuleBinders_eq_true_iff T ρ ((X, mask) :: Δ) r.step r.targetIdx j hj 0
          r.binders).mp htrig
      refine ⟨r, hr, hM, fun i ↦ (T.getD (idxFn i) []).toTrace, fun i ↦ ?_, hsat, ?_⟩
      · rw [← setEnvOfMask_cons]
        exact ⟨idxFn i, (hok i).1, (hok i).2, rfl⟩
      · have hjEq : idxFn ⟨r.targetIdx, hM⟩ = j := heq ⟨r.targetIdx, hM⟩ (by simp)
        dsimp only
        rw [hjEq]
  · rintro (⟨j, hj, hprev, rfl⟩ | ⟨r, hr, hM, ts, hts, hsat, rfl⟩)
    · refine ⟨j, hj, ?_, rfl⟩
      simp only [fpMaskStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, Option.getD_some, Bool.or_eq_true]
      left
      exact hprev
    · have hmem : ∀ i : Fin r.binders.length,
          ∃ k < T.length,
            (lookupMask ((X, mask) :: Δ) (r.binders[i].2)).getD k false = true ∧
            ts i = (T.getD k []).toTrace := by
        intro i
        have hi := hts i
        rw [← setEnvOfMask_cons] at hi
        exact hi
      classical
      let idxFn : Fin r.binders.length → ℕ := fun i ↦ (hmem i).choose
      have hidx_ok : ∀ i, idxFn i < T.length ∧
          (lookupMask ((X, mask) :: Δ) (r.binders[i].2)).getD (idxFn i) false = true :=
        fun i ↦ ⟨(hmem i).choose_spec.1, (hmem i).choose_spec.2.1⟩
      have hidx_tr : (fun i ↦ (T.getD (idxFn i) []).toTrace) = ts := by
        funext i
        exact (hmem i).choose_spec.2.2.symm
      let j := idxFn ⟨r.targetIdx, hM⟩
      have hj : j < T.length := (hidx_ok ⟨r.targetIdx, hM⟩).1
      refine ⟨j, hj, ?_, (hmem ⟨r.targetIdx, hM⟩).choose_spec.2.2⟩
      simp only [fpMaskStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hj, Option.map_some, Option.getD_some, Bool.or_eq_true,
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      right
      refine ⟨r, hr, hM, ?_⟩
      rw [evalRuleBinders_eq_true_iff T ρ ((X, mask) :: Δ) r.step r.targetIdx j hj 0 r.binders]
      refine ⟨idxFn, hidx_ok, fun i hi ↦ ?_, by rwa [hidx_tr]⟩
      have hi_eq : i = ⟨r.targetIdx, hM⟩ := Fin.ext (by dsimp only; omega)
      rw [hi_eq]

private theorem setOfMask_fpLfpMask (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (X : ℕ) (rules : List FixpointRule) :
    setOfMask T (fpLfpMask T ρ Δ X rules) =
      fixpointLfp (setOfTraces T) (envOfFin ρ) (setEnvOfMask T Δ) X rules := by
  have hiter : ∀ k,
      setOfMask T ((fpMaskStep T ρ Δ X rules)^[k] (List.replicate T.length false)) =
        (fixpointStep (envOfFin ρ) (setEnvOfMask T Δ) X rules)^[k] ∅ := by
    intro k
    induction k with
    | zero =>
      simp [setOfMask_replicate_false]
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        setOfMask_fpMaskStep, ih]
  rw [fpLfpMask, hiter]
  have hΔ : ∀ Y, setEnvOfMask T Δ Y ⊆ setOfTraces T :=
    fun Y ↦ setOfMask_subset_setOfTraces T (lookupMask Δ Y)
  have hfin := setOfTraces_finite T
  have hncard := setOfTraces_ncard_le T
  have hlfp := fixpointIter_eq_lfp (ρ := envOfFin ρ) hfin hΔ X rules
  have hfix : fixpointStep (envOfFin ρ) (setEnvOfMask T Δ) X rules
      (fixpointLfp (setOfTraces T) (envOfFin ρ) (setEnvOfMask T Δ) X rules) =
      fixpointLfp (setOfTraces T) (envOfFin ρ) (setEnvOfMask T Δ) X rules :=
    (rulesHold_iff_fixpointStep_eq _ _ _ _ _).mp (rulesHold_fixpointLfp _ _ _ _ _)
  have hconst : ∀ d,
      (fixpointStep (envOfFin ρ) (setEnvOfMask T Δ) X rules)^[d]
        (fixpointLfp (setOfTraces T) (envOfFin ρ) (setEnvOfMask T Δ) X rules) =
        fixpointLfp (setOfTraces T) (envOfFin ρ) (setEnvOfMask T Δ) X rules := by
    intro d
    induction d with
    | zero => rfl
    | succ d ihd =>
      rw [Function.iterate_succ_apply', ihd, hfix]
  have hsplit : T.length = (T.length - (setOfTraces T).ncard) + (setOfTraces T).ncard := by omega
  rw [hsplit, Function.iterate_add_apply, hlfp, hconst]

/-- **Soundness and completeness of `evalFp`**: for every Fixpoint Hyper²LTL_fp formula `φ`,
`evalFp T ρ Δ φ = true` iff `envOfFin ρ, setEnvOfMask T Δ ⊨_{setOfTraces T} φ`. -/
theorem evalFp_eq_true_iff (T : List FinTrace) (ρ : List (ℕ × FinTrace))
    (Δ : List (ℕ × List Bool)) (φ : FpFormula) :
    evalFp T ρ Δ φ = true ↔
      FpFormula.satisfies (setOfTraces T) (envOfFin ρ) (setEnvOfMask T Δ) φ := by
  induction φ generalizing ρ Δ with
  | qf ψ =>
    exact evalQFAuto_eq_true_iff ρ ψ
  | forallTrace π X φ ih =>
    simp only [evalFp, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      ih, FpFormula.satisfies_forallTrace, setEnvOfMask, setOfMask, Set.mem_ofPred_eq]
    constructor
    · rintro h t ⟨i, hi, hmask, rfl⟩
      rcases h i hi with hfalse | hsat
      · rw [hmask] at hfalse; cases hfalse
      · rwa [envOfFin_cons] at hsat
    · intro h i hi
      by_cases hmask : (lookupMask Δ X).getD i false = true
      · right
        rw [envOfFin_cons]
        exact h (T.getD i []).toTrace ⟨i, hi, hmask, rfl⟩
      · left
        exact Bool.eq_false_iff.mpr hmask
  | existsTrace π X φ ih =>
    simp only [evalFp, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      ih, FpFormula.satisfies_existsTrace, setEnvOfMask, setOfMask, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, hmask, hsat⟩
      refine ⟨(T.getD i []).toTrace, ⟨i, hi, hmask, rfl⟩, ?_⟩
      rwa [envOfFin_cons] at hsat
    · rintro ⟨t, ⟨i, hi, hmask, rfl⟩, hsat⟩
      refine ⟨i, hi, hmask, ?_⟩
      rwa [envOfFin_cons]
  | fixpoint X rules φ ih =>
    have hΔ : ∀ Y, setEnvOfMask T Δ Y ⊆ setOfTraces T :=
      fun Y ↦ setOfMask_subset_setOfTraces T (lookupMask Δ Y)
    rw [evalFp, ih, setEnvOfMask_cons, setOfMask_fpLfpMask,
      FpFormula.satisfies_fixpoint_iff hΔ]

/-! ### Polynomial-Time Certificate for `evalFp` and Lemma `proofs:fppcomplete:inp` -/

private theorem computableInPolyTime_lookupMask :
    ComputableInPolyTime (fun p : List (ℕ × List Bool) × ℕ ↦ lookupMask p.1 p.2)
      (encPair (encList (encPair encNat encBits)) encNat) encBits := by
  have hD := ComputableInPolyTime.fst (encList (encPair encNat encBits)) encNat
  have hX := ComputableInPolyTime.snd (encList (encPair encNat encBits)) encNat
  have hFind : ComputableInPolyTime
      (fun p : List (ℕ × List Bool) × ℕ ↦ p.1.find? fun q ↦ decide (q.1 = p.2))
      (encPair (encList (encPair encNat encBits)) encNat)
      (encOption (encPair encNat encBits)) := by
    refine ComputableInPolyTime.findWithInput hD ?_
    have hDX := ComputableInPolyTime.fst
      (encPair (encList (encPair encNat encBits)) encNat) (encPair encNat encBits)
    have hQ := ComputableInPolyTime.snd
      (encPair (encList (encPair encNat encBits)) encNat) (encPair encNat encBits)
    exact ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.fst encNat encBits).comp hQ) (hX.comp hDX)
  have hMap : ComputableInPolyTime
      (fun p : List (ℕ × List Bool) × ℕ ↦
        (p.1.find? fun q ↦ decide (q.1 = p.2)).map Prod.snd)
      (encPair (encList (encPair encNat encBits)) encNat) (encOption encBits) :=
    ComputableInPolyTime.optionMapWithInput hFind
      ((ComputableInPolyTime.snd encNat encBits).comp
        (ComputableInPolyTime.snd
          (encPair (encList (encPair encNat encBits)) encNat)
          (encPair encNat encBits)))
  exact ComputableInPolyTime.optionGetDWithInput hMap (ComputableInPolyTime.const [])

private abbrev FpEvalState : Type :=
  List FinTrace × (List (ℕ × FinTrace) × List (ℕ × List Bool))

private abbrev encFpEvalState : FpEvalState ↪ List Bool :=
  encPair (encList encFinTrace)
    (encPair (encList (encPair encNat encFinTrace)) (encList (encPair encNat encBits)))

private theorem computableInPolyTime_evalRuleBinders (step : QFFormula) (targetIdx : ℕ)
    (offset : ℕ) (bs : List (ℕ × ℕ)) :
    ComputableInPolyTime
      (fun p : FpEvalState × ℕ ↦
        evalRuleBinders p.1.1 p.1.2.1 p.1.2.2 step targetIdx p.2 offset bs)
      (encPair encFpEvalState encUnary) encBool := by
  induction bs generalizing offset with
  | nil =>
    have hSt := ComputableInPolyTime.fst encFpEvalState encUnary
    have hRho := (ComputableInPolyTime.fst (encList (encPair encNat encFinTrace))
      (encList (encPair encNat encBits))).comp
      ((ComputableInPolyTime.snd (encList encFinTrace)
        (encPair (encList (encPair encNat encFinTrace))
          (encList (encPair encNat encBits)))).comp hSt)
    exact (computableInPolyTime_evalQFAuto.comp
      (hRho.prod (ComputableInPolyTime.const step))).of_enc_eq fun _ ↦ rfl
  | cons b rest ih =>
    rcases b with ⟨π, Y⟩
    have hSt := ComputableInPolyTime.fst encFpEvalState encUnary
    have hJ := ComputableInPolyTime.snd encFpEvalState encUnary
    have hT := (ComputableInPolyTime.fst (encList encFinTrace) _).comp hSt
    have hRD := (ComputableInPolyTime.snd (encList encFinTrace) _).comp hSt
    have hRho := (ComputableInPolyTime.fst (encList (encPair encNat encFinTrace)) _).comp hRD
    have hDel := (ComputableInPolyTime.snd (encList (encPair encNat encFinTrace)) _).comp hRD
    have hMaskY := computableInPolyTime_lookupMask.comp (hDel.prod (ComputableInPolyTime.const Y))
    by_cases hEq : offset = targetIdx
    · have hBit := ComputableInPolyTime.bitsGetDWithInput hMaskY hJ false
      have hTraceJ := ComputableInPolyTime.listGetDWithInput hT hJ []
      have hRho' := ComputableInPolyTime.cons' ((ComputableInPolyTime.const π).prod hTraceJ) hRho
      have hNext := (ih (offset + 1)).comp ((hT.prod (hRho'.prod hDel)).prod hJ)
      exact (ComputableInPolyTime.bool_and' hBit hNext).of_enc_eq fun p ↦ by
        simp only [evalRuleBinders, hEq, ↓reduceIte, Function.comp_apply]
    · have hRange := ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list encFinTrace).comp hT)
      have hAny : ComputableInPolyTime
          (fun p : FpEvalState × ℕ ↦
            (List.range p.1.1.length).any fun i ↦
              (lookupMask p.1.2.2 Y).getD i false &&
              evalRuleBinders p.1.1 ((π, p.1.1.getD i []) :: p.1.2.1) p.1.2.2
                step targetIdx p.2 (offset + 1) rest)
          (encPair encFpEvalState encUnary) encBool := by
        refine ComputableInPolyTime.anyWithInput hRange ?_
        have hP := ComputableInPolyTime.fst (encPair encFpEvalState encUnary) encUnary
        have hI := ComputableInPolyTime.snd (encPair encFpEvalState encUnary) encUnary
        have hBit := ComputableInPolyTime.bitsGetDWithInput (hMaskY.comp hP) hI false
        have hTraceI := ComputableInPolyTime.listGetDWithInput (hT.comp hP) hI []
        have hRho' := ComputableInPolyTime.cons'
          ((ComputableInPolyTime.const π).prod hTraceI) (hRho.comp hP)
        have hNext := (ih (offset + 1)).comp
          (((hT.comp hP).prod (hRho'.prod (hDel.comp hP))).prod (hJ.comp hP))
        exact (ComputableInPolyTime.bool_and' hBit hNext).of_enc_eq fun _ ↦ rfl
      exact hAny.of_enc_eq fun p ↦ by
        simp only [evalRuleBinders, hEq, ↓reduceIte]

private theorem computableInPolyTime_fpMaskStep (X : ℕ) (rules : List FixpointRule) :
    ComputableInPolyTime
      (fun p : FpEvalState × List Bool ↦
        fpMaskStep p.1.1 p.1.2.1 p.1.2.2 X rules p.2)
      (encPair encFpEvalState encBits) encBits := by
  have hSt := ComputableInPolyTime.fst encFpEvalState encBits
  have hMask := ComputableInPolyTime.snd encFpEvalState encBits
  have hT := (ComputableInPolyTime.fst (encList encFinTrace) _).comp hSt
  have hRange := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list encFinTrace).comp hT)
  refine ComputableInPolyTime.mapToBitsWithInput hRange ?_
  have hP := ComputableInPolyTime.fst (encPair encFpEvalState encBits) encUnary
  have hJ := ComputableInPolyTime.snd (encPair encFpEvalState encBits) encUnary
  have hPrev := ComputableInPolyTime.bitsGetDWithInput (hMask.comp hP) hJ false
  have hRules : ComputableInPolyTime
      (fun q : (FpEvalState × List Bool) × ℕ ↦
        rules.any fun r ↦
          decide (r.targetIdx < r.binders.length) &&
          evalRuleBinders q.1.1.1 q.1.1.2.1 ((X, q.1.2) :: q.1.1.2.2)
            r.step r.targetIdx q.2 0 r.binders)
      (encPair (encPair encFpEvalState encBits) encUnary) encBool := by
    induction rules with
    | nil => exact ComputableInPolyTime.const false
    | cons r rs ihr =>
      have hSt' := hSt.comp hP
      have hT' := (ComputableInPolyTime.fst (encList encFinTrace) _).comp hSt'
      have hRD' := (ComputableInPolyTime.snd (encList encFinTrace) _).comp hSt'
      have hRho' := (ComputableInPolyTime.fst (encList (encPair encNat encFinTrace)) _).comp hRD'
      have hDel' := (ComputableInPolyTime.snd (encList (encPair encNat encFinTrace)) _).comp hRD'
      have hDelNew := ComputableInPolyTime.cons'
        ((ComputableInPolyTime.const X).prod (hMask.comp hP)) hDel'
      have hTrig := (computableInPolyTime_evalRuleBinders r.step r.targetIdx 0 r.binders).comp
        ((hT'.prod (hRho'.prod hDelNew)).prod hJ)
      have hOne := ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.const (decide (r.targetIdx < r.binders.length))) hTrig
      exact (ComputableInPolyTime.bool_or' hOne ihr).of_enc_eq fun q ↦ by
        simp only [List.any_cons, Function.comp_apply]
  exact (ComputableInPolyTime.bool_or' hPrev hRules).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_fpLfpMask (X : ℕ) (rules : List FixpointRule) :
    ComputableInPolyTime
      (fun p : FpEvalState ↦ fpLfpMask p.1 p.2.1 p.2.2 X rules)
      encFpEvalState encBits := by
  have hT := ComputableInPolyTime.fst (encList encFinTrace)
    (encPair (encList (encPair encNat encFinTrace)) (encList (encPair encNat encBits)))
  have hLen := (ComputableInPolyTime.length_list encFinTrace).comp hT
  have hInit : ComputableInPolyTime
      (fun p : FpEvalState ↦ List.replicate p.1.length false) encFpEvalState encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hLen
  refine ComputableInPolyTime.iterateWith
    (par := id) (count := fun p : FpEvalState ↦ p.1.length)
    (init := fun p : FpEvalState ↦ List.replicate p.1.length false)
    (step := fun (p : FpEvalState) mask ↦ fpMaskStep p.1 p.2.1 p.2.2 X rules mask)
    ComputableInPolyTime.id' hLen hInit (computableInPolyTime_fpMaskStep X rules)
    (bound := fun p : FpEvalState ↦ p.1.length)
    (ComputableInPolyTime.polyBounded hLen) ?_
  intro p i _
  cases i with
  | zero => simp [encBits_apply]
  | succ i =>
    rw [Function.iterate_succ_apply']
    simp [encBits_apply, fpMaskStep]

/-- **Polynomial-time computability of `evalFp`** for any fixed Fixpoint Hyper²LTL_fp
formula `φ`. -/
theorem computableInPolyTime_evalFp (φ : FpFormula) :
    ComputableInPolyTime
      (fun p : List FinTrace × (List (ℕ × FinTrace) × List (ℕ × List Bool)) ↦
        evalFp p.1 p.2.1 p.2.2 φ)
      (encPair (encList encFinTrace)
        (encPair (encList (encPair encNat encFinTrace)) (encList (encPair encNat encBits))))
      encBool := by
  induction φ with
  | qf ψ =>
    have hRD := ComputableInPolyTime.snd (encList encFinTrace)
      (encPair (encList (encPair encNat encFinTrace)) (encList (encPair encNat encBits)))
    have hRho := (ComputableInPolyTime.fst (encList (encPair encNat encFinTrace))
      (encList (encPair encNat encBits))).comp hRD
    exact (computableInPolyTime_evalQFAuto.comp
      (hRho.prod (ComputableInPolyTime.const ψ))).of_enc_eq fun _ ↦ rfl
  | forallTrace π X φ ih =>
    have hT := ComputableInPolyTime.fst (encList encFinTrace)
      (encPair (encList (encPair encNat encFinTrace)) (encList (encPair encNat encBits)))
    have hRD := ComputableInPolyTime.snd (encList encFinTrace)
      (encPair (encList (encPair encNat encFinTrace)) (encList (encPair encNat encBits)))
    have hRho := (ComputableInPolyTime.fst (encList (encPair encNat encFinTrace)) _).comp hRD
    have hDel := (ComputableInPolyTime.snd (encList (encPair encNat encFinTrace)) _).comp hRD
    have hRange := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encFinTrace).comp hT)
    refine ComputableInPolyTime.allWithInput hRange ?_
    have hP := ComputableInPolyTime.fst encFpEvalState encUnary
    have hI := ComputableInPolyTime.snd encFpEvalState encUnary
    have hMaskX := computableInPolyTime_lookupMask.comp
      ((hDel.comp hP).prod (ComputableInPolyTime.const X))
    have hNotIn := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bitsGetDWithInput hMaskX hI false)
    have hTraceI := ComputableInPolyTime.listGetDWithInput (hT.comp hP) hI []
    have hRho' := ComputableInPolyTime.cons'
      ((ComputableInPolyTime.const π).prod hTraceI) (hRho.comp hP)
    have hBody := ih.comp ((hT.comp hP).prod (hRho'.prod (hDel.comp hP)))
    exact (ComputableInPolyTime.bool_or' hNotIn hBody).of_enc_eq fun _ ↦ rfl
  | existsTrace π X φ ih =>
    have hT := ComputableInPolyTime.fst (encList encFinTrace)
      (encPair (encList (encPair encNat encFinTrace)) (encList (encPair encNat encBits)))
    have hRD := ComputableInPolyTime.snd (encList encFinTrace)
      (encPair (encList (encPair encNat encFinTrace)) (encList (encPair encNat encBits)))
    have hRho := (ComputableInPolyTime.fst (encList (encPair encNat encFinTrace)) _).comp hRD
    have hDel := (ComputableInPolyTime.snd (encList (encPair encNat encFinTrace)) _).comp hRD
    have hRange := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encFinTrace).comp hT)
    refine ComputableInPolyTime.anyWithInput hRange ?_
    have hP := ComputableInPolyTime.fst encFpEvalState encUnary
    have hI := ComputableInPolyTime.snd encFpEvalState encUnary
    have hMaskX := computableInPolyTime_lookupMask.comp
      ((hDel.comp hP).prod (ComputableInPolyTime.const X))
    have hIn := ComputableInPolyTime.bitsGetDWithInput hMaskX hI false
    have hTraceI := ComputableInPolyTime.listGetDWithInput (hT.comp hP) hI []
    have hRho' := ComputableInPolyTime.cons'
      ((ComputableInPolyTime.const π).prod hTraceI) (hRho.comp hP)
    have hBody := ih.comp ((hT.comp hP).prod (hRho'.prod (hDel.comp hP)))
    exact (ComputableInPolyTime.bool_and' hIn hBody).of_enc_eq fun _ ↦ rfl
  | fixpoint X rules φ ih =>
    have hT := ComputableInPolyTime.fst (encList encFinTrace)
      (encPair (encList (encPair encNat encFinTrace)) (encList (encPair encNat encBits)))
    have hRD := ComputableInPolyTime.snd (encList encFinTrace)
      (encPair (encList (encPair encNat encFinTrace)) (encList (encPair encNat encBits)))
    have hRho := (ComputableInPolyTime.fst (encList (encPair encNat encFinTrace)) _).comp hRD
    have hDel := (ComputableInPolyTime.snd (encList (encPair encNat encFinTrace)) _).comp hRD
    have hLfp := computableInPolyTime_fpLfpMask X rules
    have hDel' := ComputableInPolyTime.cons' ((ComputableInPolyTime.const X).prod hLfp) hDel
    exact (ih.comp (hT.prod (hRho.prod hDel'))).of_enc_eq fun _ ↦ rfl

/-- Evaluate a closed Fixpoint Hyper²LTL_fp formula `φ` on a finite trace list `T`. -/
@[expose]
def evalFpClosed (T : List FinTrace) (φ : FpFormula) : Bool :=
  evalFp T [] [(globalSetVar, List.replicate T.length true)] φ

theorem evalFpClosed_eq_true_iff (T : List FinTrace) (φ : FpFormula) :
    evalFpClosed T φ = true ↔
      FpFormula.satisfies (setOfTraces T) Formula.emptyTraceEnv
        (Formula.initSetEnv (setOfTraces T)) φ := by
  have hempty : envOfFin [] = Formula.emptyTraceEnv := by
    funext π i
    simp [envOfFin_nil_apply, Formula.emptyTraceEnv_apply]
  rw [evalFpClosed, evalFp_eq_true_iff, hempty, setEnvOfMask_init]

theorem computableInPolyTime_evalFpClosed (φ : FpFormula) :
    ComputableInPolyTime (fun T : List FinTrace ↦ evalFpClosed T φ)
      (encList encFinTrace) encBool := by
  have hLen := ComputableInPolyTime.length_list encFinTrace
  have hAllTrue := (ComputableInPolyTime.bitsReplicate true).comp hLen
  have hDel0 : ComputableInPolyTime
      (fun T : List FinTrace ↦ [(globalSetVar, List.replicate T.length true)])
      (encList encFinTrace) (encList (encPair encNat encBits)) :=
    ComputableInPolyTime.cons'
      ((ComputableInPolyTime.const globalSetVar).prod hAllTrue)
      (ComputableInPolyTime.const [])
  exact ((computableInPolyTime_evalFp φ).comp
    (ComputableInPolyTime.id'.prod ((ComputableInPolyTime.const []).prod hDel0))).of_enc_eq
    fun _ ↦ rfl

/-- **Lemma `proofs:fppcomplete:inp` (`main.tex:398-400`)**: For every Fixpoint Hyper²LTL_fp
formula `φ`, `MC[Fixpoint, Tree]` belongs to `P`. -/
theorem mcFixpointTree_mem_P (φ : FpFormula) :
    MCFixpointTree φ ∈ P encKripke := by
  let dec : KripkeStructure → Bool := fun K ↦
    isTreeShapedBool K && evalFpClosed (extractTreeTraces K) φ
  refine ⟨dec, ?_, ?_⟩
  · exact (ComputableInPolyTime.bool_and' computableInPolyTime_isTreeShapedBool
      ((computableInPolyTime_evalFpClosed φ).comp
        computableInPolyTime_extractTreeTraces)).of_enc_eq fun _ ↦ rfl
  · intro K
    simp only [dec, mem_mcFixpointTree_iff, Bool.and_eq_true,
      isTreeShapedBool_eq_true_iff, evalFpClosed_eq_true_iff, FpFormula.models_iff]
    refine and_congr_right fun hTree ↦ ?_
    have htr : K.traces = setOfTraces (extractTreeTraces K) := tree_traces_eq_extract hTree
    rw [htr]

end Papers.arxiv_2601_12361
