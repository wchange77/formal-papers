module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.ListScheduling
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Skip-Extended Action Space, Softmax Policy, and Generation Map $S_d$

Formalization of the skip-extended action space, decreasing skip score, masked softmax policy,
Algorithm 2 (`Sampling`, `Greedy`, no-skip restriction), and generation map $S_d$ (Algorithm 3)
from Zhou, Zou, Zhou, Sun, and Wen (`arXiv:2603.23249v2`).

## Formalization notes

- **Multi-pool masking in Algorithm 3**: When
  `∃ v c, IsDispatchEligible P st v c` holds while every action in `I` is masked, literal
  Algorithm 3 skips time advance yet finds no unmasked element in `I`; `skipExtendedStep`
  advances time when `eraseFirstPred` returns `none` and `HasRunningTask`.
- **Event-based simulation for `S_d` on SGS schedules**: When all task actions are masked,
  Algorithm 3 advances time without consuming `.skip`, so `skipExtendedGenMap_sgsSchedule_mem`
  emits `.skip` only when `∃ v c, IsDispatchEligible P st v c`.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

private lemma dec_t {p : Prop} (h : p) : @decide p (Classical.propDecidable _) = true := by
  classical exact decide_eq_true h
private lemma of_dec {p : Prop} (h : @decide p (Classical.propDecidable _) = true) : p := by
  classical exact of_decide_eq_true h

section ExtendedActionSpace
variable {V C : Type*} {r : ℕ}
/-- Extended action space $\overline{\mathcal{A}} = \mathcal{A} \cup \{a_{\mathrm{skip}}\}$. -/
inductive ExtendedAction (V C : Type*) where
  /-- Dispatch task `v` onto resource pool `c`. -/ | task (v : V) (c : C)
  /-- Skip dispatching and advance simulation time. -/ | skip
  deriving DecidableEq, Repr
namespace ExtendedAction
/-- Equivalence between `ExtendedAction V C` and `Option (V × C)`. -/
@[expose] def equivOption (V C : Type*) : ExtendedAction V C ≃ Option (V × C) where
  toFun | .task v c => some (v, c) | .skip => none
  invFun | some (v, c) => .task v c | none => .skip
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl
/-- Subsequence of task-pool pairs `(v, c)` in an extended action list `ω`. -/
@[expose] def taskActions (ω : List (ExtendedAction V C)) : List (V × C) :=
  ω.filterMap fun | .task v c => some (v, c) | .skip => none
@[simp, grind =] theorem taskActions_nil :
    taskActions ([] : List (ExtendedAction V C)) = [] := rfl
@[simp, grind =] theorem taskActions_cons_task (v : V) (c : C) (ω : List (ExtendedAction V C)) :
    taskActions (.task v c :: ω) = (v, c) :: taskActions ω := rfl
@[simp, grind =] theorem taskActions_cons_skip (ω : List (ExtendedAction V C)) :
    taskActions (.skip :: ω) = taskActions ω := rfl
@[simp] theorem taskActions_append (ω₁ ω₂ : List (ExtendedAction V C)) :
    taskActions (ω₁ ++ ω₂) = taskActions ω₁ ++ taskActions ω₂ := by
  induction ω₁ with | nil => rfl | cons a _ ih => cases a <;> simp [ih]
@[simp] theorem mem_taskActions_iff {ω : List (ExtendedAction V C)} {v : V} {c : C} :
    (v, c) ∈ taskActions ω ↔ .task v c ∈ ω := by
  induction ω with | nil => simp | cons a _ ih => cases a <;> simp [ih, Prod.mk.injEq]
@[simp] theorem taskActions_map_task (ω : List (V × C)) :
    taskActions (ω.map fun a ↦ .task a.1 a.2) = ω := by
  induction ω with | nil => rfl | cons _ _ ih => simp [ih]
/-- Subsequence of task vertices scheduled by an extended action list `ω`. -/
@[expose] def taskVertices (ω : List (ExtendedAction V C)) : List V :=
  ω.filterMap fun | .task v _ => some v | .skip => none
@[simp, grind =] theorem taskVertices_nil :
    taskVertices ([] : List (ExtendedAction V C)) = [] := rfl
@[simp, grind =] theorem taskVertices_cons_task (v : V) (c : C) (ω : List (ExtendedAction V C)) :
    taskVertices (.task v c :: ω) = v :: taskVertices ω := rfl
@[simp, grind =] theorem taskVertices_cons_skip (ω : List (ExtendedAction V C)) :
    taskVertices (.skip :: ω) = taskVertices ω := rfl
theorem taskVertices_eq_map_fst (ω : List (ExtendedAction V C)) :
    taskVertices ω = (taskActions ω).map Prod.fst := by
  induction ω with | nil => rfl | cons a _ ih => cases a <;> simp [ih]
end ExtendedAction
/-- Finite instance on `ExtendedAction V C` induced by `ExtendedAction.equivOption`. -/
instance instFintypeExtendedAction [Fintype V] [Fintype C] : Fintype (ExtendedAction V C) :=
  Fintype.ofEquiv (Option (V × C)) (ExtendedAction.equivOption V C).symm
/-- Eligibility predicate for an extended action `a` at partial schedule `st`. -/
@[expose] def IsExtendedActionEligible [DecidableEq C] (P : Problem V C r)
    (st : PartialSchedule V C) : ExtendedAction V C → Prop
  | .task v c => IsDispatchEligible P st v c | .skip => HasRunningTask P st
theorem isExtendedActionEligible_task [DecidableEq C] {P : Problem V C r}
    {st : PartialSchedule V C} {v : V} {c : C} :
    IsExtendedActionEligible P st (.task v c) ↔ IsDispatchEligible P st v c := .rfl
theorem isExtendedActionEligible_skip [DecidableEq C] {P : Problem V C r}
    {st : PartialSchedule V C} : IsExtendedActionEligible P st .skip ↔ HasRunningTask P st := .rfl
section SeqPred
variable [Fintype V]
/-- Validity predicate for a skip-extended action sequence (`eq. (12)`). -/
@[expose] def IsExtendedActionSeq (P : Problem V C r) (ω : List (ExtendedAction V C)) : Prop :=
  (∀ v c, .task v c ∈ ω → IsActionCompatible P (v, c)) ∧
    (ExtendedAction.taskVertices ω).Nodup ∧
    (ExtendedAction.taskVertices ω).length = Fintype.card V
@[simp, grind =] theorem isExtendedActionSeq_iff {P : Problem V C r}
    {ω : List (ExtendedAction V C)} :
    IsExtendedActionSeq P ω ↔ (∀ v c, .task v c ∈ ω → IsActionCompatible P (v, c)) ∧
      (ExtendedAction.taskVertices ω).Nodup ∧
      (ExtendedAction.taskVertices ω).length = Fintype.card V := .rfl
theorem isExtendedActionSeq_iff_isActionSeq_taskActions {P : Problem V C r}
    {ω : List (ExtendedAction V C)} :
    IsExtendedActionSeq P ω ↔ IsActionSeq P (ExtendedAction.taskActions ω) := by
  rw [isExtendedActionSeq_iff, isActionSeq_iff, ExtendedAction.taskVertices_eq_map_fst,
    List.length_map]; simp only [ExtendedAction.mem_taskActions_iff, Prod.forall]; tauto
theorem IsExtendedActionSeq.isActionSeq_taskActions {P : Problem V C r}
    {ω : List (ExtendedAction V C)} (hω : IsExtendedActionSeq P ω) :
    IsActionSeq P (ExtendedAction.taskActions ω) :=
  isExtendedActionSeq_iff_isActionSeq_taskActions.mp hω
theorem IsExtendedActionSeq.compatible {P : Problem V C r} {ω : List (ExtendedAction V C)}
    (hω : IsExtendedActionSeq P ω) {v : V} {c : C} (ha : .task v c ∈ ω) :
    IsActionCompatible P (v, c) := hω.1 v c ha
theorem IsExtendedActionSeq.exists_mem_of_vertex {P : Problem V C r}
    {ω : List (ExtendedAction V C)} (hω : IsExtendedActionSeq P ω) (v : V) :
    ∃ c : C, .task v c ∈ ω := (hω.isActionSeq_taskActions.exists_mem_of_vertex v).imp
  fun _ ↦ ExtendedAction.mem_taskActions_iff.mp
theorem isExtendedActionSeq_map_task_iff {P : Problem V C r} {ω : List (V × C)} :
    IsExtendedActionSeq P (ω.map fun a ↦ .task a.1 a.2) ↔ IsActionSeq P ω := by
  rw [isExtendedActionSeq_iff_isActionSeq_taskActions, ExtendedAction.taskActions_map_task]
end SeqPred
end ExtendedActionSpace
section DecreasingSkipScore
/-- Parameters `ψ = (α, β, γ)` governing the step-dependent skip score (`eq. (7)`). -/
@[ext] structure SkipParams where
  /-- Exponential decay scale parameter `α`. -/ α : ℝ
  /-- Baseline floor parameter `β`. -/ β : ℝ
  /-- Exponential decay rate parameter `γ`. -/ γ : ℝ
/-- Strict positivity condition `α > 0 ∧ β > 0 ∧ γ > 0` for `SkipParams`. -/
@[expose] def SkipParams.IsPositive (ψ : SkipParams) : Prop := 0 < ψ.α ∧ 0 < ψ.β ∧ 0 < ψ.γ
@[simp, grind =] theorem SkipParams.isPositive_iff {ψ : SkipParams} :
    ψ.IsPositive ↔ 0 < ψ.α ∧ 0 < ψ.β ∧ 0 < ψ.γ := .rfl
/-- Canonical positive skip parameters `(1, 1, 1)`. -/
@[expose] def SkipParams.default : SkipParams := ⟨1, 1, 1⟩
theorem SkipParams.isPositive_default : SkipParams.default.IsPositive := by
  simp [SkipParams.default]
/-- Positive pre-logarithm skip weight `q_skip(k) = α * exp(-γ * k / (2n)) + β` (`eq. (7)`). -/
noncomputable def qSkip (n : ℕ) (ψ : SkipParams) (k : ℕ) : ℝ :=
  ψ.α * Real.exp (-ψ.γ * (k : ℝ) / (2 * (n : ℝ))) + ψ.β
lemma qSkip_def (n : ℕ) (ψ : SkipParams) (k : ℕ) :
    qSkip n ψ k = ψ.α * Real.exp (-ψ.γ * (k : ℝ) / (2 * (n : ℝ))) + ψ.β := by rw [qSkip]
theorem qSkip_pos (n : ℕ) {ψ : SkipParams} (hα : 0 ≤ ψ.α) (hβ : 0 < ψ.β) (k : ℕ) :
    0 < qSkip n ψ k := by rw [qSkip_def]; positivity
theorem SkipParams.IsPositive.qSkip_pos {ψ : SkipParams} (hψ : ψ.IsPositive) (n k : ℕ) :
    0 < qSkip n ψ k := Papers.arxiv_2603_23249.qSkip_pos n hψ.1.le hψ.2.1 k
theorem qSkip_strictAnti {n : ℕ} (hn : 0 < n) {ψ : SkipParams} (hψ : ψ.IsPositive) :
    StrictAnti (qSkip n ψ) := fun k₁ k₂ hlt ↦ by
  simp only [qSkip_def, neg_mul]; gcongr; exacts [hψ.1, hψ.2.2]
/-- Decreasing skip score `u_skip(k) = log(q_skip(k))` (`eq. (7)`). -/
noncomputable def skipScore (n : ℕ) (ψ : SkipParams) (k : ℕ) : ℝ := Real.log (qSkip n ψ k)
lemma skipScore_def (n : ℕ) (ψ : SkipParams) (k : ℕ) :
    skipScore n ψ k = Real.log (qSkip n ψ k) := by rw [skipScore]
theorem skipScore_strictAnti {n : ℕ} (hn : 0 < n) {ψ : SkipParams} (hψ : ψ.IsPositive) :
    StrictAnti (skipScore n ψ) := fun _ k₂ hlt ↦
  Real.log_lt_log (hψ.qSkip_pos n k₂) (qSkip_strictAnti hn hψ hlt)
theorem skipScore_sub_succ_eq {ψ : SkipParams} (hψ : ψ.IsPositive) (n k : ℕ) :
    skipScore n ψ k - skipScore n ψ (k + 1) = Real.log (qSkip n ψ k / qSkip n ψ (k + 1)) := by
  rw [skipScore_def, skipScore_def, Real.log_div (hψ.qSkip_pos n k).ne' (hψ.qSkip_pos n _).ne']
theorem skipScore_sub_succ_pos {n : ℕ} (hn : 0 < n) {ψ : SkipParams} (hψ : ψ.IsPositive)
    (k : ℕ) : 0 < skipScore n ψ k - skipScore n ψ (k + 1) :=
  sub_pos.mpr (skipScore_strictAnti hn hψ (Nat.lt_succ_self k))
end DecreasingSkipScore
section MaskedSoftmaxAndAlgorithm2
variable {V C : Type*} {r : ℕ}
/-- Score assigned to extended action `a` at decision index `k`. -/
@[expose] noncomputable def actionScore (n : ℕ) (u : V → C → ℝ) (ψ : SkipParams) (k : ℕ) :
    ExtendedAction V C → ℝ
  | .task v c => u v c | .skip => skipScore n ψ k
@[simp, grind =] theorem actionScore_task (n : ℕ) (u : V → C → ℝ) (ψ : SkipParams) (k : ℕ)
    (v : V) (c : C) : actionScore n u ψ k (.task v c) = u v c := rfl
@[simp, grind =] theorem actionScore_skip (n : ℕ) (u : V → C → ℝ) (ψ : SkipParams) (k : ℕ) :
    actionScore n u ψ k .skip = skipScore n ψ k := rfl
section EligibleAndPolicy
variable [Fintype V] [Fintype C] [DecidableEq C]
/-- Finite set of unmasked (eligible) extended actions at partial schedule `st`. -/
noncomputable def eligibleActions (P : Problem V C r) (st : PartialSchedule V C) :
    Finset (ExtendedAction V C) :=
  @Finset.filter _ (fun a ↦ IsExtendedActionEligible P st a) (Classical.decPred _) Finset.univ
lemma eligibleActions_def (P : Problem V C r) (st : PartialSchedule V C) :
    eligibleActions P st = @Finset.filter _ (fun a ↦ IsExtendedActionEligible P st a)
      (Classical.decPred _) Finset.univ := by rw [eligibleActions]
@[simp, grind =] theorem mem_eligibleActions (P : Problem V C r) (st : PartialSchedule V C)
    (a : ExtendedAction V C) : a ∈ eligibleActions P st ↔ IsExtendedActionEligible P st a := by
  simp [eligibleActions_def]
theorem eligibleActions_nonempty_of_ne_univ {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c)) {st : PartialSchedule V C}
    (hs : st.IsSound P) (hne : st.done ≠ Finset.univ) : (eligibleActions P st).Nonempty := by
  by_cases hrun : HasRunningTask P st
  · exact ⟨.skip, (mem_eligibleActions P st .skip).mpr hrun⟩
  · obtain ⟨v, c, he⟩ := exists_isDispatchEligible_of_not_hasRunningTask hP hcompat hs hrun hne
    exact ⟨.task v c, (mem_eligibleActions P st (.task v c)).mpr he⟩
/-- Masked softmax action probability `p_θ(a_k = a)` (`eq. (8)`), defined via `Finset.softmax`. -/
noncomputable def skipPolicyProb (P : Problem V C r) (st : PartialSchedule V C) (u : V → C → ℝ)
    (ψ : SkipParams) (k : ℕ) (a : ExtendedAction V C) : ℝ :=
  @ite ℝ (a ∈ eligibleActions P st) (Classical.propDecidable _)
    ((eligibleActions P st).softmax (actionScore (Fintype.card V) u ψ k) a) 0
lemma skipPolicyProb_def (P : Problem V C r) (st : PartialSchedule V C) (u : V → C → ℝ)
    (ψ : SkipParams) (k : ℕ) (a : ExtendedAction V C) :
    skipPolicyProb P st u ψ k a = @ite ℝ (a ∈ eligibleActions P st) (Classical.propDecidable _)
      ((eligibleActions P st).softmax (actionScore (Fintype.card V) u ψ k) a) 0 := by
  rw [skipPolicyProb]
theorem skipPolicyProb_apply_of_mem {P : Problem V C r} {st : PartialSchedule V C} (u : V → C → ℝ)
    (ψ : SkipParams) (k : ℕ) {a : ExtendedAction V C} (ha : a ∈ eligibleActions P st) :
    skipPolicyProb P st u ψ k a = (eligibleActions P st).softmax
      (actionScore (Fintype.card V) u ψ k) a := by rw [skipPolicyProb_def, ite_eq_left ha]
theorem skipPolicyProb_apply_of_notMem {P : Problem V C r} {st : PartialSchedule V C}
    (u : V → C → ℝ) (ψ : SkipParams) (k : ℕ) {a : ExtendedAction V C}
    (ha : a ∉ eligibleActions P st) : skipPolicyProb P st u ψ k a = 0 := by
  rw [skipPolicyProb_def, ite_eq_right ha]
theorem skipPolicyProb_nonneg (P : Problem V C r) (st : PartialSchedule V C) (u : V → C → ℝ)
    (ψ : SkipParams) (k : ℕ) (a : ExtendedAction V C) : 0 ≤ skipPolicyProb P st u ψ k a := by
  rw [skipPolicyProb_def]; split_ifs <;> [exact Finset.softmax_nonneg _ _ _; exact le_rfl]
theorem skipPolicyProb_pos_of_eligible {P : Problem V C r} {st : PartialSchedule V C}
    (u : V → C → ℝ) (ψ : SkipParams) (k : ℕ) {a : ExtendedAction V C}
    (ha : IsExtendedActionEligible P st a) : 0 < skipPolicyProb P st u ψ k a := by
  have hm := (mem_eligibleActions P st a).mpr ha
  rw [skipPolicyProb_apply_of_mem u ψ k hm]; exact Finset.softmax_pos ⟨a, hm⟩ _ a
theorem skipPolicyProb_le_one (P : Problem V C r) (st : PartialSchedule V C) (u : V → C → ℝ)
    (ψ : SkipParams) (k : ℕ) (a : ExtendedAction V C) : skipPolicyProb P st u ψ k a ≤ 1 := by
  rw [skipPolicyProb_def]; split_ifs with ha <;> [exact Finset.softmax_le_one _ ha; norm_num]
theorem sum_skipPolicyProb_eligible_eq_one {P : Problem V C r} {st : PartialSchedule V C}
    (hne : (eligibleActions P st).Nonempty) (u : V → C → ℝ) (ψ : SkipParams) (k : ℕ) :
    ∑ a ∈ eligibleActions P st, skipPolicyProb P st u ψ k a = 1 := by
  rw [Finset.sum_congr rfl fun a ha ↦ skipPolicyProb_apply_of_mem u ψ k ha,
    Finset.sum_softmax hne]
theorem sum_skipPolicyProb_eq_one {P : Problem V C r} {st : PartialSchedule V C}
    (hne : (eligibleActions P st).Nonempty) (u : V → C → ℝ) (ψ : SkipParams) (k : ℕ) :
    ∑ a : ExtendedAction V C, skipPolicyProb P st u ψ k a = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (eligibleActions P st))]
  exacts [sum_skipPolicyProb_eligible_eq_one hne u ψ k,
    fun _ _ ha ↦ skipPolicyProb_apply_of_notMem u ψ k ha]
end EligibleAndPolicy
/-- Apply one extended action to a constructive partial schedule `st`. -/
@[expose] noncomputable def applyExtendedAction [DecidableEq V] (P : Problem V C r)
    (st : PartialSchedule V C) : ExtendedAction V C → PartialSchedule V C
  | .task v c => dispatchStep st v c | .skip => advanceStep P st
@[simp, grind =] theorem applyExtendedAction_task [DecidableEq V] (P : Problem V C r)
    (st : PartialSchedule V C) (v : V) (c : C) :
    applyExtendedAction P st (.task v c) = dispatchStep st v c := rfl
@[simp, grind =] theorem applyExtendedAction_skip [DecidableEq V] (P : Problem V C r)
    (st : PartialSchedule V C) : applyExtendedAction P st .skip = advanceStep P st := rfl
theorem PartialSchedule.IsSound.applyExtendedAction [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed) {st : PartialSchedule V C} (hs : st.IsSound P)
    {a : ExtendedAction V C} (ha : IsExtendedActionEligible P st a) :
    (Papers.arxiv_2603_23249.applyExtendedAction P st a).IsSound P := by
  cases a with | task _ _ => exact hs.dispatchStep hP ha | skip => exact hs.advanceStep
/-- Deterministic state trace of Algorithm 2 along an extended action list `ω`. -/
noncomputable def alg2RunTrace [DecidableEq V] (P : Problem V C r) :
    PartialSchedule V C → List (ExtendedAction V C) → PartialSchedule V C
  | st, [] => st | st, a :: ω => alg2RunTrace P (applyExtendedAction P st a) ω
@[simp, grind =] theorem alg2RunTrace_nil [DecidableEq V] (P : Problem V C r)
    (st : PartialSchedule V C) : alg2RunTrace P st [] = st := by rw [alg2RunTrace]
@[simp, grind =] theorem alg2RunTrace_cons [DecidableEq V] (P : Problem V C r)
    (st : PartialSchedule V C) (a : ExtendedAction V C) (ω : List (ExtendedAction V C)) :
    alg2RunTrace P st (a :: ω) = alg2RunTrace P (applyExtendedAction P st a) ω := by
  rw [alg2RunTrace]
theorem alg2RunTrace_append [DecidableEq V] (P : Problem V C r) (st : PartialSchedule V C)
    (ω₁ ω₂ : List (ExtendedAction V C)) :
    alg2RunTrace P st (ω₁ ++ ω₂) = alg2RunTrace P (alg2RunTrace P st ω₁) ω₂ := by
  induction ω₁ generalizing st with | nil => simp | cons _ _ ih => simp [ih]
private noncomputable def completedSet (P : Problem V C r) (st : PartialSchedule V C) :
    Finset V := @Finset.filter _ (fun u ↦ st.start u + P.actualTime u (st.pool u) ≤ st.tCur)
  (Classical.decPred _) st.done
private lemma mem_completedSet {P : Problem V C r} {st : PartialSchedule V C} {u : V} :
    u ∈ completedSet P st ↔ u ∈ st.done ∧ st.start u + P.actualTime u (st.pool u) ≤ st.tCur := by
  simp only [completedSet, @Finset.mem_filter _ _ (Classical.decPred _)]
private noncomputable def alg2Potential [Fintype V] (P : Problem V C r)
    (st : PartialSchedule V C) : ℕ :=
  (Fintype.card V - st.done.card) + (Fintype.card V - (completedSet P st).card)
private lemma alg2Potential_le_two_card [Fintype V] (P : Problem V C r)
    (st : PartialSchedule V C) : alg2Potential P st ≤ 2 * Fintype.card V := by
  dsimp only [alg2Potential]; omega
private lemma done_eq_univ_of_alg2Potential_le_zero [Fintype V] {P : Problem V C r}
    {st : PartialSchedule V C} (hpot : alg2Potential P st ≤ 0) : st.done = Finset.univ :=
  Finset.eq_univ_of_card st.done
    (le_antisymm (Finset.card_le_univ _) (by dsimp only [alg2Potential] at hpot; omega))
private lemma alg2Potential_lt_applyExtendedAction [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {st : PartialSchedule V C} (hne : st.done ≠ Finset.univ)
    {a : ExtendedAction V C} (ha : IsExtendedActionEligible P st a) :
    alg2Potential P (applyExtendedAction P st a) < alg2Potential P st := by
  have hlt_done := (Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)).trans_eq card_univ
  cases a with
  | task v c =>
    have : (completedSet P st).card ≤ (completedSet P (dispatchStep st v c)).card :=
      Finset.card_le_card fun u hu ↦ let ⟨hd, he⟩ := mem_completedSet.mp hu
        mem_completedSet.mpr ⟨Finset.mem_insert_of_mem hd,
          by simpa [show u ≠ v from fun h ↦ ha.1 (h ▸ hd)] using he⟩
    dsimp only [alg2Potential]
    rw [applyExtendedAction_task, dispatchStep_done, Finset.card_insert_of_notMem ha.1]; omega
  | skip =>
    obtain ⟨w, hw_done, _, _, hw_eq⟩ := exists_running_endTime_eq_nextCompletionTime ha
    have hlt : (completedSet P st).card < (completedSet P (advanceStep P st)).card :=
      Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun u hu ↦
        let ⟨hd, he⟩ := mem_completedSet.mp hu
        mem_completedSet.mpr ⟨hd, he.trans (tCur_le_nextCompletionTime P st)⟩).mpr
        ⟨w, mem_completedSet.mpr ⟨hw_done, by simp [hw_eq]⟩,
          fun hm ↦ by linarith [(mem_completedSet.mp hm).2]⟩
    have := Finset.card_le_univ (completedSet P (advanceStep P st)); dsimp only [alg2Potential]
    rw [applyExtendedAction_skip, advanceStep_done]; omega
section RolloutValidity
variable [Fintype V] [DecidableEq V] [DecidableEq C]
/-- Predicate that every action in prefix `ω` is eligible along the Algorithm 2 trace. -/
@[expose] def IsAlg2StepsValid (P : Problem V C r) :
    PartialSchedule V C → List (ExtendedAction V C) → Prop
  | _, [] => True
  | st, a :: ω => st.done ≠ Finset.univ ∧ IsExtendedActionEligible P st a ∧
      IsAlg2StepsValid P (applyExtendedAction P st a) ω
@[simp, grind =] theorem isAlg2StepsValid_nil (P : Problem V C r) (st : PartialSchedule V C) :
    IsAlg2StepsValid P st [] ↔ True := .rfl
@[simp, grind =] theorem isAlg2StepsValid_cons (P : Problem V C r) (st : PartialSchedule V C)
    (a : ExtendedAction V C) (ω : List (ExtendedAction V C)) :
    IsAlg2StepsValid P st (a :: ω) ↔ st.done ≠ Finset.univ ∧
      IsExtendedActionEligible P st a ∧ IsAlg2StepsValid P (applyExtendedAction P st a) ω := .rfl
theorem isAlg2StepsValid_append (P : Problem V C r) (st : PartialSchedule V C)
    (ω₁ ω₂ : List (ExtendedAction V C)) : IsAlg2StepsValid P st (ω₁ ++ ω₂) ↔
      IsAlg2StepsValid P st ω₁ ∧ IsAlg2StepsValid P (alg2RunTrace P st ω₁) ω₂ := by
  induction ω₁ generalizing st with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.cons_append, isAlg2StepsValid_cons, alg2RunTrace_cons, ih, and_assoc]
theorem IsAlg2StepsValid.isSound {P : Problem V C r} (hP : P.IsWellFormed)
    {st : PartialSchedule V C} {ω : List (ExtendedAction V C)} (hs : st.IsSound P)
    (hω : IsAlg2StepsValid P st ω) : (alg2RunTrace P st ω).IsSound P := by
  induction ω generalizing st with
  | nil => simpa using hs
  | cons _ _ ih => rw [alg2RunTrace_cons]; exact ih (hs.applyExtendedAction hP hω.2.1) hω.2.2
theorem IsAlg2StepsValid.done_eq {P : Problem V C r} {st : PartialSchedule V C}
    {ω : List (ExtendedAction V C)} (hω : IsAlg2StepsValid P st ω) :
    (alg2RunTrace P st ω).done = st.done ∪ (ExtendedAction.taskVertices ω).toFinset := by
  induction ω generalizing st with
  | nil => simp
  | cons a _ ih => rw [alg2RunTrace_cons, ih hω.2.2]; cases a <;> ext u <;> simp
private lemma isAlg2StepsValid_nodup_and_disjoint {P : Problem V C r} {st : PartialSchedule V C}
    {ω : List (ExtendedAction V C)} (hω : IsAlg2StepsValid P st ω) :
    (ExtendedAction.taskVertices ω).Nodup ∧ ∀ v ∈ ExtendedAction.taskVertices ω, v ∉ st.done := by
  induction ω generalizing st with
  | nil => simp
  | cons a ω ih =>
    rcases hω with ⟨_, ha, hr⟩; obtain ⟨hnd, hdisj⟩ := ih hr; cases a with
    | task v c =>
      rw [applyExtendedAction_task, dispatchStep_done] at hdisj
      refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ hdisj v hm (Finset.mem_insert_self v st.done), hnd⟩,
        fun u hu ↦ (List.mem_cons.mp hu).elim (fun h ↦ h ▸ ha.1)
          fun hu' hus ↦ hdisj u hu' (Finset.mem_insert_of_mem hus)⟩
    | skip => rw [applyExtendedAction_skip, advanceStep_done] at hdisj; exact ⟨hnd, hdisj⟩
/-- A list `ω` is a complete Algorithm 2 rollout from `st`. -/
@[expose] def IsAlg2RolloutFrom (P : Problem V C r) (st : PartialSchedule V C)
    (ω : List (ExtendedAction V C)) : Prop :=
  IsAlg2StepsValid P st ω ∧ (alg2RunTrace P st ω).done = Finset.univ
@[simp, grind =] theorem isAlg2RolloutFrom_nil (P : Problem V C r) (st : PartialSchedule V C) :
    IsAlg2RolloutFrom P st [] ↔ st.done = Finset.univ := by simp [IsAlg2RolloutFrom]
@[simp, grind =] theorem isAlg2RolloutFrom_cons (P : Problem V C r) (st : PartialSchedule V C)
    (a : ExtendedAction V C) (ω : List (ExtendedAction V C)) :
    IsAlg2RolloutFrom P st (a :: ω) ↔ st.done ≠ Finset.univ ∧ IsExtendedActionEligible P st a ∧
      IsAlg2RolloutFrom P (applyExtendedAction P st a) ω := by simp [IsAlg2RolloutFrom, and_assoc]
/-- Complete Algorithm 2 rollout from `initPartialSchedule defaultPool`. -/
@[expose] def IsAlg2Rollout (P : Problem V C r) (defaultPool : C)
    (ω : List (ExtendedAction V C)) : Prop :=
  IsAlg2RolloutFrom P (initPartialSchedule defaultPool) ω
end RolloutValidity
/-- Schedule output by Algorithm 2 along rollout `ω`. -/
@[expose] noncomputable def alg2RolloutSchedule [DecidableEq V] (P : Problem V C r)
    (defaultPool : C) (ω : List (ExtendedAction V C)) : Schedule V C :=
  (alg2RunTrace P (initPartialSchedule defaultPool) ω).toSchedule
lemma alg2RolloutSchedule_def [DecidableEq V] (P : Problem V C r) (defaultPool : C)
    (ω : List (ExtendedAction V C)) : alg2RolloutSchedule P defaultPool ω =
      (alg2RunTrace P (initPartialSchedule defaultPool) ω).toSchedule := rfl
section RolloutResults
variable [Fintype V] [DecidableEq V] [DecidableEq C]
private lemma IsAlg2StepsValid.length_le_alg2Potential {P : Problem V C r}
    {st : PartialSchedule V C} {ω : List (ExtendedAction V C)} (hω : IsAlg2StepsValid P st ω) :
    ω.length ≤ alg2Potential P st := by
  induction ω generalizing st with
  | nil => simp
  | cons _ _ ih =>
    have := alg2Potential_lt_applyExtendedAction hω.1 hω.2.1; have := ih hω.2.2; simp; omega
theorem IsAlg2Rollout.length_le {P : Problem V C r} {defaultPool : C}
    {ω : List (ExtendedAction V C)} (hω : IsAlg2Rollout P defaultPool ω) :
    ω.length ≤ 2 * Fintype.card V :=
  hω.1.length_le_alg2Potential.trans (alg2Potential_le_two_card P _)
theorem IsAlg2Rollout.isFeasibleSchedule {P : Problem V C r} (hP : P.IsWellFormed)
    {defaultPool : C} {ω : List (ExtendedAction V C)} (hω : IsAlg2Rollout P defaultPool ω) :
    IsFeasibleSchedule P (alg2RolloutSchedule P defaultPool ω) :=
  (hω.1.isSound hP (isSound_initPartialSchedule hP defaultPool)).isFeasibleSchedule hω.2
theorem IsAlg2Rollout.isExtendedActionSeq {P : Problem V C r} (hP : P.IsWellFormed)
    {defaultPool : C} {ω : List (ExtendedAction V C)} (hω : IsAlg2Rollout P defaultPool ω) :
    IsExtendedActionSeq P ω := by
  have hcompat : ∀ (st : PartialSchedule V C) (l : List (ExtendedAction V C)),
      IsAlg2StepsValid P st l → ∀ v c, .task v c ∈ l → IsActionCompatible P (v, c) := by
    intro st l hl; induction l generalizing st with
    | nil => simp
    | cons _ _ ih =>
      intro v c hmem; rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨fun i ↦ le_trans (le_add_of_nonneg_right
          (Finset.sum_nonneg fun u _ ↦ hP.demand_nonneg u i)) (hl.2.1.2.2.1 i), hl.2.1.2.2.2⟩
      · exact ih _ hl.2.2 v c hmem'
  obtain ⟨hnd, _⟩ := isAlg2StepsValid_nodup_and_disjoint hω.1
  have hdone := hω.1.done_eq; rw [initPartialSchedule_done, Finset.empty_union, hω.2] at hdone
  exact ⟨hcompat _ ω hω.1, hnd, by rw [← List.toFinset_card_of_nodup hnd, ← hdone, card_univ]⟩
end RolloutResults
section RolloutProbability
variable [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
/-- Probability of executing `ω` under policy `(u, ψ)` starting from `(k, st)`. -/
noncomputable def alg2RolloutProbFrom (P : Problem V C r) (u : V → C → ℝ) (ψ : SkipParams)
    (k : ℕ) (st : PartialSchedule V C) : List (ExtendedAction V C) → ℝ
  | [] => 1
  | a :: ω => skipPolicyProb P st u ψ k a *
      alg2RolloutProbFrom P u ψ (k + 1) (applyExtendedAction P st a) ω
@[simp, grind =] theorem alg2RolloutProbFrom_nil (P : Problem V C r) (u : V → C → ℝ)
    (ψ : SkipParams) (k : ℕ) (st : PartialSchedule V C) :
    alg2RolloutProbFrom P u ψ k st [] = 1 := by rw [alg2RolloutProbFrom]
@[simp, grind =] theorem alg2RolloutProbFrom_cons (P : Problem V C r) (u : V → C → ℝ)
    (ψ : SkipParams) (k : ℕ) (st : PartialSchedule V C) (a : ExtendedAction V C)
    (ω : List (ExtendedAction V C)) : alg2RolloutProbFrom P u ψ k st (a :: ω) =
      skipPolicyProb P st u ψ k a * alg2RolloutProbFrom P u ψ (k + 1)
        (applyExtendedAction P st a) ω := by rw [alg2RolloutProbFrom]
/-- Rollout probability `p_θ(ω | P)` under Algorithm 2 (`eq. (2)`). -/
noncomputable def alg2RolloutProb (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ)
    (ψ : SkipParams) (ω : List (ExtendedAction V C)) : ℝ :=
  alg2RolloutProbFrom P u ψ 0 (initPartialSchedule defaultPool) ω
lemma alg2RolloutProb_def (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams)
    (ω : List (ExtendedAction V C)) : alg2RolloutProb P defaultPool u ψ ω =
      alg2RolloutProbFrom P u ψ 0 (initPartialSchedule defaultPool) ω := by rw [alg2RolloutProb]
theorem alg2RolloutProbFrom_nonneg (P : Problem V C r) (u : V → C → ℝ) (ψ : SkipParams)
    (k : ℕ) (st : PartialSchedule V C) (ω : List (ExtendedAction V C)) :
    0 ≤ alg2RolloutProbFrom P u ψ k st ω := by
  induction ω generalizing k st with
  | nil => simp | cons a _ ih => exact mul_nonneg (skipPolicyProb_nonneg P st u ψ k a) (ih _ _)
theorem alg2RolloutProb_nonneg (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ)
    (ψ : SkipParams) (ω : List (ExtendedAction V C)) : 0 ≤ alg2RolloutProb P defaultPool u ψ ω :=
  alg2RolloutProbFrom_nonneg P u ψ 0 (initPartialSchedule defaultPool) ω
theorem alg2RolloutProb_pos_of_isAlg2Rollout {P : Problem V C r} {defaultPool : C}
    (u : V → C → ℝ) (ψ : SkipParams) {ω : List (ExtendedAction V C)}
    (hω : IsAlg2Rollout P defaultPool ω) : 0 < alg2RolloutProb P defaultPool u ψ ω := by
  suffices ∀ k st, IsAlg2RolloutFrom P st ω → 0 < alg2RolloutProbFrom P u ψ k st ω from
    this 0 _ hω
  clear hω; induction ω with
  | nil => intros; simp
  | cons a l ih =>
    intro k st hl; rcases (isAlg2RolloutFrom_cons P st a l).mp hl with ⟨_, ha, hr⟩
    exact mul_pos (skipPolicyProb_pos_of_eligible u ψ k ha) (ih _ _ hr)
/-- Finite set of all extended action lists of length at most `m`. -/
def boundedExtendedActionLists : ℕ → Finset (List (ExtendedAction V C))
  | 0 => {[]}
  | m + 1 => insert [] ((Finset.univ : Finset (ExtendedAction V C)).biUnion fun a ↦
      (boundedExtendedActionLists m).image (a :: ·))
theorem mem_boundedExtendedActionLists {m : ℕ} {ω : List (ExtendedAction V C)} :
    ω ∈ boundedExtendedActionLists m ↔ ω.length ≤ m := by
  induction m generalizing ω with
  | zero => simp [boundedExtendedActionLists]
  | succ m ih =>
    cases ω with
    | nil => simp [boundedExtendedActionLists]
    | cons a ω' =>
      simp only [boundedExtendedActionLists, Finset.mem_insert, List.cons_ne_nil, false_or,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq,
        List.length_cons, Nat.add_le_add_iff_right]
      exact ⟨fun ⟨_, _, h, rfl, rfl⟩ ↦ ih.mp h, fun h ↦ ⟨a, ω', ih.mpr h, rfl, rfl⟩⟩
/-- Finite set of all valid Algorithm 2 rollouts on `P` starting from `defaultPool`. -/
noncomputable def alg2Rollouts (P : Problem V C r) (defaultPool : C) :
    Finset (List (ExtendedAction V C)) :=
  @Finset.filter _ (IsAlg2Rollout P defaultPool) (Classical.decPred _)
    (boundedExtendedActionLists (2 * Fintype.card V))
lemma alg2Rollouts_def (P : Problem V C r) (defaultPool : C) : alg2Rollouts P defaultPool =
    @Finset.filter _ (IsAlg2Rollout P defaultPool) (Classical.decPred _)
      (boundedExtendedActionLists (2 * Fintype.card V)) := by rw [alg2Rollouts]
theorem mem_alg2Rollouts {P : Problem V C r} {defaultPool : C} {ω : List (ExtendedAction V C)} :
    ω ∈ alg2Rollouts P defaultPool ↔ IsAlg2Rollout P defaultPool ω := by
  simp only [alg2Rollouts_def, @Finset.mem_filter _ _ (Classical.decPred _),
    mem_boundedExtendedActionLists]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.length_le, h⟩⟩
/-- Induced probability assigned to schedule `x` in Algorithm 2 `Sampling` mode. -/
noncomputable def alg2ScheduleProb (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ)
    (ψ : SkipParams) (x : Schedule V C) : ℝ :=
  ∑ ω ∈ @Finset.filter _ (fun ω ↦ alg2RolloutSchedule P defaultPool ω = x) (Classical.decPred _)
      (alg2Rollouts P defaultPool), alg2RolloutProb P defaultPool u ψ ω
lemma alg2ScheduleProb_def (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams)
    (x : Schedule V C) : alg2ScheduleProb P defaultPool u ψ x =
      ∑ ω ∈ @Finset.filter _ (fun ω ↦ alg2RolloutSchedule P defaultPool ω = x)
          (Classical.decPred _) (alg2Rollouts P defaultPool),
        alg2RolloutProb P defaultPool u ψ ω := by rw [alg2ScheduleProb]
theorem alg2ScheduleProb_nonneg (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ)
    (ψ : SkipParams) (x : Schedule V C) : 0 ≤ alg2ScheduleProb P defaultPool u ψ x := by
  rw [alg2ScheduleProb_def]
  exact Finset.sum_nonneg fun ω _ ↦ alg2RolloutProb_nonneg P defaultPool u ψ ω
theorem alg2ScheduleProb_pos_of_exists_rollout {P : Problem V C r} {defaultPool : C}
    (u : V → C → ℝ) (ψ : SkipParams) {x : Schedule V C}
    (hex : ∃ ω, IsAlg2Rollout P defaultPool ω ∧ alg2RolloutSchedule P defaultPool ω = x) :
    0 < alg2ScheduleProb P defaultPool u ψ x := by
  obtain ⟨ω, hω, hsched⟩ := hex; rw [alg2ScheduleProb_def]
  exact lt_of_lt_of_le (alg2RolloutProb_pos_of_isAlg2Rollout u ψ hω)
    (Finset.single_le_sum (fun ω' _ ↦ alg2RolloutProb_nonneg P defaultPool u ψ ω')
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_alg2Rollouts.mpr hω, hsched⟩))
private noncomputable def alg2RolloutsFrom (P : Problem V C r) (st : PartialSchedule V C)
    (m : ℕ) : Finset (List (ExtendedAction V C)) :=
  @Finset.filter _ (IsAlg2RolloutFrom P st) (Classical.decPred _) (boundedExtendedActionLists m)
private lemma mem_alg2RolloutsFrom {P : Problem V C r} {st : PartialSchedule V C} {m : ℕ}
    {ω : List (ExtendedAction V C)} :
    ω ∈ alg2RolloutsFrom P st m ↔ ω.length ≤ m ∧ IsAlg2RolloutFrom P st ω := by
  simp only [alg2RolloutsFrom, @Finset.mem_filter _ _ (Classical.decPred _),
    mem_boundedExtendedActionLists]
private lemma sum_alg2RolloutProbFrom_eq_one {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c)) (u : V → C → ℝ) (ψ : SkipParams) :
    ∀ (m k : ℕ) (st : PartialSchedule V C), st.IsSound P → alg2Potential P st ≤ m →
      ∑ ω ∈ alg2RolloutsFrom P st m, alg2RolloutProbFrom P u ψ k st ω = 1 := by
  have hdone (m k : ℕ) {st : PartialSchedule V C} (hd : st.done = Finset.univ) :
      ∑ ω ∈ alg2RolloutsFrom P st m, alg2RolloutProbFrom P u ψ k st ω = 1 := by
    rw [show alg2RolloutsFrom P st m = {[]} from Finset.ext fun ω ↦ by
      cases ω <;> simp [mem_alg2RolloutsFrom, hd]]; simp
  intro m; induction m with
  | zero => exact fun k st _ hpot ↦ hdone 0 k (done_eq_univ_of_alg2Potential_le_zero hpot)
  | succ m ih =>
    intro k st hs hpot; by_cases hd : st.done = Finset.univ
    · exact hdone (m + 1) k hd
    · let f a := (alg2RolloutsFrom P (applyExtendedAction P st a) m).image (a :: ·)
      have heq : alg2RolloutsFrom P st (m + 1) = (eligibleActions P st).biUnion f := by
        ext ω; cases ω with
        | nil => simp [mem_alg2RolloutsFrom, hd, f]
        | cons a ω' =>
          simp only [f, Finset.mem_biUnion, Finset.mem_image, mem_eligibleActions,
            mem_alg2RolloutsFrom, List.length_cons, Nat.add_le_add_iff_right,
            isAlg2RolloutFrom_cons, hd, ne_eq, not_false_eq_true, true_and]
          exact ⟨fun ⟨hl, ha, hr⟩ ↦ ⟨a, ha, ω', ⟨hl, hr⟩, rfl⟩,
            fun ⟨b, hb, ω₀, ⟨hl, hr⟩, hc⟩ ↦ by cases hc; exact ⟨hl, hb, hr⟩⟩
      rw [heq, Finset.sum_biUnion fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun _ ha hb ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨_, _, he⟩ := Finset.mem_image.mp hb
        exact hab (List.cons.inj he).1.symm, Finset.sum_congr rfl fun a ha ↦ ?_]
      · exact sum_skipPolicyProb_eligible_eq_one
          (eligibleActions_nonempty_of_ne_univ hP hcompat hs hd) u ψ k
      · have ha_el := (mem_eligibleActions P st a).mp ha
        have := alg2Potential_lt_applyExtendedAction hd ha_el
        rw [Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2]
        simp only [alg2RolloutProbFrom_cons, ← Finset.mul_sum]
        rw [ih (k + 1) _ (hs.applyExtendedAction hP ha_el) (by omega), mul_one]
/-- Total probability over all valid Algorithm 2 rollouts equals `1`. -/
theorem sum_alg2RolloutProb_eq_one {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c))
    (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams) :
    ∑ ω ∈ alg2Rollouts P defaultPool, alg2RolloutProb P defaultPool u ψ ω = 1 := by
  rw [show alg2Rollouts P defaultPool = alg2RolloutsFrom P (initPartialSchedule defaultPool)
      (2 * Fintype.card V) by rw [alg2Rollouts_def]; rfl]
  exact sum_alg2RolloutProbFrom_eq_one hP hcompat u ψ (2 * Fintype.card V) 0 _
    (isSound_initPartialSchedule hP defaultPool) (alg2Potential_le_two_card P _)
end RolloutProbability

/-! ### Algorithm 2 `Greedy` mode and No-Skip restriction -/
/-- `Greedy` action selection predicate at step `(k, st)`. -/
@[expose] def IsAlg2GreedyStep [Fintype V] [Fintype C] [DecidableEq C] (P : Problem V C r)
    (st : PartialSchedule V C) (u : V → C → ℝ) (ψ : SkipParams) (k : ℕ)
    (a : ExtendedAction V C) : Prop :=
  a ∈ eligibleActions P st ∧ ∀ b ∈ eligibleActions P st,
    actionScore (Fintype.card V) u ψ k b ≤ actionScore (Fintype.card V) u ψ k a
/-- Greedy rollout validity predicate for Algorithm 2 (`Greedy` mode). -/
@[expose] def IsAlg2GreedyRolloutFrom [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (u : V → C → ℝ) (ψ : SkipParams) :
    ℕ → PartialSchedule V C → List (ExtendedAction V C) → Prop
  | _, st, [] => st.done = Finset.univ
  | k, st, a :: ω => st.done ≠ Finset.univ ∧ IsAlg2GreedyStep P st u ψ k a ∧
      IsAlg2GreedyRolloutFrom P u ψ (k + 1) (applyExtendedAction P st a) ω
/-- Complete `Greedy` rollout from `initPartialSchedule defaultPool`. -/
@[expose] def IsAlg2GreedyRollout [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams)
    (ω : List (ExtendedAction V C)) : Prop :=
  IsAlg2GreedyRolloutFrom P u ψ 0 (initPartialSchedule defaultPool) ω
theorem IsAlg2GreedyRolloutFrom.isAlg2RolloutFrom [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] {P : Problem V C r} {u : V → C → ℝ} {ψ : SkipParams} {k : ℕ}
    {st : PartialSchedule V C} {ω : List (ExtendedAction V C)}
    (hω : IsAlg2GreedyRolloutFrom P u ψ k st ω) : IsAlg2RolloutFrom P st ω := by
  induction ω generalizing k st with
  | nil => exact (isAlg2RolloutFrom_nil P st).mpr hω
  | cons _ _ ih =>
    rcases hω with ⟨hne, hg, hr⟩
    exact (isAlg2RolloutFrom_cons P st _ _).mpr ⟨hne, (mem_eligibleActions P st _).mp hg.1, ih hr⟩
theorem IsAlg2GreedyRollout.isAlg2Rollout [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {defaultPool : C} {u : V → C → ℝ} {ψ : SkipParams}
    {ω : List (ExtendedAction V C)} (hω : IsAlg2GreedyRollout P defaultPool u ψ ω) :
    IsAlg2Rollout P defaultPool ω := IsAlg2GreedyRolloutFrom.isAlg2RolloutFrom hω
private noncomputable def actionKey : ExtendedAction V C ↪ WithBot (V ×ₗ C) where
  toFun | .skip => ⊥ | .task v c => ↑(toLex (v, c))
  inj' := by rintro (_ | _) (_ | _) h <;> simp_all
private noncomputable def chooseMaxAction [LinearOrder V] [LinearOrder C]
    (S : Finset (ExtendedAction V C)) (scores : ExtendedAction V C → ℝ) :
    Option (ExtendedAction V C) :=
  let w := @Finset.filter _ (fun a ↦ ∀ b ∈ S, scores b ≤ scores a) (Classical.decPred _) S
  if hw : w.Nonempty then some (WithBot.recBotCoe .skip (fun vc ↦ .task (ofLex vc).1 (ofLex vc).2)
    ((w.image actionKey).min' (hw.image _))) else none
private lemma chooseMaxAction_eq_some_of_nonempty [LinearOrder V] [LinearOrder C]
    {S : Finset (ExtendedAction V C)} (hne : S.Nonempty) (scores : ExtendedAction V C → ℝ) :
    ∃ a, chooseMaxAction S scores = some a ∧ a ∈ S ∧ ∀ b ∈ S, scores b ≤ scores a := by
  let w := @Finset.filter _ (fun a ↦ ∀ b ∈ S, scores b ≤ scores a) (Classical.decPred _) S
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S scores hne
  have hw : w.Nonempty := ⟨m, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hm, hmax⟩⟩
  obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hw.image actionKey))
  have ha' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp ha
  refine ⟨a, ?_, ha'.1, ha'.2⟩; rw [chooseMaxAction, dite_eq_left hw, ← ha_eq]; cases a <;> rfl
section GreedyStepDefs
variable [Fintype V] [Fintype C] [DecidableEq C] [LinearOrder V] [LinearOrder C]
/-- Deterministic `Greedy` action selection at step `(k, st)`. -/
noncomputable def alg2GreedyStep (P : Problem V C r) (st : PartialSchedule V C)
    (u : V → C → ℝ) (ψ : SkipParams) (k : ℕ) : Option (ExtendedAction V C) :=
  chooseMaxAction (eligibleActions P st) (actionScore (Fintype.card V) u ψ k)
theorem alg2GreedyStep_eq_some_of_nonempty {P : Problem V C r} {st : PartialSchedule V C}
    (hne : (eligibleActions P st).Nonempty) (u : V → C → ℝ) (ψ : SkipParams) (k : ℕ) :
    ∃ a, alg2GreedyStep P st u ψ k = some a ∧ IsAlg2GreedyStep P st u ψ k a :=
  chooseMaxAction_eq_some_of_nonempty hne (actionScore (Fintype.card V) u ψ k)
theorem alg2GreedyStep_eq_some_of_strictMax {P : Problem V C r} {st : PartialSchedule V C}
    (u : V → C → ℝ) (ψ : SkipParams) (k : ℕ) {a : ExtendedAction V C}
    (ha : a ∈ eligibleActions P st) (hstrict : ∀ b ∈ eligibleActions P st, b ≠ a →
      actionScore (Fintype.card V) u ψ k b < actionScore (Fintype.card V) u ψ k a) :
    alg2GreedyStep P st u ψ k = some a := by
  obtain ⟨a', ha', hstep⟩ := alg2GreedyStep_eq_some_of_nonempty ⟨a, ha⟩ u ψ k
  exact if heq : a' = a then heq ▸ ha'
    else absurd (hstep.2 a ha) (not_le_of_gt (hstrict a' hstep.1 heq))
end GreedyStepDefs
private lemma greedySteps_exists_rollout [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} (hP : P.IsWellFormed) (defaultPool : C)
    (step : PartialSchedule V C → ℕ → Option (ExtendedAction V C))
    (steps : ℕ → ℕ → PartialSchedule V C → PartialSchedule V C)
    (hs0 : ∀ k st, steps 0 k st = st)
    (hss : ∀ m k st, steps (m + 1) k st = if st.done = Finset.univ then st else
      match step st k with | some a => steps m (k + 1) (applyExtendedAction P st a) | none => st)
    (R : ℕ → PartialSchedule V C → List (ExtendedAction V C) → Prop)
    (hr0 : ∀ k st, st.done = Finset.univ → R k st [])
    (hstep : ∀ k st, st.IsSound P → st.done ≠ Finset.univ →
      ∃ a, step st k = some a ∧ IsExtendedActionEligible P st a ∧
        ∀ ω, R (k + 1) (applyExtendedAction P st a) ω → R k st (a :: ω)) :
    ∃ ω : List (ExtendedAction V C), R 0 (initPartialSchedule defaultPool) ω ∧
      steps (2 * Fintype.card V) 0 (initPartialSchedule defaultPool) =
        alg2RunTrace P (initPartialSchedule defaultPool) ω := by
  have hmain : ∀ (m k : ℕ) (st : PartialSchedule V C), st.IsSound P → alg2Potential P st ≤ m →
      ∃ ω : List (ExtendedAction V C), R k st ω ∧ steps m k st = alg2RunTrace P st ω := by
    intro m; induction m with
    | zero =>
      exact fun k st _ h ↦ ⟨[], hr0 k st (done_eq_univ_of_alg2Potential_le_zero h), hs0 k st⟩
    | succ m ih =>
      intro k st hs hpot; by_cases hd : st.done = Finset.univ
      · exact ⟨[], hr0 k st hd, by rw [hss, ite_eq_left hd, alg2RunTrace_nil]⟩
      · obtain ⟨a, ha_step, ha, hrc⟩ := hstep k st hs hd
        have := alg2Potential_lt_applyExtendedAction hd ha
        obtain ⟨ω, hω, heq⟩ := ih (k + 1) _ (hs.applyExtendedAction hP ha) (by omega)
        refine ⟨a :: ω, hrc ω hω, ?_⟩
        rw [hss, ite_eq_right hd, ha_step]; dsimp only; rw [heq, alg2RunTrace_cons]
  exact hmain (2 * Fintype.card V) 0 (initPartialSchedule defaultPool)
    (isSound_initPartialSchedule hP defaultPool) (alg2Potential_le_two_card P _)
section GreedyMode
variable [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [LinearOrder V] [LinearOrder C]
/-- Iterate deterministic `Greedy` steps up to `m` decisions from `(k, st)`. -/
noncomputable def alg2GreedySteps (P : Problem V C r) (u : V → C → ℝ) (ψ : SkipParams) :
    ℕ → ℕ → PartialSchedule V C → PartialSchedule V C
  | 0, _, st => st
  | m + 1, k, st => if st.done = Finset.univ then st else match alg2GreedyStep P st u ψ k with
      | some a => alg2GreedySteps P u ψ m (k + 1) (applyExtendedAction P st a) | none => st
@[simp] theorem alg2GreedySteps_zero (P : Problem V C r) (u : V → C → ℝ) (ψ : SkipParams)
    (k : ℕ) (st : PartialSchedule V C) : alg2GreedySteps P u ψ 0 k st = st := by
  rw [alg2GreedySteps]
@[simp] theorem alg2GreedySteps_succ (P : Problem V C r) (u : V → C → ℝ) (ψ : SkipParams)
    (m k : ℕ) (st : PartialSchedule V C) : alg2GreedySteps P u ψ (m + 1) k st =
      if st.done = Finset.univ then st else match alg2GreedyStep P st u ψ k with
        | some a => alg2GreedySteps P u ψ m (k + 1) (applyExtendedAction P st a)
        | none => st := by rw [alg2GreedySteps]; congr
/-- Schedule produced by Algorithm 2 in deterministic `Greedy` mode. -/
noncomputable def alg2GreedySchedule (P : Problem V C r) (defaultPool : C)
    (u : V → C → ℝ) (ψ : SkipParams) : Schedule V C :=
  (alg2GreedySteps P u ψ (2 * Fintype.card V) 0 (initPartialSchedule defaultPool)).toSchedule
lemma alg2GreedySchedule_def (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ)
    (ψ : SkipParams) : alg2GreedySchedule P defaultPool u ψ =
      (alg2GreedySteps P u ψ (2 * Fintype.card V) 0
        (initPartialSchedule defaultPool)).toSchedule := by rw [alg2GreedySchedule]
/-- In `Greedy` mode on any well-formed compatible instance, Algorithm 2 outputs a feasible
schedule (`IsFeasibleSchedule P`). -/
theorem alg2GreedySchedule_isFeasibleSchedule {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c))
    (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams) :
    IsFeasibleSchedule P (alg2GreedySchedule P defaultPool u ψ) := by
  obtain ⟨ω, hω, heq⟩ := greedySteps_exists_rollout hP defaultPool
    (fun st k ↦ alg2GreedyStep P st u ψ k) (alg2GreedySteps P u ψ) (alg2GreedySteps_zero P u ψ)
    (alg2GreedySteps_succ P u ψ) (IsAlg2GreedyRolloutFrom P u ψ) (fun _ _ h ↦ h)
    (fun k st hs hd ↦ by
      obtain ⟨a, h1, h2⟩ := alg2GreedyStep_eq_some_of_nonempty
        (eligibleActions_nonempty_of_ne_univ hP hcompat hs hd) u ψ k
      exact ⟨a, h1, (mem_eligibleActions P st a).mp h2.1, fun _ hr ↦ ⟨hd, h2, hr⟩⟩)
  rw [alg2GreedySchedule_def, heq]
  exact (IsAlg2GreedyRollout.isAlg2Rollout hω).isFeasibleSchedule hP
/-- Strict-maximum uniqueness for Algorithm 2 `Greedy` mode. -/
theorem alg2Greedy_eq_of_strictMax (defaultPool : C) {P : Problem V C r} (u : V → C → ℝ)
    (ψ : SkipParams) {ω : List (ExtendedAction V C)} (hω : IsAlg2Rollout P defaultPool ω)
    (hstrict : ∀ (pfx : List (ExtendedAction V C)) (a : ExtendedAction V C)
      (sfx : List (ExtendedAction V C)), ω = pfx ++ a :: sfx →
      let st := alg2RunTrace P (initPartialSchedule defaultPool) pfx
      ∀ b ∈ eligibleActions P st, b ≠ a → actionScore (Fintype.card V) u ψ pfx.length b <
        actionScore (Fintype.card V) u ψ pfx.length a) :
    IsAlg2GreedyRollout P defaultPool u ψ ω ∧
      (∀ ω', IsAlg2GreedyRollout P defaultPool u ψ ω' → ω' = ω) ∧
      alg2GreedySchedule P defaultPool u ψ = alg2RolloutSchedule P defaultPool ω := by
  have hmain (sfx : List (ExtendedAction V C)) : ∀ (k m : ℕ) (st : PartialSchedule V C),
      sfx.length ≤ m → IsAlg2RolloutFrom P st sfx →
      (∀ pfx a sfx', sfx = pfx ++ a :: sfx' → let st' := alg2RunTrace P st pfx
        ∀ b ∈ eligibleActions P st', b ≠ a → actionScore (Fintype.card V) u ψ (k + pfx.length) b <
          actionScore (Fintype.card V) u ψ (k + pfx.length) a) →
      IsAlg2GreedyRolloutFrom P u ψ k st sfx ∧
        (∀ sfx', IsAlg2GreedyRolloutFrom P u ψ k st sfx' → sfx' = sfx) ∧
        alg2GreedySteps P u ψ m k st = alg2RunTrace P st sfx := by
    induction sfx with
    | nil =>
      intro k m st _ hr _; have hd := (isAlg2RolloutFrom_nil P st).mp hr
      refine ⟨hd, fun s' hs ↦ by cases s' <;> [rfl; exact (hs.1 hd).elim], ?_⟩
      cases m <;> [rfl; rw [alg2GreedySteps_succ, ite_eq_left hd, alg2RunTrace_nil]]
    | cons a sfx ih =>
      intro k m st hm hr hs
      rcases (isAlg2RolloutFrom_cons P st a sfx).mp hr with ⟨hne, ha_el, hrest⟩
      have ha_m := (mem_eligibleActions P st a).mpr ha_el
      have hmax := by
        simpa only [alg2RunTrace_nil, List.length_nil, add_zero] using hs [] a sfx rfl
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simp at hm; omega : m ≠ 0)
      obtain ⟨hg_r, hu_r, hs_r⟩ := ih (k + 1) m' (applyExtendedAction P st a)
        (by simp at hm; omega) hrest fun pfx b sfx' heq ↦ by
          simpa [alg2RunTrace_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using
            hs (a :: pfx) b sfx' (by simp [heq])
      refine ⟨⟨hne, ⟨ha_m, fun b hb ↦ if hba : b = a then hba ▸ le_rfl else (hmax b hb hba).le⟩,
        hg_r⟩, fun s' hs' ↦ ?_, by rw [alg2GreedySteps_succ, ite_eq_right hne,
          alg2GreedyStep_eq_some_of_strictMax u ψ k ha_m hmax]; exact hs_r⟩
      rcases s' with _ | ⟨b, s''⟩; · exact (hne hs').elim
      rcases hs' with ⟨_, hb_g, hr'⟩
      obtain rfl : b = a := by_contra fun hn ↦ not_le_of_gt (hmax b hb_g.1 hn) (hb_g.2 a ha_m)
      rw [hu_r s'' hr']
  obtain ⟨hg, hu, hsteps⟩ := hmain ω 0 (2 * Fintype.card V) (initPartialSchedule defaultPool)
    hω.length_le hω (by simpa using hstrict)
  exact ⟨hg, hu, by rw [alg2GreedySchedule_def, alg2RolloutSchedule_def, hsteps]⟩
end GreedyMode
/-- No-skip eligibility predicate: `.skip` is masked whenever any task-pool action is eligible. -/
@[expose] def IsNoSkipEligible [DecidableEq C] (P : Problem V C r) (st : PartialSchedule V C) :
    ExtendedAction V C → Prop
  | .task v c => IsDispatchEligible P st v c
  | .skip => HasRunningTask P st ∧ ¬ ∃ v c, IsDispatchEligible P st v c
theorem IsNoSkipEligible.to_extended [DecidableEq C] {P : Problem V C r}
    {st : PartialSchedule V C} {a : ExtendedAction V C} (h : IsNoSkipEligible P st a) :
    IsExtendedActionEligible P st a := by cases a with | task _ _ => exact h | skip => exact h.1
section NoSkipEligibleAndProb
variable [Fintype V] [Fintype C] [DecidableEq C]
/-- Finite set of unmasked actions in Algorithm 2 when `a_skip` is removed. -/
noncomputable def noSkipEligibleActions (P : Problem V C r) (st : PartialSchedule V C) :
    Finset (ExtendedAction V C) :=
  @Finset.filter _ (fun a ↦ IsNoSkipEligible P st a) (Classical.decPred _) Finset.univ
@[simp, grind =] theorem mem_noSkipEligibleActions (P : Problem V C r) (st : PartialSchedule V C)
    (a : ExtendedAction V C) : a ∈ noSkipEligibleActions P st ↔ IsNoSkipEligible P st a := by
  simp [noSkipEligibleActions]
theorem noSkipEligibleActions_nonempty_of_ne_univ {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c))
    {st : PartialSchedule V C} (hs : st.IsSound P) (hne : st.done ≠ Finset.univ) :
    (noSkipEligibleActions P st).Nonempty := by
  by_cases hex : ∃ v c, IsDispatchEligible P st v c
  · obtain ⟨v, c, hv⟩ := hex; exact ⟨.task v c, (mem_noSkipEligibleActions P st _).mpr hv⟩
  · by_cases hrun : HasRunningTask P st
    · exact ⟨.skip, (mem_noSkipEligibleActions P st .skip).mpr ⟨hrun, hex⟩⟩
    · exact (hex (exists_isDispatchEligible_of_not_hasRunningTask hP hcompat hs hrun hne)).elim
/-- Masked softmax probability in Algorithm 2 with `a_skip` removed. -/
noncomputable def noSkipPolicyProb (P : Problem V C r) (st : PartialSchedule V C) (u : V → C → ℝ)
    (ψ : SkipParams) (k : ℕ) (a : ExtendedAction V C) : ℝ :=
  @ite ℝ (a ∈ noSkipEligibleActions P st) (Classical.propDecidable _)
    ((noSkipEligibleActions P st).softmax (actionScore (Fintype.card V) u ψ k) a) 0
theorem noSkipPolicyProb_nonneg (P : Problem V C r) (st : PartialSchedule V C) (u : V → C → ℝ)
    (ψ : SkipParams) (k : ℕ) (a : ExtendedAction V C) : 0 ≤ noSkipPolicyProb P st u ψ k a := by
  rw [noSkipPolicyProb]; split_ifs <;> [exact Finset.softmax_nonneg _ _ _; exact le_rfl]
end NoSkipEligibleAndProb
/-- Rollout predicate for Algorithm 2 with `a_skip` removed. -/
@[expose] def IsAlg2NoSkipRolloutFrom [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) : PartialSchedule V C → List (ExtendedAction V C) → Prop
  | st, [] => st.done = Finset.univ
  | st, a :: ω => st.done ≠ Finset.univ ∧ IsNoSkipEligible P st a ∧
      IsAlg2NoSkipRolloutFrom P (applyExtendedAction P st a) ω
/-- Complete no-skip Algorithm 2 rollout from `initPartialSchedule defaultPool`. -/
@[expose] def IsAlg2NoSkipRollout [Fintype V] [DecidableEq V] [DecidableEq C] (P : Problem V C r)
    (defaultPool : C) (ω : List (ExtendedAction V C)) : Prop :=
  IsAlg2NoSkipRolloutFrom P (initPartialSchedule defaultPool) ω
theorem IsAlg2NoSkipRolloutFrom.to_alg2RolloutFrom [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {st : PartialSchedule V C} {ω : List (ExtendedAction V C)}
    (hω : IsAlg2NoSkipRolloutFrom P st ω) : IsAlg2RolloutFrom P st ω := by
  induction ω generalizing st with
  | nil => exact (isAlg2RolloutFrom_nil P st).mpr hω
  | cons _ _ ih =>
    rcases hω with ⟨hne, ha, hr⟩
    exact (isAlg2RolloutFrom_cons P st _ _).mpr ⟨hne, ha.to_extended, ih hr⟩
theorem IsAlg2NoSkipRollout.to_alg2Rollout [Fintype V] [DecidableEq V] [DecidableEq C]
    {P : Problem V C r} {defaultPool : C} {ω : List (ExtendedAction V C)}
    (hω : IsAlg2NoSkipRollout P defaultPool ω) : IsAlg2Rollout P defaultPool ω :=
  IsAlg2NoSkipRolloutFrom.to_alg2RolloutFrom hω
section NoSkipProb
variable [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
/-- Rollout probability in Algorithm 2 with `a_skip` removed. -/
noncomputable def alg2NoSkipRolloutProbFrom (P : Problem V C r) (u : V → C → ℝ) (ψ : SkipParams)
    (k : ℕ) (st : PartialSchedule V C) : List (ExtendedAction V C) → ℝ
  | [] => 1
  | a :: ω => noSkipPolicyProb P st u ψ k a *
      alg2NoSkipRolloutProbFrom P u ψ (k + 1) (applyExtendedAction P st a) ω
/-- Total rollout probability in Algorithm 2 with `a_skip` removed. -/
noncomputable def alg2NoSkipRolloutProb (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ)
    (ψ : SkipParams) (ω : List (ExtendedAction V C)) : ℝ :=
  alg2NoSkipRolloutProbFrom P u ψ 0 (initPartialSchedule defaultPool) ω
/-- Finite set of all valid no-skip rollouts of Algorithm 2. -/
noncomputable def alg2NoSkipRollouts (P : Problem V C r) (defaultPool : C) :
    Finset (List (ExtendedAction V C)) :=
  @Finset.filter _ (IsAlg2NoSkipRollout P defaultPool) (Classical.decPred _)
    (boundedExtendedActionLists (2 * Fintype.card V))
lemma alg2NoSkipRollouts_def (P : Problem V C r) (defaultPool : C) :
    alg2NoSkipRollouts P defaultPool = @Finset.filter _ (IsAlg2NoSkipRollout P defaultPool)
      (Classical.decPred _) (boundedExtendedActionLists (2 * Fintype.card V)) := by
  rw [alg2NoSkipRollouts]
/-- Induced schedule distribution in `Sampling` mode when `a_skip` is removed. -/
noncomputable def alg2NoSkipScheduleProb (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ)
    (ψ : SkipParams) (x : Schedule V C) : ℝ :=
  ∑ ω ∈ @Finset.filter _ (fun ω ↦ alg2RolloutSchedule P defaultPool ω = x) (Classical.decPred _)
      (alg2NoSkipRollouts P defaultPool), alg2NoSkipRolloutProb P defaultPool u ψ ω
lemma alg2NoSkipScheduleProb_def (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ)
    (ψ : SkipParams) (x : Schedule V C) : alg2NoSkipScheduleProb P defaultPool u ψ x =
      ∑ ω ∈ @Finset.filter _ (fun ω ↦ alg2RolloutSchedule P defaultPool ω = x)
          (Classical.decPred _) (alg2NoSkipRollouts P defaultPool),
        alg2NoSkipRolloutProb P defaultPool u ψ ω := by rw [alg2NoSkipScheduleProb]
end NoSkipProb
section NoSkipGreedy
variable [Fintype V] [Fintype C] [DecidableEq C] [LinearOrder V] [LinearOrder C]
/-- Deterministic `Greedy` step in Algorithm 2 with `a_skip` removed. -/
noncomputable def alg2NoSkipGreedyStep (P : Problem V C r) (st : PartialSchedule V C)
    (u : V → C → ℝ) (ψ : SkipParams) (k : ℕ) : Option (ExtendedAction V C) :=
  chooseMaxAction (noSkipEligibleActions P st) (actionScore (Fintype.card V) u ψ k)
section
variable [DecidableEq V]
/-- Iterate deterministic no-skip `Greedy` steps up to `m` decisions. -/
noncomputable def alg2NoSkipGreedySteps (P : Problem V C r) (u : V → C → ℝ) (ψ : SkipParams) :
    ℕ → ℕ → PartialSchedule V C → PartialSchedule V C
  | 0, _, st => st
  | m + 1, k, st => if st.done = Finset.univ then st
      else match alg2NoSkipGreedyStep P st u ψ k with
      | some a => alg2NoSkipGreedySteps P u ψ m (k + 1) (applyExtendedAction P st a) | none => st
@[simp] theorem alg2NoSkipGreedySteps_succ (P : Problem V C r) (u : V → C → ℝ) (ψ : SkipParams)
    (m k : ℕ) (st : PartialSchedule V C) : alg2NoSkipGreedySteps P u ψ (m + 1) k st =
      if st.done = Finset.univ then st else match alg2NoSkipGreedyStep P st u ψ k with
        | some a => alg2NoSkipGreedySteps P u ψ m (k + 1) (applyExtendedAction P st a)
        | none => st := by rw [alg2NoSkipGreedySteps]; congr
/-- Schedule produced by Algorithm 2 in `Greedy` mode when `a_skip` is removed. -/
noncomputable def alg2NoSkipGreedySchedule (P : Problem V C r) (defaultPool : C) (u : V → C → ℝ)
    (ψ : SkipParams) : Schedule V C := (alg2NoSkipGreedySteps P u ψ (2 * Fintype.card V) 0
      (initPartialSchedule defaultPool)).toSchedule
lemma alg2NoSkipGreedySchedule_def (P : Problem V C r) (defaultPool : C)
    (u : V → C → ℝ) (ψ : SkipParams) : alg2NoSkipGreedySchedule P defaultPool u ψ =
      (alg2NoSkipGreedySteps P u ψ (2 * Fintype.card V) 0
        (initPartialSchedule defaultPool)).toSchedule := by rw [alg2NoSkipGreedySchedule]
end
end NoSkipGreedy
private lemma filter_notMem_insert [DecidableEq V] (v : V) (d : Finset V) (l : List (V × C)) :
    l.filter (fun b ↦ @decide (b.1 ∉ insert v d) (Classical.propDecidable _)) =
      (l.filter (fun b ↦ @decide (b.1 ∉ d) (Classical.propDecidable _))).filter
        (fun b ↦ @decide (b.1 ∉ insert v d) (Classical.propDecidable _)) := by
  rw [List.filter_filter]; refine List.filter_congr fun b _ ↦ ?_
  by_cases h1 : b.1 ∈ d <;> by_cases h2 : b.1 = v <;> simp [h1, h2]
private lemma listScheduleStep_eq [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (ω : List (V × C)) (st : PartialSchedule V C) :
    listScheduleStep P ω st = if st.done = Finset.univ then st else
      match ω.find? (fun a ↦ @decide (IsDispatchEligible P st a.1 a.2)
          (Classical.propDecidable _)) with
      | some (v, c) => dispatchStep st v c
      | none => if @decide (HasRunningTask P st) (Classical.propDecidable _)
          then advanceStep P st else st := rfl
private lemma listScheduleSteps_of_done [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (ω : List (V × C)) (k : ℕ) {st : PartialSchedule V C}
    (hd : st.done = Finset.univ) : listScheduleSteps P ω k st = st := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [listScheduleSteps_succ, listScheduleStep_eq, ite_eq_left hd, ih]
private lemma find?_eq_find?_filter {α : Type*} (p q : α → Bool) (l : List α)
    (hpq : ∀ a ∈ l, p a = true → q a = true) : l.find? p = (l.filter q).find? p := by
  induction l with
  | nil => rfl
  | cons a _ ih =>
    have ihl := ih fun b hb ↦ hpq b (List.mem_cons_of_mem a hb)
    by_cases hpa : p a = true
    · simp [hpa, hpq a List.mem_cons_self hpa]
    · rw [List.find?_cons_of_neg hpa]; by_cases hqa : q a = true <;> simp [hqa, hpa, ihl]
private lemma alg2NoSkipRolloutFrom_listScheduleSteps_eq [Fintype V] [DecidableEq V]
    [DecidableEq C] {P : Problem V C r} {ω_all : List (V × C)} :
    ∀ (m : ℕ) (st : PartialSchedule V C) (ω : List (ExtendedAction V C)),
      IsAlg2NoSkipRolloutFrom P st ω → ω.length ≤ m →
      (ExtendedAction.taskActions ω).filter (fun a ↦ @decide (a.1 ∉ st.done)
        (Classical.propDecidable _)) =
        ω_all.filter (fun a ↦ @decide (a.1 ∉ st.done) (Classical.propDecidable _)) →
      alg2RunTrace P st ω = listScheduleSteps P ω_all m st := by
  intro m; induction m with
  | zero => intro st ω _ hl _; rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]; rfl
  | succ m ih =>
    intro st ω hω hl hfilt; cases ω with
    | nil => rw [alg2RunTrace_nil, listScheduleSteps_of_done P ω_all (m + 1) hω]
    | cons a ω' =>
      rcases hω with ⟨hne, ha, hr⟩
      let pred (p : V × C) :=
        @decide (IsDispatchEligible P st p.1 p.2) (Classical.propDecidable _)
      let q (p : V × C) := @decide (p.1 ∉ st.done) (Classical.propDecidable _)
      have hpq (l : List (V × C)) : l.find? pred = (l.filter q).find? pred :=
        find?_eq_find?_filter pred q l fun p _ hp ↦ dec_t (of_dec hp).1
      have hfind_eq : ω_all.find? pred = (ExtendedAction.taskActions (a :: ω')).find? pred := by
        rw [hpq ω_all, hpq (ExtendedAction.taskActions (a :: ω')), hfilt]
      cases a with
      | task v c =>
        rw [alg2RunTrace_cons, applyExtendedAction_task, listScheduleSteps_succ,
          listScheduleStep_eq, ite_eq_right hne, hfind_eq, ExtendedAction.taskActions_cons_task,
          List.find?_cons_of_pos (p := pred) (dec_t (p := IsDispatchEligible P st v c) ha)]
        refine ih (dispatchStep st v c) ω' hr (by simp at hl; omega) ?_
        rw [dispatchStep_done, filter_notMem_insert, filter_notMem_insert v st.done ω_all,
          ← hfilt, ExtendedAction.taskActions_cons_task, List.filter_cons_of_pos (p := q)
          (dec_t ha.1), List.filter_cons_of_neg (by simp)]
      | skip =>
        rw [alg2RunTrace_cons, applyExtendedAction_skip, listScheduleSteps_succ,
          listScheduleStep_eq, ite_eq_right hne, hfind_eq, List.find?_eq_none.mpr fun p _ hp ↦
            ha.2 ⟨p.1, p.2, of_dec hp⟩, ite_eq_left (dec_t ha.1)]
        refine ih (advanceStep P st) ω' hr (by simp at hl; omega) ?_
        rw [advanceStep_done]; exact hfilt
private def PartialStateEq (st₁ st₂ : PartialSchedule V C) : Prop :=
  st₁.tCur = st₂.tCur ∧ st₁.done = st₂.done ∧
    ∀ v ∈ st₁.done, st₁.start v = st₂.start v ∧ st₁.pool v = st₂.pool v
private lemma PartialStateEq.symm {st₁ st₂ : PartialSchedule V C} (h : PartialStateEq st₁ st₂) :
    PartialStateEq st₂ st₁ :=
  ⟨h.1.symm, h.2.1.symm, fun v hv ↦ let ⟨hs, hp⟩ := h.2.2 v (h.2.1 ▸ hv); ⟨hs.symm, hp.symm⟩⟩
private lemma PartialStateEq.elig_iff [DecidableEq C] {P : Problem V C r}
    {a b : PartialSchedule V C} (v : V) (c : C) (h : PartialStateEq a b) :
    IsDispatchEligible P a v c ↔ IsDispatchEligible P b v c := by
  have hact_sub {x y : PartialSchedule V C} (hxy : PartialStateEq x y) (τ : ℝ) :
      partialActiveTasks P x τ c ⊆ partialActiveTasks P y τ c := fun u hu ↦
    let ⟨hd, hp, ha, hb⟩ := (mem_partialActiveTasks P x τ c u).mp hu
    let ⟨hs, hq⟩ := hxy.2.2 u hd
    (mem_partialActiveTasks P y τ c u).mpr ⟨hxy.2.1 ▸ hd, hq.symm.trans hp, hs ▸ ha, hs ▸ hq ▸ hb⟩
  have mp {x y : PartialSchedule V C} (hxy : PartialStateEq x y) :
      IsDispatchEligible P x v c → IsDispatchEligible P y v c := fun ⟨h1, h2, h3, h4⟩ ↦
    let hact := Finset.Subset.antisymm (hact_sub hxy y.tCur) (hact_sub hxy.symm y.tCur)
    ⟨hxy.2.1 ▸ h1, fun u hadj ↦ let ⟨hu, hend⟩ := h2 u hadj; let ⟨hs, hp⟩ := hxy.2.2 u hu
      ⟨hxy.2.1 ▸ hu, hs ▸ hp ▸ hxy.1 ▸ hend⟩, by simpa [hxy.1, hact] using h3, h4⟩
  exact ⟨mp h, mp h.symm⟩
private lemma PartialStateEq.run_iff {P : Problem V C r} {a b : PartialSchedule V C}
    (h : PartialStateEq a b) : HasRunningTask P a ↔ HasRunningTask P b :=
  let mp {x y : PartialSchedule V C} (hxy : PartialStateEq x y) : HasRunningTask P x →
      HasRunningTask P y := fun ⟨u, hu, h1, h2⟩ ↦ let ⟨hs, hp⟩ := hxy.2.2 u hu
    ⟨u, hxy.2.1 ▸ hu, hs ▸ hxy.1 ▸ h1, hs ▸ hp ▸ hxy.1 ▸ h2⟩
  ⟨mp h, mp h.symm⟩
private lemma listScheduleSteps_congr_state [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (ω : List (V × C)) :
    ∀ (k : ℕ) (st₁ st₂ : PartialSchedule V C), PartialStateEq st₁ st₂ →
      PartialStateEq (listScheduleSteps P ω k st₁) (listScheduleSteps P ω k st₂) := by
  intro k; induction k with
  | zero => exact fun _ _ h ↦ h
  | succ k ih =>
    intro st₁ st₂ h; rw [listScheduleSteps_succ, listScheduleSteps_succ]; refine ih _ _ ?_
    by_cases hd1 : st₁.done = Finset.univ
    · have hd2 : st₂.done = Finset.univ := h.2.1.symm.trans hd1
      rwa [listScheduleStep_eq, ite_eq_left hd1, listScheduleStep_eq, ite_eq_left hd2]
    · have hd2 : st₂.done ≠ Finset.univ := fun he ↦ hd1 (h.2.1.trans he)
      have hfe : (fun a : V × C ↦ @decide (IsDispatchEligible P st₁ a.1 a.2)
          (Classical.propDecidable _)) = (fun a ↦ @decide (IsDispatchEligible P st₂ a.1 a.2)
          (Classical.propDecidable _)) := funext fun a ↦ decide_eq_decide.mpr (h.elig_iff a.1 a.2)
      rw [listScheduleStep_eq, ite_eq_right hd1, listScheduleStep_eq, ite_eq_right hd2, ← hfe]
      cases hres : ω.find? (fun a ↦ @decide (IsDispatchEligible P st₁ a.1 a.2)
          (Classical.propDecidable _)) with
      | some a =>
        have hfs := List.find?_some hres; refine ⟨h.1, by simp [h.2.1], fun u hu ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hu' <;> [simp [h.1];
          simpa [show u ≠ a.1 from fun he ↦ (of_dec hfs).1 (he ▸ hu')] using h.2.2 u hu']
      | none =>
        by_cases hrun : HasRunningTask P st₁
        · have hrun2 := h.run_iff.mp hrun
          rw [ite_eq_left (dec_t hrun), ite_eq_left (dec_t hrun2)]
          have hrs_sub {x y : PartialSchedule V C} (hxy : PartialStateEq x y) :
              runningSet P x ⊆ runningSet P y := fun u hu ↦
            let ⟨hd, h1, h2⟩ := mem_runningSet.mp hu; let ⟨hs, hp⟩ := hxy.2.2 u hd
            mem_runningSet.mpr ⟨hxy.2.1 ▸ hd, hs ▸ hxy.1 ▸ h1, hs ▸ hp ▸ hxy.1 ▸ h2⟩
          have hrs := Finset.Subset.antisymm (hrs_sub h) (hrs_sub h.symm)
          refine ⟨?_, h.2.1, h.2.2⟩
          simp only [advanceStep_tCur, nextCompletionTime_def,
            dite_eq_left (hasRunningTask_iff_runningSet_nonempty.mp hrun),
            dite_eq_left (hasRunningTask_iff_runningSet_nonempty.mp hrun2)]
          congr 1; rw [← hrs]; exact Finset.image_congr fun u hu ↦ by
            obtain ⟨hs, hp⟩ := h.2.2 u (mem_runningSet.mp hu).1; rw [hs, hp]
        · have hrun2 : ¬ HasRunningTask P st₂ := fun hr ↦ hrun (h.run_iff.mpr hr)
          rwa [ite_eq_right fun hr ↦ hrun (of_dec hr), ite_eq_right fun hr ↦ hrun2 (of_dec hr)]
/-- Every valid no-skip rollout of Algorithm 2 produces `listSchedule P (taskActions ω)`. -/
theorem IsAlg2NoSkipRollout.toSchedule_eq_listSchedule [Fintype V] [DecidableEq V] [DecidableEq C]
    [Nonempty C] {P : Problem V C r} {defaultPool : C} {ω : List (ExtendedAction V C)}
    (hω : IsAlg2NoSkipRollout P defaultPool ω) :
    alg2RolloutSchedule P defaultPool ω = listSchedule P (ExtendedAction.taskActions ω) := by
  have htrace := alg2NoSkipRolloutFrom_listScheduleSteps_eq
    (ω_all := ExtendedAction.taskActions ω) (2 * Fintype.card V)
    (initPartialSchedule defaultPool) ω hω hω.to_alg2Rollout.length_le rfl
  obtain ⟨_, _, hsp⟩ := listScheduleSteps_congr_state P (ExtendedAction.taskActions ω)
    (2 * Fintype.card V) (initPartialSchedule defaultPool)
    (initPartialSchedule (Classical.arbitrary C)) ⟨rfl, rfl, fun _ h ↦ by simp at h⟩
  rw [alg2RolloutSchedule_def, listSchedule_def, htrace]
  ext v <;> [exact (hsp v ((htrace ▸ hω.to_alg2Rollout.2) ▸ Finset.mem_univ v)).1;
    exact (hsp v ((htrace ▸ hω.to_alg2Rollout.2) ▸ Finset.mem_univ v)).2]
/-- Under `a_skip` removal, any schedule outside `reachableSchedules (IsActionSeq P)
(listSchedule P)` receives probability `0` in `Sampling` mode. -/
theorem alg2NoSkipScheduleProb_eq_zero_of_not_mem_listSchedule [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] [Nonempty C] {P : Problem V C r} (hP : P.IsWellFormed)
    (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams) {x : Schedule V C}
    (hx : x ∉ reachableSchedules (IsActionSeq P) (listSchedule P)) :
    alg2NoSkipScheduleProb P defaultPool u ψ x = 0 := by
  rw [alg2NoSkipScheduleProb_def]; refine Finset.sum_eq_zero fun ω hω ↦ False.elim <| hx ?_
  have hω' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hω
  have hns : IsAlg2NoSkipRollout P defaultPool ω := ((@Finset.mem_filter _ _ (Classical.decPred _)
    _ _).mp (alg2NoSkipRollouts_def P defaultPool ▸ hω'.1)).2
  exact ⟨_, (hns.to_alg2Rollout.isExtendedActionSeq hP).isActionSeq_taskActions,
    by rw [← hns.toSchedule_eq_listSchedule, hω'.2]⟩
/-- Under `a_skip` removal, deterministic `Greedy` mode always outputs a schedule in
`reachableSchedules (IsActionSeq P) (listSchedule P)`. -/
theorem alg2NoSkipGreedySchedule_mem_reachable_listSchedule [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] [LinearOrder V] [LinearOrder C] [Nonempty C]
    {P : Problem V C r} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, ∃ c : C, IsActionCompatible P (v, c))
    (defaultPool : C) (u : V → C → ℝ) (ψ : SkipParams) :
    alg2NoSkipGreedySchedule P defaultPool u ψ ∈
      reachableSchedules (IsActionSeq P) (listSchedule P) := by
  obtain ⟨ω, hω, heq⟩ := greedySteps_exists_rollout hP defaultPool
    (fun st k ↦ alg2NoSkipGreedyStep P st u ψ k) (alg2NoSkipGreedySteps P u ψ) (fun _ _ ↦ rfl)
    (alg2NoSkipGreedySteps_succ P u ψ) (fun _ ↦ IsAlg2NoSkipRolloutFrom P) (fun _ _ h ↦ h)
    (fun k st hs hd ↦ by
      obtain ⟨a, ha, hm, _⟩ := chooseMaxAction_eq_some_of_nonempty
        (noSkipEligibleActions_nonempty_of_ne_univ hP hcompat hs hd)
        (actionScore (Fintype.card V) u ψ k)
      have hns := (mem_noSkipEligibleActions P st a).mp hm
      exact ⟨a, by rw [alg2NoSkipGreedyStep]; exact ha, hns.to_extended,
        fun _ hr ↦ ⟨hd, hns, hr⟩⟩)
  exact ⟨ExtendedAction.taskActions ω,
    ((IsAlg2NoSkipRollout.to_alg2Rollout hω).isExtendedActionSeq hP).isActionSeq_taskActions,
    by rw [← IsAlg2NoSkipRollout.toSchedule_eq_listSchedule hω, alg2RolloutSchedule_def,
      alg2NoSkipGreedySchedule_def, heq]⟩
end MaskedSoftmaxAndAlgorithm2

section SkipExtendedGenMap
variable {V C : Type*} {r : ℕ}
/-- Remove and return the first element of a list satisfying predicate `p`. -/
def eraseFirstPred {α : Type*} (p : α → Bool) : List α → Option (α × List α)
  | [] => none
  | a :: l => if p a then some (a, l) else (eraseFirstPred p l).map fun (b, l') ↦ (b, a :: l')
@[simp] theorem eraseFirstPred_nil {α : Type*} (p : α → Bool) :
    eraseFirstPred p [] = none := by rw [eraseFirstPred]
@[simp] theorem eraseFirstPred_cons {α : Type*} (p : α → Bool) (a : α) (l : List α) :
    eraseFirstPred p (a :: l) = if p a then some (a, l)
      else (eraseFirstPred p l).map fun (b, l') ↦ (b, a :: l') := by rw [eraseFirstPred]
theorem eraseFirstPred_eq_none_iff {α : Type*} (p : α → Bool) (l : List α) :
    eraseFirstPred p l = none ↔ ∀ a ∈ l, p a = false := by
  induction l with
  | nil => simp | cons a _ ih => rw [eraseFirstPred_cons]; cases h : p a <;> simp [h, ih]
theorem eraseFirstPred_perm {α : Type*} {p : α → Bool} {l : List α} {a : α} {l' : List α}
    (h : eraseFirstPred p l = some (a, l')) : l.Perm (a :: l') := by
  induction l generalizing l' with
  | nil => simp at h
  | cons b _ ih =>
    rw [eraseFirstPred_cons] at h; split_ifs at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact .refl _
    · obtain ⟨⟨c, l₁⟩, hc, he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact (List.Perm.cons b (ih hc)).trans (.swap c b l₁)
theorem eraseFirstPred_find? {α : Type*} (p : α → Bool) (l : List α) :
    (eraseFirstPred p l).map Prod.fst = l.find? p := by
  induction l with
  | nil => rfl
  | cons a _ ih =>
    rw [eraseFirstPred_cons, List.find?_cons]; cases p a <;> simp [Function.comp_def, ih]
theorem eraseFirstPred_filter_eq {α : Type*} {p : α → Bool} {l : List α} {a : α} {l' : List α}
    (h : eraseFirstPred p l = some (a, l')) (q : α → Bool) (hqa : q a = false) :
    l'.filter q = l.filter q := by
  induction l generalizing l' with
  | nil => simp at h
  | cons b _ ih =>
    rw [eraseFirstPred_cons] at h; split_ifs at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); simp [hqa]
    · obtain ⟨⟨c, l₁⟩, hc, he⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; by_cases hqb : q b = true <;> simp [hqb, ih hc]
section SkipExtendedDefs
variable [Fintype V] [DecidableEq V] [DecidableEq C]
/-- Single transition step of the skip-extended generation map $S_d$ (Algorithm 3). -/
noncomputable def skipExtendedStep (P : Problem V C r) :
    PartialSchedule V C × List (ExtendedAction V C) →
      PartialSchedule V C × List (ExtendedAction V C)
  | (st, rem) => if st.done = Finset.univ then (st, rem)
    else if @decide (∃ v c, IsDispatchEligible P st v c) (Classical.propDecidable _) then
      match eraseFirstPred (fun a ↦ @decide (IsExtendedActionEligible P st a)
          (Classical.propDecidable _)) rem with
      | some (a, rem') => (applyExtendedAction P st a, rem')
      | none => if @decide (HasRunningTask P st) (Classical.propDecidable _)
          then (advanceStep P st, rem) else (st, rem)
    else if @decide (HasRunningTask P st) (Classical.propDecidable _)
      then (advanceStep P st, rem) else (st, rem)
lemma skipExtendedStep_def (P : Problem V C r) (st : PartialSchedule V C)
    (rem : List (ExtendedAction V C)) : skipExtendedStep P (st, rem) =
      if st.done = Finset.univ then (st, rem)
      else if @decide (∃ v c, IsDispatchEligible P st v c) (Classical.propDecidable _) then
        match eraseFirstPred (fun a ↦ @decide (IsExtendedActionEligible P st a)
            (Classical.propDecidable _)) rem with
        | some (a, rem') => (applyExtendedAction P st a, rem')
        | none => if @decide (HasRunningTask P st) (Classical.propDecidable _)
            then (advanceStep P st, rem) else (st, rem)
      else if @decide (HasRunningTask P st) (Classical.propDecidable _)
        then (advanceStep P st, rem) else (st, rem) := by rw [skipExtendedStep]; rfl
/-- Iterate `skipExtendedStep` `k` times. -/
noncomputable def skipExtendedSteps (P : Problem V C r) :
    ℕ → PartialSchedule V C × List (ExtendedAction V C) →
      PartialSchedule V C × List (ExtendedAction V C)
  | 0, s => s | k + 1, s => skipExtendedSteps P k (skipExtendedStep P s)
@[simp] theorem skipExtendedSteps_succ (P : Problem V C r) (k : ℕ)
    (s : PartialSchedule V C × List (ExtendedAction V C)) : skipExtendedSteps P (k + 1) s =
      skipExtendedSteps P k (skipExtendedStep P s) := by rw [skipExtendedSteps]
private lemma skipExtendedSteps_of_done_univ (P : Problem V C r) (k : ℕ)
    {st : PartialSchedule V C} (rem : List (ExtendedAction V C)) (hd : st.done = Finset.univ) :
    skipExtendedSteps P k (st, rem) = (st, rem) := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [skipExtendedSteps_succ, skipExtendedStep_def, ite_eq_left hd, ih]
end SkipExtendedDefs
/-- Skip-extended generation map $S_d : \overline{\Omega}_{\mathrm{action}} \to \mathcal{X}$
(Algorithm 3 `\label{alg:S_d}`). -/
noncomputable def skipExtendedGenMap [Fintype V] [DecidableEq V] [DecidableEq C] [Nonempty C]
    (P : Problem V C r) (ω : List (ExtendedAction V C)) : Schedule V C :=
  (skipExtendedSteps P (2 * Fintype.card V + ω.length)
    (initPartialSchedule (Classical.arbitrary C), ω)).1.toSchedule
lemma skipExtendedGenMap_def [Fintype V] [DecidableEq V] [DecidableEq C] [Nonempty C]
    (P : Problem V C r) (ω : List (ExtendedAction V C)) :
    skipExtendedGenMap P ω = (skipExtendedSteps P (2 * Fintype.card V + ω.length)
      (initPartialSchedule (Classical.arbitrary C), ω)).1.toSchedule := by rw [skipExtendedGenMap]
/-- For every well-formed `P` and valid extended action sequence `ω`, `skipExtendedGenMap P ω` is
a feasible schedule (`IsFeasibleSchedule P`). -/
theorem isFeasibleSchedule_skipExtendedGenMap [Fintype V] [DecidableEq V] [DecidableEq C]
    [Nonempty C] {P : Problem V C r} (hP : P.IsWellFormed) {ω : List (ExtendedAction V C)}
    (hω : IsExtendedActionSeq P ω) : IsFeasibleSchedule P (skipExtendedGenMap P ω) := by
  have hmain : ∀ (k : ℕ) (st : PartialSchedule V C) (rem : List (ExtendedAction V C)),
      st.IsSound P → (∀ v c, .task v c ∈ rem → IsActionCompatible P (v, c)) →
      (∀ v : V, v ∉ st.done → ∃ c : C, .task v c ∈ rem) → alg2Potential P st + rem.length ≤ k →
      (skipExtendedSteps P k (st, rem)).1.IsSound P ∧
        (skipExtendedSteps P k (st, rem)).1.done = Finset.univ := by
    intro k; induction k with
    | zero =>
      intro st _ hs _ _ h; dsimp only [skipExtendedSteps]
      exact ⟨hs, done_eq_univ_of_alg2Potential_le_zero (P := P) (by omega)⟩
    | succ k ih =>
      intro st rem hs hc hrem hpot; by_cases hd : st.done = Finset.univ
      · rw [skipExtendedSteps_of_done_univ P (k + 1) rem hd]; exact ⟨hs, hd⟩
      · have hadv (hno : ∀ v c, IsDispatchEligible P st v c → .task v c ∉ rem) :
            let nxt := if @decide (HasRunningTask P st) (Classical.propDecidable _)
              then (advanceStep P st, rem) else (st, rem)
            (skipExtendedSteps P k nxt).1.IsSound P ∧
              (skipExtendedSteps P k nxt).1.done = Finset.univ := by
          have hr : HasRunningTask P st := by_contra fun hn ↦
            let ⟨v, _, hel⟩ := exists_isDispatchEligible_of_not_hasRunningTask hP
              (fun u ↦ let ⟨c, hc⟩ := hω.exists_mem_of_vertex u; ⟨c, hω.compatible hc⟩) hs hn hd
            let ⟨c, hvc⟩ := hrem v hel.1
            hno v c ⟨hel.1, hel.2.1, fun l ↦ by
              simpa [Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
                let ⟨h1, _, h2, h3⟩ := (mem_partialActiveTasks P st st.tCur c u).mp hu
                hn ⟨u, h1, h2, h3⟩] using (hc v c hvc).1 l, (hc v c hvc).2⟩ hvc
          have : alg2Potential P (advanceStep P st) < alg2Potential P st :=
            alg2Potential_lt_applyExtendedAction hd (a := .skip) hr
          rw [ite_eq_left (dec_t hr)]; exact ih _ _ hs.advanceStep hc hrem (by omega)
        rw [skipExtendedSteps_succ, skipExtendedStep_def, ite_eq_right hd]
        by_cases hex : ∃ v c, IsDispatchEligible P st v c
        · rw [ite_eq_left (dec_t hex)]
          cases hres : eraseFirstPred (fun a ↦ @decide (IsExtendedActionEligible P st a)
              (Classical.propDecidable _)) rem with
          | some p =>
            rcases p with ⟨a, rem'⟩; dsimp only
            have ha : IsExtendedActionEligible P st a := of_dec (List.find?_some (p := fun x ↦
              @decide (IsExtendedActionEligible P st x) (Classical.propDecidable _))
              (by rw [← eraseFirstPred_find?, hres]; rfl))
            have hp := eraseFirstPred_perm hres; have hlen := hp.length_eq
            have := alg2Potential_lt_applyExtendedAction hd ha
            refine ih _ _ (hs.applyExtendedAction hP ha) (fun _ _ h ↦ hc _ _
              (hp.mem_iff.mpr (.tail _ h))) (fun u hu ↦ ?_) (by simp at hlen; omega)
            obtain ⟨c₀, hc₀⟩ := hrem u fun h ↦ hu (by cases a <;> simp [h])
            exact (List.mem_cons.mp (hp.mem_iff.mp hc₀)).elim
              (fun heq ↦ by cases a <;> cases heq; exact (hu (by simp)).elim) (⟨c₀, ·⟩)
          | none => exact hadv fun v c hel hvc ↦ Bool.false_ne_true <|
              ((eraseFirstPred_eq_none_iff _ rem).mp hres (.task v c) hvc).symm.trans (dec_t hel)
        · rw [ite_eq_right fun h ↦ hex (of_dec h)]; exact hadv fun v c hel _ ↦ hex ⟨v, c, hel⟩
  obtain ⟨hs, hd⟩ := hmain (2 * Fintype.card V + ω.length) (initPartialSchedule _) ω
    (isSound_initPartialSchedule hP _) (fun _ _ h ↦ hω.compatible h)
    (fun v _ ↦ hω.exists_mem_of_vertex v) (Nat.add_le_add_right (alg2Potential_le_two_card P _) _)
  exact skipExtendedGenMap_def P ω ▸ hs.isFeasibleSchedule hd
private lemma listScheduleSteps_stable_of_ge [Fintype V] [DecidableEq V] [DecidableEq C]
    (P : Problem V C r) (ω : List (V × C)) (m : ℕ) (st : PartialSchedule V C)
    (hm : alg2Potential P st ≤ m) :
    ∀ k, m ≤ k → listScheduleSteps P ω k st = listScheduleSteps P ω m st := by
  have hconst (st₀ : PartialSchedule V C) (n : ℕ) (hst : listScheduleStep P ω st₀ = st₀) :
      listScheduleSteps P ω n st₀ = st₀ := by
    induction n with | zero => rfl | succ _ ih => rw [listScheduleSteps_succ, hst, ih]
  induction m generalizing st with
  | zero =>
    intro k _; have hd := done_eq_univ_of_alg2Potential_le_zero hm
    have h0 (n) := hconst st n (by rw [listScheduleStep_eq, ite_eq_left hd]); rw [h0 k, h0 0]
  | succ m ih =>
    intro k hk; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    by_cases hst : listScheduleStep P ω st = st
    · rw [hconst st (k' + 1) hst, hconst st (m + 1) hst]
    · suffices hlt : alg2Potential P (listScheduleStep P ω st) < alg2Potential P st from
        ih _ (by omega) k' (by omega)
      by_cases hd : st.done = Finset.univ
      · exact (hst (by rw [listScheduleStep_eq, ite_eq_left hd])).elim
      · rw [listScheduleStep_eq, ite_eq_right hd] at hst ⊢
        cases hfind : ω.find? (fun a ↦ @decide (IsDispatchEligible P st a.1 a.2)
            (Classical.propDecidable _)) with
        | some a =>
          have hfs := List.find?_some hfind
          simpa using alg2Potential_lt_applyExtendedAction hd (a := .task a.1 a.2) (of_dec hfs)
        | none =>
          by_cases hrun : HasRunningTask P st
          · rw [ite_eq_left (dec_t hrun)]; simpa [applyExtendedAction_skip] using
              alg2Potential_lt_applyExtendedAction hd (a := .skip) hrun
          · exact (hst (by rw [hfind, ite_eq_right fun h ↦ hrun (of_dec h)])).elim
/-- When the extended sequence contains no `.skip` actions, `skipExtendedGenMap` coincides with
`listSchedule`. -/
theorem skipExtendedGenMap_eq_listSchedule_of_no_skip [Fintype V] [DecidableEq V] [DecidableEq C]
    [Nonempty C] (P : Problem V C r) (ω : List (V × C)) :
    skipExtendedGenMap P (ω.map fun a ↦ .task a.1 a.2) = listSchedule P ω := by
  let toTask (a : V × C) : ExtendedAction V C := .task a.1 a.2
  let q (st : PartialSchedule V C) : ExtendedAction V C → Bool
    | .task v _ => @decide (v ∉ st.done) (Classical.propDecidable _) | .skip => false
  have hmain : ∀ (k : ℕ) (st : PartialSchedule V C) (rem : List (ExtendedAction V C)),
      (∀ a ∈ rem, ∃ v c, a = .task v c) → rem.filter (q st) = (ω.map toTask).filter (q st) →
      (skipExtendedSteps P k (st, rem)).1 = listScheduleSteps P ω k st := by
    intro k; induction k with
    | zero => exact fun _ _ _ _ ↦ rfl
    | succ k ih =>
      intro st rem htasks hfilt; by_cases hd : st.done = Finset.univ
      · rw [skipExtendedSteps_of_done_univ P (k + 1) rem hd, listScheduleSteps_of_done P ω _ hd]
      · let p a := @decide (IsExtendedActionEligible P st a) (Classical.propDecidable _)
        let p' (a : V × C) :=
          @decide (IsDispatchEligible P st a.1 a.2) (Classical.propDecidable _)
        have hff (l : List (ExtendedAction V C)) (hl : ∀ a ∈ l, ∃ v c, a = .task v c) :
            l.find? p = (l.filter (q st)).find? p := find?_eq_find?_filter p (q st) l fun a ha
          hpa ↦ by obtain ⟨v, c, rfl⟩ := hl a ha; exact dec_t (of_dec hpa).1
        have hfind_eq : (eraseFirstPred p rem).map Prod.fst = (ω.find? p').map toTask := by
          rw [eraseFirstPred_find?, hff rem htasks, hfilt, ← hff (ω.map toTask) fun a ha ↦
            let ⟨⟨v, c⟩, _, he⟩ := List.mem_map.mp ha; ⟨v, c, he.symm⟩, List.find?_map]; rfl
        have hadv : (skipExtendedSteps P k (if @decide (HasRunningTask P st)
            (Classical.propDecidable _) then (advanceStep P st, rem) else (st, rem))).1 =
            listScheduleSteps P ω k (if @decide (HasRunningTask P st)
              (Classical.propDecidable _) then advanceStep P st else st) := by
          split_ifs
          · exact ih _ rem htasks ((show q (advanceStep P st) = q st from funext fun a ↦ by
              (cases a <;> simp only [q, advanceStep_done]); rfl) ▸ hfilt)
          · exact ih st rem htasks hfilt
        rw [skipExtendedSteps_succ, skipExtendedStep_def, ite_eq_right hd, listScheduleSteps_succ,
          listScheduleStep_eq, ite_eq_right hd]
        by_cases hex : ∃ v c, IsDispatchEligible P st v c
        · rw [ite_eq_left (dec_t hex)]
          cases hres : eraseFirstPred p rem with
          | some pair =>
            rcases pair with ⟨a, rem'⟩
            obtain ⟨v, c, rfl⟩ := htasks a ((eraseFirstPred_perm hres).mem_iff.mpr (.head _))
            rw [hres] at hfind_eq
            obtain ⟨⟨v', c'⟩, hω_find, hvc_eq⟩ := Option.map_eq_some_iff.mp hfind_eq.symm
            obtain ⟨rfl, rfl⟩ := ExtendedAction.task.inj hvc_eq.symm; rw [hω_find]
            refine ih (dispatchStep st v c) rem' (fun b hb ↦ htasks b
              ((eraseFirstPred_perm hres).mem_iff.mpr (.tail _ hb))) ?_
            have hsub (l : List (ExtendedAction V C)) : l.filter (q (dispatchStep st v c)) =
                (l.filter (q st)).filter (q (dispatchStep st v c)) := by
              rw [List.filter_filter]; exact List.filter_congr fun b _ ↦ by
                cases b with | skip => rfl | task u _ => by_cases hu1 : u ∈ st.done <;>
                  by_cases huv : u = v <;> simp [q, dispatchStep_done, hu1, huv]
            rw [eraseFirstPred_filter_eq hres _ (by simp [q, dispatchStep_done]), hsub rem,
              hfilt, ← hsub]
          | none =>
            rw [hres] at hfind_eq; rw [Option.map_eq_none_iff.mp hfind_eq.symm]; exact hadv
        · rw [ite_eq_right fun h ↦ hex (of_dec h),
            List.find?_eq_none.mpr fun a _ hp ↦ hex ⟨a.1, a.2, of_dec hp⟩]; exact hadv
  rw [skipExtendedGenMap_def, listSchedule_def,
    hmain (2 * Fintype.card V + (ω.map toTask).length) (initPartialSchedule _) (ω.map toTask)
      (fun a ha ↦ let ⟨⟨v, c⟩, _, he⟩ := List.mem_map.mp ha; ⟨v, c, he.symm⟩) rfl,
    listScheduleSteps_stable_of_ge P ω (2 * Fintype.card V)
      (initPartialSchedule (Classical.arbitrary C)) (alg2Potential_le_two_card P _) _
      (Nat.le_add_right _ _)]
private lemma order_getElem_notMem_take {order : List V} (hnd : order.Nodup) {i : ℕ}
    (hi : i < order.length) : order[i] ∉ order.take i := fun hm ↦ by
  obtain ⟨j, hj, hj_eq⟩ := List.mem_take_iff_getElem.mp hm
  have := hnd.getElem_inj_iff.mp hj_eq; have := lt_of_lt_of_le hj (Nat.min_le_right i _); omega

section SGSSimulation
variable [Fintype V] [DecidableEq V] [DecidableEq C]
section SGSSimPriv
variable {P : Problem V C r} {w : ScheduleOrder V C}
private def SGSSimInv (P : Problem V C r) (w : ScheduleOrder V C) (order : List V)
    (i : ℕ) (st : PartialSchedule V C) : Prop :=
  st.IsSound P ∧ i ≤ order.length ∧ st.done = (order.take i).toFinset ∧
    (∀ u ∈ st.done, st.start u = (sgsSchedule P w).start u ∧
      st.pool u = (sgsSchedule P w).pool u) ∧
    (∀ hi : i < order.length, st.tCur ≤ (sgsSchedule P w).start (order[i]))
private lemma sgsSimInv_init (hP : P.IsWellFormed) (hw : IsFeasibleOrder P w) (order : List V)
    (defaultPool : C) : SGSSimInv P w order 0 (initPartialSchedule defaultPool) :=
  ⟨isSound_initPartialSchedule hP defaultPool, Nat.zero_le _, by simp, fun _ h ↦ by simp at h,
    fun _ ↦ by simpa using (isFeasibleSchedule_sgsSchedule hP hw).start_nonneg _⟩
private lemma sgsSimInv_isDispatchEligible (hP : P.IsWellFormed) (hw : IsFeasibleOrder P w)
    {order : List V} (htrace : IsSGSTrace P w order) {i : ℕ} {st : PartialSchedule V C}
    (hinv : SGSSimInv P w order i st) (hi : i < order.length)
    (ht : st.tCur = (sgsSchedule P w).start (order[i])) :
    IsDispatchEligible P st (order[i]) (w.pool (order[i])) := by
  have hx := isFeasibleSchedule_sgsSchedule hP hw; let v := order[i]
  refine ⟨by rw [hinv.2.2.1, List.mem_toFinset]; exact order_getElem_notMem_take htrace.nodup hi,
    fun u hadj ↦ ?_, fun l ↦ ?_, (hw.isScheduleOrder.compatible v).2⟩
  · have hpred := (isSGSTrace_iff_take_pred_closed hw.isAcyclic order).mp htrace
    obtain ⟨j, hj, hj_eq⟩ := List.mem_take_iff_getElem.mp (hpred.2.2 (i + 1) u v
      (List.mem_take_iff_getElem.mpr ⟨i, lt_min (Nat.lt_succ_self i) hi, rfl⟩) (.inl hadj))
    have hne : j ≠ i := fun h ↦ by subst h; exact hw.isAcyclic _ (.single (.inl (hj_eq ▸ hadj)))
    have hj_lt : j < i := by have := lt_of_lt_of_le hj (Nat.min_le_left (i + 1) _); omega
    have hud : u ∈ st.done := hinv.2.2.1 ▸ List.mem_toFinset.mpr
      (List.mem_take_iff_getElem.mpr ⟨j, lt_min hj_lt (lt_trans hj_lt hi), hj_eq⟩)
    obtain ⟨hs, hp⟩ := hinv.2.2.2.1 u hud
    exact ⟨hud, by simpa [Schedule.endTime_def, hs, hp, ht] using hx.prec hadj⟩
  · let act := partialActiveTasks P st st.tCur (w.pool v)
    have hv_not : v ∉ act := fun ha ↦ order_getElem_notMem_take htrace.nodup hi
      (List.mem_toFinset.mp (hinv.2.2.1 ▸ (mem_partialActiveTasks P st st.tCur _ v).mp ha).1)
    have hsub : insert v act ⊆ runningTasks P (sgsSchedule P w) ((sgsSchedule P w).start v)
        (w.pool v) := fun u hu ↦ by
      rcases Finset.mem_insert.mp hu with rfl | ha
      · have := P.actualTime_pos (hP.baseTime_pos v) (hw.isScheduleOrder.compatible v).2
        rw [mem_runningTasks, Schedule.endTime_def, sgsSchedule_pool]
        exact ⟨rfl, le_rfl, by linarith⟩
      · obtain ⟨hud, hup, h1, h2⟩ := (mem_partialActiveTasks P st st.tCur _ u).mp ha
        obtain ⟨hs, hp⟩ := hinv.2.2.2.1 u hud; rw [mem_runningTasks]
        exact ⟨hp.symm.trans hup, hs ▸ ht ▸ h1,
          by simpa [Schedule.endTime_def, hs, hp, ht] using h2⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hP.demand_nonneg z l
    rw [Finset.sum_insert hv_not] at hsum; exact hsum.trans (hx.cap (hx.start_nonneg v) _ l)
private lemma sgsSimInv_dispatchStep (hP : P.IsWellFormed) {order : List V}
    (hmono : ∀ i j : Fin order.length, i < j →
      (sgsSchedule P w).start (order.get i) ≤ (sgsSchedule P w).start (order.get j))
    {i : ℕ} {st : PartialSchedule V C} (hinv : SGSSimInv P w order i st) (hi : i < order.length)
    (ht : st.tCur = (sgsSchedule P w).start (order[i]))
    (helig : IsDispatchEligible P st (order[i]) (w.pool (order[i]))) :
    SGSSimInv P w order (i + 1) (dispatchStep st (order[i]) (w.pool (order[i]))) := by
  refine ⟨hinv.1.dispatchStep hP helig, hi, ?_, fun u hu ↦ ?_, fun hi' ↦ ?_⟩
  · rw [dispatchStep_done, hinv.2.2.1, List.take_add_one, List.getElem?_eq_getElem hi,
      Option.toList_some]; ext u
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_append, List.mem_singleton, or_comm]
  · rcases Finset.mem_insert.mp hu with rfl | hu_old
    · simp [ht, sgsSchedule_pool]
    · simpa [show u ≠ order[i] from fun h ↦ helig.1 (h ▸ hu_old)] using hinv.2.2.2.1 u hu_old
  · rw [dispatchStep_tCur, ht]
    exact hmono ⟨i, hi⟩ ⟨i + 1, hi'⟩ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
private lemma sgsSimInv_advanceStep (hP : P.IsWellFormed) (hw : IsFeasibleOrder P w)
    {order : List V} (htrace : IsSGSTrace P w order) (hmono : ∀ i j : Fin order.length, i < j →
      (sgsSchedule P w).start (order.get i) ≤ (sgsSchedule P w).start (order.get j))
    {i : ℕ} {st : PartialSchedule V C} (hinv : SGSSimInv P w order i st) (hi : i < order.length)
    (hlt : st.tCur < (sgsSchedule P w).start (order[i])) :
    HasRunningTask P st ∧ SGSSimInv P w order i (advanceStep P st) := by
  obtain ⟨j, hji, hj1, hj2, hj3⟩ :=
    exists_running_endTime_le_of_lt_start hP hw htrace hmono ⟨i, hi⟩ hinv.1.1 hlt
  have hjd : order.get j ∈ st.done := hinv.2.2.1 ▸ List.mem_toFinset.mpr
    (List.mem_take_iff_getElem.mpr ⟨j.1, lt_min hji (lt_trans hji hi), rfl⟩)
  obtain ⟨hs, hp⟩ := hinv.2.2.2.1 (order.get j) hjd
  have hj2' : st.tCur < st.start (order.get j) + P.actualTime (order.get j)
      (st.pool (order.get j)) := by rw [Schedule.endTime_def] at hj2; rwa [hs, hp]
  have hnext : nextCompletionTime P st ≤ (sgsSchedule P w).start (order[i]) :=
    ((nextCompletionTime_le_endTime hjd (hs.symm ▸ hj1) hj2').trans_eq
      (by rw [hs, hp, Schedule.endTime_def])).trans hj3
  exact ⟨⟨order.get j, hjd, hs.symm ▸ hj1, hj2'⟩, hinv.1.advanceStep, hinv.2.1, hinv.2.2.1,
    hinv.2.2.2.1, fun _ ↦ by simpa [advanceStep_tCur] using hnext⟩
private lemma sgsSim_exists (hP : P.IsWellFormed) (hw : IsFeasibleOrder P w) {order : List V}
    (htrace : IsSGSTrace P w order) (hmono : ∀ i j : Fin order.length, i < j →
      (sgsSchedule P w).start (order.get i) ≤ (sgsSchedule P w).start (order.get j)) :
    ∀ (fuel i : ℕ) (st : PartialSchedule V C),
      SGSSimInv P w order i st → alg2Potential P st ≤ fuel →
      (∃ ω₁ : List (ExtendedAction V C), IsAlg2RolloutFrom P st ω₁ ∧
        (alg2RunTrace P st ω₁).toSchedule = sgsSchedule P w) ∧
      (∃ ω₂ : List (ExtendedAction V C), ω₂.length ≤ fuel ∧
        ExtendedAction.taskActions ω₂ = (order.drop i).map (fun v ↦ (v, w.pool v)) ∧
        ∀ k, fuel ≤ k → (skipExtendedSteps P k (st, ω₂)).1.toSchedule = sgsSchedule P w) := by
  have hdone (st : PartialSchedule V C) (hinv : SGSSimInv P w order order.length st) (f : ℕ) :
      (∃ ω₁ : List (ExtendedAction V C), IsAlg2RolloutFrom P st ω₁ ∧
        (alg2RunTrace P st ω₁).toSchedule = sgsSchedule P w) ∧
      (∃ ω₂ : List (ExtendedAction V C), ω₂.length ≤ f ∧
        ExtendedAction.taskActions ω₂ = (order.drop order.length).map (fun v ↦ (v, w.pool v)) ∧
        ∀ k, f ≤ k → (skipExtendedSteps P k (st, ω₂)).1.toSchedule = sgsSchedule P w) := by
    have hd : st.done = Finset.univ := by
      rw [hinv.2.2.1, List.take_of_length_le le_rfl]; ext v; simp [htrace.mem v]
    have hs : st.toSchedule = sgsSchedule P w := by ext v <;>
      [exact (hinv.2.2.2.1 v (hd ▸ Finset.mem_univ v)).1;
       exact (hinv.2.2.2.1 v (hd ▸ Finset.mem_univ v)).2]
    exact ⟨⟨[], (isAlg2RolloutFrom_nil P st).mpr hd, hs⟩, ⟨[], Nat.zero_le _, by simp,
      fun k _ ↦ by rw [skipExtendedSteps_of_done_univ P k [] hd, hs]⟩⟩
  intro fuel; induction fuel with
  | zero =>
    intro i st hinv hpot
    obtain rfl : i = order.length := by_contra fun hne ↦
      let hi : i < order.length := lt_of_le_of_ne hinv.2.1 hne
      order_getElem_notMem_take htrace.nodup hi (List.mem_toFinset.mp
        (hinv.2.2.1 ▸ (done_eq_univ_of_alg2Potential_le_zero hpot) ▸ Finset.mem_univ _))
    exact hdone st hinv 0
  | succ fuel ih =>
    intro i st hinv hpot; rcases lt_or_eq_of_le hinv.2.1 with hi | rfl
    · have hne : st.done ≠ Finset.univ := fun h ↦ order_getElem_notMem_take htrace.nodup hi
        (List.mem_toFinset.mp (hinv.2.2.1 ▸ h ▸ Finset.mem_univ _))
      by_cases hlt : st.tCur < (sgsSchedule P w).start (order[i])
      · obtain ⟨hrun, hinv'⟩ := sgsSimInv_advanceStep hP hw htrace hmono hinv hi hlt
        have : alg2Potential P (advanceStep P st) < alg2Potential P st :=
          alg2Potential_lt_applyExtendedAction hne (a := .skip) hrun
        obtain ⟨⟨ω₁, hr, hsched⟩, ⟨ω₂, hlen, htasks, hsteps⟩⟩ := ih i _ hinv' (by omega)
        refine ⟨⟨.skip :: ω₁, (isAlg2RolloutFrom_cons P st .skip ω₁).mpr ⟨hne, hrun, hr⟩,
          hsched⟩, ?_⟩
        by_cases hex : ∃ v' c', IsDispatchEligible P st v' c'
        · refine ⟨.skip :: ω₂, Nat.succ_le_succ hlen, by simpa using htasks, fun k hk ↦ ?_⟩
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [skipExtendedSteps_succ, skipExtendedStep_def, ite_eq_right hne, ite_eq_left
            (dec_t hex), eraseFirstPred_cons,
            ite_eq_left (dec_t (isExtendedActionEligible_skip.mpr hrun))]
          dsimp only; rw [applyExtendedAction_skip]; exact hsteps k' (by omega)
        · refine ⟨ω₂, by omega, htasks, fun k hk ↦ ?_⟩
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          rw [skipExtendedSteps_succ, skipExtendedStep_def, ite_eq_right hne, ite_eq_right
            fun h ↦ hex (of_dec h), ite_eq_left (dec_t hrun)]; exact hsteps k' (by omega)
      · have ht := le_antisymm (hinv.2.2.2.2 hi) (not_lt.mp hlt)
        have hel := sgsSimInv_isDispatchEligible hP hw htrace hinv hi ht
        have : alg2Potential P (dispatchStep st (order[i]) (w.pool order[i])) <
            alg2Potential P st := alg2Potential_lt_applyExtendedAction hne (a := .task _ _) hel
        obtain ⟨⟨ω₁, hr, hsched⟩, ⟨ω₂, hlen, htasks, hsteps⟩⟩ :=
          ih (i + 1) _ (sgsSimInv_dispatchStep hP hmono hinv hi ht hel) (by omega)
        refine ⟨⟨.task (order[i]) (w.pool order[i]) :: ω₁, (isAlg2RolloutFrom_cons P st _ ω₁).mpr
          ⟨hne, hel, hr⟩, hsched⟩, ⟨.task (order[i]) (w.pool order[i]) :: ω₂,
          Nat.succ_le_succ hlen, by rw [ExtendedAction.taskActions_cons_task, htasks,
            List.drop_eq_getElem_cons hi, List.map_cons], fun k hk ↦ ?_⟩⟩
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [skipExtendedSteps_succ, skipExtendedStep_def, ite_eq_right hne, ite_eq_left
          (dec_t ⟨_, _, hel⟩), eraseFirstPred_cons,
          ite_eq_left (dec_t (isExtendedActionEligible_task.mpr hel))]; exact hsteps k' (by omega)
    · exact hdone st hinv (fuel + 1)
end SGSSimPriv
/-- Every SGS schedule `sgsSchedule P w` can be realized by a valid Algorithm 2 rollout `ω`. -/
theorem exists_isAlg2Rollout_eq_sgsSchedule {P : Problem V C r} {w : ScheduleOrder V C}
    (hP : P.IsWellFormed) (hw : IsFeasibleOrder P w) (defaultPool : C) :
    ∃ ω : List (ExtendedAction V C), IsAlg2Rollout P defaultPool ω ∧
      alg2RolloutSchedule P defaultPool ω = sgsSchedule P w := by
  obtain ⟨order, htrace, hmono, _⟩ := exists_monotone_sgsTrace hP hw
  exact (sgsSim_exists hP hw htrace hmono (2 * Fintype.card V) 0
    (initPartialSchedule defaultPool) (sgsSimInv_init hP hw order defaultPool)
    (alg2Potential_le_two_card P _)).1
end SGSSimulation
/-- Every schedule in the image of `sgsSchedule` is realized by `skipExtendedGenMap P ω` for some
valid extended action sequence `ω` of length `≤ 2 * Fintype.card V`. -/
theorem skipExtendedGenMap_sgsSchedule_mem [Fintype V] [DecidableEq V] [DecidableEq C]
    [Nonempty C] {P : Problem V C r} {w : ScheduleOrder V C} (hP : P.IsWellFormed)
    (hw : IsFeasibleOrder P w) :
    ∃ ω : List (ExtendedAction V C), IsExtendedActionSeq P ω ∧ ω.length ≤ 2 * Fintype.card V ∧
      skipExtendedGenMap P ω = sgsSchedule P w := by
  obtain ⟨order, htrace, hmono, _⟩ := exists_monotone_sgsTrace hP hw
  obtain ⟨ω, hlen, htasks, hsteps⟩ := (sgsSim_exists hP hw htrace hmono (2 * Fintype.card V) 0
    (initPartialSchedule (Classical.arbitrary C))
    (sgsSimInv_init hP hw order (Classical.arbitrary C)) (alg2Potential_le_two_card P _)).2
  have hseq : IsExtendedActionSeq P ω := by
    rw [isExtendedActionSeq_iff_isActionSeq_taskActions, htasks, List.drop_zero, isActionSeq_iff,
      List.length_map, List.map_map]
    refine ⟨htrace.length_eq, fun a ha ↦ ?_, by simpa [Function.comp_def] using htrace.nodup⟩
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha; exact hw.isScheduleOrder.compatible v
  exact ⟨ω, hseq, hlen, hsteps (2 * Fintype.card V + ω.length) (Nat.le_add_right _ _)⟩
/-- The skip-extended generation map $S_d$ satisfies `IsOrderCompatibleOCO`. -/
theorem skipExtendedGenMap_isOrderCompatibleOCO [Fintype V] [DecidableEq V] [DecidableEq C]
    [Nonempty C] {P : Problem V C r} (hP : P.IsWellFormed) :
    IsOrderCompatibleOCO P (IsExtendedActionSeq P) (skipExtendedGenMap P) := by
  intro w hw; obtain ⟨ω, hω, _, heq⟩ := skipExtendedGenMap_sgsSchedule_mem hP hw
  exact ⟨ω, hω, heq ▸ isOrderCompatible_sgsSchedule hw,
    fun x hx hcomp ↦ by rw [heq]; exact (sgsSchedule_dominates_compatible hP hw hx hcomp).2⟩
/-- Zero optimality gap of the skip-extended generation map $S_d$ (`optimalityGap = 0`). -/
theorem optimalityGap_skipExtendedGenMap_eq_zero [Fintype V] [DecidableEq V] [DecidableEq C]
    [Nonempty C] {P : Problem V C r} (hP : P.IsWellFormed) :
    optimalityGap P (IsExtendedActionSeq P) (skipExtendedGenMap P) = 0 :=
  optimalityGap_eq_zero_of_isOrderCompatibleOCO hP
    (by rintro _ ⟨ω, hω, rfl⟩; exact isFeasibleSchedule_skipExtendedGenMap hP hω)
    (skipExtendedGenMap_isOrderCompatibleOCO hP)
end SkipExtendedGenMap
end Papers.arxiv_2603_23249
