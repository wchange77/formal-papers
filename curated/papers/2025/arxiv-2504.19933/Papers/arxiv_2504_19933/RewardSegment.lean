module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Lo Bianco, Willem van Jaarsveld,
   Jeroen Middelhuis, Luca Begnardi, Remco Dijkman, "Automated decision-making for dynamic task
   assignment at scale", arXiv:2504.19933 (v1), https://arxiv.org/abs/2504.19933. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_19933.Problem

/-!
# Inter-Decision Transition Segments, Decision-Step Reward, and Area Integral

Formalizes Definition 4.3 (Eq. (3)) and the area-under-the-curve step-function
characterization (Figure 7) of Section 4.4 of `arXiv:2504.19933v1` under
standard Lean axioms on canonical `Mathlib` carriers (`Multiset`, `Fin`, and `intervalIntegral`):

- **Transition segments**: chronological inter-decision sample `TransitionSegment` recording
  monotonically ordered timestamps `τ_0 ≤ ⋯ ≤ τ_n` and DTAP states `s_{τ_0}, …, s_{τ_n}`, with
  multisets `T_t`, `C_t`, singleton and `snoc` constructors, and `|T_t \ {τ_n}| = n`.
- **Decision-step reward**: `TransitionSegment.decisionReward` computing
  `r_t = - ∑_{i=0}^{n-1} c_i (τ_{i+1} - τ_i)` (`≤ 0`).
- **Step-function integral**: right-continuous piecewise-constant case-count step function
  `TransitionSegment.stepCaseCount` and `intervalIntegral` equivalence
  `TransitionSegment.decisionReward_eq_neg_intervalIntegral_stepCaseCount`.

## Main declarations

- `Papers.arxiv_2504_19933.TransitionSegment`,
  `Papers.arxiv_2504_19933.TransitionSegment.caseCount`,
  `Papers.arxiv_2504_19933.TransitionSegment.timeMultiset`,
  `Papers.arxiv_2504_19933.TransitionSegment.caseCountMultiset`,
  `Papers.arxiv_2504_19933.TransitionSegment.card_erase_endTime_timeMultiset`.
- `Papers.arxiv_2504_19933.TransitionSegment.decisionReward`,
  `Papers.arxiv_2504_19933.TransitionSegment.decisionReward_nonpos`,
  `Papers.arxiv_2504_19933.TransitionSegment.singleton`,
  `Papers.arxiv_2504_19933.TransitionSegment.snoc`.
- `Papers.arxiv_2504_19933.TransitionSegment.stepCaseCount`,
  `Papers.arxiv_2504_19933.intervalIntegral_eq_sum_mul_sub_of_eq_on_Ioo`,
  `Papers.arxiv_2504_19933.TransitionSegment.decisionReward_eq_neg_intervalIntegral_stepCaseCount`
  (step-function area equivalence).

## Source correspondence

Corresponds to `04_method.tex` (`arXiv:2504.19933v1`,
L141–166, Eq. (3), Figure 7).

## Formalization notes

In Definition 4.3 (Eq. (3)), `0 ≤ i < n` indexes the `n = |T_t \ {τ_n}|`
subintervals; see `README.md#formalization-notes` for Theorem 1's post-`t_max` boundary.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_19933

open MeasureTheory
open scoped BigOperators

universe u v

/-! ### 1. Transition Segments, Decision-Step Reward, and Step-Function Area -/

/-- Chronological sample of `numIntervals + 1` DTAP transition timestamps `τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_n`
and problem states `s_{τ_0}, …, s_{τ_n}` between consecutive decision steps (or from `τ = 0` for
decision `t = 0`) in Eq. (3). -/
structure TransitionSegment (M : Type u) (L : Type v) where
  /-- Number `n` of elementary inter-transition subintervals (`n + 1` sample timestamps). -/
  numIntervals : ℕ
  /-- Monotonically ordered transition timestamps `τ_0, …, τ_n`. -/
  time : Fin (numIntervals + 1) → ℝ
  /-- Monotonicity `τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_n` of the recorded transition timestamps. -/
  mono_time : Monotone time
  /-- DTAP problem states `s_{τ_0}, …, s_{τ_n}` at the recorded transition timestamps. -/
  state : Fin (numIntervals + 1) → DTAPState M L

section TransitionSegmentAPI
variable {M : Type u} {L : Type v}

/-- Active-plus-busy case count `c_i = |C^a_{τ_i}| + |C^b_{τ_i}|` at index `i` (Eq. (3)). -/
def TransitionSegment.caseCount (seg : TransitionSegment M L)
    (i : Fin (seg.numIntervals + 1)) : ℕ :=
  (seg.state i).systemCaseCount

lemma TransitionSegment.caseCount_def (seg : TransitionSegment M L)
    (i : Fin (seg.numIntervals + 1)) :
    seg.caseCount i = (seg.state i).systemCaseCount := by rfl

@[simp, grind =]
lemma TransitionSegment.caseCount_apply (seg : TransitionSegment M L)
    (i : Fin (seg.numIntervals + 1)) :
    seg.caseCount i = Multiset.card (seg.state i).activeCases +
      Multiset.card (seg.state i).busyCases := by
  rw [TransitionSegment.caseCount_def seg i, DTAPState.systemCaseCount_apply (seg.state i)]

/-- Initial timestamp `τ_0` of a transition segment. -/
def TransitionSegment.startTime (seg : TransitionSegment M L) : ℝ := seg.time 0

lemma TransitionSegment.startTime_def (seg : TransitionSegment M L) :
    seg.startTime = seg.time 0 := by rfl

/-- Terminal timestamp `τ_n` of a transition segment. -/
def TransitionSegment.endTime (seg : TransitionSegment M L) : ℝ :=
  seg.time (Fin.last seg.numIntervals)

lemma TransitionSegment.endTime_def (seg : TransitionSegment M L) :
    seg.endTime = seg.time (Fin.last seg.numIntervals) := by rfl

/-- Terminal DTAP state `s_{τ_n}` of a transition segment. -/
def TransitionSegment.endState (seg : TransitionSegment M L) : DTAPState M L :=
  seg.state (Fin.last seg.numIntervals)

lemma TransitionSegment.endState_def (seg : TransitionSegment M L) :
    seg.endState = seg.state (Fin.last seg.numIntervals) := by rfl

/-- Every transition segment satisfies `startTime ≤ endTime`. -/
theorem TransitionSegment.startTime_le_endTime (seg : TransitionSegment M L) :
    seg.startTime ≤ seg.endTime :=
  seg.mono_time (Fin.zero_le _)

/-- Multiset `T_t = {τ_0, …, τ_n}` of transition timestamps recorded by `seg` (Eq. (3)). -/
def TransitionSegment.timeMultiset (seg : TransitionSegment M L) : Multiset ℝ :=
  Finset.univ.val.map seg.time

/-- Multiset `C_t = {|C^a_{τ_0}| + |C^b_{τ_0}|, …, |C^a_{τ_n}| + |C^b_{τ_n}|}` of active-plus-busy
case counts recorded by `seg` (Eq. (3)). -/
def TransitionSegment.caseCountMultiset (seg : TransitionSegment M L) : Multiset ℕ :=
  Finset.univ.val.map seg.caseCount

/-- Removing one copy of `τ_n = seg.endTime` from the multiset `T_t` of `n + 1` transition
timestamps yields exact cardinality `|T_t \ {τ_n}| = n = seg.numIntervals` (Eq. (3)). -/
theorem TransitionSegment.card_erase_endTime_timeMultiset (seg : TransitionSegment M L) :
    Multiset.card (seg.timeMultiset.erase seg.endTime) = seg.numIntervals := by
  have hmem : seg.endTime ∈ seg.timeMultiset :=
    Multiset.mem_map.mpr ⟨Fin.last seg.numIntervals, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  have hcard : Multiset.card (seg.timeMultiset.erase seg.endTime) + 1 =
      Multiset.card seg.timeMultiset := by
    rw [← Multiset.card_cons, Multiset.cons_erase hmem]
  have htot : Multiset.card seg.timeMultiset = seg.numIntervals + 1 := by
    simp [TransitionSegment.timeMultiset]
  omega

/-- Decision-step reward `r_t = - ∑_{i=0}^{n-1} c_i (τ_{i+1} - τ_i)` accumulating the negative
case-hours elapsed across all subintervals of a transition segment (Eq. (3)). -/
def TransitionSegment.decisionReward (seg : TransitionSegment M L) : ℝ :=
  - ∑ i : Fin seg.numIntervals,
      (seg.caseCount i.castSucc : ℝ) * (seg.time i.succ - seg.time i.castSucc)

lemma TransitionSegment.decisionReward_def (seg : TransitionSegment M L) :
    seg.decisionReward =
      - ∑ i : Fin seg.numIntervals,
          (seg.caseCount i.castSucc : ℝ) * (seg.time i.succ - seg.time i.castSucc) := by rfl

/-- Every decision-step reward `r_t` is nonpositive (`r_t ≤ 0`). -/
theorem TransitionSegment.decisionReward_nonpos (seg : TransitionSegment M L) :
    seg.decisionReward ≤ 0 := by
  rw [TransitionSegment.decisionReward_def, Left.neg_nonpos_iff]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
  exact sub_nonneg.mpr (seg.mono_time i.castSucc_le_succ)

/-- Degenerate zero-interval transition segment anchored at timestamp `τ` and state `s`. -/
def TransitionSegment.singleton (τ : ℝ) (s : DTAPState M L) : TransitionSegment M L where
  numIntervals := 0
  time := fun _ ↦ τ
  mono_time := monotone_const
  state := fun _ ↦ s

@[simp, grind =]
lemma TransitionSegment.numIntervals_singleton (τ : ℝ) (s : DTAPState M L) :
    (TransitionSegment.singleton τ s).numIntervals = 0 := by rfl

@[simp, grind =]
lemma TransitionSegment.startTime_singleton (τ : ℝ) (s : DTAPState M L) :
    (TransitionSegment.singleton τ s).startTime = τ := by rfl

@[simp, grind =]
lemma TransitionSegment.endTime_singleton (τ : ℝ) (s : DTAPState M L) :
    (TransitionSegment.singleton τ s).endTime = τ := by rfl

@[simp, grind =]
lemma TransitionSegment.endState_singleton (τ : ℝ) (s : DTAPState M L) :
    (TransitionSegment.singleton τ s).endState = s := by rfl

@[simp, grind =]
lemma TransitionSegment.decisionReward_singleton (τ : ℝ) (s : DTAPState M L) :
    (TransitionSegment.singleton τ s).decisionReward = 0 := by
  change - ∑ i : Fin 0, ((s.systemCaseCount : ℝ) * _) = 0
  simp

/-- Append a chronological transition sample `(τ', s')` with `seg.endTime ≤ τ'` to `seg`. -/
def TransitionSegment.snoc (seg : TransitionSegment M L) (τ' : ℝ) (s' : DTAPState M L)
    (hτ : seg.endTime ≤ τ') : TransitionSegment M L where
  numIntervals := seg.numIntervals + 1
  time := Fin.snoc seg.time τ'
  mono_time := by
    intro i j hij
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j hij
    · refine Fin.lastCases (fun _ ↦ by simp) (fun i' _ ↦ ?_) i
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact (seg.mono_time (Fin.le_last i')).trans hτ
    · refine Fin.lastCases (fun hbad ↦ absurd hbad (not_le_of_gt (Fin.castSucc_lt_last j')))
        (fun i' hij' ↦ ?_) i
      simp only [Fin.snoc_castSucc]
      exact seg.mono_time (Fin.castSucc_le_castSucc_iff.mp hij')
  state := Fin.snoc seg.state s'

@[simp, grind =]
lemma TransitionSegment.startTime_snoc (seg : TransitionSegment M L) (τ' : ℝ) (s' : DTAPState M L)
    (hτ : seg.endTime ≤ τ') : (seg.snoc τ' s' hτ).startTime = seg.startTime := by
  cases s'
  simp only [TransitionSegment.startTime, TransitionSegment.snoc]
  exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) τ' seg.time 0

@[simp, grind =]
lemma TransitionSegment.endTime_snoc (seg : TransitionSegment M L) (τ' : ℝ) (s' : DTAPState M L)
    (hτ : seg.endTime ≤ τ') : (seg.snoc τ' s' hτ).endTime = τ' := by
  cases seg; cases s'
  simp [TransitionSegment.endTime, TransitionSegment.snoc]

@[simp, grind =]
lemma TransitionSegment.endState_snoc (seg : TransitionSegment M L) (τ' : ℝ) (s' : DTAPState M L)
    (hτ : seg.endTime ≤ τ') : (seg.snoc τ' s' hτ).endState = s' := by
  cases seg; cases s'
  simp [TransitionSegment.endState, TransitionSegment.snoc]

@[simp, grind =]
lemma TransitionSegment.decisionReward_snoc (seg : TransitionSegment M L) (τ' : ℝ)
    (s' : DTAPState M L) (hτ : seg.endTime ≤ τ') :
    (seg.snoc τ' s' hτ).decisionReward =
      seg.decisionReward - (seg.endState.systemCaseCount : ℝ) * (τ' - seg.endTime) := by
  have hst : s'.activeCases = s'.activeCases := rfl
  change - ∑ i : Fin (seg.numIntervals + 1),
      ((DTAPState.systemCaseCount
          (Fin.snoc (α := fun _ ↦ DTAPState M L) seg.state s' i.castSucc) : ℝ) *
        (Fin.snoc (α := fun _ ↦ ℝ) seg.time τ' i.succ -
          Fin.snoc (α := fun _ ↦ ℝ) seg.time τ' i.castSucc)) =
    seg.decisionReward - (seg.endState.systemCaseCount : ℝ) * (τ' - seg.endTime)
  rw [Fin.sum_univ_castSucc, TransitionSegment.decisionReward_def]
  have hinit :
      ∑ i : Fin seg.numIntervals,
        (DTAPState.systemCaseCount
            (Fin.snoc (α := fun _ ↦ DTAPState M L) seg.state s' i.castSucc.castSucc) : ℝ) *
          (Fin.snoc (α := fun _ ↦ ℝ) seg.time τ' i.castSucc.succ -
            Fin.snoc (α := fun _ ↦ ℝ) seg.time τ' i.castSucc.castSucc) =
      ∑ i : Fin seg.numIntervals,
        (seg.caseCount i.castSucc : ℝ) * (seg.time i.succ - seg.time i.castSucc) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rfl
  rw [hinit, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc]
  simp only [TransitionSegment.endState, TransitionSegment.endTime]
  ring

/-- Right-continuous piecewise-constant case-count step function `N(x)` taking value `c_i` on each
nonempty half-open transition subinterval `[τ_i, τ_{i+1})` (Figure 7). -/
def TransitionSegment.stepCaseCount (seg : TransitionSegment M L) (x : ℝ) : ℝ :=
  ∑ i : Fin seg.numIntervals,
    (Set.Ico (seg.time i.castSucc) (seg.time i.succ)).indicator
      (fun _ ↦ (seg.caseCount i.castSucc : ℝ)) x

lemma TransitionSegment.stepCaseCount_def (seg : TransitionSegment M L) (x : ℝ) :
    seg.stepCaseCount x =
      ∑ i : Fin seg.numIntervals,
        (Set.Ico (seg.time i.castSucc) (seg.time i.succ)).indicator
          (fun _ ↦ (seg.caseCount i.castSucc : ℝ)) x := by rfl

/-- On every subinterval `[τ_i, τ_{i+1})`, `TransitionSegment.stepCaseCount` equals `c_i`. -/
theorem TransitionSegment.stepCaseCount_of_mem_Ico (seg : TransitionSegment M L)
    {i : Fin seg.numIntervals} {x : ℝ}
    (hx : x ∈ Set.Ico (seg.time i.castSucc) (seg.time i.succ)) :
    seg.stepCaseCount x = (seg.caseCount i.castSucc : ℝ) := by
  rw [TransitionSegment.stepCaseCount_def, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j _ hji
    refine Set.indicator_of_notMem (fun hxj ↦ ?_) _
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · exact not_lt_of_ge
        ((seg.mono_time (Fin.succ_le_castSucc_iff.mpr hlt)).trans hx.1) hxj.2
    · exact not_lt_of_ge
        ((seg.mono_time (Fin.succ_le_castSucc_iff.mpr hgt)).trans hxj.1) hx.2
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- On every open subinterval `(τ_i, τ_{i+1})`, `TransitionSegment.stepCaseCount` equals `c_i`. -/
theorem TransitionSegment.stepCaseCount_of_mem_Ioo (seg : TransitionSegment M L)
    {i : Fin seg.numIntervals} {x : ℝ}
    (hx : x ∈ Set.Ioo (seg.time i.castSucc) (seg.time i.succ)) :
    seg.stepCaseCount x = (seg.caseCount i.castSucc : ℝ) :=
  seg.stepCaseCount_of_mem_Ico ⟨hx.1.le, hx.2⟩

/-- Each Riemann-step sum `∑_{i=0}^{n-1} c_i (τ_{i+1} - τ_i)` equals the sum of subinterval
integrals `∑_{i=0}^{n-1} ∫_{τ_i}^{τ_{i+1}} c_i`. -/
theorem sum_mul_sub_eq_sum_intervalIntegral {n : ℕ} (τ : Fin (n + 1) → ℝ) (c : Fin n → ℝ) :
    ∑ i : Fin n, c i * (τ i.succ - τ i.castSucc) =
      ∑ i : Fin n, ∫ _x in τ i.castSucc..τ i.succ, c i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma intervalIntegrable_and_integral_of_eq_on_Ioo {a b val : ℝ} {N : ℝ → ℝ} (hab : a ≤ b)
    (hN : ∀ x ∈ Set.Ioo a b, N x = val) :
    IntervalIntegrable N volume a b ∧ (∫ x in a..b, N x) = val * (b - a) := by
  rcases hab.eq_or_lt with rfl | _
  · exact ⟨IntervalIntegrable.refl, by simp⟩
  · have hae_uIoc : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → N x = val := by
      rw [Set.uIoc_of_le hab]
      filter_upwards [Ioo_ae_eq_Ioc] with x hx hx_mem
      exact hN x (hx.mpr hx_mem)
    have hint_const : IntervalIntegrable (fun _ : ℝ ↦ val) volume a b := intervalIntegrable_const
    have hint : IntervalIntegrable N volume a b := by
      rw [intervalIntegrable_iff] at hint_const ⊢
      refine hint_const.congr_fun_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
      filter_upwards [hae_uIoc] with x hx hx_mem
      exact (hx hx_mem).symm
    rw [intervalIntegral.integral_congr_ae hae_uIoc, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm]
    exact ⟨hint, rfl⟩

/-- Area-under-the-curve theorem for any function `N : ℝ → ℝ` constant on the open subintervals
`(τ_i, τ_{i+1})` of a monotonically ordered partition `τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_n`. -/
theorem intervalIntegral_eq_sum_mul_sub_of_eq_on_Ioo {n : ℕ} (τ : Fin (n + 1) → ℝ)
    (hmono : Monotone τ) (c : Fin n → ℝ) (N : ℝ → ℝ)
    (hN : ∀ i : Fin n, ∀ x ∈ Set.Ioo (τ i.castSucc) (τ i.succ), N x = c i) :
    IntervalIntegrable N volume (τ 0) (τ (Fin.last n)) ∧
      (∫ x in τ 0..τ (Fin.last n), N x) = ∑ i : Fin n, c i * (τ i.succ - τ i.castSucc) := by
  induction n with
  | zero => exact ⟨IntervalIntegrable.refl, by simp⟩
  | succ m ih =>
    have hmono' : Monotone (fun i : Fin (m + 1) ↦ τ i.castSucc) :=
      fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
    have hN' : ∀ i : Fin m,
        ∀ x ∈ Set.Ioo (τ i.castSucc.castSucc) (τ i.succ.castSucc), N x = c i.castSucc := by
      intro i x hx
      rw [← Fin.succ_castSucc] at hx
      exact hN i.castSucc x hx
    obtain ⟨hint_init, hval_init⟩ := ih (fun i ↦ τ i.castSucc) hmono' (fun i ↦ c i.castSucc) hN'
    obtain ⟨hint_last, hval_last⟩ :=
      intervalIntegrable_and_integral_of_eq_on_Ioo (hmono (Fin.last m).castSucc_le_succ)
        (hN (Fin.last m))
    have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := by rfl
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    rw [h0] at hint_init hval_init
    rw [hlast] at hint_last hval_last
    refine ⟨hint_init.trans hint_last, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_init hint_last, hval_init,
      hval_last, Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, hlast]

/-- Decision-step reward expressed as the negated sum of subinterval integrals of case counts. -/
theorem TransitionSegment.decisionReward_eq_neg_sum_intervalIntegral (seg : TransitionSegment M L) :
    seg.decisionReward =
      - ∑ i : Fin seg.numIntervals,
          ∫ _x in seg.time i.castSucc..seg.time i.succ, (seg.caseCount i.castSucc : ℝ) := by
  rw [TransitionSegment.decisionReward_def seg, sum_mul_sub_eq_sum_intervalIntegral]

/-- Area-under-the-curve characterization (`04_method.tex:142`, Figure 7): the
decision-step reward `r_t` equals the negated `intervalIntegral` of `seg.stepCaseCount` from
`seg.startTime` to `seg.endTime`. -/
theorem TransitionSegment.decisionReward_eq_neg_intervalIntegral_stepCaseCount
    (seg : TransitionSegment M L) :
    seg.decisionReward = - ∫ x in seg.startTime..seg.endTime, seg.stepCaseCount x := by
  have h := (intervalIntegral_eq_sum_mul_sub_of_eq_on_Ioo seg.time seg.mono_time
    (fun i ↦ (seg.caseCount i.castSucc : ℝ)) seg.stepCaseCount
    (fun i _ hx ↦ seg.stepCaseCount_of_mem_Ioo hx)).2
  rw [TransitionSegment.decisionReward_def, TransitionSegment.startTime_def,
    TransitionSegment.endTime_def, h]

end TransitionSegmentAPI

end Papers.arxiv_2504_19933
