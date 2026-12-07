module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Aspeel, Amaury Gouverneur, Raphaël M. Jungers, and Benoit Macq, "Optimal Intermittent
Particle Filter", arXiv:2204.06265 (v1), https://arxiv.org/abs/2204.06265, DOI
https://doi.org/10.1109/TSP.2022.3179877. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Core Definitions for Optimal Intermittent Filtering (`arXiv:2204.06265`)

This module formalizes the foundational objects of optimal intermittent filtering from
Aspeel, Gouverneur, Jungers, and Macq (`arXiv:2204.06265v1`), covering discrete-time nonlinear
state-space dynamics, admissible measurement schedules and bounded continuation lists, a
constructive measurable list argmin selector, causal observation $\sigma$-algebras, and the
intermittent filter estimate and conditional error variance.

## Main declarations

- **State-space dynamics**: `Papers.arxiv_2204_06265.StateSpaceEvolution`,
  `stateSeq`, `measSeq`, `targetSeq`, `measurable_stateSeq`, `measurable_measSeq`,
  `measurable_targetSeq`, `stronglyMeasurable_targetSeq`.
- **Admissible schedules and continuations**: `IsAdmissiblePrefix`, `IsAdmissibleSchedule`,
  `IsExtendablePrefix`, `prevTime`, `nextTimeMin`, `nextCandidates`, `continuationsList`,
  `mem_continuationsList_iff`, `continuationsList_length`, `continuationsList_length_nil`,
  `continuationsList_ne_nil`.
- **Constructive list argmin**: `listArgmin`, `listArgmin_mem`, `listArgmin_le`,
  `listArgmin_eq_of_lt`, `measurable_listArgmin`, `stronglyMeasurable_eval_listArgmin`.
- **Observation $\sigma$-algebras and causality**: `obsSigma`, `causalObsSigma`,
  `causalObsSigma_append_of_gt`, `causalObsSigma_eq_obsSigma_of_le`.
- **Intermittent filter estimate and error variance**: `filterEstimate`, `filterErrorVar`,
  `stronglyMeasurable_filterEstimate`, `stronglyMeasurable_filterErrorVar`,
  `memLp_filterEstimate`, `integrable_sq_sub_filterEstimate`, `integrable_filterErrorVar`,
  `filterErrorVar_nonneg_ae`, `filterEstimate_append_of_gt`, `filterErrorVar_append_of_gt`,
  `filterEstimate_nil`, `filterErrorVar_nil`, `integral_filterErrorVar`,
  `setIntegral_filterErrorVar`, `coinToss_filterErrorVar_observed_eq_zero`,
  `coinToss_filterErrorVar_unobserved_eq_one`, `coinToss_filterErrorVar_future_eq_one`.

## Source correspondence

- `main.tex` (`arXiv:2204.06265v1`), Section 2.1:
  - –: `StateSpaceEvolution`, `stateSeq`, `measSeq`,
    `targetSeq`, `measurable_stateSeq`, `measurable_measSeq`, `measurable_targetSeq`.
  - : `filterEstimate`, `causalObsSigma`.
  - : `filterErrorVar`, `integral_filterErrorVar`.
  - : `causalObsSigma_append_of_gt`, `filterEstimate_append_of_gt`,
    `filterErrorVar_append_of_gt`.
- Section 2.2: `IsAdmissiblePrefix`, `IsAdmissibleSchedule`,
  `IsExtendablePrefix`, `prevTime`, `nextTimeMin`, `nextCandidates`, `continuationsList`,
  `listArgmin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_06265

open Filter MeasureTheory

open scoped ENNReal Topology

/-! ### Discrete-time state-space dynamics -/

section StateSpace

/-- Discrete-time nonlinear state-space model maps: state transition $f_t$, observation map
$g_t$, and target quantity map $h_t$. -/
@[ext]
structure StateSpaceEvolution (X W V Y Z : Type*) where
  /-- State transition map $f_t : X \to W \to X$ at time $t$. -/
  transition : ℕ → X → W → X
  /-- Noisy measurement map $g_t : X \to V \to Y$ at time $t$. -/
  observation : ℕ → X → V → Y
  /-- Target quantity map $h_t : X \to Z$ at time $t$. -/
  targetMap : ℕ → X → Z

section Sequences

variable {X W V Y Z Ω : Type*}

/-- State trajectory $x(t, \omega)$ generated from `x0` and process noise `w`. -/
def stateSeq (evo : StateSpaceEvolution X W V Y Z) (x0 : Ω → X) (w : ℕ → Ω → W) : ℕ → Ω → X
  | 0 => x0
  | t + 1 => fun ω ↦ evo.transition t (stateSeq evo x0 w t ω) (w t ω)

/-- Definitional recursor form of `stateSeq`. -/
lemma stateSeq_def (evo : StateSpaceEvolution X W V Y Z) (x0 : Ω → X) (w : ℕ → Ω → W) :
    stateSeq evo x0 w = Nat.rec x0 fun t xt ω ↦ evo.transition t (xt ω) (w t ω) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => funext ω; simp [stateSeq, ih]

/-- Initial state $x(0) = x_0$. -/
@[simp, grind =] lemma stateSeq_zero (evo : StateSpaceEvolution X W V Y Z) (x0 : Ω → X)
    (w : ℕ → Ω → W) : stateSeq evo x0 w 0 = x0 := rfl

/-- One-step state transition $x(t + 1, \omega) = f_t(x(t, \omega), w(t, \omega))$. -/
@[simp, grind =] lemma stateSeq_succ (evo : StateSpaceEvolution X W V Y Z) (x0 : Ω → X)
    (w : ℕ → Ω → W) (t : ℕ) (ω : Ω) :
    stateSeq evo x0 w (t + 1) ω = evo.transition t (stateSeq evo x0 w t ω) (w t ω) := rfl

/-- Observation process $y(t, \omega) = g_t(x(t, \omega), v(t, \omega))$. -/
def measSeq (evo : StateSpaceEvolution X W V Y Z) (x0 : Ω → X) (w : ℕ → Ω → W)
    (v : ℕ → Ω → V) (t : ℕ) (ω : Ω) : Y :=
  evo.observation t (stateSeq evo x0 w t ω) (v t ω)

/-- Definitional unfolding of `measSeq`. -/
lemma measSeq_def (evo : StateSpaceEvolution X W V Y Z) (x0 : Ω → X) (w : ℕ → Ω → W)
    (v : ℕ → Ω → V) :
    measSeq evo x0 w v = fun t ω ↦ evo.observation t (stateSeq evo x0 w t ω) (v t ω) := rfl

/-- Pointwise evaluation of `measSeq`. -/
@[simp, grind =] lemma measSeq_apply (evo : StateSpaceEvolution X W V Y Z) (x0 : Ω → X)
    (w : ℕ → Ω → W) (v : ℕ → Ω → V) (t : ℕ) (ω : Ω) :
    measSeq evo x0 w v t ω = evo.observation t (stateSeq evo x0 w t ω) (v t ω) := rfl

/-- Target process $z(t, \omega) = h_t(x(t, \omega))$. -/
def targetSeq (evo : StateSpaceEvolution X W V Y Z) (x0 : Ω → X) (w : ℕ → Ω → W)
    (t : ℕ) (ω : Ω) : Z :=
  evo.targetMap t (stateSeq evo x0 w t ω)

/-- Definitional unfolding of `targetSeq`. -/
lemma targetSeq_def (evo : StateSpaceEvolution X W V Y Z) (x0 : Ω → X) (w : ℕ → Ω → W) :
    targetSeq evo x0 w = fun t ω ↦ evo.targetMap t (stateSeq evo x0 w t ω) := rfl

/-- Pointwise evaluation of `targetSeq`. -/
@[simp, grind =] lemma targetSeq_apply (evo : StateSpaceEvolution X W V Y Z) (x0 : Ω → X)
    (w : ℕ → Ω → W) (t : ℕ) (ω : Ω) :
    targetSeq evo x0 w t ω = evo.targetMap t (stateSeq evo x0 w t ω) := rfl

end Sequences

section Measurability

variable {X W V Y Z Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace W]

/-- Measurability of `stateSeq` at every time step $t$. -/
theorem measurable_stateSeq (evo : StateSpaceEvolution X W V Y Z) {x0 : Ω → X}
    {w : ℕ → Ω → W} (hx0 : Measurable x0) (hw : ∀ k, Measurable (w k))
    (hf : ∀ k, Measurable fun p : X × W ↦ evo.transition k p.1 p.2) (t : ℕ) :
    Measurable (stateSeq evo x0 w t) := by
  induction t with
  | zero => exact hx0
  | succ t ih => exact (hf t).comp (ih.prodMk (hw t))

/-- Measurability of `measSeq` at every time step $t$. -/
theorem measurable_measSeq [MeasurableSpace V] [MeasurableSpace Y]
    (evo : StateSpaceEvolution X W V Y Z) {x0 : Ω → X} {w : ℕ → Ω → W} {v : ℕ → Ω → V}
    (hx0 : Measurable x0) (hw : ∀ k, Measurable (w k))
    (hf : ∀ k, Measurable fun p : X × W ↦ evo.transition k p.1 p.2)
    (hv : ∀ k, Measurable (v k))
    (hg : ∀ k, Measurable fun p : X × V ↦ evo.observation k p.1 p.2) (t : ℕ) :
    Measurable (measSeq evo x0 w v t) :=
  (hg t).comp ((measurable_stateSeq evo hx0 hw hf t).prodMk (hv t))

/-- Measurability of `targetSeq` at every time step $t$. -/
theorem measurable_targetSeq [MeasurableSpace Z]
    (evo : StateSpaceEvolution X W V Y Z) {x0 : Ω → X} {w : ℕ → Ω → W}
    (hx0 : Measurable x0) (hw : ∀ k, Measurable (w k))
    (hf : ∀ k, Measurable fun p : X × W ↦ evo.transition k p.1 p.2)
    (hh : ∀ k, Measurable (evo.targetMap k)) (t : ℕ) :
    Measurable (targetSeq evo x0 w t) :=
  (hh t).comp (measurable_stateSeq evo hx0 hw hf t)

/-- Strong measurability of `targetSeq` into a second-countable pseudometrizable Borel space. -/
theorem stronglyMeasurable_targetSeq [TopologicalSpace Z]
    [TopologicalSpace.PseudoMetrizableSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
    [BorelSpace Z] (evo : StateSpaceEvolution X W V Y Z) {x0 : Ω → X} {w : ℕ → Ω → W}
    (hx0 : Measurable x0) (hw : ∀ k, Measurable (w k))
    (hf : ∀ k, Measurable fun p : X × W ↦ evo.transition k p.1 p.2)
    (hh : ∀ k, Measurable (evo.targetMap k)) (t : ℕ) :
    StronglyMeasurable (targetSeq evo x0 w t) :=
  (measurable_targetSeq evo hx0 hw hf hh t).stronglyMeasurable

end Measurability

end StateSpace

/-! ### Admissible measurement schedules and continuations -/

section Schedules

/-- Admissible prefix of at most $N$ strictly increasing measurement times in $\{0, \dots, T\}$. -/
def IsAdmissiblePrefix (T N : ℕ) (ts : List ℕ) : Prop :=
  ts.length ≤ N ∧ ts.Pairwise (· < ·) ∧ ∀ t ∈ ts, t ≤ T

/-- Characterization of `IsAdmissiblePrefix`. -/
@[simp, grind =] lemma isAdmissiblePrefix_iff (T N : ℕ) (ts : List ℕ) :
    IsAdmissiblePrefix T N ts ↔ ts.length ≤ N ∧ ts.Pairwise (· < ·) ∧ ∀ t ∈ ts, t ≤ T := Iff.rfl

/-- The empty list is always an admissible prefix. -/
lemma isAdmissiblePrefix_nil (T N : ℕ) : IsAdmissiblePrefix T N [] := by
  simp [IsAdmissiblePrefix]

/-- Admissible measurement schedule of $N$ strictly increasing times in $\{0, \dots, T\}$. -/
def IsAdmissibleSchedule (T N : ℕ) (ts : List ℕ) : Prop :=
  ts.length = N ∧ ts.Pairwise (· < ·) ∧ ∀ t ∈ ts, t ≤ T

/-- Characterization of `IsAdmissibleSchedule`. -/
@[simp, grind =] lemma isAdmissibleSchedule_iff (T N : ℕ) (ts : List ℕ) :
    IsAdmissibleSchedule T N ts ↔ ts.length = N ∧ ts.Pairwise (· < ·) ∧ ∀ t ∈ ts, t ≤ T := Iff.rfl

/-- Every admissible schedule is an admissible prefix. -/
lemma IsAdmissibleSchedule.isAdmissiblePrefix {T N : ℕ} {ts : List ℕ}
    (h : IsAdmissibleSchedule T N ts) : IsAdmissiblePrefix T N ts := ⟨h.1.le, h.2.1, h.2.2⟩

/-- Previous measurement time $t_j$ for prefix `ts`, with convention $t_0 := 0$ when `ts = []`. -/
def prevTime (ts : List ℕ) : ℕ := ts.getLastD 0

/-- Definitional unfolding of `prevTime`. -/
lemma prevTime_def (ts : List ℕ) : prevTime ts = ts.getLastD 0 := rfl

/-- At the empty prefix, `prevTime [] = 0`. -/
@[simp, grind =] lemma prevTime_nil : prevTime [] = 0 := rfl

/-- Appending `s` updates `prevTime` to `s`. -/
@[simp, grind =] lemma prevTime_append_singleton (ts : List ℕ) (s : ℕ) :
    prevTime (ts ++ [s]) = s := by simp [prevTime]

/-- For a nonempty prefix, `prevTime ts` belongs to `ts`. -/
lemma prevTime_mem : ∀ {ts : List ℕ}, ts ≠ [] → prevTime ts ∈ ts
  | [], h => absurd rfl h
  | [a], _ => by simp [prevTime]
  | a :: b :: t, _ => List.mem_cons_of_mem a (prevTime_mem (List.cons_ne_nil b t))

/-- Minimum valid next time after prefix `ts`: $0$ when `ts = []`, and $t_j + 1$ otherwise. -/
def nextTimeMin (ts : List ℕ) : ℕ := if ts = [] then 0 else ts.getLastD 0 + 1

/-- Definitional unfolding of `nextTimeMin`. -/
lemma nextTimeMin_def (ts : List ℕ) :
    nextTimeMin ts = if ts = [] then 0 else ts.getLastD 0 + 1 := rfl

/-- For the empty prefix, `nextTimeMin [] = 0`. -/
@[simp, grind =] lemma nextTimeMin_nil : nextTimeMin [] = 0 := rfl

/-- After appending `s`, the minimum next measurement time is `s + 1`. -/
@[simp, grind =] lemma nextTimeMin_append_singleton (ts : List ℕ) (s : ℕ) :
    nextTimeMin (ts ++ [s]) = s + 1 := by simp [nextTimeMin]

/-- For strictly increasing `ts`, `nextTimeMin ts ≤ s` iff `s` exceeds all entries of `ts`. -/
lemma nextTimeMin_le_iff {ts : List ℕ} (hpw : ts.Pairwise (· < ·)) (s : ℕ) :
    nextTimeMin ts ≤ s ↔ ∀ t ∈ ts, t < s := by
  by_cases hne : ts = []
  · simp [hne]
  · let p := ts.dropLast; let b := ts.getLast hne
    have hpb : p ++ [b] = ts := List.dropLast_append_getLast hne
    have hpwa := List.pairwise_append.mp (hpb.symm ▸ hpw)
    rw [show nextTimeMin ts = b + 1 by rw [← hpb, nextTimeMin_append_singleton]]
    constructor
    · intro hbs t ht
      rw [← hpb, List.mem_append, List.mem_singleton] at ht
      rcases ht with htp | rfl
      · exact (hpwa.2.2 t htp b (by simp)).trans (Nat.lt_of_succ_le hbs)
      · exact Nat.lt_of_succ_le hbs
    · intro hlt; exact Nat.succ_le_of_lt (hlt b (by rw [← hpb]; simp))

/-- If `ts` is nonempty and `nextTimeMin ts ≤ s`, then `prevTime ts < s`. -/
lemma prevTime_lt_of_nextTimeMin_le {ts : List ℕ} (hne : ts ≠ []) {s : ℕ}
    (hs : nextTimeMin ts ≤ s) : prevTime ts < s := by
  rw [nextTimeMin] at hs; simp only [hne, ite_false] at hs
  simpa [prevTime] using Nat.lt_of_succ_le hs

/-- If `nextTimeMin ts ≤ s`, then `prevTime ts ≤ s`. -/
lemma prevTime_le_of_nextTimeMin_le {ts : List ℕ} {s : ℕ} (hs : nextTimeMin ts ≤ s) :
    prevTime ts ≤ s := by
  by_cases hne : ts = []
  · simp [hne]
  · exact (prevTime_lt_of_nextTimeMin_le hne hs).le

/-- An admissible prefix `ts` extendable to an admissible schedule of length `N` within `T`. -/
def IsExtendablePrefix (T N : ℕ) (ts : List ℕ) : Prop :=
  IsAdmissiblePrefix T N ts ∧ (ts.length < N → nextTimeMin ts + (N - 1 - ts.length) ≤ T)

/-- Characterization of `IsExtendablePrefix`. -/
@[simp, grind =] lemma isExtendablePrefix_iff (T N : ℕ) (ts : List ℕ) :
    IsExtendablePrefix T N ts ↔
      IsAdmissiblePrefix T N ts ∧ (ts.length < N → nextTimeMin ts + (N - 1 - ts.length) ≤ T) :=
  Iff.rfl

/-- Every extendable prefix is an admissible prefix. -/
lemma IsExtendablePrefix.isAdmissiblePrefix {T N : ℕ} {ts : List ℕ}
    (h : IsExtendablePrefix T N ts) : IsAdmissiblePrefix T N ts := h.1

/-- The empty prefix is extendable whenever $N \le T + 1$. -/
lemma isExtendablePrefix_nil {T N : ℕ} (h : N ≤ T + 1) : IsExtendablePrefix T N [] := by
  refine ⟨isAdmissiblePrefix_nil T N, fun hlt ↦ ?_⟩
  simp only [nextTimeMin_nil, List.length_nil, Nat.sub_zero, zero_add]; omega

/-- Every admissible schedule is an extendable prefix. -/
lemma IsAdmissibleSchedule.isExtendablePrefix {T N : ℕ} {ts : List ℕ}
    (h : IsAdmissibleSchedule T N ts) : IsExtendablePrefix T N ts :=
  ⟨h.isAdmissiblePrefix, fun hlt ↦ absurd h.1 hlt.ne⟩

/-- Candidate list for $t_{j+1}$ given prefix `ts`, horizon `T`, and budget `N`. -/
def nextCandidates (T N : ℕ) (ts : List ℕ) : List ℕ :=
  if ts.length < N ∧ nextTimeMin ts + (N - 1 - ts.length) ≤ T then
    List.range' (nextTimeMin ts) (T + 1 - (nextTimeMin ts + (N - 1 - ts.length)))
  else []

/-- Definitional unfolding of `nextCandidates`. -/
lemma nextCandidates_def (T N : ℕ) (ts : List ℕ) :
    nextCandidates T N ts =
      if ts.length < N ∧ nextTimeMin ts + (N - 1 - ts.length) ≤ T then
        List.range' (nextTimeMin ts) (T + 1 - (nextTimeMin ts + (N - 1 - ts.length)))
      else [] := rfl

/-- Exact membership criterion for `nextCandidates T N ts`. -/
@[simp, grind =] lemma mem_nextCandidates_iff (T N : ℕ) (ts : List ℕ) (s : ℕ) :
    s ∈ nextCandidates T N ts ↔
      ts.length < N ∧ nextTimeMin ts ≤ s ∧ s + (N - 1 - ts.length) ≤ T := by
  rw [nextCandidates_def]
  split_ifs with h
  · rw [List.mem_range']; simp only [one_mul]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨h.1, by omega, by omega⟩,
      fun ⟨_, h2, h3⟩ ↦ ⟨s - nextTimeMin ts, by omega, by omega⟩⟩
  · exact ⟨fun hs ↦ by simp at hs, fun ⟨h1, h2, h3⟩ ↦ absurd ⟨h1, by omega⟩ h⟩

/-- The candidate list `nextCandidates T N ts` has no duplicates. -/
lemma nextCandidates_nodup (T N : ℕ) (ts : List ℕ) : (nextCandidates T N ts).Nodup := by
  rw [nextCandidates_def]; split_ifs; exacts [List.nodup_range', List.nodup_nil]

/-- The candidate list `nextCandidates T N ts` is strictly increasing. -/
lemma nextCandidates_pairwise_lt (T N : ℕ) (ts : List ℕ) :
    (nextCandidates T N ts).Pairwise (· < ·) := by
  rw [nextCandidates_def]; split_ifs
  · exact List.pairwise_lt_range' _ Nat.zero_lt_one
  · exact List.Pairwise.nil

/-- An extendable prefix with `ts.length < N` has a nonempty candidate list for the next step. -/
theorem nextCandidates_ne_nil {T N : ℕ} {ts : List ℕ} (h : IsExtendablePrefix T N ts)
    (hlt : ts.length < N) : nextCandidates T N ts ≠ [] := by
  have hle := h.2 hlt; rw [nextCandidates_def]
  split_ifs with hc
  · intro heq; have hlen := congrArg List.length heq
    rw [List.length_range', List.length_nil] at hlen; omega
  · exact absurd ⟨hlt, hle⟩ hc

/-- Appending any candidate `s ∈ nextCandidates T N ts` preserves `IsAdmissiblePrefix`. -/
theorem isAdmissiblePrefix_append_of_mem {T N : ℕ} {ts : List ℕ}
    (h : IsAdmissiblePrefix T N ts) {s : ℕ} (hs : s ∈ nextCandidates T N ts) :
    IsAdmissiblePrefix T N (ts ++ [s]) := by
  rw [mem_nextCandidates_iff] at hs
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨h.2.1, List.pairwise_singleton _ _, fun t ht u hu ↦ ?_⟩
    rw [List.mem_singleton.mp hu]
    exact (nextTimeMin_le_iff h.2.1 s).mp hs.2.1 t ht
  · intro t ht; rw [List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact h.2.2 t ht
    · omega

/-- Appending any candidate `s ∈ nextCandidates T N ts` preserves `IsExtendablePrefix`. -/
theorem isExtendablePrefix_append_of_mem {T N : ℕ} {ts : List ℕ}
    (h : IsExtendablePrefix T N ts) {s : ℕ} (hs : s ∈ nextCandidates T N ts) :
    IsExtendablePrefix T N (ts ++ [s]) := by
  refine ⟨isAdmissiblePrefix_append_of_mem h.isAdmissiblePrefix hs, fun hlt ↦ ?_⟩
  rw [mem_nextCandidates_iff] at hs
  simp only [nextTimeMin_append_singleton, List.length_append, List.length_singleton] at hlt ⊢
  omega

/-- Recursive enumeration of all continuations `ext` extending prefix `ts` to an admissible
schedule `ts ++ ext` of length `N` within `{0, ..., T}`. -/
def continuationsList (T N : ℕ) (ts : List ℕ) : List (List ℕ) :=
  if N ≤ ts.length then [[]]
  else (nextCandidates T N ts).flatMap fun s ↦ (continuationsList T N (ts ++ [s])).map (s :: ·)
termination_by N - ts.length
decreasing_by simp only [List.length_append, List.length_singleton]; omega

/-- Reduction of `continuationsList` when `N ≤ ts.length`. -/
lemma continuationsList_of_le {T N : ℕ} {ts : List ℕ} (h : N ≤ ts.length) :
    continuationsList T N ts = [[]] := by rw [continuationsList]; split_ifs; rfl

/-- Recursive expansion of `continuationsList` when `ts.length < N`. -/
lemma continuationsList_of_lt {T N : ℕ} {ts : List ℕ} (h : ts.length < N) :
    continuationsList T N ts =
      (nextCandidates T N ts).flatMap fun s ↦ (continuationsList T N (ts ++ [s])).map (s :: ·) := by
  rw [continuationsList]
  split_ifs with hc
  · omega
  · rfl

private lemma add_length_le_of_pairwise_lt {T : ℕ} :
    ∀ {a : ℕ} {l : List ℕ}, a ≤ T → l.Pairwise (· < ·) → (∀ x ∈ l, a < x ∧ x ≤ T) →
      a + l.length ≤ T
  | a, [], ha, _, _ => by simpa using ha
  | a, x :: xs, _, hpw, hx => by
    have ih := add_length_le_of_pairwise_lt (hx x (by simp)).2 (List.pairwise_cons.mp hpw).2
      fun y hy ↦ ⟨(List.pairwise_cons.mp hpw).1 y hy, (hx y (by simp [hy])).2⟩
    have hax : a < x := (hx x (by simp)).1
    simp only [List.length_cons]; omega

/-- Exact characterization of `continuationsList T N ts` on any admissible prefix `ts`. -/
theorem mem_continuationsList_iff {T N : ℕ} {ts : List ℕ} (hts : IsAdmissiblePrefix T N ts)
    (ext : List ℕ) :
    ext ∈ continuationsList T N ts ↔ IsAdmissibleSchedule T N (ts ++ ext) := by
  fun_induction continuationsList T N ts generalizing ext with
  | case1 ts hle =>
    rw [List.mem_singleton]; have hlen : ts.length = N := le_antisymm hts.1 hle
    constructor
    · rintro rfl; simpa [IsAdmissibleSchedule, hlen] using ⟨hts.2.1, hts.2.2⟩
    · intro hadm; have hext : (ts ++ ext).length = N := hadm.1
      rw [List.length_append, hlen] at hext; exact List.eq_nil_of_length_eq_zero (by omega)
  | case2 ts hnot ih =>
    have hlt : ts.length < N := Nat.lt_of_not_ge hnot
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨s, hs, hmem⟩; rw [List.mem_map] at hmem; obtain ⟨ext', hext', rfl⟩ := hmem
      simpa [List.append_assoc] using (ih s (isAdmissiblePrefix_append_of_mem hts hs) ext').mp hext'
    · intro hadm
      have hext_ne : ext ≠ [] := by
        intro hnil; have hlen := hadm.1; rw [hnil, List.append_nil] at hlen; omega
      obtain ⟨s, ext', rfl⟩ := List.exists_cons_of_ne_nil hext_ne
      have hpw_split := List.pairwise_append.mp hadm.2.1
      have hs_min : nextTimeMin ts ≤ s :=
        (nextTimeMin_le_iff hts.2.1 s).mpr fun t ht ↦ hpw_split.2.2 t ht s (by simp)
      have hpw_s := hpw_split.2.1
      have hs_len : s + ext'.length ≤ T := add_length_le_of_pairwise_lt (hadm.2.2 s (by simp))
        (List.pairwise_cons.mp hpw_s).2
        fun x hx ↦ ⟨(List.pairwise_cons.mp hpw_s).1 x hx, hadm.2.2 x (by simp [hx])⟩
      have hext'_len : ext'.length = N - 1 - ts.length := by
        have hlen := hadm.1; rw [List.length_append, List.length_cons] at hlen; omega
      have hs_cand : s ∈ nextCandidates T N ts :=
        (mem_nextCandidates_iff T N ts s).mpr ⟨hlt, hs_min, by omega⟩
      have hsch' : IsAdmissibleSchedule T N ((ts ++ [s]) ++ ext') := by
        simpa [List.append_assoc] using hadm
      refine ⟨s, hs_cand, List.mem_map.mpr
        ⟨ext', (ih s (isAdmissiblePrefix_append_of_mem hts hs_cand) ext').mpr hsch', rfl⟩⟩

/-- From the empty prefix, `continuationsList T N []` enumerates all admissible schedules. -/
theorem mem_continuationsList_nil_iff (T N : ℕ) (ts : List ℕ) :
    ts ∈ continuationsList T N [] ↔ IsAdmissibleSchedule T N ts := by
  simpa using mem_continuationsList_iff (isAdmissiblePrefix_nil T N) ts

private lemma sum_map_choose_range' :
    ∀ (len a k T : ℕ), a + len + k ≤ T + 1 →
      ((List.range' a len).map fun s ↦ Nat.choose (T - s) k).sum =
        Nat.choose (T + 1 - a) (k + 1) - Nat.choose (T + 1 - (a + len)) (k + 1)
  | 0, a, k, T, _ => by simp
  | len + 1, a, k, T, h => by
    rw [List.range'_succ, List.map_cons, List.sum_cons,
      sum_map_choose_range' len (a + 1) k T (by omega)]
    have hle1 : Nat.choose (T + 1 - (a + 1 + len)) (k + 1) ≤ Nat.choose (T - a) (k + 1) :=
      Nat.choose_le_choose (k + 1) (by omega)
    rw [show T + 1 - (a + 1) = T - a by omega, show T + 1 - a = (T - a) + 1 by omega,
      Nat.choose_succ_succ' (T - a) k, show a + (len + 1) = a + 1 + len by omega]
    omega

/-- Number of continuations from `ts`: $\binom{T + 1 - \mathrm{nextTimeMin}(ts)}{N - |ts|}$. -/
theorem continuationsList_length (T N : ℕ) (ts : List ℕ) :
    (continuationsList T N ts).length = Nat.choose (T + 1 - nextTimeMin ts) (N - ts.length) := by
  fun_induction continuationsList T N ts with
  | case1 ts hle => rw [Nat.sub_eq_zero_of_le hle, Nat.choose_zero_right]; rfl
  | case2 ts hnot ih =>
    have hlt : ts.length < N := Nat.lt_of_not_ge hnot
    rw [List.length_flatMap]
    by_cases hcand : nextTimeMin ts + (N - 1 - ts.length) ≤ T
    · have hcand_eq : nextCandidates T N ts =
          List.range' (nextTimeMin ts) (T + 1 - (nextTimeMin ts + (N - 1 - ts.length))) := by
        rw [nextCandidates_def]
        split_ifs with hc
        · rfl
        · exact absurd ⟨hlt, hcand⟩ hc
      have hmap : ∀ s ∈ nextCandidates T N ts,
          ((continuationsList T N (ts ++ [s])).map (s :: ·)).length =
            Nat.choose (T - s) (N - 1 - ts.length) := by
        intro s _; rw [List.length_map, ih s, nextTimeMin_append_singleton, List.length_append,
          List.length_singleton, show T + 1 - (s + 1) = T - s by omega,
          show N - (ts.length + 1) = N - 1 - ts.length by omega]
      rw [List.map_congr_left hmap, hcand_eq]
      have hsum := sum_map_choose_range' (T + 1 - (nextTimeMin ts + (N - 1 - ts.length)))
        (nextTimeMin ts) (N - 1 - ts.length) T (by omega)
      have hsub : T + 1 - (nextTimeMin ts + (T + 1 - (nextTimeMin ts + (N - 1 - ts.length)))) =
          N - 1 - ts.length := by omega
      rw [hsub, Nat.choose_succ_self, Nat.sub_zero] at hsum
      rw [hsum, show N - 1 - ts.length + 1 = N - ts.length by omega]
    · have hcand_eq : nextCandidates T N ts = [] := by
        rw [nextCandidates_def]
        split_ifs with hc
        · exact absurd hc.2 hcand
        · rfl
      rw [hcand_eq, List.map_nil, List.sum_nil]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- Total number of admissible schedules of length $N$ in $\{0, \dots, T\}$ is $\binom{T+1}{N}$. -/
theorem continuationsList_length_nil (T N : ℕ) :
    (continuationsList T N []).length = Nat.choose (T + 1) N := by simp [continuationsList_length]

/-- Every extendable prefix has a nonempty continuation list. -/
theorem continuationsList_ne_nil {T N : ℕ} {ts : List ℕ} (h : IsExtendablePrefix T N ts) :
    continuationsList T N ts ≠ [] := by
  intro heq
  have hlen := congrArg List.length heq
  rw [continuationsList_length, List.length_nil] at hlen
  have hle : N - ts.length ≤ T + 1 - nextTimeMin ts := by
    by_cases hlt : ts.length < N
    · have h2 := h.2 hlt; omega
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)]; exact Nat.zero_le _
  exact (Nat.choose_pos hle).ne' hlen

/-- All continuations produced by `continuationsList T N ts` are pairwise distinct. -/
theorem continuationsList_nodup (T N : ℕ) (ts : List ℕ) : (continuationsList T N ts).Nodup := by
  fun_induction continuationsList T N ts with
  | case1 ts hle => simp
  | case2 ts hnot ih =>
    rw [List.nodup_flatMap]
    refine ⟨fun s _ ↦ (ih s).map List.cons_injective, ?_⟩
    exact (nextCandidates_nodup T N ts).pairwise_of_forall_ne fun s _ t _ hst ext hs ht ↦ by
      rw [List.mem_map] at hs ht; obtain ⟨ext1, _, rfl⟩ := hs; obtain ⟨ext2, _, hEq⟩ := ht
      exact hst (List.cons.inj hEq).1.symm

end Schedules

/-! ### Constructive list argmin -/

section ListArgmin

/-- Constructive argmin over a nonempty list minimizing a real-valued objective `f`. Ties pick
the first minimizing element in the list. -/
noncomputable def listArgmin {α : Type*} : ∀ l : List α, l ≠ [] → (α → ℝ) → α
  | [a], _, _ => a
  | a :: b :: t, _, f =>
    let m := listArgmin (b :: t) (List.cons_ne_nil b t) f
    if f a ≤ f m then a else m

/-- On a singleton list, `listArgmin` returns the unique element. -/
@[simp] lemma listArgmin_singleton {α : Type*} (a : α) (hl : [a] ≠ []) (f : α → ℝ) :
    listArgmin [a] hl f = a := rfl

/-- Recursive step of `listArgmin` on a cons with nonempty tail. -/
lemma listArgmin_cons_of_ne_nil {α : Type*} (a : α) {t : List α} (ht : t ≠ []) (f : α → ℝ) :
    listArgmin (a :: t) (List.cons_ne_nil a t) f =
      let m := listArgmin t ht f
      if f a ≤ f m then a else m := by
  cases t with | nil => contradiction | cons b t' => rfl

/-- The element selected by `listArgmin` belongs to the list. -/
theorem listArgmin_mem {α : Type*} :
    ∀ {l : List α} (hl : l ≠ []) (f : α → ℝ), listArgmin l hl f ∈ l
  | [], hl, _ => absurd rfl hl
  | [a], _, _ => by simp
  | a :: b :: t, hl, f => by
    rw [listArgmin_cons_of_ne_nil a (List.cons_ne_nil b t) f]; dsimp only; split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (listArgmin_mem (List.cons_ne_nil b t) f)

/-- The element selected by `listArgmin` minimizes `f` over all members of `l`. -/
theorem listArgmin_le {α : Type*} :
    ∀ {l : List α} (hl : l ≠ []) (f : α → ℝ) {x : α}, x ∈ l → f (listArgmin l hl f) ≤ f x
  | [], hl, _, _, _ => absurd rfl hl
  | [a], _, f, x, hx => by rw [List.mem_singleton] at hx; subst hx; simp
  | a :: b :: t, hl, f, x, hx => by
    rw [listArgmin_cons_of_ne_nil a (List.cons_ne_nil b t) f]; dsimp only
    rw [List.mem_cons] at hx
    split_ifs with hle
    · rcases hx with rfl | hxt; exacts [le_rfl, hle.trans (listArgmin_le _ f hxt)]
    · rcases hx with rfl | hxt; exacts [(lt_of_not_ge hle).le, listArgmin_le _ f hxt]

/-- If `x ∈ l` achieves strictly smaller cost than every other element, `listArgmin` equals `x`.
-/
theorem listArgmin_eq_of_lt {α : Type*} {l : List α} (hl : l ≠ []) (f : α → ℝ) {x : α}
    (hx : x ∈ l) (hlt : ∀ y ∈ l, y ≠ x → f x < f y) : listArgmin l hl f = x := by
  by_contra hne
  exact absurd (listArgmin_le hl f hx) (not_le_of_gt (hlt _ (listArgmin_mem hl f) hne))

/-- Congruence of `listArgmin` for functions agreeing on all elements of `l`. -/
lemma listArgmin_congr {α : Type*} :
    ∀ {l : List α} (hl : l ≠ []) {f g : α → ℝ}, (∀ x ∈ l, f x = g x) →
      listArgmin l hl f = listArgmin l hl g
  | [], hl, _, _, _ => absurd rfl hl
  | [a], _, _, _, _ => rfl
  | a :: b :: t, _, f, g, hfg => by
    rw [listArgmin_cons_of_ne_nil a (List.cons_ne_nil b t) f,
      listArgmin_cons_of_ne_nil a (List.cons_ne_nil b t) g]
    have htail := listArgmin_congr (List.cons_ne_nil b t) fun x hx ↦
      hfg x (List.mem_cons_of_mem a hx)
    dsimp only
    rw [← htail, hfg a (by simp), hfg (listArgmin (b :: t) (List.cons_ne_nil b t) f)
      (List.mem_cons_of_mem a (listArgmin_mem (List.cons_ne_nil b t) f))]

private lemma measurable_listArgmin_pair {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] :
    ∀ (l : List α) (hl : l ≠ []) (f : α → Ω → ℝ), (∀ a ∈ l, Measurable (f a)) →
      Measurable (fun ω ↦ listArgmin l hl (fun a ↦ f a ω)) ∧
        Measurable (fun ω ↦ f (listArgmin l hl (fun a ↦ f a ω)) ω)
  | [], hl, _, _ => absurd rfl hl
  | [a], _, f, hf => ⟨measurable_const, by simpa using hf a (by simp)⟩
  | a :: b :: t, _, f, hf => by
    have htail := measurable_listArgmin_pair (b :: t) (List.cons_ne_nil b t) f
      fun x hx ↦ hf x (List.mem_cons_of_mem a hx)
    have ha : Measurable (f a) := hf a (by simp)
    have hset : MeasurableSet {ω | f a ω ≤ f (listArgmin (b :: t) (List.cons_ne_nil b t)
        (fun x ↦ f x ω)) ω} := measurableSet_le ha htail.2
    refine ⟨?_, ?_⟩
    · have heq : (fun ω ↦ listArgmin (a :: b :: t) (List.cons_ne_nil a (b :: t))
          (fun x ↦ f x ω)) =
          fun ω ↦ if f a ω ≤ f (listArgmin (b :: t) (List.cons_ne_nil b t) (fun x ↦ f x ω)) ω
            then a else listArgmin (b :: t) (List.cons_ne_nil b t) (fun x ↦ f x ω) := by
        funext ω; rw [listArgmin_cons_of_ne_nil a (List.cons_ne_nil b t) (fun x ↦ f x ω)]
      rw [heq]; exact measurable_const.ite hset htail.1
    · have heq : (fun ω ↦ f (listArgmin (a :: b :: t) (List.cons_ne_nil a (b :: t))
          (fun x ↦ f x ω)) ω) =
          fun ω ↦ if f a ω ≤ f (listArgmin (b :: t) (List.cons_ne_nil b t) (fun x ↦ f x ω)) ω
            then f a ω else f (listArgmin (b :: t) (List.cons_ne_nil b t) (fun x ↦ f x ω)) ω := by
        funext ω; rw [listArgmin_cons_of_ne_nil a (List.cons_ne_nil b t) (fun x ↦ f x ω)]
        dsimp only; split_ifs <;> rfl
      rw [heq]; exact ha.ite hset htail.2

/-- Measurability of the `listArgmin` selector for a finite family of measurable real costs. -/
theorem measurable_listArgmin {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {l : List α} (hl : l ≠ []) {f : α → Ω → ℝ} (hf : ∀ a ∈ l, Measurable (f a)) :
    Measurable fun ω ↦ listArgmin l hl (fun a ↦ f a ω) :=
  (measurable_listArgmin_pair l hl f hf).1

/-- Strong measurability of evaluating a family `g` at a measurable `listArgmin` choice. -/
theorem stronglyMeasurable_eval_listArgmin {α Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] :
    ∀ {l : List α} (hl : l ≠ []) {f : α → Ω → ℝ}, (∀ a ∈ l, Measurable (f a)) →
      ∀ {g : α → Ω → E}, (∀ a ∈ l, StronglyMeasurable (g a)) →
      StronglyMeasurable fun ω ↦ g (listArgmin l hl (fun a ↦ f a ω)) ω
  | [], hl, _, _, _, _ => absurd rfl hl
  | [a], _, _, _, g, hg => by simpa using hg a (by simp)
  | a :: b :: t, _, f, hf, g, hg => by
    classical
    let mα : MeasurableSpace α := ⊤
    have htail_val := (measurable_listArgmin_pair (b :: t) (List.cons_ne_nil b t) f
      fun x hx ↦ hf x (List.mem_cons_of_mem a hx)).2
    have hset : MeasurableSet {ω | f a ω ≤ f (listArgmin (b :: t) (List.cons_ne_nil b t)
        (fun x ↦ f x ω)) ω} := measurableSet_le (hf a (by simp)) htail_val
    have htail_g := stronglyMeasurable_eval_listArgmin (List.cons_ne_nil b t)
      (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))
      (fun x hx ↦ hg x (List.mem_cons_of_mem a hx))
    have heq : (fun ω ↦ g (listArgmin (a :: b :: t) (List.cons_ne_nil a (b :: t))
        (fun x ↦ f x ω)) ω) =
        fun ω ↦ if f a ω ≤ f (listArgmin (b :: t) (List.cons_ne_nil b t) (fun x ↦ f x ω)) ω
          then g a ω else g (listArgmin (b :: t) (List.cons_ne_nil b t) (fun x ↦ f x ω)) ω := by
      funext ω; rw [listArgmin_cons_of_ne_nil a (List.cons_ne_nil b t) (fun x ↦ f x ω)]
      dsimp only; split_ifs <;> rfl
    rw [heq]; exact (hg a (by simp)).ite hset htail_g

end ListArgmin

/-! ### Observation sigma-algebras and causality -/

section ObsSigma

variable {Ω Y : Type*} [MeasurableSpace Y]

/-- The $\sigma$-algebra on $\Omega$ generated by all observations $\{y(t) : t \in ts\}$. -/
@[instance_reducible]
def obsSigma (y : ℕ → Ω → Y) (ts : List ℕ) : MeasurableSpace Ω :=
  ⨆ t ∈ ts.toFinset, MeasurableSpace.comap (fun ω ↦ y t ω) inferInstance

/-- Definitional unfolding of `obsSigma`. -/
lemma obsSigma_def (y : ℕ → Ω → Y) (ts : List ℕ) :
    obsSigma y ts = ⨆ t ∈ ts.toFinset, MeasurableSpace.comap (fun ω ↦ y t ω) inferInstance := rfl

/-- The causal $\sigma$-algebra generated by observations $\{y(s) : s \in ts,\, s \le t\}$. -/
@[instance_reducible]
def causalObsSigma (y : ℕ → Ω → Y) (ts : List ℕ) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ s ∈ ts.toFinset.filter (· ≤ t), MeasurableSpace.comap (fun ω ↦ y s ω) inferInstance

/-- Definitional unfolding of `causalObsSigma`. -/
lemma causalObsSigma_def (y : ℕ → Ω → Y) (ts : List ℕ) (t : ℕ) :
    causalObsSigma y ts t =
      ⨆ s ∈ ts.toFinset.filter (· ≤ t), MeasurableSpace.comap (fun ω ↦ y s ω) inferInstance := rfl

/-- The $\sigma$-algebra generated by an empty measurement list is `⊥`. -/
@[simp] lemma obsSigma_nil (y : ℕ → Ω → Y) : obsSigma y [] = ⊥ := by simp [obsSigma]

/-- The causal $\sigma$-algebra generated by an empty measurement list is `⊥`. -/
@[simp] lemma causalObsSigma_nil (y : ℕ → Ω → Y) (t : ℕ) : causalObsSigma y [] t = ⊥ := by
  simp [causalObsSigma]

/-- If every $y(s)$ ($s \in ts$) is measurable, `obsSigma y ts` is a sub-$\sigma$-algebra. -/
lemma obsSigma_le {m₀ : MeasurableSpace Ω} {y : ℕ → Ω → Y} {ts : List ℕ}
    (hy : ∀ s ∈ ts, Measurable (y s)) : obsSigma y ts ≤ m₀ :=
  iSup₂_le fun s hs ↦ (hy s (List.mem_toFinset.mp hs)).comap_le

/-- If $y(s)$ is measurable for $s \in ts$ with $s \le t$, `causalObsSigma y ts t ≤ m₀`. -/
lemma causalObsSigma_le {m₀ : MeasurableSpace Ω} {y : ℕ → Ω → Y} {ts : List ℕ} {t : ℕ}
    (hy : ∀ s ∈ ts, s ≤ t → Measurable (y s)) : causalObsSigma y ts t ≤ m₀ := by
  refine iSup₂_le fun s hs ↦ ?_
  rw [Finset.mem_filter, List.mem_toFinset] at hs
  exact (hy s hs.1 hs.2).comap_le

/-- Monotonicity of `obsSigma` under inclusion of measurement time lists. -/
lemma obsSigma_le_of_subset (y : ℕ → Ω → Y) {ts₁ ts₂ : List ℕ} (h : ∀ s ∈ ts₁, s ∈ ts₂) :
    obsSigma y ts₁ ≤ obsSigma y ts₂ :=
  iSup₂_le fun s hs ↦ le_iSup₂ (f := fun t _ ↦ MeasurableSpace.comap (fun ω ↦ y t ω) inferInstance)
    s (List.mem_toFinset.mpr (h s (List.mem_toFinset.mp hs)))

/-- Appending times on the right can only enlarge `obsSigma`. -/
lemma obsSigma_le_append_left (y : ℕ → Ω → Y) (ts₁ ts₂ : List ℕ) :
    obsSigma y ts₁ ≤ obsSigma y (ts₁ ++ ts₂) :=
  obsSigma_le_of_subset y fun _ hs ↦ List.mem_append_left ts₂ hs

/-- Appending times on the left can only enlarge `obsSigma`. -/
lemma obsSigma_le_append_right (y : ℕ → Ω → Y) (ts₁ ts₂ : List ℕ) :
    obsSigma y ts₂ ≤ obsSigma y (ts₁ ++ ts₂) :=
  obsSigma_le_of_subset y fun _ hs ↦ List.mem_append_right ts₁ hs

/-- The causal $\sigma$-algebra is always contained in the full observation $\sigma$-algebra. -/
lemma causalObsSigma_le_obsSigma (y : ℕ → Ω → Y) (ts : List ℕ) (t : ℕ) :
    causalObsSigma y ts t ≤ obsSigma y ts :=
  iSup₂_le fun s hs ↦ le_iSup₂ (f := fun u _ ↦ MeasurableSpace.comap (fun ω ↦ y u ω) inferInstance)
    s (Finset.mem_filter.mp hs).1

/-- Monotonicity of `causalObsSigma` in both the schedule and the time horizon. -/
lemma causalObsSigma_mono (y : ℕ → Ω → Y) {ts₁ ts₂ : List ℕ} {t₁ t₂ : ℕ}
    (hs : ∀ s ∈ ts₁, s ∈ ts₂) (ht : t₁ ≤ t₂) :
    causalObsSigma y ts₁ t₁ ≤ causalObsSigma y ts₂ t₂ := by
  refine iSup₂_le fun s hmem ↦ ?_
  rw [Finset.mem_filter, List.mem_toFinset] at hmem
  exact le_iSup₂ (f := fun u _ ↦ MeasurableSpace.comap (fun ω ↦ y u ω) inferInstance) s
    (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hs s hmem.1), hmem.2.trans ht⟩)

/-- Appending times on the right can only enlarge `causalObsSigma`. -/
lemma causalObsSigma_le_append_left (y : ℕ → Ω → Y) (ts₁ ts₂ : List ℕ) (t : ℕ) :
    causalObsSigma y ts₁ t ≤ causalObsSigma y (ts₁ ++ ts₂) t :=
  causalObsSigma_mono y (fun _ hs ↦ List.mem_append_left ts₂ hs) le_rfl

/-- Causality of `causalObsSigma`: future measurements $s > t$ do not alter `causalObsSigma`. -/
theorem causalObsSigma_append_of_gt (y : ℕ → Ω → Y) {ts₁ ts₂ : List ℕ} {t : ℕ}
    (h : ∀ s ∈ ts₂, t < s) :
    causalObsSigma y (ts₁ ++ ts₂) t = causalObsSigma y ts₁ t := by
  have hflt : (ts₁ ++ ts₂).toFinset.filter (· ≤ t) = ts₁.toFinset.filter (· ≤ t) := by
    ext s
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append]
    exact ⟨fun ⟨hs, hst⟩ ↦ ⟨hs.elim id fun h2 ↦ absurd (h s h2) (not_lt_of_ge hst), hst⟩,
      fun ⟨hs, hst⟩ ↦ ⟨Or.inl hs, hst⟩⟩
  simp only [causalObsSigma_def, hflt]

/-- When all measurement times in `ts` satisfy $s \le t$, `causalObsSigma y ts t = obsSigma y ts`.
-/
theorem causalObsSigma_eq_obsSigma_of_le (y : ℕ → Ω → Y) {ts : List ℕ} {t : ℕ}
    (h : ∀ s ∈ ts, s ≤ t) : causalObsSigma y ts t = obsSigma y ts := by
  have hflt : ts.toFinset.filter (· ≤ t) = ts.toFinset := by
    ext s; simp only [Finset.mem_filter, List.mem_toFinset, and_iff_left_iff_imp]; exact h s
  simp only [causalObsSigma_def, obsSigma_def, hflt]

/-- When all measurement times in `ts` are strictly after `t`, `causalObsSigma y ts t = ⊥`. -/
theorem causalObsSigma_eq_bot_of_lt (y : ℕ → Ω → Y) {ts : List ℕ} {t : ℕ}
    (h : ∀ s ∈ ts, t < s) : causalObsSigma y ts t = ⊥ := by
  simpa using causalObsSigma_append_of_gt y (ts₁ := []) h

/-- Each observation $y(s)$ with $s \in ts$ is measurable with respect to `obsSigma y ts`. -/
lemma measurable_of_mem_obsSigma (y : ℕ → Ω → Y) {ts : List ℕ} {s : ℕ} (hs : s ∈ ts) :
    Measurable[obsSigma y ts] (y s) :=
  Measurable.mono (comap_measurable (y s))
    (le_iSup₂ (f := fun u _ ↦ MeasurableSpace.comap (fun ω ↦ y u ω) inferInstance) s
      (List.mem_toFinset.mpr hs)) le_rfl

/-- Each $y(s)$ with $s \in ts$ and $s \le t$ is measurable wrt `causalObsSigma y ts t`. -/
lemma measurable_of_mem_causalObsSigma (y : ℕ → Ω → Y) {ts : List ℕ} {t s : ℕ}
    (hs : s ∈ ts) (hst : s ≤ t) : Measurable[causalObsSigma y ts t] (y s) :=
  Measurable.mono (comap_measurable (y s))
    (le_iSup₂ (f := fun u _ ↦ MeasurableSpace.comap (fun ω ↦ y u ω) inferInstance) s
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs, hst⟩)) le_rfl

/-- Strong measurability lifts from `obsSigma y ts` to any finer ambient $\sigma$-algebra. -/
lemma stronglyMeasurable_of_obsSigma_le {m₀ : MeasurableSpace Ω} {E : Type*} [TopologicalSpace E]
    {y : ℕ → Ω → Y} {ts : List ℕ} {f : Ω → E} (hf : StronglyMeasurable[obsSigma y ts] f)
    (hy : ∀ s ∈ ts, Measurable (y s)) : StronglyMeasurable f :=
  hf.mono (obsSigma_le hy)

/-- Strong measurability lifts from `causalObsSigma y ts t` to a larger schedule or later time. -/
lemma stronglyMeasurable_mono {E : Type*} [TopologicalSpace E]
    {y : ℕ → Ω → Y} {ts₁ ts₂ : List ℕ} {t₁ t₂ : ℕ} {f : Ω → E}
    (hf : StronglyMeasurable[causalObsSigma y ts₁ t₁] f)
    (hs : ∀ s ∈ ts₁, s ∈ ts₂) (ht : t₁ ≤ t₂) : StronglyMeasurable[causalObsSigma y ts₂ t₂] f :=
  hf.mono (causalObsSigma_mono y hs ht)

end ObsSigma

/-! ### Intermittent filter estimate and error variance -/

section IntermittentFilter

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Intermittent filter estimate $\hat{z}(t \mid y(t_{1:j})) := \mathbb{E}[z(t) \mid y(t_k),
\forall t_k \le t]$. -/
noncomputable def filterEstimate (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (t : ℕ) (ts : List ℕ) : Ω → Z :=
  μ[z t | causalObsSigma y ts t]

/-- Definitional unfolding of `filterEstimate`. -/
lemma filterEstimate_def (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (t : ℕ) (ts : List ℕ) :
    filterEstimate μ y z t ts = μ[z t | causalObsSigma y ts t] := rfl

/-- Expected filtering error variance
$\mathcal{E}[t \mid y(t_{1:j})] := \mathbb{E}[\|z(t) - \hat{z}(t \mid y(t_{1:j}))\|^2 \mid
y(t_k), \forall t_k \le t]$. -/
noncomputable def filterErrorVar (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (t : ℕ) (ts : List ℕ) : Ω → ℝ :=
  μ[fun ω ↦ ‖z t ω - filterEstimate μ y z t ts ω‖ ^ 2 | causalObsSigma y ts t]

/-- Definitional unfolding of `filterErrorVar`. -/
lemma filterErrorVar_def (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (t : ℕ) (ts : List ℕ) :
    filterErrorVar μ y z t ts =
      μ[fun ω ↦ ‖z t ω - filterEstimate μ y z t ts ω‖ ^ 2 | causalObsSigma y ts t] := rfl

/-- The intermittent filter estimate is strongly measurable with respect to `causalObsSigma`. -/
theorem stronglyMeasurable_filterEstimate (μ : Measure Ω) (y : ℕ → Ω → Y)
    (z : ℕ → Ω → Z) (t : ℕ) (ts : List ℕ) :
    StronglyMeasurable[causalObsSigma y ts t] (filterEstimate μ y z t ts) :=
  stronglyMeasurable_condExp

/-- The conditional error variance is strongly measurable with respect to `causalObsSigma`. -/
theorem stronglyMeasurable_filterErrorVar (μ : Measure Ω) (y : ℕ → Ω → Y)
    (z : ℕ → Ω → Z) (t : ℕ) (ts : List ℕ) :
    StronglyMeasurable[causalObsSigma y ts t] (filterErrorVar μ y z t ts) :=
  stronglyMeasurable_condExp

/-- The conditional error variance `filterErrorVar μ y z t ts` is always $\mu$-integrable. -/
theorem integrable_filterErrorVar (μ : Measure Ω) (y : ℕ → Ω → Y)
    (z : ℕ → Ω → Z) (t : ℕ) (ts : List ℕ) :
    Integrable (filterErrorVar μ y z t ts) μ :=
  integrable_condExp

/-- The conditional error variance `filterErrorVar μ y z t ts` is $\mu$-a.e. nonnegative. -/
theorem filterErrorVar_nonneg_ae (μ : Measure Ω) (y : ℕ → Ω → Y)
    (z : ℕ → Ω → Z) (t : ℕ) (ts : List ℕ) :
    0 ≤ᵐ[μ] filterErrorVar μ y z t ts :=
  condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- Causality of the intermittent filter estimate: future measurements $s > t$ have no effect on
`filterEstimate μ y z t ts`. -/
theorem filterEstimate_append_of_gt (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {t : ℕ} {ts₁ ts₂ : List ℕ} (h : ∀ s ∈ ts₂, t < s) :
    filterEstimate μ y z t (ts₁ ++ ts₂) = filterEstimate μ y z t ts₁ := by
  simp only [filterEstimate_def, causalObsSigma_append_of_gt y h]

/-- Causality of the conditional error variance: future measurements $s > t$ have no effect on
`filterErrorVar μ y z t ts`. -/
theorem filterErrorVar_append_of_gt (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {t : ℕ} {ts₁ ts₂ : List ℕ} (h : ∀ s ∈ ts₂, t < s) :
    filterErrorVar μ y z t (ts₁ ++ ts₂) = filterErrorVar μ y z t ts₁ := by
  simp only [filterErrorVar_def, filterEstimate_append_of_gt μ y z h,
    causalObsSigma_append_of_gt y h]

/-- Total expectation of the conditional error variance equals the expected squared estimation
error. -/
theorem integral_filterErrorVar {μ : Measure Ω} [IsFiniteMeasure μ]
    {y : ℕ → Ω → Y} {z : ℕ → Ω → Z} {t : ℕ} {ts : List ℕ}
    (hy : ∀ s ∈ ts, s ≤ t → Measurable (y s)) :
    ∫ ω, filterErrorVar μ y z t ts ω ∂μ =
      ∫ ω, ‖z t ω - filterEstimate μ y z t ts ω‖ ^ 2 ∂μ :=
  integral_condExp (causalObsSigma_le hy)

section CompleteTarget

variable [CompleteSpace Z]

/-- If $z(t) \in L^2(\mu)$, then `filterEstimate μ y z t ts` is also in $L^2(\mu)$. -/
theorem memLp_filterEstimate {μ : Measure Ω} {y : ℕ → Ω → Y} {z : ℕ → Ω → Z}
    {t : ℕ} {ts : List ℕ} (hz : MemLp (z t) 2 μ) :
    MemLp (filterEstimate μ y z t ts) 2 μ :=
  hz.condExp (by norm_num)

/-- If $z(t) \in L^2(\mu)$, the squared estimation error $\|z(t) - \hat{z}(t)\|^2$ is
$\mu$-integrable. -/
theorem integrable_sq_sub_filterEstimate {μ : Measure Ω} {y : ℕ → Ω → Y} {z : ℕ → Ω → Z}
    {t : ℕ} {ts : List ℕ} (hz : MemLp (z t) 2 μ) :
    Integrable (fun ω ↦ ‖z t ω - filterEstimate μ y z t ts ω‖ ^ 2) μ := by
  have hsub : MemLp (fun ω ↦ z t ω - filterEstimate μ y z t ts ω) 2 μ :=
    hz.sub (memLp_filterEstimate hz)
  exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub

/-- Without observations, the intermittent filter estimate on a probability space equals the
unconditional expectation of $z(t)$. -/
@[simp]
theorem filterEstimate_nil (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : ℕ → Ω → Y) (z : ℕ → Ω → Z) (t : ℕ) :
    filterEstimate μ y z t [] = fun _ ↦ ∫ ω, z t ω ∂μ := by
  rw [filterEstimate_def, causalObsSigma_nil, condExp_bot]

/-- Without observations, the conditional error variance on a probability space equals the
unconditional variance $\mathbb{E}[\|z(t) - \mathbb{E}[z(t)]\|^2]$. -/
@[simp]
theorem filterErrorVar_nil (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : ℕ → Ω → Y) (z : ℕ → Ω → Z) (t : ℕ) :
    filterErrorVar μ y z t [] = fun _ ↦ ∫ ω, ‖z t ω - ∫ ω', z t ω' ∂μ‖ ^ 2 ∂μ := by
  rw [filterErrorVar_def, filterEstimate_nil, causalObsSigma_nil, condExp_bot]

/-- Set integral of the conditional error variance over a `causalObsSigma`-measurable event. -/
theorem setIntegral_filterErrorVar {μ : Measure Ω} [IsFiniteMeasure μ]
    {y : ℕ → Ω → Y} {z : ℕ → Ω → Z} {t : ℕ} {ts : List ℕ}
    (hy : ∀ s ∈ ts, s ≤ t → Measurable (y s)) (hz : MemLp (z t) 2 μ)
    {s : Set Ω} (hs : MeasurableSet[causalObsSigma y ts t] s) :
    ∫ ω in s, filterErrorVar μ y z t ts ω ∂μ =
      ∫ ω in s, ‖z t ω - filterEstimate μ y z t ts ω‖ ^ 2 ∂μ :=
  setIntegral_condExp (causalObsSigma_le hy) (integrable_sq_sub_filterEstimate hz) hs

end CompleteTarget

end IntermittentFilter

/-! ### Concrete coin-toss witness: observed vs. unobserved error variance -/

section CoinTossWitness

/-- Fair coin-toss probability measure on `Bool`. -/
noncomputable def coinTossMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

private lemma coinTossMeasure_isProbability : IsProbabilityMeasure coinTossMeasure := by
  refine ⟨?_⟩
  simp only [coinTossMeasure, smul_apply, add_apply, Measure.dirac_apply,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [show (1 : ENNReal) + 1 = 2 by norm_num]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

private lemma coinTossMeasure_integral (f : Bool → ℝ) :
    ∫ b, f b ∂coinTossMeasure = (1 / 2 : ℝ) * (f true + f false) := by
  simp only [coinTossMeasure, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]

/-- Concrete state-space evolution for a static Rademacher coin toss $x(0) \in \{-1, 1\}$. -/
def coinTossEvolution : StateSpaceEvolution ℝ ℝ ℝ ℝ ℝ where
  transition _ x _ := x
  observation _ x _ := x
  targetMap _ x := x

/-- Rademacher $\pm 1$ initial state for the coin-toss witness. -/
def coinTossInit (b : Bool) : ℝ := if b then 1 else -1

private lemma coinToss_integral_target :
    ∫ b, targetSeq coinTossEvolution coinTossInit (fun _ _ ↦ 0) 0 b ∂coinTossMeasure = 0 := by
  rw [coinTossMeasure_integral]
  simp [coinTossEvolution, coinTossInit]

/-- Positive witness: when the coin toss is observed at time `0` (`ts = [0]`), the conditional
error variance `filterErrorVar` vanishes everywhere. -/
theorem coinToss_filterErrorVar_observed_eq_zero :
    filterErrorVar coinTossMeasure
      (measSeq coinTossEvolution coinTossInit (fun _ _ ↦ 0) (fun _ _ ↦ 0))
      (targetSeq coinTossEvolution coinTossInit (fun _ _ ↦ 0)) 0 [0] = 0 := by
  have hprob : IsProbabilityMeasure coinTossMeasure := coinTossMeasure_isProbability
  let y := measSeq coinTossEvolution coinTossInit (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  let z := targetSeq coinTossEvolution coinTossInit (fun _ _ ↦ 0)
  change filterErrorVar coinTossMeasure y z 0 [0] = 0
  have hm : causalObsSigma y [0] 0 ≤ (inferInstance : MeasurableSpace Bool) :=
    causalObsSigma_le fun _ _ _ ↦ .of_discrete
  have hz_meas : StronglyMeasurable[causalObsSigma y [0] 0] (z 0) :=
    (measurable_of_mem_causalObsSigma y (by simp) le_rfl).stronglyMeasurable
  have hest : filterEstimate coinTossMeasure y z 0 [0] = z 0 := by
    rw [filterEstimate_def]
    exact condExp_of_stronglyMeasurable hm hz_meas Integrable.of_finite
  rw [filterErrorVar_def, hest]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact condExp_zero

/-- Negative witness: when no observation is taken (`ts = []`), the conditional error variance
`filterErrorVar` of the fair $\pm 1$ coin toss is identically `1 > 0`. -/
theorem coinToss_filterErrorVar_unobserved_eq_one (b : Bool) :
    filterErrorVar coinTossMeasure
      (measSeq coinTossEvolution coinTossInit (fun _ _ ↦ 0) (fun _ _ ↦ 0))
      (targetSeq coinTossEvolution coinTossInit (fun _ _ ↦ 0)) 0 [] b = 1 := by
  have hprob : IsProbabilityMeasure coinTossMeasure := coinTossMeasure_isProbability
  rw [filterErrorVar_nil, coinToss_integral_target, coinTossMeasure_integral]
  simp [coinTossEvolution, coinTossInit]
  norm_num

/-- Causality witness: observing only at future time `1` (`ts = [1]`) gives the same error
variance `1` at time `0` as having no observations. -/
theorem coinToss_filterErrorVar_future_eq_one (b : Bool) :
    filterErrorVar coinTossMeasure
      (measSeq coinTossEvolution coinTossInit (fun _ _ ↦ 0) (fun _ _ ↦ 0))
      (targetSeq coinTossEvolution coinTossInit (fun _ _ ↦ 0)) 0 [1] b = 1 := by
  have hlt : ∀ s ∈ ([1] : List ℕ), 0 < s := by simp
  have hEq := filterErrorVar_append_of_gt coinTossMeasure
    (measSeq coinTossEvolution coinTossInit (fun _ _ ↦ 0) (fun _ _ ↦ 0))
    (targetSeq coinTossEvolution coinTossInit (fun _ _ ↦ 0)) (ts₁ := []) hlt
  rw [List.nil_append] at hEq
  rw [hEq]
  exact coinToss_filterErrorVar_unobserved_eq_one b

end CoinTossWitness

end Papers.arxiv_2204_06265
