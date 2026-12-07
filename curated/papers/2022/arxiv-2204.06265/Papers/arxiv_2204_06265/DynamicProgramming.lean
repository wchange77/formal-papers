module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Aspeel, Amaury Gouverneur, Raphaël M. Jungers, and Benoit Macq, "Optimal Intermittent
Particle Filter", arXiv:2204.06265 (v1), https://arxiv.org/abs/2204.06265, DOI
https://doi.org/10.1109/TSP.2022.3179877. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2204_06265.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Dynamic Programming Comparison for Optimal Intermittent Filtering (`arXiv:2204.06265`)

This module formalizes the three optimal measurement-time selection programs from Section 2.2 of
Aspeel, Gouverneur, Jungers, and Macq (`arXiv:2204.06265v1`) — the stochastic program filter,
the offline filter, and the online filter — together with the backward-induction proof of the
expected mean square error ordering between them.

## Main declarations

- **Stochastic program**: `Papers.arxiv_2204_06265.spCostToGo`, `spBranchCost`,
  `spNextTime`, `spCostToGo_of_le`, `spCostToGo_of_lt`, `spBranchCost_def`,
  `spCostToGo_eq_spBranchCost`, `spCostToGo_le_spBranchCost`, `spNextTime_mem`,
  `stronglyMeasurable_spBranchCost`, `stronglyMeasurable_spCostToGo`, `measurable_spNextTime`,
  `integrable_spBranchCost`, `integrable_spCostToGo`, `spCostToGo_nil_const`,
  `spCostToGo_nil_eq_integral`.
- **Offline and online programs**: `offlineScheduleCost`, `offlineOptimalSchedule`,
  `offlineOptimalValue`, `onlineCandidateCost`, `onlineOptimalExt`, `onlineCostToGo`,
  `onlineNextTime`, `offlineOptimalSchedule_isAdmissibleSchedule`, `offlineOptimalValue_le`,
  `onlineCostToGo_of_le`, `onlineCostToGo_le_onlineCandidateCost`,
  `stronglyMeasurable_onlineCandidateCost`, `stronglyMeasurable_onlineCostToGo`,
  `measurable_onlineNextTime`, `onlineOptimalExt_mem`, `onlineNextTime_mem_nextCandidates`,
  `integrable_onlineCostToGo`, `onlineCandidateCost_nil`, `onlineOptimalExt_nil`,
  `onlineCostToGo_nil`, `onlineNextTime_nil`.
- **Online policy cost-to-go**: `onlinePolicyCostToGo`, `onlinePolicyBranchCost`,
  `onlinePolicyCostToGo_of_le`, `onlinePolicyCostToGo_of_lt`,
  `stronglyMeasurable_onlinePolicyCostToGo`, `integrable_onlinePolicyCostToGo`,
  `onlinePolicyCostToGo_ae_eq_branch`, `onlinePolicyCostToGo_nil_const`,
  `onlinePolicyCostToGo_nil_eq_integral`.
- **Ordering theorem**: `spCostToGo_ae_le_onlinePolicyCostToGo`,
  `onlinePolicyCostToGo_ae_le_onlineCostToGo`, `sp_le_online_le_offline`,
  `integral_sp_le_online_le_offline`, `stateSpace_sp_le_online_le_offline`,
  `sp_online_offline_eq_zero_budget`.

## Source correspondence

- `main.tex` (`arXiv:2204.06265v1`), Section 2.2:
  - , , :
    `spCostToGo`, `spBranchCost`, `spNextTime`, `spCostToGo_of_le`, `spCostToGo_of_lt`,
    `spCostToGo_eq_spBranchCost`.
  - : `offlineScheduleCost`, `offlineOptimalSchedule`, `offlineOptimalValue`,
    `offlineOptimalSchedule_isAdmissibleSchedule`, `offlineOptimalValue_le`.
  - , : `onlineCandidateCost`, `onlineOptimalExt`,
    `onlineCostToGo`, `onlineNextTime`, `onlineCostToGo_le_onlineCandidateCost`.
  - : `onlineCandidateCost_nil`, `onlineOptimalExt_nil`,
    `onlineCostToGo_nil`, `onlineNextTime_nil`.
  - , : `onlinePolicyCostToGo`,
    `onlinePolicyBranchCost`, `onlinePolicyCostToGo_of_le`, `onlinePolicyCostToGo_of_lt`,
    `onlinePolicyCostToGo_ae_eq_branch`.
- Section 2.2 and Appendix:
  `spCostToGo_ae_le_onlinePolicyCostToGo`, `onlinePolicyCostToGo_ae_le_onlineCostToGo`,
  `sp_le_online_le_offline`, `integral_sp_le_online_le_offline`,
  `stateSpace_sp_le_online_le_offline`, `sp_online_offline_eq_zero_budget`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_06265

open Filter MeasureTheory

open scoped ENNReal Topology

section Helpers

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private lemma stronglyMeasurable_sum_filterErrorVar (μ : Measure Ω) (y : ℕ → Ω → Y)
    (z : ℕ → Ω → Z) (s : Finset ℕ) (ts : List ℕ) :
    StronglyMeasurable[obsSigma y ts] fun ω ↦ ∑ t ∈ s, filterErrorVar μ y z t ts ω :=
  Finset.stronglyMeasurable_fun_sum s fun t _ ↦
    (stronglyMeasurable_filterErrorVar μ y z t ts).mono (causalObsSigma_le_obsSigma y ts t)

private lemma integrable_sum_filterErrorVar (μ : Measure Ω) (y : ℕ → Ω → Y)
    (z : ℕ → Ω → Z) (s : Finset ℕ) (ts : List ℕ) :
    Integrable (fun ω ↦ ∑ t ∈ s, filterErrorVar μ y z t ts ω) μ :=
  integrable_finsetSum s fun t _ ↦ integrable_filterErrorVar μ y z t ts

private lemma integrable_sum_norm_filterErrorVar (μ : Measure Ω) (y : ℕ → Ω → Y)
    (z : ℕ → Ω → Z) (s : Finset ℕ) (ts : List ℕ) :
    Integrable (fun ω ↦ ∑ t ∈ s, ‖filterErrorVar μ y z t ts ω‖) μ :=
  integrable_finsetSum s fun t _ ↦ (integrable_filterErrorVar μ y z t ts).norm

omit [MeasurableSpace Ω] in
private lemma eq_of_stronglyMeasurable_bot {f : Ω → ℝ} (hf : StronglyMeasurable[⊥] f)
    (ω₁ ω₂ : Ω) : f ω₁ = f ω₂ := by
  obtain ⟨c, rfl⟩ := stronglyMeasurable_bot_iff.mp hf; rfl

private lemma eq_integral_of_stronglyMeasurable_bot {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : StronglyMeasurable[⊥] f) (ω : Ω) : f ω = ∫ ω', f ω' ∂μ := by
  obtain ⟨c, rfl⟩ := stronglyMeasurable_bot_iff.mp hf; simp

private lemma ae_eq_finsetSum {μ : Measure Ω} {ι : Type*} (s : Finset ι) {f g : ι → Ω → ℝ}
    (h : ∀ i ∈ s, f i =ᵐ[μ] g i) : (∑ i ∈ s, f i) =ᵐ[μ] (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EventuallyEq]
  | insert i s his ih =>
    have hi := h i (Finset.mem_insert_self i s)
    have hs := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    filter_upwards [hi, hs] with ω hωi hωs
    simp only [Finset.sum_insert his, Pi.add_apply]; rw [hωi, hωs]

omit [MeasurableSpace Ω] in
private lemma sum_indicator_eq_eval (C : Finset ℕ) (k : Ω → ℕ) (hk : ∀ ω, k ω ∈ C)
    (g : ℕ → Ω → ℝ) (ω : Ω) :
    (∑ s ∈ C, ({ω' | k ω' = s}.indicator (g s)) ω) = g (k ω) ω := by
  rw [Finset.sum_eq_single (k ω)]
  · simp [Set.indicator_of_mem]
  · intro s _ hsne; simp [Set.indicator_of_notMem, hsne.symm]
  · intro hnot; exact absurd (hk ω) hnot

private lemma measurable_append_of_le_T {y : ℕ → Ω → Y} {T N : ℕ} {ts : List ℕ}
    (hy : ∀ t ≤ T, Measurable (y t)) (hts : IsExtendablePrefix T N ts) {s : ℕ}
    (hs : s ∈ nextCandidates T N ts) :
    ∀ r ∈ ts ++ [s], Measurable (y r) :=
  fun r hr ↦ hy r ((isExtendablePrefix_append_of_mem hts hs).isAdmissiblePrefix.2.2 r hr)

end Helpers

/-! ### Stochastic program -/

section StochasticProgram

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Cost-to-go $V_j(t_{1:j}; y(t_{1:j}))$ of the multistage stochastic program from prefix `ts`,
defined by backward dynamic programming with recursion depth `N - ts.length`. -/
noncomputable def spCostToGo (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (ω : Ω) : ℝ :=
  if N ≤ ts.length then
    ∑ t ∈ Finset.Icc (prevTime ts) T, filterErrorVar μ y z t ts ω
  else if hne : nextCandidates T N ts = [] then
    0
  else
    let branch : ℕ → Ω → ℝ := fun s' ω' ↦
      (∑ t ∈ Finset.Ico (prevTime ts) s', filterErrorVar μ y z t ts ω') +
        μ[spCostToGo μ y z T N (ts ++ [s']) | obsSigma y ts] ω'
    branch (listArgmin (nextCandidates T N ts) hne (fun s' ↦ branch s' ω)) ω
termination_by N - ts.length
decreasing_by simp only [List.length_append, List.length_singleton]; omega

/-- Single-step stochastic program branch objective for next measurement time `s` given `ts`. -/
noncomputable def spBranchCost (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (s : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t ts ω) +
    μ[spCostToGo μ y z T N (ts ++ [s]) | obsSigma y ts] ω

/-- Definitional unfolding of `spBranchCost`. -/
lemma spBranchCost_def (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (s : ℕ) (ω : Ω) :
    spBranchCost μ y z T N ts s ω =
      (∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t ts ω) +
        μ[spCostToGo μ y z T N (ts ++ [s]) | obsSigma y ts] ω := rfl

/-- Optimal next measurement time $t_{j+1}$ selected by the stochastic program policy. -/
noncomputable def spNextTime (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (ω : Ω) : ℕ :=
  if N ≤ ts.length then 0
  else if hne : nextCandidates T N ts = [] then 0
  else listArgmin (nextCandidates T N ts) hne (fun s' ↦ spBranchCost μ y z T N ts s' ω)

/-- Definitional unfolding of `spNextTime`. -/
lemma spNextTime_def (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (ω : Ω) :
    spNextTime μ y z T N ts ω =
      if N ≤ ts.length then 0
      else if hne : nextCandidates T N ts = [] then 0
      else listArgmin (nextCandidates T N ts) hne
        (fun s' ↦ spBranchCost μ y z T N ts s' ω) := rfl

/-- Terminal condition of `spCostToGo` when `N ≤ ts.length`. -/
theorem spCostToGo_of_le (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T N : ℕ} {ts : List ℕ} (h : N ≤ ts.length) (ω : Ω) :
    spCostToGo μ y z T N ts ω =
      ∑ t ∈ Finset.Icc (prevTime ts) T, filterErrorVar μ y z t ts ω := by
  rw [spCostToGo, ite_eq_left h]

/-- Recursive Bellman step of `spCostToGo` when `ts.length < N` and candidates are nonempty. -/
theorem spCostToGo_of_lt (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T N : ℕ} {ts : List ℕ} (hlt : ts.length < N) (hne : nextCandidates T N ts ≠ []) (ω : Ω) :
    spCostToGo μ y z T N ts ω =
      spBranchCost μ y z T N ts
        (listArgmin (nextCandidates T N ts) hne (fun s' ↦ spBranchCost μ y z T N ts s' ω)) ω := by
  rw [spCostToGo, ite_eq_right (not_le_of_gt hlt), dite_eq_right hne]; rfl

private lemma spCostToGo_of_lt_eq_zero (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T N : ℕ} {ts : List ℕ} (hlt : ts.length < N) (hemp : nextCandidates T N ts = []) (ω : Ω) :
    spCostToGo μ y z T N ts ω = 0 := by
  rw [spCostToGo, ite_eq_right (not_le_of_gt hlt), dite_eq_left hemp]

/-- `spCostToGo` equals `spBranchCost` evaluated at `spNextTime` when candidates are nonempty. -/
theorem spCostToGo_eq_spBranchCost (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T N : ℕ} {ts : List ℕ} (hlt : ts.length < N) (hne : nextCandidates T N ts ≠ []) (ω : Ω) :
    spCostToGo μ y z T N ts ω = spBranchCost μ y z T N ts (spNextTime μ y z T N ts ω) ω := by
  rw [spCostToGo_of_lt μ y z hlt hne, spNextTime_def,
    ite_eq_right (not_le_of_gt hlt), dite_eq_right hne]

/-- Optimality of `spCostToGo`: bounded above by `spBranchCost` at every candidate time `s`. -/
theorem spCostToGo_le_spBranchCost (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T N : ℕ} {ts : List ℕ} {s : ℕ} (hs : s ∈ nextCandidates T N ts) (ω : Ω) :
    spCostToGo μ y z T N ts ω ≤ spBranchCost μ y z T N ts s ω := by
  have hlt : ts.length < N := ((mem_nextCandidates_iff T N ts s).mp hs).1
  have hne : nextCandidates T N ts ≠ [] := List.ne_nil_of_mem hs
  rw [spCostToGo_of_lt μ y z hlt hne ω]
  exact listArgmin_le hne (fun s' ↦ spBranchCost μ y z T N ts s' ω) hs

/-- For an extendable prefix with `ts.length < N`, `spNextTime` belongs to `nextCandidates`. -/
theorem spNextTime_mem (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T N : ℕ} {ts : List ℕ} (hts : IsExtendablePrefix T N ts) (hlt : ts.length < N) (ω : Ω) :
    spNextTime μ y z T N ts ω ∈ nextCandidates T N ts := by
  have hne : nextCandidates T N ts ≠ [] := nextCandidates_ne_nil hts hlt
  rw [spNextTime_def, ite_eq_right (not_le_of_gt hlt), dite_eq_right hne]
  exact listArgmin_mem hne (fun s' ↦ spBranchCost μ y z T N ts s' ω)

/-- `spBranchCost` is strongly measurable with respect to `obsSigma y ts`. -/
theorem stronglyMeasurable_spBranchCost (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (s : ℕ) :
    StronglyMeasurable[obsSigma y ts] (spBranchCost μ y z T N ts s) :=
  have h1 := stronglyMeasurable_sum_filterErrorVar μ y z (Finset.Ico (prevTime ts) s) ts
  have h2 : StronglyMeasurable[obsSigma y ts]
      (μ[spCostToGo μ y z T N (ts ++ [s]) | obsSigma y ts]) := stronglyMeasurable_condExp
  h1.add h2

/-- `spCostToGo` is strongly measurable with respect to `obsSigma y ts`. -/
theorem stronglyMeasurable_spCostToGo (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) :
    StronglyMeasurable[obsSigma y ts] (spCostToGo μ y z T N ts) := by
  by_cases hle : N ≤ ts.length
  · rw [show spCostToGo μ y z T N ts = _ from funext fun ω ↦ spCostToGo_of_le μ y z hle ω]
    exact stronglyMeasurable_sum_filterErrorVar μ y z (Finset.Icc (prevTime ts) T) ts
  · have hlt : ts.length < N := Nat.lt_of_not_ge hle
    by_cases hne : nextCandidates T N ts = []
    · rw [show spCostToGo μ y z T N ts = fun _ ↦ 0 from
        funext fun ω ↦ spCostToGo_of_lt_eq_zero μ y z hlt hne ω]
      exact stronglyMeasurable_const
    · rw [show spCostToGo μ y z T N ts = _ from funext fun ω ↦ spCostToGo_of_lt μ y z hlt hne ω]
      exact @stronglyMeasurable_eval_listArgmin ℕ Ω ℝ (obsSigma y ts) _ _ hne _
        (fun s' _ ↦ (stronglyMeasurable_spBranchCost μ y z T N ts s').measurable) _
        (fun s' _ ↦ stronglyMeasurable_spBranchCost μ y z T N ts s')

/-- `spNextTime` is measurable with respect to `obsSigma y ts`. -/
theorem measurable_spNextTime (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) :
    Measurable[obsSigma y ts] (spNextTime μ y z T N ts) := by
  by_cases hle : N ≤ ts.length
  · rw [show spNextTime μ y z T N ts = fun _ ↦ 0 from funext fun ω ↦ by simp [spNextTime_def, hle]]
    exact measurable_const
  · by_cases hne : nextCandidates T N ts = []
    · rw [show spNextTime μ y z T N ts = fun _ ↦ 0 from
        funext fun ω ↦ by simp [spNextTime_def, hle, hne]]
      exact measurable_const
    · rw [show spNextTime μ y z T N ts = fun ω ↦
          listArgmin (nextCandidates T N ts) hne (fun s' ↦ spBranchCost μ y z T N ts s' ω) from
        funext fun ω ↦ by simp only [spNextTime_def, ite_eq_right hle, dite_eq_right hne]]
      exact @measurable_listArgmin ℕ Ω _ (obsSigma y ts) _ hne _
        fun s' _ ↦ (stronglyMeasurable_spBranchCost μ y z T N ts s').measurable

/-- `spBranchCost` is $\mu$-integrable for every candidate time `s`. -/
theorem integrable_spBranchCost (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (s : ℕ) :
    Integrable (spBranchCost μ y z T N ts s) μ :=
  (integrable_sum_filterErrorVar μ y z (Finset.Ico (prevTime ts) s) ts).add integrable_condExp

/-- `spCostToGo` is $\mu$-integrable when all observations in `ts` are measurable. -/
theorem integrable_spCostToGo {μ : Measure Ω} {y : ℕ → Ω → Y} (z : ℕ → Ω → Z)
    (T N : ℕ) {ts : List ℕ} (hy : ∀ s ∈ ts, Measurable (y s)) :
    Integrable (spCostToGo μ y z T N ts) μ := by
  by_cases hle : N ≤ ts.length
  · rw [show spCostToGo μ y z T N ts = _ from funext fun ω ↦ spCostToGo_of_le μ y z hle ω]
    exact integrable_sum_filterErrorVar μ y z (Finset.Icc (prevTime ts) T) ts
  · have hlt : ts.length < N := Nat.lt_of_not_ge hle
    by_cases hne : nextCandidates T N ts = []
    · rw [show spCostToGo μ y z T N ts = fun _ ↦ 0 from
        funext fun ω ↦ spCostToGo_of_lt_eq_zero μ y z hlt hne ω]
      exact integrable_zero _ _ _
    · have hsm : AEStronglyMeasurable (spCostToGo μ y z T N ts) μ :=
        (stronglyMeasurable_of_obsSigma_le
          (stronglyMeasurable_spCostToGo μ y z T N ts) hy).aestronglyMeasurable
      have hdom : Integrable (fun ω ↦
          ∑ s ∈ (nextCandidates T N ts).toFinset, ‖spBranchCost μ y z T N ts s ω‖) μ :=
        integrable_finsetSum _ fun s _ ↦ (integrable_spBranchCost μ y z T N ts s).norm
      refine hdom.mono' hsm (Eventually.of_forall fun ω ↦ ?_)
      rw [spCostToGo_eq_spBranchCost μ y z hlt hne ω]
      have hmem : spNextTime μ y z T N ts ω ∈ (nextCandidates T N ts).toFinset := by
        rw [List.mem_toFinset, spNextTime_def, ite_eq_right (not_le_of_gt hlt), dite_eq_right hne]
        exact listArgmin_mem hne _
      exact Finset.single_le_sum (fun s _ ↦ norm_nonneg (spBranchCost μ y z T N ts s ω)) hmem

/-- At the empty prefix, `spCostToGo` is deterministic (constant in `ω`). -/
theorem spCostToGo_nil_const (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ω₁ ω₂ : Ω) :
    spCostToGo μ y z T N [] ω₁ = spCostToGo μ y z T N [] ω₂ :=
  eq_of_stronglyMeasurable_bot (obsSigma_nil y ▸ stronglyMeasurable_spCostToGo μ y z T N []) ω₁ ω₂

/-- On a probability space, `spCostToGo` at `[]` equals its own expectation. -/
theorem spCostToGo_nil_eq_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : ℕ → Ω → Y) (z : ℕ → Ω → Z) (T N : ℕ) (ω : Ω) :
    spCostToGo μ y z T N [] ω = ∫ ω', spCostToGo μ y z T N [] ω' ∂μ :=
  eq_integral_of_stronglyMeasurable_bot
    (obsSigma_nil y ▸ stronglyMeasurable_spCostToGo μ y z T N []) ω

end StochasticProgram

/-! ### Offline and online programs -/

section OfflineOnline

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Expected cumulative error variance of an offline measurement schedule `sch`. -/
noncomputable def offlineScheduleCost (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T : ℕ) (sch : List ℕ) : ℝ :=
  ∫ ω, (∑ t ∈ Finset.Icc 0 T, filterErrorVar μ y z t sch ω) ∂μ

/-- Definitional unfolding of `offlineScheduleCost`. -/
lemma offlineScheduleCost_def (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T : ℕ) (sch : List ℕ) :
    offlineScheduleCost μ y z T sch =
      ∫ ω, (∑ t ∈ Finset.Icc 0 T, filterErrorVar μ y z t sch ω) ∂μ := rfl

/-- Optimal offline measurement schedule minimizing `offlineScheduleCost` over all admissible
schedules of length `N` in `{0, ..., T}` (defaulting to `[]` when infeasible). -/
noncomputable def offlineOptimalSchedule (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) : List ℕ :=
  if hne : continuationsList T N [] = [] then []
  else listArgmin (continuationsList T N []) hne (offlineScheduleCost μ y z T)

/-- Definitional unfolding of `offlineOptimalSchedule`. -/
lemma offlineOptimalSchedule_def (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) :
    offlineOptimalSchedule μ y z T N =
      if hne : continuationsList T N [] = [] then []
      else listArgmin (continuationsList T N []) hne (offlineScheduleCost μ y z T) := rfl

/-- Optimal offline expected MSE value $J_0(\emptyset; \emptyset)$ (defaulting to `0` when
infeasible). -/
noncomputable def offlineOptimalValue (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) : ℝ :=
  if continuationsList T N [] = [] then 0
  else offlineScheduleCost μ y z T (offlineOptimalSchedule μ y z T N)

/-- Definitional unfolding of `offlineOptimalValue`. -/
lemma offlineOptimalValue_def (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) :
    offlineOptimalValue μ y z T N =
      if continuationsList T N [] = [] then 0
      else offlineScheduleCost μ y z T (offlineOptimalSchedule μ y z T N) := rfl

/-- When `N ≤ T + 1`, `offlineOptimalSchedule` is an admissible schedule. -/
theorem offlineOptimalSchedule_isAdmissibleSchedule (μ : Measure Ω) (y : ℕ → Ω → Y)
    (z : ℕ → Ω → Z) {T N : ℕ} (hNT : N ≤ T + 1) :
    IsAdmissibleSchedule T N (offlineOptimalSchedule μ y z T N) := by
  have hne : continuationsList T N [] ≠ [] :=
    continuationsList_ne_nil (isExtendablePrefix_nil hNT)
  rw [offlineOptimalSchedule_def, dite_eq_right hne]
  exact (mem_continuationsList_nil_iff T N _).mp (listArgmin_mem hne _)

/-- `offlineOptimalValue` is bounded above by the cost of every admissible schedule. -/
theorem offlineOptimalValue_le (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T N : ℕ} {sch : List ℕ} (hsch : IsAdmissibleSchedule T N sch) :
    offlineOptimalValue μ y z T N ≤ offlineScheduleCost μ y z T sch := by
  have hmem : sch ∈ continuationsList T N [] := (mem_continuationsList_nil_iff T N sch).mpr hsch
  have hne : continuationsList T N [] ≠ [] := List.ne_nil_of_mem hmem
  rw [offlineOptimalValue_def, ite_eq_right hne, offlineOptimalSchedule_def, dite_eq_right hne]
  exact listArgmin_le hne (offlineScheduleCost μ y z T) hmem

/-- Conditional remaining cost-to-go given prefix `ts` and fixed future continuation `ext`. -/
noncomputable def onlineCandidateCost (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T : ℕ) (ts ext : List ℕ) : Ω → ℝ :=
  μ[fun ω ↦ ∑ t ∈ Finset.Icc (prevTime ts) T, filterErrorVar μ y z t (ts ++ ext) ω |
    obsSigma y ts]

/-- Definitional unfolding of `onlineCandidateCost`. -/
lemma onlineCandidateCost_def (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T : ℕ) (ts ext : List ℕ) :
    onlineCandidateCost μ y z T ts ext =
      μ[fun ω ↦ ∑ t ∈ Finset.Icc (prevTime ts) T, filterErrorVar μ y z t (ts ++ ext) ω |
        obsSigma y ts] := rfl

/-- Optimal continuation schedule chosen by the $(j+1)$-th online program given prefix `ts`. -/
noncomputable def onlineOptimalExt (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (ω : Ω) : List ℕ :=
  if hne : continuationsList T N ts = [] then []
  else listArgmin (continuationsList T N ts) hne (fun ext ↦ onlineCandidateCost μ y z T ts ext ω)

/-- Definitional unfolding of `onlineOptimalExt`. -/
lemma onlineOptimalExt_def (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (ω : Ω) :
    onlineOptimalExt μ y z T N ts ω =
      if hne : continuationsList T N ts = [] then []
      else listArgmin (continuationsList T N ts) hne
        (fun ext ↦ onlineCandidateCost μ y z T ts ext ω) := rfl

/-- Online program value function $J_j(t_{1:j}; y(t_{1:j}))$ from prefix `ts`. -/
noncomputable def onlineCostToGo (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (ω : Ω) : ℝ :=
  if continuationsList T N ts = [] then 0
  else onlineCandidateCost μ y z T ts (onlineOptimalExt μ y z T N ts ω) ω

/-- Definitional unfolding of `onlineCostToGo`. -/
lemma onlineCostToGo_def (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (ω : Ω) :
    onlineCostToGo μ y z T N ts ω =
      if continuationsList T N ts = [] then 0
      else onlineCandidateCost μ y z T ts (onlineOptimalExt μ y z T N ts ω) ω := rfl

/-- Next measurement time $t_{j+1}^o$ selected by the online filter given prefix `ts`. -/
noncomputable def onlineNextTime (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (ω : Ω) : ℕ :=
  (onlineOptimalExt μ y z T N ts ω).headD 0

/-- Definitional unfolding of `onlineNextTime`. -/
lemma onlineNextTime_def (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (ω : Ω) :
    onlineNextTime μ y z T N ts ω = (onlineOptimalExt μ y z T N ts ω).headD 0 := rfl

/-- Terminal value of `onlineCostToGo` when `N ≤ ts.length` (assuming `IsFiniteMeasure μ` and
measurable past observations). -/
theorem onlineCostToGo_of_le {μ : Measure Ω} [IsFiniteMeasure μ] {y : ℕ → Ω → Y}
    (z : ℕ → Ω → Z) {T N : ℕ} {ts : List ℕ} (hle : N ≤ ts.length)
    (hy : ∀ s ∈ ts, Measurable (y s)) (ω : Ω) :
    onlineCostToGo μ y z T N ts ω =
      ∑ t ∈ Finset.Icc (prevTime ts) T, filterErrorVar μ y z t ts ω := by
  have hlist : continuationsList T N ts = [[]] := continuationsList_of_le hle
  have hne : continuationsList T N ts ≠ [] := by rw [hlist]; simp
  have hext : onlineOptimalExt μ y z T N ts ω = [] := by
    rw [onlineOptimalExt_def, dite_eq_right hne]; simp [hlist]
  rw [onlineCostToGo_def, ite_eq_right hne, hext, onlineCandidateCost_def, List.append_nil,
    condExp_of_stronglyMeasurable (obsSigma_le hy)
      (stronglyMeasurable_sum_filterErrorVar μ y z (Finset.Icc (prevTime ts) T) ts)
      (integrable_sum_filterErrorVar μ y z (Finset.Icc (prevTime ts) T) ts)]

/-- Optimality of `onlineCostToGo`: bounded above by `onlineCandidateCost` for every continuation
in `continuationsList T N ts`. -/
theorem onlineCostToGo_le_onlineCandidateCost (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T N : ℕ} {ts ext : List ℕ} (hext : ext ∈ continuationsList T N ts) (ω : Ω) :
    onlineCostToGo μ y z T N ts ω ≤ onlineCandidateCost μ y z T ts ext ω := by
  have hne : continuationsList T N ts ≠ [] := List.ne_nil_of_mem hext
  rw [onlineCostToGo_def, ite_eq_right hne, onlineOptimalExt_def, dite_eq_right hne]
  exact listArgmin_le hne (fun ext' ↦ onlineCandidateCost μ y z T ts ext' ω) hext

/-- `onlineCandidateCost` is strongly measurable with respect to `obsSigma y ts`. -/
theorem stronglyMeasurable_onlineCandidateCost (μ : Measure Ω) (y : ℕ → Ω → Y)
    (z : ℕ → Ω → Z) (T : ℕ) (ts ext : List ℕ) :
    StronglyMeasurable[obsSigma y ts] (onlineCandidateCost μ y z T ts ext) :=
  stronglyMeasurable_condExp

/-- `onlineCostToGo` is strongly measurable with respect to `obsSigma y ts`. -/
theorem stronglyMeasurable_onlineCostToGo (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) :
    StronglyMeasurable[obsSigma y ts] (onlineCostToGo μ y z T N ts) := by
  by_cases hne : continuationsList T N ts = []
  · rw [show onlineCostToGo μ y z T N ts = fun _ ↦ 0 from
      funext fun ω ↦ by simp [onlineCostToGo_def, hne]]
    exact stronglyMeasurable_const
  · rw [show onlineCostToGo μ y z T N ts = fun ω ↦ onlineCandidateCost μ y z T ts
        (listArgmin (continuationsList T N ts) hne
          (fun ext ↦ onlineCandidateCost μ y z T ts ext ω)) ω from
      funext fun ω ↦ by simp only [onlineCostToGo_def, onlineOptimalExt_def,
        ite_eq_right hne, dite_eq_right hne]]
    exact @stronglyMeasurable_eval_listArgmin (List ℕ) Ω ℝ (obsSigma y ts) _ _ hne _
      (fun ext _ ↦ (stronglyMeasurable_onlineCandidateCost μ y z T ts ext).measurable) _
      (fun ext _ ↦ stronglyMeasurable_onlineCandidateCost μ y z T ts ext)

/-- `onlineNextTime` is measurable with respect to `obsSigma y ts`. -/
theorem measurable_onlineNextTime (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) :
    Measurable[obsSigma y ts] (onlineNextTime μ y z T N ts) := by
  let mList : MeasurableSpace (List ℕ) := ⊤
  have hExt : @Measurable Ω (List ℕ) (obsSigma y ts) mList (onlineOptimalExt μ y z T N ts) := by
    by_cases hne : continuationsList T N ts = []
    · rw [show onlineOptimalExt μ y z T N ts = fun _ ↦ [] from
        funext fun ω ↦ by simp [onlineOptimalExt_def, hne]]
      exact measurable_const
    · rw [show onlineOptimalExt μ y z T N ts = fun ω ↦ listArgmin (continuationsList T N ts) hne
          (fun ext ↦ onlineCandidateCost μ y z T ts ext ω) from
        funext fun ω ↦ by simp only [onlineOptimalExt_def, dite_eq_right hne]]
      exact @measurable_listArgmin (List ℕ) Ω mList (obsSigma y ts) _ hne _
        fun ext _ ↦ (stronglyMeasurable_onlineCandidateCost μ y z T ts ext).measurable
  exact (@measurable_from_top (List ℕ) ℕ _ (fun l : List ℕ ↦ l.headD 0)).comp hExt

/-- For an extendable prefix `ts`, `onlineOptimalExt` belongs to `continuationsList T N ts`. -/
theorem onlineOptimalExt_mem (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T N : ℕ} {ts : List ℕ} (hts : IsExtendablePrefix T N ts) (ω : Ω) :
    onlineOptimalExt μ y z T N ts ω ∈ continuationsList T N ts := by
  have hne : continuationsList T N ts ≠ [] := continuationsList_ne_nil hts
  rw [onlineOptimalExt_def, dite_eq_right hne]
  exact listArgmin_mem hne _

private lemma onlineOptimalExt_eq_cons {μ : Measure Ω} {y : ℕ → Ω → Y} {z : ℕ → Ω → Z}
    {T N : ℕ} {ts : List ℕ} (hts : IsExtendablePrefix T N ts) (hlt : ts.length < N) (ω : Ω) :
    ∃ ext' ∈ continuationsList T N (ts ++ [onlineNextTime μ y z T N ts ω]),
      onlineNextTime μ y z T N ts ω ∈ nextCandidates T N ts ∧
      onlineOptimalExt μ y z T N ts ω = onlineNextTime μ y z T N ts ω :: ext' := by
  have hmem := onlineOptimalExt_mem μ y z hts ω
  rw [continuationsList_of_lt hlt, List.mem_flatMap] at hmem
  obtain ⟨s, hs, hmem'⟩ := hmem
  rw [List.mem_map] at hmem'
  obtain ⟨ext', hext', hEq⟩ := hmem'
  have hhead : onlineNextTime μ y z T N ts ω = s := by
    rw [onlineNextTime_def, ← hEq, List.headD_cons]
  rw [hhead]
  exact ⟨ext', hext', hs, hEq.symm⟩

/-- For an extendable prefix with `ts.length < N`, `onlineNextTime` belongs to
`nextCandidates T N ts`. -/
theorem onlineNextTime_mem_nextCandidates (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T N : ℕ} {ts : List ℕ} (hts : IsExtendablePrefix T N ts) (hlt : ts.length < N) (ω : Ω) :
    onlineNextTime μ y z T N ts ω ∈ nextCandidates T N ts :=
  (onlineOptimalExt_eq_cons hts hlt ω).choose_spec.2.1

private lemma onlineNextTime_le (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T N : ℕ} {ts : List ℕ} (hlt : ts.length < N) (ω : Ω) :
    onlineNextTime μ y z T N ts ω ≤ T := by
  by_cases hne : continuationsList T N ts = []
  · simp [onlineNextTime_def, onlineOptimalExt_def, hne]
  · have hmem : onlineOptimalExt μ y z T N ts ω ∈ continuationsList T N ts := by
      rw [onlineOptimalExt_def, dite_eq_right hne]; exact listArgmin_mem hne _
    rw [continuationsList_of_lt hlt, List.mem_flatMap] at hmem
    obtain ⟨s, hs, hmem'⟩ := hmem; rw [List.mem_map] at hmem'
    obtain ⟨ext', _, hEq⟩ := hmem'
    rw [onlineNextTime_def, ← hEq, List.headD_cons]
    have hcand := (mem_nextCandidates_iff T N ts s).mp hs; omega

/-- `onlineCostToGo` is $\mu$-integrable when all observations in `ts` are measurable. -/
theorem integrable_onlineCostToGo {μ : Measure Ω} {y : ℕ → Ω → Y} (z : ℕ → Ω → Z)
    (T N : ℕ) {ts : List ℕ} (hy : ∀ s ∈ ts, Measurable (y s)) :
    Integrable (onlineCostToGo μ y z T N ts) μ := by
  by_cases hne : continuationsList T N ts = []
  · rw [show onlineCostToGo μ y z T N ts = fun _ ↦ 0 from
      funext fun ω ↦ by simp [onlineCostToGo_def, hne]]
    exact integrable_zero _ _ _
  · have hsm : AEStronglyMeasurable (onlineCostToGo μ y z T N ts) μ :=
      (stronglyMeasurable_of_obsSigma_le
        (stronglyMeasurable_onlineCostToGo μ y z T N ts) hy).aestronglyMeasurable
    have hdom : Integrable (fun ω ↦
        ∑ ext ∈ (continuationsList T N ts).toFinset,
          ‖onlineCandidateCost μ y z T ts ext ω‖) μ :=
      integrable_finsetSum _ fun ext _ ↦ (integrable_condExp : Integrable _ μ).norm
    refine hdom.mono' hsm (Eventually.of_forall fun ω ↦ ?_)
    rw [onlineCostToGo_def, ite_eq_right hne]
    have hmem : onlineOptimalExt μ y z T N ts ω ∈ (continuationsList T N ts).toFinset := by
      rw [List.mem_toFinset, onlineOptimalExt_def, dite_eq_right hne]; exact listArgmin_mem hne _
    exact Finset.single_le_sum (fun ext _ ↦ norm_nonneg (onlineCandidateCost μ y z T ts ext ω)) hmem

/-- On a probability space, `onlineCandidateCost` from `[]` equals `offlineScheduleCost`. -/
theorem onlineCandidateCost_nil (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : ℕ → Ω → Y) (z : ℕ → Ω → Z) (T : ℕ) (ext : List ℕ) (ω : Ω) :
    onlineCandidateCost μ y z T [] ext ω = offlineScheduleCost μ y z T ext := by
  rw [onlineCandidateCost_def, obsSigma_nil, condExp_bot, offlineScheduleCost_def]; simp

/-- At the empty prefix `ts = []`, the online optimal continuation equals the offline optimal
schedule. -/
theorem onlineOptimalExt_nil (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : ℕ → Ω → Y) (z : ℕ → Ω → Z) (T N : ℕ) (ω : Ω) :
    onlineOptimalExt μ y z T N [] ω = offlineOptimalSchedule μ y z T N := by
  rw [onlineOptimalExt_def, offlineOptimalSchedule_def]
  split_ifs with hne
  · rfl
  · exact listArgmin_congr hne fun ext _ ↦ onlineCandidateCost_nil μ y z T ext ω

/-- At the empty prefix `ts = []`, the online value equals `offlineOptimalValue`. -/
theorem onlineCostToGo_nil (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : ℕ → Ω → Y) (z : ℕ → Ω → Z) (T N : ℕ) (ω : Ω) :
    onlineCostToGo μ y z T N [] ω = offlineOptimalValue μ y z T N := by
  rw [onlineCostToGo_def, offlineOptimalValue_def]
  split_ifs with hne
  · rfl
  · rw [onlineOptimalExt_nil, onlineCandidateCost_nil]

/-- At the empty prefix `ts = []`, the first online measurement time equals the first offline
optimal measurement time. -/
theorem onlineNextTime_nil (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : ℕ → Ω → Y) (z : ℕ → Ω → Z) (T N : ℕ) (ω : Ω) :
    onlineNextTime μ y z T N [] ω = (offlineOptimalSchedule μ y z T N).headD 0 := by
  rw [onlineNextTime_def, onlineOptimalExt_nil]

end OfflineOnline

/-! ### Online policy cost-to-go -/

section OnlinePolicy

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Remaining cost-to-go $F_j(t_{1:j}; y(t_{1:j}))$ incurred by executing the online policy from
prefix `ts`. -/
noncomputable def onlinePolicyCostToGo (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (ω : Ω) : ℝ :=
  if N ≤ ts.length then
    ∑ t ∈ Finset.Icc (prevTime ts) T, filterErrorVar μ y z t ts ω
  else if nextCandidates T N ts = [] then
    0
  else
    let tNext := onlineNextTime μ y z T N ts
    (∑ t ∈ Finset.Ico (prevTime ts) (tNext ω), filterErrorVar μ y z t ts ω) +
      μ[fun ω' ↦ onlinePolicyCostToGo μ y z T N (ts ++ [tNext ω']) ω' | obsSigma y ts] ω
termination_by N - ts.length
decreasing_by simp only [List.length_append, List.length_singleton]; omega

/-- Online policy cost-to-go along a fixed next measurement time `s` given prefix `ts`. -/
noncomputable def onlinePolicyBranchCost (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (s : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t ts ω) +
    μ[onlinePolicyCostToGo μ y z T N (ts ++ [s]) | obsSigma y ts] ω

/-- Definitional unfolding of `onlinePolicyBranchCost`. -/
lemma onlinePolicyBranchCost_def (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ts : List ℕ) (s : ℕ) (ω : Ω) :
    onlinePolicyBranchCost μ y z T N ts s ω =
      (∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t ts ω) +
        μ[onlinePolicyCostToGo μ y z T N (ts ++ [s]) | obsSigma y ts] ω := rfl

/-- Terminal condition of `onlinePolicyCostToGo` when `N ≤ ts.length`. -/
theorem onlinePolicyCostToGo_of_le (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T N : ℕ} {ts : List ℕ} (h : N ≤ ts.length) (ω : Ω) :
    onlinePolicyCostToGo μ y z T N ts ω =
      ∑ t ∈ Finset.Icc (prevTime ts) T, filterErrorVar μ y z t ts ω := by
  rw [onlinePolicyCostToGo, ite_eq_left h]

/-- Recursive step of `onlinePolicyCostToGo` when `ts.length < N` and candidates are nonempty. -/
theorem onlinePolicyCostToGo_of_lt (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    {T N : ℕ} {ts : List ℕ} (hlt : ts.length < N) (hne : nextCandidates T N ts ≠ []) (ω : Ω) :
    onlinePolicyCostToGo μ y z T N ts ω =
      (∑ t ∈ Finset.Ico (prevTime ts) (onlineNextTime μ y z T N ts ω),
        filterErrorVar μ y z t ts ω) +
        μ[fun ω' ↦ onlinePolicyCostToGo μ y z T N (ts ++ [onlineNextTime μ y z T N ts ω']) ω' |
          obsSigma y ts] ω := by
  rw [onlinePolicyCostToGo, ite_eq_right (not_le_of_gt hlt), ite_eq_right hne]

private lemma onlinePolicyCostToGo_of_lt_eq_zero (μ : Measure Ω) (y : ℕ → Ω → Y)
    (z : ℕ → Ω → Z) {T N : ℕ} {ts : List ℕ} (hlt : ts.length < N)
    (hemp : nextCandidates T N ts = []) (ω : Ω) :
    onlinePolicyCostToGo μ y z T N ts ω = 0 := by
  rw [onlinePolicyCostToGo, ite_eq_right (not_le_of_gt hlt), ite_eq_left hemp]

private lemma stronglyMeasurable_onlinePrefixSum (μ : Measure Ω) (y : ℕ → Ω → Y)
    (z : ℕ → Ω → Z) (T : ℕ) {N : ℕ} {ts : List ℕ} (hlt : ts.length < N) :
    StronglyMeasurable[obsSigma y ts]
      (fun ω ↦ ∑ t ∈ Finset.Ico (prevTime ts) (onlineNextTime μ y z T N ts ω),
        filterErrorVar μ y z t ts ω) := by
  have hEq : (fun ω ↦ ∑ t ∈ Finset.Ico (prevTime ts) (onlineNextTime μ y z T N ts ω),
        filterErrorVar μ y z t ts ω) =
      fun ω ↦ ∑ s ∈ Finset.range (T + 1),
        ({ω' | onlineNextTime μ y z T N ts ω' = s}.indicator
          (fun ω' ↦ ∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t ts ω')) ω :=
    funext fun ω ↦ (sum_indicator_eq_eval (Finset.range (T + 1)) (onlineNextTime μ y z T N ts)
      (fun ω' ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (onlineNextTime_le μ y z hlt ω')))
      (fun s ω' ↦ ∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t ts ω') ω).symm
  rw [hEq]
  refine Finset.stronglyMeasurable_fun_sum (Finset.range (T + 1)) fun s _ ↦ ?_
  have hset : MeasurableSet[obsSigma y ts] {ω' | onlineNextTime μ y z T N ts ω' = s} :=
    (measurable_onlineNextTime μ y z T N ts) (measurableSet_singleton s)
  exact (stronglyMeasurable_sum_filterErrorVar μ y z
    (Finset.Ico (prevTime ts) s) ts).indicator hset

/-- `onlinePolicyCostToGo` is strongly measurable with respect to `obsSigma y ts`. -/
theorem stronglyMeasurable_onlinePolicyCostToGo (μ : Measure Ω) (y : ℕ → Ω → Y)
    (z : ℕ → Ω → Z) (T N : ℕ) (ts : List ℕ) :
    StronglyMeasurable[obsSigma y ts] (onlinePolicyCostToGo μ y z T N ts) := by
  by_cases hle : N ≤ ts.length
  · rw [show onlinePolicyCostToGo μ y z T N ts = _ from
      funext fun ω ↦ onlinePolicyCostToGo_of_le μ y z hle ω]
    exact stronglyMeasurable_sum_filterErrorVar μ y z (Finset.Icc (prevTime ts) T) ts
  · have hlt : ts.length < N := Nat.lt_of_not_ge hle
    by_cases hne : nextCandidates T N ts = []
    · rw [show onlinePolicyCostToGo μ y z T N ts = fun _ ↦ 0 from
        funext fun ω ↦ onlinePolicyCostToGo_of_lt_eq_zero μ y z hlt hne ω]
      exact stronglyMeasurable_const
    · rw [show onlinePolicyCostToGo μ y z T N ts = _ from
        funext fun ω ↦ onlinePolicyCostToGo_of_lt μ y z hlt hne ω]
      exact (stronglyMeasurable_onlinePrefixSum μ y z T hlt).add stronglyMeasurable_condExp

/-- `onlinePolicyCostToGo` is $\mu$-integrable when all observations in `ts` are measurable. -/
theorem integrable_onlinePolicyCostToGo {μ : Measure Ω} {y : ℕ → Ω → Y} (z : ℕ → Ω → Z)
    (T N : ℕ) {ts : List ℕ} (hy : ∀ s ∈ ts, Measurable (y s)) :
    Integrable (onlinePolicyCostToGo μ y z T N ts) μ := by
  by_cases hle : N ≤ ts.length
  · rw [show onlinePolicyCostToGo μ y z T N ts = _ from
      funext fun ω ↦ onlinePolicyCostToGo_of_le μ y z hle ω]
    exact integrable_sum_filterErrorVar μ y z (Finset.Icc (prevTime ts) T) ts
  · have hlt : ts.length < N := Nat.lt_of_not_ge hle
    by_cases hne : nextCandidates T N ts = []
    · rw [show onlinePolicyCostToGo μ y z T N ts = fun _ ↦ 0 from
        funext fun ω ↦ onlinePolicyCostToGo_of_lt_eq_zero μ y z hlt hne ω]
      exact integrable_zero _ _ _
    · rw [show onlinePolicyCostToGo μ y z T N ts = _ from
        funext fun ω ↦ onlinePolicyCostToGo_of_lt μ y z hlt hne ω]
      refine Integrable.add ?_ integrable_condExp
      have hdom := integrable_sum_norm_filterErrorVar μ y z (Finset.Icc 0 T) ts
      have hsm : AEStronglyMeasurable
          (fun ω ↦ ∑ t ∈ Finset.Ico (prevTime ts) (onlineNextTime μ y z T N ts ω),
            filterErrorVar μ y z t ts ω) μ :=
        (stronglyMeasurable_of_obsSigma_le
          (stronglyMeasurable_onlinePrefixSum μ y z T hlt) hy).aestronglyMeasurable
      refine hdom.mono' hsm (Eventually.of_forall fun ω ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦
        norm_nonneg _)
      intro t ht
      rw [Finset.mem_Ico] at ht; rw [Finset.mem_Icc]
      exact ⟨Nat.zero_le t, (ht.2.trans_le (onlineNextTime_le μ y z hlt ω)).le⟩

/-- Decomposition of the online policy conditional expectation via `condExp_indicator` over
candidate times `nextCandidates T N ts`. -/
theorem onlinePolicyCostToGo_ae_eq_branch {μ : Measure Ω} {y : ℕ → Ω → Y} (z : ℕ → Ω → Z)
    {T N : ℕ} {ts : List ℕ} (hy : ∀ t ≤ T, Measurable (y t))
    (hts : IsExtendablePrefix T N ts) (hlt : ts.length < N) :
    onlinePolicyCostToGo μ y z T N ts =ᵐ[μ]
      fun ω ↦ onlinePolicyBranchCost μ y z T N ts (onlineNextTime μ y z T N ts ω) ω := by
  have hne : nextCandidates T N ts ≠ [] := nextCandidates_ne_nil hts hlt
  let tNext := onlineNextTime μ y z T N ts
  let C : Finset ℕ := (nextCandidates T N ts).toFinset
  let A : ℕ → Set Ω := fun s ↦ {ω' | tNext ω' = s}
  have htNext_mem : ∀ ω', tNext ω' ∈ C := fun ω' ↦
    List.mem_toFinset.mpr (onlineNextTime_mem_nextCandidates μ y z hts hlt ω')
  have hA_meas : ∀ s, MeasurableSet[obsSigma y ts] (A s) := fun s ↦
    (measurable_onlineNextTime μ y z T N ts) (measurableSet_singleton s)
  have hm_ts : obsSigma y ts ≤ ‹MeasurableSpace Ω› :=
    obsSigma_le fun r hr ↦ hy r (hts.isAdmissiblePrefix.2.2 r hr)
  have hpoint : (fun ω' ↦ onlinePolicyCostToGo μ y z T N (ts ++ [tNext ω']) ω') =
      ∑ s ∈ C, (A s).indicator (onlinePolicyCostToGo μ y z T N (ts ++ [s])) :=
    funext fun ω' ↦ by
      rw [Finset.sum_apply]
      exact (sum_indicator_eq_eval C tNext htNext_mem
        (fun s ↦ onlinePolicyCostToGo μ y z T N (ts ++ [s])) ω').symm
  have hce_sum : μ[fun ω' ↦ onlinePolicyCostToGo μ y z T N (ts ++ [tNext ω']) ω' | obsSigma y ts]
      =ᵐ[μ]
      ∑ s ∈ C, μ[(A s).indicator (onlinePolicyCostToGo μ y z T N (ts ++ [s])) | obsSigma y ts] := by
    rw [hpoint]
    exact condExp_finsetSum (fun s hs ↦ (integrable_onlinePolicyCostToGo z T N
      (measurable_append_of_le_T hy hts (List.mem_toFinset.mp hs))).indicator
      (hm_ts _ (hA_meas s))) (obsSigma y ts)
  have hce_ind :
      (∑ s ∈ C, μ[(A s).indicator (onlinePolicyCostToGo μ y z T N (ts ++ [s])) | obsSigma y ts])
      =ᵐ[μ]
      ∑ s ∈ C, (A s).indicator (μ[onlinePolicyCostToGo μ y z T N (ts ++ [s]) | obsSigma y ts]) :=
    ae_eq_finsetSum C fun s hs ↦ condExp_indicator (integrable_onlinePolicyCostToGo z T N
      (measurable_append_of_le_T hy hts (List.mem_toFinset.mp hs))) (hA_meas s)
  have hcond : μ[fun ω' ↦ onlinePolicyCostToGo μ y z T N (ts ++ [tNext ω']) ω' | obsSigma y ts]
      =ᵐ[μ] fun ω ↦ μ[onlinePolicyCostToGo μ y z T N (ts ++ [tNext ω]) | obsSigma y ts] ω :=
    hce_sum.trans (hce_ind.trans (Eventually.of_forall fun ω ↦ by
      rw [Finset.sum_apply]
      exact sum_indicator_eq_eval C tNext htNext_mem
        (fun s ↦ μ[onlinePolicyCostToGo μ y z T N (ts ++ [s]) | obsSigma y ts]) ω))
  filter_upwards [hcond] with ω hω
  rw [onlinePolicyCostToGo_of_lt μ y z hlt hne ω, onlinePolicyBranchCost_def, hω]

/-- At the empty prefix, `onlinePolicyCostToGo` is deterministic (constant in `ω`). -/
theorem onlinePolicyCostToGo_nil_const (μ : Measure Ω) (y : ℕ → Ω → Y) (z : ℕ → Ω → Z)
    (T N : ℕ) (ω₁ ω₂ : Ω) :
    onlinePolicyCostToGo μ y z T N [] ω₁ = onlinePolicyCostToGo μ y z T N [] ω₂ :=
  eq_of_stronglyMeasurable_bot
    (obsSigma_nil y ▸ stronglyMeasurable_onlinePolicyCostToGo μ y z T N []) ω₁ ω₂

/-- On a probability space, `onlinePolicyCostToGo` at `[]` equals its own expectation. -/
theorem onlinePolicyCostToGo_nil_eq_integral (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : ℕ → Ω → Y) (z : ℕ → Ω → Z) (T N : ℕ) (ω : Ω) :
    onlinePolicyCostToGo μ y z T N [] ω = ∫ ω', onlinePolicyCostToGo μ y z T N [] ω' ∂μ :=
  eq_integral_of_stronglyMeasurable_bot
    (obsSigma_nil y ▸ stronglyMeasurable_onlinePolicyCostToGo μ y z T N []) ω

end OnlinePolicy

/-! ### Comparison theorem -/

section ComparisonTheorem

variable {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private lemma spCostToGo_ae_le_onlinePolicyCostToGo_aux {μ : Measure Ω} [IsFiniteMeasure μ]
    {y : ℕ → Ω → Y} (z : ℕ → Ω → Z) {T N : ℕ} (hy : ∀ t ≤ T, Measurable (y t)) :
    ∀ k : ℕ, ∀ ts : List ℕ, N - ts.length = k → IsExtendablePrefix T N ts →
      spCostToGo μ y z T N ts ≤ᵐ[μ] onlinePolicyCostToGo μ y z T N ts
  | 0, ts, hk, _ => by
    have hle : N ≤ ts.length := Nat.le_of_sub_eq_zero hk
    exact Eventually.of_forall fun ω ↦ by
      rw [spCostToGo_of_le μ y z hle ω, onlinePolicyCostToGo_of_le μ y z hle ω]
  | k + 1, ts, hk, hts => by
    have hlt : ts.length < N := by omega
    have hbranch_le : ∀ s ∈ nextCandidates T N ts,
        spBranchCost μ y z T N ts s ≤ᵐ[μ] onlinePolicyBranchCost μ y z T N ts s := by
      intro s hs
      have hts' := isExtendablePrefix_append_of_mem hts hs
      have ih := spCostToGo_ae_le_onlinePolicyCostToGo_aux (μ := μ) z hy k (ts ++ [s])
        (by simp only [List.length_append, List.length_singleton]; omega) hts'
      have hy_s := measurable_append_of_le_T hy hts hs
      filter_upwards [condExp_mono (integrable_spCostToGo z T N hy_s)
        (integrable_onlinePolicyCostToGo z T N hy_s) ih (m := obsSigma y ts)] with ω hω
      simpa [spBranchCost_def, onlinePolicyBranchCost_def] using hω
    have hforall : ∀ᵐ ω ∂μ, ∀ s ∈ (nextCandidates T N ts).toFinset,
        spBranchCost μ y z T N ts s ω ≤ onlinePolicyBranchCost μ y z T N ts s ω :=
      (ae_ball_iff (nextCandidates T N ts).toFinset.countable_toSet).mpr
        fun s hs ↦ hbranch_le s (List.mem_toFinset.mp hs)
    filter_upwards [hforall, onlinePolicyCostToGo_ae_eq_branch (μ := μ) z hy hts hlt] with ω hω hEq
    have hs_mem := onlineNextTime_mem_nextCandidates μ y z hts hlt ω
    calc
      spCostToGo μ y z T N ts ω
          ≤ spBranchCost μ y z T N ts (onlineNextTime μ y z T N ts ω) ω :=
        spCostToGo_le_spBranchCost μ y z hs_mem ω
      _ ≤ onlinePolicyBranchCost μ y z T N ts (onlineNextTime μ y z T N ts ω) ω :=
        hω _ (List.mem_toFinset.mpr hs_mem)
      _ = onlinePolicyCostToGo μ y z T N ts ω := hEq.symm

/-- The stochastic program cost-to-go is $\mu$-a.e. at most the online policy cost-to-go on every
extendable prefix. -/
theorem spCostToGo_ae_le_onlinePolicyCostToGo {μ : Measure Ω} [IsFiniteMeasure μ]
    {y : ℕ → Ω → Y} (z : ℕ → Ω → Z) {T N : ℕ} {ts : List ℕ}
    (hy : ∀ t ≤ T, Measurable (y t)) (hts : IsExtendablePrefix T N ts) :
    spCostToGo μ y z T N ts ≤ᵐ[μ] onlinePolicyCostToGo μ y z T N ts :=
  spCostToGo_ae_le_onlinePolicyCostToGo_aux z hy (N - ts.length) ts rfl hts

private lemma onlinePolicyBranchCost_ae_le_onlineCandidateCost {μ : Measure Ω} [IsFiniteMeasure μ]
    {y : ℕ → Ω → Y} (z : ℕ → Ω → Z) {T N : ℕ} {ts : List ℕ}
    (hy : ∀ t ≤ T, Measurable (y t)) (hts : IsExtendablePrefix T N ts) {s : ℕ}
    (hs : s ∈ nextCandidates T N ts) {ext' : List ℕ}
    (hext' : ext' ∈ continuationsList T N (ts ++ [s]))
    (ih : onlinePolicyCostToGo μ y z T N (ts ++ [s]) ≤ᵐ[μ]
      onlineCostToGo μ y z T N (ts ++ [s])) :
    onlinePolicyBranchCost μ y z T N ts s ≤ᵐ[μ]
      onlineCandidateCost μ y z T ts (s :: ext') := by
  have hy_s := measurable_append_of_le_T hy hts hs
  have hm_ts : obsSigma y ts ≤ ‹MeasurableSpace Ω› :=
    obsSigma_le fun r hr ↦ hy r (hts.isAdmissiblePrefix.2.2 r hr)
  have hce_mono : μ[onlinePolicyCostToGo μ y z T N (ts ++ [s]) | obsSigma y ts] ≤ᵐ[μ]
      μ[onlineCandidateCost μ y z T (ts ++ [s]) ext' | obsSigma y ts] :=
    condExp_mono (integrable_onlinePolicyCostToGo z T N hy_s) integrable_condExp
      (ih.mono fun ω hω ↦ hω.trans (onlineCostToGo_le_onlineCandidateCost μ y z hext' ω))
  have hce_tower : μ[onlineCandidateCost μ y z T (ts ++ [s]) ext' | obsSigma y ts] =ᵐ[μ]
      μ[fun ω ↦ ∑ t ∈ Finset.Icc s T, filterErrorVar μ y z t (ts ++ (s :: ext')) ω |
        obsSigma y ts] := by
    rw [onlineCandidateCost_def, show (fun ω ↦ ∑ t ∈ Finset.Icc (prevTime (ts ++ [s])) T,
        filterErrorVar μ y z t ((ts ++ [s]) ++ ext') ω) = fun ω ↦ ∑ t ∈ Finset.Icc s T,
        filterErrorVar μ y z t (ts ++ (s :: ext')) ω by simp [List.append_assoc]]
    exact condExp_condExp_of_le (obsSigma_le_append_left y ts [s]) (obsSigma_le hy_s)
  have hce_pref : (fun ω ↦ ∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t ts ω) =
      μ[fun ω ↦ ∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t ts ω | obsSigma y ts] :=
    (condExp_of_stronglyMeasurable hm_ts
      (stronglyMeasurable_sum_filterErrorVar μ y z (Finset.Ico (prevTime ts) s) ts)
      (integrable_sum_filterErrorVar μ y z (Finset.Ico (prevTime ts) s) ts)).symm
  have hpw_tail : (s :: ext').Pairwise (· < ·) := (List.pairwise_append.mp
    ((mem_continuationsList_iff (isExtendablePrefix_append_of_mem hts hs).isAdmissiblePrefix
      ext').mp hext' |>.2.1 |> fun h ↦ by simpa [List.append_assoc] using h)).2.1
  have hcaus : (fun ω ↦ ∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t ts ω) =
      fun ω ↦ ∑ t ∈ Finset.Ico (prevTime ts) s,
        filterErrorVar μ y z t (ts ++ (s :: ext')) ω := funext fun ω ↦
    Finset.sum_congr rfl fun t ht ↦ congrArg (· ω) (filterErrorVar_append_of_gt μ y z (ts₁ := ts)
      fun u hu ↦ (List.mem_cons.mp hu).elim (· ▸ (Finset.mem_Ico.mp ht).2)
        fun hu' ↦ (Finset.mem_Ico.mp ht).2.trans ((List.pairwise_cons.mp hpw_tail).1 u hu')).symm
  have hprev_le : prevTime ts ≤ s :=
    prevTime_le_of_nextTimeMin_le ((mem_nextCandidates_iff T N ts s).mp hs).2.1
  have hs_le_T : s ≤ T := by have hc := (mem_nextCandidates_iff T N ts s).mp hs; omega
  have hsplit : (fun ω ↦
        (∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t (ts ++ (s :: ext')) ω) +
        (∑ t ∈ Finset.Icc s T, filterErrorVar μ y z t (ts ++ (s :: ext')) ω)) =
      fun ω ↦ ∑ t ∈ Finset.Icc (prevTime ts) T, filterErrorVar μ y z t (ts ++ (s :: ext')) ω :=
    funext fun ω ↦ by
      rw [← Finset.Ico_succ_right_eq_Icc s T, ← Finset.Ico_succ_right_eq_Icc (prevTime ts) T]
      exact Finset.sum_Ico_consecutive _ hprev_le (Nat.le_succ_of_le hs_le_T)
  have hadd := condExp_add (integrable_sum_filterErrorVar μ y z (Finset.Ico (prevTime ts) s)
      (ts ++ (s :: ext')))
    (integrable_sum_filterErrorVar μ y z (Finset.Icc s T) (ts ++ (s :: ext'))) (obsSigma y ts)
  filter_upwards [hce_mono, hce_tower, hadd] with ω hω1 hω2 hω3
  rw [onlinePolicyBranchCost_def, onlineCandidateCost_def, ← hsplit]
  calc
    (∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t ts ω) +
        μ[onlinePolicyCostToGo μ y z T N (ts ++ [s]) | obsSigma y ts] ω
        ≤ (∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t ts ω) +
          μ[onlineCandidateCost μ y z T (ts ++ [s]) ext' | obsSigma y ts] ω :=
      add_le_add_right hω1 _
    _ = μ[fun ω' ↦ ∑ t ∈ Finset.Ico (prevTime ts) s,
            filterErrorVar μ y z t (ts ++ (s :: ext')) ω' | obsSigma y ts] ω +
          μ[fun ω' ↦ ∑ t ∈ Finset.Icc s T,
            filterErrorVar μ y z t (ts ++ (s :: ext')) ω' | obsSigma y ts] ω := by
      have hce_eq : (fun ω' ↦ ∑ t ∈ Finset.Ico (prevTime ts) s, filterErrorVar μ y z t ts ω') =
          μ[fun ω' ↦ ∑ t ∈ Finset.Ico (prevTime ts) s,
            filterErrorVar μ y z t (ts ++ (s :: ext')) ω' | obsSigma y ts] := by
        rw [← hcaus]; exact hce_pref
      rw [hω2, congrFun hce_eq ω]
    _ = μ[(fun ω' ↦ ∑ t ∈ Finset.Ico (prevTime ts) s,
            filterErrorVar μ y z t (ts ++ (s :: ext')) ω') +
          (fun ω' ↦ ∑ t ∈ Finset.Icc s T,
            filterErrorVar μ y z t (ts ++ (s :: ext')) ω') | obsSigma y ts] ω := hω3.symm

private lemma onlinePolicyCostToGo_ae_le_onlineCostToGo_aux {μ : Measure Ω} [IsFiniteMeasure μ]
    {y : ℕ → Ω → Y} (z : ℕ → Ω → Z) {T N : ℕ} (hy : ∀ t ≤ T, Measurable (y t)) :
    ∀ k : ℕ, ∀ ts : List ℕ, N - ts.length = k → IsExtendablePrefix T N ts →
      onlinePolicyCostToGo μ y z T N ts ≤ᵐ[μ] onlineCostToGo μ y z T N ts
  | 0, ts, hk, hts => by
    have hle : N ≤ ts.length := Nat.le_of_sub_eq_zero hk
    have hy_ts : ∀ r ∈ ts, Measurable (y r) := fun r hr ↦ hy r (hts.isAdmissiblePrefix.2.2 r hr)
    exact Eventually.of_forall fun ω ↦ by
      rw [onlinePolicyCostToGo_of_le μ y z hle ω, onlineCostToGo_of_le z hle hy_ts ω]
  | k + 1, ts, hk, hts => by
    have hlt : ts.length < N := by omega
    have hae_pair : ∀ᵐ ω ∂μ, ∀ s ∈ (nextCandidates T N ts).toFinset,
        ∀ ext' ∈ (continuationsList T N (ts ++ [s])).toFinset,
          onlinePolicyBranchCost μ y z T N ts s ω ≤
            onlineCandidateCost μ y z T ts (s :: ext') ω := by
      refine (ae_ball_iff (nextCandidates T N ts).toFinset.countable_toSet).mpr fun s hs ↦ ?_
      refine (ae_ball_iff (continuationsList T N (ts ++ [s])).toFinset.countable_toSet).mpr
        fun ext' hext' ↦ ?_
      have hts' := isExtendablePrefix_append_of_mem hts (List.mem_toFinset.mp hs)
      have ih := onlinePolicyCostToGo_ae_le_onlineCostToGo_aux (μ := μ) z hy k (ts ++ [s])
        (by simp only [List.length_append, List.length_singleton]; omega) hts'
      exact onlinePolicyBranchCost_ae_le_onlineCandidateCost z hy hts
        (List.mem_toFinset.mp hs) (List.mem_toFinset.mp hext') ih
    have hae_eq := onlinePolicyCostToGo_ae_eq_branch (μ := μ) z hy hts hlt
    have hne_cont : continuationsList T N ts ≠ [] := continuationsList_ne_nil hts
    filter_upwards [hae_pair, hae_eq] with ω hω hEq
    obtain ⟨ext', hext', hs_cand, hopt⟩ :=
      onlineOptimalExt_eq_cons (μ := μ) (y := y) (z := z) hts hlt ω
    calc
      onlinePolicyCostToGo μ y z T N ts ω
          = onlinePolicyBranchCost μ y z T N ts (onlineNextTime μ y z T N ts ω) ω := hEq
      _ ≤ onlineCandidateCost μ y z T ts (onlineNextTime μ y z T N ts ω :: ext') ω :=
          hω _ (List.mem_toFinset.mpr hs_cand) ext' (List.mem_toFinset.mpr hext')
      _ = onlineCostToGo μ y z T N ts ω := by
          rw [onlineCostToGo_def, ite_eq_right hne_cont, hopt]

/-- The online policy cost-to-go is $\mu$-a.e. at most the online program value on every
extendable prefix. -/
theorem onlinePolicyCostToGo_ae_le_onlineCostToGo {μ : Measure Ω} [IsFiniteMeasure μ]
    {y : ℕ → Ω → Y} (z : ℕ → Ω → Z) {T N : ℕ} {ts : List ℕ}
    (hy : ∀ t ≤ T, Measurable (y t)) (hts : IsExtendablePrefix T N ts) :
    onlinePolicyCostToGo μ y z T N ts ≤ᵐ[μ] onlineCostToGo μ y z T N ts :=
  onlinePolicyCostToGo_ae_le_onlineCostToGo_aux z hy (N - ts.length) ts rfl hts

/-- On a probability space with $N \le T + 1$ and measurable observations, the initial expected
mean square error satisfies
$V_0(\emptyset; \emptyset) \le F_0(\emptyset; \emptyset) \le J_0(\emptyset; \emptyset)$
everywhere on $\Omega$. -/
theorem sp_le_online_le_offline (μ : Measure Ω) [IsProbabilityMeasure μ]
    {y : ℕ → Ω → Y} (z : ℕ → Ω → Z) {T N : ℕ}
    (hy : ∀ t ≤ T, Measurable (y t)) (hNT : N ≤ T + 1) :
    ∀ ω : Ω, spCostToGo μ y z T N [] ω ≤ onlinePolicyCostToGo μ y z T N [] ω ∧
      onlinePolicyCostToGo μ y z T N [] ω ≤ offlineOptimalValue μ y z T N := by
  have hts : IsExtendablePrefix T N [] := isExtendablePrefix_nil hNT
  have hbot : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨ω₀, hω₁, hω₂⟩ := ((spCostToGo_ae_le_onlinePolicyCostToGo (μ := μ) z hy hts).and
    (onlinePolicyCostToGo_ae_le_onlineCostToGo (μ := μ) z hy hts)).exists
  intro ω
  rw [spCostToGo_nil_const μ y z T N ω ω₀, onlinePolicyCostToGo_nil_const μ y z T N ω ω₀]
  rw [onlineCostToGo_nil μ y z T N ω₀] at hω₂
  exact ⟨hω₁, hω₂⟩

/-- Integral form of the ordering between stochastic program, online, and offline expected mean
square errors:
$\mathbb{E}[V_0(\emptyset; \emptyset)] \le \mathbb{E}[F_0(\emptyset; \emptyset)] \le
J_0(\emptyset; \emptyset)$. -/
theorem integral_sp_le_online_le_offline (μ : Measure Ω) [IsProbabilityMeasure μ]
    {y : ℕ → Ω → Y} (z : ℕ → Ω → Z) {T N : ℕ}
    (hy : ∀ t ≤ T, Measurable (y t)) (hNT : N ≤ T + 1) :
    (∫ ω, spCostToGo μ y z T N [] ω ∂μ) ≤ (∫ ω, onlinePolicyCostToGo μ y z T N [] ω ∂μ) ∧
      (∫ ω, onlinePolicyCostToGo μ y z T N [] ω ∂μ) ≤ offlineOptimalValue μ y z T N := by
  have hbot : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨ω₀, _⟩ := ((Eventually.of_forall fun _ : Ω ↦ trivial) : ∀ᵐ _ ∂μ, True).exists
  simpa [← spCostToGo_nil_eq_integral μ y z T N ω₀,
    ← onlinePolicyCostToGo_nil_eq_integral μ y z T N ω₀] using
    sp_le_online_le_offline μ z hy hNT ω₀

/-- Expected mean square error ordering specialized directly to trajectories of a discrete-time
state-space model `StateSpaceEvolution`. -/
theorem stateSpace_sp_le_online_le_offline {X W V : Type*} [MeasurableSpace X]
    [MeasurableSpace W] [MeasurableSpace V] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (evo : StateSpaceEvolution X W V Y Z) {x0 : Ω → X} {w : ℕ → Ω → W} {v : ℕ → Ω → V}
    {T N : ℕ} (hx0 : Measurable x0) (hw : ∀ k, Measurable (w k))
    (hf : ∀ k, Measurable fun p : X × W ↦ evo.transition k p.1 p.2)
    (hv : ∀ k, Measurable (v k))
    (hg : ∀ k, Measurable fun p : X × V ↦ evo.observation k p.1 p.2) (hNT : N ≤ T + 1) :
    ∀ ω : Ω,
      spCostToGo μ (measSeq evo x0 w v) (targetSeq evo x0 w) T N [] ω ≤
        onlinePolicyCostToGo μ (measSeq evo x0 w v) (targetSeq evo x0 w) T N [] ω ∧
      onlinePolicyCostToGo μ (measSeq evo x0 w v) (targetSeq evo x0 w) T N [] ω ≤
        offlineOptimalValue μ (measSeq evo x0 w v) (targetSeq evo x0 w) T N :=
  sp_le_online_le_offline μ (targetSeq evo x0 w)
    (fun t _ ↦ measurable_measSeq evo hx0 hw hf hv hg t) hNT

/-- Zero-budget special case ($N = 0$): all three filtering programs coincide identically. -/
theorem sp_online_offline_eq_zero_budget (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : ℕ → Ω → Y) (z : ℕ → Ω → Z) (T : ℕ) :
    ∀ ω : Ω, spCostToGo μ y z T 0 [] ω = onlinePolicyCostToGo μ y z T 0 [] ω ∧
      onlinePolicyCostToGo μ y z T 0 [] ω = offlineOptimalValue μ y z T 0 := fun ω ↦ by
  have hle : 0 ≤ ([] : List ℕ).length := Nat.zero_le _
  exact ⟨by rw [spCostToGo_of_le μ y z hle ω, onlinePolicyCostToGo_of_le μ y z hle ω],
    by rw [onlinePolicyCostToGo_of_le μ y z hle ω,
      ← onlineCostToGo_of_le (μ := μ) z hle (by simp) ω, onlineCostToGo_nil]⟩

end ComparisonTheorem

end Papers.arxiv_2204_06265
