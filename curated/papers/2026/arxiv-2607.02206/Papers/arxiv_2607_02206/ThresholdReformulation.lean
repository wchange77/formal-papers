module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurui Zheng, Ying Jin, "Prediction Sets for
   Counterfactual Decisions: Coverage, Optimality, and Conformal Prediction", arXiv:2607.02206
   (v1), https://arxiv.org/abs/2607.02206. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02206.UpperQuantile
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Optimal Threshold Prediction Sets and RA-CPO-2 Reformulation

This module formalizes Section 3.2 (second half) and Appendices A.2, B.3, and B.4 of Zheng and
Jin (2026), *"Prediction Sets for Counterfactual Decisions: Coverage, Optimality, and Conformal
Prediction"* (`arXiv:2607.02206v1`), building on `Papers.arxiv_2607_02206.UpperQuantile`:

* Optimal threshold prediction sets $C^*(x, a) = \{y \in \mathcal{Y} \mid \gamma(x, t, a) \le
  u(a, y)\}$, conditional optimality and attainment (Propositions 3.3 and
  A.5), and exact threshold worst-case utility.
* Induced conditional coverage rules $t_C(x) = \min_{a \in \mathcal{A}} P(Y(a) \in C(x, a) \mid
  X = x)$ and the lossless equivalence between `RA-CPO-2` and `RA-CPO-2'` (both deterministic
  and exogenous-seed randomized).

## Main declarations

* `Papers.arxiv_2607_02206.optimalThresholdSet`: threshold prediction sets achieving
  `nuRA_optimalThresholdSet` and `nuRARand_optimalThresholdSet`.
* `Papers.arxiv_2607_02206.inducedCoverageRule`, `Papers.arxiv_2607_02206.raCPO2_to_raCPO2'`,
  `Papers.arxiv_2607_02206.raCPO2'_to_raCPO2`, `Papers.arxiv_2607_02206.raCPO2_sup_eq_raCPO2'`,
  `Papers.arxiv_2607_02206.optimalThresholdSet_isOptimal_raCPO2`: deterministic `RA-CPO-2`
  $\leftrightarrow$ `RA-CPO-2'` reformulation and `condDistrib` specializations.
* `Papers.arxiv_2607_02206.raCPO2Rand_to_raCPO2'Rand`,
  `Papers.arxiv_2607_02206.raCPO2'Rand_to_raCPO2Rand`,
  `Papers.arxiv_2607_02206.raCPO2Rand_sup_eq_raCPO2'Rand`,
  `Papers.arxiv_2607_02206.optimalThresholdSet_isOptimal_raCPO2Rand`: randomized `RA-CPO-2-Rand`
  $\leftrightarrow$ `RA-CPO-2'-Rand` reformulation.

## Source correspondence

* `03_optimality.tex` & `06_appendix.tex`:
  - Proposition 3.3 (`03_optimality.tex:99-105`, `06_appendix.tex:467-519`):
    `optimalThresholdSet`, `condCoverage_optimalThresholdSet`, `nuRA_le_theta_of_condCoverage`,
    `nuRA_optimalThresholdSet`.
  - Proposition A.5 (`06_appendix.tex:124-130`):
    `nuRARand_le_theta_of_condCoverage`, `nuRARand_optimalThresholdSet`.
  - Reformulation `RA-CPO-2` $\leftrightarrow$ `RA-CPO-2'` (`03_optimality.tex:110-132`):
    `inducedCoverageRule`, `raCPO2_to_raCPO2'`, `raCPO2'_to_raCPO2`, `raCPO2_sup_eq_raCPO2'`,
    `optimalThresholdSet_isOptimal_raCPO2`.
  - Randomized reformulation `RA-CPO-2-Rand` $\leftrightarrow$ `RA-CPO-2'-Rand`
    (`06_appendix.tex:133-149`): `raCPO2Rand_to_raCPO2'Rand`, `raCPO2'Rand_to_raCPO2Rand`,
    `raCPO2Rand_sup_eq_raCPO2'Rand`, `optimalThresholdSet_isOptimal_raCPO2Rand`.
  - Threshold infimum identity (`06_appendix.tex:1038-1059`):
    `infUtility_optimalThresholdSet`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace Papers.arxiv_2607_02206

section OptimalThresholdSets

variable {𝒳 𝒜 𝒴 : Type*}

/-- Optimal threshold prediction set
$C^*(x, a) := \{y \in \mathcal{Y} \mid \gamma(x, t, a) \le u(a, y)\}$ (`03_optimality.tex:102`,
`06_appendix.tex:127`). -/
@[nolint defsWithUnderscore]
def optimalThresholdSet [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (t : ℝ) (x : 𝒳) (a : 𝒜) : Set 𝒴 :=
  {y : 𝒴 | gamma κ u u_max x t a ≤ u a y}

/-- Definitional equality for `Papers.arxiv_2607_02206.optimalThresholdSet`. -/
theorem optimalThresholdSet_def [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (t : ℝ) (x : 𝒳) (a : 𝒜) :
    optimalThresholdSet κ u u_max t x a = {y : 𝒴 | gamma κ u u_max x t a ≤ u a y} := by
  rfl

/-- Membership characterization of `Papers.arxiv_2607_02206.optimalThresholdSet`. -/
@[simp, grind =]
theorem mem_optimalThresholdSet_iff [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (t : ℝ) (x : 𝒳) (a : 𝒜) (y : 𝒴) :
    y ∈ optimalThresholdSet κ u u_max t x a ↔ gamma κ u u_max x t a ≤ u a y := by
  rfl

/-- Joint measurability of threshold prediction sets `{(x, y) | y ∈ optimalThresholdSet ...}` when
`κ` is a Markov kernel and `t : 𝒳 → unitInterval` and `u` are measurable. -/
theorem measurableSet_optimalThresholdSet_prod [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    (u_max : ℝ) {t : 𝒳 → unitInterval} (ht : Measurable t) (a : 𝒜) :
    MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ optimalThresholdSet κ u u_max (t p.1 : ℝ) p.1 a} := by
  have h1 : Measurable fun p : 𝒳 × 𝒴 ↦ gamma κ u u_max p.1 (t p.1 : ℝ) a :=
    (measurable_gamma_prod κ hu u_max a).comp (measurable_fst.prodMk (ht.comp measurable_fst))
  have h2 : Measurable fun p : 𝒳 × 𝒴 ↦ u a p.2 := (hu a).comp measurable_snd
  simp only [mem_optimalThresholdSet_iff]
  exact measurableSet_le h1 h2

/-- Worst-case utility on `optimalThresholdSet κ u u_max t x a` equals `gamma κ u u_max x t a`
(`06_appendix.tex:1038-1059`). -/
theorem infUtility_optimalThresholdSet [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴))
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max t : ℝ} {x : 𝒳} (a : 𝒜) [IsProbabilityMeasure (κ x)]
    (hu : Measurable (u a)) (hmin : ∀ y, u_min ≤ u a y) (hmax : ∀ y, u a y ≤ u_max)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    infUtility u u_max (optimalThresholdSet κ u u_max t x a) a = gamma κ u u_max x t a := by
  let P_Y : Measure 𝒴 := (κ x).map (Function.eval a)
  have hprob_Y : IsProbabilityMeasure P_Y :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply a).aemeasurable).mpr inferInstance
  have hmap_eq : P_Y.map (u a) = condUtilDist κ u x a := by
    rw [condUtilDist_def]; exact Measure.map_map hu (measurable_pi_apply a)
  have hres := infUtility_setOf_ge_upperQuantileVal (P_Y := P_Y) (u := u) (a := a) hu hmin hmax ht
  rwa [hmap_eq, ← gamma_def, ← optimalThresholdSet_def] at hres

/-- Measurability of `x ↦ infUtility u u_max (optimalThresholdSet κ u u_max (t x) x a) a`. -/
theorem measurable_infUtility_optimalThresholdSet [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (a : 𝒜) (hmin : ∀ y, u_min ≤ u a y) (hmax : ∀ y, u a y ≤ u_max)
    {t : 𝒳 → unitInterval} (ht : Measurable t) :
    Measurable fun x ↦ infUtility u u_max (optimalThresholdSet κ u u_max (t x : ℝ) x a) a := by
  have heq : (fun x ↦ infUtility u u_max (optimalThresholdSet κ u u_max (t x : ℝ) x a) a) =
      fun x ↦ gamma κ u u_max x (t x : ℝ) a :=
    funext fun x ↦ infUtility_optimalThresholdSet κ a (hu a) hmin hmax (t x).2
  rw [heq]
  exact (measurable_gamma_prod κ hu u_max a).comp (measurable_id.prodMk ht)

/-- Conditional coverage feasibility of `optimalThresholdSet` (`06_appendix.tex:500-513`):
for every `a` and `t ∈ [0, 1]`, `ENNReal.ofReal t ≤ (κ x) {y | y a ∈ optimalThresholdSet ...}`. -/
theorem condCoverage_optimalThresholdSet [MeasurableSpace 𝒴] (κ : 𝒳 → Measure (𝒜 → 𝒴))
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max t : ℝ} {x : 𝒳} (a : 𝒜) [IsProbabilityMeasure (κ x)]
    (hu : Measurable (u a)) (hmin : ∀ y, u_min ≤ u a y) (hmax : ∀ y, u a y ≤ u_max)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal t ≤ (κ x) {y : 𝒜 → 𝒴 | y a ∈ optimalThresholdSet κ u u_max t x a} := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · have hα : 1 - t ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith⟩
    have _ := isProbabilityMeasure_condUtilDist κ (x := x) hu
    have hsupp := ae_mem_Icc_condUtilDist κ hu hmin hmax (x := x)
    have hmeas : Measurable fun y : 𝒜 → 𝒴 ↦ u a (y a) := hu.comp (measurable_pi_apply a)
    have hpre : {y : 𝒜 → 𝒴 | y a ∈ optimalThresholdSet κ u u_max t x a} =
        (fun y : 𝒜 → 𝒴 ↦ u a (y a)) ⁻¹' Set.Ici (gamma κ u u_max x t a) := by
      ext y; simp [optimalThresholdSet_def]
    rw [hpre, ← Measure.map_apply hmeas measurableSet_Ici, ← condUtilDist_def, gamma_def]
    have hres := le_measure_ge_upperQuantileVal (condUtilDist κ u x a) hsupp hα
    rwa [sub_sub_cancel] at hres

section PropositionsOptimalSet

variable [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Proposition 3.3 (`03_optimality.tex:99-105`, pointwise optimality):
for fixed `x` and `t ∈ [0, 1]`, any prediction set `C` satisfying
`(κ x) {y | y a ∈ C x a} ≥ t` for every `a ∈ 𝒜` obeys `nuRA u u_max C x ≤ theta κ u u_max x t`. -/
theorem nuRA_le_theta_of_condCoverage (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max t : ℝ} {x : 𝒳} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {C : 𝒳 → 𝒜 → Set 𝒴} (hcov : ∀ a, ENNReal.ofReal t ≤ (κ x) {y | y a ∈ C x a}) :
    nuRA u u_max C x ≤ theta κ u u_max x t := by
  rw [nuRA_def, Finset.sup'_le_iff]
  intro a _
  refine le_trans ?_ (gamma_le_theta κ u u_max x t a)
  have _ := isProbabilityMeasure_condUtilDist κ (x := x) (hu a)
  have hc_le := infUtility_le_u_max a ⟨u_min, fun _ ⟨y, hy⟩ ↦ hy ▸ hmin a y⟩ hmax (C x a)
  have hmeas : Measurable fun y : 𝒜 → 𝒴 ↦ u a (y a) := (hu a).comp (measurable_pi_apply a)
  have hsub : {y : 𝒜 → 𝒴 | y a ∈ C x a} ⊆
      (fun y : 𝒜 → 𝒴 ↦ u a (y a)) ⁻¹' Set.Ici (infUtility u u_max (C x a) a) :=
    fun _ hy ↦ infUtility_le_of_mem hmin u_max hy a
  have hcov_d : ENNReal.ofReal t ≤
      (condUtilDist κ u x a) (Set.Ici (infUtility u u_max (C x a) a)) := by
    rw [condUtilDist_def, Measure.map_apply hmeas measurableSet_Ici]
    exact (hcov a).trans (measure_mono hsub)
  rw [gamma_def]
  exact le_upperQuantileVal_of_measure_le (condUtilDist κ u x a) ht hc_le hcov_d

/-- Proposition 3.3 (`03_optimality.tex:104`, attainment):
`nuRA u u_max (optimalThresholdSet κ u u_max t) x = theta κ u u_max x t`. -/
theorem nuRA_optimalThresholdSet (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max t : ℝ} {x : 𝒳} [IsProbabilityMeasure (κ x)] (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    nuRA u u_max (optimalThresholdSet κ u u_max t) x = theta κ u u_max x t := by
  rw [nuRA_def, theta_def]; congr 1; ext a
  exact infUtility_optimalThresholdSet κ a (hu a) (hmin a) (hmax a) ht

/-- Proposition A.5 (`06_appendix.tex:124-130`, pointwise optimality):
for fixed `x`, `ξ`, and `t ∈ [0, 1]`, any randomized prediction set `C` obeying
`(κ x) {y | y a ∈ C x a ξ} ≥ t` for every `a ∈ 𝒜` satisfies
`nuRARand u u_max C x ξ ≤ theta κ u u_max x t`. -/
theorem nuRARand_le_theta_of_condCoverage (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max t : ℝ} {x : 𝒳} (ξ : unitInterval) [IsProbabilityMeasure (κ x)]
    (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {C : 𝒳 → 𝒜 → unitInterval → Set 𝒴}
    (hcov : ∀ a, ENNReal.ofReal t ≤ (κ x) {y | y a ∈ C x a ξ}) :
    nuRARand u u_max C x ξ ≤ theta κ u u_max x t := by
  rw [nuRARand_def]; exact nuRA_le_theta_of_condCoverage κ hu hmin hmax ht hcov

/-- Proposition A.5 (`06_appendix.tex:129`, attainment):
the threshold prediction set `fun x' a _ ↦ optimalThresholdSet κ u u_max t x' a` attains
`nuRARand = theta κ u u_max x t`. -/
theorem nuRARand_optimalThresholdSet (κ : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max t : ℝ} {x : 𝒳} (ξ : unitInterval) [IsProbabilityMeasure (κ x)]
    (hu : ∀ a, Measurable (u a)) (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    nuRARand u u_max (fun x' a _ ↦ optimalThresholdSet κ u u_max t x' a) x ξ =
      theta κ u u_max x t := by
  rw [nuRARand_def]; exact nuRA_optimalThresholdSet κ hu hmin hmax ht

end PropositionsOptimalSet

end OptimalThresholdSets

section ReformulationRACPO2

variable {Ω 𝒳 𝒜 𝒴 : Type*}

/-- Conditional coverage assignment rule
$t_C(x) := \min_{a \in \mathcal{A}} P(Y(a) \in C(x, a) \mid X = x)$ induced by prediction sets `C`
(`03_optimality.tex:113`), clamped at `1` so values lie canonically in `unitInterval`. -/
@[nolint defsWithUnderscore]
noncomputable def inducedCoverageRule [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]
    (κ : 𝒳 → Measure (𝒜 → 𝒴)) (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) : unitInterval :=
  ⟨min 1 (Finset.univ.inf' Finset.univ_nonempty fun a ↦ (κ x).real {y | y a ∈ C x a}),
    ⟨le_min zero_le_one (Finset.le_inf' _ _ fun _ _ ↦ measureReal_nonneg), min_le_left _ _⟩⟩

/-- Definitional equality for `Papers.arxiv_2607_02206.inducedCoverageRule`. -/
theorem inducedCoverageRule_def [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]
    (κ : 𝒳 → Measure (𝒜 → 𝒴)) (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) :
    (inducedCoverageRule κ C x : ℝ) =
      min 1 (Finset.univ.inf' Finset.univ_nonempty fun a ↦ (κ x).real {y | y a ∈ C x a}) := by
  rfl

/-- For a probability measure `κ x`, `(inducedCoverageRule κ C x : ℝ)` equals
`Finset.univ.inf' Finset.univ_nonempty fun a ↦ (κ x).real {y | y a ∈ C x a}`. -/
theorem inducedCoverageRule_coe [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]
    (κ : 𝒳 → Measure (𝒜 → 𝒴)) (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) [IsProbabilityMeasure (κ x)] :
    (inducedCoverageRule κ C x : ℝ) =
      Finset.univ.inf' Finset.univ_nonempty fun a ↦ (κ x).real {y | y a ∈ C x a} := by
  rw [inducedCoverageRule_def, min_eq_right]
  obtain ⟨a₀⟩ := ‹Nonempty 𝒜›
  exact (Finset.inf'_le _ (Finset.mem_univ a₀)).trans measureReal_le_one

/-- `inducedCoverageRule κ C x` lower-bounds `(κ x).real {y | y a ∈ C x a}` for every `a`. -/
theorem inducedCoverageRule_le_measureReal [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]
    (κ : 𝒳 → Measure (𝒜 → 𝒴)) (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) (a : 𝒜) :
    (inducedCoverageRule κ C x : ℝ) ≤ (κ x).real {y | y a ∈ C x a} := by
  rw [inducedCoverageRule_def]
  exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ a))

/-- `ENNReal.ofReal (inducedCoverageRule κ C x : ℝ) ≤ (κ x) {y | y a ∈ C x a}` for any
probability measure `κ x`. -/
theorem ofReal_inducedCoverageRule_le [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]
    (κ : 𝒳 → Measure (𝒜 → 𝒴)) (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) (a : 𝒜)
    [IsProbabilityMeasure (κ x)] :
    ENNReal.ofReal (inducedCoverageRule κ C x : ℝ) ≤ (κ x) {y | y a ∈ C x a} := by
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (inducedCoverageRule_le_measureReal κ C x a)

private lemma measurable_finset_inf' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x ↦ s.inf' hs (fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | @cons a s' _ hs' ih =>
    simp only [Finset.inf'_cons hs']
    exact (hf a (Finset.mem_cons_self a s')).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Measurability of `inducedCoverageRule κ C` for a Markov kernel `κ` and jointly measurable
`C`. -/
theorem measurable_inducedCoverageRule [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (κ : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ] {C : 𝒳 → 𝒜 → Set 𝒴}
    (hC_joint : ∀ a, MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ C p.1 a}) :
    Measurable (inducedCoverageRule κ C) := by
  refine Measurable.subtype_mk (measurable_const.min ?_)
  refine measurable_finset_inf' Finset.univ Finset.univ_nonempty
    (fun a x ↦ (κ x).real {y | y a ∈ C x a}) fun a _ ↦ ?_
  have hE : MeasurableSet {p : 𝒳 × (𝒜 → 𝒴) | p.2 a ∈ C p.1 a} :=
    (hC_joint a).preimage (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd))
  exact (Kernel.measurable_kernel_prodMk_left hE).ennreal_toReal

private lemma neg_apply_finiteArgmax_neg_eq_inf' [Fintype 𝒜] [Nonempty 𝒜] (v : 𝒜 → ℝ) :
    v (finiteArgmax fun a ↦ -v a) = Finset.univ.inf' Finset.univ_nonempty v :=
  le_antisymm (Finset.le_inf' _ _ fun a _ ↦ by linarith [le_apply_finiteArgmax (fun b ↦ -v b) a])
    (Finset.inf'_le _ (Finset.mem_univ _))

private lemma measurableSet_policyEvent [Finite 𝒜] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] [MeasurableSpace 𝒴] {C : 𝒳 → 𝒜 → Set 𝒴}
    (hC_joint : ∀ a, MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ C p.1 a}) {π : 𝒳 → 𝒜}
    (hπ : Measurable π) :
    MeasurableSet {p : 𝒳 × (𝒜 → 𝒴) | p.2 (π p.1) ∈ C p.1 (π p.1)} := by
  have heq : {p : 𝒳 × (𝒜 → 𝒴) | p.2 (π p.1) ∈ C p.1 (π p.1)} =
      ⋃ a : 𝒜, ({p : 𝒳 × (𝒜 → 𝒴) | π p.1 = a} ∩ {p | p.2 a ∈ C p.1 a}) := by
    ext p; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun hp ↦ ⟨π p.1, rfl, hp⟩, fun ⟨a, ha, hp⟩ ↦ ha ▸ hp⟩
  rw [heq]
  refine MeasurableSet.iUnion fun a ↦
    ((hπ.comp measurable_fst) (measurableSet_singleton a)).inter ?_
  exact (hC_joint a).preimage (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd))

private lemma policyCoverage_eq_lintegral_cond [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [MeasurableSpace 𝒴]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴}
    (hX : Measurable X) (hY : Measurable Y) {κ : Kernel 𝒳 (𝒜 → 𝒴)} [IsMarkovKernel κ]
    (hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ) {C : 𝒳 → 𝒜 → Set 𝒴}
    (hC_joint : ∀ a, MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ C p.1 a}) {π : 𝒳 → 𝒜}
    (hπ : Measurable π) :
    P {ω | Y ω (π (X ω)) ∈ C (X ω) (π (X ω))} =
      ∫⁻ ω, κ (X ω) {y | y (π (X ω)) ∈ C (X ω) (π (X ω))} ∂P := by
  let S : Set (𝒳 × (𝒜 → 𝒴)) := {p | p.2 (π p.1) ∈ C p.1 (π p.1)}
  have hS : MeasurableSet S := measurableSet_policyEvent hC_joint hπ
  have hpre : {ω | Y ω (π (X ω)) ∈ C (X ω) (π (X ω))} = (fun ω ↦ (X ω, Y ω)) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply (hX.prodMk hY) hS, hκ, Measure.compProd_apply hS,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hX]
  rfl

private lemma integrable_unitInterval_comp [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {t : 𝒳 → unitInterval} (ht : Measurable t) :
    Integrable (fun ω ↦ (t (X ω) : ℝ)) P :=
  Integrable.of_bound (measurable_subtype_coe.comp (ht.comp hX)).aestronglyMeasurable 1
    (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (t (X ω)).2.1]; exact (t (X ω)).2.2)

private lemma integrable_bounded_comp [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {f : 𝒳 → ℝ} (hf : Measurable f) {u_min u_max : ℝ}
    (hlo : ∀ x, u_min ≤ f x) (hhi : ∀ x, f x ≤ u_max) :
    Integrable (fun ω ↦ f (X ω)) P := by
  refine Integrable.of_bound (hf.comp hX).aestronglyMeasurable (max |u_min| |u_max|)
    (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h1 : -max |u_min| |u_max| ≤ u_min := by
    linarith [neg_abs_le u_min, le_max_left |u_min| |u_max|]
  have h2 : u_max ≤ max |u_min| |u_max| := (le_abs_self u_max).trans (le_max_right _ _)
  exact ⟨h1.trans (hlo (X ω)), (hhi (X ω)).trans h2⟩

private lemma nuRARand_eq_nuRA_prod [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) (x : 𝒳) (ξ : unitInterval) :
    nuRARand u u_max C x ξ = nuRA u u_max (fun p a ↦ C p.1 a p.2) (x, ξ) := by
  rw [nuRARand_def, nuRA_def, nuRA_def]

section DeterministicReformulation

variable [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜]
  [MeasurableSingletonClass 𝒜] [MeasurableSpace 𝒴]

/-- Forward direction of `RA-CPO-2 ↔ RA-CPO-2'` (`03_optimality.tex:110-115`):
any jointly measurable prediction set `C` satisfying universal policy coverage induces a
measurable conditional coverage rule `t_C := inducedCoverageRule κ C : 𝒳 → unitInterval`
such that `1 - α ≤ ∫ ω, (t_C (X ω) : ℝ) ∂P` and `nuRA u u_max C x ≤ theta κ u u_max x (t_C x)`
pointwise and in expectation. -/
theorem raCPO2_to_raCPO2' {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} (hX : Measurable X) (hY : Measurable Y)
    {κ : Kernel 𝒳 (𝒜 → 𝒴)} [IsMarkovKernel κ]
    (hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ)
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {C : 𝒳 → 𝒜 → Set 𝒴} (hC_joint : ∀ a, MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ C p.1 a})
    (hC_meas : ∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a)
    {α : ℝ} (hC_cov : HasUniversalPolicyCoverage X Y C P α) :
    Measurable (inducedCoverageRule κ C) ∧
      1 - α ≤ ∫ ω, (inducedCoverageRule κ C (X ω) : ℝ) ∂P ∧
      (∀ x, nuRA u u_max C x ≤ theta κ u u_max x (inducedCoverageRule κ C x : ℝ)) ∧
      ∫ ω, nuRA u u_max C (X ω) ∂P ≤
        ∫ ω, theta κ u u_max (X ω) (inducedCoverageRule κ C (X ω) : ℝ) ∂P := by
  have ht_meas := measurable_inducedCoverageRule κ hC_joint
  let π_min : 𝒳 → 𝒜 := fun x ↦ finiteArgmax fun a ↦ -(κ x).real {y | y a ∈ C x a}
  have hπ_meas : Measurable π_min := measurable_finiteArgmax fun a ↦ by
    have hE : MeasurableSet {p : 𝒳 × (𝒜 → 𝒴) | p.2 a ∈ C p.1 a} :=
      (hC_joint a).preimage (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd))
    exact (Kernel.measurable_kernel_prodMk_left hE).ennreal_toReal.neg
  rw [hasUniversalPolicyCoverage_def] at hC_cov
  have hcov_π := hC_cov π_min hπ_meas
  rw [hasPolicyCoverage_def, policyCoverage_eq_lintegral_cond hX hY hκ hC_joint hπ_meas] at hcov_π
  have hlin_eq :
      (∫⁻ ω, κ (X ω) {y | y (π_min (X ω)) ∈ C (X ω) (π_min (X ω))} ∂P) =
        ∫⁻ ω, ENNReal.ofReal (inducedCoverageRule κ C (X ω) : ℝ) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    have hval : (κ (X ω)).real {y | y (π_min (X ω)) ∈ C (X ω) (π_min (X ω))} =
        (inducedCoverageRule κ C (X ω) : ℝ) := by
      rw [inducedCoverageRule_coe]
      exact neg_apply_finiteArgmax_neg_eq_inf' fun a ↦ (κ (X ω)).real {y | y a ∈ C (X ω) a}
    rw [← hval, ofReal_measureReal]
  have hcov_int : 1 - α ≤ ∫ ω, (inducedCoverageRule κ C (X ω) : ℝ) ∂P := by
    rw [hlin_eq, ← ofReal_integral_eq_lintegral_ofReal (integrable_unitInterval_comp P hX ht_meas)
      (ae_of_all P fun ω ↦ (inducedCoverageRule κ C (X ω)).2.1)] at hcov_π
    exact (ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun ω ↦ (inducedCoverageRule κ C (X ω)).2.1)).mp hcov_π
  have hpt : ∀ x, nuRA u u_max C x ≤ theta κ u u_max x (inducedCoverageRule κ C x : ℝ) :=
    fun x ↦ nuRA_le_theta_of_condCoverage κ hu hmin hmax (inducedCoverageRule κ C x).2
      fun a ↦ ofReal_inducedCoverageRule_le κ C x a
  obtain ⟨a₀⟩ := ‹Nonempty 𝒜›
  have _ : Nonempty Ω := Measure.nonempty_of_neZero P
  have hminmax : u_min ≤ u_max :=
    (hmin a₀ (Y (Classical.arbitrary Ω) a₀)).trans (hmax a₀ (Y (Classical.arbitrary Ω) a₀))
  have hint_nu := integrable_bounded_comp P hX (measurable_nuRA hC_meas)
    (fun x ↦ u_min_le_nuRA hmin hminmax C x)
    (fun x ↦ nuRA_le_u_max (fun a ↦ ⟨u_min, fun _ ⟨y, hy⟩ ↦ hy ▸ hmin a y⟩) hmax C x)
  have hint_th := integrable_bounded_comp P hX
    ((measurable_theta_prod κ hu u_max).comp (measurable_id.prodMk ht_meas))
    (fun x ↦ u_min_le_theta κ hu hmin hmax (inducedCoverageRule κ C x).2)
    (fun x ↦ theta_le_u_max κ hu hmin hmax (inducedCoverageRule κ C x).2)
  exact ⟨ht_meas, hcov_int, hpt, integral_mono hint_nu hint_th (fun ω ↦ hpt (X ω))⟩

/-- Backward direction of `RA-CPO-2 ↔ RA-CPO-2'` (`03_optimality.tex:115-119`):
any measurable conditional coverage rule `t : 𝒳 → unitInterval` with `1 - α ≤ ∫ ω, (t (X ω) : ℝ) ∂P`
yields threshold prediction sets `C_t x a := optimalThresholdSet κ u u_max (t x : ℝ) x a` that are
jointly measurable, satisfy universal policy coverage, and attain `nuRA = theta`. -/
theorem raCPO2'_to_raCPO2 {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} (hX : Measurable X) (hY : Measurable Y)
    {κ : Kernel 𝒳 (𝒜 → 𝒴)} [IsMarkovKernel κ]
    (hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ)
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {t : 𝒳 → unitInterval} (ht : Measurable t)
    {α : ℝ} (ht_cov : 1 - α ≤ ∫ ω, (t (X ω) : ℝ) ∂P) :
    let C_t : 𝒳 → 𝒜 → Set 𝒴 := fun x a ↦ optimalThresholdSet κ u u_max (t x : ℝ) x a
    (∀ a, MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ C_t p.1 a}) ∧
      (∀ a, Measurable fun x ↦ infUtility u u_max (C_t x a) a) ∧
      HasUniversalPolicyCoverage X Y C_t P α ∧
      (∀ x, nuRA u u_max C_t x = theta κ u u_max x (t x : ℝ)) ∧
      ∫ ω, nuRA u u_max C_t (X ω) ∂P = ∫ ω, theta κ u u_max (X ω) (t (X ω) : ℝ) ∂P := by
  intro C_t
  have hC_joint := fun a ↦ measurableSet_optimalThresholdSet_prod κ hu u_max ht a
  have hC_meas := fun a ↦ measurable_infUtility_optimalThresholdSet κ hu a (hmin a) (hmax a) ht
  have hC_cov : HasUniversalPolicyCoverage X Y C_t P α := by
    rw [hasUniversalPolicyCoverage_def]
    intro π hπ
    rw [hasPolicyCoverage_def, policyCoverage_eq_lintegral_cond hX hY hκ hC_joint hπ]
    calc
      ENNReal.ofReal (1 - α)
          ≤ ENNReal.ofReal (∫ ω, (t (X ω) : ℝ) ∂P) := ENNReal.ofReal_le_ofReal ht_cov
      _ = ∫⁻ ω, ENNReal.ofReal (t (X ω) : ℝ) ∂P :=
          ofReal_integral_eq_lintegral_ofReal (integrable_unitInterval_comp P hX ht)
            (ae_of_all P fun ω ↦ (t (X ω)).2.1)
      _ ≤ ∫⁻ ω, κ (X ω) {y | y (π (X ω)) ∈ C_t (X ω) (π (X ω))} ∂P :=
          lintegral_mono fun ω ↦
            condCoverage_optimalThresholdSet κ (π (X ω)) (hu _) (hmin _) (hmax _) (t (X ω)).2
  have hpt : ∀ x, nuRA u u_max C_t x = theta κ u u_max x (t x : ℝ) := fun x ↦ by
    rw [nuRA_def, theta_def]; congr 1; ext a
    exact infUtility_optimalThresholdSet κ a (hu a) (hmin a) (hmax a) (t x).2
  exact ⟨hC_joint, hC_meas, hC_cov, hpt, integral_congr_ae (ae_of_all P fun ω ↦ hpt (X ω))⟩

/-- Value equivalence of `RA-CPO-2` and `RA-CPO-2'` (`03_optimality.tex:119-132`):
the supremum expected risk-averse utility over jointly measurable prediction sets with universal
policy coverage equals the supremum expected `theta(X, t(X))` over measurable conditional
coverage rules `t : 𝒳 → unitInterval` with `1 - α ≤ ∫ t(X) dP`. -/
theorem raCPO2_sup_eq_raCPO2' {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} (hX : Measurable X) (hY : Measurable Y)
    {κ : Kernel 𝒳 (𝒜 → 𝒴)} [IsMarkovKernel κ]
    (hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ)
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (α : ℝ) :
    sSup ((fun C : 𝒳 → 𝒜 → Set 𝒴 ↦ ∫ ω, nuRA u u_max C (X ω) ∂P) ''
      {C | (∀ a, MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ C p.1 a}) ∧
        (∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a) ∧
        HasUniversalPolicyCoverage X Y C P α}) =
      sSup ((fun t : 𝒳 → unitInterval ↦ ∫ ω, theta κ u u_max (X ω) (t (X ω) : ℝ) ∂P) ''
        {t | Measurable t ∧ 1 - α ≤ ∫ ω, (t (X ω) : ℝ) ∂P}) := by
  let S₂ := (fun C : 𝒳 → 𝒜 → Set 𝒴 ↦ ∫ ω, nuRA u u_max C (X ω) ∂P) ''
    {C | (∀ a, MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ C p.1 a}) ∧
      (∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a) ∧
      HasUniversalPolicyCoverage X Y C P α}
  let S₂' := (fun t : 𝒳 → unitInterval ↦ ∫ ω, theta κ u u_max (X ω) (t (X ω) : ℝ) ∂P) ''
    {t | Measurable t ∧ 1 - α ≤ ∫ ω, (t (X ω) : ℝ) ∂P}
  have hsub : S₂' ⊆ S₂ := by
    rintro _ ⟨t, ⟨ht, hcov⟩, rfl⟩
    obtain ⟨h1, h2, h3, _, h5⟩ := raCPO2'_to_raCPO2 hX hY hκ hu hmin hmax ht hcov
    exact ⟨fun x a ↦ optimalThresholdSet κ u u_max (t x : ℝ) x a, ⟨h1, h2, h3⟩, h5⟩
  have hbdd_S₂ : BddAbove S₂ := by
    refine ⟨u_max, ?_⟩
    rintro _ ⟨C, ⟨_, hC_meas, _⟩, rfl⟩
    have hbdd_u : ∀ a, BddBelow (Set.range (u a)) := fun a ↦ ⟨u_min, fun _ ⟨y, hy⟩ ↦ hy ▸ hmin a y⟩
    obtain ⟨a₀⟩ := ‹Nonempty 𝒜›
    have _ : Nonempty Ω := Measure.nonempty_of_neZero P
    have hminmax : u_min ≤ u_max :=
      (hmin a₀ (Y (Classical.arbitrary Ω) a₀)).trans (hmax a₀ (Y (Classical.arbitrary Ω) a₀))
    have hint := integrable_bounded_comp P hX (measurable_nuRA hC_meas)
      (fun x ↦ u_min_le_nuRA hmin hminmax C x) (fun x ↦ nuRA_le_u_max hbdd_u hmax C x)
    exact (integral_mono hint (integrable_const u_max)
      fun ω ↦ nuRA_le_u_max hbdd_u hmax C (X ω)).trans (by simp)
  have hbdd_S₂' : BddAbove S₂' := hbdd_S₂.mono hsub
  change sSup S₂ = sSup S₂'
  by_cases hne : S₂.Nonempty
  · have hne' : S₂'.Nonempty := by
      obtain ⟨_, C, ⟨h1, h2, h3⟩, rfl⟩ := hne
      obtain ⟨hm, hc, _, _⟩ := raCPO2_to_raCPO2' hX hY hκ hu hmin hmax h1 h2 h3
      exact ⟨_, inducedCoverageRule κ C, ⟨hm, hc⟩, rfl⟩
    refine le_antisymm (csSup_le hne ?_) (csSup_le_csSup hbdd_S₂ hne' hsub)
    rintro _ ⟨C, ⟨h1, h2, h3⟩, rfl⟩
    obtain ⟨hm, hc, _, hle⟩ := raCPO2_to_raCPO2' hX hY hκ hu hmin hmax h1 h2 h3
    exact hle.trans (le_csSup hbdd_S₂' ⟨inducedCoverageRule κ C, ⟨hm, hc⟩, rfl⟩)
  · have hne' : ¬S₂'.Nonempty := fun h ↦ hne (h.mono hsub)
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hne']

/-- Optimal solution transfer from `RA-CPO-2'` to `RA-CPO-2` (`03_optimality.tex:128-132`):
if `t*` maximizes `∫ ω, theta κ u u_max (X ω) (t (X ω) : ℝ) ∂P` over feasible `RA-CPO-2'` rules,
then `C* x a := optimalThresholdSet κ u u_max (t* x : ℝ) x a` is optimal for `RA-CPO-2`. -/
theorem optimalThresholdSet_isOptimal_raCPO2 {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} (hX : Measurable X) (hY : Measurable Y)
    {κ : Kernel 𝒳 (𝒜 → 𝒴)} [IsMarkovKernel κ]
    (hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ)
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {α : ℝ} {tStar : 𝒳 → unitInterval} (ht : Measurable tStar)
    (ht_cov : 1 - α ≤ ∫ ω, (tStar (X ω) : ℝ) ∂P)
    (ht_opt : ∀ t : 𝒳 → unitInterval, Measurable t → 1 - α ≤ ∫ ω, (t (X ω) : ℝ) ∂P →
      ∫ ω, theta κ u u_max (X ω) (t (X ω) : ℝ) ∂P ≤
        ∫ ω, theta κ u u_max (X ω) (tStar (X ω) : ℝ) ∂P) :
    let CStar : 𝒳 → 𝒜 → Set 𝒴 := fun x a ↦ optimalThresholdSet κ u u_max (tStar x : ℝ) x a
    (∀ a, MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ CStar p.1 a}) ∧
      (∀ a, Measurable fun x ↦ infUtility u u_max (CStar x a) a) ∧
      HasUniversalPolicyCoverage X Y CStar P α ∧
      ∀ C : 𝒳 → 𝒜 → Set 𝒴,
        (∀ a, MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ C p.1 a}) →
        (∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a) →
        HasUniversalPolicyCoverage X Y C P α →
        ∫ ω, nuRA u u_max C (X ω) ∂P ≤ ∫ ω, nuRA u u_max CStar (X ω) ∂P := by
  intro CStar
  obtain ⟨h1, h2, h3, _, h5⟩ := raCPO2'_to_raCPO2 hX hY hκ hu hmin hmax ht ht_cov
  refine ⟨h1, h2, h3, fun C hC1 hC2 hC3 ↦ ?_⟩
  obtain ⟨hm, hc, _, hle⟩ := raCPO2_to_raCPO2' hX hY hκ hu hmin hmax hC1 hC2 hC3
  exact hle.trans ((ht_opt _ hm hc).trans h5.symm.le)

/-- `condDistrib` specialization of `raCPO2_to_raCPO2'` for standard Borel outcome spaces `𝒴`. -/
theorem raCPO2_to_raCPO2'_condDistrib [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴}
    (hX : Measurable X) (hY : Measurable Y) {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {C : 𝒳 → 𝒜 → Set 𝒴} (hC_joint : ∀ a, MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ C p.1 a})
    (hC_meas : ∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a)
    {α : ℝ} (hC_cov : HasUniversalPolicyCoverage X Y C P α) :
    let κ := condDistrib Y X P
    Measurable (inducedCoverageRule κ C) ∧
      1 - α ≤ ∫ ω, (inducedCoverageRule κ C (X ω) : ℝ) ∂P ∧
      (∀ x, nuRA u u_max C x ≤ theta κ u u_max x (inducedCoverageRule κ C x : ℝ)) ∧
      ∫ ω, nuRA u u_max C (X ω) ∂P ≤
        ∫ ω, theta κ u u_max (X ω) (inducedCoverageRule κ C (X ω) : ℝ) ∂P :=
  raCPO2_to_raCPO2' hX hY (compProd_map_condDistrib hX.aemeasurable hY.aemeasurable).symm
    hu hmin hmax hC_joint hC_meas hC_cov

/-- `condDistrib` specialization of `raCPO2'_to_raCPO2` for standard Borel outcome spaces `𝒴`. -/
theorem raCPO2'_to_raCPO2_condDistrib [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴}
    (hX : Measurable X) (hY : Measurable Y) {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {t : 𝒳 → unitInterval} (ht : Measurable t)
    {α : ℝ} (ht_cov : 1 - α ≤ ∫ ω, (t (X ω) : ℝ) ∂P) :
    let κ := condDistrib Y X P
    let C_t : 𝒳 → 𝒜 → Set 𝒴 := fun x a ↦ optimalThresholdSet κ u u_max (t x : ℝ) x a
    (∀ a, MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ C_t p.1 a}) ∧
      (∀ a, Measurable fun x ↦ infUtility u u_max (C_t x a) a) ∧
      HasUniversalPolicyCoverage X Y C_t P α ∧
      (∀ x, nuRA u u_max C_t x = theta κ u u_max x (t x : ℝ)) ∧
      ∫ ω, nuRA u u_max C_t (X ω) ∂P = ∫ ω, theta κ u u_max (X ω) (t (X ω) : ℝ) ∂P :=
  raCPO2'_to_raCPO2 hX hY (compProd_map_condDistrib hX.aemeasurable hY.aemeasurable).symm
    hu hmin hmax ht ht_cov

end DeterministicReformulation

section ProdMkRightHelpers

variable [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- `gamma` along `Kernel.prodMkRight unitInterval κ` ignores the seed coordinate. -/
@[simp]
theorem gamma_prodMkRight (κ : Kernel 𝒳 (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (p : 𝒳 × unitInterval) (t : ℝ) (a : 𝒜) :
    gamma (Kernel.prodMkRight unitInterval κ) u u_max p t a = gamma κ u u_max p.1 t a := by
  simp [gamma_def, condUtilDist_def, Kernel.prodMkRight_apply]

/-- `theta` along `Kernel.prodMkRight unitInterval κ` ignores the seed coordinate. -/
@[simp]
theorem theta_prodMkRight [Fintype 𝒜] [Nonempty 𝒜] (κ : Kernel 𝒳 (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (p : 𝒳 × unitInterval) (t : ℝ) :
    theta (Kernel.prodMkRight unitInterval κ) u u_max p t = theta κ u u_max p.1 t := by
  simp [theta_def]

/-- `optimalThresholdSet` along `Kernel.prodMkRight unitInterval κ` ignores the seed coordinate. -/
@[simp]
theorem optimalThresholdSet_prodMkRight (κ : Kernel 𝒳 (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (t : ℝ) (p : 𝒳 × unitInterval) (a : 𝒜) :
    optimalThresholdSet (Kernel.prodMkRight unitInterval κ) u u_max t p a =
      optimalThresholdSet κ u u_max t p.1 a := by
  simp [optimalThresholdSet_def]

private lemma map_prod_eq_compProd_prodMkRight [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} {Ξ : Ω → unitInterval}
    (hX : Measurable X) (hY : Measurable Y) (hΞ : Measurable Ξ)
    {κ : Kernel 𝒳 (𝒜 → 𝒴)} [IsMarkovKernel κ]
    (hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ)
    (hIndep : IndepFun (fun ω ↦ (X ω, Y ω)) Ξ P) :
    P.map (fun ω ↦ ((X ω, Ξ ω), Y ω)) =
      (P.map fun ω ↦ (X ω, Ξ ω)) ⊗ₘ Kernel.prodMkRight unitInterval κ := by
  have hmap_XΞ : P.map (fun ω ↦ (X ω, Ξ ω)) = (P.map X).prod (P.map Ξ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hΞ.aemeasurable).mp
      (hIndep.comp measurable_fst measurable_id)
  have hmap_XYΞ : P.map (fun ω ↦ ((X ω, Y ω), Ξ ω)) = ((P.map X) ⊗ₘ κ).prod (P.map Ξ) := by
    rw [← hκ]
    exact (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable
      hΞ.aemeasurable).mp hIndep
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Ξ) :=
    (Measure.isProbabilityMeasure_map_iff hΞ.aemeasurable).mpr inferInstance
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  let φ : (𝒳 × (𝒜 → 𝒴)) × unitInterval → (𝒳 × unitInterval) × (𝒜 → 𝒴) :=
    fun q ↦ ((q.1.1, q.2), q.1.2)
  have hφ : Measurable φ :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have hcomp : P.map (fun ω ↦ ((X ω, Ξ ω), Y ω)) =
      (P.map fun ω ↦ ((X ω, Y ω), Ξ ω)).map φ := by
    rw [Measure.map_map hφ ((hX.prodMk hY).prodMk hΞ)]; rfl
  have hf_meas : Measurable fun p : 𝒳 × unitInterval ↦ A.indicator (fun p ↦ κ p.1 B) p :=
    ((Kernel.measurable_coe κ hB).comp measurable_fst).indicator hA
  calc
    P.map (fun ω ↦ ((X ω, Ξ ω), Y ω)) (A ×ˢ B)
        = (((P.map X) ⊗ₘ κ).prod (P.map Ξ)) (φ ⁻¹' (A ×ˢ B)) := by
          rw [hcomp, Measure.map_apply hφ (hA.prod hB), hmap_XYΞ]
    _ = ∫⁻ ξ, ((P.map X) ⊗ₘ κ) {p | (p.1, ξ) ∈ A ∧ p.2 ∈ B} ∂(P.map Ξ) := by
          rw [Measure.prod_apply_symm (hφ (hA.prod hB)),
            show φ ⁻¹' (A ×ˢ B) = {q | (q.1.1, q.2) ∈ A ∧ q.1.2 ∈ B} from by ext; simp [φ]]; rfl
    _ = ∫⁻ ξ, ∫⁻ x, A.indicator (fun p ↦ κ p.1 B) (x, ξ) ∂(P.map X) ∂(P.map Ξ) := by
          refine lintegral_congr fun ξ ↦ ?_
          have hSξ : MeasurableSet {p : 𝒳 × (𝒜 → 𝒴) | (p.1, ξ) ∈ A ∧ p.2 ∈ B} :=
            ((measurable_fst.prodMk measurable_const) hA).inter (measurable_snd hB)
          rw [Measure.compProd_apply hSξ]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : (x, ξ) ∈ A
          · simp [show Prod.mk x ⁻¹' {p | (p.1, ξ) ∈ A ∧ p.2 ∈ B} = B from by ext; simp [hx], hx]
          · simp [show Prod.mk x ⁻¹' {p | (p.1, ξ) ∈ A ∧ p.2 ∈ B} = ∅ from by ext; simp [hx], hx]
    _ = ∫⁻ p, A.indicator (fun p ↦ κ p.1 B) p ∂(P.map X).prod (P.map Ξ) :=
          (lintegral_prod_symm' _ hf_meas).symm
    _ = ((P.map fun ω ↦ (X ω, Ξ ω)) ⊗ₘ Kernel.prodMkRight unitInterval κ) (A ×ˢ B) := by
          rw [Measure.compProd_apply (hA.prod hB), hmap_XΞ]
          refine lintegral_congr fun p ↦ ?_
          by_cases hp : p ∈ A
          · simp [show Prod.mk p ⁻¹' (A ×ˢ B) = B from by ext; simp [hp], hp,
              Kernel.prodMkRight_apply]
          · simp [show Prod.mk p ⁻¹' (A ×ˢ B) = ∅ from by ext; simp [hp], hp]

end ProdMkRightHelpers

section RandomizedReformulation

variable [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜]
  [MeasurableSingletonClass 𝒜] [MeasurableSpace 𝒴]

/-- Forward direction of `RA-CPO-2-Rand ↔ RA-CPO-2'-Rand` (`06_appendix.tex:133-149`):
any jointly measurable randomized prediction set `C : 𝒳 → 𝒜 → unitInterval → Set 𝒴` satisfying
universal coverage over all measurable randomized policies induces a measurable conditional
coverage rule `t_C : 𝒳 × unitInterval → unitInterval` with `1 - α ≤ ∫ ω, t_C(X ω, Ξ ω) dP` and
`nuRARand u u_max C x ξ ≤ theta κ u u_max x (t_C (x, ξ))` pointwise and in expectation. -/
theorem raCPO2Rand_to_raCPO2'Rand {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} {Ξ : Ω → unitInterval}
    (hX : Measurable X) (hY : Measurable Y) (hΞ : Measurable Ξ)
    {κ : Kernel 𝒳 (𝒜 → 𝒴)} [IsMarkovKernel κ]
    (hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ)
    (hIndep : IndepFun (fun ω ↦ (X ω, Y ω)) Ξ P)
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {C : 𝒳 → 𝒜 → unitInterval → Set 𝒴}
    (hC_joint : ∀ a, MeasurableSet {p : (𝒳 × unitInterval) × 𝒴 | p.2 ∈ C p.1.1 a p.1.2})
    (hC_meas : ∀ a, Measurable fun p : 𝒳 × unitInterval ↦ infUtility u u_max (C p.1 a p.2) a)
    {α : ℝ}
    (hC_cov : HasUniversalPolicyCoverage (fun ω ↦ (X ω, Ξ ω)) Y
      (fun p a ↦ C p.1 a p.2) P α) :
    let κ' := Kernel.prodMkRight unitInterval κ
    let t_C := inducedCoverageRule κ' (fun p a ↦ C p.1 a p.2)
    Measurable t_C ∧
      1 - α ≤ ∫ ω, (t_C (X ω, Ξ ω) : ℝ) ∂P ∧
      (∀ x ξ, nuRARand u u_max C x ξ ≤ theta κ u u_max x (t_C (x, ξ) : ℝ)) ∧
      ∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P ≤
        ∫ ω, theta κ u u_max (X ω) (t_C (X ω, Ξ ω) : ℝ) ∂P := by
  have hκ' := map_prod_eq_compProd_prodMkRight hX hY hΞ hκ hIndep
  have hres := raCPO2_to_raCPO2' (hX.prodMk hΞ) hY hκ' hu hmin hmax hC_joint hC_meas hC_cov
  refine ⟨hres.1, hres.2.1, fun x ξ ↦ ?_, ?_⟩
  · simpa only [nuRARand_eq_nuRA_prod, theta_prodMkRight] using hres.2.2.1 (x, ξ)
  · simpa only [nuRARand_eq_nuRA_prod, theta_prodMkRight] using hres.2.2.2

/-- Backward direction of `RA-CPO-2-Rand ↔ RA-CPO-2'-Rand` (`06_appendix.tex:145-149`):
any measurable randomized rule `t : 𝒳 × unitInterval → unitInterval` with
`1 - α ≤ ∫ ω, t(X ω, Ξ ω) dP` induces threshold prediction sets
`C_t x a ξ := optimalThresholdSet κ u u_max (t (x, ξ) : ℝ) x a` that are jointly measurable,
satisfy universal coverage over all measurable randomized policies, and attain `nuRARand = theta`.
-/
theorem raCPO2'Rand_to_raCPO2Rand {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} {Ξ : Ω → unitInterval}
    (hX : Measurable X) (hY : Measurable Y) (hΞ : Measurable Ξ)
    {κ : Kernel 𝒳 (𝒜 → 𝒴)} [IsMarkovKernel κ]
    (hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ)
    (hIndep : IndepFun (fun ω ↦ (X ω, Y ω)) Ξ P)
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {t : 𝒳 × unitInterval → unitInterval} (ht : Measurable t)
    {α : ℝ} (ht_cov : 1 - α ≤ ∫ ω, (t (X ω, Ξ ω) : ℝ) ∂P) :
    let C_t : 𝒳 → 𝒜 → unitInterval → Set 𝒴 :=
      fun x a ξ ↦ optimalThresholdSet κ u u_max (t (x, ξ) : ℝ) x a
    (∀ a, MeasurableSet {p : (𝒳 × unitInterval) × 𝒴 | p.2 ∈ C_t p.1.1 a p.1.2}) ∧
      (∀ a, Measurable fun p : 𝒳 × unitInterval ↦ infUtility u u_max (C_t p.1 a p.2) a) ∧
      HasUniversalPolicyCoverage (fun ω ↦ (X ω, Ξ ω)) Y (fun p a ↦ C_t p.1 a p.2) P α ∧
      (∀ x ξ, nuRARand u u_max C_t x ξ = theta κ u u_max x (t (x, ξ) : ℝ)) ∧
      ∫ ω, nuRARand u u_max C_t (X ω) (Ξ ω) ∂P =
        ∫ ω, theta κ u u_max (X ω) (t (X ω, Ξ ω) : ℝ) ∂P := by
  intro C_t
  have hκ' := map_prod_eq_compProd_prodMkRight hX hY hΞ hκ hIndep
  have hres := raCPO2'_to_raCPO2 (hX.prodMk hΞ) hY hκ' hu hmin hmax ht ht_cov
  have heq : (fun (p : 𝒳 × unitInterval) a ↦ optimalThresholdSet
      (Kernel.prodMkRight unitInterval κ) u u_max (t p : ℝ) p a) = fun p a ↦ C_t p.1 a p.2 := by
    ext ⟨x, ξ⟩ a; simp [C_t]
  rw [heq] at hres
  refine ⟨hres.1, hres.2.1, hres.2.2.1, fun x ξ ↦ ?_, ?_⟩
  · simpa only [nuRARand_eq_nuRA_prod, theta_prodMkRight] using hres.2.2.2.1 (x, ξ)
  · simpa only [nuRARand_eq_nuRA_prod, theta_prodMkRight] using hres.2.2.2.2

/-- Value equivalence of `RA-CPO-2-Rand` and `RA-CPO-2'-Rand` (`06_appendix.tex:134-149`). -/
theorem raCPO2Rand_sup_eq_raCPO2'Rand {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} {Ξ : Ω → unitInterval}
    (hX : Measurable X) (hY : Measurable Y) (hΞ : Measurable Ξ)
    {κ : Kernel 𝒳 (𝒜 → 𝒴)} [IsMarkovKernel κ]
    (hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ)
    (hIndep : IndepFun (fun ω ↦ (X ω, Y ω)) Ξ P)
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (α : ℝ) :
    sSup ((fun C : 𝒳 → 𝒜 → unitInterval → Set 𝒴 ↦ ∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P) ''
      {C | (∀ a, MeasurableSet {p : (𝒳 × unitInterval) × 𝒴 | p.2 ∈ C p.1.1 a p.1.2}) ∧
        (∀ a, Measurable fun p : 𝒳 × unitInterval ↦ infUtility u u_max (C p.1 a p.2) a) ∧
        HasUniversalPolicyCoverage (fun ω ↦ (X ω, Ξ ω)) Y (fun p a ↦ C p.1 a p.2) P α}) =
      sSup ((fun t : 𝒳 × unitInterval → unitInterval ↦
        ∫ ω, theta κ u u_max (X ω) (t (X ω, Ξ ω) : ℝ) ∂P) ''
        {t | Measurable t ∧ 1 - α ≤ ∫ ω, (t (X ω, Ξ ω) : ℝ) ∂P}) := by
  have hκ' := map_prod_eq_compProd_prodMkRight hX hY hΞ hκ hIndep
  have hsup := raCPO2_sup_eq_raCPO2' (hX.prodMk hΞ) hY hκ' hu hmin hmax α
  let S_rand := (fun C : 𝒳 → 𝒜 → unitInterval → Set 𝒴 ↦
      ∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P) ''
    {C | (∀ a, MeasurableSet {p : (𝒳 × unitInterval) × 𝒴 | p.2 ∈ C p.1.1 a p.1.2}) ∧
      (∀ a, Measurable fun p : 𝒳 × unitInterval ↦ infUtility u u_max (C p.1 a p.2) a) ∧
      HasUniversalPolicyCoverage (fun ω ↦ (X ω, Ξ ω)) Y (fun p a ↦ C p.1 a p.2) P α}
  let S_det := (fun C : (𝒳 × unitInterval) → 𝒜 → Set 𝒴 ↦
      ∫ ω, nuRA u u_max C (X ω, Ξ ω) ∂P) ''
    {C | (∀ a, MeasurableSet {p : (𝒳 × unitInterval) × 𝒴 | p.2 ∈ C p.1 a}) ∧
      (∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a) ∧
      HasUniversalPolicyCoverage (fun ω ↦ (X ω, Ξ ω)) Y C P α}
  have hS_eq : S_rand = S_det := by
    ext r; constructor
    · rintro ⟨C, hC, rfl⟩
      exact ⟨fun p a ↦ C p.1 a p.2, hC,
        integral_congr_ae (ae_of_all P fun ω ↦ (nuRARand_eq_nuRA_prod _ _ C _ _).symm)⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨fun x a ξ ↦ C (x, ξ) a, hC,
        integral_congr_ae (ae_of_all P fun ω ↦ nuRARand_eq_nuRA_prod _ _ _ _ _)⟩
  change sSup S_rand = _
  rw [hS_eq]
  simpa only [theta_prodMkRight] using hsup

/-- Optimal solution transfer from `RA-CPO-2'-Rand` to `RA-CPO-2-Rand` (`06_appendix.tex:145-149`).
-/
theorem optimalThresholdSet_isOptimal_raCPO2Rand {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} {Ξ : Ω → unitInterval}
    (hX : Measurable X) (hY : Measurable Y) (hΞ : Measurable Ξ)
    {κ : Kernel 𝒳 (𝒜 → 𝒴)} [IsMarkovKernel κ]
    (hκ : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X) ⊗ₘ κ)
    (hIndep : IndepFun (fun ω ↦ (X ω, Y ω)) Ξ P)
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {α : ℝ} {tStar : 𝒳 × unitInterval → unitInterval} (ht : Measurable tStar)
    (ht_cov : 1 - α ≤ ∫ ω, (tStar (X ω, Ξ ω) : ℝ) ∂P)
    (ht_opt : ∀ t : 𝒳 × unitInterval → unitInterval, Measurable t →
      1 - α ≤ ∫ ω, (t (X ω, Ξ ω) : ℝ) ∂P →
      ∫ ω, theta κ u u_max (X ω) (t (X ω, Ξ ω) : ℝ) ∂P ≤
        ∫ ω, theta κ u u_max (X ω) (tStar (X ω, Ξ ω) : ℝ) ∂P) :
    let CStar : 𝒳 → 𝒜 → unitInterval → Set 𝒴 :=
      fun x a ξ ↦ optimalThresholdSet κ u u_max (tStar (x, ξ) : ℝ) x a
    (∀ a, MeasurableSet {p : (𝒳 × unitInterval) × 𝒴 | p.2 ∈ CStar p.1.1 a p.1.2}) ∧
      (∀ a, Measurable fun p : 𝒳 × unitInterval ↦ infUtility u u_max (CStar p.1 a p.2) a) ∧
      HasUniversalPolicyCoverage (fun ω ↦ (X ω, Ξ ω)) Y (fun p a ↦ CStar p.1 a p.2) P α ∧
      ∀ C : 𝒳 → 𝒜 → unitInterval → Set 𝒴,
        (∀ a, MeasurableSet {p : (𝒳 × unitInterval) × 𝒴 | p.2 ∈ C p.1.1 a p.1.2}) →
        (∀ a, Measurable fun p : 𝒳 × unitInterval ↦ infUtility u u_max (C p.1 a p.2) a) →
        HasUniversalPolicyCoverage (fun ω ↦ (X ω, Ξ ω)) Y (fun p a ↦ C p.1 a p.2) P α →
        ∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P ≤
          ∫ ω, nuRARand u u_max CStar (X ω) (Ξ ω) ∂P := by
  intro CStar
  obtain ⟨h1, h2, h3, _, h5⟩ := raCPO2'Rand_to_raCPO2Rand hX hY hΞ hκ hIndep hu hmin hmax ht ht_cov
  refine ⟨h1, h2, h3, fun C hC1 hC2 hC3 ↦ ?_⟩
  obtain ⟨hm, hc, _, hle⟩ :=
    raCPO2Rand_to_raCPO2'Rand hX hY hΞ hκ hIndep hu hmin hmax hC1 hC2 hC3
  exact hle.trans ((ht_opt _ hm hc).trans h5.symm.le)

end RandomizedReformulation

end ReformulationRACPO2

end Papers.arxiv_2607_02206
