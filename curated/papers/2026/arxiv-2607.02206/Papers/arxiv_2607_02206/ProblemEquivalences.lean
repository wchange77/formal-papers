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

public import Papers.arxiv_2607_02206.Setup
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Equivalences Between RA-DPO, RA-CPO-1, and RA-CPO-2 (Section 3.1, Appendices A.2--A.3, B.2--B.3)

This module formalizes the lossless-interface equivalences of Section 3.1, Appendices A.2--A.3,
and Appendices B.2--B.3 of Zheng and Jin
(2026), *"Prediction Sets for Counterfactual Decisions: Coverage, Optimality, and Conformal
Prediction"* (`arXiv:2607.02206v1`):

* Deterministic optimization programs `RA-DPO` (`02_prelim.tex:42`), `RA-CPO-1`
  (`03_optimality.tex:19`), and `RA-CPO-2` (`03_optimality.tex:48`), together with their
  exogenous-seed randomized counterparts `RA-DPO-Rand` (`06_appendix.tex:36`),
  `RA-CPO-1-Rand` (`06_appendix.tex:96`), and `RA-CPO-2-Rand` (`06_appendix.tex:79`).
* Feasibility, optimal value equality (`optRACPO1 = optRACPO2`), and optimal-solution transfer
  between `RA-CPO-1` and `RA-CPO-2` in both the randomized (Theorem A.3,
  `06_appendix.tex:113-115`) and deterministic (Theorem 3.2, `03_optimality.tex:57-61`)
  settings via conditional distribution disintegration (`ProbabilityTheory.condDistrib`).
* Feasibility, optimal value equality (`optRADPO = optRACPO1`), and optimal-solution transfer
  between `RA-DPO` and `RA-CPO-1` in both the randomized (Theorem A.4,
  `06_appendix.tex:118-120`) and deterministic (Theorem 3.1, `03_optimality.tex:31-34`)
  settings, plus the induced `RA-DPO` optimality of any `RA-CPO-2` optimizer
  (`03_optimality.tex:37-41, 65-68`).

## Source correspondence

* `02_prelim.tex`, `03_optimality.tex`, `06_appendix.tex`:
  - `RA-DPO` (`02_prelim.tex:42`), `RA-CPO-1` (`03_optimality.tex:19`), `RA-CPO-2`
    (`03_optimality.tex:48`): `IsFeasibleRADPO`, `IsFeasibleRACPO1`, `IsFeasibleRACPO2`,
    `optRADPO`, `optRACPO1`, `optRACPO2`, `IsOptimalRADPO`, `IsOptimalRACPO1`,
    `IsOptimalRACPO2`.
  - `RA-DPO-Rand` (`06_appendix.tex:36`), `RA-CPO-2-Rand` (`06_appendix.tex:79`),
    `RA-CPO-1-Rand` (`06_appendix.tex:96`): `IsFeasibleRADPORand`, `IsFeasibleRACPO1Rand`,
    `IsFeasibleRACPO2Rand`, `optRADPORand`, `optRACPO1Rand`, `optRACPO2Rand`,
    `IsOptimalRADPORand`, `IsOptimalRACPO1Rand`, `IsOptimalRACPO2Rand`.
  - Theorem A.3 (`06_appendix.tex:113-115`, proof `06_appendix.tex:258-329`):
    `exists_feasibleRACPO2Rand_of_RACPO1Rand`, `optRACPO1Rand_eq_optRACPO2Rand`,
    `exists_optimalRACPO2Rand_of_optimalRACPO1Rand`, `optimalRACPO1Rand_of_optimalRACPO2Rand`.
  - Theorem 3.2 (`03_optimality.tex:57-61`, proof `06_appendix.tex:258-329`):
    `exists_feasibleRACPO2_of_RACPO1`, `optRACPO1_eq_optRACPO2`,
    `exists_optimalRACPO2_of_optimalRACPO1`, `optimalRACPO1_of_optimalRACPO2`.
  - Theorem A.4 (`06_appendix.tex:118-120`, proof `06_appendix.tex:331-401`):
    `exists_feasibleRACPO1Rand_of_RADPORand`, `feasibleRADPORand_of_RACPO1Rand`,
    `optRADPORand_eq_optRACPO1Rand`, `exists_optimalRACPO1Rand_of_optimalRADPORand`,
    `optimalRADPORand_of_optimalRACPO1Rand`.
  - Theorem 3.1 (`03_optimality.tex:31-41, 65-68`,
    proof `06_appendix.tex:331-401`):
    `exists_feasibleRACPO1_of_RADPO`, `feasibleRADPO_of_RACPO1`, `optRADPO_eq_optRACPO1`,
    `exists_optimalRACPO1_of_optimalRADPO`, `optimalRADPO_of_optimalRACPO1`,
    `optimalRADPO_of_optimalRACPO2`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators unitInterval

namespace Papers.arxiv_2607_02206

section Helpers

private lemma u_min_le_u_max_of_prob {Ω 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [Nonempty 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y)
    (hmax : ∀ a y, u a y ≤ u_max) (Y : Ω → 𝒜 → 𝒴) (P : Measure Ω) [IsProbabilityMeasure P] :
    u_min ≤ u_max := by
  let _ : Nonempty Ω := Measure.nonempty_of_neZero P
  obtain ⟨a₀⟩ := ‹Nonempty 𝒜›
  exact (hmin a₀ (Y (Classical.arbitrary Ω) a₀)).trans
    (hmax a₀ (Y (Classical.arbitrary Ω) a₀))

/-- For bounded `u`, the threshold worst-case utility `t ↦ infUtility u u_max {y | t ≤ u a y} a`
is monotone in `t : ℝ`. -/
theorem monotone_infUtility_setOf_ge {𝒜 𝒴 : Type*} {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (a : 𝒜) :
    Monotone fun t : ℝ ↦ infUtility u u_max {y | t ≤ u a y} a :=
  fun _ _ hle ↦ infUtility_antitone_set hmin hmax (fun _ hy ↦ hle.trans hy) a

/-- For bounded `u`, `t ↦ infUtility u u_max {y | t ≤ u a y} a` is Borel measurable. -/
theorem measurable_infUtility_setOf_ge {𝒜 𝒴 : Type*} {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (a : 𝒜) :
    Measurable fun t : ℝ ↦ infUtility u u_max {y | t ≤ u a y} a :=
  (monotone_infUtility_setOf_ge hmin hmax a).measurable

/-- Uncurried measurability of `nuRARand u u_max C` from coordinatewise measurability. -/
theorem measurable_nuRARand {𝒳 𝒜 𝒴 : Type*} [MeasurableSpace 𝒳] [Fintype 𝒜] [Nonempty 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ} {C : 𝒳 → 𝒜 → unitInterval → Set 𝒴}
    (hC_meas : ∀ a, Measurable fun p : 𝒳 × unitInterval ↦ infUtility u u_max (C p.1 a p.2) a) :
    Measurable (Function.uncurry (nuRARand u u_max C)) := by
  have h_eq : Function.uncurry (nuRARand u u_max C) =
      nuRA u u_max (fun (q : 𝒳 × unitInterval) a ↦ C q.1 a q.2) := by
    ext p
    rw [Function.uncurry_apply_pair, nuRARand_def, nuRA_def, nuRA_def]
  rw [h_eq]
  exact measurable_nuRA hC_meas

/-- Uncurried measurability of `piRARand u u_max C` from coordinatewise measurability. -/
theorem measurable_piRARand {𝒳 𝒜 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [Fintype 𝒜] [Nonempty 𝒜] {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ}
    {C : 𝒳 → 𝒜 → unitInterval → Set 𝒴}
    (hC_meas : ∀ a, Measurable fun p : 𝒳 × unitInterval ↦ infUtility u u_max (C p.1 a p.2) a) :
    Measurable (Function.uncurry (piRARand u u_max C)) := by
  have h_eq : Function.uncurry (piRARand u u_max C) =
      piRA u u_max (fun (q : 𝒳 × unitInterval) a ↦ C q.1 a q.2) := by
    ext p
    rw [Function.uncurry_apply_pair, piRARand_def, piRA_def, piRA_def]
  rw [h_eq]
  exact measurable_piRA hC_meas

/-- Integrability of `ω ↦ nuRA u u_max C (X ω)` under a finite measure when `u` is bounded. -/
theorem integrable_nuRA {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (hminmax : u_min ≤ u_max)
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : AEMeasurable X P)
    {C : 𝒳 → 𝒜 → Set 𝒴} (hC_meas : ∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a) :
    Integrable (fun ω ↦ nuRA u u_max C (X ω)) P := by
  have hmeas : Measurable (nuRA u u_max C) := measurable_nuRA hC_meas
  have hbdd : ∀ a, BddBelow (Set.range (u a)) :=
    fun a ↦ ⟨u_min, fun _ ⟨y, hy⟩ ↦ hy ▸ hmin a y⟩
  refine Integrable.of_bound (hmeas.comp_aemeasurable hX).aestronglyMeasurable
    (max |u_min| |u_max|) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hlo : u_min ≤ nuRA u u_max C (X ω) := u_min_le_nuRA hmin hminmax C (X ω)
  have hhi : nuRA u u_max C (X ω) ≤ u_max := nuRA_le_u_max hbdd hmax C (X ω)
  have hmin_neg : -max |u_min| |u_max| ≤ u_min := by
    rw [neg_le]
    exact (neg_le_abs u_min).trans (le_max_left _ _)
  exact ⟨hmin_neg.trans hlo, hhi.trans ((le_abs_self u_max).trans (le_max_right _ _))⟩

/-- Integrability of `ω ↦ nuRARand u u_max C (X ω) (Ξ ω)` under a finite measure. -/
theorem integrable_nuRARand {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) (hminmax : u_min ≤ u_max)
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : AEMeasurable X P)
    {Ξ : Ω → unitInterval} (hΞ : AEMeasurable Ξ P)
    {C : 𝒳 → 𝒜 → unitInterval → Set 𝒴}
    (hC_meas : ∀ a, Measurable fun p : 𝒳 × unitInterval ↦ infUtility u u_max (C p.1 a p.2) a) :
    Integrable (fun ω ↦ nuRARand u u_max C (X ω) (Ξ ω)) P := by
  have hmeas : Measurable (Function.uncurry (nuRARand u u_max C)) := measurable_nuRARand hC_meas
  have hbdd : ∀ a, BddBelow (Set.range (u a)) :=
    fun a ↦ ⟨u_min, fun _ ⟨y, hy⟩ ↦ hy ▸ hmin a y⟩
  refine Integrable.of_bound
    (hmeas.comp_aemeasurable (hX.prodMk hΞ)).aestronglyMeasurable
    (max |u_min| |u_max|) (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hlo : u_min ≤ nuRARand u u_max C (X ω) (Ξ ω) := by
    rw [nuRARand_def]
    exact u_min_le_nuRA hmin hminmax _ (X ω)
  have hhi : nuRARand u u_max C (X ω) (Ξ ω) ≤ u_max := by
    rw [nuRARand_def]
    exact nuRA_le_u_max hbdd hmax _ (X ω)
  have hmin_neg : -max |u_min| |u_max| ≤ u_min := by
    rw [neg_le]
    exact (neg_le_abs u_min).trans (le_max_left _ _)
  exact ⟨hmin_neg.trans hlo, hhi.trans ((le_abs_self u_max).trans (le_max_right _ _))⟩

end Helpers

section DeterministicPrograms

variable {Ω 𝒳 𝒜 𝒴 : Type*}

/-- Measurability condition for deterministic prediction sets `C : 𝒳 → 𝒜 → Set 𝒴`. -/
@[nolint defsWithUnderscore]
def IsMeasurablePredSet [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) : Prop :=
  (∀ a, MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ C p.1 a}) ∧
    (∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a)

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsMeasurablePredSet`. -/
theorem isMeasurablePredSet_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) :
    IsMeasurablePredSet u u_max C ↔
      (∀ a, MeasurableSet {p : 𝒳 × 𝒴 | p.2 ∈ C p.1 a}) ∧
        (∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a) := by
  rfl

/-- Feasibility predicate for `RA-DPO` (Eq. (RA-DPO)). -/
@[nolint defsWithUnderscore]
def IsFeasibleRADPO [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (π : 𝒳 → 𝒜) (η : 𝒳 → ℝ) : Prop :=
  Measurable π ∧ IsUtilityCertificate u u_max X Y π P α η

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsFeasibleRADPO`. -/
theorem isFeasibleRADPO_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (π : 𝒳 → 𝒜) (η : 𝒳 → ℝ) :
    IsFeasibleRADPO u u_max X Y P α π η ↔
      Measurable π ∧ IsUtilityCertificate u u_max X Y π P α η := by
  rfl

/-- Feasibility predicate for `RA-CPO-1` (Eq. (RA-CPO-1)). -/
@[nolint defsWithUnderscore]
def IsFeasibleRACPO1 [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) : Prop :=
  IsMeasurablePredSet u u_max C ∧ HasPolicyCoverage X Y (piRA u u_max C) C P α

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsFeasibleRACPO1`. -/
theorem isFeasibleRACPO1_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) :
    IsFeasibleRACPO1 u u_max X Y P α C ↔
      IsMeasurablePredSet u u_max C ∧ HasPolicyCoverage X Y (piRA u u_max C) C P α := by
  rfl

/-- Feasibility predicate for `RA-CPO-2` (Eq. (RA-CPO-2)). -/
@[nolint defsWithUnderscore]
def IsFeasibleRACPO2 [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) : Prop :=
  IsMeasurablePredSet u u_max C ∧ HasUniversalPolicyCoverage X Y C P α

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsFeasibleRACPO2`. -/
theorem isFeasibleRACPO2_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) :
    IsFeasibleRACPO2 u u_max X Y P α C ↔
      IsMeasurablePredSet u u_max C ∧ HasUniversalPolicyCoverage X Y C P α := by
  rfl

/-- Every feasible solution to `RA-CPO-2` is feasible for `RA-CPO-1`. -/
theorem feasibleRACPO1_of_RACPO2 [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ}
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} {P : Measure Ω} {α : ℝ} {C : 𝒳 → 𝒜 → Set 𝒴}
    (hC : IsFeasibleRACPO2 u u_max X Y P α C) :
    IsFeasibleRACPO1 u u_max X Y P α C := by
  rw [isFeasibleRACPO2_def] at hC
  obtain ⟨hC_meas, hC_univ⟩ := hC
  rw [hasUniversalPolicyCoverage_def] at hC_univ
  rw [isFeasibleRACPO1_def]
  exact ⟨hC_meas, hC_univ (piRA u u_max C) (measurable_piRA hC_meas.2)⟩

/-- Optimal value of `RA-DPO` (Eq. (RA-DPO)) in `EReal`. -/
@[nolint defsWithUnderscore]
noncomputable def optRADPO [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) : EReal :=
  sSup {v : EReal | ∃ π η, IsFeasibleRADPO u u_max X Y P α π η ∧
    v = ((∫ ω, η (X ω) ∂P : ℝ) : EReal)}

/-- Definitional equality for `Papers.arxiv_2607_02206.optRADPO`. -/
theorem optRADPO_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) :
    optRADPO u u_max X Y P α =
      sSup {v : EReal | ∃ π η, IsFeasibleRADPO u u_max X Y P α π η ∧
        v = ((∫ ω, η (X ω) ∂P : ℝ) : EReal)} := by
  rfl

/-- Any feasible `(π, η)` for `RA-DPO` has expected certificate at most `optRADPO`. -/
theorem le_optRADPO_of_feasible [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ} {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴}
    {P : Measure Ω} {α : ℝ} {π : 𝒳 → 𝒜} {η : 𝒳 → ℝ}
    (h : IsFeasibleRADPO u u_max X Y P α π η) :
    ((∫ ω, η (X ω) ∂P : ℝ) : EReal) ≤ optRADPO u u_max X Y P α :=
  le_sSup ⟨π, η, h, rfl⟩

/-- Every measurable policy `π` has `riskObjective u u_max X Y π P α ≤ optRADPO`. -/
theorem riskObjective_le_optRADPO [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ} {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴}
    {P : Measure Ω} {α : ℝ} {π : 𝒳 → 𝒜} (hπ : Measurable π) :
    riskObjective u u_max X Y π P α ≤ optRADPO u u_max X Y P α := by
  rw [riskObjective_def]
  refine sSup_le ?_
  rintro _ ⟨η, hη, rfl⟩
  exact le_optRADPO_of_feasible ⟨hπ, hη⟩

/-- `optRADPO` equals the supremum of `riskObjective` over all measurable policies. -/
theorem optRADPO_eq_iSup_riskObjective [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) :
    optRADPO u u_max X Y P α =
      ⨆ π : {π : 𝒳 → 𝒜 // Measurable π}, riskObjective u u_max X Y π.1 P α := by
  refine le_antisymm ?_ (iSup_le fun π ↦ riskObjective_le_optRADPO π.2)
  refine sSup_le ?_
  rintro _ ⟨π, η, ⟨hπ, hη⟩, rfl⟩
  exact (integral_le_riskObjective hη).trans (le_iSup (fun π' : {π : 𝒳 → 𝒜 // Measurable π} ↦
    riskObjective u u_max X Y π'.1 P α) ⟨π, hπ⟩)

/-- Optimal value of `RA-CPO-1` (Eq. (RA-CPO-1)) in `EReal`. -/
@[nolint defsWithUnderscore]
noncomputable def optRACPO1 [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) : EReal :=
  sSup ((fun C ↦ ((∫ ω, nuRA u u_max C (X ω) ∂P : ℝ) : EReal)) ''
    {C | IsFeasibleRACPO1 u u_max X Y P α C})

/-- Definitional equality for `Papers.arxiv_2607_02206.optRACPO1`. -/
theorem optRACPO1_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) :
    optRACPO1 u u_max X Y P α =
      sSup ((fun C ↦ ((∫ ω, nuRA u u_max C (X ω) ∂P : ℝ) : EReal)) ''
        {C | IsFeasibleRACPO1 u u_max X Y P α C}) := by
  rfl

/-- Any feasible `C` for `RA-CPO-1` has objective at most `optRACPO1`. -/
theorem le_optRACPO1_of_feasible [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ} {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴}
    {P : Measure Ω} {α : ℝ} {C : 𝒳 → 𝒜 → Set 𝒴} (hC : IsFeasibleRACPO1 u u_max X Y P α C) :
    ((∫ ω, nuRA u u_max C (X ω) ∂P : ℝ) : EReal) ≤ optRACPO1 u u_max X Y P α :=
  le_sSup ⟨C, hC, rfl⟩

/-- Optimal value of `RA-CPO-2` (Eq. (RA-CPO-2)) in `EReal`. -/
@[nolint defsWithUnderscore]
noncomputable def optRACPO2 [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (P : Measure Ω) (α : ℝ) : EReal :=
  sSup ((fun C ↦ ((∫ ω, nuRA u u_max C (X ω) ∂P : ℝ) : EReal)) ''
    {C | IsFeasibleRACPO2 u u_max X Y P α C})

/-- Definitional equality for `Papers.arxiv_2607_02206.optRACPO2`. -/
theorem optRACPO2_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (P : Measure Ω) (α : ℝ) :
    optRACPO2 u u_max X Y P α =
      sSup ((fun C ↦ ((∫ ω, nuRA u u_max C (X ω) ∂P : ℝ) : EReal)) ''
        {C | IsFeasibleRACPO2 u u_max X Y P α C}) := by
  rfl

/-- Any feasible `C` for `RA-CPO-2` has objective at most `optRACPO2`. -/
theorem le_optRACPO2_of_feasible [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ}
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} {P : Measure Ω} {α : ℝ} {C : 𝒳 → 𝒜 → Set 𝒴}
    (hC : IsFeasibleRACPO2 u u_max X Y P α C) :
    ((∫ ω, nuRA u u_max C (X ω) ∂P : ℝ) : EReal) ≤ optRACPO2 u u_max X Y P α :=
  le_sSup ⟨C, hC, rfl⟩

/-- Optimality predicate for `RA-DPO` (Eq. (RA-DPO)). -/
@[nolint defsWithUnderscore]
def IsOptimalRADPO [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (π : 𝒳 → 𝒜) (η : 𝒳 → ℝ) : Prop :=
  IsFeasibleRADPO u u_max X Y P α π η ∧
    ((∫ ω, η (X ω) ∂P : ℝ) : EReal) = optRADPO u u_max X Y P α

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsOptimalRADPO`. -/
theorem isOptimalRADPO_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (π : 𝒳 → 𝒜) (η : 𝒳 → ℝ) :
    IsOptimalRADPO u u_max X Y P α π η ↔
      IsFeasibleRADPO u u_max X Y P α π η ∧
        ((∫ ω, η (X ω) ∂P : ℝ) : EReal) = optRADPO u u_max X Y P α := by
  rfl

/-- Optimality predicate for `RA-CPO-1` (Eq. (RA-CPO-1)). -/
@[nolint defsWithUnderscore]
def IsOptimalRACPO1 [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) : Prop :=
  IsFeasibleRACPO1 u u_max X Y P α C ∧
    ((∫ ω, nuRA u u_max C (X ω) ∂P : ℝ) : EReal) = optRACPO1 u u_max X Y P α

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsOptimalRACPO1`. -/
theorem isOptimalRACPO1_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (P : Measure Ω) (α : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) :
    IsOptimalRACPO1 u u_max X Y P α C ↔
      IsFeasibleRACPO1 u u_max X Y P α C ∧
        ((∫ ω, nuRA u u_max C (X ω) ∂P : ℝ) : EReal) = optRACPO1 u u_max X Y P α := by
  rfl

/-- Optimality predicate for `RA-CPO-2` (Eq. (RA-CPO-2)). -/
@[nolint defsWithUnderscore]
def IsOptimalRACPO2 [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (P : Measure Ω) (α : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) : Prop :=
  IsFeasibleRACPO2 u u_max X Y P α C ∧
    ((∫ ω, nuRA u u_max C (X ω) ∂P : ℝ) : EReal) = optRACPO2 u u_max X Y P α

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsOptimalRACPO2`. -/
theorem isOptimalRACPO2_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (P : Measure Ω) (α : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) :
    IsOptimalRACPO2 u u_max X Y P α C ↔
      IsFeasibleRACPO2 u u_max X Y P α C ∧
        ((∫ ω, nuRA u u_max C (X ω) ∂P : ℝ) : EReal) = optRACPO2 u u_max X Y P α := by
  rfl

end DeterministicPrograms

section RandomizedPrograms

variable {Ω 𝒳 𝒜 𝒴 : Type*}

/-- Measurability condition for randomized prediction sets `C : 𝒳 → 𝒜 → unitInterval → Set 𝒴`. -/
@[nolint defsWithUnderscore]
def IsMeasurableRandPredSet [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) : Prop :=
  (∀ a, MeasurableSet {p : (𝒳 × unitInterval) × 𝒴 | p.2 ∈ C p.1.1 a p.1.2}) ∧
    (∀ a, Measurable fun p : 𝒳 × unitInterval ↦ infUtility u u_max (C p.1 a p.2) a)

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsMeasurableRandPredSet`. -/
theorem isMeasurableRandPredSet_def [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) :
    IsMeasurableRandPredSet u u_max C ↔
      (∀ a, MeasurableSet {p : (𝒳 × unitInterval) × 𝒴 | p.2 ∈ C p.1.1 a p.1.2}) ∧
        (∀ a, Measurable fun p : 𝒳 × unitInterval ↦ infUtility u u_max (C p.1 a p.2) a) := by
  rfl

/-- Feasibility predicate for randomized `RA-DPO` (Eq. (RA-DPO-Rand)). -/
@[nolint defsWithUnderscore]
def IsFeasibleRADPORand [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ)
    (π : 𝒳 → unitInterval → 𝒜) (ν : 𝒳 → unitInterval → ℝ) : Prop :=
  Measurable (Function.uncurry π) ∧ Measurable (Function.uncurry ν) ∧
    (∀ x ξ, ν x ξ ≤ u_max) ∧ Integrable (fun ω ↦ ν (X ω) (Ξ ω)) P ∧
    ENNReal.ofReal (1 - α) ≤
      P {ω | ν (X ω) (Ξ ω) ≤ u (π (X ω) (Ξ ω)) (Y ω (π (X ω) (Ξ ω)))}

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsFeasibleRADPORand`. -/
theorem isFeasibleRADPORand_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ)
    (π : 𝒳 → unitInterval → 𝒜) (ν : 𝒳 → unitInterval → ℝ) :
    IsFeasibleRADPORand u u_max X Y Ξ P α π ν ↔
      Measurable (Function.uncurry π) ∧ Measurable (Function.uncurry ν) ∧
        (∀ x ξ, ν x ξ ≤ u_max) ∧ Integrable (fun ω ↦ ν (X ω) (Ξ ω)) P ∧
        ENNReal.ofReal (1 - α) ≤
          P {ω | ν (X ω) (Ξ ω) ≤ u (π (X ω) (Ξ ω)) (Y ω (π (X ω) (Ξ ω)))} := by
  rfl

/-- Policy-induced coverage for a randomized policy `π : 𝒳 → unitInterval → 𝒜`. -/
@[nolint defsWithUnderscore]
def HasRandPolicyCoverage [MeasurableSpace Ω] (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (π : 𝒳 → unitInterval → 𝒜)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) (P : Measure Ω) (α : ℝ) : Prop :=
  ENNReal.ofReal (1 - α) ≤ P {ω | Y ω (π (X ω) (Ξ ω)) ∈ C (X ω) (π (X ω) (Ξ ω)) (Ξ ω)}

/-- Definitional characterization of `Papers.arxiv_2607_02206.HasRandPolicyCoverage`. -/
@[simp, grind =]
theorem hasRandPolicyCoverage_def [MeasurableSpace Ω] (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (π : 𝒳 → unitInterval → 𝒜)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) (P : Measure Ω) (α : ℝ) :
    HasRandPolicyCoverage X Y Ξ π C P α ↔
      ENNReal.ofReal (1 - α) ≤
        P {ω | Y ω (π (X ω) (Ξ ω)) ∈ C (X ω) (π (X ω) (Ξ ω)) (Ξ ω)} := by
  rfl

/-- Universal randomized policy coverage (Eq. (RA-CPO-2-Rand)). -/
@[nolint defsWithUnderscore]
def HasUniversalRandPolicyCoverage [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (Ξ : Ω → unitInterval)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) (P : Measure Ω) (α : ℝ) : Prop :=
  ∀ π : 𝒳 → unitInterval → 𝒜, Measurable (Function.uncurry π) →
    HasRandPolicyCoverage X Y Ξ π C P α

/-- Definitional characterization of
`Papers.arxiv_2607_02206.HasUniversalRandPolicyCoverage`. -/
theorem hasUniversalRandPolicyCoverage_def [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒜] (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (Ξ : Ω → unitInterval)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) (P : Measure Ω) (α : ℝ) :
    HasUniversalRandPolicyCoverage X Y Ξ C P α ↔
      ∀ π : 𝒳 → unitInterval → 𝒜, Measurable (Function.uncurry π) →
        HasRandPolicyCoverage X Y Ξ π C P α := by
  rfl

/-- Feasibility predicate for `RA-CPO-1-Rand` (Eq. (RA-CPO-1-Rand)). -/
@[nolint defsWithUnderscore]
def IsFeasibleRACPO1Rand [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) : Prop :=
  IsMeasurableRandPredSet u u_max C ∧
    HasRandPolicyCoverage X Y Ξ (piRARand u u_max C) C P α

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsFeasibleRACPO1Rand`. -/
theorem isFeasibleRACPO1Rand_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) :
    IsFeasibleRACPO1Rand u u_max X Y Ξ P α C ↔
      IsMeasurableRandPredSet u u_max C ∧
        HasRandPolicyCoverage X Y Ξ (piRARand u u_max C) C P α := by
  rfl

/-- Feasibility predicate for `RA-CPO-2-Rand` (Eq. (RA-CPO-2-Rand)). -/
@[nolint defsWithUnderscore]
def IsFeasibleRACPO2Rand [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) : Prop :=
  IsMeasurableRandPredSet u u_max C ∧ HasUniversalRandPolicyCoverage X Y Ξ C P α

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsFeasibleRACPO2Rand`. -/
theorem isFeasibleRACPO2Rand_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) :
    IsFeasibleRACPO2Rand u u_max X Y Ξ P α C ↔
      IsMeasurableRandPredSet u u_max C ∧ HasUniversalRandPolicyCoverage X Y Ξ C P α := by
  rfl

/-- Every feasible solution to `RA-CPO-2-Rand` is feasible for `RA-CPO-1-Rand`. -/
theorem feasibleRACPO1Rand_of_RACPO2Rand [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] {u : 𝒜 → 𝒴 → ℝ}
    {u_max : ℝ} {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} {Ξ : Ω → unitInterval} {P : Measure Ω}
    {α : ℝ} {C : 𝒳 → 𝒜 → unitInterval → Set 𝒴}
    (hC : IsFeasibleRACPO2Rand u u_max X Y Ξ P α C) :
    IsFeasibleRACPO1Rand u u_max X Y Ξ P α C := by
  rw [isFeasibleRACPO2Rand_def] at hC
  obtain ⟨hC_meas, hC_univ⟩ := hC
  rw [hasUniversalRandPolicyCoverage_def] at hC_univ
  rw [isFeasibleRACPO1Rand_def]
  exact ⟨hC_meas, hC_univ (piRARand u u_max C) (measurable_piRARand hC_meas.2)⟩

/-- Optimal value of `RA-DPO-Rand` (Eq. (RA-DPO-Rand)) in `EReal`. -/
@[nolint defsWithUnderscore]
noncomputable def optRADPORand [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ) : EReal :=
  sSup {v : EReal | ∃ π ν, IsFeasibleRADPORand u u_max X Y Ξ P α π ν ∧
    v = ((∫ ω, ν (X ω) (Ξ ω) ∂P : ℝ) : EReal)}

/-- Definitional equality for `Papers.arxiv_2607_02206.optRADPORand`. -/
theorem optRADPORand_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ) :
    optRADPORand u u_max X Y Ξ P α =
      sSup {v : EReal | ∃ π ν, IsFeasibleRADPORand u u_max X Y Ξ P α π ν ∧
        v = ((∫ ω, ν (X ω) (Ξ ω) ∂P : ℝ) : EReal)} := by
  rfl

/-- Any feasible `(π, ν)` for `RA-DPO-Rand` has objective at most `optRADPORand`. -/
theorem le_optRADPORand_of_feasible [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ} {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴}
    {Ξ : Ω → unitInterval} {P : Measure Ω} {α : ℝ}
    {π : 𝒳 → unitInterval → 𝒜} {ν : 𝒳 → unitInterval → ℝ}
    (h : IsFeasibleRADPORand u u_max X Y Ξ P α π ν) :
    ((∫ ω, ν (X ω) (Ξ ω) ∂P : ℝ) : EReal) ≤ optRADPORand u u_max X Y Ξ P α :=
  le_sSup ⟨π, ν, h, rfl⟩

/-- Optimal value of `RA-CPO-1-Rand` (Eq. (RA-CPO-1-Rand)) in `EReal`. -/
@[nolint defsWithUnderscore]
noncomputable def optRACPO1Rand [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ) : EReal :=
  sSup ((fun C ↦ ((∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P : ℝ) : EReal)) ''
    {C | IsFeasibleRACPO1Rand u u_max X Y Ξ P α C})

/-- Definitional equality for `Papers.arxiv_2607_02206.optRACPO1Rand`. -/
theorem optRACPO1Rand_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ) :
    optRACPO1Rand u u_max X Y Ξ P α =
      sSup ((fun C ↦ ((∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P : ℝ) : EReal)) ''
        {C | IsFeasibleRACPO1Rand u u_max X Y Ξ P α C}) := by
  rfl

/-- Any feasible `C` for `RA-CPO-1-Rand` has objective at most `optRACPO1Rand`. -/
theorem le_optRACPO1Rand_of_feasible [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ} {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴}
    {Ξ : Ω → unitInterval} {P : Measure Ω} {α : ℝ}
    {C : 𝒳 → 𝒜 → unitInterval → Set 𝒴} (hC : IsFeasibleRACPO1Rand u u_max X Y Ξ P α C) :
    ((∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P : ℝ) : EReal) ≤
      optRACPO1Rand u u_max X Y Ξ P α :=
  le_sSup ⟨C, hC, rfl⟩

/-- Optimal value of `RA-CPO-2-Rand` (Eq. (RA-CPO-2-Rand)) in `EReal`. -/
@[nolint defsWithUnderscore]
noncomputable def optRACPO2Rand [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ) : EReal :=
  sSup ((fun C ↦ ((∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P : ℝ) : EReal)) ''
    {C | IsFeasibleRACPO2Rand u u_max X Y Ξ P α C})

/-- Definitional equality for `Papers.arxiv_2607_02206.optRACPO2Rand`. -/
theorem optRACPO2Rand_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ) :
    optRACPO2Rand u u_max X Y Ξ P α =
      sSup ((fun C ↦ ((∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P : ℝ) : EReal)) ''
        {C | IsFeasibleRACPO2Rand u u_max X Y Ξ P α C}) := by
  rfl

/-- Any feasible `C` for `RA-CPO-2-Rand` has objective at most `optRACPO2Rand`. -/
theorem le_optRACPO2Rand_of_feasible [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] {u : 𝒜 → 𝒴 → ℝ} {u_max : ℝ}
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} {Ξ : Ω → unitInterval} {P : Measure Ω} {α : ℝ}
    {C : 𝒳 → 𝒜 → unitInterval → Set 𝒴} (hC : IsFeasibleRACPO2Rand u u_max X Y Ξ P α C) :
    ((∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P : ℝ) : EReal) ≤
      optRACPO2Rand u u_max X Y Ξ P α :=
  le_sSup ⟨C, hC, rfl⟩

/-- Optimality predicate for `RA-DPO-Rand` (Eq. (RA-DPO-Rand)). -/
@[nolint defsWithUnderscore]
def IsOptimalRADPORand [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ)
    (π : 𝒳 → unitInterval → 𝒜) (ν : 𝒳 → unitInterval → ℝ) : Prop :=
  IsFeasibleRADPORand u u_max X Y Ξ P α π ν ∧
    ((∫ ω, ν (X ω) (Ξ ω) ∂P : ℝ) : EReal) = optRADPORand u u_max X Y Ξ P α

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsOptimalRADPORand`. -/
theorem isOptimalRADPORand_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ)
    (π : 𝒳 → unitInterval → 𝒜) (ν : 𝒳 → unitInterval → ℝ) :
    IsOptimalRADPORand u u_max X Y Ξ P α π ν ↔
      IsFeasibleRADPORand u u_max X Y Ξ P α π ν ∧
        ((∫ ω, ν (X ω) (Ξ ω) ∂P : ℝ) : EReal) = optRADPORand u u_max X Y Ξ P α := by
  rfl

/-- Optimality predicate for `RA-CPO-1-Rand` (Eq. (RA-CPO-1-Rand)). -/
@[nolint defsWithUnderscore]
def IsOptimalRACPO1Rand [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) : Prop :=
  IsFeasibleRACPO1Rand u u_max X Y Ξ P α C ∧
    ((∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P : ℝ) : EReal) = optRACPO1Rand u u_max X Y Ξ P α

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsOptimalRACPO1Rand`. -/
theorem isOptimalRACPO1Rand_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴)
    (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) :
    IsOptimalRACPO1Rand u u_max X Y Ξ P α C ↔
      IsFeasibleRACPO1Rand u u_max X Y Ξ P α C ∧
        ((∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P : ℝ) : EReal) =
          optRACPO1Rand u u_max X Y Ξ P α := by
  rfl

/-- Optimality predicate for `RA-CPO-2-Rand` (Eq. (RA-CPO-2-Rand)). -/
@[nolint defsWithUnderscore]
def IsOptimalRACPO2Rand [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) : Prop :=
  IsFeasibleRACPO2Rand u u_max X Y Ξ P α C ∧
    ((∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P : ℝ) : EReal) = optRACPO2Rand u u_max X Y Ξ P α

/-- Definitional characterization of `Papers.arxiv_2607_02206.IsOptimalRACPO2Rand`. -/
theorem isOptimalRACPO2Rand_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒴] [Fintype 𝒜] [Nonempty 𝒜] (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ)
    (X : Ω → 𝒳) (Y : Ω → 𝒜 → 𝒴) (Ξ : Ω → unitInterval) (P : Measure Ω) (α : ℝ)
    (C : 𝒳 → 𝒜 → unitInterval → Set 𝒴) :
    IsOptimalRACPO2Rand u u_max X Y Ξ P α C ↔
      IsFeasibleRACPO2Rand u u_max X Y Ξ P α C ∧
        ((∫ ω, nuRARand u u_max C (X ω) (Ξ ω) ∂P : ℝ) : EReal) =
          optRACPO2Rand u u_max X Y Ξ P α := by
  rfl

end RandomizedPrograms

section EquivalenceCPO

private lemma measurableSet_policy_graph {𝒳' 𝒜 𝒴 : Type*} [MeasurableSpace 𝒳']
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [Finite 𝒜] [MeasurableSpace 𝒴]
    {π : 𝒳' → 𝒜} (hπ : Measurable π) {C : 𝒳' → 𝒜 → Set 𝒴}
    (hC_graph : ∀ a, MeasurableSet {p : 𝒳' × 𝒴 | p.2 ∈ C p.1 a}) :
    MeasurableSet {q : 𝒳' × (𝒜 → 𝒴) | q.2 (π q.1) ∈ C q.1 (π q.1)} := by
  have h_eq : {q : 𝒳' × (𝒜 → 𝒴) | q.2 (π q.1) ∈ C q.1 (π q.1)} =
      ⋃ a : 𝒜, ({q : 𝒳' × (𝒜 → 𝒴) | π q.1 = a} ∩ {q : 𝒳' × (𝒜 → 𝒴) | q.2 a ∈ C q.1 a}) := by
    ext q
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h ↦ ⟨π q.1, rfl, h⟩, fun ⟨a, ha, h⟩ ↦ ha ▸ h⟩
  rw [h_eq]
  refine MeasurableSet.iUnion fun a ↦ MeasurableSet.inter ?_ ?_
  · exact (hπ.comp measurable_fst) (measurableSet_singleton a)
  · change MeasurableSet ((fun q : 𝒳' × (𝒜 → 𝒴) ↦ (q.1, q.2 a)) ⁻¹'
      {p : 𝒳' × 𝒴 | p.2 ∈ C p.1 a})
    exact (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd)) (hC_graph a)

private lemma exists_universal_cov_of_disintegration {Ω 𝒳' 𝒜 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳'] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [Fintype 𝒜]
    [Nonempty 𝒜] [MeasurableSpace 𝒴] {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {Z : Ω → 𝒳'} {Y : Ω → 𝒜 → 𝒴} {P : Measure Ω} {α : ℝ}
    (κ : Kernel 𝒳' (𝒜 → 𝒴)) [IsMarkovKernel κ]
    (h_disint : ∀ E : Set (𝒳' × (𝒜 → 𝒴)), MeasurableSet E →
      P {ω | (Z ω, Y ω) ∈ E} = ∫⁻ ω, κ (Z ω) (Prod.mk (Z ω) ⁻¹' E) ∂P)
    {C₁ : 𝒳' → 𝒜 → Set 𝒴}
    (hC₁_graph : ∀ a, MeasurableSet {p : 𝒳' × 𝒴 | p.2 ∈ C₁ p.1 a})
    (hC₁_inf : ∀ a, Measurable fun x ↦ infUtility u u_max (C₁ x a) a)
    (hC₁_cov : ENNReal.ofReal (1 - α) ≤
      P {ω | Y ω (piRA u u_max C₁ (Z ω)) ∈ C₁ (Z ω) (piRA u u_max C₁ (Z ω))}) :
    ∃ C₂ : 𝒳' → 𝒜 → Set 𝒴,
      IsMeasurablePredSet u u_max C₂ ∧
      (∀ π : 𝒳' → 𝒜, Measurable π →
        ENNReal.ofReal (1 - α) ≤ P {ω | Y ω (π (Z ω)) ∈ C₂ (Z ω) (π (Z ω))}) ∧
      ∀ x, nuRA u u_max C₂ x = nuRA u u_max C₁ x := by
  classical
  let p_cov : 𝒳' → 𝒜 → ℝ≥0∞ := fun x a ↦ κ x {y : 𝒜 → 𝒴 | y a ∈ C₁ x a}
  let β : 𝒳' → ℝ≥0∞ := fun x ↦ p_cov x (piRA u u_max C₁ x)
  let C₂ : 𝒳' → 𝒜 → Set 𝒴 := fun x a ↦ if β x ≤ p_cov x a then C₁ x a else Set.univ
  have hp_cov_meas : ∀ a : 𝒜, Measurable fun x ↦ p_cov x a := by
    intro a
    have hE_a : MeasurableSet {q : 𝒳' × (𝒜 → 𝒴) | q.2 a ∈ C₁ q.1 a} := by
      change MeasurableSet ((fun q : 𝒳' × (𝒜 → 𝒴) ↦ (q.1, q.2 a)) ⁻¹'
        {p : 𝒳' × 𝒴 | p.2 ∈ C₁ p.1 a})
      exact (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd)) (hC₁_graph a)
    exact Kernel.measurable_kernel_prodMk_left hE_a
  have hpi₁_meas : Measurable (piRA u u_max C₁) := measurable_piRA hC₁_inf
  have hβ_meas : Measurable β := by
    have hE_ra : MeasurableSet {q : 𝒳' × (𝒜 → 𝒴) |
        q.2 (piRA u u_max C₁ q.1) ∈ C₁ q.1 (piRA u u_max C₁ q.1)} :=
      measurableSet_policy_graph hpi₁_meas hC₁_graph
    exact Kernel.measurable_kernel_prodMk_left hE_ra
  have hA_meas : ∀ a : 𝒜, MeasurableSet {x : 𝒳' | β x ≤ p_cov x a} :=
    fun a ↦ measurableSet_le hβ_meas (hp_cov_meas a)
  have hC₂_meas : IsMeasurablePredSet u u_max C₂ := by
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · have hset : {p : 𝒳' × 𝒴 | p.2 ∈ C₂ p.1 a} =
          ({p : 𝒳' × 𝒴 | β p.1 ≤ p_cov p.1 a} ∩ {p : 𝒳' × 𝒴 | p.2 ∈ C₁ p.1 a}) ∪
            {p : 𝒳' × 𝒴 | β p.1 ≤ p_cov p.1 a}ᶜ := by
        ext p
        by_cases hle : β p.1 ≤ p_cov p.1 a <;> simp [C₂, hle]
      rw [hset]
      have hA_prod : MeasurableSet {p : 𝒳' × 𝒴 | β p.1 ≤ p_cov p.1 a} :=
        measurable_fst (hA_meas a)
      exact (hA_prod.inter (hC₁_graph a)).union hA_prod.compl
    · have hite : (fun x : 𝒳' ↦ infUtility u u_max (C₂ x a) a) =
          fun x : 𝒳' ↦ if β x ≤ p_cov x a then infUtility u u_max (C₁ x a) a
            else infUtility u u_max Set.univ a := by
        ext x
        by_cases hle : β x ≤ p_cov x a <;> simp [C₂, hle]
      rw [hite]
      exact Measurable.ite (hA_meas a) (hC₁_inf a) measurable_const
  have h_nu_eq : ∀ x, nuRA u u_max C₂ x = nuRA u u_max C₁ x := by
    intro x
    refine le_antisymm ?_ ?_
    · refine nuRA_antitone_set hmin hmax (fun a y hy ↦ ?_)
      by_cases hle : β x ≤ p_cov x a <;> simp [C₂, hle, hy]
    · have h_at_pi : C₂ x (piRA u u_max C₁ x) = C₁ x (piRA u u_max C₁ x) := by
        simp [C₂, β]
      rw [← infUtility_piRA_eq_nuRA u u_max C₁ x, ← h_at_pi]
      exact infUtility_le_nuRA u u_max C₂ x (piRA u u_max C₁ x)
  have hC₂_cov : ∀ π : 𝒳' → 𝒜, Measurable π →
      ENNReal.ofReal (1 - α) ≤ P {ω | Y ω (π (Z ω)) ∈ C₂ (Z ω) (π (Z ω))} := by
    intro π hπ
    let E_ra : Set (𝒳' × (𝒜 → 𝒴)) :=
      {q | q.2 (piRA u u_max C₁ q.1) ∈ C₁ q.1 (piRA u u_max C₁ q.1)}
    let E_π : Set (𝒳' × (𝒜 → 𝒴)) := {q | q.2 (π q.1) ∈ C₂ q.1 (π q.1)}
    have hE_ra_meas : MeasurableSet E_ra := measurableSet_policy_graph hpi₁_meas hC₁_graph
    have hE_π_meas : MeasurableSet E_π := measurableSet_policy_graph hπ hC₂_meas.1
    have hcov_ra : P {ω | Y ω (piRA u u_max C₁ (Z ω)) ∈ C₁ (Z ω) (piRA u u_max C₁ (Z ω))} =
        ∫⁻ ω, β (Z ω) ∂P := h_disint E_ra hE_ra_meas
    have hcov_π : P {ω | Y ω (π (Z ω)) ∈ C₂ (Z ω) (π (Z ω))} =
        ∫⁻ ω, κ (Z ω) {y : 𝒜 → 𝒴 | y (π (Z ω)) ∈ C₂ (Z ω) (π (Z ω))} ∂P :=
      h_disint E_π hE_π_meas
    rw [hcov_ra] at hC₁_cov
    rw [hcov_π]
    refine hC₁_cov.trans (lintegral_mono fun ω ↦ ?_)
    by_cases hle : β (Z ω) ≤ p_cov (Z ω) (π (Z ω))
    · change β (Z ω) ≤ κ (Z ω) {y : 𝒜 → 𝒴 | y (π (Z ω)) ∈ C₂ (Z ω) (π (Z ω))}
      have h_eq_set : {y : 𝒜 → 𝒴 | y (π (Z ω)) ∈ C₂ (Z ω) (π (Z ω))} =
          {y : 𝒜 → 𝒴 | y (π (Z ω)) ∈ C₁ (Z ω) (π (Z ω))} := by
        ext y
        simp [C₂, hle]
      rw [h_eq_set]
      exact hle
    · have huniv : {y : 𝒜 → 𝒴 | y (π (Z ω)) ∈ C₂ (Z ω) (π (Z ω))} = Set.univ := by
        ext y
        simp [C₂, hle]
      rw [huniv, measure_univ]
      exact (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])
  exact ⟨C₂, hC₂_meas, hC₂_cov, h_nu_eq⟩

private lemma measure_event_eq_lintegral_condDistrib_det {Ω 𝒳 𝒜 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Finite 𝒜] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {E : Set (𝒳 × (𝒜 → 𝒴))} (hE : MeasurableSet E) :
    P {ω | (X ω, Y ω) ∈ E} =
      ∫⁻ ω, condDistrib Y X P (X ω) (Prod.mk (X ω) ⁻¹' E) ∂P := by
  let κ : Kernel 𝒳 (𝒜 → 𝒴) := condDistrib Y X P
  have hY_meas : Measurable Y := measurable_pi_iff.mpr hY
  have h_meas_fn : Measurable fun x ↦ κ x (Prod.mk x ⁻¹' E) :=
    Kernel.measurable_kernel_prodMk_left hE
  calc P {ω | (X ω, Y ω) ∈ E}
      = (P.map fun ω ↦ (X ω, Y ω)) E := by
          rw [Measure.map_apply (hX.prodMk hY_meas) hE]; rfl
    _ = ((P.map X) ⊗ₘ κ) E := by
          rw [compProd_map_condDistrib hX.aemeasurable hY_meas.aemeasurable]
    _ = ∫⁻ x, κ x (Prod.mk x ⁻¹' E) ∂(P.map X) := Measure.compProd_apply hE
    _ = ∫⁻ ω, κ (X ω) (Prod.mk (X ω) ⁻¹' E) ∂P := lintegral_map h_meas_fn hX

private lemma measure_event_eq_lintegral_condDistrib_rand {Ω 𝒳 𝒜 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Finite 𝒜] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P)
    {E : Set ((𝒳 × unitInterval) × (𝒜 → 𝒴))} (hE : MeasurableSet E) :
    P {ω | ((X ω, Ξ ω), Y ω) ∈ E} =
      ∫⁻ ω, condDistrib Y X P (X ω) (Prod.mk (X ω, Ξ ω) ⁻¹' E) ∂P := by
  let κ : Kernel 𝒳 (𝒜 → 𝒴) := condDistrib Y X P
  let κ' : Kernel (𝒳 × unitInterval) (𝒜 → 𝒴) := κ.comap Prod.fst measurable_fst
  have hY_meas : Measurable Y := measurable_pi_iff.mpr hY
  have hXY_meas : Measurable fun ω ↦ (X ω, Y ω) := hX.prodMk hY_meas
  have hXΞ_ae : AEMeasurable (fun ω ↦ (X ω, Ξ ω)) P :=
    hX.aemeasurable.prodMk hΞ_law.aemeasurable
  have hX_indep_Ξ : IndepFun X Ξ P := by
    have h := hΞ_indep.symm.comp measurable_fst measurable_id
    simpa [Function.comp_def] using h
  have h_map_XΞ : P.map (fun ω ↦ (X ω, Ξ ω)) = (P.map X).prod volume := by
    rw [hX_indep_Ξ.map_prod_eq_prod_map_map hX.aemeasurable hΞ_law.aemeasurable,
      hΞ_law.map_eq]
  have h_meas_fn : Measurable fun p : 𝒳 × unitInterval ↦ κ p.1 (Prod.mk p ⁻¹' E) := by
    have h_eq : (fun p : 𝒳 × unitInterval ↦ κ p.1 (Prod.mk p ⁻¹' E)) =
        fun p ↦ κ' p (Prod.mk p ⁻¹' E) := by
      ext p
      dsimp only [κ']
      rw [Kernel.comap_apply]
    rw [h_eq]
    exact Kernel.measurable_kernel_prodMk_left (κ := κ') hE
  let f_swap : (𝒳 × (𝒜 → 𝒴)) × unitInterval → (𝒳 × unitInterval) × (𝒜 → 𝒴) :=
    fun q ↦ ((q.1.1, q.2), q.1.2)
  have hf_swap : Measurable f_swap :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)
  have h_map_prod : P.map (fun ω ↦ ((X ω, Y ω), Ξ ω)) =
      ((P.map X) ⊗ₘ κ).prod volume := by
    rw [hΞ_indep.symm.map_prod_eq_prod_map_map hXY_meas.aemeasurable hΞ_law.aemeasurable,
      compProd_map_condDistrib hX.aemeasurable hY_meas.aemeasurable, hΞ_law.map_eq]
  calc P {ω | ((X ω, Ξ ω), Y ω) ∈ E}
      = P ((fun ω ↦ ((X ω, Y ω), Ξ ω)) ⁻¹' (f_swap ⁻¹' E)) := rfl
    _ = (P.map fun ω ↦ ((X ω, Y ω), Ξ ω)) (f_swap ⁻¹' E) :=
          (Measure.map_apply_of_aemeasurable
            (hXY_meas.aemeasurable.prodMk hΞ_law.aemeasurable) (hf_swap hE)).symm
    _ = (((P.map X) ⊗ₘ κ).prod volume) (f_swap ⁻¹' E) := by rw [h_map_prod]
    _ = ∫⁻ ξ : unitInterval,
          ((P.map X) ⊗ₘ κ) ((fun xy : 𝒳 × (𝒜 → 𝒴) ↦ (xy, ξ)) ⁻¹' (f_swap ⁻¹' E))
          ∂volume :=
          Measure.prod_apply_symm (hf_swap hE)
    _ = ∫⁻ ξ : unitInterval,
          ∫⁻ x : 𝒳, κ x (Prod.mk (x, ξ) ⁻¹' E) ∂(P.map X) ∂volume := by
          refine lintegral_congr fun ξ ↦ ?_
          have hsec : MeasurableSet
              ((fun xy : 𝒳 × (𝒜 → 𝒴) ↦ (xy, ξ)) ⁻¹' (f_swap ⁻¹' E)) :=
            measurable_prodMk_right (hf_swap hE)
          exact Measure.compProd_apply (μ := P.map X) (κ := κ) hsec
    _ = ∫⁻ p : 𝒳 × unitInterval, κ p.1 (Prod.mk p ⁻¹' E) ∂((P.map X).prod volume) :=
          (lintegral_prod_symm (fun p : 𝒳 × unitInterval ↦ κ p.1 (Prod.mk p ⁻¹' E))
            h_meas_fn.aemeasurable).symm
    _ = ∫⁻ p : 𝒳 × unitInterval, κ p.1 (Prod.mk p ⁻¹' E) ∂(P.map fun ω ↦ (X ω, Ξ ω)) := by
          rw [h_map_XΞ]
    _ = ∫⁻ ω, κ (X ω) (Prod.mk (X ω, Ξ ω) ⁻¹' E) ∂P :=
          lintegral_map' h_meas_fn.aemeasurable hXΞ_ae

variable {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [Fintype 𝒜] [Nonempty 𝒜]
  [MeasurableSpace 𝒴]

/-- Step 1 of Theorem A.3: from any feasible solution `C₁` of
`RA-CPO-1-Rand`, construct `C₂` feasible for `RA-CPO-2-Rand` with identical pointwise
risk-averse utility `nuRARand u u_max C₂ x ξ = nuRARand u u_max C₁ x ξ`. -/
theorem exists_feasibleRACPO2Rand_of_RACPO1Rand [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) {α : ℝ}
    {C₁ : 𝒳 → 𝒜 → unitInterval → Set 𝒴} (hC₁ : IsFeasibleRACPO1Rand u u_max X Y Ξ P α C₁) :
    ∃ C₂ : 𝒳 → 𝒜 → unitInterval → Set 𝒴,
      IsFeasibleRACPO2Rand u u_max X Y Ξ P α C₂ ∧
        ∀ x ξ, nuRARand u u_max C₂ x ξ = nuRARand u u_max C₁ x ξ := by
  rw [isFeasibleRACPO1Rand_def] at hC₁
  obtain ⟨⟨hC₁_graph, hC₁_inf⟩, hC₁_cov⟩ := hC₁
  rw [hasRandPolicyCoverage_def] at hC₁_cov
  let κ' : Kernel (𝒳 × unitInterval) (𝒜 → 𝒴) :=
    (condDistrib Y X P).comap Prod.fst measurable_fst
  let C₁' : (𝒳 × unitInterval) → 𝒜 → Set 𝒴 := fun p a ↦ C₁ p.1 a p.2
  have h_disint : ∀ E : Set ((𝒳 × unitInterval) × (𝒜 → 𝒴)), MeasurableSet E →
      P {ω | ((X ω, Ξ ω), Y ω) ∈ E} =
        ∫⁻ ω, κ' (X ω, Ξ ω) (Prod.mk (X ω, Ξ ω) ⁻¹' E) ∂P := fun E hE ↦ by
    simpa [κ', Kernel.comap_apply] using
      measure_event_eq_lintegral_condDistrib_rand hX hY hΞ_law hΞ_indep hE
  have hC₁'_cov : ENNReal.ofReal (1 - α) ≤ P {ω | Y ω (piRA u u_max C₁' (X ω, Ξ ω)) ∈
      C₁' (X ω, Ξ ω) (piRA u u_max C₁' (X ω, Ξ ω))} := by
    have hpi_eq : ∀ x ξ, piRA u u_max C₁' (x, ξ) = piRARand u u_max C₁ x ξ := fun x ξ ↦ by
      rw [piRARand_def, piRA_def, piRA_def]
    simpa [C₁', hpi_eq] using hC₁_cov
  obtain ⟨C₂', hC₂'_meas, hC₂'_cov, h_nu_eq⟩ := exists_universal_cov_of_disintegration hmin hmax
    κ' h_disint hC₁_graph hC₁_inf hC₁'_cov
  let C₂ : 𝒳 → 𝒜 → unitInterval → Set 𝒴 := fun x a ξ ↦ C₂' (x, ξ) a
  refine ⟨C₂, (isFeasibleRACPO2Rand_def u u_max X Y Ξ P α C₂).mpr ⟨hC₂'_meas, ?_⟩, fun x ξ ↦ ?_⟩
  · rw [hasUniversalRandPolicyCoverage_def]
    intro π hπ
    rw [hasRandPolicyCoverage_def]
    exact hC₂'_cov (Function.uncurry π) hπ
  · rw [nuRARand_def, nuRARand_def]
    simpa [C₂, C₁', nuRA_def] using h_nu_eq (x, ξ)

/-- **Theorem A.3** (objective equality): `optRACPO1Rand = optRACPO2Rand`. -/
theorem optRACPO1Rand_eq_optRACPO2Rand [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) (α : ℝ) :
    optRACPO1Rand u u_max X Y Ξ P α = optRACPO2Rand u u_max X Y Ξ P α := by
  refine le_antisymm ?_ ?_
  · rw [optRACPO1Rand_def]
    refine sSup_le ?_
    rintro _ ⟨C₁, hC₁, rfl⟩
    dsimp only
    obtain ⟨C₂, hC₂, h_eq⟩ :=
      exists_feasibleRACPO2Rand_of_RACPO1Rand hmin hmax hX hY hΞ_law hΞ_indep hC₁
    have hint_eq : (∫ ω, nuRARand u u_max C₁ (X ω) (Ξ ω) ∂P) =
        ∫ ω, nuRARand u u_max C₂ (X ω) (Ξ ω) ∂P := by
      simp_rw [h_eq]
    rw [hint_eq]
    exact le_optRACPO2Rand_of_feasible hC₂
  · rw [optRACPO2Rand_def]
    refine sSup_le ?_
    rintro _ ⟨C₂, hC₂, rfl⟩
    exact le_optRACPO1Rand_of_feasible (feasibleRACPO1Rand_of_RACPO2Rand hC₂)

/-- **Theorem A.3** (forward optimal-solution transfer): from any optimal
solution `C₁` to `RA-CPO-1-Rand`, there exists an optimal solution `C₂` to `RA-CPO-2-Rand` with
identical expected risk-averse utility. -/
theorem exists_optimalRACPO2Rand_of_optimalRACPO1Rand [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) {α : ℝ}
    {C₁ : 𝒳 → 𝒜 → unitInterval → Set 𝒴} (hC₁ : IsOptimalRACPO1Rand u u_max X Y Ξ P α C₁) :
    ∃ C₂ : 𝒳 → 𝒜 → unitInterval → Set 𝒴,
      IsOptimalRACPO2Rand u u_max X Y Ξ P α C₂ ∧
        (∫ ω, nuRARand u u_max C₂ (X ω) (Ξ ω) ∂P) =
          ∫ ω, nuRARand u u_max C₁ (X ω) (Ξ ω) ∂P := by
  rw [isOptimalRACPO1Rand_def] at hC₁
  obtain ⟨C₂, hC₂_feas, h_eq⟩ :=
    exists_feasibleRACPO2Rand_of_RACPO1Rand hmin hmax hX hY hΞ_law hΞ_indep hC₁.1
  have hint_eq : (∫ ω, nuRARand u u_max C₂ (X ω) (Ξ ω) ∂P) =
      ∫ ω, nuRARand u u_max C₁ (X ω) (Ξ ω) ∂P := by
    simp_rw [h_eq]
  refine ⟨C₂, (isOptimalRACPO2Rand_def u u_max X Y Ξ P α C₂).mpr ⟨hC₂_feas, ?_⟩, hint_eq⟩
  rw [hint_eq, hC₁.2, optRACPO1Rand_eq_optRACPO2Rand hmin hmax hX hY hΞ_law hΞ_indep α]

/-- **Theorem A.3** (converse optimal-solution transfer): any optimal solution
`C₂` to `RA-CPO-2-Rand` is also an optimal solution to `RA-CPO-1-Rand`. -/
theorem optimalRACPO1Rand_of_optimalRACPO2Rand [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) {α : ℝ}
    {C₂ : 𝒳 → 𝒜 → unitInterval → Set 𝒴} (hC₂ : IsOptimalRACPO2Rand u u_max X Y Ξ P α C₂) :
    IsOptimalRACPO1Rand u u_max X Y Ξ P α C₂ := by
  rw [isOptimalRACPO2Rand_def] at hC₂
  rw [isOptimalRACPO1Rand_def]
  exact ⟨feasibleRACPO1Rand_of_RACPO2Rand hC₂.1,
    hC₂.2.trans (optRACPO1Rand_eq_optRACPO2Rand hmin hmax hX hY hΞ_law hΞ_indep α).symm⟩

/-- Step 1 of Theorem 3.2: from any feasible solution `C₁` to `RA-CPO-1`,
construct `C₂` feasible for `RA-CPO-2` with identical pointwise risk-averse utility
`nuRA u u_max C₂ x = nuRA u u_max C₁ x`. -/
theorem exists_feasibleRACPO2_of_RACPO1 [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {C₁ : 𝒳 → 𝒜 → Set 𝒴} (hC₁ : IsFeasibleRACPO1 u u_max X Y P α C₁) :
    ∃ C₂ : 𝒳 → 𝒜 → Set 𝒴,
      IsFeasibleRACPO2 u u_max X Y P α C₂ ∧
        ∀ x, nuRA u u_max C₂ x = nuRA u u_max C₁ x := by
  rw [isFeasibleRACPO1_def] at hC₁
  obtain ⟨⟨hC₁_graph, hC₁_inf⟩, hC₁_cov⟩ := hC₁
  rw [hasPolicyCoverage_def] at hC₁_cov
  obtain ⟨C₂, hC₂_meas, hC₂_cov, h_nu_eq⟩ := exists_universal_cov_of_disintegration hmin hmax
    (condDistrib Y X P)
    (fun E hE ↦ measure_event_eq_lintegral_condDistrib_det hX hY hE)
    hC₁_graph hC₁_inf hC₁_cov
  refine ⟨C₂, (isFeasibleRACPO2_def u u_max X Y P α C₂).mpr ⟨hC₂_meas, ?_⟩, h_nu_eq⟩
  rw [hasUniversalPolicyCoverage_def]
  intro π hπ
  rw [hasPolicyCoverage_def]
  exact hC₂_cov π hπ

/-- **Theorem 3.2** (objective equality): `optRACPO1 = optRACPO2`. -/
theorem optRACPO1_eq_optRACPO2 [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {P : Measure Ω} [IsProbabilityMeasure P] (α : ℝ) :
    optRACPO1 u u_max X Y P α = optRACPO2 u u_max X Y P α := by
  refine le_antisymm ?_ ?_
  · rw [optRACPO1_def]
    refine sSup_le ?_
    rintro _ ⟨C₁, hC₁, rfl⟩
    dsimp only
    obtain ⟨C₂, hC₂, h_eq⟩ := exists_feasibleRACPO2_of_RACPO1 hmin hmax hX hY hC₁
    have hint_eq : (∫ ω, nuRA u u_max C₁ (X ω) ∂P) = ∫ ω, nuRA u u_max C₂ (X ω) ∂P := by
      simp_rw [h_eq]
    rw [hint_eq]
    exact le_optRACPO2_of_feasible hC₂
  · rw [optRACPO2_def]
    refine sSup_le ?_
    rintro _ ⟨C₂, hC₂, rfl⟩
    exact le_optRACPO1_of_feasible (feasibleRACPO1_of_RACPO2 hC₂)

/-- **Theorem 3.2** (forward optimal-solution transfer): from any optimal
solution `C₁` to `RA-CPO-1`, there exists an optimal solution `C₂` to `RA-CPO-2` with identical
expected risk-averse utility. -/
theorem exists_optimalRACPO2_of_optimalRACPO1 [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {C₁ : 𝒳 → 𝒜 → Set 𝒴} (hC₁ : IsOptimalRACPO1 u u_max X Y P α C₁) :
    ∃ C₂ : 𝒳 → 𝒜 → Set 𝒴,
      IsOptimalRACPO2 u u_max X Y P α C₂ ∧
        (∫ ω, nuRA u u_max C₂ (X ω) ∂P) = ∫ ω, nuRA u u_max C₁ (X ω) ∂P := by
  rw [isOptimalRACPO1_def] at hC₁
  obtain ⟨C₂, hC₂_feas, h_eq⟩ := exists_feasibleRACPO2_of_RACPO1 hmin hmax hX hY hC₁.1
  have hint_eq : (∫ ω, nuRA u u_max C₂ (X ω) ∂P) = ∫ ω, nuRA u u_max C₁ (X ω) ∂P := by
    simp_rw [h_eq]
  refine ⟨C₂, (isOptimalRACPO2_def u u_max X Y P α C₂).mpr ⟨hC₂_feas, ?_⟩, hint_eq⟩
  rw [hint_eq, hC₁.2, optRACPO1_eq_optRACPO2 hmin hmax hX hY α]

/-- **Theorem 3.2** (converse optimal-solution transfer): any optimal solution
`C₂` to `RA-CPO-2` is also an optimal solution to `RA-CPO-1`. -/
theorem optimalRACPO1_of_optimalRACPO2 [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {C₂ : 𝒳 → 𝒜 → Set 𝒴} (hC₂ : IsOptimalRACPO2 u u_max X Y P α C₂) :
    IsOptimalRACPO1 u u_max X Y P α C₂ := by
  rw [isOptimalRACPO2_def] at hC₂
  rw [isOptimalRACPO1_def]
  exact ⟨feasibleRACPO1_of_RACPO2 hC₂.1,
    hC₂.2.trans (optRACPO1_eq_optRACPO2 hmin hmax hX hY α).symm⟩

end EquivalenceCPO

section EquivalenceDPOCPO

private lemma exists_threshold_pred_set {Ω 𝒳' 𝒜 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳'] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [Fintype 𝒜]
    [Nonempty 𝒜] [MeasurableSpace 𝒴] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {Z : Ω → 𝒳'} {Y : Ω → 𝒜 → 𝒴} {P : Measure Ω} {α : ℝ}
    {π : 𝒳' → 𝒜} (hπ : Measurable π) {η : 𝒳' → ℝ} (hη : Measurable η)
    (hη_le : ∀ x, η x ≤ u_max)
    (hcov : ENNReal.ofReal (1 - α) ≤ P {ω | η (Z ω) ≤ u (π (Z ω)) (Y ω (π (Z ω)))}) :
    ∃ C₁ : 𝒳' → 𝒜 → Set 𝒴,
      IsMeasurablePredSet u u_max C₁ ∧
      ENNReal.ofReal (1 - α) ≤
        P {ω | Y ω (piRA u u_max C₁ (Z ω)) ∈ C₁ (Z ω) (piRA u u_max C₁ (Z ω))} ∧
      ∀ x, η x ≤ nuRA u u_max C₁ x := by
  classical
  let C₁ : 𝒳' → 𝒜 → Set 𝒴 := fun x a ↦ if a = π x then {y | η x ≤ u a y} else Set.univ
  have hC₁_meas : IsMeasurablePredSet u u_max C₁ := by
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · have hE_eq : MeasurableSet {p : 𝒳' × 𝒴 | π p.1 = a} :=
        (hπ.comp measurable_fst) (measurableSet_singleton a)
      have hE_ge : MeasurableSet {p : 𝒳' × 𝒴 | η p.1 ≤ u a p.2} :=
        measurableSet_le (hη.comp measurable_fst) ((hu a).comp measurable_snd)
      have hset : {p : 𝒳' × 𝒴 | p.2 ∈ C₁ p.1 a} =
          ({p : 𝒳' × 𝒴 | π p.1 = a} ∩ {p : 𝒳' × 𝒴 | η p.1 ≤ u a p.2}) ∪
            {p : 𝒳' × 𝒴 | π p.1 = a}ᶜ := by
        ext p
        simp only [C₁, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
        by_cases heq : a = π p.1
        · simp [heq]
        · simp [heq, ne_comm]
      rw [hset]
      exact (hE_eq.inter hE_ge).union hE_eq.compl
    · have hE_eq : MeasurableSet {x : 𝒳' | π x = a} := hπ (measurableSet_singleton a)
      have hite : (fun x : 𝒳' ↦ infUtility u u_max (C₁ x a) a) =
          fun x : 𝒳' ↦ if π x = a then infUtility u u_max {y | η x ≤ u a y} a
            else infUtility u u_max Set.univ a := by
        ext x
        by_cases heq : a = π x
        · simp [C₁, heq]
        · simp [C₁, heq, ne_comm]
      rw [hite]
      exact Measurable.ite hE_eq ((measurable_infUtility_setOf_ge hmin hmax a).comp hη)
        measurable_const
  have hC₁_cov : ENNReal.ofReal (1 - α) ≤
      P {ω | Y ω (piRA u u_max C₁ (Z ω)) ∈ C₁ (Z ω) (piRA u u_max C₁ (Z ω))} := by
    refine hcov.trans (measure_mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq] at hω ⊢
    by_cases heq : piRA u u_max C₁ (Z ω) = π (Z ω)
    · rw [heq]
      simpa [C₁] using hω
    · simp [C₁, heq]
  have h_le : ∀ x, η x ≤ nuRA u u_max C₁ x := by
    intro x
    have h1 : η x ≤ infUtility u u_max (C₁ x (π x)) (π x) := by
      simpa [C₁] using le_infUtility_setOf_ge (hη_le x) (π x)
    exact h1.trans (infUtility_le_nuRA u u_max C₁ x (π x))
  exact ⟨C₁, hC₁_meas, hC₁_cov, h_le⟩

variable {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒜] [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]

/-- Step 1 of Theorem A.4: from any feasible solution `(π, ν)` to
`RA-DPO-Rand`, construct `C₁` feasible for `RA-CPO-1-Rand` such that
`ν x ξ ≤ nuRARand u u_max C₁ x ξ` everywhere. -/
theorem exists_feasibleRACPO1Rand_of_RADPORand [MeasurableSingletonClass 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} {Ξ : Ω → unitInterval}
    {P : Measure Ω} {α : ℝ} {π : 𝒳 → unitInterval → 𝒜} {ν : 𝒳 → unitInterval → ℝ}
    (h : IsFeasibleRADPORand u u_max X Y Ξ P α π ν) :
    ∃ C₁ : 𝒳 → 𝒜 → unitInterval → Set 𝒴,
      IsFeasibleRACPO1Rand u u_max X Y Ξ P α C₁ ∧
        ∀ x ξ, ν x ξ ≤ nuRARand u u_max C₁ x ξ := by
  rw [isFeasibleRADPORand_def] at h
  obtain ⟨hπ, hν, hν_le, _, hcov⟩ := h
  obtain ⟨C₁', hC₁'_meas, hC₁'_cov, h_le⟩ := exists_threshold_pred_set hu hmin hmax hπ hν
    (fun p ↦ hν_le p.1 p.2) (Z := fun ω ↦ (X ω, Ξ ω)) hcov
  let C₁ : 𝒳 → 𝒜 → unitInterval → Set 𝒴 := fun x a ξ ↦ C₁' (x, ξ) a
  have hpi_eq : ∀ x ξ, piRARand u u_max C₁ x ξ = piRA u u_max C₁' (x, ξ) := fun x ξ ↦ by
    rw [piRARand_def, piRA_def, piRA_def]
  have hnu_eq : ∀ x ξ, nuRARand u u_max C₁ x ξ = nuRA u u_max C₁' (x, ξ) := fun x ξ ↦ by
    rw [nuRARand_def, nuRA_def, nuRA_def]
  refine ⟨C₁, (isFeasibleRACPO1Rand_def u u_max X Y Ξ P α C₁).mpr ⟨hC₁'_meas, ?_⟩, fun x ξ ↦ ?_⟩
  · simpa [hasRandPolicyCoverage_def, C₁, hpi_eq] using hC₁'_cov
  · rw [hnu_eq]
    exact h_le (x, ξ)

/-- Step 2 of Theorem A.4: from any feasible `C₁` to `RA-CPO-1-Rand`,
`(piRARand u u_max C₁, nuRARand u u_max C₁)` is feasible for `RA-DPO-Rand`. -/
theorem feasibleRADPORand_of_RACPO1Rand {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → 𝒜 → 𝒴)
    {Ξ : Ω → unitInterval} (hΞ : AEMeasurable Ξ P) {α : ℝ}
    {C₁ : 𝒳 → 𝒜 → unitInterval → Set 𝒴} (hC₁ : IsFeasibleRACPO1Rand u u_max X Y Ξ P α C₁) :
    IsFeasibleRADPORand u u_max X Y Ξ P α (piRARand u u_max C₁) (nuRARand u u_max C₁) := by
  rw [isFeasibleRACPO1Rand_def] at hC₁
  obtain ⟨⟨_, hC₁_inf⟩, hC₁_cov⟩ := hC₁
  have hminmax : u_min ≤ u_max := u_min_le_u_max_of_prob hmin hmax Y P
  have hbdd : ∀ a, BddBelow (Set.range (u a)) :=
    fun a ↦ ⟨u_min, fun _ ⟨y, hy⟩ ↦ hy ▸ hmin a y⟩
  rw [isFeasibleRADPORand_def]
  refine ⟨measurable_piRARand hC₁_inf, measurable_nuRARand hC₁_inf, fun x ξ ↦ ?_, ?_, ?_⟩
  · rw [nuRARand_def]
    exact nuRA_le_u_max hbdd hmax (fun x' a ↦ C₁ x' a ξ) x
  · exact integrable_nuRARand hmin hmax hminmax hX.aemeasurable hΞ hC₁_inf
  · rw [hasRandPolicyCoverage_def] at hC₁_cov
    refine hC₁_cov.trans (measure_mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq] at hω ⊢
    rw [← infUtility_piRARand_eq_nuRARand u u_max C₁ (X ω) (Ξ ω)]
    exact infUtility_le_of_mem hmin u_max hω (piRARand u u_max C₁ (X ω) (Ξ ω))

/-- **Theorem A.4** (objective equality):
`optRADPORand = optRACPO1Rand`. -/
theorem optRADPORand_eq_optRACPO1Rand [MeasurableSingletonClass 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → 𝒜 → 𝒴)
    {Ξ : Ω → unitInterval} (hΞ : AEMeasurable Ξ P) (α : ℝ) :
    optRADPORand u u_max X Y Ξ P α = optRACPO1Rand u u_max X Y Ξ P α := by
  have hminmax : u_min ≤ u_max := u_min_le_u_max_of_prob hmin hmax Y P
  refine le_antisymm ?_ ?_
  · rw [optRADPORand_def]
    refine sSup_le ?_
    rintro _ ⟨π, ν, hfeas, rfl⟩
    obtain ⟨C₁, hC₁_feas, h_le⟩ := exists_feasibleRACPO1Rand_of_RADPORand hu hmin hmax hfeas
    have hint_ν : Integrable (fun ω ↦ ν (X ω) (Ξ ω)) P :=
      ((isFeasibleRADPORand_def u u_max X Y Ξ P α π ν).mp hfeas).2.2.2.1
    have hint_C₁ : Integrable (fun ω ↦ nuRARand u u_max C₁ (X ω) (Ξ ω)) P :=
      integrable_nuRARand hmin hmax hminmax hX.aemeasurable hΞ
        ((isFeasibleRACPO1Rand_def u u_max X Y Ξ P α C₁).mp hC₁_feas).1.2
    have hint_le : (∫ ω, ν (X ω) (Ξ ω) ∂P) ≤ ∫ ω, nuRARand u u_max C₁ (X ω) (Ξ ω) ∂P :=
      integral_mono hint_ν hint_C₁ fun ω ↦ h_le (X ω) (Ξ ω)
    exact (EReal.coe_le_coe_iff.mpr hint_le).trans (le_optRACPO1Rand_of_feasible hC₁_feas)
  · rw [optRACPO1Rand_def]
    refine sSup_le ?_
    rintro _ ⟨C₁, hC₁_feas, rfl⟩
    exact le_optRADPORand_of_feasible
      (feasibleRADPORand_of_RACPO1Rand hmin hmax hX Y hΞ hC₁_feas)

/-- **Theorem A.4** (forward optimal-solution transfer): from any optimal
`(π, ν)` to `RA-DPO-Rand`, construct an optimal `C₁` to `RA-CPO-1-Rand` with equal expected
objective. -/
theorem exists_optimalRACPO1Rand_of_optimalRADPORand [MeasurableSingletonClass 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → 𝒜 → 𝒴)
    {Ξ : Ω → unitInterval} (hΞ : AEMeasurable Ξ P) {α : ℝ}
    {π : 𝒳 → unitInterval → 𝒜} {ν : 𝒳 → unitInterval → ℝ}
    (hopt : IsOptimalRADPORand u u_max X Y Ξ P α π ν) :
    ∃ C₁ : 𝒳 → 𝒜 → unitInterval → Set 𝒴,
      IsOptimalRACPO1Rand u u_max X Y Ξ P α C₁ ∧
        (∫ ω, nuRARand u u_max C₁ (X ω) (Ξ ω) ∂P) = ∫ ω, ν (X ω) (Ξ ω) ∂P := by
  have hminmax : u_min ≤ u_max := u_min_le_u_max_of_prob hmin hmax Y P
  rw [isOptimalRADPORand_def] at hopt
  obtain ⟨C₁, hC₁_feas, h_le⟩ := exists_feasibleRACPO1Rand_of_RADPORand hu hmin hmax hopt.1
  have hint_ν : Integrable (fun ω ↦ ν (X ω) (Ξ ω)) P :=
    ((isFeasibleRADPORand_def u u_max X Y Ξ P α π ν).mp hopt.1).2.2.2.1
  have hint_C₁ : Integrable (fun ω ↦ nuRARand u u_max C₁ (X ω) (Ξ ω)) P :=
    integrable_nuRARand hmin hmax hminmax hX.aemeasurable hΞ
      ((isFeasibleRACPO1Rand_def u u_max X Y Ξ P α C₁).mp hC₁_feas).1.2
  have h_eq_ereal : ((∫ ω, nuRARand u u_max C₁ (X ω) (Ξ ω) ∂P : ℝ) : EReal) =
      optRACPO1Rand u u_max X Y Ξ P α := by
    refine le_antisymm (le_optRACPO1Rand_of_feasible hC₁_feas) ?_
    rw [← optRADPORand_eq_optRACPO1Rand hu hmin hmax hX Y hΞ α, ← hopt.2, EReal.coe_le_coe_iff]
    exact integral_mono hint_ν hint_C₁ fun ω ↦ h_le (X ω) (Ξ ω)
  have h_eq_real : (∫ ω, nuRARand u u_max C₁ (X ω) (Ξ ω) ∂P) = ∫ ω, ν (X ω) (Ξ ω) ∂P := by
    rw [← EReal.coe_eq_coe_iff, h_eq_ereal,
      ← optRADPORand_eq_optRACPO1Rand hu hmin hmax hX Y hΞ α, ← hopt.2]
  exact ⟨C₁, (isOptimalRACPO1Rand_def u u_max X Y Ξ P α C₁).mpr ⟨hC₁_feas, h_eq_ereal⟩, h_eq_real⟩

/-- **Theorem A.4** (converse optimal-solution transfer): for any optimal
`C₁` to `RA-CPO-1-Rand`, `(piRARand u u_max C₁, nuRARand u u_max C₁)` is optimal for
`RA-DPO-Rand`. -/
theorem optimalRADPORand_of_optimalRACPO1Rand [MeasurableSingletonClass 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → 𝒜 → 𝒴)
    {Ξ : Ω → unitInterval} (hΞ : AEMeasurable Ξ P) {α : ℝ}
    {C₁ : 𝒳 → 𝒜 → unitInterval → Set 𝒴} (hopt : IsOptimalRACPO1Rand u u_max X Y Ξ P α C₁) :
    IsOptimalRADPORand u u_max X Y Ξ P α (piRARand u u_max C₁) (nuRARand u u_max C₁) := by
  rw [isOptimalRACPO1Rand_def] at hopt
  rw [isOptimalRADPORand_def]
  exact ⟨feasibleRADPORand_of_RACPO1Rand hmin hmax hX Y hΞ hopt.1,
    hopt.2.trans (optRADPORand_eq_optRACPO1Rand hu hmin hmax hX Y hΞ α).symm⟩

/-- Equivalence of all three randomized objectives: `optRADPORand = optRACPO2Rand`. -/
theorem optRADPORand_eq_optRACPO2Rand [MeasurableSingletonClass 𝒜] [StandardBorelSpace 𝒴]
    [Nonempty 𝒴] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) (α : ℝ) :
    optRADPORand u u_max X Y Ξ P α = optRACPO2Rand u u_max X Y Ξ P α :=
  (optRADPORand_eq_optRACPO1Rand hu hmin hmax hX Y hΞ_law.aemeasurable α).trans
    (optRACPO1Rand_eq_optRACPO2Rand hmin hmax hX hY hΞ_law hΞ_indep α)

/-- Any optimal `C₂` to `RA-CPO-2-Rand` induces an optimal `(piRARand, nuRARand)` for
`RA-DPO-Rand`. -/
theorem optimalRADPORand_of_optimalRACPO2Rand [MeasurableSingletonClass 𝒜] [StandardBorelSpace 𝒴]
    [Nonempty 𝒴] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {Ξ : Ω → unitInterval} (hΞ_law : HasLaw Ξ volume P)
    (hΞ_indep : IndepFun Ξ (fun ω ↦ (X ω, Y ω)) P) {α : ℝ}
    {C₂ : 𝒳 → 𝒜 → unitInterval → Set 𝒴} (hopt : IsOptimalRACPO2Rand u u_max X Y Ξ P α C₂) :
    IsOptimalRADPORand u u_max X Y Ξ P α (piRARand u u_max C₂) (nuRARand u u_max C₂) :=
  optimalRADPORand_of_optimalRACPO1Rand hu hmin hmax hX Y hΞ_law.aemeasurable
    (optimalRACPO1Rand_of_optimalRACPO2Rand hmin hmax hX hY hΞ_law hΞ_indep hopt)

/-- Step 1 of Theorem 3.1: from any feasible `(π, η)` to `RA-DPO`, construct `C₁`
feasible for `RA-CPO-1` such that `η x ≤ nuRA u u_max C₁ x` everywhere. -/
theorem exists_feasibleRACPO1_of_RADPO [MeasurableSingletonClass 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} {Y : Ω → 𝒜 → 𝒴} {P : Measure Ω} {α : ℝ} {π : 𝒳 → 𝒜} {η : 𝒳 → ℝ}
    (h : IsFeasibleRADPO u u_max X Y P α π η) :
    ∃ C₁ : 𝒳 → 𝒜 → Set 𝒴,
      IsFeasibleRACPO1 u u_max X Y P α C₁ ∧ ∀ x, η x ≤ nuRA u u_max C₁ x := by
  rw [isFeasibleRADPO_def, isUtilityCertificate_def] at h
  obtain ⟨hπ, hη_meas, hη_le, _, hcov⟩ := h
  obtain ⟨C₁, hC₁_meas, hC₁_cov, h_le⟩ :=
    exists_threshold_pred_set hu hmin hmax hπ hη_meas hη_le hcov
  exact ⟨C₁, (isFeasibleRACPO1_def u u_max X Y P α C₁).mpr
    ⟨hC₁_meas, (hasPolicyCoverage_def X Y (piRA u u_max C₁) C₁ P α).mpr hC₁_cov⟩, h_le⟩

/-- Step 2 of Theorem 3.1: from any feasible `C₁` to `RA-CPO-1`,
`(piRA u u_max C₁, nuRA u u_max C₁)` is feasible for `RA-DPO`. -/
theorem feasibleRADPO_of_RACPO1 {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → 𝒜 → 𝒴)
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {C₁ : 𝒳 → 𝒜 → Set 𝒴} (hC₁ : IsFeasibleRACPO1 u u_max X Y P α C₁) :
    IsFeasibleRADPO u u_max X Y P α (piRA u u_max C₁) (nuRA u u_max C₁) := by
  rw [isFeasibleRACPO1_def] at hC₁
  obtain ⟨⟨_, hC₁_inf⟩, hC₁_cov⟩ := hC₁
  have hminmax : u_min ≤ u_max := u_min_le_u_max_of_prob hmin hmax Y P
  have hbdd : ∀ a, BddBelow (Set.range (u a)) :=
    fun a ↦ ⟨u_min, fun _ ⟨y, hy⟩ ↦ hy ▸ hmin a y⟩
  rw [isFeasibleRADPO_def, isUtilityCertificate_def]
  refine ⟨measurable_piRA hC₁_inf, measurable_nuRA hC₁_inf, fun x ↦ nuRA_le_u_max hbdd hmax C₁ x,
    integrable_nuRA hmin hmax hminmax hX.aemeasurable hC₁_inf, ?_⟩
  rw [hasPolicyCoverage_def] at hC₁_cov
  refine hC₁_cov.trans (measure_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq] at hω ⊢
  rw [← infUtility_piRA_eq_nuRA u u_max C₁ (X ω)]
  exact infUtility_le_of_mem hmin u_max hω (piRA u u_max C₁ (X ω))

/-- **Theorem 3.1** (objective equality): `optRADPO = optRACPO1`. -/
theorem optRADPO_eq_optRACPO1 [MeasurableSingletonClass 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → 𝒜 → 𝒴)
    {P : Measure Ω} [IsProbabilityMeasure P] (α : ℝ) :
    optRADPO u u_max X Y P α = optRACPO1 u u_max X Y P α := by
  have hminmax : u_min ≤ u_max := u_min_le_u_max_of_prob hmin hmax Y P
  refine le_antisymm ?_ ?_
  · rw [optRADPO_def]
    refine sSup_le ?_
    rintro _ ⟨π, η, hfeas, rfl⟩
    obtain ⟨C₁, hC₁_feas, h_le⟩ := exists_feasibleRACPO1_of_RADPO hu hmin hmax hfeas
    have hint_η : Integrable (fun ω ↦ η (X ω)) P :=
      ((isUtilityCertificate_def u u_max X Y π P α η).mp
        ((isFeasibleRADPO_def u u_max X Y P α π η).mp hfeas).2).2.2.1
    have hint_C₁ : Integrable (fun ω ↦ nuRA u u_max C₁ (X ω)) P :=
      integrable_nuRA hmin hmax hminmax hX.aemeasurable
        ((isFeasibleRACPO1_def u u_max X Y P α C₁).mp hC₁_feas).1.2
    have hint_le : (∫ ω, η (X ω) ∂P) ≤ ∫ ω, nuRA u u_max C₁ (X ω) ∂P :=
      integral_mono hint_η hint_C₁ fun ω ↦ h_le (X ω)
    exact (EReal.coe_le_coe_iff.mpr hint_le).trans (le_optRACPO1_of_feasible hC₁_feas)
  · rw [optRACPO1_def]
    refine sSup_le ?_
    rintro _ ⟨C₁, hC₁_feas, rfl⟩
    exact le_optRADPO_of_feasible (feasibleRADPO_of_RACPO1 hmin hmax hX Y hC₁_feas)

/-- **Theorem 3.1** (forward optimal-solution transfer): from any optimal
`(π, η)` to `RA-DPO`, construct an optimal `C₁` to `RA-CPO-1` with equal expected objective. -/
theorem exists_optimalRACPO1_of_optimalRADPO [MeasurableSingletonClass 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → 𝒜 → 𝒴)
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {π : 𝒳 → 𝒜} {η : 𝒳 → ℝ}
    (hopt : IsOptimalRADPO u u_max X Y P α π η) :
    ∃ C₁ : 𝒳 → 𝒜 → Set 𝒴,
      IsOptimalRACPO1 u u_max X Y P α C₁ ∧
        (∫ ω, nuRA u u_max C₁ (X ω) ∂P) = ∫ ω, η (X ω) ∂P := by
  have hminmax : u_min ≤ u_max := u_min_le_u_max_of_prob hmin hmax Y P
  rw [isOptimalRADPO_def] at hopt
  obtain ⟨C₁, hC₁_feas, h_le⟩ := exists_feasibleRACPO1_of_RADPO hu hmin hmax hopt.1
  have hint_η : Integrable (fun ω ↦ η (X ω)) P :=
    ((isUtilityCertificate_def u u_max X Y π P α η).mp
      ((isFeasibleRADPO_def u u_max X Y P α π η).mp hopt.1).2).2.2.1
  have hint_C₁ : Integrable (fun ω ↦ nuRA u u_max C₁ (X ω)) P :=
    integrable_nuRA hmin hmax hminmax hX.aemeasurable
      ((isFeasibleRACPO1_def u u_max X Y P α C₁).mp hC₁_feas).1.2
  have h_eq_ereal : ((∫ ω, nuRA u u_max C₁ (X ω) ∂P : ℝ) : EReal) =
      optRACPO1 u u_max X Y P α := by
    refine le_antisymm (le_optRACPO1_of_feasible hC₁_feas) ?_
    rw [← optRADPO_eq_optRACPO1 hu hmin hmax hX Y α, ← hopt.2, EReal.coe_le_coe_iff]
    exact integral_mono hint_η hint_C₁ fun ω ↦ h_le (X ω)
  have h_eq_real : (∫ ω, nuRA u u_max C₁ (X ω) ∂P) = ∫ ω, η (X ω) ∂P := by
    rw [← EReal.coe_eq_coe_iff, h_eq_ereal, ← optRADPO_eq_optRACPO1 hu hmin hmax hX Y α, ← hopt.2]
  exact ⟨C₁, (isOptimalRACPO1_def u u_max X Y P α C₁).mpr ⟨hC₁_feas, h_eq_ereal⟩, h_eq_real⟩

/-- **Theorem 3.1** (converse optimal-solution transfer): for any optimal `C₁` to
`RA-CPO-1`, `(piRA u u_max C₁, nuRA u u_max C₁)` is optimal for `RA-DPO`. -/
theorem optimalRADPO_of_optimalRACPO1 [MeasurableSingletonClass 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → 𝒜 → 𝒴)
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {C₁ : 𝒳 → 𝒜 → Set 𝒴} (hopt : IsOptimalRACPO1 u u_max X Y P α C₁) :
    IsOptimalRADPO u u_max X Y P α (piRA u u_max C₁) (nuRA u u_max C₁) := by
  rw [isOptimalRACPO1_def] at hopt
  rw [isOptimalRADPO_def]
  exact ⟨feasibleRADPO_of_RACPO1 hmin hmax hX Y hopt.1,
    hopt.2.trans (optRADPO_eq_optRACPO1 hu hmin hmax hX Y α).symm⟩

/-- Equivalence of all three deterministic objectives: `optRADPO = optRACPO2`. -/
theorem optRADPO_eq_optRACPO2 [MeasurableSingletonClass 𝒜] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {P : Measure Ω} [IsProbabilityMeasure P] (α : ℝ) :
    optRADPO u u_max X Y P α = optRACPO2 u u_max X Y P α :=
  (optRADPO_eq_optRACPO1 hu hmin hmax hX Y α).trans
    (optRACPO1_eq_optRACPO2 hmin hmax hX hY α)

/-- Induced `RA-DPO` optimality from `RA-CPO-2`: any optimal solution `C₂` to `RA-CPO-2` yields an
optimal pair `(piRA u u_max C₂, nuRA u u_max C₂)` for `RA-DPO`. -/
theorem optimalRADPO_of_optimalRACPO2 [MeasurableSingletonClass 𝒜] [StandardBorelSpace 𝒴]
    [Nonempty 𝒴] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {C₂ : 𝒳 → 𝒜 → Set 𝒴} (hopt : IsOptimalRACPO2 u u_max X Y P α C₂) :
    IsOptimalRADPO u u_max X Y P α (piRA u u_max C₂) (nuRA u u_max C₂) :=
  optimalRADPO_of_optimalRACPO1 hu hmin hmax hX Y
    (optimalRACPO1_of_optimalRACPO2 hmin hmax hX hY hopt)

/-- Policy risk-objective optimality: for any optimal solution `C₂` to `RA-CPO-2`, the induced
policy `piRA u u_max C₂` achieves `optRADPO` under `riskObjective`. -/
theorem riskObjective_piRA_eq_optRADPO_of_optimalRACPO2 [MeasurableSingletonClass 𝒜]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {C₂ : 𝒳 → 𝒜 → Set 𝒴} (hopt : IsOptimalRACPO2 u u_max X Y P α C₂) :
    riskObjective u u_max X Y (piRA u u_max C₂) P α = optRADPO u u_max X Y P α := by
  have h_dpo := (isOptimalRADPO_def u u_max X Y P α _ _).mp
    (optimalRADPO_of_optimalRACPO2 hu hmin hmax hX hY hopt)
  refine le_antisymm (riskObjective_le_optRADPO h_dpo.1.1) ?_
  rw [← h_dpo.2]
  exact integral_le_riskObjective h_dpo.1.2

end EquivalenceDPOCPO

end Papers.arxiv_2607_02206
