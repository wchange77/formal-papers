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

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Minimax Optimality of Set-Induced Risk-Averse Decisions (Section 2)

This module formalizes Section 2, Appendix B.1, and the Hillstrom worst-case utility table
(Eq. (6.1), `05_simu.tex:174-182`) of Zheng and Jin (2026),
*"Prediction Sets for Counterfactual Decisions: Coverage, Optimality, and Conformal Prediction"*
(`arXiv:2607.02206v1`):

* Under policy-coupled coverage (`P ∈ pccAmbiguitySet u u_max X Y C α`), the set-induced utility
  $\nu_{\mathrm{RA}}(x; C)$ is a valid utility certificate for $\pi_{\mathrm{RA}}(\cdot; C)$
  (Eq. (2.7)).
* For any prediction-set collection $C$ and miscoverage level $\alpha \in [0, 1)$, the set-induced
  max--min policy $\pi_{\mathrm{RA}}(\cdot; C)$ maximizes the worst-case risk objective
  $\inf_{P \in \mathcal{F}(C)} \nu(\pi, P)$ over all measurable policies $\pi : \mathcal{X} \to
  \mathcal{A}$, attaining the explicit saddle-point value
  $\inf_{x : C(x, \pi_{\mathrm{RA}}(x; C)) \ne \varnothing} \nu_{\mathrm{RA}}(x; C)$
  (Theorem 2.1).
* Concrete non-vacuity and exact cell verification on the Hillstrom binary email-marketing utility
  function (`05_simu.tex:113-119`, Eq. (6.1)).

## Main declarations

* `Papers.arxiv_2607_02206.nuRA_isUtilityCertificate`: Eq. (2.7),
  showing `nuRA u u_max C` is a valid utility certificate for `piRA u u_max C` under any
  `P ∈ pccAmbiguitySet u u_max X Y C α`.
* `Papers.arxiv_2607_02206.integral_nuRA_le_riskObjective`: lower bound
  `𝔼_P[nuRA(X; C)] ≤ ν(piRA(·; C), P)` for any `P ∈ pccAmbiguitySet u u_max X Y C α`.
* `Papers.arxiv_2607_02206.activeFeatureSet`, `Papers.arxiv_2607_02206.saddleValue`: the
  active feature set $S = \{x \in \mathcal{X} \mid C(x, \pi_{\mathrm{RA}}(x; C)) \ne \varnothing\}$
  and saddle-point value $\inf_{x \in S} \nu_{\mathrm{RA}}(x; C)$ in `EReal`.
* `Papers.arxiv_2607_02206.riskObjective_piRA_eq_saddleValue`: exact saddle-point identity
  `⨅ P ∈ pccAmbiguitySet ..., riskObjective ... (piRA ...) P α = saddleValue ...`.
* `Papers.arxiv_2607_02206.piRA_worstCase_optimal` and
  `Papers.arxiv_2607_02206.piRA_worstCase_optimal_canonical`: Theorem 2.1,
  proving $\inf_{P \in \mathcal{F}(C)} \nu(\pi, P) \le
  \inf_{P \in \mathcal{F}(C)} \nu(\pi_{\mathrm{RA}}(\cdot; C), P)$ for all measurable policies
  $\pi$.
* `Papers.arxiv_2607_02206.hillstromUtility`,
  `Papers.arxiv_2607_02206.hillstrom_infUtility_table`,
  `Papers.arxiv_2607_02206.exists_hillstrom_pccAmbiguitySet_nonvacuous`: Hillstrom utility
  matrix (`05_simu.tex:113-119`), Eq. (6.1), and non-vacuity witness.

## Source correspondence

* `02_prelim.tex`, `05_simu.tex` & `06_appendix.tex`:
  - Eq. (2.7) (`02_prelim.tex:116`): `nuRA_isUtilityCertificate`,
    `integral_nuRA_le_riskObjective`.
  - Theorem 2.1 (`02_prelim.tex:103`, proof `06_appendix.tex:183-255`):
    `activeFeatureSet`, `saddleValue`, `saddleValue_le_riskObjective_piRA`,
    `inf_riskObjective_le_saddleValue`, `riskObjective_piRA_eq_saddleValue`,
    `piRA_worstCase_optimal`, `piRA_worstCase_optimal_canonical`.
  - Eq. (6.1) (`05_simu.tex:174-182`): `hillstromUtility`,
    `hillstrom_infUtility_table`, `exists_hillstrom_pccAmbiguitySet_nonvacuous`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Finset
open scoped ENNReal BigOperators

namespace Papers.arxiv_2607_02206

private lemma ereal_le_of_forall_gt_real {a b : EReal}
    (h : ∀ r : ℝ, b < (r : EReal) → a ≤ (r : EReal)) : a ≤ b := by
  by_contra hlt
  obtain ⟨r, hbr, hra⟩ := EReal.exists_between_coe_real (not_le.mp hlt)
  exact not_le_of_gt hra (h r hbr)

section CertificateValidity

variable {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [Fintype 𝒜] [Nonempty 𝒜]

/-- Equation (2.7): under policy-coupled coverage
(`P ∈ pccAmbiguitySet u u_max X Y C α`), the set-induced risk-averse utility `nuRA u u_max C` is
a valid utility certificate for `piRA u u_max C` under `P`. -/
theorem nuRA_isUtilityCertificate {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → 𝒜 → 𝒴)
    {C : 𝒳 → 𝒜 → Set 𝒴} (hC_meas : ∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a)
    {P : Measure Ω} {α : ℝ} (hP : P ∈ pccAmbiguitySet u u_max X Y C α) :
    IsUtilityCertificate u u_max X Y (piRA u u_max C) P α (nuRA u u_max C) := by
  obtain ⟨hprob, hcov⟩ := (mem_pccAmbiguitySet_iff u u_max X Y C α P).mp hP
  obtain ⟨a₀⟩ := ‹Nonempty 𝒜›
  let _ : Nonempty Ω := Measure.nonempty_of_neZero P
  have hminmax : u_min ≤ u_max := (hmin a₀ (Y (Classical.arbitrary Ω) a₀)).trans
    (hmax a₀ (Y (Classical.arbitrary Ω) a₀))
  have hbdd_range : ∀ a, BddBelow (Set.range (u a)) :=
    fun a ↦ ⟨u_min, fun _ ⟨y, hy⟩ ↦ hy ▸ hmin a y⟩
  have hmeas_nu : Measurable (nuRA u u_max C) := measurable_nuRA hC_meas
  rw [isUtilityCertificate_def]
  refine ⟨hmeas_nu, fun x ↦ nuRA_le_u_max hbdd_range hmax C x, ?_, ?_⟩
  · refine Integrable.of_bound (hmeas_nu.comp hX).aestronglyMeasurable
      (max |u_min| |u_max|) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hlo : u_min ≤ nuRA u u_max C (X ω) := u_min_le_nuRA hmin hminmax C (X ω)
    have hhi : nuRA u u_max C (X ω) ≤ u_max := nuRA_le_u_max hbdd_range hmax C (X ω)
    have hmin_neg : -max |u_min| |u_max| ≤ u_min := by
      rw [neg_le]
      exact (neg_le_abs u_min).trans (le_max_left _ _)
    exact ⟨hmin_neg.trans hlo, hhi.trans ((le_abs_self u_max).trans (le_max_right _ _))⟩
  · rw [hasPolicyCoverage_def] at hcov
    refine hcov.trans (measure_mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq] at hω ⊢
    rw [← infUtility_piRA_eq_nuRA u u_max C (X ω)]
    exact infUtility_le_of_mem hmin u_max hω (piRA u u_max C (X ω))

/-- Under policy-coupled coverage (`P ∈ pccAmbiguitySet u u_max X Y C α`), the expected
set-induced utility lower-bounds `riskObjective u u_max X Y (piRA u u_max C) P α`. -/
theorem integral_nuRA_le_riskObjective {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → 𝒜 → 𝒴)
    {C : 𝒳 → 𝒜 → Set 𝒴} (hC_meas : ∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a)
    {P : Measure Ω} {α : ℝ} (hP : P ∈ pccAmbiguitySet u u_max X Y C α) :
    ((∫ ω, nuRA u u_max C (X ω) ∂P : ℝ) : EReal) ≤
      riskObjective u u_max X Y (piRA u u_max C) P α :=
  integral_le_riskObjective (nuRA_isUtilityCertificate hmin hmax hX Y hC_meas hP)

end CertificateValidity

section SaddlePointAndMinimax

section Definitions

variable {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Active feature set
$S := \{x \in \mathcal{X} \mid C(x, \pi_{\mathrm{RA}}(x; C)) \ne \varnothing\}$
where the set-induced policy selects a nonempty prediction set. -/
@[nolint defsWithUnderscore]
def activeFeatureSet (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) : Set 𝒳 :=
  {x : 𝒳 | (C x (piRA u u_max C x)).Nonempty}

/-- Definitional equality for `Papers.arxiv_2607_02206.activeFeatureSet`. -/
@[simp, grind =]
theorem mem_activeFeatureSet_iff (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) (x : 𝒳) :
    x ∈ activeFeatureSet u u_max C ↔ (C x (piRA u u_max C x)).Nonempty := by
  rfl

/-- Saddle-point worst-case value $\inf_{x \in S} \nu_{\mathrm{RA}}(x; C)$ in `EReal`
(taking value `⊤` when $S = \varnothing$). -/
@[nolint defsWithUnderscore]
noncomputable def saddleValue (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) : EReal :=
  sInf ((fun x : 𝒳 ↦ (nuRA u u_max C x : EReal)) '' activeFeatureSet u u_max C)

/-- Definitional equality for `Papers.arxiv_2607_02206.saddleValue`. -/
theorem saddleValue_def (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (C : 𝒳 → 𝒜 → Set 𝒴) :
    saddleValue u u_max C =
      sInf ((fun x : 𝒳 ↦ (nuRA u u_max C x : EReal)) '' activeFeatureSet u u_max C) := by
  rfl

end Definitions

variable {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- Lower bound in Theorem 2.1: for every
`P ∈ pccAmbiguitySet u u_max X Y C α` (with `α < 1`),
`saddleValue u u_max C ≤ riskObjective u u_max X Y (piRA u u_max C) P α`. -/
theorem saddleValue_le_riskObjective_piRA [Fintype 𝒜] [Nonempty 𝒜]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ}
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) (Y : Ω → 𝒜 → 𝒴)
    {C : 𝒳 → 𝒜 → Set 𝒴} (hC_meas : ∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a)
    {P : Measure Ω} {α : ℝ} (hα : α < 1) (hP : P ∈ pccAmbiguitySet u u_max X Y C α) :
    saddleValue u u_max C ≤ riskObjective u u_max X Y (piRA u u_max C) P α := by
  obtain ⟨hprob, hcov⟩ := (mem_pccAmbiguitySet_iff u u_max X Y C α P).mp hP
  have hS : (activeFeatureSet u u_max C).Nonempty := by
    by_contra hS_empty
    rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    have hempty_set :
        {ω | Y ω (piRA u u_max C (X ω)) ∈ C (X ω) (piRA u u_max C (X ω))} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hmem
      have hmemS : X ω ∈ activeFeatureSet u u_max C := ⟨_, hmem⟩
      rw [hS_empty] at hmemS
      exact hmemS
    rw [hasPolicyCoverage_def, hempty_set, measure_empty, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hcov
    exact not_le_of_gt (sub_pos.mpr hα) hcov
  obtain ⟨x₀, hx₀⟩ := hS
  have hcert := (isUtilityCertificate_def u u_max X Y (piRA u u_max C) P α (nuRA u u_max C)).mp
    (nuRA_isUtilityCertificate hmin hmax hX Y hC_meas hP)
  have hint_cert := hcert.2.2.1
  have hbdd : BddBelow ((fun x ↦ nuRA u u_max C x) '' activeFeatureSet u u_max C) := by
    refine ⟨u_min, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact u_min_le_nuRA hmin
      ((hmin (piRA u u_max C x₀) (Classical.choose hx₀)).trans
        (hmax (piRA u u_max C x₀) (Classical.choose hx₀))) C x
  let m : ℝ := sInf ((fun x ↦ nuRA u u_max C x) '' activeFeatureSet u u_max C)
  have hm_le : ∀ x : 𝒳, m ≤ nuRA u u_max C x := by
    intro x
    by_cases hx : x ∈ activeFeatureSet u u_max C
    · exact csInf_le hbdd ⟨x, hx, rfl⟩
    · rw [mem_activeFeatureSet_iff, Set.not_nonempty_iff_eq_empty] at hx
      have hnu : nuRA u u_max C x = u_max := by
        rw [← infUtility_piRA_eq_nuRA u u_max C x, hx, infUtility_empty]
      rw [hnu]
      exact (csInf_le hbdd ⟨x₀, hx₀, rfl⟩).trans
        (nuRA_le_u_max (fun a ↦ ⟨u_min, fun _ ⟨y, hy⟩ ↦ hy ▸ hmin a y⟩) hmax C x₀)
  have hm_eq : saddleValue u u_max C = (m : EReal) := by
    rw [saddleValue_def]
    refine le_antisymm ?_ ?_
    · refine ereal_le_of_forall_gt_real fun r hr ↦ ?_
      have hne_im : ((fun x ↦ nuRA u u_max C x) '' activeFeatureSet u u_max C).Nonempty :=
        ⟨_, ⟨x₀, hx₀, rfl⟩⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, hxr⟩ :=
        exists_lt_of_csInf_lt hne_im (EReal.coe_lt_coe_iff.mp hr)
      exact (sInf_le (Set.mem_image_of_mem (fun x' : 𝒳 ↦ (nuRA u u_max C x' : EReal)) hx)).trans
        (EReal.coe_le_coe_iff.mpr hxr.le)
    · refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩)
  have hlow : saddleValue u u_max C ≤ ((∫ ω, nuRA u u_max C (X ω) ∂P : ℝ) : EReal) := by
    rw [hm_eq, EReal.coe_le_coe_iff]
    calc m = ∫ _ : Ω, m ∂P := by simp
      _ ≤ ∫ ω, nuRA u u_max C (X ω) ∂P :=
          integral_mono (integrable_const m) hint_cert fun ω ↦ hm_le (X ω)
  exact hlow.trans (integral_nuRA_le_riskObjective hmin hmax hX Y hC_meas hP)

private lemma riskObjective_dirac_le [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒴] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) (u_max : ℝ)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    {π : 𝒳 → 𝒜} (hπ : Measurable π) {α : ℝ} (hα : α < 1) (ω₀ : Ω) :
    riskObjective u u_max X Y π (Measure.dirac ω₀) α ≤
      (u (π (X ω₀)) (Y ω₀ (π (X ω₀))) : EReal) := by
  classical
  rw [riskObjective_def]
  refine sSup_le ?_
  rintro _ ⟨η, hη, rfl⟩
  obtain ⟨hη_meas, _, _, hcov⟩ := (isUtilityCertificate_def u u_max X Y π _ α η).mp hη
  dsimp only
  have hcomp_meas : Measurable fun ω ↦ u (π (X ω)) (Y ω (π (X ω))) :=
    measurable_realizedUtility hu hY (hπ.comp hX)
  have hE_meas : MeasurableSet {ω | η (X ω) ≤ u (π (X ω)) (Y ω (π (X ω)))} :=
    measurableSet_le (hη_meas.comp hX) hcomp_meas
  have hmem : ω₀ ∈ {ω | η (X ω) ≤ u (π (X ω)) (Y ω (π (X ω)))} := by
    by_contra hnot
    have hzero : (Measure.dirac ω₀) {ω | η (X ω) ≤ u (π (X ω)) (Y ω (π (X ω)))} = 0 := by
      rw [Measure.dirac_apply' _ hE_meas]
      exact Set.indicator_of_notMem hnot _
    rw [hzero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hcov
    exact not_le_of_gt (sub_pos.mpr hα) hcov
  simp only [mem_ofPred_eq] at hmem
  have hae : (fun ω ↦ η (X ω)) =ᵐ[Measure.dirac ω₀] fun _ ↦ η (X ω₀) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hneq_meas : MeasurableSet {ω | η (X ω) ≠ η (X ω₀)} :=
      (hη_meas.comp hX) (measurableSet_singleton (η (X ω₀))).compl
    rw [Measure.dirac_apply' _ hneq_meas]
    have hnot_mem : ω₀ ∉ {ω | η (X ω) ≠ η (X ω₀)} := fun h ↦ h rfl
    exact Set.indicator_of_notMem hnot_mem _
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one, one_mul, EReal.coe_le_coe_iff]
  exact hmem

section MainTheorems

variable [Fintype 𝒜] [Nonempty 𝒜]

/-- Upper bound in Theorem 2.1: whenever the sample space `(Ω, X, Y)` realizes
every pair `(x, y) ∈ 𝒳 × (𝒜 → 𝒴)` and `α ∈ [0, 1)`, for every measurable policy `π : 𝒳 → 𝒜`,
`⨅ P ∈ pccAmbiguitySet u u_max X Y C α, riskObjective u u_max X Y π P α ≤ saddleValue u u_max C`. -/
theorem inf_riskObjective_le_saddleValue
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒴] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    (hsurj : Function.Surjective fun ω ↦ (X ω, Y ω))
    (C : 𝒳 → 𝒜 → Set 𝒴) {π : 𝒳 → 𝒜} (hπ : Measurable π)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (⨅ P ∈ pccAmbiguitySet u u_max X Y C α, riskObjective u u_max X Y π P α) ≤
      saddleValue u u_max C := by
  classical
  rw [saddleValue_def]
  refine le_sInf ?_
  rintro _ ⟨x₀, hx₀, rfl⟩
  rw [mem_activeFeatureSet_iff] at hx₀
  refine ereal_le_of_forall_gt_real fun r hr ↦ ?_
  have hr_gt : nuRA u u_max C x₀ < r := EReal.coe_lt_coe_iff.mp hr
  let ε : ℝ := (r - nuRA u u_max C x₀) / 2
  have hε_pos : 0 < ε := half_pos (sub_pos.mpr hr_gt)
  have hy_tilde_exists : ∃ y_tilde ∈ C x₀ (piRA u u_max C x₀),
      u (piRA u u_max C x₀) y_tilde ≤ nuRA u u_max C x₀ + ε := by
    have hinf_eq : sInf ((fun y ↦ u (piRA u u_max C x₀) y) '' C x₀ (piRA u u_max C x₀)) =
        nuRA u u_max C x₀ := by
      rw [← infUtility_of_nonempty u u_max hx₀ (piRA u u_max C x₀), infUtility_piRA_eq_nuRA]
    have hbdd : BddBelow ((fun y ↦ u (piRA u u_max C x₀) y) '' C x₀ (piRA u u_max C x₀)) :=
      ⟨u_min, fun _ ⟨y, _, hy⟩ ↦ hy ▸ hmin _ y⟩
    obtain ⟨_, ⟨y_tilde, hy_mem, rfl⟩, hy_lt⟩ :=
      (csInf_lt_iff hbdd (hx₀.image (u (piRA u u_max C x₀)))).mp
        (by rw [hinf_eq]; exact lt_add_of_pos_right _ hε_pos)
    exact ⟨y_tilde, hy_mem, hy_lt.le⟩
  obtain ⟨y_tilde, hy_tilde, hy_tilde_le⟩ := hy_tilde_exists
  have hy_pi_exists : ∃ y_pi : 𝒴,
      u (π x₀) y_pi ≤ infUtility u u_max (C x₀ (π x₀)) (π x₀) + ε := by
    by_cases hCpi : (C x₀ (π x₀)).Nonempty
    · rw [infUtility_of_nonempty u u_max hCpi (π x₀)]
      obtain ⟨_, ⟨y_pi, _, rfl⟩, hy_lt⟩ :=
        exists_lt_of_csInf_lt (hCpi.image (u (π x₀))) (lt_add_of_pos_right _ hε_pos)
      exact ⟨y_pi, hy_lt.le⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hCpi
      rw [hCpi, infUtility_empty]
      exact ⟨y_tilde, (hmax (π x₀) y_tilde).trans (le_add_of_nonneg_right hε_pos.le)⟩
  obtain ⟨y_pi, hy_pi⟩ := hy_pi_exists
  let yVec : 𝒜 → 𝒴 := fun a ↦
    if a = piRA u u_max C x₀ then y_tilde
    else if a = π x₀ then y_pi
    else y_tilde
  obtain ⟨ω₀, hω₀⟩ := hsurj (x₀, yVec)
  have hXω : X ω₀ = x₀ := congrArg Prod.fst hω₀
  have hYω : Y ω₀ = yVec := congrArg Prod.snd hω₀
  have hP₀_mem : Measure.dirac ω₀ ∈ pccAmbiguitySet u u_max X Y C α := by
    rw [mem_pccAmbiguitySet_iff]
    refine ⟨inferInstance, ?_⟩
    rw [hasPolicyCoverage_def]
    have hmem : ω₀ ∈ {ω | Y ω (piRA u u_max C (X ω)) ∈ C (X ω) (piRA u u_max C (X ω))} := by
      simp only [mem_ofPred_eq, hXω, hYω, yVec, ↓reduceIte]
      exact hy_tilde
    have hone : (1 : ℝ≥0∞) ≤ (Measure.dirac ω₀)
        {ω | Y ω (piRA u u_max C (X ω)) ∈ C (X ω) (piRA u u_max C (X ω))} := by
      have hle : {ω | Y ω (piRA u u_max C (X ω)) ∈ C (X ω) (piRA u u_max C (X ω))}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω₀ ≤
          (Measure.dirac ω₀) {ω | Y ω (piRA u u_max C (X ω)) ∈ C (X ω) (piRA u u_max C (X ω))} :=
        Measure.le_dirac_apply
      rwa [Set.indicator_of_mem hmem] at hle
    exact (ENNReal.ofReal_le_one.mpr (sub_le_self 1 hα₀)).trans hone
  have hobj_le : riskObjective u u_max X Y π (Measure.dirac ω₀) α ≤ (r : EReal) := by
    refine (riskObjective_dirac_le hu u_max hX hY hπ hα₁ ω₀).trans
      (EReal.coe_le_coe_iff.mpr ?_)
    rw [hXω, hYω]
    have hhalf : nuRA u u_max C x₀ + ε ≤ r := by
      dsimp [ε]
      linarith
    by_cases heq : π x₀ = piRA u u_max C x₀
    · simp only [yVec, heq, ↓reduceIte]
      exact hy_tilde_le.trans hhalf
    · simp only [yVec, heq, ↓reduceIte]
      calc u (π x₀) y_pi
          ≤ infUtility u u_max (C x₀ (π x₀)) (π x₀) + ε := hy_pi
        _ ≤ nuRA u u_max C x₀ + ε :=
            add_le_add_left (infUtility_le_nuRA u u_max C x₀ (π x₀)) ε
        _ ≤ r := hhalf
  exact (iInf₂_le (Measure.dirac ω₀) hP₀_mem).trans hobj_le

/-- Exact saddle-point value identity in Theorem 2.1: the worst-case risk
objective of `piRA u u_max C` over `pccAmbiguitySet u u_max X Y C α` equals
`saddleValue u u_max C`. -/
theorem riskObjective_piRA_eq_saddleValue [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒴] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    (hsurj : Function.Surjective fun ω ↦ (X ω, Y ω))
    {C : 𝒳 → 𝒜 → Set 𝒴} (hC_meas : ∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (⨅ P ∈ pccAmbiguitySet u u_max X Y C α,
      riskObjective u u_max X Y (piRA u u_max C) P α) =
      saddleValue u u_max C :=
  le_antisymm
    (inf_riskObjective_le_saddleValue hu hmin hmax hX hY hsurj C (measurable_piRA hC_meas)
      hα₀ hα₁)
    (le_iInf₂ fun _ hP ↦ saddleValue_le_riskObjective_piRA hmin hmax hX Y hC_meas hα₁ hP)

/-- **Theorem 2.1** on general sample spaces:
Given action-indexed prediction sets `C`, the max--min decision rule `piRA u u_max C` maximizes
the worst-case expected-certificate objective `⨅ P ∈ pccAmbiguitySet u u_max X Y C α, ν(π, P)`
over all measurable decision rules `π : 𝒳 → 𝒜`. -/
theorem piRA_worstCase_optimal [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒴] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    (hsurj : Function.Surjective fun ω ↦ (X ω, Y ω))
    {C : 𝒳 → 𝒜 → Set 𝒴} (hC_meas : ∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a)
    {π : 𝒳 → 𝒜} (hπ : Measurable π) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (⨅ P ∈ pccAmbiguitySet u u_max X Y C α, riskObjective u u_max X Y π P α) ≤
      (⨅ P ∈ pccAmbiguitySet u u_max X Y C α,
        riskObjective u u_max X Y (piRA u u_max C) P α) := by
  rw [riskObjective_piRA_eq_saddleValue hu hmin hmax hX hY hsurj hC_meas hα₀ hα₁]
  exact inf_riskObjective_le_saddleValue hu hmin hmax hX hY hsurj C hπ hα₀ hα₁

/-- **Theorem 2.1** on the canonical joint product space
`Ω = 𝒳 × (𝒜 → 𝒴)` with coordinate projections `Prod.fst` and `Prod.snd`:
for any measurable space `𝒴`, `piRA u u_max C` maximizes the worst-case risk objective over
all probability measures `P` on `𝒳 × (𝒜 → 𝒴)` satisfying policy-coupled coverage. -/
theorem piRA_worstCase_optimal_canonical [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒴] {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a))
    {u_min u_max : ℝ} (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {C : 𝒳 → 𝒜 → Set 𝒴} (hC_meas : ∀ a, Measurable fun x ↦ infUtility u u_max (C x a) a)
    {π : 𝒳 → 𝒜} (hπ : Measurable π) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (⨅ P ∈ pccAmbiguitySet u u_max (Prod.fst : 𝒳 × (𝒜 → 𝒴) → 𝒳) Prod.snd C α,
      riskObjective u u_max Prod.fst Prod.snd π P α) ≤
      (⨅ P ∈ pccAmbiguitySet u u_max (Prod.fst : 𝒳 × (𝒜 → 𝒴) → 𝒳) Prod.snd C α,
        riskObjective u u_max Prod.fst Prod.snd (piRA u u_max C) P α) :=
  piRA_worstCase_optimal hu hmin hmax measurable_fst
    (fun a ↦ (measurable_pi_apply a).comp measurable_snd)
    Function.surjective_id hC_meas hπ hα₀ hα₁

end MainTheorems

end SaddlePointAndMinimax

section HillstromBenchmarkAndWitness

/-- Hillstrom email-marketing utility matrix (`05_simu.tex:113-119`):
`u(0, 0) = 0.40`, `u(0, 1) = 0.25`, `u(1, 0) = 0.10`, `u(1, 1) = 0.90` on binary actions `Fin 2`
and binary outcomes `Fin 2`. -/
@[nolint defsWithUnderscore]
def hillstromUtility : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 0.40
  | 0, 1 => 0.25
  | 1, 0 => 0.10
  | 1, 1 => 0.90

/-- Exact cell verification of Eq. (6.1) (`05_simu.tex:174-182`) for all six
action-and-nonempty-prediction-set configurations on the Hillstrom utility matrix. -/
theorem hillstrom_infUtility_table :
    infUtility hillstromUtility 1 {0} 0 = 0.40 ∧
    infUtility hillstromUtility 1 {1} 0 = 0.25 ∧
    infUtility hillstromUtility 1 {0, 1} 0 = 0.25 ∧
    infUtility hillstromUtility 1 {0} 1 = 0.10 ∧
    infUtility hillstromUtility 1 {1} 1 = 0.90 ∧
    infUtility hillstromUtility 1 {0, 1} 1 = 0.10 := by
  have hpair : ∀ a : Fin 2,
      sInf ((fun y ↦ hillstromUtility a y) '' ({0, 1} : Set (Fin 2))) =
        min (hillstromUtility a 0) (hillstromUtility a 1) := by
    intro a
    rw [Set.image_pair, csInf_pair]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [infUtility_of_nonempty _ _ (Set.singleton_nonempty 0) 0, Set.image_singleton,
      csInf_singleton]
    rfl
  · rw [infUtility_of_nonempty _ _ (Set.singleton_nonempty 1) 0, Set.image_singleton,
      csInf_singleton]
    rfl
  · rw [infUtility_of_nonempty _ _ ⟨0, by simp⟩ 0, hpair 0]
    norm_num [hillstromUtility]
  · rw [infUtility_of_nonempty _ _ (Set.singleton_nonempty 0) 1, Set.image_singleton,
      csInf_singleton]
    rfl
  · rw [infUtility_of_nonempty _ _ (Set.singleton_nonempty 1) 1, Set.image_singleton,
      csInf_singleton]
    rfl
  · rw [infUtility_of_nonempty _ _ ⟨0, by simp⟩ 1, hpair 1]
    norm_num [hillstromUtility]

/-- Joint non-vacuity witness for Theorem 2.1 on the Hillstrom utility matrix:
with two feature states `Fin 2`, action-dependent prediction sets selecting action `1` on state `0`
(`C 0 1 = {1}`, utility `0.90`) and action `0` on state `1` (`C 1 0 = {0}`, utility `0.40`),
`pccAmbiguitySet` is nonempty and the worst-case risk objective of `piRA` strictly beats the
suboptimal constant policy `fun _ ↦ 1` (`0.40 > 0.10`). -/
theorem exists_hillstrom_pccAmbiguitySet_nonvacuous :
    let C : Fin 2 → Fin 2 → Set (Fin 2) := fun x a ↦
      if x = 0 then (if a = 1 then {1} else {0, 1})
      else (if a = 0 then {0} else {0, 1})
    (pccAmbiguitySet hillstromUtility 1
      (Prod.fst : Fin 2 × (Fin 2 → Fin 2) → Fin 2) Prod.snd C 0.1).Nonempty ∧
    (⨅ P ∈ pccAmbiguitySet hillstromUtility 1
      (Prod.fst : Fin 2 × (Fin 2 → Fin 2) → Fin 2) Prod.snd C 0.1,
      riskObjective hillstromUtility 1 Prod.fst Prod.snd (fun _ ↦ 1) P 0.1) <
    (⨅ P ∈ pccAmbiguitySet hillstromUtility 1
      (Prod.fst : Fin 2 × (Fin 2 → Fin 2) → Fin 2) Prod.snd C 0.1,
      riskObjective hillstromUtility 1 Prod.fst Prod.snd (piRA hillstromUtility 1 C) P 0.1) := by
  intro C
  obtain ⟨h00, _, h001, _, h11, h101⟩ := hillstrom_infUtility_table
  have hpi0 : piRA hillstromUtility 1 C 0 = 1 := by
    refine piRA_eq_of_strict_max fun a ha ↦ ?_
    fin_cases a
    · rw [Fin.zero_eta]
      change infUtility hillstromUtility 1 {0, 1} 0 < infUtility hillstromUtility 1 {1} 1
      rw [h001, h11]
      norm_num
    · exact absurd rfl ha
  have hpi1 : piRA hillstromUtility 1 C 1 = 0 := by
    refine piRA_eq_of_strict_max fun a ha ↦ ?_
    fin_cases a
    · exact absurd rfl ha
    · rw [Fin.mk_one]
      change infUtility hillstromUtility 1 {0, 1} 1 < infUtility hillstromUtility 1 {0} 0
      rw [h101, h00]
      norm_num
  have hnu0 : nuRA hillstromUtility 1 C 0 = 0.90 := by
    rw [← infUtility_piRA_eq_nuRA, hpi0]
    simpa [C] using h11
  have hnu1 : nuRA hillstromUtility 1 C 1 = 0.40 := by
    rw [← infUtility_piRA_eq_nuRA, hpi1]
    simpa [C] using h00
  let ω₁ : Fin 2 × (Fin 2 → Fin 2) := (1, fun _ ↦ 0)
  have hP₁ : Measure.dirac ω₁ ∈ pccAmbiguitySet hillstromUtility 1
      (Prod.fst : Fin 2 × (Fin 2 → Fin 2) → Fin 2) Prod.snd C 0.1 := by
    rw [mem_pccAmbiguitySet_iff]
    refine ⟨inferInstance, ?_⟩
    rw [hasPolicyCoverage_def]
    have hmem : ω₁ ∈ {ω : Fin 2 × (Fin 2 → Fin 2) |
        ω.2 (piRA hillstromUtility 1 C ω.1) ∈ C ω.1 (piRA hillstromUtility 1 C ω.1)} := by
      simp [ω₁, hpi1, C]
    have hone : (1 : ℝ≥0∞) ≤ (Measure.dirac ω₁) {ω : Fin 2 × (Fin 2 → Fin 2) |
        ω.2 (piRA hillstromUtility 1 C ω.1) ∈ C ω.1 (piRA hillstromUtility 1 C ω.1)} := by
      have hle := Measure.le_dirac_apply (a := ω₁) (s := {ω : Fin 2 × (Fin 2 → Fin 2) |
        ω.2 (piRA hillstromUtility 1 C ω.1) ∈ C ω.1 (piRA hillstromUtility 1 C ω.1)})
      rwa [Set.indicator_of_mem hmem] at hle
    exact (ENNReal.ofReal_le_one.mpr (by norm_num)).trans hone
  refine ⟨⟨Measure.dirac ω₁, hP₁⟩, ?_⟩
  have hmin : ∀ a y, (0.10 : ℝ) ≤ hillstromUtility a y := fun a y ↦ by
    fin_cases a <;> fin_cases y <;> norm_num [hillstromUtility]
  have hmax : ∀ a y, hillstromUtility a y ≤ (1 : ℝ) := fun a y ↦ by
    fin_cases a <;> fin_cases y <;> norm_num [hillstromUtility]
  have hval_piRA := riskObjective_piRA_eq_saddleValue
    (X := (Prod.fst : Fin 2 × (Fin 2 → Fin 2) → Fin 2)) (Y := Prod.snd) (C := C)
    (fun a ↦ measurable_of_finite _) hmin hmax measurable_fst
    (fun a ↦ (measurable_pi_apply a).comp measurable_snd) Function.surjective_id
    (fun a ↦ measurable_of_finite _) (α := 0.1) (by norm_num) (by norm_num)
  rw [hval_piRA]
  have hsaddle : ((0.40 : ℝ) : EReal) ≤ saddleValue hillstromUtility 1 C := by
    rw [saddleValue_def]
    refine le_sInf ?_
    rintro _ ⟨x, _, rfl⟩
    dsimp only
    fin_cases x
    · rw [Fin.zero_eta, hnu0]
      exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · rw [Fin.mk_one, hnu1]
  have hbad : (⨅ P ∈ pccAmbiguitySet hillstromUtility 1
      (Prod.fst : Fin 2 × (Fin 2 → Fin 2) → Fin 2) Prod.snd C 0.1,
      riskObjective hillstromUtility 1 Prod.fst Prod.snd (fun _ ↦ 1) P 0.1) ≤
      ((0.10 : ℝ) : EReal) := by
    refine (iInf₂_le (Measure.dirac ω₁) hP₁).trans ?_
    have hdir := riskObjective_dirac_le (u := hillstromUtility)
      (X := (Prod.fst : Fin 2 × (Fin 2 → Fin 2) → Fin 2))
      (Y := Prod.snd) (π := fun _ ↦ 1) (fun a ↦ measurable_of_finite _) 1 measurable_fst
      (fun a ↦ (measurable_pi_apply a).comp measurable_snd) measurable_const
      (α := 0.1) (by norm_num) ω₁
    simpa [ω₁, hillstromUtility] using hdir
  exact lt_of_le_of_lt hbad (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hsaddle)

end HillstromBenchmarkAndWitness

end Papers.arxiv_2607_02206
