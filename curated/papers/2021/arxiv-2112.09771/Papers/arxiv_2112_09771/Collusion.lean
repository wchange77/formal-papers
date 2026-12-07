module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phillip Lee, Kevin Smith, "Privacy Leakage
   over Dependent Attributes in One-Sided Differential Privacy", arXiv:2112.09771 (v1),
   https://arxiv.org/abs/2112.09771. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_09771.SingleQuery

import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Colluding Applications with Dependency Information in OSDPRR

Formalizes the colluding-application posterior probability ratios and the cancellation versus
reinforcement regimes from `arXiv:2112.09771v1` (`main.tex`, Eqs. `\label{eq:def}` and
`\label{eq:general}`, lines 136–173):

1. **General chain-rule factorization (`colluding_posterior_ratio_general`)**:
   Factorization of $\frac{\mu[\mid M_i = m_i, M_j = m_j](X_j = 0)}
   {\mu[\mid M_i = m_i, M_j = m_j](X_j = 1)}$ under conditional independence of $M_j$ and $M_i$
   given $X_j$.
2. **Colluding posterior probability ratios**:
   `colluding_posterior_ratio_suppressed_suppressed` and
   `colluding_posterior_ratio_released_suppressed`, together with concrete multi-attribute
   instantiations `colluding_posterior_ratio_suppressed_suppressed_osdprrPiMeasure` and
   `colluding_posterior_ratio_released_suppressed_osdprrPiMeasure` on `osdprrPiMeasure` for
   distinct attributes `i ≠ j`.
3. **Cancellation and reinforcement regimes (`main.tex` lines 170–173)**:
   `suppressionLeakageFactor_lt_one_of_lt`, `suppressionLeakageFactor_le_one_of_le`,
   `not_forall_nonneg_suppressionLeakageFactor_lt_one`,
   `suppressionLeakageFactor_gt_one_of_gt`, `one_lt_suppressionLeakageFactor_mul_exp_of_gt`,
   `releaseLeakageFactor_gt_one_of_lt`, `one_lt_releaseLeakageFactor_mul_exp_of_lt`,
   `releaseLeakageFactor_lt_one_of_gt`, concrete cancellation witness
   `exists_colluding_cancellation_witness`, and concrete released-suppressed reinforcement witness
   `exists_colluding_released_reinforcement_witness`.

## Main declarations

- `Papers.arxiv_2112_09771.colluding_posterior_ratio_general`,
  `colluding_posterior_ratio_suppressed_suppressed`,
  `colluding_posterior_ratio_released_suppressed`,
  `colluding_posterior_ratio_suppressed_suppressed_osdprrPiMeasure`,
  `colluding_posterior_ratio_released_suppressed_osdprrPiMeasure`.
- `Papers.arxiv_2112_09771.suppressionLeakageFactor_lt_one_of_lt`,
  `suppressionLeakageFactor_le_one_of_le`,
  `not_forall_nonneg_suppressionLeakageFactor_lt_one`,
  `suppressionLeakageFactor_gt_one_of_gt`,
  `one_lt_suppressionLeakageFactor_mul_exp_of_gt`,
  `releaseLeakageFactor_gt_one_of_lt`,
  `one_lt_releaseLeakageFactor_mul_exp_of_lt`,
  `releaseLeakageFactor_lt_one_of_gt`,
  `exists_colluding_cancellation_witness`,
  `exists_colluding_released_reinforcement_witness`.

## Source correspondence

- `main.tex` (`\label{subsec:colluding}`, lines 136–173):
  - Colluding posterior probability ratio: `colluding_posterior_ratio_general`,
    `colluding_posterior_ratio_suppressed_suppressed`,
    `colluding_posterior_ratio_released_suppressed`,
    `colluding_posterior_ratio_suppressed_suppressed_osdprrPiMeasure`,
    `colluding_posterior_ratio_released_suppressed_osdprrPiMeasure`.
  - Cancellation and reinforcement regimes (lines 170–173):
    `suppressionLeakageFactor_lt_one_of_lt`, `suppressionLeakageFactor_gt_one_of_gt`,
    `one_lt_suppressionLeakageFactor_mul_exp_of_gt`, `releaseLeakageFactor_gt_one_of_lt`,
    `releaseLeakageFactor_lt_one_of_gt`, `exists_colluding_cancellation_witness`,
    `exists_colluding_released_reinforcement_witness`.

## Formalization Notes

- `main.tex` line 170 states that when $\delta_1^{(ij)} < \delta_2^{(ij)}$,
  $f_1^{(ij)}(\epsilon_i) < 1$ for all $\epsilon_i \ge 0$; at $\epsilon_i = 0$ one has
  $f_1^{(ij)}(0) = 1$, so strict inequality requires $\epsilon_i > 0$
  (`suppressionLeakageFactor_lt_one_of_lt`, `not_forall_nonneg_suppressionLeakageFactor_lt_one`).
- `main.tex` lines 170–171 state that the same cancellation argument applies when
  $\delta_1^{(ij)} < \delta_2^{(ij)}$ for $f_2^{(ij)} e^{\epsilon_j}$; in fact, whenever
  $\delta_1^{(ij)} < \delta_2^{(ij)} < 1$, one has $f_2^{(ij)} > 1$ and
  $f_2^{(ij)} e^{\epsilon_j} > 1$ for all $\epsilon_j \ge 0$, whereas cancellation
  $f_2^{(ij)} < 1$ occurs in the opposite regime $\delta_2^{(ij)} < \delta_1^{(ij)}$
  (`releaseLeakageFactor_gt_one_of_lt`, `one_lt_releaseLeakageFactor_mul_exp_of_lt`,
  `exists_colluding_released_reinforcement_witness`, `releaseLeakageFactor_lt_one_of_gt`).

All results in this module rely strictly on standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2112_09771

/-! ### Colluding applications -/

section ColludingApplications

private lemma fin_two_compl_zero' {Ω : Type*} (f : Ω → Fin 2) : (f ⁻¹' {0})ᶜ = f ⁻¹' {1} := by
  ext ω
  have h : f ω = 0 ∨ f ω = 1 := by omega
  rcases h with h | h <;> simp [h]

/-- Non-vanishing of the joint fiber $X_j = b \cap M_i = 0$ under `IsOSDPRRMechanismWeak` and
`IsCondIndepGiven`. -/
lemma measure_inter_M_zero_ne_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Xᵢ Mᵢ Xⱼ : Ω → Fin 2} {εᵢ : ℝ}
    (hosd_i : IsOSDPRRMechanismWeak μ Xᵢ Mᵢ εᵢ) (hcind_X : IsCondIndepGiven μ Xⱼ Mᵢ Xᵢ)
    {b : Fin 2} (hXjb : μ (Xⱼ ⁻¹' {b}) ≠ 0) :
    μ (Xⱼ ⁻¹' {b} ∩ Mᵢ ⁻¹' {0}) ≠ 0 := by
  have hmXi0 : MeasurableSet (Xᵢ ⁻¹' {0}) := hosd_i.measurable_X (measurableSet_singleton 0)
  have hmXi1 : MeasurableSet (Xᵢ ⁻¹' {1}) := hosd_i.measurable_X (measurableSet_singleton 1)
  have hmMi0 : MeasurableSet (Mᵢ ⁻¹' {0}) := hosd_i.measurable_M (measurableSet_singleton 0)
  by_cases h0 : μ (Xⱼ ⁻¹' {b} ∩ Xᵢ ⁻¹' {0}) = 0
  · have hsplit := measure_inter_add_sdiff (Xⱼ ⁻¹' {b}) hmXi0 (μ := μ)
    rw [h0, zero_add, Set.sdiff_eq_compl_inter, Set.inter_comm (Xᵢ ⁻¹' {0})ᶜ,
      fin_two_compl_zero'] at hsplit
    have h1_ne : μ (Xᵢ ⁻¹' {1} ∩ Xⱼ ⁻¹' {b}) ≠ 0 := by
      rwa [Set.inter_comm, hsplit]
    have hXi1 : μ (Xᵢ ⁻¹' {1}) ≠ 0 := fun hXi10 ↦
      h1_ne (measure_mono_null Set.inter_subset_left hXi10)
    have hcond_M0 : μ[|Xᵢ ⁻¹' {1}] (Mᵢ ⁻¹' {0}) ≠ 0 := by
      rw [cond_apply hmXi1, hosd_i.measure_one_zero, mul_comm (ENNReal.ofReal _), ← mul_assoc,
        ENNReal.inv_mul_cancel hXi1 (measure_ne_top μ _), one_mul]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos (-εᵢ))).ne'
    have h3 : μ (Xᵢ ⁻¹' {1} ∩ (Xⱼ ⁻¹' {b} ∩ Mᵢ ⁻¹' {0})) ≠ 0 := by
      rw [hcind_X.measure_inter_eq b 0 hmXi1]
      exact mul_ne_zero h1_ne hcond_M0
    exact fun hzero ↦ h3 (measure_mono_null Set.inter_subset_right hzero)
  · have hsplit := measure_inter_add_sdiff (Xⱼ ⁻¹' {b} ∩ Xᵢ ⁻¹' {0}) hmMi0 (μ := μ)
    have hsub1 : (Xⱼ ⁻¹' {b} ∩ Xᵢ ⁻¹' {0}) ∩ Mᵢ ⁻¹' {1} ⊆ Xᵢ ⁻¹' {0} ∩ Mᵢ ⁻¹' {1} :=
      fun _ hω ↦ ⟨hω.1.2, hω.2⟩
    have hzero1 : μ ((Xⱼ ⁻¹' {b} ∩ Xᵢ ⁻¹' {0}) ∩ Mᵢ ⁻¹' {1}) = 0 :=
      measure_mono_null hsub1 hosd_i.measure_zero_one
    rw [Set.sdiff_eq_compl_inter, Set.inter_comm (Mᵢ ⁻¹' {0})ᶜ, fin_two_compl_zero', hzero1,
      add_zero] at hsplit
    intro hzero
    apply h0
    rw [← hsplit]
    have hsub0 : (Xⱼ ⁻¹' {b} ∩ Xᵢ ⁻¹' {0}) ∩ Mᵢ ⁻¹' {0} ⊆ Xⱼ ⁻¹' {b} ∩ Mᵢ ⁻¹' {0} :=
      fun _ hω ↦ ⟨hω.1.1, hω.2⟩
    exact measure_mono_null hsub0 hzero

/-- Non-vanishing of the joint fiber $X_j = 1 \cap M_i = 1$ under `IsOSDPRRMechanism`,
`IsCondIndepGiven`, $\mu(X_j = 1) \neq 0$, and $\delta_2^{(ij)} \neq 1$. -/
lemma measure_inter_M_one_ne_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Xᵢ Mᵢ Xⱼ : Ω → Fin 2} {εᵢ : ℝ}
    (hosd_i : IsOSDPRRMechanism μ Xᵢ Mᵢ εᵢ) (hcind_X : IsCondIndepGiven μ Xⱼ Mᵢ Xᵢ)
    (hXj1 : μ (Xⱼ ⁻¹' {1}) ≠ 0) (hδ₂ : condSensOneProb μ Xᵢ Xⱼ ≠ 1) :
    μ (Xⱼ ⁻¹' {1} ∩ Mᵢ ⁻¹' {1}) ≠ 0 := by
  have hmXi1 : MeasurableSet (Xᵢ ⁻¹' {1}) := hosd_i.weak.measurable_X (measurableSet_singleton 1)
  have h1_sub_pos : 0 < 1 - condSensOneProb μ Xᵢ Xⱼ :=
    sub_pos.mpr (lt_of_le_of_ne (condSensOneProb_le_one μ Xᵢ Xⱼ) hδ₂)
  have hXj1_pos : 0 < μ.real (Xⱼ ⁻¹' {1}) := ENNReal.toReal_pos hXj1 (measure_ne_top μ _)
  have hinter_pos : 0 < μ.real (Xᵢ ⁻¹' {1} ∩ Xⱼ ⁻¹' {1}) := by
    have hm : (μ[|Xⱼ ⁻¹' {1}]).real (Xᵢ ⁻¹' {1}) * μ.real (Xⱼ ⁻¹' {1}) =
        μ.real (Xᵢ ⁻¹' {1} ∩ Xⱼ ⁻¹' {1}) := by
      rw [Measure.real, cond_apply' hmXi1, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← Measure.real, ← Measure.real, Set.inter_comm]
      have hne : μ.real (Xⱼ ⁻¹' {1}) ≠ 0 := hXj1_pos.ne'
      field_simp
    rw [← hm, ← one_sub_condSensOneProb hosd_i.weak.measurable_X hXj1]
    exact mul_pos h1_sub_pos hXj1_pos
  have hinter_ne : μ (Xᵢ ⁻¹' {1} ∩ Xⱼ ⁻¹' {1}) ≠ 0 := fun h0 ↦ by
    simp [Measure.real, h0] at hinter_pos
  have hXi1 : μ (Xᵢ ⁻¹' {1}) ≠ 0 := fun h0 ↦
    hinter_ne (measure_mono_null Set.inter_subset_left h0)
  have hcond_M1 : μ[|Xᵢ ⁻¹' {1}] (Mᵢ ⁻¹' {1}) ≠ 0 := by
    rw [cond_apply hmXi1, hosd_i.weak.measure_one_one, mul_comm (ENNReal.ofReal _), ← mul_assoc,
      ENNReal.inv_mul_cancel hXi1 (measure_ne_top μ _), one_mul]
    exact (ENNReal.ofReal_pos.mpr
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hosd_i.eps_pos)))).ne'
  have h3 : μ (Xᵢ ⁻¹' {1} ∩ (Xⱼ ⁻¹' {1} ∩ Mᵢ ⁻¹' {1})) ≠ 0 := by
    rw [hcind_X.measure_inter_eq 1 1 hmXi1]
    exact mul_ne_zero hinter_ne hcond_M1
  exact fun hzero ↦ h3 (measure_mono_null Set.inter_subset_right hzero)

/-- General colluding-application posterior probability ratio factorization: when $M_j$ and
$M_i$ are conditionally independent given $X_j$, the joint
posterior odds of $X_j$ given $(M_i = m_i, M_j = m_j)$ factor as the posterior odds of $X_j$ given
$M_i = m_i$ multiplied by the likelihood ratio of $M_j = m_j$ given $X_j$. -/
theorem colluding_posterior_ratio_general {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {Xⱼ : Ω → Fin 2} {Mᵢ : Ω → α} {Mⱼ : Ω → β} {mᵢ : α} {mⱼ : β}
    (hcind_M : IsCondIndepGiven μ Mⱼ Mᵢ Xⱼ)
    (hmXj0 : MeasurableSet (Xⱼ ⁻¹' {0})) (hmXj1 : MeasurableSet (Xⱼ ⁻¹' {1}))
    (hmMi : MeasurableSet (Mᵢ ⁻¹' {mᵢ})) (hmMj : MeasurableSet (Mⱼ ⁻¹' {mⱼ}))
    (hden : μ (Xⱼ ⁻¹' {1} ∩ (Mᵢ ⁻¹' {mᵢ} ∩ Mⱼ ⁻¹' {mⱼ})) ≠ 0) :
    (μ[|Mᵢ ⁻¹' {mᵢ} ∩ Mⱼ ⁻¹' {mⱼ}]).real (Xⱼ ⁻¹' {0}) /
      (μ[|Mᵢ ⁻¹' {mᵢ} ∩ Mⱼ ⁻¹' {mⱼ}]).real (Xⱼ ⁻¹' {1}) =
      ((μ[|Mᵢ ⁻¹' {mᵢ}]).real (Xⱼ ⁻¹' {0}) / (μ[|Mᵢ ⁻¹' {mᵢ}]).real (Xⱼ ⁻¹' {1})) *
        ((μ[|Xⱼ ⁻¹' {0}]).real (Mⱼ ⁻¹' {mⱼ}) / (μ[|Xⱼ ⁻¹' {1}]).real (Mⱼ ⁻¹' {mⱼ})) := by
  have hMM_ne : μ (Mᵢ ⁻¹' {mᵢ} ∩ Mⱼ ⁻¹' {mⱼ}) ≠ 0 :=
    fun h0 ↦ hden (measure_mono_null Set.inter_subset_right h0)
  have hMi_ne : μ (Mᵢ ⁻¹' {mᵢ}) ≠ 0 :=
    fun h0 ↦ hMM_ne (measure_mono_null Set.inter_subset_left h0)
  have hMM_pos : 0 < μ.real (Mᵢ ⁻¹' {mᵢ} ∩ Mⱼ ⁻¹' {mⱼ}) :=
    ENNReal.toReal_pos hMM_ne (measure_ne_top μ _)
  have hMi_pos : 0 < μ.real (Mᵢ ⁻¹' {mᵢ}) := ENNReal.toReal_pos hMi_ne (measure_ne_top μ _)
  have hterm : ∀ b : Fin 2, MeasurableSet (Xⱼ ⁻¹' {b}) →
      (μ[|Mᵢ ⁻¹' {mᵢ} ∩ Mⱼ ⁻¹' {mⱼ}]).real (Xⱼ ⁻¹' {b}) =
        (μ.real (Mᵢ ⁻¹' {mᵢ}) / μ.real (Mᵢ ⁻¹' {mᵢ} ∩ Mⱼ ⁻¹' {mⱼ})) *
          ((μ[|Mᵢ ⁻¹' {mᵢ}]).real (Xⱼ ⁻¹' {b}) * (μ[|Xⱼ ⁻¹' {b}]).real (Mⱼ ⁻¹' {mⱼ})) :=
    fun b hmXjb ↦ by
      have hset : (Mᵢ ⁻¹' {mᵢ} ∩ Mⱼ ⁻¹' {mⱼ}) ∩ Xⱼ ⁻¹' {b} =
          Xⱼ ⁻¹' {b} ∩ (Mᵢ ⁻¹' {mᵢ} ∩ Mⱼ ⁻¹' {mⱼ}) := by ext ω; simp; tauto
      have hcond_Mi : μ.real (Xⱼ ⁻¹' {b} ∩ Mᵢ ⁻¹' {mᵢ}) =
          μ.real (Mᵢ ⁻¹' {mᵢ}) * (μ[|Mᵢ ⁻¹' {mᵢ}]).real (Xⱼ ⁻¹' {b}) := by
        have hmul := congrArg ENNReal.toReal (cond_mul_eq_inter hmMi (Xⱼ ⁻¹' {b}) μ)
        rw [ENNReal.toReal_mul, mul_comm, Set.inter_comm] at hmul
        exact hmul.symm
      rw [Measure.real, cond_apply (hmMi.inter hmMj), hset, ENNReal.toReal_mul,
        ENNReal.toReal_inv, ← Measure.real, ← Measure.real,
        hcind_M.symm.measureReal_inter_eq mᵢ mⱼ hmXjb, hcond_Mi]
      ring
  have hc_ne : μ.real (Mᵢ ⁻¹' {mᵢ}) / μ.real (Mᵢ ⁻¹' {mᵢ} ∩ Mⱼ ⁻¹' {mⱼ}) ≠ 0 :=
    (div_pos hMi_pos hMM_pos).ne'
  rw [hterm 0 hmXj0, hterm 1 hmXj1, mul_div_mul_left _ _ hc_ne, mul_div_mul_comm]

/-- Colluding-application posterior probability ratio of $X_j$ given that both $r_i$ and $r_j$ are
suppressed ($M_i = 0, M_j = 0$). -/
theorem colluding_posterior_ratio_suppressed_suppressed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Xᵢ Mᵢ Xⱼ Mⱼ : Ω → Fin 2} {εᵢ εⱼ : ℝ}
    (hosd_i : IsOSDPRRMechanismWeak μ Xᵢ Mᵢ εᵢ)
    (hosd_j : IsOSDPRRMechanismWeak μ Xⱼ Mⱼ εⱼ)
    (hcind_X : IsCondIndepGiven μ Xⱼ Mᵢ Xᵢ)
    (hcind_M : IsCondIndepGiven μ Mⱼ Mᵢ Xⱼ)
    (hXj0 : μ (Xⱼ ⁻¹' {0}) ≠ 0) (hXj1 : μ (Xⱼ ⁻¹' {1}) ≠ 0) :
    (μ[|Mᵢ ⁻¹' {0} ∩ Mⱼ ⁻¹' {0}]).real (Xⱼ ⁻¹' {0}) /
      (μ[|Mᵢ ⁻¹' {0} ∩ Mⱼ ⁻¹' {0}]).real (Xⱼ ⁻¹' {1}) =
      suppressionLeakageFactor (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ) εᵢ *
        Real.exp εⱼ * (μ.real (Xⱼ ⁻¹' {0}) / μ.real (Xⱼ ⁻¹' {1})) := by
  have hmXj0 : MeasurableSet (Xⱼ ⁻¹' {0}) := hosd_j.measurable_X (measurableSet_singleton 0)
  have hmXj1 : MeasurableSet (Xⱼ ⁻¹' {1}) := hosd_j.measurable_X (measurableSet_singleton 1)
  have hmMi0 : MeasurableSet (Mᵢ ⁻¹' {0}) := hosd_i.measurable_M (measurableSet_singleton 0)
  have hmMj0 : MeasurableSet (Mⱼ ⁻¹' {0}) := hosd_j.measurable_M (measurableSet_singleton 0)
  have hcond_Mj0_0 : μ[|Xⱼ ⁻¹' {0}] (Mⱼ ⁻¹' {0}) = 1 := by
    rw [cond_apply hmXj0, hosd_j.measure_zero_zero,
      ENNReal.inv_mul_cancel hXj0 (measure_ne_top μ _)]
  have hcond_Mj0_1 : μ[|Xⱼ ⁻¹' {1}] (Mⱼ ⁻¹' {0}) = ENNReal.ofReal (Real.exp (-εⱼ)) := by
    rw [cond_apply hmXj1, hosd_j.measure_one_zero, mul_comm (ENNReal.ofReal _), ← mul_assoc,
      ENNReal.inv_mul_cancel hXj1 (measure_ne_top μ _), one_mul]
  have hcond_Mj0_0_r : (μ[|Xⱼ ⁻¹' {0}]).real (Mⱼ ⁻¹' {0}) = 1 := by
    simp [Measure.real, hcond_Mj0_0]
  have hcond_Mj0_1_r : (μ[|Xⱼ ⁻¹' {1}]).real (Mⱼ ⁻¹' {0}) = Real.exp (-εⱼ) := by
    simp [Measure.real, hcond_Mj0_1, Real.exp_nonneg]
  have hden : μ (Xⱼ ⁻¹' {1} ∩ (Mᵢ ⁻¹' {0} ∩ Mⱼ ⁻¹' {0})) ≠ 0 := by
    rw [hcind_M.symm.measure_inter_eq 0 0 hmXj1, hcond_Mj0_1]
    exact mul_ne_zero (measure_inter_M_zero_ne_zero hosd_i hcind_X hXj1)
      (ENNReal.ofReal_pos.mpr (Real.exp_pos (-εⱼ))).ne'
  rw [colluding_posterior_ratio_general hcind_M hmXj0 hmXj1 hmMi0 hmMj0 hden,
    dependent_posterior_ratio_suppressed hosd_i hcind_X hXj0 hXj1,
    hcond_Mj0_0_r, hcond_Mj0_1_r, Real.exp_neg, one_div, inv_inv]
  ring

/-- Colluding-application posterior probability ratio of $X_j$ given that $r_i$ is released and
$r_j$ is suppressed ($M_i = 1, M_j = 0$). -/
theorem colluding_posterior_ratio_released_suppressed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Xᵢ Mᵢ Xⱼ Mⱼ : Ω → Fin 2} {εᵢ εⱼ : ℝ}
    (hosd_i : IsOSDPRRMechanism μ Xᵢ Mᵢ εᵢ)
    (hosd_j : IsOSDPRRMechanismWeak μ Xⱼ Mⱼ εⱼ)
    (hcind_X : IsCondIndepGiven μ Xⱼ Mᵢ Xᵢ)
    (hcind_M : IsCondIndepGiven μ Mⱼ Mᵢ Xⱼ)
    (hXj0 : μ (Xⱼ ⁻¹' {0}) ≠ 0) (hXj1 : μ (Xⱼ ⁻¹' {1}) ≠ 0)
    (hδ₂ : condSensOneProb μ Xᵢ Xⱼ ≠ 1) :
    (μ[|Mᵢ ⁻¹' {1} ∩ Mⱼ ⁻¹' {0}]).real (Xⱼ ⁻¹' {0}) /
      (μ[|Mᵢ ⁻¹' {1} ∩ Mⱼ ⁻¹' {0}]).real (Xⱼ ⁻¹' {1}) =
      releaseLeakageFactor (condSensZeroProb μ Xᵢ Xⱼ) (condSensOneProb μ Xᵢ Xⱼ) *
        Real.exp εⱼ * (μ.real (Xⱼ ⁻¹' {0}) / μ.real (Xⱼ ⁻¹' {1})) := by
  have hmXj0 : MeasurableSet (Xⱼ ⁻¹' {0}) := hosd_j.measurable_X (measurableSet_singleton 0)
  have hmXj1 : MeasurableSet (Xⱼ ⁻¹' {1}) := hosd_j.measurable_X (measurableSet_singleton 1)
  have hmMi1 : MeasurableSet (Mᵢ ⁻¹' {1}) := hosd_i.weak.measurable_M (measurableSet_singleton 1)
  have hmMj0 : MeasurableSet (Mⱼ ⁻¹' {0}) := hosd_j.measurable_M (measurableSet_singleton 0)
  have hcond_Mj0_0 : μ[|Xⱼ ⁻¹' {0}] (Mⱼ ⁻¹' {0}) = 1 := by
    rw [cond_apply hmXj0, hosd_j.measure_zero_zero,
      ENNReal.inv_mul_cancel hXj0 (measure_ne_top μ _)]
  have hcond_Mj0_1 : μ[|Xⱼ ⁻¹' {1}] (Mⱼ ⁻¹' {0}) = ENNReal.ofReal (Real.exp (-εⱼ)) := by
    rw [cond_apply hmXj1, hosd_j.measure_one_zero, mul_comm (ENNReal.ofReal _), ← mul_assoc,
      ENNReal.inv_mul_cancel hXj1 (measure_ne_top μ _), one_mul]
  have hcond_Mj0_0_r : (μ[|Xⱼ ⁻¹' {0}]).real (Mⱼ ⁻¹' {0}) = 1 := by
    simp [Measure.real, hcond_Mj0_0]
  have hcond_Mj0_1_r : (μ[|Xⱼ ⁻¹' {1}]).real (Mⱼ ⁻¹' {0}) = Real.exp (-εⱼ) := by
    simp [Measure.real, hcond_Mj0_1, Real.exp_nonneg]
  have hden : μ (Xⱼ ⁻¹' {1} ∩ (Mᵢ ⁻¹' {1} ∩ Mⱼ ⁻¹' {0})) ≠ 0 := by
    rw [hcind_M.symm.measure_inter_eq 1 0 hmXj1, hcond_Mj0_1]
    exact mul_ne_zero (measure_inter_M_one_ne_zero hosd_i hcind_X hXj1 hδ₂)
      (ENNReal.ofReal_pos.mpr (Real.exp_pos (-εⱼ))).ne'
  rw [colluding_posterior_ratio_general hcind_M hmXj0 hmXj1 hmMi1 hmMj0 hden,
    dependent_posterior_ratio_released hosd_i hcind_X hXj0 hXj1 hδ₂,
    hcond_Mj0_0_r, hcond_Mj0_1_r, Real.exp_neg, one_div, inv_inv]
  ring

/-- Concrete multi-attribute instantiation of `colluding_posterior_ratio_suppressed_suppressed` on
`osdprrPiMeasure μ P hP ε` for distinct attributes `i ≠ j`. -/
theorem colluding_posterior_ratio_suppressed_suppressed_osdprrPiMeasure {ι : Type*} [Fintype ι]
    {R : ι → Type*} [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k))
    [IsProbabilityMeasure μ] (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k))
    {ε : ι → ℝ} {i j : ι} (hij : i ≠ j) (hεi : 0 ≤ ε i) (hεj : 0 ≤ ε j)
    (hXj0 : μ ((fun r ↦ P j (r j)) ⁻¹' {0}) ≠ 0)
    (hXj1 : μ ((fun r ↦ P j (r j)) ⁻¹' {1}) ≠ 0) :
    ((osdprrPiMeasure μ P hP ε)[|
        ((fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {0}) ∩
          ((fun ω ↦ releaseIndicator (ω.2 j)) ⁻¹' {0})]).real
        ((fun ω ↦ P j (ω.1 j)) ⁻¹' {0}) /
      ((osdprrPiMeasure μ P hP ε)[|
        ((fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {0}) ∩
          ((fun ω ↦ releaseIndicator (ω.2 j)) ⁻¹' {0})]).real
        ((fun ω ↦ P j (ω.1 j)) ⁻¹' {1}) =
      suppressionLeakageFactor
        (condSensZeroProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
        (condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j))) (ε i) *
        Real.exp (ε j) *
        (μ.real ((fun r ↦ P j (r j)) ⁻¹' {0}) / μ.real ((fun r ↦ P j (r j)) ⁻¹' {1})) := by
  have h0 := osdprrPiMeasure_sens_preimage μ P hP ε j 0
  have h1 := osdprrPiMeasure_sens_preimage μ P hP ε j 1
  have hmain := colluding_posterior_ratio_suppressed_suppressed
    (isOSDPRRMechanismWeak_osdprrPiMeasure μ P hP hεi)
    (isOSDPRRMechanismWeak_osdprrPiMeasure μ P hP hεj)
    (condIndep_osdprrPiMeasure μ P hP j hεi)
    (isCondIndepGiven_release_osdprrPiMeasure μ P hP hij hεj)
    (by rwa [h0]) (by rwa [h1])
  rw [condSensZeroProb_osdprrPiMeasure, condSensOneProb_osdprrPiMeasure] at hmain
  rw [hmain]; simp only [Measure.real, h0, h1]

/-- Concrete multi-attribute instantiation of `colluding_posterior_ratio_released_suppressed` on
`osdprrPiMeasure μ P hP ε` for distinct attributes `i ≠ j`. -/
theorem colluding_posterior_ratio_released_suppressed_osdprrPiMeasure {ι : Type*} [Fintype ι]
    {R : ι → Type*} [∀ k, MeasurableSpace (R k)] (μ : Measure (∀ k, R k))
    [IsProbabilityMeasure μ] (P : ∀ k, R k → Fin 2) (hP : ∀ k, Measurable (P k))
    {ε : ι → ℝ} {i j : ι} (hij : i ≠ j) (hεi : 0 < ε i) (hεj : 0 ≤ ε j)
    (hXj0 : μ ((fun r ↦ P j (r j)) ⁻¹' {0}) ≠ 0)
    (hXj1 : μ ((fun r ↦ P j (r j)) ⁻¹' {1}) ≠ 0)
    (hδ₂ : condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)) ≠ 1) :
    ((osdprrPiMeasure μ P hP ε)[|
        ((fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {1}) ∩
          ((fun ω ↦ releaseIndicator (ω.2 j)) ⁻¹' {0})]).real
        ((fun ω ↦ P j (ω.1 j)) ⁻¹' {0}) /
      ((osdprrPiMeasure μ P hP ε)[|
        ((fun ω ↦ releaseIndicator (ω.2 i)) ⁻¹' {1}) ∩
          ((fun ω ↦ releaseIndicator (ω.2 j)) ⁻¹' {0})]).real
        ((fun ω ↦ P j (ω.1 j)) ⁻¹' {1}) =
      releaseLeakageFactor
        (condSensZeroProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j)))
        (condSensOneProb μ (fun r ↦ P i (r i)) (fun r ↦ P j (r j))) *
        Real.exp (ε j) *
        (μ.real ((fun r ↦ P j (r j)) ⁻¹' {0}) / μ.real ((fun r ↦ P j (r j)) ⁻¹' {1})) := by
  have h0 := osdprrPiMeasure_sens_preimage μ P hP ε j 0
  have h1 := osdprrPiMeasure_sens_preimage μ P hP ε j 1
  have hmain := colluding_posterior_ratio_released_suppressed
    (isOSDPRRMechanism_osdprrPiMeasure μ P hP hεi)
    (isOSDPRRMechanismWeak_osdprrPiMeasure μ P hP hεj)
    (condIndep_osdprrPiMeasure μ P hP j hεi.le)
    (isCondIndepGiven_release_osdprrPiMeasure μ P hP hij hεj)
    (by rwa [h0]) (by rwa [h1]) (by rwa [condSensOneProb_osdprrPiMeasure])
  rw [condSensZeroProb_osdprrPiMeasure, condSensOneProb_osdprrPiMeasure] at hmain
  rw [hmain]; simp only [Measure.real, h0, h1]

/-! #### Cancellation and reinforcement regimes -/

/-- When $0 \le \delta_1 < \delta_2$ and $\epsilon > 0$, the suppression leakage factor satisfies
$f_1^{(ij)}(\epsilon) < 1$ (attenuation / potential cancellation regime). -/
theorem suppressionLeakageFactor_lt_one_of_lt {δ₁ δ₂ ε : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ < δ₂)
    (hε : 0 < ε) : suppressionLeakageFactor δ₁ δ₂ ε < 1 := by
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden : 0 < δ₂ * (Real.exp ε - 1) + 1 := by nlinarith
  rw [suppressionLeakageFactor_def, div_lt_one hden]
  nlinarith

/-- Weak attenuation bound: when $0 \le \delta_1 \le \delta_2$ and $\epsilon \ge 0$,
$f_1^{(ij)}(\epsilon) \le 1$. -/
lemma suppressionLeakageFactor_le_one_of_le {δ₁ δ₂ ε : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂)
    (hε : 0 ≤ ε) : suppressionLeakageFactor δ₁ δ₂ ε ≤ 1 := by
  have hexp : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
  have hden : 0 < δ₂ * (Real.exp ε - 1) + 1 := by nlinarith
  rw [suppressionLeakageFactor_def, div_le_one hden]
  nlinarith

/-- At $\epsilon = 0$, $f_1^{(ij)}(0) = 1$, so the strict inequality $f_1^{(ij)}(\epsilon) < 1$
does not hold for all $\epsilon \ge 0$ even when $0 \le \delta_1 < \delta_2 \le 1$. -/
theorem not_forall_nonneg_suppressionLeakageFactor_lt_one {δ₁ δ₂ : ℝ} :
    ¬ (∀ ε : ℝ, 0 ≤ ε → suppressionLeakageFactor δ₁ δ₂ ε < 1) := by
  intro h
  have h0 := h 0 le_rfl
  rw [suppressionLeakageFactor_zero] at h0
  exact lt_irrefl 1 h0

/-- When $0 \le \delta_2 < \delta_1$ and $\epsilon > 0$, the suppression leakage factor satisfies
$1 < f_1^{(ij)}(\epsilon)$ (reinforcement regime). -/
theorem suppressionLeakageFactor_gt_one_of_gt {δ₁ δ₂ ε : ℝ} (hδ₂ : 0 ≤ δ₂) (hδ : δ₂ < δ₁)
    (hε : 0 < ε) : 1 < suppressionLeakageFactor δ₁ δ₂ ε := by
  have hexp : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hden : 0 < δ₂ * (Real.exp ε - 1) + 1 := by nlinarith
  rw [suppressionLeakageFactor_def, one_lt_div hden]
  nlinarith

/-- Reinforcement under colluding suppressions: when $0 \le \delta_2 < \delta_1$,
$\epsilon_i > 0$, and $\epsilon_j \ge 0$, the combined multiplicative factor
$f_1^{(ij)}(\epsilon_i) e^{\epsilon_j}$ exceeds $1$. -/
theorem one_lt_suppressionLeakageFactor_mul_exp_of_gt {δ₁ δ₂ εᵢ εⱼ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hδ : δ₂ < δ₁) (hεᵢ : 0 < εᵢ) (hεⱼ : 0 ≤ εⱼ) :
    1 < suppressionLeakageFactor δ₁ δ₂ εᵢ * Real.exp εⱼ := by
  have hf1 : 1 < suppressionLeakageFactor δ₁ δ₂ εᵢ :=
    suppressionLeakageFactor_gt_one_of_gt hδ₂ hδ hεᵢ
  have hexp : 1 ≤ Real.exp εⱼ := Real.one_le_exp hεⱼ
  nlinarith

/-- When $\delta_1 < \delta_2 < 1$, the release leakage factor satisfies $1 < f_2^{(ij)}$, showing
that $\delta_1 < \delta_2$ yields reinforcement rather than cancellation when $M_i = 1$. -/
theorem releaseLeakageFactor_gt_one_of_lt {δ₁ δ₂ : ℝ} (hδ : δ₁ < δ₂) (hδ₂ : δ₂ < 1) :
    1 < releaseLeakageFactor δ₁ δ₂ := by
  have hden : 0 < 1 - δ₂ := sub_pos.mpr hδ₂
  rw [releaseLeakageFactor_def, one_lt_div hden]
  linarith

/-- When $\delta_1 < \delta_2 < 1$ and $\epsilon_j \ge 0$, the colluding released-suppressed
factor satisfies $1 < f_2^{(ij)} e^{\epsilon_j}$ (so cancellation to $1$ cannot occur in this
regime). -/
theorem one_lt_releaseLeakageFactor_mul_exp_of_lt {δ₁ δ₂ εⱼ : ℝ} (hδ : δ₁ < δ₂) (hδ₂ : δ₂ < 1)
    (hεⱼ : 0 ≤ εⱼ) : 1 < releaseLeakageFactor δ₁ δ₂ * Real.exp εⱼ := by
  have hf2 : 1 < releaseLeakageFactor δ₁ δ₂ := releaseLeakageFactor_gt_one_of_lt hδ hδ₂
  have hexp : 1 ≤ Real.exp εⱼ := Real.one_le_exp hεⱼ
  nlinarith

/-- When $\delta_2 < \delta_1$ and $\delta_2 < 1$, the release leakage factor satisfies
$f_2^{(ij)} < 1$ (the actual attenuation regime for $M_i = 1$). -/
theorem releaseLeakageFactor_lt_one_of_gt {δ₁ δ₂ : ℝ} (hδ : δ₂ < δ₁) (hδ₂ : δ₂ < 1) :
    releaseLeakageFactor δ₁ δ₂ < 1 := by
  have hden : 0 < 1 - δ₂ := sub_pos.mpr hδ₂
  rw [releaseLeakageFactor_def, div_lt_one hden]
  linarith

/-! #### Concrete correlated two-attribute cancellation and reinforcement witnesses -/

private noncomputable def antiCorrelatedTwoAttrPMF : PMF (Fin 2 → Fin 2) :=
  PMF.ofFintype
    (fun r : Fin 2 → Fin 2 ↦
      if r 0 = r 1 then ((1 / 8 : ℝ≥0) : ℝ≥0∞) else ((3 / 8 : ℝ≥0) : ℝ≥0∞))
    (by
      rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [↓reduceIte, h01, h01.symm]
      norm_cast
      norm_num)

private noncomputable def antiCorrelatedTwoAttrMeasure : Measure (Fin 2 → Fin 2) :=
  antiCorrelatedTwoAttrPMF.toMeasure

private instance instIsProbabilityMeasureAntiCorrelatedTwoAttr :
    IsProbabilityMeasure antiCorrelatedTwoAttrMeasure := by
  dsimp [antiCorrelatedTwoAttrMeasure]
  infer_instance

private lemma antiCorrelatedTwoAttrMeasure_singleton (r : Fin 2 → Fin 2) :
    antiCorrelatedTwoAttrMeasure {r} =
      if r 0 = r 1 then ((1 / 8 : ℝ≥0) : ℝ≥0∞) else ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
  rw [antiCorrelatedTwoAttrMeasure,
    antiCorrelatedTwoAttrPMF.toMeasure_apply_singleton r (measurableSet_singleton r),
    antiCorrelatedTwoAttrPMF, PMF.ofFintype_apply]

private lemma antiCorrelatedTwoAttrMeasure_coord (k b : Fin 2) :
    antiCorrelatedTwoAttrMeasure ((fun r : Fin 2 → Fin 2 ↦ r k) ⁻¹' {b}) =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  have heq : ((fun r : Fin 2 → Fin 2 ↦ r k) ⁻¹' {b}) =
      ((Finset.univ.filter fun r : Fin 2 → Fin 2 ↦ r k = b) : Set (Fin 2 → Fin 2)) := by
    ext r; simp
  rw [heq, ← sum_measure_singleton, Finset.sum_filter,
    ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, finTwoArrowEquiv_symm_apply, antiCorrelatedTwoAttrMeasure_singleton]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases k <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, h01, h10, zero_add, add_zero] <;>
    norm_cast <;> norm_num

private lemma antiCorrelatedTwoAttrMeasure_pair_zero (b : Fin 2) :
    antiCorrelatedTwoAttrMeasure
        (((fun r : Fin 2 → Fin 2 ↦ r 1) ⁻¹' {b}) ∩ ((fun r ↦ r 0) ⁻¹' {0})) =
      if b = 0 then ((1 / 8 : ℝ≥0) : ℝ≥0∞) else ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
  let r₀ : Fin 2 → Fin 2 := ![0, b]
  have heq : (((fun r : Fin 2 → Fin 2 ↦ r 1) ⁻¹' {b}) ∩ ((fun r ↦ r 0) ⁻¹' {0})) = {r₀} := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Fin.forall_fin_two, r₀, Matrix.cons_val_zero, Matrix.cons_val_one, and_comm]
  rw [heq, antiCorrelatedTwoAttrMeasure_singleton]
  simp [r₀, eq_comm]

private lemma condSens_antiCorrelatedTwoAttrMeasure :
    condSensZeroProb antiCorrelatedTwoAttrMeasure (fun r ↦ r 0) (fun r ↦ r 1) = 1 / 4 ∧
      condSensOneProb antiCorrelatedTwoAttrMeasure (fun r ↦ r 0) (fun r ↦ r 1) = 3 / 4 := by
  have hm0 : MeasurableSet ((fun r : Fin 2 → Fin 2 ↦ r 0) ⁻¹' {0}) := MeasurableSet.of_discrete
  constructor
  · rw [condSensZeroProb_def, Measure.real, cond_apply' hm0,
      antiCorrelatedTwoAttrMeasure_coord 1 0, antiCorrelatedTwoAttrMeasure_pair_zero 0]
    simp only [↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal]
    norm_num
  · rw [condSensOneProb_def, Measure.real, cond_apply' hm0,
      antiCorrelatedTwoAttrMeasure_coord 1 1, antiCorrelatedTwoAttrMeasure_pair_zero 1]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal]
    norm_num

/-- Concrete correlated 2-attribute `osdprrPiMeasure` witness demonstrating exact colluding-query
cancellation: there exist a correlated database measure $\mu$ on
`Fin 2 → Fin 2` and strictly positive privacy budgets $\epsilon_0, \epsilon_1 > 0$ with
$\delta_1^{(01)} < \delta_2^{(01)}$ such that $f_1^{(01)}(\epsilon_0) e^{\epsilon_1} = 1$, so
observing both suppressions $(M_0 = 0, M_1 = 0)$ leaves the posterior odds of $X_1$ equal to its
prior odds. -/
theorem exists_colluding_cancellation_witness :
    ∃ (μ : Measure (Fin 2 → Fin 2)) (_ : IsProbabilityMeasure μ)
      (P : ∀ _ : Fin 2, Fin 2 → Fin 2) (hP : ∀ k, Measurable (P k)) (ε : Fin 2 → ℝ),
      0 < ε 0 ∧ 0 < ε 1 ∧
      μ ((fun r ↦ P 1 (r 1)) ⁻¹' {0}) ≠ 0 ∧
      μ ((fun r ↦ P 1 (r 1)) ⁻¹' {1}) ≠ 0 ∧
      condSensZeroProb μ (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1)) <
        condSensOneProb μ (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1)) ∧
      suppressionLeakageFactor
          (condSensZeroProb μ (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1)))
          (condSensOneProb μ (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1))) (ε 0) *
        Real.exp (ε 1) = 1 ∧
      ((osdprrPiMeasure μ P hP ε)[|
          ((fun ω ↦ releaseIndicator (ω.2 0)) ⁻¹' {0}) ∩
            ((fun ω ↦ releaseIndicator (ω.2 1)) ⁻¹' {0})]).real
          ((fun ω ↦ P 1 (ω.1 1)) ⁻¹' {0}) /
        ((osdprrPiMeasure μ P hP ε)[|
          ((fun ω ↦ releaseIndicator (ω.2 0)) ⁻¹' {0}) ∩
            ((fun ω ↦ releaseIndicator (ω.2 1)) ⁻¹' {0})]).real
          ((fun ω ↦ P 1 (ω.1 1)) ⁻¹' {1}) =
        μ.real ((fun r ↦ P 1 (r 1)) ⁻¹' {0}) / μ.real ((fun r ↦ P 1 (r 1)) ⁻¹' {1}) := by
  let P : ∀ _ : Fin 2, Fin 2 → Fin 2 := fun _ x ↦ x
  have hP : ∀ k : Fin 2, Measurable (P k) := fun _ ↦ measurable_id
  let ε : Fin 2 → ℝ := ![Real.log 3, Real.log (5 / 3)]
  have hε0 : 0 < ε 0 := by dsimp [ε]; exact Real.log_pos (by norm_num)
  have hε1 : 0 < ε 1 := by dsimp [ε]; exact Real.log_pos (by norm_num)
  have hX10 : antiCorrelatedTwoAttrMeasure ((fun r ↦ P 1 (r 1)) ⁻¹' {0}) ≠ 0 := by
    dsimp [P]; rw [antiCorrelatedTwoAttrMeasure_coord]; norm_cast; norm_num
  have hX11 : antiCorrelatedTwoAttrMeasure ((fun r ↦ P 1 (r 1)) ⁻¹' {1}) ≠ 0 := by
    dsimp [P]; rw [antiCorrelatedTwoAttrMeasure_coord]; norm_cast; norm_num
  obtain ⟨hδ₁, hδ₂⟩ := condSens_antiCorrelatedTwoAttrMeasure
  have hprod : suppressionLeakageFactor
      (condSensZeroProb antiCorrelatedTwoAttrMeasure (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1)))
      (condSensOneProb antiCorrelatedTwoAttrMeasure (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1)))
        (ε 0) * Real.exp (ε 1) = 1 := by
    dsimp [P, ε]
    rw [hδ₁, hδ₂]
    simp only [suppressionLeakageFactor_def, Real.exp_log (by positivity : (0 : ℝ) < 3),
      Real.exp_log (by positivity : (0 : ℝ) < 5 / 3)]
    norm_num
  refine ⟨antiCorrelatedTwoAttrMeasure, inferInstance, P, hP, ε, hε0, hε1, hX10, hX11, ?_,
    hprod, ?_⟩
  · dsimp [P]; rw [hδ₁, hδ₂]; norm_num
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    rw [colluding_posterior_ratio_suppressed_suppressed_osdprrPiMeasure antiCorrelatedTwoAttrMeasure
      P hP h01 hε0.le hε1.le hX10 hX11, hprod, one_mul]

/-- Concrete correlated 2-attribute `osdprrPiMeasure` counterexample for the released-suppressed
regime when $\delta_1^{(01)} < \delta_2^{(01)}$ (`main.tex` lines 170–171): there exist a
correlated database probability measure $\mu$ on `Fin 2 → Fin 2` with
$\delta_1^{(01)} < \delta_2^{(01)} < 1$ and positive prior odds such that for **every** choice of
strictly positive privacy budgets $\epsilon_0, \epsilon_1 > 0$, the released-suppressed factor
satisfies $1 < f_2^{(01)} e^{\epsilon_1}$ and the colluding posterior odds given
$(M_0 = 1, M_1 = 0)$ strictly exceed the prior odds (refuting cancellation in this regime). -/
theorem exists_colluding_released_reinforcement_witness :
    ∃ (μ : Measure (Fin 2 → Fin 2)) (_ : IsProbabilityMeasure μ)
      (P : ∀ _ : Fin 2, Fin 2 → Fin 2) (hP : ∀ k, Measurable (P k)),
      μ ((fun r ↦ P 1 (r 1)) ⁻¹' {0}) ≠ 0 ∧
      μ ((fun r ↦ P 1 (r 1)) ⁻¹' {1}) ≠ 0 ∧
      condSensZeroProb μ (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1)) <
        condSensOneProb μ (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1)) ∧
      condSensOneProb μ (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1)) ≠ 1 ∧
      ∀ ε : Fin 2 → ℝ, 0 < ε 0 → 0 < ε 1 →
        1 < releaseLeakageFactor
              (condSensZeroProb μ (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1)))
              (condSensOneProb μ (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1))) *
            Real.exp (ε 1) ∧
          μ.real ((fun r ↦ P 1 (r 1)) ⁻¹' {0}) / μ.real ((fun r ↦ P 1 (r 1)) ⁻¹' {1}) <
            ((osdprrPiMeasure μ P hP ε)[|
                ((fun ω ↦ releaseIndicator (ω.2 0)) ⁻¹' {1}) ∩
                  ((fun ω ↦ releaseIndicator (ω.2 1)) ⁻¹' {0})]).real
                ((fun ω ↦ P 1 (ω.1 1)) ⁻¹' {0}) /
              ((osdprrPiMeasure μ P hP ε)[|
                ((fun ω ↦ releaseIndicator (ω.2 0)) ⁻¹' {1}) ∩
                  ((fun ω ↦ releaseIndicator (ω.2 1)) ⁻¹' {0})]).real
                ((fun ω ↦ P 1 (ω.1 1)) ⁻¹' {1}) := by
  let P : ∀ _ : Fin 2, Fin 2 → Fin 2 := fun _ x ↦ x
  have hP : ∀ k : Fin 2, Measurable (P k) := fun _ ↦ measurable_id
  have hX10 : antiCorrelatedTwoAttrMeasure ((fun r ↦ P 1 (r 1)) ⁻¹' {0}) ≠ 0 := by
    dsimp [P]; rw [antiCorrelatedTwoAttrMeasure_coord]; norm_cast; norm_num
  have hX11 : antiCorrelatedTwoAttrMeasure ((fun r ↦ P 1 (r 1)) ⁻¹' {1}) ≠ 0 := by
    dsimp [P]; rw [antiCorrelatedTwoAttrMeasure_coord]; norm_cast; norm_num
  obtain ⟨hδ₁, hδ₂⟩ := condSens_antiCorrelatedTwoAttrMeasure
  have hlt : condSensZeroProb antiCorrelatedTwoAttrMeasure (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1)) <
      condSensOneProb antiCorrelatedTwoAttrMeasure (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1)) := by
    dsimp [P]; rw [hδ₁, hδ₂]; norm_num
  have hlt1 : condSensOneProb antiCorrelatedTwoAttrMeasure
      (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1)) < 1 := by
    dsimp [P]; rw [hδ₂]; norm_num
  refine ⟨antiCorrelatedTwoAttrMeasure, inferInstance, P, hP, hX10, hX11, hlt, hlt1.ne,
    fun ε hε0 hε1 ↦ ?_⟩
  have hfac : 1 < releaseLeakageFactor
      (condSensZeroProb antiCorrelatedTwoAttrMeasure (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1)))
      (condSensOneProb antiCorrelatedTwoAttrMeasure (fun r ↦ P 0 (r 0)) (fun r ↦ P 1 (r 1))) *
      Real.exp (ε 1) :=
    one_lt_releaseLeakageFactor_mul_exp_of_lt hlt hlt1 hε1.le
  refine ⟨hfac, ?_⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [colluding_posterior_ratio_released_suppressed_osdprrPiMeasure antiCorrelatedTwoAttrMeasure
    P hP h01 hε0 hε1.le hX10 hX11 hlt1.ne]
  have hprior_pos : 0 < antiCorrelatedTwoAttrMeasure.real ((fun r ↦ P 1 (r 1)) ⁻¹' {0}) /
      antiCorrelatedTwoAttrMeasure.real ((fun r ↦ P 1 (r 1)) ⁻¹' {1}) :=
    div_pos (ENNReal.toReal_pos hX10 (measure_ne_top _ _))
      (ENNReal.toReal_pos hX11 (measure_ne_top _ _))
  exact lt_mul_of_one_lt_left hprior_pos hfac

end ColludingApplications

end Papers.arxiv_2112_09771
