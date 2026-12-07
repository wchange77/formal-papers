module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadyot Bhatnagar, Huan Wang, Caiming Xiong,
   Yu Bai, "Improved Online Conformal Prediction via Strongly Adaptive Online Learning",
   arXiv:2302.07869 (v1), https://arxiv.org/abs/2302.07869. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07869.SelfCalibration
public import Papers.arxiv_2302_07869.SAOCPRegret

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Distribution-Aware Coverage Guarantees for SAOCP (`arXiv:2302.07869v1`, Appendix C)

Formalizes the interval quantile variation decomposition and the distribution-aware coverage
guarantees (Theorem C.3, `thm:cbce_coverage`) from Appendix C
(`Sections/distribution-aware.tex`), building on the online
conformal process and self-calibration machinery in `SelfCalibration.lean` and the unconditional
strongly adaptive regret bound in `SAOCPRegret.lean`:

1. **Interval quantile variation (`eqn:interval_variation`, `distribution-aware.tex:37-40`)**:
   - `intervalQuantileVariation`, `intervalCondQuantileAvg`,
     `integral_pinballLoss_sub_le_quad_of_ub`, and `excess_pinballLoss_sBar_le` (evaluating at the
     `ℱ τ`-measurable conditional quantile average `sBar_τ` to bound term `B ≤ (L * D / 2) * Var_I`,
     repairing the deterministic-`inf` step at `distribution-aware.tex:74,92`).
2. **Expected dynamic pinball loss & CDF Lipschitz bridge (`distribution-aware.tex:70-110`)**:
   - `expected_dynamic_pinballLoss_le` (`A + B` decomposition) and
     `abs_prob_le_sub_one_sub_alpha_le` (`|P(S_t ≤ ŝ_t) - (1 - α)| ≤ L * E[|(ŝ_t - s*_t) / D|]`).
3. **Theorem C.3 (`thm:cbce_coverage`, `distribution-aware.tex:43-54`)**:
   - `thm_cbce_coverage_of_regret` and `thm_cbce_coverage` for general `OnlineConformalProcess`.
   - `thm_cbce_coverage_saocpNorm`: unconditional end-to-end Theorem C.3 for `saocpNormPred`,
     wiring `SAOCPRegret.intervalRegret_saocpNorm_le` (`C_reg = 15`) internally with zero
     regret callbacks.
   - `prob_mem_nestedPredictionSets_eq` and `thm_cbce_coverage_saocpNorm_sets`: direct set-coverage
     form bounding `(1 / k) * ∑_{t ∈ I} |P[Y_t ∈ C_t(X_t, ŝ_t)] - (1 - α)|` on any right-closed
     `NestedPredictionSets` (`distribution-aware.tex:52`).

All declarations live strictly in `namespace Papers.arxiv_2302_07869`.
-/

namespace Papers.arxiv_2302_07869

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### Interval Quantile Variation and Coverage Theorem (`thm:cbce_coverage`) -/

section CoverageTheorem

/-- **Interval quantile variation `Var_I` (`eqn:interval_variation`,
`distribution-aware.tex:38-40`)**:
`∑_{t = τ}^{τ + k - 1} E[(s*_t / D - (1 / (k * D)) * ∑_{i = τ}^{τ + k - 1} E[s*_i | ℱ_τ]) ^ 2]`. -/
noncomputable def intervalQuantileVariation {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → ℝ) (α D : ℝ) (τ k : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc τ (τ + k - 1),
    ∫ ω, (condQuantile P ℱ S α t ω / D -
      (1 / ((k : ℝ) * D)) *
        ∑ i ∈ Finset.Icc τ (τ + k - 1), (P[condQuantile P ℱ S α i | ℱ τ]) ω) ^ 2 ∂P

/-- Unfolding lemma for `intervalQuantileVariation`. -/
theorem intervalQuantileVariation_def {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → ℝ) (α D : ℝ) (τ k : ℕ) :
    intervalQuantileVariation P ℱ S α D τ k =
      ∑ t ∈ Finset.Icc τ (τ + k - 1),
        ∫ ω, (condQuantile P ℱ S α t ω / D -
          (1 / ((k : ℝ) * D)) *
            ∑ i ∈ Finset.Icc τ (τ + k - 1), (P[condQuantile P ℱ S α i | ℱ τ]) ω) ^ 2 ∂P := by rfl

/-- Nonnegativity of `intervalQuantileVariation`. -/
theorem intervalQuantileVariation_nonneg {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → ℝ) (α D : ℝ) (τ k : ℕ) :
    0 ≤ intervalQuantileVariation P ℱ S α D τ k := by
  rw [intervalQuantileVariation_def]
  exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- `(ℱ τ)`-measurable average conditional quantile comparator
`sBar_τ(ω) = (1 / k) * ∑_{i ∈ I} E[s*_i | ℱ_τ](ω)` used to repair the deterministic-`inf` step at
`distribution-aware.tex:74,92`. -/
noncomputable def intervalCondQuantileAvg {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → ℝ) (α : ℝ) (τ k : ℕ) (ω : Ω) : ℝ :=
  (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc τ (τ + k - 1), (P[condQuantile P ℱ S α i | ℱ τ]) ω

/-- Unfolding lemma for `intervalCondQuantileAvg`. -/
theorem intervalCondQuantileAvg_def {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → ℝ) (α : ℝ) (τ k : ℕ) (ω : Ω) :
    intervalCondQuantileAvg P ℱ S α τ k ω =
      (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc τ (τ + k - 1), (P[condQuantile P ℱ S α i | ℱ τ]) ω := by rfl

/-- One-measure quadratic upper bound on excess pinball loss (`distribution-aware.tex:78-91`):
under density upper bound `g ≤ L / D` on `[0, D]`, for every `s : ℝ`,
`∫ z, (pinballLoss α z s - pinballLoss α z (ν.quantile (1 - α))) ∂ν ≤
  L * (ν.quantile (1 - α) - s) ^ 2 / (2 * D)`. -/
theorem integral_pinballLoss_sub_le_quad_of_ub {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {g : ℝ → ℝ} {α D L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hL : 0 < L)
    (hν : ν = volume.withDensity (fun y ↦ ENNReal.ofReal (g y)))
    (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_supp : ∀ y, y ∉ Set.Icc 0 D → g y = 0)
    (hg_ub : ∀ y ∈ Set.Icc 0 D, g y ≤ L / D) (s : ℝ) :
    ∫ z, (pinballLoss α z s - pinballLoss α z (ν.quantile (1 - α))) ∂ν ≤
      L * (ν.quantile (1 - α) - s) ^ 2 / (2 * D) := by
  set sStar := ν.quantile (1 - α)
  have hcdf_eq : ν.real {z : ℝ | z ≤ sStar} = 1 - α := by
    have h := (condCDF_lipschitz_of_ub hν hg_nn hg_supp hg_ub hα0 hα1).2
    rwa [cdf_eq_real] at h
  have hsupp_ae : ∀ᵐ z ∂ν, z ∈ Set.Icc 0 D := ae_mem_Icc_of_density_supp hν hg_supp
  have hid_int : Integrable (id : ℝ → ℝ) ν := integrable_id_of_ae_mem_Icc hsupp_ae
  have hknight : ∫ z, (pinballLoss α z s - pinballLoss α z sStar) ∂ν =
      ∫ z, (Set.Ioc sStar s).indicator (fun y ↦ s - y) z ∂ν +
        ∫ z, (Set.Ioc s sStar).indicator (fun y ↦ y - s) z ∂ν := by
    simp_rw [pinballLoss_def]
    have hk := Statistics.integral_quantileLoss_sub_sub_quantileLoss_sub hid_int (1 - α) sStar s
    simpa only [id_eq, hcdf_eq, sub_self, mul_zero, zero_add] using hk
  have hg_all : ∀ y, g y ≤ L / D := fun y ↦ by
    by_cases hy : y ∈ Set.Icc 0 D
    · exact hg_ub y hy
    · rw [hg_supp y hy]; positivity
  have hg_int : Integrable g volume := integrable_density_of_prob hν hg_meas hg_nn
  have hf_meas : Measurable (fun y ↦ ENNReal.ofReal (g y)) := hg_meas.ennreal_ofReal
  have hf_top : ∀ᵐ y ∂volume, ENNReal.ofReal (g y) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [hknight]
  rcases le_or_gt sStar s with hle | hgt
  · have hemp : Set.Ioc s sStar = ∅ := Set.Ioc_eq_empty (not_lt.mpr hle)
    rw [hemp, Set.indicator_empty, integral_zero, add_zero, hν,
      integral_withDensity_eq_integral_toReal_smul hf_meas hf_top]
    have hrew : (fun x ↦ (ENNReal.ofReal (g x)).toReal •
        (Set.Ioc sStar s).indicator (fun y ↦ s - y) x) =
        (Set.Ioc sStar s).indicator (fun y ↦ g y * (s - y)) := by
      ext x; rw [ENNReal.toReal_ofReal (hg_nn x), smul_eq_mul]
      by_cases hx : x ∈ Set.Ioc sStar s <;> simp [hx]
    rw [hrew, integral_indicator measurableSet_Ioc]
    have hint_lhs : IntegrableOn (fun y ↦ g y * (s - y)) (Set.Ioc sStar s) volume := by
      simpa only [neg_one_mul, neg_add_eq_sub] using
        integrableOn_mul_linear_Ioc hg_int (a := sStar) (b := s) (c := -1) (d := s)
    have hint_rhs : IntegrableOn (fun y ↦ (L / D) * (s - y)) (Set.Ioc sStar s) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    have hmono : ∫ y in Set.Ioc sStar s, g y * (s - y) ∂volume ≤
        ∫ y in Set.Ioc sStar s, (L / D) * (s - y) ∂volume :=
      setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun y hy ↦
        mul_le_mul_of_nonneg_right (hg_all y) (by linarith [hy.2])
    have hcalc : ∫ y in Set.Ioc sStar s, (L / D) * (s - y) ∂volume =
        L * (sStar - s) ^ 2 / (2 * D) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_comp_sub_left (fun u ↦ u) s, sub_self,
        intervalIntegral.integral_symm, integral_id]
      field_simp [hD.ne']; ring
    exact hmono.trans_eq hcalc
  · have hemp : Set.Ioc sStar s = ∅ := Set.Ioc_eq_empty (not_lt.mpr hgt.le)
    rw [hemp, Set.indicator_empty, integral_zero, zero_add, hν,
      integral_withDensity_eq_integral_toReal_smul hf_meas hf_top]
    have hrew : (fun x ↦ (ENNReal.ofReal (g x)).toReal •
        (Set.Ioc s sStar).indicator (fun y ↦ y - s) x) =
        (Set.Ioc s sStar).indicator (fun y ↦ g y * (y - s)) := by
      ext x; rw [ENNReal.toReal_ofReal (hg_nn x), smul_eq_mul]
      by_cases hx : x ∈ Set.Ioc s sStar <;> simp [hx]
    rw [hrew, integral_indicator measurableSet_Ioc]
    have hint_lhs : IntegrableOn (fun y ↦ g y * (y - s)) (Set.Ioc s sStar) volume := by
      simpa only [one_mul, ← sub_eq_add_neg] using
        integrableOn_mul_linear_Ioc hg_int (a := s) (b := sStar) (c := 1) (d := -s)
    have hint_rhs : IntegrableOn (fun y ↦ (L / D) * (y - s)) (Set.Ioc s sStar) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    have hmono : ∫ y in Set.Ioc s sStar, g y * (y - s) ∂volume ≤
        ∫ y in Set.Ioc s sStar, (L / D) * (y - s) ∂volume :=
      setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun y hy ↦
        mul_le_mul_of_nonneg_right (hg_all y) (by linarith [hy.1])
    have hcalc : ∫ y in Set.Ioc s sStar, (L / D) * (y - s) ∂volume =
        L * (sStar - s) ^ 2 / (2 * D) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hgt.le,
        intervalIntegral.integral_comp_sub_right (fun u ↦ u) s, sub_self, integral_id]
      field_simp [hD.ne']; ring
    exact hmono.trans_eq hcalc

/-- Almost-sure range bound `intervalCondQuantileAvg P ℱ S α τ k ω ∈ [0, D]` when `k ≥ 1`. -/
theorem ae_intervalCondQuantileAvg_mem_Icc {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) {S : ℕ → Ω → ℝ} {α D : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {τ k : ℕ} (hk : 1 ≤ k) (hS : ∀ i ∈ Finset.Icc τ (τ + k - 1), Measurable (S i))
    (hIcc : ∀ i ∈ Finset.Icc τ (τ + k - 1), ∀ᵐ ω ∂P, S i ω ∈ Set.Icc 0 D) :
    ∀ᵐ ω ∂P, intervalCondQuantileAvg P ℱ S α τ k ω ∈ Set.Icc 0 D := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hcard : ((Finset.Icc τ (τ + k - 1)).card : ℝ) = k := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : τ + k - 1 + 1 - τ = k)
  have hall : ∀ i ∈ Finset.Icc τ (τ + k - 1),
      ∀ᵐ ω ∂P, (P[condQuantile P ℱ S α i | ℱ τ]) ω ∈ Set.Icc 0 D := by
    intro i hi
    have hq_ae := ae_condQuantile_mem_Icc P ℱ hα0 hα1 (hS i hi) (hIcc i hi)
    have hq_int := integrable_condQuantile P ℱ hα0 hα1 (hS i hi) (hIcc i hi)
    have hlow : (0 : Ω → ℝ) ≤ᵐ[P] P[condQuantile P ℱ S α i | ℱ τ] :=
      condExp_nonneg (hq_ae.mono fun _ h ↦ h.1)
    have hhigh : P[condQuantile P ℱ S α i | ℱ τ] ≤ᵐ[P] P[fun _ ↦ D | ℱ τ] :=
      condExp_mono hq_int (integrable_const D) (hq_ae.mono fun _ h ↦ h.2)
    have hconst : P[fun _ : Ω ↦ D | ℱ τ] = fun _ ↦ D := condExp_const (ℱ.le τ) D
    filter_upwards [hlow, hhigh] with ω h1 h2
    rw [hconst] at h2; exact ⟨h1, h2⟩
  have hae_fin : ∀ᵐ ω ∂P, ∀ i ∈ Finset.Icc τ (τ + k - 1),
      (P[condQuantile P ℱ S α i | ℱ τ]) ω ∈ Set.Icc 0 D :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hall
  filter_upwards [hae_fin] with ω hω
  rw [intervalCondQuantileAvg_def]
  constructor
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦ (hω i hi).1)
  · calc (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc τ (τ + k - 1), (P[condQuantile P ℱ S α i | ℱ τ]) ω
        ≤ (1 / (k : ℝ)) * ∑ _i ∈ Finset.Icc τ (τ + k - 1), D :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ (hω i hi).2) (by positivity)
      _ = D := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hk_pos.ne']

/-- `(ℱ τ)`-measurability of `intervalCondQuantileAvg P ℱ S α τ k`. -/
theorem measurable_intervalCondQuantileAvg {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) (S : ℕ → Ω → ℝ) (α : ℝ) (τ k : ℕ) :
    Measurable[ℱ τ] (intervalCondQuantileAvg P ℱ S α τ k) := by
  have heq : intervalCondQuantileAvg P ℱ S α τ k =
      fun ω ↦ (1 / (k : ℝ)) *
        ∑ i ∈ Finset.Icc τ (τ + k - 1), (P[condQuantile P ℱ S α i | ℱ τ]) ω :=
    funext (intervalCondQuantileAvg_def P ℱ S α τ k)
  rw [heq]
  exact measurable_const.mul
    (Finset.measurable_sum _ fun _ _ ↦ stronglyMeasurable_condExp.measurable)

/-- **Term `B` excess pinball loss bound (`distribution-aware.tex:73-92`)**:
Evaluating at the `(ℱ τ)`-measurable conditional quantile average `sBar_τ` yields
`∑_{t ∈ I} E[ℓ(S_t, sBar_τ) - ℓ(S_t, s*_t)] ≤ (L * D / 2) * intervalQuantileVariation`. -/
theorem excess_pinballLoss_sBar_le {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m₀) {S : ℕ → Ω → ℝ}
    {α D L : ℝ} {τ k T : ℕ} (hα0 : 0 < α) (hα1 : α < 1) (hτ : 1 ≤ τ) (hk : 1 ≤ k)
    (hT : τ + k - 1 ≤ T) (hS : ∀ t, Measurable (S t))
    (hIcc : ∀ t, ∀ᵐ ω ∂P, S t ω ∈ Set.Icc 0 D)
    (hub : HasCondDensityUB P ℱ S D L T) :
    ∑ t ∈ Finset.Icc τ (τ + k - 1),
        ∫ ω, (pinballLoss α (S t ω) (intervalCondQuantileAvg P ℱ S α τ k ω) -
          pinballLoss α (S t ω) (condQuantile P ℱ S α t ω)) ∂P ≤
      (L * D / 2) * intervalQuantileVariation P ℱ S α D τ k := by
  obtain ⟨hD, hL, hf_all⟩ := (HasCondDensityUB_def P ℱ S D L T).mp hub
  set sBar := intervalCondQuantileAvg P ℱ S α τ k
  have hsBar_meas_τ : Measurable[ℱ τ] sBar := measurable_intervalCondQuantileAvg P ℱ S α τ k
  have hsBar_m0 : Measurable sBar := hsBar_meas_τ.mono (ℱ.le τ) le_rfl
  have hsBar_ae : ∀ᵐ ω ∂P, sBar ω ∈ Set.Icc 0 D :=
    ae_intervalCondQuantileAvg_mem_Icc P ℱ hα0 hα1 hk (fun i _ ↦ hS i) (fun i _ ↦ hIcc i)
  rw [intervalQuantileVariation_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have htT : t ∈ Finset.Icc 1 T := by
    rw [Finset.mem_Icc] at ht ⊢; exact ⟨by omega, by omega⟩
  obtain ⟨f, hf_meas, hf_ae⟩ := hf_all t htT
  have hsBar_ft : Measurable[ℱ t] sBar :=
    hsBar_meas_τ.mono (ℱ.mono (Finset.mem_Icc.mp ht).1) le_rfl
  set sStar := condQuantile P ℱ S α t
  have hsStar_ft : Measurable[ℱ t] sStar := measurable_condQuantile P ℱ hα0 hα1 (hS t)
  have hsStar_m0 : Measurable sStar := hsStar_ft.mono (ℱ.le t) le_rfl
  have hsStar_ae := ae_condQuantile_mem_Icc P ℱ hα0 hα1 (hS t) (hIcc t)
  let Φ : Ω × Ω → ℝ := fun p ↦
    pinballLoss α (S t p.2) (sBar p.1) - pinballLoss α (S t p.2) (sStar p.1)
  have hΦ_meas : @Measurable (Ω × Ω) ℝ ((ℱ t).prod m₀) inferInstance Φ := by
    have hS2 : @Measurable (Ω × Ω) ℝ ((ℱ t).prod m₀) inferInstance (fun p ↦ S t p.2) :=
      (hS t).comp measurable_snd
    have hsb1 : @Measurable (Ω × Ω) ℝ ((ℱ t).prod m₀) inferInstance (fun p ↦ sBar p.1) :=
      hsBar_ft.comp measurable_fst
    have hss1 : @Measurable (Ω × Ω) ℝ ((ℱ t).prod m₀) inferInstance (fun p ↦ sStar p.1) :=
      hsStar_ft.comp measurable_fst
    simp only [Φ, pinballLoss_def]
    exact ((Statistics.measurable_quantileLoss (1 - α)).comp (hS2.sub hsb1)).sub
      ((Statistics.measurable_quantileLoss (1 - α)).comp (hS2.sub hss1))
  have hΦ_diag_int : Integrable (fun ω ↦ Φ (ω, ω)) P := by
    have hm : Measurable (fun ω ↦ Φ (ω, ω)) := by
      simp only [Φ, pinballLoss_def]
      exact ((Statistics.measurable_quantileLoss (1 - α)).comp ((hS t).sub hsBar_m0)).sub
        ((Statistics.measurable_quantileLoss (1 - α)).comp ((hS t).sub hsStar_m0))
    refine Integrable.of_bound hm.aestronglyMeasurable D ?_
    filter_upwards [hsBar_ae, hsStar_ae] with ω hsb hss
    rw [Real.norm_eq_abs]
    refine (abs_pinballLoss_sub_le_of_arg hα0.le hα1.le _ _ _).trans ?_
    rw [abs_le]; exact ⟨by linarith [hsb.1, hss.2], by linarith [hsb.2, hss.1]⟩
  obtain ⟨_, hΦ_ker_int, hΦ_eq_P⟩ := integral_diag_condExpKernel P (ℱ.le t) hΦ_meas hΦ_diag_int
  have hquad_int : Integrable (fun ω ↦ (sStar ω / D - sBar ω / D) ^ 2) P := by
    have hm : Measurable (fun ω ↦ (sStar ω / D - sBar ω / D) ^ 2) :=
      ((hsStar_m0.div_const D).sub (hsBar_m0.div_const D)).pow_const 2
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [hsBar_ae, hsStar_ae] with ω hsb hss
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |sStar ω / D - sBar ω / D| ≤ 1 := by
      rw [show sStar ω / D - sBar ω / D = (sStar ω - sBar ω) / D by ring,
        abs_div, abs_of_pos hD, div_le_one hD, abs_le]
      exact ⟨by linarith [hss.1, hsb.2], by linarith [hss.2, hsb.1]⟩
    nlinarith [sq_abs (sStar ω / D - sBar ω / D), abs_nonneg (sStar ω / D - sBar ω / D)]
  have hae_pw : ∀ᵐ ω ∂P,
      ∫ ω', Φ (ω, ω') ∂condExpKernel P (ℱ t) ω ≤
        (L * D / 2) * (sStar ω / D - sBar ω / D) ^ 2 := by
    filter_upwards [hf_ae] with ω ⟨hν_eq, hf_nn, hf_supp, hf_ub⟩
    have : IsProbabilityMeasure (condExpKernel P (ℱ t) ω) :=
      IsMarkovKernel.isProbabilityMeasure ω
    set ν := (condExpKernel P (ℱ t) ω).map (S t)
    have : IsProbabilityMeasure ν := isProbabilityMeasure_map_of_prob (hS t)
    have hfw_meas : Measurable (f ω) := hf_meas.comp (measurable_const.prodMk measurable_id)
    have hsStar_eq : ν.quantile (1 - α) = sStar ω := (condQuantile_def P ℱ S α t ω).symm
    have hmap_int : ∫ ω', Φ (ω, ω') ∂condExpKernel P (ℱ t) ω =
        ∫ z, (pinballLoss α z (sBar ω) - pinballLoss α z (ν.quantile (1 - α))) ∂ν := by
      have hcont : Continuous (fun z ↦ pinballLoss α z (sBar ω) -
          pinballLoss α z (ν.quantile (1 - α))) := by
        simp_rw [pinballLoss_def]
        exact ((Statistics.continuous_quantileLoss (1 - α)).comp
          (continuous_id.sub continuous_const)).sub
          ((Statistics.continuous_quantileLoss (1 - α)).comp
          (continuous_id.sub continuous_const))
      refine (integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)).trans
        (integral_map (μ := condExpKernel P (ℱ t) ω) (hS t).aemeasurable
          hcont.aestronglyMeasurable).symm
      dsimp only [Φ]
      rw [hsStar_eq]
    rw [hmap_int]
    have hq_ub := integral_pinballLoss_sub_le_quad_of_ub hα0 hα1 hD hL hν_eq hfw_meas hf_nn
      hf_supp hf_ub (sBar ω)
    have halg : L * (ν.quantile (1 - α) - sBar ω) ^ 2 / (2 * D) =
        (L * D / 2) * (sStar ω / D - sBar ω / D) ^ 2 := by
      rw [hsStar_eq]; field_simp [hD.ne']
    exact hq_ub.trans_eq halg
  have hbar_div : ∀ ω, sBar ω / D =
      (1 / ((k : ℝ) * D)) *
        ∑ i ∈ Finset.Icc τ (τ + k - 1), (P[condQuantile P ℱ S α i | ℱ τ]) ω := fun ω ↦ by
    simp only [sBar, intervalCondQuantileAvg_def]; ring
  rw [hΦ_eq_P]
  calc ∫ ω, (∫ ω', Φ (ω, ω') ∂condExpKernel P (ℱ t) ω) ∂P
      ≤ ∫ ω, (L * D / 2) * (sStar ω / D - sBar ω / D) ^ 2 ∂P :=
        integral_mono_ae hΦ_ker_int (hquad_int.const_mul _) hae_pw
    _ = (L * D / 2) * ∫ ω, (sStar ω / D -
          (1 / ((k : ℝ) * D)) *
            ∑ i ∈ Finset.Icc τ (τ + k - 1), (P[condQuantile P ℱ S α i | ℱ τ]) ω) ^ 2 ∂P := by
        rw [integral_const_mul]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [hbar_div ω]

/-- **`A + B` expected dynamic pinball loss decomposition (`distribution-aware.tex:70-95`)**:
Combining any `P`-a.e. interval regret bound `R_I` on `I = [τ..τ + k - 1]` with
`excess_pinballLoss_sBar_le` yields
`∑_{t ∈ I} E[ℓ(S_t, ŝ_t) - ℓ(S_t, s*_t)] ≤ R_I + (L * D / 2) * Var_I`. -/
theorem expected_dynamic_pinballLoss_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {D : ℝ}
    (proc : OnlineConformalProcess P D) {α L M R_I : ℝ} {τ k T : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 1 ≤ τ) (hk : 1 ≤ k) (hT : τ + k - 1 ≤ T)
    (hub : HasCondDensityUB P proc.ℱ proc.S D L T)
    (hsHat_mem : ∀ t ∈ Finset.Icc τ (τ + k - 1),
      ∀ᵐ ω ∂P, proc.sHat t ω ∈ Set.Icc (-M * D) ((1 + M) * D))
    (hReg : ∀ᵐ ω ∂P, ∀ sStar : ℝ,
      intervalRegret α (proc.S · ω) (proc.sHat · ω) τ k sStar ≤ R_I) :
    ∑ t ∈ Finset.Icc τ (τ + k - 1),
        ∫ ω, (pinballLoss α (proc.S t ω) (proc.sHat t ω) -
          pinballLoss α (proc.S t ω) (condQuantile P proc.ℱ proc.S α t ω)) ∂P ≤
      R_I + (L * D / 2) * intervalQuantileVariation P proc.ℱ proc.S α D τ k := by
  set sBar := intervalCondQuantileAvg P proc.ℱ proc.S α τ k
  have hsBar_m0 : Measurable sBar :=
    (measurable_intervalCondQuantileAvg P proc.ℱ proc.S α τ k).mono (proc.ℱ.le τ) le_rfl
  have hsBar_ae : ∀ᵐ ω ∂P, sBar ω ∈ Set.Icc 0 D :=
    ae_intervalCondQuantileAvg_mem_Icc P proc.ℱ hα0 hα1 hk
      (fun i _ ↦ proc.measurable_S i) (fun i _ ↦ proc.ae_mem_Icc i)
  have hint_A : ∀ t ∈ Finset.Icc τ (τ + k - 1),
      Integrable (fun ω ↦ pinballLoss α (proc.S t ω) (proc.sHat t ω) -
        pinballLoss α (proc.S t ω) (sBar ω)) P := by
    intro t ht
    have hsHat_m0 : Measurable (proc.sHat t) := proc.measurable_sHat t
    have hm : Measurable (fun ω ↦ pinballLoss α (proc.S t ω) (proc.sHat t ω) -
        pinballLoss α (proc.S t ω) (sBar ω)) := by
      simp_rw [pinballLoss_def]
      exact ((Statistics.measurable_quantileLoss (1 - α)).comp
        ((proc.measurable_S t).sub hsHat_m0)).sub
        ((Statistics.measurable_quantileLoss (1 - α)).comp ((proc.measurable_S t).sub hsBar_m0))
    refine Integrable.of_bound hm.aestronglyMeasurable ((1 + M) * D) ?_
    filter_upwards [hsHat_mem t ht, hsBar_ae] with ω hsh hsb
    rw [Real.norm_eq_abs]
    refine (abs_pinballLoss_sub_le_of_arg hα0.le hα1.le _ _ _).trans ?_
    rw [abs_le]; exact ⟨by linarith [hsh.1, hsb.2], by linarith [hsh.2, hsb.1]⟩
  have hint_B : ∀ t ∈ Finset.Icc τ (τ + k - 1),
      Integrable (fun ω ↦ pinballLoss α (proc.S t ω) (sBar ω) -
        pinballLoss α (proc.S t ω) (condQuantile P proc.ℱ proc.S α t ω)) P := by
    intro t _
    have hsStar_m0 : Measurable (condQuantile P proc.ℱ proc.S α t) :=
      (measurable_condQuantile P proc.ℱ hα0 hα1 (proc.measurable_S t)).mono (proc.ℱ.le t) le_rfl
    have hm : Measurable (fun ω ↦ pinballLoss α (proc.S t ω) (sBar ω) -
        pinballLoss α (proc.S t ω) (condQuantile P proc.ℱ proc.S α t ω)) := by
      simp_rw [pinballLoss_def]
      exact ((Statistics.measurable_quantileLoss (1 - α)).comp
        ((proc.measurable_S t).sub hsBar_m0)).sub
        ((Statistics.measurable_quantileLoss (1 - α)).comp ((proc.measurable_S t).sub hsStar_m0))
    refine Integrable.of_bound hm.aestronglyMeasurable D ?_
    filter_upwards [hsBar_ae, ae_condQuantile_mem_Icc P proc.ℱ hα0 hα1 (proc.measurable_S t)
      (proc.ae_mem_Icc t)] with ω hsb hss
    rw [Real.norm_eq_abs]
    refine (abs_pinballLoss_sub_le_of_arg hα0.le hα1.le _ _ _).trans ?_
    rw [abs_le]; exact ⟨by linarith [hsb.1, hss.2], by linarith [hsb.2, hss.1]⟩
  have hsplit : ∑ t ∈ Finset.Icc τ (τ + k - 1),
        ∫ ω, (pinballLoss α (proc.S t ω) (proc.sHat t ω) -
          pinballLoss α (proc.S t ω) (condQuantile P proc.ℱ proc.S α t ω)) ∂P =
      (∫ ω, intervalRegret α (proc.S · ω) (proc.sHat · ω) τ k (sBar ω) ∂P) +
        ∑ t ∈ Finset.Icc τ (τ + k - 1),
          ∫ ω, (pinballLoss α (proc.S t ω) (sBar ω) -
            pinballLoss α (proc.S t ω) (condQuantile P proc.ℱ proc.S α t ω)) ∂P := by
    have hsum_A : ∫ ω, intervalRegret α (proc.S · ω) (proc.sHat · ω) τ k (sBar ω) ∂P =
        ∑ t ∈ Finset.Icc τ (τ + k - 1),
          ∫ ω, (pinballLoss α (proc.S t ω) (proc.sHat t ω) -
            pinballLoss α (proc.S t ω) (sBar ω)) ∂P := by
      simp_rw [intervalRegret_def]
      exact integral_finsetSum _ fun t ht ↦ hint_A t ht
    rw [hsum_A, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [← integral_add (hint_A t ht) (hint_B t ht)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  have hterm_A : ∫ ω, intervalRegret α (proc.S · ω) (proc.sHat · ω) τ k (sBar ω) ∂P ≤ R_I := by
    have hint_reg : Integrable
        (fun ω ↦ intervalRegret α (proc.S · ω) (proc.sHat · ω) τ k (sBar ω)) P := by
      simp_rw [intervalRegret_def]
      exact integrable_finsetSum _ fun t ht ↦ hint_A t ht
    calc ∫ ω, intervalRegret α (proc.S · ω) (proc.sHat · ω) τ k (sBar ω) ∂P
        ≤ ∫ _ω, R_I ∂P := integral_mono_ae hint_reg (integrable_const R_I)
            (hReg.mono fun ω hω ↦ hω (sBar ω))
      _ = R_I := by simp
  have hterm_B := excess_pinballLoss_sBar_le P proc.ℱ hα0 hα1 hτ hk hT
    proc.measurable_S proc.ae_mem_Icc hub
  rw [hsplit]
  exact add_le_add hterm_A hterm_B

/-- **Pointwise miscoverage-to-quantile-distance bridge (`distribution-aware.tex:105-109`)**:
Under `HasCondDensityUB` and conditional independence `proc.condIndep t`,
`|P.real {ω | S_t(ω) ≤ ŝ_t(ω)} - (1 - α)| ≤ L * ∫ ω, |(ŝ_t(ω) - s*_t(ω)) / D| ∂P`. -/
theorem abs_prob_le_sub_one_sub_alpha_le {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {D : ℝ}
    (proc : OnlineConformalProcess P D) {α L M : ℝ} {t T : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : t ∈ Finset.Icc 1 T)
    (hub : HasCondDensityUB P proc.ℱ proc.S D L T)
    (hsHat_mem : ∀ᵐ ω ∂P, proc.sHat t ω ∈ Set.Icc (-M * D) ((1 + M) * D)) :
    |P.real {ω | proc.S t ω ≤ proc.sHat t ω} - (1 - α)| ≤
      L * ∫ ω, |(proc.sHat t ω - condQuantile P proc.ℱ proc.S α t ω) / D| ∂P := by
  obtain ⟨hD, hL, hf_all⟩ := (HasCondDensityUB_def P proc.ℱ proc.S D L T).mp hub
  obtain ⟨_, _, hf_ae⟩ := hf_all t ht
  set sStar := condQuantile P proc.ℱ proc.S α t
  have hsStar_ft : Measurable[proc.ℱ t] sStar :=
    measurable_condQuantile P proc.ℱ hα0 hα1 (proc.measurable_S t)
  have hsStar_m0 : Measurable sStar := hsStar_ft.mono (proc.ℱ.le t) le_rfl
  have hsHat_m0 : Measurable (proc.sHat t) := proc.measurable_sHat t
  let Ψ : Ω × Ω → ℝ := fun p ↦
    if proc.S t p.2 ≤ proc.sHat t p.2 then 1 - (1 - α) else -(1 - α)
  have hΨ_meas : @Measurable (Ω × Ω) ℝ ((proc.ℱ t).prod m₀) inferInstance Ψ := by
    have hset : @MeasurableSet (Ω × Ω) ((proc.ℱ t).prod m₀)
        {p : Ω × Ω | proc.S t p.2 ≤ proc.sHat t p.2} :=
      measurableSet_le ((proc.measurable_S t).comp measurable_snd)
        (hsHat_m0.comp measurable_snd)
    exact Measurable.ite hset measurable_const measurable_const
  have hΨ_diag_int : Integrable (fun ω ↦ Ψ (ω, ω)) P := by
    have hset : MeasurableSet {ω : Ω | proc.S t ω ≤ proc.sHat t ω} :=
      measurableSet_le (proc.measurable_S t) hsHat_m0
    refine Integrable.of_bound
      (Measurable.ite hset measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    simp only [Ψ, Real.norm_eq_abs]
    split_ifs <;> (rw [abs_le]; constructor <;> linarith)
  obtain ⟨_, hΨ_ker_int, hΨ_eq_P⟩ := integral_diag_condExpKernel P (proc.ℱ.le t) hΨ_meas hΨ_diag_int
  have hdiag_val : ∫ ω, Ψ (ω, ω) ∂P = P.real {ω | proc.S t ω ≤ proc.sHat t ω} - (1 - α) := by
    have hset : MeasurableSet {ω : Ω | proc.S t ω ≤ proc.sHat t ω} :=
      measurableSet_le (proc.measurable_S t) hsHat_m0
    have hrew : (fun ω ↦ Ψ (ω, ω)) =
        fun ω ↦ {ω' : Ω | proc.S t ω' ≤ proc.sHat t ω'}.indicator (fun _ ↦ (1 : ℝ)) ω -
          (1 - α) := by
      ext ω; simp only [Ψ]
      by_cases h : proc.S t ω ≤ proc.sHat t ω <;> simp [h]
    rw [hrew, integral_sub ((integrable_const (1 : ℝ)).indicator hset) (integrable_const _),
      integral_indicator_const (1 : ℝ) hset, integral_const, probReal_univ, smul_eq_mul,
      smul_eq_mul, mul_one, one_mul]
  let Φdist : Ω × Ω → ℝ := fun p ↦ |(proc.sHat t p.2 - sStar p.1) / D|
  have hΦd_meas : @Measurable (Ω × Ω) ℝ ((proc.ℱ t).prod m₀) inferInstance Φdist :=
    continuous_abs.measurable.comp
      (((hsHat_m0.comp measurable_snd).sub (hsStar_ft.comp measurable_fst)).div_const D)
  have hsStar_ae := ae_condQuantile_mem_Icc P proc.ℱ hα0 hα1 (proc.measurable_S t)
    (proc.ae_mem_Icc t)
  have hΦd_diag_int : Integrable (fun ω ↦ Φdist (ω, ω)) P := by
    have hm : Measurable (fun ω ↦ Φdist (ω, ω)) :=
      continuous_abs.measurable.comp ((hsHat_m0.sub hsStar_m0).div_const D)
    refine Integrable.of_bound hm.aestronglyMeasurable (1 + M) ?_
    filter_upwards [hsHat_mem, hsStar_ae] with ω hsh hss
    change ‖|(proc.sHat t ω - sStar ω) / D|‖ ≤ 1 + M
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), abs_div, abs_of_pos hD,
      div_le_iff₀ hD, abs_le]
    exact ⟨by linarith [hsh.1, hss.2], by linarith [hsh.2, hss.1]⟩
  obtain ⟨hΦd_ae_int, hΦd_ker_int, hΦd_eq_P⟩ :=
    integral_diag_condExpKernel P (proc.ℱ.le t) hΦd_meas hΦd_diag_int
  have hindep_ae :
      (condExpKernel P (proc.ℱ t)).map (fun ω' ↦ (proc.S t ω', proc.sHat t ω'))
        =ᵐ[P.trim (proc.ℱ.le t)]
        (condExpKernel P (proc.ℱ t)).map (proc.S t) ×ₖ
          (condExpKernel P (proc.ℱ t)).map (proc.sHat t) :=
    (condIndepFun_iff_map_prod_eq_prod_map_map (proc.measurable_S t) hsHat_m0).mp
      (proc.condIndep t)
  have hindep_P : ∀ᵐ ω ∂P,
      (condExpKernel P (proc.ℱ t) ω).map (fun ω' ↦ (proc.S t ω', proc.sHat t ω')) =
        ((condExpKernel P (proc.ℱ t) ω).map (proc.S t)).prod
          ((condExpKernel P (proc.ℱ t) ω).map (proc.sHat t)) := by
    filter_upwards [ae_of_ae_trim (proc.ℱ.le t) hindep_ae] with ω hω
    simpa [Kernel.map_apply _ ((proc.measurable_S t).prodMk hsHat_m0),
      Kernel.prod_apply, Kernel.map_apply _ (proc.measurable_S t),
      Kernel.map_apply _ hsHat_m0] using hω
  have hae_P_bound : ∀ᵐ ω ∂P,
      |∫ ω', Ψ (ω, ω') ∂condExpKernel P (proc.ℱ t) ω| ≤
        L * ∫ ω', Φdist (ω, ω') ∂condExpKernel P (proc.ℱ t) ω := by
    filter_upwards [hf_ae, hindep_P, hΦd_ae_int] with
      ω ⟨hν_eq, hf_nn, hf_supp, hf_ub⟩ hprod hΦd_ω_int
    set κ := condExpKernel P (proc.ℱ t) ω
    have : IsProbabilityMeasure κ := IsMarkovKernel.isProbabilityMeasure ω
    set νS := κ.map (proc.S t)
    set νH := κ.map (proc.sHat t)
    have : IsProbabilityMeasure νS := isProbabilityMeasure_map_of_prob (proc.measurable_S t)
    have : IsProbabilityMeasure νH := isProbabilityMeasure_map_of_prob hsHat_m0
    obtain ⟨hlip, hcdf_q⟩ := condCDF_lipschitz_of_ub hν_eq hf_nn hf_supp hf_ub hα0 hα1
    let g2 : ℝ × ℝ → ℝ := fun q ↦ if q.1 ≤ q.2 then 1 - (1 - α) else -(1 - α)
    have hg2_meas : Measurable g2 :=
      Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        measurable_const measurable_const
    have hg2_int : Integrable g2 (νS.prod νH) := by
      refine Integrable.of_bound hg2_meas.aestronglyMeasurable 1 (ae_of_all _ fun q ↦ ?_)
      simp only [g2, Real.norm_eq_abs]
      split_ifs <;> (rw [abs_le]; constructor <;> linarith)
    have hΨ_prod : ∫ ω', Ψ (ω, ω') ∂κ = ∫ x, (cdf νS x - cdf νS (sStar ω)) ∂νH := by
      have hm1 : ∫ ω', Ψ (ω, ω') ∂κ =
          ∫ q, g2 q ∂(κ.map (fun ω' ↦ (proc.S t ω', proc.sHat t ω'))) :=
        (integral_map (μ := κ) ((proc.measurable_S t).prodMk hsHat_m0).aemeasurable
          hg2_meas.aestronglyMeasurable).symm
      rw [hm1, hprod, integral_prod_symm _ hg2_int]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hrew_x : (fun z ↦ g2 (z, x)) =
          fun z ↦ (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) z - (1 - α) := by
        ext z; simp only [g2]; by_cases hz : z ≤ x <;> simp [hz]
      rw [hrew_x, integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
        (integrable_const _), integral_indicator_const (1 : ℝ) measurableSet_Iic, integral_const,
        probReal_univ, smul_eq_mul, smul_eq_mul, mul_one, one_mul, ← cdf_eq_real]
      have hsq : cdf νS (sStar ω) = 1 - α := by
        have hq_eq : νS.quantile (1 - α) = sStar ω := (condQuantile_def P proc.ℱ proc.S α t ω).symm
        rwa [← hq_eq]
      rw [hsq]
    rw [hΨ_prod]
    have hcdf_int : Integrable (fun x ↦ |cdf νS x - cdf νS (sStar ω)|) νH := by
      have hm : Measurable (fun x ↦ |cdf νS x - cdf νS (sStar ω)|) :=
        continuous_abs.measurable.comp (((monotone_cdf νS).measurable).sub measurable_const)
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), abs_le]
      exact ⟨by linarith [cdf_nonneg νS x, cdf_le_one νS (sStar ω)],
        by linarith [cdf_le_one νS x, cdf_nonneg νS (sStar ω)]⟩
    have hm_dist : Measurable (fun x ↦ |(x - sStar ω) / D|) :=
      continuous_abs.measurable.comp ((measurable_id.sub measurable_const).div_const D)
    have hx_int : Integrable (fun x ↦ L * |(x - sStar ω) / D|) νH :=
      ((integrable_map_measure hm_dist.aestronglyMeasurable hsHat_m0.aemeasurable).mpr
        hΦd_ω_int).const_mul L
    have hmap_dist : ∫ x, L * |(x - sStar ω) / D| ∂νH = L * ∫ ω', Φdist (ω, ω') ∂κ := by
      rw [integral_const_mul]
      exact congrArg (L * ·) (integral_map (μ := κ) hsHat_m0.aemeasurable
        hm_dist.aestronglyMeasurable)
    calc |∫ x, (cdf νS x - cdf νS (sStar ω)) ∂νH|
        ≤ ∫ x, |cdf νS x - cdf νS (sStar ω)| ∂νH := abs_integral_le_integral_abs
      _ ≤ ∫ x, L * |(x - sStar ω) / D| ∂νH := by
          refine integral_mono hcdf_int hx_int fun x ↦ ?_
          calc |cdf νS x - cdf νS (sStar ω)|
              ≤ (L / D) * |x - sStar ω| := hlip x (sStar ω)
            _ = L * |(x - sStar ω) / D| := by rw [abs_div, abs_of_pos hD]; ring
      _ = L * ∫ ω', Φdist (ω, ω') ∂κ := hmap_dist
  rw [← hdiag_val, hΨ_eq_P]
  calc |∫ ω, (∫ ω', Ψ (ω, ω') ∂condExpKernel P (proc.ℱ t) ω) ∂P|
      ≤ ∫ ω, |∫ ω', Ψ (ω, ω') ∂condExpKernel P (proc.ℱ t) ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, L * (∫ ω', Φdist (ω, ω') ∂condExpKernel P (proc.ℱ t) ω) ∂P :=
        integral_mono_ae hΨ_ker_int.abs (hΦd_ker_int.const_mul L) hae_P_bound
    _ = L * ∫ ω, Φdist (ω, ω) ∂P := by rw [integral_const_mul, hΦd_eq_P]

/-- **Master Theorem C.3 for arbitrary interval regret bound `R_I` (`thm:cbce_coverage`,
`distribution-aware.tex:43-54,96-110`)**:
Under Assumptions C.1 (`HasCondDensityUB`) and C.2 (`HasCondDensityLB`), any online conformal
process `proc` with outer margin `M ≥ 0` (`sHat_t ∈ [-M D, (1 + M) D]` a.s.) and `P`-a.e.
interval regret `≤ R_I` (`0 ≤ R_I`) on `I = [τ..τ + k - 1] ⊆ [1..T]` achieves both:
1. Quantile estimation error bound (`distribution-aware.tex:47-48,99-101`):
   `(1 / k) * ∑_{t ∈ I} E[|(ŝ_t - s*_t) / D|] ≤ C_q * (D / (b^(1/q) * Δ_I)) *
     ((R_I / (D * k))^(1/q) + (L * Var_I / (2 * k))^(1/q))`,
2. Interval miscoverage bound (`distribution-aware.tex:52,105-109`):
   `(1 / k) * ∑_{t ∈ I} |P(S_t ≤ ŝ_t) - (1 - α)| ≤ L * C_q * (D / (b^(1/q) * Δ_I)) *
     ((R_I / (D * k))^(1/q) + (L * Var_I / (2 * k))^(1/q))`,
where `C_q = ((1 + M)^(q - 1) * 2 * q * (q - 1))^(1 / q) / 2`. -/
theorem thm_cbce_coverage_of_regret {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : ℝ} (proc : OnlineConformalProcess P D)
    {α L b q M R_I : ℝ} {Δ : ℕ → ℝ} {τ k T : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hR_nn : 0 ≤ R_I)
    (hτ : 1 ≤ τ) (hk : 1 ≤ k) (hT : τ + k - 1 ≤ T)
    (hub : HasCondDensityUB P proc.ℱ proc.S D L T)
    (hlb : HasCondDensityLB P proc.ℱ proc.S α D b q Δ T)
    (hsHat_mem : ∀ t ∈ Finset.Icc τ (τ + k - 1),
      ∀ᵐ ω ∂P, proc.sHat t ω ∈ Set.Icc (-M * D) ((1 + M) * D))
    (hReg : ∀ᵐ ω ∂P, ∀ sStar : ℝ,
      intervalRegret α (proc.S · ω) (proc.sHat · ω) τ k sStar ≤ R_I) :
    let ΔI := intervalMinDelta Δ τ k
    let Cq := ((1 + M) ^ (q - 1) * (2 * q * (q - 1))) ^ (1 / q) / 2
    let VarI := intervalQuantileVariation P proc.ℱ proc.S α D τ k
    let bound := Cq * (D / (b ^ (1 / q) * ΔI)) *
      ((R_I / (D * (k : ℝ))) ^ (1 / q) + (L * VarI / (2 * (k : ℝ))) ^ (1 / q))
    (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + k - 1),
        ∫ ω, |(proc.sHat t ω - condQuantile P proc.ℱ proc.S α t ω) / D| ∂P ≤ bound ∧
      (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + k - 1),
        |P.real {ω | proc.S t ω ≤ proc.sHat t ω} - (1 - α)| ≤ L * bound := by
  dsimp only
  obtain ⟨hD, hL, _⟩ := (HasCondDensityUB_def P proc.ℱ proc.S D L T).mp hub
  obtain ⟨_, hb, hq, hΔ_all⟩ := (HasCondDensityLB_def P proc.ℱ proc.S α D b q Δ T).mp hlb
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  set I := Finset.Icc τ (τ + k - 1)
  have hcard : (I.card : ℝ) = k := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : τ + k - 1 + 1 - τ = k)
  set ΔI := intervalMinDelta Δ τ k
  have hΔI_pos : 0 < ΔI := intervalMinDelta_pos hτ hk hT fun t ht ↦ (hΔ_all t ht).1
  set VarI := intervalQuantileVariation P proc.ℱ proc.S α D τ k
  have hVarI_nn : 0 ≤ VarI := intervalQuantileVariation_nonneg P proc.ℱ proc.S α D τ k
  let a : ℕ → ℝ := fun t ↦ ∫ ω, |(proc.sHat t ω - condQuantile P proc.ℱ proc.S α t ω) / D| ∂P
  have ha_nn : ∀ t ∈ I, 0 ≤ a t := fun t _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hw_nn : ∀ _t ∈ I, (0 : ℝ) ≤ 1 / (k : ℝ) := fun _ _ ↦ by positivity
  have hw_sum : ∑ _t ∈ I, (1 / (k : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hk_pos.ne']
  have hpmean : (1 / (k : ℝ)) * ∑ t ∈ I, a t ≤
      ((1 / (k : ℝ)) * ∑ t ∈ I, a t ^ q) ^ (1 / q) := by
    simpa only [Finset.mul_sum] using
      Real.arith_mean_le_rpow_mean I (fun _ ↦ 1 / (k : ℝ)) a hw_nn hw_sum ha_nn (by linarith)
  have hdist := lem_regret_distance_margin proc hα0 hα1 hM hτ hk hT hlb hsHat_mem
  have hdyn := expected_dynamic_pinballLoss_le proc hα0 hα1 hτ hk hT hub hsHat_mem hReg
  have hA_nn : 0 ≤ (1 + M) ^ (q - 1) * (2 * q * (q - 1)) := by positivity
  have hcomb_q : (1 / (k : ℝ)) * ∑ t ∈ I, a t ^ q ≤
      ((1 + M) ^ (q - 1) * (2 * q * (q - 1)) / b) * (D / (2 * ΔI)) ^ q *
        (R_I / (D * (k : ℝ)) + L * VarI / (2 * (k : ℝ))) := by
    have h1 : ∑ t ∈ I, a t ^ q ≤
        (1 + M) ^ (q - 1) * (2 * q * (q - 1) / (b * D)) * (D / (2 * ΔI)) ^ q *
          (R_I + (L * D / 2) * VarI) :=
      hdist.trans (mul_le_mul_of_nonneg_left hdyn (by positivity))
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity)
    refine h2.trans_eq ?_
    field_simp [hb.ne', hD.ne', hk_pos.ne']
  have h1q_pos : 0 < 1 / q := by positivity
  have h1q_le1 : 1 / q ≤ 1 := div_le_one_of_le₀ (by linarith) hq_pos.le
  have hquant : (1 / (k : ℝ)) * ∑ t ∈ I, a t ≤
      (((1 + M) ^ (q - 1) * (2 * q * (q - 1))) ^ (1 / q) / 2) * (D / (b ^ (1 / q) * ΔI)) *
        ((R_I / (D * (k : ℝ))) ^ (1 / q) + (L * VarI / (2 * (k : ℝ))) ^ (1 / q)) := by
    have hrpow_mono : ((1 / (k : ℝ)) * ∑ t ∈ I, a t ^ q) ^ (1 / q) ≤
        (((1 + M) ^ (q - 1) * (2 * q * (q - 1)) / b) * (D / (2 * ΔI)) ^ q *
          (R_I / (D * (k : ℝ)) + L * VarI / (2 * (k : ℝ)))) ^ (1 / q) :=
      Real.rpow_le_rpow (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun t ht ↦ Real.rpow_nonneg (ha_nn t ht) _)) hcomb_q h1q_pos.le
    have hX_nn : 0 ≤ R_I / (D * (k : ℝ)) := by positivity
    have hY_nn : 0 ≤ L * VarI / (2 * (k : ℝ)) := by positivity
    have hfactor :
        (((1 + M) ^ (q - 1) * (2 * q * (q - 1)) / b) * (D / (2 * ΔI)) ^ q *
          (R_I / (D * (k : ℝ)) + L * VarI / (2 * (k : ℝ)))) ^ (1 / q) =
        (((1 + M) ^ (q - 1) * (2 * q * (q - 1))) ^ (1 / q) / 2) * (D / (b ^ (1 / q) * ΔI)) *
          (R_I / (D * (k : ℝ)) + L * VarI / (2 * (k : ℝ))) ^ (1 / q) := by
      rw [Real.mul_rpow (by positivity) (add_nonneg hX_nn hY_nn),
        Real.mul_rpow (div_nonneg hA_nn hb.le) (by positivity),
        Real.div_rpow hA_nn hb.le,
        ← Real.rpow_mul (by positivity : 0 ≤ D / (2 * ΔI)),
        mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      have hb_pos : 0 < b ^ (1 / q) := Real.rpow_pos_of_pos hb _
      field_simp [hb_pos.ne', hΔI_pos.ne']
    have hsubadd : (R_I / (D * (k : ℝ)) + L * VarI / (2 * (k : ℝ))) ^ (1 / q) ≤
        (R_I / (D * (k : ℝ))) ^ (1 / q) + (L * VarI / (2 * (k : ℝ))) ^ (1 / q) :=
      Real.rpow_add_le_add_rpow hX_nn hY_nn h1q_pos.le h1q_le1
    refine hpmean.trans (hrpow_mono.trans ?_)
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left hsubadd (by positivity)
  refine ⟨hquant, ?_⟩
  have hcov_sum : ∑ t ∈ I, |P.real {ω | proc.S t ω ≤ proc.sHat t ω} - (1 - α)| ≤
      L * ∑ t ∈ I, a t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htT : t ∈ Finset.Icc 1 T := by
      rw [Finset.mem_Icc] at ht ⊢; exact ⟨by omega, by omega⟩
    exact abs_prob_le_sub_one_sub_alpha_le proc hα0 hα1 htT hub (hsHat_mem t ht)
  calc (1 / (k : ℝ)) * ∑ t ∈ I, |P.real {ω | proc.S t ω ≤ proc.sHat t ω} - (1 - α)|
      ≤ (1 / (k : ℝ)) * (L * ∑ t ∈ I, a t) :=
        mul_le_mul_of_nonneg_left hcov_sum (by positivity)
    _ = L * ((1 / (k : ℝ)) * ∑ t ∈ I, a t) := by ring
    _ ≤ L * ((((1 + M) ^ (q - 1) * (2 * q * (q - 1))) ^ (1 / q) / 2) *
          (D / (b ^ (1 / q) * ΔI)) *
          ((R_I / (D * (k : ℝ))) ^ (1 / q) + (L * VarI / (2 * (k : ℝ))) ^ (1 / q))) :=
        mul_le_mul_of_nonneg_left hquant hL.le

/-- **Theorem C.3 for general `OnlineConformalProcess` (`thm:cbce_coverage`,
`distribution-aware.tex:43-54`)**:
For any online conformal process with `ŝ_t ∈ [-(D / √3), D + D / √3]` `P`-a.e. and `P`-a.e.
interval regret `≤ C_reg * D * √(k * (log T + 1))` (`C_reg ≥ 0`), both the quantile estimation
error (`distribution-aware.tex:47-48`) and interval miscoverage error
(`distribution-aware.tex:52`) satisfy explicit `O(·)`-free bounds with exponents
`((log T + 1) / k) ^ (1 / (2 * q))` and `(Var_I / k) ^ (1 / q)`. -/
theorem thm_cbce_coverage {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : ℝ} (proc : OnlineConformalProcess P D)
    {α L b q C_reg : ℝ} {Δ : ℕ → ℝ} {τ k T : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hC_nn : 0 ≤ C_reg)
    (hτ : 1 ≤ τ) (hk : 1 ≤ k) (hT : τ + k - 1 ≤ T)
    (hub : HasCondDensityUB P proc.ℱ proc.S D L T)
    (hlb : HasCondDensityLB P proc.ℱ proc.S α D b q Δ T)
    (hsHat_mem : ∀ t ∈ Finset.Icc τ (τ + k - 1),
      ∀ᵐ ω ∂P, proc.sHat t ω ∈ Set.Icc (-(D / Real.sqrt 3)) (D + D / Real.sqrt 3))
    (hReg : ∀ᵐ ω ∂P, ∀ sStar : ℝ,
      intervalRegret α (proc.S · ω) (proc.sHat · ω) τ k sStar ≤
        C_reg * D * Real.sqrt ((k : ℝ) * (Real.log (T : ℝ) + 1))) :
    let ΔI := intervalMinDelta Δ τ k
    let Cq := ((1 + 1 / Real.sqrt 3) ^ (q - 1) * (2 * q * (q - 1))) ^ (1 / q) / 2
    let VarI := intervalQuantileVariation P proc.ℱ proc.S α D τ k
    let qBound := Cq * C_reg ^ (1 / q) * (1 / b ^ (1 / q)) * (D / ΔI) *
        ((Real.log (T : ℝ) + 1) / (k : ℝ)) ^ (1 / (2 * q)) +
      Cq * (L ^ (1 / q) / b ^ (1 / q)) * (D / ΔI) * (VarI / (k : ℝ)) ^ (1 / q)
    (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + k - 1),
        ∫ ω, |(proc.sHat t ω - condQuantile P proc.ℱ proc.S α t ω) / D| ∂P ≤ qBound ∧
      (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + k - 1),
        |P.real {ω | proc.S t ω ≤ proc.sHat t ω} - (1 - α)| ≤
        Cq * C_reg ^ (1 / q) * (L / b ^ (1 / q)) * (D / ΔI) *
            ((Real.log (T : ℝ) + 1) / (k : ℝ)) ^ (1 / (2 * q)) +
          Cq * (L ^ (1 + 1 / q) / b ^ (1 / q)) * (D / ΔI) * (VarI / (k : ℝ)) ^ (1 / q) := by
  dsimp only
  obtain ⟨hD, hL, _⟩ := (HasCondDensityUB_def P proc.ℱ proc.S D L T).mp hub
  obtain ⟨_, hb, hq, hΔ_all⟩ := (HasCondDensityLB_def P proc.ℱ proc.S α D b q Δ T).mp hlb
  have hq1_pos : 0 < q - 1 := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hT_ge1 : 1 ≤ T := by omega
  have hlog_nn : 0 ≤ Real.log (T : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT_ge1
    linarith [Real.log_nonneg h1]
  set R_I := C_reg * D * Real.sqrt ((k : ℝ) * (Real.log (T : ℝ) + 1))
  have hR_nn : 0 ≤ R_I := by positivity
  have hsHat' : ∀ t ∈ Finset.Icc τ (τ + k - 1),
      ∀ᵐ ω ∂P, proc.sHat t ω ∈ Set.Icc (-(1 / Real.sqrt 3) * D) ((1 + 1 / Real.sqrt 3) * D) := by
    intro t ht
    filter_upwards [hsHat_mem t ht] with ω hω
    exact ⟨by linarith [hω.1, show -(1 / Real.sqrt 3) * D = -(D / Real.sqrt 3) by ring],
      by linarith [hω.2, show (1 + 1 / Real.sqrt 3) * D = D + D / Real.sqrt 3 by ring]⟩
  obtain ⟨hq_err, hcov_err⟩ := thm_cbce_coverage_of_regret proc hα0 hα1
    (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3) hR_nn hτ hk hT hub hlb hsHat' hReg
  set ΔI := intervalMinDelta Δ τ k
  have hΔI_pos : 0 < ΔI := intervalMinDelta_pos hτ hk hT fun t ht ↦ (hΔ_all t ht).1
  set Cq := ((1 + 1 / Real.sqrt 3) ^ (q - 1) * (2 * q * (q - 1))) ^ (1 / q) / 2
  have hCq_nn : 0 ≤ Cq := by positivity
  set VarI := intervalQuantileVariation P proc.ℱ proc.S α D τ k
  have hVarI_nn : 0 ≤ VarI := intervalQuantileVariation_nonneg P proc.ℱ proc.S α D τ k
  have hterm1_eq : (R_I / (D * (k : ℝ))) ^ (1 / q) =
      C_reg ^ (1 / q) * ((Real.log (T : ℝ) + 1) / (k : ℝ)) ^ (1 / (2 * q)) := by
    have hratio : R_I / (D * (k : ℝ)) =
        C_reg * Real.sqrt ((Real.log (T : ℝ) + 1) / (k : ℝ)) := by
      simp only [R_I]
      rw [Real.sqrt_div hlog_nn, Real.sqrt_mul hk_pos.le]
      have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      field_simp [hD.ne', hk_pos.ne', hsk_pos.ne']
      rw [Real.sq_sqrt hk_pos.le]
    rw [hratio, Real.mul_rpow hC_nn (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hlog_nn hk_pos.le)]
    congr 2; ring
  have hterm2_le : (L * VarI / (2 * (k : ℝ))) ^ (1 / q) ≤
      L ^ (1 / q) * (VarI / (k : ℝ)) ^ (1 / q) := by
    have hle : L * VarI / (2 * (k : ℝ)) ≤ L * (VarI / (k : ℝ)) := by
      rw [show L * (VarI / (k : ℝ)) = L * VarI / (k : ℝ) by ring]
      exact div_le_div_of_nonneg_left (by positivity) hk_pos (by linarith)
    calc (L * VarI / (2 * (k : ℝ))) ^ (1 / q)
        ≤ (L * (VarI / (k : ℝ))) ^ (1 / q) :=
          Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = L ^ (1 / q) * (VarI / (k : ℝ)) ^ (1 / q) :=
          Real.mul_rpow hL.le (div_nonneg hVarI_nn hk_pos.le)
  have hb_pos : 0 < b ^ (1 / q) := Real.rpow_pos_of_pos hb _
  have hstep_q : Cq * (D / (b ^ (1 / q) * ΔI)) *
        ((R_I / (D * (k : ℝ))) ^ (1 / q) + (L * VarI / (2 * (k : ℝ))) ^ (1 / q)) ≤
      Cq * C_reg ^ (1 / q) * (1 / b ^ (1 / q)) * (D / ΔI) *
          ((Real.log (T : ℝ) + 1) / (k : ℝ)) ^ (1 / (2 * q)) +
        Cq * (L ^ (1 / q) / b ^ (1 / q)) * (D / ΔI) * (VarI / (k : ℝ)) ^ (1 / q) := by
    calc Cq * (D / (b ^ (1 / q) * ΔI)) *
            ((R_I / (D * (k : ℝ))) ^ (1 / q) + (L * VarI / (2 * (k : ℝ))) ^ (1 / q))
        = Cq * (D / (b ^ (1 / q) * ΔI)) *
            (C_reg ^ (1 / q) * ((Real.log (T : ℝ) + 1) / (k : ℝ)) ^ (1 / (2 * q)) +
              (L * VarI / (2 * (k : ℝ))) ^ (1 / q)) := by rw [hterm1_eq]
      _ ≤ Cq * (D / (b ^ (1 / q) * ΔI)) *
            (C_reg ^ (1 / q) * ((Real.log (T : ℝ) + 1) / (k : ℝ)) ^ (1 / (2 * q)) +
              L ^ (1 / q) * (VarI / (k : ℝ)) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm2_le) (by positivity)
      _ = Cq * C_reg ^ (1 / q) * (1 / b ^ (1 / q)) * (D / ΔI) *
            ((Real.log (T : ℝ) + 1) / (k : ℝ)) ^ (1 / (2 * q)) +
          Cq * (L ^ (1 / q) / b ^ (1 / q)) * (D / ΔI) * (VarI / (k : ℝ)) ^ (1 / q) := by
          field_simp [hb_pos.ne', hΔI_pos.ne']
  have hL_pow : L ^ (1 + 1 / q) = L * L ^ (1 / q) := by
    rw [Real.rpow_add hL 1 (1 / q), Real.rpow_one]
  refine ⟨hq_err.trans hstep_q, ?_⟩
  refine hcov_err.trans ((mul_le_mul_of_nonneg_left hstep_q hL.le).trans_eq ?_)
  rw [hL_pow]
  field_simp [hb_pos.ne', hΔI_pos.ne']

/-- **Unconditional Theorem C.3 for Normalized SAOCP (`thm:cbce_coverage`,
`distribution-aware.tex:43-54`)**:
Under Assumptions C.1 (`HasCondDensityUB`) and C.2 (`HasCondDensityLB`), when past true radii
`S_j` (`j ≥ 1`) are `ℱ_{j+1}`-measurable and `S_t ∈ [0, D]` `P`-a.s., `saocpNormPred` (`g ≥ 1`)
achieves both the quantile estimation error bound (`distribution-aware.tex:47-48`) and the
interval miscoverage bound (`distribution-aware.tex:52`) unconditionally (`C_reg = 15` proved
internally from `SAOCPRegret.intervalRegret_saocpNorm_le`). -/
theorem thm_cbce_coverage_saocpNorm {Ω : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m₀} {S : ℕ → Ω → ℝ} {α D L b q : ℝ} {Δ : ℕ → ℝ} {g τ k T : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hg : 1 ≤ g)
    (hτ : 1 ≤ τ) (hk : 1 ≤ k) (hT : τ + k - 1 ≤ T)
    (hS_meas : ∀ t, Measurable (S t))
    (hS_past : ∀ j, 1 ≤ j → Measurable[ℱ (j + 1)] (S j))
    (hS_Icc : ∀ t, ∀ᵐ ω ∂P, S t ω ∈ Set.Icc 0 D)
    (hub : HasCondDensityUB P ℱ S D L T)
    (hlb : HasCondDensityLB P ℱ S α D b q Δ T) :
    let sHat : ℕ → Ω → ℝ := fun t ω ↦ saocpNormPred α D g (S · ω) t
    let ΔI := intervalMinDelta Δ τ k
    let Cq := ((1 + 1 / Real.sqrt 3) ^ (q - 1) * (2 * q * (q - 1))) ^ (1 / q) / 2
    let VarI := intervalQuantileVariation P ℱ S α D τ k
    let qBound := Cq * (15 : ℝ) ^ (1 / q) * (1 / b ^ (1 / q)) * (D / ΔI) *
        ((Real.log (T : ℝ) + 1) / (k : ℝ)) ^ (1 / (2 * q)) +
      Cq * (L ^ (1 / q) / b ^ (1 / q)) * (D / ΔI) * (VarI / (k : ℝ)) ^ (1 / q)
    (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + k - 1),
        ∫ ω, |(sHat t ω - condQuantile P ℱ S α t ω) / D| ∂P ≤ qBound ∧
      (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + k - 1),
        |P.real {ω | S t ω ≤ sHat t ω} - (1 - α)| ≤
        Cq * (15 : ℝ) ^ (1 / q) * (L / b ^ (1 / q)) * (D / ΔI) *
            ((Real.log (T : ℝ) + 1) / (k : ℝ)) ^ (1 / (2 * q)) +
          Cq * (L ^ (1 + 1 / q) / b ^ (1 / q)) * (D / ΔI) * (VarI / (k : ℝ)) ^ (1 / q) := by
  have hD : 0 < D := ((HasCondDensityUB_def P ℱ S D L T).mp hub).1
  have hadapt : Adapted ℱ (fun t ω ↦ saocpNormPred α D g (S · ω) t) := fun t ↦ by
    have h := adapted_saocpPred ℱ hS_past α D (D / Real.sqrt 3)
      ((1 + 1 / Real.sqrt 3) * D) 1 g t
    have heq : (fun ω ↦ saocpNormPred α D g (S · ω) t) =
        fun ω ↦ saocpPred α D (D / Real.sqrt 3) ((1 + 1 / Real.sqrt 3) * D) 1 g (S · ω) t :=
      funext fun ω ↦ saocpNormPred_def α D g (S · ω) t
    dsimp only at h ⊢
    rwa [heq]
  let proc : OnlineConformalProcess P D :=
    OnlineConformalProcess.ofAdapted P ℱ S (fun t ω ↦ saocpNormPred α D g (S · ω) t)
      hadapt hS_meas hS_Icc
  have hsHat_mem : ∀ t ∈ Finset.Icc τ (τ + k - 1),
      ∀ᵐ ω ∂P, proc.sHat t ω ∈ Set.Icc (-(D / Real.sqrt 3)) (D + D / Real.sqrt 3) := by
    intro t _
    have hall : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc 1 t, S j ω ∈ Set.Icc 0 D :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ hS_Icc j
    filter_upwards [hall] with ω hω
    exact saocpNormPred_mem_Icc hα0.le hα1.le hD hg hω
  have hall_T : ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc 1 T, S t ω ∈ Set.Icc 0 D :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun t _ ↦ hS_Icc t
  have hReg : ∀ᵐ ω ∂P, ∀ sStar : ℝ,
      intervalRegret α (proc.S · ω) (proc.sHat · ω) τ k sStar ≤
        (15 : ℝ) * D * Real.sqrt ((k : ℝ) * (Real.log (T : ℝ) + 1)) := by
    filter_upwards [hall_T] with ω hω sStar
    exact intervalRegret_saocpNorm_le hα0.le hα1.le hD hg hω hτ hk hT sStar
  exact thm_cbce_coverage proc hα0 hα1 (by norm_num) hτ hk hT hub hlb hsHat_mem hReg

/-- **Bridge from `NestedPredictionSets` (`P[Y_t ∈ C_t(X_t, ŝ_t)]`, `distribution-aware.tex:52`)**:
For any right-closed nested prediction set family `C` (`Defs.lean`), `{ω | Y_t(ω) ∈ C_t(X_t(ω),
ŝ_t(ω))} = {ω | trueRadius C t (X_t ω) (Y_t ω) ≤ ŝ_t(ω)}`, identifying the set-coverage
probability directly with `P.real {ω | S_t ω ≤ ŝ_t ω}`. -/
theorem prob_mem_nestedPredictionSets_eq {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : NestedPredictionSets 𝒳 𝒴) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → 𝒴)
    (hrc : ∀ ω, C.IsRightClosed (X · ω) (Y · ω)) (sHat : ℕ → Ω → ℝ) (t : ℕ) :
    P.real {ω | Y t ω ∈ C.set t (X t ω) (sHat t ω)} =
      P.real {ω | trueRadius C t (X t ω) (Y t ω) ≤ sHat t ω} := by
  congr 1; ext ω; exact NestedPredictionSets.mem_iff_trueRadius_le (hrc ω) t (sHat t ω)

/-- **Unconditional Theorem C.3 on `NestedPredictionSets` (`thm:cbce_coverage`,
`distribution-aware.tex:43-54`)**:
End-to-end set-coverage guarantee bounding `(1 / k) * ∑_{t ∈ I} |P[Y_t ∈ C_t(X_t, ŝ_t)] - (1 - α)|`
directly for `saocpNormPred` driven by `S_t(ω) = trueRadius C t (X_t ω) (Y_t ω)` on any
right-closed nested prediction set family `C`. -/
theorem thm_cbce_coverage_saocpNorm_sets {Ω 𝒳 𝒴 : Type*} [m₀ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m₀} (C : NestedPredictionSets 𝒳 𝒴) (X : ℕ → Ω → 𝒳) (Y : ℕ → Ω → 𝒴)
    (hrc : ∀ ω, C.IsRightClosed (X · ω) (Y · ω))
    {α D L b q : ℝ} {Δ : ℕ → ℝ} {g τ k T : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hg : 1 ≤ g)
    (hτ : 1 ≤ τ) (hk : 1 ≤ k) (hT : τ + k - 1 ≤ T)
    (hS_meas : ∀ t, Measurable (fun ω ↦ trueRadius C t (X t ω) (Y t ω)))
    (hS_past : ∀ j, 1 ≤ j → Measurable[ℱ (j + 1)] (fun ω ↦ trueRadius C j (X j ω) (Y j ω)))
    (hS_Icc : ∀ t, ∀ᵐ ω ∂P, trueRadius C t (X t ω) (Y t ω) ∈ Set.Icc 0 D)
    (hub : HasCondDensityUB P ℱ (fun t ω ↦ trueRadius C t (X t ω) (Y t ω)) D L T)
    (hlb : HasCondDensityLB P ℱ (fun t ω ↦ trueRadius C t (X t ω) (Y t ω)) α D b q Δ T) :
    let S : ℕ → Ω → ℝ := fun t ω ↦ trueRadius C t (X t ω) (Y t ω)
    let sHat : ℕ → Ω → ℝ := fun t ω ↦ saocpNormPred α D g (S · ω) t
    let ΔI := intervalMinDelta Δ τ k
    let Cq := ((1 + 1 / Real.sqrt 3) ^ (q - 1) * (2 * q * (q - 1))) ^ (1 / q) / 2
    let VarI := intervalQuantileVariation P ℱ S α D τ k
    let qBound := Cq * (15 : ℝ) ^ (1 / q) * (1 / b ^ (1 / q)) * (D / ΔI) *
        ((Real.log (T : ℝ) + 1) / (k : ℝ)) ^ (1 / (2 * q)) +
      Cq * (L ^ (1 / q) / b ^ (1 / q)) * (D / ΔI) * (VarI / (k : ℝ)) ^ (1 / q)
    (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + k - 1),
        ∫ ω, |(sHat t ω - condQuantile P ℱ S α t ω) / D| ∂P ≤ qBound ∧
      (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc τ (τ + k - 1),
        |P.real {ω | Y t ω ∈ C.set t (X t ω) (sHat t ω)} - (1 - α)| ≤
        Cq * (15 : ℝ) ^ (1 / q) * (L / b ^ (1 / q)) * (D / ΔI) *
            ((Real.log (T : ℝ) + 1) / (k : ℝ)) ^ (1 / (2 * q)) +
          Cq * (L ^ (1 + 1 / q) / b ^ (1 / q)) * (D / ΔI) * (VarI / (k : ℝ)) ^ (1 / q) := by
  dsimp only
  obtain ⟨hq_err, hcov_err⟩ :=
    thm_cbce_coverage_saocpNorm hα0 hα1 hg hτ hk hT hS_meas hS_past hS_Icc hub hlb
  refine ⟨hq_err, ?_⟩
  simpa only [prob_mem_nestedPredictionSets_eq P C X Y hrc
    (fun t ω ↦ saocpNormPred α D g (fun j ↦ trueRadius C j (X j ω) (Y j ω)) t)] using hcov_err

end CoverageTheorem

end

end Papers.arxiv_2302_07869
