module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirza Karamehmedovic, Pierre Marechal, Martin Saebye Caroe, and Lara Baalbaki,
"Multi-resolution deconvolution", arXiv:2512.23342, https://arxiv.org/abs/2512.23342
(Inverse Problems, DOI: https://doi.org/10.1088/1361-6420/ae832b). Original paper copyright (c)
2025-2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2512_23342.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Bracket Integrability and Fourier-Weighted Spaces `Aˢ(ℝⁿ)`

Formalization of Remark 2 (`\label{rem:xxi}`) and the auxiliary radial integral bounds on
`⟨ξ⟩ = 1 + ‖ξ‖` used in Theorems 3 and 4 of Karamehmedović, Maréchal, Carøe, and Baalbaki
(*Multi-resolution deconvolution*, `arXiv:2512.23342`).

## Main declarations

* `Papers.«arxiv-2512.23342».integrable_bracket_rpow`: `ξ ↦ (1 + ‖ξ‖)^σ` is integrable on `ℝⁿ`
  for `σ < -n` (`n ≥ 1`).
* `Papers.«arxiv-2512.23342».integral_bracket_rpow_le`: the explicit bound
  `∫ ξ, (1 + ‖ξ‖)^σ ≤ 2 π^(n/2) / (Γ(n/2) * |σ + n|)`.
* `Papers.«arxiv-2512.23342».integrable_bracket_rpow_mul_dilated`,
  `Papers.«arxiv-2512.23342».integral_bracket_rpow_mul_dilated_le`: for `n ≥ 1`, `b ≥ 0`,
  `d > n + b`, and `0 < B ≤ 1`, `ξ ↦ (1 + ‖ξ‖)^b * (1 + B ‖ξ‖)^(-d)` is integrable on `ℝⁿ`
  with an explicit `O(B^(-n-b))` bound.
* `Papers.«arxiv-2512.23342».integrableOn_closedBall_norm_rpow`,
  `Papers.«arxiv-2512.23342».memFourierWeightSpace_of_weighted_memLp_two`,
  `Papers.«arxiv-2512.23342».memFourierWeightSpace_of_weighted_memLp_two_of_gt_neg_dim`,
  `Papers.«arxiv-2512.23342».memFourierWeightSpace_of_memSobolev`,
  `Papers.«arxiv-2512.23342».memFourierWeightSpace_of_memSobolev_of_gt_neg_dim`: Sobolev inclusion
  `H^{s'}(ℝⁿ) ⊂ Aˢ(ℝⁿ)` for the sharp range `s > -n` and `s' > s + n / 2`, along with
  `Papers.«arxiv-2512.23342».schwartz_memFourierWeightSpace`,
  `Papers.«arxiv-2512.23342».schwartz_memFourierWeightSpace_of_gt_neg_dim`,
  `Papers.«arxiv-2512.23342».smooth_compactSupport_memFourierWeightSpace`,
  `Papers.«arxiv-2512.23342».smooth_compactSupport_memFourierWeightSpace_of_gt_neg_dim`,
  `Papers.«arxiv-2512.23342».memFourierWeightSpace_neg_half_dim_sub_of_memLp_two`,
  `Papers.«arxiv-2512.23342».integrable_bracket_rpow_mul_fourier_of_memLp_two`,
  `Papers.«arxiv-2512.23342».memFourierWeightSpace_zero_of_integrable`,
  `Papers.«arxiv-2512.23342».memLp_top_of_memFourierWeightSpace`,
  `Papers.«arxiv-2512.23342».eLpNorm_top_le_of_memFourierWeightSpace`, and
  `Papers.«arxiv-2512.23342».exists_continuous_ae_eq_of_weighted_memLp_two`.

## Source correspondence

* `main.tex`:
  - Remark 2 (`\label{rem:xxi}`): `Papers.«arxiv-2512.23342».integrable_bracket_rpow`,
    `Papers.«arxiv-2512.23342».integral_bracket_rpow_le`,
    `Papers.«arxiv-2512.23342».integrableOn_closedBall_norm_rpow`,
    `Papers.«arxiv-2512.23342».memFourierWeightSpace_of_weighted_memLp_two`,
    `Papers.«arxiv-2512.23342».memFourierWeightSpace_of_weighted_memLp_two_of_gt_neg_dim`,
    `Papers.«arxiv-2512.23342».memFourierWeightSpace_of_memSobolev`,
    `Papers.«arxiv-2512.23342».memFourierWeightSpace_of_memSobolev_of_gt_neg_dim`,
    `Papers.«arxiv-2512.23342».schwartz_memFourierWeightSpace`,
    `Papers.«arxiv-2512.23342».schwartz_memFourierWeightSpace_of_gt_neg_dim`,
    `Papers.«arxiv-2512.23342».smooth_compactSupport_memFourierWeightSpace`,
    `Papers.«arxiv-2512.23342».smooth_compactSupport_memFourierWeightSpace_of_gt_neg_dim`,
    `Papers.«arxiv-2512.23342».memFourierWeightSpace_neg_half_dim_sub_of_memLp_two`,
    `Papers.«arxiv-2512.23342».integrable_bracket_rpow_mul_fourier_of_memLp_two`,
    `Papers.«arxiv-2512.23342».memFourierWeightSpace_zero_of_integrable`,
    `Papers.«arxiv-2512.23342».norm_le_integral_norm_fourier_of_memFourierWeightSpace_zero`,
    `Papers.«arxiv-2512.23342».norm_le_integral_norm_fourier_of_memFourierWeightSpace`,
    `Papers.«arxiv-2512.23342».eLpNorm_top_le_of_memFourierWeightSpace`,
    `Papers.«arxiv-2512.23342».memLp_top_of_memFourierWeightSpace`,
    `Papers.«arxiv-2512.23342».exists_continuous_ae_eq_of_weighted_memLp_two`,
    `Papers.«arxiv-2512.23342».exists_continuous_ae_eq_of_memSobolev`.
  - Section 2 (`\label{thm:stabilo-1}` radial integral estimate):
    `Papers.«arxiv-2512.23342».integrable_bracket_rpow_mul_dilated`,
    `Papers.«arxiv-2512.23342».integral_bracket_rpow_mul_dilated_le`.

## Formalization notes

See `README.md#formalization-notes` for the statement discrepancy in Remark 2 regarding
negative exponents `s ≤ -n` under the homogeneous weight `‖ξ‖ˢ` versus the bracket weight `⟨ξ⟩ˢ`.
-/

public section

noncomputable section

open Complex MeasureTheory Module Real Set
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2512_23342

section RadialIntegrals

variable {n : ℕ}

/-- Explicit 1D improper integrability of `r ↦ (1 + r)^α` on `(0, ∞)` for `α < -1`. -/
theorem integrableOn_Ioi_one_add_rpow {α : ℝ} (hα : α < -1) :
    IntegrableOn (fun r : ℝ ↦ (1 + r) ^ α) (Ioi (0 : ℝ)) := by
  have hbase : IntegrableOn (fun t : ℝ ↦ t ^ α) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hα zero_lt_one
  have h1 : Integrable ((Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ t ^ α)) :=
    hbase.integrable_indicator measurableSet_Ioi
  have h2 : Integrable (fun r : ℝ ↦ (Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ t ^ α) (1 + r)) :=
    h1.comp_add_left (1 : ℝ)
  have heq : (fun r : ℝ ↦ (Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ t ^ α) (1 + r)) =
      (Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ (1 + r) ^ α) := by
    ext r
    by_cases hr : (0 : ℝ) < r
    · have h1r : (1 : ℝ) < 1 + r := by linarith
      simp [Set.indicator_of_mem (mem_Ioi.mpr hr), Set.indicator_of_mem (mem_Ioi.mpr h1r)]
    · have h1r : ¬ (1 : ℝ) < 1 + r := by linarith
      simp [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) by simpa using hr),
        Set.indicator_of_notMem (show 1 + r ∉ Ioi (1 : ℝ) by simpa using h1r)]
  rw [heq, integrable_indicator_iff measurableSet_Ioi] at h2
  exact h2

/-- Exact value `∫ r in Ioi 0, (1 + r)^α = (-(α + 1))⁻¹` for `α < -1`. -/
theorem integral_Ioi_one_add_rpow {α : ℝ} (hα : α < -1) :
    ∫ r in Ioi (0 : ℝ), (1 + r) ^ α = (-(α + 1))⁻¹ := by
  have heq : (fun r : ℝ ↦ (Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ t ^ α) (1 + r)) =
      (Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ (1 + r) ^ α) := by
    ext r
    by_cases hr : (0 : ℝ) < r
    · have h1r : (1 : ℝ) < 1 + r := by linarith
      simp [Set.indicator_of_mem (mem_Ioi.mpr hr), Set.indicator_of_mem (mem_Ioi.mpr h1r)]
    · have h1r : ¬ (1 : ℝ) < 1 + r := by linarith
      simp [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) by simpa using hr),
        Set.indicator_of_notMem (show 1 + r ∉ Ioi (1 : ℝ) by simpa using h1r)]
  have hshift : ∫ r in Ioi (0 : ℝ), (1 + r) ^ α = ∫ t in Ioi (1 : ℝ), t ^ α := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, ← heq,
      integral_add_left_eq_self ((Ioi (1 : ℝ)).indicator (fun t : ℝ ↦ t ^ α)) (1 : ℝ)]
  rw [hshift, integral_Ioi_rpow_of_lt hα zero_lt_one, Real.one_rpow]
  have hne : α + 1 ≠ 0 := by linarith
  field_simp [hne]

/-- For `n ≥ 1` and `σ < -n`, the radial integrand `r ↦ r^(n-1) * (1 + r)^σ` is integrable on
`(0, ∞)`. -/
theorem integrableOn_Ioi_pow_mul_one_add_rpow (hn : 0 < n) {σ : ℝ} (hσ : σ < -(n : ℝ)) :
    IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * (1 + r) ^ σ) (Ioi (0 : ℝ)) := by
  have hα : σ + (n : ℝ) - 1 < -1 := by linarith
  have hdom := integrableOn_Ioi_one_add_rpow hα
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (n - 1) * (1 + r) ^ σ) (Ioi (0 : ℝ)) :=
      (continuous_id.pow (n - 1)).continuousOn.mul
        ((continuous_const.add continuous_id).continuousOn.rpow_const fun r hr ↦ by
          refine Or.inl ?_
          change 1 + r ≠ 0
          linarith [mem_Ioi.mp hr])
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := hr.le
    have h1r : 0 < 1 + r := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 _) (Real.rpow_nonneg h1r.le _))]
    have hpow : r ^ (n - 1) ≤ (1 + r) ^ (n - 1) :=
      pow_le_pow_left₀ hr0 (by linarith) (n - 1)
    calc
      r ^ (n - 1) * (1 + r) ^ σ
          ≤ (1 + r) ^ (n - 1) * (1 + r) ^ σ :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg h1r.le _)
      _ = (1 + r) ^ ((n - 1 : ℕ) : ℝ) * (1 + r) ^ σ := by rw [Real.rpow_natCast]
      _ = (1 + r) ^ (((n - 1 : ℕ) : ℝ) + σ) := (Real.rpow_add h1r _ _).symm
      _ = (1 + r) ^ (σ + (n : ℝ) - 1) := by
            congr 1
            rw [Nat.cast_sub hn, Nat.cast_one]
            ring

/-- For `n ≥ 1` and `σ < -n`, `ξ ↦ ⟨ξ⟩^σ = (1 + ‖ξ‖)^σ` is integrable on `ℝⁿ`. -/
theorem integrable_bracket_rpow (hn : 0 < n) {σ : ℝ} (hσ : σ < -(n : ℝ)) :
    Integrable (fun ξ : Euc n ↦ (bracket ξ) ^ σ) := by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hmeas : AEStronglyMeasurable (fun ξ : Euc n ↦ (bracket ξ) ^ σ) volume :=
    (continuous_bracket.rpow_const fun ξ ↦ Or.inl (bracket_pos ξ).ne').aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hnonneg : ∀ ξ : Euc n, 0 ≤ (bracket ξ) ^ σ :=
    fun ξ ↦ Real.rpow_nonneg (bracket_nonneg ξ) σ
  have heq : (fun ξ : Euc n ↦ ‖(bracket ξ) ^ σ‖ₑ) =
      fun ξ : Euc n ↦ ENNReal.ofReal ((bracket ξ) ^ σ) := by
    ext ξ
    rw [Real.eNorm_eq_ofReal (hnonneg ξ)]
  rw [heq]
  have hmeas_enn : Measurable (fun ξ : Euc n ↦ ENNReal.ofReal ((bracket ξ) ^ σ)) :=
    (continuous_bracket.rpow_const fun ξ ↦ Or.inl (bracket_pos ξ).ne').measurable.ennreal_ofReal
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_enn]
  have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  simp_rw [hfin]
  have hrad_const : ∀ u : Metric.sphere (0 : Euc n) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal ((bracket (r • (u : Euc n))) ^ σ)) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * (1 + r) ^ σ) := by
    intro u
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 ≤ r := hr.le
    have hnorm : ‖r • (u : Euc n)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr0, norm_eq_of_mem_sphere u, mul_one]
    rw [bracket_def, hnorm, ← ENNReal.ofReal_mul (pow_nonneg hr0 _)]
  simp_rw [hrad_const]
  rw [lintegral_const]
  have hrad_lt :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1) * (1 + r) ^ σ)) < ⊤ := by
    have hint := integrableOn_Ioi_pow_mul_one_add_rpow hn hσ
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r : ℝ ↦ r ^ (n - 1) * (1 + r) ^ σ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (pow_nonneg hr.le _) (Real.rpow_nonneg (by linarith [hr.out]) _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top hrad_lt (measure_lt_top _ _)

/-- For `n ≥ 1` and `σ < -n`,
`∫ ξ : ℝⁿ, ⟨ξ⟩^σ ≤ 2 π^(n/2) / (Γ(n/2) * |σ + n|)`. -/
theorem integral_bracket_rpow_le (hn : 0 < n) {σ : ℝ} (hσ : σ < -(n : ℝ)) :
    ∫ ξ : Euc n, (bracket ξ) ^ σ ≤
      2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |σ + n|) := by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hint := integrable_bracket_rpow hn hσ
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint]
  have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  simp_rw [hfin]
  have hsphere : (volume : Measure (Euc n)).toSphere.real Set.univ =
      2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
    rw [Measure.real, TauCeti.toSphere_volume_apply_univ, hfin]
    have hpos : 0 ≤ 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
      have hn2 : 0 < (n : ℝ) / 2 := by positivity
      exact div_nonneg (by positivity) (Real.Gamma_pos_of_pos hn2).le
    exact ENNReal.toReal_ofReal hpos
  have hinner : EqOn
      (fun r : ℝ ↦ r ^ (n - 1) •
        ∫ u : Metric.sphere (0 : Euc n) 1, (bracket (r • (u : Euc n))) ^ σ
          ∂(volume : Measure (Euc n)).toSphere)
      (fun r : ℝ ↦
        (volume : Measure (Euc n)).toSphere.real Set.univ * (r ^ (n - 1) * (1 + r) ^ σ))
      (Ioi (0 : ℝ)) := by
    intro r hr
    have hr0 : 0 ≤ r := hr.le
    have hconst : (fun u : Metric.sphere (0 : Euc n) 1 ↦ (bracket (r • (u : Euc n))) ^ σ) =
        fun _ ↦ (1 + r) ^ σ := by
      ext u
      rw [bracket_def, norm_smul, Real.norm_of_nonneg hr0, norm_eq_of_mem_sphere u, mul_one]
    have hint_const :
        (∫ u : Metric.sphere (0 : Euc n) 1, (bracket (r • (u : Euc n))) ^ σ
          ∂(volume : Measure (Euc n)).toSphere) =
        (volume : Measure (Euc n)).toSphere.real Set.univ * (1 + r) ^ σ := by
      rw [hconst, integral_const, smul_eq_mul]
    dsimp only
    rw [hint_const, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, hsphere]
  have hα : σ + (n : ℝ) - 1 < -1 := by linarith
  have hrad_le : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (1 + r) ^ σ ≤
      ∫ r in Ioi (0 : ℝ), (1 + r) ^ (σ + (n : ℝ) - 1) := by
    refine setIntegral_mono_on (integrableOn_Ioi_pow_mul_one_add_rpow hn hσ)
      (integrableOn_Ioi_one_add_rpow hα) measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 ≤ r := hr.le
    have h1r : 0 < 1 + r := by linarith
    calc
      r ^ (n - 1) * (1 + r) ^ σ
          ≤ (1 + r) ^ (n - 1) * (1 + r) ^ σ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 (by linarith) _)
              (Real.rpow_nonneg h1r.le _)
      _ = (1 + r) ^ ((n - 1 : ℕ) : ℝ) * (1 + r) ^ σ := by rw [Real.rpow_natCast]
      _ = (1 + r) ^ (((n - 1 : ℕ) : ℝ) + σ) := (Real.rpow_add h1r _ _).symm
      _ = (1 + r) ^ (σ + (n : ℝ) - 1) := by
            congr 1
            rw [Nat.cast_sub hn, Nat.cast_one]
            ring
  have hsphere_nonneg : 0 ≤ 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
    have hn2 : 0 < (n : ℝ) / 2 := by positivity
    exact div_nonneg (by positivity) (Real.Gamma_pos_of_pos hn2).le
  calc
    2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) *
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (1 + r) ^ σ
        ≤ 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) *
            ∫ r in Ioi (0 : ℝ), (1 + r) ^ (σ + (n : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hrad_le hsphere_nonneg
    _ = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) *
          (-(σ + (n : ℝ) - 1 + 1))⁻¹ := by
          rw [integral_Ioi_one_add_rpow hα]
    _ = 2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * |σ + n|) := by
          have hneg : σ + (n : ℝ) < 0 := by linarith
          rw [abs_of_neg hneg]
          have heq : -(σ + (n : ℝ) - 1 + 1) = -(σ + (n : ℝ)) := by ring
          rw [heq]
          have hGne : Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
            (Real.Gamma_pos_of_pos (by positivity)).ne'
          have hsne : σ + (n : ℝ) ≠ 0 := hneg.ne
          field_simp [hGne, hsne]

/-- For `n ≥ 1`, `b ≥ 0`, `d > n + b`, and `B > 0`,
`ξ ↦ ⟨ξ⟩^b * (1 + B * ‖ξ‖)^(-d)` is integrable on `ℝⁿ`. -/
theorem integrable_bracket_rpow_mul_dilated (hn : 0 < n) {b d B : ℝ}
    (hb : 0 ≤ b) (hd : (n : ℝ) + b < d) (hB : 0 < B) :
    Integrable (fun ξ : Euc n ↦ (bracket ξ) ^ b * (1 + B * ‖ξ‖) ^ (-d)) := by
  have hσ : b - d < -(n : ℝ) := by linarith
  have hdom := (integrable_bracket_rpow hn hσ).const_mul ((min 1 B) ^ (-d))
  have hmin_pos : 0 < min 1 B := lt_min zero_lt_one hB
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous (fun ξ : Euc n ↦ (bracket ξ) ^ b * (1 + B * ‖ξ‖) ^ (-d)) := by
      refine (continuous_bracket.rpow_const fun ξ ↦ Or.inl (bracket_pos ξ).ne').mul ?_
      refine (continuous_const.add (continuous_const.mul continuous_norm)).rpow_const fun ξ ↦ ?_
      refine Or.inl ?_
      change 1 + B * ‖ξ‖ ≠ 0
      linarith [mul_nonneg hB.le (norm_nonneg ξ)]
    exact hcont.aestronglyMeasurable
  · refine .of_forall fun ξ ↦ ?_
    have h1B : 0 < 1 + B * ‖ξ‖ := by linarith [mul_nonneg hB.le (norm_nonneg ξ)]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _)
      (Real.rpow_nonneg h1B.le _))]
    have hlow : min 1 B * bracket ξ ≤ 1 + B * ‖ξ‖ := by
      rw [bracket_def, mul_add, mul_one]
      exact add_le_add (min_le_left _ _)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg ξ))
    have hpow_le : (1 + B * ‖ξ‖) ^ (-d) ≤ (min 1 B * bracket ξ) ^ (-d) := by
      have hd_pos : 0 ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hmin_pos (bracket_pos ξ)) hlow
        (neg_nonpos.mpr hd_pos)
    calc
      (bracket ξ) ^ b * (1 + B * ‖ξ‖) ^ (-d)
          ≤ (bracket ξ) ^ b * (min 1 B * bracket ξ) ^ (-d) :=
            mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (bracket_nonneg ξ) _)
      _ = (min 1 B) ^ (-d) * ((bracket ξ) ^ b * (bracket ξ) ^ (-d)) := by
            rw [Real.mul_rpow hmin_pos.le (bracket_nonneg ξ)]
            ring
      _ = (min 1 B) ^ (-d) * (bracket ξ) ^ (b - d) := by
            rw [← Real.rpow_add (bracket_pos ξ), sub_eq_add_neg]

/-- Quantitative `O(B^(-n-b))` bound for the dilated radial integral: for `n ≥ 1`, `b ≥ 0`,
`d > n + b`, and `0 < B ≤ 1`,
`∫ ξ : ℝⁿ, ⟨ξ⟩^b * (1 + B ‖ξ‖)^(-d) ≤ (2 π^(n/2) / (Γ(n/2) * (d - n - b))) * B^(-n-b)`. -/
theorem integral_bracket_rpow_mul_dilated_le (hn : 0 < n) {b d B : ℝ}
    (hb : 0 ≤ b) (hd : (n : ℝ) + b < d) (hBpos : 0 < B) (hBle : B ≤ 1) :
    ∫ ξ : Euc n, (bracket ξ) ^ b * (1 + B * ‖ξ‖) ^ (-d) ≤
      (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ) - b))) *
        B ^ (-(n : ℝ) - b) := by
  have hσ : b - d < -(n : ℝ) := by linarith
  have hBne : B ≠ 0 := hBpos.ne'
  have hpt : ∀ ξ : Euc n,
      (bracket ξ) ^ b * (1 + B * ‖ξ‖) ^ (-d) ≤
        B ^ (-b) * (1 + B * ‖ξ‖) ^ (b - d) := by
    intro ξ
    have h1B : 0 < 1 + B * ‖ξ‖ := by linarith [mul_nonneg hBpos.le (norm_nonneg ξ)]
    have hlin : B * bracket ξ ≤ 1 + B * ‖ξ‖ := by
      rw [bracket_def, mul_add, mul_one]
      exact add_le_add hBle le_rfl
    have hpow : (B * bracket ξ) ^ b ≤ (1 + B * ‖ξ‖) ^ b :=
      Real.rpow_le_rpow (mul_nonneg hBpos.le (bracket_nonneg ξ)) hlin hb
    have hbr : (bracket ξ) ^ b ≤ B ^ (-b) * (1 + B * ‖ξ‖) ^ b := by
      rw [Real.mul_rpow hBpos.le (bracket_nonneg ξ)] at hpow
      calc
        (bracket ξ) ^ b = B ^ (-b) * (B ^ b * (bracket ξ) ^ b) := by
              rw [← mul_assoc, ← Real.rpow_add hBpos, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ B ^ (-b) * (1 + B * ‖ξ‖) ^ b :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hBpos.le _)
    calc
      (bracket ξ) ^ b * (1 + B * ‖ξ‖) ^ (-d)
          ≤ (B ^ (-b) * (1 + B * ‖ξ‖) ^ b) * (1 + B * ‖ξ‖) ^ (-d) :=
            mul_le_mul_of_nonneg_right hbr (Real.rpow_nonneg h1B.le _)
      _ = B ^ (-b) * ((1 + B * ‖ξ‖) ^ b * (1 + B * ‖ξ‖) ^ (-d)) := by ring
      _ = B ^ (-b) * (1 + B * ‖ξ‖) ^ (b - d) := by
            rw [← Real.rpow_add h1B, sub_eq_add_neg]
  have hcomp_eq : (fun ξ : Euc n ↦ (1 + B * ‖ξ‖) ^ (b - d)) =
      fun ξ : Euc n ↦ (bracket (B • ξ)) ^ (b - d) := by
    ext ξ
    rw [bracket_def, norm_smul, Real.norm_of_nonneg hBpos.le]
  have hint_rhs : Integrable (fun ξ : Euc n ↦ (1 + B * ‖ξ‖) ^ (b - d)) := by
    rw [hcomp_eq]
    exact (integrable_bracket_rpow hn hσ).comp_smul hBne
  have hcov : ∫ ξ : Euc n, (1 + B * ‖ξ‖) ^ (b - d) =
      B ^ (-(n : ℝ)) * ∫ u : Euc n, (bracket u) ^ (b - d) := by
    rw [hcomp_eq, Measure.integral_comp_smul volume (fun u : Euc n ↦ (bracket u) ^ (b - d)) B]
    have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
    rw [hfin, abs_inv, abs_of_pos (pow_pos hBpos n), smul_eq_mul,
      Real.rpow_neg hBpos.le, Real.rpow_natCast]
  have hint_lhs := integrable_bracket_rpow_mul_dilated hn hb hd hBpos
  have hmono : ∫ ξ : Euc n, (bracket ξ) ^ b * (1 + B * ‖ξ‖) ^ (-d) ≤
      ∫ ξ : Euc n, B ^ (-b) * (1 + B * ‖ξ‖) ^ (b - d) :=
    integral_mono hint_lhs (hint_rhs.const_mul _) hpt
  rw [integral_const_mul, hcov] at hmono
  have hrem := integral_bracket_rpow_le hn hσ
  have habs : |b - d + (n : ℝ)| = d - (n : ℝ) - b := by
    rw [abs_of_neg (by linarith)]
    ring
  rw [habs] at hrem
  calc
    ∫ ξ : Euc n, (bracket ξ) ^ b * (1 + B * ‖ξ‖) ^ (-d)
        ≤ B ^ (-b) * (B ^ (-(n : ℝ)) * ∫ u : Euc n, (bracket u) ^ (b - d)) := hmono
    _ = B ^ (-(n : ℝ) - b) * ∫ u : Euc n, (bracket u) ^ (b - d) := by
          rw [← mul_assoc, ← Real.rpow_add hBpos]
          congr 2
          ring
    _ ≤ B ^ (-(n : ℝ) - b) *
          (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ) - b))) :=
          mul_le_mul_of_nonneg_left hrem (Real.rpow_nonneg hBpos.le _)
    _ = (2 * Real.pi ^ ((n : ℝ) / 2) / (Real.Gamma ((n : ℝ) / 2) * (d - (n : ℝ) - b))) *
          B ^ (-(n : ℝ) - b) := by ring

end RadialIntegrals

section FourierWeightSpaceInclusions

variable {n : ℕ}

private lemma memLp_two_bracket_rpow (hn : 0 < n) {τ : ℝ} (hτ : 2 * τ < -(n : ℝ)) :
    MemLp (fun ξ : Euc n ↦ (bracket ξ) ^ τ) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm
    (continuous_bracket.rpow_const fun ξ ↦ Or.inl (bracket_pos ξ).ne').aestronglyMeasurable]
  refine (integrable_bracket_rpow hn hτ).congr (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (bracket_nonneg ξ)]
  congr 1
  ring

/-- Sobolev-type inclusion `H^{s'}(ℝⁿ) ⊂ Aˢ(ℝⁿ)` for `n ≥ 1`, `s ≥ 0`, and `s' > s + n / 2`:
if `⟨ξ⟩^{s'} 𝓕 f ∈ L²(ℝⁿ)`, then `‖ξ‖ˢ 𝓕 f ∈ L¹(ℝⁿ)`. -/
theorem memFourierWeightSpace_of_weighted_memLp_two (hn : 0 < n) {s s' : ℝ}
    (hs : 0 ≤ s) (hss' : s + (n : ℝ) / 2 < s') {f : Euc n → ℂ}
    (hf : MemLp (fun ξ : Euc n ↦ (bracket ξ) ^ s' * ‖𝓕 f ξ‖) 2 volume) :
    MemFourierWeightSpace s f := by
  have hprod : Integrable
      (fun ξ : Euc n ↦ ((bracket ξ) ^ s' * ‖𝓕 f ξ‖) * (bracket ξ) ^ (s - s')) :=
    hf.integrable_mul (memLp_two_bracket_rpow hn (by linarith))
  have hmeas : AEStronglyMeasurable (fun ξ : Euc n ↦ ‖ξ‖ ^ s * ‖𝓕 f ξ‖) volume := by
    have hF : AEStronglyMeasurable (fun ξ : Euc n ↦ ‖𝓕 f ξ‖) volume := by
      have h1 := hf.aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun ξ : Euc n ↦ (bracket ξ) ^ (-s')) volume :=
        (continuous_bracket.rpow_const fun ξ ↦ Or.inl (bracket_pos ξ).ne').aestronglyMeasurable
      refine (h2.mul h1).congr (.of_forall fun ξ ↦ ?_)
      simp only [Pi.mul_apply]
      rw [← mul_assoc, ← Real.rpow_add (bracket_pos ξ), neg_add_cancel, Real.rpow_zero, one_mul]
    exact (continuous_norm.rpow_const fun _ ↦ Or.inr hs).aestronglyMeasurable.mul hF
  rw [memFourierWeightSpace_iff]
  refine hprod.mono' hmeas (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (norm_nonneg _))]
  have hle : ‖ξ‖ ^ s ≤ (bracket ξ) ^ s :=
    Real.rpow_le_rpow (norm_nonneg ξ) (norm_le_bracket ξ) hs
  have hsplit : (bracket ξ) ^ s = (bracket ξ) ^ s' * (bracket ξ) ^ (s - s') := by
    rw [← Real.rpow_add (bracket_pos ξ)]
    ring_nf
  calc
    ‖ξ‖ ^ s * ‖𝓕 f ξ‖ ≤ (bracket ξ) ^ s * ‖𝓕 f ξ‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = ((bracket ξ) ^ s' * ‖𝓕 f ξ‖) * (bracket ξ) ^ (s - s') := by
          rw [hsplit]
          ring

/-- Every Schwartz function `f ∈ 𝓢(ℝⁿ, ℂ)` belongs to `Aˢ(ℝⁿ)` for every `s ≥ 0`. -/
theorem schwartz_memFourierWeightSpace {s : ℝ} (hs : 0 ≤ s) (f : 𝓢(Euc n, ℂ)) :
    MemFourierWeightSpace s (f : Euc n → ℂ) := by
  rw [memFourierWeightSpace_iff]
  have hF : Integrable (fun ξ : Euc n ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖(𝓕 f) ξ‖) :=
    (𝓕 f).integrable_one_add_norm_sq_rpow_mul_norm (s / 2)
  have hcoe : ∀ ξ : Euc n, 𝓕 (f : Euc n → ℂ) ξ = (𝓕 f) ξ := fun _ ↦ rfl
  refine hF.mono' ?_ (.of_forall fun ξ ↦ ?_)
  · have hmeas : Continuous (fun ξ : Euc n ↦ ‖ξ‖ ^ s * ‖(𝓕 f) ξ‖) :=
      (continuous_norm.rpow_const fun _ ↦ Or.inr hs).mul (𝓕 f).continuous.norm
    exact hmeas.aestronglyMeasurable.congr (.of_forall fun ξ ↦ by dsimp only; rw [hcoe])
  · rw [hcoe, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (norm_nonneg _))]
    have hsq : ‖ξ‖ ^ s ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
      have h1 : ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := le_add_of_nonneg_left zero_le_one
      have h2 := Real.rpow_le_rpow (sq_nonneg ‖ξ‖) h1 (div_nonneg hs zero_le_two)
      have h3 : (‖ξ‖ ^ 2) ^ (s / 2) = ‖ξ‖ ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ)]
        congr 1
        ring
      rwa [h3] at h2
    exact mul_le_mul_of_nonneg_right hsq (norm_nonneg _)

/-- For `n ≥ 1`, `ε > 0`, and `f ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`, the bracket-weighted Fourier transform
`ξ ↦ ⟨ξ⟩^(-n/2 - ε) * ‖𝓕 f ξ‖` is integrable on `ℝⁿ`. -/
theorem integrable_bracket_rpow_mul_fourier_of_memLp_two (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    {f : Euc n → ℂ} (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume) :
    Integrable (fun ξ : Euc n ↦ (bracket ξ) ^ (-(n : ℝ) / 2 - ε) * ‖𝓕 f ξ‖) :=
  (memLp_two_bracket_rpow hn (by linarith)).integrable_mul (hf₁.memLp_fourier_two hf₂).norm

private lemma ae_eq_fourierInv_fourier {u : Euc n → ℂ} (hu₁ : Integrable u)
    (hFu : Integrable (𝓕 u)) : u =ᵐ[volume] 𝓕⁻ (𝓕 u) := by
  let uL1 : Lp ℂ 1 (volume : Measure (Euc n)) := hu₁.toL1 u
  let vL1 : Lp ℂ 1 (volume : Measure (Euc n)) := hFu.toL1 (𝓕 u)
  have huv : 𝓕 (uL1 : 𝓢'(Euc n, ℂ)) = (vL1 : 𝓢'(Euc n, ℂ)) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply uL1 hu₁ hu₁.coeFn_toL1 φ,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hFu.coeFn_toL1.mono fun _ hξ ↦ by dsimp only [vL1]; rw [hξ])
  have hinv : 𝓕⁻ (vL1 : Euc n → ℂ) = 𝓕⁻ (𝓕 u) := by
    ext x
    simp only [Real.fourierInv_eq]
    exact integral_congr_ae (hFu.coeFn_toL1.mono fun _ hξ ↦ by dsimp only [vL1]; rw [hξ])
  filter_upwards [hu₁.coeFn_toL1, Lp.ae_eq_fourierInv_of_fourier_eq huv] with x hx1 hx2
  rw [← hx1, hx2, hinv]

private lemma norm_fourierInv_le (v : Euc n → ℂ) (x : Euc n) :
    ‖𝓕⁻ v x‖ ≤ ∫ ξ : Euc n, ‖v ξ‖ := by
  rw [Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Circle.norm_smul]

/-- Whenever `u` is continuous, `u ∈ L¹(ℝⁿ)`, and `u ∈ A⁰(ℝⁿ)`, `u` is bounded with
`‖u x‖ ≤ ∫ ξ, ‖𝓕 u ξ‖` for every `x ∈ ℝⁿ`. -/
theorem norm_le_integral_norm_fourier_of_memFourierWeightSpace_zero {u : Euc n → ℂ}
    (hu_cont : Continuous u) (hu₁ : Integrable u) (huA : MemFourierWeightSpace 0 u)
    (x : Euc n) :
    ‖u x‖ ≤ ∫ ξ : Euc n, ‖𝓕 u ξ‖ := by
  have hFint : Integrable (𝓕 u) := by
    rw [memFourierWeightSpace_iff] at huA
    have hnorm : Integrable (fun ξ : Euc n ↦ ‖𝓕 u ξ‖) := by
      simpa only [Real.rpow_zero, one_mul] using huA
    exact hnorm.mono' hu₁.continuous_fourier.aestronglyMeasurable (.of_forall fun _ ↦ le_rfl)
  have hinv := hu_cont.fourierInv_fourier_eq hu₁ hFint
  have hx : u x = 𝓕⁻ (𝓕 u) x := (congrFun hinv x).symm
  rw [hx]
  exact norm_fourierInv_le (𝓕 u) x

/-- For `u ∈ L¹(ℝⁿ)` and `s ≥ 0`, membership in `Aˢ(ℝⁿ)` implies membership in `A⁰(ℝⁿ)`, because
`𝓕 u` is continuous on the compact unit ball `closedBall 0 1` while `1 ≤ ‖ξ‖ˢ` outside it. -/
theorem memFourierWeightSpace_zero_of_integrable {s : ℝ} (hs : 0 ≤ s) {u : Euc n → ℂ}
    (hu₁ : Integrable u) (hus : MemFourierWeightSpace s u) :
    MemFourierWeightSpace 0 u := by
  rw [memFourierWeightSpace_iff] at hus ⊢
  have hball : IntegrableOn (fun ξ : Euc n ↦ ‖𝓕 u ξ‖) (Metric.closedBall 0 1) volume :=
    hu₁.continuous_fourier.norm.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Euc n) 1)
  have hout : IntegrableOn (fun ξ : Euc n ↦ ‖𝓕 u ξ‖) (Metric.closedBall (0 : Euc n) 1)ᶜ volume := by
    refine hus.integrableOn.mono' hu₁.continuous_fourier.norm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet.compl] with ξ hξ
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 : 1 ≤ ‖ξ‖ ^ s := Real.one_le_rpow hξ.le hs
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg (𝓕 u ξ))
  have hsum : Integrable (fun ξ : Euc n ↦ ‖𝓕 u ξ‖) := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall (0 : Euc n) 1)]
    exact hball.union hout
  simpa only [Real.rpow_zero, one_mul] using hsum

/-- Pointwise `L^∞` bound for continuous functions in `L¹(ℝⁿ) ∩ Aˢ(ℝⁿ)` (`s ≥ 0`):
`‖u x‖ ≤ ∫ ξ, ‖𝓕 u ξ‖` for every `x ∈ ℝⁿ`. -/
theorem norm_le_integral_norm_fourier_of_memFourierWeightSpace {s : ℝ} (hs : 0 ≤ s)
    {u : Euc n → ℂ} (hu_cont : Continuous u) (hu₁ : Integrable u)
    (hus : MemFourierWeightSpace s u) (x : Euc n) :
    ‖u x‖ ≤ ∫ ξ : Euc n, ‖𝓕 u ξ‖ :=
  norm_le_integral_norm_fourier_of_memFourierWeightSpace_zero hu_cont hu₁
    (memFourierWeightSpace_zero_of_integrable hs hu₁ hus) x

/-- General `L^∞` norm bound `‖u‖_{L^∞(ℝⁿ)} ≤ ∫ ξ, ‖𝓕 u ξ‖` for any `u ∈ L¹(ℝⁿ) ∩ Aˢ(ℝⁿ)` (`s ≥ 0`),
requiring no continuity assumption on `u`. -/
theorem eLpNorm_top_le_of_memFourierWeightSpace {s : ℝ} (hs : 0 ≤ s) {u : Euc n → ℂ}
    (hu₁ : Integrable u) (hus : MemFourierWeightSpace s u) :
    eLpNorm u ∞ volume ≤ ENNReal.ofReal (∫ ξ : Euc n, ‖𝓕 u ξ‖) := by
  have hu0 : MemFourierWeightSpace 0 u := memFourierWeightSpace_zero_of_integrable hs hu₁ hus
  have hFint : Integrable (𝓕 u) := by
    rw [memFourierWeightSpace_iff] at hu0
    have hnorm : Integrable (fun ξ : Euc n ↦ ‖𝓕 u ξ‖) := by
      simpa only [Real.rpow_zero, one_mul] using hu0
    exact hnorm.mono' hu₁.continuous_fourier.aestronglyMeasurable (.of_forall fun _ ↦ le_rfl)
  have hae : u =ᵐ[volume] 𝓕⁻ (𝓕 u) := ae_eq_fourierInv_fourier hu₁ hFint
  rw [eLpNorm_congr_ae hae, eLpNorm_exponent_top hFint.continuous_fourierInv.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ ∫ ξ : Euc n, ‖𝓕 u ξ‖ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← Real.eNorm_eq_ofReal hnn]
  refine eNorm_le_iff_norm_le.mpr ?_
  rw [Real.norm_of_nonneg hnn]
  exact norm_fourierInv_le (𝓕 u) x

/-- General `L^∞(ℝⁿ)` membership `Aˢ(ℝⁿ) ∩ L¹(ℝⁿ) ⊂ L^∞(ℝⁿ)` for every `s ≥ 0`, without requiring
`u` to be continuous. -/
theorem memLp_top_of_memFourierWeightSpace {s : ℝ} (hs : 0 ≤ s) {u : Euc n → ℂ}
    (hu₁ : Integrable u) (hus : MemFourierWeightSpace s u) :
    MemLp u ∞ volume :=
  memLp_iff.mpr
    ((eLpNorm_top_le_of_memFourierWeightSpace hs hu₁ hus).trans_lt ENNReal.ofReal_lt_top)

/-- Sobolev inclusion into `Aˢ(ℝⁿ) ∩ C(ℝⁿ)` for `n ≥ 1`, `s ≥ 0`, and `s' > s + n / 2`: every
`f ∈ L¹(ℝⁿ)` with `⟨ξ⟩^{s'} 𝓕 f ∈ L²(ℝⁿ)` lies in `Aˢ(ℝⁿ)` and agrees almost everywhere with the
continuous bounded function `𝓕⁻ (𝓕 f)`. -/
theorem exists_continuous_ae_eq_of_weighted_memLp_two (hn : 0 < n) {s s' : ℝ}
    (hs : 0 ≤ s) (hss' : s + (n : ℝ) / 2 < s') {f : Euc n → ℂ}
    (hf₁ : Integrable f)
    (hf : MemLp (fun ξ : Euc n ↦ (bracket ξ) ^ s' * ‖𝓕 f ξ‖) 2 volume) :
    MemFourierWeightSpace s f ∧ ∃ g : Euc n → ℂ, Continuous g ∧ f =ᵐ[volume] g := by
  have hAs : MemFourierWeightSpace s f :=
    memFourierWeightSpace_of_weighted_memLp_two hn hs hss' hf
  have hA0 : MemFourierWeightSpace 0 f := memFourierWeightSpace_zero_of_integrable hs hf₁ hAs
  have hFint : Integrable (𝓕 f) := by
    rw [memFourierWeightSpace_iff] at hA0
    have hnorm : Integrable (fun ξ : Euc n ↦ ‖𝓕 f ξ‖) := by
      simpa only [Real.rpow_zero, one_mul] using hA0
    exact hnorm.mono' hf₁.continuous_fourier.aestronglyMeasurable (.of_forall fun _ ↦ le_rfl)
  exact ⟨hAs, 𝓕⁻ (𝓕 f), hFint.continuous_fourierInv, ae_eq_fourierInv_fourier hf₁ hFint⟩

/-- Every smooth compactly supported function `f ∈ C_c^∞(ℝⁿ)` belongs to `Aˢ(ℝⁿ)` for every
`s ≥ 0`, realizing `C_c^∞(ℝⁿ) ⊂ 𝓢(ℝⁿ) ⊂ Aˢ(ℝⁿ)`. -/
theorem smooth_compactSupport_memFourierWeightSpace {s : ℝ} (hs : 0 ≤ s) {f : Euc n → ℂ}
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) :
    MemFourierWeightSpace s f := by
  have hsch := schwartz_memFourierWeightSpace hs (hf_supp.toSchwartzMap hf_smooth)
  have heq : ((hf_supp.toSchwartzMap hf_smooth : 𝓢(Euc n, ℂ)) : Euc n → ℂ) = f := by
    ext x
    simp
  rwa [heq] at hsch

/-- Local integrability of the homogeneous weight `ξ ↦ ‖ξ‖ˢ` on the closed unit ball of `ℝⁿ`
for every `n ≥ 1` and `s > -n`. -/
theorem integrableOn_closedBall_norm_rpow (hn : 0 < n) {s : ℝ} (hs : -(n : ℝ) < s) :
    IntegrableOn (fun ξ : Euc n ↦ ‖ξ‖ ^ s) (Metric.closedBall (0 : Euc n) 1) volume := by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  rw [← integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  set g : Euc n → ℝ := (Metric.closedBall (0 : Euc n) 1).indicator fun ξ ↦ ‖ξ‖ ^ s
  have hg_meas : Measurable g :=
    (continuous_norm.measurable.pow_const s).indicator Metric.isClosed_closedBall.measurableSet
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnn : ∀ ξ : Euc n, 0 ≤ g ξ := fun ξ ↦
    Set.indicator_nonneg (fun y _ ↦ Real.rpow_nonneg (norm_nonneg y) s) ξ
  have henorm : (fun ξ : Euc n ↦ ‖g ξ‖ₑ) = fun ξ ↦ ENNReal.ofReal (g ξ) :=
    funext fun ξ ↦ Real.eNorm_eq_ofReal (hnn ξ)
  rw [henorm, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hg_meas.ennreal_ofReal]
  have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  simp_rw [hfin]
  set α : ℝ := ((n - 1 : ℕ) : ℝ) + s
  have hα : -1 < α := by
    dsimp [α]
    rw [Nat.cast_sub hn, Nat.cast_one]
    linarith
  have hrad_le : ∀ u : Metric.sphere (0 : Euc n) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (g (r • (u : Euc n)))) ≤
      ∫⁻ r in Ioo (0 : ℝ) 2, ENNReal.ofReal (r ^ α) := by
    intro u
    have hle : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (g (r • (u : Euc n))) ≤
        (Ioo (0 : ℝ) 2).indicator (fun r : ℝ ↦ ENNReal.ofReal (r ^ α)) r := by
      intro r hr
      have hr0 : 0 < r := hr
      have hnorm : ‖r • (u : Euc n)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere u, mul_one]
      by_cases hr1 : r ≤ 1
      · have hmem : r • (u : Euc n) ∈ Metric.closedBall (0 : Euc n) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hr1
        have hIoo : r ∈ Ioo (0 : ℝ) 2 := ⟨hr0, by linarith⟩
        simp only [g, Set.indicator_of_mem hmem, Set.indicator_of_mem hIoo, hnorm]
        rw [← ENNReal.ofReal_mul (pow_nonneg hr0.le _), ← Real.rpow_natCast, ← Real.rpow_add hr0]
      · have hnmem : r • (u : Euc n) ∉ Metric.closedBall (0 : Euc n) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, hnorm]; exact hr1
        simp [g, Set.indicator_of_notMem hnmem]
    refine (setLIntegral_mono' measurableSet_Ioi hle).trans ?_
    rw [← lintegral_indicator measurableSet_Ioo]
    exact setLIntegral_le_lintegral _ _
  have hIoo_lt : (∫⁻ r in Ioo (0 : ℝ) 2, ENNReal.ofReal (r ^ α)) < ⊤ := by
    have hint : IntegrableOn (fun r : ℝ ↦ r ^ α) (Ioo (0 : ℝ) 2) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_two).mpr hα
    have hnn_r : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 2)] fun r : ℝ ↦ r ^ α := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact Real.rpow_nonneg hr.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn_r]
    exact ENNReal.ofReal_lt_top
  refine (lintegral_mono hrad_le).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hIoo_lt (measure_lt_top _ _)

private lemma norm_rpow_le_const_mul_bracket_rpow_of_one_lt {s : ℝ} {ξ : Euc n} (hξ : 1 < ‖ξ‖) :
    ‖ξ‖ ^ s ≤ max 1 ((2 : ℝ) ^ (-s)) * (bracket ξ) ^ s := by
  by_cases hs : 0 ≤ s
  · calc
      ‖ξ‖ ^ s ≤ 1 * (bracket ξ) ^ s := by
        rw [one_mul]; exact Real.rpow_le_rpow (norm_nonneg ξ) (norm_le_bracket ξ) hs
      _ ≤ max 1 ((2 : ℝ) ^ (-s)) * (bracket ξ) ^ s :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (bracket_nonneg ξ) _)
  · push Not at hs
    have hlow : (2⁻¹ : ℝ) * bracket ξ ≤ ‖ξ‖ := by
      rw [bracket_def]; linarith
    have hpow : ‖ξ‖ ^ s ≤ ((2⁻¹ : ℝ) * bracket ξ) ^ s :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (bracket_pos ξ)) hlow hs.le
    rw [Real.mul_rpow (by norm_num) (bracket_nonneg ξ),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two] at hpow
    exact hpow.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (bracket_nonneg ξ) _))

/-- Sharp Sobolev-type inclusion `H^{s'}(ℝⁿ) ∩ L¹(ℝⁿ) ⊂ Aˢ(ℝⁿ)` across the full integrable exponent
range `s > -n` (`n ≥ 1`, `s' > s + n / 2`), covering negative exponents `-n < s < 0` as well as
`s ≥ 0`. -/
theorem memFourierWeightSpace_of_weighted_memLp_two_of_gt_neg_dim (hn : 0 < n) {s s' : ℝ}
    (hs : -(n : ℝ) < s) (hss' : s + (n : ℝ) / 2 < s') {f : Euc n → ℂ}
    (hf₁ : Integrable f)
    (hf : MemLp (fun ξ : Euc n ↦ (bracket ξ) ^ s' * ‖𝓕 f ξ‖) 2 volume) :
    MemFourierWeightSpace s f := by
  rw [memFourierWeightSpace_iff]
  have hmeas : AEStronglyMeasurable (fun ξ : Euc n ↦ ‖ξ‖ ^ s * ‖𝓕 f ξ‖) volume :=
    ((continuous_norm.measurable.pow_const s).aestronglyMeasurable).mul
      hf₁.continuous_fourier.norm.aestronglyMeasurable
  have hball : IntegrableOn (fun ξ : Euc n ↦ ‖ξ‖ ^ s * ‖𝓕 f ξ‖)
      (Metric.closedBall (0 : Euc n) 1) volume := by
    refine ((integrableOn_closedBall_norm_rpow hn hs).mul_const (∫ x : Euc n, ‖f x‖)).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with ξ _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _)
      (Real.rpow_nonneg (norm_nonneg ξ) _)
  have hout : IntegrableOn (fun ξ : Euc n ↦ ‖ξ‖ ^ s * ‖𝓕 f ξ‖)
      (Metric.closedBall (0 : Euc n) 1)ᶜ volume := by
    have hprod : Integrable (fun ξ : Euc n ↦
        max 1 ((2 : ℝ) ^ (-s)) * (((bracket ξ) ^ s' * ‖𝓕 f ξ‖) * (bracket ξ) ^ (s - s'))) :=
      (hf.integrable_mul (memLp_two_bracket_rpow hn (by linarith))).const_mul _
    refine hprod.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet.compl] with ξ hξ
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (norm_nonneg _))]
    have hle := norm_rpow_le_const_mul_bracket_rpow_of_one_lt (s := s) hξ
    have hsplit : (bracket ξ) ^ s = (bracket ξ) ^ s' * (bracket ξ) ^ (s - s') := by
      rw [← Real.rpow_add (bracket_pos ξ)]; ring_nf
    calc
      ‖ξ‖ ^ s * ‖𝓕 f ξ‖ ≤ (max 1 ((2 : ℝ) ^ (-s)) * (bracket ξ) ^ s) * ‖𝓕 f ξ‖ :=
            mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = max 1 ((2 : ℝ) ^ (-s)) * (((bracket ξ) ^ s' * ‖𝓕 f ξ‖) * (bracket ξ) ^ (s - s')) := by
            rw [hsplit]; ring
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall (0 : Euc n) 1)]
  exact hball.union hout

/-- Every Schwartz function `f ∈ 𝓢(ℝⁿ, ℂ)` belongs to `Aˢ(ℝⁿ)` for every `s > -n` (`n ≥ 1`),
giving the exact sharp exponent range for homogeneous-weight Schwartz membership. -/
theorem schwartz_memFourierWeightSpace_of_gt_neg_dim (hn : 0 < n) {s : ℝ} (hs : -(n : ℝ) < s)
    (f : 𝓢(Euc n, ℂ)) :
    MemFourierWeightSpace s (f : Euc n → ℂ) := by
  have hf₁ : Integrable (f : Euc n → ℂ) := f.integrable
  rw [memFourierWeightSpace_iff]
  have hmeas : AEStronglyMeasurable (fun ξ : Euc n ↦ ‖ξ‖ ^ s * ‖𝓕 (f : Euc n → ℂ) ξ‖) volume :=
    ((continuous_norm.measurable.pow_const s).aestronglyMeasurable).mul
      hf₁.continuous_fourier.norm.aestronglyMeasurable
  have hball : IntegrableOn (fun ξ : Euc n ↦ ‖ξ‖ ^ s * ‖𝓕 (f : Euc n → ℂ) ξ‖)
      (Metric.closedBall (0 : Euc n) 1) volume := by
    refine ((integrableOn_closedBall_norm_rpow hn hs).mul_const
      (∫ x : Euc n, ‖(f : Euc n → ℂ) x‖)).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with ξ _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _)
      (Real.rpow_nonneg (norm_nonneg ξ) _)
  have hout : IntegrableOn (fun ξ : Euc n ↦ ‖ξ‖ ^ s * ‖𝓕 (f : Euc n → ℂ) ξ‖)
      (Metric.closedBall (0 : Euc n) 1)ᶜ volume := by
    have hpos : Integrable (fun ξ : Euc n ↦ ‖ξ‖ ^ (max s 0) * ‖𝓕 (f : Euc n → ℂ) ξ‖) :=
      (memFourierWeightSpace_iff _ _).mp (schwartz_memFourierWeightSpace (le_max_right s 0) f)
    refine hpos.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet.compl] with ξ hξ
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hξ.le (le_max_left s 0)) (norm_nonneg _)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.closedBall (0 : Euc n) 1)]
  exact hball.union hout

/-- Every smooth compactly supported function `f ∈ C_c^∞(ℝⁿ)` belongs to `Aˢ(ℝⁿ)` for every
`s > -n` (`n ≥ 1`), realizing `C_c^∞(ℝⁿ) ⊂ 𝓢(ℝⁿ) ⊂ Aˢ(ℝⁿ)` across the full locally integrable
range. -/
theorem smooth_compactSupport_memFourierWeightSpace_of_gt_neg_dim (hn : 0 < n) {s : ℝ}
    (hs : -(n : ℝ) < s) {f : Euc n → ℂ}
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f) :
    MemFourierWeightSpace s f := by
  have hsch :=
    schwartz_memFourierWeightSpace_of_gt_neg_dim hn hs (hf_supp.toSchwartzMap hf_smooth)
  have heq : ((hf_supp.toSchwartzMap hf_smooth : 𝓢(Euc n, ℂ)) : Euc n → ℂ) = f := by
    ext x
    simp
  rwa [heq] at hsch

/-- Homogeneous-weight `L²` inclusion `L¹(ℝⁿ) ∩ L²(ℝⁿ) ⊂ A^{-n/2 - ε}(ℝⁿ)` for the exact local
integrability range `0 < ε < n / 2` (`n ≥ 1`). -/
theorem memFourierWeightSpace_neg_half_dim_sub_of_memLp_two (hn : 0 < n) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < (n : ℝ) / 2) {f : Euc n → ℂ}
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume) :
    MemFourierWeightSpace (-(n : ℝ) / 2 - ε) f := by
  have hs : -(n : ℝ) < -(n : ℝ) / 2 - ε := by linarith
  have hss' : (-(n : ℝ) / 2 - ε) + (n : ℝ) / 2 < (0 : ℝ) := by linarith
  have hf0 : MemLp (fun ξ : Euc n ↦ (bracket ξ) ^ (0 : ℝ) * ‖𝓕 f ξ‖) 2 volume := by
    simpa only [Real.rpow_zero, one_mul] using (hf₁.memLp_fourier_two hf₂).norm
  exact memFourierWeightSpace_of_weighted_memLp_two_of_gt_neg_dim hn hs hss' hf₁ hf0

/-- Sharp Bessel-potential Sobolev inclusion `H^{s'}(ℝⁿ) ∩ L¹(ℝⁿ) ⊂ Aˢ(ℝⁿ)` on
`TemperedDistribution.MemSobolev s' 2` for every `n ≥ 1`, `s > -n`, and `s' > s + n / 2`
(allowing both negative and nonnegative `s` and `s'`). -/
theorem memFourierWeightSpace_of_memSobolev_of_gt_neg_dim (hn : 0 < n) {s s' : ℝ}
    (hs : -(n : ℝ) < s) (hss' : s + (n : ℝ) / 2 < s') {f : Euc n → ℂ}
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hf_sob : TemperedDistribution.MemSobolev s' 2
      ((hf₂.toLp f : Lp ℂ 2 (volume : Measure (Euc n))) : 𝓢'(Euc n, ℂ))) :
    MemFourierWeightSpace s f := by
  obtain ⟨u, hu⟩ := TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier.mp hf_sob
  have hF_lp : 𝓕 (hf₂.toLp f : Lp ℂ 2 volume) = (hf₁.memLp_fourier_two hf₂).toLp (𝓕 f) := by
    refine Lp.ext ?_
    exact (hf₁.coeFn_fourier_toLp hf₂).trans (hf₁.memLp_fourier_two hf₂).coeFn_toLp.symm
  let w : Euc n → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (s' / 2)
  have hw_nn (ξ : Euc n) : 0 ≤ w ξ := Real.rpow_nonneg (by positivity) _
  have hw_temp : w.HasTemperateGrowth := by dsimp [w]; fun_prop
  have hw_c_temp : (fun ξ : Euc n ↦ (w ξ : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp hw_temp
  let F : Euc n → ℂ := fun ξ ↦ w ξ • 𝓕 f ξ
  have hF_cont : Continuous F := hw_temp.1.continuous.smul hf₁.continuous_fourier
  have hu_ae : u =ᵐ[volume] F := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq u hF_cont.locallyIntegrable fun φ ↦ ?_
    rw [← hu, Lp.fourier_toTemperedDistribution_eq, hF_lp,
      Lp.smulLeftCLM_toTemperedDistribution_apply hw_c_temp]
    refine integral_congr_ae ?_
    filter_upwards [(hf₁.memLp_fourier_two hf₂).coeFn_toLp] with ξ hξ
    simp only [F, hξ, Complex.real_smul, smul_eq_mul]
  have hF_memLp : MemLp F 2 volume := (Lp.memLp u).ae_eq hu_ae
  have hbr_memLp : MemLp (fun ξ : Euc n ↦ (bracket ξ) ^ s' * ‖𝓕 f ξ‖) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun ξ : Euc n ↦ (bracket ξ) ^ s' * ‖𝓕 f ξ‖) volume :=
      ((continuous_bracket.rpow_const fun ξ ↦ Or.inl (bracket_pos ξ).ne').mul
        hf₁.continuous_fourier.norm).aestronglyMeasurable
    refine (hF_memLp.norm.const_mul (max 1 (Real.sqrt 2 ^ s'))).mono' hmeas (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (bracket_nonneg ξ) _) (norm_nonneg _))]
    have hpow : (bracket ξ) ^ s' ≤ max 1 (Real.sqrt 2 ^ s') * w ξ := by
      by_cases hs' : 0 ≤ s'
      · have h1 : bracket ξ ≤ Real.sqrt 2 * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
          have hsq : (1 + ‖ξ‖) ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ 2) := by nlinarith [sq_nonneg (‖ξ‖ - 1)]
          have hsr := Real.sqrt_le_sqrt hsq
          rw [← bracket_def, Real.sqrt_sq (bracket_nonneg ξ), Real.sqrt_mul zero_le_two] at hsr
          rwa [← Real.sqrt_eq_rpow]
        have hp := Real.rpow_le_rpow (bracket_nonneg ξ) h1 hs'
        rw [Real.mul_rpow (Real.sqrt_nonneg 2) (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * s' = s' / 2 by ring] at hp
        exact hp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw_nn ξ))
      · push Not at hs'
        have h1 : (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) ≤ bracket ξ := by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (bracket_nonneg ξ)]
          exact Real.sqrt_le_sqrt (by rw [bracket_def]; nlinarith [norm_nonneg ξ])
        have hp := Real.rpow_le_rpow_of_nonpos (by positivity) h1 hs'.le
        rw [← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * s' = s' / 2 by ring] at hp
        calc
          (bracket ξ) ^ s' ≤ 1 * w ξ := by rw [one_mul]; exact hp
          _ ≤ max 1 (Real.sqrt 2 ^ s') * w ξ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (hw_nn ξ)
    have hFnorm : ‖F ξ‖ = w ξ * ‖𝓕 f ξ‖ := by
      rw [show F ξ = w ξ • 𝓕 f ξ from rfl, norm_smul, Real.norm_of_nonneg (hw_nn ξ)]
    calc
      (bracket ξ) ^ s' * ‖𝓕 f ξ‖ ≤ (max 1 (Real.sqrt 2 ^ s') * w ξ) * ‖𝓕 f ξ‖ :=
            mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = max 1 (Real.sqrt 2 ^ s') * ‖F ξ‖ := by rw [hFnorm]; ring
  exact memFourierWeightSpace_of_weighted_memLp_two_of_gt_neg_dim hn hs hss' hf₁ hbr_memLp

/-- Direct Sobolev inclusion `H^{s'}(ℝⁿ) ⊂ Aˢ(ℝⁿ)` on Mathlib's Bessel-potential Sobolev space
`TemperedDistribution.MemSobolev s' 2` for `n ≥ 1`, `s ≥ 0`, and `s' > s + n / 2`: any
`f ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)` lying in `H^{s'}(ℝⁿ)` belongs to `Aˢ(ℝⁿ)`. -/
theorem memFourierWeightSpace_of_memSobolev (hn : 0 < n) {s s' : ℝ}
    (hs : 0 ≤ s) (hss' : s + (n : ℝ) / 2 < s') {f : Euc n → ℂ}
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hf_sob : TemperedDistribution.MemSobolev s' 2
      ((hf₂.toLp f : Lp ℂ 2 (volume : Measure (Euc n))) : 𝓢'(Euc n, ℂ))) :
    MemFourierWeightSpace s f :=
  memFourierWeightSpace_of_memSobolev_of_gt_neg_dim hn
    (by linarith [show (0 : ℝ) < n from Nat.cast_pos.mpr hn]) hss' hf₁ hf₂ hf_sob

/-- Sobolev inclusion `H^{s'}(ℝⁿ) ⊂ Aˢ(ℝⁿ) ∩ C(ℝⁿ)` using Mathlib's
`TemperedDistribution.MemSobolev s' 2` for `n ≥ 1`, `s ≥ 0`, and `s' > s + n / 2`. -/
theorem exists_continuous_ae_eq_of_memSobolev (hn : 0 < n) {s s' : ℝ}
    (hs : 0 ≤ s) (hss' : s + (n : ℝ) / 2 < s') {f : Euc n → ℂ}
    (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume)
    (hf_sob : TemperedDistribution.MemSobolev s' 2
      ((hf₂.toLp f : Lp ℂ 2 (volume : Measure (Euc n))) : 𝓢'(Euc n, ℂ))) :
    MemFourierWeightSpace s f ∧ ∃ g : Euc n → ℂ, Continuous g ∧ f =ᵐ[volume] g := by
  have hAs : MemFourierWeightSpace s f :=
    memFourierWeightSpace_of_memSobolev hn hs hss' hf₁ hf₂ hf_sob
  have hA0 : MemFourierWeightSpace 0 f := memFourierWeightSpace_zero_of_integrable hs hf₁ hAs
  have hFint : Integrable (𝓕 f) := by
    rw [memFourierWeightSpace_iff] at hA0
    have hnorm : Integrable (fun ξ : Euc n ↦ ‖𝓕 f ξ‖) := by
      simpa only [Real.rpow_zero, one_mul] using hA0
    exact hnorm.mono' hf₁.continuous_fourier.aestronglyMeasurable (.of_forall fun _ ↦ le_rfl)
  exact ⟨hAs, 𝓕⁻ (𝓕 f), hFint.continuous_fourierInv, ae_eq_fourierInv_fourier hf₁ hFint⟩

end FourierWeightSpaceInclusions

end Papers.arxiv_2512_23342
