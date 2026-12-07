module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifeng Zhang, Peng Ding, Wen Zhou, Haonan
   Wang, "With random regressors, least squares inference is robust to correlated errors with
   unknown correlation structure", arXiv:2410.05567, https://arxiv.org/abs/2410.05567v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05567.LinearRegression
public import Papers.arxiv_2410_05567.PowerCondBounds
public import Papers.arxiv_2410_05567.PowerTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2410_05567.BerryEsseenTools
import Papers.arxiv_2410_05567.Coverage
import Papers.arxiv_2410_05567.SelfNormalized
import Papers.arxiv_2410_05567.SubgaussianMatrix
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Local Power Approximation under Random Regressors and Correlated Errors (Theorem 3.1)

Formalizes **Theorem 3.1** (`power_approx_bound`) from
`ArxivVersionFinal.tex` (`arXiv:2410.05567v1`, Section 3 and
Supplementary Materials Section C).

## Main declarations

- `power_approx_bound`: **Theorem 3.1**, uniform power approximation
  $|\mathbb{P}(L_j^{-1}\widehat{\beta}_j > z_\alpha) - \pi(h, V)| \le C \lambda_{\min}^{-3/2}(V)
  \max(d, \log n) \sqrt{\log n / n}$ for all $h \ge 0$ and $j \in \{0, \dots, d_n - 1\}$.

## Source correspondence

From `ArxivVersionFinal.tex` (`arXiv:2410.05567v1`):
- Lines 778--806 (`\label{theorem: power}`, Theorem 3.1).
- Lines 2977--3014 (Proof of Theorem 3.1).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05567

local instance instNonUnitalCFCMatrixPower {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  open scoped Matrix.Norms.L2Operator in
  infer_instance

section Theorem31

private lemma measurable_olsTStat_Z_w {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Z : Ω → Matrix (Fin n) (Fin d) ℝ} {w : Ω → Fin n → ℝ}
    (hZ : Measurable Z) (hw : Measurable w)
    (SigmaX : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (β : Fin d → ℝ) (j : Fin d) :
    Measurable (fun ω ↦ olsTStat (Z ω * CFC.sqrt SigmaX)
      ((Z ω * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ w ω)) β j) := by
  have hm : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      olsTestStat (p.1 * CFC.sqrt SigmaX)
        ((p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) j -
      β j / olsStdErr (p.1 * CFC.sqrt SigmaX)
        ((p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) j) :=
    (measurable_olsTestStat_Zw SigmaX V σ β j).sub
      (measurable_const.div (measurable_olsStdErr_Zw SigmaX V σ β j))
  rw [show (fun ω ↦ olsTStat (Z ω * CFC.sqrt SigmaX)
        ((Z ω * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ w ω)) β j) =
      (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
        olsTestStat (p.1 * CFC.sqrt SigmaX)
          ((p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) j -
        β j / olsStdErr (p.1 * CFC.sqrt SigmaX)
          ((p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) j) ∘
      (fun ω ↦ (Z ω, w ω)) from funext fun ω ↦ by
    simp only [Function.comp_apply, olsTStat_def, olsTestStat_def, sub_div]]
  exact hm.comp (hZ.prodMk hw)

private lemma integrability_power_framework_terms {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} [NeZero n] (hn : n₀ ≤ n) (β : Fin (d n) → ℝ) (j : Fin (d n))
    (zα h_alt η₁ η₂ : ℝ) (hh : 0 ≤ h_alt) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) :
    let E_prop := propWEvent (V n) (σ n) K_w K_z V_lo V_up
      ((h.V_posDef n hn).isHermitian.minEigenvalue)
    Integrable (fun ω' ↦ E_prop.indicator (fun w₀ ↦
      (P n).real {ω | Z n ω ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt η₁ w₀} +
      (P n).real {ω | Z n ω ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j η₂ w₀} +
      condBerryEsseenSup (P n) (SigmaX n) (V n) (σ n) (Z n) j w₀ +
      gammaPowerTerm (V n) zα h_alt η₁ η₂ w₀) (w n ω')) (P n) := by
  dsimp only
  have : IsProbabilityMeasure (P n) := h.prob n hn
  set E_prop := propWEvent (V n) (σ n) K_w K_z V_lo V_up
    ((h.V_posDef n hn).isHermitian.minEigenvalue)
  have hE_prop := measurableSet_propWEvent (V n) (σ n) K_w K_z V_lo V_up
    ((h.V_posDef n hn).isHermitian.minEigenvalue)
  have hδ_meas : Measurable (fun w₀ : Fin n → ℝ ↦ errorQuadStat (V n) w₀) := by
    simp only [errorQuadStat_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i : Measurable fun w₀ : Fin n → ℝ ↦ w₀ i).mul
        (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
          (measurable_pi_apply k : Measurable fun w₀ : Fin n → ℝ ↦ w₀ k))).div_const _
  have hZ := h.Z_meas n hn
  have hE1_prod : MeasurableSet {p : Matrix (Fin n) (Fin (d n)) ℝ × (Fin n → ℝ) |
      p.1 ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt η₁ p.2} :=
    measurableSet_le (measurable_const.mul
        (measurable_const.div (hδ_meas.comp measurable_snd).sqrt))
      (continuous_abs.measurable.comp ((measurable_const.div
        (measurable_olsStdErr_Zw (SigmaX n) (V n) (σ n) β j)).sub
        (measurable_const.div (hδ_meas.comp measurable_snd).sqrt)))
  have hp1_meas : Measurable (fun w₀ ↦
      (P n).real {ω | Z n ω ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt η₁ w₀}) :=
    (prob_indep_fubini_eq_integral hZ measurable_const (indepFun_const_right (Z n) 0) hE1_prod).2
  have hv_m : Measurable (fun w₀ : Fin n → ℝ ↦
      selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ w₀))) := by
    refine Measurable.of_eval fun i ↦ ?_
    have hSw : Measurable (fun w₀ : Fin n → ℝ ↦ σ n • (CFC.sqrt (V n) *ᵥ w₀)) := by
      refine Measurable.of_eval fun k ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_const.mul (measurable_pi_apply l))
    simp only [selfNormErrorVec_def, Pi.smul_apply, smul_eq_mul]
    exact (((continuous_norm.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))).measurable.inv).comp hSw).mul
      ((measurable_pi_apply i).comp hSw)
  have hS_meas : Measurable (fun p : Matrix (Fin n) (Fin (d n)) ℝ × (Fin n → ℝ) ↦
      unitCovariateDir (SigmaX n) j ⬝ᵥ
        (p.1ᵀ *ᵥ selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ p.2)))) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    refine Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_fst.eval_matrix.mul ((measurable_pi_apply i).comp (hv_m.comp measurable_snd)))
  have hT_meas : Measurable (fun p : Matrix (Fin n) (Fin (d n)) ℝ × (Fin n → ℝ) ↦
      olsTStat (p.1 * CFC.sqrt (SigmaX n))
        ((p.1 * CFC.sqrt (SigmaX n)) *ᵥ β + σ n • (CFC.sqrt (V n) *ᵥ p.2)) β j) := by
    rw [show (fun p : Matrix (Fin n) (Fin (d n)) ℝ × (Fin n → ℝ) ↦
          olsTStat (p.1 * CFC.sqrt (SigmaX n))
            ((p.1 * CFC.sqrt (SigmaX n)) *ᵥ β + σ n • (CFC.sqrt (V n) *ᵥ p.2)) β j) =
        fun p ↦ olsTestStat (p.1 * CFC.sqrt (SigmaX n))
            ((p.1 * CFC.sqrt (SigmaX n)) *ᵥ β + σ n • (CFC.sqrt (V n) *ᵥ p.2)) j -
          β j / olsStdErr (p.1 * CFC.sqrt (SigmaX n))
            ((p.1 * CFC.sqrt (SigmaX n)) *ᵥ β + σ n • (CFC.sqrt (V n) *ᵥ p.2)) j from
        funext fun p ↦ by
      simp only [olsTStat_def, olsTestStat_def, sub_div]]
    exact (measurable_olsTestStat_Zw (SigmaX n) (V n) (σ n) β j).sub
      (measurable_const.div (measurable_olsStdErr_Zw (SigmaX n) (V n) (σ n) β j))
  have hE2_prod : MeasurableSet {p : Matrix (Fin n) (Fin (d n)) ℝ × (Fin n → ℝ) |
      p.1 ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j η₂ p.2} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hT_meas.sub hS_meas))
  have hp2_meas : Measurable (fun w₀ ↦
      (P n).real {ω | Z n ω ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j η₂ w₀}) :=
    (prob_indep_fubini_eq_integral hZ measurable_const (indepFun_const_right (Z n) 0) hE2_prod).2
  have hΔ_meas := measurable_condBerryEsseenSup (P n) (SigmaX n) (V n) (σ n) hZ j
  have hΓ_meas : Measurable (gammaPowerTerm (V n) zα h_alt η₁ η₂) := by
    have hms : Measurable (fun w₀ : Fin n → ℝ ↦ h_alt / Real.sqrt (errorQuadStat (V n) w₀)) :=
      measurable_const.div hδ_meas.sqrt
    exact (continuous_stdNormalTail.measurable.comp
      (((measurable_const.sub hms).sub (measurable_const.mul hms)).sub measurable_const)).sub
      (continuous_stdNormalTail.measurable.comp
        (((measurable_const.sub hms).add (measurable_const.mul hms)).add measurable_const))
  let R : (Fin n → ℝ) → ℝ := fun w₀ ↦
    (P n).real {ω | Z n ω ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt η₁ w₀} +
    (P n).real {ω | Z n ω ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j η₂ w₀} +
    condBerryEsseenSup (P n) (SigmaX n) (V n) (σ n) (Z n) j w₀ +
    gammaPowerTerm (V n) zα h_alt η₁ η₂ w₀
  have hR_meas : Measurable R := ((hp1_meas.add hp2_meas).add hΔ_meas).add hΓ_meas
  refine Integrable.of_bound
    ((Measurable.indicator hR_meas hE_prop).comp (h.w_meas n hn)).aestronglyMeasurable 5
    (ae_of_all _ fun ω' ↦ ?_)
  by_cases hmem : w n ω' ∈ E_prop
  · rw [Set.indicator_of_mem hmem]
    have hΔ := condBerryEsseenSup_bounds (P n) (SigmaX n) (V n) (σ n) (Z n) j (w n ω')
    have hs0 : 0 ≤ h_alt / Real.sqrt (errorQuadStat (V n) (w n ω')) :=
      div_nonneg hh (Real.sqrt_nonneg _)
    have hΓ1 : gammaPowerTerm (V n) zα h_alt η₁ η₂ (w n ω') ≤ 1 := by
      rw [gammaPowerTerm_def]
      linarith [stdNormalTail_le_one (zα - h_alt / Real.sqrt (errorQuadStat (V n) (w n ω')) -
          η₁ * (h_alt / Real.sqrt (errorQuadStat (V n) (w n ω'))) - η₂),
        stdNormalTail_nonneg (zα - h_alt / Real.sqrt (errorQuadStat (V n) (w n ω')) +
          η₁ * (h_alt / Real.sqrt (errorQuadStat (V n) (w n ω'))) + η₂)]
    have hp1_1 : (P n).real {ω | Z n ω ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt η₁
        (w n ω')} ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans (by rw [probReal_univ])
    have hp2_1 : (P n).real {ω | Z n ω ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j η₂
        (w n ω')} ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans (by rw [probReal_univ])
    have hp1_0 : 0 ≤ (P n).real {ω | Z n ω ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt
        η₁ (w n ω')} := measureReal_nonneg
    have hp2_0 : 0 ≤ (P n).real {ω | Z n ω ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j η₂
        (w n ω')} := measureReal_nonneg
    have hΓ0 : 0 ≤ gammaPowerTerm (V n) zα h_alt η₁ η₂ (w n ω') := by
      rw [gammaPowerTerm_def]
      exact sub_nonneg.mpr (antitone_stdNormalTail (by nlinarith [mul_nonneg hη₁ hs0]))
    rw [Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [Set.indicator_of_notMem hmem, norm_zero]
    norm_num

private lemma log_bounds_of_three_le {n : ℕ} (hn3 : 3 ≤ n) :
    (0 : ℝ) < n ∧ 0 < Real.sqrt n ∧ 1 ≤ Real.log n ∧ 0 ≤ Real.log n ∧
      1 ≤ Real.sqrt (Real.log n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog_ge : 1 ≤ Real.log n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hexp : Real.exp 1 ≤ n := le_trans (by linarith [Real.exp_one_lt_d9]) h3
    simpa [Real.log_exp] using (Real.log_le_log_iff (Real.exp_pos 1) hn_pos).2 hexp
  have hlog_nn : 0 ≤ Real.log n := zero_le_one.trans hlog_ge
  exact ⟨hn_pos, hsn_pos, hlog_ge, hlog_nn, Real.one_le_sqrt.mpr hlog_ge⟩

private lemma power_gamma_rate_bound {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} [NeZero n] (hn_n₀ : n₀ ≤ n) (hn3 : 3 ≤ n)
    {w₀ : Fin n → ℝ} {C₆ : ℝ} (hC₆_pos : 0 < C₆) {zα h_alt : ℝ}
    (hs22 : gammaPowerTerm (V n) zα h_alt (propPowerEta1 K_w K_z n (d n))
        (propPowerEta2 K_w K_z n (d n)) w₀ ≤
      Real.sqrt (2 / π) *
        (2 * Real.sqrt 2 / Real.sqrt ((h.V_posDef n hn_n₀).isHermitian.minEigenvalue) *
          Real.sqrt (1 + propWGamma n K_w K_z ^ 2) *
          (zα + Real.sqrt (Real.log n) + C₆ * max (Real.sqrt (d n)) (propWGamma n K_w K_z)) *
          propPowerEta1 K_w K_z n (d n) + propPowerEta2 K_w K_z n (d n))) :
    let C_tilde := matSingValConst K_z
    let c₅ := propWC5 K_w K_z
    let C_e2 := propPowerEta2Const K_z
    let lamMin := (h.V_posDef n hn_n₀).isHermitian.minEigenvalue
    let C_gamma : ℝ := Real.sqrt (2 / π) *
      (2 * Real.sqrt 2 * Real.sqrt (1 + c₅) *
        (max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) * ((C_tilde + 4) * max 1 (Real.sqrt c₅)) +
        C_e2 * max 1 c₅)
    gammaPowerTerm (V n) zα h_alt (propPowerEta1 K_w K_z n (d n))
        (propPowerEta2 K_w K_z n (d n)) w₀ ≤
      C_gamma * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
        Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by
  dsimp only
  set C_tilde := matSingValConst K_z
  set c₅ := propWC5 K_w K_z
  set C_e2 := propPowerEta2Const K_z
  set γ := propWGamma n K_w K_z
  set η₁ := propPowerEta1 K_w K_z n (d n)
  set η₂ := propPowerEta2 K_w K_z n (d n)
  set lamMin := (h.V_posDef n hn_n₀).isHermitian.minEigenvalue
  have hCt_pos : 0 < C_tilde := matSingValConst_pos K_z
  have hc₅_pos : 0 < c₅ := propWC5_pos K_w K_z
  have hCe2_pos : 0 < C_e2 := propPowerEta2Const_pos K_z
  obtain ⟨hn_pos, hsn_pos, hlog_ge, hlog_nn, hslog_ge⟩ := log_bounds_of_three_le hn3
  have hmax_ge_one : 1 ≤ max (d n : ℝ) (Real.log n) := le_max_of_le_right hlog_ge
  have hlam_pos : 0 < lamMin := (h.V_posDef n hn_n₀).minEigenvalue_pos
  have hlam_le_one : lamMin ≤ 1 := h.minEigenvalue_V_le_one hn_n₀
  have hlam32_ge_one : 1 ≤ lamMin ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.one_rpow (-(3 / 2 : ℝ))]
    exact Real.rpow_le_rpow_of_nonpos hlam_pos hlam_le_one (by norm_num)
  have hlam12_le_32 : lamMin ^ (-(1 / 2 : ℝ)) ≤ lamMin ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam_le_one (by norm_num)
  have hs22' : gammaPowerTerm (V n) zα h_alt η₁ η₂ w₀ ≤
      Real.sqrt (2 / π) * (2 * Real.sqrt 2 / Real.sqrt lamMin * Real.sqrt (1 + γ ^ 2) *
        (max zα 0 + Real.sqrt (Real.log n) + C₆ * max (Real.sqrt (d n)) γ) * η₁ + η₂) := by
    have hA_nn : 0 ≤ 2 * Real.sqrt 2 / Real.sqrt lamMin * Real.sqrt (1 + γ ^ 2) := by positivity
    have hη₁_nn : 0 ≤ η₁ := propPowerEta1_nonneg K_w K_z n (d n)
    refine hs22.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hA_nn) hη₁_nn) le_rfl)
      (Real.sqrt_nonneg _))
    linarith [le_max_left zα (0 : ℝ)]
  set M_dl := max (d n : ℝ) (Real.log n)
  have hM_dl_pos : 0 < M_dl := lt_of_lt_of_le zero_lt_one hmax_ge_one
  have hm_le : max (Real.sqrt (d n)) γ ≤ max 1 (Real.sqrt c₅) * Real.sqrt M_dl := by
    refine max_le ?_ ?_
    · exact (Real.sqrt_le_sqrt (le_max_left _ _)).trans
        (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_left _ _))
    · rw [show γ = Real.sqrt c₅ * Real.sqrt (Real.log n) from Real.sqrt_mul hc₅_pos.le (Real.log n)]
      exact mul_le_mul (le_max_right _ _) (Real.sqrt_le_sqrt (le_max_right _ _))
        (Real.sqrt_nonneg _) (by positivity)
  have h1_γ : Real.sqrt (1 + γ ^ 2) ≤ Real.sqrt (1 + c₅) * Real.sqrt (Real.log n) := by
    have hγ2 : γ ^ 2 = c₅ * Real.log n := Real.sq_sqrt (mul_nonneg hc₅_pos.le hlog_nn)
    rw [hγ2]
    have hle : 1 + c₅ * Real.log n ≤ (1 + c₅) * Real.log n := by linarith only [hlog_ge]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_mul (by positivity) _)
  have hlin : max zα 0 + Real.sqrt (Real.log n) + C₆ * max (Real.sqrt (d n)) γ ≤
      (max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) * Real.sqrt M_dl := by
    have hs1 : 1 ≤ Real.sqrt M_dl := Real.one_le_sqrt.mpr hmax_ge_one
    have hza_le : max zα 0 ≤ max zα 0 * Real.sqrt M_dl :=
      le_mul_of_one_le_right (le_max_right _ _) hs1
    have hlg_le : Real.sqrt (Real.log n) ≤ Real.sqrt M_dl :=
      Real.sqrt_le_sqrt (le_max_right _ _)
    have hC6_m : C₆ * max (Real.sqrt (d n)) γ ≤ C₆ * (max 1 (Real.sqrt c₅) * Real.sqrt M_dl) :=
      mul_le_mul_of_nonneg_left hm_le hC₆_pos.le
    linarith only [hza_le, hlg_le, hC6_m,
      show (max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) * Real.sqrt M_dl =
        max zα 0 * Real.sqrt M_dl + Real.sqrt M_dl +
          C₆ * (max 1 (Real.sqrt c₅) * Real.sqrt M_dl) by ring]
  have hη₁_bd : η₁ ≤
      (C_tilde + 4) * max 1 (Real.sqrt c₅) * Real.sqrt M_dl * (Real.sqrt n)⁻¹ := by
    dsimp only [η₁]
    rw [propPowerEta1_def, div_eq_mul_inv]
    calc
      (C_tilde + 4) * max (Real.sqrt (d n)) γ * (Real.sqrt n)⁻¹
          ≤ (C_tilde + 4) * (max 1 (Real.sqrt c₅) * Real.sqrt M_dl) * (Real.sqrt n)⁻¹ := by
            gcongr
      _ = (C_tilde + 4) * max 1 (Real.sqrt c₅) * Real.sqrt M_dl * (Real.sqrt n)⁻¹ := by ring
  have hη₂_bd : η₂ ≤ C_e2 * max 1 c₅ * M_dl * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by
    dsimp only [η₂]
    rw [propPowerEta2_def]
    have hγ2 : γ ^ 2 = c₅ * Real.log n := Real.sq_sqrt (mul_nonneg hc₅_pos.le hlog_nn)
    have hmax2 : max (d n : ℝ) (γ ^ 2) ≤ max 1 c₅ * M_dl := by
      rw [hγ2]
      refine max_le ?_ ?_
      · exact (le_max_left (d n : ℝ) (Real.log n)).trans
          (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
      · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hlog_nn (by positivity)
    have h1 : C_e2 * max (d n : ℝ) (γ ^ 2) / Real.sqrt n ≤
        C_e2 * max 1 c₅ * M_dl * (Real.sqrt n)⁻¹ := by
      rw [div_eq_mul_inv]
      calc
        C_e2 * max (d n : ℝ) (γ ^ 2) * (Real.sqrt n)⁻¹
            ≤ C_e2 * (max 1 c₅ * M_dl) * (Real.sqrt n)⁻¹ := by gcongr
        _ = C_e2 * max 1 c₅ * M_dl * (Real.sqrt n)⁻¹ := by ring
    refine h1.trans ?_
    have hmul := mul_le_mul_of_nonneg_left hslog_ge (by positivity : 0 ≤ C_e2 * max 1 c₅ * M_dl)
    rw [mul_one] at hmul
    exact mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hsn_pos.le)
  have hlam_inv_sq : (Real.sqrt lamMin)⁻¹ ≤ lamMin ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hlam_pos.le]
  have hpart1 : 2 * Real.sqrt 2 / Real.sqrt lamMin * Real.sqrt (1 + γ ^ 2) *
      (max zα 0 + Real.sqrt (Real.log n) + C₆ * max (Real.sqrt (d n)) γ) * η₁ ≤
      lamMin ^ (-(3 / 2 : ℝ)) * (2 * Real.sqrt 2 * Real.sqrt (1 + c₅) *
        (max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) * ((C_tilde + 4) * max 1 (Real.sqrt c₅))) *
        M_dl * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by
    have hm_nn : 0 ≤ max (Real.sqrt (d n)) γ := le_max_of_le_left (Real.sqrt_nonneg _)
    have hsum_nn : 0 ≤ max zα 0 + Real.sqrt (Real.log n) + C₆ * max (Real.sqrt (d n)) γ := by
      positivity [le_max_right zα (0 : ℝ)]
    have hfac_nn : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt (1 + c₅) *
        (max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) *
        ((C_tilde + 4) * max 1 (Real.sqrt c₅)) *
        (Real.sqrt M_dl * Real.sqrt M_dl) * Real.sqrt (Real.log n) *
        (Real.sqrt n)⁻¹ := by positivity [le_max_right zα (0 : ℝ)]
    have h1 : 2 * Real.sqrt 2 / Real.sqrt lamMin * Real.sqrt (1 + γ ^ 2) *
        (max zα 0 + Real.sqrt (Real.log n) + C₆ * max (Real.sqrt (d n)) γ) * η₁ ≤
        2 * Real.sqrt 2 * lamMin ^ (-(1 / 2 : ℝ)) *
          (Real.sqrt (1 + c₅) * Real.sqrt (Real.log n)) *
          ((max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) * Real.sqrt M_dl) *
          ((C_tilde + 4) * max 1 (Real.sqrt c₅) * Real.sqrt M_dl * (Real.sqrt n)⁻¹) := by
      rw [div_eq_mul_inv]
      refine mul_le_mul (mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left hlam_inv_sq (by positivity))
        h1_γ (Real.sqrt_nonneg _) (by positivity))
        hlin hsum_nn (by positivity))
        hη₁_bd (propPowerEta1_nonneg _ _ _ _) (by positivity [le_max_right zα (0 : ℝ)])
    calc
      2 * Real.sqrt 2 / Real.sqrt lamMin * Real.sqrt (1 + γ ^ 2) *
          (max zα 0 + Real.sqrt (Real.log n) + C₆ * max (Real.sqrt (d n)) γ) * η₁
          ≤ 2 * Real.sqrt 2 * lamMin ^ (-(1 / 2 : ℝ)) *
              (Real.sqrt (1 + c₅) * Real.sqrt (Real.log n)) *
              ((max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) * Real.sqrt M_dl) *
              ((C_tilde + 4) * max 1 (Real.sqrt c₅) * Real.sqrt M_dl * (Real.sqrt n)⁻¹) := h1
      _ = lamMin ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt 2 * Real.sqrt (1 + c₅) *
            (max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) *
            ((C_tilde + 4) * max 1 (Real.sqrt c₅)) *
            (Real.sqrt M_dl * Real.sqrt M_dl) * Real.sqrt (Real.log n) *
            (Real.sqrt n)⁻¹) := by ring
      _ ≤ lamMin ^ (-(3 / 2 : ℝ)) * (2 * Real.sqrt 2 * Real.sqrt (1 + c₅) *
            (max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) *
            ((C_tilde + 4) * max 1 (Real.sqrt c₅)) *
            (Real.sqrt M_dl * Real.sqrt M_dl) * Real.sqrt (Real.log n) *
            (Real.sqrt n)⁻¹) := mul_le_mul_of_nonneg_right hlam12_le_32 hfac_nn
      _ = lamMin ^ (-(3 / 2 : ℝ)) * (2 * Real.sqrt 2 * Real.sqrt (1 + c₅) *
            (max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) *
              ((C_tilde + 4) * max 1 (Real.sqrt c₅))) *
            M_dl * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by
            rw [Real.mul_self_sqrt hM_dl_pos.le]; ring
  have hpart2 : η₂ ≤ lamMin ^ (-(3 / 2 : ℝ)) * (C_e2 * max 1 c₅) * M_dl *
      Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by
    refine hη₂_bd.trans ?_
    have h1 : C_e2 * max 1 c₅ ≤ lamMin ^ (-(3 / 2 : ℝ)) * (C_e2 * max 1 c₅) := by
      simpa [one_mul] using
        mul_le_mul_of_nonneg_right hlam32_ge_one (by positivity : 0 ≤ C_e2 * max 1 c₅)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 hM_dl_pos.le) (Real.sqrt_nonneg _))
      (inv_nonneg.mpr hsn_pos.le)
  refine hs22'.trans ?_
  have hcomb := add_le_add hpart1 hpart2
  calc
    Real.sqrt (2 / π) * (2 * Real.sqrt 2 / Real.sqrt lamMin * Real.sqrt (1 + γ ^ 2) *
        (max zα 0 + Real.sqrt (Real.log n) + C₆ * max (Real.sqrt (d n)) γ) * η₁ + η₂)
        ≤ Real.sqrt (2 / π) * ((lamMin ^ (-(3 / 2 : ℝ)) *
            (2 * Real.sqrt 2 * Real.sqrt (1 + c₅) *
            (max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) *
              ((C_tilde + 4) * max 1 (Real.sqrt c₅))) *
            M_dl * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹) +
            (lamMin ^ (-(3 / 2 : ℝ)) * (C_e2 * max 1 c₅) * M_dl *
              Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹)) :=
          mul_le_mul_of_nonneg_left hcomb (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 / π) * (2 * Real.sqrt 2 * Real.sqrt (1 + c₅) *
          (max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) * ((C_tilde + 4) * max 1 (Real.sqrt c₅)) +
          C_e2 * max 1 c₅) * lamMin ^ (-(3 / 2 : ℝ)) * M_dl *
          Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by ring

private lemma power_approx_bound_pos {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    (zα : ℝ) {C₆ : ℝ} (hC₆_pos : 0 < C₆) {n : ℕ} [NeZero n] (hn_n₀ : n₀ ≤ n) (hn3 : 3 ≤ n)
    (hn_exp : Real.exp (1 / propWC5 K_w K_z) < (n : ℝ))
    (j : Fin (d n)) {h_alt : ℝ} (hh_pos : 0 < h_alt) (β : Fin (d n) → ℝ)
    (hs20_n : ∀ {w₀ : Fin n → ℝ},
      w₀ ∈ propWEvent (V n) (σ n) K_w K_z V_lo V_up
        ((h.V_posDef n hn_n₀).isHermitian.minEigenvalue) →
      (P n).real {ω | Z n ω ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt
          (propPowerEta1 K_w K_z n (d n)) w₀} ≤ 5 / Real.sqrt n ∧
        (P n).real {ω | Z n ω ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j
          (propPowerEta2 K_w K_z n (d n)) w₀} ≤ 5 / Real.sqrt n)
    (hs22_n : ∀ {w₀ : Fin n → ℝ},
      (n : ℝ) / 2 < w₀ ⬝ᵥ w₀ →
      w₀ ⬝ᵥ (V n *ᵥ w₀) - (n : ℝ) < propWGamma n K_w K_z ^ 2 * (n : ℝ) →
      gammaPowerTerm (V n) zα h_alt (propPowerEta1 K_w K_z n (d n))
          (propPowerEta2 K_w K_z n (d n)) w₀ ≤
        Real.sqrt (2 / π) *
          (2 * Real.sqrt 2 / Real.sqrt ((h.V_posDef n hn_n₀).isHermitian.minEigenvalue) *
            Real.sqrt (1 + propWGamma n K_w K_z ^ 2) *
            (zα + Real.sqrt (Real.log n) + C₆ * max (Real.sqrt (d n)) (propWGamma n K_w K_z)) *
            propPowerEta1 K_w K_z n (d n) + propPowerEta2 K_w K_z n (d n))) :
    let C_tilde := matSingValConst K_z
    let c₅ := propWC5 K_w K_z
    let C_e2 := propPowerEta2Const K_z
    let C_del := condBerryEsseenPowerConst K_w K_z V_lo V_up
    let C_gamma : ℝ := Real.sqrt (2 / π) *
      (2 * Real.sqrt 2 * Real.sqrt (1 + c₅) *
        (max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) * ((C_tilde + 4) * max 1 (Real.sqrt c₅)) +
        C_e2 * max 1 c₅)
    let lamMin := (h.V_posDef n hn_n₀).isHermitian.minEigenvalue
    let X := fun ω ↦ Z n ω * CFC.sqrt (SigmaX n)
    let ε := fun ω ↦ σ n • (CFC.sqrt (V n) *ᵥ w n ω)
    let y := fun ω ↦ X ω *ᵥ β + ε ω
    (|(P n).real {ω | zα < olsTestStat (X ω) (y ω) j} - localPower h_alt zα (P n) (V n) (w n)| ≤
      (2 * (wConstE1 K_w)⁻¹ + 22 + C_del + C_gamma) * lamMin ^ (-(3 / 2 : ℝ)) *
        max (d n : ℝ) (Real.log n) * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹) := by
  dsimp only
  have : NeZero (d n) := ⟨(h.d_pos n hn_n₀).ne'⟩
  have : IsProbabilityMeasure (P n) := h.prob n hn_n₀
  set C_tilde := matSingValConst K_z
  set c₅ := propWC5 K_w K_z
  set C_e2 := propPowerEta2Const K_z
  set C_del := condBerryEsseenPowerConst K_w K_z V_lo V_up
  let C_gamma : ℝ := Real.sqrt (2 / π) *
    (2 * Real.sqrt 2 * Real.sqrt (1 + c₅) *
      (max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) * ((C_tilde + 4) * max 1 (Real.sqrt c₅)) +
      C_e2 * max 1 c₅)
  set lamMin := (h.V_posDef n hn_n₀).isHermitian.minEigenvalue
  set η₁ := propPowerEta1 K_w K_z n (d n)
  set η₂ := propPowerEta2 K_w K_z n (d n)
  have hc4_pos : 0 < wConstE1 K_w := wConstE1_pos K_w
  have hCdel_pos : 0 < C_del :=
    condBerryEsseenPowerConst_pos h.K_w_pos h.K_z_pos h.V_lo_pos h.V_up_pos
  have hCt_pos : 0 < C_tilde := matSingValConst_pos K_z
  have hc₅_pos : 0 < c₅ := propWC5_pos K_w K_z
  have hCe2_pos : 0 < C_e2 := propPowerEta2Const_pos K_z
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hn_pos, hsn_pos, hlog_ge, _, hslog_ge⟩ := log_bounds_of_three_le hn3
  have hmax_ge_one : 1 ≤ max (d n : ℝ) (Real.log n) := le_max_of_le_right hlog_ge
  have hlam_pos : 0 < lamMin := (h.V_posDef n hn_n₀).minEigenvalue_pos
  have hlam_le_one : lamMin ≤ 1 := h.minEigenvalue_V_le_one hn_n₀
  have hlam32_ge_one : 1 ≤ lamMin ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.one_rpow (-(3 / 2 : ℝ))]
    exact Real.rpow_le_rpow_of_nonpos hlam_pos hlam_le_one (by norm_num)
  set E_prop := propWEvent (V n) (σ n) K_w K_z V_lo V_up lamMin
  have hE_prop := measurableSet_propWEvent (V n) (σ n) K_w K_z V_lo V_up lamMin
  have hfw := power_framework_bound (V := V n) (SigmaX := SigmaX n) (σ := σ n)
    (h.Z_meas n hn_n₀) (h.w_meas n hn_n₀) (h.indep_Z_w n hn_n₀) β j zα h_alt η₁ η₂ hh_pos.le
    (propPowerEta1_nonneg K_w K_z n (d n)) (propPowerEta2_nonneg K_w K_z n (d n)) hE_prop
  dsimp only at hfw
  have h_compl := prob_propWEvent_compl_le h hn_n₀ hn_exp
  dsimp only at h_compl
  have hexp_inv : Real.exp (-wConstE1 K_w * (n : ℝ)) ≤ (wConstE1 K_w)⁻¹ * (Real.sqrt n)⁻¹ := by
    have hle_exp : wConstE1 K_w * (n : ℝ) ≤ Real.exp (wConstE1 K_w * (n : ℝ)) := by
      linarith only [Real.add_one_le_exp (wConstE1 K_w * (n : ℝ))]
    have hsn_n : Real.sqrt n ≤ (n : ℝ) := Real.sqrt_le_iff.mpr ⟨hn_pos.le, by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith only [this]⟩
    have h1 : wConstE1 K_w * Real.sqrt n ≤ Real.exp (wConstE1 K_w * (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left hsn_n hc4_pos.le).trans hle_exp
    rw [neg_mul, Real.exp_neg]
    exact ((inv_le_inv₀ (Real.exp_pos _) (by positivity)).2 h1).trans_eq (by rw [mul_inv, mul_comm])
  have h_term1 : 2 * (P n).real {ω | w n ω ∉ E_prop} ≤
      (2 * (wConstE1 K_w)⁻¹ + 12) * (Real.sqrt n)⁻¹ := by
    rw [div_eq_mul_inv] at h_compl
    linarith only [h_compl, hexp_inv]
  have h_good (w₀ : Fin n → ℝ) (hw₀ : w₀ ∈ E_prop) :
      (P n).real {ω | Z n ω ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt η₁ w₀} +
      (P n).real {ω | Z n ω ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j η₂ w₀} +
      condBerryEsseenSup (P n) (SigmaX n) (V n) (σ n) (Z n) j w₀ +
      gammaPowerTerm (V n) zα h_alt η₁ η₂ w₀ ≤
      (10 + C_del + C_gamma) * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
        Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by
    have hs20 := hs20_n hw₀
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0; subst h0; have := hw₀.1; simp at this; linarith
    have hs21 := cond_berryEsseen_of_selfNormBound h hn_n₀ j hw₀_ne hw₀.2.2
    have h_p12 :
        (P n).real {ω | Z n ω ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt η₁ w₀} +
        (P n).real {ω | Z n ω ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j η₂ w₀} ≤
        10 * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
          Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by
      have h10 : 10 * (Real.sqrt n)⁻¹ ≤ 10 * lamMin ^ (-(3 / 2 : ℝ)) *
          max (d n : ℝ) (Real.log n) * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by
        have h_1 : 1 ≤ lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
            Real.sqrt (Real.log n) :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hlam32_ge_one hmax_ge_one) hslog_ge
        calc
          10 * (Real.sqrt n)⁻¹ = 10 * 1 * (Real.sqrt n)⁻¹ := by ring
          _ ≤ 10 * (lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
                Real.sqrt (Real.log n)) * (Real.sqrt n)⁻¹ := by gcongr
          _ = 10 * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
                Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by ring
      rw [div_eq_mul_inv] at hs20
      linarith only [hs20.1, hs20.2, h10]
    have h_del : condBerryEsseenSup (P n) (SigmaX n) (V n) (σ n) (Z n) j w₀ ≤
        C_del * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
          Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by
      have hlog32 : (Real.log n) ^ (3 / 2 : ℝ) = Real.log n * Real.sqrt (Real.log n) := by
        rw [Real.sqrt_eq_rpow]
        conv_rhs => lhs; rw [← Real.rpow_one (Real.log n)]
        rw [← Real.rpow_add (by linarith only [hlog_ge] : 0 < Real.log n)]
        norm_num
      have hle : Real.log n * Real.sqrt (Real.log n) ≤
          max (d n : ℝ) (Real.log n) * Real.sqrt (Real.log n) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
      rw [hlog32] at hs21
      refine hs21.trans ?_
      calc
        C_del * lamMin ^ (-(3 / 2 : ℝ)) * (Real.log n * Real.sqrt (Real.log n)) * (Real.sqrt n)⁻¹
            ≤ C_del * lamMin ^ (-(3 / 2 : ℝ)) *
                (max (d n : ℝ) (Real.log n) * Real.sqrt (Real.log n)) * (Real.sqrt n)⁻¹ := by
              gcongr
        _ = C_del * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
              Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by ring
    have h_gam := power_gamma_rate_bound h hn_n₀ hn3 hC₆_pos (hs22_n hw₀.1 hw₀.2.1)
    dsimp only at h_gam
    have h_rhs :
        10 * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
            Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ +
          C_del * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
            Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ +
          C_gamma * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
            Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ =
        (10 + C_del + C_gamma) * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
          Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by dsimp only [C_gamma]; ring
    exact (add_le_add (add_le_add h_p12 h_del) h_gam).trans_eq h_rhs
  set M_tot : ℝ := (10 + C_del + C_gamma) * lamMin ^ (-(3 / 2 : ℝ)) *
    max (d n : ℝ) (Real.log n) * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹
  have hM_nn : 0 ≤ M_tot := by
    have hCg_nn : 0 ≤ C_gamma := by
      dsimp only [C_gamma]; positivity [le_max_right zα (0 : ℝ)]
    positivity
  have h_int_ind := integrability_power_framework_terms h hn_n₀ β j zα h_alt η₁ η₂ hh_pos.le
    (propPowerEta1_nonneg K_w K_z n (d n)) (propPowerEta2_nonneg K_w K_z n (d n))
  dsimp only at h_int_ind
  have h_term2 : (∫ ω', E_prop.indicator (fun w₀ ↦
      (P n).real {ω | Z n ω ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt η₁ w₀} +
      (P n).real {ω | Z n ω ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j η₂ w₀} +
      condBerryEsseenSup (P n) (SigmaX n) (V n) (σ n) (Z n) j w₀ +
      gammaPowerTerm (V n) zα h_alt η₁ η₂ w₀) (w n ω') ∂(P n)) ≤ M_tot := by
    calc
      (∫ ω', E_prop.indicator _ (w n ω') ∂(P n))
          ≤ ∫ _ω' : Ω n, M_tot ∂(P n) := by
            refine integral_mono h_int_ind (integrable_const M_tot) fun ω' ↦ ?_
            by_cases hmem : w n ω' ∈ E_prop
            · rw [Set.indicator_of_mem hmem]; exact h_good (w n ω') hmem
            · rw [Set.indicator_of_notMem hmem]; exact hM_nn
      _ = M_tot := by rw [integral_const, probReal_univ, one_smul]
  have h_term1_lift : (2 * (wConstE1 K_w)⁻¹ + 12) * (Real.sqrt n)⁻¹ ≤
      (2 * (wConstE1 K_w)⁻¹ + 12) * lamMin ^ (-(3 / 2 : ℝ)) *
        max (d n : ℝ) (Real.log n) * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by
    have h_1 : 1 ≤ lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
        Real.sqrt (Real.log n) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hlam32_ge_one hmax_ge_one) hslog_ge
    have hnn : 0 ≤ 2 * (wConstE1 K_w)⁻¹ + 12 := by positivity
    calc
      (2 * (wConstE1 K_w)⁻¹ + 12) * (Real.sqrt n)⁻¹
          = (2 * (wConstE1 K_w)⁻¹ + 12) * 1 * (Real.sqrt n)⁻¹ := by ring
      _ ≤ (2 * (wConstE1 K_w)⁻¹ + 12) *
            (lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
              Real.sqrt (Real.log n)) * (Real.sqrt n)⁻¹ := by gcongr
      _ = (2 * (wConstE1 K_w)⁻¹ + 12) * lamMin ^ (-(3 / 2 : ℝ)) *
            max (d n : ℝ) (Real.log n) * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by ring
  have h_sum_eq :
      (2 * (wConstE1 K_w)⁻¹ + 12) * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
          Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ + M_tot =
        (2 * (wConstE1 K_w)⁻¹ + 22 + C_del + C_gamma) * lamMin ^ (-(3 / 2 : ℝ)) *
          max (d n : ℝ) (Real.log n) * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := by
    dsimp only [M_tot]; ring
  calc
    |(P n).real {ω | zα < olsTestStat (Z n ω * CFC.sqrt (SigmaX n))
          ((Z n ω * CFC.sqrt (SigmaX n)) *ᵥ β + σ n • (CFC.sqrt (V n) *ᵥ w n ω)) j} -
        localPower h_alt zα (P n) (V n) (w n)|
      ≤ 2 * (P n).real {ω | w n ω ∉ E_prop} +
          ∫ ω', E_prop.indicator (fun w₀ ↦
            (P n).real {ω | Z n ω ∈ powerTestShiftEvent (SigmaX n) (V n) (σ n) β j h_alt η₁ w₀} +
            (P n).real {ω | Z n ω ∈ powerApproxTEvent (SigmaX n) (V n) (σ n) β j η₂ w₀} +
            condBerryEsseenSup (P n) (SigmaX n) (V n) (σ n) (Z n) j w₀ +
            gammaPowerTerm (V n) zα h_alt η₁ η₂ w₀) (w n ω') ∂(P n) := hfw
    _ ≤ (2 * (wConstE1 K_w)⁻¹ + 12) * (Real.sqrt n)⁻¹ + M_tot := add_le_add h_term1 h_term2
    _ ≤ (2 * (wConstE1 K_w)⁻¹ + 12) * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) *
          Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ + M_tot := add_le_add h_term1_lift le_rfl
    _ = (2 * (wConstE1 K_w)⁻¹ + 22 + C_del + C_gamma) * lamMin ^ (-(3 / 2 : ℝ)) *
          max (d n : ℝ) (Real.log n) * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹ := h_sum_eq

/-- **Theorem 3.1** (`\label{theorem: power}`, `arXiv:2410.05567v1` lines 788--806 and
2977--3014): under Assumption 1 (`RegularityConditions`) and local alternative
$\beta_j = h \sqrt{\sigma^2 \Sigma_{jj}^{-1} / (n - d)}$ with $h \ge 0$, there exist constants
$C > 0$ (depending only on $K_w, K_z, V_{\mathrm{lo}}, V_{\mathrm{up}}, z_\alpha$) and $N \ge n_0$
such that for all $n \ge N$, all $j \in \{0, \dots, d_n - 1\}$, and all $h \ge 0$,
$$
\big| \mathbb{P}(L_j^{-1} \widehat{\beta}_j > z_\alpha) - \pi(h, V) \big|
\le C \, \lambda_{\min}^{-3/2}(V_n) \, \max(d_n, \log n) \, \sqrt{\log n} \, n^{-1/2}.
$$ -/
theorem power_approx_bound {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up) (zα : ℝ) :
    ∃ C > 0, ∃ N : ℕ, ∃ hN : n₀ ≤ N, ∀ (n : ℕ) [NeZero n] (hn : N ≤ n)
        (j : Fin (d n)) (h_alt : ℝ), 0 ≤ h_alt → ∀ (β : Fin (d n) → ℝ),
      β j = h_alt * Real.sqrt (σ n ^ 2 * (SigmaX n)⁻¹ j j / ((n : ℝ) - (d n : ℝ))) →
      let X := fun ω ↦ Z n ω * CFC.sqrt (SigmaX n)
      let ε := fun ω ↦ σ n • (CFC.sqrt (V n) *ᵥ w n ω)
      let y := fun ω ↦ X ω *ᵥ β + ε ω
      (|(P n).real {ω | zα < olsTestStat (X ω) (y ω) j} - localPower h_alt zα (P n) (V n) (w n)| ≤
        C * (h.V_posDef n (hN.trans hn)).isHermitian.minEigenvalue ^ (-(3 / 2 : ℝ)) *
          max (d n : ℝ) (Real.log n) * Real.sqrt (Real.log n) * (Real.sqrt n)⁻¹) := by
  obtain ⟨C₀, hC₀_pos, N₀, hN₀_le, hCov⟩ := coverage_berryEsseen_bound h
  obtain ⟨N₁, hN₁_le, hS20⟩ := prob_power_approx_events_le h
  obtain ⟨C₆, hC₆_pos, N₂, hN₂_le, hS22⟩ := gamma_bound_of_mem_E1_E2 h zα
  set C_tilde := matSingValConst K_z
  set c₅ := propWC5 K_w K_z
  set C_e2 := propPowerEta2Const K_z
  set C_del := condBerryEsseenPowerConst K_w K_z V_lo V_up
  let C_gamma : ℝ := Real.sqrt (2 / π) *
    (2 * Real.sqrt 2 * Real.sqrt (1 + c₅) *
      (max zα 0 + 1 + C₆ * max 1 (Real.sqrt c₅)) * ((C_tilde + 4) * max 1 (Real.sqrt c₅)) +
      C_e2 * max 1 c₅)
  let C : ℝ := max C₀ (2 * (wConstE1 K_w)⁻¹ + 22 + C_del + C_gamma)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  obtain ⟨N₃, hN₃⟩ :=
    eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (Real.exp (1 / c₅))))
  let N : ℕ := max (max N₀ 3) (max N₁ (max N₂ N₃))
  refine ⟨C, hC_pos, N, le_trans hN₀_le (le_trans (le_max_left N₀ 3) (le_max_left _ _)),
    fun n _ hn j h_alt hh β hβj ↦ ?_⟩
  dsimp only
  have hn_n₀ : n₀ ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have : NeZero (d n) := ⟨(h.d_pos n hn_n₀).ne'⟩
  have : IsProbabilityMeasure (P n) := h.prob n hn_n₀
  obtain ⟨hn_pos, hsn_pos, hlog_ge, _, hslog_ge⟩ := log_bounds_of_three_le hn3
  set lamMin := (h.V_posDef n hn_n₀).isHermitian.minEigenvalue
  have hlam_pos : 0 < lamMin := (h.V_posDef n hn_n₀).minEigenvalue_pos
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · have hβ0 : β j = 0 := by simp [hβj]
    have hcov_j := hCov n (by omega) j β
    dsimp only at hcov_j
    have hset_eq : {ω | zα < olsTestStat (Z n ω * CFC.sqrt (SigmaX n))
          ((Z n ω * CFC.sqrt (SigmaX n)) *ᵥ β + σ n • (CFC.sqrt (V n) *ᵥ w n ω)) j} =
        {ω | olsTStat (Z n ω * CFC.sqrt (SigmaX n))
          ((Z n ω * CFC.sqrt (SigmaX n)) *ᵥ β + σ n • (CFC.sqrt (V n) *ᵥ w n ω)) β j ≤ zα}ᶜ :=
      by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, olsTestStat_def, olsTStat_def,
          hβ0, sub_zero]
    have hpi_eq : localPower 0 zα (P n) (V n) (w n) = 1 - stdNormalCdf zα := by
      simp only [localPower_def, zero_div, zero_sub,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg, integral_const, probReal_univ,
        one_smul, stdNormalCdf_def]
    have hm_compl : (P n).real {ω | olsTStat (Z n ω * CFC.sqrt (SigmaX n))
          ((Z n ω * CFC.sqrt (SigmaX n)) *ᵥ β +
            σ n • (CFC.sqrt (V n) *ᵥ w n ω)) β j ≤ zα}ᶜ =
        1 - (P n).real {ω | olsTStat (Z n ω * CFC.sqrt (SigmaX n))
          ((Z n ω * CFC.sqrt (SigmaX n)) *ᵥ β +
            σ n • (CFC.sqrt (V n) *ᵥ w n ω)) β j ≤ zα} := by
      have hmS : MeasurableSet {ω | olsTStat (Z n ω * CFC.sqrt (SigmaX n))
          ((Z n ω * CFC.sqrt (SigmaX n)) *ᵥ β +
            σ n • (CFC.sqrt (V n) *ᵥ w n ω)) β j ≤ zα} :=
        (measurable_olsTStat_Z_w (h.Z_meas n hn_n₀) (h.w_meas n hn_n₀)
          (SigmaX n) (V n) (σ n) β j) measurableSet_Iic
      rw [measureReal_compl hmS, probReal_univ]
    rw [hset_eq, hm_compl, hpi_eq,
      show (1 - (P n).real _) - (1 - stdNormalCdf zα) = -((P n).real _ - stdNormalCdf zα) by ring,
      abs_neg]
    have hcov_zα := (le_csSup (⟨2, by
      rintro _ ⟨t, rfl⟩
      refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq one_add_one_eq_two)
      · rw [abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans
          (by rw [probReal_univ])
      · rw [stdNormalCdf_def, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _⟩)
      (Set.mem_range_self zα)).trans hcov_j
    refine hcov_zα.trans ?_
    have hnn : 0 ≤ C₀ * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) := by positivity
    have hmul_log : C₀ * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) * (Real.sqrt n)⁻¹ ≤
        C₀ * lamMin ^ (-(3 / 2 : ℝ)) * max (d n : ℝ) (Real.log n) * Real.sqrt (Real.log n) *
          (Real.sqrt n)⁻¹ := by
      have hle1 := mul_le_mul_of_nonneg_left hslog_ge hnn
      rw [mul_one] at hle1
      exact mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr hsn_pos.le)
    refine hmul_log.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hlam_pos.le _)) (by positivity)) (Real.sqrt_nonneg _)) (by positivity))
  -- Main case: `0 < h_alt`
  have hn_exp : Real.exp (1 / c₅) < (n : ℝ) := hN₃ n (by omega)
  have hpos_bd := power_approx_bound_pos h zα hC₆_pos hn_n₀ hn3 hn_exp j hh_pos β
    (fun hw₀ ↦ hS20 n (by omega) hw₀ j hh_pos β hβj)
    (fun hw1 hw2 ↦ hS22 n (by omega) hw1 hw2 h_alt hh_pos.le)
  dsimp only at hpos_bd
  have hC_ge : 2 * (wConstE1 K_w)⁻¹ + 22 + C_del + C_gamma ≤ C := le_max_right _ _
  refine hpos_bd.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hlam_pos.le _)) (by positivity))
    (Real.sqrt_nonneg _)) (inv_nonneg.mpr hsn_pos.le)

end Theorem31

end Papers.arxiv_2410_05567
