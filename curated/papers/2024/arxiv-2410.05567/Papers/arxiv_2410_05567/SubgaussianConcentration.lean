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

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Concentration.HansonWright.Decoupling
import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.SubExponential
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Orlicz $\psi_2/\psi_1$ Concentration Bridges and Lemmas S.5--S.7

Orlicz $\psi_2$ and sub-Gaussian MGF bridges, third-moment control, centered $\psi_1$ bounds for
squares, and non-asymptotic concentration inequalities for sums and quadratic forms of independent
sub-Gaussian and sub-exponential random variables.

## Main declarations

- **Orlicz $\psi_2$ bridges and moments**: `orliczPsiNorm_two_eq_sInf_integral`,
  `hasSubgaussianMGF_of_eLuxemburgNorm_expPowerYoung_two`,
  `eLuxemburgNorm_expPowerYoung_two_le_of_hasSubgaussianMGF`,
  `orliczPsiNorm_two_le_of_hasSubgaussianMGF`,
  `integrable_abs_pow_three_and_integral_le_of_eLuxemburgNorm_two`,
  `eLuxemburgNorm_expPowerYoung_one_sq_le`, `eLuxemburgNorm_expPowerYoung_one_sub_const_le`,
  `eLuxemburgNorm_expPowerYoung_one_sub_integral_le`.
- **Sums of independent sub-Gaussian variables (Lemma S.5)**:
  `eLuxemburgNorm_expPowerYoung_two_sum_le_of_iIndepFun`,
  `orliczPsiNorm_two_sum_sq_le_of_iIndepFun`, `orliczPsiNorm_two_sum_sq_le_of_iIndepFun_orlicz`.
- **Non-uniform $\psi_1$-Orlicz Bernstein inequality (Lemma S.6)**:
  `bernstein_orliczPsi1_sum_ge_le`, `bernstein_orliczPsi1_sum_le_neg_le`,
  `bernstein_orliczPsi1_abs_sum_ge_le`.
- **Hanson--Wright inequality for $\psi_2$-Orlicz vectors (Lemma S.7)**:
  `hansonWright_orliczPsi2_subGamma`, `hansonWright_orliczPsi2`,
  `integral_quadForm_eq_trace_of_eLuxemburgNorm_two`, `hansonWright_orliczPsi2_unitVar`.

## Source correspondence

From `ArxivVersionFinal.tex` (`arXiv:2410.05567v1`):
- Line 623: $\|A\|_{\psi_2} = \inf\{t > 0 : E[\exp(A^2/t^2)] \le 2\}$.
- Lines 1700--1708 (`\label{lemma: sum of indep sub-Gaussians}`, Lemma S.5).
- Lines 1710--1720 (`\label{lemma: Bernstein's inequality}`, Lemma S.6).
- Lines 1722--1730 (`\label{lemma: Hanson-Wright inequality}`, Lemma S.7).

## Formalization Notes: None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2410_05567

/-! ### 1. Orlicz $\psi_2/\psi_1$ Bridges and Third-Moment Bound -/

section OrliczBridges

/-- Equivalence between `orliczPsiNorm 2 A P` and the classical Orlicz infimum
$\inf \{t > 0 \mid \mathbb{E}[\exp(A^2 / t^2)] \le 2\}$ on a probability space. -/
theorem orliczPsiNorm_two_eq_sInf_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → ℝ} (hA : AEStronglyMeasurable A P) :
    orliczPsiNorm 2 A P =
      sInf {t : ℝ | 0 < t ∧ Integrable (fun ω ↦ Real.exp (A ω ^ 2 / t ^ 2)) P ∧
        ∫ ω, Real.exp (A ω ^ 2 / t ^ 2) ∂P ≤ 2} := by
  rw [orliczPsiNorm_eq_sInf]; congr 1; ext t; simp only [mem_ofPred_eq]
  have hadd_eq : 0 < t →
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((‖A ω‖ / t) ^ (2 : ℝ)) - 1) ∂P) + 1 =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (A ω ^ 2 / t ^ 2)) ∂P := fun ht ↦ by
    conv_lhs =>
      rw [← show (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P) = 1 from by simp,
        ← lintegral_add_right _ measurable_const]
    refine lintegral_congr fun ω ↦ ?_
    have hge1 := Real.one_le_exp (Real.rpow_nonneg (div_nonneg (norm_nonneg (A ω)) ht.le) 2)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.2 hge1) zero_le_one,
      sub_add_cancel, Real.rpow_two, Real.norm_eq_abs, div_pow, sq_abs]
  constructor
  · rintro ⟨ht, hlint⟩
    have hlint2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (A ω ^ 2 / t ^ 2)) ∂P ≤ 2 :=
      (hadd_eq ht) ▸ (add_le_add hlint le_rfl).trans_eq one_add_one_eq_two
    have hint : Integrable (fun ω ↦ Real.exp (A ω ^ 2 / t ^ 2)) P :=
      (lintegral_ofReal_ne_top_iff_integrable
        (Real.measurable_exp.comp_aemeasurable
          ((hA.aemeasurable.pow_const 2).div_const _)).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).1 (hlint2.trans_lt ENNReal.ofNat_lt_top).ne
    refine ⟨ht, hint, (ENNReal.ofReal_le_ofReal_iff zero_le_two).1 ?_⟩
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    simpa [ENNReal.ofReal_ofNat] using hlint2
  · rintro ⟨ht, hint, hle⟩
    refine ⟨ht, (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 ((hadd_eq ht).trans_le ?_)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
      one_add_one_eq_two, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hle

private lemma exp_sub_one_sub_le_half_sq_mul_exp_abs (u : ℝ) :
    Real.exp u - 1 - u ≤ (1 / 2) * u ^ 2 * Real.exp |u| := by
  have hs (x : ℝ) : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have ht : HasSum (fun k : ℕ ↦ u ^ (k + 2) / ((k + 2).factorial : ℝ))
      (Real.exp u - 1 - u) := by
    simpa [Finset.sum_range_succ, Nat.factorial, add_comm, sub_sub] using
      (hasSum_nat_add_iff' 2).mpr (hs u)
  rw [← ht.tsum_eq, ← ((hs |u|).mul_left ((1 / 2) * u ^ 2)).tsum_eq]
  refine ht.summable.tsum_le_tsum (fun k ↦ (le_abs_self _).trans ?_)
    ((hs |u|).mul_left _).summable
  have hfac : (2 : ℝ) * k.factorial ≤ (k + 2).factorial := by
    exact_mod_cast (by simpa [Nat.factorial_succ, mul_assoc] using
      Nat.mul_le_mul_right k.factorial (show 2 ≤ (k + 2) * (k + 1) by nlinarith))
  have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) := by positivity
  rw [abs_div, abs_pow, abs_of_pos hfac_pos, pow_add, sq_abs, mul_comm (|u| ^ k),
    show (1 / 2) * u ^ 2 * (|u| ^ k / k.factorial) = u ^ 2 * |u| ^ k / (2 * k.factorial) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

private lemma integrable_exp_sq_div_of_eLuxemburgNorm_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hX : AEStronglyMeasurable X P)
    (hnorm : eLuxemburgNorm (expPowerYoung 2) X P ≤ ENNReal.ofReal K) :
    Integrable (fun ω ↦ Real.exp ((X ω / K) ^ 2)) P ∧
      ∫ ω, Real.exp ((X ω / K) ^ 2) ∂P ≤ 2 := by
  set c : ℝ≥0 := Real.toNNReal K
  have hc_coe : (c : ℝ) = K := Real.coe_toNNReal K hK.le
  have hint1 : ∫⁻ ω, expPowerYoung 2 (‖X ω‖₊ / c) ∂P ≤ 1 :=
    (eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung one_le_two) hX
      (Real.toNNReal_pos.2 hK)).1 (by rwa [← ENNReal.ofReal_coe_nnreal, hc_coe])
  have hlint2 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω / K) ^ 2)) ∂P ≤ 2 := by
    have hadd : (∫⁻ ω, expPowerYoung 2 (‖X ω‖₊ / c) ∂P) + 1 =
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω / K) ^ 2)) ∂P := by
      conv_lhs =>
        rw [← show (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P) = 1 from by simp,
          ← lintegral_add_right _ measurable_const]
      refine lintegral_congr fun ω ↦ ?_
      rw [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, hc_coe,
        Real.rpow_two, div_pow, sq_abs, ← div_pow, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (sub_nonneg.2 (Real.one_le_exp (sq_nonneg _))) zero_le_one,
        sub_add_cancel]
    exact hadd ▸ (add_le_add hint1 le_rfl).trans_eq one_add_one_eq_two
  have hint : Integrable (fun ω ↦ Real.exp ((X ω / K) ^ 2)) P :=
    (lintegral_ofReal_ne_top_iff_integrable
      (Real.measurable_exp.comp_aemeasurable
        ((hX.aemeasurable.div_const K).pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).1 (hlint2.trans_lt ENNReal.ofNat_lt_top).ne
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff zero_le_two).1 ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  simpa [ENNReal.ofReal_ofNat] using hlint2

/-- A centered random variable with extended $\psi_2$-Orlicz bound
$\|X\|_{\psi_2}^{\mathrm{ext}} \le K$ ($K \ge 0$) has a sub-Gaussian MGF with parameter
$8 K^2$. -/
theorem hasSubgaussianMGF_of_eLuxemburgNorm_expPowerYoung_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEStronglyMeasurable X P)
    (hmean : ∫ ω, X ω ∂P = 0) {K : ℝ} (hK : 0 ≤ K)
    (hnorm : eLuxemburgNorm (expPowerYoung 2) X P ≤ ENNReal.ofReal K) :
    HasSubgaussianMGF X ⟨8 * K ^ 2, by positivity⟩ P := by
  rcases eq_or_lt_of_le hK with rfl | hKpos
  · rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hnorm
    rw [show (⟨8 * (0 : ℝ) ^ 2, by positivity⟩ : ℝ≥0) = 0 from by ext; norm_num]
    exact HasSubgaussianMGF.zero.congr ((eLuxemburgNorm_eq_zero_iff_ae_eq_zero
      (isYoungFunction_expPowerYoung one_le_two) hX).1 hnorm).symm
  obtain ⟨hint_exp, hval_exp⟩ := integrable_exp_sq_div_of_eLuxemburgNorm_two hKpos hX hnorm
  have hX_int : Integrable X P := (hint_exp.const_mul K).mono' hX (ae_of_all _ fun ω ↦ by
    have h2 : |X ω / K| ≤ Real.exp ((X ω / K) ^ 2) :=
      (by nlinarith [sq_abs (X ω / K), sq_nonneg (|X ω / K| - 1)] :
        |X ω / K| ≤ 1 + (X ω / K) ^ 2).trans (by linarith [Real.add_one_le_exp ((X ω / K) ^ 2)])
    rw [abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos, mul_comm] at h2
    simpa [Real.norm_eq_abs] using h2)
  have hint_t : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * X ω)) P := fun t ↦
    (hint_exp.const_mul (Real.exp ((t * K) ^ 2 / 4))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have heq : t * X ω = (t * K) * (X ω / K) := by field_simp [hKpos.ne']
        linarith [sq_nonneg ((t * K) / 2 - X ω / K)])
  refine ⟨hint_t, fun t ↦ ?_⟩
  set s : ℝ := t * K
  suffices hmgf : ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp (4 * s ^ 2) by
    rw [mgf]; refine hmgf.trans_eq (congrArg Real.exp ?_)
    change 4 * s ^ 2 = (8 * K ^ 2) * t ^ 2 / 2; dsimp only [s]; ring
  rcases le_or_gt |s| 1 with hs_le | hs_gt
  · have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h12 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      exact ((le_inv_comm₀ (by positivity) (Real.exp_pos _)).1 h12).trans_eq (by norm_num)
    have hpt : ∀ ω, Real.exp (t * X ω) - 1 - t * X ω ≤
        2 * s ^ 2 * Real.exp ((X ω / K) ^ 2) := fun ω ↦ by
      set x : ℝ := X ω / K
      have htx : t * X ω = s * x := by dsimp only [s, x]; field_simp [hKpos.ne']
      have hbase := exp_sub_one_sub_le_half_sq_mul_exp_abs (t * X ω)
      rw [show (t * X ω) ^ 2 = s ^ 2 * x ^ 2 by rw [htx, mul_pow],
        show |t * X ω| = |s * x| by rw [htx]] at hbase
      have hsx : |s * x| ≤ s ^ 2 / 2 + x ^ 2 / 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|s| - |x|), sq_abs s, sq_abs x]
      have hes : Real.exp (s ^ 2 / 2) ≤ 2 :=
        (Real.exp_le_exp.2 (by rw [← sq_abs] at *; nlinarith [abs_nonneg s])).trans hexp_half
      have hx2 : x ^ 2 ≤ 2 * Real.exp (x ^ 2 / 2) := by linarith [Real.add_one_le_exp (x ^ 2 / 2)]
      calc Real.exp (t * X ω) - 1 - t * X ω
          ≤ (1 / 2) * (s ^ 2 * x ^ 2) * Real.exp |s * x| := hbase
        _ ≤ (1 / 2) * (s ^ 2 * (2 * Real.exp (x ^ 2 / 2))) *
              (Real.exp (s ^ 2 / 2) * Real.exp (x ^ 2 / 2)) := by
            gcongr; exact (Real.exp_le_exp.2 hsx).trans_eq (Real.exp_add _ _)
        _ ≤ (1 / 2) * (s ^ 2 * (2 * Real.exp (x ^ 2 / 2))) * (2 * Real.exp (x ^ 2 / 2)) := by
            gcongr
        _ = 2 * s ^ 2 * Real.exp (x ^ 2) := by
            rw [show Real.exp (x ^ 2) = Real.exp (x ^ 2 / 2) * Real.exp (x ^ 2 / 2) by
              rw [← Real.exp_add]; congr 1; ring]; ring
    have hs1 : Integrable (fun ω ↦ Real.exp (t * X ω) - 1) P := (hint_t t).sub (integrable_const 1)
    have hmono := integral_mono (hs1.sub (hX_int.const_mul t)) (hint_exp.const_mul (2 * s ^ 2)) hpt
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_sub hs1 (hX_int.const_mul t), integral_sub (hint_t t) (integrable_const 1),
      integral_const_mul, integral_const, probReal_univ, one_smul, hmean, mul_zero, sub_zero,
      integral_const_mul] at hmono
    have h14 := mul_le_mul_of_nonneg_left hval_exp (by positivity : 0 ≤ 2 * s ^ 2)
    exact (by linarith : ∫ ω, Real.exp (t * X ω) ∂P ≤ 1 + 4 * s ^ 2).trans
      (by linarith [Real.add_one_le_exp (4 * s ^ 2)])
  · have hpt : ∀ ω, Real.exp (t * X ω) ≤ Real.exp (s ^ 2 / 4) * Real.exp ((X ω / K) ^ 2) :=
      fun ω ↦ by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        have heq : t * X ω = s * (X ω / K) := by dsimp only [s]; field_simp [hKpos.ne']
        linarith [sq_nonneg (s / 2 - X ω / K)]
    calc ∫ ω, Real.exp (t * X ω) ∂P
        ≤ Real.exp (s ^ 2 / 4) * 2 :=
          ((integral_mono (hint_t t) (hint_exp.const_mul _) hpt).trans_eq
            (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hval_exp (by positivity))
      _ ≤ Real.exp (s ^ 2 / 4) * Real.exp (s ^ 2) := by
          gcongr
          exact (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
            (Real.exp_le_exp.2 (by rw [← sq_abs]; nlinarith))
      _ ≤ Real.exp (4 * s ^ 2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg s])

/-- A sub-Gaussian random variable with parameter $c \ge 0$ satisfies the extended
$\psi_2$-Orlicz norm bound $\|X\|_{\psi_2}^{\mathrm{ext}} \le \sqrt{6 c}$. -/
theorem eLuxemburgNorm_expPowerYoung_two_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c P) :
    eLuxemburgNorm (expPowerYoung 2) X P ≤ ENNReal.ofReal (Real.sqrt (6 * (c : ℝ))) := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp [eLuxemburgNorm_congr_ae hX.ae_eq_zero_of_hasSubgaussianMGF_zero,
      eLuxemburgNorm_zero_of_map_zero (expPowerYoung_zero two_pos)]
  have hs_pos : 0 < Real.sqrt (2 * (c : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have htail : ∀ t : ℝ, 0 ≤ t → P {ω | t ≤ ‖X ω‖} ≤
      ENNReal.ofReal (2 * Real.exp (-((t / Real.sqrt (2 * (c : ℝ))) ^ 2))) := fun t ht ↦ by
    rw [show P {ω | t ≤ ‖X ω‖} = ENNReal.ofReal (P.real {ω | t ≤ |X ω|}) by
      simp only [Measure.real, Real.norm_eq_abs]
      exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm]
    refine ENNReal.ofReal_le_ofReal ((hX.measure_abs_ge_le hc ht).trans_eq ?_)
    congr 2; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  refine (eLuxemburgNorm_expPowerYoung_two_le_of_tail hX.aestronglyMeasurable two_pos hs_pos
    htail).trans_eq ?_
  congr 1; rw [show (1 : ℝ) + 2 = 3 by norm_num, ← Real.sqrt_mul (by norm_num)]; congr 1; ring

/-- A sub-Gaussian random variable with parameter $c \ge 0$ satisfies
$\|X\|_{\psi_2} \le \sqrt{6 c}$. -/
theorem orliczPsiNorm_two_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c P) :
    orliczPsiNorm 2 X P ≤ Real.sqrt (6 * (c : ℝ)) :=
  ((eLuxemburgNorm_expPowerYoung_le_ofReal_iff (Real.sqrt_nonneg _)).1
    (eLuxemburgNorm_expPowerYoung_two_le_of_hasSubgaussianMGF hX)).2

/-- Third absolute moment control from a finite $\psi_2$-Orlicz bound: if
$\|X\|_{\psi_2}^{\mathrm{ext}} \le K$ ($K \ge 0$), then $|X|^3$ is integrable and
$\mathbb{E}[|X|^3] \le 3 K^3$. -/
theorem integrable_abs_pow_three_and_integral_le_of_eLuxemburgNorm_two {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X P) {K : ℝ} (hK : 0 ≤ K)
    (hnorm : eLuxemburgNorm (expPowerYoung 2) X P ≤ ENNReal.ofReal K) :
    Integrable (fun ω ↦ |X ω| ^ 3) P ∧ ∫ ω, |X ω| ^ 3 ∂P ≤ 3 * K ^ 3 := by
  have hfin := (hnorm.trans_lt ENNReal.ofReal_lt_top).ne
  have horlicz := ((eLuxemburgNorm_expPowerYoung_le_ofReal_iff hK).1 hnorm).2
  obtain ⟨hmem, hle⟩ :=
    rpow_integral_norm_rpow_le_mul_orliczPsiNorm_two hX (q := 3) (by norm_num) hfin
  refine ⟨by simpa [Real.norm_eq_abs] using
    (by simpa using hmem : MemLp X (3 : ℕ) P).integrable_norm_pow (by decide), ?_⟩
  have heq_int : ∫ ω, ‖X ω‖ ^ (3 : ℝ) ∂P = ∫ ω, |X ω| ^ 3 ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs, ← Real.rpow_natCast (|X ω|) 3]; norm_num)
  rw [heq_int] at hle
  have hnn : 0 ≤ ∫ ω, |X ω| ^ 3 ∂P := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hle 3
  have hgam : Real.Gamma (5 / 2 : ℝ) = 3 / 4 * Real.sqrt π := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have h2gam : 2 * Real.Gamma (5 / 2 : ℝ) ≤ 3 := by
    have : Real.sqrt π ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by linarith [Real.pi_lt_four]⟩
    linarith
  rw [show ((∫ ω, |X ω| ^ 3 ∂P) ^ (1 / (3 : ℝ))) ^ 3 = ∫ ω, |X ω| ^ 3 ∂P by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn]; norm_num,
    show (3 / 2 + 1 : ℝ) = 5 / 2 by norm_num, mul_pow, mul_pow,
    show ((2 : ℝ) ^ (1 / (3 : ℝ))) ^ 3 = 2 by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul zero_le_two]; norm_num,
    show (Real.Gamma (5 / 2 : ℝ) ^ (1 / (3 : ℝ))) ^ 3 = Real.Gamma (5 / 2 : ℝ) by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Real.Gamma_pos_of_pos (by norm_num)).le]
      norm_num] at hpow
  exact hpow.trans (by
    have := pow_le_pow_left₀ (orliczPsiNorm_nonneg 2 X P) horlicz 3
    have := pow_nonneg (orliczPsiNorm_nonneg 2 X P) 3; gcongr)

/-- Squaring a $\psi_2$-Orlicz random variable yields a $\psi_1$-Orlicz random variable with
$\|U^2\|_{\psi_1}^{\mathrm{ext}} \le (\|U\|_{\psi_2}^{\mathrm{ext}})^2$. -/
theorem eLuxemburgNorm_expPowerYoung_one_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → ℝ} (hU : AEStronglyMeasurable U μ) :
    eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ U ω ^ 2) μ ≤
      eLuxemburgNorm (expPowerYoung 2) U μ ^ 2 := by
  simpa only [sq] using eLuxemburgNorm_expPowerYoung_one_mul_le hU hU

/-- Shifting a $\psi_1$-Orlicz random variable by a constant $c$ on a probability space
increases its extended Luxemburg norm by at most $|c| / \log 2$. -/
theorem eLuxemburgNorm_expPowerYoung_one_sub_const_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y P)
    (c : ℝ) :
    eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ Y ω - c) P ≤
      eLuxemburgNorm (expPowerYoung 1) Y P + ENNReal.ofReal (|c| / Real.log 2) := by
  rw [show (fun ω ↦ Y ω - c) = Y + fun _ ↦ -c from by ext ω; simp [sub_eq_add_neg]]
  refine (eLuxemburgNorm_add_le (isYoungFunction_expPowerYoung le_rfl) hY
    aestronglyMeasurable_const).trans (add_le_add le_rfl ?_)
  simpa only [abs_neg] using eLuxemburgNorm_expPowerYoung_one_const (μ := P) (-c)

/-- Centering a $\psi_1$-Orlicz random variable on a probability space increases its extended
Luxemburg norm by at most $|\mathbb{E}[Y]| / \log 2$. -/
theorem eLuxemburgNorm_expPowerYoung_one_sub_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y P) :
    eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ Y ω - ∫ ω', Y ω' ∂P) P ≤
      eLuxemburgNorm (expPowerYoung 1) Y P + ENNReal.ofReal (|∫ ω', Y ω' ∂P| / Real.log 2) :=
  eLuxemburgNorm_expPowerYoung_one_sub_const_le hY (∫ ω', Y ω' ∂P)

end OrliczBridges

/-! ### 2. Sums of Independent Sub-Gaussian Variables -/

section SumSubGaussian

/-- Extended $\psi_2$-Orlicz norm bound for a finite sum of independent centered sub-Gaussian
random variables: $\|\sum_{i \in s} X_i\|_{\psi_2}^{\mathrm{ext}} \le
\sqrt{48 \sum_{i \in s} K_i^2}$. -/
theorem eLuxemburgNorm_expPowerYoung_two_sum_le_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {K : ι → ℝ} {s : Finset ι}
    (hindep : iIndepFun X P) (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hK : ∀ i ∈ s, 0 ≤ K i)
    (hnorm : ∀ i ∈ s, eLuxemburgNorm (expPowerYoung 2) (X i) P ≤ ENNReal.ofReal (K i)) :
    eLuxemburgNorm (expPowerYoung 2) (fun ω ↦ ∑ i ∈ s, X i ω) P ≤
      ENNReal.ofReal (Real.sqrt (48 * ∑ i ∈ s, K i ^ 2)) := by
  let c : ι → ℝ≥0 := fun i ↦ ⟨8 * K i ^ 2, by positivity⟩
  have hc_coe : ∀ i, (c i : ℝ) = 8 * K i ^ 2 := fun _ ↦ rfl
  have hsg : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) P := fun i hi ↦
    hasSubgaussianMGF_of_eLuxemburgNorm_expPowerYoung_two (hX i hi) (hmean i hi) (hK i hi)
      (hnorm i hi)
  refine (eLuxemburgNorm_expPowerYoung_two_le_of_hasSubgaussianMGF
    (HasSubgaussianMGF.sum_of_iIndepFun hindep hsg)).trans_eq ?_
  congr 2; rw [NNReal.coe_sum, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.mul_sum _ _ _).symm
  rw [hc_coe]; ring

/-- Squared $\psi_2$-Orlicz norm bound for a finite sum of independent centered sub-Gaussian
random variables: $\|\sum_{i \in s} X_i\|_{\psi_2}^2 \le 48 \sum_{i \in s} K_i^2$. -/
theorem orliczPsiNorm_two_sum_sq_le_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {K : ι → ℝ} {s : Finset ι}
    (hindep : iIndepFun X P) (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) (hK : ∀ i ∈ s, 0 ≤ K i)
    (hnorm : ∀ i ∈ s, eLuxemburgNorm (expPowerYoung 2) (X i) P ≤ ENNReal.ofReal (K i)) :
    orliczPsiNorm 2 (fun ω ↦ ∑ i ∈ s, X i ω) P ^ 2 ≤ 48 * ∑ i ∈ s, K i ^ 2 :=
  (pow_le_pow_left₀ (orliczPsiNorm_nonneg 2 _ P)
    ((eLuxemburgNorm_expPowerYoung_le_ofReal_iff (Real.sqrt_nonneg _)).1
      (eLuxemburgNorm_expPowerYoung_two_sum_le_of_iIndepFun hindep hX hmean hK hnorm)).2
    2).trans_eq (Real.sq_sqrt (by positivity))

/-- Exact $\psi_2$-Orlicz norm bound for a finite sum of independent centered sub-Gaussian
random variables with finite individual $\psi_2$ norms:
$\|\sum_{i \in s} X_i\|_{\psi_2}^2 \le 48 \sum_{i \in s} \|X_i\|_{\psi_2}^2$. -/
theorem orliczPsiNorm_two_sum_sq_le_of_iIndepFun_orlicz {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {s : Finset ι}
    (hindep : iIndepFun X P) (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (hfin : ∀ i ∈ s, eLuxemburgNorm (expPowerYoung 2) (X i) P ≠ ⊤) :
    orliczPsiNorm 2 (fun ω ↦ ∑ i ∈ s, X i ω) P ^ 2 ≤
      48 * ∑ i ∈ s, orliczPsiNorm 2 (X i) P ^ 2 :=
  orliczPsiNorm_two_sum_sq_le_of_iIndepFun hindep hX hmean
    (fun i _ ↦ orliczPsiNorm_nonneg 2 (X i) P) fun i hi ↦
      (eLuxemburgNorm_expPowerYoung_le_ofReal_iff (orliczPsiNorm_nonneg 2 (X i) P)).2
        ⟨hfin i hi, le_rfl⟩

end SumSubGaussian

/-! ### 3. Non-Uniform $\psi_1$-Orlicz Bernstein Inequality -/

section BernsteinInequality

/-- Upper-tail Bernstein inequality for independent centered $\psi_1$-Orlicz random variables
with possibly non-uniform bounds $K_i > 0$: for any $t \ge 0$,
$\mathbb{P}(\sum_{i \in s} X_i \ge t) \le \exp(-(1/36) \min(t^2 / \sum_{i \in s} K_i^2,
t / \max_{i \in s} K_i))$. -/
theorem bernstein_orliczPsi1_sum_ge_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {K : ι → ℝ} {s : Finset ι}
    (hs : s.Nonempty) (hindep : iIndepFun X P)
    (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) P) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (hK : ∀ i ∈ s, 0 < K i)
    (hnorm : ∀ i ∈ s, eLuxemburgNorm (expPowerYoung 1) (X i) P ≤ ENNReal.ofReal (K i))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-(1 / 36 : ℝ) * min (t ^ 2 / ∑ i ∈ s, K i ^ 2) (t / s.sup' hs K)) := by
  let Kmax : ℝ := s.sup' hs K
  let S : ℝ := ∑ i ∈ s, K i ^ 2
  let V : ℝ := 9 * S
  obtain ⟨i₀, hi₀⟩ := hs
  have hKmax_pos : 0 < Kmax := lt_of_lt_of_le (hK i₀ hi₀) (Finset.le_sup' K hi₀)
  have hS_pos : 0 < S := lt_of_lt_of_le (sq_pos_of_pos (hK i₀ hi₀))
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg (K i)) hi₀)
  have hsub : ∀ i ∈ s, TauCeti.Probability.HasSubexponentialMGF (X i) (3 * K i) P := fun i hi ↦
    hasSubexponentialMGF_of_eLuxemburgNorm_expPowerYoung_one (hK i hi) (hX i hi) (hmean i hi)
      (hnorm i hi)
  let θ : ℝ := min (t / (2 * V)) (1 / (3 * Kmax))
  have hθ_nonneg : 0 ≤ θ := le_min (by positivity) (by positivity)
  have hθ_le : ∀ i ∈ s, |θ| ≤ (3 * K i)⁻¹ := fun i hi ↦ by
    rw [abs_of_nonneg hθ_nonneg, ← one_div]
    exact (min_le_right _ _).trans (one_div_le_one_div_of_le (mul_pos (by norm_num) (hK i hi))
      (mul_le_mul_of_nonneg_left (Finset.le_sup' K hi) (by norm_num)))
  have hint : Integrable (fun ω ↦ Real.exp (θ * ∑ i ∈ s, X i ω)) P :=
    hindep.integrable_exp_mul_sum_of_aemeasurable (fun i hi ↦ (hX i hi).aemeasurable)
      fun i hi ↦ by simpa [hmean i hi] using (hsub i hi).integrable_exp_mul_centered θ (hθ_le i hi)
  have hmgf : mgf (fun ω ↦ ∑ i ∈ s, X i ω) P θ ≤ Real.exp (V * θ ^ 2) := by
    rw [hindep.mgf_sum_of_aemeasurable (fun i hi ↦ (hX i hi).aemeasurable)]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg) fun i hi ↦ by
      simpa [hmean i hi] using (hsub i hi).centered_mgf_le θ (hθ_le i hi)).trans_eq ?_
    rw [← Real.exp_sum]; congr 1; dsimp only [V, S]; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine (((measure_ge_le_exp_mul_mgf t hθ_nonneg hint).trans
    (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)).trans_eq
    (Real.exp_add _ _).symm).trans (Real.exp_le_exp.2 ?_)
  rcases le_total (t / (2 * V)) (1 / (3 * Kmax)) with hle | hle
  · rw [show θ = t / (2 * V) from min_eq_left hle,
      show -(t / (2 * V)) * t + V * (t / (2 * V)) ^ 2 = -(1 / 36 : ℝ) * (t ^ 2 / S) by
        dsimp only [V]; field_simp [hS_pos.ne']; ring]
    exact mul_le_mul_of_nonpos_left (min_le_left _ _) (by norm_num)
  · rw [show θ = 1 / (3 * Kmax) from min_eq_right hle]
    have hV_le : (1 / (3 * Kmax)) * (2 * V) ≤ t := (le_div_iff₀ (by positivity)).1 hle
    have hquad : V * (1 / (3 * Kmax)) ^ 2 ≤ (1 / 2 : ℝ) * (1 / (3 * Kmax)) * t := by
      nlinarith [show (0 : ℝ) ≤ 1 / (3 * Kmax) by positivity]
    exact (by nlinarith [div_nonneg ht hKmax_pos.le,
        show (1 / (3 * Kmax)) * t = (1 / 3 : ℝ) * (t / Kmax) by ring] :
      -(1 / (3 * Kmax)) * t + V * (1 / (3 * Kmax)) ^ 2 ≤ -(1 / 36 : ℝ) * (t / Kmax)).trans
      (mul_le_mul_of_nonpos_left (min_le_right _ _) (by norm_num))

/-- Lower-tail Bernstein inequality for independent centered $\psi_1$-Orlicz random variables
with possibly non-uniform bounds $K_i > 0$. -/
theorem bernstein_orliczPsi1_sum_le_neg_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {K : ι → ℝ} {s : Finset ι}
    (hs : s.Nonempty) (hindep : iIndepFun X P)
    (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) P) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (hK : ∀ i ∈ s, 0 < K i)
    (hnorm : ∀ i ∈ s, eLuxemburgNorm (expPowerYoung 1) (X i) P ≤ ENNReal.ofReal (K i))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∑ i ∈ s, X i ω ≤ -t} ≤
      Real.exp (-(1 / 36 : ℝ) * min (t ^ 2 / ∑ i ∈ s, K i ^ 2) (t / s.sup' hs K)) := by
  rw [show {ω | ∑ i ∈ s, X i ω ≤ -t} = {ω | t ≤ ∑ i ∈ s, (-X i) ω} from by
    ext ω; simp [Finset.sum_neg_distrib, le_neg]]
  exact bernstein_orliczPsi1_sum_ge_le hs (hindep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg)
    (fun i hi ↦ (hX i hi).neg) (fun i hi ↦ by simp [integral_neg, hmean i hi]) hK
    (fun i hi ↦ (eLuxemburgNorm_neg (expPowerYoung 1) (X i) P).symm ▸ hnorm i hi) ht

/-- Two-sided Bernstein inequality for independent centered $\psi_1$-Orlicz random variables
with possibly non-uniform bounds $K_i > 0$. -/
theorem bernstein_orliczPsi1_abs_sum_ge_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {K : ι → ℝ} {s : Finset ι}
    (hs : s.Nonempty) (hindep : iIndepFun X P)
    (hX : ∀ i ∈ s, AEStronglyMeasurable (X i) P) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (hK : ∀ i ∈ s, 0 < K i)
    (hnorm : ∀ i ∈ s, eLuxemburgNorm (expPowerYoung 1) (X i) P ≤ ENNReal.ofReal (K i))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-(1 / 36 : ℝ) * min (t ^ 2 / ∑ i ∈ s, K i ^ 2) (t / s.sup' hs K)) := by
  have hsub : {ω | t ≤ |∑ i ∈ s, X i ω|} ⊆
      {ω | t ≤ ∑ i ∈ s, X i ω} ∪ {ω | ∑ i ∈ s, X i ω ≤ -t} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.1 hω with h | h; exacts [Or.inl h, Or.inr (by linarith)]
  linarith [(measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _),
    add_le_add (bernstein_orliczPsi1_sum_ge_le hs hindep hX hmean hK hnorm ht)
      (bernstein_orliczPsi1_sum_le_neg_le hs hindep hX hmean hK hnorm ht)]

end BernsteinInequality

/-! ### 4. Hanson--Wright Inequality for $\psi_2$-Orlicz Random Vectors -/

section HansonWright

/-- Hanson--Wright inequality in rational sub-gamma form for independent centered
$\psi_2$-Orlicz coordinates ($\|\xi_i\|_{\psi_2}^{\mathrm{ext}} \le K$), valid for every
$n \times n$ real matrix $A$ and $K \ge 0$, $t \ge 0$. -/
theorem hansonWright_orliczPsi2_subGamma {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Fin n → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hindep : iIndepFun ξ P) (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    (hnorm : ∀ i, eLuxemburgNorm (expPowerYoung 2) (ξ i) P ≤ ENNReal.ofReal K)
    (A : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm A ξ ω - ∫ ω', quadForm A ξ ω' ∂P|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (32768 * K ^ 4 * (∑ i : Fin n, ∑ j : Fin n, A i j ^ 2) +
        64 * K ^ 2 * Matrix.spectralNorm A * t))) := by
  have hsg : ∀ i, HasSubgaussianMGF (ξ i) ⟨8 * K ^ 2, by positivity⟩ P := fun i ↦
    hasSubgaussianMGF_of_eLuxemburgNorm_expPowerYoung_two (hξ i) (hmean i) hK (hnorm i)
  open scoped Matrix.Norms.L2Operator in
  refine (hindep.measureReal_abs_quadForm_sub_integral_ge_le hsg A ht).trans_eq ?_
  rw [← Matrix.spectralNorm_eq_l2OpNorm A]
  change 2 * Real.exp (-t ^ 2 / (2 * (512 * (8 * K ^ 2) ^ 2 *
    (∑ i : Fin n, ∑ j : Fin n, A i j ^ 2) + 8 * (8 * K ^ 2) * Matrix.spectralNorm A * t))) = _
  congr 4; ring

/-- Hanson--Wright inequality in two-regime form for independent centered $\psi_2$-Orlicz
coordinates ($\|\xi_i\|_{\psi_2}^{\mathrm{ext}} \le K$, $K > 0$) and a nonzero matrix $A \ne 0$:
$\mathbb{P}(|\xi^\top A \xi - \mathbb{E}[\xi^\top A \xi]| \ge t) \le
2 \exp(-(1/131072) \min(t^2 / (K^4 \|A\|_F^2), t / (K^2 \|A\|)))$ for all $t \ge 0$. -/
theorem hansonWright_orliczPsi2 {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Fin n → Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hindep : iIndepFun ξ P) (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    (hnorm : ∀ i, eLuxemburgNorm (expPowerYoung 2) (ξ i) P ≤ ENNReal.ofReal K)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm A ξ ω - ∫ ω', quadForm A ξ ω' ∂P|} ≤
      2 * Real.exp (-(1 / 131072 : ℝ) * min
        (t ^ 2 / (K ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2))
        (t / (K ^ 2 * Matrix.spectralNorm A))) := by
  let c : ℝ≥0 := ⟨8 * K ^ 2, by positivity⟩
  have hsg : ∀ i, HasSubgaussianMGF (ξ i) c P := fun i ↦
    hasSubgaussianMGF_of_eLuxemburgNorm_expPowerYoung_two (hξ i) (hmean i) hK.le (hnorm i)
  have hS_pos : 0 < Matrix.spectralNorm A := lt_of_le_of_ne (Matrix.spectralNorm_nonneg A)
    (Ne.symm (mt (Matrix.spectralNorm_eq_zero_iff A).1 hA))
  open scoped Matrix.Norms.L2Operator in
  refine (hindep.measureReal_abs_quadForm_sub_integral_ge_le_of_hasSubgaussianMGF hsg
    (show (0 : ℝ) < c from show (0 : ℝ) < 8 * K ^ 2 by positivity) hA ht).trans ?_
  rw [← Matrix.spectralNorm_eq_l2OpNorm A]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
  change -(1 / 2048 : ℝ) * min (t ^ 2 / ((8 * K ^ 2) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2))
    (t / ((8 * K ^ 2) * Matrix.spectralNorm A)) ≤ _
  have hmin : (1 / 64 : ℝ) * min (t ^ 2 / (K ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2))
      (t / (K ^ 2 * Matrix.spectralNorm A)) ≤
      min (t ^ 2 / ((8 * K ^ 2) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2))
        (t / ((8 * K ^ 2) * Matrix.spectralNorm A)) :=
    le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq (by ring))
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
        ((show (1 / 64 : ℝ) * (t / (K ^ 2 * Matrix.spectralNorm A)) =
          t / (64 * K ^ 2 * Matrix.spectralNorm A) by ring) ▸
          div_le_div_of_nonneg_left ht (by positivity)
            (by nlinarith [mul_pos (sq_pos_of_pos hK) hS_pos])))
  linarith

/-- For independent centered $\psi_2$-Orlicz coordinates with unit variance,
$\mathbb{E}[\xi^\top A \xi] = \mathrm{tr}(A)$. -/
lemma integral_quadForm_eq_trace_of_eLuxemburgNorm_two {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Fin n → Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hindep : iIndepFun ξ P) (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hvar : ∀ i, Var[ξ i; P] = 1)
    (hnorm : ∀ i, eLuxemburgNorm (expPowerYoung 2) (ξ i) P ≤ ENNReal.ofReal K)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, quadForm A ξ ω ∂P = A.trace := by
  have hsg : ∀ i, HasSubgaussianMGF (ξ i) ⟨8 * K ^ 2, by positivity⟩ P := fun i ↦
    hasSubgaussianMGF_of_eLuxemburgNorm_expPowerYoung_two (hξ i) (hmean i) hK (hnorm i)
  rw [integral_quadForm_eq_sum_diag A hindep (fun i ↦ (hsg i).integrable)
    (fun i ↦ ((hsg i).memLp 2).integrable_sq) hmean]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv := variance_eq_sub ((hsg i).memLp 2)
  rw [hvar i, hmean i, zero_pow two_ne_zero, sub_zero] at hv
  rw [show ∫ ω, ξ i ω ^ 2 ∂P = 1 by simpa [Pi.pow_apply] using hv.symm, mul_one]

/-- Hanson--Wright inequality in two-regime form for independent centered unit-variance
$\psi_2$-Orlicz coordinates ($\|\xi_i\|_{\psi_2}^{\mathrm{ext}} \le K$, $K > 0$) and $A \ne 0$:
$\mathbb{P}(|\xi^\top A \xi - \mathrm{tr}(A)| \ge t) \le
2 \exp(-(1/131072) \min(t^2 / (K^4 \|A\|_F^2), t / (K^2 \|A\|)))$ for all $t \ge 0$. -/
theorem hansonWright_orliczPsi2_unitVar {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Fin n → Ω → ℝ} {K : ℝ} (hK : 0 < K)
    (hindep : iIndepFun ξ P) (hξ : ∀ i, AEStronglyMeasurable (ξ i) P)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hvar : ∀ i, Var[ξ i; P] = 1)
    (hnorm : ∀ i, eLuxemburgNorm (expPowerYoung 2) (ξ i) P ≤ ENNReal.ofReal K)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |quadForm A ξ ω - A.trace|} ≤
      2 * Real.exp (-(1 / 131072 : ℝ) * min
        (t ^ 2 / (K ^ 4 * ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2))
        (t / (K ^ 2 * Matrix.spectralNorm A))) := by
  rw [← integral_quadForm_eq_trace_of_eLuxemburgNorm_two hK.le hindep hξ hmean hvar hnorm A]
  exact hansonWright_orliczPsi2 hK hindep hξ hmean hnorm hA ht

end HansonWright

end Papers.arxiv_2410_05567
