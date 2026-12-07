module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei You, "Epistemic Throughput: Fundamental
   Limits of Attention-Constrained Inference", arXiv:2602.09127 (v1),
   https://arxiv.org/abs/2602.09127v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Statistics.Sequential.InformationBound
public import Papers.arxiv_2602_09127.Defs
public import Papers.arxiv_2602_09127.InformationTools
public import Papers.arxiv_2602_09127.OrderQuantiles
public import Papers.arxiv_2602_09127.SigmoidKLBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bayes-Consistent Weak Screening and Quality Asymptotics

Existence, uniqueness, symmetry, and quadratic $O(\varepsilon^2)$ shift bound for the
Bayes-consistent log-odds intercept $s_\varepsilon$ solving
$\mathbb{E}[\sigma(s_\varepsilon + \varepsilon G)] = p$, together with the repaired
weak-screening predicate `IsWeakScreeningRecord` and the quadratic screening-quality asymptotic
$J(\varepsilon) \sim \frac{p (1 - p) \varepsilon^2}{2 \ln 2}$ for `arXiv:2602.09127v1`.

## Main declarations

- `Papers.arxiv_2602_09127.continuous_integral_sigmoid`, `strictMono_integral_sigmoid`,
  `tendsto_integral_sigmoid_atBot`, `tendsto_integral_sigmoid_atTop`,
  `existsUnique_integral_sigmoid_eq`: monotonicity, boundary limits, and unique solvability of
  $\int \sigma(s + \varepsilon g) \, d\mu(g) = p$.
- `Papers.arxiv_2602_09127.bayesConsistentIntercept`,
  `integral_sigmoid_bayesConsistentIntercept`, `eq_bayesConsistentIntercept_iff`,
  `bayesConsistentIntercept_zero`, `bayesConsistentIntercept_half_of_symmetric`,
  `abs_bayesConsistentIntercept_sub_logit_le`: unique Bayes-consistent intercept $s_\varepsilon$ and
  quadratic shift bound $|s_\varepsilon - \mathrm{logit}(p)| \le C \varepsilon^2$.
- `Papers.arxiv_2602_09127.IsWeakScreeningRecord`,
  `IsUnshiftedWeakScreening.toIsWeakScreeningRecord`,
  `isWeakScreeningRecord_iff_unshifted_of_half_symmetric`: Bayes-consistent weak screening and
  equivalence with unshifted `asmp:weak-screening` when $p = 1 / 2$ and $G$ is symmetric.
- `Papers.arxiv_2602_09127.weakScreeningQuality`,
  `IsWeakScreeningRecord.screeningQuality_eq`, `weakScreeningQuality_pos`,
  `abs_weakScreeningQuality_sub_le`, `screeningQuality_asymptotic`: law-intrinsic weak screening
  quality $J(\varepsilon)$ and $\varepsilon \to 0^+$ asymptotics.

## Source correspondence

- `sections/theory.tex`: weak screening `\label{asmp:weak-screening}`.
- `sections/appendices.tex`: screening quality expansion in the proof of
  `\label{thm:score-achievability}` (lines 443–471).

## Formalization Notes

- Unshifted log-odds intercept repair for `\label{asmp:weak-screening}`
  (`sections/theory.tex:121-128`): replacing `logit p` with
  `bayesConsistentIntercept (P.map G) p ε` resolves the $p \neq 1 / 2$ mean-calibration obstruction
  while preserving `s_ε = logit p` when $p = 1 / 2$ and $G$ is symmetric and satisfying
  $|s_\varepsilon - \mathrm{logit}(p)| = O(\varepsilon^2)$.
-/

public section

namespace Papers.arxiv_2602_09127

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

section WeakScreeningAndIntercept

private lemma integrable_id_of_integrable_abs_cube {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hcube : Integrable (fun g : ℝ ↦ |g| ^ 3) μ) : Integrable (fun g : ℝ ↦ g) μ :=
  ((integrable_const (1 : ℝ)).add hcube).mono' aestronglyMeasurable_id
    (Filter.Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply]
      by_cases hg : |g| ≤ 1
      · linarith [pow_nonneg (abs_nonneg g) 3]
      · push Not at hg; linarith [pow_le_pow_right₀ hg.le (by norm_num : 1 ≤ 3)])

private lemma integrable_sq_of_integrable_abs_cube {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hcube : Integrable (fun g : ℝ ↦ |g| ^ 3) μ) : Integrable (fun g : ℝ ↦ g ^ 2) μ :=
  ((integrable_const (1 : ℝ)).add hcube).mono' (continuous_pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg g), Pi.add_apply, ← sq_abs]
      by_cases hg : |g| ≤ 1
      · have hle : |g| ^ 2 ≤ 1 := by nlinarith [abs_nonneg g]
        linarith [pow_nonneg (abs_nonneg g) 3]
      · push Not at hg; linarith [pow_le_pow_right₀ hg.le (by norm_num : 2 ≤ 3)])

private lemma integrable_sigmoid_affine (μ : Measure ℝ) [IsFiniteMeasure μ] (s ε : ℝ) :
    Integrable (fun g : ℝ ↦ Real.sigmoid (s + ε * g)) μ :=
  Integrable.of_bound (continuous_sigmoid.comp
    (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun g ↦
      by rw [Real.norm_of_nonneg (Real.sigmoid_nonneg _)]; exact Real.sigmoid_le_one _)


/-- Continuity of the expected logistic score
$s \mapsto \int \sigma(s + \varepsilon g) \, d\mu(g)$. -/
theorem continuous_integral_sigmoid (μ : Measure ℝ) [IsFiniteMeasure μ] (ε : ℝ) :
    Continuous (fun s : ℝ ↦ ∫ g, Real.sigmoid (s + ε * g) ∂μ) :=
  continuous_of_dominated
    (fun _ ↦ (continuous_sigmoid.comp
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦
      by rw [Real.norm_of_nonneg (Real.sigmoid_nonneg _)]; exact Real.sigmoid_le_one _)
    (integrable_const (1 : ℝ))
    (Filter.Eventually.of_forall fun _ ↦
      continuous_sigmoid.comp (continuous_id.add continuous_const))

/-- Strict monotonicity of $s \mapsto \int \sigma(s + \varepsilon g) \, d\mu(g)$ under any
probability measure $\mu$. -/
theorem strictMono_integral_sigmoid (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε : ℝ) :
    StrictMono (fun s : ℝ ↦ ∫ g, Real.sigmoid (s + ε * g) ∂μ) := fun s₁ s₂ hs ↦ by
  rw [← sub_pos, ← integral_sub (integrable_sigmoid_affine μ s₂ ε)
      (integrable_sigmoid_affine μ s₁ ε),
    integral_pos_iff_support_of_nonneg
      (fun g ↦ sub_nonneg.2 (Real.sigmoid_monotone (by linarith)))
      ((integrable_sigmoid_affine μ s₂ ε).sub (integrable_sigmoid_affine μ s₁ ε)),
    show Function.support (fun g : ℝ ↦ Real.sigmoid (s₂ + ε * g) - Real.sigmoid (s₁ + ε * g)) =
      Set.univ by
      ext g; simp [(sub_pos.2 (Real.sigmoid_strictMono (by linarith :
        s₁ + ε * g < s₂ + ε * g))).ne']]
  simp

/-- As $s \to -\infty$, $\int \sigma(s + \varepsilon g) \, d\mu(g) \to 0$. -/
theorem tendsto_integral_sigmoid_atBot (μ : Measure ℝ) [IsFiniteMeasure μ] (ε : ℝ) :
    Tendsto (fun s : ℝ ↦ ∫ g, Real.sigmoid (s + ε * g) ∂μ) atBot (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun s g : ℝ ↦ Real.sigmoid (s + ε * g)) (f := fun _ : ℝ ↦ (0 : ℝ))
    (l := (atBot : Filter ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall fun _ ↦ (continuous_sigmoid.comp
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦
      by rw [Real.norm_of_nonneg (Real.sigmoid_nonneg _)]; exact Real.sigmoid_le_one _)
    (integrable_const (1 : ℝ))
    (Filter.Eventually.of_forall fun g ↦
      Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right atBot (ε * g) tendsto_id))

/-- As $s \to +\infty$, $\int \sigma(s + \varepsilon g) \, d\mu(g) \to 1$ under any probability
measure $\mu$. -/
theorem tendsto_integral_sigmoid_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε : ℝ) :
    Tendsto (fun s : ℝ ↦ ∫ g, Real.sigmoid (s + ε * g) ∂μ) atTop (𝓝 1) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun s g : ℝ ↦ Real.sigmoid (s + ε * g)) (f := fun _ : ℝ ↦ (1 : ℝ))
    (l := (atTop : Filter ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall fun _ ↦ (continuous_sigmoid.comp
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦
      by rw [Real.norm_of_nonneg (Real.sigmoid_nonneg _)]; exact Real.sigmoid_le_one _)
    (integrable_const (1 : ℝ))
    (Filter.Eventually.of_forall fun g ↦
      Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right atTop (ε * g) tendsto_id))

/-- Existence and uniqueness of the Bayes-consistent log-odds intercept solving
$\int \sigma(s + \varepsilon g) \, d\mu(g) = p$ for $p \in (0, 1)$. -/
theorem existsUnique_integral_sigmoid_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (ε : ℝ) :
    ∃! s : ℝ, ∫ g, Real.sigmoid (s + ε * g) ∂μ = p := by
  obtain ⟨a, ha⟩ := ((tendsto_order.1 (tendsto_integral_sigmoid_atBot μ ε)).2 p hp.1).exists
  obtain ⟨b, hb⟩ := ((tendsto_order.1 (tendsto_integral_sigmoid_atTop μ ε)).1 p hp.2).exists
  have hab : a ≤ b := le_of_not_gt fun hgt ↦
    not_lt_of_ge ((strictMono_integral_sigmoid μ ε hgt).le) (ha.trans hb)
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc hab
    (continuous_integral_sigmoid μ ε).continuousOn ⟨ha.le, hb.le⟩
  exact ⟨s, hs, fun s' hs' ↦ (strictMono_integral_sigmoid μ ε).injective (hs'.trans hs.symm)⟩

/-- Unique Bayes-consistent log-odds intercept $s_\varepsilon$ solving
$\int \sigma(s_\varepsilon + \varepsilon g) \, d\mu(g) = p$ for $p \in (0, 1)$, falling back to
`logit p` outside the probability/prevalence domain. -/
noncomputable def bayesConsistentIntercept (μ : Measure ℝ) (p ε : ℝ) : ℝ := by
  classical
  exact if h : ∃ s : ℝ, ∫ g, Real.sigmoid (s + ε * g) ∂μ = p then Classical.choose h else logit p

/-- Defining integral equation for `bayesConsistentIntercept`. -/
theorem integral_sigmoid_bayesConsistentIntercept (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (ε : ℝ) :
    ∫ g, Real.sigmoid (bayesConsistentIntercept μ p ε + ε * g) ∂μ = p := by
  classical
  obtain ⟨s, hs, _⟩ := existsUnique_integral_sigmoid_eq μ hp ε
  have hex : ∃ s' : ℝ, ∫ g, Real.sigmoid (s' + ε * g) ∂μ = p := ⟨s, hs⟩
  change ∫ g, Real.sigmoid ((if h : ∃ s' : ℝ, ∫ g, Real.sigmoid (s' + ε * g) ∂μ = p
    then Classical.choose h else logit p) + ε * g) ∂μ = p
  rw [dite_eq_left hex]; exact Classical.choose_spec hex

/-- Characterization of `bayesConsistentIntercept` by the integral equation. -/
theorem eq_bayesConsistentIntercept_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {s ε : ℝ} :
    ∫ g, Real.sigmoid (s + ε * g) ∂μ = p ↔ s = bayesConsistentIntercept μ p ε :=
  ⟨fun hs ↦ (strictMono_integral_sigmoid μ ε).injective
    (hs.trans (integral_sigmoid_bayesConsistentIntercept μ hp ε).symm),
    fun h ↦ h ▸ integral_sigmoid_bayesConsistentIntercept μ hp ε⟩

@[simp]
theorem bayesConsistentIntercept_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    bayesConsistentIntercept μ p 0 = logit p := by
  symm; rw [← eq_bayesConsistentIntercept_iff μ hp]; simp [sigmoid_logit hp]

/-- When $p = 1 / 2$ and $\mu$ is symmetric ($\mu_\#(-{\cdot}) = \mu$), the Bayes-consistent
intercept vanishes and coincides with $\mathrm{logit}(1 / 2) = 0$. -/
theorem bayesConsistentIntercept_half_of_symmetric {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : μ.map Neg.neg = μ) (ε : ℝ) :
    bayesConsistentIntercept μ (1 / 2) ε = 0 ∧
      bayesConsistentIntercept μ (1 / 2) ε = logit (1 / 2) := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hlog : logit (1 / 2) = 0 := by
    rw [logit_def, show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.log_one]
  have hint_zero : ∫ g, Real.sigmoid (0 + ε * g) ∂μ = 1 / 2 := by
    have hmap : ∫ g, Real.sigmoid (ε * g) ∂(μ.map Neg.neg) = ∫ g, Real.sigmoid (ε * -g) ∂μ :=
      integral_map measurable_neg.aemeasurable (by fun_prop)
    rw [hsym] at hmap
    have hneg : ∫ g, Real.sigmoid (ε * -g) ∂μ = 1 - ∫ g, Real.sigmoid (ε * g) ∂μ := by
      calc ∫ g, Real.sigmoid (ε * -g) ∂μ
          = ∫ g, (1 - Real.sigmoid (ε * g)) ∂μ := integral_congr_ae
              (Filter.Eventually.of_forall fun g ↦
                by dsimp only; rw [show ε * -g = -(ε * g) by ring, Real.sigmoid_neg])
        _ = (∫ _ : ℝ, (1 : ℝ) ∂μ) - ∫ g, Real.sigmoid (ε * g) ∂μ := integral_sub
              (integrable_const 1) ((integrable_sigmoid_affine μ 0 ε).congr
                (Filter.Eventually.of_forall fun g ↦ by simp))
        _ = 1 - ∫ g, Real.sigmoid (ε * g) ∂μ := by simp
    simp only [zero_add]; linarith
  have hz := ((eq_bayesConsistentIntercept_iff μ hp).1 hint_zero).symm
  exact ⟨hz, hz.trans hlog.symm⟩

/-- Quadratic shift bound $|s_\varepsilon - \mathrm{logit}(p)| \le C \varepsilon^2$ for centered
square-integrable score laws. -/
theorem abs_bayesConsistentIntercept_sub_logit_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hmean : ∫ g, g ∂μ = 0) (hL2 : MemLp id 2 μ) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Icc 0 ε₀,
      |bayesConsistentIntercept μ p ε - logit p| ≤ C * ε ^ 2 := by
  have hint1 : Integrable (fun g : ℝ ↦ g) μ := hL2.integrable one_le_two
  have hint2 : Integrable (fun g : ℝ ↦ g ^ 2) μ := by simpa using hL2.integrable_sq
  let V : ℝ := ∫ g, g ^ 2 ∂μ
  have hV_nn : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  let s0 : ℝ := logit p
  let c_p : ℝ := p * (1 - p)
  have hcp_pos : 0 < c_p := mul_pos hp.1 (sub_pos.2 hp.2)
  let C : ℝ := (V + 1) / (2 * c_p)
  have hC_pos : 0 < C := div_pos (by linarith) (by positivity)
  refine ⟨C, hC_pos, (C + 1)⁻¹, inv_pos.2 (by linarith), fun ε hε ↦ ?_⟩
  have hCε_le : C * ε ≤ 1 := by
    have : (C + 1) * ε ≤ (C + 1) * (C + 1)⁻¹ := mul_le_mul_of_nonneg_left hε.2 (by linarith)
    rw [mul_inv_cancel₀ (by linarith)] at this; nlinarith [hε.1]
  have hbound_shift : ∀ Δ : ℝ,
      |(∫ g, Real.sigmoid (s0 + Δ + ε * g) ∂μ) - p - c_p * Δ| ≤
        (1 / 4) * Δ ^ 2 + (1 / 4) * V * ε ^ 2 := fun Δ ↦ by
    let R : ℝ → ℝ := fun g ↦ Real.sigmoid (s0 + Δ + ε * g) - p - c_p * (Δ + ε * g)
    have hi_sig := integrable_sigmoid_affine μ (s0 + Δ) ε
    have hi_lin : Integrable (fun g ↦ (c_p * ε) * g) μ := hint1.const_mul _
    have h12 : Integrable (fun g ↦ Real.sigmoid (s0 + Δ + ε * g) - p) μ :=
      hi_sig.sub (integrable_const p)
    have h123 : Integrable (fun g ↦ Real.sigmoid (s0 + Δ + ε * g) - p - c_p * Δ) μ :=
      h12.sub (integrable_const (c_p * Δ))
    have hR_int : Integrable R μ :=
      (h123.sub hi_lin).congr (Filter.Eventually.of_forall fun g ↦ by dsimp [R]; ring)
    have hR_val : ∫ g, R g ∂μ = (∫ g, Real.sigmoid (s0 + Δ + ε * g) ∂μ) - p - c_p * Δ := by
      rw [show R = fun g ↦ (Real.sigmoid (s0 + Δ + ε * g) - p - c_p * Δ) - (c_p * ε) * g
          by ext g; dsimp [R]; ring,
        integral_sub h123 hi_lin, integral_sub h12 (integrable_const _),
        integral_sub hi_sig (integrable_const p), integral_const, integral_const, probReal_univ,
        one_smul, one_smul, integral_const_mul, hmean]; ring
    rw [← hR_val]
    calc |∫ g, R g ∂μ| ≤ ∫ g, |R g| ∂μ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm R
      _ ≤ ∫ g, ((1 / 4) * Δ ^ 2 + ((1 / 4) * ε ^ 2) * g ^ 2) ∂μ :=
          integral_mono hR_int.abs ((integrable_const _).add (hint2.const_mul _)) fun g ↦ by
            have ht := sigmoid_taylor_bound s0 (Δ + ε * g)
            rw [sigmoid_logit hp, show s0 + (Δ + ε * g) = s0 + Δ + ε * g by ring] at ht
            dsimp [R, c_p]; nlinarith [sq_nonneg (Δ - ε * g)]
      _ = (1 / 4) * Δ ^ 2 + (1 / 4) * V * ε ^ 2 := by
          rw [integral_add (integrable_const _) (hint2.const_mul _), integral_const,
            probReal_univ, one_smul, integral_const_mul]; ring
  have herr_le : (1 / 4) * (C * ε ^ 2) ^ 2 + (1 / 4) * V * ε ^ 2 ≤ c_p * (C * ε ^ 2) := by
    have hCcp : c_p * C = (V + 1) / 2 := by dsimp [C]; field_simp [hcp_pos.ne']
    have hCε2 : (C * ε) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hC_pos.le hε.1]
    calc (1 / 4) * (C * ε ^ 2) ^ 2 + (1 / 4) * V * ε ^ 2
        = ((1 / 4) * (C * ε) ^ 2 + (1 / 4) * V) * ε ^ 2 := by ring
      _ ≤ ((V + 1) / 2) * ε ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ε)
      _ = c_p * (C * ε ^ 2) := by rw [← hCcp]; ring
  have hup : bayesConsistentIntercept μ p ε ≤ s0 + C * ε ^ 2 := by
    rw [← (strictMono_integral_sigmoid μ ε).le_iff_le,
      integral_sigmoid_bayesConsistentIntercept μ hp ε]
    linarith [(abs_le.1 (hbound_shift (C * ε ^ 2))).1]
  have hlow : s0 - C * ε ^ 2 ≤ bayesConsistentIntercept μ p ε := by
    rw [← (strictMono_integral_sigmoid μ ε).le_iff_le,
      integral_sigmoid_bayesConsistentIntercept μ hp ε]
    have hb := (abs_le.1 (hbound_shift (-(C * ε ^ 2)))).2
    rw [show (-(C * ε ^ 2)) ^ 2 = (C * ε ^ 2) ^ 2 by ring,
      show s0 + -(C * ε ^ 2) = s0 - C * ε ^ 2 by ring] at hb; linarith
  exact abs_le.2 ⟨by dsimp [s0] at hlow; linarith, by dsimp [s0] at hup; linarith⟩

/-- Bayes-consistent weak-screening record (`asmp:weak-screening`): single-record screening pair
$(T, Z)$ with prevalence $p \in (0, 1)$, standardized atomless score $G$, and
$\mathrm{logit}(\eta(Z)) = s_\varepsilon + \varepsilon G$ almost surely where $s_\varepsilon$ is
the unique Bayes-consistent intercept `bayesConsistentIntercept (P.map G) p ε`. -/
def IsWeakScreeningRecord {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (P : Measure Ω) (T : Ω → Bool) (Z : Ω → 𝓩) (G : Ω → ℝ) (p ε : ℝ) : Prop :=
  p ∈ Set.Ioo 0 1 ∧ 0 ≤ ε ∧ Measurable T ∧ Measurable Z ∧ Measurable G ∧
    P.real {ω | T ω = true} = p ∧
    (∀ᵐ ω ∂P, bayesScore P T Z (Z ω) ∈ Set.Ioo 0 1 ∧
      logit (bayesScore P T Z (Z ω)) = bayesConsistentIntercept (P.map G) p ε + ε * G ω) ∧
    (∫ ω, G ω ∂P = 0) ∧ (∫ ω, (G ω) ^ 2 ∂P = 1) ∧
    Integrable (fun ω ↦ |G ω| ^ 3) P ∧ Continuous (cdf (P.map G))

lemma isWeakScreeningRecord_def {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (P : Measure Ω) (T : Ω → Bool) (Z : Ω → 𝓩) (G : Ω → ℝ) (p ε : ℝ) :
    IsWeakScreeningRecord P T Z G p ε =
      (p ∈ Set.Ioo 0 1 ∧ 0 ≤ ε ∧ Measurable T ∧ Measurable Z ∧ Measurable G ∧
        P.real {ω | T ω = true} = p ∧
        (∀ᵐ ω ∂P, bayesScore P T Z (Z ω) ∈ Set.Ioo 0 1 ∧
          logit (bayesScore P T Z (Z ω)) = bayesConsistentIntercept (P.map G) p ε + ε * G ω) ∧
        (∫ ω, G ω ∂P = 0) ∧ (∫ ω, (G ω) ^ 2 ∂P = 1) ∧
        Integrable (fun ω ↦ |G ω| ^ 3) P ∧ Continuous (cdf (P.map G))) := by rfl

@[simp]
theorem isWeakScreeningRecord_iff {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    {P : Measure Ω} {T : Ω → Bool} {Z : Ω → 𝓩} {G : Ω → ℝ} {p ε : ℝ} :
    IsWeakScreeningRecord P T Z G p ε ↔
      p ∈ Set.Ioo 0 1 ∧ 0 ≤ ε ∧ Measurable T ∧ Measurable Z ∧ Measurable G ∧
        P.real {ω | T ω = true} = p ∧
        (∀ᵐ ω ∂P, bayesScore P T Z (Z ω) ∈ Set.Ioo 0 1 ∧
          logit (bayesScore P T Z (Z ω)) = bayesConsistentIntercept (P.map G) p ε + ε * G ω) ∧
        (∫ ω, G ω ∂P = 0) ∧ (∫ ω, (G ω) ^ 2 ∂P = 1) ∧
        Integrable (fun ω ↦ |G ω| ^ 3) P ∧ Continuous (cdf (P.map G)) := by rfl

/-- Any record satisfying `IsUnshiftedWeakScreening` automatically satisfies
`IsWeakScreeningRecord` (with `logit p = bayesConsistentIntercept (P.map G) p ε`). -/
theorem IsUnshiftedWeakScreening.toIsWeakScreeningRecord {Ω 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓩] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → Bool} {Z : Ω → 𝓩} {G : Ω → ℝ} {p ε : ℝ}
    (h : IsUnshiftedWeakScreening P T Z G p ε) : IsWeakScreeningRecord P T Z G p ε := by
  rcases isUnshiftedWeakScreening_iff.1 h with
    ⟨hp, hε, hT, hZ, hG, hp_eq, hlog_ae, hmean, hsq, hcube, hcont⟩
  have _ : IsProbabilityMeasure (P.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  have hint_eq : ∫ g, Real.sigmoid (logit p + ε * g) ∂(P.map G) = p := by
    rw [integral_map hG.aemeasurable (by fun_prop),
      ← integral_congr_ae (hlog_ae.mono fun ω hω ↦ mem_Ioo_and_logit_eq_iff_eq_sigmoid.1 hω),
      integral_bayesScore_eq P hT hZ, hp_eq]
  have hs_eq := (eq_bayesConsistentIntercept_iff (P.map G) hp).1 hint_eq
  exact isWeakScreeningRecord_iff.2 ⟨hp, hε, hT, hZ, hG, hp_eq,
    hlog_ae.mono fun ω hω ↦ ⟨hω.1, hs_eq ▸ hω.2⟩, hmean, hsq, hcube, hcont⟩

/-- At symmetric prevalence $p = 1 / 2$ under a symmetric score law, `IsWeakScreeningRecord` and
`IsUnshiftedWeakScreening` coincide. -/
theorem isWeakScreeningRecord_iff_unshifted_of_half_symmetric {Ω 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓩] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → Bool} {Z : Ω → 𝓩} {G : Ω → ℝ} {ε : ℝ}
    (hsym : (P.map G).map Neg.neg = P.map G) :
    IsWeakScreeningRecord P T Z G (1 / 2) ε ↔ IsUnshiftedWeakScreening P T Z G (1 / 2) ε := by
  refine ⟨fun hw ↦ ?_, fun hu ↦ hu.toIsWeakScreeningRecord⟩
  rcases isWeakScreeningRecord_iff.1 hw with
    ⟨hp, hε, hT, hZ, hG, hp_eq, hlog_ae, hmean, hsq, hcube, hcont⟩
  have _ : IsProbabilityMeasure (P.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  have hs := (bayesConsistentIntercept_half_of_symmetric hsym ε).2
  exact isUnshiftedWeakScreening_iff.2 ⟨hp, hε, hT, hZ, hG, hp_eq,
    hlog_ae.mono fun ω hω ↦ ⟨hω.1, hs ▸ hω.2⟩, hmean, hsq, hcube, hcont⟩

/-- Law-intrinsic screening quality $J(\varepsilon) = \frac{1}{\ln 2} \int
\mathrm{binaryKLDiv}(\sigma(s_\varepsilon + \varepsilon g), p) \, d\mu_G(g)$ in bits. -/
noncomputable def weakScreeningQuality (μ_G : Measure ℝ) (p ε : ℝ) : ℝ :=
  (∫ g, InformationTheory.binaryKLDiv
    (Real.sigmoid (bayesConsistentIntercept μ_G p ε + ε * g)) p ∂μ_G) / Real.log 2

lemma weakScreeningQuality_def (μ_G : Measure ℝ) (p ε : ℝ) :
    weakScreeningQuality μ_G p ε =
      (∫ g, InformationTheory.binaryKLDiv
        (Real.sigmoid (bayesConsistentIntercept μ_G p ε + ε * g)) p ∂μ_G) / Real.log 2 := by rfl

private lemma integrable_binaryKLDiv_sigmoid (μ : Measure ℝ) [IsFiniteMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (s ε : ℝ) :
    Integrable (fun g : ℝ ↦ InformationTheory.binaryKLDiv (Real.sigmoid (s + ε * g)) p) μ :=
  Integrable.of_bound (InformationTheory.continuousOn_binaryKLDiv_prod.comp_continuous
      ((continuous_sigmoid.comp (continuous_const.add
        (continuous_const.mul continuous_id))).prodMk continuous_const)
      fun _ ↦ ⟨trivial, hp⟩).aestronglyMeasurable (-Real.log p - Real.log (1 - p))
    (Filter.Eventually.of_forall fun g ↦ by
      have hu : Real.sigmoid (s + ε * g) ∈ Set.Icc 0 1 :=
        ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
      rw [Real.norm_of_nonneg (InformationTheory.binaryKLDiv_nonneg hu hp)]
      exact binaryKLDiv_upper_bound hu hp)

/-- Under `IsWeakScreeningRecord P T Z G p ε`, `screeningQuality T Z P` depends only on
`(P.map G, p, ε)` and equals `weakScreeningQuality (P.map G) p ε`. -/
theorem IsWeakScreeningRecord.screeningQuality_eq {Ω 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓩] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → Bool} {Z : Ω → 𝓩} {G : Ω → ℝ} {p ε : ℝ} (h : IsWeakScreeningRecord P T Z G p ε) :
    screeningQuality T Z P = weakScreeningQuality (P.map G) p ε := by
  rcases isWeakScreeningRecord_iff.1 h with ⟨hp, _, hT, hZ, hG, hp_eq, hlog_ae, _⟩
  rw [screeningQuality_eq_integral_binaryKLDiv P hT hZ hp_eq hp, weakScreeningQuality_def]
  congr 1; set s := bayesConsistentIntercept (P.map G) p ε
  have hae : (fun ω ↦ InformationTheory.binaryKLDiv (bayesScore P T Z (Z ω)) p) =ᵐ[P]
      fun ω ↦ InformationTheory.binaryKLDiv (Real.sigmoid (s + ε * G ω)) p :=
    hlog_ae.mono fun ω hω ↦ by dsimp only; rw [mem_Ioo_and_logit_eq_iff_eq_sigmoid.1 hω]
  have hcont : Continuous
      fun g : ℝ ↦ InformationTheory.binaryKLDiv (Real.sigmoid (s + ε * g)) p :=
    InformationTheory.continuousOn_binaryKLDiv_prod.comp_continuous
      ((continuous_sigmoid.comp (continuous_const.add
        (continuous_const.mul continuous_id))).prodMk continuous_const) fun _ ↦ ⟨trivial, hp⟩
  exact (integral_congr_ae hae).trans
    (integral_map hG.aemeasurable hcont.aestronglyMeasurable).symm

/-- For any standardized score law ($\mathbb{E}[G] = 0$, $\mathbb{E}[G^2] = 1$), $p \in (0, 1)$,
and $\varepsilon \neq 0$, `weakScreeningQuality μ_G p ε` is strictly positive. -/
theorem weakScreeningQuality_pos {μ_G : Measure ℝ} [IsProbabilityMeasure μ_G]
    {p ε : ℝ} (hp : p ∈ Set.Ioo 0 1) (hε : ε ≠ 0)
    (hmean : ∫ g, g ∂μ_G = 0) (hsq : ∫ g, g ^ 2 ∂μ_G = 1) :
    0 < weakScreeningQuality μ_G p ε := by
  rw [weakScreeningQuality_def]
  refine div_pos ?_ (Real.log_pos (by norm_num))
  set s := bayesConsistentIntercept μ_G p ε
  rw [integral_pos_iff_support_of_nonneg (fun g ↦ InformationTheory.binaryKLDiv_nonneg
      ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩ hp)
    (integrable_binaryKLDiv_sigmoid μ_G hp s ε)]
  by_contra hle
  have hae_eq : ∀ᵐ g ∂μ_G, g = (logit p - s) / ε := by
    have hae_kl : ∀ᵐ g ∂μ_G, InformationTheory.binaryKLDiv (Real.sigmoid (s + ε * g)) p = 0 := by
      rw [ae_iff]; simpa [Function.support] using nonpos_iff_eq_zero.1 (not_lt.1 hle)
    filter_upwards [hae_kl] with g hg
    have hsig := (InformationTheory.binaryKLDiv_eq_zero_iff
      ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩ hp).1 hg
    have hlin : s + ε * g = logit p := Real.sigmoid_injective (hsig.trans (sigmoid_logit hp).symm)
    field_simp [hε]; linarith
  have hc0 : (logit p - s) / ε = 0 := by
    have := integral_congr_ae hae_eq
    rw [hmean, integral_const, probReal_univ, one_smul] at this; exact this.symm
  have hsq0 : ∫ g, g ^ 2 ∂μ_G = 0 := by
    have hae_sq : (fun g : ℝ ↦ g ^ 2) =ᵐ[μ_G] fun _ ↦ (0 : ℝ) :=
      hae_eq.mono fun g hg ↦ by dsimp only; rw [hg, hc0]; ring
    rw [integral_congr_ae hae_sq, integral_zero]
  linarith

/-- Quantitative cubic remainder bound for weak-screening quality:
$|J(\varepsilon) - \frac{p(1 - p) \varepsilon^2}{2 \ln 2}| \le C \varepsilon^3$ for small
$\varepsilon \ge 0$. -/
theorem abs_weakScreeningQuality_sub_le {μ_G : Measure ℝ} [IsProbabilityMeasure μ_G]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hmean : ∫ g, g ∂μ_G = 0) (hsq : ∫ g, g ^ 2 ∂μ_G = 1)
    (hcube : Integrable (fun g ↦ |g| ^ 3) μ_G) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Icc 0 ε₀,
      |weakScreeningQuality μ_G p ε - p * (1 - p) * ε ^ 2 / (2 * Real.log 2)| ≤ C * ε ^ 3 := by
  have hint1 := integrable_id_of_integrable_abs_cube hcube
  have hint2 := integrable_sq_of_integrable_abs_cube hcube
  obtain ⟨C_s, hCs_pos, ε₁, hε₁_pos, hCs_bd⟩ := abs_bayesConsistentIntercept_sub_logit_le hp hmean
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hint2)
  obtain ⟨C_kl, hCkl_pos, hCkl_bd⟩ := binaryKLDiv_quadratic_bound hp
  let c_p : ℝ := p * (1 - p)
  have hcp_pos : 0 < c_p := mul_pos hp.1 (sub_pos.2 hp.2)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M1 : ℝ := ∫ g, |g| ∂μ_G; let M3 : ℝ := ∫ g, |g| ^ 3 ∂μ_G
  have hM1_nn : 0 ≤ M1 := integral_nonneg fun _ ↦ abs_nonneg _
  have hM3_nn : 0 ≤ M3 := integral_nonneg fun _ ↦ by positivity
  let C_2 : ℝ := C_s + (1 / 4) * C_s ^ 2
  let K0 : ℝ := C_2 * C_s + 2 * C_2 * M1 + (1 / 4) * C_s + (1 / 2) * M3
  let K3 : ℝ := 4 * C_s ^ 3 + 4 * M3
  let C_tot : ℝ := (K0 / (2 * c_p) + C_kl * K3) / Real.log 2 + 1
  refine ⟨C_tot, by dsimp [C_tot, K0, K3, C_2]; positivity, min ε₁ 1, lt_min hε₁_pos zero_lt_one,
    fun ε hε ↦ ?_⟩
  have hε_nn : 0 ≤ ε := hε.1; have hε_le1 : ε ≤ 1 := hε.2.trans (min_le_right _ _)
  have hε2_le1 : ε ^ 2 ≤ ε := by
    simpa [pow_one] using pow_le_pow_of_le_one hε_nn hε_le1 (by norm_num : 1 ≤ 2)
  have hε4_le2 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε_nn hε_le1 (by norm_num)
  have hε4_le3 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε_nn hε_le1 (by norm_num)
  let s_ε := bayesConsistentIntercept μ_G p ε; let s_0 := logit p; let Δ := s_ε - s_0
  have hΔ_le : |Δ| ≤ C_s * ε ^ 2 := hCs_bd ε ⟨hε_nn, hε.2.trans (min_le_left _ _)⟩
  let δ_fn : ℝ → ℝ := fun g ↦ Real.sigmoid (s_ε + ε * g) - p
  have hδ_abs : ∀ g : ℝ, |δ_fn g| ≤ C_s * ε ^ 2 + ε * |g| := fun g ↦ by
    calc |δ_fn g| ≤ |Δ + ε * g| := by
          have h := abs_sigmoid_sub_le s_0 (s_0 + (Δ + ε * g))
          rw [sigmoid_logit hp, show s_0 + (Δ + ε * g) - s_0 = Δ + ε * g by ring,
            show s_0 + (Δ + ε * g) = s_ε + ε * g by dsimp [Δ, s_0]; ring] at h
          exact h
      _ ≤ |Δ| + |ε * g| := abs_add_le _ _
      _ ≤ C_s * ε ^ 2 + ε * |g| := by rw [abs_mul, abs_of_nonneg hε_nn]; linarith
  have hδ_rem : ∀ g : ℝ, |δ_fn g - c_p * ε * g| ≤ C_2 * ε ^ 2 + (1 / 4) * ε ^ 2 * g ^ 2 :=
    fun g ↦ by
      have ht := sigmoid_taylor_bound s_0 (Δ + ε * g)
      rw [sigmoid_logit hp, show s_0 + (Δ + ε * g) = s_ε + ε * g by dsimp [Δ, s_0]; ring] at ht
      have hΔ2 : Δ ^ 2 ≤ C_s ^ 2 * ε ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg Δ) hΔ_le 2; rwa [sq_abs, mul_pow, ← pow_mul] at this
      have hcp_le : c_p ≤ 1 := by dsimp [c_p]; nlinarith [hp.1, hp.2]
      have hcpΔ : |c_p * Δ| ≤ C_s * ε ^ 2 := by
        rw [abs_mul, abs_of_pos hcp_pos]; nlinarith [abs_nonneg Δ]
      have htri : |δ_fn g - c_p * ε * g| ≤ |δ_fn g - c_p * (Δ + ε * g)| + |c_p * Δ| := by
        rw [show δ_fn g - c_p * ε * g = (δ_fn g - c_p * (Δ + ε * g)) + c_p * Δ by ring]
        exact abs_add_le _ _
      dsimp [C_2]; nlinarith [ht, sq_nonneg (Δ - ε * g), hΔ2, hε4_le2, hcpΔ, htri, sq_nonneg C_s]
  have hsq_diff : ∀ g : ℝ, |δ_fn g ^ 2 - (c_p * ε * g) ^ 2| ≤
      (C_2 * C_s + 2 * C_2 * |g| + (1 / 4) * C_s * g ^ 2 + (1 / 2) * |g| ^ 3) * ε ^ 3 :=
    fun g ↦ by
      have hsum_le : |δ_fn g + c_p * ε * g| ≤ C_s * ε ^ 2 + 2 * ε * |g| := by
        have hcp_le : c_p ≤ 1 := by dsimp [c_p]; nlinarith [hp.1, hp.2]
        calc |δ_fn g + c_p * ε * g| ≤ |δ_fn g| + |c_p * ε * g| := abs_add_le _ _
          _ ≤ (C_s * ε ^ 2 + ε * |g|) + 1 * (ε * |g|) := by
              rw [mul_assoc, abs_mul, abs_of_pos hcp_pos, abs_mul, abs_of_nonneg hε_nn]
              exact add_le_add (hδ_abs g) (mul_le_mul_of_nonneg_right hcp_le (by positivity))
          _ = C_s * ε ^ 2 + 2 * ε * |g| := by ring
      rw [show |δ_fn g ^ 2 - (c_p * ε * g) ^ 2| = |δ_fn g - c_p * ε * g| * |δ_fn g + c_p * ε * g|
        by rw [← abs_mul]; congr 1; ring]
      have hprod := mul_le_mul (hδ_rem g) hsum_le (abs_nonneg _) (by positivity)
      rw [← sq_abs g] at hprod ⊢
      nlinarith [hε4_le3, show 0 ≤ C_2 by dsimp [C_2]; positivity, mul_nonneg (show 0 ≤ C_2 by
        dsimp [C_2]; positivity) hCs_pos.le, mul_nonneg hCs_pos.le (sq_nonneg |g|)]
  let Err : ℝ → ℝ := fun g ↦
    InformationTheory.binaryKLDiv (Real.sigmoid (s_ε + ε * g)) p - (c_p * ε * g) ^ 2 / (2 * c_p)
  have hErr_pt : ∀ g : ℝ, |Err g| ≤
      ((C_2 * C_s + 2 * C_2 * |g| + (1 / 4) * C_s * g ^ 2 + (1 / 2) * |g| ^ 3) / (2 * c_p) +
        C_kl * (4 * C_s ^ 3 + 4 * |g| ^ 3)) * ε ^ 3 := fun g ↦ by
    have hkl := hCkl_bd (Real.sigmoid (s_ε + ε * g))
      ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
    rw [show 2 * p * (1 - p) = 2 * c_p by dsimp [c_p]; ring] at hkl
    have hcube_bd : |δ_fn g| ^ 3 ≤ (4 * C_s ^ 3 + 4 * |g| ^ 3) * ε ^ 3 := by
      have h1 : |δ_fn g| ≤ (C_s + |g|) * ε := by
        nlinarith [hδ_abs g, mul_le_mul_of_nonneg_left hε2_le1 hCs_pos.le]
      have h3 := (pow_le_pow_left₀ (abs_nonneg _) h1 3).trans_eq (mul_pow _ _ 3)
      have ha : 0 ≤ C_s := hCs_pos.le; have hb : 0 ≤ |g| := abs_nonneg g
      have hcubic : (C_s + |g|) ^ 3 ≤ 4 * C_s ^ 3 + 4 * |g| ^ 3 := by
        nlinarith [sq_nonneg (C_s - |g|), mul_nonneg (sq_nonneg (C_s - |g|)) (add_nonneg ha hb)]
      exact h3.trans (mul_le_mul_of_nonneg_right hcubic (pow_nonneg hε_nn 3))
    have hq_div : |(δ_fn g ^ 2 - (c_p * ε * g) ^ 2) / (2 * c_p)| ≤
        ((C_2 * C_s + 2 * C_2 * |g| + (1 / 4) * C_s * g ^ 2 + (1 / 2) * |g| ^ 3) / (2 * c_p)) *
          ε ^ 3 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * c_p)]
      simpa [mul_div_right_comm] using div_le_div_of_nonneg_right (hsq_diff g) (by positivity)
    rw [show Err g = (InformationTheory.binaryKLDiv (Real.sigmoid (s_ε + ε * g)) p -
        δ_fn g ^ 2 / (2 * c_p)) + (δ_fn g ^ 2 - (c_p * ε * g) ^ 2) / (2 * c_p) by
      dsimp [Err, δ_fn, c_p]; ring]
    calc _ ≤ |InformationTheory.binaryKLDiv (Real.sigmoid (s_ε + ε * g)) p -
            δ_fn g ^ 2 / (2 * c_p)| + |(δ_fn g ^ 2 - (c_p * ε * g) ^ 2) / (2 * c_p)| :=
          abs_add_le _ _
      _ ≤ C_kl * ((4 * C_s ^ 3 + 4 * |g| ^ 3) * ε ^ 3) +
            ((C_2 * C_s + 2 * C_2 * |g| + (1 / 4) * C_s * g ^ 2 +
              (1 / 2) * |g| ^ 3) / (2 * c_p)) * ε ^ 3 :=
          add_le_add (hkl.trans (mul_le_mul_of_nonneg_left hcube_bd hCkl_pos.le)) hq_div
      _ = _ := by ring
  have hq_int : Integrable (fun g : ℝ ↦ (c_p * ε * g) ^ 2 / (2 * c_p)) μ_G :=
    (hint2.const_mul (c_p ^ 2 * ε ^ 2 / (2 * c_p))).congr
      (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hErr_int : Integrable Err μ_G := (integrable_binaryKLDiv_sigmoid μ_G hp s_ε ε).sub hq_int
  have hErr_val : (∫ g, Err g ∂μ_G) / Real.log 2 =
      weakScreeningQuality μ_G p ε - p * (1 - p) * ε ^ 2 / (2 * Real.log 2) := by
    have hq_val : ∫ g, (c_p * ε * g) ^ 2 / (2 * c_p) ∂μ_G = c_p * ε ^ 2 / 2 := by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun g ↦
          (by ring : (c_p * ε * g) ^ 2 / (2 * c_p) = (c_p ^ 2 * ε ^ 2 / (2 * c_p)) * g ^ 2)),
        integral_const_mul, hsq]; field_simp [hcp_pos.ne']
    rw [show Err = fun g ↦ InformationTheory.binaryKLDiv (Real.sigmoid (s_ε + ε * g)) p -
        (c_p * ε * g) ^ 2 / (2 * c_p) from rfl,
      integral_sub (integrable_binaryKLDiv_sigmoid μ_G hp s_ε ε) hq_int, hq_val, sub_div,
      ← weakScreeningQuality_def]; dsimp [c_p]; ring
  have ha1 : Integrable (fun g : ℝ ↦ C_2 * C_s + (2 * C_2) * |g|) μ_G :=
    (integrable_const (C_2 * C_s)).add (hint1.abs.const_mul (2 * C_2))
  have ha2 : Integrable (fun g : ℝ ↦ C_2 * C_s + (2 * C_2) * |g| + ((1 / 4) * C_s) * g ^ 2) μ_G :=
    ha1.add (hint2.const_mul ((1 / 4) * C_s))
  have hp1 : Integrable (fun g : ℝ ↦
      C_2 * C_s + (2 * C_2) * |g| + ((1 / 4) * C_s) * g ^ 2 + (1 / 2) * |g| ^ 3) μ_G :=
    ha2.add (hcube.const_mul (1 / 2))
  have hp2 : Integrable (fun g : ℝ ↦ 4 * C_s ^ 3 + 4 * |g| ^ 3) μ_G :=
    (integrable_const (4 * C_s ^ 3)).add (hcube.const_mul 4)
  have hMaj_val : ∫ g, ((C_2 * C_s + 2 * C_2 * |g| + (1 / 4) * C_s * g ^ 2 +
      (1 / 2) * |g| ^ 3) / (2 * c_p) + C_kl * (4 * C_s ^ 3 + 4 * |g| ^ 3)) * ε ^ 3 ∂μ_G =
      (K0 / (2 * c_p) + C_kl * K3) * ε ^ 3 := by
    have hpart1 : ∫ g, (C_2 * C_s + (2 * C_2) * |g| + ((1 / 4) * C_s) * g ^ 2 +
        (1 / 2) * |g| ^ 3) ∂μ_G = K0 := by
      rw [integral_add ha2 (hcube.const_mul _), integral_add ha1 (hint2.const_mul _),
        integral_add (integrable_const _) (hint1.abs.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_const_mul, integral_const_mul, hsq]
      dsimp [K0, M1, M3]; ring
    have hpart2 : ∫ g, (4 * C_s ^ 3 + 4 * |g| ^ 3) ∂μ_G = K3 := by
      rw [integral_add (integrable_const _) (hcube.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul]
    rw [integral_mul_const, integral_add (hp1.div_const (2 * c_p)) (hp2.const_mul C_kl),
      integral_div, integral_const_mul, hpart1, hpart2]
  rw [← hErr_val, abs_div, abs_of_pos hln2_pos]
  have hint_le : |∫ g, Err g ∂μ_G| ≤ (K0 / (2 * c_p) + C_kl * K3) * ε ^ 3 :=
    (show |∫ g, Err g ∂μ_G| ≤ ∫ g, |Err g| ∂μ_G by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm Err).trans
      ((integral_mono hErr_int.abs
        (((hp1.div_const (2 * c_p)).add (hp2.const_mul C_kl)).mul_const (ε ^ 3))
        fun g ↦ by simpa [mul_assoc] using hErr_pt g).trans_eq hMaj_val)
  calc |∫ g, Err g ∂μ_G| / Real.log 2
      ≤ ((K0 / (2 * c_p) + C_kl * K3) / Real.log 2) * ε ^ 3 := by
        simpa [mul_div_right_comm] using div_le_div_of_nonneg_right hint_le hln2_pos.le
    _ ≤ C_tot * ε ^ 3 :=
        mul_le_mul_of_nonneg_right (by dsimp [C_tot]; linarith) (pow_nonneg hε_nn 3)

/-- Weak-screening quality asymptotics (`appendices.tex:460-471`): as $\varepsilon \to 0^+$,
$J(\varepsilon) / \frac{p (1 - p) \varepsilon^2}{2 \ln 2} \to 1$ and
$\frac{\varepsilon p (1 - p)}{\sqrt{2 \ln 2 \, p (1 - p) J(\varepsilon)}} \to 1$. -/
theorem screeningQuality_asymptotic {μ_G : Measure ℝ} [IsProbabilityMeasure μ_G]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hmean : ∫ g, g ∂μ_G = 0) (hsq : ∫ g, g ^ 2 ∂μ_G = 1)
    (hcube : Integrable (fun g ↦ |g| ^ 3) μ_G) :
    Tendsto (fun ε ↦ weakScreeningQuality μ_G p ε / (p * (1 - p) * ε ^ 2 / (2 * Real.log 2)))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto
      (fun ε ↦ ε * p * (1 - p) / √(2 * Real.log 2 * p * (1 - p) * weakScreeningQuality μ_G p ε))
      (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨C, _, ε₀, hε₀_pos, hbd⟩ := abs_weakScreeningQuality_sub_le hp hmean hsq hcube
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcp : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.2 hp.2)
  have hlim1 : Tendsto
      (fun ε ↦ weakScreeningQuality μ_G p ε / (p * (1 - p) * ε ^ 2 / (2 * Real.log 2)))
      (𝓝[>] 0) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_id.tendsto 0)).const_mul (2 * Real.log 2 * C / (p * (1 - p))))
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
    have hden_pos : 0 < p * (1 - p) * ε ^ 2 / (2 * Real.log 2) := by
      have := sq_pos_of_pos hε.1; positivity
    rw [Real.norm_eq_abs, div_sub_one hden_pos.ne', abs_div, abs_of_pos hden_pos]
    refine (div_le_div_of_nonneg_right (hbd ε ⟨hε.1.le, hε.2.le⟩) hden_pos.le).trans_eq ?_
    have hε0 := hε.1.ne'; field_simp [hcp.ne', hln2.ne', hε0]
  refine ⟨hlim1, ?_⟩
  have hinv_sqrt : Tendsto
      (fun ε ↦ (√(weakScreeningQuality μ_G p ε / (p * (1 - p) * ε ^ 2 / (2 * Real.log 2))))⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.sqrt_one] using (((Real.continuous_sqrt.tendsto 1).comp hlim1).inv₀ (by simp))
  refine hinv_sqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hnum_pos : 0 < ε * p * (1 - p) := mul_pos (mul_pos hε hp.1) (sub_pos.2 hp.2)
  have hfac : 2 * Real.log 2 * p * (1 - p) * weakScreeningQuality μ_G p ε =
      (ε * p * (1 - p)) ^ 2 *
        (weakScreeningQuality μ_G p ε / (p * (1 - p) * ε ^ 2 / (2 * Real.log 2))) := by
    have hε0 := hε.ne'; field_simp [hcp.ne', hln2.ne', hε0]
  have hJ_pos := weakScreeningQuality_pos hp hε.ne' hmean hsq
  have hsqrt_pos :
      0 < √(weakScreeningQuality μ_G p ε / (p * (1 - p) * ε ^ 2 / (2 * Real.log 2))) :=
    Real.sqrt_pos.2 (by positivity)
  rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnum_pos.le,
    eq_div_iff (mul_ne_zero hnum_pos.ne' hsqrt_pos.ne')]; field_simp [hsqrt_pos.ne']

end WeakScreeningAndIntercept

end Papers.arxiv_2602_09127
