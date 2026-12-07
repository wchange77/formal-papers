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
public import Papers.arxiv_2410_05567.SelfNormalized
public import Papers.arxiv_2410_05567.SubgaussianMatrix

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Papers.arxiv_2410_05567.BerryEsseenTools
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Mills Ratio, Good-$w$ Event, and Power Approximation Framework

Foundational tools for the local power analysis in Section 3 and Supplementary Materials Section C
of `arXiv:2410.05567v1`:

## Main declarations

- `gaussian_mills_bounds`, `stdNormalTail_le_div_mul_pdf`: **Lemma S.11** two-sided Mills ratio
  bounds for $1 - \Phi(x)$ on $(0, \infty)$.
- `propWC5`, `propWGamma`, `propWEvent`, `measurableSet_propWEvent`, `prob_propWEvent_compl_le`:
  the high-probability proper event $\mathcal{E}_{\mathrm{prop}} = \mathcal{E}_1 \cap \mathcal{E}_2
  \cap \mathcal{E}_3$ for $w$ and its complement probability bound from Lemmas S.12--S.14.
- `powerTestShiftEvent`, `powerApproxTEvent`, `condBerryEsseenSup`, `gammaPowerTerm`,
  `power_framework_bound`: **Lemma S.19**.

## Source correspondence

From `ArxivVersionFinal.tex` (`arXiv:2410.05567v1`):
- Lines 1833--1846 (`\label{lemma: gaussian tail}`, Lemma S.11).
- Lines 2549--2739 (`\mathcal{E}_{\mathrm{prop}}` and Lemma S.19).

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05567

local instance instNonUnitalCFCMatrixPowerTools {ι : Type*} [Fintype ι] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι ℝ) IsSelfAdjoint := by
  classical
  open scoped Matrix.Norms.L2Operator in
  infer_instance

/-! ### 1. Standard Gaussian Tail Properties and Mills Ratio (Lemma S.11) -/

section MillsRatio

lemma stdNormalTail_neg (x : ℝ) : stdNormalTail (-x) = stdNormalCdf x := by
  rw [stdNormalTail_def, stdNormalCdf_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    sub_sub_cancel, ← stdNormalCdf_def]

lemma stdNormalTail_eq_cdf_neg (x : ℝ) : stdNormalTail x = stdNormalCdf (-x) := by
  simpa using stdNormalTail_neg (-x)

lemma stdNormalTail_nonneg (x : ℝ) : 0 ≤ stdNormalTail x := by
  rw [stdNormalTail_def, stdNormalCdf_def]
  exact sub_nonneg.mpr (cdf_le_one _ x)

lemma stdNormalTail_le_one (x : ℝ) : stdNormalTail x ≤ 1 := by
  rw [stdNormalTail_def, stdNormalCdf_def]
  linarith [cdf_nonneg (gaussianReal 0 1) x]

lemma antitone_stdNormalTail : Antitone stdNormalTail := fun _ _ h ↦ by
  rw [stdNormalTail_def, stdNormalTail_def, stdNormalCdf_def, stdNormalCdf_def]
  exact sub_le_sub_left (monotone_cdf _ h) 1

lemma abs_stdNormalTail_sub_le (x y : ℝ) :
    (|stdNormalTail x - stdNormalTail y| ≤ |x - y| / Real.sqrt (2 * π)) := by
  rw [stdNormalTail_def, stdNormalTail_def, stdNormalCdf_def, stdNormalCdf_def,
    show (1 - cdf (gaussianReal 0 1) x) - (1 - cdf (gaussianReal 0 1) y) =
      -(cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y) by ring, abs_neg]
  have h := ProbabilityTheory.abs_cdf_gaussianReal_sub_le 0 one_ne_zero x y
  simpa [div_eq_inv_mul, mul_comm] using h

lemma hasDerivAt_stdNormalCdf (x : ℝ) : HasDerivAt stdNormalCdf (stdNormalPdf x) x := by
  rw [show stdNormalCdf = fun z ↦ cdf (gaussianReal 0 1) z from funext stdNormalCdf_def,
    stdNormalPdf_def]
  exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

lemma hasDerivAt_stdNormalTail (x : ℝ) : HasDerivAt stdNormalTail (-stdNormalPdf x) x := by
  rw [show stdNormalTail = fun z ↦ 1 - stdNormalCdf z from funext stdNormalTail_def]
  exact ((hasDerivAt_const x 1).fun_sub (hasDerivAt_stdNormalCdf x)).congr_deriv (by ring)

lemma hasDerivAt_stdNormalPdf (x : ℝ) : HasDerivAt stdNormalPdf (-x * stdNormalPdf x) x := by
  rw [show stdNormalPdf = fun z ↦ gaussianPDFReal 0 1 z from funext stdNormalPdf_def]
  simpa [neg_mul] using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x

lemma continuous_stdNormalCdf : Continuous stdNormalCdf :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdNormalCdf x).continuousAt

lemma continuous_stdNormalTail : Continuous stdNormalTail :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdNormalTail x).continuousAt

private lemma pos_on_Ioi_of_deriv_neg_tendsto_zero {f f' : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hderiv : ∀ x ∈ Ioi 0, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ Ioi 0, f' x < 0)
    (htend : Tendsto f atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hanti : StrictAntiOn f (Ioi 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi (0 : ℝ)) hf
      (fun z hz ↦ (hderiv z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz ↦ hneg z (interior_subset hz))
  have hx1 : x + 1 ∈ Ioi (0 : ℝ) := show (0 : ℝ) < x + 1 by linarith [show 0 < x from hx]
  have hlt : f (x + 1) < f x := hanti hx hx1 (by linarith)
  have hev : ∀ᶠ y in atTop, f y ≤ f (x + 1) :=
    eventually_atTop.mpr ⟨x + 1, fun y hy ↦ hanti.antitoneOn hx1 (by linarith : 0 < y) hy⟩
  have h0 : 0 ≤ f (x + 1) := le_of_tendsto htend hev
  linarith

/-- **Lemma S.11 (Gaussian Mills ratio bounds)** (`\label{lemma: gaussian tail}`,
`arXiv:2410.05567v1` lines 1833--1846): for every $x > 0$,
$$
\left(\frac{1}{x} - \frac{1}{x^3}\right) \phi(x)
< \frac{x}{1 + x^2} \phi(x)
< 1 - \Phi(x)
< \frac{1}{x} \phi(x).
$$ -/
theorem gaussian_mills_bounds {x : ℝ} (hx : 0 < x) :
    (1 / x - 1 / x ^ 3) * stdNormalPdf x < (x / (1 + x ^ 2)) * stdNormalPdf x ∧
      (x / (1 + x ^ 2)) * stdNormalPdf x < stdNormalTail x ∧
      stdNormalTail x < (1 / x) * stdNormalPdf x := by
  have hpdf_pos (z : ℝ) : 0 < stdNormalPdf z := by
    rw [stdNormalPdf_def]
    exact gaussianPDFReal_pos 0 1 z one_ne_zero
  have h_tend_tail : Tendsto stdNormalTail atTop (𝓝 0) := by
    rw [show stdNormalTail = fun z ↦ 1 - cdf (gaussianReal 0 1) z from funext fun z ↦ by
      rw [stdNormalTail_def, stdNormalCdf_def]]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (gaussianReal 0 1))
  have h_tend_xphi : Tendsto (fun z : ℝ ↦ z * stdNormalPdf z) atTop (𝓝 0) := by
    simpa only [stdNormalPdf_def] using
      TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
        atTop_le_cocompact
  have h_tend_phi : Tendsto stdNormalPdf atTop (𝓝 0) := by
    have hdiv : Tendsto (fun z : ℝ ↦ (z * stdNormalPdf z) * z⁻¹) atTop (𝓝 (0 * 0)) :=
      h_tend_xphi.mul tendsto_inv_atTop_zero
    rw [mul_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    field_simp [hz.ne']
  have h1 : (1 / x - 1 / x ^ 3) * stdNormalPdf x < (x / (1 + x ^ 2)) * stdNormalPdf x := by
    refine mul_lt_mul_of_pos_right ?_ (hpdf_pos x)
    rw [← sub_pos]
    have heq : x / (1 + x ^ 2) - (1 / x - 1 / x ^ 3) = 1 / (x ^ 3 * (1 + x ^ 2)) := by
      field_simp [hx.ne']
      ring
    rw [heq]
    positivity
  have h2 : (x / (1 + x ^ 2)) * stdNormalPdf x < stdNormalTail x := by
    let g : ℝ → ℝ := fun z ↦ stdNormalTail z - (z / (1 + z ^ 2)) * stdNormalPdf z
    let g' : ℝ → ℝ := fun z ↦ -(2 / (1 + z ^ 2) ^ 2) * stdNormalPdf z
    have hgc : ContinuousOn g (Ioi 0) := by
      refine continuous_stdNormalTail.continuousOn.sub (ContinuousOn.mul ?_ ?_)
      · exact continuousOn_id.div (continuousOn_const.add (continuousOn_id.pow 2))
          fun z _ ↦ by positivity
      · exact (continuous_iff_continuousAt.mpr fun z ↦
          (hasDerivAt_stdNormalPdf z).continuousAt).continuousOn
    have hgd : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt g (g' z) z := fun z _ ↦ by
      have hq : HasDerivAt (fun y : ℝ ↦ y / (1 + y ^ 2))
          ((1 - z ^ 2) / (1 + z ^ 2) ^ 2) z := by
        have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * z) z := by
          simpa using (hasDerivAt_const z (1 : ℝ)).fun_add ((hasDerivAt_id z).fun_pow 2)
        refine ((hasDerivAt_id z).fun_div hden (by positivity)).congr_deriv ?_
        dsimp only [id_eq]
        ring
      have hm := hq.fun_mul (hasDerivAt_stdNormalPdf z)
      refine ((hasDerivAt_stdNormalTail z).fun_sub hm).congr_deriv ?_
      dsimp only [g']
      field_simp
      ring
    have hgn : ∀ z ∈ Ioi (0 : ℝ), g' z < 0 := fun z _ ↦ by
      dsimp only [g']
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (hpdf_pos z)
    have hgt : Tendsto g atTop (𝓝 0) := by
      have hq : Tendsto (fun z : ℝ ↦ z / (1 + z ^ 2)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun z : ℝ ↦ (z⁻¹) / (z⁻¹ ^ 2 + 1)) atTop (𝓝 (0 / (0 ^ 2 + 1))) :=
          tendsto_inv_atTop_zero.div ((tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds)
            (by norm_num)
        rw [zero_div] at h0
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
        field_simp [hz.ne']
      simpa only [g, sub_zero, mul_zero] using h_tend_tail.sub (hq.mul h_tend_phi)
    have hpos := pos_on_Ioi_of_deriv_neg_tendsto_zero hgc hgd hgn hgt hx
    dsimp only [g] at hpos
    linarith
  have h3 : stdNormalTail x < (1 / x) * stdNormalPdf x := by
    let f : ℝ → ℝ := fun z ↦ (1 / z) * stdNormalPdf z - stdNormalTail z
    let f' : ℝ → ℝ := fun z ↦ -(1 / z ^ 2) * stdNormalPdf z
    have hfc : ContinuousOn f (Ioi 0) := by
      refine (ContinuousOn.mul ?_ ?_).sub continuous_stdNormalTail.continuousOn
      · exact continuousOn_const.div continuousOn_id fun z (hz : 0 < z) ↦ hz.ne'
      · exact (continuous_iff_continuousAt.mpr fun z ↦
          (hasDerivAt_stdNormalPdf z).continuousAt).continuousOn
    have hfd : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt f (f' z) z := fun z (hz : 0 < z) ↦ by
      have hinv : HasDerivAt (fun y : ℝ ↦ 1 / y) (-(1 / z ^ 2)) z := by
        simpa only [one_div] using (hasDerivAt_inv hz.ne').congr_deriv (by ring)
      have hm := hinv.fun_mul (hasDerivAt_stdNormalPdf z)
      refine (hm.fun_sub (hasDerivAt_stdNormalTail z)).congr_deriv ?_
      dsimp only [f']
      field_simp [hz.ne']
      ring
    have hfn : ∀ z ∈ Ioi (0 : ℝ), f' z < 0 := fun z (hz : 0 < z) ↦ by
      dsimp only [f']
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (hpdf_pos z)
    have hft : Tendsto f atTop (𝓝 0) := by
      have hq : Tendsto (fun z : ℝ ↦ (1 / z) * stdNormalPdf z) atTop (𝓝 0) := by
        simpa [one_div, mul_zero] using tendsto_inv_atTop_zero.mul h_tend_phi
      simpa only [f, sub_zero] using hq.sub h_tend_tail
    have hpos := pos_on_Ioi_of_deriv_neg_tendsto_zero hfc hfd hfn hft hx
    dsimp only [f] at hpos
    linarith
  exact ⟨h1, h2, h3⟩

lemma stdNormalTail_le_div_mul_pdf {x : ℝ} (hx : 0 < x) :
    stdNormalTail x ≤ (1 / x) * stdNormalPdf x :=
  (gaussian_mills_bounds hx).2.2.le

end MillsRatio

/-! ### 2. Good-$w$ Event $\mathcal{E}_{\mathrm{prop}}$ and Complement Bound -/

section PropWEvent

/-- Exponential multiplier $\widetilde{c}_5(K_w, K_z) \ge
(2 \min(\widetilde{c}_1, \widetilde{c}_2))^{-1}$ satisfying the Hanson--Wright threshold in
Lemma S.13. -/
noncomputable def propWC5 (K_w K_z : ℝ) : ℝ :=
  max (1 / (2 * min (matSingValExpConst K_z) (vtZZtvExpConst K_z)))
    (65536 * max (K_w ^ 4) (K_w ^ 2))

lemma propWC5_def (K_w K_z : ℝ) :
    propWC5 K_w K_z = max (1 / (2 * min (matSingValExpConst K_z) (vtZZtvExpConst K_z)))
      (65536 * max (K_w ^ 4) (K_w ^ 2)) := rfl

lemma propWC5_pos (K_w K_z : ℝ) : 0 < propWC5 K_w K_z := by
  have hc₁ := matSingValExpConst_pos K_z
  have hc₂ := vtZZtvExpConst_pos K_z
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Concentration radius $\gamma_n = \sqrt{\widetilde{c}_5 \log n}$ for $\mathcal{E}_2$ and
Lemma S.20. -/
noncomputable def propWGamma (n : ℕ) (K_w K_z : ℝ) : ℝ :=
  Real.sqrt (propWC5 K_w K_z * Real.log n)

lemma propWGamma_def (n : ℕ) (K_w K_z : ℝ) :
    propWGamma n K_w K_z = Real.sqrt (propWC5 K_w K_z * Real.log n) := rfl

/-- Proper error event $\mathcal{E}_{\mathrm{prop}} = \mathcal{E}_1 \cap \mathcal{E}_2 \cap
\mathcal{E}_3$ (`arXiv:2410.05567v1` lines 2550--2563) in `w₀ : Fin n → ℝ`. -/
def propWEvent {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (σ K_w K_z V_lo V_up lamMinV : ℝ) :
    Set (Fin n → ℝ) :=
  {w₀ | (n : ℝ) / 2 < w₀ ⬝ᵥ w₀ ∧
    w₀ ⬝ᵥ (V *ᵥ w₀) - (n : ℝ) < propWGamma n K_w K_z ^ 2 * (n : ℝ) ∧
    ∀ i : Fin n, |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀)) i| ≤
      Real.sqrt (3 / (2 * selfNormTailConst K_w V_lo V_up * lamMinV)) *
        Real.sqrt (Real.log n / n)}

lemma measurableSet_propWEvent {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (σ K_w K_z V_lo V_up lamMinV : ℝ) :
    MeasurableSet (propWEvent V σ K_w K_z V_lo V_up lamMinV) := by
  have hm_ww : Measurable (fun w₀ : Fin n → ℝ ↦ w₀ ⬝ᵥ w₀) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).mul (measurable_pi_apply i)
  have hm_wVw : Measurable (fun w₀ : Fin n → ℝ ↦ w₀ ⬝ᵥ (V *ᵥ w₀)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i).mul (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (measurable_pi_apply k))
  have hm_eps : Measurable (fun w₀ : Fin n → ℝ ↦ σ • (CFC.sqrt V *ᵥ w₀)) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (measurable_pi_apply k))
  have hm_v (i : Fin n) :
      Measurable (fun w₀ : Fin n → ℝ ↦ |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀)) i|) := by
    refine continuous_abs.measurable.comp ?_
    simp only [selfNormErrorVec_def, Pi.smul_apply, smul_eq_mul]
    exact (((continuous_norm.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))).measurable.inv).comp hm_eps).mul
      ((measurable_pi_apply i).comp hm_eps)
  have hs₁ : MeasurableSet {w₀ : Fin n → ℝ | (n : ℝ) / 2 < w₀ ⬝ᵥ w₀} :=
    measurableSet_lt measurable_const hm_ww
  have hs₂ : MeasurableSet
      {w₀ : Fin n → ℝ | w₀ ⬝ᵥ (V *ᵥ w₀) - (n : ℝ) < propWGamma n K_w K_z ^ 2 * (n : ℝ)} :=
    measurableSet_lt (hm_wVw.sub measurable_const) measurable_const
  have hs₃ : MeasurableSet {w₀ : Fin n → ℝ | ∀ i : Fin n,
      |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀)) i| ≤
        Real.sqrt (3 / (2 * selfNormTailConst K_w V_lo V_up * lamMinV)) *
          Real.sqrt (Real.log n / n)} := by
    rw [show {w₀ : Fin n → ℝ | ∀ i : Fin n, |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀)) i| ≤
        Real.sqrt (3 / (2 * selfNormTailConst K_w V_lo V_up * lamMinV)) *
          Real.sqrt (Real.log n / n)} =
        ⋂ i : Fin n, {w₀ : Fin n → ℝ | |selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀)) i| ≤
          Real.sqrt (3 / (2 * selfNormTailConst K_w V_lo V_up * lamMinV)) *
            Real.sqrt (Real.log n / n)} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hm_v i) measurable_const
  exact hs₁.inter (hs₂.inter hs₃)

lemma eps_ne_zero_of_mem_propWEvent {n : ℕ} (hn : 1 ≤ n) {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) {σ : ℝ} (hσ : σ ≠ 0) {K_w K_z V_lo V_up lamMinV : ℝ} {w₀ : Fin n → ℝ}
    (hw : w₀ ∈ propWEvent V σ K_w K_z V_lo V_up lamMinV) :
    σ • (CFC.sqrt V *ᵥ w₀) ≠ 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw0 : w₀ ≠ 0 := by
    intro h0; subst h0; have := hw.1; simp at this; linarith
  intro h0
  apply hw0
  have hmul := (smul_eq_zero.mp h0).resolve_left hσ
  have hS_unit : IsUnit (CFC.sqrt V) := hV.posDef_cfc_sqrt.isUnit
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hS_unit) (by simpa [Matrix.mulVec_zero] using hmul)

lemma prob_propWEvent_compl_le {n₀ : ℕ} {d : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {V : ∀ n, Matrix (Fin n) (Fin n) ℝ} {SigmaX : ∀ n, Matrix (Fin (d n)) (Fin (d n)) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (d n)) ℝ} {w : ∀ n, Ω n → Fin n → ℝ}
    {σ : ℕ → ℝ} {K_w K_z V_lo V_up : ℝ}
    (h : RegularityConditions n₀ d P V SigmaX Z w σ K_w K_z V_lo V_up)
    {n : ℕ} [NeZero n] (hn : n₀ ≤ n)
    (hn_exp : Real.exp (1 / propWC5 K_w K_z) < (n : ℝ)) :
    let lamMin := (h.V_posDef n hn).isHermitian.minEigenvalue
    (P n).real {ω | w n ω ∉ propWEvent (V n) (σ n) K_w K_z V_lo V_up lamMin} ≤
      Real.exp (-wConstE1 K_w * (n : ℝ)) + 6 / Real.sqrt n := by
  dsimp only
  have : IsProbabilityMeasure (P n) := h.prob n hn
  have hn1 : 1 ≤ n := NeZero.one_le
  set lamMin := (h.V_posDef n hn).isHermitian.minEigenvalue
  set E1c := {ω : Ω n | w n ω ⬝ᵥ w n ω ≤ (n : ℝ) / 2}
  set E2c := {ω : Ω n | propWGamma n K_w K_z ^ 2 * (n : ℝ) ≤ w n ω ⬝ᵥ (V n *ᵥ w n ω) - (n : ℝ)}
  set E3c := {ω : Ω n | ∃ i : Fin n,
    Real.sqrt (3 / (2 * selfNormTailConst K_w V_lo V_up * lamMin)) *
      Real.sqrt (Real.log n / n) < |selfNormErrorVec (σ n • (CFC.sqrt (V n) *ᵥ w n ω)) i|}
  have hsub : {ω | w n ω ∉ propWEvent (V n) (σ n) K_w K_z V_lo V_up lamMin} ⊆
      E1c ∪ (E2c ∪ E3c) := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, E1c, E2c, E3c] at hω hnot
    push Not at hnot
    exact hω ⟨hnot.1, hnot.2.1, fun i ↦ hnot.2.2 i⟩
  have hm1 : (P n).real E1c ≤ Real.exp (-wConstE1 K_w * (n : ℝ)) :=
    prob_dotProduct_w_le_half_card hn1 (h.w_meas n hn) (h.w_indep n hn) (h.w_mean n hn)
      (h.w_var n hn) h.K_w_pos (h.w_psi2 n hn)
  have hm2 : (P n).real E2c ≤ 2 / Real.sqrt n := by
    simpa only [E2c, propWGamma_def, propWC5_def] using
      prob_dotProduct_V_sub_card_ge hn1 (h.V_posDef n hn) (h.V_trace n hn) (h.w_meas n hn)
        (h.w_indep n hn) (h.w_mean n hn) (h.w_var n hn) h.K_w_pos (h.w_psi2 n hn)
        (1 / (2 * min (matSingValExpConst K_z) (vtZZtvExpConst K_z))) hn_exp
  have hm3 : (P n).real E3c ≤ 4 / Real.sqrt n :=
    h.prob_exists_abs_selfNormErrorVec_gt hn
  have hu2 := measureReal_union_le E2c E3c (μ := P n)
  have hu1 := measureReal_union_le E1c (E2c ∪ E3c) (μ := P n)
  have htot := (measureReal_mono hsub (measure_ne_top (P n) _)).trans hu1
  calc
    (P n).real {ω | w n ω ∉ propWEvent (V n) (σ n) K_w K_z V_lo V_up lamMin}
        ≤ Real.exp (-wConstE1 K_w * (n : ℝ)) + (2 / Real.sqrt n + 4 / Real.sqrt n) := by
          linarith
    _ = Real.exp (-wConstE1 K_w * (n : ℝ)) + 6 / Real.sqrt n := by ring

end PropWEvent

/-! ### 3. Conditional Power Approximation Framework (Lemma S.19) -/

section PowerFramework

/-- Conditional event $\mathcal{E}_{\eta_1}^w$ (`arXiv:2410.05567v1` line 2570):
$|\beta_j / L_j(Z, w) - h / \sqrt{\delta(w)}| \ge \eta_1 h / \sqrt{\delta(w)}$. -/
def powerTestShiftEvent {n d : ℕ} (SigmaX : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (β : Fin d → ℝ) (j : Fin d)
    (h η₁ : ℝ) (w₀ : Fin n → ℝ) : Set (Matrix (Fin n) (Fin d) ℝ) :=
  {Z₀ | η₁ * (h / Real.sqrt (errorQuadStat V w₀)) ≤
    |β j / olsStdErr (Z₀ * CFC.sqrt SigmaX)
      ((Z₀ * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ w₀)) j -
      h / Real.sqrt (errorQuadStat V w₀)|}

/-- Conditional event $\mathcal{E}_{\eta_2}^w$ (`arXiv:2410.05567v1` line 2573):
$|T_j(Z, w) - u_j^\top Z^\top v(w)| \ge \eta_2$. -/
def powerApproxTEvent {n d : ℕ} (SigmaX : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (β : Fin d → ℝ) (j : Fin d)
    (η₂ : ℝ) (w₀ : Fin n → ℝ) : Set (Matrix (Fin n) (Fin d) ℝ) :=
  {Z₀ | η₂ ≤
    |olsTStat (Z₀ * CFC.sqrt SigmaX)
        ((Z₀ * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ w₀)) β j -
      unitCovariateDir SigmaX j ⬝ᵥ (Z₀ᵀ *ᵥ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀)))|}

/-- Conditional Berry--Esseen supremum $\Delta_w = \sup_{t \in \mathbb{R}} |\mathbb{P}_Z(u_j^\top
Z^\top v(w) \le t) - \Phi(t)|$ (`arXiv:2410.05567v1` line 2593). -/
noncomputable def condBerryEsseenSup {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (SigmaX : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (Z : Ω → Matrix (Fin n) (Fin d) ℝ) (j : Fin d) (w₀ : Fin n → ℝ) : ℝ :=
  sSup (Set.range fun t : ℝ ↦
    |P.real {ω | unitCovariateDir SigmaX j ⬝ᵥ
        ((Z ω)ᵀ *ᵥ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀))) ≤ t} - stdNormalCdf t|)

/-- Tail difference $\Gamma_{w, \eta_1, \eta_2}(h) = \overline{\Phi}(z_\alpha - (1 + \eta_1) h /
\sqrt{\delta} - \eta_2) - \overline{\Phi}(z_\alpha - (1 - \eta_1) h / \sqrt{\delta} + \eta_2)$
(`arXiv:2410.05567v1` line 2595). -/
noncomputable def gammaPowerTerm {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (zα h η₁ η₂ : ℝ) (w₀ : Fin n → ℝ) : ℝ :=
  let s := h / Real.sqrt (errorQuadStat V w₀)
  stdNormalTail (zα - s - η₁ * s - η₂) - stdNormalTail (zα - s + η₁ * s + η₂)

lemma gammaPowerTerm_def {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (zα h η₁ η₂ : ℝ) (w₀ : Fin n → ℝ) :
    gammaPowerTerm V zα h η₁ η₂ w₀ =
      stdNormalTail (zα - h / Real.sqrt (errorQuadStat V w₀) -
          η₁ * (h / Real.sqrt (errorQuadStat V w₀)) - η₂) -
        stdNormalTail (zα - h / Real.sqrt (errorQuadStat V w₀) +
          η₁ * (h / Real.sqrt (errorQuadStat V w₀)) + η₂) := rfl

private lemma condBerryEsseenSup_eq_rat_iSup {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (SigmaX : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) {Z : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hZ : Measurable Z) (j : Fin d) (w₀ : Fin n → ℝ) :
    condBerryEsseenSup P SigmaX V σ Z j w₀ =
      ⨆ q : ℚ, |P.real {ω | unitCovariateDir SigmaX j ⬝ᵥ
        ((Z ω)ᵀ *ᵥ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀))) ≤ (q : ℝ)} - stdNormalCdf q| := by
  let S : Ω → ℝ := fun ω ↦ unitCovariateDir SigmaX j ⬝ᵥ
    ((Z ω)ᵀ *ᵥ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀)))
  have hS_meas : Measurable S := by
    simp only [S, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    refine Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        hZ.eval_matrix.mul measurable_const)
  let μ := P.map S
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let f : ℝ → ℝ := fun t ↦ |P.real {ω | S ω ≤ t} - stdNormalCdf t|
  have hf_eq (t : ℝ) : f t = |cdf μ t - stdNormalCdf t| := by
    dsimp only [f]
    rw [cdf_eq_real μ t, Measure.real_def P, Measure.real_def μ]
    dsimp only [μ]
    rw [Measure.map_apply hS_meas measurableSet_Iic]
    rfl
  have hbdd_R_spec (t : ℝ) : f t ≤ 2 := by
    refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq one_add_one_eq_two)
    · rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans (by rw [probReal_univ])
    · rw [stdNormalCdf_def, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _
  have hbdd_R : BddAbove (Set.range f) := ⟨2, by rintro _ ⟨t, rfl⟩; exact hbdd_R_spec t⟩
  have hbdd_Q : BddAbove (Set.range fun q : ℚ ↦ f (q : ℝ)) :=
    ⟨2, by rintro _ ⟨q, rfl⟩; exact hbdd_R_spec (q : ℝ)⟩
  have hle₁ : (⨆ q : ℚ, f (q : ℝ)) ≤ sSup (Set.range f) := by
    refine ciSup_le fun q ↦ le_csSup hbdd_R (Set.mem_range_self (q : ℝ))
  have hle₂ : sSup (Set.range f) ≤ ⨆ q : ℚ, f (q : ℝ) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hcont : ContinuousWithinAt f (Ici t) t := by
      simp_rw [funext hf_eq]
      exact (((cdf μ).right_continuous t).sub
        continuous_stdNormalCdf.continuousAt.continuousWithinAt).abs
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ_pos)
    have hq_mem : (q : ℝ) ∈ Ici t := hq_gt.le
    have hq_dist : dist (q : ℝ) t < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq_gt)]; linarith
    have hfq := hδ hq_mem hq_dist
    rw [Real.dist_eq, abs_lt] at hfq
    have hq_le : f (q : ℝ) ≤ ⨆ r : ℚ, f (r : ℝ) := le_ciSup hbdd_Q q
    linarith
  exact le_antisymm hle₂ hle₁

lemma measurable_condBerryEsseenSup {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (SigmaX : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) {Z : Ω → Matrix (Fin n) (Fin d) ℝ} (hZ : Measurable Z) (j : Fin d) :
    Measurable (condBerryEsseenSup P SigmaX V σ Z j) := by
  have heq : condBerryEsseenSup P SigmaX V σ Z j =
      fun w₀ ↦ ⨆ q : ℚ, |P.real {ω | unitCovariateDir SigmaX j ⬝ᵥ
        ((Z ω)ᵀ *ᵥ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀))) ≤ (q : ℝ)} -
        stdNormalCdf q| :=
    funext fun w₀ ↦ condBerryEsseenSup_eq_rat_iSup P SigmaX V σ hZ j w₀
  rw [heq]
  refine Measurable.iSup fun q ↦ ?_
  refine continuous_abs.measurable.comp (Measurable.sub ?_ measurable_const)
  let E_q : Set (Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ)) :=
    {p | unitCovariateDir SigmaX j ⬝ᵥ (p.1ᵀ *ᵥ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ p.2))) ≤
      (q : ℝ)}
  have hv_m : Measurable (fun w₀ : Fin n → ℝ ↦ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀))) := by
    refine Measurable.of_eval fun i ↦ ?_
    have hS_m : Measurable (fun w₀ : Fin n → ℝ ↦ σ • (CFC.sqrt V *ᵥ w₀)) := by
      refine Measurable.of_eval fun k ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
        measurable_const.mul (measurable_pi_apply l))
    simp only [selfNormErrorVec_def, Pi.smul_apply, smul_eq_mul]
    exact (((continuous_norm.comp
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))).measurable.inv).comp hS_m).mul
      ((measurable_pi_apply i).comp hS_m)
  have hE_q : MeasurableSet E_q := by
    have hm : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
        unitCovariateDir SigmaX j ⬝ᵥ (p.1ᵀ *ᵥ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ p.2)))) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      refine Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_fst.eval_matrix.mul ((measurable_pi_apply i).comp (hv_m.comp measurable_snd)))
    exact hm measurableSet_Iic
  have hind : IndepFun Z (fun _ : Ω ↦ (0 : Fin n → ℝ)) P := indepFun_const_right Z 0
  exact (prob_indep_fubini_eq_integral hZ measurable_const hind hE_q).2

lemma condBerryEsseenSup_bounds {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (SigmaX : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) (Z : Ω → Matrix (Fin n) (Fin d) ℝ) (j : Fin d) (w₀ : Fin n → ℝ) :
    0 ≤ condBerryEsseenSup P SigmaX V σ Z j w₀ ∧
      condBerryEsseenSup P SigmaX V σ Z j w₀ ≤ 2 := by
  have hbdd_spec (t : ℝ) : |P.real {ω | unitCovariateDir SigmaX j ⬝ᵥ
      ((Z ω)ᵀ *ᵥ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀))) ≤ t} - stdNormalCdf t| ≤ 2 := by
    refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq one_add_one_eq_two)
    · rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans (by rw [probReal_univ])
    · rw [stdNormalCdf_def, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _
  have hbdd : BddAbove (Set.range fun t : ℝ ↦
      |P.real {ω | unitCovariateDir SigmaX j ⬝ᵥ
        ((Z ω)ᵀ *ᵥ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀))) ≤ t} - stdNormalCdf t|) :=
    ⟨2, by rintro _ ⟨t, rfl⟩; exact hbdd_spec t⟩
  refine ⟨(abs_nonneg _).trans (le_csSup hbdd (Set.mem_range_self 0)),
    csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hbdd_spec t

private lemma gammaPowerTerm_nonneg {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (zα h η₁ η₂ : ℝ)
    (hh : 0 ≤ h) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (w₀ : Fin n → ℝ) :
    0 ≤ gammaPowerTerm V zα h η₁ η₂ w₀ := by
  dsimp only [gammaPowerTerm]
  have hs : 0 ≤ h / Real.sqrt (errorQuadStat V w₀) := div_nonneg hh (Real.sqrt_nonneg _)
  have hle : zα - h / Real.sqrt (errorQuadStat V w₀) - η₁ * (h / Real.sqrt (errorQuadStat V w₀)) -
      η₂ ≤ zα - h / Real.sqrt (errorQuadStat V w₀) + η₁ * (h / Real.sqrt (errorQuadStat V w₀)) +
      η₂ := by
    nlinarith [mul_nonneg hη₁ hs]
  exact sub_nonneg.mpr (antitone_stdNormalTail hle)

private lemma gammaPowerTerm_le_one {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (zα h η₁ η₂ : ℝ)
    (w₀ : Fin n → ℝ) : gammaPowerTerm V zα h η₁ η₂ w₀ ≤ 1 := by
  dsimp only [gammaPowerTerm]
  linarith [stdNormalTail_le_one (zα - h / Real.sqrt (errorQuadStat V w₀) -
      η₁ * (h / Real.sqrt (errorQuadStat V w₀)) - η₂),
    stdNormalTail_nonneg (zα - h / Real.sqrt (errorQuadStat V w₀) +
      η₁ * (h / Real.sqrt (errorQuadStat V w₀)) + η₂)]

private lemma pointwise_power_approx_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T_st B_st S_st : Ω → ℝ} (hS : Measurable S_st)
    (zα s η₁ η₂ : ℝ) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hs : 0 ≤ s) :
    (|P.real {ω | zα < T_st ω + B_st ω} - stdNormalTail (zα - s)| ≤
      P.real {ω | η₁ * s ≤ |B_st ω - s|} + P.real {ω | η₂ ≤ |T_st ω - S_st ω|} +
        sSup (Set.range fun t : ℝ ↦ |P.real {ω | S_st ω ≤ t} - stdNormalCdf t|) +
        (stdNormalTail (zα - s - η₁ * s - η₂) - stdNormalTail (zα - s + η₁ * s + η₂))) := by
  let E1 := {ω | η₁ * s ≤ |B_st ω - s|}
  let E2 := {ω | η₂ ≤ |T_st ω - S_st ω|}
  let Δ := sSup (Set.range fun t : ℝ ↦ |P.real {ω | S_st ω ≤ t} - stdNormalCdf t|)
  let Γ := stdNormalTail (zα - s - η₁ * s - η₂) - stdNormalTail (zα - s + η₁ * s + η₂)
  have hbdd_spec (t : ℝ) : |P.real {ω | S_st ω ≤ t} - stdNormalCdf t| ≤ 2 := by
    refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq one_add_one_eq_two)
    · rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans (by rw [probReal_univ])
    · rw [stdNormalCdf_def, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _
  have hbdd_Δ : BddAbove (Set.range fun t : ℝ ↦ |P.real {ω | S_st ω ≤ t} - stdNormalCdf t|) :=
    ⟨2, by rintro _ ⟨t, rfl⟩; exact hbdd_spec t⟩
  have hΔ_tail (t : ℝ) : |P.real {ω | t < S_st ω} - stdNormalTail t| ≤ Δ := by
    have hmS : MeasurableSet {ω | S_st ω ≤ t} := hS measurableSet_Iic
    have hc : P.real {ω | t < S_st ω} = 1 - P.real {ω | S_st ω ≤ t} := by
      rw [show {ω | t < S_st ω} = {ω | S_st ω ≤ t}ᶜ by ext ω; simp [not_le],
        measureReal_compl hmS, probReal_univ]
    rw [hc, stdNormalTail_def, show (1 - P.real {ω | S_st ω ≤ t}) - (1 - stdNormalCdf t) =
        -(P.real {ω | S_st ω ≤ t} - stdNormalCdf t) by ring, abs_neg]
    exact le_csSup hbdd_Δ (Set.mem_range_self t)
  have hlow : stdNormalTail (zα - s) - (P.real E1 + P.real E2 + Δ + Γ) ≤
      P.real {ω | zα < T_st ω + B_st ω} := by
    let t₁ := zα - s + η₁ * s + η₂
    have hsub₁ : {ω | t₁ < S_st ω} ⊆ {ω | zα < T_st ω + B_st ω} ∪ (E1 ∪ E2) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, E1, E2] at hω hnot
      push Not at hnot
      have hB : s - B_st ω < η₁ * s :=
        (le_abs_self _).trans_lt (abs_sub_comm (B_st ω) s ▸ hnot.2.1)
      have hT : S_st ω - T_st ω < η₂ :=
        (le_abs_self _).trans_lt (abs_sub_comm (T_st ω) (S_st ω) ▸ hnot.2.2)
      linarith [hnot.1]
    have hm_u1 := (measureReal_mono hsub₁ (measure_ne_top P _)).trans
      (measureReal_union_le {ω | zα < T_st ω + B_st ω} (E1 ∪ E2) (μ := P))
    have hm_u2 := measureReal_union_le E1 E2 (μ := P)
    have hdt := (neg_le_abs _).trans (hΔ_tail t₁)
    have hΓ : stdNormalTail (zα - s) - stdNormalTail t₁ ≤ Γ := by
      dsimp only [Γ, t₁]
      have hle : zα - s - η₁ * s - η₂ ≤ zα - s := by nlinarith [mul_nonneg hη₁ hs]
      linarith [antitone_stdNormalTail hle]
    linarith
  have hupp : P.real {ω | zα < T_st ω + B_st ω} ≤
      stdNormalTail (zα - s) + (P.real E1 + P.real E2 + Δ + Γ) := by
    let t₂ := zα - s - η₁ * s - η₂
    have hsub₂ : {ω | zα < T_st ω + B_st ω} ⊆ {ω | t₂ < S_st ω} ∪ (E1 ∪ E2) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, E1, E2] at hω hnot
      push Not at hnot
      have hB : B_st ω - s < η₁ * s := (le_abs_self _).trans_lt hnot.2.1
      have hT : T_st ω - S_st ω < η₂ := (le_abs_self _).trans_lt hnot.2.2
      linarith
    have hm_u1 := (measureReal_mono hsub₂ (measure_ne_top P _)).trans
      (measureReal_union_le {ω | t₂ < S_st ω} (E1 ∪ E2) (μ := P))
    have hm_u2 := measureReal_union_le E1 E2 (μ := P)
    have hdt := (le_abs_self _).trans (hΔ_tail t₂)
    have hΓ : stdNormalTail t₂ - stdNormalTail (zα - s) ≤ Γ := by
      dsimp only [Γ, t₂]
      have hle : zα - s ≤ zα - s + η₁ * s + η₂ := by nlinarith [mul_nonneg hη₁ hs]
      linarith [antitone_stdNormalTail hle]
    linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Lemma S.19** (`\label{lemma: framework of pf of power}`, `arXiv:2410.05567v1` lines
2581--2739): decoupling power approximation via conditional good-$w$ events. -/
theorem power_framework_bound {n : ℕ} {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Matrix (Fin n) (Fin n) ℝ} {SigmaX : Matrix (Fin d) (Fin d) ℝ}
    {Z : Ω → Matrix (Fin n) (Fin d) ℝ} {w : Ω → Fin n → ℝ} {σ : ℝ}
    (hZ : Measurable Z) (hw : Measurable w) (hZw : IndepFun Z w P)
    (β : Fin d → ℝ) (j : Fin d) (zα h η₁ η₂ : ℝ) (hh : 0 ≤ h) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    {E_prop : Set (Fin n → ℝ)} (hE_prop : MeasurableSet E_prop) :
    let X := fun ω ↦ Z ω * CFC.sqrt SigmaX
    let ε := fun ω ↦ σ • (CFC.sqrt V *ᵥ w ω)
    let y := fun ω ↦ X ω *ᵥ β + ε ω
    (|P.real {ω | zα < olsTestStat (X ω) (y ω) j} - localPower h zα P V w| ≤
      2 * P.real {ω | w ω ∉ E_prop} +
        ∫ ω', E_prop.indicator (fun w₀ ↦
          P.real {ω | Z ω ∈ powerTestShiftEvent SigmaX V σ β j h η₁ w₀} +
          P.real {ω | Z ω ∈ powerApproxTEvent SigmaX V σ β j η₂ w₀} +
          condBerryEsseenSup P SigmaX V σ Z j w₀ +
          gammaPowerTerm V zα h η₁ η₂ w₀) (w ω') ∂P) := by
  dsimp only
  let E_test : Set (Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ)) :=
    {p | zα < olsTestStat (p.1 * CFC.sqrt SigmaX)
      ((p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) j}
  have hE_test : MeasurableSet E_test :=
    measurableSet_lt measurable_const (measurable_olsTestStat_Zw SigmaX V σ β j)
  have hfub_test := prob_indep_fubini_eq_integral hZ hw hZw hE_test
  let p_Z : (Fin n → ℝ) → ℝ := fun w₀ ↦
    P.real {ω | zα < olsTestStat (Z ω * CFC.sqrt SigmaX)
      ((Z ω * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ w₀)) j}
  have hpZ_meas : Measurable p_Z := hfub_test.2
  have hpZ_int : Integrable (fun ω' ↦ p_Z (w ω')) P :=
    Integrable.of_bound (hpZ_meas.comp hw).aestronglyMeasurable 1 (ae_of_all _ fun ω' ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans (by rw [probReal_univ]))
  let q_Z : (Fin n → ℝ) → ℝ := fun w₀ ↦ stdNormalTail (zα - h / Real.sqrt (errorQuadStat V w₀))
  have hδ_meas : Measurable (fun w₀ : Fin n → ℝ ↦ errorQuadStat V w₀) := by
    simp only [errorQuadStat_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i : Measurable fun w₀ : Fin n → ℝ ↦ w₀ i).mul
        (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul
          (measurable_pi_apply k : Measurable fun w₀ : Fin n → ℝ ↦ w₀ k))).div_const _
  have hqZ_meas : Measurable q_Z :=
    continuous_stdNormalTail.measurable.comp
      (measurable_const.sub (measurable_const.div hδ_meas.sqrt))
  have hqZ_int : Integrable (fun ω' ↦ q_Z (w ω')) P :=
    Integrable.of_bound (hqZ_meas.comp hw).aestronglyMeasurable 1 (ae_of_all _ fun ω' ↦ by
      rw [Real.norm_of_nonneg (stdNormalTail_nonneg _)]; exact stdNormalTail_le_one _)
  have hpi_eq : localPower h zα P V w = ∫ ω', q_Z (w ω') ∂P := by
    simp only [localPower_def, q_Z, stdNormalTail_eq_cdf_neg, neg_sub]
  have hdiff_int :
      |P.real {ω | zα < olsTestStat (Z ω * CFC.sqrt SigmaX)
          ((Z ω * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ w ω)) j} -
        localPower h zα P V w| ≤
      ∫ ω', |p_Z (w ω') - q_Z (w ω')| ∂P := by
    rw [show {ω | zα < olsTestStat (Z ω * CFC.sqrt SigmaX)
          ((Z ω * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ w ω)) j} =
        {ω | (Z ω, w ω) ∈ E_test} from rfl,
      hfub_test.1,
      show (fun ω' ↦ P.real {ω | (Z ω, w ω') ∈ E_test}) = fun ω' ↦ p_Z (w ω') from rfl,
      hpi_eq, ← integral_sub hpZ_int hqZ_int]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun ω' ↦ p_Z (w ω') - q_Z (w ω'))
  -- Measurability of the conditional bound terms
  have hE1_prod : MeasurableSet {p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) |
      p.1 ∈ powerTestShiftEvent SigmaX V σ β j h η₁ p.2} :=
    measurableSet_le (measurable_const.mul
        (measurable_const.div (hδ_meas.comp measurable_snd).sqrt))
      (continuous_abs.measurable.comp ((measurable_const.div
        (measurable_olsStdErr_Zw SigmaX V σ β j)).sub
        (measurable_const.div (hδ_meas.comp measurable_snd).sqrt)))
  have hp1_meas :
      Measurable (fun w₀ ↦ P.real {ω | Z ω ∈ powerTestShiftEvent SigmaX V σ β j h η₁ w₀}) :=
    (prob_indep_fubini_eq_integral hZ measurable_const (indepFun_const_right Z 0) hE1_prod).2
  have hS_meas : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      unitCovariateDir SigmaX j ⬝ᵥ (p.1ᵀ *ᵥ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ p.2)))) := by
    have hv_m : Measurable (fun w₀ : Fin n → ℝ ↦ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀))) := by
      refine Measurable.of_eval fun i ↦ ?_
      have hSw : Measurable (fun w₀ : Fin n → ℝ ↦ σ • (CFC.sqrt V *ᵥ w₀)) := by
        refine Measurable.of_eval fun k ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        exact measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦
          measurable_const.mul (measurable_pi_apply l))
      simp only [selfNormErrorVec_def, Pi.smul_apply, smul_eq_mul]
      exact (((continuous_norm.comp
        (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))).measurable.inv).comp hSw).mul
        ((measurable_pi_apply i).comp hSw)
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    refine Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_fst.eval_matrix.mul ((measurable_pi_apply i).comp (hv_m.comp measurable_snd)))
  have hT_meas : Measurable (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
      olsTStat (p.1 * CFC.sqrt SigmaX)
        ((p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) β j) := by
    rw [show (fun p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) ↦
          olsTStat (p.1 * CFC.sqrt SigmaX)
            ((p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) β j) =
        fun p ↦ olsTestStat (p.1 * CFC.sqrt SigmaX)
            ((p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) j -
          β j / olsStdErr (p.1 * CFC.sqrt SigmaX)
            ((p.1 * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ p.2)) j from funext fun p ↦ by
      simp only [olsTStat_def, olsTestStat_def, sub_div]]
    exact (measurable_olsTestStat_Zw SigmaX V σ β j).sub
      (measurable_const.div (measurable_olsStdErr_Zw SigmaX V σ β j))
  have hE2_prod : MeasurableSet {p : Matrix (Fin n) (Fin d) ℝ × (Fin n → ℝ) |
      p.1 ∈ powerApproxTEvent SigmaX V σ β j η₂ p.2} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hT_meas.sub hS_meas))
  have hp2_meas :
      Measurable (fun w₀ ↦ P.real {ω | Z ω ∈ powerApproxTEvent SigmaX V σ β j η₂ w₀}) :=
    (prob_indep_fubini_eq_integral hZ measurable_const (indepFun_const_right Z 0) hE2_prod).2
  have hΔ_meas := measurable_condBerryEsseenSup P SigmaX V σ hZ j
  have hΓ_meas : Measurable (gammaPowerTerm V zα h η₁ η₂) := by
    have hms : Measurable (fun w₀ : Fin n → ℝ ↦ h / Real.sqrt (errorQuadStat V w₀)) :=
      measurable_const.div hδ_meas.sqrt
    exact (continuous_stdNormalTail.measurable.comp
      (((measurable_const.sub hms).sub (measurable_const.mul hms)).sub measurable_const)).sub
      (continuous_stdNormalTail.measurable.comp
        (((measurable_const.sub hms).add (measurable_const.mul hms)).add measurable_const))
  let R : (Fin n → ℝ) → ℝ := fun w₀ ↦
    P.real {ω | Z ω ∈ powerTestShiftEvent SigmaX V σ β j h η₁ w₀} +
    P.real {ω | Z ω ∈ powerApproxTEvent SigmaX V σ β j η₂ w₀} +
    condBerryEsseenSup P SigmaX V σ Z j w₀ + gammaPowerTerm V zα h η₁ η₂ w₀
  have hR_meas : Measurable R := ((hp1_meas.add hp2_meas).add hΔ_meas).add hΓ_meas
  have hR_bd (w₀ : Fin n → ℝ) : 0 ≤ R w₀ ∧ R w₀ ≤ 5 := by
    have hΔ := condBerryEsseenSup_bounds P SigmaX V σ Z j w₀
    have hΓ0 := gammaPowerTerm_nonneg V zα h η₁ η₂ hh hη₁ hη₂ w₀
    have hΓ1 := gammaPowerTerm_le_one V zα h η₁ η₂ w₀
    have hp1_nn : 0 ≤ P.real {ω | Z ω ∈ powerTestShiftEvent SigmaX V σ β j h η₁ w₀} :=
      measureReal_nonneg
    have hp2_nn : 0 ≤ P.real {ω | Z ω ∈ powerApproxTEvent SigmaX V σ β j η₂ w₀} :=
      measureReal_nonneg
    have hp1 : P.real {ω | Z ω ∈ powerTestShiftEvent SigmaX V σ β j h η₁ w₀} ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans (by rw [probReal_univ])
    have hp2 : P.real {ω | Z ω ∈ powerApproxTEvent SigmaX V σ β j η₂ w₀} ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans (by rw [probReal_univ])
    exact ⟨by dsimp only [R]; linarith, by dsimp only [R]; linarith⟩
  have hpt_good (w₀ : Fin n → ℝ) : |p_Z w₀ - q_Z w₀| ≤ R w₀ := by
    let T_st (ω : Ω) := olsTStat (Z ω * CFC.sqrt SigmaX)
      ((Z ω * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ w₀)) β j
    let B_st (ω : Ω) := β j / olsStdErr (Z ω * CFC.sqrt SigmaX)
      ((Z ω * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ w₀)) j
    let S_st (ω : Ω) := unitCovariateDir SigmaX j ⬝ᵥ
      ((Z ω)ᵀ *ᵥ selfNormErrorVec (σ • (CFC.sqrt V *ᵥ w₀)))
    have hS_st_meas : Measurable S_st := by
      simp only [S_st, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      exact Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          hZ.eval_matrix.mul measurable_const)
    have hset : {ω | zα < olsTestStat (Z ω * CFC.sqrt SigmaX)
          ((Z ω * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ w₀)) j} =
        {ω | zα < T_st ω + B_st ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, T_st, B_st, olsTestStat_def, olsTStat_def, ← add_div,
        sub_add_cancel]
    have hrew : p_Z w₀ = P.real {ω | zα < T_st ω + B_st ω} := by
      dsimp only [p_Z]; rw [hset]
    have hpt := pointwise_power_approx_le P (T_st := T_st) (B_st := B_st) hS_st_meas zα
      (h / Real.sqrt (errorQuadStat V w₀)) η₁ η₂ hη₁ hη₂ (div_nonneg hh (Real.sqrt_nonneg _))
    have hE1_eq : {ω | η₁ * (h / Real.sqrt (errorQuadStat V w₀)) ≤
        |B_st ω - h / Real.sqrt (errorQuadStat V w₀)|} =
        {ω | Z ω ∈ powerTestShiftEvent SigmaX V σ β j h η₁ w₀} := rfl
    have hE2_eq : {ω | η₂ ≤ |T_st ω - S_st ω|} =
        {ω | Z ω ∈ powerApproxTEvent SigmaX V σ β j η₂ w₀} := rfl
    have hΔ_eq : sSup (Set.range fun t : ℝ ↦ |P.real {ω | S_st ω ≤ t} - stdNormalCdf t|) =
        condBerryEsseenSup P SigmaX V σ Z j w₀ := rfl
    have hΓ_eq : stdNormalTail (zα - h / Real.sqrt (errorQuadStat V w₀) -
          η₁ * (h / Real.sqrt (errorQuadStat V w₀)) - η₂) -
        stdNormalTail (zα - h / Real.sqrt (errorQuadStat V w₀) +
          η₁ * (h / Real.sqrt (errorQuadStat V w₀)) + η₂) =
        gammaPowerTerm V zα h η₁ η₂ w₀ := rfl
    simpa only [← hrew, hE1_eq, hE2_eq, hΔ_eq, hΓ_eq] using hpt
  have hpt_ind (ω' : Ω) : |p_Z (w ω') - q_Z (w ω')| ≤
      (E_propᶜ).indicator (fun _ ↦ (2 : ℝ)) (w ω') + E_prop.indicator R (w ω') := by
    by_cases hmem : w ω' ∈ E_prop
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), zero_add,
        Set.indicator_of_mem hmem]
      exact hpt_good (w ω')
    · rw [Set.indicator_of_mem (Set.mem_compl hmem), Set.indicator_of_notMem hmem, add_zero]
      have hp01 : 0 ≤ p_Z (w ω') ∧ p_Z (w ω') ≤ 1 :=
        ⟨measureReal_nonneg, (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans
          (by rw [probReal_univ])⟩
      have hq01 : 0 ≤ q_Z (w ω') ∧ q_Z (w ω') ≤ 1 :=
        ⟨stdNormalTail_nonneg _, stdNormalTail_le_one _⟩
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have h_abs_int : Integrable (fun ω' ↦ |p_Z (w ω') - q_Z (w ω')|) P :=
    (hpZ_int.sub hqZ_int).norm
  have h_compl_int : Integrable (fun ω' ↦ (E_propᶜ).indicator (fun _ ↦ (2 : ℝ)) (w ω')) P :=
    Integrable.of_bound
      ((Measurable.indicator measurable_const hE_prop.compl).comp hw).aestronglyMeasurable 2
      (ae_of_all _ fun ω' ↦ by
        by_cases hmem : w ω' ∈ E_prop
        · simp [Set.indicator, hmem]
        · simp [Set.indicator, hmem])
  have h_good_int : Integrable (fun ω' ↦ E_prop.indicator R (w ω')) P :=
    Integrable.of_bound
      ((Measurable.indicator hR_meas hE_prop).comp hw).aestronglyMeasurable 5
      (ae_of_all _ fun ω' ↦ by
        by_cases hmem : w ω' ∈ E_prop
        · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (hR_bd _).1]
          exact (hR_bd _).2
        · simp [Set.indicator_of_notMem hmem])
  have h_compl_eq : (∫ ω', (E_propᶜ).indicator (fun _ ↦ (2 : ℝ)) (w ω') ∂P) =
      2 * P.real {ω | w ω ∉ E_prop} := by
    have heq : (fun ω' ↦ (E_propᶜ).indicator (fun _ ↦ (2 : ℝ)) (w ω')) =
        (w ⁻¹' E_propᶜ).indicator fun _ ↦ (2 : ℝ) := by
      ext ω'; by_cases hmem : w ω' ∈ E_prop <;> simp [Set.indicator, hmem]
    rw [heq, integral_indicator (hw hE_prop.compl), setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  calc
    |P.real {ω | zα < olsTestStat (Z ω * CFC.sqrt SigmaX)
          ((Z ω * CFC.sqrt SigmaX) *ᵥ β + σ • (CFC.sqrt V *ᵥ w ω)) j} -
        localPower h zα P V w|
        ≤ ∫ ω', |p_Z (w ω') - q_Z (w ω')| ∂P := hdiff_int
    _ ≤ ∫ ω', ((E_propᶜ).indicator (fun _ ↦ (2 : ℝ)) (w ω') + E_prop.indicator R (w ω')) ∂P :=
          integral_mono h_abs_int (h_compl_int.add h_good_int) hpt_ind
    _ = (∫ ω', (E_propᶜ).indicator (fun _ ↦ (2 : ℝ)) (w ω') ∂P) +
          ∫ ω', E_prop.indicator R (w ω') ∂P :=
          integral_add h_compl_int h_good_int
    _ = 2 * P.real {ω | w ω ∉ E_prop} + ∫ ω', E_prop.indicator R (w ω') ∂P := by rw [h_compl_eq]

end PowerFramework

end Papers.arxiv_2410_05567
