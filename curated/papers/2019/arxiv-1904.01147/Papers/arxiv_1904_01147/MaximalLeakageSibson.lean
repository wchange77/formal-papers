module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianrui Xiao, Ashish Khisti, "Maximal
   Information Leakage based Privacy Preserving Data Disclosure Mechanisms", arXiv:1904.01147
   (v1), https://arxiv.org/abs/1904.01147v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1904_01147.BinaryGaussianSetup
public import Papers.arxiv_1904_01147.AffineOptimization
public import Papers.arxiv_1904_01147.MapAccuracy

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Maximal Information Leakage and Sibson Mutual Information for Binary Gaussian Channels

Formalizes Sections 4.E, 4.F.1, and Appendix 1 Section C of Tianrui Xiao and Ashish Khisti,
*Maximal Information Leakage based Privacy Preserving Data Disclosure Mechanisms*
(`arXiv:1904.01147v1`):

1. **Exact Maximal Information Leakage ($I_\infty$)** (`ClassicDetectionv1.1.tex:133-168`,
   ): closed form
   $I_\infty(C; Z) = \log(2 Q((\mu_0' - \mu_1') / (2\sigma)))$ for $\mu_0' \le \mu_1'$, strict
   monotonicity in $d = (\mu_1' - \mu_0') / \sigma \ge 0$, and reduction to `affineObj`.
2. **Exact Order-$\alpha$ Sibson MI ($I_\alpha$), Piecewise-Max Approximation, and Two-Sided Bound**
   (`MaximalInfoLeakage.tex:1-73`, ): exact formula via
   `InformationTheory.sibsonMutualInfo_ofReal_eq_of_withDensity`, threshold `sibsonApproxThreshold`,
   closed form `sibsonApproxOfGap`, and $\mathrm{sibsonApprox} \le (I_\alpha(C; Z)).\mathrm{toReal}
   \le \mathrm{sibsonApprox} + \frac{\log 2}{\alpha - 1}$ for $\alpha > 1$.
3. **Appendix 1 Section C Derivative and Monotonicity** (`Extras.tex:102-131`): positive derivative
   `sibsonApproxGapDeriv` on $(0, \infty)$, right continuity at $0$, strict monotonicity on
   $[0, \infty)$, and minimization reduction to `affineObj`.
4. **Exact $I_\alpha$ Data-Processing Monotonicity via Contracting Gaussian Kernels**: monotonicity
   of $I_\alpha(C; Z)$ for all $\alpha \in [0, \infty]$ under shrunk mean separation via
   `contractingGaussianKernel` and `InformationTheory.sibsonMutualInfo_comp_le`, yielding exact
   Regime 1 and Regime 2 optimality.
5. **High-Order Asymptotics ($\alpha \to \infty$), Joint Equivalence Corollary, Erratum & Witness**:
   convergence $I_\alpha \to I_\infty$ (`MaximalInfoLeakage.tex:74-82`), four-objective equivalence
   (`MaximalInfoLeakage.tex:84-90`,
   ), dropped-$1/\alpha$
   erratum disproof (`MaximalInfoLeakage.tex:66`, `Extras.tex:106`), and synthetic witness
   (`Experiments.tex:5`).

## Main declarations

* `Papers.arxiv_1904_01147.maxLeakageOfGap`,
  `Papers.arxiv_1904_01147.sibsonMutualInfo_top_gaussianBinaryKernel`,
  `Papers.arxiv_1904_01147.strictMonoOn_maxLeakageOfGap`,
  `Papers.arxiv_1904_01147.isMinOn_sibsonMutualInfo_top_iff_isMaxOn_affineObj`
* `Papers.arxiv_1904_01147.sibsonApproxThreshold`,
  `Papers.arxiv_1904_01147.sibsonApproxOfGap`, `Papers.arxiv_1904_01147.sibsonApprox`,
  `Papers.arxiv_1904_01147.sibsonApprox_eq_log_sibsonApproxOfGap`,
  `Papers.arxiv_1904_01147.sibsonApprox_two_sided_bound`
* `Papers.arxiv_1904_01147.sibsonApproxGapDeriv`,
  `Papers.arxiv_1904_01147.hasDerivAt_sibsonApproxOfGap`,
  `Papers.arxiv_1904_01147.strictMonoOn_sibsonApproxOfGap`,
  `Papers.arxiv_1904_01147.isMinOn_sibsonApprox_iff_isMaxOn_affineObj`
* `Papers.arxiv_1904_01147.contractingGaussianKernel`,
  `Papers.arxiv_1904_01147.sibsonMutualInfo_gaussianBinaryKernel_mono_of_gap_le`,
  `Papers.arxiv_1904_01147.sibsonMutualInfo_exact_regime1`,
  `Papers.arxiv_1904_01147.sibsonMutualInfo_exact_regime2`
* `Papers.arxiv_1904_01147.tendsto_sibsonApprox_atTop`,
  `Papers.arxiv_1904_01147.tendsto_toReal_sibsonMutualInfo_atTop`,
  `Papers.arxiv_1904_01147.cor_affine_objectives_equivalence`
* `Papers.arxiv_1904_01147.paperSibsonDroppedExpExpr`,
  `Papers.arxiv_1904_01147.erratum_sibson_dropped_exponent_counterexample`,
  `Papers.arxiv_1904_01147.maximalLeakageSibson_synthetic_witness`

## Formalization Notes

* `Sections/MaximalInfoLeakage.tex:66` and `Sections/Extras.tex:106` write $(1 - \tilde{p})$
  instead of $(1 - \tilde{p})^{1/\alpha}$ in the second term of `sibsonApproxOfGap`; disproved at
  $\tilde{p} = 9/10, \alpha = 2, d_1 = 1/10, d_2 = 1$ by
  `erratum_sibson_dropped_exponent_counterexample`.
* `Sections/Extras.tex:128` simplifies $-\tfrac{1}{2} - \tfrac{1}{2}$ inside the final bracket as
  $-\tfrac{1}{2}$, introducing a spurious factor of $1/2$ in the derivative; corrected in
  `sibsonApproxGapDeriv` and `hasDerivAt_sibsonApproxOfGap`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1904_01147

/-! ### Maximal Information Leakage ($I_\infty$) for Equal-Variance Binary Gaussians -/

section MaximalInformationLeakage

/-- Pointwise evaluation of `InformationTheory.maximalLeakageIntegrand` on `gaussianBinaryPDF`
when $0 < p < 1$. -/
theorem maximalLeakageIntegrand_gaussianBinaryPDF {p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (z : ℝ) :
    InformationTheory.maximalLeakageIntegrand (binaryClassMeasure p hp0.le hp1.le)
        (gaussianBinaryPDF μ₀' μ₁' σ) z =
      ENNReal.ofReal
        (max (ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z)
          (ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z)) := by
  have hμ0 : binaryClassMeasure p hp0.le hp1.le {0} ≠ 0 :=
    binaryClassMeasure_singleton_ne_zero hp0 hp1 0
  have hμ1 : binaryClassMeasure p hp0.le hp1.le {1} ≠ 0 :=
    binaryClassMeasure_singleton_ne_zero hp0 hp1 1
  rw [InformationTheory.maximalLeakageIntegrand_def]
  have hi :
      (⨆ c : Fin 2,
          if binaryClassMeasure p hp0.le hp1.le {c} = 0 then 0
          else gaussianBinaryPDF μ₀' μ₁' σ c z) =
        max (gaussianBinaryPDF μ₀' μ₁' σ 0 z) (gaussianBinaryPDF μ₀' μ₁' σ 1 z) :=
    le_antisymm
      (iSup_le fun c ↦ by
        fin_cases c <;>
          simp only [Fin.zero_eta, Fin.mk_one, ite_eq_right hμ0, ite_eq_right hμ1,
            le_max_left, le_max_right])
      (max_le (le_iSup_of_le 0 (by rw [ite_eq_right hμ0]))
        (le_iSup_of_le 1 (by rw [ite_eq_right hμ1])))
  rw [hi, gaussianBinaryPDF_apply, gaussianBinaryPDF_apply, ite_eq_left rfl,
    ite_eq_right one_ne_zero, ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDF_def]
  dsimp only
  rw [ENNReal.ofReal_max]

private lemma gaussianPDFReal_le_iff_le_midpoint {μ₀' μ₁' σ : ℝ} (hσ : 0 < σ) (hμ : μ₀' < μ₁')
    (z : ℝ) :
    ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z ≤
        ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z ↔
      z ≤ (μ₀' + μ₁') / 2 := by
  have h2sig : 0 < 2 * σ ^ 2 := by positivity
  rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def,
    coe_gaussianVar, mul_le_mul_iff_right₀ (by positivity), Real.exp_le_exp,
    div_le_div_iff_of_pos_right h2sig]
  have hdiff : -(z - μ₀') ^ 2 - -(z - μ₁') ^ 2 = 2 * (μ₁' - μ₀') * ((μ₀' + μ₁') / 2 - z) := by
    ring
  have hpos : 0 < 2 * (μ₁' - μ₀') := by linarith
  constructor <;> intro h <;> nlinarith

/-- Exact real-valued maximal-leakage partition integral for `gaussianBinaryPDF` when
$0 < p < 1$, $\sigma > 0$, and $\mu_0' \le \mu_1'$. -/
theorem maximalLeakagePartition_gaussianBinaryPDF_toReal {p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hσ : 0 < σ) (hμ : μ₀' ≤ μ₁') :
    (InformationTheory.maximalLeakagePartition (binaryClassMeasure p hp0.le hp1.le)
        (gaussianBinaryPDF μ₀' μ₁' σ) volume).toReal =
      2 * ProbabilityTheory.gaussianQ ((μ₀' - μ₁') / (2 * σ)) := by
  have hint_max : Integrable (fun z : ℝ ↦
      max (ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z)
        (ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z)) :=
    (ProbabilityTheory.integrable_gaussianPDFReal μ₀' (gaussianVar σ)).sup
      (ProbabilityTheory.integrable_gaussianPDFReal μ₁' (gaussianVar σ))
  rw [InformationTheory.maximalLeakagePartition_def]
  simp_rw [maximalLeakageIntegrand_gaussianBinaryPDF hp0 hp1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_max (Eventually.of_forall fun z ↦
      le_max_of_le_left (ProbabilityTheory.gaussianPDFReal_nonneg _ _ z)),
    ENNReal.toReal_ofReal (integral_nonneg fun z ↦
      le_max_of_le_left (ProbabilityTheory.gaussianPDFReal_nonneg _ _ z))]
  rcases eq_or_lt_of_le hμ with rfl | hlt
  · simp only [max_self, ProbabilityTheory.integral_gaussianPDFReal_eq_one μ₀'
      (gaussianVar_ne_zero hσ.ne'), sub_self, zero_div, ProbabilityTheory.gaussianQ_zero]
    norm_num
  · let z₀ : ℝ := (μ₀' + μ₁') / 2
    rw [← integral_add_compl (measurableSet_Iic (a := z₀)) hint_max, Set.compl_Iic,
      setIntegral_congr_fun measurableSet_Iic fun z hz ↦
        max_eq_left ((gaussianPDFReal_le_iff_le_midpoint hσ hlt z).2 hz),
      setIntegral_congr_fun measurableSet_Ioi fun z hz ↦
        max_eq_right (le_of_not_ge (mt (gaussianPDFReal_le_iff_le_midpoint hσ hlt z).1
          (not_le.2 hz))),
      integral_Iic_gaussianPDFReal_eq_gaussianQ hσ z₀,
      integral_Ioi_gaussianPDFReal_eq_gaussianQ hσ z₀,
      show (μ₀' - z₀) / σ = (μ₀' - μ₁') / (2 * σ) by dsimp only [z₀]; ring,
      show (z₀ - μ₁') / σ = (μ₀' - μ₁') / (2 * σ) by dsimp only [z₀]; ring]
    ring

/-- **Theorem (`thm:MaxIL affine`)**: for $0 < p < 1$, $\sigma > 0$, and $\mu_0' \le \mu_1'$,
$I_\infty(C; Z) = \log(2 Q((\mu_0' - \mu_1') / (2\sigma)))$. -/
theorem sibsonMutualInfo_top_gaussianBinaryKernel {p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hμ : μ₀' ≤ μ₁') :
    InformationTheory.sibsonMutualInfo ⊤ (binaryClassMeasure p hp0.le hp1.le)
        (gaussianBinaryKernel μ₀' μ₁' σ) =
      ENNReal.ofReal (Real.log (2 * ProbabilityTheory.gaussianQ ((μ₀' - μ₁') / (2 * σ)))) := by
  rw [InformationTheory.sibsonMutualInfo_top_eq_of_withDensity (binaryClassMeasure p hp0.le hp1.le)
      volume (gaussianBinaryKernel μ₀' μ₁' σ) (gaussianBinaryPDF μ₀' μ₁' σ)
      (fun c ↦ measurable_gaussianBinaryPDF μ₀' μ₁' σ c)
      (fun c ↦ gaussianBinaryKernel_eq_withDensity hσ.ne' c),
    maximalLeakagePartition_gaussianBinaryPDF_toReal hp0 hp1 hσ hμ]

/-- Closed-form maximal information leakage $I_\infty(d) = \log(2 Q(-d / 2))$ for normalized gap
$d = (\mu_1' - \mu_0') / \sigma \ge 0$. -/
noncomputable def maxLeakageOfGap (d : ℝ) : ℝ := Real.log (2 * ProbabilityTheory.gaussianQ (-d / 2))

/-- Definitional unfolding of `maxLeakageOfGap`. -/
theorem maxLeakageOfGap_def (d : ℝ) :
    maxLeakageOfGap d = Real.log (2 * ProbabilityTheory.gaussianQ (-d / 2)) := (rfl)

/-- At $d = 0$, `maxLeakageOfGap 0 = 0`. -/
@[simp]
theorem maxLeakageOfGap_zero : maxLeakageOfGap 0 = 0 := by simp [maxLeakageOfGap_def]

/-- Nonnegativity of `maxLeakageOfGap d` for all $d \ge 0$. -/
theorem maxLeakageOfGap_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ maxLeakageOfGap d := by
  rw [maxLeakageOfGap_def]
  refine Real.log_nonneg ?_
  have hq : 1 / 2 ≤ ProbabilityTheory.gaussianQ (-d / 2) := by
    rw [← ProbabilityTheory.gaussianQ_zero]
    exact ProbabilityTheory.antitone_gaussianQ (by linarith)
  linarith

/-- Strict positivity of `maxLeakageOfGap d` for all $d > 0$. -/
theorem maxLeakageOfGap_pos {d : ℝ} (hd : 0 < d) : 0 < maxLeakageOfGap d := by
  rw [maxLeakageOfGap_def]
  refine Real.log_pos ?_
  have hq : 1 / 2 < ProbabilityTheory.gaussianQ (-d / 2) := by
    rw [← ProbabilityTheory.gaussianQ_zero]
    exact ProbabilityTheory.strictAnti_gaussianQ (by linarith)
  linarith

/-- Real-valued maximal information leakage in terms of `maxLeakageOfGap (normGap μ₀' μ₁' σ)`. -/
theorem toReal_sibsonMutualInfo_top_gaussianBinaryKernel {p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hσ : 0 < σ) (hμ : μ₀' ≤ μ₁') :
    (InformationTheory.sibsonMutualInfo ⊤ (binaryClassMeasure p hp0.le hp1.le)
        (gaussianBinaryKernel μ₀' μ₁' σ)).toReal = maxLeakageOfGap (normGap μ₀' μ₁' σ) := by
  rw [sibsonMutualInfo_top_gaussianBinaryKernel hp0 hp1 hσ hμ, neg_half_normGap,
    ← maxLeakageOfGap_def, ENNReal.toReal_ofReal (maxLeakageOfGap_nonneg (normGap_nonneg hμ hσ))]

/-- Strict monotonicity of `maxLeakageOfGap` on $[0, \infty)$. -/
theorem strictMonoOn_maxLeakageOfGap : StrictMonoOn maxLeakageOfGap (Set.Ici 0) := by
  intro d₁ _ d₂ _ hlt
  rw [maxLeakageOfGap_def, maxLeakageOfGap_def]
  refine Real.log_lt_log (by positivity [ProbabilityTheory.gaussianQ_pos (-d₁ / 2)]) ?_
  have hq := ProbabilityTheory.strictAnti_gaussianQ (show -d₂ / 2 < -d₁ / 2 by linarith)
  linarith

/-- Pairwise order equivalence between minimizing `sibsonMutualInfo ⊤` and maximizing `affineObj`
on `feasibleShifts`. -/
theorem sibsonMutualInfo_top_shifted_le_iff {μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) {β β' : ℝ × ℝ} (hβ : β ∈ feasibleShifts μ₀ μ₁ p D)
    (hβ' : β' ∈ feasibleShifts μ₀ μ₁ p D) :
    InformationTheory.sibsonMutualInfo ⊤ (binaryClassMeasure p hp0.le hp1.le)
          (gaussianBinaryKernel (μ₀ + β.1) (μ₁ - β.2) σ) ≤
        InformationTheory.sibsonMutualInfo ⊤ (binaryClassMeasure p hp0.le hp1.le)
          (gaussianBinaryKernel (μ₀ + β'.1) (μ₁ - β'.2) σ) ↔
      affineObj μ₀ μ₁ σ β'.1 β'.2 ≤ affineObj μ₀ μ₁ σ β.1 β.2 := by
  have hμ := ((mem_feasibleShifts _ _ _ _ _ _).1 hβ).2.2.2
  have hμ' := ((mem_feasibleShifts _ _ _ _ _ _).1 hβ').2.2.2
  rw [sibsonMutualInfo_top_gaussianBinaryKernel hp0 hp1 hσ hμ,
    sibsonMutualInfo_top_gaussianBinaryKernel hp0 hp1 hσ hμ',
    neg_half_normGap, neg_half_normGap, ← maxLeakageOfGap_def, ← maxLeakageOfGap_def,
    ENNReal.ofReal_le_ofReal_iff (maxLeakageOfGap_nonneg (normGap_nonneg hμ' hσ)),
    strictMonoOn_normGap_le_iff_affineObj_ge strictMonoOn_maxLeakageOfGap hσ hβ hβ']

/-- **Theorem (`thm:MaxIL affine`, optimization reduction)**: minimizing $I_\infty(C; Z)$ over
`feasibleShifts μ₀ μ₁ p D` reduces strictly to maximizing `affineObj`. -/
theorem isMinOn_sibsonMutualInfo_top_iff_isMaxOn_affineObj {μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hσ : 0 < σ) {βStar : ℝ × ℝ} (hβ : βStar ∈ feasibleShifts μ₀ μ₁ p D) :
    IsMinOn (fun β : ℝ × ℝ ↦ InformationTheory.sibsonMutualInfo ⊤
          (binaryClassMeasure p hp0.le hp1.le) (gaussianBinaryKernel (μ₀ + β.1) (μ₁ - β.2) σ))
        (feasibleShifts μ₀ μ₁ p D) βStar ↔
      IsMaxOn (fun β : ℝ × ℝ ↦ affineObj μ₀ μ₁ σ β.1 β.2)
        (feasibleShifts μ₀ μ₁ p D) βStar :=
  ⟨fun h _ hβ' ↦ (sibsonMutualInfo_top_shifted_le_iff hp0 hp1 hσ hβ hβ').1 (h hβ'),
   fun h _ hβ' ↦ (sibsonMutualInfo_top_shifted_le_iff hp0 hp1 hσ hβ hβ').2 (h hβ')⟩

end MaximalInformationLeakage

/-! ### Exact Order-$\alpha$ Sibson Mutual Information and Piecewise-Max Approximation -/

section SibsonApproxAndTwoSidedBound

/-- Crossover threshold
$z_0 = \bigl(\frac{2\sigma^2}{\alpha}\log\frac{1 - p}{p} + \mu_0'^2 - \mu_1'^2\bigr) /
  (2(\mu_0' - \mu_1'))$. -/
noncomputable def sibsonApproxThreshold (p α μ₀' μ₁' σ : ℝ) : ℝ :=
  (2 * σ ^ 2 / α * Real.log ((1 - p) / p) + μ₀' ^ 2 - μ₁' ^ 2) / (2 * (μ₀' - μ₁'))

/-- Definitional unfolding of `sibsonApproxThreshold`. -/
theorem sibsonApproxThreshold_def (p α μ₀' μ₁' σ : ℝ) :
    sibsonApproxThreshold p α μ₀' μ₁' σ =
      (2 * σ ^ 2 / α * Real.log ((1 - p) / p) + μ₀' ^ 2 - μ₁' ^ 2) / (2 * (μ₀' - μ₁')) := (rfl)

/-- Pointwise piecewise-max integrand
$\max(p^{1/\alpha} \mathcal{N}(\mu_0', \sigma^2)(z),
  (1 - p)^{1/\alpha} \mathcal{N}(\mu_1', \sigma^2)(z))$. -/
noncomputable def sibsonApproxIntegrand (α p μ₀' μ₁' σ z : ℝ) : ℝ :=
  max (p ^ α⁻¹ * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z)
    ((1 - p) ^ α⁻¹ * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z)

/-- Piecewise-max partition integral $\int_{\mathbb{R}} \max(\cdots)\,dz$. -/
noncomputable def sibsonApproxPartition (α p μ₀' μ₁' σ : ℝ) : ℝ :=
  ∫ z, sibsonApproxIntegrand α p μ₀' μ₁' σ z

/-- Piecewise-max Sibson mutual information approximation
$\frac{\alpha}{\alpha - 1} \log \int_{\mathbb{R}} \max(\cdots)\,dz$. -/
noncomputable def sibsonApprox (α p μ₀' μ₁' σ : ℝ) : ℝ :=
  α / (α - 1) * Real.log (sibsonApproxPartition α p μ₀' μ₁' σ)

/-- Definitional unfolding of `sibsonApprox`. -/
theorem sibsonApprox_def (α p μ₀' μ₁' σ : ℝ) :
    sibsonApprox α p μ₀' μ₁' σ =
      α / (α - 1) * Real.log (sibsonApproxPartition α p μ₀' μ₁' σ) := (rfl)

/-- Closed-form piecewise-max partition integral as a function of order $\alpha$, prior $p$, and
normalized gap $d = (\mu_1' - \mu_0') / \sigma \ge 0$. -/
noncomputable def sibsonApproxOfGap (α p d : ℝ) : ℝ :=
  if d ≤ 0 then max (p ^ α⁻¹) ((1 - p) ^ α⁻¹)
  else p ^ α⁻¹ * ProbabilityTheory.gaussianQ (1 / (d * α) * Real.log ((1 - p) / p) - d / 2) +
    (1 - p) ^ α⁻¹ * ProbabilityTheory.gaussianQ (-1 / (d * α) * Real.log ((1 - p) / p) - d / 2)

/-- Definitional unfolding of `sibsonApproxOfGap`. -/
theorem sibsonApproxOfGap_def (α p d : ℝ) :
    sibsonApproxOfGap α p d =
      if d ≤ 0 then max (p ^ α⁻¹) ((1 - p) ^ α⁻¹)
      else p ^ α⁻¹ *
          ProbabilityTheory.gaussianQ (1 / (d * α) * Real.log ((1 - p) / p) - d / 2) +
        (1 - p) ^ α⁻¹ *
          ProbabilityTheory.gaussianQ (-1 / (d * α) * Real.log ((1 - p) / p) - d / 2) := (rfl)

/-- Value of `sibsonApproxOfGap` when $d \le 0$. -/
theorem sibsonApproxOfGap_of_nonpos (α p : ℝ) {d : ℝ} (hd : d ≤ 0) :
    sibsonApproxOfGap α p d = max (p ^ α⁻¹) ((1 - p) ^ α⁻¹) := by simp [sibsonApproxOfGap_def, hd]

/-- Value of `sibsonApproxOfGap` when $d > 0$. -/
theorem sibsonApproxOfGap_of_pos (α p : ℝ) {d : ℝ} (hd : 0 < d) :
    sibsonApproxOfGap α p d =
      p ^ α⁻¹ * ProbabilityTheory.gaussianQ (1 / (d * α) * Real.log ((1 - p) / p) - d / 2) +
        (1 - p) ^ α⁻¹ *
          ProbabilityTheory.gaussianQ (-1 / (d * α) * Real.log ((1 - p) / p) - d / 2) := by
  simp [sibsonApproxOfGap_def, not_le.2 hd]

/-- At $d = 0$, `sibsonApproxOfGap α p 0 = max (p ^ α⁻¹) ((1 - p) ^ α⁻¹)`. -/
@[simp]
theorem sibsonApproxOfGap_zero (α p : ℝ) :
    sibsonApproxOfGap α p 0 = max (p ^ α⁻¹) ((1 - p) ^ α⁻¹) :=
  sibsonApproxOfGap_of_nonpos α p le_rfl

/-- Strict positivity of `sibsonApproxOfGap α p d` for $0 < p < 1$. -/
theorem sibsonApproxOfGap_pos {α p d : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < sibsonApproxOfGap α p d := by
  rw [sibsonApproxOfGap_def]
  split_ifs
  · exact lt_max_of_lt_left (Real.rpow_pos_of_pos hp0 _)
  · exact add_pos (mul_pos (Real.rpow_pos_of_pos hp0 _) (ProbabilityTheory.gaussianQ_pos _))
      (mul_pos (Real.rpow_pos_of_pos (sub_pos.2 hp1) _) (ProbabilityTheory.gaussianQ_pos _))

/-- Integrability of `sibsonApproxIntegrand α p μ₀' μ₁' σ` on `ℝ`. -/
theorem integrable_sibsonApproxIntegrand (α p μ₀' μ₁' σ : ℝ) :
    Integrable (sibsonApproxIntegrand α p μ₀' μ₁' σ) :=
  ((ProbabilityTheory.integrable_gaussianPDFReal μ₀' (gaussianVar σ)).const_mul _).sup
    ((ProbabilityTheory.integrable_gaussianPDFReal μ₁' (gaussianVar σ)).const_mul _)

/-- **Crossover threshold equivalence**: for $0 < p < 1$, $\sigma > 0$, and $\mu_0' < \mu_1'$,
$z \le \mathrm{sibsonApproxThreshold}\;p\;\alpha\;\mu_0'\;\mu_1'\;\sigma$ iff class $0$ dominates
class $1$ in `sibsonApproxIntegrand`. -/
theorem le_sibsonApproxThreshold_iff {p α μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hμ : μ₀' < μ₁') (z : ℝ) :
    z ≤ sibsonApproxThreshold p α μ₀' μ₁' σ ↔
      (1 - p) ^ α⁻¹ * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z ≤
        p ^ α⁻¹ * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have h2sig : 0 < 2 * σ ^ 2 := by positivity
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by positivity
  have hp_pow : 0 < p ^ α⁻¹ := Real.rpow_pos_of_pos hp0 _
  rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def,
    coe_gaussianVar,
    show (1 - p) ^ α⁻¹ * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(z - μ₁') ^ 2 / (2 * σ ^ 2))) =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        ((1 - p) ^ α⁻¹ * Real.exp (-(z - μ₁') ^ 2 / (2 * σ ^ 2))) by ring,
    show p ^ α⁻¹ * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(z - μ₀') ^ 2 / (2 * σ ^ 2))) =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        (p ^ α⁻¹ * Real.exp (-(z - μ₀') ^ 2 / (2 * σ ^ 2))) by ring,
    mul_le_mul_iff_right₀ hc_pos]
  have hexp :
      (1 - p) ^ α⁻¹ * Real.exp (-(z - μ₁') ^ 2 / (2 * σ ^ 2)) ≤
        p ^ α⁻¹ * Real.exp (-(z - μ₀') ^ 2 / (2 * σ ^ 2)) ↔
      ((1 - p) / p) ^ α⁻¹ ≤
        Real.exp ((-(z - μ₀') ^ 2 + (z - μ₁') ^ 2) / (2 * σ ^ 2)) := by
    rw [← mul_le_mul_iff_left₀ (Real.exp_pos ((z - μ₁') ^ 2 / (2 * σ ^ 2))),
      mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show -(z - μ₁') ^ 2 / (2 * σ ^ 2) + (z - μ₁') ^ 2 / (2 * σ ^ 2) = 0 by ring,
      Real.exp_zero, mul_one,
      show -(z - μ₀') ^ 2 / (2 * σ ^ 2) + (z - μ₁') ^ 2 / (2 * σ ^ 2) =
        (-(z - μ₀') ^ 2 + (z - μ₁') ^ 2) / (2 * σ ^ 2) by ring,
      mul_comm (p ^ α⁻¹), ← div_le_iff₀ hp_pow, ← Real.div_rpow h1p.le hp0.le]
  rw [hexp, Real.rpow_def_of_pos (div_pos h1p hp0), Real.exp_le_exp, le_div_iff₀ h2sig]
  have hpoly : (-(z - μ₀') ^ 2 + (z - μ₁') ^ 2) = 2 * (μ₁' - μ₀') * ((μ₀' + μ₁') / 2 - z) := by
    ring
  have hmul_id :
      2 * (μ₁' - μ₀') * sibsonApproxThreshold p α μ₀' μ₁' σ =
        -(Real.log ((1 - p) / p) * α⁻¹) * (2 * σ ^ 2) + (μ₁' - μ₀') * (μ₀' + μ₁') := by
    rw [sibsonApproxThreshold_def]; field_simp [sub_ne_zero.2 hμ.ne]; ring
  rw [hpoly]
  have hlin :
      Real.log ((1 - p) / p) * α⁻¹ * (2 * σ ^ 2) ≤
          2 * (μ₁' - μ₀') * ((μ₀' + μ₁') / 2 - z) ↔
        2 * (μ₁' - μ₀') * z ≤ 2 * (μ₁' - μ₀') * sibsonApproxThreshold p α μ₀' μ₁' σ := by
    rw [hmul_id]; constructor <;> intro h <;> linarith
  rw [hlin, mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (μ₁' - μ₀'))]

/-- Exact Gaussian-tail evaluation of `sibsonApproxPartition` for $\mu_0' < \mu_1'$. -/
theorem sibsonApproxPartition_eq_tail {α p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hμ : μ₀' < μ₁') :
    let z₀ := sibsonApproxThreshold p α μ₀' μ₁' σ
    sibsonApproxPartition α p μ₀' μ₁' σ =
      p ^ α⁻¹ * (1 - ProbabilityTheory.gaussianQ ((z₀ - μ₀') / σ)) +
        (1 - p) ^ α⁻¹ * ProbabilityTheory.gaussianQ ((z₀ - μ₁') / σ) := by
  intro z₀
  rw [sibsonApproxPartition,
    ← integral_add_compl (measurableSet_Iic (a := z₀)) (integrable_sibsonApproxIntegrand ..),
    Set.compl_Iic,
    setIntegral_congr_fun (f := sibsonApproxIntegrand α p μ₀' μ₁' σ) measurableSet_Iic (fun z hz ↦
      max_eq_left ((le_sibsonApproxThreshold_iff (α := α) hp0 hp1 hσ hμ z).1 hz)),
    setIntegral_congr_fun (f := sibsonApproxIntegrand α p μ₀' μ₁' σ) measurableSet_Ioi (fun z hz ↦
      max_eq_right (le_of_not_ge (mt (le_sibsonApproxThreshold_iff (α := α) hp0 hp1 hσ hμ z).2
        (not_le.2 hz)))),
    integral_const_mul, integral_const_mul,
    integral_Iic_gaussianPDFReal_eq_gaussianQ hσ z₀,
    integral_Ioi_gaussianPDFReal_eq_gaussianQ hσ z₀,
    show (μ₀' - z₀) / σ = -((z₀ - μ₀') / σ) by ring, ProbabilityTheory.gaussianQ_neg]

/-- Unified closed-form evaluation of `sibsonApproxPartition` in terms of `sibsonApproxOfGap`
for all $\mu_0' \le \mu_1'$. -/
theorem sibsonApproxPartition_eq_sibsonApproxOfGap {α p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 0 < α) (hσ : 0 < σ) (hμ : μ₀' ≤ μ₁') :
    sibsonApproxPartition α p μ₀' μ₁' σ = sibsonApproxOfGap α p (normGap μ₀' μ₁' σ) := by
  rcases eq_or_lt_of_le hμ with rfl | hlt
  · rw [show normGap μ₀' μ₀' σ = 0 by simp [normGap_def], sibsonApproxOfGap_zero,
      sibsonApproxPartition,
      show sibsonApproxIntegrand α p μ₀' μ₀' σ =
        fun z ↦ max (p ^ α⁻¹) ((1 - p) ^ α⁻¹) *
          ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z from
        funext fun z ↦
          (max_mul_of_nonneg _ _ (ProbabilityTheory.gaussianPDFReal_nonneg _ _ z)).symm,
      integral_const_mul,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one μ₀' (gaussianVar_ne_zero hσ.ne'), mul_one]
  · rw [sibsonApproxPartition_eq_tail hp0 hp1 hσ hlt,
      sibsonApproxOfGap_of_pos α p (normGap_pos hlt hσ),
      show 1 - ProbabilityTheory.gaussianQ ((sibsonApproxThreshold p α μ₀' μ₁' σ - μ₀') / σ) =
        ProbabilityTheory.gaussianQ ((μ₀' - sibsonApproxThreshold p α μ₀' μ₁' σ) / σ) by
          rw [show (μ₀' - sibsonApproxThreshold p α μ₀' μ₁' σ) / σ =
            -((sibsonApproxThreshold p α μ₀' μ₁' σ - μ₀') / σ) by ring,
            ProbabilityTheory.gaussianQ_neg]]
    have hμne : μ₁' - μ₀' ≠ 0 := (sub_pos.2 hlt).ne'
    have hμne' : μ₀' - μ₁' ≠ 0 := sub_ne_zero.2 hlt.ne
    have ha0 :
        (μ₀' - sibsonApproxThreshold p α μ₀' μ₁' σ) / σ =
          1 / (normGap μ₀' μ₁' σ * α) * Real.log ((1 - p) / p) - normGap μ₀' μ₁' σ / 2 := by
      rw [sibsonApproxThreshold_def, normGap_def]; field_simp [hσ.ne', hα.ne', hμne, hμne']; ring
    have ha1 :
        (sibsonApproxThreshold p α μ₀' μ₁' σ - μ₁') / σ =
          -1 / (normGap μ₀' μ₁' σ * α) * Real.log ((1 - p) / p) - normGap μ₀' μ₁' σ / 2 := by
      rw [sibsonApproxThreshold_def, normGap_def]; field_simp [hσ.ne', hα.ne', hμne, hμne']; ring
    rw [ha0, ha1]

/-- Closed-form logarithmic evaluation of `sibsonApprox` in terms of `sibsonApproxOfGap` for
all $\mu_0' \le \mu_1'$. -/
theorem sibsonApprox_eq_log_sibsonApproxOfGap {α p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 0 < α) (hσ : 0 < σ) (hμ : μ₀' ≤ μ₁') :
    sibsonApprox α p μ₀' μ₁' σ =
      α / (α - 1) * Real.log (sibsonApproxOfGap α p (normGap μ₀' μ₁' σ)) := by
  rw [sibsonApprox_def, sibsonApproxPartition_eq_sibsonApproxOfGap hp0 hp1 hα hσ hμ]

/-- Real-valued integrand for `InformationTheory.sibsonDensityPartition` on `gaussianBinaryPDF`.
-/
noncomputable def binaryGaussianSibsonIntegrand (α p μ₀' μ₁' σ z : ℝ) : ℝ :=
  (p * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z ^ α +
    (1 - p) * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z ^ α) ^ α⁻¹

/-- Pointwise evaluation of `InformationTheory.sibsonDensityIntegrand` on `gaussianBinaryPDF`. -/
theorem sibsonDensityIntegrand_gaussianBinaryPDF {α p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 0 < α) (z : ℝ) :
    InformationTheory.sibsonDensityIntegrand α (binaryClassMeasure p hp0.le hp1.le)
        (gaussianBinaryPDF μ₀' μ₁' σ) z =
      ENNReal.ofReal (binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ z) := by
  have h1p : 0 ≤ 1 - p := (sub_pos.2 hp1).le
  have hg0 : 0 ≤ ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z :=
    ProbabilityTheory.gaussianPDFReal_nonneg _ _ z
  have hg1 : 0 ≤ ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z :=
    ProbabilityTheory.gaussianPDFReal_nonneg _ _ z
  rw [InformationTheory.sibsonDensityIntegrand_def, Fin.sum_univ_two, binaryClassMeasure_zero,
    binaryClassMeasure_one, gaussianBinaryPDF_apply, gaussianBinaryPDF_apply, ite_eq_left rfl,
    ite_eq_right one_ne_zero, ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDF_def]
  dsimp only
  rw [ENNReal.ofReal_rpow_of_nonneg hg0 hα.le, ENNReal.ofReal_rpow_of_nonneg hg1 hα.le,
    ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_mul h1p,
    ← ENNReal.ofReal_add (mul_nonneg hp0.le (Real.rpow_nonneg hg0 α))
      (mul_nonneg h1p (Real.rpow_nonneg hg1 α)),
    ENNReal.ofReal_rpow_of_nonneg
      (add_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg hg0 α))
        (mul_nonneg h1p (Real.rpow_nonneg hg1 α))) (inv_nonneg.2 hα.le)]
  rfl

private lemma max_le_rpow_add_le_two_rpow_mul_max {α a b : ℝ} (hα : 1 < α) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    max a b ≤ (a ^ α + b ^ α) ^ α⁻¹ ∧ (a ^ α + b ^ α) ^ α⁻¹ ≤ 2 ^ α⁻¹ * max a b := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hinv_pos : 0 < α⁻¹ := inv_pos.2 hα0
  have hsum_nn : 0 ≤ a ^ α + b ^ α := add_nonneg (Real.rpow_nonneg ha α) (Real.rpow_nonneg hb α)
  refine ⟨max_le ?_ ?_, ?_⟩
  · calc a = (a ^ α) ^ α⁻¹ := (Real.rpow_rpow_inv ha hα0.ne').symm
      _ ≤ (a ^ α + b ^ α) ^ α⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg ha α)
          (le_add_of_nonneg_right (Real.rpow_nonneg hb α)) hinv_pos.le
  · calc b = (b ^ α) ^ α⁻¹ := (Real.rpow_rpow_inv hb hα0.ne').symm
      _ ≤ (a ^ α + b ^ α) ^ α⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg hb α)
          (le_add_of_nonneg_left (Real.rpow_nonneg ha α)) hinv_pos.le
  · have ha_le : a ^ α ≤ (max a b) ^ α := Real.rpow_le_rpow ha (le_max_left a b) hα0.le
    have hb_le : b ^ α ≤ (max a b) ^ α := Real.rpow_le_rpow hb (le_max_right a b) hα0.le
    calc (a ^ α + b ^ α) ^ α⁻¹
        ≤ (2 * (max a b) ^ α) ^ α⁻¹ := Real.rpow_le_rpow hsum_nn (by linarith) hinv_pos.le
      _ = 2 ^ α⁻¹ * ((max a b) ^ α) ^ α⁻¹ :=
          Real.mul_rpow zero_le_two (Real.rpow_nonneg (le_max_of_le_left ha) α)
      _ = 2 ^ α⁻¹ * max a b := by rw [Real.rpow_rpow_inv (le_max_of_le_left ha) hα0.ne']

/-- Pointwise two-sided sandwich between `sibsonApproxIntegrand` and
`binaryGaussianSibsonIntegrand` for $\alpha > 1$. -/
theorem sibsonApproxIntegrand_sandwich {α p μ₀' μ₁' σ z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 < α) :
    sibsonApproxIntegrand α p μ₀' μ₁' σ z ≤ binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ z ∧
      binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ z ≤
        2 ^ α⁻¹ * sibsonApproxIntegrand α p μ₀' μ₁' σ z := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hid :
      (p ^ α⁻¹ * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z) ^ α +
        ((1 - p) ^ α⁻¹ * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z) ^ α =
      p * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z ^ α +
        (1 - p) * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z ^ α := by
    rw [Real.mul_rpow (Real.rpow_nonneg hp0.le _) (ProbabilityTheory.gaussianPDFReal_nonneg _ _ z),
      Real.mul_rpow (Real.rpow_nonneg h1p.le _) (ProbabilityTheory.gaussianPDFReal_nonneg _ _ z),
      Real.rpow_inv_rpow hp0.le hα0.ne', Real.rpow_inv_rpow h1p.le hα0.ne']
  have hsand := max_le_rpow_add_le_two_rpow_mul_max
    (a := p ^ α⁻¹ * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z)
    (b := (1 - p) ^ α⁻¹ * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z) hα
    (mul_nonneg (Real.rpow_nonneg hp0.le _) (ProbabilityTheory.gaussianPDFReal_nonneg _ _ z))
    (mul_nonneg (Real.rpow_nonneg h1p.le _) (ProbabilityTheory.gaussianPDFReal_nonneg _ _ z))
  rwa [hid] at hsand

private lemma binaryGaussianSibsonIntegrand_nonneg {α p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (z : ℝ) : 0 ≤ binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ z :=
  Real.rpow_nonneg (add_nonneg
    (mul_nonneg hp0.le (Real.rpow_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ z) α))
    (mul_nonneg (sub_pos.2 hp1).le
      (Real.rpow_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ z) α))) _

/-- Integrability of `binaryGaussianSibsonIntegrand` for $\alpha > 1$ and $0 < p < 1$. -/
theorem integrable_binaryGaussianSibsonIntegrand (α p μ₀' μ₁' σ : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 < α) :
    Integrable (binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ) := by
  have hmeas : Measurable (binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ) :=
    ((measurable_const.mul ((ProbabilityTheory.measurable_gaussianPDFReal _ _).pow_const α)).add
      (measurable_const.mul
        ((ProbabilityTheory.measurable_gaussianPDFReal _ _).pow_const α))).pow_const α⁻¹
  refine ((integrable_sibsonApproxIntegrand α p μ₀' μ₁' σ).const_mul (2 ^ α⁻¹)).mono'
    hmeas.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (binaryGaussianSibsonIntegrand_nonneg hp0 hp1 z)]
  exact (sibsonApproxIntegrand_sandwich hp0 hp1 hα).2

/-- Exact real-valued representation of `InformationTheory.sibsonDensityPartition` on
`gaussianBinaryPDF`. -/
theorem sibsonDensityPartition_gaussianBinaryPDF_toReal {α p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hα : 1 < α) :
    (InformationTheory.sibsonDensityPartition α (binaryClassMeasure p hp0.le hp1.le)
        (gaussianBinaryPDF μ₀' μ₁' σ) volume).toReal =
      ∫ z, binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ z := by
  rw [InformationTheory.sibsonDensityPartition_def]
  simp_rw [sibsonDensityIntegrand_gaussianBinaryPDF hp0 hp1 (zero_lt_one.trans hα)]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ hp0 hp1 hα)
      (Eventually.of_forall (binaryGaussianSibsonIntegrand_nonneg hp0 hp1)),
    ENNReal.toReal_ofReal (integral_nonneg (binaryGaussianSibsonIntegrand_nonneg hp0 hp1))]

/-- Lower bound $1 \le \int_{\mathbb{R}} \mathrm{binaryGaussianSibsonIntegrand}$ via Jensen's
inequality on $t \mapsto t^\alpha$ ($\alpha > 1$) and $0 < \sigma$. -/
theorem one_le_integral_binaryGaussianSibsonIntegrand {α p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hα : 1 < α) (hσ : 0 < σ) :
    1 ≤ ∫ z, binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ z := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hpt :
      ∀ z : ℝ,
        p * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z +
            (1 - p) * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z ≤
          binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ z := fun z ↦ by
    have hjen := Real.arith_mean_le_rpow_mean (Finset.univ : Finset (Fin 2))
      (fun c : Fin 2 ↦ if c = 0 then p else 1 - p)
      (fun c : Fin 2 ↦
        ProbabilityTheory.gaussianPDFReal (if c = 0 then μ₀' else μ₁') (gaussianVar σ) z)
      (fun c _ ↦ by fin_cases c <;> simp [hp0.le, h1p.le]) (by simp [Fin.sum_univ_two])
      (fun c _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ z) hα.le
    simpa [Fin.sum_univ_two, binaryGaussianSibsonIntegrand, one_div] using hjen
  have hint0 := (ProbabilityTheory.integrable_gaussianPDFReal μ₀' (gaussianVar σ)).const_mul p
  have hint1 :=
    (ProbabilityTheory.integrable_gaussianPDFReal μ₁' (gaussianVar σ)).const_mul (1 - p)
  have hmix_one :
      (∫ z : ℝ,
        p * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z +
          (1 - p) * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z) = 1 := by
    rw [integral_add hint0 hint1, integral_const_mul, integral_const_mul,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one μ₀' (gaussianVar_ne_zero hσ.ne'),
      ProbabilityTheory.integral_gaussianPDFReal_eq_one μ₁' (gaussianVar_ne_zero hσ.ne')]
    ring
  rw [← hmix_one]
  exact integral_mono (hint0.add hint1)
    (integrable_binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ hp0 hp1 hα) hpt

/-- **Theorem (`thm:SibMI affine`, exact $I_\alpha$ evaluation)**: for $0 < p < 1$, $\sigma > 0$,
and $\alpha > 1$, $I_\alpha(C; Z) = \frac{\alpha}{\alpha - 1}\log \int_{\mathbb{R}}
\mathrm{binaryGaussianSibsonIntegrand}$. -/
theorem sibsonMutualInfo_ofReal_gaussianBinaryKernel {α p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hα : 1 < α) (hσ : 0 < σ) :
    InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) (binaryClassMeasure p hp0.le hp1.le)
        (gaussianBinaryKernel μ₀' μ₁' σ) =
      ENNReal.ofReal
        (α / (α - 1) * Real.log (∫ z, binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ z)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [InformationTheory.sibsonMutualInfo_ofReal_eq_of_withDensity
      (binaryClassMeasure p hp0.le hp1.le) volume (gaussianBinaryKernel μ₀' μ₁' σ)
      (gaussianBinaryPDF μ₀' μ₁' σ) (fun c ↦ measurable_gaussianBinaryPDF μ₀' μ₁' σ c)
      (fun c ↦ gaussianBinaryKernel_eq_withDensity hσ.ne' c) hα0 hα.ne',
    sibsonDensityPartition_gaussianBinaryPDF_toReal hp0 hp1 hα]

/-- Real-valued exact order-$\alpha$ Sibson mutual information for $0 < p < 1$, $\sigma > 0$, and
$\alpha > 1$. -/
theorem toReal_sibsonMutualInfo_ofReal_gaussianBinaryKernel {α p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hα : 1 < α) (hσ : 0 < σ) :
    (InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) (binaryClassMeasure p hp0.le hp1.le)
        (gaussianBinaryKernel μ₀' μ₁' σ)).toReal =
      α / (α - 1) * Real.log (∫ z, binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ z) := by
  rw [sibsonMutualInfo_ofReal_gaussianBinaryKernel hp0 hp1 hα hσ,
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (zero_lt_one.trans hα).le (sub_pos.2 hα).le)
      (Real.log_nonneg (one_le_integral_binaryGaussianSibsonIntegrand hp0 hp1 hα hσ)))]

/-- Quantitative two-sided Sibson approximation bound: for $0 < p < 1$, $\sigma > 0$, and
$\alpha > 1$,
$\mathrm{sibsonApprox}\;\alpha\;p\;\mu_0'\;\mu_1'\;\sigma \le
  (I_\alpha(C; Z)).\mathrm{toReal} \le
  \mathrm{sibsonApprox}\;\alpha\;p\;\mu_0'\;\mu_1'\;\sigma + \frac{\log 2}{\alpha - 1}$. -/
theorem sibsonApprox_two_sided_bound {α p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 < α) (hσ : 0 < σ) :
    sibsonApprox α p μ₀' μ₁' σ ≤
        (InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) (binaryClassMeasure p hp0.le hp1.le)
          (gaussianBinaryKernel μ₀' μ₁' σ)).toReal ∧
      (InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) (binaryClassMeasure p hp0.le hp1.le)
          (gaussianBinaryKernel μ₀' μ₁' σ)).toReal ≤
        sibsonApprox α p μ₀' μ₁' σ + Real.log 2 / (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hc_pos : 0 < α / (α - 1) := div_pos hα0 (sub_pos.2 hα)
  have hint_approx := integrable_sibsonApproxIntegrand α p μ₀' μ₁' σ
  have hint_exact := integrable_binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ hp0 hp1 hα
  have hlow_int : sibsonApproxPartition α p μ₀' μ₁' σ ≤
      ∫ z, binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ z :=
    integral_mono hint_approx hint_exact fun z ↦ (sibsonApproxIntegrand_sandwich hp0 hp1 hα).1
  have hhigh_int : (∫ z, binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ z) ≤
      2 ^ α⁻¹ * sibsonApproxPartition α p μ₀' μ₁' σ := by
    rw [sibsonApproxPartition, ← integral_const_mul]
    exact integral_mono hint_exact (hint_approx.const_mul _) fun z ↦
      (sibsonApproxIntegrand_sandwich hp0 hp1 hα).2
  have happrox_pos : 0 < sibsonApproxPartition α p μ₀' μ₁' σ := by
    have hint0 :
        0 < ∫ z, p ^ α⁻¹ * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z := by
      rw [integral_const_mul,
        ProbabilityTheory.integral_gaussianPDFReal_eq_one μ₀' (gaussianVar_ne_zero hσ.ne'),
        mul_one]
      exact Real.rpow_pos_of_pos hp0 _
    exact hint0.trans_le (integral_mono
      ((ProbabilityTheory.integrable_gaussianPDFReal μ₀' (gaussianVar σ)).const_mul _)
      hint_approx fun _ ↦ le_max_left _ _)
  rw [toReal_sibsonMutualInfo_ofReal_gaussianBinaryKernel hp0 hp1 hα hσ, sibsonApprox_def]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_log happrox_pos hlow_int) hc_pos.le, ?_⟩
  have hlog_le : Real.log (∫ z, binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ z) ≤
      Real.log (sibsonApproxPartition α p μ₀' μ₁' σ) + α⁻¹ * Real.log 2 :=
    (Real.log_le_log (happrox_pos.trans_le hlow_int) hhigh_int).trans_eq (by
      rw [Real.log_mul (Real.rpow_pos_of_pos zero_lt_two _).ne' happrox_pos.ne',
        Real.log_rpow zero_lt_two, add_comm])
  have hcancel : α / (α - 1) * (α⁻¹ * Real.log 2) = Real.log 2 / (α - 1) := by
    field_simp [hα0.ne']
  calc α / (α - 1) * Real.log (∫ z, binaryGaussianSibsonIntegrand α p μ₀' μ₁' σ z)
      ≤ α / (α - 1) * (Real.log (sibsonApproxPartition α p μ₀' μ₁' σ) + α⁻¹ * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_le hc_pos.le
    _ = α / (α - 1) * Real.log (sibsonApproxPartition α p μ₀' μ₁' σ) + Real.log 2 / (α - 1) := by
        linarith

end SibsonApproxAndTwoSidedBound

/-! ### Derivative, Right Continuity, and Strict Monotonicity of `sibsonApproxOfGap` -/

section SibsonApproxCalculus

/-- Closed-form derivative of `sibsonApproxOfGap α p` on $(0, \infty)$:
$\frac{1}{\sqrt{2\pi}} (p(1 - p))^{1/(2\alpha)}
\exp\!\left(-\frac{d^2}{8} - \frac{(\log((1 - p)/p))^2}{2 d^2 \alpha^2}\right)$. -/
noncomputable def sibsonApproxGapDeriv (α p d : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi) * (p * (1 - p)) ^ (1 / (2 * α)) *
    Real.exp (-d ^ 2 / 8 - (Real.log ((1 - p) / p)) ^ 2 / (2 * d ^ 2 * α ^ 2))

/-- Definitional unfolding of `sibsonApproxGapDeriv`. -/
theorem sibsonApproxGapDeriv_def (α p d : ℝ) :
    sibsonApproxGapDeriv α p d =
      1 / Real.sqrt (2 * Real.pi) * (p * (1 - p)) ^ (1 / (2 * α)) *
        Real.exp (-d ^ 2 / 8 - (Real.log ((1 - p) / p)) ^ 2 / (2 * d ^ 2 * α ^ 2)) :=
  (rfl)

/-- Strict positivity of `sibsonApproxGapDeriv α p d` for $0 < p < 1$. -/
theorem sibsonApproxGapDeriv_pos {α p d : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < sibsonApproxGapDeriv α p d := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  rw [sibsonApproxGapDeriv_def]
  positivity

private lemma hasDerivAt_sibsonApproxOfGap_aux {α p d : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 0 < α) (hd : 0 < d) :
    HasDerivAt
      (fun x : ℝ ↦
        p ^ α⁻¹ *
            ProbabilityTheory.gaussianQ (1 / (x * α) * Real.log ((1 - p) / p) - x / 2) +
          (1 - p) ^ α⁻¹ *
            ProbabilityTheory.gaussianQ (-1 / (x * α) * Real.log ((1 - p) / p) - x / 2))
      (sibsonApproxGapDeriv α p d) d := by
  set L : ℝ := Real.log ((1 - p) / p)
  set c : ℝ := L / α
  have hp_sub : 0 < 1 - p := sub_pos.2 hp1
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(d ^ 2)⁻¹) d := hasDerivAt_inv hd.ne'
  have hu : HasDerivAt (fun x : ℝ ↦ 1 / (x * α) * L - x / 2) (-c * (d ^ 2)⁻¹ - 1 / 2) d := by
    refine (((hinv.const_mul c).fun_sub ((hasDerivAt_id d).div_const 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp only [c, id_eq]; ring)).congr_deriv (by ring)
  have hv : HasDerivAt (fun x : ℝ ↦ -1 / (x * α) * L - x / 2) (c * (d ^ 2)⁻¹ - 1 / 2) d := by
    refine (((hinv.const_mul (-c)).fun_sub ((hasDerivAt_id d).div_const 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp only [c, id_eq]; ring)).congr_deriv (by ring)
  have hq1 := (ProbabilityTheory.hasDerivAt_gaussianQ (1 / (d * α) * L - d / 2)).comp d hu
  have hq2 := (ProbabilityTheory.hasDerivAt_gaussianQ (-1 / (d * α) * L - d / 2)).comp d hv
  refine ((hq1.const_mul (p ^ α⁻¹)).fun_add (hq2.const_mul ((1 - p) ^ α⁻¹))).congr_deriv ?_
  have hpdf : ∀ u : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 u =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := fun u ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_def]; simp
  rw [hpdf, hpdf, sibsonApproxGapDeriv_def]
  set A : ℝ := Real.exp (-d ^ 2 / 8 - L ^ 2 / (2 * d ^ 2 * α ^ 2))
  set B : ℝ := Real.exp (L / (2 * α))
  have hB_eq : B = ((1 - p) / p) ^ (1 / (2 * α)) := by
    dsimp only [B, L]; rw [Real.rpow_def_of_pos (div_pos hp_sub hp0)]; congr 1; ring
  have hB_inv : Real.exp (-L / (2 * α)) = B⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hexp1 : Real.exp (-(1 / (d * α) * L - d / 2) ^ 2 / 2) = A * B := by
    rw [← Real.exp_add]; congr 1; field_simp [hd.ne', hα.ne']; ring
  have hexp2 : Real.exp (-(-1 / (d * α) * L - d / 2) ^ 2 / 2) = A * B⁻¹ := by
    rw [← hB_inv, ← Real.exp_add]; congr 1; field_simp [hd.ne', hα.ne']; ring
  have hrpow1 : p ^ α⁻¹ * B = (p * (1 - p)) ^ (1 / (2 * α)) := by
    rw [hB_eq, Real.div_rpow hp_sub.le hp0.le, Real.mul_rpow hp0.le hp_sub.le,
      show p ^ α⁻¹ = p ^ (1 / (2 * α)) * p ^ (1 / (2 * α)) by
        rw [← Real.rpow_add hp0]; congr 1; ring]
    field_simp [(Real.rpow_pos_of_pos hp0 _).ne']
  have hrpow2 : (1 - p) ^ α⁻¹ * B⁻¹ = (p * (1 - p)) ^ (1 / (2 * α)) := by
    rw [hB_eq, Real.div_rpow hp_sub.le hp0.le, inv_div, Real.mul_rpow hp0.le hp_sub.le,
      show (1 - p) ^ α⁻¹ = (1 - p) ^ (1 / (2 * α)) * (1 - p) ^ (1 / (2 * α)) by
        rw [← Real.rpow_add hp_sub]; congr 1; ring]
    field_simp [(Real.rpow_pos_of_pos hp_sub _).ne']
  rw [hexp1, hexp2]
  have h1 : p ^ α⁻¹ * (-((Real.sqrt (2 * Real.pi))⁻¹ * (A * B)) * (-c * (d ^ 2)⁻¹ - 1 / 2)) =
      -(1 / Real.sqrt (2 * Real.pi)) * (p ^ α⁻¹ * B) * A * (-c * (d ^ 2)⁻¹ - 1 / 2) := by
    rw [one_div]; ring
  have h2 :
      (1 - p) ^ α⁻¹ * (-((Real.sqrt (2 * Real.pi))⁻¹ * (A * B⁻¹)) * (c * (d ^ 2)⁻¹ - 1 / 2)) =
      -(1 / Real.sqrt (2 * Real.pi)) * ((1 - p) ^ α⁻¹ * B⁻¹) * A * (c * (d ^ 2)⁻¹ - 1 / 2) := by
    rw [one_div]; ring
  rw [h1, h2, hrpow1, hrpow2]; ring

/-- Exact positive derivative of `sibsonApproxOfGap α p` at every $d > 0$ when $0 < p < 1$ and
$\alpha > 0$. -/
theorem hasDerivAt_sibsonApproxOfGap {α p d : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α)
    (hd : 0 < d) :
    HasDerivAt (sibsonApproxOfGap α p) (sibsonApproxGapDeriv α p d) d := by
  have hev : (fun x ↦ p ^ α⁻¹ *
        ProbabilityTheory.gaussianQ (1 / (x * α) * Real.log ((1 - p) / p) - x / 2) +
      (1 - p) ^ α⁻¹ *
        ProbabilityTheory.gaussianQ (-1 / (x * α) * Real.log ((1 - p) / p) - x / 2)) =ᶠ[𝓝 d]
      sibsonApproxOfGap α p := by
    filter_upwards [eventually_gt_nhds hd] with x hx
    exact (sibsonApproxOfGap_of_pos α p hx).symm
  exact (hasDerivAt_sibsonApproxOfGap_aux hp0 hp1 hα hd).congr_of_eventuallyEq hev.symm

private lemma tendsto_coeff_div_sub_half_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d : ℝ ↦ (1 / d) * c - d / 2) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun d : ℝ ↦ 1 / d) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  refine tendsto_atTop_mono' _ ?_ ((hinv.atTop_mul_const hc).atTop_add (tendsto_const_nhds
    (x := -(1 / 2 : ℝ))))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with d hd; linarith [hd.2]

private lemma tendsto_coeff_div_sub_half_atBot {c : ℝ} (hc : c < 0) :
    Tendsto (fun d : ℝ ↦ (1 / d) * c - d / 2) (𝓝[>] 0) atBot := by
  have hinv : Tendsto (fun d : ℝ ↦ 1 / d) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  refine tendsto_atBot_mono' _ ?_ (hinv.atTop_mul_const_of_neg hc)
  filter_upwards [self_mem_nhdsWithin] with d hd; linarith [hd.out]

/-- Right continuity of `sibsonApproxOfGap α p` at $d = 0$ when $0 < p < 1$ and $\alpha > 0$. -/
theorem continuousWithinAt_sibsonApproxOfGap_zero {α p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 0 < α) :
    ContinuousWithinAt (sibsonApproxOfGap α p) (Set.Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  change Tendsto (sibsonApproxOfGap α p) (𝓝[>] 0) (𝓝 (sibsonApproxOfGap α p 0))
  rw [sibsonApproxOfGap_zero]
  set L : ℝ := Real.log ((1 - p) / p)
  let g : ℝ → ℝ := fun d ↦
    p ^ α⁻¹ * ProbabilityTheory.gaussianQ ((1 / d) * (L / α) - d / 2) +
      (1 - p) ^ α⁻¹ * ProbabilityTheory.gaussianQ ((1 / d) * (-L / α) - d / 2)
  have hev : sibsonApproxOfGap α p =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    rw [sibsonApproxOfGap_of_pos α p hd]; simp only [g, L]; congr 1 <;> congr 1 <;> ring
  refine Tendsto.congr' hev.symm ?_
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  rcases lt_trichotomy p (1 / 2) with hp_lt | rfl | hp_gt
  · have hL : 0 < L := Real.log_pos ((one_lt_div hp0).2 (by linarith))
    have ht0 := (tendsto_const_nhds (x := p ^ α⁻¹)).mul
      (ProbabilityTheory.tendsto_gaussianQ_atTop.comp
        (tendsto_coeff_div_sub_half_atTop (div_pos hL hα)))
    have ht1 := (tendsto_const_nhds (x := (1 - p) ^ α⁻¹)).mul
      (ProbabilityTheory.tendsto_gaussianQ_atBot.comp
        (tendsto_coeff_div_sub_half_atBot (div_neg_of_neg_of_pos (neg_lt_zero.2 hL) hα)))
    have hmax : max (p ^ α⁻¹) ((1 - p) ^ α⁻¹) = (1 - p) ^ α⁻¹ :=
      max_eq_right (Real.rpow_le_rpow hp0.le (by linarith) (inv_nonneg.2 hα.le))
    simpa only [Function.comp_apply, mul_zero, mul_one, zero_add, hmax] using ht0.add ht1
  · have hhalf : Tendsto (fun d : ℝ ↦ -d / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa [neg_div] using
        ((continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto.div_const 2).neg
    have hQ : Tendsto (fun d ↦ ProbabilityTheory.gaussianQ (-d / 2)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      simpa [Function.comp_def, ProbabilityTheory.gaussianQ_zero] using
        (ProbabilityTheory.continuous_gaussianQ.tendsto 0).comp hhalf
    have hsimp : g = fun d ↦
        (1 / 2 : ℝ) ^ α⁻¹ * ProbabilityTheory.gaussianQ (-d / 2) +
          (1 - 1 / 2 : ℝ) ^ α⁻¹ * ProbabilityTheory.gaussianQ (-d / 2) := by
      ext d; simp only [g, L, show (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 by norm_num, Real.log_one,
        zero_div, neg_zero, mul_zero, zero_sub, neg_div]
    have hlim : (1 / 2 : ℝ) ^ α⁻¹ * (1 / 2) + (1 - 1 / 2 : ℝ) ^ α⁻¹ * (1 / 2) =
        max ((1 / 2 : ℝ) ^ α⁻¹) ((1 - 1 / 2 : ℝ) ^ α⁻¹) := by norm_num; ring
    rw [hsimp, ← hlim]
    exact ((tendsto_const_nhds (x := (1 / 2 : ℝ) ^ α⁻¹)).mul hQ).add
      ((tendsto_const_nhds (x := (1 - 1 / 2 : ℝ) ^ α⁻¹)).mul hQ)
  · have hL : L < 0 := Real.log_neg (div_pos h1p hp0) ((div_lt_one hp0).2 (by linarith))
    have ht0 := (tendsto_const_nhds (x := p ^ α⁻¹)).mul
      (ProbabilityTheory.tendsto_gaussianQ_atBot.comp
        (tendsto_coeff_div_sub_half_atBot (div_neg_of_neg_of_pos hL hα)))
    have ht1 := (tendsto_const_nhds (x := (1 - p) ^ α⁻¹)).mul
      (ProbabilityTheory.tendsto_gaussianQ_atTop.comp
        (tendsto_coeff_div_sub_half_atTop (div_pos (neg_pos.2 hL) hα)))
    have hmax : max (p ^ α⁻¹) ((1 - p) ^ α⁻¹) = p ^ α⁻¹ :=
      max_eq_left (Real.rpow_le_rpow h1p.le (by linarith) (inv_nonneg.2 hα.le))
    simpa only [Function.comp_apply, mul_one, mul_zero, add_zero, hmax] using ht0.add ht1

/-- Continuity of `sibsonApproxOfGap α p` on $[0, \infty)$ when $0 < p < 1$ and $\alpha > 0$. -/
theorem continuousOn_sibsonApproxOfGap_Ici {α p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α) :
    ContinuousOn (sibsonApproxOfGap α p) (Set.Ici 0) := fun d hd ↦ by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · exact continuousWithinAt_sibsonApproxOfGap_zero hp0 hp1 hα
  · exact (hasDerivAt_sibsonApproxOfGap hp0 hp1 hα hd_pos).continuousAt.continuousWithinAt

/-- **Strict monotonicity of `sibsonApproxOfGap α p`** on $[0, \infty)$ for $0 < p < 1$ and
$\alpha > 0$. -/
theorem strictMonoOn_sibsonApproxOfGap {α p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hα : 0 < α) :
    StrictMonoOn (sibsonApproxOfGap α p) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuousOn_sibsonApproxOfGap_Ici hp0 hp1 hα) fun d hd ↦ ?_
  rw [interior_Ici, mem_Ioi] at hd
  rw [(hasDerivAt_sibsonApproxOfGap hp0 hp1 hα hd).deriv]
  exact sibsonApproxGapDeriv_pos hp0 hp1

/-- Pairwise order equivalence between `sibsonApprox` and reverse ordering of `affineObj` on
`feasibleShifts` for $\alpha > 1$. -/
theorem sibsonApprox_shifted_le_iff {α μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hα : 1 < α)
    (hσ : 0 < σ) {β β' : ℝ × ℝ} (hβ : β ∈ feasibleShifts μ₀ μ₁ p D)
    (hβ' : β' ∈ feasibleShifts μ₀ μ₁ p D) :
    sibsonApprox α p (μ₀ + β.1) (μ₁ - β.2) σ ≤ sibsonApprox α p (μ₀ + β'.1) (μ₁ - β'.2) σ ↔
      affineObj μ₀ μ₁ σ β'.1 β'.2 ≤ affineObj μ₀ μ₁ σ β.1 β.2 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hμ := ((mem_feasibleShifts _ _ _ _ _ _).1 hβ).2.2.2
  have hμ' := ((mem_feasibleShifts _ _ _ _ _ _).1 hβ').2.2.2
  rw [sibsonApprox_eq_log_sibsonApproxOfGap hp0 hp1 hα0 hσ hμ,
    sibsonApprox_eq_log_sibsonApproxOfGap hp0 hp1 hα0 hσ hμ',
    mul_le_mul_iff_right₀ (div_pos hα0 (sub_pos.2 hα)),
    Real.log_le_log_iff (sibsonApproxOfGap_pos hp0 hp1) (sibsonApproxOfGap_pos hp0 hp1),
    strictMonoOn_normGap_le_iff_affineObj_ge (strictMonoOn_sibsonApproxOfGap hp0 hp1 hα0)
      hσ hβ hβ']

/-- **Theorem (`eq: SibMI opt equals argmax d`)**: minimizing `sibsonApprox` over
`feasibleShifts μ₀ μ₁ p D` reduces strictly to maximizing `affineObj`. -/
theorem isMinOn_sibsonApprox_iff_isMaxOn_affineObj {α μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 < α) (hσ : 0 < σ) {βStar : ℝ × ℝ} (hβ : βStar ∈ feasibleShifts μ₀ μ₁ p D) :
    IsMinOn (fun β : ℝ × ℝ ↦ sibsonApprox α p (μ₀ + β.1) (μ₁ - β.2) σ)
        (feasibleShifts μ₀ μ₁ p D) βStar ↔
      IsMaxOn (fun β : ℝ × ℝ ↦ affineObj μ₀ μ₁ σ β.1 β.2)
        (feasibleShifts μ₀ μ₁ p D) βStar :=
  ⟨fun h _ hβ' ↦ (sibsonApprox_shifted_le_iff hp0 hp1 hα hσ hβ hβ').1 (h hβ'),
   fun h _ hβ' ↦ (sibsonApprox_shifted_le_iff hp0 hp1 hα hσ hβ hβ').2 (h hβ')⟩

end SibsonApproxCalculus

/-! ### Exact Order-$\alpha$ Monotonicity via Contracting Gaussian Kernels -/

section ExactSibsonDataProcessing

/-- Contracting noisy Gaussian Markov kernel $z \mapsto \mathcal{N}(sz + b, v)$ on $\mathbb{R}$. -/
noncomputable def contractingGaussianKernel (s b : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.Kernel ℝ ℝ where
  toFun z := ProbabilityTheory.gaussianReal (s * z + b) v
  measurable' :=
    ProbabilityTheory.measurable_gaussianReal.comp
      (((measurable_const.mul measurable_id).add measurable_const).prodMk measurable_const)

/-- Evaluation of `contractingGaussianKernel` at $z \in \mathbb{R}$. -/
@[simp]
theorem contractingGaussianKernel_apply (s b : ℝ) (v : ℝ≥0) (z : ℝ) :
    contractingGaussianKernel s b v z = ProbabilityTheory.gaussianReal (s * z + b) v := (rfl)

/-- Explicit `IsMarkovKernel` instance for `contractingGaussianKernel`. -/
instance instIsMarkovKernelContractingGaussianKernel (s b : ℝ) (v : ℝ≥0) :
    ProbabilityTheory.IsMarkovKernel (contractingGaussianKernel s b v) :=
  ⟨fun z ↦ by rw [contractingGaussianKernel_apply]; infer_instance⟩

/-- Pushing $\mathcal{N}(m, v_1)$ through `contractingGaussianKernel s b v₂` yields
$\mathcal{N}(sm + b, s^2 v_1 + v_2)$. -/
theorem bind_contractingGaussianKernel (m s b : ℝ) (v₁ v₂ : ℝ≥0) :
    (ProbabilityTheory.gaussianReal m v₁).bind (contractingGaussianKernel s b v₂) =
      ProbabilityTheory.gaussianReal (s * m + b) (NNReal.mk (s ^ 2) (sq_nonneg s) * v₁ + v₂) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [Measure.charFun_bind _ (ProbabilityTheory.Kernel.aemeasurable _),
    ProbabilityTheory.charFun_gaussianReal]
  have hinner :
      (fun z : ℝ ↦ charFun (contractingGaussianKernel s b v₂ z) t) =
        fun z : ℝ ↦
          Complex.exp (Complex.I * (t : ℂ) * (b : ℂ) -
            (t : ℂ) ^ 2 * ((v₂ : ℝ) : ℂ) / 2) *
            Complex.exp ((Complex.I * (t : ℂ) * (s : ℂ)) * (z : ℂ)) := by
    ext z; rw [contractingGaussianKernel_apply, ProbabilityTheory.charFun_gaussianReal,
      ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hinner, integral_const_mul]
  have hchar :
      (∫ z : ℝ, Complex.exp ((Complex.I * (t : ℂ) * (s : ℂ)) * (z : ℂ))
          ∂ProbabilityTheory.gaussianReal m v₁) =
        charFun (ProbabilityTheory.gaussianReal m v₁) (s * t) := by
    rw [charFun_apply_real]; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    push_cast; ring
  rw [hchar, ProbabilityTheory.charFun_gaussianReal, ← Complex.exp_add]
  congr 1; simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]; push_cast; ring

/-- Composing `gaussianBinaryKernel μ₀'' μ₁'' σ` with `contractingGaussianKernel s b v_noise`
for $s = (\mu_1' - \mu_0') / (\mu_1'' - \mu_0'') \in [0, 1]$, $b = \mu_0' - s\mu_0''$, and
$v_{\mathrm{noise}} = (1 - s^2)\sigma^2$ recovers `gaussianBinaryKernel μ₀' μ₁' σ`. -/
theorem contractingGaussianKernel_comp_gaussianBinaryKernel {μ₀' μ₁' μ₀'' μ₁'' σ : ℝ}
    (hμ' : μ₀' ≤ μ₁') (hμ'' : μ₀'' < μ₁'') (hgap : μ₁' - μ₀' ≤ μ₁'' - μ₀'') :
    let s : ℝ := (μ₁' - μ₀') / (μ₁'' - μ₀'')
    let b : ℝ := μ₀' - s * μ₀''
    let v_noise : ℝ≥0 :=
      NNReal.mk ((1 - s ^ 2) * σ ^ 2) (by
        have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.2 hμ') (sub_pos.2 hμ'').le
        have hs1 : s ≤ 1 := (div_le_one (sub_pos.2 hμ'')).2 hgap
        have hsq : s ^ 2 ≤ 1 := by nlinarith
        exact mul_nonneg (sub_nonneg.2 hsq) (sq_nonneg σ))
    (contractingGaussianKernel s b v_noise) ∘ₖ (gaussianBinaryKernel μ₀'' μ₁'' σ) =
      gaussianBinaryKernel μ₀' μ₁' σ := by
  intro s b v_noise
  ext c E hE
  rw [ProbabilityTheory.Kernel.comp_apply, gaussianBinaryKernel_apply,
    bind_contractingGaussianKernel, gaussianBinaryKernel_apply]
  have hvar : NNReal.mk (s ^ 2) (sq_nonneg s) * gaussianVar σ + v_noise = gaussianVar σ := by
    ext; dsimp only [v_noise]; simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
    rw [coe_gaussianVar]; ring
  rw [hvar]
  fin_cases c
  · simp [b]
  · simp [b, s]; congr 2; field_simp [(sub_pos.2 hμ'').ne']; ring

/-- **Exact order-$\alpha$ data-processing monotonicity in mean separation**: for every extended
order $\alpha \in [0, \infty]$ and $0 \le \mu_1' - \mu_0' \le \mu_1'' - \mu_0''$,
$I_\alpha(\mu, \kappa_{\mu_0', \mu_1', \sigma}) \le
  I_\alpha(\mu, \kappa_{\mu_0'', \mu_1'', \sigma})$. -/
theorem sibsonMutualInfo_gaussianBinaryKernel_mono_of_gap_le (α : ℝ≥0∞) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {μ₀' μ₁' μ₀'' μ₁'' : ℝ} (σ : ℝ) (hμ' : μ₀' ≤ μ₁')
    (hgap : μ₁' - μ₀' ≤ μ₁'' - μ₀'') :
    InformationTheory.sibsonMutualInfo α (binaryClassMeasure p hp0 hp1)
        (gaussianBinaryKernel μ₀' μ₁' σ) ≤
      InformationTheory.sibsonMutualInfo α (binaryClassMeasure p hp0 hp1)
        (gaussianBinaryKernel μ₀'' μ₁'' σ) := by
  have hμ'' : μ₀'' ≤ μ₁'' := by linarith
  rcases eq_or_lt_of_le hμ'' with rfl | hlt''
  · have heq' : μ₀' = μ₁' := by linarith
    subst heq'
    have hconst :
        gaussianBinaryKernel μ₀' μ₀' σ =
          ProbabilityTheory.Kernel.const (Fin 2)
            (ProbabilityTheory.gaussianReal μ₀' (gaussianVar σ)) := by
      ext c s _; fin_cases c <;> simp [gaussianBinaryKernel_apply]
    rw [hconst, InformationTheory.sibsonMutualInfo_const]; exact bot_le
  · rw [← contractingGaussianKernel_comp_gaussianBinaryKernel (σ := σ) hμ' hlt'' hgap]
    exact InformationTheory.sibsonMutualInfo_comp_le α (binaryClassMeasure p hp0 hp1)
      (gaussianBinaryKernel μ₀'' μ₁'' σ) _

/-- Monotonicity of exact `InformationTheory.sibsonMutualInfo α` in `normGap` for $\sigma > 0$
and every $\alpha \in [0, \infty]$. -/
theorem sibsonMutualInfo_gaussianBinaryKernel_mono_of_normGap_le (α : ℝ≥0∞) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {μ₀' μ₁' μ₀'' μ₁'' σ : ℝ} (hσ : 0 < σ) (hμ' : μ₀' ≤ μ₁')
    (hnorm : normGap μ₀' μ₁' σ ≤ normGap μ₀'' μ₁'' σ) :
    InformationTheory.sibsonMutualInfo α (binaryClassMeasure p hp0 hp1)
        (gaussianBinaryKernel μ₀' μ₁' σ) ≤
      InformationTheory.sibsonMutualInfo α (binaryClassMeasure p hp0 hp1)
        (gaussianBinaryKernel μ₀'' μ₁'' σ) := by
  rw [normGap_def, normGap_def, div_le_div_iff_of_pos_right hσ] at hnorm
  exact sibsonMutualInfo_gaussianBinaryKernel_mono_of_gap_le α hp0 hp1 σ hμ' hnorm

/-- Vanishing characterization of exact `InformationTheory.sibsonMutualInfo α` on
`gaussianBinaryKernel`: for $\alpha \neq 0$ and $0 < p < 1$,
$I_\alpha(C; Z) = 0 \iff \mu_0' = \mu_1'$. -/
theorem sibsonMutualInfo_gaussianBinaryKernel_eq_zero_iff {α : ℝ≥0∞} (hα : α ≠ 0) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {μ₀' μ₁' : ℝ} (σ : ℝ) :
    InformationTheory.sibsonMutualInfo α (binaryClassMeasure p hp0.le hp1.le)
          (gaussianBinaryKernel μ₀' μ₁' σ) = 0 ↔ μ₀' = μ₁' := by
  constructor
  · intro h0
    let μ := binaryClassMeasure p hp0.le hp1.le
    let κ := gaussianBinaryKernel μ₀' μ₁' σ
    have hindep := (InformationTheory.sibsonMutualInfo_eq_zero_iff hα).1 h0
    have hsame : κ 0 = κ 1 := by
      ext s hs
      have hreal_eq : ∀ c : Fin 2, (μ {c}).toReal * (κ c s).toReal =
          (μ {c}).toReal * ((κ ∘ₘ μ) s).toReal := fun c ↦ by
        have h := congrArg (fun m : Measure (Fin 2 × ℝ) ↦ (m ({c} ×ˢ s)).toReal) hindep
        rwa [Measure.compProd_apply_prod (measurableSet_singleton c) hs,
          Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
          Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul] at h
      have hcancel : ∀ c : Fin 2, (κ c s).toReal = ((κ ∘ₘ μ) s).toReal := fun c ↦
        mul_left_cancel₀ (ENNReal.toReal_ne_zero.2
          ⟨binaryClassMeasure_singleton_ne_zero hp0 hp1 c, measure_ne_top _ _⟩) (hreal_eq c)
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
        ((hcancel 0).trans (hcancel 1).symm)
    rw [gaussianBinaryKernel_zero, gaussianBinaryKernel_one,
      ProbabilityTheory.gaussianReal_ext_iff] at hsame
    exact hsame.1
  · rintro rfl
    rw [show gaussianBinaryKernel μ₀' μ₀' σ = ProbabilityTheory.Kernel.const (Fin 2)
          (ProbabilityTheory.gaussianReal μ₀' (gaussianVar σ)) from by
        ext c s _; fin_cases c <;> simp [gaussianBinaryKernel_apply],
      InformationTheory.sibsonMutualInfo_const]

/-- **Exact Regime 1 global optimality of `(optShift₀ p D, optShift₁ p D)`** for
`InformationTheory.sibsonMutualInfo α` across every extended order $\alpha \in [0, \infty]$. -/
theorem sibsonMutualInfo_exact_regime1 (α : ℝ≥0∞) {μ₀ μ₁ σ p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hμ : μ₀ ≤ μ₁) (hσ : 0 < σ) (hD0 : 0 ≤ D) (hD1 : D ≤ p * (1 - p) * (μ₁ - μ₀) ^ 2) :
    (optShift₀ p D, optShift₁ p D) ∈ feasibleShifts μ₀ μ₁ p D ∧
      IsMinOn (fun β : ℝ × ℝ ↦ InformationTheory.sibsonMutualInfo α
          (binaryClassMeasure p hp0.le hp1.le) (gaussianBinaryKernel (μ₀ + β.1) (μ₁ - β.2) σ))
        (feasibleShifts μ₀ μ₁ p D) (optShift₀ p D, optShift₁ p D) := by
  have hreg := regime1_optimal (σ := σ) hp0 hp1 hμ hσ hD0 hD1
  exact ⟨hreg.1, fun β hβ ↦ sibsonMutualInfo_gaussianBinaryKernel_mono_of_normGap_le α
    hp0.le hp1.le hσ ((mem_feasibleShifts _ _ _ _ _ _).1 hreg.1).2.2.2 (hreg.2.2.1 hβ)⟩

/-- **Exact Regime 2 global optimality and line-segment characterization** for
`InformationTheory.sibsonMutualInfo α` across every positive extended order
$\alpha \in (0, \infty]$. -/
theorem sibsonMutualInfo_exact_regime2 {α : ℝ≥0∞} (hα : α ≠ 0) {μ₀ μ₁ σ p D : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hμ : μ₀ ≤ μ₁) (hσ : 0 < σ) (hD : p * (1 - p) * (μ₁ - μ₀) ^ 2 < D) :
    (optMidpoint₀ μ₀ μ₁ p, optMidpoint₁ μ₀ μ₁ p) ∈ feasibleShifts μ₀ μ₁ p D ∧
      IsMinOn (fun β : ℝ × ℝ ↦ InformationTheory.sibsonMutualInfo α
          (binaryClassMeasure p hp0.le hp1.le) (gaussianBinaryKernel (μ₀ + β.1) (μ₁ - β.2) σ))
        (feasibleShifts μ₀ μ₁ p D) (optMidpoint₀ μ₀ μ₁ p, optMidpoint₁ μ₀ μ₁ p) ∧
      InformationTheory.sibsonMutualInfo α (binaryClassMeasure p hp0.le hp1.le)
        (gaussianBinaryKernel (μ₀ + optMidpoint₀ μ₀ μ₁ p) (μ₁ - optMidpoint₁ μ₀ μ₁ p) σ) = 0 ∧
      (∀ β : ℝ × ℝ,
        (β ∈ feasibleShifts μ₀ μ₁ p D ∧
          InformationTheory.sibsonMutualInfo α (binaryClassMeasure p hp0.le hp1.le)
            (gaussianBinaryKernel (μ₀ + β.1) (μ₁ - β.2) σ) = 0) ↔
          β.1 ∈ Set.Icc (segLow μ₀ μ₁ p D) (segHigh μ₀ μ₁ p D) ∧ β.2 = (μ₁ - μ₀) - β.1) := by
  have hreg := regime2_optimal (σ := σ) hp0 hp1 hμ hσ hD
  have hI0 :
      InformationTheory.sibsonMutualInfo α (binaryClassMeasure p hp0.le hp1.le)
        (gaussianBinaryKernel (μ₀ + optMidpoint₀ μ₀ μ₁ p) (μ₁ - optMidpoint₁ μ₀ μ₁ p) σ) = 0 :=
    (sibsonMutualInfo_gaussianBinaryKernel_eq_zero_iff hα hp0 hp1 σ).2
      (by have := optMidpoint_sum μ₀ μ₁ p; linarith)
  refine ⟨hreg.1, fun β _ ↦ by dsimp only; rw [hI0]; exact (bot_le : (0 : ℝ≥0∞) ≤ _), hI0,
    fun β ↦ ?_⟩
  rw [sibsonMutualInfo_gaussianBinaryKernel_eq_zero_iff hα hp0 hp1 σ,
    ← hreg.2.2.2.2.2 β, affineObj_eq_zero_iff hσ]
  constructor <;> rintro ⟨hβ, heq⟩ <;> exact ⟨hβ, by linarith⟩

end ExactSibsonDataProcessing

/-! ### High-Order Asymptotic Limits ($\alpha \to \infty$) and Joint Corollary -/

section AsymptoticAndJointCorollary

/-- High-order limit of `sibsonApproxOfGap`: as $\alpha \to \infty$, `sibsonApproxOfGap α p d`
converges to $2 Q(-d / 2)$ for all $0 < p < 1$ and $d \ge 0$. -/
theorem tendsto_sibsonApproxOfGap_atTop {p d : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hd : 0 ≤ d) :
    Tendsto (fun α : ℝ ↦ sibsonApproxOfGap α p d) atTop
      (nhds (2 * ProbabilityTheory.gaussianQ (-d / 2))) := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hinv0 : Tendsto (fun α : ℝ ↦ α⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hp_lim : Tendsto (fun α : ℝ ↦ p ^ α⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hp0.ne').tendsto.comp hinv0
  have h1p_lim : Tendsto (fun α : ℝ ↦ (1 - p) ^ α⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow h1p.ne').tendsto.comp hinv0
  rcases eq_or_lt_of_le hd with rfl | hpos
  · simp only [sibsonApproxOfGap_zero, neg_zero, zero_div, ProbabilityTheory.gaussianQ_zero]
    simpa [max_self, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hp_lim.max h1p_lim
  · rw [show (fun α : ℝ ↦ sibsonApproxOfGap α p d) = fun α : ℝ ↦
        p ^ α⁻¹ * ProbabilityTheory.gaussianQ (1 / (d * α) * Real.log ((1 - p) / p) - d / 2) +
          (1 - p) ^ α⁻¹ *
            ProbabilityTheory.gaussianQ (-1 / (d * α) * Real.log ((1 - p) / p) - d / 2) from
      funext fun α ↦ sibsonApproxOfGap_of_pos α p hpos]
    set L : ℝ := Real.log ((1 - p) / p)
    have hterm_zero : Tendsto (fun α : ℝ ↦ 1 / (d * α) * L) atTop (𝓝 0) := by
      rw [show (fun α : ℝ ↦ 1 / (d * α) * L) = fun α : ℝ ↦ (L / d) * α⁻¹ from
        funext fun α ↦ by ring]
      simpa using hinv0.const_mul (L / d)
    have ha0 : Tendsto (fun α : ℝ ↦ 1 / (d * α) * L - d / 2) atTop (𝓝 (-d / 2)) := by
      simpa [zero_sub, neg_div] using hterm_zero.sub_const (d / 2)
    have ha1 : Tendsto (fun α : ℝ ↦ -1 / (d * α) * L - d / 2) atTop (𝓝 (-d / 2)) := by
      have hneg : Tendsto (fun α : ℝ ↦ -1 / (d * α) * L) atTop (𝓝 0) := by
        rw [show (fun α : ℝ ↦ -1 / (d * α) * L) = fun α : ℝ ↦ -(1 / (d * α) * L) from
          funext fun α ↦ by ring]
        simpa using hterm_zero.neg
      simpa [zero_sub, neg_div] using hneg.sub_const (d / 2)
    simpa [one_mul, two_mul] using
      (hp_lim.mul ((ProbabilityTheory.continuous_gaussianQ.tendsto (-d / 2)).comp ha0)).add
        (h1p_lim.mul ((ProbabilityTheory.continuous_gaussianQ.tendsto (-d / 2)).comp ha1))

private lemma tendsto_self_div_sub_one_atTop :
    Tendsto (fun α : ℝ ↦ α / (α - 1)) atTop (𝓝 1) := by
  have hev : (fun α : ℝ ↦ α / (α - 1)) =ᶠ[atTop] fun α : ℝ ↦ 1 + (α - 1)⁻¹ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    field_simp [(sub_ne_zero.2 hα.ne')]; ring
  rw [tendsto_congr' hev]
  simpa [sub_eq_add_neg] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (-1 : ℝ)
      (tendsto_id : Tendsto id atTop (atTop : Filter ℝ))))

/-- Asymptotic limit of `sibsonApprox`: as $\alpha \to \infty$,
$\mathrm{sibsonApprox}\;\alpha\;p\;\mu_0'\;\mu_1'\;\sigma \to
  \log(2 Q((\mu_0' - \mu_1') / (2\sigma)))$. -/
theorem tendsto_sibsonApprox_atTop {p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hσ : 0 < σ)
    (hμ : μ₀' ≤ μ₁') :
    Tendsto (fun α : ℝ ↦ sibsonApprox α p μ₀' μ₁' σ) atTop
      (nhds (Real.log (2 * ProbabilityTheory.gaussianQ ((μ₀' - μ₁') / (2 * σ))))) := by
  have hev :
      (fun α : ℝ ↦ sibsonApprox α p μ₀' μ₁' σ) =ᶠ[atTop]
        fun α : ℝ ↦ α / (α - 1) * Real.log (sibsonApproxOfGap α p (normGap μ₀' μ₁' σ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact sibsonApprox_eq_log_sibsonApproxOfGap hp0 hp1 hα hσ hμ
  rw [tendsto_congr' hev, neg_half_normGap]
  have h2q_pos : 0 < 2 * ProbabilityTheory.gaussianQ (-normGap μ₀' μ₁' σ / 2) :=
    mul_pos zero_lt_two (ProbabilityTheory.gaussianQ_pos _)
  simpa using tendsto_self_div_sub_one_atTop.mul ((Real.continuousAt_log h2q_pos.ne').tendsto.comp
    (tendsto_sibsonApproxOfGap_atTop hp0 hp1 (normGap_nonneg hμ hσ)))

/-- **Asymptotic convergence of exact order-$\alpha$ Sibson mutual information to maximal
information leakage ($I_\alpha \to I_\infty$)**: as $\alpha \to \infty$,
$(I_\alpha(C; Z)).\mathrm{toReal} \to (I_\infty(C; Z)).\mathrm{toReal}$. -/
theorem tendsto_toReal_sibsonMutualInfo_atTop {p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hμ : μ₀' ≤ μ₁') :
    Tendsto
      (fun α : ℝ ↦
        (InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) (binaryClassMeasure p hp0.le hp1.le)
          (gaussianBinaryKernel μ₀' μ₁' σ)).toReal)
      atTop
      (nhds
        ((InformationTheory.sibsonMutualInfo ⊤ (binaryClassMeasure p hp0.le hp1.le)
          (gaussianBinaryKernel μ₀' μ₁' σ)).toReal)) := by
  rw [toReal_sibsonMutualInfo_top_gaussianBinaryKernel hp0 hp1 hσ hμ, maxLeakageOfGap_def,
    ← neg_half_normGap]
  have hlow := tendsto_sibsonApprox_atTop hp0 hp1 hσ hμ
  have hrem : Tendsto (fun α : ℝ ↦ Real.log 2 / (α - 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, sub_eq_add_neg] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (-1 : ℝ)
          (tendsto_id : Tendsto id atTop (atTop : Filter ℝ))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (by simpa using hlow.add hrem) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact (sibsonApprox_two_sided_bound hp0 hp1 hα hσ).1
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact (sibsonApprox_two_sided_bound hp0 hp1 hα hσ).2

/-- Extended-real convergence $I_\alpha(C; Z) \to I_\infty(C; Z)$ as $\alpha \to \infty$. -/
theorem tendsto_sibsonMutualInfo_atTop {p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hμ : μ₀' ≤ μ₁') :
    Tendsto
      (fun α : ℝ ↦
        InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) (binaryClassMeasure p hp0.le hp1.le)
          (gaussianBinaryKernel μ₀' μ₁' σ))
      atTop
      (nhds
        (InformationTheory.sibsonMutualInfo ⊤ (binaryClassMeasure p hp0.le hp1.le)
          (gaussianBinaryKernel μ₀' μ₁' σ))) := by
  have hreal := ENNReal.tendsto_ofReal (tendsto_toReal_sibsonMutualInfo_atTop hp0 hp1 hσ hμ)
  rw [sibsonMutualInfo_top_gaussianBinaryKernel hp0 hp1 hσ hμ] at hreal ⊢
  rw [ENNReal.ofReal_toReal ENNReal.ofReal_ne_top] at hreal
  refine hreal.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
  rw [sibsonMutualInfo_ofReal_gaussianBinaryKernel hp0 hp1 hα hσ,
    ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]

/-- Joint optimality equivalence on `feasibleShifts μ₀ μ₁ p D`: minimizing `bayesOptAccuracy`,
$I_\infty(C; Z)$, `sibsonApprox`, and exact $I_\alpha(C; Z)$ ($\alpha > 1$) all share the exact
same Regime 1 unique optimizer `(optShift₀ p D, optShift₁ p D)` and Regime 2 optimal midpoint /
line segment. -/
theorem cor_affine_objectives_equivalence {α μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 < α) (hμ : μ₀ ≤ μ₁) (hσ : 0 < σ) (hD0 : 0 ≤ D) :
    let F := feasibleShifts μ₀ μ₁ p D
    let objAcc : ℝ × ℝ → ℝ := fun β ↦ bayesOptAccuracy p (μ₀ + β.1) (μ₁ - β.2) σ hp0.le hp1.le
    let objTop : ℝ × ℝ → ℝ≥0∞ := fun β ↦
      InformationTheory.sibsonMutualInfo ⊤ (binaryClassMeasure p hp0.le hp1.le)
        (gaussianBinaryKernel (μ₀ + β.1) (μ₁ - β.2) σ)
    let objApp : ℝ × ℝ → ℝ := fun β ↦ sibsonApprox α p (μ₀ + β.1) (μ₁ - β.2) σ
    let objSib : ℝ × ℝ → ℝ≥0∞ := fun β ↦
      InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) (binaryClassMeasure p hp0.le hp1.le)
        (gaussianBinaryKernel (μ₀ + β.1) (μ₁ - β.2) σ)
    let objAff : ℝ × ℝ → ℝ := fun β ↦ affineObj μ₀ μ₁ σ β.1 β.2
    (∀ βStar ∈ F,
      (IsMinOn objAcc F βStar ↔ IsMaxOn objAff F βStar) ∧
      (IsMinOn objTop F βStar ↔ IsMaxOn objAff F βStar) ∧
      (IsMinOn objApp F βStar ↔ IsMaxOn objAff F βStar)) ∧
    (D ≤ p * (1 - p) * (μ₁ - μ₀) ^ 2 →
      let βStar := (optShift₀ p D, optShift₁ p D)
      βStar ∈ F ∧ IsMinOn objAcc F βStar ∧ IsMinOn objTop F βStar ∧
        IsMinOn objApp F βStar ∧ IsMinOn objSib F βStar) ∧
    (p * (1 - p) * (μ₁ - μ₀) ^ 2 < D →
      let βMid := (optMidpoint₀ μ₀ μ₁ p, optMidpoint₁ μ₀ μ₁ p)
      βMid ∈ F ∧ IsMinOn objAcc F βMid ∧ IsMinOn objTop F βMid ∧
        IsMinOn objApp F βMid ∧ IsMinOn objSib F βMid) := by
  intro F objAcc objTop objApp objSib objAff
  have hα_ne : (ENNReal.ofReal α) ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans hα)).ne'
  have hb_iff : ∀ βStar ∈ F, IsMinOn objAcc F βStar ↔ IsMaxOn objAff F βStar := fun βStar hβ ↦
    ⟨fun h β' hβ' ↦ (affineObj_le_iff hσ).2
        ((bayesOptAccuracy_shifted_le_iff_add hp0 hp1 hσ hβ hβ').1 (h hβ')),
     fun h β' hβ' ↦ (bayesOptAccuracy_shifted_le_iff_add hp0 hp1 hσ hβ hβ').2
        ((affineObj_le_iff hσ).1 (h hβ'))⟩
  refine ⟨fun βStar hβ ↦ ⟨hb_iff βStar hβ,
      isMinOn_sibsonMutualInfo_top_iff_isMaxOn_affineObj hp0 hp1 hσ hβ,
      isMinOn_sibsonApprox_iff_isMaxOn_affineObj hp0 hp1 hα hσ hβ⟩, fun hD1 ↦ ?_, fun hD2 ↦ ?_⟩
  · intro βStar
    have hreg := regime1_optimal (σ := σ) hp0 hp1 hμ hσ hD0 hD1
    exact ⟨hreg.1, (hb_iff _ hreg.1).2 hreg.2.1,
      (isMinOn_sibsonMutualInfo_top_iff_isMaxOn_affineObj hp0 hp1 hσ hreg.1).2 hreg.2.1,
      (isMinOn_sibsonApprox_iff_isMaxOn_affineObj hp0 hp1 hα hσ hreg.1).2 hreg.2.1,
      (sibsonMutualInfo_exact_regime1 (ENNReal.ofReal α) hp0 hp1 hμ hσ hD0 hD1).2⟩
  · intro βMid
    have hreg := regime2_optimal (σ := σ) hp0 hp1 hμ hσ hD2
    exact ⟨hreg.1, (hb_iff _ hreg.1).2 hreg.2.2.1,
      (isMinOn_sibsonMutualInfo_top_iff_isMaxOn_affineObj hp0 hp1 hσ hreg.1).2 hreg.2.2.1,
      (isMinOn_sibsonApprox_iff_isMaxOn_affineObj hp0 hp1 hα hσ hreg.1).2 hreg.2.2.1,
      (sibsonMutualInfo_exact_regime2 hα_ne hp0 hp1 hμ hσ hD2).2.1⟩

end AsymptoticAndJointCorollary

/-! ### Dropped-Exponent Erratum Counterexample and Synthetic Non-Vacuity Witness -/

section ErratumAndWitness

/-- Un-exponentiated comparison expression
$p^{1/\alpha} Q\!\left(\frac{1}{d\alpha}\log\frac{1 - p}{p} - \frac{d}{2}\right) +
(1 - p) Q\!\left(-\frac{1}{d\alpha}\log\frac{1 - p}{p} - \frac{d}{2}\right)$, which omits the
$1/\alpha$ exponent on $(1 - p)$ in the second term. -/
noncomputable def paperSibsonDroppedExpExpr (α p d : ℝ) : ℝ :=
  p ^ α⁻¹ * ProbabilityTheory.gaussianQ (1 / (d * α) * Real.log ((1 - p) / p) - d / 2) +
    (1 - p) * ProbabilityTheory.gaussianQ (-1 / (d * α) * Real.log ((1 - p) / p) - d / 2)

/-- Definitional unfolding of `paperSibsonDroppedExpExpr`. -/
theorem paperSibsonDroppedExpExpr_def (α p d : ℝ) :
    paperSibsonDroppedExpExpr α p d =
      p ^ α⁻¹ * ProbabilityTheory.gaussianQ (1 / (d * α) * Real.log ((1 - p) / p) - d / 2) +
        (1 - p) * ProbabilityTheory.gaussianQ (-1 / (d * α) * Real.log ((1 - p) / p) - d / 2) :=
  (rfl)

/-- For every $0 < p < 1$, $\alpha > 1$, and $d > 0$, `paperSibsonDroppedExpExpr α p d` is
strictly smaller than `sibsonApproxOfGap α p d`. -/
theorem paperSibsonDroppedExpExpr_lt_sibsonApproxOfGap {α p d : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 1 < α) (hd : 0 < d) :
    paperSibsonDroppedExpExpr α p d < sibsonApproxOfGap α p d := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hrpow_lt : (1 - p) ^ (1 : ℝ) < (1 - p) ^ α⁻¹ :=
    Real.rpow_lt_rpow_of_exponent_gt h1p (by linarith) (inv_lt_one_of_one_lt₀ hα)
  rw [Real.rpow_one] at hrpow_lt
  rw [paperSibsonDroppedExpExpr_def, sibsonApproxOfGap_of_pos α p hd]
  exact add_lt_add_right
    (mul_lt_mul_of_pos_right hrpow_lt (ProbabilityTheory.gaussianQ_pos _)) _

private lemma exp_neg_le_of_le_exp {x c : ℝ} (hc : 0 < c) (h : c ≤ Real.exp x) :
    Real.exp (-x) ≤ c⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ hc h

private lemma le_exp_neg_of_exp_le {x c : ℝ} (h : Real.exp x ≤ c) :
    c⁻¹ ≤ Real.exp (-x) := by
  rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos x) h

private lemma log_nine_bounds : (219 / 100 : ℝ) < Real.log 9 ∧ Real.log 9 < 222 / 100 := by
  rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hlow3 : (219 / 200 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num), ← Real.exp_one_rpow (219 / 200 : ℝ)]
    have h1 := Real.rpow_le_rpow (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 27182818286 / 10000000000))
      (by norm_num : (0 : ℝ) ≤ 219 / 200)
    have h2 : (27182818286 / 10000000000 : ℝ) ^ (219 / 200 : ℝ) < 3 := by
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 200),
        ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  have hhigh3 : Real.log 3 < 111 / 100 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), ← Real.exp_one_rpow (111 / 100 : ℝ)]
    have h1 := Real.rpow_le_rpow (by positivity)
      ((by norm_num : (2718281828 / 1000000000 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le)
      (by norm_num : (0 : ℝ) ≤ 111 / 100)
    have h2 : (3 : ℝ) < (2718281828 / 1000000000 : ℝ) ^ (111 / 100 : ℝ) := by
      rw [← Real.rpow_lt_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 100),
        ← Real.rpow_mul (by positivity)]; norm_num
    linarith
  constructor <;> linarith

private lemma log_nine_tenths_ratio : Real.log ((1 - (9 / 10 : ℝ)) / (9 / 10)) = -Real.log 9 := by
  rw [show (1 - (9 / 10 : ℝ)) / (9 / 10) = (9 : ℝ)⁻¹ by norm_num, Real.log_inv]

private lemma dropped_exp_d1_gt :
    (945 / 1000 : ℝ) < paperSibsonDroppedExpExpr 2 (9 / 10) (1 / 10) := by
  have hlog9 := log_nine_bounds
  have hs10 : Real.sqrt 10 < 317 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp_gt : (946 / 1000 : ℝ) < (9 / 10 : ℝ) ^ (2 : ℝ)⁻¹ := by
    rw [← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]; nlinarith
  have hq1_gt : 1 - 1 / 1000 <
      ProbabilityTheory.gaussianQ (1 / ((1 / 10) * 2) * (-Real.log 9) - (1 / 10) / 2) := by
    have hq10 := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two (x := 10) (by norm_num)
    have hexp50 : (500 : ℝ) ≤ Real.exp 50 := by
      have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 50); linarith
    have hexp_neg50 := exp_neg_le_of_le_exp (by norm_num) hexp50
    have hlt10 : ProbabilityTheory.gaussianQ (-10) <
        ProbabilityTheory.gaussianQ (1 / ((1 / 10) * 2) * (-Real.log 9) - (1 / 10) / 2) :=
      ProbabilityTheory.strictAnti_gaussianQ (by linarith)
    rw [ProbabilityTheory.gaussianQ_neg] at hlt10
    linarith [show (-10 ^ 2 / 2 : ℝ) = -50 by norm_num, show (500 : ℝ)⁻¹ = 1 / 500 by norm_num]
  rw [paperSibsonDroppedExpExpr_def, log_nine_tenths_ratio]
  have hq2_nn :=
    ProbabilityTheory.gaussianQ_nonneg (-1 / ((1 / 10) * 2) * (-Real.log 9) - (1 / 10) / 2)
  nlinarith

private lemma dropped_exp_d2_lt :
    paperSibsonDroppedExpExpr 2 (9 / 10) 1 < 945 / 1000 := by
  have hlog9 := log_nine_bounds
  have hs10 : (3162 / 1000 : ℝ) < Real.sqrt 10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hp_lt : (9 / 10 : ℝ) ^ (2 : ℝ)⁻¹ < 949 / 1000 := by
    rw [← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]; nlinarith
  have hq2_ub :
      ProbabilityTheory.gaussianQ (-1 / ((1 : ℝ) * 2) * (-Real.log 9) - 1 / 2) < 43 / 100 := by
    have hmono := ProbabilityTheory.strictAnti_gaussianQ
      (show (59 / 100 : ℝ) < -1 / ((1 : ℝ) * 2) * (-Real.log 9) - 1 / 2 by linarith)
    have hcher := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two
      (x := 59 / 100) (by norm_num)
    have hexp_pos : (50 / 43 : ℝ) ≤ Real.exp ((59 / 100 : ℝ) ^ 2 / 2) := by
      have h1 := Real.add_one_le_exp ((59 / 100 : ℝ) ^ 2 / 2); linarith
    have hexp_neg := exp_neg_le_of_le_exp (by norm_num) hexp_pos
    linarith [show -(59 / 100 : ℝ) ^ 2 / 2 = -((59 / 100 : ℝ) ^ 2 / 2) by ring,
      show (50 / 43 : ℝ)⁻¹ = 43 / 50 by norm_num]
  have hq1_ub :
      ProbabilityTheory.gaussianQ (1 / ((1 : ℝ) * 2) * (-Real.log 9) - 1 / 2) < 1 - 51 / 1000 := by
    have hmono := ProbabilityTheory.strictAnti_gaussianQ
      (show -(161 / 100 : ℝ) < 1 / ((1 : ℝ) * 2) * (-Real.log 9) - 1 / 2 by linarith)
    rw [ProbabilityTheory.gaussianQ_neg] at hmono
    have hbirn := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ
      (161 / 100 : ℝ)
    rw [ProbabilityTheory.gaussianPDFReal_def] at hbirn
    simp only [sub_zero, NNReal.coe_one, mul_one] at hbirn
    have hsp_lt : Real.sqrt (2 * Real.pi) < 251 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
    have hrad_lt : Real.sqrt ((161 / 100 : ℝ) ^ 2 + 4) < 257 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hexp_pos : Real.exp ((161 / 100 : ℝ) ^ 2 / 2) ≤ 368 / 100 := by
      have h1 : Real.exp ((161 / 100 : ℝ) ^ 2 / 2) ≤ (272 / 100 : ℝ) ^ (13 / 10 : ℝ) := by
        calc Real.exp ((161 / 100 : ℝ) ^ 2 / 2)
            ≤ Real.exp (13 / 10 : ℝ) := Real.exp_le_exp.2 (by norm_num)
          _ = (Real.exp 1) ^ (13 / 10 : ℝ) := (Real.exp_one_rpow (13 / 10 : ℝ)).symm
          _ ≤ (272 / 100 : ℝ) ^ (13 / 10 : ℝ) :=
              Real.rpow_le_rpow (Real.exp_pos 1).le
                (Real.exp_one_lt_d9.le.trans (by norm_num)) (by norm_num)
      have h2 : (272 / 100 : ℝ) ^ (13 / 10 : ℝ) < 368 / 100 := by
        rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 10),
          ← Real.rpow_mul (by positivity)]; norm_num
      linarith
    have hexp_neg := le_exp_neg_of_exp_le hexp_pos
    have hinv : (100 / 251 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) (Real.sqrt_pos.2 (by positivity))]; linarith
    have hden_pos : 0 < Real.sqrt ((161 / 100 : ℝ) ^ 2 + 4) + 161 / 100 := by positivity
    have hbirn_gt := (lt_div_iff₀ hden_pos).2 (show
      (51 / 1000 : ℝ) * (Real.sqrt ((161 / 100 : ℝ) ^ 2 + 4) + 161 / 100) <
        2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(161 / 100 : ℝ) ^ 2 / 2)) by
      have : (368 / 100 : ℝ)⁻¹ ≤ Real.exp (-(161 / 100 : ℝ) ^ 2 / 2) := by
        convert hexp_neg using 2; ring
      nlinarith)
    linarith
  rw [paperSibsonDroppedExpExpr_def, log_nine_tenths_ratio]
  have hq1_pos := ProbabilityTheory.gaussianQ_pos (1 / ((1 : ℝ) * 2) * (-Real.log 9) - 1 / 2)
  have hq2_pos := ProbabilityTheory.gaussianQ_pos (-1 / ((1 : ℝ) * 2) * (-Real.log 9) - 1 / 2)
  nlinarith

/-- Concrete counterexample for `paperSibsonDroppedExpExpr`: at $p = 9/10$, $\alpha = 2$,
$d_1 = 1/10$, $d_2 = 1$ ($0 < d_1 < d_2$), `paperSibsonDroppedExpExpr` strictly decreases from
$d_1$ to $d_2$ and disagrees with `sibsonApproxOfGap` at both points. -/
theorem erratum_sibson_dropped_exponent_counterexample :
    let p : ℝ := 9 / 10
    let α : ℝ := 2
    let d₁ : ℝ := 1 / 10
    let d₂ : ℝ := 1
    0 < p ∧ p < 1 ∧ 1 < α ∧ 0 < d₁ ∧ d₁ < d₂ ∧
      paperSibsonDroppedExpExpr α p d₂ < paperSibsonDroppedExpExpr α p d₁ ∧
      paperSibsonDroppedExpExpr α p d₁ ≠ sibsonApproxOfGap α p d₁ ∧
      paperSibsonDroppedExpExpr α p d₂ ≠ sibsonApproxOfGap α p d₂ := by
  intro p α d₁ d₂
  refine ⟨by norm_num [p], by norm_num [p], by norm_num [α], by norm_num [d₁],
    by norm_num [d₁, d₂], dropped_exp_d2_lt.trans dropped_exp_d1_gt,
    (paperSibsonDroppedExpExpr_lt_sibsonApproxOfGap (by norm_num [p]) (by norm_num [p])
      (by norm_num [α]) (by norm_num [d₁])).ne,
    (paperSibsonDroppedExpExpr_lt_sibsonApproxOfGap (by norm_num [p]) (by norm_num [p])
      (by norm_num [α]) (by norm_num [d₂])).ne⟩

/-- Non-vacuity synthetic Gaussian witness on $\tilde{p} = 1/2$, $\mu_0 = -3$, $\mu_1 = 3$,
$\sigma = 1$, $D = 2$, and order $\alpha = 20$:
1. The Regime 1 optimizer `(optShift₀ (1/2) 2, optShift₁ (1/2) 2)` lies in `feasibleShifts`.
2. Exact maximal information leakage $I_\infty(C; Z)$ and `sibsonApprox` are strictly positive and
   strictly smaller than the unprivatized baseline values.
3. `sibsonApprox` satisfies the quantitative two-sided bound against exact $I_{20}(C; Z)$. -/
theorem maximalLeakageSibson_synthetic_witness :
    let hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let μ := binaryClassMeasure (1 / 2) hp0 hp1
    let β₀star := optShift₀ (1 / 2) 2
    let β₁star := optShift₁ (1 / 2) 2
    let κOpt := gaussianBinaryKernel (-3 + β₀star) (3 - β₁star) 1
    let κBase := gaussianBinaryKernel (-3) 3 1
    (β₀star, β₁star) ∈ feasibleShifts (-3) 3 (1 / 2) 2 ∧
      0 < InformationTheory.sibsonMutualInfo ⊤ μ κOpt ∧
      InformationTheory.sibsonMutualInfo ⊤ μ κOpt < InformationTheory.sibsonMutualInfo ⊤ μ κBase ∧
      sibsonApprox 20 (1 / 2) (-3 + β₀star) (3 - β₁star) 1 ≤
        (InformationTheory.sibsonMutualInfo (ENNReal.ofReal 20) μ κOpt).toReal ∧
      (InformationTheory.sibsonMutualInfo (ENNReal.ofReal 20) μ κOpt).toReal ≤
        sibsonApprox 20 (1 / 2) (-3 + β₀star) (3 - β₁star) 1 + Real.log 2 / 19 ∧
      sibsonApprox 20 (1 / 2) (-3 + β₀star) (3 - β₁star) 1 < sibsonApprox 20 (1 / 2) (-3) 3 1 := by
  intro hp0 hp1 μ β₀star β₁star κOpt κBase
  have hp0' : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1' : (1 / 2 : ℝ) < 1 := by norm_num
  have hσ : (0 : ℝ) < 1 := by norm_num
  have hα : (1 : ℝ) < 20 := by norm_num
  have hα0 : (0 : ℝ) < 20 := by norm_num
  have hs8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  have hs8_lt6 : Real.sqrt 8 < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsum : β₀star + β₁star = Real.sqrt 8 := by
    dsimp [β₀star, β₁star]; rw [optShift_sum hp0' hp1' (by norm_num)]; norm_num
  have hgap1 : normGap (-3 + β₀star) (3 - β₁star) 1 = 6 - Real.sqrt 8 := by
    rw [normGap_shifted, hsum]; ring
  have hgap0 : normGap (-3) 3 1 = 6 := by rw [normGap_def]; norm_num
  have hμ1 : -3 + β₀star ≤ 3 - β₁star := by linarith
  have hItop1 : InformationTheory.sibsonMutualInfo ⊤ μ κOpt =
      ENNReal.ofReal (maxLeakageOfGap (6 - Real.sqrt 8)) := by
    rw [sibsonMutualInfo_top_gaussianBinaryKernel hp0' hp1' hσ hμ1, neg_half_normGap, hgap1,
      ← maxLeakageOfGap_def]
  have hItop0 : InformationTheory.sibsonMutualInfo ⊤ μ κBase =
      ENNReal.ofReal (maxLeakageOfGap 6) := by
    rw [sibsonMutualInfo_top_gaussianBinaryKernel hp0' hp1' hσ (by norm_num), neg_half_normGap,
      hgap0, ← maxLeakageOfGap_def]
  have hbound := sibsonApprox_two_sided_bound (α := 20)
    (μ₀' := -3 + β₀star) (μ₁' := 3 - β₁star) hp0' hp1' hα hσ
  refine ⟨optShift_mem_feasibleShifts hp0' hp1' (by norm_num) (by norm_num) (by norm_num),
    by rw [hItop1]; exact ENNReal.ofReal_pos.2 (maxLeakageOfGap_pos (by linarith)), ?_,
    hbound.1, by linarith [hbound.2, show (20 : ℝ) - 1 = 19 by norm_num], ?_⟩
  · rw [hItop1, hItop0, ENNReal.ofReal_lt_ofReal_iff (maxLeakageOfGap_pos (by norm_num))]
    exact strictMonoOn_maxLeakageOfGap (by simp; linarith) (by simp) (by linarith)
  · rw [sibsonApprox_eq_log_sibsonApproxOfGap hp0' hp1' hα0 hσ hμ1,
      sibsonApprox_eq_log_sibsonApproxOfGap hp0' hp1' hα0 hσ (by norm_num), hgap1, hgap0]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (sibsonApproxOfGap_pos hp0' hp1')
      (strictMonoOn_sibsonApproxOfGap hp0' hp1' hα0 (by simp; linarith) (by simp) (by linarith)))
      (by norm_num)

end ErratumAndWitness

end Papers.arxiv_1904_01147
