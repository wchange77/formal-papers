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

/-!
# MAP Classifier Accuracy, Bayes Optimality, and Optimization Reduction

This module formalizes Section 4.D and Appendix 1 Section B of Tianrui Xiao and Ashish Khisti,
*Maximal Information Leakage based Privacy Preserving Data Disclosure Mechanisms*
(`arXiv:1904.01147v1`), establishing Bayes optimality of the Gaussian threshold MAP rule, its
closed-form accuracy in terms of `ProbabilityTheory.gaussianQ`, its derivative and strict
monotonicity in the normalized separation $d = (\mu_1' - \mu_0') / \sigma$, the reduction of MAP
accuracy minimization over `feasibleShifts` to maximizing $\beta_0 + \beta_1$, and an explicit
counterexample to the sign-inverted accuracy formula in the paper.

## Main declarations

* `Papers.arxiv_1904_01147.classifierAccuracy`: probability $\Pr(f(Z) = C)$ under the true
  joint measure `binaryClassMeasure ⊗ₘ gaussianBinaryKernel`, with weighted tail and density
  integral decompositions.
* `Papers.arxiv_1904_01147.mapThreshold`,
  `Papers.arxiv_1904_01147.mapClassifier`,
  `Papers.arxiv_1904_01147.constMapClassifier`,
  `Papers.arxiv_1904_01147.bayesOptAccuracy`: MAP decision threshold $z_0$, threshold and
  degenerate-mean classifiers, likelihood-ratio crossover equivalence, Bayes optimality over all
  measurable classifiers `f : ℝ → Fin 2`, and Bayes-optimal accuracy.
* `Papers.arxiv_1904_01147.mapAccuracyOfGap`: closed-form MAP accuracy as a function of prior
  $p$ and normalized gap $d$, shown equal to `bayesOptAccuracy` for all $\mu_0' \le \mu_1'$.
* `Papers.arxiv_1904_01147.mapAccuracyGapDeriv`,
  `Papers.arxiv_1904_01147.hasDerivAt_mapAccuracyOfGap`,
  `Papers.arxiv_1904_01147.continuousWithinAt_mapAccuracyOfGap_zero`,
  `Papers.arxiv_1904_01147.strictMonoOn_mapAccuracyOfGap`: exact derivative on $(0, \infty)$,
  right continuity at $d = 0$, and strict monotonicity on $[0, \infty)$.
* `Papers.arxiv_1904_01147.isMinOn_bayesOptAccuracy_iff_isMaxOn_add`,
  `Papers.arxiv_1904_01147.bayesOptAccuracy_regime1`,
  `Papers.arxiv_1904_01147.bayesOptAccuracy_regime2`: reduction of MAP accuracy minimization
  over `feasibleShifts` to shift-sum maximization and exact Regime 1 and Regime 2 optima.
* `Papers.arxiv_1904_01147.paperMapAccuracyExpr`,
  `Papers.arxiv_1904_01147.paperMapAccuracyExpr_eq_one_sub_mapAccuracyOfGap`,
  `Papers.arxiv_1904_01147.paperMapAccuracyExpr_lt_half_lt_true_accuracy`,
  `Papers.arxiv_1904_01147.paperMapAccuracyExpr_eq_means_singularity`,
  `Papers.arxiv_1904_01147.mapAccuracy_synthetic_witness`: disproof of the paper's sign-inverted
  accuracy formula (which equals error probability $1 - \Pr(\hat{C} = C)$) and synthetic witness.

## Source correspondence

* `Sections/ClassicDetectionv1.1.tex:108-132`:
  `classifierAccuracy`, `bayesOptAccuracy`, `isMinOn_bayesOptAccuracy_iff_isMaxOn_add`,
  `bayesOptAccuracy_regime1`, `bayesOptAccuracy_regime2`.
* `Sections/ClassicDetectionv1.1.tex:120-121`:
  `paperMapAccuracyExpr`, `paperMapAccuracyExpr_eq_one_sub_mapAccuracyOfGap`,
  `paperMapAccuracyExpr_lt_half_lt_true_accuracy`, `paperMapAccuracyExpr_eq_means_singularity`.
* `Sections/Extras.tex:52-72` (Appendix 1 Section B): `mapThreshold`, `mapClassifier`,
  `le_mapThreshold_iff_likelihood_le`, `classifierAccuracy_le_mapClassifier`,
  `mapAccuracyOfGap`, `classifierAccuracy_mapClassifier_eq_mapAccuracyOfGap`.
* `Sections/Extras.tex:73-101` (Appendix 1 Section B): `mapAccuracyGapDeriv`,
  `hasDerivAt_mapAccuracyOfGap`, `continuousWithinAt_mapAccuracyOfGap_zero`,
  `strictMonoOn_mapAccuracyOfGap`.

## Formalization Notes

* In `Sections/ClassicDetectionv1.1.tex:120-121`, both
  arguments of `Q` have negated signs compared to `Sections/Extras.tex:67-69`, so the stated
  expression computes the misclassification probability $\Pr(\hat{C} \neq C) = 1 - \Pr(\hat{C} = C)$
  rather than the accuracy $\Pr(\hat{C} = C)$, and divides by zero at $\mu_0' = \mu_1'$.
* In `Sections/Extras.tex:84-96`, intermediate derivative displays omit a minus sign and misprint
  $(\log((1-\tilde{p})/\tilde{p}))^2$ as $\log(2(1-\tilde{p})/\tilde{p})$, and the final
  simplified line writes $-1/2$ instead of $-1/2 - 1/2 = -1$, introducing a spurious factor of
  $1/2$ in the derivative magnitude (though strict positivity still holds).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_1904_01147

/-! ### Classifier Accuracy and Weighted Integral Identities -/

section ClassifierAccuracy

/-- Classification accuracy $\Pr(f(Z) = C)$ of a measurable or arbitrary classifier
$f : \mathbb{R} \to \mathrm{Fin}\,2$ under the joint law
`binaryClassMeasure p hp0 hp1 ⊗ₘ gaussianBinaryKernel μ₀' μ₁' σ`. -/
noncomputable def classifierAccuracy (p μ₀' μ₁' σ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℝ → Fin 2) : ℝ :=
  (binaryClassMeasure p hp0 hp1 ⊗ₘ gaussianBinaryKernel μ₀' μ₁' σ).real
    {ω : Fin 2 × ℝ | f ω.2 = ω.1}

/-- Definitional unfolding of `classifierAccuracy`. -/
theorem classifierAccuracy_def (p μ₀' μ₁' σ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℝ → Fin 2) :
    classifierAccuracy p μ₀' μ₁' σ hp0 hp1 f =
      (binaryClassMeasure p hp0 hp1 ⊗ₘ gaussianBinaryKernel μ₀' μ₁' σ).real
        {ω : Fin 2 × ℝ | f ω.2 = ω.1} :=
  (rfl)

/-- Classifier accuracy is always nonnegative. -/
theorem classifierAccuracy_nonneg (p μ₀' μ₁' σ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℝ → Fin 2) :
    0 ≤ classifierAccuracy p μ₀' μ₁' σ hp0 hp1 f :=
  MeasureTheory.measureReal_nonneg

/-- Classifier accuracy is bounded above by $1$. -/
theorem classifierAccuracy_le_one (p μ₀' μ₁' σ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : ℝ → Fin 2) :
    classifierAccuracy p μ₀' μ₁' σ hp0 hp1 f ≤ 1 :=
  MeasureTheory.measureReal_le_one

private lemma classifier_correct_measurableSet {f : ℝ → Fin 2} (hf : Measurable f) :
    MeasurableSet {ω : Fin 2 × ℝ | f ω.2 = ω.1} :=
  measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst

/-- Decomposition of `classifierAccuracy` into class-weighted conditional probabilities for any
measurable classifier `f : ℝ → Fin 2`. -/
theorem classifierAccuracy_eq_weighted_measureReal (p μ₀' μ₁' σ : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {f : ℝ → Fin 2} (hf : Measurable f) :
    classifierAccuracy p μ₀' μ₁' σ hp0 hp1 f =
      p * (ProbabilityTheory.gaussianReal μ₀' (gaussianVar σ)).real (f ⁻¹' {0}) +
        (1 - p) * (ProbabilityTheory.gaussianReal μ₁' (gaussianVar σ)).real (f ⁻¹' {1}) := by
  let μ := binaryClassMeasure p hp0 hp1
  let κ := gaussianBinaryKernel μ₀' μ₁' σ
  let s : Set (Fin 2 × ℝ) := {ω : Fin 2 × ℝ | f ω.2 = ω.1}
  have hs : MeasurableSet s := classifier_correct_measurableSet hf
  have hcomp : (μ ⊗ₘ κ) s =
      κ 0 (f ⁻¹' {0}) * μ {0} + κ 1 (f ⁻¹' {1}) * μ {1} := by
    rw [Measure.compProd_apply hs, lintegral_fintype, Fin.sum_univ_two]
    rfl
  have hne0 : κ 0 (f ⁻¹' {0}) * μ {0} ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hne1 : κ 1 (f ⁻¹' {1}) * μ {1} ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [classifierAccuracy_def, Measure.real_def]
  change ((μ ⊗ₘ κ) s).toReal = _
  rw [hcomp, ENNReal.toReal_add hne0 hne1, ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hμ0 : (μ {0}).toReal = p := by
    rw [show μ = binaryClassMeasure p hp0 hp1 from rfl, binaryClassMeasure_zero,
      ENNReal.toReal_ofReal hp0]
  have hμ1 : (μ {1}).toReal = 1 - p := by
    rw [show μ = binaryClassMeasure p hp0 hp1 from rfl, binaryClassMeasure_one,
      ENNReal.toReal_ofReal (sub_nonneg.2 hp1)]
  rw [hμ0, hμ1, show κ 0 = ProbabilityTheory.gaussianReal μ₀' (gaussianVar σ) from
    gaussianBinaryKernel_zero _ _ _, show κ 1 = ProbabilityTheory.gaussianReal μ₁' (gaussianVar σ)
    from gaussianBinaryKernel_one _ _ _]
  simp only [Measure.real_def]
  ring

private lemma gaussianReal_measureReal_eq_setIntegral {μ σ : ℝ} (hσ : σ ≠ 0)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (ProbabilityTheory.gaussianReal μ (gaussianVar σ)).real s =
      ∫ z in s, ProbabilityTheory.gaussianPDFReal μ (gaussianVar σ) z := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero μ (gaussianVar_ne_zero hσ),
    Measure.real_def, withDensity_apply _ hs]
  have hnn : 0 ≤ᵐ[volume.restrict s] ProbabilityTheory.gaussianPDFReal μ (gaussianVar σ) :=
    ae_of_all _ fun z ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ z
  have hpdf : ProbabilityTheory.gaussianPDF μ (gaussianVar σ) =
      fun z ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal μ (gaussianVar σ) z) := rfl
  rw [hpdf, ← ofReal_integral_eq_lintegral_ofReal
      (ProbabilityTheory.integrable_gaussianPDFReal _ _).integrableOn hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- Set-integral decomposition of `classifierAccuracy` against `gaussianPDFReal` when
$\sigma \ne 0$. -/
theorem classifierAccuracy_eq_weighted_setIntegral (p μ₀' μ₁' σ : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hσ : σ ≠ 0) {f : ℝ → Fin 2} (hf : Measurable f) :
    classifierAccuracy p μ₀' μ₁' σ hp0 hp1 f =
      p * (∫ z in f ⁻¹' {0}, ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z) +
        (1 - p) * (∫ z in f ⁻¹' {1}, ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z) := by
  rw [classifierAccuracy_eq_weighted_measureReal p μ₀' μ₁' σ hp0 hp1 hf,
    gaussianReal_measureReal_eq_setIntegral hσ (hf (measurableSet_singleton 0)),
    gaussianReal_measureReal_eq_setIntegral hσ (hf (measurableSet_singleton 1))]

private lemma measurable_weightedDiscriminant (p μ₀' μ₁' σ : ℝ) {f : ℝ → Fin 2}
    (hf : Measurable f) :
    Measurable (fun z : ℝ ↦
      if f z = 0 then p * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z
      else (1 - p) * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z) :=
  Measurable.ite (hf (measurableSet_singleton 0))
    (measurable_const.mul (ProbabilityTheory.measurable_gaussianPDFReal _ _))
    (measurable_const.mul (ProbabilityTheory.measurable_gaussianPDFReal _ _))

private lemma integrable_weightedDiscriminant {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ₀' μ₁' σ : ℝ) {f : ℝ → Fin 2} (hf : Measurable f) :
    Integrable (fun z : ℝ ↦
      if f z = 0 then p * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z
      else (1 - p) * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z) := by
  have hmaj : Integrable (fun z : ℝ ↦
      p * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z +
        (1 - p) * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z) :=
    ((ProbabilityTheory.integrable_gaussianPDFReal μ₀' (gaussianVar σ)).const_mul p).add
      ((ProbabilityTheory.integrable_gaussianPDFReal μ₁' (gaussianVar σ)).const_mul (1 - p))
  refine hmaj.mono' (measurable_weightedDiscriminant p μ₀' μ₁' σ hf).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have hg0 : 0 ≤ ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z :=
    ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  have hg1 : 0 ≤ ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z :=
    ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  have h1p : 0 ≤ 1 - p := sub_nonneg.2 hp1
  split_ifs with hz
  · rw [Real.norm_of_nonneg (mul_nonneg hp0 hg0)]
    linarith [mul_nonneg h1p hg1]
  · rw [Real.norm_of_nonneg (mul_nonneg h1p hg1)]
    linarith [mul_nonneg hp0 hg0]

private lemma preimage_zero_compl_eq_one (f : ℝ → Fin 2) :
    (f ⁻¹' ({0} : Set (Fin 2)))ᶜ = f ⁻¹' ({1} : Set (Fin 2)) := by
  ext z
  simp only [mem_compl_iff, mem_preimage, mem_singleton_iff]
  rcases f z with ⟨_ | _ | k, hk⟩
  · simp
  · simp
  · omega

/-- Single Lebesgue integral representation of `classifierAccuracy` when $\sigma \ne 0$. -/
theorem classifierAccuracy_eq_integral_gaussianPDFReal (p μ₀' μ₁' σ : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hσ : σ ≠ 0) {f : ℝ → Fin 2} (hf : Measurable f) :
    classifierAccuracy p μ₀' μ₁' σ hp0 hp1 f =
      ∫ z, (if f z = 0 then p * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z
        else (1 - p) * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z) := by
  rw [classifierAccuracy_eq_weighted_setIntegral p μ₀' μ₁' σ hp0 hp1 hσ hf]
  have hs0 : MeasurableSet (f ⁻¹' ({0} : Set (Fin 2))) := hf (measurableSet_singleton 0)
  have hint := integrable_weightedDiscriminant hp0 hp1 μ₀' μ₁' σ hf
  have h0 :
      (∫ z in f ⁻¹' ({0} : Set (Fin 2)),
        if f z = 0 then p * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z
        else (1 - p) * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z) =
      p * ∫ z in f ⁻¹' ({0} : Set (Fin 2)),
        ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hs0 fun z hz ↦ ?_
    simp only [mem_preimage, mem_singleton_iff] at hz
    simp [hz]
  have h1 :
      (∫ z in (f ⁻¹' ({0} : Set (Fin 2)))ᶜ,
        if f z = 0 then p * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z
        else (1 - p) * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z) =
      (1 - p) * ∫ z in f ⁻¹' ({1} : Set (Fin 2)),
        ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z := by
    rw [preimage_zero_compl_eq_one f, ← integral_const_mul]
    refine setIntegral_congr_fun (hf (measurableSet_singleton 1)) fun z hz ↦ ?_
    simp only [mem_preimage, mem_singleton_iff] at hz
    simp [hz]
  rw [← integral_add_compl hs0 hint, h0, h1]

end ClassifierAccuracy

/-! ### MAP Threshold, Likelihood-Ratio Crossover, and Bayes Optimality -/

section MapClassifierAndBayesOptimality

/-- MAP log-likelihood decision threshold
$z_0 = \frac{\sigma^2}{\mu_0' - \mu_1'} \log\left(\frac{1 - p}{p}\right) +
  \frac{\mu_0' + \mu_1'}{2}$. -/
noncomputable def mapThreshold (p μ₀' μ₁' σ : ℝ) : ℝ :=
  σ ^ 2 / (μ₀' - μ₁') * Real.log ((1 - p) / p) + (μ₀' + μ₁') / 2

/-- Definitional unfolding of `mapThreshold`. -/
theorem mapThreshold_def (p μ₀' μ₁' σ : ℝ) :
    mapThreshold p μ₀' μ₁' σ =
      σ ^ 2 / (μ₀' - μ₁') * Real.log ((1 - p) / p) + (μ₀' + μ₁') / 2 :=
  (rfl)

/-- Threshold binary classifier $z \mapsto 0$ for $z \le z_0$ and $1$ for $z > z_0$. -/
noncomputable def mapClassifier (z₀ z : ℝ) : Fin 2 :=
  if z ≤ z₀ then 0 else 1

/-- Definitional unfolding of `mapClassifier`. -/
theorem mapClassifier_def (z₀ : ℝ) :
    mapClassifier z₀ = fun z ↦ if z ≤ z₀ then 0 else 1 :=
  (rfl)

/-- Pointwise evaluation of `mapClassifier`. -/
@[simp]
theorem mapClassifier_apply (z₀ z : ℝ) :
    mapClassifier z₀ z = if z ≤ z₀ then 0 else 1 :=
  (rfl)

/-- Measurability of `mapClassifier z₀`. -/
theorem measurable_mapClassifier (z₀ : ℝ) : Measurable (mapClassifier z₀) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- Preimage of `{0}` under `mapClassifier z₀` is `Set.Iic z₀`. -/
theorem mapClassifier_preimage_zero (z₀ : ℝ) :
    mapClassifier z₀ ⁻¹' {0} = Set.Iic z₀ := by
  ext z
  simp

/-- Preimage of `{1}` under `mapClassifier z₀` is `Set.Ioi z₀`. -/
theorem mapClassifier_preimage_one (z₀ : ℝ) :
    mapClassifier z₀ ⁻¹' {1} = Set.Ioi z₀ := by
  ext z
  simp

/-- Constant MAP classifier for equal class means $\mu_0' = \mu_1'$. -/
noncomputable def constMapClassifier (p : ℝ) (_ : ℝ) : Fin 2 :=
  if 1 - p ≤ p then 0 else 1

/-- Definitional unfolding of `constMapClassifier`. -/
theorem constMapClassifier_def (p : ℝ) :
    constMapClassifier p = fun _ ↦ if 1 - p ≤ p then 0 else 1 :=
  (rfl)

/-- Pointwise evaluation of `constMapClassifier`. -/
@[simp]
theorem constMapClassifier_apply (p z : ℝ) :
    constMapClassifier p z = if 1 - p ≤ p then 0 else 1 :=
  (rfl)

/-- Measurability of `constMapClassifier p`. -/
theorem measurable_constMapClassifier (p : ℝ) : Measurable (constMapClassifier p) :=
  measurable_const

/-- **Likelihood-ratio crossover equivalence**: when $0 < p < 1$, $\sigma > 0$, and
$\mu_0' < \mu_1'$, the posterior of class $0$ dominates that of class $1$ at $z$ if and only if
$z \le \mathrm{mapThreshold}\;p\;\mu_0'\;\mu_1'\;\sigma$. -/
theorem le_mapThreshold_iff_likelihood_le {p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hμ : μ₀' < μ₁') (z : ℝ) :
    z ≤ mapThreshold p μ₀' μ₁' σ ↔
      (1 - p) * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z ≤
        p * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hsig_sq : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h2sig : 0 < 2 * σ ^ 2 := by positivity
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by positivity
  have hr_pos : 0 < (1 - p) / p := div_pos h1p hp0
  have hμdiff : 0 < μ₁' - μ₀' := sub_pos.2 hμ
  rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def,
    coe_gaussianVar]
  have h_cancel :
      (1 - p) * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(z - μ₁') ^ 2 / (2 * σ ^ 2))) ≤
      p * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-(z - μ₀') ^ 2 / (2 * σ ^ 2))) ↔
      (1 - p) * Real.exp (-(z - μ₁') ^ 2 / (2 * σ ^ 2)) ≤
      p * Real.exp (-(z - μ₀') ^ 2 / (2 * σ ^ 2)) := by
    have hmul :
        (1 - p) * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp (-(z - μ₁') ^ 2 / (2 * σ ^ 2))) =
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          ((1 - p) * Real.exp (-(z - μ₁') ^ 2 / (2 * σ ^ 2))) := by ring
    have hmul' :
        p * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          Real.exp (-(z - μ₀') ^ 2 / (2 * σ ^ 2))) =
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          (p * Real.exp (-(z - μ₀') ^ 2 / (2 * σ ^ 2))) := by ring
    rw [hmul, hmul', mul_le_mul_iff_right₀ hc_pos]
  rw [h_cancel]
  have h_exp :
      (1 - p) * Real.exp (-(z - μ₁') ^ 2 / (2 * σ ^ 2)) ≤
        p * Real.exp (-(z - μ₀') ^ 2 / (2 * σ ^ 2)) ↔
      (1 - p) / p ≤
        Real.exp ((-(z - μ₀') ^ 2 + (z - μ₁') ^ 2) / (2 * σ ^ 2)) := by
    have hdiv :
        (1 - p) * Real.exp (-(z - μ₁') ^ 2 / (2 * σ ^ 2)) ≤
          p * Real.exp (-(z - μ₀') ^ 2 / (2 * σ ^ 2)) ↔
        (1 - p) / p ≤
          Real.exp (-(z - μ₀') ^ 2 / (2 * σ ^ 2)) /
            Real.exp (-(z - μ₁') ^ 2 / (2 * σ ^ 2)) := by
      rw [div_le_div_iff₀ hp0 (Real.exp_pos _), mul_comm _ p]
    rw [hdiv, ← Real.exp_sub,
      show -(z - μ₀') ^ 2 / (2 * σ ^ 2) - -(z - μ₁') ^ 2 / (2 * σ ^ 2) =
        (-(z - μ₀') ^ 2 + (z - μ₁') ^ 2) / (2 * σ ^ 2) by ring]
  rw [h_exp, ← Real.log_le_iff_le_exp hr_pos]
  have hpoly :
      (-(z - μ₀') ^ 2 + (z - μ₁') ^ 2) / (2 * σ ^ 2) =
        (μ₀' - μ₁') * (2 * z - (μ₀' + μ₁')) / (2 * σ ^ 2) := by
    ring
  rw [hpoly, le_div_iff₀ h2sig]
  have hlin :
      Real.log ((1 - p) / p) * (2 * σ ^ 2) ≤ (μ₀' - μ₁') * (2 * z - (μ₀' + μ₁')) ↔
        2 * (μ₁' - μ₀') * z ≤
          2 * (μ₁' - μ₀') * mapThreshold p μ₀' μ₁' σ := by
    rw [mapThreshold_def]
    have hmul_id :
        2 * (μ₁' - μ₀') *
            (σ ^ 2 / (μ₀' - μ₁') * Real.log ((1 - p) / p) + (μ₀' + μ₁') / 2) =
          -Real.log ((1 - p) / p) * (2 * σ ^ 2) + (μ₁' - μ₀') * (μ₀' + μ₁') := by
      have hne : μ₀' - μ₁' ≠ 0 := sub_ne_zero.2 hμ.ne
      field_simp [hne]
      ring
    rw [hmul_id]
    constructor <;> intro h <;> linarith
  rw [hlin, mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (μ₁' - μ₀'))]

/-- Exact Gaussian-tail expression for the accuracy of a threshold classifier `mapClassifier z₀`
when $\sigma > 0$. -/
theorem classifierAccuracy_mapClassifier_eq_tail (p μ₀' μ₁' σ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hσ : 0 < σ) (z₀ : ℝ) :
    classifierAccuracy p μ₀' μ₁' σ hp0 hp1 (mapClassifier z₀) =
      p * (1 - ProbabilityTheory.gaussianQ ((z₀ - μ₀') / σ)) +
        (1 - p) * ProbabilityTheory.gaussianQ ((z₀ - μ₁') / σ) := by
  rw [classifierAccuracy_eq_weighted_measureReal p μ₀' μ₁' σ hp0 hp1 (measurable_mapClassifier z₀),
    mapClassifier_preimage_zero, mapClassifier_preimage_one,
    gaussianReal_Iic_eq_one_sub_gaussianQ hσ z₀, gaussianReal_Ioi_eq_gaussianQ hσ z₀]

/-- Reflected Gaussian-tail sum representation for `classifierAccuracy` of `mapClassifier z₀`
when $\sigma > 0$. -/
theorem classifierAccuracy_mapClassifier_eq_gaussianQ_sum (p μ₀' μ₁' σ : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hσ : 0 < σ) (z₀ : ℝ) :
    classifierAccuracy p μ₀' μ₁' σ hp0 hp1 (mapClassifier z₀) =
      p * ProbabilityTheory.gaussianQ ((μ₀' - z₀) / σ) +
        (1 - p) * ProbabilityTheory.gaussianQ ((z₀ - μ₁') / σ) := by
  rw [classifierAccuracy_mapClassifier_eq_tail p μ₀' μ₁' σ hp0 hp1 hσ z₀,
    show (μ₀' - z₀) / σ = -((z₀ - μ₀') / σ) by ring, ProbabilityTheory.gaussianQ_neg]

/-- **Bayes optimality of the MAP threshold classifier** when $\mu_0' < \mu_1'$: for $0 < p < 1$,
$\sigma > 0$, and every measurable classifier $f : \mathbb{R} \to \mathrm{Fin}\,2$,
`classifierAccuracy` is maximized by `mapClassifier (mapThreshold p μ₀' μ₁' σ)`. -/
theorem classifierAccuracy_le_mapClassifier {p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hμ : μ₀' < μ₁') {f : ℝ → Fin 2} (hf : Measurable f) :
    classifierAccuracy p μ₀' μ₁' σ hp0.le hp1.le f ≤
      classifierAccuracy p μ₀' μ₁' σ hp0.le hp1.le
        (mapClassifier (mapThreshold p μ₀' μ₁' σ)) := by
  let z₀ := mapThreshold p μ₀' μ₁' σ
  rw [classifierAccuracy_eq_integral_gaussianPDFReal p μ₀' μ₁' σ hp0.le hp1.le hσ.ne' hf,
    classifierAccuracy_eq_integral_gaussianPDFReal p μ₀' μ₁' σ hp0.le hp1.le hσ.ne'
      (measurable_mapClassifier z₀)]
  refine integral_mono (integrable_weightedDiscriminant hp0.le hp1.le μ₀' μ₁' σ hf)
    (integrable_weightedDiscriminant hp0.le hp1.le μ₀' μ₁' σ (measurable_mapClassifier z₀))
    fun z ↦ ?_
  have hcross := le_mapThreshold_iff_likelihood_le hp0 hp1 hσ hμ z
  by_cases hz : z ≤ z₀
  · have hle := hcross.1 hz
    by_cases hfz : f z = 0 <;> simp [hz, hfz, hle]
  · have hlt : p * ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar σ) z <
        (1 - p) * ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar σ) z :=
      lt_of_not_ge (mt hcross.2 hz)
    by_cases hfz : f z = 0 <;>
      simp [hz, hfz, (by decide : (1 : Fin 2) ≠ 0), hlt.le]

/-- Exact accuracy of the constant MAP classifier `constMapClassifier p` when $\mu_0' = \mu_1'$. -/
theorem classifierAccuracy_constMapClassifier_eq (p μ₀' σ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    classifierAccuracy p μ₀' μ₀' σ hp0 hp1 (constMapClassifier p) = max p (1 - p) := by
  rw [classifierAccuracy_eq_weighted_measureReal p μ₀' μ₀' σ hp0 hp1
    (measurable_constMapClassifier p)]
  by_cases hp : 1 - p ≤ p
  · have hpre0 : constMapClassifier p ⁻¹' {0} = Set.univ := by
      ext z; simp [hp]
    have hpre1 : constMapClassifier p ⁻¹' {1} = ∅ := by
      ext z; simp [hp]
    rw [hpre0, hpre1, max_eq_left hp]
    simp only [Measure.real_def, measure_univ, measure_empty, ENNReal.toReal_one,
      ENNReal.toReal_zero]
    ring
  · have hlt : p < 1 - p := lt_of_not_ge hp
    have hpre0 : constMapClassifier p ⁻¹' {0} = ∅ := by
      ext z; simp [hp]
    have hpre1 : constMapClassifier p ⁻¹' {1} = Set.univ := by
      ext z; simp [hp]
    rw [hpre0, hpre1, max_eq_right hlt.le]
    simp only [Measure.real_def, measure_univ, measure_empty, ENNReal.toReal_one,
      ENNReal.toReal_zero]
    ring

/-- **Bayes optimality for equal class means** ($\mu_0' = \mu_1'$): every measurable classifier
$f : \mathbb{R} \to \mathrm{Fin}\,2$ has accuracy at most $\max(p, 1 - p)$, attained by
`constMapClassifier p`. -/
theorem classifierAccuracy_le_constMapClassifier {p : ℝ} (μ₀' σ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : ℝ → Fin 2} (hf : Measurable f) :
    classifierAccuracy p μ₀' μ₀' σ hp0 hp1 f ≤
      classifierAccuracy p μ₀' μ₀' σ hp0 hp1 (constMapClassifier p) := by
  rw [classifierAccuracy_constMapClassifier_eq p μ₀' σ hp0 hp1,
    classifierAccuracy_eq_weighted_measureReal p μ₀' μ₀' σ hp0 hp1 hf]
  let ν := ProbabilityTheory.gaussianReal μ₀' (gaussianVar σ)
  have hsum : ν.real (f ⁻¹' {0}) + ν.real (f ⁻¹' {1}) = 1 := by
    rw [← preimage_zero_compl_eq_one f,
      measureReal_add_measureReal_compl (hf (measurableSet_singleton 0)),
      Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hn0 : 0 ≤ ν.real (f ⁻¹' {0}) := measureReal_nonneg
  have hn1 : 0 ≤ ν.real (f ⁻¹' {1}) := measureReal_nonneg
  calc p * ν.real (f ⁻¹' {0}) + (1 - p) * ν.real (f ⁻¹' {1})
      ≤ max p (1 - p) * ν.real (f ⁻¹' {0}) + max p (1 - p) * ν.real (f ⁻¹' {1}) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left p (1 - p)) hn0)
          (mul_le_mul_of_nonneg_right (le_max_right p (1 - p)) hn1)
    _ = max p (1 - p) * (ν.real (f ⁻¹' {0}) + ν.real (f ⁻¹' {1})) := by ring
    _ = max p (1 - p) := by rw [hsum, mul_one]

/-- Bayes-optimal classification accuracy $\sup_{f\text{ measurable}} \Pr(f(Z) = C)$ over all
measurable classifiers $f : \mathbb{R} \to \mathrm{Fin}\,2$. -/
noncomputable def bayesOptAccuracy (p μ₀' μ₁' σ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  ⨆ f : {f : ℝ → Fin 2 // Measurable f}, classifierAccuracy p μ₀' μ₁' σ hp0 hp1 f.1

/-- Definitional unfolding of `bayesOptAccuracy`. -/
theorem bayesOptAccuracy_def (p μ₀' μ₁' σ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bayesOptAccuracy p μ₀' μ₁' σ hp0 hp1 =
      ⨆ f : {f : ℝ → Fin 2 // Measurable f}, classifierAccuracy p μ₀' μ₁' σ hp0 hp1 f.1 :=
  (rfl)

/-- Every measurable classifier has accuracy bounded above by `bayesOptAccuracy`. -/
theorem classifierAccuracy_le_bayesOptAccuracy (p μ₀' μ₁' σ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f : ℝ → Fin 2} (hf : Measurable f) :
    classifierAccuracy p μ₀' μ₁' σ hp0 hp1 f ≤ bayesOptAccuracy p μ₀' μ₁' σ hp0 hp1 := by
  have hbdd : BddAbove (Set.range fun g : {g : ℝ → Fin 2 // Measurable g} ↦
      classifierAccuracy p μ₀' μ₁' σ hp0 hp1 g.1) :=
    ⟨1, fun _ ⟨g, hg⟩ ↦ hg ▸ classifierAccuracy_le_one p μ₀' μ₁' σ hp0 hp1 g.1⟩
  exact le_ciSup hbdd ⟨f, hf⟩

end MapClassifierAndBayesOptimality

/-! ### Closed-Form MAP Accuracy, Derivative, and Strict Monotonicity -/

section ClosedFormAndDerivative

/-- Closed-form MAP optimal accuracy as a function of prior $p$ and normalized gap $d$:
$\max(p, 1 - p)$ for $d \le 0$, and
$p\,Q\!\left(\frac{1}{d}\log\frac{1 - p}{p} - \frac{d}{2}\right) +
  (1 - p)\,Q\!\left(-\frac{1}{d}\log\frac{1 - p}{p} - \frac{d}{2}\right)$ for $d > 0$. -/
noncomputable def mapAccuracyOfGap (p d : ℝ) : ℝ :=
  if d ≤ 0 then max p (1 - p)
  else p * ProbabilityTheory.gaussianQ ((1 / d) * Real.log ((1 - p) / p) - d / 2) +
    (1 - p) * ProbabilityTheory.gaussianQ (-(1 / d) * Real.log ((1 - p) / p) - d / 2)

/-- Definitional unfolding of `mapAccuracyOfGap`. -/
theorem mapAccuracyOfGap_def (p d : ℝ) :
    mapAccuracyOfGap p d =
      if d ≤ 0 then max p (1 - p)
      else p * ProbabilityTheory.gaussianQ ((1 / d) * Real.log ((1 - p) / p) - d / 2) +
        (1 - p) * ProbabilityTheory.gaussianQ (-(1 / d) * Real.log ((1 - p) / p) - d / 2) :=
  (rfl)

/-- Value of `mapAccuracyOfGap` when $d \le 0$. -/
theorem mapAccuracyOfGap_of_nonpos (p : ℝ) {d : ℝ} (hd : d ≤ 0) :
    mapAccuracyOfGap p d = max p (1 - p) := by
  simp [mapAccuracyOfGap_def, hd]

/-- Value of `mapAccuracyOfGap` when $d > 0$. -/
theorem mapAccuracyOfGap_of_pos (p : ℝ) {d : ℝ} (hd : 0 < d) :
    mapAccuracyOfGap p d =
      p * ProbabilityTheory.gaussianQ ((1 / d) * Real.log ((1 - p) / p) - d / 2) +
        (1 - p) * ProbabilityTheory.gaussianQ (-(1 / d) * Real.log ((1 - p) / p) - d / 2) := by
  simp [mapAccuracyOfGap_def, not_le.2 hd]

/-- At $d = 0$, `mapAccuracyOfGap p 0 = max p (1 - p)`. -/
@[simp]
theorem mapAccuracyOfGap_zero (p : ℝ) :
    mapAccuracyOfGap p 0 = max p (1 - p) :=
  mapAccuracyOfGap_of_nonpos p le_rfl

/-- Symmetric-prior evaluation at $p = 1/2$ and $d > 0$:
`mapAccuracyOfGap (1 / 2) d = gaussianQ (-d / 2)`. -/
theorem mapAccuracyOfGap_half {d : ℝ} (hd : 0 < d) :
    mapAccuracyOfGap (1 / 2) d = ProbabilityTheory.gaussianQ (-d / 2) := by
  rw [mapAccuracyOfGap_of_pos _ hd]
  norm_num
  rw [show -(d / 2) = -d / 2 by ring]
  ring

/-- Closed-form MAP accuracy in terms of shifted means $\mu_0' < \mu_1'$ and $\sigma > 0$. -/
theorem classifierAccuracy_mapClassifier_eq_means {p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hμ : μ₀' < μ₁') :
    classifierAccuracy p μ₀' μ₁' σ hp0.le hp1.le
        (mapClassifier (mapThreshold p μ₀' μ₁' σ)) =
      p * ProbabilityTheory.gaussianQ
          (-(σ / (μ₀' - μ₁')) * Real.log ((1 - p) / p) + (μ₀' - μ₁') / (2 * σ)) +
        (1 - p) * ProbabilityTheory.gaussianQ
          ((σ / (μ₀' - μ₁')) * Real.log ((1 - p) / p) + (μ₀' - μ₁') / (2 * σ)) := by
  rw [classifierAccuracy_mapClassifier_eq_gaussianQ_sum p μ₀' μ₁' σ hp0.le hp1.le hσ
    (mapThreshold p μ₀' μ₁' σ), mapThreshold_def]
  have hμne : μ₀' - μ₁' ≠ 0 := sub_ne_zero.2 hμ.ne
  have hσne : σ ≠ 0 := hσ.ne'
  have harg0 :
      (μ₀' - (σ ^ 2 / (μ₀' - μ₁') * Real.log ((1 - p) / p) + (μ₀' + μ₁') / 2)) / σ =
        -(σ / (μ₀' - μ₁')) * Real.log ((1 - p) / p) + (μ₀' - μ₁') / (2 * σ) := by
    field_simp [hσne, hμne]
    ring
  have harg1 :
      (σ ^ 2 / (μ₀' - μ₁') * Real.log ((1 - p) / p) + (μ₀' + μ₁') / 2 - μ₁') / σ =
        (σ / (μ₀' - μ₁')) * Real.log ((1 - p) / p) + (μ₀' - μ₁') / (2 * σ) := by
    field_simp [hσne, hμne]
    ring
  rw [harg0, harg1]

/-- Closed-form MAP accuracy equals `mapAccuracyOfGap p (normGap μ₀' μ₁' σ)` for $\mu_0' < \mu_1'$.
-/
theorem classifierAccuracy_mapClassifier_eq_mapAccuracyOfGap {p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hσ : 0 < σ) (hμ : μ₀' < μ₁') :
    classifierAccuracy p μ₀' μ₁' σ hp0.le hp1.le
        (mapClassifier (mapThreshold p μ₀' μ₁' σ)) =
      mapAccuracyOfGap p (normGap μ₀' μ₁' σ) := by
  have hd : 0 < normGap μ₀' μ₁' σ := normGap_pos hμ hσ
  rw [classifierAccuracy_mapClassifier_eq_means hp0 hp1 hσ hμ, mapAccuracyOfGap_of_pos p hd,
    normGap_def]
  have hμne : μ₀' - μ₁' ≠ 0 := sub_ne_zero.2 hμ.ne
  have hμne' : μ₁' - μ₀' ≠ 0 := sub_ne_zero.2 hμ.ne'
  have hσne : σ ≠ 0 := hσ.ne'
  have ha0 :
      -(σ / (μ₀' - μ₁')) * Real.log ((1 - p) / p) + (μ₀' - μ₁') / (2 * σ) =
        1 / ((μ₁' - μ₀') / σ) * Real.log ((1 - p) / p) - ((μ₁' - μ₀') / σ) / 2 := by
    field_simp [hσne, hμne, hμne']
    ring
  have ha1 :
      (σ / (μ₀' - μ₁')) * Real.log ((1 - p) / p) + (μ₀' - μ₁') / (2 * σ) =
        -(1 / ((μ₁' - μ₀') / σ)) * Real.log ((1 - p) / p) - ((μ₁' - μ₀') / σ) / 2 := by
    field_simp [hσne, hμne, hμne']
    ring
  rw [ha0, ha1]

/-- **Unified closed-form Bayes-optimal accuracy**: for $0 < p < 1$, $\sigma > 0$, and
$\mu_0' \le \mu_1'$, `bayesOptAccuracy p μ₀' μ₁' σ` equals
`mapAccuracyOfGap p (normGap μ₀' μ₁' σ)`. -/
theorem bayesOptAccuracy_eq_mapAccuracyOfGap {p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hμ : μ₀' ≤ μ₁') :
    bayesOptAccuracy p μ₀' μ₁' σ hp0.le hp1.le = mapAccuracyOfGap p (normGap μ₀' μ₁' σ) := by
  have : Nonempty {f : ℝ → Fin 2 // Measurable f} := ⟨⟨fun _ ↦ 0, measurable_const⟩⟩
  rcases eq_or_lt_of_le hμ with rfl | hμ_lt
  · have hnorm0 : normGap μ₀' μ₀' σ = 0 := by simp [normGap_def]
    rw [hnorm0, mapAccuracyOfGap_zero]
    refine le_antisymm ?_ ?_
    · rw [bayesOptAccuracy_def]
      refine ciSup_le fun ⟨f, hf⟩ ↦ ?_
      exact (classifierAccuracy_le_constMapClassifier μ₀' σ hp0.le hp1.le hf).trans_eq
        (classifierAccuracy_constMapClassifier_eq p μ₀' σ hp0.le hp1.le)
    · rw [← classifierAccuracy_constMapClassifier_eq p μ₀' σ hp0.le hp1.le]
      exact classifierAccuracy_le_bayesOptAccuracy p μ₀' μ₀' σ hp0.le hp1.le
        (measurable_constMapClassifier p)
  · refine le_antisymm ?_ ?_
    · rw [bayesOptAccuracy_def]
      refine ciSup_le fun ⟨f, hf⟩ ↦ ?_
      exact (classifierAccuracy_le_mapClassifier hp0 hp1 hσ hμ_lt hf).trans_eq
        (classifierAccuracy_mapClassifier_eq_mapAccuracyOfGap hp0 hp1 hσ hμ_lt)
    · rw [← classifierAccuracy_mapClassifier_eq_mapAccuracyOfGap hp0 hp1 hσ hμ_lt]
      exact classifierAccuracy_le_bayesOptAccuracy p μ₀' μ₁' σ hp0.le hp1.le
        (measurable_mapClassifier _)

/-- For equal class means $\mu_0' = \mu_1'$, the constant MAP classifier `constMapClassifier p`
attains `mapAccuracyOfGap p (normGap μ₀' μ₀' σ)`. -/
theorem classifierAccuracy_constMapClassifier_eq_mapAccuracyOfGap (p μ₀' σ : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    classifierAccuracy p μ₀' μ₀' σ hp0 hp1 (constMapClassifier p) =
      mapAccuracyOfGap p (normGap μ₀' μ₀' σ) := by
  rw [classifierAccuracy_constMapClassifier_eq,
    show normGap μ₀' μ₀' σ = 0 by simp [normGap_def], mapAccuracyOfGap_zero]

/-- Closed-form derivative of `mapAccuracyOfGap p` on $(0, \infty)$:
$\frac{1}{\sqrt{2\pi}} \sqrt{p(1 - p)} \exp\!\left(-\frac{d^2}{8} -
  \frac{(\log((1 - p)/p))^2}{2d^2}\right)$. -/
noncomputable def mapAccuracyGapDeriv (p d : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p)) *
    Real.exp (-d ^ 2 / 8 - (Real.log ((1 - p) / p)) ^ 2 / (2 * d ^ 2))

/-- Definitional unfolding of `mapAccuracyGapDeriv`. -/
theorem mapAccuracyGapDeriv_def (p d : ℝ) :
    mapAccuracyGapDeriv p d =
      1 / Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p)) *
        Real.exp (-d ^ 2 / 8 - (Real.log ((1 - p) / p)) ^ 2 / (2 * d ^ 2)) :=
  (rfl)

/-- Strict positivity of `mapAccuracyGapDeriv p d` for $0 < p < 1$. -/
theorem mapAccuracyGapDeriv_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℝ) :
    0 < mapAccuracyGapDeriv p d := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  rw [mapAccuracyGapDeriv_def]
  positivity

private lemma exp_half_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (Real.log (a / b) / 2) = Real.sqrt (a / b) := by
  rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat, show (2 : ℝ) * (Real.log (a / b) / 2) = Real.log (a / b) by ring,
    Real.exp_log (div_pos ha hb)]

/-- Exact derivative of `mapAccuracyOfGap p` at every $d > 0$ when $0 < p < 1$. -/
theorem hasDerivAt_mapAccuracyOfGap {p d : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hd : 0 < d) :
    HasDerivAt (mapAccuracyOfGap p) (mapAccuracyGapDeriv p d) d := by
  let L : ℝ := Real.log ((1 - p) / p)
  let g : ℝ → ℝ := fun t ↦
    p * ProbabilityTheory.gaussianQ ((1 / t) * L - t / 2) +
      (1 - p) * ProbabilityTheory.gaussianQ (-(1 / t) * L - t / 2)
  let u : ℝ → ℝ := fun t ↦ (1 / t) * L - t / 2
  let v : ℝ → ℝ := fun t ↦ -(1 / t) * L - t / 2
  have hu : HasDerivAt u (-L / d ^ 2 - 1 / 2) d := by
    have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(d ^ 2)⁻¹) d := hasDerivAt_inv hd.ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / t) * L) (-L / d ^ 2) d := by
      simpa [one_div, mul_comm, div_eq_mul_inv, neg_div] using hinv.mul_const L
    exact h1.sub ((hasDerivAt_id' d).div_const 2)
  have hv : HasDerivAt v (L / d ^ 2 - 1 / 2) d := by
    have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(d ^ 2)⁻¹) d := hasDerivAt_inv hd.ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / t) * L) (L / d ^ 2) d := by
      simpa [one_div, neg_mul, mul_comm, div_eq_mul_inv, neg_neg] using (hinv.neg).mul_const L
    exact h1.sub ((hasDerivAt_id' d).div_const 2)
  have hg : HasDerivAt g
      (p * (-ProbabilityTheory.gaussianPDFReal 0 1 (u d) * (-L / d ^ 2 - 1 / 2)) +
        (1 - p) * (-ProbabilityTheory.gaussianPDFReal 0 1 (v d) * (L / d ^ 2 - 1 / 2))) d :=
    (((ProbabilityTheory.hasDerivAt_gaussianQ (u d)).comp d hu).const_mul p).add
      (((ProbabilityTheory.hasDerivAt_gaussianQ (v d)).comp d hv).const_mul (1 - p))
  have hderiv_eq :
      p * (-ProbabilityTheory.gaussianPDFReal 0 1 (u d) * (-L / d ^ 2 - 1 / 2)) +
          (1 - p) * (-ProbabilityTheory.gaussianPDFReal 0 1 (v d) * (L / d ^ 2 - 1 / 2)) =
        mapAccuracyGapDeriv p d := by
    have h1p : 0 < 1 - p := sub_pos.2 hp1
    have h_exp_half : Real.exp (L / 2) = Real.sqrt ((1 - p) / p) :=
      exp_half_log_div h1p hp0
    have h_exp_neg_half : Real.exp (-L / 2) = Real.sqrt (p / (1 - p)) := by
      rw [show -L / 2 = Real.log (p / (1 - p)) / 2 by
        simp only [L, Real.log_div h1p.ne' hp0.ne', Real.log_div hp0.ne' h1p.ne']; ring]
      exact exp_half_log_div hp0 h1p
    have hp_sqrt : p * Real.sqrt ((1 - p) / p) = Real.sqrt (p * (1 - p)) := by
      nth_rw 1 [← Real.sqrt_sq hp0.le]
      rw [← Real.sqrt_mul (sq_nonneg p) ((1 - p) / p),
        show p ^ 2 * ((1 - p) / p) = p * (1 - p) by field_simp [hp0.ne']]
    have h1p_sqrt : (1 - p) * Real.sqrt (p / (1 - p)) = Real.sqrt (p * (1 - p)) := by
      nth_rw 1 [← Real.sqrt_sq h1p.le]
      rw [← Real.sqrt_mul (sq_nonneg (1 - p)) (p / (1 - p)),
        show (1 - p) ^ 2 * (p / (1 - p)) = p * (1 - p) by field_simp [h1p.ne']]
    have hφu : ProbabilityTheory.gaussianPDFReal 0 1 (u d) =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-d ^ 2 / 8 - L ^ 2 / (2 * d ^ 2)) * Real.sqrt ((1 - p) / p) := by
      rw [ProbabilityTheory.gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      have hexp_arg : -(u d) ^ 2 / 2 = (-d ^ 2 / 8 - L ^ 2 / (2 * d ^ 2)) + L / 2 := by
        dsimp only [u]; field_simp [hd.ne']; ring
      rw [hexp_arg, Real.exp_add, h_exp_half]; ring
    have hφv : ProbabilityTheory.gaussianPDFReal 0 1 (v d) =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-d ^ 2 / 8 - L ^ 2 / (2 * d ^ 2)) * Real.sqrt (p / (1 - p)) := by
      rw [ProbabilityTheory.gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      have hexp_arg : -(v d) ^ 2 / 2 = (-d ^ 2 / 8 - L ^ 2 / (2 * d ^ 2)) + (-L / 2) := by
        dsimp only [v]; field_simp [hd.ne']; ring
      rw [hexp_arg, Real.exp_add, h_exp_neg_half]; ring
    rw [hφu, hφv, mapAccuracyGapDeriv_def]
    calc p * (-((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-d ^ 2 / 8 - L ^ 2 / (2 * d ^ 2)) * Real.sqrt ((1 - p) / p)) *
            (-L / d ^ 2 - 1 / 2)) +
          (1 - p) * (-((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-d ^ 2 / 8 - L ^ 2 / (2 * d ^ 2)) * Real.sqrt (p / (1 - p))) *
            (L / d ^ 2 - 1 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-d ^ 2 / 8 - L ^ 2 / (2 * d ^ 2)) *
            ((p * Real.sqrt ((1 - p) / p)) * (L / d ^ 2 + 1 / 2) +
              ((1 - p) * Real.sqrt (p / (1 - p))) * (-L / d ^ 2 + 1 / 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-d ^ 2 / 8 - L ^ 2 / (2 * d ^ 2)) *
            (Real.sqrt (p * (1 - p)) * (L / d ^ 2 + 1 / 2) +
              Real.sqrt (p * (1 - p)) * (-L / d ^ 2 + 1 / 2)) := by rw [hp_sqrt, h1p_sqrt]
      _ = 1 / Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p)) *
            Real.exp (-d ^ 2 / 8 - L ^ 2 / (2 * d ^ 2)) := by ring
  have hev : g =ᶠ[𝓝 d] mapAccuracyOfGap p := by
    filter_upwards [Ioi_mem_nhds hd] with t ht
    exact (mapAccuracyOfGap_of_pos p ht).symm
  exact (hg.congr_of_eventuallyEq hev.symm).congr_deriv hderiv_eq

/-- Right continuity of `mapAccuracyOfGap p` at $d = 0$ when $0 < p < 1$. -/
theorem continuousWithinAt_mapAccuracyOfGap_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousWithinAt (mapAccuracyOfGap p) (Set.Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  change Tendsto (mapAccuracyOfGap p) (𝓝[>] 0) (𝓝 (mapAccuracyOfGap p 0))
  rw [mapAccuracyOfGap_zero]
  let L : ℝ := Real.log ((1 - p) / p)
  let g : ℝ → ℝ := fun d ↦
    p * ProbabilityTheory.gaussianQ ((1 / d) * L - d / 2) +
      (1 - p) * ProbabilityTheory.gaussianQ (-(1 / d) * L - d / 2)
  have hev : mapAccuracyOfGap p =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact mapAccuracyOfGap_of_pos p hd
  refine Tendsto.congr' hev.symm ?_
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hinv : Tendsto (fun d : ℝ ↦ 1 / d) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hhalf : Tendsto (fun d : ℝ ↦ d / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto.div_const 2
  rcases lt_trichotomy p (1 / 2) with hp_lt | rfl | hp_gt
  · have hratio : 1 < (1 - p) / p := (one_lt_div hp0).2 (by linarith)
    have hL : 0 < L := Real.log_pos hratio
    have ha0 : Tendsto (fun d : ℝ ↦ (1 / d) * L - d / 2) (𝓝[>] 0) atTop := by
      have hmul : Tendsto (fun d : ℝ ↦ (1 / d) * L - 1 / 2) (𝓝[>] 0) atTop :=
        (hinv.atTop_mul_const hL).atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono' _ ?_ hmul
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with d hd
      linarith [hd.2]
    have ha1 : Tendsto (fun d : ℝ ↦ -(1 / d) * L - d / 2) (𝓝[>] 0) atBot := by
      have hmul : Tendsto (fun d : ℝ ↦ -(1 / d) * L) (𝓝[>] 0) atBot := by
        simpa only [mul_neg, neg_mul] using hinv.atTop_mul_const_of_neg (neg_lt_zero.2 hL)
      refine tendsto_atBot_mono' _ ?_ hmul
      filter_upwards [self_mem_nhdsWithin] with d hd
      linarith [hd.out]
    have ht0 : Tendsto (fun d ↦ p * ProbabilityTheory.gaussianQ ((1 / d) * L - d / 2))
        (𝓝[>] 0) (𝓝 (p * 0)) :=
      tendsto_const_nhds.mul (ProbabilityTheory.tendsto_gaussianQ_atTop.comp ha0)
    have ht1 : Tendsto (fun d ↦ (1 - p) * ProbabilityTheory.gaussianQ (-(1 / d) * L - d / 2))
        (𝓝[>] 0) (𝓝 ((1 - p) * 1)) :=
      tendsto_const_nhds.mul (ProbabilityTheory.tendsto_gaussianQ_atBot.comp ha1)
    have hsum := ht0.add ht1
    simpa only [mul_zero, mul_one, zero_add, max_eq_right (by linarith : p ≤ 1 - p)] using hsum
  · have hhalf_neg : Tendsto (fun d : ℝ ↦ -d / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa [neg_div] using hhalf.neg
    have hQ : Tendsto (fun d ↦ ProbabilityTheory.gaussianQ (-d / 2)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      simpa [Function.comp_def, ProbabilityTheory.gaussianQ_zero] using
        (ProbabilityTheory.continuous_gaussianQ.tendsto 0).comp hhalf_neg
    have ht : Tendsto (fun d ↦
        (1 / 2 : ℝ) * ProbabilityTheory.gaussianQ (-d / 2) +
          (1 - 1 / 2 : ℝ) * ProbabilityTheory.gaussianQ (-d / 2))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * (1 / 2) + (1 - 1 / 2 : ℝ) * (1 / 2))) :=
      (tendsto_const_nhds.mul hQ).add (tendsto_const_nhds.mul hQ)
    have hsimp : g = fun d ↦
        (1 / 2 : ℝ) * ProbabilityTheory.gaussianQ (-d / 2) +
          (1 - 1 / 2 : ℝ) * ProbabilityTheory.gaussianQ (-d / 2) := by
      ext d
      simp only [g, L, show (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 by norm_num, Real.log_one,
        mul_zero, zero_sub, neg_div]
    have hlim : (1 / 2 : ℝ) * (1 / 2) + (1 - 1 / 2) * (1 / 2) = max (1 / 2) (1 - 1 / 2) := by
      norm_num
    rw [hsimp, ← hlim]
    exact ht
  · have hratio : (1 - p) / p < 1 := (div_lt_one hp0).2 (by linarith)
    have hL : L < 0 := Real.log_neg (div_pos h1p hp0) hratio
    have ha0 : Tendsto (fun d : ℝ ↦ (1 / d) * L - d / 2) (𝓝[>] 0) atBot := by
      have hmul : Tendsto (fun d : ℝ ↦ (1 / d) * L) (𝓝[>] 0) atBot :=
        hinv.atTop_mul_const_of_neg hL
      refine tendsto_atBot_mono' _ ?_ hmul
      filter_upwards [self_mem_nhdsWithin] with d hd
      linarith [hd.out]
    have ha1 : Tendsto (fun d : ℝ ↦ -(1 / d) * L - d / 2) (𝓝[>] 0) atTop := by
      have hmul : Tendsto (fun d : ℝ ↦ -(1 / d) * L - 1 / 2) (𝓝[>] 0) atTop := by
        have h1 : Tendsto (fun d : ℝ ↦ -(1 / d) * L) (𝓝[>] 0) atTop := by
          simpa only [neg_mul, mul_neg] using hinv.atTop_mul_const (neg_pos.2 hL)
        exact h1.atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono' _ ?_ hmul
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with d hd
      linarith [hd.2]
    have ht0 : Tendsto (fun d ↦ p * ProbabilityTheory.gaussianQ ((1 / d) * L - d / 2))
        (𝓝[>] 0) (𝓝 (p * 1)) :=
      tendsto_const_nhds.mul (ProbabilityTheory.tendsto_gaussianQ_atBot.comp ha0)
    have ht1 : Tendsto (fun d ↦ (1 - p) * ProbabilityTheory.gaussianQ (-(1 / d) * L - d / 2))
        (𝓝[>] 0) (𝓝 ((1 - p) * 0)) :=
      tendsto_const_nhds.mul (ProbabilityTheory.tendsto_gaussianQ_atTop.comp ha1)
    have hsum := ht0.add ht1
    simpa only [mul_one, mul_zero, add_zero, max_eq_left (by linarith : 1 - p ≤ p)] using hsum

/-- Continuity of `mapAccuracyOfGap p` on $[0, \infty)$ when $0 < p < 1$. -/
theorem continuousOn_mapAccuracyOfGap_Ici {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousOn (mapAccuracyOfGap p) (Set.Ici 0) := by
  intro d hd
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · exact continuousWithinAt_mapAccuracyOfGap_zero hp0 hp1
  · exact (hasDerivAt_mapAccuracyOfGap hp0 hp1 hd_pos).continuousAt.continuousWithinAt

/-- **Strict monotonicity of `mapAccuracyOfGap p`** on $[0, \infty)$ for $0 < p < 1$. -/
theorem strictMonoOn_mapAccuracyOfGap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (mapAccuracyOfGap p) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuousOn_mapAccuracyOfGap_Ici hp0 hp1) fun d hd ↦ ?_
  rw [interior_Ici, mem_Ioi] at hd
  rw [(hasDerivAt_mapAccuracyOfGap hp0 hp1 hd).deriv]
  exact mapAccuracyGapDeriv_pos hp0 hp1 d

end ClosedFormAndDerivative

/-! ### Optimization Reduction Over Feasible Shifts -/

section OptimizationReduction

/-- Order equivalence between `mapAccuracyOfGap p` at shifted normalized gaps and reverse ordering
of $\beta_0 + \beta_1$ on `feasibleShifts`. -/
theorem mapAccuracyOfGap_shifted_le_iff {μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) {β β' : ℝ × ℝ} (hβ : β ∈ feasibleShifts μ₀ μ₁ p D)
    (hβ' : β' ∈ feasibleShifts μ₀ μ₁ p D) :
    mapAccuracyOfGap p (normGap (μ₀ + β.1) (μ₁ - β.2) σ) ≤
        mapAccuracyOfGap p (normGap (μ₀ + β'.1) (μ₁ - β'.2) σ) ↔
      β'.1 + β'.2 ≤ β.1 + β.2 := by
  have hd : 0 ≤ normGap (μ₀ + β.1) (μ₁ - β.2) σ :=
    normGap_nonneg ((mem_feasibleShifts _ _ _ _ _ _).1 hβ).2.2.2 hσ
  have hd' : 0 ≤ normGap (μ₀ + β'.1) (μ₁ - β'.2) σ :=
    normGap_nonneg ((mem_feasibleShifts _ _ _ _ _ _).1 hβ').2.2.2 hσ
  rw [(strictMonoOn_mapAccuracyOfGap hp0 hp1).le_iff_le hd hd', normGap_shifted, normGap_shifted,
    div_le_div_iff_of_pos_right hσ]
  constructor <;> intro h <;> linarith

/-- Equivalence between comparing `bayesOptAccuracy` and comparing `normGap` on
`feasibleShifts`. -/
theorem bayesOptAccuracy_shifted_le_iff {μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) {β β' : ℝ × ℝ} (hβ : β ∈ feasibleShifts μ₀ μ₁ p D)
    (hβ' : β' ∈ feasibleShifts μ₀ μ₁ p D) :
    bayesOptAccuracy p (μ₀ + β.1) (μ₁ - β.2) σ hp0.le hp1.le ≤
        bayesOptAccuracy p (μ₀ + β'.1) (μ₁ - β'.2) σ hp0.le hp1.le ↔
      normGap (μ₀ + β.1) (μ₁ - β.2) σ ≤ normGap (μ₀ + β'.1) (μ₁ - β'.2) σ := by
  have hμ : μ₀ + β.1 ≤ μ₁ - β.2 := ((mem_feasibleShifts _ _ _ _ _ _).1 hβ).2.2.2
  have hμ' : μ₀ + β'.1 ≤ μ₁ - β'.2 := ((mem_feasibleShifts _ _ _ _ _ _).1 hβ').2.2.2
  rw [bayesOptAccuracy_eq_mapAccuracyOfGap hp0 hp1 hσ hμ,
    bayesOptAccuracy_eq_mapAccuracyOfGap hp0 hp1 hσ hμ']
  exact (strictMonoOn_mapAccuracyOfGap hp0 hp1).le_iff_le
    (normGap_nonneg hμ hσ) (normGap_nonneg hμ' hσ)

/-- Equivalence between comparing `bayesOptAccuracy` and reverse ordering of $\beta_0 + \beta_1$
on `feasibleShifts`. -/
theorem bayesOptAccuracy_shifted_le_iff_add {μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) {β β' : ℝ × ℝ} (hβ : β ∈ feasibleShifts μ₀ μ₁ p D)
    (hβ' : β' ∈ feasibleShifts μ₀ μ₁ p D) :
    bayesOptAccuracy p (μ₀ + β.1) (μ₁ - β.2) σ hp0.le hp1.le ≤
        bayesOptAccuracy p (μ₀ + β'.1) (μ₁ - β'.2) σ hp0.le hp1.le ↔
      β'.1 + β'.2 ≤ β.1 + β.2 := by
  rw [bayesOptAccuracy_shifted_le_iff hp0 hp1 hσ hβ hβ', normGap_shifted, normGap_shifted,
    div_le_div_iff_of_pos_right hσ]
  constructor <;> intro h <;> linarith

/-- **Minimization reduction**: minimizing MAP optimal accuracy over `feasibleShifts` is
equivalent to maximizing $\beta_0 + \beta_1$ over `feasibleShifts`. -/
theorem isMinOn_bayesOptAccuracy_iff_isMaxOn_add {μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) {β : ℝ × ℝ} (hβ : β ∈ feasibleShifts μ₀ μ₁ p D) :
    IsMinOn (fun x : ℝ × ℝ ↦ bayesOptAccuracy p (μ₀ + x.1) (μ₁ - x.2) σ hp0.le hp1.le)
        (feasibleShifts μ₀ μ₁ p D) β ↔
      IsMaxOn (fun x : ℝ × ℝ ↦ x.1 + x.2) (feasibleShifts μ₀ μ₁ p D) β := by
  constructor <;> intro h β' hβ'
  · exact (bayesOptAccuracy_shifted_le_iff_add hp0 hp1 hσ hβ hβ').1 (h hβ')
  · exact (bayesOptAccuracy_shifted_le_iff_add hp0 hp1 hσ hβ hβ').2 (h hβ')

/-- Minimizing MAP optimal accuracy over `feasibleShifts` is equivalent to minimizing the
normalized gap `normGap` over `feasibleShifts`. -/
theorem isMinOn_bayesOptAccuracy_iff_isMinOn_normGap {μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) {β : ℝ × ℝ} (hβ : β ∈ feasibleShifts μ₀ μ₁ p D) :
    IsMinOn (fun x : ℝ × ℝ ↦ bayesOptAccuracy p (μ₀ + x.1) (μ₁ - x.2) σ hp0.le hp1.le)
        (feasibleShifts μ₀ μ₁ p D) β ↔
      IsMinOn (fun x : ℝ × ℝ ↦ normGap (μ₀ + x.1) (μ₁ - x.2) σ)
        (feasibleShifts μ₀ μ₁ p D) β := by
  constructor <;> intro h β' hβ'
  · exact (bayesOptAccuracy_shifted_le_iff hp0 hp1 hσ hβ hβ').1 (h hβ')
  · exact (bayesOptAccuracy_shifted_le_iff hp0 hp1 hσ hβ hβ').2 (h hβ')

private lemma feasible_add_sq_le {μ₀ μ₁ p D : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {β₀ β₁ : ℝ} (hβ : (β₀, β₁) ∈ feasibleShifts μ₀ μ₁ p D) :
    (β₀ + β₁) ^ 2 ≤ D / (p * (1 - p)) := by
  have hdist := ((mem_feasibleShifts _ _ _ _ _ _).1 hβ).1
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hp1p : 0 < p * (1 - p) := mul_pos hp0 h1p
  have hcs : p * (1 - p) * (β₀ + β₁) ^ 2 ≤ (1 - p) * β₀ ^ 2 + p * β₁ ^ 2 := by
    have hid : (1 - p) * β₀ ^ 2 + p * β₁ ^ 2 - p * (1 - p) * (β₀ + β₁) ^ 2 =
        ((1 - p) * β₀ - p * β₁) ^ 2 := by ring
    nlinarith [sq_nonneg ((1 - p) * β₀ - p * β₁)]
  exact (le_div_iff₀ hp1p).2 (by linarith)

/-- **Regime 1 MAP accuracy optimality**: when $0 \le D \le p(1 - p)(\mu_1 - \mu_0)^2$, the
unique minimizer of `bayesOptAccuracy` over `feasibleShifts` is
$(\sqrt{\frac{p}{1 - p} D}, \sqrt{\frac{1 - p}{p} D})$, attaining optimal accuracy
`mapAccuracyOfGap p ((μ₁ - μ₀ - √(D / (p * (1 - p)))) / σ)`. -/
theorem bayesOptAccuracy_regime1 {μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hμ : μ₀ ≤ μ₁) (hσ : 0 < σ) (hD0 : 0 ≤ D)
    (hD1 : D ≤ p * (1 - p) * (μ₁ - μ₀) ^ 2) :
    let β₀star := Real.sqrt (p / (1 - p) * D)
    let β₁star := Real.sqrt ((1 - p) / p * D)
    (β₀star, β₁star) ∈ feasibleShifts μ₀ μ₁ p D ∧
      (∀ β ∈ feasibleShifts μ₀ μ₁ p D,
        bayesOptAccuracy p (μ₀ + β₀star) (μ₁ - β₁star) σ hp0.le hp1.le ≤
          bayesOptAccuracy p (μ₀ + β.1) (μ₁ - β.2) σ hp0.le hp1.le) ∧
      bayesOptAccuracy p (μ₀ + β₀star) (μ₁ - β₁star) σ hp0.le hp1.le =
        mapAccuracyOfGap p (((μ₁ - μ₀) - Real.sqrt (D / (p * (1 - p)))) / σ) ∧
      (∀ β ∈ feasibleShifts μ₀ μ₁ p D,
        bayesOptAccuracy p (μ₀ + β.1) (μ₁ - β.2) σ hp0.le hp1.le =
            bayesOptAccuracy p (μ₀ + β₀star) (μ₁ - β₁star) σ hp0.le hp1.le →
          β = (β₀star, β₁star)) := by
  intro β₀star β₁star
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hp1p : 0 < p * (1 - p) := mul_pos hp0 h1p
  have hsum_star : β₀star + β₁star = Real.sqrt (D / (p * (1 - p))) := by
    have h0 : β₀star = p * Real.sqrt (D / (p * (1 - p))) := by
      dsimp only [β₀star]
      rw [show p / (1 - p) * D = p ^ 2 * (D / (p * (1 - p))) by
          field_simp [hp0.ne', h1p.ne'],
        Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp0.le]
    have h1 : β₁star = (1 - p) * Real.sqrt (D / (p * (1 - p))) := by
      dsimp only [β₁star]
      rw [show (1 - p) / p * D = (1 - p) ^ 2 * (D / (p * (1 - p))) by
          field_simp [hp0.ne', h1p.ne'],
        Real.sqrt_mul (sq_nonneg (1 - p)), Real.sqrt_sq h1p.le]
    rw [h0, h1]
    ring
  have hdist_star : (1 - p) * β₀star ^ 2 + p * β₁star ^ 2 = D := by
    dsimp only [β₀star, β₁star]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hp0.ne', h1p.ne']
    ring
  have horder_star : μ₀ + β₀star ≤ μ₁ - β₁star := by
    have hsq_le : D / (p * (1 - p)) ≤ (μ₁ - μ₀) ^ 2 := (div_le_iff₀ hp1p).2 (by linarith)
    have hrt : Real.sqrt (D / (p * (1 - p))) ≤ μ₁ - μ₀ :=
      (Real.sqrt_le_iff.2 ⟨sub_nonneg.2 hμ, hsq_le⟩)
    linarith
  have hmem_star : (β₀star, β₁star) ∈ feasibleShifts μ₀ μ₁ p D := by
    rw [mem_feasibleShifts]
    exact ⟨hdist_star.le, Real.sqrt_nonneg _, Real.sqrt_nonneg _, horder_star⟩
  have hmax : ∀ β ∈ feasibleShifts μ₀ μ₁ p D, β.1 + β.2 ≤ β₀star + β₁star := by
    intro β hβ
    rw [hsum_star]
    exact Real.le_sqrt_of_sq_le (feasible_add_sq_le hp0 hp1 hβ)
  have hopt :
      ∀ β ∈ feasibleShifts μ₀ μ₁ p D,
        bayesOptAccuracy p (μ₀ + β₀star) (μ₁ - β₁star) σ hp0.le hp1.le ≤
          bayesOptAccuracy p (μ₀ + β.1) (μ₁ - β.2) σ hp0.le hp1.le := fun β hβ ↦
    (bayesOptAccuracy_shifted_le_iff_add hp0 hp1 hσ hmem_star hβ).2 (hmax β hβ)
  have hval :
      bayesOptAccuracy p (μ₀ + β₀star) (μ₁ - β₁star) σ hp0.le hp1.le =
        mapAccuracyOfGap p (((μ₁ - μ₀) - Real.sqrt (D / (p * (1 - p)))) / σ) := by
    rw [bayesOptAccuracy_eq_mapAccuracyOfGap hp0 hp1 hσ horder_star, normGap_shifted, hsum_star]
  refine ⟨hmem_star, hopt, hval, ?_⟩
  intro β hβ heq
  have hadd_eq : β.1 + β.2 = β₀star + β₁star := by
    have h1 : β.1 + β.2 ≤ β₀star + β₁star := hmax β hβ
    have h2 : β₀star + β₁star ≤ β.1 + β.2 :=
      (bayesOptAccuracy_shifted_le_iff_add hp0 hp1 hσ hβ hmem_star).1 heq.le
    linarith
  have hcs_zero : ((1 - p) * β.1 - p * β.2) ^ 2 = 0 := by
    have hid : (1 - p) * β.1 ^ 2 + p * β.2 ^ 2 - p * (1 - p) * (β.1 + β.2) ^ 2 =
        ((1 - p) * β.1 - p * β.2) ^ 2 := by ring
    have hdist := ((mem_feasibleShifts _ _ _ _ _ _).1 hβ).1
    have hsq_val : (β.1 + β.2) ^ 2 = D / (p * (1 - p)) := by
      rw [hadd_eq, hsum_star, Real.sq_sqrt (div_nonneg hD0 hp1p.le)]
    have hp1p_eq : p * (1 - p) * (β.1 + β.2) ^ 2 = D := by
      rw [hsq_val]
      field_simp [hp1p.ne']
    nlinarith [sq_nonneg ((1 - p) * β.1 - p * β.2)]
  have hlin : (1 - p) * β.1 = p * β.2 := by
    nlinarith [sq_eq_zero_iff.1 hcs_zero]
  have hβ1_eq : β.1 = p * (β.1 + β.2) := by linarith
  have hβ2_eq : β.2 = (1 - p) * (β.1 + β.2) := by linarith
  have h0_star : β₀star = p * Real.sqrt (D / (p * (1 - p))) := by
    dsimp only [β₀star]
    rw [show p / (1 - p) * D = p ^ 2 * (D / (p * (1 - p))) by field_simp [hp0.ne', h1p.ne'],
      Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp0.le]
  have h1_star : β₁star = (1 - p) * Real.sqrt (D / (p * (1 - p))) := by
    dsimp only [β₁star]
    rw [show (1 - p) / p * D = (1 - p) ^ 2 * (D / (p * (1 - p))) by field_simp [hp0.ne', h1p.ne'],
      Real.sqrt_mul (sq_nonneg (1 - p)), Real.sqrt_sq h1p.le]
  ext
  · rw [hβ1_eq, hadd_eq, hsum_star, ← h0_star]
  · rw [hβ2_eq, hadd_eq, hsum_star, ← h1_star]

/-- **Regime 2 MAP accuracy optimality**: when $D > p(1 - p)(\mu_1 - \mu_0)^2$, the midpoint
shifts $(p(\mu_1 - \mu_0), (1 - p)(\mu_1 - \mu_0))$ lie in `feasibleShifts` and achieve the
global minimum accuracy $\max(p, 1 - p)$ (trivial guessing). -/
theorem bayesOptAccuracy_regime2 {μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hμ : μ₀ ≤ μ₁) (hσ : 0 < σ) (hD : p * (1 - p) * (μ₁ - μ₀) ^ 2 < D) :
    let β₀mid := p * (μ₁ - μ₀)
    let β₁mid := (1 - p) * (μ₁ - μ₀)
    (β₀mid, β₁mid) ∈ feasibleShifts μ₀ μ₁ p D ∧
      (∀ β ∈ feasibleShifts μ₀ μ₁ p D,
        bayesOptAccuracy p (μ₀ + β₀mid) (μ₁ - β₁mid) σ hp0.le hp1.le ≤
          bayesOptAccuracy p (μ₀ + β.1) (μ₁ - β.2) σ hp0.le hp1.le) ∧
      bayesOptAccuracy p (μ₀ + β₀mid) (μ₁ - β₁mid) σ hp0.le hp1.le = max p (1 - p) := by
  intro β₀mid β₁mid
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hΔ : 0 ≤ μ₁ - μ₀ := sub_nonneg.2 hμ
  have hdist : (1 - p) * β₀mid ^ 2 + p * β₁mid ^ 2 ≤ D := by
    dsimp only [β₀mid, β₁mid]
    linarith [show (1 - p) * (p * (μ₁ - μ₀)) ^ 2 + p * ((1 - p) * (μ₁ - μ₀)) ^ 2 =
      p * (1 - p) * (μ₁ - μ₀) ^ 2 by ring]
  have horder : μ₀ + β₀mid ≤ μ₁ - β₁mid := by
    dsimp only [β₀mid, β₁mid]
    linarith
  have hmem : (β₀mid, β₁mid) ∈ feasibleShifts μ₀ μ₁ p D := by
    rw [mem_feasibleShifts]
    exact ⟨hdist, mul_nonneg hp0.le hΔ, mul_nonneg h1p.le hΔ, horder⟩
  have hmax : ∀ β ∈ feasibleShifts μ₀ μ₁ p D, β.1 + β.2 ≤ β₀mid + β₁mid := by
    intro β hβ
    have hord := ((mem_feasibleShifts _ _ _ _ _ _).1 hβ).2.2.2
    dsimp only [β₀mid, β₁mid]
    linarith
  have hopt :
      ∀ β ∈ feasibleShifts μ₀ μ₁ p D,
        bayesOptAccuracy p (μ₀ + β₀mid) (μ₁ - β₁mid) σ hp0.le hp1.le ≤
          bayesOptAccuracy p (μ₀ + β.1) (μ₁ - β.2) σ hp0.le hp1.le := fun β hβ ↦
    (bayesOptAccuracy_shifted_le_iff_add hp0 hp1 hσ hmem hβ).2 (hmax β hβ)
  have hval : bayesOptAccuracy p (μ₀ + β₀mid) (μ₁ - β₁mid) σ hp0.le hp1.le = max p (1 - p) := by
    rw [bayesOptAccuracy_eq_mapAccuracyOfGap hp0 hp1 hσ horder, normGap_shifted]
    have hgap0 : ((μ₁ - μ₀) - (β₀mid + β₁mid)) / σ = 0 := by
      dsimp only [β₀mid, β₁mid]
      rw [show μ₁ - μ₀ - (p * (μ₁ - μ₀) + (1 - p) * (μ₁ - μ₀)) = 0 by ring, zero_div]
    rw [hgap0, mapAccuracyOfGap_zero]
  exact ⟨hmem, hopt, hval⟩

end OptimizationReduction

/-! ### Source Erratum Counterexample and Synthetic Non-Vacuity Witness -/

section ErratumAndWitness

/-- Literal expression for MAP accuracy printed in the source paper, whose `Q`-function arguments
have inverted signs relative to the true MAP accuracy. -/
noncomputable def paperMapAccuracyExpr (p μ₀' μ₁' σ : ℝ) : ℝ :=
  p * ProbabilityTheory.gaussianQ
    ((σ / (μ₀' - μ₁')) * Real.log ((1 - p) / p) - (μ₀' - μ₁') / (2 * σ)) +
  (1 - p) * ProbabilityTheory.gaussianQ
    (-(σ / (μ₀' - μ₁')) * Real.log ((1 - p) / p) - (μ₀' - μ₁') / (2 * σ))

/-- Definitional unfolding of `paperMapAccuracyExpr`. -/
theorem paperMapAccuracyExpr_def (p μ₀' μ₁' σ : ℝ) :
    paperMapAccuracyExpr p μ₀' μ₁' σ =
      p * ProbabilityTheory.gaussianQ
        ((σ / (μ₀' - μ₁')) * Real.log ((1 - p) / p) - (μ₀' - μ₁') / (2 * σ)) +
      (1 - p) * ProbabilityTheory.gaussianQ
        (-(σ / (μ₀' - μ₁')) * Real.log ((1 - p) / p) - (μ₀' - μ₁') / (2 * σ)) :=
  (rfl)

/-- For $\mu_0' < \mu_1'$ and $\sigma > 0$, `paperMapAccuracyExpr` equals
$1 - \mathrm{mapAccuracyOfGap}\;p\;(\mathrm{normGap}\;\mu_0'\;\mu_1'\;\sigma)$, i.e., it computes
the complement of `mapAccuracyOfGap` (which is the misclassification probability for
$0 < p < 1$). -/
theorem paperMapAccuracyExpr_eq_one_sub_mapAccuracyOfGap {p μ₀' μ₁' σ : ℝ} (hσ : 0 < σ)
    (hμ : μ₀' < μ₁') :
    paperMapAccuracyExpr p μ₀' μ₁' σ = 1 - mapAccuracyOfGap p (normGap μ₀' μ₁' σ) := by
  have hd : 0 < normGap μ₀' μ₁' σ := normGap_pos hμ hσ
  rw [paperMapAccuracyExpr_def, mapAccuracyOfGap_of_pos p hd, normGap_def]
  have hμne : μ₀' - μ₁' ≠ 0 := sub_ne_zero.2 hμ.ne
  have hμne' : μ₁' - μ₀' ≠ 0 := sub_ne_zero.2 hμ.ne'
  have hσne : σ ≠ 0 := hσ.ne'
  have ha0 :
      (σ / (μ₀' - μ₁')) * Real.log ((1 - p) / p) - (μ₀' - μ₁') / (2 * σ) =
        -(1 / ((μ₁' - μ₀') / σ) * Real.log ((1 - p) / p) - ((μ₁' - μ₀') / σ) / 2) := by
    field_simp [hσne, hμne, hμne']
    ring
  have ha1 :
      -(σ / (μ₀' - μ₁')) * Real.log ((1 - p) / p) - (μ₀' - μ₁') / (2 * σ) =
        -(-(1 / ((μ₁' - μ₀') / σ)) * Real.log ((1 - p) / p) - ((μ₁' - μ₀') / σ) / 2) := by
    field_simp [hσne, hμne, hμne']
    ring
  rw [ha0, ha1, ProbabilityTheory.gaussianQ_neg, ProbabilityTheory.gaussianQ_neg]
  ring

/-- `paperMapAccuracyExpr` equals the error probability $\Pr(\hat{C} \ne C)$ of the MAP threshold
classifier when $\mu_0' < \mu_1'$, $0 < p < 1$, and $\sigma > 0$. -/
theorem paperMapAccuracyExpr_eq_error_prob {p μ₀' μ₁' σ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hμ : μ₀' < μ₁') :
    paperMapAccuracyExpr p μ₀' μ₁' σ =
      (binaryClassMeasure p hp0.le hp1.le ⊗ₘ gaussianBinaryKernel μ₀' μ₁' σ).real
        {ω : Fin 2 × ℝ | mapClassifier (mapThreshold p μ₀' μ₁' σ) ω.2 ≠ ω.1} := by
  rw [paperMapAccuracyExpr_eq_one_sub_mapAccuracyOfGap hσ hμ,
    ← classifierAccuracy_mapClassifier_eq_mapAccuracyOfGap hp0 hp1 hσ hμ, classifierAccuracy_def]
  have hs : MeasurableSet {ω : Fin 2 × ℝ | mapClassifier (mapThreshold p μ₀' μ₁' σ) ω.2 = ω.1} :=
    classifier_correct_measurableSet (measurable_mapClassifier _)
  have hcompl :
      {ω : Fin 2 × ℝ | mapClassifier (mapThreshold p μ₀' μ₁' σ) ω.2 = ω.1}ᶜ =
        {ω : Fin 2 × ℝ | mapClassifier (mapThreshold p μ₀' μ₁' σ) ω.2 ≠ ω.1} := by
    ext ω; simp
  have htot := measureReal_add_measureReal_compl
    (μ := binaryClassMeasure p hp0.le hp1.le ⊗ₘ gaussianBinaryKernel μ₀' μ₁' σ) hs
  rw [hcompl] at htot
  have huniv :
      (binaryClassMeasure p hp0.le hp1.le ⊗ₘ gaussianBinaryKernel μ₀' μ₁' σ).real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  linarith

/-- **Concrete erratum counterexample**: at $p = 1/2$, $\mu_0' = -1$, $\mu_1' = 1$, $\sigma = 1$,
`paperMapAccuracyExpr` evaluates strictly below $1/2$ while the true MAP classifier accuracy
is strictly above $1/2$, so the two cannot be equal. -/
theorem paperMapAccuracyExpr_lt_half_lt_true_accuracy :
    let hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    paperMapAccuracyExpr (1 / 2) (-1) 1 1 < 1 / 2 ∧
      1 / 2 < classifierAccuracy (1 / 2) (-1) 1 1 hp0 hp1
        (mapClassifier (mapThreshold (1 / 2) (-1) 1 1)) ∧
      paperMapAccuracyExpr (1 / 2) (-1) 1 1 ≠
        classifierAccuracy (1 / 2) (-1) 1 1 hp0 hp1
          (mapClassifier (mapThreshold (1 / 2) (-1) 1 1)) := by
  have hp0' : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1' : (1 / 2 : ℝ) < 1 := by norm_num
  have hσ' : (0 : ℝ) < 1 := by norm_num
  have hμ' : (-1 : ℝ) < 1 := by norm_num
  have htrue :
      classifierAccuracy (1 / 2) (-1) 1 1 hp0'.le hp1'.le
          (mapClassifier (mapThreshold (1 / 2) (-1) 1 1)) =
        ProbabilityTheory.gaussianQ (-1) := by
    rw [classifierAccuracy_mapClassifier_eq_mapAccuracyOfGap hp0' hp1' hσ' hμ']
    have hnorm : normGap (-1) 1 1 = 2 := by
      rw [normGap_def]
      norm_num
    rw [hnorm, mapAccuracyOfGap_half (by norm_num)]
    norm_num
  have hpaper : paperMapAccuracyExpr (1 / 2) (-1) 1 1 = ProbabilityTheory.gaussianQ 1 := by
    rw [paperMapAccuracyExpr_eq_one_sub_mapAccuracyOfGap hσ' hμ']
    have hnorm : normGap (-1) 1 1 = 2 := by
      rw [normGap_def]
      norm_num
    rw [hnorm, mapAccuracyOfGap_half (by norm_num),
      show (-2 / 2 : ℝ) = -(1 : ℝ) by norm_num, ProbabilityTheory.gaussianQ_neg]
    ring
  have hlt : ProbabilityTheory.gaussianQ 1 < 1 / 2 := by
    rw [← ProbabilityTheory.gaussianQ_zero]
    exact ProbabilityTheory.strictAnti_gaussianQ zero_lt_one
  have hgt : 1 / 2 < ProbabilityTheory.gaussianQ (-1) := by
    rw [← ProbabilityTheory.gaussianQ_zero]
    exact ProbabilityTheory.strictAnti_gaussianQ (by norm_num)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Degenerate-mean singularity counterexample**: at $p = 3/4$, $\mu_0' = \mu_1' = 0$,
$\sigma = 1$, `paperMapAccuracyExpr` evaluates via division by zero to $1/2$, whereas the true
Bayes-optimal accuracy is $3/4$. -/
theorem paperMapAccuracyExpr_eq_means_singularity :
    let hp0 : (0 : ℝ) ≤ 3 / 4 := by norm_num
    let hp1 : (3 / 4 : ℝ) ≤ 1 := by norm_num
    paperMapAccuracyExpr (3 / 4) 0 0 1 = 1 / 2 ∧
      bayesOptAccuracy (3 / 4) 0 0 1 hp0 hp1 = 3 / 4 ∧
      paperMapAccuracyExpr (3 / 4) 0 0 1 ≠ bayesOptAccuracy (3 / 4) 0 0 1 hp0 hp1 := by
  have hp0' : (0 : ℝ) < 3 / 4 := by norm_num
  have hp1' : (3 / 4 : ℝ) < 1 := by norm_num
  have hpaper : paperMapAccuracyExpr (3 / 4) 0 0 1 = 1 / 2 := by
    rw [paperMapAccuracyExpr_def]
    simp only [sub_self, div_zero, zero_mul, zero_div, sub_zero, ProbabilityTheory.gaussianQ_zero]
    norm_num
  have htrue : bayesOptAccuracy (3 / 4) 0 0 1 hp0'.le hp1'.le = 3 / 4 := by
    rw [bayesOptAccuracy_eq_mapAccuracyOfGap hp0' hp1' zero_lt_one le_rfl,
      show normGap 0 0 1 = 0 by simp [normGap_def], mapAccuracyOfGap_zero]
    norm_num
  exact ⟨hpaper, htrue, by linarith⟩

/-- **Non-vacuity synthetic Gaussian witness**: on $\tilde{p} = 1/2$, $\mu_0 = -3$, $\mu_1 = 3$,
$\sigma = 1$, $D = 2$, the Regime-1 solution $(\sqrt{2}, \sqrt{2})$ is feasible, satisfies
$0 < \mathrm{normGap}$, and strictly reduces `bayesOptAccuracy` below the unprivatized baseline
while remaining strictly above $1/2$. -/
theorem mapAccuracy_synthetic_witness :
    let hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    (Real.sqrt 2, Real.sqrt 2) ∈ feasibleShifts (-3) 3 (1 / 2) 2 ∧
      1 / 2 < bayesOptAccuracy (1 / 2) (-3 + Real.sqrt 2) (3 - Real.sqrt 2) 1 hp0 hp1 ∧
      bayesOptAccuracy (1 / 2) (-3 + Real.sqrt 2) (3 - Real.sqrt 2) 1 hp0 hp1 <
        bayesOptAccuracy (1 / 2) (-3) 3 1 hp0 hp1 := by
  have hp0' : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1' : (1 / 2 : ℝ) < 1 := by norm_num
  have hσ' : (0 : ℝ) < 1 := by norm_num
  have hs2 : Real.sqrt 2 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hmem : (Real.sqrt 2, Real.sqrt 2) ∈ feasibleShifts (-3) 3 (1 / 2) 2 := by
    rw [mem_feasibleShifts]
    refine ⟨?_, Real.sqrt_nonneg _, Real.sqrt_nonneg _, by linarith⟩
    rw [Real.sq_sqrt zero_le_two]
    norm_num
  have hgap1 : 0 < normGap (-3 + Real.sqrt 2) (3 - Real.sqrt 2) 1 := by
    rw [normGap_def]
    linarith
  have hgap_lt : normGap (-3 + Real.sqrt 2) (3 - Real.sqrt 2) 1 < normGap (-3) 3 1 := by
    rw [normGap_def, normGap_def]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
    linarith
  have hacc1 :
      bayesOptAccuracy (1 / 2) (-3 + Real.sqrt 2) (3 - Real.sqrt 2) 1 hp0'.le hp1'.le =
        mapAccuracyOfGap (1 / 2) (normGap (-3 + Real.sqrt 2) (3 - Real.sqrt 2) 1) :=
    bayesOptAccuracy_eq_mapAccuracyOfGap hp0' hp1' hσ' (by linarith)
  have hacc0 :
      bayesOptAccuracy (1 / 2) (-3) 3 1 hp0'.le hp1'.le =
        mapAccuracyOfGap (1 / 2) (normGap (-3) 3 1) :=
    bayesOptAccuracy_eq_mapAccuracyOfGap hp0' hp1' hσ' (by norm_num)
  have hmono := strictMonoOn_mapAccuracyOfGap hp0' hp1'
  have hgt_half :
      1 / 2 < mapAccuracyOfGap (1 / 2) (normGap (-3 + Real.sqrt 2) (3 - Real.sqrt 2) 1) := by
    have h0 : mapAccuracyOfGap (1 / 2) 0 = 1 / 2 := by
      rw [mapAccuracyOfGap_zero]
      norm_num
    nth_rw 1 [← h0]
    exact hmono (by simp) hgap1.le hgap1
  have hlt_orig :
      mapAccuracyOfGap (1 / 2) (normGap (-3 + Real.sqrt 2) (3 - Real.sqrt 2) 1) <
        mapAccuracyOfGap (1 / 2) (normGap (-3) 3 1) :=
    hmono hgap1.le (normGap_nonneg (by norm_num) hσ') hgap_lt
  exact ⟨hmem, by linarith, by linarith⟩

end ErratumAndWitness

end Papers.arxiv_1904_01147
