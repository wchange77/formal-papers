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

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.Renyi.SibsonLeakage
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Binary Gaussian Data Setup and Affine Privatization Channels

This module formalizes the theoretical binary Gaussian data setup, data-dependent affine
transformation, noisy affine extension, and distortion-feasible sets from Sections 4.A--4.C and
4.F.2 of Tianrui Xiao and Ashish Khisti,
*Maximal Information Leakage based Privacy Preserving Data Disclosure Mechanisms*
(`arXiv:1904.01147v1`).

All objects are constructed on canonical upstream carriers: `ProbabilityTheory.binaryPrior` for
the binary prior over $C \in \mathrm{Fin}\,2$, `ProbabilityTheory.gaussianReal` and
`ProbabilityTheory.gaussianPDF` for the equal-variance Gaussian conditionals, and
`ProbabilityTheory.gaussianQ` for upper-tail evaluations.

## Main declarations

* `Papers.arxiv_1904_01147.binaryClassPMF`,
  `Papers.arxiv_1904_01147.binaryClassMeasure`: binary prior distribution $P(C = 0) = \tilde{p}$,
  $P(C = 1) = 1 - \tilde{p}$ built on `ProbabilityTheory.binaryPrior`.
* `Papers.arxiv_1904_01147.gaussianVar`,
  `Papers.arxiv_1904_01147.gaussianBinaryKernel`,
  `Papers.arxiv_1904_01147.gaussianBinaryPDF`: equal-variance Gaussian channel
  $p(X \mid C = c) = \mathcal{N}(\mu_c, \sigma^2)$ and Lebesgue density.
* `Papers.arxiv_1904_01147.affineTransform`,
  `Papers.arxiv_1904_01147.affineTransform_pushforward`,
  `Papers.arxiv_1904_01147.noisyAffineTransform_law`: deterministic and noisy affine
  transformations $Z = X + (1 - C)\beta_0 - C\beta_1$ and
  $Z = X + (1 - C)\beta_0 - C\beta_1 + \gamma N$ with exact Gaussian conditional laws.
* `Papers.arxiv_1904_01147.distortionSet`,
  `Papers.arxiv_1904_01147.feasibleShifts`,
  `Papers.arxiv_1904_01147.noisyDistortionSet`,
  `Papers.arxiv_1904_01147.normGap`: distortion-feasible parameter sets and normalized mean
  separation $d = (\mu_1' - \mu_0') / \sigma$.
* `Papers.arxiv_1904_01147.binaryGaussian_synthetic_witness`: joint non-vacuity witness matching
  the synthetic Gaussian regime $\tilde{p} = 1/2$, $\mu_0 = -3$, $\mu_1 = 3$, $\sigma = 1$.

## Source correspondence

* `Sections/ClassicDetectionv1.1.tex:5-14`:
  `binaryClassPMF`, `binaryClassMeasure`, `gaussianBinaryKernel`, `gaussianBinaryPDF`.
* `Sections/ClassicDetectionv1.1.tex:16-28`: `affineTransform`, `affineTransform_pushforward`.
* `Sections/ClassicDetectionv1.1.tex:81-89`:
  `distortionSet`, `feasibleShifts`, `normGap`.
* `Sections/MaximalInfoLeakage.tex:92-109`:
  `noisyAffineTransform_law`, `noisyDistortionSet`.
* `Sections/Experiments.tex:5`: `binaryGaussian_synthetic_witness`.

## Formalization Notes

None in this setup module; discrepancies in derived solutions, accuracy signs, Sibson
exponents, and expected $L^2$ weights are isolated and disproved in downstream modules and
recorded in `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_1904_01147

/-! ### Binary Prior Distribution -/

section BinaryPrior

/-- Binary probability mass function on `Fin 2` with $P(C = 0) = p$ and $P(C = 1) = 1 - p$,
reusing `ProbabilityTheory.binaryPrior`. -/
noncomputable def binaryClassPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2) :=
  (ProbabilityTheory.isProbDist_binaryPrior hp0 hp1).toPMF

/-- Definitional unfolding of `binaryClassPMF`. -/
theorem binaryClassPMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryClassPMF p hp0 hp1 = (ProbabilityTheory.isProbDist_binaryPrior hp0 hp1).toPMF :=
  (rfl)

/-- Probability measure on `Fin 2` associated with `binaryClassPMF p hp0 hp1`. -/
noncomputable def binaryClassMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure (Fin 2) :=
  (binaryClassPMF p hp0 hp1).toMeasure

/-- Definitional unfolding of `binaryClassMeasure`. -/
theorem binaryClassMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryClassMeasure p hp0 hp1 = (binaryClassPMF p hp0 hp1).toMeasure :=
  (rfl)

/-- Explicit `IsProbabilityMeasure` instance for `binaryClassMeasure`. -/
instance instIsProbabilityMeasureBinaryClassMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (binaryClassMeasure p hp0 hp1) := by
  unfold binaryClassMeasure
  infer_instance

/-- Singleton evaluation of `binaryClassMeasure`. -/
@[simp]
theorem binaryClassMeasure_singleton (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : Fin 2) :
    binaryClassMeasure p hp0 hp1 {c} = ENNReal.ofReal (ProbabilityTheory.binaryPrior p c) := by
  rw [binaryClassMeasure_def, binaryClassPMF_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c),
    ProbabilityTheory.IsProbDist.toPMF_apply]

/-- Singleton mass of class `0` under `binaryClassMeasure`. -/
theorem binaryClassMeasure_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryClassMeasure p hp0 hp1 {0} = ENNReal.ofReal p := by
  simp [ProbabilityTheory.binaryPrior_zero]

/-- Singleton mass of class `1` under `binaryClassMeasure`. -/
theorem binaryClassMeasure_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryClassMeasure p hp0 hp1 {1} = ENNReal.ofReal (1 - p) := by
  simp [ProbabilityTheory.binaryPrior_one]

/-- Real-valued singleton mass of `binaryClassMeasure` at `c : Fin 2`. -/
theorem toReal_binaryClassMeasure_singleton (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : Fin 2) :
    (binaryClassMeasure p hp0 hp1 {c}).toReal = ProbabilityTheory.binaryPrior p c := by
  rw [binaryClassMeasure_singleton, ENNReal.toReal_ofReal]
  exact (ProbabilityTheory.isProbDist_binaryPrior hp0 hp1).nonneg c

/-- Non-degeneracy of singleton masses when $0 < p < 1$. -/
theorem binaryClassMeasure_singleton_ne_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : Fin 2) :
    binaryClassMeasure p hp0.le hp1.le {c} ≠ 0 := by
  rw [binaryClassMeasure_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  fin_cases c
  · simpa [ProbabilityTheory.binaryPrior_zero] using hp0
  · simpa [ProbabilityTheory.binaryPrior_one] using sub_pos.2 hp1

/-- Decomposition of `binaryClassMeasure` as a convex combination of Dirac measures. -/
theorem binaryClassMeasure_eq_add_dirac (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryClassMeasure p hp0 hp1 =
      ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal (1 - p) • Measure.dirac 1 := by
  classical
  ext s hs
  have hfs : (Set.toFinite s).toFinset = Finset.univ.filter (· ∈ s) := by ext x; simp
  have hL : binaryClassMeasure p hp0 hp1 s =
      (if 0 ∈ s then ENNReal.ofReal p else 0) +
        (if 1 ∈ s then ENNReal.ofReal (1 - p) else 0) := by
    have h1 := congrArg (binaryClassMeasure p hp0 hp1) (Set.toFinite s).coe_toFinset
    rw [← sum_measure_singleton, hfs, Finset.sum_filter, Fin.sum_univ_two] at h1
    simpa [Set.Finite.mem_toFinset] using h1.symm
  rw [hL, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  simp [Set.indicator_apply]

end BinaryPrior

/-! ### Equal-Variance Binary Gaussian Channel and Tail Evaluations -/

section GaussianChannel

/-- Nonnegative variance parameter $\sigma^2 \in \mathbb{R}_{\ge 0}$ associated with standard
deviation $\sigma$. -/
noncomputable def gaussianVar (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

/-- Real coercion of `gaussianVar σ` is $\sigma^2$. -/
@[simp]
theorem coe_gaussianVar (σ : ℝ) : ((gaussianVar σ : ℝ≥0) : ℝ) = σ ^ 2 := (rfl)

/-- Non-vanishing of `gaussianVar σ` whenever $\sigma \neq 0$. -/
theorem gaussianVar_ne_zero {σ : ℝ} (hσ : σ ≠ 0) : gaussianVar σ ≠ 0 := by
  intro h
  have hsq : σ ^ 2 = 0 := congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) h
  exact hσ (sq_eq_zero_iff.1 hsq)

/-- Positive square root of `gaussianVar σ` for $\sigma \ge 0$. -/
theorem sqrt_gaussianVar {σ : ℝ} (hσ : 0 ≤ σ) :
    Real.sqrt ((gaussianVar σ : ℝ≥0) : ℝ) = σ := by
  simp [Real.sqrt_sq hσ]

/-- Sum of `gaussianVar σ` and `gaussianVar γ` equals `gaussianVar √(σ^2 + γ^2)`. -/
@[simp]
theorem gaussianVar_add_gaussianVar (σ γ : ℝ) :
    gaussianVar σ + gaussianVar γ = gaussianVar (Real.sqrt (σ ^ 2 + γ ^ 2)) := by
  ext
  simp [Real.sq_sqrt (add_nonneg (sq_nonneg σ) (sq_nonneg γ))]

/-- Binary-input equal-variance Gaussian Markov kernel $c \mapsto \mathcal{N}(\mu_c, \sigma^2)$.
-/
noncomputable def gaussianBinaryKernel (μ₀ μ₁ σ : ℝ) : ProbabilityTheory.Kernel (Fin 2) ℝ :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun c ↦
    ProbabilityTheory.gaussianReal (if c = 0 then μ₀ else μ₁) (gaussianVar σ)

/-- Explicit `IsMarkovKernel` instance for `gaussianBinaryKernel`. -/
instance instIsMarkovKernelGaussianBinaryKernel (μ₀ μ₁ σ : ℝ) :
    ProbabilityTheory.IsMarkovKernel (gaussianBinaryKernel μ₀ μ₁ σ) :=
  ⟨fun c ↦ by
    change IsProbabilityMeasure (ProbabilityTheory.gaussianReal (if c = 0 then μ₀ else μ₁)
      (gaussianVar σ))
    infer_instance⟩

/-- Evaluation of `gaussianBinaryKernel` at input class `c : Fin 2`. -/
@[simp]
theorem gaussianBinaryKernel_apply (μ₀ μ₁ σ : ℝ) (c : Fin 2) :
    gaussianBinaryKernel μ₀ μ₁ σ c =
      ProbabilityTheory.gaussianReal (if c = 0 then μ₀ else μ₁) (gaussianVar σ) := (rfl)

/-- Class-`0` conditional distribution $\mathcal{N}(\mu_0, \sigma^2)$. -/
theorem gaussianBinaryKernel_zero (μ₀ μ₁ σ : ℝ) :
    gaussianBinaryKernel μ₀ μ₁ σ 0 = ProbabilityTheory.gaussianReal μ₀ (gaussianVar σ) := by
  simp

/-- Class-`1` conditional distribution $\mathcal{N}(\mu_1, \sigma^2)$. -/
theorem gaussianBinaryKernel_one (μ₀ μ₁ σ : ℝ) :
    gaussianBinaryKernel μ₀ μ₁ σ 1 = ProbabilityTheory.gaussianReal μ₁ (gaussianVar σ) := by
  simp

/-- Extended nonnegative conditional Gaussian density $p(x \mid C = c)$ relative to Lebesgue
measure. -/
noncomputable def gaussianBinaryPDF (μ₀ μ₁ σ : ℝ) (c : Fin 2) (x : ℝ) : ℝ≥0∞ :=
  ProbabilityTheory.gaussianPDF (if c = 0 then μ₀ else μ₁) (gaussianVar σ) x

/-- Pointwise evaluation of `gaussianBinaryPDF`. -/
@[simp]
theorem gaussianBinaryPDF_apply (μ₀ μ₁ σ : ℝ) (c : Fin 2) (x : ℝ) :
    gaussianBinaryPDF μ₀ μ₁ σ c x =
      ProbabilityTheory.gaussianPDF (if c = 0 then μ₀ else μ₁) (gaussianVar σ) x := (rfl)

/-- Measurability of `gaussianBinaryPDF μ₀ μ₁ σ c`. -/
theorem measurable_gaussianBinaryPDF (μ₀ μ₁ σ : ℝ) (c : Fin 2) :
    Measurable (gaussianBinaryPDF μ₀ μ₁ σ c) :=
  ProbabilityTheory.measurable_gaussianPDF _ _

/-- Lebesgue density representation of `gaussianBinaryKernel` when $\sigma \neq 0$. -/
theorem gaussianBinaryKernel_eq_withDensity {μ₀ μ₁ σ : ℝ} (hσ : σ ≠ 0) (c : Fin 2) :
    gaussianBinaryKernel μ₀ μ₁ σ c =
      volume.withDensity (gaussianBinaryPDF μ₀ μ₁ σ c) := by
  rw [gaussianBinaryKernel_apply,
    ProbabilityTheory.gaussianReal_of_var_ne_zero _ (gaussianVar_ne_zero hσ)]
  rfl

/-- Upper-tail probability of $\mathcal{N}(\mu, \sigma^2)$ over $(x, \infty)$ in terms of
`ProbabilityTheory.gaussianQ`. -/
theorem gaussianReal_Ioi_eq_gaussianQ {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (ProbabilityTheory.gaussianReal μ (gaussianVar σ)).real (Set.Ioi x) =
      ProbabilityTheory.gaussianQ ((x - μ) / σ) := by
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf _ (gaussianVar_ne_zero hσ.ne'),
    sqrt_gaussianVar hσ.le, ProbabilityTheory.gaussianQ_eq_cdf_neg, neg_div', neg_sub]

/-- Lower-tail probability of $\mathcal{N}(\mu, \sigma^2)$ over $(-\infty, x]$ in terms of
`ProbabilityTheory.gaussianQ`. -/
theorem gaussianReal_Iic_eq_one_sub_gaussianQ {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (ProbabilityTheory.gaussianReal μ (gaussianVar σ)).real (Set.Iic x) =
      1 - ProbabilityTheory.gaussianQ ((x - μ) / σ) := by
  have hdisj : Disjoint (Set.Iic x) (Set.Ioi x) := Set.Iic_disjoint_Ioi le_rfl
  have hunion : Set.Iic x ∪ Set.Ioi x = Set.univ := Set.Iic_union_Ioi
  have hsum :
      (ProbabilityTheory.gaussianReal μ (gaussianVar σ)).real (Set.Iic x) +
        (ProbabilityTheory.gaussianReal μ (gaussianVar σ)).real (Set.Ioi x) = 1 := by
    rw [← MeasureTheory.measureReal_union hdisj measurableSet_Ioi, hunion]
    simp [Measure.real]
  have hq := gaussianReal_Ioi_eq_gaussianQ (μ := μ) hσ x
  linarith

/-- Lebesgue integral of `gaussianPDFReal μ (gaussianVar σ)` over $(x, \infty)$ equals
`gaussianQ ((x - μ) / σ)`. -/
theorem integral_Ioi_gaussianPDFReal_eq_gaussianQ {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ∫ t in Set.Ioi x, ProbabilityTheory.gaussianPDFReal μ (gaussianVar σ) t =
      ProbabilityTheory.gaussianQ ((x - μ) / σ) := by
  rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf _ (gaussianVar_ne_zero hσ.ne'),
    sqrt_gaussianVar hσ.le, ProbabilityTheory.gaussianQ_eq_cdf_neg, neg_div', neg_sub]

/-- Lebesgue integral of `gaussianPDFReal μ (gaussianVar σ)` over $(-\infty, x]$ equals
$1 - Q((x - \mu)/\sigma) = Q((\mu - x)/\sigma)$. -/
theorem integral_Iic_gaussianPDFReal_eq_gaussianQ {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal μ (gaussianVar σ) t =
      ProbabilityTheory.gaussianQ ((μ - x) / σ) := by
  have hint := ProbabilityTheory.integrable_gaussianPDFReal μ (gaussianVar σ)
  have hadd :
      (∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal μ (gaussianVar σ) t) +
        (∫ t in Set.Ioi x, ProbabilityTheory.gaussianPDFReal μ (gaussianVar σ) t) = 1 := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one μ (gaussianVar_ne_zero hσ.ne')]
  rw [integral_Ioi_gaussianPDFReal_eq_gaussianQ hσ x] at hadd
  rw [show (μ - x) / σ = -((x - μ) / σ) by ring, ProbabilityTheory.gaussianQ_neg]
  linarith

end GaussianChannel

/-! ### Affine and Noisy Affine Transformations -/

section AffineAndNoisy

/-- Data-dependent affine transformation $Z(c, x) = x + (1 - c)\beta_0 - c\beta_1$ for
$c \in \{0, 1\}$. -/
def affineTransform (β₀ β₁ : ℝ) (c : Fin 2) (x : ℝ) : ℝ :=
  x + (1 - ((c : ℕ) : ℝ)) * β₀ - ((c : ℕ) : ℝ) * β₁

/-- Evaluation of `affineTransform` on class `0`. -/
@[simp]
theorem affineTransform_zero (β₀ β₁ x : ℝ) : affineTransform β₀ β₁ 0 x = x + β₀ := by
  simp [affineTransform]

/-- Evaluation of `affineTransform` on class `1`. -/
@[simp]
theorem affineTransform_one (β₀ β₁ x : ℝ) : affineTransform β₀ β₁ 1 x = x - β₁ := by
  simp [affineTransform]

/-- Measurability of `affineTransform β₀ β₁ c`. -/
theorem measurable_affineTransform (β₀ β₁ : ℝ) (c : Fin 2) :
    Measurable (affineTransform β₀ β₁ c) :=
  (measurable_id.add_const _).sub_const _

/-- Pushforward of `gaussianBinaryKernel μ₀ μ₁ σ` under `affineTransform β₀ β₁` yields the
shifted equal-variance Gaussian kernel with means $\mu_0' = \mu_0 + \beta_0$ and
$\mu_1' = \mu_1 - \beta_1$. -/
theorem affineTransform_pushforward (μ₀ μ₁ σ β₀ β₁ : ℝ) (c : Fin 2) :
    (gaussianBinaryKernel μ₀ μ₁ σ c).map (affineTransform β₀ β₁ c) =
      gaussianBinaryKernel (μ₀ + β₀) (μ₁ - β₁) σ c := by
  fin_cases c
  · simp [show affineTransform β₀ β₁ 0 = (· + β₀) by ext x; simp,
      ProbabilityTheory.gaussianReal_map_add_const]
  · simp [show affineTransform β₀ β₁ 1 = (· - β₁) by ext x; simp,
      ProbabilityTheory.gaussianReal_map_sub_const]

/-- Conditional law of the noisy affine transformation
$Z = X + (1 - C)\beta_0 - C\beta_1 + \gamma N$ ($N \sim \mathcal{N}(0, 1)$ independent of
$(X, C)$) is $\mathcal{N}(\mu_c', \sigma^2 + \gamma^2)$. -/
theorem noisyAffineTransform_law (μ₀ μ₁ σ β₀ β₁ γ : ℝ) (c : Fin 2) :
    (gaussianBinaryKernel μ₀ μ₁ σ c).map (affineTransform β₀ β₁ c) ∗
        ProbabilityTheory.gaussianReal 0 (gaussianVar γ) =
      gaussianBinaryKernel (μ₀ + β₀) (μ₁ - β₁) (Real.sqrt (σ ^ 2 + γ ^ 2)) c := by
  rw [affineTransform_pushforward]
  fin_cases c <;>
    simp [gaussianBinaryKernel_apply, ProbabilityTheory.gaussianReal_conv_gaussianReal,
      gaussianVar_add_gaussianVar]

end AffineAndNoisy

/-! ### Distortion Sets, Mean Ordering Constraint, and Normalized Gap -/

section DistortionAndGap

/-- Distortion constraint set
$\mathcal{D} = \{(\beta_0, \beta_1) \mid (1 - \tilde{p})\beta_0^2 + \tilde{p}\beta_1^2 \le D,\;
  \beta_0 \ge 0,\; \beta_1 \ge 0\}$. -/
def distortionSet (p D : ℝ) : Set (ℝ × ℝ) :=
  {β : ℝ × ℝ | (1 - p) * β.1 ^ 2 + p * β.2 ^ 2 ≤ D ∧ 0 ≤ β.1 ∧ 0 ≤ β.2}

/-- Membership characterization for `distortionSet`. -/
@[simp]
theorem mem_distortionSet (p D β₀ β₁ : ℝ) :
    (β₀, β₁) ∈ distortionSet p D ↔
      (1 - p) * β₀ ^ 2 + p * β₁ ^ 2 ≤ D ∧ 0 ≤ β₀ ∧ 0 ≤ β₁ :=
  Iff.rfl

/-- Distortion-feasible affine shifts preserving the mean ordering $\mu_0' \le \mu_1'$. -/
def feasibleShifts (μ₀ μ₁ p D : ℝ) : Set (ℝ × ℝ) :=
  {β ∈ distortionSet p D | μ₀ + β.1 ≤ μ₁ - β.2}

/-- Membership characterization for `feasibleShifts`. -/
@[simp]
theorem mem_feasibleShifts (μ₀ μ₁ p D β₀ β₁ : ℝ) :
    (β₀, β₁) ∈ feasibleShifts μ₀ μ₁ p D ↔
      (1 - p) * β₀ ^ 2 + p * β₁ ^ 2 ≤ D ∧ 0 ≤ β₀ ∧ 0 ≤ β₁ ∧ μ₀ + β₀ ≤ μ₁ - β₁ := by
  simp [feasibleShifts, mem_distortionSet, and_assoc]

/-- Noisy affine distortion set
$\{(\beta_0, \beta_1, \gamma) \mid (1 - \tilde{p})\beta_0^2 + \tilde{p}\beta_1^2 + \gamma^2
  \le D,\; \beta_0, \beta_1, \gamma \ge 0\}$. -/
def noisyDistortionSet (p D : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {t : ℝ × ℝ × ℝ |
    (1 - p) * t.1 ^ 2 + p * t.2.1 ^ 2 + t.2.2 ^ 2 ≤ D ∧ 0 ≤ t.1 ∧ 0 ≤ t.2.1 ∧ 0 ≤ t.2.2}

/-- Membership characterization for `noisyDistortionSet`. -/
@[simp]
theorem mem_noisyDistortionSet (p D β₀ β₁ γ : ℝ) :
    (β₀, β₁, γ) ∈ noisyDistortionSet p D ↔
      (1 - p) * β₀ ^ 2 + p * β₁ ^ 2 + γ ^ 2 ≤ D ∧ 0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ γ :=
  Iff.rfl

/-- Normalized mean separation $d = (\mu_1' - \mu_0') / \sigma$. -/
noncomputable def normGap (μ₀' μ₁' σ : ℝ) : ℝ := (μ₁' - μ₀') / σ

/-- Definitional unfolding of `normGap`. -/
theorem normGap_def (μ₀' μ₁' σ : ℝ) : normGap μ₀' μ₁' σ = (μ₁' - μ₀') / σ := (rfl)

/-- Negated half normalized gap $(\mu_0' - \mu_1') / (2\sigma) = -d / 2$. -/
theorem neg_half_normGap (μ₀' μ₁' σ : ℝ) :
    (μ₀' - μ₁') / (2 * σ) = -normGap μ₀' μ₁' σ / 2 := by
  simp only [normGap_def]; ring

/-- Nonnegativity of `normGap` under $\mu_0' \le \mu_1'$ and $\sigma > 0$. -/
theorem normGap_nonneg {μ₀' μ₁' σ : ℝ} (hμ : μ₀' ≤ μ₁') (hσ : 0 < σ) :
    0 ≤ normGap μ₀' μ₁' σ :=
  div_nonneg (sub_nonneg.2 hμ) hσ.le

/-- Strict positivity of `normGap` under $\mu_0' < \mu_1'$ and $\sigma > 0$. -/
theorem normGap_pos {μ₀' μ₁' σ : ℝ} (hμ : μ₀' < μ₁') (hσ : 0 < σ) :
    0 < normGap μ₀' μ₁' σ :=
  div_pos (sub_pos.2 hμ) hσ

/-- Monotone-decreasing relation between $\beta_0 + \beta_1$ and `normGap` for shifted means. -/
theorem normGap_shifted (μ₀ μ₁ σ β₀ β₁ : ℝ) :
    normGap (μ₀ + β₀) (μ₁ - β₁) σ = ((μ₁ - μ₀) - (β₀ + β₁)) / σ := by
  simp only [normGap_def]; ring

end DistortionAndGap

/-! ### Non-Vacuity Witness on Synthetic Gaussian Setup -/

section Witness

/-- Joint non-vacuity witness matching the synthetic Gaussian setup ($\tilde{p} = 1/2$,
$\mu_0 = -3$, $\mu_1 = 3$, $\sigma = 1$, $D = 2$): prior masses are strictly positive, the
Gaussian channel is Markov, and $(1, 1)$ is strictly feasible with positive normalized separation.
-/
theorem binaryGaussian_synthetic_witness :
    let hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    IsProbabilityMeasure (binaryClassMeasure (1 / 2) hp0 hp1) ∧
      (∀ c : Fin 2, binaryClassMeasure (1 / 2) hp0 hp1 {c} ≠ 0) ∧
      ProbabilityTheory.IsMarkovKernel (gaussianBinaryKernel (-3) 3 1) ∧
      (1, 1) ∈ feasibleShifts (-3) 3 (1 / 2) 2 ∧
      0 < normGap (-3 + 1) (3 - 1) 1 := by
  refine ⟨inferInstance, ?_, inferInstance, ?_, ?_⟩
  · exact binaryClassMeasure_singleton_ne_zero (by norm_num) (by norm_num)
  · simp [mem_feasibleShifts]; norm_num
  · simp [normGap_def]; norm_num

end Witness

end Papers.arxiv_1904_01147
