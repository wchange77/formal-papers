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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_1904_01147.BinaryGaussianSetup
public import Papers.arxiv_1904_01147.MaximalLeakageSibson

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Noisy Affine Transformation, Sibson Reduction, and Hessian Non-Convexity

This module formalizes Section 4.F.2 of Tianrui Xiao and Ashish Khisti,
*Maximal Information Leakage based Privacy Preserving Data Disclosure Mechanisms*
(`arXiv:1904.01147v1`), analyzing the noisy affine privacy mechanism
$Z = X + (1 - C)\beta_0 - C\beta_1 + \gamma N$ with $N \sim \mathcal{N}(0, 1)$.

## Main declarations

* `Papers.arxiv_1904_01147.noisyGapObj`,
  `Papers.arxiv_1904_01147.noisyChannelKernel`,
  `Papers.arxiv_1904_01147.noisyFeasibleShifts`: noisy normalized mean-separation objective
  $f(\beta, \gamma) = (\Delta - \beta) / \sqrt{\sigma^2 + \gamma^2}$, noisy Gaussian Markov kernel,
  and mean-ordered distortion-feasible set.
* `Papers.arxiv_1904_01147.noisySibsonThreshold`,
  `Papers.arxiv_1904_01147.noisySibsonThreshold_eq`,
  `Papers.arxiv_1904_01147.noisySibsonThreshold_ratio_eq`: Sibson approximation crossover
  threshold $z_0$, agreement with `sibsonApproxThreshold` at $\sqrt{\sigma^2 + \gamma^2}$, and
  exact likelihood-ratio balance equation.
* `Papers.arxiv_1904_01147.noisySibsonApprox`,
  `Papers.arxiv_1904_01147.noisySibsonApprox_eq_log_sibsonApproxOfGap`,
  `Papers.arxiv_1904_01147.noisySibsonApprox_two_sided_bound`,
  `Papers.arxiv_1904_01147.noisySibsonApprox_le_iff_noisyGapObj_le`,
  `Papers.arxiv_1904_01147.noisySibsonApprox_isMinOn_iff`: piecewise-max Sibson approximation via
  `sibsonApprox` at $\sqrt{\sigma^2 + \gamma^2}$, quantitative $\le \frac{\log 2}{\alpha - 1}$
  error bound against exact `InformationTheory.sibsonMutualInfo` on `noisyChannelKernel`, and
  equivalence with minimizing `noisyGapObj` on `noisyFeasibleShifts`.
* `Papers.arxiv_1904_01147.sibsonMutualInfo_gaussianBinaryKernel_le_of_normGap_le`,
  `Papers.arxiv_1904_01147.sibsonMutualInfo_noisyChannelKernel_mono_of_noisyGapObj_le`,
  `Papers.arxiv_1904_01147.isMinOn_sibsonMutualInfo_noisyChannelKernel_of_isMinOn_noisyGapObj`,
  `Papers.arxiv_1904_01147.isMinOn_sibsonMutualInfo_top_noisyChannelKernel_iff`: cross-variance
  contracting-Gaussian data-processing monotonicity of exact `InformationTheory.sibsonMutualInfo`
  across all orders $\alpha \in [0, \infty]$, `IsMinOn` transfer from `noisyGapObj` to
  `noisyChannelKernel`, and exact `IsMinOn` equivalence at $\alpha = \top$.
* `Papers.arxiv_1904_01147.noisy_omitted_mean_ordering_counterexample`: explicit counterexample
  showing that omitting $\mu_0' \le \mu_1'$ breaks equivalence with minimizing exact $I_\infty$ and
  $I_\alpha$ ($\alpha > 1$).
* `Papers.arxiv_1904_01147.noisyGapGradCLM`, `Papers.arxiv_1904_01147.hasFDerivAt_noisyGapObj`,
  `Papers.arxiv_1904_01147.noisyHessian`, `Papers.arxiv_1904_01147.hasFDerivAt_noisyGapGrad`,
  `Papers.arxiv_1904_01147.det_noisyHessian`,
  `Papers.arxiv_1904_01147.det_noisyHessian_neg`: exact first- and second-order Fréchet
  derivatives, exact Hessian determinant $-\gamma^2 / (\sigma^2 + \gamma^2)^3 \le 0$, and strict
  negativity for $\gamma \neq 0$.
* `Papers.arxiv_1904_01147.noisyHessian_indefinite`,
  `Papers.arxiv_1904_01147.not_convexOn_noisyGapObj_of_mem_nhds`,
  `Papers.arxiv_1904_01147.strictConcaveOn_noisyGapObj_gamma`,
  `Papers.arxiv_1904_01147.noisyGapObj_midpoint_counterexample`,
  `Papers.arxiv_1904_01147.noisyAffine_synthetic_witness`: quadratic-form indefiniteness,
  strict concavity in $\gamma$ near $\gamma = 0$, topological non-convexity, midpoint
  counterexamples, and joint non-vacuity witness.

## Source correspondence

* `Sections/MaximalInfoLeakage.tex:92-109`: `noisyChannelKernel`, `noisyChannelKernel_eq`,
  `noisyFeasibleShifts`.
* `Sections/MaximalInfoLeakage.tex:118-124`: `noisySibsonThreshold`, `noisySibsonThreshold_eq`,
  `noisySibsonThreshold_ratio_eq`, `noisySibsonThreshold_iff`.
* `Sections/MaximalInfoLeakage.tex:105-130`: `noisySibsonApprox`,
  `noisySibsonApprox_eq_log_sibsonApproxOfGap`, `noisySibsonApprox_two_sided_bound`,
  `noisySibsonApprox_le_iff_noisyGapObj_le`, `noisySibsonApprox_isMinOn_iff`,
  `sibsonMutualInfo_gaussianBinaryKernel_le_of_normGap_le`,
  `sibsonMutualInfo_noisyChannelKernel_mono_of_noisyGapObj_le`,
  `isMinOn_sibsonMutualInfo_noisyChannelKernel_of_isMinOn_noisyGapObj`,
  `isMinOn_sibsonMutualInfo_top_noisyChannelKernel_iff`,
  `noisy_omitted_mean_ordering_counterexample`.
* `Sections/MaximalInfoLeakage.tex:131-141`: `noisyGapObj`, `noisyGapGradCLM`,
  `hasFDerivAt_noisyGapObj`, `noisyHessian`, `noisyGapDγγ_eq_paper`,
  `hasFDerivAt_noisyGapGrad`, `det_noisyHessian`, `det_noisyHessian_nonpos`,
  `det_noisyHessian_neg`, `noisyHessian_indefinite`,
  `not_convexOn_noisyGapObj_of_mem_nhds`, `strictConcaveOn_noisyGapObj_gamma`.

## Formalization Notes

* `Sections/MaximalInfoLeakage.tex:110-116` omits the mean-ordering constraint
  $\mu_0 + \beta_0 \le \mu_1 - \beta_1$ from the noisy minimization problem; proved invalid for
  minimizing both $I_\infty$ and finite-order $I_\alpha$ ($\alpha > 1$) in
  `noisy_omitted_mean_ordering_counterexample` (and also inherits the distorted-weight swap
  $(1 - \tilde{p})\beta_0^2 + \tilde{p}\beta_1^2$).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace Papers.arxiv_1904_01147

/-! ### Private Helpers -/

section Helpers

private lemma var_add_pos {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) : 0 < σ ^ 2 + γ ^ 2 := by positivity

private lemma sqrt_var_add_pos {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    0 < Real.sqrt (σ ^ 2 + γ ^ 2) :=
  Real.sqrt_pos.2 (var_add_pos hσ γ)

private lemma hasDerivAt_var_add_rpow {σ : ℝ} (hσ : 0 < σ) (γ p : ℝ) :
    HasDerivAt (fun g : ℝ ↦ (σ ^ 2 + g ^ 2) ^ p)
      (2 * p * γ * (σ ^ 2 + γ ^ 2) ^ (p - 1)) γ := by
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * (σ ^ 2 + γ ^ 2) ^ (p - 1)) (σ ^ 2 + γ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (var_add_pos hσ γ).ne')
  have hvar : HasDerivAt (fun g : ℝ ↦ σ ^ 2 + g ^ 2) (2 * γ) γ := by
    simpa using (hasDerivAt_pow 2 γ).const_add (σ ^ 2)
  refine (hpow.comp γ hvar).congr_deriv ?_
  ring

private lemma rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx, Real.sqrt_eq_rpow]

end Helpers

/-! ### Noisy Affine Objective, Sibson Threshold, and Feasible Set -/

section NoisyGapAndThreshold

/-- Noisy normalized mean-separation objective
$f(\beta, \gamma) = (\Delta - \beta) / \sqrt{\sigma^2 + \gamma^2}$. -/
noncomputable def noisyGapObj (Δ σ β γ : ℝ) : ℝ :=
  (Δ - β) / Real.sqrt (σ ^ 2 + γ ^ 2)

/-- Definitional unfolding of `noisyGapObj`. -/
theorem noisyGapObj_def (Δ σ β γ : ℝ) :
    noisyGapObj Δ σ β γ = (Δ - β) / Real.sqrt (σ ^ 2 + γ ^ 2) := (rfl)

/-- `noisyGapObj` matches `normGap` at shifted means $\mu_0 + \beta_0$, $\mu_1 - \beta_1$ and
effective noise standard deviation $\sqrt{\sigma^2 + \gamma^2}$. -/
theorem noisyGapObj_eq_normGap (μ₀ μ₁ σ β₀ β₁ γ : ℝ) :
    noisyGapObj (μ₁ - μ₀) σ (β₀ + β₁) γ =
      normGap (μ₀ + β₀) (μ₁ - β₁) (Real.sqrt (σ ^ 2 + γ ^ 2)) := by
  rw [noisyGapObj_def, normGap_def]; ring_nf

/-- Explicit equality between `noisyGapObj (μ₁ - μ₀) σ (β₀ + β₁) γ` and the shifted
mean-separation ratio `((μ₁ - β₁) - (μ₀ + β₀)) / √(σ² + γ²)`. -/
theorem noisyGapObj_eq (μ₀ μ₁ σ β₀ β₁ γ : ℝ) :
    noisyGapObj (μ₁ - μ₀) σ (β₀ + β₁) γ =
      (μ₁ - β₁ - (μ₀ + β₀)) / Real.sqrt (σ ^ 2 + γ ^ 2) := by
  rw [noisyGapObj_def]; ring_nf

/-- Sibson approximation crossover threshold for the noisy affine Gaussian channel:
$z_0 = \frac{(\sigma^2 + \gamma^2) \alpha^{-1} \log(\tilde{p} / (1 - \tilde{p}))}{\mu_1' - \mu_0'}
  + \frac{\mu_1' + \mu_0'}{2}$. -/
noncomputable def noisySibsonThreshold (p α μ₀' μ₁' σ γ : ℝ) : ℝ :=
  ((σ ^ 2 + γ ^ 2) / α * Real.log (p / (1 - p))) / (μ₁' - μ₀') + (μ₁' + μ₀') / 2

/-- Definitional unfolding of `noisySibsonThreshold`. -/
theorem noisySibsonThreshold_def (p α μ₀' μ₁' σ γ : ℝ) :
    noisySibsonThreshold p α μ₀' μ₁' σ γ =
      ((σ ^ 2 + γ ^ 2) / α * Real.log (p / (1 - p))) / (μ₁' - μ₀') + (μ₁' + μ₀') / 2 := (rfl)

/-- Agreement between `noisySibsonThreshold` and `sibsonApproxThreshold` at effective standard
deviation $\sqrt{\sigma^2 + \gamma^2}$ whenever $\mu_0' \neq \mu_1'$. -/
theorem noisySibsonThreshold_eq {p α μ₀' μ₁' σ γ : ℝ} (hμ : μ₀' ≠ μ₁') :
    noisySibsonThreshold p α μ₀' μ₁' σ γ =
      sibsonApproxThreshold p α μ₀' μ₁' (Real.sqrt (σ ^ 2 + γ ^ 2)) := by
  have hlog : Real.log ((1 - p) / p) = -Real.log (p / (1 - p)) := by
    rw [← inv_div, Real.log_inv]
  rw [noisySibsonThreshold_def, sibsonApproxThreshold_def,
    Real.sq_sqrt (by positivity : 0 ≤ σ ^ 2 + γ ^ 2), hlog]
  set A : ℝ := (σ ^ 2 + γ ^ 2) / α * Real.log (p / (1 - p))
  have hnum : 2 * (σ ^ 2 + γ ^ 2) / α * -Real.log (p / (1 - p)) = -(2 * A) := by
    dsimp only [A]; ring
  rw [hnum]
  field_simp [sub_ne_zero.2 hμ, sub_ne_zero.2 hμ.symm]
  ring

/-- Exact Gaussian likelihood-ratio balance at `z₀ = noisySibsonThreshold p α μ₀' μ₁' σ γ`. -/
theorem noisySibsonThreshold_ratio_eq {p α μ₀' μ₁' σ γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα : 0 < α) (hσ : 0 < σ) (hμ : μ₀' ≠ μ₁') :
    (p / (1 - p)) ^ (1 / α) =
      Real.exp (-1 / 2 * (noisySibsonThreshold p α μ₀' μ₁' σ γ - μ₁') ^ 2 / (σ ^ 2 + γ ^ 2)) /
        Real.exp (-1 / 2 * (noisySibsonThreshold p α μ₀' μ₁' σ γ - μ₀') ^ 2 /
          (σ ^ 2 + γ ^ 2)) := by
  rw [Real.rpow_def_of_pos (div_pos hp0 (sub_pos.2 hp1)), ← Real.exp_sub]
  congr 1
  rw [noisySibsonThreshold_def]
  field_simp [hα.ne', (var_add_pos hσ γ).ne', sub_ne_zero.2 hμ.symm]
  ring

/-- Crossover threshold characterization for the piecewise-max Sibson integrand when
$\mu_0' < \mu_1'$: $z \le z_0$ holds if and only if class $0$ dominates class $1$. -/
theorem noisySibsonThreshold_iff {p α μ₀' μ₁' σ γ z : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hσ : 0 < σ) (hμ : μ₀' < μ₁') :
    z ≤ noisySibsonThreshold p α μ₀' μ₁' σ γ ↔
      (1 - p) ^ α⁻¹ *
          ProbabilityTheory.gaussianPDFReal μ₁' (gaussianVar (Real.sqrt (σ ^ 2 + γ ^ 2))) z ≤
        p ^ α⁻¹ *
          ProbabilityTheory.gaussianPDFReal μ₀' (gaussianVar (Real.sqrt (σ ^ 2 + γ ^ 2))) z := by
  rw [noisySibsonThreshold_eq hμ.ne]
  exact le_sibsonApproxThreshold_iff hp0 hp1 (sqrt_var_add_pos hσ γ) hμ z

/-- Distortion-feasible parameters $(\beta_0, \beta_1, \gamma)$ for the noisy affine channel
satisfying the mean-ordering constraint $\mu_0 + \beta_0 \le \mu_1 - \beta_1$. -/
def noisyFeasibleShifts (μ₀ μ₁ p D : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {t ∈ noisyDistortionSet p D | μ₀ + t.1 ≤ μ₁ - t.2.1}

/-- Membership characterization for `noisyFeasibleShifts`. -/
@[simp]
theorem mem_noisyFeasibleShifts (μ₀ μ₁ p D β₀ β₁ γ : ℝ) :
    (β₀, β₁, γ) ∈ noisyFeasibleShifts μ₀ μ₁ p D ↔
      (1 - p) * β₀ ^ 2 + p * β₁ ^ 2 + γ ^ 2 ≤ D ∧
        0 ≤ β₀ ∧ 0 ≤ β₁ ∧ 0 ≤ γ ∧ μ₀ + β₀ ≤ μ₁ - β₁ := by
  simp [noisyFeasibleShifts, mem_noisyDistortionSet, and_assoc]

/-- Markov kernel of the noisy affine channel
$Z = X + (1 - C)\beta_0 - C\beta_1 + \gamma N$ with $N \sim \mathcal{N}(0, 1)$. -/
noncomputable def noisyChannelKernel (μ₀ μ₁ σ β₀ β₁ γ : ℝ) :
    ProbabilityTheory.Kernel (Fin 2) ℝ :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun c ↦
    (gaussianBinaryKernel μ₀ μ₁ σ c).map (affineTransform β₀ β₁ c) ∗
      ProbabilityTheory.gaussianReal 0 (gaussianVar γ)

/-- Definitional unfolding of `noisyChannelKernel`. -/
theorem noisyChannelKernel_def (μ₀ μ₁ σ β₀ β₁ γ : ℝ) :
    noisyChannelKernel μ₀ μ₁ σ β₀ β₁ γ =
      ProbabilityTheory.Kernel.ofFunOfCountable fun c ↦
        (gaussianBinaryKernel μ₀ μ₁ σ c).map (affineTransform β₀ β₁ c) ∗
          ProbabilityTheory.gaussianReal 0 (gaussianVar γ) := (rfl)

/-- Explicit `IsMarkovKernel` instance for `noisyChannelKernel`. -/
instance instIsMarkovKernelNoisyChannelKernel (μ₀ μ₁ σ β₀ β₁ γ : ℝ) :
    ProbabilityTheory.IsMarkovKernel (noisyChannelKernel μ₀ μ₁ σ β₀ β₁ γ) :=
  ⟨fun c ↦ by
    change IsProbabilityMeasure
      ((gaussianBinaryKernel μ₀ μ₁ σ c).map (affineTransform β₀ β₁ c) ∗
        ProbabilityTheory.gaussianReal 0 (gaussianVar γ))
    rw [noisyAffineTransform_law]
    infer_instance⟩

/-- `noisyChannelKernel` equals `gaussianBinaryKernel` with shifted means and effective standard
deviation $\sqrt{\sigma^2 + \gamma^2}$. -/
theorem noisyChannelKernel_eq (μ₀ μ₁ σ β₀ β₁ γ : ℝ) :
    noisyChannelKernel μ₀ μ₁ σ β₀ β₁ γ =
      gaussianBinaryKernel (μ₀ + β₀) (μ₁ - β₁) (Real.sqrt (σ ^ 2 + γ ^ 2)) := by
  ext c s hs
  change ((gaussianBinaryKernel μ₀ μ₁ σ c).map (affineTransform β₀ β₁ c) ∗
      ProbabilityTheory.gaussianReal 0 (gaussianVar γ)) s =
    gaussianBinaryKernel (μ₀ + β₀) (μ₁ - β₁) (Real.sqrt (σ ^ 2 + γ ^ 2)) c s
  rw [noisyAffineTransform_law]

end NoisyGapAndThreshold

/-! ### Noisy Sibson Approximation, Exact `sibsonMutualInfo` Monotonicity, and Reduction -/

section NoisySibsonReduction

/-- Piecewise-max Sibson mutual information approximation for the noisy affine Gaussian channel,
defined as `sibsonApprox` at effective noise standard deviation $\sqrt{\sigma^2 + \gamma^2}$. -/
noncomputable def noisySibsonApprox (α p μ₀' μ₁' σ γ : ℝ) : ℝ :=
  sibsonApprox α p μ₀' μ₁' (Real.sqrt (σ ^ 2 + γ ^ 2))

/-- Definitional unfolding of `noisySibsonApprox`. -/
theorem noisySibsonApprox_def (α p μ₀' μ₁' σ γ : ℝ) :
    noisySibsonApprox α p μ₀' μ₁' σ γ =
      sibsonApprox α p μ₀' μ₁' (Real.sqrt (σ ^ 2 + γ ^ 2)) := (rfl)

/-- Closed-form logarithmic evaluation of `noisySibsonApprox` in terms of `sibsonApproxOfGap` at
normalized gap `normGap μ₀' μ₁' (Real.sqrt (σ ^ 2 + γ ^ 2))` for all $\mu_0' \le \mu_1'$. -/
theorem noisySibsonApprox_eq_log_sibsonApproxOfGap {α p μ₀' μ₁' σ γ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hα : 0 < α) (hσ : 0 < σ) (hμ : μ₀' ≤ μ₁') :
    noisySibsonApprox α p μ₀' μ₁' σ γ =
      α / (α - 1) *
        Real.log (sibsonApproxOfGap α p (normGap μ₀' μ₁' (Real.sqrt (σ ^ 2 + γ ^ 2)))) :=
  sibsonApprox_eq_log_sibsonApproxOfGap hp0 hp1 hα (sqrt_var_add_pos hσ γ) hμ

/-- Quantitative two-sided error bound between `noisySibsonApprox` and exact order-$\alpha$
`InformationTheory.sibsonMutualInfo` on `noisyChannelKernel` for $0 < p < 1$, $\alpha > 1$, and
$\sigma > 0$. -/
theorem noisySibsonApprox_two_sided_bound {α p μ₀ μ₁ σ β₀ β₁ γ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hα : 1 < α) (hσ : 0 < σ) :
    noisySibsonApprox α p (μ₀ + β₀) (μ₁ - β₁) σ γ ≤
        (InformationTheory.sibsonMutualInfo (ENNReal.ofReal α)
          (binaryClassMeasure p hp0.le hp1.le)
          (noisyChannelKernel μ₀ μ₁ σ β₀ β₁ γ)).toReal ∧
      (InformationTheory.sibsonMutualInfo (ENNReal.ofReal α)
          (binaryClassMeasure p hp0.le hp1.le)
          (noisyChannelKernel μ₀ μ₁ σ β₀ β₁ γ)).toReal ≤
        noisySibsonApprox α p (μ₀ + β₀) (μ₁ - β₁) σ γ + Real.log 2 / (α - 1) := by
  rw [noisyChannelKernel_eq, noisySibsonApprox_def]
  exact sibsonApprox_two_sided_bound hp0 hp1 hα (sqrt_var_add_pos hσ γ)

/-- Comparing `noisySibsonApprox` between two feasible triples in `noisyFeasibleShifts` reduces
strictly to comparing `noisyGapObj (μ₁ - μ₀) σ (t.1 + t.2.1) t.2.2`. -/
theorem noisySibsonApprox_le_iff_noisyGapObj_le {α μ₀ μ₁ p D σ : ℝ} (hα : 1 < α) (hp0 : 0 < p)
    (hp1 : p < 1) (hσ : 0 < σ) {t₁ t₂ : ℝ × ℝ × ℝ}
    (ht₁ : t₁ ∈ noisyFeasibleShifts μ₀ μ₁ p D) (ht₂ : t₂ ∈ noisyFeasibleShifts μ₀ μ₁ p D) :
    noisySibsonApprox α p (μ₀ + t₁.1) (μ₁ - t₁.2.1) σ t₁.2.2 ≤
        noisySibsonApprox α p (μ₀ + t₂.1) (μ₁ - t₂.2.1) σ t₂.2.2 ↔
      noisyGapObj (μ₁ - μ₀) σ (t₁.1 + t₁.2.1) t₁.2.2 ≤
        noisyGapObj (μ₁ - μ₀) σ (t₂.1 + t₂.2.1) t₂.2.2 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hc_pos : 0 < α / (α - 1) := div_pos hα0 (sub_pos.2 hα)
  have ht₁m := (mem_noisyFeasibleShifts _ _ _ _ _ _ _).1 ht₁
  have ht₂m := (mem_noisyFeasibleShifts _ _ _ _ _ _ _).1 ht₂
  have hd₁ : 0 ≤ normGap (μ₀ + t₁.1) (μ₁ - t₁.2.1) (Real.sqrt (σ ^ 2 + t₁.2.2 ^ 2)) :=
    normGap_nonneg ht₁m.2.2.2.2 (sqrt_var_add_pos hσ t₁.2.2)
  have hd₂ : 0 ≤ normGap (μ₀ + t₂.1) (μ₁ - t₂.2.1) (Real.sqrt (σ ^ 2 + t₂.2.2 ^ 2)) :=
    normGap_nonneg ht₂m.2.2.2.2 (sqrt_var_add_pos hσ t₂.2.2)
  rw [noisySibsonApprox_eq_log_sibsonApproxOfGap hp0 hp1 hα0 hσ ht₁m.2.2.2.2,
    noisySibsonApprox_eq_log_sibsonApproxOfGap hp0 hp1 hα0 hσ ht₂m.2.2.2.2,
    mul_le_mul_iff_right₀ hc_pos,
    Real.log_le_log_iff (sibsonApproxOfGap_pos hp0 hp1) (sibsonApproxOfGap_pos hp0 hp1),
    (strictMonoOn_sibsonApproxOfGap hp0 hp1 hα0).le_iff_le hd₁ hd₂,
    noisyGapObj_eq_normGap, noisyGapObj_eq_normGap]

/-- Minimizer equivalence (`IsMinOn`) on `noisyFeasibleShifts μ₀ μ₁ p D` between
`noisySibsonApprox` and `noisyGapObj`. -/
theorem noisySibsonApprox_isMinOn_iff {α μ₀ μ₁ p D σ : ℝ} (hα : 1 < α) (hp0 : 0 < p)
    (hp1 : p < 1) (hσ : 0 < σ) {t : ℝ × ℝ × ℝ} (ht : t ∈ noisyFeasibleShifts μ₀ μ₁ p D) :
    IsMinOn (fun s : ℝ × ℝ × ℝ ↦ noisySibsonApprox α p (μ₀ + s.1) (μ₁ - s.2.1) σ s.2.2)
        (noisyFeasibleShifts μ₀ μ₁ p D) t ↔
      IsMinOn (fun s : ℝ × ℝ × ℝ ↦ noisyGapObj (μ₁ - μ₀) σ (s.1 + s.2.1) s.2.2)
        (noisyFeasibleShifts μ₀ μ₁ p D) t :=
  ⟨fun h _ hs ↦ (noisySibsonApprox_le_iff_noisyGapObj_le hα hp0 hp1 hσ ht hs).1 (h hs),
   fun h _ hs ↦ (noisySibsonApprox_le_iff_noisyGapObj_le hα hp0 hp1 hσ ht hs).2 (h hs)⟩

/-- Composing `gaussianBinaryKernel μ₀'' μ₁'' σ₂` with a contracting Gaussian Markov kernel
recovers `gaussianBinaryKernel μ₀' μ₁' σ₁` whenever $\sigma_1, \sigma_2 > 0$,
$\mu_0' \le \mu_1'$, $\mu_0'' < \mu_1''$, and
`normGap μ₀' μ₁' σ₁ ≤ normGap μ₀'' μ₁'' σ₂`. -/
theorem contractingGaussianKernel_comp_gaussianBinaryKernel_of_normGap_le
    {μ₀' μ₁' μ₀'' μ₁'' σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hμ' : μ₀' ≤ μ₁') (hμ'' : μ₀'' < μ₁'')
    (hnorm : normGap μ₀' μ₁' σ₁ ≤ normGap μ₀'' μ₁'' σ₂) :
    let a : ℝ := (μ₁' - μ₀') / (μ₁'' - μ₀'')
    let b : ℝ := μ₀' - a * μ₀''
    let v_noise : ℝ≥0 :=
      NNReal.mk (σ₁ ^ 2 - a ^ 2 * σ₂ ^ 2) (by
        have hcross : (μ₁' - μ₀') * σ₂ ≤ (μ₁'' - μ₀'') * σ₁ := by
          rwa [normGap_def, normGap_def, div_le_div_iff₀ hσ₁ hσ₂] at hnorm
        have ha_nonneg : 0 ≤ a * σ₂ :=
          mul_nonneg (div_nonneg (sub_nonneg.2 hμ') (sub_pos.2 hμ'').le) hσ₂.le
        have ha_le : a * σ₂ ≤ σ₁ := by
          dsimp only [a]
          rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.2 hμ'')]
          linarith
        nlinarith)
    (contractingGaussianKernel a b v_noise) ∘ₖ (gaussianBinaryKernel μ₀'' μ₁'' σ₂) =
      gaussianBinaryKernel μ₀' μ₁' σ₁ := by
  intro a b v_noise
  ext c E hE
  rw [ProbabilityTheory.Kernel.comp_apply, gaussianBinaryKernel_apply,
    bind_contractingGaussianKernel, gaussianBinaryKernel_apply]
  have hvar : NNReal.mk (a ^ 2) (sq_nonneg a) * gaussianVar σ₂ + v_noise = gaussianVar σ₁ := by
    ext
    dsimp only [v_noise]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, coe_gaussianVar]
    ring
  rw [hvar]
  fin_cases c
  · simp [b]
  · simp [b, a]
    congr 2
    field_simp [(sub_pos.2 hμ'').ne']
    ring

/-- Cross-variance data-processing monotonicity of exact `InformationTheory.sibsonMutualInfo α`
across binary Gaussian channels with arbitrary positive standard deviations $\sigma_1, \sigma_2 > 0$
whenever $\mu_0' \le \mu_1'$ and `normGap μ₀' μ₁' σ₁ ≤ normGap μ₀'' μ₁'' σ₂`. -/
theorem sibsonMutualInfo_gaussianBinaryKernel_le_of_normGap_le (α : ℝ≥0∞) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {μ₀' μ₁' μ₀'' μ₁'' σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hμ' : μ₀' ≤ μ₁') (hnorm : normGap μ₀' μ₁' σ₁ ≤ normGap μ₀'' μ₁'' σ₂) :
    InformationTheory.sibsonMutualInfo α (binaryClassMeasure p hp0 hp1)
        (gaussianBinaryKernel μ₀' μ₁' σ₁) ≤
      InformationTheory.sibsonMutualInfo α (binaryClassMeasure p hp0 hp1)
        (gaussianBinaryKernel μ₀'' μ₁'' σ₂) := by
  have hcross : (μ₁' - μ₀') * σ₂ ≤ (μ₁'' - μ₀'') * σ₁ := by
    rwa [normGap_def, normGap_def, div_le_div_iff₀ hσ₁ hσ₂] at hnorm
  have hμ'' : μ₀'' ≤ μ₁'' := by
    have hnn : 0 ≤ (μ₁'' - μ₀'') * σ₁ :=
      (mul_nonneg (sub_nonneg.2 hμ') hσ₂.le).trans hcross
    nlinarith
  rcases eq_or_lt_of_le hμ'' with rfl | hlt''
  · have heq' : μ₀' = μ₁' := by nlinarith
    subst heq'
    have hconst :
        gaussianBinaryKernel μ₀' μ₀' σ₁ =
          ProbabilityTheory.Kernel.const (Fin 2)
            (ProbabilityTheory.gaussianReal μ₀' (gaussianVar σ₁)) := by
      ext c
      fin_cases c <;> simp [gaussianBinaryKernel_apply]
    rw [hconst, InformationTheory.sibsonMutualInfo_const]
    exact bot_le
  · rw [← contractingGaussianKernel_comp_gaussianBinaryKernel_of_normGap_le
        hσ₁ hσ₂ hμ' hlt'' hnorm]
    exact InformationTheory.sibsonMutualInfo_comp_le α (binaryClassMeasure p hp0 hp1)
      (gaussianBinaryKernel μ₀'' μ₁'' σ₂) _

/-- Monotonicity of exact `InformationTheory.sibsonMutualInfo α` on `noisyChannelKernel` across all
orders $\alpha \in [0, \infty]$ with respect to `noisyGapObj` whenever $\mu_0 + s_1 \le \mu_1 - s_2$
(in particular for all $s, t \in \mathrm{noisyFeasibleShifts}\,\mu_0\,\mu_1\,p\,D$). -/
theorem sibsonMutualInfo_noisyChannelKernel_mono_of_noisyGapObj_le (α : ℝ≥0∞)
    {μ₀ μ₁ p σ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hσ : 0 < σ) {s t : ℝ × ℝ × ℝ}
    (hs : μ₀ + s.1 ≤ μ₁ - s.2.1)
    (hgap : noisyGapObj (μ₁ - μ₀) σ (s.1 + s.2.1) s.2.2 ≤
      noisyGapObj (μ₁ - μ₀) σ (t.1 + t.2.1) t.2.2) :
    InformationTheory.sibsonMutualInfo α (binaryClassMeasure p hp0 hp1)
        (noisyChannelKernel μ₀ μ₁ σ s.1 s.2.1 s.2.2) ≤
      InformationTheory.sibsonMutualInfo α (binaryClassMeasure p hp0 hp1)
        (noisyChannelKernel μ₀ μ₁ σ t.1 t.2.1 t.2.2) := by
  rw [noisyChannelKernel_eq, noisyChannelKernel_eq]
  rw [noisyGapObj_eq_normGap, noisyGapObj_eq_normGap] at hgap
  exact sibsonMutualInfo_gaussianBinaryKernel_le_of_normGap_le α hp0 hp1
    (sqrt_var_add_pos hσ s.2.2) (sqrt_var_add_pos hσ t.2.2) hs hgap

/-- Any global minimizer of `noisyGapObj` on `noisyFeasibleShifts μ₀ μ₁ p D` is simultaneously a
global minimizer of exact `InformationTheory.sibsonMutualInfo α` on `noisyChannelKernel` for every
extended order $\alpha \in [0, \infty]$. -/
theorem isMinOn_sibsonMutualInfo_noisyChannelKernel_of_isMinOn_noisyGapObj (α : ℝ≥0∞)
    {μ₀ μ₁ p D σ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hσ : 0 < σ) {tStar : ℝ × ℝ × ℝ}
    (htStar : tStar ∈ noisyFeasibleShifts μ₀ μ₁ p D)
    (hmin : IsMinOn (fun t : ℝ × ℝ × ℝ ↦ noisyGapObj (μ₁ - μ₀) σ (t.1 + t.2.1) t.2.2)
      (noisyFeasibleShifts μ₀ μ₁ p D) tStar) :
    IsMinOn (fun t : ℝ × ℝ × ℝ ↦ InformationTheory.sibsonMutualInfo α
        (binaryClassMeasure p hp0 hp1) (noisyChannelKernel μ₀ μ₁ σ t.1 t.2.1 t.2.2))
      (noisyFeasibleShifts μ₀ μ₁ p D) tStar := fun _ ht ↦
  sibsonMutualInfo_noisyChannelKernel_mono_of_noisyGapObj_le α hp0 hp1 hσ
    ((mem_noisyFeasibleShifts _ _ _ _ _ _ _).1 htStar).2.2.2.2 (hmin ht)

/-- Exact maximal information leakage ($I_\infty$) of `noisyChannelKernel` in terms of
`maxLeakageOfGap` and `noisyGapObj` when $0 < p < 1$, $\sigma > 0$, and
$\mu_0 + \beta_0 \le \mu_1 - \beta_1$. -/
theorem sibsonMutualInfo_top_noisyChannelKernel {p μ₀ μ₁ σ β₀ β₁ γ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hσ : 0 < σ) (hμ : μ₀ + β₀ ≤ μ₁ - β₁) :
    InformationTheory.sibsonMutualInfo ⊤ (binaryClassMeasure p hp0.le hp1.le)
        (noisyChannelKernel μ₀ μ₁ σ β₀ β₁ γ) =
      ENNReal.ofReal (maxLeakageOfGap (noisyGapObj (μ₁ - μ₀) σ (β₀ + β₁) γ)) := by
  rw [noisyChannelKernel_eq,
    sibsonMutualInfo_top_gaussianBinaryKernel hp0 hp1 (sqrt_var_add_pos hσ γ) hμ,
    neg_half_normGap, ← maxLeakageOfGap_def, noisyGapObj_eq_normGap]

/-- Pairwise order equivalence on `noisyFeasibleShifts` between exact maximal information leakage
`InformationTheory.sibsonMutualInfo ⊤` on `noisyChannelKernel` and `noisyGapObj`. -/
theorem sibsonMutualInfo_top_noisyChannelKernel_le_iff {μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hσ : 0 < σ) {s t : ℝ × ℝ × ℝ}
    (hs : s ∈ noisyFeasibleShifts μ₀ μ₁ p D) (ht : t ∈ noisyFeasibleShifts μ₀ μ₁ p D) :
    InformationTheory.sibsonMutualInfo ⊤ (binaryClassMeasure p hp0.le hp1.le)
          (noisyChannelKernel μ₀ μ₁ σ s.1 s.2.1 s.2.2) ≤
        InformationTheory.sibsonMutualInfo ⊤ (binaryClassMeasure p hp0.le hp1.le)
          (noisyChannelKernel μ₀ μ₁ σ t.1 t.2.1 t.2.2) ↔
      noisyGapObj (μ₁ - μ₀) σ (s.1 + s.2.1) s.2.2 ≤
        noisyGapObj (μ₁ - μ₀) σ (t.1 + t.2.1) t.2.2 := by
  have hμs := ((mem_noisyFeasibleShifts _ _ _ _ _ _ _).1 hs).2.2.2.2
  have hμt := ((mem_noisyFeasibleShifts _ _ _ _ _ _ _).1 ht).2.2.2.2
  have hgs : 0 ≤ noisyGapObj (μ₁ - μ₀) σ (s.1 + s.2.1) s.2.2 := by
    rw [noisyGapObj_eq_normGap]
    exact normGap_nonneg hμs (sqrt_var_add_pos hσ s.2.2)
  have hgt : 0 ≤ noisyGapObj (μ₁ - μ₀) σ (t.1 + t.2.1) t.2.2 := by
    rw [noisyGapObj_eq_normGap]
    exact normGap_nonneg hμt (sqrt_var_add_pos hσ t.2.2)
  rw [sibsonMutualInfo_top_noisyChannelKernel hp0 hp1 hσ hμs,
    sibsonMutualInfo_top_noisyChannelKernel hp0 hp1 hσ hμt,
    ENNReal.ofReal_le_ofReal_iff (maxLeakageOfGap_nonneg hgt),
    strictMonoOn_maxLeakageOfGap.le_iff_le hgs hgt]

/-- Exact minimizer equivalence (`IsMinOn`) on `noisyFeasibleShifts μ₀ μ₁ p D` between maximal
information leakage `InformationTheory.sibsonMutualInfo ⊤` on `noisyChannelKernel` and
`noisyGapObj`. -/
theorem isMinOn_sibsonMutualInfo_top_noisyChannelKernel_iff {μ₀ μ₁ p D σ : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hσ : 0 < σ) {tStar : ℝ × ℝ × ℝ}
    (htStar : tStar ∈ noisyFeasibleShifts μ₀ μ₁ p D) :
    IsMinOn (fun t : ℝ × ℝ × ℝ ↦ InformationTheory.sibsonMutualInfo ⊤
          (binaryClassMeasure p hp0.le hp1.le)
          (noisyChannelKernel μ₀ μ₁ σ t.1 t.2.1 t.2.2))
        (noisyFeasibleShifts μ₀ μ₁ p D) tStar ↔
      IsMinOn (fun t : ℝ × ℝ × ℝ ↦ noisyGapObj (μ₁ - μ₀) σ (t.1 + t.2.1) t.2.2)
        (noisyFeasibleShifts μ₀ μ₁ p D) tStar :=
  ⟨fun h _ ht ↦ (sibsonMutualInfo_top_noisyChannelKernel_le_iff hp0 hp1 hσ htStar ht).1 (h ht),
   fun h _ ht ↦ (sibsonMutualInfo_top_noisyChannelKernel_le_iff hp0 hp1 hσ htStar ht).2 (h ht)⟩

end NoisySibsonReduction

/-! ### Erratum Counterexample for Omitted Mean-Ordering Constraint -/

section OmittedMeanOrderingErratum

/-- Reversed-mean point `(2, 0, 0)` belongs to `noisyDistortionSet (1/2) 100` but violates
`μ₀' ≤ μ₁'`, hence lies outside `noisyFeasibleShifts 0 1 (1/2) 100`. -/
theorem noisyDistortion_badPoint_not_feasible :
    ((2 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ noisyDistortionSet (1 / 2) 100 ∧
      ((2 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ noisyFeasibleShifts 0 1 (1 / 2) 100 := by
  rw [mem_noisyDistortionSet, mem_noisyFeasibleShifts]
  norm_num

/-- Counterexample to omitting the mean-ordering constraint $\mu_0' \le \mu_1'$: with
$\tilde{p} = 1/2$, $\mu_0 = 0$, $\mu_1 = 1$, $\sigma = 1$, and $D = 100$, the shift `(2, 0, 0)`
belongs to `noisyDistortionSet` and strictly beats `(1, 0, 0)` in `noisyGapObj` (`-1 < 0`), yet
`(1, 0, 0)` achieves zero leakage $I_\infty(C; Z) = 0$ and $I_\alpha(C; Z) = 0$ for every finite
order $\alpha > 1$, whereas `(2, 0, 0)` incurs strictly positive leakage
$I_\infty(C; Z) = \log(2 Q(-1/2)) > 0$ and $I_\alpha(C; Z) > 0$ for every $\alpha > 1$. -/
theorem noisy_omitted_mean_ordering_counterexample :
    let hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let μ := binaryClassMeasure (1 / 2) hp0 hp1
    ((2 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ noisyDistortionSet (1 / 2) 100 ∧
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ noisyFeasibleShifts 0 1 (1 / 2) 100 ∧
      noisyGapObj (1 - 0) 1 (2 + 0) 0 = -1 ∧
      noisyGapObj (1 - 0) 1 (1 + 0) 0 = 0 ∧
      noisyGapObj (1 - 0) 1 (2 + 0) 0 < noisyGapObj (1 - 0) 1 (1 + 0) 0 ∧
      InformationTheory.sibsonMutualInfo ⊤ μ (noisyChannelKernel 0 1 1 1 0 0) = 0 ∧
      InformationTheory.sibsonMutualInfo ⊤ μ (noisyChannelKernel 0 1 1 2 0 0) =
        ENNReal.ofReal (Real.log (2 * ProbabilityTheory.gaussianQ (-1 / 2))) ∧
      0 < InformationTheory.sibsonMutualInfo ⊤ μ (noisyChannelKernel 0 1 1 2 0 0) ∧
      InformationTheory.sibsonMutualInfo ⊤ μ (noisyChannelKernel 0 1 1 1 0 0) <
        InformationTheory.sibsonMutualInfo ⊤ μ (noisyChannelKernel 0 1 1 2 0 0) ∧
      (∀ α : ℝ, 1 < α →
        InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) μ
            (noisyChannelKernel 0 1 1 1 0 0) = 0 ∧
          0 < InformationTheory.sibsonMutualInfo (ENNReal.ofReal α) μ
            (noisyChannelKernel 0 1 1 2 0 0)) := by
  intro hp0 hp1 μ
  have hp0' : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1' : (1 / 2 : ℝ) < 1 := by norm_num
  have hgood_mem : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ noisyFeasibleShifts 0 1 (1 / 2) 100 := by
    rw [mem_noisyFeasibleShifts]; norm_num
  have hgap1 : noisyGapObj (1 - 0) 1 (2 + 0) 0 = -1 := by simp [noisyGapObj_def]; norm_num
  have hgap2 : noisyGapObj (1 - 0) 1 (1 + 0) 0 = 0 := by simp [noisyGapObj_def]
  have hkern1 : noisyChannelKernel 0 1 1 1 0 0 =
      ProbabilityTheory.Kernel.const (Fin 2)
        (ProbabilityTheory.gaussianReal 1 (gaussianVar 1)) := by
    rw [noisyChannelKernel_eq]
    ext c
    have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 + 0 ^ 2) = 1 := by norm_num
    rw [zero_add, sub_zero, hsqrt, gaussianBinaryKernel_apply]
    fin_cases c <;> simp
  have hI1 : InformationTheory.sibsonMutualInfo ⊤ μ (noisyChannelKernel 0 1 1 1 0 0) = 0 := by
    rw [hkern1, InformationTheory.sibsonMutualInfo_const]
  have hkern2 : noisyChannelKernel 0 1 1 2 0 0 = gaussianBinaryKernel 2 1 1 := by
    rw [noisyChannelKernel_eq, zero_add, sub_zero, show Real.sqrt ((1 : ℝ) ^ 2 + 0 ^ 2) = 1 by
      norm_num]
  have hI2 : InformationTheory.sibsonMutualInfo ⊤ μ (noisyChannelKernel 0 1 1 2 0 0) =
      ENNReal.ofReal (Real.log (2 * ProbabilityTheory.gaussianQ (-1 / 2))) := by
    rw [hkern2, InformationTheory.sibsonMutualInfo_top_eq_of_withDensity μ volume
      (gaussianBinaryKernel 2 1 1) (gaussianBinaryPDF 2 1 1)
      (fun c ↦ measurable_gaussianBinaryPDF 2 1 1 c)
      (fun c ↦ gaussianBinaryKernel_eq_withDensity one_ne_zero c)]
    congr 2
    have hmax : InformationTheory.maximalLeakageIntegrand μ (gaussianBinaryPDF 2 1 1) =
        fun z : ℝ ↦ ENNReal.ofReal
          (max (ProbabilityTheory.gaussianPDFReal 2 (gaussianVar 1) z)
            (ProbabilityTheory.gaussianPDFReal 1 (gaussianVar 1) z)) :=
      funext (maximalLeakageIntegrand_gaussianBinaryPDF hp0' hp1')
    have hint_max : Integrable (fun z : ℝ ↦
        max (ProbabilityTheory.gaussianPDFReal 2 (gaussianVar 1) z)
          (ProbabilityTheory.gaussianPDFReal 1 (gaussianVar 1) z)) :=
      (ProbabilityTheory.integrable_gaussianPDFReal 2 (gaussianVar 1)).sup
        (ProbabilityTheory.integrable_gaussianPDFReal 1 (gaussianVar 1))
    rw [InformationTheory.maximalLeakagePartition_def, hmax,
      ← ofReal_integral_eq_lintegral_ofReal hint_max (Eventually.of_forall fun z ↦
        le_max_of_le_left (ProbabilityTheory.gaussianPDFReal_nonneg _ _ z)),
      ENNReal.toReal_ofReal (integral_nonneg fun z ↦
        le_max_of_le_left (ProbabilityTheory.gaussianPDFReal_nonneg _ _ z)),
      ← integral_add_compl (measurableSet_Iic (a := (3 / 2 : ℝ))) hint_max, Set.compl_Iic]
    have hcmp : ∀ z : ℝ,
        ProbabilityTheory.gaussianPDFReal 2 (gaussianVar 1) z ≤
          ProbabilityTheory.gaussianPDFReal 1 (gaussianVar 1) z ↔ z ≤ 3 / 2 := fun z ↦ by
      rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
      simp only [coe_gaussianVar, one_pow, mul_one]
      rw [mul_le_mul_iff_right₀ (by positivity : 0 < (Real.sqrt (2 * Real.pi))⁻¹), Real.exp_le_exp]
      constructor <;> intro h <;> linarith
    have hleft :
        ∫ z in Set.Iic (3 / 2 : ℝ),
            max (ProbabilityTheory.gaussianPDFReal 2 (gaussianVar 1) z)
              (ProbabilityTheory.gaussianPDFReal 1 (gaussianVar 1) z) =
          ProbabilityTheory.gaussianQ (-1 / 2) := by
      rw [setIntegral_congr_fun measurableSet_Iic fun z hz ↦ max_eq_right ((hcmp z).2 hz),
        integral_Iic_gaussianPDFReal_eq_gaussianQ one_pos (3 / 2)]
      norm_num
    have hright :
        ∫ z in Set.Ioi (3 / 2 : ℝ),
            max (ProbabilityTheory.gaussianPDFReal 2 (gaussianVar 1) z)
              (ProbabilityTheory.gaussianPDFReal 1 (gaussianVar 1) z) =
          ProbabilityTheory.gaussianQ (-1 / 2) := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun z hz ↦
          max_eq_left (le_of_not_ge (mt (hcmp z).1 (not_le.2 hz))),
        integral_Ioi_gaussianPDFReal_eq_gaussianQ one_pos (3 / 2)]
      norm_num
    rw [hleft, hright]; ring
  have hQ_gt : 1 < 2 * ProbabilityTheory.gaussianQ (-1 / 2) := by
    have hq : 1 / 2 < ProbabilityTheory.gaussianQ (-1 / 2) := by
      rw [← ProbabilityTheory.gaussianQ_zero]
      exact ProbabilityTheory.strictAnti_gaussianQ (by norm_num)
    linarith
  have hI2_pos : 0 < InformationTheory.sibsonMutualInfo ⊤ μ (noisyChannelKernel 0 1 1 2 0 0) :=
    hI2 ▸ ENNReal.ofReal_pos.2 (Real.log_pos hQ_gt)
  refine ⟨noisyDistortion_badPoint_not_feasible.1, hgood_mem, hgap1, hgap2, by linarith,
    hI1, hI2, hI2_pos, by rwa [hI1], fun α hα ↦ ?_⟩
  have hα_ne : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 (zero_lt_one.trans hα)).ne'
  refine ⟨?_, ?_⟩
  · rw [hkern1, InformationTheory.sibsonMutualInfo_const]
  · rw [hkern2, pos_iff_ne_zero]
    exact mt (sibsonMutualInfo_gaussianBinaryKernel_eq_zero_iff hα_ne hp0' hp1' 1).1
      (by norm_num)

end OmittedMeanOrderingErratum

/-! ### Exact First- and Second-Order Fréchet Derivatives and Hessian Matrix -/

section HessianCalculus

/-- First partial derivative of `noisyGapObj` with respect to $\beta$:
$\partial f / \partial \beta = -(\sigma^2 + \gamma^2)^{-1/2}$. -/
noncomputable def noisyGapDβ (σ γ : ℝ) : ℝ := -((σ ^ 2 + γ ^ 2) ^ (-(1 / 2 : ℝ)))

/-- Definitional unfolding of `noisyGapDβ`. -/
theorem noisyGapDβ_def (σ γ : ℝ) :
    noisyGapDβ σ γ = -((σ ^ 2 + γ ^ 2) ^ (-(1 / 2 : ℝ))) := (rfl)

/-- First partial derivative of `noisyGapObj` with respect to $\gamma$:
$\partial f / \partial \gamma = -(\Delta - \beta)\gamma / (\sigma^2 + \gamma^2)^{3/2}$. -/
noncomputable def noisyGapDγ (Δ σ β γ : ℝ) : ℝ :=
  -(Δ - β) * γ / (σ ^ 2 + γ ^ 2) ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `noisyGapDγ`. -/
theorem noisyGapDγ_def (Δ σ β γ : ℝ) :
    noisyGapDγ Δ σ β γ = -(Δ - β) * γ / (σ ^ 2 + γ ^ 2) ^ (3 / 2 : ℝ) := (rfl)

/-- Fréchet derivative linear map of `fun x : ℝ × ℝ ↦ noisyGapObj Δ σ x.1 x.2` at `(β, γ)`. -/
noncomputable def noisyGapGradCLM (Δ σ β γ : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (noisyGapDβ σ γ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (noisyGapDγ Δ σ β γ) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Definitional unfolding of `noisyGapGradCLM`. -/
theorem noisyGapGradCLM_def (Δ σ β γ : ℝ) :
    noisyGapGradCLM Δ σ β γ =
      (noisyGapDβ σ γ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (noisyGapDγ Δ σ β γ) • ContinuousLinearMap.snd ℝ ℝ ℝ := (rfl)

/-- Evaluation of `noisyGapGradCLM` on a tangent vector `v : ℝ × ℝ`. -/
@[simp]
theorem noisyGapGradCLM_apply (Δ σ β γ : ℝ) (v : ℝ × ℝ) :
    noisyGapGradCLM Δ σ β γ v = noisyGapDβ σ γ * v.1 + noisyGapDγ Δ σ β γ * v.2 := by
  simp [noisyGapGradCLM_def]

/-- Exact total Fréchet derivative `HasFDerivAt` of `noisyGapObj` on $\mathbb{R} \times \mathbb{R}$
for any $\sigma > 0$. -/
theorem hasFDerivAt_noisyGapObj {σ : ℝ} (hσ : 0 < σ) (Δ β γ : ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ noisyGapObj Δ σ x.1 x.2)
      (noisyGapGradCLM Δ σ β γ) (β, γ) := by
  have hv_pos : 0 < σ ^ 2 + γ ^ 2 := var_add_pos hσ γ
  have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ Δ - x.1)
      ((-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (β, γ) := by
    refine ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (β, γ))).const_sub Δ).congr_fderiv
      ?_
    ext <;> simp
  have hinv_d : HasDerivAt (fun g : ℝ ↦ (σ ^ 2 + g ^ 2) ^ (-(1 / 2 : ℝ)))
      (-γ * (σ ^ 2 + γ ^ 2) ^ (-(3 / 2 : ℝ))) γ :=
    (hasDerivAt_var_add_rpow hσ γ (-(1 / 2 : ℝ))).congr_deriv (by norm_num)
  have hsnd : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (β, γ) :=
    hasFDerivAt_snd
  have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ (Real.sqrt (σ ^ 2 + x.2 ^ 2))⁻¹)
      ((-γ * (σ ^ 2 + γ ^ 2) ^ (-(3 / 2 : ℝ))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (β, γ) := by
    have hfun : (fun x : ℝ × ℝ ↦ (Real.sqrt (σ ^ 2 + x.2 ^ 2))⁻¹) =
        fun x : ℝ × ℝ ↦ (σ ^ 2 + x.2 ^ 2) ^ (-(1 / 2 : ℝ)) :=
      funext fun x ↦ (rpow_neg_half_eq_inv_sqrt (by positivity)).symm
    rw [hfun]
    exact hinv_d.comp_hasFDerivAt (β, γ) hsnd
  have hprod : (fun x : ℝ × ℝ ↦ noisyGapObj Δ σ x.1 x.2) =
      fun x : ℝ × ℝ ↦ (Δ - x.1) * (Real.sqrt (σ ^ 2 + x.2 ^ 2))⁻¹ :=
    funext fun x ↦ by rw [noisyGapObj_def, div_eq_mul_inv]
  rw [hprod]
  refine (h1.mul h2).congr_fderiv ?_
  ext <;> simp [noisyGapDβ_def, noisyGapDγ_def, Real.sqrt_eq_rpow, Real.rpow_neg hv_pos.le,
    div_eq_mul_inv]
  ring

/-- Partial derivative of `noisyGapObj` with respect to $\beta$. -/
theorem hasDerivAt_noisyGapObj_left {σ : ℝ} (hσ : 0 < σ) (Δ β γ : ℝ) :
    HasDerivAt (fun b : ℝ ↦ noisyGapObj Δ σ b γ) (noisyGapDβ σ γ) β := by
  have hline : HasDerivAt (fun b : ℝ ↦ (b, γ)) (1, 0) β :=
    (hasDerivAt_id β).prodMk (hasDerivAt_const β γ)
  refine ((hasFDerivAt_noisyGapObj hσ Δ β γ).comp_hasDerivAt β hline).congr_deriv ?_
  simp

/-- Partial derivative of `noisyGapObj` with respect to $\gamma$. -/
theorem hasDerivAt_noisyGapObj_right {σ : ℝ} (hσ : 0 < σ) (Δ β γ : ℝ) :
    HasDerivAt (fun g : ℝ ↦ noisyGapObj Δ σ β g) (noisyGapDγ Δ σ β γ) γ := by
  have hline : HasDerivAt (fun g : ℝ ↦ (β, g)) (0, 1) γ :=
    (hasDerivAt_const γ β).prodMk (hasDerivAt_id γ)
  refine ((hasFDerivAt_noisyGapObj hσ Δ β γ).comp_hasDerivAt γ hline).congr_deriv ?_
  simp

/-- Mixed second partial derivative $\partial^2 f / \partial \beta \partial \gamma =
\gamma / (\sigma^2 + \gamma^2)^{3/2}$. -/
noncomputable def noisyGapDβγ (σ γ : ℝ) : ℝ := γ / (σ ^ 2 + γ ^ 2) ^ (3 / 2 : ℝ)

/-- Definitional unfolding of `noisyGapDβγ`. -/
theorem noisyGapDβγ_def (σ γ : ℝ) :
    noisyGapDβγ σ γ = γ / (σ ^ 2 + γ ^ 2) ^ (3 / 2 : ℝ) := (rfl)

/-- Pure second partial derivative with respect to $\gamma$:
$\partial^2 f / \partial \gamma^2 = (\Delta - \beta)(2\gamma^2 - \sigma^2) /
  (\sigma^2 + \gamma^2)^{5/2}$. -/
noncomputable def noisyGapDγγ (Δ σ β γ : ℝ) : ℝ :=
  (Δ - β) * (2 * γ ^ 2 - σ ^ 2) / (σ ^ 2 + γ ^ 2) ^ (5 / 2 : ℝ)

/-- Definitional unfolding of `noisyGapDγγ`. -/
theorem noisyGapDγγ_def (Δ σ β γ : ℝ) :
    noisyGapDγγ Δ σ β γ = (Δ - β) * (2 * γ ^ 2 - σ ^ 2) / (σ ^ 2 + γ ^ 2) ^ (5 / 2 : ℝ) := (rfl)

/-- Factored representation of the pure second partial derivative `noisyGapDγγ` for $\sigma > 0$:
`noisyGapDγγ Δ σ β γ` equals `(Δ - β) * (-1 / 2) * (σ ^ 2 + γ ^ 2) ^ (-(3 / 2 : ℝ))` multiplied by
`(-3 / 2) * (4 * γ ^ 2 / (σ ^ 2 + γ ^ 2)) + 2`. -/
theorem noisyGapDγγ_eq_paper {σ : ℝ} (hσ : 0 < σ) (Δ β γ : ℝ) :
    noisyGapDγγ Δ σ β γ =
      (Δ - β) * (-1 / 2) * (σ ^ 2 + γ ^ 2) ^ (-(3 / 2 : ℝ)) *
        ((-3 / 2) * (4 * γ ^ 2 / (σ ^ 2 + γ ^ 2)) + 2) := by
  have hv_pos : 0 < σ ^ 2 + γ ^ 2 := var_add_pos hσ γ
  have hv_ne : σ ^ 2 + γ ^ 2 ≠ 0 := hv_pos.ne'
  rw [noisyGapDγγ_def, Real.rpow_neg hv_pos.le,
    show (σ ^ 2 + γ ^ 2) ^ (5 / 2 : ℝ) = (σ ^ 2 + γ ^ 2) ^ (3 / 2 : ℝ) * (σ ^ 2 + γ ^ 2) by
      rw [← Real.rpow_add_one hv_ne]; norm_num]
  have hpow_ne : (σ ^ 2 + γ ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hv_pos _).ne'
  field_simp [hv_ne, hpow_ne]
  ring

/-- Hessian matrix $\nabla^2 f(\beta, \gamma)$ of `noisyGapObj` on $\mathbb{R} \times \mathbb{R}$.
-/
noncomputable def noisyHessian (Δ σ β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => noisyGapDβγ σ γ
    | 1, 0 => noisyGapDβγ σ γ
    | 1, 1 => noisyGapDγγ Δ σ β γ

/-- Definitional unfolding of `noisyHessian`. -/
theorem noisyHessian_def (Δ σ β γ : ℝ) :
    noisyHessian Δ σ β γ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => noisyGapDβγ σ γ
        | 1, 0 => noisyGapDβγ σ γ
        | 1, 1 => noisyGapDγγ Δ σ β γ := (rfl)

/-- `(0, 0)` entry of `noisyHessian`. -/
@[simp]
theorem noisyHessian_zero_zero (Δ σ β γ : ℝ) : noisyHessian Δ σ β γ 0 0 = 0 := by
  rw [noisyHessian_def]; rfl

/-- `(0, 1)` entry of `noisyHessian`. -/
@[simp]
theorem noisyHessian_zero_one (Δ σ β γ : ℝ) :
    noisyHessian Δ σ β γ 0 1 = noisyGapDβγ σ γ := by
  rw [noisyHessian_def]; rfl

/-- `(1, 0)` entry of `noisyHessian`. -/
@[simp]
theorem noisyHessian_one_zero (Δ σ β γ : ℝ) :
    noisyHessian Δ σ β γ 1 0 = noisyGapDβγ σ γ := by
  rw [noisyHessian_def]; rfl

/-- `(1, 1)` entry of `noisyHessian`. -/
@[simp]
theorem noisyHessian_one_one (Δ σ β γ : ℝ) :
    noisyHessian Δ σ β γ 1 1 = noisyGapDγγ Δ σ β γ := by
  rw [noisyHessian_def]; rfl

/-- Symmetry of `noisyHessian`. -/
theorem noisyHessian_transpose (Δ σ β γ : ℝ) :
    (noisyHessian Δ σ β γ)ᵀ = noisyHessian Δ σ β γ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Continuous linear map on $\mathbb{R} \times \mathbb{R}$ corresponding to `noisyHessian`. -/
noncomputable def noisyHessianCLM (Δ σ β γ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prod
    ((noisyGapDβγ σ γ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    ((noisyGapDβγ σ γ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (noisyGapDγγ Δ σ β γ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Definitional unfolding of `noisyHessianCLM`. -/
theorem noisyHessianCLM_def (Δ σ β γ : ℝ) :
    noisyHessianCLM Δ σ β γ =
      ContinuousLinearMap.prod
        ((noisyGapDβγ σ γ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((noisyGapDβγ σ γ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (noisyGapDγγ Δ σ β γ) • ContinuousLinearMap.snd ℝ ℝ ℝ) := (rfl)

/-- Component evaluation of `noisyHessianCLM` in terms of `noisyHessian` entries. -/
@[simp]
theorem noisyHessianCLM_apply (Δ σ β γ : ℝ) (v : ℝ × ℝ) :
    noisyHessianCLM Δ σ β γ v =
      (noisyHessian Δ σ β γ 0 0 * v.1 + noisyHessian Δ σ β γ 0 1 * v.2,
       noisyHessian Δ σ β γ 1 0 * v.1 + noisyHessian Δ σ β γ 1 1 * v.2) := by
  simp [noisyHessianCLM_def]

/-- Total Fréchet derivative of $\partial f / \partial \beta$ matches row `0` of `noisyHessian`. -/
theorem hasFDerivAt_noisyGapDβ {σ : ℝ} (hσ : 0 < σ) (β γ : ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ noisyGapDβ σ x.2)
      ((noisyGapDβγ σ γ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (β, γ) := by
  have hv_pos : 0 < σ ^ 2 + γ ^ 2 := var_add_pos hσ γ
  have hd : HasDerivAt (noisyGapDβ σ) (noisyGapDβγ σ γ) γ := by
    have hfun : noisyGapDβ σ = fun g : ℝ ↦ -((σ ^ 2 + g ^ 2) ^ (-(1 / 2 : ℝ))) :=
      funext (noisyGapDβ_def σ)
    rw [hfun]
    refine (hasDerivAt_var_add_rpow hσ γ (-(1 / 2 : ℝ))).neg.congr_deriv ?_
    rw [noisyGapDβγ_def, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hv_pos.le]
    ring
  have hsnd : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (β, γ) :=
    hasFDerivAt_snd
  exact HasDerivAt.comp_hasFDerivAt (f := Prod.snd) (h₂ := noisyGapDβ σ) (β, γ) hd hsnd

/-- Total Fréchet derivative of $\partial f / \partial \gamma$ matches row `1` of `noisyHessian`.
-/
theorem hasFDerivAt_noisyGapDγ {σ : ℝ} (hσ : 0 < σ) (Δ β γ : ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ noisyGapDγ Δ σ x.1 x.2)
      ((noisyGapDβγ σ γ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (noisyGapDγγ Δ σ β γ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (β, γ) := by
  have hv_pos : 0 < σ ^ 2 + γ ^ 2 := var_add_pos hσ γ
  have hv_ne : σ ^ 2 + γ ^ 2 ≠ 0 := hv_pos.ne'
  have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ -(Δ - x.1))
      ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (β, γ) := by
    refine (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (β, γ))).const_sub Δ).neg
      ).congr_fderiv ?_
    ext <;> simp
  have hd2 : HasDerivAt (fun g : ℝ ↦ g * (σ ^ 2 + g ^ 2) ^ (-(3 / 2 : ℝ)))
      ((σ ^ 2 - 2 * γ ^ 2) / (σ ^ 2 + γ ^ 2) ^ (5 / 2 : ℝ)) γ := by
    have hgid : HasDerivAt (fun g : ℝ ↦ g) 1 γ := hasDerivAt_id γ
    have hprod := hgid.fun_mul (hasDerivAt_var_add_rpow hσ γ (-(3 / 2 : ℝ)))
    refine hprod.congr_deriv ?_
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg hv_pos.le,
      Real.rpow_neg hv_pos.le,
      show (σ ^ 2 + γ ^ 2) ^ (5 / 2 : ℝ) = (σ ^ 2 + γ ^ 2) ^ (3 / 2 : ℝ) * (σ ^ 2 + γ ^ 2) by
        rw [← Real.rpow_add_one hv_ne]; norm_num]
    have hpow_ne : (σ ^ 2 + γ ^ 2) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hv_pos _).ne'
    field_simp [hv_ne, hpow_ne]
    ring
  have hsnd : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (β, γ) :=
    hasFDerivAt_snd
  have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 * (σ ^ 2 + x.2 ^ 2) ^ (-(3 / 2 : ℝ)))
      (((σ ^ 2 - 2 * γ ^ 2) / (σ ^ 2 + γ ^ 2) ^ (5 / 2 : ℝ)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) (β, γ) :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.snd)
      (h₂ := fun g : ℝ ↦ g * (σ ^ 2 + g ^ 2) ^ (-(3 / 2 : ℝ))) (β, γ) hd2 hsnd
  have hfun : (fun x : ℝ × ℝ ↦ noisyGapDγ Δ σ x.1 x.2) =
      fun x : ℝ × ℝ ↦ -(Δ - x.1) * (x.2 * (σ ^ 2 + x.2 ^ 2) ^ (-(3 / 2 : ℝ))) :=
    funext fun x ↦ by rw [noisyGapDγ_def, Real.rpow_neg (var_add_pos hσ x.2).le]; ring
  rw [hfun]
  refine (h1.mul h2).congr_fderiv ?_
  ext <;> simp [noisyGapDβγ_def, noisyGapDγγ_def, Real.rpow_neg hv_pos.le] <;> ring

/-- Total Fréchet derivative of the gradient map equals `noisyHessianCLM`. -/
theorem hasFDerivAt_noisyGapGrad {σ : ℝ} (hσ : 0 < σ) (Δ β γ : ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ (noisyGapDβ σ x.2, noisyGapDγ Δ σ x.1 x.2))
      (noisyHessianCLM Δ σ β γ) (β, γ) := by
  rw [noisyHessianCLM_def]
  exact (hasFDerivAt_noisyGapDβ hσ β γ).prodMk (hasFDerivAt_noisyGapDγ hσ Δ β γ)

/-- Exact Hessian determinant formula: for $\sigma > 0$,
$\det(\nabla^2 f(\beta, \gamma)) = -\gamma^2 / (\sigma^2 + \gamma^2)^3$. -/
theorem det_noisyHessian {σ : ℝ} (hσ : 0 < σ) (Δ β γ : ℝ) :
    Matrix.det (noisyHessian Δ σ β γ) = -(γ ^ 2 / (σ ^ 2 + γ ^ 2) ^ 3) := by
  have hv_nonneg : 0 ≤ σ ^ 2 + γ ^ 2 := by positivity
  rw [Matrix.det_fin_two, noisyHessian_zero_zero, noisyHessian_zero_one,
    noisyHessian_one_zero, noisyHessian_one_one, zero_mul, zero_sub, noisyGapDβγ_def,
    ← sq, div_pow, ← Real.rpow_natCast ((σ ^ 2 + γ ^ 2) ^ (3 / 2 : ℝ)) 2,
    ← Real.rpow_mul hv_nonneg]
  norm_num

/-- Non-positivity of the Hessian determinant everywhere: $\det(\nabla^2 f) \le 0$. -/
theorem det_noisyHessian_nonpos {σ : ℝ} (hσ : 0 < σ) (Δ β γ : ℝ) :
    Matrix.det (noisyHessian Δ σ β γ) ≤ 0 := by
  rw [det_noisyHessian hσ Δ β γ]
  exact neg_nonpos.2 (by positivity)

/-- Strict negativity of the Hessian determinant whenever $\gamma \neq 0$ and $\sigma > 0$. -/
theorem det_noisyHessian_neg {σ : ℝ} (hσ : 0 < σ) (Δ β : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    Matrix.det (noisyHessian Δ σ β γ) < 0 := by
  rw [det_noisyHessian hσ Δ β γ, neg_lt_zero]
  exact div_pos (sq_pos_iff.2 hγ) (pow_pos (var_add_pos hσ γ) 3)

/-- At $\gamma = 0$, the Hessian determinant vanishes: $\det(\nabla^2 f(\beta, 0)) = 0$. -/
theorem det_noisyHessian_zero_at_zero (Δ σ β : ℝ) :
    Matrix.det (noisyHessian Δ σ β 0) = 0 := by
  rw [Matrix.det_fin_two, noisyHessian_zero_zero, noisyHessian_zero_one,
    noisyHessian_one_zero, zero_mul, zero_sub, noisyGapDβγ_def]
  simp

end HessianCalculus

/-! ### Indefiniteness, Concavity in $\gamma$, and Non-Convexity -/

section NonConvexityAndWitness

/-- Quadratic form indefiniteness of `noisyHessian` in `Fin 2 → ℝ`: whenever $\sigma > 0$ and
$\gamma \neq 0$, there exist directions `vPos`, `vNeg` with `0 < vPos ⬝ᵥ (H *ᵥ vPos)` and
`vNeg ⬝ᵥ (H *ᵥ vNeg) < 0`. -/
theorem noisyHessian_indefinite {σ : ℝ} (hσ : 0 < σ) (Δ β : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    (∃ vPos : Fin 2 → ℝ, 0 < vPos ⬝ᵥ (noisyHessian Δ σ β γ *ᵥ vPos)) ∧
      (∃ vNeg : Fin 2 → ℝ, vNeg ⬝ᵥ (noisyHessian Δ σ β γ *ᵥ vNeg) < 0) := by
  set b : ℝ := noisyGapDβγ σ γ
  set c : ℝ := noisyGapDγγ Δ σ β γ
  have hb_ne : b ≠ 0 := by
    rw [show b = noisyGapDβγ σ γ from rfl, noisyGapDβγ_def]
    exact div_ne_zero hγ (Real.rpow_pos_of_pos (var_add_pos hσ γ) _).ne'
  have hquad : ∀ v0 v1 : ℝ,
      ![v0, v1] ⬝ᵥ (noisyHessian Δ σ β γ *ᵥ ![v0, v1]) = 2 * b * v0 * v1 + c * v1 ^ 2 := by
    intro v0 v1; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, b, c]; ring
  refine ⟨⟨![(1 - c) / (2 * b), 1], ?_⟩, ⟨![(-1 - c) / (2 * b), 1], ?_⟩⟩
  · rw [hquad]; field_simp [hb_ne]; norm_num
  · rw [hquad]; field_simp [hb_ne]; norm_num

/-- Equivalent quadratic-form indefiniteness stated directly on `ℝ × ℝ` via `noisyHessianCLM`. -/
theorem noisyHessianCLM_indefinite {σ : ℝ} (hσ : 0 < σ) (Δ β : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    (∃ vPos : ℝ × ℝ,
        0 < vPos.1 * (noisyHessianCLM Δ σ β γ vPos).1 +
          vPos.2 * (noisyHessianCLM Δ σ β γ vPos).2) ∧
      (∃ vNeg : ℝ × ℝ,
        vNeg.1 * (noisyHessianCLM Δ σ β γ vNeg).1 +
          vNeg.2 * (noisyHessianCLM Δ σ β γ vNeg).2 < 0) := by
  obtain ⟨⟨vPos, hvPos⟩, ⟨vNeg, hvNeg⟩⟩ := noisyHessian_indefinite hσ Δ β hγ
  have hq : ∀ w : Fin 2 → ℝ,
      w 0 * (noisyHessianCLM Δ σ β γ (w 0, w 1)).1 +
          w 1 * (noisyHessianCLM Δ σ β γ (w 0, w 1)).2 =
        w ⬝ᵥ (noisyHessian Δ σ β γ *ᵥ w) := fun w ↦ by
    simp [noisyHessianCLM_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  exact ⟨⟨(vPos 0, vPos 1), by rwa [hq]⟩, ⟨(vNeg 0, vNeg 1), by rwa [hq]⟩⟩

/-- First derivative along an affine line $t \mapsto x_0 + t \cdot v$. -/
theorem hasDerivAt_noisyGapObj_line {σ : ℝ} (hσ : 0 < σ) (Δ : ℝ) (x₀ v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ noisyGapObj Δ σ (x₀.1 + s * v.1) (x₀.2 + s * v.2))
      (noisyGapGradCLM Δ σ (x₀.1 + t * v.1) (x₀.2 + t * v.2) v) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x₀.1 + s * v.1) v.1 t := by
    simpa using ((hasDerivAt_id t).mul_const v.1).const_add x₀.1
  have h2 : HasDerivAt (fun s : ℝ ↦ x₀.2 + s * v.2) v.2 t := by
    simpa using ((hasDerivAt_id t).mul_const v.2).const_add x₀.2
  exact (hasFDerivAt_noisyGapObj hσ Δ (x₀.1 + t * v.1) (x₀.2 + t * v.2)).comp_hasDerivAt t
    (h1.prodMk h2)

/-- Second derivative along $t \mapsto x_0 + t \cdot v$ equals the Hessian quadratic form
$v^T H(x_0 + t v) v$. -/
theorem hasDerivAt_noisyGapObj_line_deriv {σ : ℝ} (hσ : 0 < σ) (Δ : ℝ) (x₀ v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ noisyGapGradCLM Δ σ (x₀.1 + s * v.1) (x₀.2 + s * v.2) v)
      (![v.1, v.2] ⬝ᵥ (noisyHessian Δ σ (x₀.1 + t * v.1) (x₀.2 + t * v.2) *ᵥ ![v.1, v.2])) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x₀.1 + s * v.1) v.1 t := by
    simpa using ((hasDerivAt_id t).mul_const v.1).const_add x₀.1
  have h2 : HasDerivAt (fun s : ℝ ↦ x₀.2 + s * v.2) v.2 t := by
    simpa using ((hasDerivAt_id t).mul_const v.2).const_add x₀.2
  have hline : HasDerivAt (fun s : ℝ ↦ (x₀.1 + s * v.1, x₀.2 + s * v.2)) v t := h1.prodMk h2
  have hdβ : HasDerivAt (fun s : ℝ ↦ noisyGapDβ σ (x₀.2 + s * v.2))
      (noisyGapDβγ σ (x₀.2 + t * v.2) * v.2) t := by
    refine ((hasFDerivAt_noisyGapDβ hσ (x₀.1 + t * v.1) (x₀.2 + t * v.2)).comp_hasDerivAt
      t hline).congr_deriv ?_
    simp
  have hdγ : HasDerivAt (fun s : ℝ ↦ noisyGapDγ Δ σ (x₀.1 + s * v.1) (x₀.2 + s * v.2))
      (noisyGapDβγ σ (x₀.2 + t * v.2) * v.1 +
        noisyGapDγγ Δ σ (x₀.1 + t * v.1) (x₀.2 + t * v.2) * v.2) t := by
    refine ((hasFDerivAt_noisyGapDγ hσ Δ (x₀.1 + t * v.1) (x₀.2 + t * v.2)).comp_hasDerivAt
      t hline).congr_deriv ?_
    simp
  have hcomb := (hdβ.mul_const v.1).fun_add (hdγ.mul_const v.2)
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [noisyGapGradCLM_apply])).congr_deriv ?_
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- **Topological non-convexity at any neighborhood of a point with $\gamma \neq 0$**:
for any $\sigma > 0$, $\Delta \in \mathbb{R}$, any point $(\beta, \gamma)$ with $\gamma \neq 0$,
and any $U \in \mathcal{N}(\beta, \gamma)$, `Function.uncurry (noisyGapObj Δ σ)` is not convex
on $U$. -/
theorem not_convexOn_noisyGapObj_of_mem_nhds {σ : ℝ} (hσ : 0 < σ) (Δ β : ℝ) {γ : ℝ}
    (hγ : γ ≠ 0) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 (β, γ)) :
    ¬ ConvexOn ℝ U (Function.uncurry (noisyGapObj Δ σ)) := by
  intro hconv
  obtain ⟨v, hv⟩ := (noisyHessianCLM_indefinite hσ Δ β hγ).2
  set q : ℝ := ![v.1, v.2] ⬝ᵥ (noisyHessian Δ σ β γ *ᵥ ![v.1, v.2])
  have hq_neg : q < 0 := by
    dsimp only [q]
    rwa [show ![v.1, v.2] ⬝ᵥ (noisyHessian Δ σ β γ *ᵥ ![v.1, v.2]) =
      v.1 * (noisyHessianCLM Δ σ β γ v).1 + v.2 * (noisyHessianCLM Δ σ β γ v).2 by
      simp [noisyHessianCLM_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two]]
  let g : ℝ → ℝ := fun t ↦ noisyGapObj Δ σ (β + t * v.1) (γ + t * v.2)
  let g' : ℝ → ℝ := fun t ↦ noisyGapGradCLM Δ σ (β + t * v.1) (γ + t * v.2) v
  let h : ℝ → ℝ := fun t ↦ g t - g 0 - g' 0 * t
  let h' : ℝ → ℝ := fun t ↦ g' t - g' 0
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ g 0 + g' 0 * s) (g' 0) t := by
      simpa using ((hasDerivAt_id t).const_mul (g' 0)).const_add (g 0)
    exact ((hasDerivAt_noisyGapObj_line hσ Δ (β, γ) v t).fun_sub hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only [h]; ring)
  have hh'_deriv0 : HasDerivAt h' q 0 := by
    simpa [h', g', q] using (hasDerivAt_noisyGapObj_line_deriv hσ Δ (β, γ) v 0).sub_const (g' 0)
  have hline_cont : Continuous (fun t : ℝ ↦ (β + t * v.1, γ + t * v.2)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  have hmem_nhds : {t : ℝ | (β + t * v.1, γ + t * v.2) ∈ U} ∈ 𝓝 (0 : ℝ) :=
    hline_cont.continuousAt.preimage_mem_nhds (by simpa using hU)
  have hslope_nhds : {t : ℝ | t ≠ 0 → slope h' 0 t < q / 2} ∈ 𝓝 (0 : ℝ) :=
    eventually_nhdsWithin_iff.1 ((hasDerivAt_iff_tendsto_slope.1 hh'_deriv0).eventually
      (eventually_lt_nhds (by linarith)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hmem_nhds hslope_nhds)
  set t₀ : ℝ := δ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ_pos
  have ht₀_lt : t₀ < δ := half_lt_self hδ_pos
  have ht₀_mem : (β + t₀ * v.1, γ + t₀ * v.2) ∈ U :=
    (hδ (mem_ball_zero_iff.2 (by rw [Real.norm_of_nonneg ht₀_pos.le]; exact ht₀_lt))).1
  have hnt₀_mem : (β + (-t₀) * v.1, γ + (-t₀) * v.2) ∈ U :=
    (hδ (mem_ball_zero_iff.2 (by
      rw [Real.norm_of_nonpos (neg_nonpos.2 ht₀_pos.le), neg_neg]; exact ht₀_lt))).1
  have h_pos_neg : ∀ s ∈ Set.Ioo (0 : ℝ) t₀, h' s < 0 := fun s hs ↦ by
    have hsp := (hδ (mem_ball_zero_iff.2 (by
      rw [Real.norm_of_nonneg hs.1.le]; exact hs.2.trans ht₀_lt))).2 hs.1.ne'
    rw [slope_def_field, sub_zero, show h' 0 = 0 by simp [h'], sub_zero,
      div_lt_iff₀ hs.1] at hsp
    nlinarith [hs.1, hq_neg]
  have h_neg_pos : ∀ s ∈ Set.Ioo (-t₀) (0 : ℝ), 0 < h' s := fun s hs ↦ by
    have hsp := (hδ (mem_ball_zero_iff.2 (by
      rw [Real.norm_of_nonpos hs.2.le]; linarith [hs.1, ht₀_lt]))).2 hs.2.ne
    rw [slope_def_field, sub_zero, show h' 0 = 0 by simp [h'], sub_zero,
      div_lt_iff_of_neg hs.2] at hsp
    nlinarith [hs.2, hq_neg]
  have hh_cont : Continuous h := Differentiable.continuous fun t ↦ (hh_deriv t).differentiableAt
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope h h' ht₀_pos hh_cont.continuousOn
    (fun t _ ↦ hh_deriv t)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope h h' (neg_lt_zero.2 ht₀_pos)
    hh_cont.continuousOn (fun t _ ↦ hh_deriv t)
  have hh0 : h 0 = 0 := by simp [h]
  have hht₀_neg : h t₀ < 0 := by
    have hlt := h_pos_neg c₁ hc₁
    rwa [hslope₁, hh0, sub_zero, sub_zero, div_lt_iff₀ ht₀_pos, zero_mul] at hlt
  have hhnt₀_neg : h (-t₀) < 0 := by
    have hgt := h_neg_pos c₂ hc₂
    rwa [hslope₂, hh0, zero_sub, zero_sub, neg_neg, lt_div_iff₀ ht₀_pos, zero_mul, neg_pos] at hgt
  have hmid_lt : g t₀ + g (-t₀) < 2 * g 0 := by
    have hsum : h t₀ + h (-t₀) = g t₀ + g (-t₀) - 2 * g 0 := by dsimp only [h]; ring
    linarith
  have hmid_le : g 0 ≤ (1 / 2 : ℝ) * g t₀ + (1 / 2 : ℝ) * g (-t₀) := by
    have hineq := hconv.2 ht₀_mem hnt₀_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hpt : (1 / 2 : ℝ) • (β + t₀ * v.1, γ + t₀ * v.2) +
        (1 / 2 : ℝ) • (β + (-t₀) * v.1, γ + (-t₀) * v.2) = (β, γ) := by
      ext <;> simp <;> ring
    rw [hpt] at hineq
    simpa [g] using hineq
  linarith

/-- Non-convexity of `noisyGapObj Δ σ` on ANY set `U ⊆ ℝ × ℝ` with nonempty interior. -/
theorem not_convexOn_noisyGapObj_of_interior_nonempty {σ : ℝ} (hσ : 0 < σ) (Δ : ℝ)
    {U : Set (ℝ × ℝ)} (hU : (interior U).Nonempty) :
    ¬ ConvexOn ℝ U (Function.uncurry (noisyGapObj Δ σ)) := by
  obtain ⟨⟨β, γ⟩, hmem⟩ := hU
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 isOpen_interior (β, γ) hmem
  by_cases hγ : γ = 0
  · subst hγ
    have hpt : (β, r / 2) ∈ interior U := by
      refine hr_ball (mem_ball_iff_norm.2 ?_)
      have hsub : (β, r / 2) - (β, (0 : ℝ)) = (0, r / 2) := by ext <;> simp
      rw [hsub, Prod.norm_mk, norm_zero, Real.norm_of_nonneg (half_pos hr_pos).le]
      simpa using half_lt_self hr_pos
    exact not_convexOn_noisyGapObj_of_mem_nhds hσ Δ β (half_pos hr_pos).ne'
      (mem_interior_iff_mem_nhds.1 hpt)
  · exact not_convexOn_noisyGapObj_of_mem_nhds hσ Δ β hγ (mem_interior_iff_mem_nhds.1 hmem)

/-- Non-convexity on any nonempty open subset $U \subseteq \mathbb{R} \times \mathbb{R}$
(including `Metric.ball`, upper half-plane, and open feasible interiors). -/
theorem not_convexOn_noisyGapObj_of_isOpen {σ : ℝ} (hσ : 0 < σ) (Δ : ℝ)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ ConvexOn ℝ U (Function.uncurry (noisyGapObj Δ σ)) :=
  not_convexOn_noisyGapObj_of_interior_nonempty hσ Δ (by rwa [hU_open.interior_eq])

/-- Non-convexity on any open ball `Metric.ball c r` with $0 < r$. -/
theorem not_convexOn_noisyGapObj_ball {σ : ℝ} (hσ : 0 < σ) (Δ : ℝ) (c : ℝ × ℝ) {r : ℝ}
    (hr : 0 < r) :
    ¬ ConvexOn ℝ (Metric.ball c r) (Function.uncurry (noisyGapObj Δ σ)) :=
  not_convexOn_noisyGapObj_of_isOpen hσ Δ Metric.isOpen_ball (Metric.nonempty_ball.2 hr)

/-- Non-convexity on any subset $U \subseteq \mathbb{R} \times \mathbb{R}$ containing an open ball
of positive radius around any point $(\beta, \gamma)$. -/
theorem not_convexOn_noisyGapObj_of_ball_subset {σ : ℝ} (hσ : 0 < σ) (Δ β γ : ℝ) {r : ℝ}
    (hr : 0 < r) {U : Set (ℝ × ℝ)} (hsub : Metric.ball (β, γ) r ⊆ U) :
    ¬ ConvexOn ℝ U (Function.uncurry (noisyGapObj Δ σ)) :=
  not_convexOn_noisyGapObj_of_interior_nonempty hσ Δ
    ⟨(β, γ), mem_interior.2 ⟨Metric.ball (β, γ) r, hsub, Metric.isOpen_ball,
      Metric.mem_ball_self hr⟩⟩

/-- Non-convexity on the interior achievable $(\beta, \gamma)$-feasible domain
$\{(\beta, \gamma) \mid 0 < \beta < \Delta,\; \gamma > 0,\;
  \tilde{p}(1 - \tilde{p})\beta^2 + \gamma^2 < D\}$ whenever $\sigma, \Delta, D > 0$ and
$0 < \tilde{p} < 1$. -/
theorem not_convexOn_noisyGapObj_feasibleInterior {σ Δ p D : ℝ} (hσ : 0 < σ) (hΔ : 0 < Δ)
    (hD : 0 < D) (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ ConvexOn ℝ
        {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < Δ ∧ 0 < x.2 ∧ p * (1 - p) * x.1 ^ 2 + x.2 ^ 2 < D}
        (Function.uncurry (noisyGapObj Δ σ)) := by
  let U : Set (ℝ × ℝ) :=
    {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < Δ ∧ 0 < x.2 ∧ p * (1 - p) * x.1 ^ 2 + x.2 ^ 2 < D}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt
            ((continuous_const.mul (continuous_fst.pow 2)).add (continuous_snd.pow 2))
            continuous_const)))
  let ε : ℝ := min (Δ / 2) (Real.sqrt (D / 2))
  have hε_pos : 0 < ε := lt_min (half_pos hΔ) (Real.sqrt_pos.2 (half_pos hD))
  have hp1p : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hpt : (ε / 2, ε / 2) ∈ U := by
    refine ⟨half_pos hε_pos,
      ((half_lt_self hε_pos).trans_le (min_le_left _ _)).trans (half_lt_self hΔ),
      half_pos hε_pos, ?_⟩
    have hε_sq : ε ^ 2 ≤ D / 2 := by
      have hle : ε ≤ Real.sqrt (D / 2) := min_le_right _ _
      calc
        ε ^ 2 ≤ Real.sqrt (D / 2) ^ 2 := by nlinarith [hε_pos]
        _ = D / 2 := Real.sq_sqrt (half_pos hD).le
    nlinarith [sq_nonneg ε]
  exact not_convexOn_noisyGapObj_of_isOpen hσ Δ hU_open ⟨(ε / 2, ε / 2), hpt⟩

/-- Along fixed $\gamma$, $\beta \mapsto \mathrm{noisyGapObj}\,\Delta\,\sigma\,\beta\,\gamma$
is affine. -/
theorem noisyGapObj_affine_in_beta (Δ σ γ β₁ β₂ a b : ℝ) (hab : a + b = 1) :
    noisyGapObj Δ σ (a * β₁ + b * β₂) γ =
      a * noisyGapObj Δ σ β₁ γ + b * noisyGapObj Δ σ β₂ γ := by
  simp only [noisyGapObj_def]
  have hΔ : Δ - (a * β₁ + b * β₂) = a * (Δ - β₁) + b * (Δ - β₂) := by
    calc
      Δ - (a * β₁ + b * β₂) = (a + b) * Δ - (a * β₁ + b * β₂) := by rw [hab, one_mul]
      _ = a * (Δ - β₁) + b * (Δ - β₂) := by ring
  rw [hΔ]; ring

/-- Strict negativity of $\partial^2 f / \partial \gamma^2$ for $\beta < \Delta$ and
$2\gamma^2 < \sigma^2$. -/
theorem noisyGapDγγ_neg {σ Δ β γ : ℝ} (hσ : 0 < σ) (hβ : β < Δ) (hγ : 2 * γ ^ 2 < σ ^ 2) :
    noisyGapDγγ Δ σ β γ < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.2 hβ) (sub_neg.2 hγ))
    (Real.rpow_pos_of_pos (var_add_pos hσ γ) _)

/-- Strict concavity of $\gamma \mapsto \mathrm{noisyGapObj}\,\Delta\,\sigma\,\beta\,\gamma$
on $[-\sigma / \sqrt{2}, \sigma / \sqrt{2}]$ whenever $\sigma > 0$ and $\beta < \Delta$. -/
theorem strictConcaveOn_noisyGapObj_gamma {σ Δ β : ℝ} (hσ : 0 < σ) (hβ : β < Δ) :
    StrictConcaveOn ℝ (Set.Icc (-σ / Real.sqrt 2) (σ / Real.sqrt 2))
      (fun γ : ℝ ↦ noisyGapObj Δ σ β γ) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc _ _) ?_ ?_
  · exact (continuous_iff_continuousAt.2 fun γ ↦
      (hasDerivAt_noisyGapObj_right hσ Δ β γ).continuousAt).continuousOn
  · intro γ hγ
    rw [interior_Icc, Set.mem_Ioo, neg_div] at hγ
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
    have hγ2 : 2 * γ ^ 2 < σ ^ 2 := by
      have hsq : γ ^ 2 < (σ / Real.sqrt 2) ^ 2 := by
        simpa [sq_abs] using sq_lt_sq.2 (by
          rw [abs_of_pos (div_pos hσ hs2_pos)]; exact abs_lt.2 hγ)
      rw [div_pow, Real.sq_sqrt zero_le_two] at hsq
      linarith
    have hd1 : deriv (fun g : ℝ ↦ noisyGapObj Δ σ β g) = fun g : ℝ ↦ noisyGapDγ Δ σ β g :=
      funext fun g ↦ (hasDerivAt_noisyGapObj_right hσ Δ β g).deriv
    have hd2 : HasDerivAt (fun g : ℝ ↦ noisyGapDγ Δ σ β g) (noisyGapDγγ Δ σ β γ) γ := by
      have hline : HasDerivAt (fun g : ℝ ↦ (β, g)) (0, 1) γ :=
        (hasDerivAt_const γ β).prodMk (hasDerivAt_id γ)
      exact ((hasFDerivAt_noisyGapDγ hσ Δ β γ).comp_hasDerivAt γ hline).congr_deriv (by simp)
    rw [Function.iterate_succ_apply', Function.iterate_one, hd1, hd2.deriv]
    exact noisyGapDγγ_neg hσ hβ hγ2

/-- Exact rational midpoint violation and strictly positive-quadrant midpoint violation of
convexity for `noisyGapObj`. -/
theorem noisyGapObj_midpoint_counterexample :
    ((1 / 2 : ℝ) * noisyGapObj 1 4 0 (-3) + (1 / 2 : ℝ) * noisyGapObj 1 4 0 3 <
        noisyGapObj 1 4 ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0)
          ((1 / 2 : ℝ) * (-3) + (1 / 2 : ℝ) * 3)) ∧
      ((1 / 2 : ℝ) * noisyGapObj 1 60 (1 / 10) 11 +
          (1 / 2 : ℝ) * noisyGapObj 1 60 (1 / 10) 25 <
        noisyGapObj 1 60 (1 / 10) ((1 / 2 : ℝ) * 11 + (1 / 2 : ℝ) * 25)) := by
  have hs0 : Real.sqrt ((4 : ℝ) ^ 2 + 0 ^ 2) = 4 := by
    rw [show (4 : ℝ) ^ 2 + 0 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs3 : Real.sqrt ((4 : ℝ) ^ 2 + 3 ^ 2) = 5 := by
    rw [show (4 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsn3 : Real.sqrt ((4 : ℝ) ^ 2 + (-3 : ℝ) ^ 2) = 5 := by
    rw [show (4 : ℝ) ^ 2 + (-3 : ℝ) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs11 : Real.sqrt ((60 : ℝ) ^ 2 + 11 ^ 2) = 61 := by
    rw [show (60 : ℝ) ^ 2 + 11 ^ 2 = 61 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs25 : Real.sqrt ((60 : ℝ) ^ 2 + 25 ^ 2) = 65 := by
    rw [show (60 : ℝ) ^ 2 + 25 ^ 2 = 65 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs18_lt : Real.sqrt ((60 : ℝ) ^ 2 + 18 ^ 2) < 3965 / 63 :=
    Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  have hs18_pos : 0 < Real.sqrt ((60 : ℝ) ^ 2 + 18 ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hinv : (63 : ℝ) / 3965 < (Real.sqrt ((60 : ℝ) ^ 2 + 18 ^ 2))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hs18_pos]; simpa using hs18_lt
  simp only [noisyGapObj_def]
  refine ⟨?_, ?_⟩
  · rw [show (1 / 2 : ℝ) * (-3) + (1 / 2 : ℝ) * 3 = 0 by norm_num,
      show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 = 0 by norm_num, hs0, hsn3, hs3]
    norm_num
  · rw [hs11, hs25, show (1 / 2 : ℝ) * 11 + (1 / 2 : ℝ) * 25 = 18 by norm_num]
    have hmul : (1 - 1 / 10 : ℝ) * (63 / 3965) <
        (1 - 1 / 10 : ℝ) * (Real.sqrt ((60 : ℝ) ^ 2 + 18 ^ 2))⁻¹ :=
      mul_lt_mul_of_pos_left hinv (by norm_num)
    rw [div_eq_mul_inv (1 - 1 / 10 : ℝ) (Real.sqrt _)]
    linarith

/-- Joint intended-domain non-vacuity witness for the noisy affine Gaussian setup
($\tilde{p} = 1/2$, $\mu_0 = -3$, $\mu_1 = 3$, $\sigma = 1$, $D = 2$, $\beta_0 = 1/2$,
$\beta_1 = 1/2$, $\gamma = 1$). -/
theorem noisyAffine_synthetic_witness :
    let hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let μ := binaryClassMeasure (1 / 2) hp0 hp1
    let κNoisy := noisyChannelKernel (-3) 3 1 (1 / 2) (1 / 2) 1
    let κBase := noisyChannelKernel (-3) 3 1 0 0 0
    ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ noisyFeasibleShifts (-3) 3 (1 / 2) 2 ∧
      0 < noisyGapObj (3 - -3) 1 (1 / 2 + 1 / 2) 1 ∧
      InformationTheory.sibsonMutualInfo (ENNReal.ofReal 20) μ κNoisy ≤
        InformationTheory.sibsonMutualInfo (ENNReal.ofReal 20) μ κBase ∧
      noisySibsonApprox 20 (1 / 2) (-3 + 1 / 2) (3 - 1 / 2) 1 1 ≤
        (InformationTheory.sibsonMutualInfo (ENNReal.ofReal 20) μ κNoisy).toReal ∧
      (InformationTheory.sibsonMutualInfo (ENNReal.ofReal 20) μ κNoisy).toReal ≤
        noisySibsonApprox 20 (1 / 2) (-3 + 1 / 2) (3 - 1 / 2) 1 1 + Real.log 2 / 19 ∧
      Matrix.det (noisyHessian (3 - -3) 1 (1 / 2 + 1 / 2) 1) < 0 ∧
      (∃ vPos : Fin 2 → ℝ,
        0 < vPos ⬝ᵥ (noisyHessian (3 - -3) 1 (1 / 2 + 1 / 2) 1 *ᵥ vPos)) ∧
      (∃ vNeg : Fin 2 → ℝ,
        vNeg ⬝ᵥ (noisyHessian (3 - -3) 1 (1 / 2 + 1 / 2) 1 *ᵥ vNeg) < 0) ∧
      ¬ ConvexOn ℝ {x : ℝ × ℝ | 0 < x.2} (Function.uncurry (noisyGapObj (3 - -3) 1)) := by
  intro hp0 hp1 μ κNoisy κBase
  have hp0' : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1' : (1 / 2 : ℝ) < 1 := by norm_num
  have hbound := noisySibsonApprox_two_sided_bound (α := 20) (μ₀ := -3) (μ₁ := 3) (σ := 1)
    (β₀ := 1 / 2) (β₁ := 1 / 2) (γ := 1) hp0' hp1' (by norm_num) one_pos
  have hgap_le : noisyGapObj (3 - -3) 1 (1 / 2 + 1 / 2) 1 ≤ noisyGapObj (3 - -3) 1 (0 + 0) 0 := by
    rw [noisyGapObj_def, noisyGapObj_def]
    have hs1 : (1 : ℝ) ≤ Real.sqrt (1 ^ 2 + 1 ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hs0 : Real.sqrt ((1 : ℝ) ^ 2 + 0 ^ 2) = 1 := by norm_num
    rw [hs0, div_one, div_le_iff₀ (Real.sqrt_pos.2 (by positivity)),
      show (3 - -3 - (0 + 0) : ℝ) = 6 by norm_num,
      show (3 - -3 - (1 / 2 + 1 / 2) : ℝ) = 5 by norm_num]
    linarith
  refine ⟨?_, ?_,
    sibsonMutualInfo_noisyChannelKernel_mono_of_noisyGapObj_le (ENNReal.ofReal 20) hp0 hp1
      one_pos (s := (1 / 2, 1 / 2, 1)) (t := (0, 0, 0)) (by norm_num) hgap_le,
    hbound.1, by linarith [hbound.2, show (20 : ℝ) - 1 = 19 by norm_num],
    det_noisyHessian_neg one_pos (3 - -3) (1 / 2 + 1 / 2) one_ne_zero,
    (noisyHessian_indefinite one_pos (3 - -3) (1 / 2 + 1 / 2) one_ne_zero).1,
    (noisyHessian_indefinite one_pos (3 - -3) (1 / 2 + 1 / 2) one_ne_zero).2,
    not_convexOn_noisyGapObj_of_isOpen one_pos (3 - -3) (isOpen_lt continuous_const continuous_snd)
      ⟨(0, 1), by norm_num⟩⟩
  · rw [mem_noisyFeasibleShifts]; norm_num
  · rw [noisyGapObj_def]; exact div_pos (by norm_num) (Real.sqrt_pos.2 (by positivity))

end NonConvexityAndWitness

end Papers.arxiv_1904_01147
