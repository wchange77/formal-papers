module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Labouriau, "Weak Moment Methods for
   Statistical Inference: with an Application to Robust Estimation", arXiv:2604.23619 (v1),
   https://arxiv.org/abs/2604.23619v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2604_23619.WeakModel

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Kernel-Weighted Densities, Weak Characteristic Functions, and Weak Cumulants

Formalization of Remark 3.2 and Section 3.2 of R. Labouriau,
*"Weak Moment Methods for Statistical Inference: with an Application to Robust Estimation"*
(`arXiv:2604.23619v1`), under standard Lean axioms.

## Source correspondence

* **Remark 3.2**: concrete and existential counterexamples showing that
  the unnormalized product $\varphi f$ fails to integrate to $1$, together with the normalized
  kernel-weighted density $h(x) = ({}^{(\varphi)}m_0(f))^{-1} \varphi(x) f(x)$, unconditional
  finiteness of all its classical moments, and exact identification of its classical moments with
  the normalized weak moments.
* **Section 3.2**: uniform Lipschitzness and simultaneous
  strong law of large numbers for the empirical weak characteristic function, SLLN for the
  weighted $L^2(w)$ discrepancy, differentiation under the integral sign, cumulant–moment
  recursion bridges at orders 1 and 2, and strong consistency of the empirical weak cumulants,
  together with a concrete Gaussian non-vacuity witness.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology NNReal ENNReal SchwartzMap

namespace Papers.arxiv_2604_23619

private lemma isProb_of_hasLaw_tc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure ℝ} {X : Ω → ℝ} (hX : HasLaw X P μ) :
    IsProbabilityMeasure P :=
  ⟨by rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

private lemma continuous_gaussianPDFReal_std_tc : Continuous (gaussianPDFReal 0 1) := by
  have h : gaussianPDFReal 0 1 =
      fun x : ℝ ↦ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) :=
    gaussianPDFReal_def 0 1
  rw [h]; fun_prop

private lemma integral_pos_of_continuous_nonneg_pos_tc {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_int : Integrable g volume) (hg_nn : ∀ x, 0 ≤ g x) {x₀ : ℝ} (hg_pos : 0 < g x₀) :
    0 < ∫ x, g x := by
  rw [integral_pos_iff_support_of_nonneg hg_nn hg_int]
  exact lt_of_lt_of_le ((isOpen_lt continuous_const hg_cont).measure_pos volume ⟨x₀, hg_pos⟩)
    (measure_mono fun _ hx ↦ ne_of_gt hx)

/-! ### 1. Remark 3.2 — Kernel-Weighted Density Counterexample and Normalized Repair -/

/-- The normalized kernel-weighted probability density `h(x) = ({}^{(φ)}m_0(f))⁻¹ φ(x) f(x)`. -/
def kernelWeightedDensity (f : ℝ → ℝ) (φ : 𝓢(ℝ, ℝ)) (x : ℝ) : ℝ :=
  (densityWeakMoment f φ 0)⁻¹ * (φ x * f x)

theorem kernelWeightedDensity_def (f : ℝ → ℝ) (φ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    kernelWeightedDensity f φ x = (densityWeakMoment f φ 0)⁻¹ * (φ x * f x) := by rfl

@[simp, grind =]
theorem kernelWeightedDensity_apply (f : ℝ → ℝ) (φ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    kernelWeightedDensity f φ x = (densityWeakMoment f φ 0)⁻¹ * (φ x * f x) := by rfl

theorem ae_nonneg_kernelWeightedDensity {f : ℝ → ℝ} (hf_nn : 0 ≤ᵐ[volume] f)
    {φ : 𝓢(ℝ, ℝ)} (hφ : IsPositiveSchwartzKernel φ) (hm₀ : 0 ≤ densityWeakMoment f φ 0) :
    0 ≤ᵐ[volume] kernelWeightedDensity f φ :=
  hf_nn.mono fun x hx ↦ mul_nonneg (inv_nonneg.mpr hm₀) (mul_nonneg (hφ.nonneg x) hx)

/-- Unconditional finiteness of all classical moments of `kernelWeightedDensity f φ`. -/
theorem integrable_pow_mul_kernelWeightedDensity {f : ℝ → ℝ} (hf : Integrable f volume)
    (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    Integrable (fun x ↦ x ^ j * kernelWeightedDensity f φ x) volume := by
  have h_eq : (fun x ↦ x ^ j * kernelWeightedDensity f φ x) =
      fun x ↦ (densityWeakMoment f φ 0)⁻¹ * ((x ^ j * φ x) * f x) := by
    ext x; rw [kernelWeightedDensity_apply]; ring
  rw [h_eq]; refine Integrable.const_mul ?_ _
  have h_bdd : ∀ᵐ x ∂volume, ‖x ^ j * φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial j φ) :=
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_pow_mul_schwartz_le_seminorm φ j x
  exact hf.bdd_mul (((continuous_pow j).mul φ.continuous).aestronglyMeasurable) h_bdd

theorem integrable_kernelWeightedDensity {f : ℝ → ℝ} (hf : Integrable f volume) (φ : 𝓢(ℝ, ℝ)) :
    Integrable (kernelWeightedDensity f φ) volume := by
  simpa only [pow_zero, one_mul] using integrable_pow_mul_kernelWeightedDensity hf φ 0

/-- Classical moments of `kernelWeightedDensity f φ` equal the normalized weak moments
`({}^{(φ)}m_0(f))⁻¹ {}^{(φ)}m_j(f)`. -/
theorem integral_pow_mul_kernelWeightedDensity (f : ℝ → ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    ∫ x, x ^ j * kernelWeightedDensity f φ x =
      (densityWeakMoment f φ 0)⁻¹ * densityWeakMoment f φ j := by
  have h_eq : (fun x ↦ x ^ j * kernelWeightedDensity f φ x) =
      fun x ↦ (densityWeakMoment f φ 0)⁻¹ * (x ^ j * φ x * f x) := by
    ext x; rw [kernelWeightedDensity_apply]; ring
  rw [h_eq, integral_const_mul]; rfl

theorem integral_kernelWeightedDensity_eq_one (f : ℝ → ℝ) (φ : 𝓢(ℝ, ℝ))
    (hm₀ : densityWeakMoment f φ 0 ≠ 0) : ∫ x, kernelWeightedDensity f φ x = 1 := by
  have h0 := integral_pow_mul_kernelWeightedDensity f φ 0
  simp only [pow_zero, one_mul] at h0; rw [h0, inv_mul_cancel₀ hm₀]

/-- Concrete counterexample showing that the unnormalized product `x ↦ φ(x) f(x)` fails to be a
probability density: for the standard Gaussian density and standard Gaussian Schwartz kernel,
`∫ x, φ(x) f(x) dx < 1`. -/
theorem integral_gaussianKernel_mul_gaussianPDFReal_lt_one :
    ∫ x, gaussianKernel 1 zero_lt_one x * gaussianPDFReal 0 1 x < 1 := by
  have hf_int : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hφf_int : Integrable (fun x ↦ gaussianKernel 1 zero_lt_one x * gaussianPDFReal 0 1 x)
      volume := by
    have hbdd : ∀ᵐ x ∂volume, ‖gaussianKernel 1 zero_lt_one x‖ ≤ (1 : ℝ) :=
      Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, gaussianKernel_apply, abs_of_pos (gaussianKernelFun_pos 1 x)]
        exact gaussianKernelFun_le_one 1 x
    exact hf_int.bdd_mul (gaussianKernel 1 zero_lt_one).continuous.aestronglyMeasurable hbdd
  have hdiff_pos :
      0 < ∫ x, (gaussianPDFReal 0 1 x -
        gaussianKernel 1 zero_lt_one x * gaussianPDFReal 0 1 x) := by
    refine integral_pos_of_continuous_nonneg_pos_tc
      (continuous_gaussianPDFReal_std_tc.sub
        ((gaussianKernel 1 zero_lt_one).continuous.mul continuous_gaussianPDFReal_std_tc))
      (hf_int.sub hφf_int) (fun x ↦ ?_) (x₀ := 1) ?_
    · have hle : gaussianKernel 1 zero_lt_one x ≤ 1 := by
        rw [gaussianKernel_apply]; exact gaussianKernelFun_le_one 1 x
      nlinarith [gaussianPDFReal_nonneg 0 1 x]
    · have hf1 : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
      have hφ1 : gaussianKernel 1 zero_lt_one 1 < 1 := by
        rw [gaussianKernel_apply, gaussianKernelFun_def, Real.exp_lt_one_iff]; norm_num
      nlinarith
  rw [integral_sub hf_int hφf_int, integral_gaussianPDFReal_eq_one 0 one_ne_zero] at hdiff_pos
  linarith

/-- Existential counterexample showing that for a strictly positive probability density `f` and
positive Schwartz kernel `φ`, the unnormalized product `φ f` need not integrate to `1`, and the
second classical moment of the normalized density differs from the unnormalized second weak moment.
-/
theorem exists_density_positiveKernel_integral_mul_ne_one :
    ∃ (f : ℝ → ℝ) (φ : 𝓢(ℝ, ℝ)),
      (∀ x, 0 < f x) ∧ Integrable f volume ∧ (∫ x, f x = 1) ∧
      IsPositiveSchwartzKernel φ ∧ (∫ x, φ x * f x ≠ 1) ∧
      0 < densityWeakMoment f φ 0 ∧ densityWeakMoment f φ 0 ≠ 1 ∧
      ∫ x, x ^ 2 * kernelWeightedDensity f φ x ≠ densityWeakMoment f φ 2 := by
  let f : ℝ → ℝ := gaussianPDFReal 0 1
  let φ : 𝓢(ℝ, ℝ) := gaussianKernel 1 zero_lt_one
  have hf_pos : ∀ x, 0 < f x := fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero
  have hf_int : Integrable f volume := integrable_gaussianPDFReal 0 1
  have hφ_pos : IsPositiveSchwartzKernel φ := isPositiveSchwartzKernel_gaussianKernel 1 zero_lt_one
  have hlt1 : ∫ x, φ x * f x < 1 := integral_gaussianKernel_mul_gaussianPDFReal_lt_one
  have hm0_eq : densityWeakMoment f φ 0 = ∫ x, φ x * f x := by
    rw [densityWeakMoment_def]; simp
  have hm0_pos : 0 < densityWeakMoment f φ 0 := by
    rw [hm0_eq]
    refine integral_pos_of_continuous_nonneg_pos_tc
      (φ.continuous.mul continuous_gaussianPDFReal_std_tc)
      (hf_int.bdd_mul φ.continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hφ_pos x), gaussianKernel_apply]
        exact gaussianKernelFun_le_one 1 x))
      (fun x ↦ mul_nonneg (hφ_pos.nonneg x) (hf_pos x).le)
      (x₀ := 0) (mul_pos (hφ_pos 0) (hf_pos 0))
  have hm2_pos : 0 < densityWeakMoment f φ 2 := by
    rw [densityWeakMoment_def]
    refine integral_pos_of_continuous_nonneg_pos_tc
      (((continuous_pow 2).mul φ.continuous).mul continuous_gaussianPDFReal_std_tc)
      (hf_int.bdd_mul ((continuous_pow 2).mul φ.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; exact abs_pow_mul_schwartz_le_seminorm φ 2 x))
      (fun x ↦ mul_nonneg (mul_nonneg (sq_nonneg x) (hφ_pos.nonneg x)) (hf_pos x).le)
      (x₀ := 1) (mul_pos (mul_pos (by norm_num) (hφ_pos 1)) (hf_pos 1))
  have hm0_ne1 : densityWeakMoment f φ 0 ≠ 1 := by rw [hm0_eq]; exact hlt1.ne
  have hm2_ne : ∫ x, x ^ 2 * kernelWeightedDensity f φ x ≠ densityWeakMoment f φ 2 := by
    rw [integral_pow_mul_kernelWeightedDensity]
    intro heq
    exact hm0_ne1 (inv_eq_one.mp (mul_right_cancel₀ hm2_pos.ne' (heq.trans (one_mul _).symm)))
  exact ⟨f, φ, hf_pos, hf_int, integral_gaussianPDFReal_eq_one 0 one_ne_zero, hφ_pos, hlt1.ne,
    hm0_pos, hm0_ne1, hm2_ne⟩

/-! ### 2. Section 3.2 — Transform-Based and Cumulant Methods -/

/-- Uniform boundedness of the weak characteristic function integrand. -/
theorem norm_exp_mul_schwartz_le (φ : 𝓢(ℝ, ℝ)) (t x : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (φ x : ℂ)‖ ≤
      SchwartzMap.seminorm ℝ 0 0 φ := by
  have h_exp : Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, h_exp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  exact SchwartzMap.norm_le_seminorm ℝ φ x

theorem integrable_exp_mul_schwartz (P : Measure ℝ) [IsFiniteMeasure P] (φ : 𝓢(ℝ, ℝ)) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (φ x : ℂ)) P := by
  have hcont : Continuous
      (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (φ x : ℂ)) := by fun_prop
  exact Integrable.of_bound hcont.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 φ)
    (Eventually.of_forall (norm_exp_mul_schwartz_le φ t))

/-- Pointwise strong consistency of the empirical weak characteristic function. -/
theorem ae_tendsto_empWeakCharFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ) (φ : 𝓢(ℝ, ℝ)) (t : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empWeakCharFun φ t n (fun i ↦ X i ω))
      atTop (𝓝 (weakCharFun P φ t)) := by
  have : IsProbabilityMeasure P := isProb_of_hasLaw_tc (hX 0)
  let g : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (φ x : ℂ)
  have hg_cont : Continuous g := by unfold g; fun_prop
  let Y : ℕ → Ω → ℂ := fun i ω ↦ g (X i ω)
  have hY_indep : iIndepFun Y μ := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_cont.measurable)
  have hY_ident (i : ℕ) : IdentDistrib (Y i) (Y 0) μ μ :=
    ((hX i).identDistrib (hX 0)).comp hg_cont.measurable
  have hY_int : Integrable (Y 0) μ := (hX 0).integrable_comp (integrable_exp_mul_schwartz P φ t)
  have hY_mean : ∫ ω, Y 0 ω ∂μ = weakCharFun P φ t := by
    rw [weakCharFun_def, ← (hX 0).integral_comp hg_cont.aestronglyMeasurable]; rfl
  filter_upwards [strong_law_ae Y hY_int (fun i j hij ↦ hY_indep.indepFun hij) hY_ident] with ω hω
  rw [hY_mean] at hω
  have h_eq : (fun n : ℕ ↦ empWeakCharFun φ t n (fun i ↦ X i ω)) =
      fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω := by
    ext n; rw [empWeakCharFun_def]; dsimp only [Y, g]
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  rwa [h_eq]

private lemma norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  let f : ℝ → ℂ := fun r ↦ Complex.exp ((r : ℂ) * Complex.I)
  have hf_deriv : ∀ r : ℝ, HasDerivAt f (Complex.exp ((r : ℂ) * Complex.I) * Complex.I) r := by
    intro r
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I r := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const Complex.I
    exact h1.cexp
  have hbound : ∀ r ∈ Set.univ, ‖deriv f r‖ ≤ 1 := fun r _ ↦ by
    rw [(hf_deriv r).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  simpa only [f, one_mul, Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun r _ ↦ (hf_deriv r).differentiableAt)
      hbound (Set.mem_univ b) (Set.mem_univ a)

private lemma norm_exp_mul_schwartz_sub_le (φ : 𝓢(ℝ, ℝ)) (t s x : ℝ) :
    ‖(Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) -
      Complex.exp (Complex.I * (s : ℂ) * (x : ℂ))) * (φ x : ℂ)‖ ≤
      SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial 1 φ) * |t - s| := by
  have ht : Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hs : Complex.I * (s : ℂ) * (x : ℂ) = ((s * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [ht, hs, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)‖ * |φ x|
      ≤ |t * x - s * x| * |φ x| :=
        mul_le_mul_of_nonneg_right (norm_exp_I_mul_sub_le (t * x) (s * x)) (abs_nonneg _)
    _ = |t - s| * |x ^ 1 * φ x| := by rw [← sub_mul, abs_mul, pow_one, mul_assoc, abs_mul]
    _ ≤ |t - s| * SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial 1 φ) :=
        mul_le_mul_of_nonneg_left (abs_pow_mul_schwartz_le_seminorm φ 1 x) (abs_nonneg _)
    _ = SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial 1 φ) * |t - s| := mul_comm _ _

/-- Uniform Lipschitz bound on `t ↦ empWeakCharFun φ t n X`, with Lipschitz constant independent of
the sample size `n` and the sample path `X`. -/
theorem norm_empWeakCharFun_sub_le (φ : 𝓢(ℝ, ℝ)) (t s : ℝ) (n : ℕ) (X : ℕ → ℝ) :
    ‖empWeakCharFun φ t n X - empWeakCharFun φ s n X‖ ≤
      SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial 1 φ) * |t - s| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [empWeakCharFun_def, Nat.cast_zero, _root_.inv_zero, Finset.range_zero,
      Finset.sum_empty, mul_zero, sub_self, norm_zero]
    exact mul_nonneg (apply_nonneg _ _) (abs_nonneg _)
  · rw [empWeakCharFun_def, empWeakCharFun_def, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul,
      norm_inv, Complex.norm_natCast]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : ‖∑ i ∈ Finset.range n,
        (Complex.exp (Complex.I * (t : ℂ) * (X i : ℂ)) * (φ (X i) : ℂ) -
          Complex.exp (Complex.I * (s : ℂ) * (X i : ℂ)) * (φ (X i) : ℂ))‖ ≤
        (n : ℝ) * (SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial 1 φ) * |t - s|) := by
      calc ‖∑ i ∈ Finset.range n, _‖
          ≤ ∑ i ∈ Finset.range n,
              ‖Complex.exp (Complex.I * (t : ℂ) * (X i : ℂ)) * (φ (X i) : ℂ) -
                Complex.exp (Complex.I * (s : ℂ) * (X i : ℂ)) * (φ (X i) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range n,
              (SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial 1 φ) * |t - s|) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [← sub_mul]; exact norm_exp_mul_schwartz_sub_le φ t s _
        _ = (n : ℝ) * (SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial 1 φ) * |t - s|) := by
            simp [nsmul_eq_mul]
    calc (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, _‖
        ≤ (n : ℝ)⁻¹ *
            ((n : ℝ) * (SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial 1 φ) * |t - s|)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      _ = SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial 1 φ) * |t - s| :=
          inv_mul_cancel_left₀ hn_pos.ne' _

/-- Global Lipschitz bound on the population weak characteristic function `t ↦ weakCharFun P φ t`.
-/
theorem norm_weakCharFun_sub_le (P : Measure ℝ) [IsProbabilityMeasure P] (φ : 𝓢(ℝ, ℝ)) (t s : ℝ) :
    ‖weakCharFun P φ t - weakCharFun P φ s‖ ≤
      SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial 1 φ) * |t - s| := by
  rw [weakCharFun_def, weakCharFun_def,
    ← integral_sub (integrable_exp_mul_schwartz P φ t) (integrable_exp_mul_schwartz P φ s)]
  calc ‖∫ x, (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (φ x : ℂ) -
          Complex.exp (Complex.I * (s : ℂ) * (x : ℂ)) * (φ x : ℂ)) ∂P‖
      ≤ ∫ x, ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (φ x : ℂ) -
          Complex.exp (Complex.I * (s : ℂ) * (x : ℂ)) * (φ x : ℂ)‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _x, SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial 1 φ) * |t - s| ∂P :=
        integral_mono
          ((integrable_exp_mul_schwartz P φ t).sub (integrable_exp_mul_schwartz P φ s)).norm
          (integrable_const _) fun x ↦ by rw [← sub_mul]; exact norm_exp_mul_schwartz_sub_le φ t s x
    _ = SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial 1 φ) * |t - s| := by
        rw [integral_const, probReal_univ, one_smul]

/-- Simultaneous almost sure convergence of `empWeakCharFun φ t n (X · ω)` to `weakCharFun P φ t`
for all frequencies `t : ℝ` on a single full-measure event. -/
theorem ae_forall_tendsto_empWeakCharFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ) (φ : 𝓢(ℝ, ℝ)) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, Tendsto (fun n ↦ empWeakCharFun φ t n (fun i ↦ X i ω))
      atTop (𝓝 (weakCharFun P φ t)) := by
  have : IsProbabilityMeasure P := isProb_of_hasLaw_tc (hX 0)
  have hQ : ∀ᵐ ω ∂μ, ∀ q : ℚ, Tendsto (fun n ↦ empWeakCharFun φ (q : ℝ) n (fun i ↦ X i ω))
      atTop (𝓝 (weakCharFun P φ (q : ℝ))) :=
    ae_all_iff.mpr fun q ↦ ae_tendsto_empWeakCharFun hindep hX φ (q : ℝ)
  filter_upwards [hQ] with ω hω t
  rw [Metric.tendsto_atTop]; intro ε hε
  let L : ℝ := SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial 1 φ)
  have hL1 : 0 < L + 1 := by
    linarith [apply_nonneg (SchwartzMap.seminorm ℝ 0 0) (schwartzMonomial 1 φ)]
  have hδ : 0 < ε / (3 * (L + 1)) := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self t hδ)
  have hqt : |t - (q : ℝ)| < ε / (3 * (L + 1)) := abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hω q) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := norm_empWeakCharFun_sub_le φ t (q : ℝ) n (fun i ↦ X i ω)
  have h2 : ‖empWeakCharFun φ (q : ℝ) n (fun i ↦ X i ω) - weakCharFun P φ (q : ℝ)‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN n hn
  have h3 := norm_weakCharFun_sub_le P φ (q : ℝ) t
  rw [abs_sub_comm] at h3
  have hL_bound : L * |t - (q : ℝ)| < ε / 3 := by
    calc L * |t - (q : ℝ)| ≤ (L + 1) * |t - (q : ℝ)| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (ε / (3 * (L + 1))) := mul_lt_mul_of_pos_left hqt hL1
      _ = ε / 3 := by field_simp [hL1.ne']
  rw [dist_eq_norm]
  have hsplit : empWeakCharFun φ t n (fun i ↦ X i ω) - weakCharFun P φ t =
      (empWeakCharFun φ t n (fun i ↦ X i ω) - empWeakCharFun φ (q : ℝ) n (fun i ↦ X i ω)) +
      ((empWeakCharFun φ (q : ℝ) n (fun i ↦ X i ω) - weakCharFun P φ (q : ℝ)) +
        (weakCharFun P φ (q : ℝ) - weakCharFun P φ t)) := by ring
  have htri1 := norm_add_le
    (empWeakCharFun φ t n (fun i ↦ X i ω) - empWeakCharFun φ (q : ℝ) n (fun i ↦ X i ω))
    ((empWeakCharFun φ (q : ℝ) n (fun i ↦ X i ω) - weakCharFun P φ (q : ℝ)) +
      (weakCharFun P φ (q : ℝ) - weakCharFun P φ t))
  have htri2 := norm_add_le
    (empWeakCharFun φ (q : ℝ) n (fun i ↦ X i ω) - weakCharFun P φ (q : ℝ))
    (weakCharFun P φ (q : ℝ) - weakCharFun P φ t)
  rw [hsplit]; linarith

/-- The population weighted `L^2(w)` weak characteristic function discrepancy. -/
def weakCharFunDiscrepancy (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (ϕ_θ : ℝ → ℂ) (w : ℝ → ℝ) : ℝ :=
  ∫ t, ‖weakCharFun P φ t - ϕ_θ t‖ ^ 2 * w t

theorem weakCharFunDiscrepancy_def (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (ϕ_θ : ℝ → ℂ) (w : ℝ → ℝ) :
    weakCharFunDiscrepancy P φ ϕ_θ w = ∫ t, ‖weakCharFun P φ t - ϕ_θ t‖ ^ 2 * w t := by rfl

/-- The empirical weighted `L^2(w)` weak characteristic function discrepancy. -/
def empWeakCharFunDiscrepancy (φ : 𝓢(ℝ, ℝ)) (ϕ_θ : ℝ → ℂ) (w : ℝ → ℝ)
    (n : ℕ) (X : ℕ → ℝ) : ℝ :=
  ∫ t, ‖empWeakCharFun φ t n X - ϕ_θ t‖ ^ 2 * w t

theorem empWeakCharFunDiscrepancy_def (φ : 𝓢(ℝ, ℝ)) (ϕ_θ : ℝ → ℂ) (w : ℝ → ℝ)
    (n : ℕ) (X : ℕ → ℝ) :
    empWeakCharFunDiscrepancy φ ϕ_θ w n X = ∫ t, ‖empWeakCharFun φ t n X - ϕ_θ t‖ ^ 2 * w t := by
  rfl

theorem weakCharFunDiscrepancy_nonneg (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (ϕ_θ : ℝ → ℂ)
    {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) : 0 ≤ weakCharFunDiscrepancy P φ ϕ_θ w :=
  integral_nonneg fun t ↦ mul_nonneg (sq_nonneg _) (hw t)

theorem empWeakCharFunDiscrepancy_nonneg (φ : 𝓢(ℝ, ℝ)) (ϕ_θ : ℝ → ℂ)
    {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) (n : ℕ) (X : ℕ → ℝ) :
    0 ≤ empWeakCharFunDiscrepancy φ ϕ_θ w n X :=
  integral_nonneg fun t ↦ mul_nonneg (sq_nonneg _) (hw t)

@[simp, grind =]
theorem weakCharFunDiscrepancy_self (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (w : ℝ → ℝ) :
    weakCharFunDiscrepancy P φ (weakCharFun P φ) w = 0 := by simp [weakCharFunDiscrepancy_def]

private lemma norm_empWeakCharFun_le (φ : 𝓢(ℝ, ℝ)) (t : ℝ) (n : ℕ) (X : ℕ → ℝ) :
    ‖empWeakCharFun φ t n X‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [empWeakCharFun_def, Nat.cast_zero, _root_.inv_zero, Finset.range_zero,
      Finset.sum_empty, mul_zero, norm_zero]
    exact apply_nonneg _ _
  · rw [empWeakCharFun_def, norm_mul, norm_inv, Complex.norm_natCast]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : ‖∑ i ∈ Finset.range n,
        Complex.exp (Complex.I * (t : ℂ) * (X i : ℂ)) * (φ (X i) : ℂ)‖ ≤
        (n : ℝ) * SchwartzMap.seminorm ℝ 0 0 φ := by
      calc ‖∑ i ∈ Finset.range n, _‖
          ≤ ∑ i ∈ Finset.range n,
              ‖Complex.exp (Complex.I * (t : ℂ) * (X i : ℂ)) * (φ (X i) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range n, SchwartzMap.seminorm ℝ 0 0 φ :=
            Finset.sum_le_sum fun i _ ↦ norm_exp_mul_schwartz_le φ t (X i)
        _ = (n : ℝ) * SchwartzMap.seminorm ℝ 0 0 φ := by simp [nsmul_eq_mul]
    calc (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, _‖
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * SchwartzMap.seminorm ℝ 0 0 φ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      _ = SchwartzMap.seminorm ℝ 0 0 φ := inv_mul_cancel_left₀ hn_pos.ne' _

/-- Strong Law of Large Numbers for the weighted `L^2(w)` empirical weak characteristic function
discrepancy `empWeakCharFunDiscrepancy`. -/
theorem ae_tendsto_empWeakCharFunDiscrepancy {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ) (φ : 𝓢(ℝ, ℝ))
    {ϕ_θ : ℝ → ℂ} (hϕ_meas : AEStronglyMeasurable ϕ_θ volume)
    (hϕ_bdd : ∃ C : ℝ, ∀ t, ‖ϕ_θ t‖ ≤ C)
    {w : ℝ → ℝ} (hw_int : Integrable w volume) (hw_nn : ∀ t, 0 ≤ w t) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empWeakCharFunDiscrepancy φ ϕ_θ w n (fun i ↦ X i ω))
      atTop (𝓝 (weakCharFunDiscrepancy P φ ϕ_θ w)) := by
  obtain ⟨C, hC⟩ := hϕ_bdd
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
  filter_upwards [ae_forall_tendsto_empWeakCharFun hindep hX φ] with ω hω
  simp only [empWeakCharFunDiscrepancy_def, weakCharFunDiscrepancy_def]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ (M + C) ^ 2 * w t) ?_
    (hw_int.const_mul ((M + C) ^ 2)) ?_ ?_
  · intro n
    have hcont : Continuous (fun t ↦ empWeakCharFun φ t n (fun i ↦ X i ω)) := by
      simp only [empWeakCharFun_def]; fun_prop
    exact (((hcont.aestronglyMeasurable.sub hϕ_meas).norm).pow 2).mul hw_int.aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn t))]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (norm_empWeakCharFun_le φ t n _) (hC t))) 2) (hw_nn t)
  · exact Eventually.of_forall fun t ↦
      ((((hω t).sub tendsto_const_nhds).norm).pow 2).mul tendsto_const_nhds

/-- For any probability measure `P` and strictly positive Schwartz kernel `φ`, the zeroth weak
moment `{}^{(φ)}m_0(P)` is strictly positive. -/
theorem weakMoment_zero_pos (P : Measure ℝ) [IsProbabilityMeasure P]
    {φ : 𝓢(ℝ, ℝ)} (hφ : IsPositiveSchwartzKernel φ) : 0 < weakMoment P φ 0 := by
  have h_eq : weakMoment P φ 0 = ∫ x, φ x ∂P := by rw [weakMoment_def]; simp
  rw [h_eq, integral_pos_iff_support_of_nonneg hφ.nonneg φ.integrable]
  have hsupp : Function.support (φ : ℝ → ℝ) = Set.univ := by ext x; simp [hφ.ne_zero x]
  rw [hsupp, measure_univ]; exact zero_lt_one

private def weakCharFunMomentAux (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (k : ℕ) (t : ℝ) : ℂ :=
  ∫ x, (x : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (φ x : ℂ) ∂P

private lemma norm_weakCharFunMomentAux_integrand_le (φ : 𝓢(ℝ, ℝ)) (k : ℕ) (t x : ℝ) :
    ‖(x : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (φ x : ℂ)‖ ≤
      SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial k φ) := by
  have h_exp : Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, norm_mul, h_exp, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    ← abs_pow, ← abs_mul]
  exact abs_pow_mul_schwartz_le_seminorm φ k x

private lemma hasDerivAt_weakCharFunMomentAux (P : Measure ℝ) [IsFiniteMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (k : ℕ) (t₀ : ℝ) :
    HasDerivAt (weakCharFunMomentAux P φ k)
      (Complex.I * weakCharFunMomentAux P φ (k + 1) t₀) t₀ := by
  let F : ℝ → ℝ → ℂ := fun t x ↦
    (x : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (φ x : ℂ)
  let F' : ℝ → ℝ → ℂ := fun t x ↦
    Complex.I * ((x : ℂ) ^ (k + 1) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (φ x : ℂ))
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) P :=
    Eventually.of_forall fun t ↦ (by unfold F; fun_prop : Continuous (F t)).aestronglyMeasurable
  have hF_int : Integrable (F t₀) P :=
    Integrable.of_bound (by unfold F; fun_prop : Continuous (F t₀)).aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial k φ))
      (Eventually.of_forall (norm_weakCharFunMomentAux_integrand_le φ k t₀))
  have hF'_meas : AEStronglyMeasurable (F' t₀) P :=
    (by unfold F'; fun_prop : Continuous (F' t₀)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂P, ∀ t ∈ Metric.ball t₀ 1,
      ‖F' t x‖ ≤ SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial (k + 1) φ) :=
    Eventually.of_forall fun x t _ ↦ by
      dsimp only [F']; rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_weakCharFunMomentAux_integrand_le φ (k + 1) t x
  have h_diff : ∀ᵐ x ∂P, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (fun s ↦ F s x) (F' t x) t :=
    Eventually.of_forall fun x t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
      have hmul := (((h1.mul_const (x : ℂ)).cexp).const_mul ((x : ℂ) ^ k)).mul_const (φ x : ℂ)
      convert hmul using 1; dsimp only [F']; rw [pow_succ]; ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (integrable_const _) h_diff).2
  have hval : ∫ x, F' t₀ x ∂P = Complex.I * weakCharFunMomentAux P φ (k + 1) t₀ := by
    dsimp only [F', weakCharFunMomentAux]; exact integral_const_mul _ _
  rw [hval] at hres
  exact hres

/-- Derivative of the weak characteristic function at `0`:
`(d/dt) {}^{(φ)}ϕ(t)|_{t=0} = i {}^{(φ)}m_1(P)`. -/
theorem hasDerivAt_weakCharFun (P : Measure ℝ) [IsFiniteMeasure P] (φ : 𝓢(ℝ, ℝ)) :
    HasDerivAt (weakCharFun P φ) (Complex.I * (weakMoment P φ 1 : ℂ)) 0 := by
  have h0 : weakCharFun P φ = weakCharFunMomentAux P φ 0 := by
    ext t; simp [weakCharFun_def, weakCharFunMomentAux]
  have h1 : weakCharFunMomentAux P φ 1 0 = (weakMoment P φ 1 : ℂ) := by
    simp only [weakCharFunMomentAux, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      mul_one, pow_one, weakMoment_def]
    have hcast : (fun x : ℝ ↦ (x : ℂ) * (φ x : ℂ)) = fun x : ℝ ↦ ((x * φ x : ℝ) : ℂ) := by
      ext x; push_cast; rfl
    rw [hcast, integral_complex_ofReal]
  rw [h0, ← h1]
  exact hasDerivAt_weakCharFunMomentAux P φ 0 0

/-- The first normalized weak cumulant `κ₁^{(φ)} = m₁ / m₀`. -/
def weakFirstCumulantFromMoments (m₀ m₁ : ℝ) : ℝ := m₁ / m₀

theorem weakFirstCumulantFromMoments_def (m₀ m₁ : ℝ) :
    weakFirstCumulantFromMoments m₀ m₁ = m₁ / m₀ := by rfl

/-- The second normalized weak cumulant `κ₂^{(φ)} = m₂ / m₀ - (m₁ / m₀)^2`. -/
def weakSecondCumulantFromMoments (m₀ m₁ m₂ : ℝ) : ℝ := m₂ / m₀ - (m₁ / m₀) ^ 2

theorem weakSecondCumulantFromMoments_def (m₀ m₁ m₂ : ℝ) :
    weakSecondCumulantFromMoments m₀ m₁ m₂ = m₂ / m₀ - (m₁ / m₀) ^ 2 := by rfl

/-- The third normalized weak cumulant
`κ₃^{(φ)} = m₃ / m₀ - 3 (m₂ / m₀) (m₁ / m₀) + 2 (m₁ / m₀)^3`. -/
def weakThirdCumulantFromMoments (m₀ m₁ m₂ m₃ : ℝ) : ℝ :=
  m₃ / m₀ - 3 * (m₂ / m₀) * (m₁ / m₀) + 2 * (m₁ / m₀) ^ 3

theorem weakThirdCumulantFromMoments_def (m₀ m₁ m₂ m₃ : ℝ) :
    weakThirdCumulantFromMoments m₀ m₁ m₂ m₃ =
      m₃ / m₀ - 3 * (m₂ / m₀) * (m₁ / m₀) + 2 * (m₁ / m₀) ^ 3 := by rfl

private lemma hasDerivAt_clog_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hslit : f t ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ Complex.log (f s)) (f' / f t) t := by
  have hcomp := ((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hf
  have hval : (ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (f t)⁻¹)) f' = f' / f t := by
    change (ContinuousLinearMap.toSpanSingleton ℂ (f t)⁻¹) f' = f' / f t
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, div_eq_mul_inv]
  rwa [hval] at hcomp

/-- Cumulant–moment recursion bridge at order `1`: when `0 < weakMoment P φ 0`, the analytic
first weak cumulant `weakCumulant P φ 1` equals `weakFirstCumulantFromMoments`. -/
theorem weakCumulant_one_eq_weakFirstCumulantFromMoments (P : Measure ℝ) [IsFiniteMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (hm₀ : 0 < weakMoment P φ 0) :
    weakCumulant P φ 1 =
      (weakFirstCumulantFromMoments (weakMoment P φ 0) (weakMoment P φ 1) : ℂ) := by
  have hslit : weakCharFun P φ 0 ∈ Complex.slitPlane := by
    rw [weakCharFun_zero]; exact Complex.ofReal_mem_slitPlane.mpr hm₀
  have hlog : HasDerivAt (weakCgf P φ)
      ((Complex.I * (weakMoment P φ 1 : ℂ)) / weakCharFun P φ 0) 0 :=
    hasDerivAt_clog_comp (hasDerivAt_weakCharFun P φ) hslit
  rw [weakCumulant_def, iteratedDeriv_one, hlog.deriv, weakCharFun_zero,
    weakFirstCumulantFromMoments_def]
  push_cast
  have hI : Complex.I ^ (-(1 : ℤ)) = Complex.I⁻¹ := by simp
  rw [hI]
  field_simp [Complex.I_ne_zero, (Complex.ofReal_ne_zero.mpr hm₀.ne')]

/-- Cumulant–moment recursion bridge at order `2`: when `0 < weakMoment P φ 0`, the analytic
second weak cumulant `weakCumulant P φ 2` equals `weakSecondCumulantFromMoments`. -/
theorem weakCumulant_two_eq_weakSecondCumulantFromMoments (P : Measure ℝ) [IsFiniteMeasure P]
    (φ : 𝓢(ℝ, ℝ)) (hm₀ : 0 < weakMoment P φ 0) :
    weakCumulant P φ 2 =
      (weakSecondCumulantFromMoments (weakMoment P φ 0) (weakMoment P φ 1)
        (weakMoment P φ 2) : ℂ) := by
  have h0 : weakCharFun P φ = weakCharFunMomentAux P φ 0 := by
    ext t; simp [weakCharFun_def, weakCharFunMomentAux]
  have hd1 (t : ℝ) :
      HasDerivAt (weakCharFun P φ) (Complex.I * weakCharFunMomentAux P φ 1 t) t := by
    rw [h0]; exact hasDerivAt_weakCharFunMomentAux P φ 0 t
  have hcont : Continuous (weakCharFun P φ) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hd1 t).continuousAt
  have hslit0 : weakCharFun P φ 0 ∈ Complex.slitPlane := by
    rw [weakCharFun_zero]; exact Complex.ofReal_mem_slitPlane.mpr hm₀
  have hderiv_ev : deriv (weakCgf P φ) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ (Complex.I * weakCharFunMomentAux P φ 1 t) / weakCharFun P φ t := by
    filter_upwards [hcont.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hslit0)]
      with t ht
    exact (hasDerivAt_clog_comp (hd1 t) ht).deriv
  have hd_num : HasDerivAt (fun t ↦ Complex.I * weakCharFunMomentAux P φ 1 t)
      (Complex.I * (Complex.I * weakCharFunMomentAux P φ 2 0)) 0 :=
    (hasDerivAt_weakCharFunMomentAux P φ 1 0).const_mul Complex.I
  have hm0_ne : weakCharFun P φ 0 ≠ 0 := by
    rw [weakCharFun_zero]; exact Complex.ofReal_ne_zero.mpr hm₀.ne'
  have hd_quot := hd_num.fun_div (hasDerivAt_weakCharFun P φ) hm0_ne
  have h1 : weakCharFunMomentAux P φ 1 0 = (weakMoment P φ 1 : ℂ) := by
    simp only [weakCharFunMomentAux, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      mul_one, pow_one, weakMoment_def]
    have hcast : (fun x : ℝ ↦ (x : ℂ) * (φ x : ℂ)) = fun x : ℝ ↦ ((x * φ x : ℝ) : ℂ) := by
      ext x; push_cast; rfl
    rw [hcast, integral_complex_ofReal]
  have h2 : weakCharFunMomentAux P φ 2 0 = (weakMoment P φ 2 : ℂ) := by
    simp only [weakCharFunMomentAux, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      mul_one, weakMoment_def]
    have hcast : (fun x : ℝ ↦ (x : ℂ) ^ 2 * (φ x : ℂ)) = fun x : ℝ ↦ ((x ^ 2 * φ x : ℝ) : ℂ) := by
      ext x; push_cast; rfl
    rw [hcast, integral_complex_ofReal]
  rw [weakCumulant_def, iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, hd_quot.deriv,
    weakCharFun_zero, h1, h2, weakSecondCumulantFromMoments_def]
  push_cast
  have hI2 : Complex.I ^ (-(2 : ℤ)) = (-1 : ℂ) := by
    rw [_root_.zpow_neg, zpow_two, Complex.I_mul_I, inv_neg, inv_one]
  rw [hI2]
  have hm0_c : (weakMoment P φ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm₀.ne'
  field_simp [hm0_c]; ring_nf; simp only [Complex.I_sq]; ring

/-- Strong consistency of the empirical first normalized weak cumulant. -/
theorem ae_tendsto_weakFirstCumulantFromMoments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ) (φ : 𝓢(ℝ, ℝ))
    (hm₀ : weakMoment P φ 0 ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ weakFirstCumulantFromMoments
      (empWeakMoment φ 0 n (fun i ↦ X i ω)) (empWeakMoment φ 1 n (fun i ↦ X i ω)))
      atTop (𝓝 (weakFirstCumulantFromMoments (weakMoment P φ 0) (weakMoment P φ 1))) := by
  filter_upwards [ae_tendsto_empWeakMoment hindep hX φ 0,
    ae_tendsto_empWeakMoment hindep hX φ 1] with ω h0 h1
  exact h1.div h0 hm₀

/-- Strong consistency of the empirical second normalized weak cumulant. -/
theorem ae_tendsto_weakSecondCumulantFromMoments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ) (φ : 𝓢(ℝ, ℝ))
    (hm₀ : weakMoment P φ 0 ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ weakSecondCumulantFromMoments
      (empWeakMoment φ 0 n (fun i ↦ X i ω)) (empWeakMoment φ 1 n (fun i ↦ X i ω))
      (empWeakMoment φ 2 n (fun i ↦ X i ω)))
      atTop (𝓝 (weakSecondCumulantFromMoments
        (weakMoment P φ 0) (weakMoment P φ 1) (weakMoment P φ 2))) := by
  filter_upwards [ae_tendsto_empWeakMoment hindep hX φ 0, ae_tendsto_empWeakMoment hindep hX φ 1,
    ae_tendsto_empWeakMoment hindep hX φ 2] with ω h0 h1 h2
  exact (h2.div h0 hm₀).sub ((h1.div h0 hm₀).pow 2)

/-- Strong consistency of the empirical third normalized weak cumulant. -/
theorem ae_tendsto_weakThirdCumulantFromMoments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ) (φ : 𝓢(ℝ, ℝ))
    (hm₀ : weakMoment P φ 0 ≠ 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ weakThirdCumulantFromMoments
      (empWeakMoment φ 0 n (fun i ↦ X i ω)) (empWeakMoment φ 1 n (fun i ↦ X i ω))
      (empWeakMoment φ 2 n (fun i ↦ X i ω)) (empWeakMoment φ 3 n (fun i ↦ X i ω)))
      atTop (𝓝 (weakThirdCumulantFromMoments
        (weakMoment P φ 0) (weakMoment P φ 1) (weakMoment P φ 2) (weakMoment P φ 3))) := by
  filter_upwards [ae_tendsto_empWeakMoment hindep hX φ 0, ae_tendsto_empWeakMoment hindep hX φ 1,
    ae_tendsto_empWeakMoment hindep hX φ 2, ae_tendsto_empWeakMoment hindep hX φ 3] with
    ω h0 h1 h2 h3
  exact ((h3.div h0 hm₀).sub
    ((tendsto_const_nhds.mul (h2.div h0 hm₀)).mul (h1.div h0 hm₀))).add
    (tendsto_const_nhds.mul ((h1.div h0 hm₀).pow 3))

/-! ### 3. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness on the standard Gaussian law `gaussianReal 0 1` probed by the
standard Gaussian Schwartz kernel `gaussianKernel 1 zero_lt_one`, simultaneously witnessing strict
positivity of the zeroth weak moment, unit total mass of the normalized kernel-weighted density,
vanishing of the population characteristic-function discrepancy at the true law, and the analytic
first and second cumulant–moment recursion identities. -/
theorem exists_transform_cumulant_witness :
    let P : Measure ℝ := gaussianReal 0 1
    let φ : 𝓢(ℝ, ℝ) := gaussianKernel 1 zero_lt_one
    0 < weakMoment P φ 0 ∧
      ∫ x, kernelWeightedDensity (gaussianPDFReal 0 1) φ x = 1 ∧
      weakCharFunDiscrepancy P φ (weakCharFun P φ) (gaussianPDFReal 0 1) = 0 ∧
      weakCumulant P φ 1 =
        (weakFirstCumulantFromMoments (weakMoment P φ 0) (weakMoment P φ 1) : ℂ) ∧
      weakCumulant P φ 2 =
        (weakSecondCumulantFromMoments (weakMoment P φ 0) (weakMoment P φ 1)
          (weakMoment P φ 2) : ℂ) := by
  dsimp only
  let P : Measure ℝ := gaussianReal 0 1
  let φ : 𝓢(ℝ, ℝ) := gaussianKernel 1 zero_lt_one
  have hφ_pos : IsPositiveSchwartzKernel φ := isPositiveSchwartzKernel_gaussianKernel 1 zero_lt_one
  have hm₀_P : 0 < weakMoment P φ 0 := weakMoment_zero_pos P hφ_pos
  have hm₀_f : densityWeakMoment (gaussianPDFReal 0 1) φ 0 ≠ 0 := by
    have hP_dens : weakMoment P φ 0 = densityWeakMoment (gaussianPDFReal 0 1) φ 0 := by
      have hP : P = volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
        rw [show P = volume.withDensity (gaussianPDF 0 1) from
          gaussianReal_of_var_ne_zero 0 one_ne_zero]
        rfl
      rw [hP]
      exact weakMoment_withDensity_eq_densityWeakMoment
        continuous_gaussianPDFReal_std_tc.aemeasurable
        (Eventually.of_forall (gaussianPDFReal_nonneg 0 1)) φ 0
    rw [← hP_dens]; exact hm₀_P.ne'
  exact ⟨hm₀_P,
    integral_kernelWeightedDensity_eq_one (gaussianPDFReal 0 1) φ hm₀_f,
    weakCharFunDiscrepancy_self P φ (gaussianPDFReal 0 1),
    weakCumulant_one_eq_weakFirstCumulantFromMoments P φ hm₀_P,
    weakCumulant_two_eq_weakSecondCumulantFromMoments P φ hm₀_P⟩

end Papers.arxiv_2604_23619
