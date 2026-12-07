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

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Regularised Reconstruction of the Density via Tikhonov Inversion

Formalization under standard Lean axioms of Section 3.3 of
R. Labouriau, *Weak Moment Methods for Statistical Inference: with an Application to Robust
Estimation*, `arXiv:2604.23619v1`:

1. **Fourier link and the kernel multiplication operator $M_\varphi$**:
   Pointwise multiplication `mulKernelFun`, the weak characteristic function `weakCharFunDensity`
   and its Fourier-integral representation `weakCharFunDensity_eq_fourierIntegral_mulKernelFun`,
   and the $L^2(\mathbb{R})$ continuous linear operator `mulKernelL2`, together with its
   boundedness, self-adjointness, injectivity, dense range, vanishing infimum of positive Schwartz
   kernels, and unboundedness of $M_\varphi^{-1}$.
2. **Tikhonov-regularised reconstruction $R_\lambda$ and variational optimality**
   (Equation (3) `\label{eq:tikh}`, Remark 3.4 `\label{rem:three-layers}`):
   Pointwise multiplier `tikhonovWeight` and reconstruction `tikhonovReconstructFun`, the
   $L^2(\mathbb{R})$ operator `tikhonovReconstructL2` with sharp bound $\le 1 / (2 \sqrt{\lambda})$,
   normal equation $(M_\varphi^2 + \lambda I) R_\lambda g = M_\varphi g$, objective functional
   `tikhonovObjectiveL2`, completion-of-the-square identity `tikhonovObjectiveL2_eq_min_add_sq`,
   strong convexity lower bound `tikhonovObjectiveL2_ge`, and unique global minimiser theorem
   `tikhonovObjectiveL2_min_lt_of_ne` and `forall_tikhonovObjectiveL2_le_iff_eq`.
3. **$L^2$-consistency, source-condition rate, and non-parametric stability**
   (Theorem 3.5 `\label{thm:tikh-conv}`, Remark 3.6 `\label{rem:nonpar}`):
   $L^2$-consistency $\|R_\lambda (M_\varphi f) - f\|_{L^2} \to 0$ as $\lambda \to 0^+$, sharp
   source-condition constant $c_\nu = (\nu/2)^{\nu/2} (1 - \nu/2)^{1 - \nu/2}$
   (`tikhonovSourceConst`), Young/AM-GM envelope inequality $s^\nu / (s^2 + 1) \le c_\nu \le 1$,
   and $O(\lambda^{\nu/2})$ convergence rate under $f = \varphi^\nu h$ with $\nu \in (0, 2)$.
4. **Concrete intended-domain witness**:
   Explicit Gaussian Schwartz kernel `stdGaussianKernel` ($\varphi(x) = e^{-x^2/2}$) and
   unit-interval $L^2(\mathbb{R})$ density `unitIntervalDensityL2`
   (`stdGaussianKernel_reconstruction_witness`).

## Main declarations

* `Papers.arxiv_2604_23619.mulKernelFun`, `Papers.arxiv_2604_23619.weakCharFunDensity`,
  `Papers.arxiv_2604_23619.weakCharFunDensity_eq_fourierIntegral_mulKernelFun`
* `Papers.arxiv_2604_23619.mulKernelL2`, `Papers.arxiv_2604_23619.coeFn_mulKernelL2`,
  `Papers.arxiv_2604_23619.norm_mulKernelL2_apply_le`,
  `Papers.arxiv_2604_23619.opNorm_mulKernelL2_le`,
  `Papers.arxiv_2604_23619.inner_mulKernelL2_left`,
  `Papers.arxiv_2604_23619.isSelfAdjoint_mulKernelL2`,
  `Papers.arxiv_2604_23619.injective_mulKernelL2`,
  `Papers.arxiv_2604_23619.ker_mulKernelL2_eq_bot`,
  `Papers.arxiv_2604_23619.denseRange_mulKernelL2`,
  `Papers.arxiv_2604_23619.sInf_range_pos_schwartz_eq_zero`,
  `Papers.arxiv_2604_23619.forall_exists_norm_gt_mul_norm_mulKernelL2`,
  `Papers.arxiv_2604_23619.not_exists_continuousLinearMap_leftInverse_mulKernelL2`
* `Papers.arxiv_2604_23619.tikhonovWeight`, `Papers.arxiv_2604_23619.tikhonovReconstructFun`,
  `Papers.arxiv_2604_23619.tikhonovReconstructL2`,
  `Papers.arxiv_2604_23619.tikhonovObjectiveL2`,
  `Papers.arxiv_2604_23619.tikhonovObjectiveL2_eq_min_add_sq`,
  `Papers.arxiv_2604_23619.tikhonovObjectiveL2_ge`,
  `Papers.arxiv_2604_23619.tikhonovObjectiveL2_min_lt_of_ne`,
  `Papers.arxiv_2604_23619.forall_tikhonovObjectiveL2_le_iff_eq`
* `Papers.arxiv_2604_23619.tendsto_tikhonovReconstructL2_sub_self`,
  `Papers.arxiv_2604_23619.tendsto_tikhonovReconstructL2_mulKernelL2`,
  `Papers.arxiv_2604_23619.tikhonovSourceConst`,
  `Papers.arxiv_2604_23619.rpow_div_sq_add_one_le_tikhonovSourceConst`,
  `Papers.arxiv_2604_23619.sourceConditionFun`, `Papers.arxiv_2604_23619.sourceConditionL2`,
  `Papers.arxiv_2604_23619.norm_tikhonovReconstructL2_sourceConditionL2_sub_le`,
  `Papers.arxiv_2604_23619.integral_sq_tikhonovReconstructFun_sourceConditionFun_sub_le`
* `Papers.arxiv_2604_23619.stdGaussianKernel`,
  `Papers.arxiv_2604_23619.unitIntervalDensityL2`,
  `Papers.arxiv_2604_23619.stdGaussianKernel_reconstruction_witness`

## Source correspondence

* `260620-DistributionalStatisticalModel-A2-arXiv-V02.tex`:
  * Section 3.3 (`\label{subsec:reconstruction}`, lines 528–538): `mulKernelFun`,
    `weakCharFunDensity`, `weakCharFunDensity_eq_fourierIntegral_mulKernelFun`, `mulKernelL2`.
  * Proposition 3.3 (`\label{prop:Mphi}`, lines 540–550): `norm_mulKernelL2_apply_le`,
    `opNorm_mulKernelL2_le`, `inner_mulKernelL2_left`, `isSelfAdjoint_mulKernelL2`,
    `injective_mulKernelL2`, `ker_mulKernelL2_eq_bot`, `denseRange_mulKernelL2`,
    `sInf_range_pos_schwartz_eq_zero`, `forall_exists_norm_gt_mul_norm_mulKernelL2`,
    `not_exists_continuousLinearMap_leftInverse_mulKernelL2`.
  * Equation (3) (`\label{eq:tikh}`, lines 552–561) and Remark 3.4 (`\label{rem:three-layers}`,
    lines 562–573): `tikhonovWeight`, `tikhonovReconstructFun`, `tikhonovReconstructL2`,
    `mulKernelL2_comp_mulKernelL2_add_smul_tikhonovReconstructL2`, `tikhonovObjectiveL2`,
    `tikhonovObjectiveL2_eq_min_add_sq`, `tikhonovObjectiveL2_ge`,
    `tikhonovObjectiveL2_min_lt_of_ne`, `forall_tikhonovObjectiveL2_le_iff_eq`.
  * Theorem 3.5 (`\label{thm:tikh-conv}`, lines 575–590) and Remark 3.6 (`\label{rem:nonpar}`,
    lines 600–612): `tendsto_tikhonovReconstructL2_sub_self`,
    `tendsto_tikhonovReconstructL2_mulKernelL2`, `tikhonovSourceConst`,
    `rpow_div_sq_add_one_le_tikhonovSourceConst`, `sourceConditionFun`, `sourceConditionL2`,
    `norm_tikhonovReconstructL2_sourceConditionL2_sub_le`,
    `integral_sq_tikhonovReconstructFun_sourceConditionFun_sub_le`,
    `norm_tikhonovReconstructL2_sub_le`,
    `norm_tikhonovReconstructL2_noisy_sourceConditionL2_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal FourierTransform InnerProduct InnerProductSpace NNReal SchwartzMap

namespace Papers.arxiv_2604_23619

/-! ### Auxiliary bounded multiplication operators on $L^2(\mathbb{R})$ -/

/-- Pointwise multiplication by a bounded measurable weight preserves $L^2(\mathbb{R})$
membership. -/
theorem memLp_mul_of_bound {w : ℝ → ℝ} (hw : AEStronglyMeasurable w (volume : Measure ℝ))
    (C : ℝ) (hC : ∀ x : ℝ, |w x| ≤ C) {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) :
    MemLp (fun x ↦ w x * f x) 2 (volume : Measure ℝ) :=
  hf.of_le_mul (hw.mul hf.aestronglyMeasurable) <| Eventually.of_forall fun x ↦ by
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)

/-- Linear map on $L^2(\mathbb{R})$ induced by pointwise multiplication by a bounded measurable
weight $w$. -/
def mulWeightLM (w : ℝ → ℝ) (hw : AEStronglyMeasurable w (volume : Measure ℝ))
    (C : ℝ) (hC : ∀ x : ℝ, |w x| ≤ C) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ) where
  toFun f := (memLp_mul_of_bound hw C hC (Lp.memLp f)).toLp (fun x ↦ w x * f x)
  map_add' f g := by
    ext1
    filter_upwards [(memLp_mul_of_bound hw C hC (Lp.memLp (f + g))).coeFn_toLp,
      Lp.coeFn_add ((memLp_mul_of_bound hw C hC (Lp.memLp f)).toLp (fun x ↦ w x * f x))
        ((memLp_mul_of_bound hw C hC (Lp.memLp g)).toLp (fun x ↦ w x * g x)),
      (memLp_mul_of_bound hw C hC (Lp.memLp f)).coeFn_toLp,
      (memLp_mul_of_bound hw C hC (Lp.memLp g)).coeFn_toLp,
      Lp.coeFn_add f g] with x hfg hadd hf hg hfg_add
    simp only [hfg, hadd, Pi.add_apply, hf, hg, hfg_add, mul_add]
  map_smul' c f := by
    ext1
    filter_upwards [(memLp_mul_of_bound hw C hC (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_mul_of_bound hw C hC (Lp.memLp f)).toLp (fun x ↦ w x * f x)),
      (memLp_mul_of_bound hw C hC (Lp.memLp f)).coeFn_toLp,
      Lp.coeFn_smul c f] with x hcf hsmul hf hcf_smul
    simp only [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, hcf_smul, smul_eq_mul]; ring

theorem coeFn_mulWeightLM (w : ℝ → ℝ) (hw : AEStronglyMeasurable w (volume : Measure ℝ))
    (C : ℝ) (hC : ∀ x : ℝ, |w x| ≤ C) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (mulWeightLM w hw C hC f : ℝ → ℝ) =ᵐ[volume] fun x ↦ w x * f x :=
  (memLp_mul_of_bound hw C hC (Lp.memLp f)).coeFn_toLp

theorem norm_mulWeightLM_le (w : ℝ → ℝ) (hw : AEStronglyMeasurable w (volume : Measure ℝ))
    (C : ℝ) (hC : ∀ x : ℝ, |w x| ≤ C) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖mulWeightLM w hw C hC f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_mulWeightLM w hw C hC f] with x hx
  rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)

/-- Continuous linear multiplication operator on $L^2(\mathbb{R})$ associated with a bounded
measurable weight $w : \mathbb{R} \to \mathbb{R}$. -/
def mulWeightCLM (w : ℝ → ℝ) (hw : AEStronglyMeasurable w (volume : Measure ℝ))
    (C : ℝ) (hC : ∀ x : ℝ, |w x| ≤ C) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous (mulWeightLM w hw C hC) C (norm_mulWeightLM_le w hw C hC)

theorem coeFn_mulWeightCLM (w : ℝ → ℝ) (hw : AEStronglyMeasurable w (volume : Measure ℝ))
    (C : ℝ) (hC : ∀ x : ℝ, |w x| ≤ C) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (mulWeightCLM w hw C hC f : ℝ → ℝ) =ᵐ[volume] fun x ↦ w x * f x :=
  coeFn_mulWeightLM w hw C hC f

theorem norm_mulWeightCLM_apply_le (w : ℝ → ℝ) (hw : AEStronglyMeasurable w (volume : Measure ℝ))
    (C : ℝ) (hC : ∀ x : ℝ, |w x| ≤ C) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖mulWeightCLM w hw C hC f‖ ≤ C * ‖f‖ :=
  norm_mulWeightLM_le w hw C hC f

theorem opNorm_mulWeightCLM_le (w : ℝ → ℝ) (hw : AEStronglyMeasurable w (volume : Measure ℝ))
    (C : ℝ) (hC₀ : 0 ≤ C) (hC : ∀ x : ℝ, |w x| ≤ C) : ‖mulWeightCLM w hw C hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC₀ _

theorem inner_mulWeightCLM_left (w : ℝ → ℝ) (hw : AEStronglyMeasurable w (volume : Measure ℝ))
    (C : ℝ) (hC : ∀ x : ℝ, |w x| ≤ C) (f h : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪mulWeightCLM w hw C hC f, h⟫_ℝ = ⟪f, mulWeightCLM w hw C hC h⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulWeightCLM w hw C hC f, coeFn_mulWeightCLM w hw C hC h] with x hfx hhx
  simp only [hfx, hhx, RCLike.inner_apply, conj_trivial]; ring

private theorem norm_sq_Lp_two_eq_integral_sq (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ x : ℝ, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])

/-! ### 1. Pointwise kernel multiplication, Fourier link, and the operator $M_\varphi$ -/

/-- Pointwise multiplication of a function $f : \mathbb{R} \to \mathbb{R}$ by a Schwartz kernel
$\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{R})$, producing $g(x) = \varphi(x) f(x)$. -/
def mulKernelFun (φ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ) (x : ℝ) : ℝ := φ x * f x

theorem mulKernelFun_def (φ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ) : mulKernelFun φ f = fun x ↦ φ x * f x := rfl

@[simp, grind =]
theorem mulKernelFun_apply (φ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ) (x : ℝ) : mulKernelFun φ f x = φ x * f x :=
  rfl

@[simp]
theorem mulKernelFun_zero (φ : 𝓢(ℝ, ℝ)) : mulKernelFun φ 0 = 0 := by ext x; simp

@[simp]
theorem mulKernelFun_add (φ : 𝓢(ℝ, ℝ)) (f₁ f₂ : ℝ → ℝ) :
    mulKernelFun φ (f₁ + f₂) = mulKernelFun φ f₁ + mulKernelFun φ f₂ := by ext x; simp [mul_add]

@[simp]
theorem mulKernelFun_sub (φ : 𝓢(ℝ, ℝ)) (f₁ f₂ : ℝ → ℝ) :
    mulKernelFun φ (f₁ - f₂) = mulKernelFun φ f₁ - mulKernelFun φ f₂ := by ext x; simp [mul_sub]

@[simp]
theorem mulKernelFun_neg (φ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ) :
    mulKernelFun φ (-f) = -mulKernelFun φ f := by ext x; simp

@[simp]
theorem mulKernelFun_smul (φ : 𝓢(ℝ, ℝ)) (c : ℝ) (f : ℝ → ℝ) :
    mulKernelFun φ (c • f) = c • mulKernelFun φ f := by ext x; simp [mul_left_comm]

/-- Pointwise bound $|\varphi(x) f(x)| \le \|\varphi\|_\infty |f(x)|$. -/
theorem abs_mulKernelFun_le_seminorm_mul (φ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ) (x : ℝ) :
    |mulKernelFun φ f x| ≤ SchwartzMap.seminorm ℝ 0 0 φ * |f x| := by
  rw [mulKernelFun_apply, abs_mul]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using φ.norm_le_seminorm ℝ x)
    (abs_nonneg _)

/-- Pointwise multiplication by a Schwartz kernel preserves $L^p(\mathbb{R})$ membership. -/
theorem memLp_mulKernelFun (φ : 𝓢(ℝ, ℝ)) {p : ℝ≥0∞} {f : ℝ → ℝ}
    (hf : MemLp f p (volume : Measure ℝ)) : MemLp (mulKernelFun φ f) p (volume : Measure ℝ) :=
  hf.of_le_mul (φ.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) <|
    Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_mulKernelFun_le_seminorm_mul φ f x

/-- If $f \in L^2(\mathbb{R})$ and $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{R})$, then the
kernel-weighted product $g = \varphi f$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_mulKernelFun_of_memLp_two (φ : 𝓢(ℝ, ℝ)) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume : Measure ℝ)) : Integrable (mulKernelFun φ f) (volume : Measure ℝ) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (φ.toLp 2 (volume : Measure ℝ)) (hf.toLp f)).congr ?_
  filter_upwards [φ.coeFn_toLp 2 (volume : Measure ℝ), hf.coeFn_toLp] with x hφx hfx
  simp only [RCLike.inner_apply, conj_trivial, hφx, hfx, mulKernelFun_apply, mul_comm]

/-- The weak characteristic function ${}^{(\varphi)}\phi_{T_f, \varphi}(t) =
\int_{\mathbb{R}} e^{i t x} \varphi(x) f(x) \, dx$ of a density $f$ paired with a Schwartz kernel
$\varphi$. -/
def weakCharFunDensity (φ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ((φ x * f x : ℝ) : ℂ)

theorem weakCharFunDensity_def (φ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ) :
    weakCharFunDensity φ f = fun (t : ℝ) ↦
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ((φ x * f x : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem weakCharFunDensity_apply (φ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ) (t : ℝ) :
    weakCharFunDensity φ f t =
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * ((φ x * f x : ℝ) : ℂ) := rfl

/-- The weak characteristic function ${}^{(\varphi)}\phi_{T_f, \varphi}(t)$ is the Fourier integral
of the regularised density $g = M_\varphi f = \varphi f$. -/
theorem weakCharFunDensity_eq_integral_mulKernelFun (φ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ) (t : ℝ) :
    weakCharFunDensity φ f t =
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (mulKernelFun φ f x : ℂ) := rfl

/-- Explicit connection between the probabilist's weak characteristic function
${}^{(\varphi)}\phi_{T_f, \varphi}(t) = \int_{\mathbb{R}} e^{i t x} g(x) \, dx$ and Mathlib's
unitary Fourier integral $\mathcal{F} g(\xi) = \int_{\mathbb{R}} e^{-2\pi i x \xi} g(x) \, dx$
evaluated at frequency $\xi = -t / (2\pi)$, where $g = M_\varphi f$. -/
theorem weakCharFunDensity_eq_fourierIntegral_mulKernelFun (φ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ) (t : ℝ) :
    weakCharFunDensity φ f t =
      𝓕 (fun x : ℝ ↦ (mulKernelFun φ f x : ℂ)) (-t / (2 * Real.pi)) := by
  rw [weakCharFunDensity_apply, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mulKernelFun_apply]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

/-- At frequency $t = 0$, the weak characteristic function equals the total integral of
$g = M_\varphi f$. -/
theorem weakCharFunDensity_zero (φ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ) :
    weakCharFunDensity φ f 0 = ((∫ x : ℝ, mulKernelFun φ f x : ℝ) : ℂ) := by
  rw [weakCharFunDensity_apply, ← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mulKernelFun_apply])

/-- Uniform bound
$|{}^{(\varphi)}\phi_{T_f, \varphi}(t)| \le \int_{\mathbb{R}} |\varphi(x) f(x)| \, dx$
for the weak characteristic function of a density. -/
theorem norm_weakCharFunDensity_le (φ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ) (t : ℝ) :
    ‖weakCharFunDensity φ f t‖ ≤ ∫ x : ℝ, |mulKernelFun φ f x| := by
  rw [weakCharFunDensity_eq_integral_mulKernelFun]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hexp : ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, show (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 by simp, Real.exp_zero]
  rw [norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The multiplication operator $M_\varphi : L^2(\mathbb{R}) \to L^2(\mathbb{R})$,
$f \mapsto \varphi f$, as a continuous linear map on $L^2(\mathbb{R})$. -/
def mulKernelL2 (φ : 𝓢(ℝ, ℝ)) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  mulWeightCLM φ φ.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 φ) fun x ↦ by
    simpa only [Real.norm_eq_abs] using φ.norm_le_seminorm ℝ x

/-- Almost-everywhere pointwise formula for the $L^2(\mathbb{R})$ multiplication operator
$M_\varphi$. -/
theorem coeFn_mulKernelL2 (φ : 𝓢(ℝ, ℝ)) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (mulKernelL2 φ f : ℝ → ℝ) =ᵐ[volume] fun x ↦ φ x * f x :=
  coeFn_mulWeightCLM φ φ.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 φ) _ f

/-- The $L^2(\mathbb{R})$ operator `mulKernelL2` agrees almost everywhere with `mulKernelFun`. -/
theorem coeFn_mulKernelL2_eq_mulKernelFun (φ : 𝓢(ℝ, ℝ)) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (mulKernelL2 φ f : ℝ → ℝ) =ᵐ[volume] mulKernelFun φ f := coeFn_mulKernelL2 φ f

/-- Compatibility of `mulKernelL2` with `MemLp.toLp` and `mulKernelFun`. -/
theorem mulKernelL2_toLp (φ : 𝓢(ℝ, ℝ)) {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) :
    mulKernelL2 φ (hf.toLp f) = (memLp_mulKernelFun φ hf).toLp (mulKernelFun φ f) := by
  ext1
  filter_upwards [coeFn_mulKernelL2 φ (hf.toLp f), hf.coeFn_toLp,
    (memLp_mulKernelFun φ hf).coeFn_toLp] with x hM hto hmul
  rw [hM, hto, hmul, mulKernelFun_apply]

/-! ### Proposition 3.3: Spectral and algebraic properties of $M_\varphi$ -/

/-- Boundedness of $M_\varphi$ on $L^2(\mathbb{R})$:
$\|M_\varphi f\|_{L^2} \le \|\varphi\|_\infty \|f\|_{L^2}$. -/
theorem norm_mulKernelL2_apply_le (φ : 𝓢(ℝ, ℝ)) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖mulKernelL2 φ f‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ * ‖f‖ :=
  norm_mulWeightCLM_apply_le φ φ.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 φ) _ f

/-- Operator norm bound $\|M_\varphi\|_{L^2 \to L^2} \le \|\varphi\|_\infty$. -/
theorem opNorm_mulKernelL2_le (φ : 𝓢(ℝ, ℝ)) : ‖mulKernelL2 φ‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ :=
  opNorm_mulWeightCLM_le φ φ.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 φ)
    (apply_nonneg _ _) _

/-- Symmetry of $M_\varphi$ with respect to the $L^2(\mathbb{R})$ inner product:
$\langle M_\varphi f, h \rangle_{L^2} = \langle f, M_\varphi h \rangle_{L^2}$. -/
theorem inner_mulKernelL2_left (φ : 𝓢(ℝ, ℝ)) (f h : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪mulKernelL2 φ f, h⟫_ℝ = ⟪f, mulKernelL2 φ h⟫_ℝ :=
  inner_mulWeightCLM_left φ φ.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 φ) _ f h

/-- The underlying linear map of $M_\varphi$ is symmetric on $L^2(\mathbb{R})$. -/
theorem isSymmetric_mulKernelL2 (φ : 𝓢(ℝ, ℝ)) :
    (mulKernelL2 φ : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ)).IsSymmetric :=
  inner_mulKernelL2_left φ

/-- The multiplication operator $M_\varphi$ is self-adjoint on $L^2(\mathbb{R})$. -/
theorem isSelfAdjoint_mulKernelL2 (φ : 𝓢(ℝ, ℝ)) : IsSelfAdjoint (mulKernelL2 φ) :=
  (isSymmetric_mulKernelL2 φ).isSelfAdjoint

/-- The Hilbert-space adjoint of $M_\varphi$ is $M_\varphi$ itself. -/
@[simp]
theorem adjoint_mulKernelL2 (φ : 𝓢(ℝ, ℝ)) :
    ContinuousLinearMap.adjoint (mulKernelL2 φ) = mulKernelL2 φ := isSelfAdjoint_mulKernelL2 φ

/-- Injectivity of $M_\varphi$ on $L^2(\mathbb{R})$ whenever $\varphi(x) \ne 0$ almost
everywhere. -/
theorem injective_mulKernelL2_of_ae_ne_zero {φ : 𝓢(ℝ, ℝ)}
    (hφ : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), φ x ≠ 0) : Function.Injective (mulKernelL2 φ) := by
  intro f₁ f₂ hEq
  have hsub : mulKernelL2 φ (f₁ - f₂) = 0 := by rw [map_sub, hEq, sub_self]
  have hae : (mulKernelL2 φ (f₁ - f₂) : ℝ → ℝ) =ᵐ[volume] 0 :=
    hsub ▸ Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)
  refine Lp.ext ?_
  filter_upwards [hφ, coeFn_mulKernelL2 φ (f₁ - f₂), hae, Lp.coeFn_sub f₁ f₂] with
    x hφx hMx h0x hsubx
  rw [hMx, Pi.zero_apply, hsubx, Pi.sub_apply, mul_eq_zero] at h0x
  exact sub_eq_zero.mp (h0x.resolve_left hφx)

/-- Injectivity of $M_\varphi$ on $L^2(\mathbb{R})$ for any strictly positive Schwartz kernel
$\varphi > 0$. -/
theorem injective_mulKernelL2 {φ : 𝓢(ℝ, ℝ)} (hφ : ∀ x : ℝ, 0 < φ x) :
    Function.Injective (mulKernelL2 φ) :=
  injective_mulKernelL2_of_ae_ne_zero (Eventually.of_forall fun x ↦ (hφ x).ne')

/-- The kernel of $M_\varphi$ on $L^2(\mathbb{R})$ is trivial when $\varphi > 0$. -/
theorem ker_mulKernelL2_eq_bot {φ : 𝓢(ℝ, ℝ)} (hφ : ∀ x : ℝ, 0 < φ x) :
    LinearMap.ker (mulKernelL2 φ).toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr (injective_mulKernelL2 hφ)

/-- The range of $M_\varphi$ has topological closure equal to all of $L^2(\mathbb{R})$ when
$\varphi > 0$. -/
theorem topologicalClosure_range_mulKernelL2 {φ : 𝓢(ℝ, ℝ)} (hφ : ∀ x : ℝ, 0 < φ x) :
    (LinearMap.range (mulKernelL2 φ).toLinearMap).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  have horth := ContinuousLinearMap.orthogonal_range (mulKernelL2 φ)
  rw [adjoint_mulKernelL2] at horth
  exact horth.trans (ker_mulKernelL2_eq_bot hφ)

/-- The range of $M_\varphi$ is dense in $L^2(\mathbb{R})$ when $\varphi > 0$, so the inverse
$M_\varphi^{-1}$ is densely defined on $L^2(\mathbb{R})$. -/
theorem denseRange_mulKernelL2 {φ : 𝓢(ℝ, ℝ)} (hφ : ∀ x : ℝ, 0 < φ x) :
    DenseRange (mulKernelL2 φ) := by
  rw [denseRange_iff_closure_range]
  have htop := congrArg SetLike.coe (topologicalClosure_range_mulKernelL2 hφ)
  simpa only [Submodule.topologicalClosure_coe, LinearMap.coe_range,
    ContinuousLinearMap.coe_coe, Submodule.top_coe] using htop

/-- Every strictly positive Schwartz kernel $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{R})$ has
$\inf_{x \in \mathbb{R}} \varphi(x) = 0$. -/
theorem sInf_range_pos_schwartz_eq_zero {φ : 𝓢(ℝ, ℝ)} (hφ : ∀ x : ℝ, 0 < φ x) :
    sInf (Set.range φ) = 0 := by
  have hne : (Set.range φ).Nonempty := ⟨φ 0, 0, rfl⟩
  have hbdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨x, rfl⟩; exact (hφ x).le⟩
  refine le_antisymm ?_ (le_csInf hne (by rintro _ ⟨x, rfl⟩; exact (hφ x).le))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let M : ℝ := SchwartzMap.seminorm ℝ 1 0 φ
  have hM : 0 ≤ M := apply_nonneg _ _
  let x : ℝ := (M + 1) / ε
  have hx_pos : 0 < x := div_pos (by linarith) hε
  refine (csInf_le hbdd ⟨x, rfl⟩).trans ?_
  have hdecay := φ.norm_pow_mul_le_seminorm ℝ 1 x
  simp only [pow_one, Real.norm_eq_abs, abs_of_pos hx_pos, abs_of_pos (hφ x)] at hdecay
  have hxM : x * φ x ≤ x * ε := by
    calc
      x * φ x ≤ M := hdecay
      _ ≤ M + 1 := by linarith
      _ = x * ε := by dsimp [x]; rw [div_mul_cancel₀ _ hε.ne']
  exact le_of_mul_le_mul_left hxM hx_pos

/-- Unboundedness of the inverse of $M_\varphi$ on $L^2(\mathbb{R})$: for every constant
$C \in \mathbb{R}$, there exists a non-zero $f \in L^2(\mathbb{R})$ such that
$C \|M_\varphi f\|_{L^2} < \|f\|_{L^2}$. -/
theorem forall_exists_norm_gt_mul_norm_mulKernelL2 (φ : 𝓢(ℝ, ℝ)) (C : ℝ) :
    ∃ f : Lp ℝ 2 (volume : Measure ℝ), f ≠ 0 ∧ C * ‖mulKernelL2 φ f‖ < ‖f‖ := by
  let M : ℝ := SchwartzMap.seminorm ℝ 1 0 φ
  have hM : 0 ≤ M := apply_nonneg _ _
  let K : ℝ := max C 0 + 1
  have hK : 0 < K := by positivity
  let R : ℝ := K * (M + 1)
  have hR : 0 < R := by positivity
  let s : Set ℝ := Set.Icc R (R + 1)
  have hs : MeasurableSet s := measurableSet_Icc
  have hvol : (volume : Measure ℝ) s = 1 := by simp [s, Real.volume_Icc]
  have hμs : (volume : Measure ℝ) s ≠ ⊤ := hvol ▸ ENNReal.one_ne_top
  let f : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 hs hμs (1 : ℝ)
  have hnorm_f : ‖f‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Measure.real, hvol]; simp
  have hf_ne : f ≠ 0 := by intro h0; simp [h0] at hnorm_f
  have hbound : ‖mulKernelL2 φ f‖ ≤ (1 / K) * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [coeFn_mulKernelL2 φ f,
      @indicatorConstLp_coeFn ℝ ℝ _ 2 (volume : Measure ℝ) _ s hs hμs (1 : ℝ)] with x hMx hfx
    rw [hMx, hfx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    by_cases hxs : x ∈ s
    · have hx_pos : 0 < x := hR.trans_le hxs.1
      have hdecay := φ.norm_pow_mul_le_seminorm ℝ 1 x
      simp only [pow_one, Real.norm_eq_abs, abs_of_pos hx_pos] at hdecay
      have hRφ : R * |φ x| ≤ M :=
        (mul_le_mul_of_nonneg_right hxs.1 (abs_nonneg _)).trans hdecay
      have hφ_le : |φ x| ≤ 1 / K := by
        rw [le_div_iff₀' hK]
        have hM1 : 0 < M + 1 := by linarith
        have hKM : (K * |φ x|) * (M + 1) ≤ 1 * (M + 1) := by
          calc
            (K * |φ x|) * (M + 1) = R * |φ x| := by dsimp [R]; ring
            _ ≤ M := hRφ
            _ ≤ 1 * (M + 1) := by linarith
        exact le_of_mul_le_mul_right hKM hM1
      exact mul_le_mul_of_nonneg_right hφ_le (abs_nonneg _)
    · simp [Set.indicator_of_notMem hxs]
  refine ⟨f, hf_ne, ?_⟩
  rw [hnorm_f, mul_one] at hbound
  rcases le_or_gt C 0 with hC | hC
  · linarith [mul_nonpos_of_nonpos_of_nonneg hC (norm_nonneg (mulKernelL2 φ f))]
  · have hCK : C < K := by dsimp [K]; linarith [le_max_left C 0]
    calc
      C * ‖mulKernelL2 φ f‖ ≤ C * (1 / K) := mul_le_mul_of_nonneg_left hbound hC.le
      _ < K * (1 / K) := mul_lt_mul_of_pos_right hCK (one_div_pos.mpr hK)
      _ = 1 := mul_one_div_cancel hK.ne'
      _ = ‖f‖ := hnorm_f.symm

/-- The multiplication operator $M_\varphi$ has no bounded linear left inverse on
$L^2(\mathbb{R})$. -/
theorem not_exists_continuousLinearMap_leftInverse_mulKernelL2 (φ : 𝓢(ℝ, ℝ)) :
    ¬ ∃ T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
      T.comp (mulKernelL2 φ) = ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ)) := by
  rintro ⟨T, hT⟩
  obtain ⟨f, _hf_ne, hlt⟩ := forall_exists_norm_gt_mul_norm_mulKernelL2 φ ‖T‖
  have hTf : T (mulKernelL2 φ f) = f := by simpa using DFunLike.congr_fun hT f
  have hle : ‖f‖ ≤ ‖T‖ * ‖mulKernelL2 φ f‖ := by
    calc
      ‖f‖ = ‖T (mulKernelL2 φ f)‖ := by rw [hTf]
      _ ≤ ‖T‖ * ‖mulKernelL2 φ f‖ := T.le_opNorm (mulKernelL2 φ f)
  exact hlt.not_ge hle

/-! ### 2. Tikhonov-regularised reconstruction $R_\lambda$ and variational optimality -/

/-- The Tikhonov multiplier weight $w_\lambda(x) = \varphi(x) / (\varphi(x)^2 + \lambda)$. -/
def tikhonovWeight (φ : 𝓢(ℝ, ℝ)) (lam : ℝ) (x : ℝ) : ℝ := φ x / (φ x ^ 2 + lam)

theorem tikhonovWeight_def (φ : 𝓢(ℝ, ℝ)) (lam : ℝ) :
    tikhonovWeight φ lam = fun x ↦ φ x / (φ x ^ 2 + lam) := rfl

@[simp, grind =]
theorem tikhonovWeight_apply (φ : 𝓢(ℝ, ℝ)) (lam : ℝ) (x : ℝ) :
    tikhonovWeight φ lam x = φ x / (φ x ^ 2 + lam) := rfl

/-- Pointwise Tikhonov-regularised reconstruction
$(R_\lambda g)(x) = \frac{\varphi(x)}{\varphi(x)^2 + \lambda} g(x)$ (Equation (3)). -/
def tikhonovReconstructFun (φ : 𝓢(ℝ, ℝ)) (lam : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (φ x / (φ x ^ 2 + lam)) * g x

theorem tikhonovReconstructFun_def (φ : 𝓢(ℝ, ℝ)) (lam : ℝ) (g : ℝ → ℝ) :
    tikhonovReconstructFun φ lam g = fun x ↦ (φ x / (φ x ^ 2 + lam)) * g x := rfl

@[simp, grind =]
theorem tikhonovReconstructFun_apply (φ : 𝓢(ℝ, ℝ)) (lam : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    tikhonovReconstructFun φ lam g x = (φ x / (φ x ^ 2 + lam)) * g x := rfl

theorem tikhonovReconstructFun_eq_tikhonovWeight_mul (φ : 𝓢(ℝ, ℝ)) (lam : ℝ) (g : ℝ → ℝ)
    (x : ℝ) : tikhonovReconstructFun φ lam g x = tikhonovWeight φ lam x * g x := rfl

/-- For $\lambda > 0$, the denominator $\varphi(x)^2 + \lambda$ is strictly positive for all
$x \in \mathbb{R}$. -/
theorem sq_add_pos_of_pos (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    0 < φ x ^ 2 + lam := add_pos_of_nonneg_of_pos (sq_nonneg (φ x)) hlam

/-- Elementary quadratic inequality $2 \sqrt{\lambda} |y| \le y^2 + \lambda$ for $\lambda \ge 0$. -/
private theorem two_mul_sqrt_mul_abs_le_sq_add (y : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    2 * Real.sqrt lam * |y| ≤ y ^ 2 + lam := by
  linarith [sq_nonneg (|y| - Real.sqrt lam), sq_abs y, Real.sq_sqrt hlam]

/-- Sharp uniform bound $|w_\lambda(x)| \le 1 / (2 \sqrt{\lambda})$ for the Tikhonov weight when
$\lambda > 0$. -/
theorem abs_tikhonovWeight_le (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    |tikhonovWeight φ lam x| ≤ 1 / (2 * Real.sqrt lam) := by
  have hdenom : 0 < φ x ^ 2 + lam := sq_add_pos_of_pos φ hlam x
  rw [tikhonovWeight_apply, abs_div, abs_of_pos hdenom,
    div_le_div_iff₀ hdenom (by positivity : 0 < 2 * Real.sqrt lam)]
  linarith [two_mul_sqrt_mul_abs_le_sq_add (φ x) hlam.le]

/-- Pointwise bound $|(R_\lambda g)(x)| \le \frac{1}{2 \sqrt{\lambda}} |g(x)|$ for $\lambda > 0$. -/
theorem abs_tikhonovReconstructFun_le (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam) (g : ℝ → ℝ)
    (x : ℝ) : |tikhonovReconstructFun φ lam g x| ≤ (1 / (2 * Real.sqrt lam)) * |g x| := by
  rw [tikhonovReconstructFun_eq_tikhonovWeight_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_tikhonovWeight_le φ hlam x) (abs_nonneg _)

/-- For $\lambda > 0$, $0 \le w_\lambda(x) \varphi(x) \le 1$. -/
theorem tikhonovWeight_mul_self_nonneg (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    0 ≤ tikhonovWeight φ lam x * φ x := by
  rw [tikhonovWeight_apply, div_mul_eq_mul_div, ← sq]
  exact div_nonneg (sq_nonneg _) (sq_add_pos_of_pos φ hlam x).le

/-- For $\lambda > 0$, $w_\lambda(x) \varphi(x) = \varphi(x)^2 / (\varphi(x)^2 + \lambda) \le 1$. -/
theorem tikhonovWeight_mul_self_le_one (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    tikhonovWeight φ lam x * φ x ≤ 1 := by
  rw [tikhonovWeight_apply, div_mul_eq_mul_div, ← sq, div_le_one (sq_add_pos_of_pos φ hlam x)]
  linarith

/-- For $\lambda > 0$, $|w_\lambda(x) \varphi(x)| \le 1$. -/
theorem abs_tikhonovWeight_mul_self_le_one (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    |tikhonovWeight φ lam x * φ x| ≤ 1 := by
  rw [abs_of_nonneg (tikhonovWeight_mul_self_nonneg φ hlam x)]
  exact tikhonovWeight_mul_self_le_one φ hlam x

/-- Continuity of the Tikhonov weight $w_\lambda$ for $\lambda > 0$. -/
theorem continuous_tikhonovWeight (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (tikhonovWeight φ lam) :=
  φ.continuous.div ((φ.continuous.pow 2).add continuous_const) fun x ↦
    (sq_add_pos_of_pos φ hlam x).ne'

/-- Pointwise Tikhonov reconstruction preserves $L^p(\mathbb{R})$ membership for $\lambda > 0$. -/
theorem memLp_tikhonovReconstructFun (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞}
    {g : ℝ → ℝ} (hg : MemLp g p (volume : Measure ℝ)) :
    MemLp (tikhonovReconstructFun φ lam g) p (volume : Measure ℝ) :=
  hg.of_le_mul ((continuous_tikhonovWeight φ hlam).aestronglyMeasurable.mul
    hg.aestronglyMeasurable) <| Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_tikhonovReconstructFun_le φ hlam g x

/-- The Tikhonov-regularised reconstruction operator
$R_\lambda : L^2(\mathbb{R}) \to L^2(\mathbb{R})$ (Equation (3)), defined as multiplication by
$\varphi(x) / (\varphi(x)^2 + \lambda)$ for $\lambda > 0$ and $0$ for $\lambda \le 0$. -/
def tikhonovReconstructL2 (φ : 𝓢(ℝ, ℝ)) (lam : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  if hlam : 0 < lam then
    mulWeightCLM (tikhonovWeight φ lam) (continuous_tikhonovWeight φ hlam).aestronglyMeasurable
      (1 / (2 * Real.sqrt lam)) (abs_tikhonovWeight_le φ hlam)
  else 0

/-- Almost-everywhere pointwise formula for $R_\lambda g$ on $L^2(\mathbb{R})$ when
$\lambda > 0$. -/
theorem coeFn_tikhonovReconstructL2 (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    (tikhonovReconstructL2 φ lam g : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (φ x / (φ x ^ 2 + lam)) * g x := by
  dsimp only [tikhonovReconstructL2]; rw [dite_eq_left hlam]
  exact coeFn_mulWeightCLM (tikhonovWeight φ lam)
    (continuous_tikhonovWeight φ hlam).aestronglyMeasurable (1 / (2 * Real.sqrt lam))
    (abs_tikhonovWeight_le φ hlam) g

/-- For $\lambda > 0$, `tikhonovReconstructL2` agrees almost everywhere with
`tikhonovReconstructFun`. -/
theorem coeFn_tikhonovReconstructL2_eq_tikhonovReconstructFun (φ : 𝓢(ℝ, ℝ)) {lam : ℝ}
    (hlam : 0 < lam) (g : Lp ℝ 2 (volume : Measure ℝ)) :
    (tikhonovReconstructL2 φ lam g : ℝ → ℝ) =ᵐ[volume] tikhonovReconstructFun φ lam g :=
  coeFn_tikhonovReconstructL2 φ hlam g

/-- $L^2(\mathbb{R})$ stability bound
$\|R_\lambda g\|_{L^2} \le \frac{1}{2\sqrt{\lambda}} \|g\|_{L^2}$ for $\lambda > 0$. -/
theorem norm_tikhonovReconstructL2_apply_le (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖tikhonovReconstructL2 φ lam g‖ ≤ (1 / (2 * Real.sqrt lam)) * ‖g‖ := by
  dsimp only [tikhonovReconstructL2]; rw [dite_eq_left hlam]
  exact norm_mulWeightCLM_apply_le (tikhonovWeight φ lam)
    (continuous_tikhonovWeight φ hlam).aestronglyMeasurable (1 / (2 * Real.sqrt lam))
    (abs_tikhonovWeight_le φ hlam) g

/-- Operator norm bound $\|R_\lambda\|_{L^2 \to L^2} \le \frac{1}{2\sqrt{\lambda}}$ for
$\lambda > 0$. -/
theorem opNorm_tikhonovReconstructL2_le (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam) :
    ‖tikhonovReconstructL2 φ lam‖ ≤ 1 / (2 * Real.sqrt lam) := by
  dsimp only [tikhonovReconstructL2]; rw [dite_eq_left hlam]
  exact opNorm_mulWeightCLM_le (tikhonovWeight φ lam)
    (continuous_tikhonovWeight φ hlam).aestronglyMeasurable (1 / (2 * Real.sqrt lam))
    (by positivity) (abs_tikhonovWeight_le φ hlam)

/-- Symmetry of $R_\lambda$ with respect to the $L^2(\mathbb{R})$ inner product. -/
theorem inner_tikhonovReconstructL2_left (φ : 𝓢(ℝ, ℝ)) (lam : ℝ)
    (f h : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪tikhonovReconstructL2 φ lam f, h⟫_ℝ = ⟪f, tikhonovReconstructL2 φ lam h⟫_ℝ := by
  dsimp only [tikhonovReconstructL2]
  split_ifs with hlam
  · exact inner_mulWeightCLM_left (tikhonovWeight φ lam)
      (continuous_tikhonovWeight φ hlam).aestronglyMeasurable (1 / (2 * Real.sqrt lam))
      (abs_tikhonovWeight_le φ hlam) f h
  · simp

/-- The Tikhonov reconstruction operator $R_\lambda$ is self-adjoint on $L^2(\mathbb{R})$. -/
theorem isSelfAdjoint_tikhonovReconstructL2 (φ : 𝓢(ℝ, ℝ)) (lam : ℝ) :
    IsSelfAdjoint (tikhonovReconstructL2 φ lam) :=
  LinearMap.IsSymmetric.isSelfAdjoint (inner_tikhonovReconstructL2_left φ lam)

/-- The operators $M_\varphi$ and $R_\lambda$ commute on $L^2(\mathbb{R})$ for $\lambda > 0$. -/
theorem mulKernelL2_tikhonovReconstructL2_comm (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (g : Lp ℝ 2 (volume : Measure ℝ)) :
    mulKernelL2 φ (tikhonovReconstructL2 φ lam g) =
      tikhonovReconstructL2 φ lam (mulKernelL2 φ g) := by
  ext1
  filter_upwards [coeFn_mulKernelL2 φ (tikhonovReconstructL2 φ lam g),
    coeFn_tikhonovReconstructL2 φ hlam g, coeFn_tikhonovReconstructL2 φ hlam (mulKernelL2 φ g),
    coeFn_mulKernelL2 φ g] with x hMR hR hRM hM
  rw [hMR, hR, hRM, hM]; ring

/-- The normal equation $(M_\varphi^2 + \lambda I) R_\lambda g = M_\varphi g$ in $L^2(\mathbb{R})$
for $\lambda > 0$ (Remark 3.4 layer (ii)). -/
theorem mulKernelL2_comp_mulKernelL2_add_smul_tikhonovReconstructL2 (φ : 𝓢(ℝ, ℝ)) {lam : ℝ}
    (hlam : 0 < lam) (g : Lp ℝ 2 (volume : Measure ℝ)) :
    mulKernelL2 φ (mulKernelL2 φ (tikhonovReconstructL2 φ lam g)) +
      lam • tikhonovReconstructL2 φ lam g = mulKernelL2 φ g := by
  ext1
  filter_upwards [Lp.coeFn_add (mulKernelL2 φ (mulKernelL2 φ (tikhonovReconstructL2 φ lam g)))
      (lam • tikhonovReconstructL2 φ lam g),
    coeFn_mulKernelL2 φ (mulKernelL2 φ (tikhonovReconstructL2 φ lam g)),
    coeFn_mulKernelL2 φ (tikhonovReconstructL2 φ lam g),
    Lp.coeFn_smul lam (tikhonovReconstructL2 φ lam g),
    coeFn_tikhonovReconstructL2 φ hlam g,
    coeFn_mulKernelL2 φ g] with x hadd hM2 hM1 hsmul hR hMg
  rw [hadd, Pi.add_apply, hM2, hM1, hsmul, Pi.smul_apply, smul_eq_mul, hR, hMg]
  have hdenom : φ x ^ 2 + lam ≠ 0 := (sq_add_pos_of_pos φ hlam x).ne'
  field_simp [hdenom]

/-- The Tikhonov variational objective functional
$\mathcal{J}_{\varphi, \lambda}(g; h) = \|M_\varphi h - g\|_{L^2}^2 + \lambda \|h\|_{L^2}^2$
on $L^2(\mathbb{R})$ (Equation (3), lines 559–560). -/
def tikhonovObjectiveL2 (φ : 𝓢(ℝ, ℝ)) (lam : ℝ) (g h : Lp ℝ 2 (volume : Measure ℝ)) : ℝ :=
  ‖mulKernelL2 φ h - g‖ ^ 2 + lam * ‖h‖ ^ 2

theorem tikhonovObjectiveL2_def (φ : 𝓢(ℝ, ℝ)) (lam : ℝ) (g h : Lp ℝ 2 (volume : Measure ℝ)) :
    tikhonovObjectiveL2 φ lam g h = ‖mulKernelL2 φ h - g‖ ^ 2 + lam * ‖h‖ ^ 2 := rfl

@[simp, grind =]
theorem tikhonovObjectiveL2_apply (φ : 𝓢(ℝ, ℝ)) (lam : ℝ) (g h : Lp ℝ 2 (volume : Measure ℝ)) :
    tikhonovObjectiveL2 φ lam g h = ‖mulKernelL2 φ h - g‖ ^ 2 + lam * ‖h‖ ^ 2 := rfl

/-- Pointwise completion of the square for the Tikhonov objective integrand. -/
theorem tikhonov_pointwise_sq_decomp (φx lam gx hx : ℝ) (hdenom : φx ^ 2 + lam ≠ 0) :
    (φx * hx - gx) ^ 2 + lam * hx ^ 2 =
      ((φx * ((φx / (φx ^ 2 + lam)) * gx) - gx) ^ 2 +
        lam * ((φx / (φx ^ 2 + lam)) * gx) ^ 2) +
      (φx ^ 2 + lam) * (hx - (φx / (φx ^ 2 + lam)) * gx) ^ 2 := by
  field_simp [hdenom]; ring

/-- Exact Hilbert-space quadratic decomposition of the Tikhonov objective functional around
$R_\lambda g$ for $\lambda > 0$:
$\mathcal{J}_{\varphi, \lambda}(g; h) = \mathcal{J}_{\varphi, \lambda}(g; R_\lambda g) +
\|M_\varphi(h - R_\lambda g)\|_{L^2}^2 + \lambda \|h - R_\lambda g\|_{L^2}^2$. -/
theorem tikhonovObjectiveL2_eq_min_add_norm_sq (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (g h : Lp ℝ 2 (volume : Measure ℝ)) :
    tikhonovObjectiveL2 φ lam g h =
      tikhonovObjectiveL2 φ lam g (tikhonovReconstructL2 φ lam g) +
        ‖mulKernelL2 φ (h - tikhonovReconstructL2 φ lam g)‖ ^ 2 +
        lam * ‖h - tikhonovReconstructL2 φ lam g‖ ^ 2 := by
  let hstar := tikhonovReconstructL2 φ lam g
  let d := h - hstar
  have hh : h = hstar + d := (add_sub_cancel hstar h).symm
  have hMh : mulKernelL2 φ h - g = (mulKernelL2 φ hstar - g) + mulKernelL2 φ d := by
    rw [hh, map_add]; abel
  have hnorm1 : ‖mulKernelL2 φ h - g‖ ^ 2 =
      ‖mulKernelL2 φ hstar - g‖ ^ 2 + 2 * ⟪mulKernelL2 φ hstar - g, mulKernelL2 φ d⟫_ℝ +
        ‖mulKernelL2 φ d‖ ^ 2 := by rw [hMh, norm_add_sq_real]
  have hnorm2 : ‖h‖ ^ 2 = ‖hstar‖ ^ 2 + 2 * ⟪hstar, d⟫_ℝ + ‖d‖ ^ 2 := by
    conv_lhs => rw [hh]
    exact norm_add_sq_real hstar d
  have hcross : ⟪mulKernelL2 φ hstar - g, mulKernelL2 φ d⟫_ℝ + lam * ⟪hstar, d⟫_ℝ = 0 := by
    rw [← inner_mulKernelL2_left φ (mulKernelL2 φ hstar - g) d, map_sub,
      ← real_inner_smul_left hstar d lam, ← inner_add_left]
    have hnormal : mulKernelL2 φ (mulKernelL2 φ hstar) - mulKernelL2 φ g + lam • hstar = 0 := by
      have hEq := mulKernelL2_comp_mulKernelL2_add_smul_tikhonovReconstructL2 φ hlam g
      change mulKernelL2 φ (mulKernelL2 φ hstar) + lam • hstar = mulKernelL2 φ g at hEq
      rw [sub_add_eq_add_sub, hEq, sub_self]
    rw [hnormal, inner_zero_left]
  rw [tikhonovObjectiveL2_apply, tikhonovObjectiveL2_apply]
  change ‖mulKernelL2 φ h - g‖ ^ 2 + lam * ‖h‖ ^ 2 =
    (‖mulKernelL2 φ hstar - g‖ ^ 2 + lam * ‖hstar‖ ^ 2) +
      ‖mulKernelL2 φ d‖ ^ 2 + lam * ‖d‖ ^ 2
  rw [hnorm1, hnorm2]; linarith [hcross]

/-- Exact integral completion-of-the-square identity for the Tikhonov objective functional on
$L^2(\mathbb{R})$ when $\lambda > 0$:
$\mathcal{J}_{\varphi, \lambda}(g; h) = \mathcal{J}_{\varphi, \lambda}(g; R_\lambda g) +
\int_{\mathbb{R}} (\varphi(x)^2 + \lambda) (h(x) - (R_\lambda g)(x))^2 \, dx$. -/
theorem tikhonovObjectiveL2_eq_min_add_sq (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (g h : Lp ℝ 2 (volume : Measure ℝ)) :
    tikhonovObjectiveL2 φ lam g h =
      tikhonovObjectiveL2 φ lam g (tikhonovReconstructL2 φ lam g) +
        ∫ x : ℝ, (φ x ^ 2 + lam) * (h x - tikhonovReconstructL2 φ lam g x) ^ 2 := by
  let d := h - tikhonovReconstructL2 φ lam g
  have hMd_sq : ‖mulKernelL2 φ d‖ ^ 2 = ∫ x : ℝ, (mulKernelL2 φ d x) ^ 2 :=
    norm_sq_Lp_two_eq_integral_sq (mulKernelL2 φ d)
  have hd_sq : ‖d‖ ^ 2 = ∫ x : ℝ, (d x) ^ 2 := norm_sq_Lp_two_eq_integral_sq d
  have hint_Md : Integrable (fun x : ℝ ↦ (mulKernelL2 φ d x) ^ 2) (volume : Measure ℝ) :=
    (Lp.memLp (mulKernelL2 φ d)).integrable_sq
  have hint_d : Integrable (fun x : ℝ ↦ lam * (d x) ^ 2) (volume : Measure ℝ) :=
    ((Lp.memLp d).integrable_sq).const_mul lam
  have hint_sum : ‖mulKernelL2 φ d‖ ^ 2 + lam * ‖d‖ ^ 2 =
      ∫ x : ℝ, (φ x ^ 2 + lam) * (h x - tikhonovReconstructL2 φ lam g x) ^ 2 := by
    rw [hMd_sq, hd_sq, ← integral_const_mul, ← integral_add hint_Md hint_d]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulKernelL2 φ d,
      Lp.coeFn_sub h (tikhonovReconstructL2 φ lam g)] with x hMdx hdx
    rw [hMdx, hdx, Pi.sub_apply]; ring
  rw [tikhonovObjectiveL2_eq_min_add_norm_sq φ hlam g h, add_assoc]
  congr 1

/-- Strong convexity lower bound for the Tikhonov objective functional when $\lambda > 0$:
$\mathcal{J}_{\varphi, \lambda}(g; R_\lambda g) + \lambda \|h - R_\lambda g\|_{L^2}^2 \le
\mathcal{J}_{\varphi, \lambda}(g; h)$. -/
theorem tikhonovObjectiveL2_ge (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (g h : Lp ℝ 2 (volume : Measure ℝ)) :
    tikhonovObjectiveL2 φ lam g (tikhonovReconstructL2 φ lam g) +
      lam * ‖h - tikhonovReconstructL2 φ lam g‖ ^ 2 ≤ tikhonovObjectiveL2 φ lam g h := by
  rw [tikhonovObjectiveL2_eq_min_add_norm_sq φ hlam g h]
  linarith [sq_nonneg ‖mulKernelL2 φ (h - tikhonovReconstructL2 φ lam g)‖]

/-- Global optimality of $R_\lambda g$ for $\lambda > 0$:
$\mathcal{J}_{\varphi, \lambda}(g; R_\lambda g) \le \mathcal{J}_{\varphi, \lambda}(g; h)$ for all
$h \in L^2(\mathbb{R})$. -/
theorem tikhonovObjectiveL2_min_le (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (g h : Lp ℝ 2 (volume : Measure ℝ)) :
    tikhonovObjectiveL2 φ lam g (tikhonovReconstructL2 φ lam g) ≤
      tikhonovObjectiveL2 φ lam g h := by
  have hge := tikhonovObjectiveL2_ge φ hlam g h
  have hnonneg : 0 ≤ lam * ‖h - tikhonovReconstructL2 φ lam g‖ ^ 2 := by positivity
  linarith

/-- Strict global optimality of $R_\lambda g$ for $\lambda > 0$: for every
$h \ne R_\lambda g$ in $L^2(\mathbb{R})$,
$\mathcal{J}_{\varphi, \lambda}(g; R_\lambda g) < \mathcal{J}_{\varphi, \lambda}(g; h)$. -/
theorem tikhonovObjectiveL2_min_lt_of_ne (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (g : Lp ℝ 2 (volume : Measure ℝ)) {h : Lp ℝ 2 (volume : Measure ℝ)}
    (hne : h ≠ tikhonovReconstructL2 φ lam g) :
    tikhonovObjectiveL2 φ lam g (tikhonovReconstructL2 φ lam g) <
      tikhonovObjectiveL2 φ lam g h := by
  have hge := tikhonovObjectiveL2_ge φ hlam g h
  have hpos : 0 < ‖h - tikhonovReconstructL2 φ lam g‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hterm : 0 < lam * ‖h - tikhonovReconstructL2 φ lam g‖ ^ 2 := by positivity
  linarith

/-- Unique global minimiser characterisation (Equation (3), lines 559–560): for $\lambda > 0$,
$h_0 \in L^2(\mathbb{R})$ minimises $\mathcal{J}_{\varphi, \lambda}(g; \cdot)$ over
$L^2(\mathbb{R})$ if and only if $h_0 = R_\lambda g$. -/
theorem forall_tikhonovObjectiveL2_le_iff_eq (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (g h₀ : Lp ℝ 2 (volume : Measure ℝ)) :
    (∀ h : Lp ℝ 2 (volume : Measure ℝ),
      tikhonovObjectiveL2 φ lam g h₀ ≤ tikhonovObjectiveL2 φ lam g h) ↔
      h₀ = tikhonovReconstructL2 φ lam g := by
  refine ⟨fun hmin ↦ ?_, fun hEq h ↦ hEq ▸ tikhonovObjectiveL2_min_le φ hlam g h⟩
  by_contra hne
  exact (tikhonovObjectiveL2_min_lt_of_ne φ hlam g hne).not_ge
    (hmin (tikhonovReconstructL2 φ lam g))

/-! ### 3. Theorem 3.5: $L^2$-consistency, source-condition rate, and Remark 3.6 stability -/

/-- Exact pointwise regularisation bias formula when $g = M_\varphi f$:
$(R_\lambda (M_\varphi f))(x) - f(x) = -\frac{\lambda}{\varphi(x)^2 + \lambda} f(x)$. -/
theorem tikhonovReconstructFun_mulKernelFun_sub_self (φ : 𝓢(ℝ, ℝ)) {lam : ℝ}
    (f : ℝ → ℝ) (x : ℝ) (hdenom : φ x ^ 2 + lam ≠ 0) :
    tikhonovReconstructFun φ lam (mulKernelFun φ f) x - f x =
      -(lam / (φ x ^ 2 + lam)) * f x := by
  rw [tikhonovReconstructFun_apply, mulKernelFun_apply]; field_simp [hdenom]; ring

/-- Almost-everywhere pointwise representation of the regularisation bias
$R_\lambda (M_\varphi f) - f$ in $L^2(\mathbb{R})$ for $\lambda > 0$. -/
theorem coeFn_tikhonovReconstructL2_mulKernelL2_sub_self (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ((tikhonovReconstructL2 φ lam (mulKernelL2 φ f) - f : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ)
      =ᵐ[volume] fun x ↦ -(lam / (φ x ^ 2 + lam)) * f x := by
  filter_upwards [Lp.coeFn_sub (tikhonovReconstructL2 φ lam (mulKernelL2 φ f)) f,
    coeFn_tikhonovReconstructL2 φ hlam (mulKernelL2 φ f),
    coeFn_mulKernelL2 φ f] with x hsub hR hM
  rw [hsub, Pi.sub_apply, hR, hM]
  exact tikhonovReconstructFun_mulKernelFun_sub_self φ f x (sq_add_pos_of_pos φ hlam x).ne'

/-- Exact integral representation of the squared $L^2(\mathbb{R})$ regularisation error for
$\lambda > 0$:
$\|R_\lambda (M_\varphi f) - f\|_{L^2}^2 =
\int_{\mathbb{R}} \left(\frac{\lambda}{\varphi(x)^2 + \lambda}\right)^2 f(x)^2 \, dx$. -/
theorem norm_sq_tikhonovReconstructL2_mulKernelL2_sub_self (φ : 𝓢(ℝ, ℝ)) {lam : ℝ}
    (hlam : 0 < lam) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖tikhonovReconstructL2 φ lam (mulKernelL2 φ f) - f‖ ^ 2 =
      ∫ x : ℝ, (lam / (φ x ^ 2 + lam)) ^ 2 * (f x) ^ 2 := by
  rw [norm_sq_Lp_two_eq_integral_sq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tikhonovReconstructL2_mulKernelL2_sub_self φ hlam f] with x hx
  rw [hx]; ring

/-- Non-parametric bias-variance / noise-perturbation decomposition (Remark 3.6
`\label{rem:nonpar}`): for any target density $f \in L^2(\mathbb{R})$ (with no parametric
restriction) and any empirical or perturbed data $g \in L^2(\mathbb{R})$,
$\|R_\lambda g - f\|_{L^2} \le
\frac{1}{2\sqrt{\lambda}} \|g - M_\varphi f\|_{L^2} + \|R_\lambda (M_\varphi f) - f\|_{L^2}$. -/
theorem norm_tikhonovReconstructL2_sub_le (φ : 𝓢(ℝ, ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖tikhonovReconstructL2 φ lam g - f‖ ≤
      (1 / (2 * Real.sqrt lam)) * ‖g - mulKernelL2 φ f‖ +
        ‖tikhonovReconstructL2 φ lam (mulKernelL2 φ f) - f‖ := by
  have hsplit : tikhonovReconstructL2 φ lam g - f =
      tikhonovReconstructL2 φ lam (g - mulKernelL2 φ f) +
        (tikhonovReconstructL2 φ lam (mulKernelL2 φ f) - f) := by rw [map_sub]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  gcongr
  exact norm_tikhonovReconstructL2_apply_le φ hlam (g - mulKernelL2 φ f)

/-- **Theorem 3.5, Part 1**: $L^2(\mathbb{R})$-consistency of Tikhonov
reconstruction. If $\varphi > 0$ and $f \in L^2(\mathbb{R})$, then
$\|R_\lambda (M_\varphi f) - f\|_{L^2} \to 0$ as $\lambda \to 0^+$. -/
theorem tendsto_tikhonovReconstructL2_sub_self {φ : 𝓢(ℝ, ℝ)} (hφ : ∀ x : ℝ, 0 < φ x)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto (fun lam : ℝ ↦ ‖tikhonovReconstructL2 φ lam (mulKernelL2 φ f) - f‖)
      (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun lam x ↦ (lam / (φ x ^ 2 + lam)) ^ 2 * (f x) ^ 2
  have hF_meas : ∀ᶠ lam : ℝ in 𝓝[>] 0, AEStronglyMeasurable (F lam) (volume : Measure ℝ) := by
    refine Eventually.of_forall fun lam ↦ ?_
    have hw : Measurable fun x : ℝ ↦ (lam / (φ x ^ 2 + lam)) ^ 2 :=
      (measurable_const.div ((φ.continuous.measurable.pow_const 2).add
        measurable_const)).pow_const 2
    exact hw.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).pow 2)
  have h_bound : ∀ᶠ lam : ℝ in 𝓝[>] 0, ∀ᵐ x : ℝ ∂(volume : Measure ℝ), ‖F lam x‖ ≤ (f x) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only [F]
    have hdenom : 0 < φ x ^ 2 + lam := sq_add_pos_of_pos φ hlam x
    have hratio_nonneg : 0 ≤ lam / (φ x ^ 2 + lam) := div_nonneg hlam.le hdenom.le
    have hratio_le : lam / (φ x ^ 2 + lam) ≤ 1 := by
      rw [div_le_one hdenom]; linarith [sq_nonneg (φ x)]
    have hsq_le : (lam / (φ x ^ 2 + lam)) ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (f x))
  have hbound_int : Integrable (fun x : ℝ ↦ (f x) ^ 2) (volume : Measure ℝ) :=
    (Lp.memLp f).integrable_sq
  have h_lim : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), Tendsto (fun lam : ℝ ↦ F lam x) (𝓝[>] 0) (𝓝 0) := by
    refine Eventually.of_forall fun x ↦ ?_
    have hφ2 : φ x ^ 2 + 0 ≠ 0 := by rw [add_zero]; exact pow_ne_zero 2 (hφ x).ne'
    have hcont : ContinuousAt (fun lam : ℝ ↦ F lam x) 0 := by
      dsimp only [F]
      exact (((continuousAt_id.div (continuousAt_const.add continuousAt_id) hφ2).pow 2).mul
        continuousAt_const)
    have hcont0 : Tendsto (fun lam : ℝ ↦ F lam x) (𝓝 0) (𝓝 0) := by
      simpa [F] using hcont.tendsto
    exact hcont0.mono_left nhdsWithin_le_nhds
  have hint_tendsto : Tendsto (fun lam : ℝ ↦ ∫ x : ℝ, F lam x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ (f x) ^ 2)
        hF_meas h_bound hbound_int h_lim
  have hsqrt_tendsto : Tendsto (fun lam : ℝ ↦ Real.sqrt (∫ x : ℝ, F lam x)) (𝓝[>] 0) (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hint_tendsto
    simpa only [Function.comp_def, Real.sqrt_zero] using hcomp
  refine hsqrt_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [← norm_sq_tikhonovReconstructL2_mulKernelL2_sub_self φ hlam f,
    Real.sqrt_sq (norm_nonneg _)]

/-- **Theorem 3.5, Part 1 (vector convergence form)**:
$R_\lambda (M_\varphi f) \to f$ in $L^2(\mathbb{R})$ as $\lambda \to 0^+$ when $\varphi > 0$. -/
theorem tendsto_tikhonovReconstructL2_mulKernelL2 {φ : 𝓢(ℝ, ℝ)} (hφ : ∀ x : ℝ, 0 < φ x)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto (fun lam : ℝ ↦ tikhonovReconstructL2 φ lam (mulKernelL2 φ f))
      (𝓝[>] 0) (𝓝 f) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_tikhonovReconstructL2_sub_self hφ f)

/-- The sharp source-condition constant
$c_\nu = (\nu / 2)^{\nu / 2} (1 - \nu / 2)^{1 - \nu / 2}$ in Theorem 3.5
for $\nu \in (0, 2)$. -/
def tikhonovSourceConst (ν : ℝ) : ℝ := (ν / 2) ^ (ν / 2) * (1 - ν / 2) ^ (1 - ν / 2)

theorem tikhonovSourceConst_def (ν : ℝ) :
    tikhonovSourceConst ν = (ν / 2) ^ (ν / 2) * (1 - ν / 2) ^ (1 - ν / 2) := rfl

/-- For $\nu \in (0, 2)$, the source-condition constant $c_\nu$ is strictly positive. -/
theorem tikhonovSourceConst_pos {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 2) :
    0 < tikhonovSourceConst ν := by
  rcases hν with ⟨hν0, hν2⟩
  rw [tikhonovSourceConst_def]
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by linarith) _)

/-- For $\nu \in (0, 2)$, the source-condition constant satisfies $c_\nu \le 1$. -/
theorem tikhonovSourceConst_le_one {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 2) :
    tikhonovSourceConst ν ≤ 1 := by
  rcases hν with ⟨hν0, hν2⟩
  have hp : 0 ≤ ν / 2 := by linarith
  have hq : 0 ≤ 1 - ν / 2 := by linarith
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hp hq hp hq (by ring)
  rw [tikhonovSourceConst_def]
  exact hamgm.trans (by nlinarith)

/-- Key scalar envelope inequality for the source condition $\nu \in (0, 2)$:
for all $s \ge 0$, $s^\nu / (s^2 + 1) \le c_\nu$, proved via the weighted AM-GM inequality. -/
theorem rpow_div_sq_add_one_le_tikhonovSourceConst {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 2)
    {s : ℝ} (hs : 0 ≤ s) : s ^ ν / (s ^ 2 + 1) ≤ tikhonovSourceConst ν := by
  rcases hν with ⟨hν0, hν2⟩
  let p : ℝ := ν / 2
  let q : ℝ := 1 - ν / 2
  have hp : 0 < p := by dsimp [p]; linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hpq : p + q = 1 := by dsimp [p, q]; ring
  have hc_pos : 0 < tikhonovSourceConst ν := tikhonovSourceConst_pos ⟨hν0, hν2⟩
  have hs2_pos : 0 < s ^ 2 + 1 := by positivity
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hp.le hq.le
    (div_nonneg (sq_nonneg s) hp.le) (div_nonneg zero_le_one hq.le) hpq
  have hrhs : p * (s ^ 2 / p) + q * (1 / q) = s ^ 2 + 1 := by
    rw [mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hq.ne']
  have hlhs : (s ^ 2 / p) ^ p * (1 / q) ^ q = s ^ ν / tikhonovSourceConst ν := by
    rw [Real.div_rpow (sq_nonneg s) hp.le p, Real.div_rpow zero_le_one hq.le q,
      Real.one_rpow, ← Real.rpow_two s, ← Real.rpow_mul hs 2 p]
    have h2p : 2 * p = ν := by dsimp [p]; ring
    rw [h2p, div_mul_div_comm, mul_one]; rfl
  rw [hlhs, hrhs] at hamgm
  rw [div_le_iff₀ hs2_pos]
  exact (div_le_iff₀' hc_pos).mp hamgm

/-- Uniform bound $s^\nu / (s^2 + 1) \le 1$ for $\nu \in (0, 2)$ and $s \ge 0$. -/
theorem rpow_div_sq_add_one_le_one {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 2) {s : ℝ} (hs : 0 ≤ s) :
    s ^ ν / (s ^ 2 + 1) ≤ 1 :=
  (rpow_div_sq_add_one_le_tikhonovSourceConst hν hs).trans (tikhonovSourceConst_le_one hν)

/-- Rescaled source-condition multiplier bound via the substitution
$s = \varphi(x) / \sqrt{\lambda}$ (Theorem 3.5 proof, line 587): for $\nu \in (0, 2)$,
$\varphi(x) \ge 0$, and $\lambda > 0$,
$\frac{\lambda \varphi(x)^\nu}{\varphi(x)^2 + \lambda} \le c_\nu \lambda^{\nu / 2}$. -/
theorem lam_mul_rpow_div_sq_add_le {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 2)
    {φx lam : ℝ} (hφx : 0 ≤ φx) (hlam : 0 < lam) :
    lam * φx ^ ν / (φx ^ 2 + lam) ≤ tikhonovSourceConst ν * lam ^ (ν / 2) := by
  let s : ℝ := φx / Real.sqrt lam
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hs : 0 ≤ s := div_nonneg hφx hsqrt_pos.le
  have hbound := rpow_div_sq_add_one_le_tikhonovSourceConst hν hs
  have hs_rpow : s ^ ν = φx ^ ν / lam ^ (ν / 2) := by
    dsimp [s]
    rw [Real.div_rpow hφx hsqrt_pos.le ν, Real.sqrt_eq_rpow lam,
      ← Real.rpow_mul hlam.le (1 / 2) ν, show (1 / 2 : ℝ) * ν = ν / 2 by ring]
  have hs_sq : s ^ 2 + 1 = (φx ^ 2 + lam) / lam := by
    dsimp [s]; rw [div_pow, Real.sq_sqrt hlam.le, div_add_one hlam.ne']
  rw [hs_rpow, hs_sq] at hbound
  have hlam_rpow : 0 < lam ^ (ν / 2) := Real.rpow_pos_of_pos hlam _
  have hdenom_pos : 0 < φx ^ 2 + lam := add_pos_of_nonneg_of_pos (sq_nonneg φx) hlam
  have hrewrite : φx ^ ν / lam ^ (ν / 2) / ((φx ^ 2 + lam) / lam) =
      (lam * φx ^ ν / (φx ^ 2 + lam)) / lam ^ (ν / 2) := by
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hdenom_ne : φx ^ 2 + lam ≠ 0 := hdenom_pos.ne'
    have hrpow_ne : lam ^ (ν / 2) ≠ 0 := hlam_rpow.ne'
    field_simp [hlam_ne, hdenom_ne, hrpow_ne]
  rwa [hrewrite, div_le_iff₀ hlam_rpow] at hbound

/-- Pointwise source-condition density $f(x) = \varphi(x)^\nu h(x)$ (Theorem 3.5, line 578). -/
def sourceConditionFun (φ : 𝓢(ℝ, ℝ)) (ν : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := (φ x) ^ ν * h x

theorem sourceConditionFun_def (φ : 𝓢(ℝ, ℝ)) (ν : ℝ) (h : ℝ → ℝ) :
    sourceConditionFun φ ν h = fun x ↦ (φ x) ^ ν * h x := rfl

@[simp, grind =]
theorem sourceConditionFun_apply (φ : 𝓢(ℝ, ℝ)) (ν : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    sourceConditionFun φ ν h x = (φ x) ^ ν * h x := rfl

/-- Pointwise bound $|\varphi(x)^\nu| \le \|\varphi\|_\infty^\nu$ for $\nu \ge 0$. -/
theorem abs_rpow_schwartz_le (φ : 𝓢(ℝ, ℝ)) {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) :
    |(φ x) ^ ν| ≤ (SchwartzMap.seminorm ℝ 0 0 φ) ^ ν :=
  (Real.abs_rpow_le_abs_rpow (φ x) ν).trans <| Real.rpow_le_rpow (abs_nonneg _)
    (by simpa only [Real.norm_eq_abs] using φ.norm_le_seminorm ℝ x) hν

/-- Pointwise source-condition multiplication preserves $L^p(\mathbb{R})$ membership for
$\nu \ge 0$. -/
theorem memLp_sourceConditionFun (φ : 𝓢(ℝ, ℝ)) {ν : ℝ} (hν : 0 ≤ ν) {p : ℝ≥0∞}
    {h : ℝ → ℝ} (hh : MemLp h p (volume : Measure ℝ)) :
    MemLp (sourceConditionFun φ ν h) p (volume : Measure ℝ) :=
  hh.of_le_mul ((φ.continuous.rpow_const fun _ ↦ Or.inr hν).aestronglyMeasurable.mul
    hh.aestronglyMeasurable) <| Eventually.of_forall fun x ↦ by
      simp only [sourceConditionFun_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_rpow_schwartz_le φ hν x) (abs_nonneg _)

/-- Pointwise squared error inequality under the source condition $f = \varphi^\nu h$
(Theorem 3.5 proof, line 588: $|R_\lambda g - f|^2 \le \lambda^\nu c_\nu^2 |h|^2$). -/
theorem sq_tikhonovReconstructFun_sourceConditionFun_sub_le (φ : 𝓢(ℝ, ℝ))
    (hφ : ∀ x : ℝ, 0 < φ x) {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 2)
    {lam : ℝ} (hlam : 0 < lam) (h : ℝ → ℝ) (x : ℝ) :
    (tikhonovReconstructFun φ lam (mulKernelFun φ (sourceConditionFun φ ν h)) x -
      sourceConditionFun φ ν h x) ^ 2 ≤
      (tikhonovSourceConst ν * lam ^ (ν / 2)) ^ 2 * (h x) ^ 2 := by
  have hdenom : φ x ^ 2 + lam ≠ 0 := (sq_add_pos_of_pos φ hlam x).ne'
  rw [tikhonovReconstructFun_mulKernelFun_sub_self φ (sourceConditionFun φ ν h) x hdenom,
    sourceConditionFun_apply,
    show (-(lam / (φ x ^ 2 + lam)) * ((φ x) ^ ν * h x)) ^ 2 =
      (lam * (φ x) ^ ν / (φ x ^ 2 + lam)) ^ 2 * (h x) ^ 2 by ring]
  have hnonneg : 0 ≤ lam * (φ x) ^ ν / (φ x ^ 2 + lam) :=
    div_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg (hφ x).le ν))
      (sq_add_pos_of_pos φ hlam x).le
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hnonneg (lam_mul_rpow_div_sq_add_le hν (hφ x).le hlam) 2) (sq_nonneg _)

/-- Function-level Bochner integral convergence rate under the source condition $f = \varphi^\nu h$
for $h \in L^2(\mathbb{R})$ and $\nu \in (0, 2)$:
$\int_{\mathbb{R}} ((R_\lambda (M_\varphi f))(x) - f(x))^2 \, dx \le
(c_\nu \lambda^{\nu/2})^2 \int_{\mathbb{R}} h(x)^2 \, dx$. -/
theorem integral_sq_tikhonovReconstructFun_sourceConditionFun_sub_le (φ : 𝓢(ℝ, ℝ))
    (hφ : ∀ x : ℝ, 0 < φ x) {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 2)
    {lam : ℝ} (hlam : 0 < lam) {h : ℝ → ℝ} (hh : MemLp h 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, (tikhonovReconstructFun φ lam (mulKernelFun φ (sourceConditionFun φ ν h)) x -
      sourceConditionFun φ ν h x) ^ 2 ≤
      (tikhonovSourceConst ν * lam ^ (ν / 2)) ^ 2 * ∫ x : ℝ, (h x) ^ 2 := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hh.integrable_sq.const_mul _)
    (Eventually.of_forall (sq_tikhonovReconstructFun_sourceConditionFun_sub_le φ hφ hν hlam h))

/-- The source-condition multiplication operator $h \mapsto \varphi^\nu h$ as a continuous linear
map on $L^2(\mathbb{R})$ (defined as multiplication by $\varphi(x)^\nu$ for $\nu \ge 0$ and $0$ for
$\nu < 0$). -/
def sourceConditionL2 (φ : 𝓢(ℝ, ℝ)) (ν : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  if hν : 0 ≤ ν then
    mulWeightCLM (fun x ↦ (φ x) ^ ν)
      (φ.continuous.rpow_const fun _ ↦ Or.inr hν).aestronglyMeasurable
      ((SchwartzMap.seminorm ℝ 0 0 φ) ^ ν) (abs_rpow_schwartz_le φ hν)
  else 0

/-- Almost-everywhere pointwise formula for `sourceConditionL2` when $\nu \ge 0$. -/
theorem coeFn_sourceConditionL2 (φ : 𝓢(ℝ, ℝ)) {ν : ℝ} (hν : 0 ≤ ν)
    (h : Lp ℝ 2 (volume : Measure ℝ)) :
    (sourceConditionL2 φ ν h : ℝ → ℝ) =ᵐ[volume] fun x ↦ (φ x) ^ ν * h x := by
  dsimp only [sourceConditionL2]; rw [dite_eq_left hν]
  exact coeFn_mulWeightCLM (fun x ↦ (φ x) ^ ν)
    (φ.continuous.rpow_const fun _ ↦ Or.inr hν).aestronglyMeasurable
    ((SchwartzMap.seminorm ℝ 0 0 φ) ^ ν) (abs_rpow_schwartz_le φ hν) h

/-- $L^2(\mathbb{R})$ norm bound $\| \varphi^\nu h \|_{L^2} \le \|\varphi\|_\infty^\nu \|h\|_{L^2}$
for $\nu \ge 0$. -/
theorem norm_sourceConditionL2_apply_le (φ : 𝓢(ℝ, ℝ)) {ν : ℝ} (hν : 0 ≤ ν)
    (h : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖sourceConditionL2 φ ν h‖ ≤ (SchwartzMap.seminorm ℝ 0 0 φ) ^ ν * ‖h‖ := by
  dsimp only [sourceConditionL2]; rw [dite_eq_left hν]
  exact norm_mulWeightCLM_apply_le (fun x ↦ (φ x) ^ ν)
    (φ.continuous.rpow_const fun _ ↦ Or.inr hν).aestronglyMeasurable
    ((SchwartzMap.seminorm ℝ 0 0 φ) ^ ν) (abs_rpow_schwartz_le φ hν) h

/-- **Theorem 3.5, Part 2** (`\label{thm:tikh-conv}`, lines 578–580): under the source condition
$f = \varphi^\nu h$ with $\nu \in (0, 2)$ and $h \in L^2(\mathbb{R})$, the Tikhonov reconstruction
of $g = M_\varphi f$ satisfies the convergence rate
$\|R_\lambda g - f\|_{L^2} \le c_\nu \lambda^{\nu / 2} \|h\|_{L^2}$ for all $\lambda > 0$. -/
theorem norm_tikhonovReconstructL2_sourceConditionL2_sub_le (φ : 𝓢(ℝ, ℝ))
    (hφ : ∀ x : ℝ, 0 < φ x) {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 2)
    {lam : ℝ} (hlam : 0 < lam) (h : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖tikhonovReconstructL2 φ lam (mulKernelL2 φ (sourceConditionL2 φ ν h)) -
      sourceConditionL2 φ ν h‖ ≤ tikhonovSourceConst ν * lam ^ (ν / 2) * ‖h‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coeFn_tikhonovReconstructL2_mulKernelL2_sub_self φ hlam (sourceConditionL2 φ ν h),
    coeFn_sourceConditionL2 φ hν.1.le h] with x hbias hsrc
  rw [hbias, hsrc, Real.norm_eq_abs, Real.norm_eq_abs]
  have hrew : |-(lam / (φ x ^ 2 + lam)) * ((φ x) ^ ν * h x)| =
      |(lam * (φ x) ^ ν / (φ x ^ 2 + lam)) * h x| := by rw [← abs_neg]; congr 1; ring
  rw [hrew, abs_mul]
  have hnonneg : 0 ≤ lam * (φ x) ^ ν / (φ x ^ 2 + lam) :=
    div_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg (hφ x).le ν))
      (sq_add_pos_of_pos φ hlam x).le
  rw [abs_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_right (lam_mul_rpow_div_sq_add_le hν (hφ x).le hlam) (abs_nonneg _)

/-- Corollary of Theorem 3.5, Part 2 with the constant $c_\nu \le 1$ simplified to $1$:
$\|R_\lambda (M_\varphi (\varphi^\nu h)) - \varphi^\nu h\|_{L^2} \le
\lambda^{\nu/2} \|h\|_{L^2}$. -/
theorem norm_tikhonovReconstructL2_sourceConditionL2_sub_le_rpow_mul (φ : 𝓢(ℝ, ℝ))
    (hφ : ∀ x : ℝ, 0 < φ x) {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 2)
    {lam : ℝ} (hlam : 0 < lam) (h : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖tikhonovReconstructL2 φ lam (mulKernelL2 φ (sourceConditionL2 φ ν h)) -
      sourceConditionL2 φ ν h‖ ≤ lam ^ (ν / 2) * ‖h‖ := by
  refine (norm_tikhonovReconstructL2_sourceConditionL2_sub_le φ hφ hν hlam h).trans ?_
  calc
    tikhonovSourceConst ν * lam ^ (ν / 2) * ‖h‖ ≤ 1 * lam ^ (ν / 2) * ‖h‖ := by
      gcongr; exact tikhonovSourceConst_le_one hν
    _ = lam ^ (ν / 2) * ‖h‖ := by ring

/-- Combined non-parametric reconstruction error bound under noisy data $g \in L^2(\mathbb{R})$ and
source condition $f = \varphi^\nu h$ with $\nu \in (0, 2)$ (Theorem 3.5 and Remark 3.6):
$\|R_\lambda g - \varphi^\nu h\|_{L^2} \le
\frac{1}{2\sqrt{\lambda}} \|g - M_\varphi(\varphi^\nu h)\|_{L^2} +
c_\nu \lambda^{\nu/2} \|h\|_{L^2}$. -/
theorem norm_tikhonovReconstructL2_noisy_sourceConditionL2_sub_le (φ : 𝓢(ℝ, ℝ))
    (hφ : ∀ x : ℝ, 0 < φ x) {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 2)
    {lam : ℝ} (hlam : 0 < lam) (h g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖tikhonovReconstructL2 φ lam g - sourceConditionL2 φ ν h‖ ≤
      (1 / (2 * Real.sqrt lam)) * ‖g - mulKernelL2 φ (sourceConditionL2 φ ν h)‖ +
        tikhonovSourceConst ν * lam ^ (ν / 2) * ‖h‖ := by
  refine (norm_tikhonovReconstructL2_sub_le φ hlam (sourceConditionL2 φ ν h) g).trans ?_
  gcongr
  exact norm_tikhonovReconstructL2_sourceConditionL2_sub_le φ hφ hν hlam h

/-! ### 4. Concrete intended-domain witness: Gaussian Schwartz kernel and $L^2$ density -/

/-- The standard Gaussian Schwartz kernel $\varphi(x) = e^{-x^2 / 2}$ in
$\mathcal{S}(\mathbb{R}, \mathbb{R})$. -/
def stdGaussianKernel : 𝓢(ℝ, ℝ) :=
  (SchwartzMap.gaussian (V := ℝ) (b := (1 / 2 : ℂ)) (by norm_num)).postcompCLM
    (𝕜 := ℝ) Complex.reCLM

@[simp, grind =]
theorem stdGaussianKernel_apply (x : ℝ) : stdGaussianKernel x = Real.exp (-x ^ 2 / 2) := by
  simp only [stdGaussianKernel, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply,
    Complex.reCLM_apply]
  have harg : (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2) = ((-x ^ 2 / 2 : ℝ) : ℂ) := by
    rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; push_cast; ring
  rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- The Gaussian Schwartz kernel is strictly positive everywhere on $\mathbb{R}$. -/
theorem stdGaussianKernel_pos (x : ℝ) : 0 < stdGaussianKernel x := by
  rw [stdGaussianKernel_apply]; exact Real.exp_pos _

/-- The Gaussian Schwartz kernel is bounded above by $1 = \varphi(0)$ on $\mathbb{R}$. -/
theorem stdGaussianKernel_le_one (x : ℝ) : stdGaussianKernel x ≤ 1 := by
  rw [stdGaussianKernel_apply, Real.exp_le_one_iff]; linarith [sq_nonneg x]

/-- Evaluation of `stdGaussianKernel` at the origin equals $1$. -/
theorem stdGaussianKernel_zero : stdGaussianKernel 0 = 1 := by simp [stdGaussianKernel_apply]

/-- The $(0, 0)$ Schwartz supremum seminorm of `stdGaussianKernel` equals $1$. -/
theorem seminorm_zero_zero_stdGaussianKernel :
    SchwartzMap.seminorm ℝ 0 0 stdGaussianKernel = 1 := by
  refine le_antisymm ?_ ?_
  · refine stdGaussianKernel.seminorm_le_bound' ℝ 0 0 zero_le_one fun x ↦ ?_
    simp only [pow_zero, iteratedDeriv_zero, one_mul, Real.norm_eq_abs,
      abs_of_pos (stdGaussianKernel_pos x)]
    exact stdGaussianKernel_le_one x
  · simpa only [stdGaussianKernel_zero, norm_one] using stdGaussianKernel.norm_le_seminorm ℝ 0

/-- Concrete non-zero $L^2(\mathbb{R})$ probability density supported on $[0, 1]$. -/
def unitIntervalDensityL2 : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    (by simp [Real.volume_Icc]) (1 : ℝ)

/-- The unit-interval density has $L^2(\mathbb{R})$ norm equal to $1$. -/
@[simp]
theorem norm_unitIntervalDensityL2 : ‖unitIntervalDensityL2‖ = 1 := by
  dsimp [unitIntervalDensityL2]
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Measure.real, Real.volume_Icc]; simp

/-- The unit-interval density is a non-zero element of $L^2(\mathbb{R})$. -/
theorem unitIntervalDensityL2_ne_zero : unitIntervalDensityL2 ≠ 0 := by
  intro h0; have hnorm := norm_unitIntervalDensityL2; simp [h0] at hnorm

/-- Comprehensive intended-domain non-vacuity witness instantiating the kernel multiplication
operator, Tikhonov reconstruction, and convergence rates with the explicit Gaussian Schwartz kernel
$\varphi(x) = e^{-x^2/2}$ and the non-zero unit-interval $L^2(\mathbb{R})$ density
$f = \mathbf{1}_{[0, 1]}$. -/
theorem stdGaussianKernel_reconstruction_witness :
    (∀ x : ℝ, 0 < stdGaussianKernel x) ∧
    unitIntervalDensityL2 ≠ 0 ∧
    Function.Injective (mulKernelL2 stdGaussianKernel) ∧
    IsSelfAdjoint (mulKernelL2 stdGaussianKernel) ∧
    DenseRange (mulKernelL2 stdGaussianKernel) ∧
    sInf (Set.range stdGaussianKernel) = 0 ∧
    (¬ ∃ T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ),
      T.comp (mulKernelL2 stdGaussianKernel) =
        ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ))) ∧
    (∀ h : Lp ℝ 2 (volume : Measure ℝ),
      h ≠ tikhonovReconstructL2 stdGaussianKernel 1
          (mulKernelL2 stdGaussianKernel unitIntervalDensityL2) →
        tikhonovObjectiveL2 stdGaussianKernel 1
          (mulKernelL2 stdGaussianKernel unitIntervalDensityL2)
          (tikhonovReconstructL2 stdGaussianKernel 1
            (mulKernelL2 stdGaussianKernel unitIntervalDensityL2)) <
        tikhonovObjectiveL2 stdGaussianKernel 1
          (mulKernelL2 stdGaussianKernel unitIntervalDensityL2) h) ∧
    Tendsto
      (fun lam : ℝ ↦
        tikhonovReconstructL2 stdGaussianKernel lam
          (mulKernelL2 stdGaussianKernel unitIntervalDensityL2))
      (𝓝[>] 0) (𝓝 unitIntervalDensityL2) ∧
    (∀ {lam : ℝ}, 0 < lam →
      ‖tikhonovReconstructL2 stdGaussianKernel lam
          (mulKernelL2 stdGaussianKernel
            (sourceConditionL2 stdGaussianKernel 1 unitIntervalDensityL2)) -
        sourceConditionL2 stdGaussianKernel 1 unitIntervalDensityL2‖ ≤
        tikhonovSourceConst 1 * lam ^ ((1 : ℝ) / 2) * ‖unitIntervalDensityL2‖) :=
  ⟨stdGaussianKernel_pos, unitIntervalDensityL2_ne_zero,
    injective_mulKernelL2 stdGaussianKernel_pos,
    isSelfAdjoint_mulKernelL2 stdGaussianKernel,
    denseRange_mulKernelL2 stdGaussianKernel_pos,
    sInf_range_pos_schwartz_eq_zero stdGaussianKernel_pos,
    not_exists_continuousLinearMap_leftInverse_mulKernelL2 stdGaussianKernel,
    fun _h hne ↦ tikhonovObjectiveL2_min_lt_of_ne stdGaussianKernel zero_lt_one _ hne,
    tendsto_tikhonovReconstructL2_mulKernelL2 stdGaussianKernel_pos unitIntervalDensityL2,
    fun {_lam} hlam ↦
      norm_tikhonovReconstructL2_sourceConditionL2_sub_le stdGaussianKernel stdGaussianKernel_pos
        ⟨zero_lt_one, one_lt_two⟩ hlam unitIntervalDensityL2⟩

end Papers.arxiv_2604_23619
