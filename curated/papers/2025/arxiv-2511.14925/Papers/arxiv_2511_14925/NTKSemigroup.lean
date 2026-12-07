module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhong Mou, Yeyu Zhang, Xuewen Zhu, Qiao
   Zhuang, "PAS-Net: Physics-informed Adaptive Scale Deep Operator Network", arXiv:2511.14925
   (v1), https://arxiv.org/abs/2511.14925. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14925.Architecture
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Linearized NTK Gradient Flow, Semigroup Solution, and $L^2(\mu)$ Convergence

This module formalizes the continuous-time Neural Tangent Kernel (NTK) gradient-flow dynamics,
operator-exponential semigroup solution, and $L^2(\mu)$ exponential error decay from Section 2.3.1
(`\label{ss:ntk-convergence}`, Proposition 1 and Remark 1) of `arXiv:2511.14925v1`:

1. **Neural Tangent Kernel and $L^2(\mu)$ integral operator (`ntkKernelGram`, `ntkFeatureOp`,
   `ntkIntegralOp`)**:
   - Pointwise Gram kernel $K(x, x') = \langle g(x), g(x') \rangle_{\mathbb{R}}$, symmetry, and
     finite-sample positive semidefiniteness.
   - Square-integrable feature evaluation operator $\Phi_g : E \to L^2(\mu)$, its Hilbert-space
     adjoint $\Phi_g^\dagger : L^2(\mu) \to E$ realizing
     $\varphi \mapsto \int \varphi(x') g(x')\,d\mu(x')$,
     and the bounded self-adjoint positive-semidefinite NTK integral operator
     $\mathcal{T}_K = \Phi_g \circ \Phi_g^\dagger : L^2(\mu) \to L^2(\mu)$ satisfying
     $(\mathcal{T}_K \varphi)(x) = \int K(x, x') \varphi(x')\,d\mu(x')$ $\mu$-a.e.
2. **Linearized population loss and gradient flow (`ntkLinearizedErrorLp`, `ntkLinearizedLoss`,
   `hasGradientAt_ntkLinearizedLoss`, `lazyTraining_error_deriv`)**:
   - Exact $L^2(\mu)$ linearized population loss
     $\mathcal{L}(\theta) = \frac{1}{2} \int (h_0(x) + \langle g(x), \theta - \theta_0\rangle -
     f(x))^2\,d\mu(x)$,
     its Fréchet gradient $\nabla_\theta \mathcal{L}(\theta) = \Phi_g^\dagger e(\theta) =
     \int e_\theta(x') g(x')\,d\mu(x')$, and derivation of both the $L^2(\mu)$ error ODE
     $\frac{d}{dt} e_t = -\eta \mathcal{T}_K e_t$ and the pointwise kernel integral ODE
     $\frac{d}{dt} e_t(x) = -\eta \int K(x, x') e_t(x')\,d\mu(x')$ from parameter gradient flow
     $\frac{d\theta}{dt} = -\eta \nabla_\theta \mathcal{L}(\theta(t))$.
3. **Closed-form operator-exponential solution and exponential $L^2(\mu)$ decay
   (`hasDerivAt_exp_neg_smul`, `ntk_hilbert_error_eq_exp`, `ntk_hilbert_error_norm_sq_decay`,
   `ntk_lp_gradient_flow_convergence`)**:
   - Existence and uniqueness of the operator-exponential solution
     $e_t = \exp(-\eta t \mathcal{T}_K) e_0$ (`NormedSpace.exp`) on any complete real Hilbert space
     $H$, together with the spectral-gap decay bound
     $\|e_t\|_{L^2(\mu)}^2 \le e^{-2\eta\lambda_{\min} t} \|e_0\|_{L^2(\mu)}^2$.
4. **Additive adaptive-scale $L^2(\mu)$ spectral-gap monotonicity and radial contraction
   (`adaptiveScale_additive_ntkIntegralOp_convergence`,
   `inverseScale_radiallyAntitone_kernel_le`)**:
   - End-to-end $L^2(\mu)$ spectral-gap preservation and exponential error decay for additive
     adaptive-scale feature maps $g_x \oplus (g_\xi \circ \phi_\varepsilon)$, plus pointwise kernel
     contraction $K(\phi_\varepsilon(x), \phi_\varepsilon(x')) \le K(x, x')$ for radially antitone
     kernels.

## Main declarations

- `Papers.arxiv_2511_14925.ntkKernelGram`,
  `Papers.arxiv_2511_14925.ntkFeatureOp`,
  `Papers.arxiv_2511_14925.ntkIntegralOp`,
  `Papers.arxiv_2511_14925.ntkIntegralOp_ae_eq_integral`.
- `Papers.arxiv_2511_14925.ntkLinearizedErrorLp`,
  `Papers.arxiv_2511_14925.ntkLinearizedLoss`,
  `Papers.arxiv_2511_14925.hasGradientAt_ntkLinearizedLoss`,
  `Papers.arxiv_2511_14925.lazyTraining_error_deriv`.
- `Papers.arxiv_2511_14925.ntk_hilbert_error_eq_exp`,
  `Papers.arxiv_2511_14925.ntk_hilbert_error_norm_sq_decay`,
  `Papers.arxiv_2511_14925.ntk_lp_gradient_flow_convergence`.
- `Papers.arxiv_2511_14925.adaptiveScale_additive_ntkIntegralOp_convergence`,
  `Papers.arxiv_2511_14925.inverseScale_radiallyAntitone_kernel_le`.

## Source correspondence

From `main.tex` (`arXiv:2511.14925v1`):

- Section 2.3.1, Proposition 1 (`main.tex:343-359`,
  Eqs. (2.15)–(2.16)) and Remark 1 (`main.tex:361-385`, Eqs. (2.17)–(2.18)):
  `ntkKernelGram`, `ntkFeatureOp`, `ntkIntegralOp`, `ntkIntegralOp_ae_eq_integral`,
  `ntkLinearizedErrorLp`, `ntkLinearizedLoss`, `hasGradientAt_ntkLinearizedLoss`,
  `lazyTraining_error_deriv`, `ntk_hilbert_error_eq_exp`, `ntk_hilbert_error_norm_sq_decay`,
  `ntk_lp_error_eq_exp`, `ntk_lp_error_norm_sq_decay`, `ntk_lp_gradient_flow_convergence`.
- Section 2.3.1, Proposition 2 (`main.tex:390-424`, Eq. (2.21)):
  `adaptiveScale_additive_integralOp_spectral_gap_ge`,
  `adaptiveScale_additive_ntkIntegralOp_convergence`,
  `inverseScale_radiallyAntitone_kernel_le`.

## Formalization Notes

See `README.md#formalization-notes`: Proposition 2's continuous integral-operator eigenvalue claim
fails for literal
composition $K_\varepsilon(x, x') = K(\phi_\varepsilon(x), \phi_\varepsilon(x'))$ under Lebesgue
measure; `adaptiveScale_additive_ntkIntegralOp_convergence` establishes the additive-channel
$L^2(\mu)$ spectral-gap and exponential-decay bound when adaptive-scale features enter via a
disjoint parameter block $g_\xi \circ \phi_\varepsilon$.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2511_14925

/-! ### Continuous NTK Gram Kernel and $L^2(\mu)$ Integral Operator -/

section NTKIntegralOperator

/-- Neural Tangent Kernel $K(x, x') = \langle g(x), g(x') \rangle_{\mathbb{R}}$ generated by a
parameter-gradient feature map $g : \mathcal{X} \to E$ into a real inner product space $E$. -/
def ntkKernelGram {X E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : X → E) (x x' : X) : ℝ :=
  ⟪g x, g x'⟫_ℝ

lemma ntkKernelGram_def {X E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : X → E) (x x' : X) :
    ntkKernelGram g x x' = ⟪g x, g x'⟫_ℝ := by
  unfold ntkKernelGram; rfl

/-- Symmetry $K(x, x') = K(x', x)$ of the Neural Tangent Kernel. -/
theorem ntkKernelGram_symm {X E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : X → E) (x x' : X) :
    ntkKernelGram g x x' = ntkKernelGram g x' x :=
  real_inner_comm (g x') (g x)

/-- Positive semidefiniteness of every finite sample Gram matrix $(K(x_i, x_j))_{i,j}$ of the
Neural Tangent Kernel. -/
theorem ntkKernelGram_posSemidef {X E ι : Type*} [Finite ι]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : X → E) (xs : ι → X) :
    Matrix.PosSemidef (fun i j : ι ↦ ntkKernelGram g (xs i) (xs j)) := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · ext i j
    exact ntkKernelGram_symm g (xs j) (xs i)
  · simp only [star_trivial, dotProduct, Matrix.mulVec, ntkKernelGram_def]
    have hid : ∑ i : ι, c i * ∑ j : ι, ⟪g (xs i), g (xs j)⟫_ℝ * c j =
        ⟪∑ i : ι, c i • g (xs i), ∑ j : ι, c j • g (xs j)⟫_ℝ := by
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hid]
    exact real_inner_self_nonneg

/-- Bounded linear feature-evaluation operator $\Phi_g : E \to L^2(\mu)$ sending a parameter
perturbation $v \in E$ to the $L^2(\mu)$ equivalence class of
$x \mapsto \langle g(x), v\rangle_{\mathbb{R}}$ when $g \in L^2(\mu; E)$. -/
noncomputable def ntkFeatureOp {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ) :
    E →L[ℝ] MeasureTheory.Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (hg.inner_const v).toLp (fun x ↦ ⟪g x, v⟫_ℝ)
      map_add' := fun u v ↦ by
        have hcongr : (hg.inner_const (u + v)).toLp (fun x ↦ ⟪g x, u + v⟫_ℝ) =
            ((hg.inner_const u).add (hg.inner_const v)).toLp
              ((fun x ↦ ⟪g x, u⟫_ℝ) + (fun x ↦ ⟪g x, v⟫_ℝ)) :=
          MeasureTheory.MemLp.toLp_congr _ _
            (Filter.Eventually.of_forall fun x ↦ inner_add_right (g x) u v)
        rw [hcongr, MeasureTheory.MemLp.toLp_add]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply]
        have hcongr : (hg.inner_const (c • v)).toLp (fun x ↦ ⟪g x, c • v⟫_ℝ) =
            ((hg.inner_const v).const_smul c).toLp (c • fun x ↦ ⟪g x, v⟫_ℝ) :=
          MeasureTheory.MemLp.toLp_congr _ _
            (Filter.Eventually.of_forall fun x ↦ inner_smul_right (g x) v c)
        rw [hcongr, MeasureTheory.MemLp.toLp_const_smul] }
    ‖hg.toLp g‖
    (fun v ↦ by
      have hsq_le : ‖(hg.inner_const v).toLp (fun x ↦ ⟪g x, v⟫_ℝ)‖ ^ 2 ≤
          (‖hg.toLp g‖ * ‖v‖) ^ 2 := by
        rw [MeasureTheory.MemLp.norm_toLp_sq, mul_pow, MeasureTheory.MemLp.norm_toLp_sq,
          ← MeasureTheory.integral_mul_const]
        have hg_int :=
          (MeasureTheory.memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
        refine MeasureTheory.integral_mono
          ((MeasureTheory.memLp_two_iff_integrable_sq_norm
            (hg.inner_const v).aestronglyMeasurable).mp (hg.inner_const v))
          (hg_int.mul_const (‖v‖ ^ 2))
          (fun x ↦ ?_)
        have hcs : ‖⟪g x, v⟫_ℝ‖ ≤ ‖g x‖ * ‖v‖ := norm_inner_le_norm (g x) v
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hcs 2
        simpa [mul_pow] using hpow
      exact le_of_sq_le_sq hsq_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

lemma ntkFeatureOp_coeFn {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ) (v : E) :
    (ntkFeatureOp hg v : X → ℝ) =ᵐ[μ] fun x ↦ ⟪g x, v⟫_ℝ := by
  change (((hg.inner_const v).toLp (fun x ↦ ⟪g x, v⟫_ℝ) : MeasureTheory.Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] _
  exact MeasureTheory.MemLp.coeFn_toLp (hg.inner_const v)

/-- Bochner integrability of $x \mapsto \varphi(x) \cdot g(x)$ whenever $\varphi \in L^2(\mu)$ and
$g \in L^2(\mu; E)$. -/
theorem integrable_smul_of_lp_memLp {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ)
    (φ : MeasureTheory.Lp ℝ 2 μ) :
    MeasureTheory.Integrable (fun x ↦ (φ x) • g x) μ := by
  rw [← MeasureTheory.memLp_one_iff_integrable]
  exact (MeasureTheory.Lp.memLp φ).smul hg

/-- The Hilbert-space adjoint $\Phi_g^\dagger : L^2(\mu) \to E$ evaluates the Bochner integral
$\Phi_g^\dagger(\varphi) = \int \varphi(x')\,g(x')\,d\mu(x')$. -/
theorem ntkFeatureOp_adjoint_apply {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ)
    (φ : MeasureTheory.Lp ℝ 2 μ) :
    ContinuousLinearMap.adjoint (ntkFeatureOp hg) φ = ∫ x, (φ x) • g x ∂μ := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, MeasureTheory.L2.inner_def]
  have hint : MeasureTheory.Integrable (fun x ↦ (φ x) • g x) μ :=
    integrable_smul_of_lp_memLp hg φ
  have hrhs : ⟪∫ x, (φ x) • g x ∂μ, v⟫_ℝ = ∫ x, ⟪(φ x) • g x, v⟫_ℝ ∂μ := by
    rw [real_inner_comm, ← integral_inner hint v]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    exact real_inner_comm ((φ x) • g x) v
  rw [hrhs]
  refine MeasureTheory.integral_congr_ae ((ntkFeatureOp_coeFn hg v).mono fun x hx ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, hx, inner_smul_left]
  ring

/-- Bounded self-adjoint positive-semidefinite NTK integral operator
$\mathcal{T}_K = \Phi_g \circ \Phi_g^\dagger : L^2(\mu) \to L^2(\mu)$. -/
noncomputable def ntkIntegralOp {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ) :
    MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ :=
  (ntkFeatureOp hg).comp (ContinuousLinearMap.adjoint (ntkFeatureOp hg))

lemma ntkIntegralOp_def {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ) :
    ntkIntegralOp hg = (ntkFeatureOp hg).comp (ContinuousLinearMap.adjoint (ntkFeatureOp hg)) := by
  unfold ntkIntegralOp; rfl

/-- Almost-everywhere integral kernel representation of $\mathcal{T}_K$:
$(\mathcal{T}_K \varphi)(x) = \int K(x, x')\,\varphi(x')\,d\mu(x')$ for $\mu$-a.e. $x$. -/
theorem ntkIntegralOp_ae_eq_integral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ)
    (φ : MeasureTheory.Lp ℝ 2 μ) :
    (ntkIntegralOp hg φ : X → ℝ) =ᵐ[μ]
      fun x ↦ ∫ x', ntkKernelGram g x x' * φ x' ∂μ := by
  have h1 := ntkFeatureOp_coeFn hg (ContinuousLinearMap.adjoint (ntkFeatureOp hg) φ)
  have hadj := ntkFeatureOp_adjoint_apply hg φ
  have hint := integrable_smul_of_lp_memLp hg φ
  refine h1.mono fun x hx ↦ ?_
  change (ntkFeatureOp hg (ContinuousLinearMap.adjoint (ntkFeatureOp hg) φ) : X → ℝ) x = _
  dsimp only at hx ⊢
  rw [hx, hadj, ← integral_inner (𝕜 := ℝ) hint (g x)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
  simp only [inner_smul_right, ntkKernelGram_def]
  ring

/-- Quadratic form identity $\langle \mathcal{T}_K \varphi, \varphi\rangle_{L^2(\mu)} =
\|\Phi_g^\dagger \varphi\|_E^2 \ge 0$. -/
theorem ntkIntegralOp_inner_eq_norm_sq {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ)
    (φ : MeasureTheory.Lp ℝ 2 μ) :
    ⟪ntkIntegralOp hg φ, φ⟫_ℝ = ‖ContinuousLinearMap.adjoint (ntkFeatureOp hg) φ‖ ^ 2 := by
  rw [ntkIntegralOp_def, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness of $\mathcal{T}_K$ on $L^2(\mu)$. -/
theorem ntkIntegralOp_inner_nonneg {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ)
    (φ : MeasureTheory.Lp ℝ 2 μ) :
    0 ≤ ⟪ntkIntegralOp hg φ, φ⟫_ℝ := by
  rw [ntkIntegralOp_inner_eq_norm_sq]
  exact sq_nonneg _

end NTKIntegralOperator

/-! ### Linearized Population Loss, Gradient Flow, and Semigroup Convergence -/

section NTKConvergence

/-- $L^2(\mu)$ residual vector $e(\theta) = (h_0 - f) + \Phi_g(\theta - \theta_0)$ of the
linearized predictor
$h_\theta(x) = h_0(x) + \langle g(x), \theta - \theta_0\rangle_{\mathbb{R}}$. -/
noncomputable def ntkLinearizedErrorLp {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ)
    {h₀ f : X → ℝ} (hh₀ : MeasureTheory.MemLp h₀ 2 μ) (hf : MeasureTheory.MemLp f 2 μ)
    (θ₀ θ : E) : MeasureTheory.Lp ℝ 2 μ :=
  (hh₀.sub hf).toLp (h₀ - f) + ntkFeatureOp hg (θ - θ₀)

lemma ntkLinearizedErrorLp_coeFn {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ)
    {h₀ f : X → ℝ} (hh₀ : MeasureTheory.MemLp h₀ 2 μ) (hf : MeasureTheory.MemLp f 2 μ)
    (θ₀ θ : E) :
    (ntkLinearizedErrorLp hg hh₀ hf θ₀ θ : X → ℝ) =ᵐ[μ]
      fun x ↦ h₀ x + ⟪g x, θ - θ₀⟫_ℝ - f x := by
  unfold ntkLinearizedErrorLp
  refine (MeasureTheory.Lp.coeFn_add _ _).trans ?_
  refine ((MeasureTheory.MemLp.coeFn_toLp (hh₀.sub hf)).mp
    ((ntkFeatureOp_coeFn hg (θ - θ₀)).mono fun x hgx hsubx ↦ ?_))
  simp only [Pi.add_apply, Pi.sub_apply, hsubx, hgx]
  ring

/-- Linearized population squared-error loss
$\mathcal{L}(\theta) = \frac{1}{2} \int (h_0(x) +
\langle g(x), \theta - \theta_0\rangle_{\mathbb{R}} - f(x))^2\,d\mu(x)$. -/
noncomputable def ntkLinearizedLoss {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : MeasureTheory.Measure X) (g : X → E) (h₀ f : X → ℝ) (θ₀ θ : E) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, (h₀ x + ⟪g x, θ - θ₀⟫_ℝ - f x) ^ 2 ∂μ

lemma ntkLinearizedLoss_def {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : MeasureTheory.Measure X) (g : X → E) (h₀ f : X → ℝ) (θ₀ θ : E) :
    ntkLinearizedLoss μ g h₀ f θ₀ θ =
      (1 / 2 : ℝ) * ∫ x, (h₀ x + ⟪g x, θ - θ₀⟫_ℝ - f x) ^ 2 ∂μ := by
  unfold ntkLinearizedLoss; rfl

/-- When $g \in L^2(\mu; E)$ and $h_0, f \in L^2(\mu)$, the linearized population loss equals
$\frac{1}{2}\|e(\theta)\|_{L^2(\mu)}^2$. -/
theorem ntkLinearizedLoss_eq_half_norm_sq {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ)
    {h₀ f : X → ℝ} (hh₀ : MeasureTheory.MemLp h₀ 2 μ) (hf : MeasureTheory.MemLp f 2 μ)
    (θ₀ θ : E) :
    ntkLinearizedLoss μ g h₀ f θ₀ θ =
      (1 / 2 : ℝ) * ‖ntkLinearizedErrorLp hg hh₀ hf θ₀ θ‖ ^ 2 := by
  rw [ntkLinearizedLoss_def, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
  congr 1
  refine MeasureTheory.integral_congr_ae
    ((ntkLinearizedErrorLp_coeFn hg hh₀ hf θ₀ θ).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx, Real.norm_eq_abs, sq_abs]

/-- Exact Fréchet gradient of the linearized population loss $\mathcal{L}(\theta)$:
$\nabla_\theta \mathcal{L}(\theta) =
\int (h_0(x) + \langle g(x), \theta - \theta_0\rangle_{\mathbb{R}} - f(x))\,g(x)\,d\mu(x)$. -/
theorem hasGradientAt_ntkLinearizedLoss {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ)
    {h₀ f : X → ℝ} (hh₀ : MeasureTheory.MemLp h₀ 2 μ) (hf : MeasureTheory.MemLp f 2 μ)
    (θ₀ θ : E) :
    HasGradientAt (ntkLinearizedLoss μ g h₀ f θ₀)
      (∫ x, (h₀ x + ⟪g x, θ - θ₀⟫_ℝ - f x) • g x ∂μ) θ := by
  have hfn : ntkLinearizedLoss μ g h₀ f θ₀ =
      fun w ↦ (1 / 2 : ℝ) * ⟪ntkLinearizedErrorLp hg hh₀ hf θ₀ w,
        ntkLinearizedErrorLp hg hh₀ hf θ₀ w⟫_ℝ := by
    ext w
    rw [ntkLinearizedLoss_eq_half_norm_sq hg hh₀ hf θ₀ w, real_inner_self_eq_norm_sq]
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  have herr_fderiv : HasFDerivAt (ntkLinearizedErrorLp hg hh₀ hf θ₀) (ntkFeatureOp hg) θ := by
    have hsub : HasFDerivAt (fun w : E ↦ w - θ₀) (ContinuousLinearMap.id ℝ E) θ :=
      (hasFDerivAt_id θ).sub_const θ₀
    have hcomp : HasFDerivAt (fun w : E ↦ ntkFeatureOp hg (w - θ₀)) (ntkFeatureOp hg) θ := by
      have hc := (ntkFeatureOp hg).hasFDerivAt.comp θ hsub
      simpa [Function.comp_def] using hc
    exact hcomp.const_add ((hh₀.sub hf).toLp (h₀ - f))
  have hinner_fderiv := HasFDerivAt.inner ℝ herr_fderiv herr_fderiv
  have hscaled := hinner_fderiv.const_mul (1 / 2 : ℝ)
  refine hscaled.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  have hsymm : ⟪ntkLinearizedErrorLp hg hh₀ hf θ₀ θ, ntkFeatureOp hg v⟫_ℝ +
      ⟪ntkFeatureOp hg v, ntkLinearizedErrorLp hg hh₀ hf θ₀ θ⟫_ℝ =
      2 * ⟪ContinuousLinearMap.adjoint (ntkFeatureOp hg)
        (ntkLinearizedErrorLp hg hh₀ hf θ₀ θ), v⟫_ℝ := by
    rw [real_inner_comm (ntkLinearizedErrorLp hg hh₀ hf θ₀ θ),
      ContinuousLinearMap.adjoint_inner_left]
    ring
  rw [hsymm, show (1 / 2 : ℝ) * (2 * _) = _ by ring, ntkFeatureOp_adjoint_apply]
  congr 1
  refine MeasureTheory.integral_congr_ae
    ((ntkLinearizedErrorLp_coeFn hg hh₀ hf θ₀ θ).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx]

/-- Gradient identity $\nabla_\theta \mathcal{L}(\theta) =
\int (h_0(x) + \langle g(x), \theta - \theta_0\rangle_{\mathbb{R}} - f(x))\,g(x)\,d\mu(x)$. -/
theorem gradient_ntkLinearizedLoss {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ)
    {h₀ f : X → ℝ} (hh₀ : MeasureTheory.MemLp h₀ 2 μ) (hf : MeasureTheory.MemLp f 2 μ)
    (θ₀ θ : E) :
    gradient (ntkLinearizedLoss μ g h₀ f θ₀) θ =
      ∫ x, (h₀ x + ⟪g x, θ - θ₀⟫_ℝ - f x) • g x ∂μ :=
  (hasGradientAt_ntkLinearizedLoss hg hh₀ hf θ₀ θ).gradient

/-- Pointwise lazy-training error evolution: if $\theta(t)$ evolves by
$\frac{d}{dt}\theta(t) = -\eta \int e_t(x')\,g(x')\,d\mu(x')$, then
$\frac{d}{dt} e_t(x) = -\eta \int K(x, x')\,e_t(x')\,d\mu(x')$. -/
theorem lazyTraining_error_deriv {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : MeasureTheory.Measure X) (g : X → E) (h₀ f : X → ℝ) (θ₀ : E)
    (θ : ℝ → E) (η t : ℝ) (x : X)
    (hint : MeasureTheory.Integrable
      (fun x' ↦ (h₀ x' + ⟪g x', θ t - θ₀⟫_ℝ - f x') • g x') μ)
    (hθ : HasDerivAt θ
      ((-η) • ∫ x', (h₀ x' + ⟪g x', θ t - θ₀⟫_ℝ - f x') • g x' ∂μ) t) :
    HasDerivAt (fun s ↦ h₀ x + ⟪g x, θ s - θ₀⟫_ℝ - f x)
      (-η * ∫ x', ntkKernelGram g x x' * (h₀ x' + ⟪g x', θ t - θ₀⟫_ℝ - f x') ∂μ) t := by
  have hsub : HasDerivAt (fun s ↦ θ s - θ₀)
      ((-η) • ∫ x', (h₀ x' + ⟪g x', θ t - θ₀⟫_ℝ - f x') • g x' ∂μ) t :=
    hθ.sub_const θ₀
  have hlin : HasDerivAt (fun s ↦ (innerSL ℝ (g x)) (θ s - θ₀))
      ((innerSL ℝ (g x)) ((-η) • ∫ x', (h₀ x' + ⟪g x', θ t - θ₀⟫_ℝ - f x') • g x' ∂μ)) t :=
    (innerSL ℝ (g x)).hasFDerivAt.comp_hasDerivAt t hsub
  have hfull : HasDerivAt (fun s ↦ h₀ x + ⟪g x, θ s - θ₀⟫_ℝ - f x)
      ((innerSL ℝ (g x)) ((-η) • ∫ x', (h₀ x' + ⟪g x', θ t - θ₀⟫_ℝ - f x') • g x' ∂μ)) t := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      (hlin.const_add (h₀ x)).sub_const (f x)
  have hcomm :
      (innerSL ℝ (g x)) ((-η) • ∫ x', (h₀ x' + ⟪g x', θ t - θ₀⟫_ℝ - f x') • g x' ∂μ) =
        -η * ∫ x', ntkKernelGram g x x' * (h₀ x' + ⟪g x', θ t - θ₀⟫_ℝ - f x') ∂μ := by
    rw [map_smul, smul_eq_mul, ← ContinuousLinearMap.integral_comp_comm (innerSL ℝ (g x)) hint]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
    simp only [innerSL_apply_apply, inner_smul_right, ntkKernelGram_def]
    ring
  rwa [hcomm] at hfull

/-- Pointwise lazy-training error evolution directly from gradient flow
$\frac{d}{dt}\theta(t) = -\eta \nabla_\theta \mathcal{L}(\theta(t))$ on `ntkLinearizedLoss`. -/
theorem lazyTraining_error_deriv_of_gradient_flow {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ)
    {h₀ f : X → ℝ} (hh₀ : MeasureTheory.MemLp h₀ 2 μ) (hf : MeasureTheory.MemLp f 2 μ)
    (θ₀ : E) (θ : ℝ → E) (η t : ℝ) (x : X)
    (hθ : HasDerivAt θ ((-η) • gradient (ntkLinearizedLoss μ g h₀ f θ₀) (θ t)) t) :
    HasDerivAt (fun s ↦ h₀ x + ⟪g x, θ s - θ₀⟫_ℝ - f x)
      (-η * ∫ x', ntkKernelGram g x x' * (h₀ x' + ⟪g x', θ t - θ₀⟫_ℝ - f x') ∂μ) t := by
  rw [gradient_ntkLinearizedLoss hg hh₀ hf θ₀ (θ t)] at hθ
  have hint : MeasureTheory.Integrable
      (fun x' ↦ (h₀ x' + ⟪g x', θ t - θ₀⟫_ℝ - f x') • g x') μ := by
    have hcongr : (fun x' ↦ (ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ t) x') • g x') =ᵐ[μ]
        (fun x' ↦ (h₀ x' + ⟪g x', θ t - θ₀⟫_ℝ - f x') • g x') :=
      (ntkLinearizedErrorLp_coeFn hg hh₀ hf θ₀ (θ t)).mono fun x' hx' ↦ by
        dsimp only at hx' ⊢
        rw [hx']
    exact (integrable_smul_of_lp_memLp hg (ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ t))).congr hcongr
  exact lazyTraining_error_deriv μ g h₀ f θ₀ θ η t x hint hθ

/-- Exact $L^2(\mu)$ operator ODE $\frac{d}{dt} e_t = -\eta\,\mathcal{T}_K e_t$ induced by
parameter gradient flow $\frac{d}{dt}\theta(t) = -\eta \nabla_\theta \mathcal{L}(\theta(t))$. -/
theorem hasDerivAt_ntkLinearizedErrorLp_of_gradient_flow {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ)
    {h₀ f : X → ℝ} (hh₀ : MeasureTheory.MemLp h₀ 2 μ) (hf : MeasureTheory.MemLp f 2 μ)
    (θ₀ : E) (θ : ℝ → E) (η t : ℝ)
    (hθ : HasDerivAt θ ((-η) • gradient (ntkLinearizedLoss μ g h₀ f θ₀) (θ t)) t) :
    HasDerivAt (fun s ↦ ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ s))
      ((-η) • ntkIntegralOp hg (ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ t))) t := by
  have hgrad : gradient (ntkLinearizedLoss μ g h₀ f θ₀) (θ t) =
      ContinuousLinearMap.adjoint (ntkFeatureOp hg)
        (ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ t)) := by
    rw [gradient_ntkLinearizedLoss hg hh₀ hf θ₀ (θ t), ntkFeatureOp_adjoint_apply]
    refine MeasureTheory.integral_congr_ae
      ((ntkLinearizedErrorLp_coeFn hg hh₀ hf θ₀ (θ t)).symm.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢
    rw [hx]
  rw [hgrad] at hθ
  have hsub := hθ.sub_const θ₀
  have hcomp := (ntkFeatureOp hg).hasFDerivAt.comp_hasDerivAt t hsub
  have hadd := (hasDerivAt_const t ((hh₀.sub hf).toLp (h₀ - f))).add hcomp
  have hfn : ((fun _ : ℝ ↦ (hh₀.sub hf).toLp (h₀ - f)) +
      (ntkFeatureOp hg ∘ fun s ↦ θ s - θ₀)) =
      fun s ↦ ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ s) := rfl
  have hval : 0 + ntkFeatureOp hg
      ((-η) • ContinuousLinearMap.adjoint (ntkFeatureOp hg)
        (ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ t))) =
      (-η) • ntkIntegralOp hg (ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ t)) := by
    rw [zero_add, map_smul, ntkIntegralOp_def, ContinuousLinearMap.comp_apply]
  rwa [hfn, hval] at hadd

/-- The operator-exponential trajectory $t \mapsto \exp((-\eta t) \cdot T) e_0$ solves the linear
autonomous ODE $\frac{d}{dt} e(t) = -\eta\,T(e(t))$ on any Banach space $H$. -/
theorem hasDerivAt_exp_neg_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) (η : ℝ) (e₀ : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-η * s) • T) e₀)
      ((-η) • T (NormedSpace.exp ((-η * t) • T) e₀)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • ((-η) • T)))
      (((-η) • T) * NormedSpace.exp (t • ((-η) • T))) t :=
    hasDerivAt_exp_smul_const' ((-η) • T) t
  have heval := hexp.clm_apply (hasDerivAt_const t e₀)
  have hfn : (fun s : ℝ ↦ (NormedSpace.exp (s • ((-η) • T))) e₀) =
      (fun s : ℝ ↦ NormedSpace.exp ((-η * s) • T) e₀) := by
    ext s
    rw [smul_smul, mul_comm]
  have htarget : (((-η) • T) * NormedSpace.exp (t • ((-η) • T))) e₀ +
      (NormedSpace.exp (t • ((-η) • T))) 0 =
      (-η) • T (NormedSpace.exp ((-η * t) • T) e₀) := by
    rw [map_zero, add_zero, smul_smul, mul_comm t (-η)]
    rfl
  rwa [hfn, htarget] at heval

/-- Closed-form operator-exponential uniqueness on $[0, \infty)$: any curve $e : \mathbb{R} \to H$
in a complete normed space satisfying $\frac{d}{dt} e(t) = -\eta\,T(e(t))$ for all $t \ge 0$
equals $e(t) = \exp((-\eta t) \cdot T)\,e(0)$ for every $t \ge 0$. -/
theorem ntk_hilbert_error_eq_exp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (T : H →L[ℝ] H) (η : ℝ) (e : ℝ → H)
    (he : ∀ t : ℝ, 0 ≤ t → HasDerivAt e ((-η) • T (e t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    e t = NormedSpace.exp ((-η * t) • T) (e 0) := by
  let ψ : ℝ → H := fun s ↦ NormedSpace.exp ((η * s) • T) (e s)
  have hψ_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ψ 0 (Set.Ici (0 : ℝ)) s := by
    intro s hs
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (η • T)))
        (NormedSpace.exp (s • (η • T)) * (η • T)) s :=
      hasDerivAt_exp_smul_const (η • T) s
    have hprod_aux := hexp.clm_apply (he s hs)
    have hfn : (fun u : ℝ ↦ (NormedSpace.exp (u • (η • T))) (e u)) = ψ := by
      ext u; dsimp only [ψ]; rw [smul_smul, mul_comm]
    have hzero : (NormedSpace.exp (s • (η • T)) * (η • T)) (e s) +
        (NormedSpace.exp (s • (η • T))) ((-η) • T (e s)) = 0 := by
      change (NormedSpace.exp (s • (η • T))) ((η • T) (e s)) +
        (NormedSpace.exp (s • (η • T))) ((-η) • T (e s)) = 0
      rw [← map_add, smul_apply, neg_smul, add_neg_cancel, map_zero]
    rw [hfn, hzero] at hprod_aux
    exact hprod_aux.hasDerivWithinAt
  have hdiff : DifferentiableOn ℝ ψ (Set.Ici (0 : ℝ)) :=
    fun s hs ↦ (hψ_deriv s hs).differentiableWithinAt
  have hfderiv0 : ∀ s ∈ Set.Ici (0 : ℝ), fderivWithin ℝ ψ (Set.Ici (0 : ℝ)) s = 0 := by
    intro s hs
    have huniq : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) s := uniqueDiffOn_Ici (0 : ℝ) s hs
    rw [(hψ_deriv s hs).hasFDerivWithinAt.fderivWithin huniq]
    ext
    simp
  have hconst : ψ t = ψ 0 :=
    (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero hdiff hfderiv0 ht Set.self_mem_Ici
  have hψ0 : ψ 0 = e 0 := by
    dsimp only [ψ]
    rw [mul_zero, zero_smul, NormedSpace.exp_zero]
    rfl
  rw [hψ0] at hconst
  have hap : NormedSpace.exp ((-η * t) • T) (ψ t) = NormedSpace.exp ((-η * t) • T) (e 0) :=
    congrArg (fun v : H ↦ NormedSpace.exp ((-η * t) • T) v) hconst
  dsimp only [ψ] at hap
  have hmul : NormedSpace.exp ((-η * t) • T) (NormedSpace.exp ((η * t) • T) (e t)) = e t := by
    change (NormedSpace.exp ((-η * t) • T) * NormedSpace.exp ((η * t) • T)) (e t) = e t
    have hcomm : Commute ((-η * t) • T) ((η * t) • T) :=
      ((Commute.refl T).smul_left (-η * t)).smul_right (η * t)
    have hrad : (NormedSpace.expSeries ℝ (H →L[ℝ] H)).radius = ⊤ :=
      NormedSpace.expSeries_radius_eq_top ℝ (H →L[ℝ] H)
    have hball1 : (-η * t) • T ∈
        Metric.eball (0 : H →L[ℝ] H) (NormedSpace.expSeries ℝ (H →L[ℝ] H)).radius := by
      rw [hrad]; exact Metric.mem_eball.mpr (edist_lt_top _ _)
    have hball2 : (η * t) • T ∈
        Metric.eball (0 : H →L[ℝ] H) (NormedSpace.expSeries ℝ (H →L[ℝ] H)).radius := by
      rw [hrad]; exact Metric.mem_eball.mpr (edist_lt_top _ _)
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball hcomm hball1 hball2, ← add_smul]
    have hsum : -η * t + η * t = 0 := by ring
    rw [hsum, zero_smul, NormedSpace.exp_zero]
    rfl
  rwa [hmul] at hap

/-- Hilbert-space exponential decay under NTK gradient flow: if $e : \mathbb{R} \to H$ solves
$\frac{d}{dt} e(t) = -\eta\,T(e(t))$ for $t \ge 0$ with learning rate $\eta \ge 0$ and spectral
lower bound $\lambda_{\min}\,\|v\|^2 \le \langle T v, v \rangle_{\mathbb{R}}$ for all $v \in H$,
then $\|e(t)\|^2 \le e^{-2\eta\lambda_{\min} t}\,\|e(0)\|^2$ for every $t \ge 0$. -/
theorem ntk_hilbert_error_norm_sq_decay {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) {η lam : ℝ} (hη : 0 ≤ η)
    (hspec : ∀ v : H, lam * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ)
    (e : ℝ → H) (he : ∀ t : ℝ, 0 ≤ t → HasDerivAt e ((-η) • T (e t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖e t‖ ^ 2 ≤ Real.exp (-2 * η * lam * t) * ‖e 0‖ ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (2 * η * lam * s) * ‖e s‖ ^ 2
  have hφ_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt φ
        (Real.exp (2 * η * lam * s) *
          (2 * η * lam * ‖e s‖ ^ 2 + 2 * ⟪(-η) • T (e s), e s⟫_ℝ))
        (Set.Ici (0 : ℝ)) s := by
    intro s hs
    have hnorm : HasDerivAt (fun u ↦ ‖e u‖ ^ 2) (2 * ⟪(-η) • T (e s), e s⟫_ℝ) s := by
      have h1 := HasDerivAt.inner ℝ (he s hs) (he s hs)
      have hfn : (fun u ↦ ⟪e u, e u⟫_ℝ) = (fun u ↦ ‖e u‖ ^ 2) :=
        funext fun u ↦ real_inner_self_eq_norm_sq (e u)
      rw [hfn, real_inner_comm ((-η) • T (e s)) (e s), ← two_mul] at h1
      exact h1
    have hexp : HasDerivAt (fun u ↦ Real.exp (2 * η * lam * u))
        (Real.exp (2 * η * lam * s) * (2 * η * lam)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * η * lam)).exp
    have hprod := (hexp.mul hnorm).hasDerivWithinAt (s := Set.Ici (0 : ℝ))
    convert hprod using 2
    ring
  have hφ_nonpos : ∀ s ∈ Set.Ici (0 : ℝ),
      Real.exp (2 * η * lam * s) *
        (2 * η * lam * ‖e s‖ ^ 2 + 2 * ⟪(-η) • T (e s), e s⟫_ℝ) ≤ 0 := by
    intro s _
    have hinner : ⟪(-η) • T (e s), e s⟫_ℝ = -η * ⟪T (e s), e s⟫_ℝ := by
      rw [inner_smul_left, RCLike.conj_to_real]
    have hbound : lam * ‖e s‖ ^ 2 ≤ ⟪T (e s), e s⟫_ℝ := hspec (e s)
    have hbracket : 2 * η * lam * ‖e s‖ ^ 2 + 2 * ⟪(-η) • T (e s), e s⟫_ℝ ≤ 0 := by
      rw [hinner]
      nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hbracket
  have hantitone : AntitoneOn φ (Set.Ici (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      (fun s hs ↦ (hφ_deriv s hs).continuousWithinAt)
      (fun s hs ↦ ((hφ_deriv s (interior_subset hs)).hasDerivAt
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hs)
          interior_subset)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [((hφ_deriv s (interior_subset hs)).hasDerivAt
          (Filter.mem_of_superset (isOpen_interior.mem_nhds hs) interior_subset)).deriv]
        exact hφ_nonpos s (interior_subset hs))
  have hle : φ t ≤ φ 0 := hantitone Set.self_mem_Ici ht ht
  simp only [φ, mul_zero, Real.exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-2 * η * lam * t))
  rw [← mul_assoc, ← Real.exp_add] at hmul
  have hexp0 : -2 * η * lam * t + 2 * η * lam * t = 0 := by ring
  rw [hexp0, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- Specialization of the closed-form operator-exponential solution $e_t = e^{-\eta t T} e_0$ to
$L^2(\mu) = \mathrm{MeasureTheory.Lp}\ \mathbb{R}\ 2\ \mu$. -/
theorem ntk_lp_error_eq_exp {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X)
    (T : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ)
    (η : ℝ) (e : ℝ → MeasureTheory.Lp ℝ 2 μ)
    (he : ∀ t : ℝ, 0 ≤ t → HasDerivAt e ((-η) • T (e t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    e t = NormedSpace.exp ((-η * t) • T) (e 0) :=
  ntk_hilbert_error_eq_exp T η e he ht

/-- Specialization of Hilbert-space exponential decay to
$L^2(\mu) = \mathrm{MeasureTheory.Lp}\ \mathbb{R}\ 2\ \mu$. -/
theorem ntk_lp_error_norm_sq_decay {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X)
    (T : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ)
    {η lam : ℝ} (hη : 0 ≤ η)
    (hspec : ∀ v : MeasureTheory.Lp ℝ 2 μ, lam * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ)
    (e : ℝ → MeasureTheory.Lp ℝ 2 μ)
    (he : ∀ t : ℝ, 0 ≤ t → HasDerivAt e ((-η) • T (e t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖e t‖ ^ 2 ≤ Real.exp (-2 * η * lam * t) * ‖e 0‖ ^ 2 :=
  ntk_hilbert_error_norm_sq_decay T hη hspec e he ht

/-- End-to-end $L^2(\mu)$ NTK gradient-flow theorem: if parameters $\theta(t)$ evolve by gradient
flow $\frac{d\theta}{dt} = -\eta \nabla_\theta \mathcal{L}(\theta(t))$ on `ntkLinearizedLoss` for
$t \ge 0$ with $\eta \ge 0$ and spectral lower bound
$\lambda_{\min}\,\|\varphi\|_{L^2}^2 \le \langle \mathcal{T}_K \varphi, \varphi\rangle_{L^2}$,
then the $L^2(\mu)$ residual $e_t = e(\theta(t))$ satisfies:
1. $\frac{d}{dt} e_t = -\eta\,\mathcal{T}_K e_t$,
2. $e_t = \exp(-\eta t \mathcal{T}_K)\,e_0$, and
3. $\|e_t\|_{L^2(\mu)}^2 \le e^{-2\eta\lambda_{\min} t}\,\|e_0\|_{L^2(\mu)}^2$. -/
theorem ntk_lp_gradient_flow_convergence {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : MeasureTheory.Measure X} {g : X → E} (hg : MeasureTheory.MemLp g 2 μ)
    {h₀ f : X → ℝ} (hh₀ : MeasureTheory.MemLp h₀ 2 μ) (hf : MeasureTheory.MemLp f 2 μ)
    (θ₀ : E) (θ : ℝ → E) {η lam : ℝ} (hη : 0 ≤ η)
    (hspec : ∀ v : MeasureTheory.Lp ℝ 2 μ, lam * ‖v‖ ^ 2 ≤ ⟪ntkIntegralOp hg v, v⟫_ℝ)
    (hθ : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt θ ((-η) • gradient (ntkLinearizedLoss μ g h₀ f θ₀) (θ t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    let e := fun s ↦ ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ s)
    HasDerivAt e ((-η) • ntkIntegralOp hg (e t)) t ∧
      e t = NormedSpace.exp ((-η * t) • ntkIntegralOp hg) (e 0) ∧
      ‖e t‖ ^ 2 ≤ Real.exp (-2 * η * lam * t) * ‖e 0‖ ^ 2 := by
  dsimp only
  have he : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun u ↦ ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ u))
        ((-η) • ntkIntegralOp hg (ntkLinearizedErrorLp hg hh₀ hf θ₀ (θ s))) s :=
    fun s hs ↦ hasDerivAt_ntkLinearizedErrorLp_of_gradient_flow hg hh₀ hf θ₀ θ η s (hθ s hs)
  exact ⟨he t ht,
    ntk_lp_error_eq_exp μ (ntkIntegralOp hg) η _ he ht,
    ntk_lp_error_norm_sq_decay μ (ntkIntegralOp hg) hη hspec _ he ht⟩

end NTKConvergence

/-! ### Additive Adaptive-Scale $L^2(\mu)$ Repair and Radial Contraction (Proposition 2) -/

section PropositionTwoRepair

/-- Additive adaptive-scale integral operator spectral-gap monotonicity on $L^2(\mu)$: if
$\mathcal{T}_{K_\xi}$ is positive semidefinite on $L^2(\mu)$ and $\lambda_{\min}$ is a
Rayleigh-quotient spectral lower bound for $\mathcal{T}_K$, then $\lambda_{\min}$ is also a
spectral lower bound for $\mathcal{T}_K + \mathcal{T}_{K_\xi}$. -/
theorem adaptiveScale_additive_integralOp_spectral_gap_ge {X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X)
    (T_K T_xi : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ)
    (hxi_psd : ∀ v : MeasureTheory.Lp ℝ 2 μ, 0 ≤ ⟪T_xi v, v⟫_ℝ)
    {lam : ℝ} (hspec : ∀ v : MeasureTheory.Lp ℝ 2 μ, lam * ‖v‖ ^ 2 ≤ ⟪T_K v, v⟫_ℝ)
    (v : MeasureTheory.Lp ℝ 2 μ) :
    lam * ‖v‖ ^ 2 ≤ ⟪(T_K + T_xi) v, v⟫_ℝ := by
  rw [add_apply, inner_add_left]
  linarith [hspec v, hxi_psd v]

/-- Additive-channel $L^2(\mu)$ NTK spectral-gap preservation and exponential error decay under
`inverseScaleFeatureMap`: when baseline features $g_x : \mathbb{R}^d \to E_1$ are augmented by an
orthogonal adaptive-scale feature channel $x \mapsto g_\xi(\phi_\varepsilon(x))$ into $E_2$, the
combined $L^2(\mu)$ NTK integral operator $\mathcal{T}_K + \mathcal{T}_{K_{\xi,\varepsilon}}$
preserves every spectral lower bound $\lambda_{\min}$ of $\mathcal{T}_K$ and every gradient-flow
trajectory $e_t$ satisfies
$e_t = \exp(-\eta t (\mathcal{T}_K + \mathcal{T}_{K_{\xi,\varepsilon}})) e_0$ and
$\|e_t\|_{L^2(\mu)}^2 \le e^{-2\eta\lambda_{\min} t}\|e_0\|_{L^2(\mu)}^2$. -/
theorem adaptiveScale_additive_ntkIntegralOp_convergence {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    {g_x : EuclideanSpace ℝ (Fin d) → E₁} (hgx : MeasureTheory.MemLp g_x 2 μ)
    {g_xi : EuclideanSpace ℝ (Fin (d + d)) → E₂}
    (x_c : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (hgxi : MeasureTheory.MemLp (fun x ↦ g_xi (inverseScaleFeatureMap x_c ε x)) 2 μ)
    {η lam : ℝ} (hη : 0 ≤ η)
    (hspec : ∀ v : MeasureTheory.Lp ℝ 2 μ, lam * ‖v‖ ^ 2 ≤ ⟪ntkIntegralOp hgx v, v⟫_ℝ)
    (e : ℝ → MeasureTheory.Lp ℝ 2 μ)
    (he : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt e ((-η) • (ntkIntegralOp hgx + ntkIntegralOp hgxi) (e t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ v : MeasureTheory.Lp ℝ 2 μ,
      lam * ‖v‖ ^ 2 ≤ ⟪(ntkIntegralOp hgx + ntkIntegralOp hgxi) v, v⟫_ℝ) ∧
    e t = NormedSpace.exp ((-η * t) • (ntkIntegralOp hgx + ntkIntegralOp hgxi)) (e 0) ∧
    ‖e t‖ ^ 2 ≤ Real.exp (-2 * η * lam * t) * ‖e 0‖ ^ 2 := by
  have hgap : ∀ v : MeasureTheory.Lp ℝ 2 μ,
      lam * ‖v‖ ^ 2 ≤ ⟪(ntkIntegralOp hgx + ntkIntegralOp hgxi) v, v⟫_ℝ :=
    adaptiveScale_additive_integralOp_spectral_gap_ge μ
      (ntkIntegralOp hgx) (ntkIntegralOp hgxi) (ntkIntegralOp_inner_nonneg hgxi) hspec
  exact ⟨hgap,
    ntk_lp_error_eq_exp μ (ntkIntegralOp hgx + ntkIntegralOp hgxi) η e he ht,
    ntk_lp_error_norm_sq_decay μ (ntkIntegralOp hgx + ntkIntegralOp hgxi) hη hgap e he ht⟩

/-- Pointwise contraction under inverse-scale embedding
$\phi_\varepsilon(x) = [x, \varepsilon^{-1}(x - x_c)]$: for any radially antitone kernel
$K(z, z') = \kappa(\|z - z'\|)$ with $\kappa$ antitone on $[0, \infty)$ and any
$\varepsilon \in \mathbb{R}$, $K(\phi_\varepsilon(x), \phi_\varepsilon(x')) \le K(x, x')$. -/
theorem inverseScale_radiallyAntitone_kernel_le {d : ℕ} {κ : ℝ → ℝ}
    (hκ : AntitoneOn κ (Set.Ici (0 : ℝ)))
    (x_c : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    κ ‖inverseScaleFeatureMap x_c ε x - inverseScaleFeatureMap x_c ε y‖ ≤ κ ‖x - y‖ := by
  refine hκ (norm_nonneg _) (norm_nonneg _) ?_
  have hsq : ‖x - y‖ ^ 2 ≤
      ‖inverseScaleFeatureMap x_c ε x - inverseScaleFeatureMap x_c ε y‖ ^ 2 := by
    rw [inverseScaleFeatureMap_norm_sq_sub]
    have hfac : 1 ≤ 1 + ε⁻¹ ^ 2 := by nlinarith [sq_nonneg ε⁻¹]
    nlinarith [sq_nonneg ‖x - y‖]
  nlinarith [norm_nonneg (x - y),
    norm_nonneg (inverseScaleFeatureMap x_c ε x - inverseScaleFeatureMap x_c ε y)]

end PropositionTwoRepair

end Papers.arxiv_2511_14925
