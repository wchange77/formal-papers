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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.StrongLaw
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Setup: Parametric Weak Models, Empirical Functionals, and Observational Resolution

This module formalizes Section 2 of R. Labouriau,
*"Weak Moment Methods for Statistical Inference: with an Application to Robust Estimation"*
(`arXiv:2604.23619v1`), together with the shared weak-moment score, influence-function, and
generalized method of moments (GMM) definitions used across the paper, under standard Lean
axioms.

In the weak moment framework, a probability law is represented by a tempered distribution
$T \in \mathcal{S}'(\mathbb{R})$ (or a probability measure $P$, or a probability density $f$) and
probed by a positive Schwartz kernel $\varphi \in \mathcal{S}(\mathbb{R})$ acting as a measurement
instrument. Because polynomial multipliers $x \mapsto x^j$ and general functions of temperate growth
$\psi$ preserve Schwartz space under multiplication (`SchwartzMap.smulLeftCLM`), weak expectations
$\mathbb{E}_{T,\varphi}[\psi] = \langle T, \psi \varphi \rangle$ and weak moments
${}^{(\varphi)}m_j = \langle T, x^j \varphi \rangle$ exist unconditionally for every law and every
order $j \in \mathbb{N}$.

## Main declarations

* **Schwartz kernels and Gaussian instruments (§2.1–2.2)**:
  * `Papers.arxiv_2604_23619.IsPositiveSchwartzKernel`: strictly positive Schwartz kernels
    $\varphi(x) > 0$.
  * `Papers.arxiv_2604_23619.schwartzMonomial`: the monomial-weighted Schwartz test function
    $x \mapsto x^j \varphi(x)$.
  * `Papers.arxiv_2604_23619.schwartzSq`: the squared Schwartz kernel $x \mapsto \varphi(x)^2$.
  * `Papers.arxiv_2604_23619.gaussianKernelFun`, `Papers.arxiv_2604_23619.gaussianKernel`:
    the Gaussian observational kernel $\varphi_\sigma(x) = \exp(-x^2 / (2\sigma^2))$ as a real
    function and as a positive Schwartz function in $\mathcal{S}(\mathbb{R}, \mathbb{R})$.
* **Distribution–kernel pairs and weak expectations (§2.1)**:
  * `Papers.arxiv_2604_23619.distWeakExpectation`, `Papers.arxiv_2604_23619.distWeakMoment`,
    `Papers.arxiv_2604_23619.complexDistWeakExpectation`: distributional weak expectations and
    weak moments.
  * `Papers.arxiv_2604_23619.measureWeakExpectation`,
    `Papers.arxiv_2604_23619.densityWeakExpectation`,
    `Papers.arxiv_2604_23619.weakMoment`, `Papers.arxiv_2604_23619.densityWeakMoment`:
    measure-level and density-level weak expectations and weak moments, bridged to
    `distWeakExpectation` via `Papers.arxiv_2604_23619.measureToTempered` and to Lebesgue
    densities via `Papers.arxiv_2604_23619.weakMoment_withDensity_eq_densityWeakMoment`.
  * `Papers.arxiv_2604_23619.weakCharFun`, `Papers.arxiv_2604_23619.weakCgf`,
    `Papers.arxiv_2604_23619.weakCumulant`: weak characteristic function, weak cumulant
    generating function, and weak cumulants.
  * `Papers.arxiv_2604_23619.integrable_mul_schwartz`,
    `Papers.arxiv_2604_23619.memLp_two_mul_schwartz`,
    `Papers.arxiv_2604_23619.integrable_pow_mul_schwartz`,
    `Papers.arxiv_2604_23619.memLp_two_pow_mul_schwartz`: unconditional boundedness, $L^1$
    integrability, and $L^2$ membership of $\psi \varphi$ and $x^j \varphi$ for every finite
    measure $P$.
* **Parametric weak models and three levels of identifiability (§2.2)**:
  * `Papers.arxiv_2604_23619.IsStructurallyIdentifiableOn`,
    `Papers.arxiv_2604_23619.IsWeakMomentSeqIdentifiableOn`,
    `Papers.arxiv_2604_23619.IsFiniteWeakMomentIdentifiableOn`,
    `Papers.arxiv_2604_23619.IsLocallyIdentifiableJacobian`: the three levels of
    identifiability and their implication hierarchy.
* **Empirical weak expectations, SLLN, and CLT (§2.3)**:
  * `Papers.arxiv_2604_23619.empWeakExpectation`, `Papers.arxiv_2604_23619.empWeakMoment`,
    `Papers.arxiv_2604_23619.empWeakCharFun`: empirical weak functionals.
  * `Papers.arxiv_2604_23619.integral_empWeakExpectation`,
    `Papers.arxiv_2604_23619.integral_sq_sub_measureWeakExpectation`,
    `Papers.arxiv_2604_23619.integral_empWeakExpectation_sub_sq`: unbiasedness, the
    single-observation weak variance identity
    $\mathrm{Var}_P(\psi \varphi) = \mathbb{E}_{P,\varphi^2}[\psi^2] -
    (\mathbb{E}_{P,\varphi}[\psi])^2$, and finite-sample $O(n^{-1})$ empirical variance.
  * `Papers.arxiv_2604_23619.ae_tendsto_empWeakExpectation`,
    `Papers.arxiv_2604_23619.ae_tendsto_empWeakMoment`,
    `Papers.arxiv_2604_23619.tendstoInDistribution_sqrt_mul_empWeakExpectation_sub`,
    `Papers.arxiv_2604_23619.tendstoInDistribution_sqrt_mul_empWeakMoment_sub`: almost sure
    consistency (Strong Law of Large Numbers) and $\sqrt{n}$-asymptotic normality (Central Limit
    Theorem) for i.i.d. observations without tail assumptions on $P$.
* **Approximation and observational resolution (§2.4)**:
  * `Papers.arxiv_2604_23619.tendsto_distWeakExpectation`,
    `Papers.arxiv_2604_23619.tendsto_distWeakMoment`: instrument stability under convergence in
    $\mathcal{S}(\mathbb{R})$.
  * `Papers.arxiv_2604_23619.approxIdentityKernel`,
    `Papers.arxiv_2604_23619.tendsto_integral_mul_approxIdentityKernel`: concentration of weak
    expectations at points of continuity as the aperture scale $\varepsilon \to 0^+$.
  * `Papers.arxiv_2604_23619.tendsto_integral_mul_gaussianKernelFun_atTop`: recovery of the
    classical expectation $\int \psi \, dP$ as the Gaussian bandwidth $\sigma \to \infty$.
  * `Papers.arxiv_2604_23619.complexDistWeakExpectation_lineDerivOp`,
    `Papers.arxiv_2604_23619.complexDistWeakExpectation_iterate_derivCLM`: transfer of
    distributional derivatives onto the smooth instrument $\psi \varphi$.
* **Shared score, influence-function, and GMM definitions (§3–§4)**:
  * `Papers.arxiv_2604_23619.weakMomentScore`,
    `Papers.arxiv_2604_23619.weakMomentInfluenceFun`,
    `Papers.arxiv_2604_23619.IsBRobust`,
    `Papers.arxiv_2604_23619.grossErrorSensitivity`,
    `Papers.arxiv_2604_23619.weakMomentCovMatrix`,
    `Papers.arxiv_2604_23619.weakGmmScore`,
    `Papers.arxiv_2604_23619.weakGmmInfluenceFun`,
    `Papers.arxiv_2604_23619.weakGmmAsympCov`,
    `Papers.arxiv_2604_23619.weakGmmEfficientCov`.

## Source correspondence

* Section 2.1: distribution–kernel pairs,
  generalized random variables, weak moments, weak characteristic functions, and weak cumulants.
* Section 2.2: parametric weak models and the three levels of
  identifiability.
* Section 2.3: empirical weak expectations,
  unconditional $L^2$ membership, SLLN, and CLT.
* Section 2.4: stability under
  kernel perturbation, approximate-identity concentration, Gaussian limit $\sigma \to \infty$,
  and distributional derivative transfer.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology NNReal ENNReal SchwartzMap LineDeriv Matrix

namespace Papers.arxiv_2604_23619

/-! ### 1. Schwartz Kernels, Polynomial Multipliers, and Gaussian Kernels (§2.1–2.2) -/

/-- The monomial `x ↦ x ^ j` on `ℝ` has temperate growth for every `j : ℕ`. -/
theorem hasTemperateGrowth_pow (j : ℕ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ x ^ j) := by
  fun_prop

/-- A Schwartz function `φ : 𝓢(ℝ, ℝ)` is a positive Schwartz kernel if `0 < φ x` for all
`x : ℝ`. -/
def IsPositiveSchwartzKernel (φ : 𝓢(ℝ, ℝ)) : Prop :=
  ∀ x : ℝ, 0 < φ x

theorem isPositiveSchwartzKernel_def (φ : 𝓢(ℝ, ℝ)) :
    IsPositiveSchwartzKernel φ = ∀ x : ℝ, 0 < φ x :=
  rfl

@[simp, grind =]
theorem isPositiveSchwartzKernel_iff (φ : 𝓢(ℝ, ℝ)) :
    IsPositiveSchwartzKernel φ ↔ ∀ x : ℝ, 0 < φ x :=
  Iff.rfl

theorem IsPositiveSchwartzKernel.pos {φ : 𝓢(ℝ, ℝ)} (hφ : IsPositiveSchwartzKernel φ) (x : ℝ) :
    0 < φ x :=
  hφ x

theorem IsPositiveSchwartzKernel.nonneg {φ : 𝓢(ℝ, ℝ)} (hφ : IsPositiveSchwartzKernel φ) (x : ℝ) :
    0 ≤ φ x :=
  (hφ x).le

theorem IsPositiveSchwartzKernel.ne_zero {φ : 𝓢(ℝ, ℝ)} (hφ : IsPositiveSchwartzKernel φ) (x : ℝ) :
    φ x ≠ 0 :=
  (hφ x).ne'

/-- The monomial-weighted Schwartz function `x ↦ x ^ j * φ x` obtained by left-multiplying a
Schwartz kernel `φ : 𝓢(ℝ, ℝ)` by the polynomial `x ↦ x ^ j` of temperate growth. -/
def schwartzMonomial (j : ℕ) (φ : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x ^ j) φ

theorem schwartzMonomial_def (j : ℕ) (φ : 𝓢(ℝ, ℝ)) :
    schwartzMonomial j φ = SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x ^ j) φ :=
  rfl

@[simp, grind =]
theorem schwartzMonomial_apply (j : ℕ) (φ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    schwartzMonomial j φ x = x ^ j * φ x := by
  rw [schwartzMonomial, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_pow j),
    smul_eq_mul]

@[simp, grind =]
theorem schwartzMonomial_zero (φ : 𝓢(ℝ, ℝ)) :
    schwartzMonomial 0 φ = φ := by
  ext x
  simp

/-- The squared Schwartz kernel `x ↦ φ x ^ 2`, which belongs to `𝓢(ℝ, ℝ)` since `φ` has temperate
growth. -/
def schwartzSq (φ : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (φ : ℝ → ℝ) φ

theorem schwartzSq_def (φ : 𝓢(ℝ, ℝ)) :
    schwartzSq φ = SchwartzMap.smulLeftCLM ℝ (φ : ℝ → ℝ) φ :=
  rfl

@[simp, grind =]
theorem schwartzSq_apply (φ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    schwartzSq φ x = φ x ^ 2 := by
  rw [schwartzSq, SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul, sq]

/-- Squaring preserves positivity of a Schwartz kernel. -/
theorem IsPositiveSchwartzKernel.schwartzSq {φ : 𝓢(ℝ, ℝ)} (hφ : IsPositiveSchwartzKernel φ) :
    IsPositiveSchwartzKernel (schwartzSq φ) := by
  intro x
  rw [schwartzSq_apply]
  exact sq_pos_of_pos (hφ x)

/-- The Gaussian observational kernel function `φ_σ(x) = exp(-x^2 / (2σ^2))`. -/
def gaussianKernelFun (σ x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * σ ^ 2))

theorem gaussianKernelFun_def (σ x : ℝ) :
    gaussianKernelFun σ x = Real.exp (-x ^ 2 / (2 * σ ^ 2)) :=
  rfl

@[simp, grind =]
theorem gaussianKernelFun_zero (σ : ℝ) :
    gaussianKernelFun σ 0 = 1 := by
  simp [gaussianKernelFun]

@[simp, grind =]
theorem gaussianKernelFun_neg (σ x : ℝ) :
    gaussianKernelFun σ (-x) = gaussianKernelFun σ x := by
  simp [gaussianKernelFun]

@[simp]
theorem gaussianKernelFun_pos (σ x : ℝ) :
    0 < gaussianKernelFun σ x :=
  Real.exp_pos _

theorem gaussianKernelFun_nonneg (σ x : ℝ) :
    0 ≤ gaussianKernelFun σ x :=
  (gaussianKernelFun_pos σ x).le

@[simp]
theorem gaussianKernelFun_le_one (σ x : ℝ) :
    gaussianKernelFun σ x ≤ 1 := by
  rw [gaussianKernelFun, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)

/-- The Gaussian observational kernel `φ_σ(x) = exp(-x^2 / (2σ^2))` for `σ > 0` as an element of
the real Schwartz space `𝓢(ℝ, ℝ)`. -/
def gaussianKernel (σ : ℝ) (hσ : 0 < σ) : 𝓢(ℝ, ℝ) :=
  (SchwartzMap.gaussian (V := ℝ) (b := (((2 * σ ^ 2)⁻¹ : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; positivity)).postcompCLM (𝕜 := ℝ) Complex.reCLM

@[simp, grind =]
theorem gaussianKernel_apply (σ : ℝ) (hσ : 0 < σ) (x : ℝ) :
    gaussianKernel σ hσ x = gaussianKernelFun σ x := by
  simp only [gaussianKernel, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply,
    Complex.reCLM_apply, gaussianKernelFun]
  have hcast : -(((2 * σ ^ 2)⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 =
      ((-x ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) := by
    have hx : (‖x‖ : ℂ) ^ 2 = ((x ^ 2 : ℝ) : ℂ) := by
      norm_cast
      rw [Real.norm_eq_abs, sq_abs]
    rw [hx]
    push_cast
    ring
  rw [hcast, ← Complex.ofReal_exp, Complex.ofReal_re]

theorem coe_gaussianKernel (σ : ℝ) (hσ : 0 < σ) :
    ((gaussianKernel σ hσ : 𝓢(ℝ, ℝ)) : ℝ → ℝ) = gaussianKernelFun σ :=
  funext (gaussianKernel_apply σ hσ)

/-- For every bandwidth `σ > 0`, the Gaussian kernel `gaussianKernel σ hσ` is a positive Schwartz
kernel. -/
theorem isPositiveSchwartzKernel_gaussianKernel (σ : ℝ) (hσ : 0 < σ) :
    IsPositiveSchwartzKernel (gaussianKernel σ hσ) := by
  intro x
  rw [gaussianKernel_apply]
  exact gaussianKernelFun_pos σ x

/-! ### 2. Distribution–Kernel Pairs, Generalized Random Variables, and Weak Expectations (§2.1) -/

/-- The distributional weak expectation `𝔼_{T,φ}[ψ] = ⟨T, ψ φ⟩` of a test function `ψ : ℝ → ℝ`
under a real tempered distribution `T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ` and a Schwartz kernel `φ : 𝓢(ℝ, ℝ)`. -/
def distWeakExpectation (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (φ : 𝓢(ℝ, ℝ)) (ψ : ℝ → ℝ) : ℝ :=
  T (SchwartzMap.smulLeftCLM ℝ ψ φ)

theorem distWeakExpectation_def (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (φ : 𝓢(ℝ, ℝ)) (ψ : ℝ → ℝ) :
    distWeakExpectation T φ ψ = T (SchwartzMap.smulLeftCLM ℝ ψ φ) :=
  rfl

/-- The `j`-th distributional weak moment `{}^{(φ)}m_j = ⟨T, x^j φ⟩` of a real tempered
distribution `T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ` with respect to a Schwartz kernel `φ : 𝓢(ℝ, ℝ)`. -/
def distWeakMoment (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) : ℝ :=
  T (schwartzMonomial j φ)

theorem distWeakMoment_def (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    distWeakMoment T φ j = T (schwartzMonomial j φ) :=
  rfl

theorem distWeakMoment_eq_distWeakExpectation (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    distWeakMoment T φ j = distWeakExpectation T φ (fun x ↦ x ^ j) :=
  rfl

/-- The complex distributional weak expectation `⟨T, ψ φ⟩` for a complex tempered distribution
`T : 𝓢'(ℝ, ℂ)`, a complex Schwartz kernel `φ : 𝓢(ℝ, ℂ)`, and a multiplier `ψ : ℝ → ℂ`. -/
def complexDistWeakExpectation (T : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) (ψ : ℝ → ℂ) : ℂ :=
  T (SchwartzMap.smulLeftCLM ℂ ψ φ)

theorem complexDistWeakExpectation_def (T : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) (ψ : ℝ → ℂ) :
    complexDistWeakExpectation T φ ψ = T (SchwartzMap.smulLeftCLM ℂ ψ φ) :=
  rfl

@[simp, grind =]
theorem distWeakExpectation_add_left (T₁ T₂ : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (φ : 𝓢(ℝ, ℝ)) (ψ : ℝ → ℝ) :
    distWeakExpectation (T₁ + T₂) φ ψ =
      distWeakExpectation T₁ φ ψ + distWeakExpectation T₂ φ ψ :=
  rfl

@[simp, grind =]
theorem distWeakExpectation_smul_left (c : ℝ) (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (φ : 𝓢(ℝ, ℝ))
    (ψ : ℝ → ℝ) :
    distWeakExpectation (c • T) φ ψ = c * distWeakExpectation T φ ψ :=
  rfl

@[simp, grind =]
theorem distWeakMoment_add_left (T₁ T₂ : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    distWeakMoment (T₁ + T₂) φ j = distWeakMoment T₁ φ j + distWeakMoment T₂ φ j :=
  rfl

@[simp, grind =]
theorem distWeakMoment_smul_left (c : ℝ) (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    distWeakMoment (c • T) φ j = c * distWeakMoment T φ j :=
  rfl

/-- Linearity of `distWeakExpectation` in the observable `ψ` for functions of temperate growth. -/
theorem distWeakExpectation_add_right (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (φ : 𝓢(ℝ, ℝ)) {ψ₁ ψ₂ : ℝ → ℝ}
    (h₁ : ψ₁.HasTemperateGrowth) (h₂ : ψ₂.HasTemperateGrowth) :
    distWeakExpectation T φ (ψ₁ + ψ₂) =
      distWeakExpectation T φ ψ₁ + distWeakExpectation T φ ψ₂ := by
  simp [distWeakExpectation, SchwartzMap.smulLeftCLM_add h₁ h₂]

/-- Scalar-multiplication linearity of `distWeakExpectation` in the observable `ψ` for a function
of temperate growth. -/
theorem distWeakExpectation_smul_right (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (φ : 𝓢(ℝ, ℝ)) (c : ℝ) {ψ : ℝ → ℝ}
    (hψ : ψ.HasTemperateGrowth) :
    distWeakExpectation T φ (c • ψ) = c * distWeakExpectation T φ ψ := by
  simp [distWeakExpectation, SchwartzMap.smulLeftCLM_smul hψ]

/-- Continuity of `distWeakExpectation T · ψ` with respect to the Schwartz kernel `φ ∈ 𝓢(ℝ, ℝ)`. -/
@[fun_prop]
theorem continuous_distWeakExpectation (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (ψ : ℝ → ℝ) :
    Continuous (fun φ : 𝓢(ℝ, ℝ) ↦ distWeakExpectation T φ ψ) :=
  (T.comp (SchwartzMap.smulLeftCLM ℝ ψ)).continuous

/-- Continuity of the `j`-th weak moment `distWeakMoment T · j` with respect to the Schwartz kernel
`φ ∈ 𝓢(ℝ, ℝ)`. -/
@[fun_prop]
theorem continuous_distWeakMoment (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ) (j : ℕ) :
    Continuous (fun φ : 𝓢(ℝ, ℝ) ↦ distWeakMoment T φ j) :=
  continuous_distWeakExpectation T (fun x ↦ x ^ j)

/-- The measure-level weak expectation `𝔼_{P,φ}[ψ] = ∫ ψ(x) φ(x) dP(x)` of an observable `ψ`
under a measure `P` on `ℝ` and a Schwartz kernel `φ : 𝓢(ℝ, ℝ)`. -/
def measureWeakExpectation (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (ψ : ℝ → ℝ) : ℝ :=
  ∫ x, ψ x * φ x ∂P

theorem measureWeakExpectation_def (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (ψ : ℝ → ℝ) :
    measureWeakExpectation P φ ψ = ∫ x, ψ x * φ x ∂P :=
  rfl

/-- The density-level weak expectation `𝔼_{T_f,φ}[ψ] = ∫ ψ(x) φ(x) f(x) dx` of an observable `ψ`
under a density `f : ℝ → ℝ` with respect to Lebesgue measure and a Schwartz kernel `φ`. -/
def densityWeakExpectation (f : ℝ → ℝ) (φ : 𝓢(ℝ, ℝ)) (ψ : ℝ → ℝ) : ℝ :=
  ∫ x, ψ x * φ x * f x

theorem densityWeakExpectation_def (f : ℝ → ℝ) (φ : 𝓢(ℝ, ℝ)) (ψ : ℝ → ℝ) :
    densityWeakExpectation f φ ψ = ∫ x, ψ x * φ x * f x :=
  rfl

/-- The `j`-th measure-level weak moment `{}^{(φ)}m_j(P) = ∫ x^j φ(x) dP(x)`. -/
def weakMoment (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) : ℝ :=
  ∫ x, x ^ j * φ x ∂P

theorem weakMoment_def (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    weakMoment P φ j = ∫ x, x ^ j * φ x ∂P :=
  rfl

/-- The `j`-th density-level weak moment `{}^{(φ)}m_j(f) = ∫ x^j φ(x) f(x) dx`. -/
def densityWeakMoment (f : ℝ → ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) : ℝ :=
  ∫ x, x ^ j * φ x * f x

theorem densityWeakMoment_def (f : ℝ → ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    densityWeakMoment f φ j = ∫ x, x ^ j * φ x * f x :=
  rfl

/-- The weak characteristic function `{}^{(φ)}ϕ(t) = ∫ e^{itx} φ(x) dP(x)` of a measure `P`
probed by a Schwartz kernel `φ`. -/
def weakCharFun (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (t : ℝ) : ℂ :=
  ∫ x, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (φ x : ℂ) ∂P

theorem weakCharFun_def (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (t : ℝ) :
    weakCharFun P φ t = ∫ x, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (φ x : ℂ) ∂P :=
  rfl

/-- The weak cumulant generating function `{}^{(φ)}K(t) = log {}^{(φ)}ϕ(t)`. -/
def weakCgf (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (t : ℝ) : ℂ :=
  Complex.log (weakCharFun P φ t)

theorem weakCgf_def (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (t : ℝ) :
    weakCgf P φ t = Complex.log (weakCharFun P φ t) :=
  rfl

/-- The `j`-th weak cumulant `{}^{(φ)}κ_j = i^{-j} (d^j/dt^j) log {}^{(φ)}ϕ(t)|_{t=0}`. -/
def weakCumulant (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) : ℂ :=
  Complex.I ^ (-(j : ℤ)) * iteratedDeriv j (weakCgf P φ) 0

theorem weakCumulant_def (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    weakCumulant P φ j = Complex.I ^ (-(j : ℤ)) * iteratedDeriv j (weakCgf P φ) 0 :=
  rfl

@[simp, grind =]
theorem weakMoment_eq_measureWeakExpectation (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    weakMoment P φ j = measureWeakExpectation P φ (fun x ↦ x ^ j) :=
  rfl

@[simp, grind =]
theorem densityWeakMoment_eq_densityWeakExpectation (f : ℝ → ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    densityWeakMoment f φ j = densityWeakExpectation f φ (fun x ↦ x ^ j) :=
  rfl

@[simp, grind =]
theorem weakCharFun_zero (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) :
    weakCharFun P φ 0 = (weakMoment P φ 0 : ℂ) := by
  simp only [weakCharFun, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    weakMoment, pow_zero]
  exact integral_complex_ofReal

/-- For a measure `P = volume.withDensity (ENNReal.ofReal ∘ f)` with an a.e. non-negative
a.e.-measurable density `f : ℝ → ℝ`, the measure-level weak expectation agrees with the
density-level weak expectation `∫ ψ(x) φ(x) f(x) dx`. -/
theorem measureWeakExpectation_withDensity_eq_densityWeakExpectation {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f) (φ : 𝓢(ℝ, ℝ)) (ψ : ℝ → ℝ) :
    measureWeakExpectation (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) φ ψ =
      densityWeakExpectation f φ ψ := by
  unfold measureWeakExpectation densityWeakExpectation
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hf_nn.mono fun x hx ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm (f x)]

/-- For a measure `P = volume.withDensity (ENNReal.ofReal ∘ f)` with an a.e. non-negative
a.e.-measurable density `f : ℝ → ℝ`, the measure-level weak moment `weakMoment P φ j` equals
`densityWeakMoment f φ j = ∫ x^j φ(x) f(x) dx`. -/
theorem weakMoment_withDensity_eq_densityWeakMoment {f : ℝ → ℝ}
    (hf : AEMeasurable f volume) (hf_nn : 0 ≤ᵐ[volume] f) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    weakMoment (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) φ j =
      densityWeakMoment f φ j :=
  measureWeakExpectation_withDensity_eq_densityWeakExpectation hf hf_nn φ (fun x ↦ x ^ j)

/-- The regular real tempered distribution `χ ↦ ∫ χ(x) dP(x)` induced by a finite measure `P` on
`ℝ`. -/
def measureToTempered (P : Measure ℝ) [IsFiniteMeasure P] : 𝓢(ℝ, ℝ) →L[ℝ] ℝ :=
  SchwartzMap.integralCLM ℝ P

theorem measureToTempered_def (P : Measure ℝ) [IsFiniteMeasure P] :
    measureToTempered P = SchwartzMap.integralCLM ℝ P :=
  rfl

@[simp, grind =]
theorem measureToTempered_apply (P : Measure ℝ) [IsFiniteMeasure P] (χ : 𝓢(ℝ, ℝ)) :
    measureToTempered P χ = ∫ x, χ x ∂P :=
  rfl

/-- Bridge from distributional to measure-level weak expectations: for any finite measure `P` on `ℝ`
and any observable `ψ` of temperate growth, pairing `measureToTempered P` with `ψ φ` equals
`measureWeakExpectation P φ ψ`. -/
theorem distWeakExpectation_measureToTempered (P : Measure ℝ) [IsFiniteMeasure P] (φ : 𝓢(ℝ, ℝ))
    {ψ : ℝ → ℝ} (hψ : ψ.HasTemperateGrowth) :
    distWeakExpectation (measureToTempered P) φ ψ = measureWeakExpectation P φ ψ := by
  unfold distWeakExpectation measureWeakExpectation
  rw [measureToTempered_apply]
  congr 1
  ext x
  rw [SchwartzMap.smulLeftCLM_apply_apply hψ, smul_eq_mul]

/-- Bridge from distributional to measure-level weak moments: for any finite measure `P` on `ℝ`,
`distWeakMoment (measureToTempered P) φ j = weakMoment P φ j`. -/
@[simp, grind =]
theorem distWeakMoment_measureToTempered (P : Measure ℝ) [IsFiniteMeasure P] (φ : 𝓢(ℝ, ℝ))
    (j : ℕ) :
    distWeakMoment (measureToTempered P) φ j = weakMoment P φ j :=
  distWeakExpectation_measureToTempered P φ (hasTemperateGrowth_pow j)

/-- Pointwise sup-seminorm bound on `|ψ x * φ x|` when `ψ` has temperate growth and
`φ ∈ 𝓢(ℝ, ℝ)`. -/
theorem abs_mul_schwartz_le_seminorm (φ : 𝓢(ℝ, ℝ)) {ψ : ℝ → ℝ} (hψ : ψ.HasTemperateGrowth)
    (x : ℝ) :
    |ψ x * φ x| ≤ SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.smulLeftCLM ℝ ψ φ) := by
  have h := SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.smulLeftCLM ℝ ψ φ) x
  rwa [SchwartzMap.smulLeftCLM_apply_apply hψ, smul_eq_mul, Real.norm_eq_abs] at h

/-- Every observable `ψ * φ` with `ψ.HasTemperateGrowth` and `φ ∈ 𝓢(ℝ, ℝ)` is globally bounded on
`ℝ`. -/
theorem exists_abs_mul_schwartz_le (φ : 𝓢(ℝ, ℝ)) {ψ : ℝ → ℝ} (hψ : ψ.HasTemperateGrowth) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |ψ x * φ x| ≤ C :=
  ⟨SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.smulLeftCLM ℝ ψ φ),
    apply_nonneg _ _, abs_mul_schwartz_le_seminorm φ hψ⟩

/-- Pointwise sup-seminorm bound on the weak-moment integrand `|x ^ j * φ x|`. -/
theorem abs_pow_mul_schwartz_le_seminorm (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (x : ℝ) :
    |x ^ j * φ x| ≤ SchwartzMap.seminorm ℝ 0 0 (schwartzMonomial j φ) :=
  abs_mul_schwartz_le_seminorm φ (hasTemperateGrowth_pow j) x

/-- For every moment order `j : ℕ` and Schwartz kernel `φ ∈ 𝓢(ℝ, ℝ)`, `x ↦ x ^ j * φ x` is globally
bounded on `ℝ`. -/
theorem exists_abs_pow_mul_schwartz_le (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x ^ j * φ x| ≤ C :=
  exists_abs_mul_schwartz_le φ (hasTemperateGrowth_pow j)

/-- Unconditional `L^p(P)` membership of `x ↦ ψ x * φ x` for any finite measure `P` on `ℝ`, any
Schwartz kernel `φ`, and any `ψ` of temperate growth, with no tail or moment assumptions on `P`. -/
theorem memLp_mul_schwartz (P : Measure ℝ) [IsFiniteMeasure P] (φ : 𝓢(ℝ, ℝ)) {ψ : ℝ → ℝ}
    (hψ : ψ.HasTemperateGrowth) (p : ℝ≥0∞) :
    MemLp (fun x ↦ ψ x * φ x) p P := by
  have h : (fun x ↦ ψ x * φ x) = ((SchwartzMap.smulLeftCLM ℝ ψ φ : 𝓢(ℝ, ℝ)) : ℝ → ℝ) := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hψ, smul_eq_mul]
  rw [h]
  exact (SchwartzMap.smulLeftCLM ℝ ψ φ).memLp p P

/-- Unconditional `L^2(P)` membership of `x ↦ ψ x * φ x` for any finite measure `P` on `ℝ` and any
`ψ` of temperate growth. -/
theorem memLp_two_mul_schwartz (P : Measure ℝ) [IsFiniteMeasure P] (φ : 𝓢(ℝ, ℝ)) {ψ : ℝ → ℝ}
    (hψ : ψ.HasTemperateGrowth) :
    MemLp (fun x ↦ ψ x * φ x) 2 P :=
  memLp_mul_schwartz P φ hψ 2

/-- Unconditional `L^1(P)` integrability of `x ↦ ψ x * φ x` for any finite measure `P` on `ℝ` and
any `ψ` of temperate growth. -/
theorem integrable_mul_schwartz (P : Measure ℝ) [IsFiniteMeasure P] (φ : 𝓢(ℝ, ℝ)) {ψ : ℝ → ℝ}
    (hψ : ψ.HasTemperateGrowth) :
    Integrable (fun x ↦ ψ x * φ x) P := by
  have h : (fun x ↦ ψ x * φ x) = ((SchwartzMap.smulLeftCLM ℝ ψ φ : 𝓢(ℝ, ℝ)) : ℝ → ℝ) := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hψ, smul_eq_mul]
  rw [h]
  exact (SchwartzMap.smulLeftCLM ℝ ψ φ).integrable

/-- Unconditional `L^p(P)` membership of the weak-moment function `x ↦ x ^ j * φ x` for any finite
measure `P` on `ℝ`. -/
theorem memLp_pow_mul_schwartz (P : Measure ℝ) [IsFiniteMeasure P] (φ : 𝓢(ℝ, ℝ)) (j : ℕ)
    (p : ℝ≥0∞) :
    MemLp (fun x ↦ x ^ j * φ x) p P :=
  memLp_mul_schwartz P φ (hasTemperateGrowth_pow j) p

/-- Unconditional `L^2(P)` membership of the weak-moment function `x ↦ x ^ j * φ x` for any finite
measure `P` on `ℝ`. -/
theorem memLp_two_pow_mul_schwartz (P : Measure ℝ) [IsFiniteMeasure P] (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    MemLp (fun x ↦ x ^ j * φ x) 2 P :=
  memLp_pow_mul_schwartz P φ j 2

/-- Unconditional `L^1(P)` integrability of the weak-moment function `x ↦ x ^ j * φ x` for any
finite measure `P` on `ℝ`. -/
theorem integrable_pow_mul_schwartz (P : Measure ℝ) [IsFiniteMeasure P] (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    Integrable (fun x ↦ x ^ j * φ x) P :=
  integrable_mul_schwartz P φ (hasTemperateGrowth_pow j)

/-! ### 3. Parametric Weak Models and Three Levels of Identifiability (§2.2) -/

/-- **Level (i) — Structural identifiability**: a parametric family of tempered distributions
`θ ↦ T θ` is structurally identifiable on `Θ_set` if `T` is injective on `Θ_set`. -/
def IsStructurallyIdentifiableOn {Θ : Type*} (T : Θ → (𝓢(ℝ, ℝ) →L[ℝ] ℝ)) (Θ_set : Set Θ) : Prop :=
  Set.InjOn T Θ_set

theorem isStructurallyIdentifiableOn_def {Θ : Type*} (T : Θ → (𝓢(ℝ, ℝ) →L[ℝ] ℝ))
    (Θ_set : Set Θ) :
    IsStructurallyIdentifiableOn T Θ_set = Set.InjOn T Θ_set :=
  rfl

@[simp, grind =]
theorem isStructurallyIdentifiableOn_iff {Θ : Type*} (T : Θ → (𝓢(ℝ, ℝ) →L[ℝ] ℝ))
    (Θ_set : Set Θ) :
    IsStructurallyIdentifiableOn T Θ_set ↔ Set.InjOn T Θ_set :=
  Iff.rfl

/-- **Level (ii) — Full weak-moment-sequence identifiability**: a parametric weak model
`{(T_θ, φ)}_{θ ∈ Θ_set}` is identifiable from the full weak moment sequence if the map
`θ ↦ (j ↦ distWeakMoment (T θ) φ j)` is injective on `Θ_set`. -/
def IsWeakMomentSeqIdentifiableOn {Θ : Type*} (T : Θ → (𝓢(ℝ, ℝ) →L[ℝ] ℝ)) (φ : 𝓢(ℝ, ℝ))
    (Θ_set : Set Θ) : Prop :=
  Set.InjOn (fun θ (j : ℕ) ↦ distWeakMoment (T θ) φ j) Θ_set

theorem isWeakMomentSeqIdentifiableOn_def {Θ : Type*} (T : Θ → (𝓢(ℝ, ℝ) →L[ℝ] ℝ)) (φ : 𝓢(ℝ, ℝ))
    (Θ_set : Set Θ) :
    IsWeakMomentSeqIdentifiableOn T φ Θ_set =
      Set.InjOn (fun θ (j : ℕ) ↦ distWeakMoment (T θ) φ j) Θ_set :=
  rfl

@[simp, grind =]
theorem isWeakMomentSeqIdentifiableOn_iff {Θ : Type*} (T : Θ → (𝓢(ℝ, ℝ) →L[ℝ] ℝ)) (φ : 𝓢(ℝ, ℝ))
    (Θ_set : Set Θ) :
    IsWeakMomentSeqIdentifiableOn T φ Θ_set ↔
      Set.InjOn (fun θ (j : ℕ) ↦ distWeakMoment (T θ) φ j) Θ_set :=
  Iff.rfl

/-- **Level (iii) — Finite-moment / estimating-equation identifiability**: a finite or indexed
moment map `m : Θ → ι → ℝ` identifies the parameter on `Θ_set` if `m` is injective on `Θ_set`. -/
def IsFiniteWeakMomentIdentifiableOn {Θ ι : Type*} (m : Θ → ι → ℝ) (Θ_set : Set Θ) : Prop :=
  Set.InjOn m Θ_set

theorem isFiniteWeakMomentIdentifiableOn_def {Θ ι : Type*} (m : Θ → ι → ℝ) (Θ_set : Set Θ) :
    IsFiniteWeakMomentIdentifiableOn m Θ_set = Set.InjOn m Θ_set :=
  rfl

@[simp, grind =]
theorem isFiniteWeakMomentIdentifiableOn_iff {Θ ι : Type*} (m : Θ → ι → ℝ) (Θ_set : Set Θ) :
    IsFiniteWeakMomentIdentifiableOn m Θ_set ↔ Set.InjOn m Θ_set :=
  Iff.rfl

/-- **Level (iii) — Local Jacobian identifiability**: the weak moment Jacobian matrix
`G : Matrix ι (Fin p) ℝ` satisfies the local full-column-rank identifiability condition if
`G.mulVec` is injective. -/
def IsLocallyIdentifiableJacobian {ι : Type*} {p : ℕ}
    (G : Matrix ι (Fin p) ℝ) : Prop :=
  Function.Injective G.mulVec

theorem isLocallyIdentifiableJacobian_def {ι : Type*} {p : ℕ}
    (G : Matrix ι (Fin p) ℝ) :
    IsLocallyIdentifiableJacobian G = Function.Injective G.mulVec :=
  rfl

@[simp, grind =]
theorem isLocallyIdentifiableJacobian_iff {ι : Type*} {p : ℕ}
    (G : Matrix ι (Fin p) ℝ) :
    IsLocallyIdentifiableJacobian G ↔ Function.Injective G.mulVec :=
  Iff.rfl

/-- Identifiability from a chosen subcollection of weak moments `i ↦ j i` (Level iii) implies
identifiability from the full weak moment sequence (Level ii). -/
theorem IsFiniteWeakMomentIdentifiableOn.isWeakMomentSeqIdentifiableOn {Θ ι : Type*}
    {T : Θ → (𝓢(ℝ, ℝ) →L[ℝ] ℝ)} {φ : 𝓢(ℝ, ℝ)} {j : ι → ℕ} {Θ_set : Set Θ}
    (h : IsFiniteWeakMomentIdentifiableOn (fun θ i ↦ distWeakMoment (T θ) φ (j i)) Θ_set) :
    IsWeakMomentSeqIdentifiableOn T φ Θ_set := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  exact h hθ₁ hθ₂ (funext fun i ↦ congr_fun heq (j i))

/-- Identifiability from the full weak moment sequence (Level ii) implies structural
identifiability of the distributional family `{T_θ}` (Level i). -/
theorem IsWeakMomentSeqIdentifiableOn.isStructurallyIdentifiableOn {Θ : Type*}
    {T : Θ → (𝓢(ℝ, ℝ) →L[ℝ] ℝ)} {φ : 𝓢(ℝ, ℝ)} {Θ_set : Set Θ}
    (h : IsWeakMomentSeqIdentifiableOn T φ Θ_set) :
    IsStructurallyIdentifiableOn T Θ_set := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  exact h hθ₁ hθ₂ (funext fun j ↦ by simp [heq])

/-- Identifiability from a chosen subcollection of weak moments (Level iii) implies structural
identifiability of `{T_θ}` (Level i). -/
theorem IsFiniteWeakMomentIdentifiableOn.isStructurallyIdentifiableOn {Θ ι : Type*}
    {T : Θ → (𝓢(ℝ, ℝ) →L[ℝ] ℝ)} {φ : 𝓢(ℝ, ℝ)} {j : ι → ℕ} {Θ_set : Set Θ}
    (h : IsFiniteWeakMomentIdentifiableOn (fun θ i ↦ distWeakMoment (T θ) φ (j i)) Θ_set) :
    IsStructurallyIdentifiableOn T Θ_set :=
  h.isWeakMomentSeqIdentifiableOn.isStructurallyIdentifiableOn

/-- Conversely, when the kernel `φ` is moment-determining on `{T_θ}_{θ ∈ Θ_set}`, structural
identifiability (Level i) implies full weak-moment-sequence identifiability (Level ii). -/
theorem IsStructurallyIdentifiableOn.isWeakMomentSeqIdentifiableOn {Θ : Type*}
    {T : Θ → (𝓢(ℝ, ℝ) →L[ℝ] ℝ)} {φ : 𝓢(ℝ, ℝ)} {Θ_set : Set Θ}
    (h : IsStructurallyIdentifiableOn T Θ_set)
    (hdet : ∀ θ₁ ∈ Θ_set, ∀ θ₂ ∈ Θ_set,
      (∀ j, distWeakMoment (T θ₁) φ j = distWeakMoment (T θ₂) φ j) → T θ₁ = T θ₂) :
    IsWeakMomentSeqIdentifiableOn T φ Θ_set := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  exact h hθ₁ hθ₂ (hdet θ₁ hθ₁ θ₂ hθ₂ (congr_fun heq))

/-- Equivalence between structural identifiability (Level i) and full weak-moment-sequence
identifiability (Level ii) under weak-moment determinacy of the kernel `φ`. -/
theorem isStructurallyIdentifiableOn_iff_isWeakMomentSeqIdentifiableOn {Θ : Type*}
    {T : Θ → (𝓢(ℝ, ℝ) →L[ℝ] ℝ)} {φ : 𝓢(ℝ, ℝ)} {Θ_set : Set Θ}
    (hdet : ∀ θ₁ ∈ Θ_set, ∀ θ₂ ∈ Θ_set,
      (∀ j, distWeakMoment (T θ₁) φ j = distWeakMoment (T θ₂) φ j) → T θ₁ = T θ₂) :
    IsStructurallyIdentifiableOn T Θ_set ↔ IsWeakMomentSeqIdentifiableOn T φ Θ_set :=
  ⟨fun h ↦ h.isWeakMomentSeqIdentifiableOn hdet, fun h ↦ h.isStructurallyIdentifiableOn⟩

/-! ### 4. Empirical Weak Expectations, SLLN, and CLT (§2.3) -/

/-- The empirical weak expectation
`𝔼̂_n^{(φ)}[ψ] = n⁻¹ ∑_{i=0}^{n-1} ψ(X_i) φ(X_i)`. -/
def empWeakExpectation (φ : 𝓢(ℝ, ℝ)) (ψ : ℝ → ℝ) (n : ℕ) (X : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (X i) * φ (X i)

theorem empWeakExpectation_def (φ : 𝓢(ℝ, ℝ)) (ψ : ℝ → ℝ) (n : ℕ) (X : ℕ → ℝ) :
    empWeakExpectation φ ψ n X = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (X i) * φ (X i) :=
  rfl

/-- The `j`-th empirical weak moment
`m̂_j^{(φ)} = n⁻¹ ∑_{i=0}^{n-1} X_i^j φ(X_i)`. -/
def empWeakMoment (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (n : ℕ) (X : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ^ j * φ (X i)

theorem empWeakMoment_def (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (n : ℕ) (X : ℕ → ℝ) :
    empWeakMoment φ j n X = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ^ j * φ (X i) :=
  rfl

/-- The empirical weak characteristic function
`ϕ̂_n^{(φ)}(t) = n⁻¹ ∑_{i=0}^{n-1} e^{itX_i} φ(X_i)`. -/
def empWeakCharFun (φ : 𝓢(ℝ, ℝ)) (t : ℝ) (n : ℕ) (X : ℕ → ℝ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i ∈ Finset.range n,
    Complex.exp (Complex.I * (t : ℂ) * (X i : ℂ)) * (φ (X i) : ℂ)

theorem empWeakCharFun_def (φ : 𝓢(ℝ, ℝ)) (t : ℝ) (n : ℕ) (X : ℕ → ℝ) :
    empWeakCharFun φ t n X =
      (n : ℂ)⁻¹ * ∑ i ∈ Finset.range n,
        Complex.exp (Complex.I * (t : ℂ) * (X i : ℂ)) * (φ (X i) : ℂ) :=
  rfl

@[simp, grind =]
theorem empWeakMoment_eq_empWeakExpectation (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (n : ℕ) (X : ℕ → ℝ) :
    empWeakMoment φ j n X = empWeakExpectation φ (fun x ↦ x ^ j) n X :=
  rfl

private lemma continuous_mul_schwartz (φ : 𝓢(ℝ, ℝ)) {ψ : ℝ → ℝ} (hψ : ψ.HasTemperateGrowth) :
    Continuous (fun x : ℝ ↦ ψ x * φ x) := by
  have h : (fun x : ℝ ↦ ψ x * φ x) = (SchwartzMap.smulLeftCLM ℝ ψ φ : ℝ → ℝ) := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hψ, smul_eq_mul]
  rw [h]
  exact (SchwartzMap.smulLeftCLM ℝ ψ φ).continuous

private lemma hasLaw_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure ℝ} {Y : Ω → ℝ} (hY : HasLaw Y P μ) :
    IsProbabilityMeasure P :=
  ⟨by rw [← hY.map_eq, Measure.map_apply_of_aemeasurable hY.aemeasurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma hasLaw_integrable_mul_schwartz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure ℝ} {Y : Ω → ℝ} (hY : HasLaw Y P μ) (φ : 𝓢(ℝ, ℝ))
    {ψ : ℝ → ℝ} (hψ : ψ.HasTemperateGrowth) :
    Integrable (fun ω ↦ ψ (Y ω) * φ (Y ω)) μ := by
  have : IsProbabilityMeasure P := hasLaw_isProbabilityMeasure hY
  exact hY.integrable_comp (integrable_mul_schwartz P φ hψ)

private lemma hasLaw_memLp_two_mul_schwartz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure ℝ} {Y : Ω → ℝ} (hY : HasLaw Y P μ) (φ : 𝓢(ℝ, ℝ))
    {ψ : ℝ → ℝ} (hψ : ψ.HasTemperateGrowth) :
    MemLp (fun ω ↦ ψ (Y ω) * φ (Y ω)) 2 μ := by
  have : IsProbabilityMeasure P := hasLaw_isProbabilityMeasure hY
  have hmap : MemLp (fun x ↦ ψ x * φ x) 2 (μ.map Y) := hY.map_eq ▸ memLp_two_mul_schwartz P φ hψ
  exact (memLp_map_measure_iff (continuous_mul_schwartz φ hψ).aestronglyMeasurable
    hY.aemeasurable).mp hmap

private lemma hasLaw_integral_mul_schwartz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Measure ℝ} {Y : Ω → ℝ} (hY : HasLaw Y P μ) (φ : 𝓢(ℝ, ℝ)) {ψ : ℝ → ℝ}
    (hψ : ψ.HasTemperateGrowth) :
    ∫ ω, ψ (Y ω) * φ (Y ω) ∂μ = measureWeakExpectation P φ ψ := by
  rw [measureWeakExpectation,
    ← hY.integral_comp (continuous_mul_schwartz φ hψ).aestronglyMeasurable]
  rfl

/-- **Unbiasedness of the empirical weak expectation**: for identically distributed observations
`X_0, …, X_{n-1}` (`1 ≤ n`) with common law `P` and any observable `ψ` of temperate growth,
`𝔼[𝔼̂_n^{(φ)}[ψ]] = 𝔼_{P,φ}[ψ]`. -/
theorem integral_empWeakExpectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure ℝ} {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) P μ)
    (φ : 𝓢(ℝ, ℝ)) {ψ : ℝ → ℝ} (hψ : ψ.HasTemperateGrowth) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, empWeakExpectation φ ψ n (fun i ↦ X i ω) ∂μ = measureWeakExpectation P φ ψ := by
  unfold empWeakExpectation
  rw [integral_const_mul, integral_finsetSum (Finset.range n)
    (fun i _ ↦ hasLaw_integrable_mul_schwartz (hX i) φ hψ)]
  have hsum : (∑ i ∈ Finset.range n, ∫ ω, ψ (X i ω) * φ (X i ω) ∂μ) =
      (n : ℝ) * measureWeakExpectation P φ ψ := by
    simp [hasLaw_integral_mul_schwartz (hX _) φ hψ]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, inv_mul_cancel_left₀ hn0]

/-- **Unbiasedness of empirical weak moments**: for identically distributed observations with law
`P` and `1 ≤ n`, `𝔼[m̂_j^{(φ)}] = {}^{(φ)}m_j(P)`. -/
theorem integral_empWeakMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure ℝ} {X : ℕ → Ω → ℝ} (hX : ∀ i, HasLaw (X i) P μ)
    (φ : 𝓢(ℝ, ℝ)) (j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, empWeakMoment φ j n (fun i ↦ X i ω) ∂μ = weakMoment P φ j :=
  integral_empWeakExpectation hX φ (hasTemperateGrowth_pow j) hn

/-- **Single-observation weak variance identity** (Section 2.3, line 344): for any probability
measure `P` on `ℝ`, Schwartz kernel `φ`, and observable `ψ` of temperate growth,
`Var_P(ψ φ) = 𝔼_{P,φ^2}[ψ^2] - (𝔼_{P,φ}[ψ])^2`. -/
theorem variance_mul_schwartz_eq (P : Measure ℝ) [IsProbabilityMeasure P] (φ : 𝓢(ℝ, ℝ))
    {ψ : ℝ → ℝ} (hψ : ψ.HasTemperateGrowth) :
    Var[fun x ↦ ψ x * φ x; P] =
      measureWeakExpectation P (schwartzSq φ) (fun x ↦ ψ x ^ 2) -
        (measureWeakExpectation P φ ψ) ^ 2 := by
  rw [variance_eq_sub (memLp_two_mul_schwartz P φ hψ)]
  congr 1
  unfold measureWeakExpectation
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.pow_apply]
  rw [schwartzSq_apply, mul_pow]

/-- Integral form of the single-observation weak variance identity (Section 2.3, line 344):
`∫ (ψ(x) φ(x) - 𝔼_{P,φ}[ψ])^2 dP(x) = 𝔼_{P,φ^2}[ψ^2] - (𝔼_{P,φ}[ψ])^2`. -/
theorem integral_sq_sub_measureWeakExpectation (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ : 𝓢(ℝ, ℝ)) {ψ : ℝ → ℝ} (hψ : ψ.HasTemperateGrowth) :
    ∫ x, (ψ x * φ x - measureWeakExpectation P φ ψ) ^ 2 ∂P =
      measureWeakExpectation P (schwartzSq φ) (fun x ↦ ψ x ^ 2) -
        (measureWeakExpectation P φ ψ) ^ 2 := by
  rw [← variance_mul_schwartz_eq P φ hψ,
    variance_eq_integral (continuous_mul_schwartz φ hψ).aemeasurable]
  rfl

/-- Cauchy–Schwarz non-negativity of the weak variance:
`0 ≤ 𝔼_{P,φ^2}[ψ^2] - (𝔼_{P,φ}[ψ])^2` for any probability measure `P` and `ψ` of temperate
growth. -/
theorem sub_sq_measureWeakExpectation_nonneg (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ : 𝓢(ℝ, ℝ)) {ψ : ℝ → ℝ} (hψ : ψ.HasTemperateGrowth) :
    0 ≤ measureWeakExpectation P (schwartzSq φ) (fun x ↦ ψ x ^ 2) -
      (measureWeakExpectation P φ ψ) ^ 2 := by
  rw [← variance_mul_schwartz_eq P φ hψ]
  exact variance_nonneg _ _

/-- **Finite-sample empirical weak variance**: for i.i.d. observations `X_0, …, X_{n-1}` (`1 ≤ n`)
with common law `P` and any observable `ψ` of temperate growth,
`𝔼[(𝔼̂_n^{(φ)}[ψ] - 𝔼_{P,φ}[ψ])^2] = n⁻¹ (𝔼_{P,φ^2}[ψ^2] - (𝔼_{P,φ}[ψ])^2)`. -/
theorem integral_empWeakExpectation_sub_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) P μ) (φ : 𝓢(ℝ, ℝ)) {ψ : ℝ → ℝ} (hψ : ψ.HasTemperateGrowth)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (empWeakExpectation φ ψ n (fun i ↦ X i ω) - measureWeakExpectation P φ ψ) ^ 2 ∂μ =
      (n : ℝ)⁻¹ * (measureWeakExpectation P (schwartzSq φ) (fun x ↦ ψ x ^ 2) -
        (measureWeakExpectation P φ ψ) ^ 2) := by
  have : IsProbabilityMeasure P := hasLaw_isProbabilityMeasure (hX 0)
  let Y : ℕ → Ω → ℝ := fun i ω ↦ ψ (X i ω) * φ (X i ω)
  have hY_meas : Measurable (fun x : ℝ ↦ ψ x * φ x) := (continuous_mul_schwartz φ hψ).measurable
  have hY_indep : iIndepFun Y μ := hindep.comp (fun _ x ↦ ψ x * φ x) (fun _ ↦ hY_meas)
  have hY_Lp (i : ℕ) : MemLp (Y i) 2 μ := hasLaw_memLp_two_mul_schwartz (hX i) φ hψ
  have hY_var (i : ℕ) :
      Var[Y i; μ] = measureWeakExpectation P (schwartzSq φ) (fun x ↦ ψ x ^ 2) -
        (measureWeakExpectation P φ ψ) ^ 2 := by
    have hmap : Var[fun x ↦ ψ x * φ x; μ.map (X i)] = Var[Y i; μ] :=
      variance_map hY_meas.aemeasurable (hX i).aemeasurable
    rw [← hmap, (hX i).map_eq, variance_mul_schwartz_eq P φ hψ]
  have hemp_aem : AEMeasurable (fun ω ↦ empWeakExpectation φ ψ n (fun i ↦ X i ω)) μ := by
    unfold empWeakExpectation
    exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hY_Lp i).aemeasurable).const_mul _
  have hmean := integral_empWeakExpectation hX φ hψ hn
  have h_lhs :
      ∫ ω, (empWeakExpectation φ ψ n (fun i ↦ X i ω) - measureWeakExpectation P φ ψ) ^ 2 ∂μ =
        Var[fun ω ↦ empWeakExpectation φ ψ n (fun i ↦ X i ω); μ] := by
    rw [variance_eq_integral hemp_aem, hmean]
  rw [h_lhs]
  have hemp_eq : (fun ω ↦ empWeakExpectation φ ψ n (fun i ↦ X i ω)) =
      fun ω ↦ (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Y i) ω := by
    ext ω
    simp [empWeakExpectation, Y]
  rw [hemp_eq, variance_const_mul,
    IndepFun.variance_sum (fun i _ ↦ hY_Lp i)
      (fun i _ j _ hij ↦ hY_indep.indepFun hij)]
  simp only [hY_var, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inv_pow, sq, inv_mul_eq_div, mul_div_mul_left _ _ hn0, ← inv_mul_eq_div]

/-- **Strong Law of Large Numbers for empirical weak expectations** (Section 2.3, line 342): for
i.i.d. observations `X_0, X_1, …` with common law `P`, any Schwartz kernel `φ`, and any observable
`ψ` of temperate growth, `𝔼̂_n^{(φ)}[ψ] → 𝔼_{P,φ}[ψ]` almost surely as `n → ∞`, with no moment or
tail assumptions on `P`. -/
theorem ae_tendsto_empWeakExpectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) P μ) (φ : 𝓢(ℝ, ℝ)) {ψ : ℝ → ℝ} (hψ : ψ.HasTemperateGrowth) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empWeakExpectation φ ψ n (fun i ↦ X i ω))
      atTop (𝓝 (measureWeakExpectation P φ ψ)) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ ψ (X i ω) * φ (X i ω)
  have hY_meas : Measurable (fun x : ℝ ↦ ψ x * φ x) := (continuous_mul_schwartz φ hψ).measurable
  have hY_indep : iIndepFun Y μ := hindep.comp (fun _ x ↦ ψ x * φ x) (fun _ ↦ hY_meas)
  have hY_ident (i : ℕ) : IdentDistrib (Y i) (Y 0) μ μ :=
    ((hX i).identDistrib (hX 0)).comp hY_meas
  have hY_int : Integrable (Y 0) μ := hasLaw_integrable_mul_schwartz (hX 0) φ hψ
  have hY_mean : ∫ ω, Y 0 ω ∂μ = measureWeakExpectation P φ ψ :=
    hasLaw_integral_mul_schwartz (hX 0) φ hψ
  simpa only [empWeakExpectation, Y, smul_eq_mul, hY_mean] using
    strong_law_ae Y hY_int (fun i j hij ↦ hY_indep.indepFun hij) hY_ident

/-- **Strong Law of Large Numbers for empirical weak moments** (Section 2.3, line 342): for i.i.d.
observations `X_0, X_1, …` with common law `P`, every empirical weak moment `m̂_j^{(φ)}` converges
almost surely to `{}^{(φ)}m_j(P)` as `n → ∞`. -/
theorem ae_tendsto_empWeakMoment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure ℝ} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) P μ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ empWeakMoment φ j n (fun i ↦ X i ω))
      atTop (𝓝 (weakMoment P φ j)) :=
  ae_tendsto_empWeakExpectation hindep hX φ (hasTemperateGrowth_pow j)

/-- **Central Limit Theorem for empirical weak expectations** (Section 2.3, line 343): for i.i.d.
observations `X_0, X_1, …` with common law `P`, any Schwartz kernel `φ`, and any observable `ψ` of
temperate growth, `√n (𝔼̂_n^{(φ)}[ψ] - 𝔼_{P,φ}[ψ])` converges in distribution to
`𝒩(0, 𝔼_{P,φ^2}[ψ^2] - (𝔼_{P,φ}[ψ])^2)`. -/
theorem tendstoInDistribution_sqrt_mul_empWeakExpectation_sub
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {P : Measure ℝ} {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ)
    (φ : 𝓢(ℝ, ℝ)) {ψ : ℝ → ℝ} (hψ : ψ.HasTemperateGrowth)
    (hZ : HasLaw Z (gaussianReal 0
      (measureWeakExpectation P (schwartzSq φ) (fun x ↦ ψ x ^ 2) -
        (measureWeakExpectation P φ ψ) ^ 2).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (empWeakExpectation φ ψ n (fun i ↦ X i ω) - measureWeakExpectation P φ ψ))
      atTop Z (fun _ ↦ μ) μ' := by
  have : IsProbabilityMeasure P := hasLaw_isProbabilityMeasure (hX 0)
  let Y : ℕ → Ω → ℝ := fun i ω ↦ ψ (X i ω) * φ (X i ω)
  have hY_meas : Measurable (fun x : ℝ ↦ ψ x * φ x) := (continuous_mul_schwartz φ hψ).measurable
  have hY_indep : iIndepFun Y μ := hindep.comp (fun _ x ↦ ψ x * φ x) (fun _ ↦ hY_meas)
  have hY_ident (i : ℕ) : IdentDistrib (Y i) (Y 0) μ μ :=
    ((hX i).identDistrib (hX 0)).comp hY_meas
  have hY_Lp : MemLp (Y 0) 2 μ := hasLaw_memLp_two_mul_schwartz (hX 0) φ hψ
  have hY_mean : ∫ ω, Y 0 ω ∂μ = measureWeakExpectation P φ ψ :=
    hasLaw_integral_mul_schwartz (hX 0) φ hψ
  have hY_var : Var[Y 0; μ] =
      measureWeakExpectation P (schwartzSq φ) (fun x ↦ ψ x ^ 2) -
        (measureWeakExpectation P φ ψ) ^ 2 := by
    have hmap : Var[fun x ↦ ψ x * φ x; μ.map (X 0)] = Var[Y 0; μ] :=
      variance_map hY_meas.aemeasurable (hX 0).aemeasurable
    rw [← hmap, (hX 0).map_eq, variance_mul_schwartz_eq P φ hψ]
  have hZ' : HasLaw Z (gaussianReal 0 Var[Y 0; μ].toNNReal) μ' := by rwa [hY_var]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hZ' hY_Lp hY_indep hY_ident
  have h_eq : (fun (n : ℕ) ω ↦ √(n : ℝ) *
      (empWeakExpectation φ ψ n (fun i ↦ X i ω) - measureWeakExpectation P φ ψ)) =
      fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) * μ[Y 0]) := by
    ext n ω
    rw [hY_mean]
    unfold empWeakExpectation
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have h1 : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
        apply mul_right_cancel₀ hn_pos.ne'
        calc √(n : ℝ) * (n : ℝ)⁻¹ * (n : ℝ)
            = √(n : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ)) := mul_assoc _ _ _
          _ = √(n : ℝ) := by rw [inv_mul_cancel₀ hn_pos.ne', mul_one]
          _ = ((√(n : ℝ))⁻¹ * √(n : ℝ)) * √(n : ℝ) := by
              rw [inv_mul_cancel₀ hsqrt_ne, one_mul]
          _ = (√(n : ℝ))⁻¹ * (n : ℝ) := by
              rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]
      have h2 : √(n : ℝ) = (√(n : ℝ))⁻¹ * (n : ℝ) := by
        rw [← h1, mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]
      rw [mul_sub, ← mul_assoc, h1, mul_sub]
      congr 1
      rw [← mul_assoc, ← h2]
  rwa [h_eq]

/-- **Central Limit Theorem for empirical weak moments** (Section 2.3, line 343): for i.i.d.
observations `X_0, X_1, …` with common law `P`, `√n (m̂_j^{(φ)} - {}^{(φ)}m_j(P))` converges in
distribution to `𝒩(0, {}^{(φ^2)}m_{2j}(P) - ({}^{(φ)}m_j(P))^2)`. -/
theorem tendstoInDistribution_sqrt_mul_empWeakMoment_sub
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {P : Measure ℝ} {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) P μ)
    (φ : 𝓢(ℝ, ℝ)) (j : ℕ)
    (hZ : HasLaw Z (gaussianReal 0
      (weakMoment P (schwartzSq φ) (2 * j) - (weakMoment P φ j) ^ 2).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (empWeakMoment φ j n (fun i ↦ X i ω) - weakMoment P φ j))
      atTop Z (fun _ ↦ μ) μ' := by
  have h2j : weakMoment P (schwartzSq φ) (2 * j) =
      measureWeakExpectation P (schwartzSq φ) (fun x ↦ (x ^ j) ^ 2) := by
    unfold weakMoment measureWeakExpectation
    congr 1
    ext x
    rw [mul_comm 2 j, pow_mul]
  rw [h2j, weakMoment_eq_measureWeakExpectation] at hZ
  exact tendstoInDistribution_sqrt_mul_empWeakExpectation_sub hindep hX φ
    (hasTemperateGrowth_pow j) hZ

/-! ### 5. Approximation and Observational Resolution (§2.4) -/

/-- **Stability of weak expectations under kernel convergence** (Section 2.4, lines 367–376): if
`φ_seq → φ` in the Schwartz topology of `𝓢(ℝ, ℝ)`, then
`⟨T, ψ φ_seq⟩ → ⟨T, ψ φ⟩`. -/
theorem tendsto_distWeakExpectation {ι : Type*} {l : Filter ι} (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ)
    {φ_seq : ι → 𝓢(ℝ, ℝ)} {φ : 𝓢(ℝ, ℝ)} (hφ : Tendsto φ_seq l (𝓝 φ)) (ψ : ℝ → ℝ) :
    Tendsto (fun k ↦ distWeakExpectation T (φ_seq k) ψ) l (𝓝 (distWeakExpectation T φ ψ)) :=
  ((continuous_distWeakExpectation T ψ).tendsto φ).comp hφ

/-- **Stability of weak moments under kernel convergence** (Section 2.4, lines 367–376): if
`φ_seq → φ` in `𝓢(ℝ, ℝ)`, then `distWeakMoment T (φ_seq k) j → distWeakMoment T φ j`. -/
theorem tendsto_distWeakMoment {ι : Type*} {l : Filter ι} (T : 𝓢(ℝ, ℝ) →L[ℝ] ℝ)
    {φ_seq : ι → 𝓢(ℝ, ℝ)} {φ : 𝓢(ℝ, ℝ)} (hφ : Tendsto φ_seq l (𝓝 φ)) (j : ℕ) :
    Tendsto (fun k ↦ distWeakMoment T (φ_seq k) j) l (𝓝 (distWeakMoment T φ j)) :=
  tendsto_distWeakExpectation T hφ (fun x ↦ x ^ j)

/-- The approximate-identity kernel `ρ_ε(x) = ε⁻¹ ρ((x - x₀) / ε)` centered at `x₀ : ℝ` at
resolution scale `ε : ℝ` (Section 2.4, line 380). -/
def approxIdentityKernel (ρ : 𝓢(ℝ, ℝ)) (x₀ ε : ℝ) (x : ℝ) : ℝ :=
  ε⁻¹ * ρ ((x - x₀) / ε)

theorem approxIdentityKernel_def (ρ : 𝓢(ℝ, ℝ)) (x₀ ε x : ℝ) :
    approxIdentityKernel ρ x₀ ε x = ε⁻¹ * ρ ((x - x₀) / ε) :=
  rfl

@[simp, grind =]
theorem approxIdentityKernel_apply (ρ : 𝓢(ℝ, ℝ)) (x₀ ε x : ℝ) :
    approxIdentityKernel ρ x₀ ε x = ε⁻¹ * ρ ((x - x₀) / ε) :=
  rfl

/-- Change-of-variables formula `x = x₀ + ε u` for the approximate-identity pairing: for `ε > 0`,
`∫ g(x) ρ_ε(x) dx = ∫ g(x₀ + ε u) ρ(u) du`. -/
theorem integral_mul_approxIdentityKernel_eq (ρ : 𝓢(ℝ, ℝ)) (g : ℝ → ℝ) (x₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∫ x, g x * approxIdentityKernel ρ x₀ ε x = ∫ u, g (x₀ + ε * u) * ρ u := by
  let F : ℝ → ℝ := fun y ↦ g (x₀ + y) * ρ (y / ε)
  let e : ℝ ≃ₜ ℝ := Homeomorph.smul (Units.mk0 ε hε.ne')
  have hmap := e.isClosedEmbedding.integral_map F (μ := volume)
  rw [show (e : ℝ → ℝ) = (ε • ·) from rfl,
    Measure.map_addHaar_smul (volume : Measure ℝ) hε.ne'] at hmap
  simp only [Module.finrank_self, pow_one, abs_inv, abs_of_pos hε, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hε.le), smul_eq_mul, ← integral_const_mul] at hmap
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun y : ℝ ↦ ε⁻¹ * F y) (-x₀)
  have hshift_eq : (fun x : ℝ ↦ ε⁻¹ * (g x * ρ ((x - x₀) / ε))) =
      fun x : ℝ ↦ ε⁻¹ * F (x + -x₀) := by
    ext x
    dsimp only [F]
    rw [add_neg_cancel_comm_assoc, ← sub_eq_add_neg]
  calc ∫ x, g x * approxIdentityKernel ρ x₀ ε x
      = ∫ x, ε⁻¹ * (g x * ρ ((x - x₀) / ε)) := by
        congr 1; ext x; unfold approxIdentityKernel; ring
    _ = ∫ y, ε⁻¹ * F y := by rw [hshift_eq, hshift]
    _ = ∫ u, F (e u) := hmap
    _ = ∫ u, g (x₀ + ε * u) * ρ u := by
        congr 1; ext u
        change g (x₀ + ε * u) * ρ ((ε * u) / ε) = g (x₀ + ε * u) * ρ u
        rw [mul_div_cancel_left₀ u hε.ne']

/-- **Concentration of weak expectations as `ε → 0⁺`** (Section 2.4, lines 378–384): for an
approximate identity `ρ_ε(x) = ε⁻¹ ρ((x - x₀) / ε)` with `ρ ∈ 𝓢(ℝ, ℝ)` and `∫ ρ(u) du = 1`, if
`g : ℝ → ℝ` (representing the weighted density `ψ f`) is measurable, globally bounded, and
continuous at `x₀`, then `∫ g(x) ρ_ε(x) dx → g(x₀)` as `ε → 0⁺`. -/
theorem tendsto_integral_mul_approxIdentityKernel (ρ : 𝓢(ℝ, ℝ)) (hρ : ∫ u, ρ u = 1)
    {g : ℝ → ℝ} {x₀ : ℝ} (hg_meas : Measurable g) (hg_bdd : ∃ M : ℝ, ∀ x : ℝ, |g x| ≤ M)
    (hg_cont : ContinuousAt g x₀) :
    Tendsto (fun ε : ℝ ↦ ∫ x, g x * approxIdentityKernel ρ x₀ ε x) (𝓝[>] 0) (𝓝 (g x₀)) := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  have h_congr : (fun ε : ℝ ↦ ∫ x, g x * approxIdentityKernel ρ x₀ ε x) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ∫ u, g (x₀ + ε * u) * ρ u := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact integral_mul_approxIdentityKernel_eq ρ g x₀ hε
  rw [tendsto_congr' h_congr]
  have h_lim : g x₀ = ∫ u, g x₀ * ρ u := by
    rw [integral_const_mul, hρ, mul_one]
  rw [h_lim]
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ M * ‖ρ u‖) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε ↦ ?_
    exact ((hg_meas.comp (measurable_const.add (measurable_const.mul measurable_id))).mul
      ρ.continuous.measurable).aestronglyMeasurable
  · refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (ρ u)]
    exact mul_le_mul_of_nonneg_right (hM (x₀ + ε * u)) (norm_nonneg _)
  · exact ρ.integrable.norm.const_mul M
  · refine Eventually.of_forall fun u ↦ ?_
    have h_inner : Tendsto (fun ε : ℝ ↦ x₀ + ε * u) (𝓝[>] 0) (𝓝 x₀) := by
      have h0 : Tendsto (fun ε : ℝ ↦ x₀ + ε * u) (𝓝 0) (𝓝 (x₀ + 0 * u)) :=
        tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
      rw [zero_mul, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    exact (hg_cont.tendsto.comp h_inner).mul tendsto_const_nhds

/-- **Recovery of the classical expectation as `σ → ∞`** (Section 2.4, lines 386–402): for the
Gaussian kernel `φ_σ(x) = exp(-x^2 / (2σ^2))` and any `P`-integrable observable `ψ : ℝ → ℝ`,
`∫ ψ(x) φ_σ(x) dP(x) → ∫ ψ(x) dP(x)` as `σ → ∞`. -/
theorem tendsto_integral_mul_gaussianKernelFun_atTop (P : Measure ℝ) {ψ : ℝ → ℝ}
    (hψ : Integrable ψ P) :
    Tendsto (fun σ : ℝ ↦ ∫ x, ψ x * gaussianKernelFun σ x ∂P) atTop (𝓝 (∫ x, ψ x ∂P)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖ψ x‖) ?_ ?_ hψ.norm ?_
  · refine Eventually.of_forall fun σ ↦ ?_
    have hcont : Continuous (gaussianKernelFun σ) := by
      unfold gaussianKernelFun
      fun_prop
    exact hψ.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  · refine Eventually.of_forall fun σ ↦ Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (ψ x),
      abs_of_pos (gaussianKernelFun_pos σ x)]
    exact mul_le_of_le_one_right (norm_nonneg _) (gaussianKernelFun_le_one σ x)
  · refine Eventually.of_forall fun x ↦ ?_
    have h_exp : Tendsto (fun σ : ℝ ↦ -x ^ 2 / (2 * σ ^ 2)) atTop (𝓝 0) := by
      have h_denom : Tendsto (fun σ : ℝ ↦ 2 * σ ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop zero_lt_two (tendsto_pow_atTop (by norm_num))
      exact tendsto_const_nhds.div_atTop h_denom
    have h_ker : Tendsto (fun σ : ℝ ↦ gaussianKernelFun σ x) atTop (𝓝 1) := by
      rw [← Real.exp_zero]
      exact (Real.continuous_exp.tendsto 0).comp h_exp
    simpa only [mul_one] using tendsto_const_nhds.mul h_ker

/-- **Distributional directional-derivative transfer** (Section 2.4, line 414): pairing the
directional derivative `∂_{v} T` of a
tempered distribution `T ∈ 𝓢'(ℝ, ℂ)` with `ψ φ` transfers the derivative onto the smooth
instrument `ψ φ` with a minus sign. -/
theorem complexDistWeakExpectation_lineDerivOp (T : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) (ψ : ℝ → ℂ)
    (v : ℝ) :
    complexDistWeakExpectation (∂_{v} T) φ ψ =
      -T (∂_{v} (SchwartzMap.smulLeftCLM ℂ ψ φ)) := by
  simp [complexDistWeakExpectation]

/-- **Iterated distributional derivative transfer** (Section 2.4, line 414): pairing the `k`-th
distributional derivative
`(derivCLM ℂ)^[k] T` of `T ∈ 𝓢'(ℝ, ℂ)` with `ψ φ` transfers all `k` derivatives onto the smooth
instrument `ψ φ` with sign `(-1)^k`. -/
theorem complexDistWeakExpectation_iterate_derivCLM (k : ℕ) (T : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ))
    (ψ : ℝ → ℂ) :
    complexDistWeakExpectation ((TemperedDistribution.derivCLM ℂ)^[k] T) φ ψ =
      (-1 : ℂ) ^ k * T ((SchwartzMap.derivCLM ℂ ℂ)^[k] (SchwartzMap.smulLeftCLM ℂ ψ φ)) := by
  unfold complexDistWeakExpectation
  suffices ∀ g : 𝓢(ℝ, ℂ),
      ((TemperedDistribution.derivCLM ℂ)^[k] T) g =
        (-1 : ℂ) ^ k * T ((SchwartzMap.derivCLM ℂ ℂ)^[k] g) from
    this (SchwartzMap.smulLeftCLM ℂ ψ φ)
  induction k with
  | zero => intro g; simp
  | succ k ih =>
    intro g
    rw [Function.iterate_succ_apply', TemperedDistribution.derivCLM_apply_apply, map_neg,
      ih (SchwartzMap.derivCLM ℂ ℂ g), ← Function.iterate_succ_apply, pow_succ',
      neg_one_mul, neg_mul]

/-! ### 6. Shared Weak-Moment Score, Influence-Function, and GMM Definitions (§3–§4) -/

/-- The single-equation weak moment score function
`ψ_j(x; θ; φ) = x^j φ(x) - m_j` (Section 4.2). -/
def weakMomentScore (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m_j : ℝ) (x : ℝ) : ℝ :=
  x ^ j * φ x - m_j

theorem weakMomentScore_def (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m_j x : ℝ) :
    weakMomentScore φ j m_j x = x ^ j * φ x - m_j :=
  rfl

@[simp, grind =]
theorem weakMomentScore_apply (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m_j x : ℝ) :
    weakMomentScore φ j m_j x = x ^ j * φ x - m_j :=
  rfl

/-- The influence function of a one-parameter weak moment estimator matching the `j`-th weak moment
map `m : ℝ → ℝ`:
`IF(x; T_{ψ_j}, F_θ) = (x^j φ(x) - m(θ)) / m'(θ) = -M(θ)⁻¹ ψ_j(x; θ; φ)`
where `M(θ) = ∫ ∂_θ ψ_j dF_θ = -m'(θ)` (repaired sign of Proposition 4.2; see
`README.md#formalization-notes`). -/
def weakMomentInfluenceFun (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ) (θ x : ℝ) : ℝ :=
  (x ^ j * φ x - m θ) / deriv m θ

theorem weakMomentInfluenceFun_def (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ) (θ x : ℝ) :
    weakMomentInfluenceFun φ j m θ x = (x ^ j * φ x - m θ) / deriv m θ :=
  rfl

@[simp, grind =]
theorem weakMomentInfluenceFun_apply (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ) (θ x : ℝ) :
    weakMomentInfluenceFun φ j m θ x = (x ^ j * φ x - m θ) / deriv m θ :=
  rfl

theorem weakMomentInfluenceFun_eq_weakMomentScore_div (φ : 𝓢(ℝ, ℝ)) (j : ℕ) (m : ℝ → ℝ)
    (θ x : ℝ) :
    weakMomentInfluenceFun φ j m θ x = weakMomentScore φ j (m θ) x / deriv m θ :=
  rfl

/-- Hampel B-robustness of an influence function `IF : 𝒳 → E`: the range of `x ↦ ‖IF x‖` is bounded
above (Section 4.1). -/
def IsBRobust {𝒳 E : Type*} [NormedAddCommGroup E] (IF : 𝒳 → E) : Prop :=
  BddAbove (Set.range fun x ↦ ‖IF x‖)

theorem isBRobust_def {𝒳 E : Type*} [NormedAddCommGroup E] (IF : 𝒳 → E) :
    IsBRobust IF = BddAbove (Set.range fun x ↦ ‖IF x‖) :=
  rfl

@[simp, grind =]
theorem isBRobust_iff {𝒳 E : Type*} [NormedAddCommGroup E] (IF : 𝒳 → E) :
    IsBRobust IF ↔ BddAbove (Set.range fun x ↦ ‖IF x‖) :=
  Iff.rfl

/-- Hampel's gross error sensitivity `γ* = sup_{x ∈ 𝒳} ‖IF(x)‖` (Section 4.1; Corollary 4.3). -/
def grossErrorSensitivity {𝒳 E : Type*} [NormedAddCommGroup E] (IF : 𝒳 → E) : ℝ :=
  ⨆ x : 𝒳, ‖IF x‖

theorem grossErrorSensitivity_def {𝒳 E : Type*} [NormedAddCommGroup E] (IF : 𝒳 → E) :
    grossErrorSensitivity IF = ⨆ x : 𝒳, ‖IF x‖ :=
  rfl

/-- The `K × p` Jacobian matrix `J(θ) = ∂m(θ)/∂θ` of a moment map
`m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ` at `θ`, with `(k, r)` entry
`fderiv ℝ (fun ϑ ↦ m ϑ k) θ (EuclideanSpace.single r 1)`
(Proposition 3.1). -/
def weakMomentJacobian {K p : ℕ} (m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin K) (Fin p) ℝ :=
  Matrix.of fun k r ↦ fderiv ℝ (fun ϑ ↦ m ϑ k) θ (EuclideanSpace.single r 1)

theorem weakMomentJacobian_def {K p : ℕ} (m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    weakMomentJacobian m θ =
      Matrix.of fun k r ↦ fderiv ℝ (fun ϑ ↦ m ϑ k) θ (EuclideanSpace.single r 1) :=
  rfl

@[simp, grind =]
theorem weakMomentJacobian_apply {K p : ℕ} (m : EuclideanSpace ℝ (Fin p) → Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (k : Fin K) (r : Fin p) :
    weakMomentJacobian m θ k r = fderiv ℝ (fun ϑ ↦ m ϑ k) θ (EuclideanSpace.single r 1) :=
  rfl

/-- The `K × K` weak moment covariance matrix `S` with entries
`S_{a,b} = {}^{(φ^2)}m_{j_a + j_b}(P) - {}^{(φ)}m_{j_a}(P) {}^{(φ)}m_{j_b}(P)`
(Proposition 3.1). -/
def weakMomentCovMatrix {K : ℕ} (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun a b ↦
    weakMoment P (schwartzSq φ) (j a + j b) - weakMoment P φ (j a) * weakMoment P φ (j b)

theorem weakMomentCovMatrix_def {K : ℕ} (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) :
    weakMomentCovMatrix P φ j =
      Matrix.of fun a b ↦
        weakMoment P (schwartzSq φ) (j a + j b) - weakMoment P φ (j a) * weakMoment P φ (j b) :=
  rfl

@[simp, grind =]
theorem weakMomentCovMatrix_apply {K : ℕ} (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ)
    (a b : Fin K) :
    weakMomentCovMatrix P φ j a b =
      weakMoment P (schwartzSq φ) (j a + j b) - weakMoment P φ (j a) * weakMoment P φ (j b) :=
  rfl

@[simp, grind =]
theorem weakMomentCovMatrix_transpose {K : ℕ} (P : Measure ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) :
    (weakMomentCovMatrix P φ j)ᵀ = weakMomentCovMatrix P φ j := by
  ext a b
  simp only [Matrix.transpose_apply, weakMomentCovMatrix_apply, add_comm (j b) (j a),
    mul_comm (weakMoment P φ (j b))]

/-- The `K`-dimensional weak GMM score vector
`Ψ(x; θ; φ) = (x^{j_k} φ(x) - m_k)_{k < K} ∈ ℝ^K` (Section 3.1; Section 4.4). -/
def weakGmmScore {K : ℕ} (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (x : ℝ) :
    EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun k ↦ x ^ (j k) * φ x - m k

theorem weakGmmScore_def {K : ℕ} (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (x : ℝ) :
    weakGmmScore φ j m x = WithLp.toLp 2 fun k ↦ x ^ (j k) * φ x - m k :=
  rfl

@[simp, grind =]
theorem weakGmmScore_apply {K : ℕ} (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (x : ℝ)
    (k : Fin K) :
    weakGmmScore φ j m x k = x ^ (j k) * φ x - m k :=
  rfl

/-- The `p`-dimensional weak GMM influence function
`IF(x) = (Jᵀ W J)⁻¹ Jᵀ W Ψ(x) ∈ ℝ^p`, where `J = ∂m(θ)/∂θ` is the positive-sign Jacobian of the
moment map (Proposition 3.1 convention; equivalently `-(Gᵀ W G)⁻¹ Gᵀ W Ψ(x)` for `G = -J`,
repairing the sign of Proposition 4.4; see
`README.md#formalization-notes`). -/
def weakGmmInfluenceFun {K p : ℕ} (J : Matrix (Fin K) (Fin p) ℝ) (W : Matrix (Fin K) (Fin K) ℝ)
    (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (x : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (((Jᵀ * W * J)⁻¹ * Jᵀ * W).mulVec (WithLp.ofLp (weakGmmScore φ j m x)))

theorem weakGmmInfluenceFun_def {K p : ℕ} (J : Matrix (Fin K) (Fin p) ℝ)
    (W : Matrix (Fin K) (Fin K) ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (x : ℝ) :
    weakGmmInfluenceFun J W φ j m x =
      WithLp.toLp 2 (((Jᵀ * W * J)⁻¹ * Jᵀ * W).mulVec (WithLp.ofLp (weakGmmScore φ j m x))) :=
  rfl

@[simp, grind =]
theorem weakGmmInfluenceFun_apply {K p : ℕ} (J : Matrix (Fin K) (Fin p) ℝ)
    (W : Matrix (Fin K) (Fin K) ℝ) (φ : 𝓢(ℝ, ℝ)) (j : Fin K → ℕ) (m : Fin K → ℝ) (x : ℝ)
    (i : Fin p) :
    weakGmmInfluenceFun J W φ j m x i =
      (((Jᵀ * W * J)⁻¹ * Jᵀ * W).mulVec (WithLp.ofLp (weakGmmScore φ j m x))) i :=
  rfl

/-- The `p × p` sandwich asymptotic covariance matrix of the weak GMM estimator:
`V(θ₀; W) = (Gᵀ W G)⁻¹ Gᵀ W S W G (Gᵀ W G)⁻¹` (Proposition 3.1). -/
def weakGmmAsympCov {K p : ℕ} (G : Matrix (Fin K) (Fin p) ℝ)
    (W S : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (Gᵀ * W * G)⁻¹ * Gᵀ * W * S * W * G * (Gᵀ * W * G)⁻¹

theorem weakGmmAsympCov_def {K p : ℕ} (G : Matrix (Fin K) (Fin p) ℝ)
    (W S : Matrix (Fin K) (Fin K) ℝ) :
    weakGmmAsympCov G W S = (Gᵀ * W * G)⁻¹ * Gᵀ * W * S * W * G * (Gᵀ * W * G)⁻¹ :=
  rfl

/-- The `p × p` efficient weak GMM asymptotic covariance matrix under optimal weighting `W = S⁻¹`:
`V_eff(θ₀) = (Gᵀ S⁻¹ G)⁻¹` (Proposition 3.1). -/
def weakGmmEfficientCov {K p : ℕ} (G : Matrix (Fin K) (Fin p) ℝ)
    (S : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (Gᵀ * S⁻¹ * G)⁻¹

theorem weakGmmEfficientCov_def {K p : ℕ} (G : Matrix (Fin K) (Fin p) ℝ)
    (S : Matrix (Fin K) (Fin K) ℝ) :
    weakGmmEfficientCov G S = (Gᵀ * S⁻¹ * G)⁻¹ :=
  rfl

end Papers.arxiv_2604_23619
