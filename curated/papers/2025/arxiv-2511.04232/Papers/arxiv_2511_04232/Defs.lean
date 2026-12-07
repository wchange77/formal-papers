module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jindi Zhong, Ziyuan Guo, Hongxia Wang,
   Huanshui Zhang, "An Efficient Algorithm for Learning-Based Visual Localization",
   arXiv:2511.04232, https://arxiv.org/abs/2511.04232v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SplittingNewton
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Core Definitions for Diag-OCP Algorithm and Convergence Analysis

Defines the Diag-OCP inner direction recurrence, noisy Hutchinson diagonal Hessian estimator,
diagonal clipping, bias-corrected exponential moving averages, closed-loop trajectories, auxiliary
momentum sequence, residual decomposition, and non-asymptotic convergence constants from Section 4
and Appendix A of `arXiv:2511.04232v1` inside `Papers.arxiv_2511_04232`.
-/

@[expose] public section

namespace Papers.arxiv_2511_04232

open Matrix MeasureTheory Optimization
open scoped RealInnerProductSpace

variable {d numSamples : ℕ}

/-- Tunable-matrix Diag-OCP inner direction recurrence (`\phi_l`, `\eqref{eq16}`). -/
noncomputable def diagOcpDir (M D_hat : Matrix (Fin d) (Fin d) ℝ)
    (m_hat : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => Matrix.toEuclideanLin M m_hat
  | l + 1 =>
    Matrix.toEuclideanLin M m_hat +
      Matrix.toEuclideanLin (1 - M * D_hat) (diagOcpDir M D_hat m_hat l)

/-- Tunable-matrix OCP update step (`\eqref{eq15}`) without momentum or diagonal approximation. -/
noncomputable def tunableOcpStep (M : Matrix (Fin d) (Fin d) ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessF : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - diagOcpDir M (hessF x) (gradF x) k

/-- Additive mini-batch stochastic gradient `g(x_k) = \nabla f(x_k) + \zeta_k` (`\eqref{eq19}`). -/
def stochasticGrad (grad_x ζ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  grad_x + ζ

/-- Single Hutchinson diagonal sample `v \odot ((H_{\mathrm{exact}} + \varepsilon) v)`. -/
def hutchinsonSampleDiag (H_exact ε : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ v i * ((H_exact + ε) *ᵥ v) i

/-- Sample-averaged noisy Hutchinson diagonal Hessian matrix estimator (`\eqref{eq20}`). -/
noncomputable def hutchinsonDiagEstimator (H_exact ε : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin numSamples → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦
    (numSamples : ℝ)⁻¹ * ∑ m : Fin numSamples, hutchinsonSampleDiag H_exact ε (v m) i

/-- Entrywise lower diagonal clipping `[H]_{ii} = \max([H]_{ii}, \mu)` (`Algorithm 1`). -/
def clipDiagLower (μ : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i ↦ max (H i i) μ

/-- First-moment exponential moving average `m_k` (`\eqref{eq18}`). -/
noncomputable def diagOcpFirstMoment (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | k + 1 => β₁ • diagOcpFirstMoment β₁ g k + (1 - β₁) • g (k + 1)

/-- Bias-corrected first-moment estimate `\hat{m}_k = m_k / (1 - \beta_1^k)` (`\eqref{eq17}`). -/
noncomputable def diagOcpFirstMomentHat (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | k + 1 => (1 - β₁ ^ (k + 1))⁻¹ • diagOcpFirstMoment β₁ g (k + 1)

/-- Second-moment exponential moving average `D_k` (`\eqref{eq18}`). -/
noncomputable def diagOcpSecondMoment (β₂ : ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 0
  | k + 1 => β₂ • diagOcpSecondMoment β₂ H k + (1 - β₂) • H (k + 1)

/-- Bias-corrected second-moment estimate `\hat{D}_k = D_k / (1 - \beta_2^k)` (`\eqref{eq17}`). -/
noncomputable def diagOcpSecondMomentHat (β₂ : ℝ) (H : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 0
  | k + 1 => (1 - β₂ ^ (k + 1))⁻¹ • diagOcpSecondMoment β₂ H (k + 1)

/-- Closed-form effective preconditioning matrix
`\Gamma_k = (I - (I - M \hat{D}_k)^{k+1}) \hat{D}_k^{-1}`. -/
noncomputable def diagOcpGamma (M D_hat : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 - (1 - M * D_hat) ^ (k + 1)) * D_hat⁻¹

/-- Stream-driven Diag-OCP trajectory without weight decay (`\eqref{eq16}`). -/
noncomputable def diagOcpTraj (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d)) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (H : ℕ → Matrix (Fin d) (Fin d) ℝ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x_init
  | 1 => x_init
  | k + 2 =>
    diagOcpTraj M β₁ β₂ x_init g H (k + 1) -
      diagOcpDir M (diagOcpSecondMomentHat β₂ H (k + 1))
        (diagOcpFirstMomentHat β₁ g (k + 1)) (k + 1)

/-- Decoupled weight-decay update step `(1 - \alpha \lambda) x_k - \phi_k(x_k)`. -/
noncomputable def diagOcpWeightDecayStep (α lam : ℝ) (M D_hat : Matrix (Fin d) (Fin d) ℝ)
    (m_hat x_k : EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ((1 - α * lam) • x_k) - diagOcpDir M D_hat m_hat k

/-- Closed-loop causal Diag-OCP state `(x_k, m_k, D_k)` with decoupled weight decay `\lambda`. -/
noncomputable def diagOcpWeightDecayFeedback (α lam : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (β₁ β₂ : ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ
  | 0 => (x_init, 0, 0)
  | 1 => (x_init, (1 - β₁) • gradOracle 1 x_init, (1 - β₂) • hessOracle 1 x_init)
  | k + 2 =>
    let prev := diagOcpWeightDecayFeedback α lam M β₁ β₂ x_init gradOracle hessOracle (k + 1)
    let x_next := diagOcpWeightDecayStep α lam M ((1 - β₂ ^ (k + 1))⁻¹ • prev.2.2)
      ((1 - β₁ ^ (k + 1))⁻¹ • prev.2.1) prev.1 (k + 1)
    (x_next, β₁ • prev.2.1 + (1 - β₁) • gradOracle (k + 2) x_next,
      β₂ • prev.2.2 + (1 - β₂) • hessOracle (k + 2) x_next)

/-- Closed-loop causal Diag-OCP state `(x_k, m_k, D_k)` without weight decay (`\lambda = 0`). -/
noncomputable def diagOcpFeedback (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
  diagOcpWeightDecayFeedback 0 0 M β₁ β₂ x_init gradOracle hessOracle

/-- Full Algorithm 1 rollout returning `x_T` with `M = \alpha I`, lower
diagonal clipping at `\mu`, bias-corrected EMA moments, and weight decay `\lambda`. -/
noncomputable def diagOcpAlg1 (α lam μ β₁ β₂ : ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hessRawOracle : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (T : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (diagOcpWeightDecayFeedback α lam (α • 1) β₁ β₂ x_init gradOracle
    (fun j x ↦ clipDiagLower μ (hessRawOracle j x)) T).1

/-- Momentum auxiliary sequence `z_k = x_k + (\beta_1 / (1 - \beta_1)) (x_k - x_{k-1})`
(`\eqref{aeq4}`). -/
noncomputable def diagOcpAux (β₁ : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  x k + (β₁ / (1 - β₁)) • (x k - x (k - 1))

/-- Residual term `R_k^{(1)}` capturing momentum-matrix drift. -/
noncomputable def diagOcpRes1 (M : Matrix (Fin d) (Fin d) ℝ) (β₁ : ℝ)
    (grad_z : EuclideanSpace ℝ (Fin d)) (D_hat_prev D_hat_curr : Matrix (Fin d) (Fin d) ℝ)
    (m_hat_prev : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  (β₁ / (1 - β₁)) * ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_hat_prev (k - 1) -
    ((1 - β₁ ^ (k - 1)) / (1 - β₁ ^ k)) • diagOcpGamma M D_hat_curr k) m_hat_prev⟫

/-- Residual term `R_k^{(2)}` capturing stochastic gradient noise. -/
noncomputable def diagOcpRes2 (M : Matrix (Fin d) (Fin d) ℝ) (β₁ : ℝ)
    (grad_z : EuclideanSpace ℝ (Fin d)) (D_hat_curr : Matrix (Fin d) (Fin d) ℝ)
    (ζ_k : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  -(1 - β₁ ^ k)⁻¹ * ⟪grad_z, Matrix.toEuclideanLin (diagOcpGamma M D_hat_curr k) ζ_k⟫

/-- Residual term `R_k^{(3)}` capturing Lipschitz gradient discrepancy. -/
noncomputable def diagOcpRes3 (M : Matrix (Fin d) (Fin d) ℝ) (β₁ : ℝ)
    (grad_z grad_x : EuclideanSpace ℝ (Fin d)) (D_hat_curr : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    ℝ :=
  -(1 - β₁ ^ k)⁻¹ * ⟪grad_z - grad_x, Matrix.toEuclideanLin (diagOcpGamma M D_hat_curr k) grad_x⟫

/-- Combined residual `R_k = R_k^{(1)} + R_k^{(2)} + R_k^{(3)}`. -/
noncomputable def diagOcpRes (M : Matrix (Fin d) (Fin d) ℝ) (β₁ : ℝ)
    (grad_z grad_x : EuclideanSpace ℝ (Fin d)) (D_hat_prev D_hat_curr : Matrix (Fin d) (Fin d) ℝ)
    (m_hat_prev ζ_k : EuclideanSpace ℝ (Fin d)) (k : ℕ) : ℝ :=
  diagOcpRes1 M β₁ grad_z D_hat_prev D_hat_curr m_hat_prev k +
    diagOcpRes2 M β₁ grad_z D_hat_curr ζ_k k + diagOcpRes3 M β₁ grad_z grad_x D_hat_curr k

/-- Closed-loop stochastic Diag-OCP state `(x_k(\omega), m_k(\omega), D_k(\omega))`. -/
noncomputable def diagOcpStochasticState {Ω : Type*} (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
  diagOcpFeedback M β₁ β₂ x_init (fun j y ↦ gradient f y + ζ j ω) (fun j _ ↦ H j ω) k

/-- Closed-loop stochastic Diag-OCP parameter iterate `x_k(\omega)`. -/
noncomputable def diagOcpStochasticIter {Ω : Type*} (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (diagOcpStochasticState M β₁ β₂ f x_init ζ H k ω).1

/-- Realized stochastic gradient `g_k(\omega) = \nabla f(x_k(\omega)) + \zeta_k(\omega)`. -/
noncomputable def diagOcpStochasticGrad {Ω : Type*} (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  gradient f (diagOcpStochasticIter M β₁ β₂ f x_init ζ H k ω) + ζ k ω

/-- Historical `\sigma`-algebra `\mathcal{F}_n = \sigma(\{g_j, H_j\}_{j=1}^n)`. -/
@[instance_reducible]
noncomputable def diagOcpHistorySigma {Ω : Type*} (M : Matrix (Fin d) (Fin d) ℝ) (β₁ β₂ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x_init : EuclideanSpace ℝ (Fin d))
    (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
    (n : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ Finset.Icc 1 n,
    (MeasurableSpace.comap (diagOcpStochasticGrad M β₁ β₂ f x_init ζ H j) inferInstance ⊔
      MeasurableSpace.comap (H j) inferInstance)

/-- Bounded-gradient non-asymptotic residual sum over `k = 1 .. T`. -/
noncomputable def diagOcpBoundedResidual (L μ α β₁ H_grad H_g σ_g : ℝ) (T : ℕ) : ℝ :=
  let ρ := 1 - α * μ
  let c1 := (β₁ / (1 - β₁)) * H_grad * (2 * μ⁻¹) * (H_g / (1 - β₁))
  let c2 := (1 - β₁)⁻¹ * (2 * σ_g * H_grad / μ)
  let c3 := (1 - β₁)⁻¹ ^ 2 * L * (β₁ / (1 - β₁)) * μ⁻¹ ^ 2 * H_g * H_grad
  let c4 := L * ((1 / ((1 - β₁) ^ 2 * μ)) ^ 2 + (β₁ / ((1 - β₁) ^ 2 * μ)) ^ 2) * H_g ^ 2
  (T : ℝ) * (c2 + 4 * c3 + 4 * c4) + (c1 * (1 - ρ)⁻¹ + c1 * (T : ℝ))

/-- Curvature-momentum error coefficient `diagOcpErrorCoeff(L, \mu, \beta_1)`. -/
noncomputable def diagOcpErrorCoeff (L μ β₁ : ℝ) : ℝ :=
  let cz := β₁ / ((1 - β₁) * μ)
  let c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
  cz + c3 / 2 + (4 / (1 - β₁)) * (L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2)

/-- Noise-amplification coefficient on `\|\zeta_k\|^2` in the telescoping descent inequality. -/
noncomputable def diagOcpNoiseCoeff (L μ G_d α β₁ : ℝ) : ℝ :=
  let cz := β₁ / ((1 - β₁) * μ)
  let c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
  let γ := (α * μ) / G_d
  1 / ((1 - β₁) ^ 2 * μ ^ 2 * γ) + L / (4 * (1 - β₁) ^ 2 * μ ^ 2) +
    (4 / (1 - β₁)) * (L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2)

/-- Reduced noise-amplification coefficient under `\mathcal{F}_{k-1}`-unbiased gradient noise
(`(A3)`). -/
noncomputable def diagOcpUnbiasedNoiseCoeff (L μ β₁ : ℝ) : ℝ :=
  let cz := β₁ / ((1 - β₁) * μ)
  let c3 := (L * β₁) / ((1 - β₁) ^ 2 * μ ^ 2)
  L / (2 * (1 - β₁) ^ 2 * μ ^ 2) +
    (4 / (1 - β₁)) * (L / ((1 - β₁) ^ 2 * μ ^ 2) + cz + 4 * L * cz ^ 2 + c3 / 2)

end Papers.arxiv_2511_04232
