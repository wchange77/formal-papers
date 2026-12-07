module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Basic

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Denoising Diffusion Probabilistic Models (DDPM) Process Definitions

This module formalizes the forward diffusion transitions, cumulative retention schedule
$\bar{\alpha}_t$, tractable reverse posterior transitions, Tweedie clean-signal estimator, and
reverse sampling step from Section II-C of *Generative Spectrum Cartography: Unified Reconstruction
and Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.ddpmAlpha`, `ddpmAlphaBar`, `ddpmForwardStepMeasure`,
  `ddpmForwardStepKernel`, `ddpmForwardMarginalMeasure`, `ddpmParamReverseMeasure`,
  `ddpmReverseCoeffA`, `ddpmReverseCoeffB`, `ddpmReverseVar`, `ddpmReverseMean`,
  `ddpmReverseMeasure`, `ddpmReverseKernel`, `tweedieCleanEstimate`, `ddpmSamplingStep`:
  DDPM forward/reverse transitions, Tweedie's clean-signal estimator, and reverse sampling.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace Papers.arxiv_2512_20108

/-! ### Denoising Diffusion Probabilistic Models (DDPMs) -/

/-- The single-step signal retention factor $\alpha_t = 1 - \beta_t$ associated with variance
schedule value $\beta_t$. -/
def ddpmAlpha (β_t : ℝ) : ℝ := 1 - β_t

@[simp, grind =]
theorem ddpmAlpha_def (β_t : ℝ) : ddpmAlpha β_t = 1 - β_t := by rfl

/-- Cumulative signal retention product $\bar{\alpha}_t = \prod_{s=1}^{t} (1 - \beta_s)$ associated
with a variance schedule $\beta : \mathbb{N} \to \mathbb{R}$ (with $\bar{\alpha}_0 = 1$). -/
def ddpmAlphaBar (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => ddpmAlpha (β (t + 1)) * ddpmAlphaBar β t

@[simp, grind =]
theorem ddpmAlphaBar_zero (β : ℕ → ℝ) : ddpmAlphaBar β 0 = 1 := by rfl

@[simp, grind =]
theorem ddpmAlphaBar_succ (β : ℕ → ℝ) (t : ℕ) :
    ddpmAlphaBar β (t + 1) = (1 - β (t + 1)) * ddpmAlphaBar β t := by rfl

theorem ddpmAlphaBar_nonneg {β : ℕ → ℝ} {t : ℕ} (hβ : ∀ s, 1 ≤ s → s ≤ t → β s ≤ 1) :
    0 ≤ ddpmAlphaBar β t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [ddpmAlphaBar_succ]
    exact mul_nonneg (sub_nonneg.mpr (hβ (n + 1) (Nat.succ_pos n) le_rfl))
      (ih fun s hs₁ hs₂ ↦ hβ s hs₁ (Nat.le_succ_of_le hs₂))

theorem ddpmAlphaBar_pos {β : ℕ → ℝ} {t : ℕ}
    (hβ : ∀ s, 1 ≤ s → s ≤ t → β s < 1) : 0 < ddpmAlphaBar β t := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [ddpmAlphaBar_succ]
    exact mul_pos (sub_pos.mpr (hβ (n + 1) (Nat.succ_pos n) le_rfl))
      (ih fun s hs₁ hs₂ ↦ hβ s hs₁ (Nat.le_succ_of_le hs₂))

theorem ddpmAlphaBar_le_one {β : ℕ → ℝ} {t : ℕ}
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 ≤ β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s ≤ 1) :
    ddpmAlphaBar β t ≤ 1 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [ddpmAlphaBar_succ]
    have h1 : 1 - β (n + 1) ≤ 1 := sub_le_self 1 (hβ₀ (n + 1) (Nat.succ_pos n) le_rfl)
    have h0 : 0 ≤ 1 - β (n + 1) := sub_nonneg.mpr (hβ₁ (n + 1) (Nat.succ_pos n) le_rfl)
    have hrec := ih (fun s hs₁ hs₂ ↦ hβ₀ s hs₁ (Nat.le_succ_of_le hs₂))
      (fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (Nat.le_succ_of_le hs₂))
    nlinarith

theorem ddpmAlphaBar_lt_one {β : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s < 1) :
    ddpmAlphaBar β t < 1 := by
  cases t with
  | zero => omega
  | succ n =>
    rw [ddpmAlphaBar_succ]
    have hlt : 1 - β (n + 1) < 1 := sub_lt_self 1 (hβ₀ (n + 1) (Nat.succ_pos n) le_rfl)
    have hpos : 0 < ddpmAlphaBar β n :=
      ddpmAlphaBar_pos fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (Nat.le_succ_of_le hs₂)
    have hle : ddpmAlphaBar β n ≤ 1 :=
      ddpmAlphaBar_le_one (fun s hs₁ hs₂ ↦ (hβ₀ s hs₁ (Nat.le_succ_of_le hs₂)).le)
        (fun s hs₁ hs₂ ↦ (hβ₁ s hs₁ (Nat.le_succ_of_le hs₂)).le)
    nlinarith

/-- The forward diffusion single-step Gaussian transition measure
$q(\mathbf{x}_t \mid \mathbf{x}_{t-1}) =
\mathcal{N}(\mathbf{x}_t; \sqrt{1 - \beta_t}\,\mathbf{x}_{t-1}, \beta_t \mathbf{I})$. -/
def ddpmForwardStepMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β_t : ℝ) (x_prev : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian (Real.sqrt (1 - β_t) • x_prev)
    (β_t • (1 : Matrix ι ι ℝ))

theorem ddpmForwardStepMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β_t : ℝ) (x_prev : EuclideanSpace ℝ ι) :
    ddpmForwardStepMeasure β_t x_prev =
      ProbabilityTheory.multivariateGaussian (Real.sqrt (1 - β_t) • x_prev)
        (β_t • (1 : Matrix ι ι ℝ)) := by rfl

scoped instance isProbabilityMeasure_ddpmForwardStepMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β_t : ℝ) (x_prev : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (ddpmForwardStepMeasure β_t x_prev) := by
  rw [ddpmForwardStepMeasure_def]; infer_instance

/-- Markov transition kernel $\mathbf{x}_{t-1} \mapsto q(\cdot \mid \mathbf{x}_{t-1})$ of the
single-step DDPM forward diffusion transition. -/
def ddpmForwardStepKernel {ι : Type*} [Fintype ι] [DecidableEq ι] (β_t : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun := ddpmForwardStepMeasure β_t
  measurable' :=
    ProbabilityTheory.measurable_multivariateGaussian.comp
      (((Continuous.const_smul continuous_id (Real.sqrt (1 - β_t))).measurable).prodMk
        measurable_const)

@[simp, grind =]
theorem ddpmForwardStepKernel_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β_t : ℝ) (x_prev : EuclideanSpace ℝ ι) :
    ddpmForwardStepKernel β_t x_prev = ddpmForwardStepMeasure β_t x_prev := by rfl

scoped instance isMarkovKernel_ddpmForwardStepKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β_t : ℝ) : ProbabilityTheory.IsMarkovKernel (ddpmForwardStepKernel (ι := ι) β_t) :=
  ⟨fun x_prev ↦ isProbabilityMeasure_ddpmForwardStepMeasure β_t x_prev⟩

@[simp, grind =]
theorem integral_id_ddpmForwardStepMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β_t : ℝ} {_hβ₀ : 0 ≤ β_t} {_hβ₁ : β_t ≤ 1} (x_prev : EuclideanSpace ℝ ι) :
    ∫ x_t, x_t ∂(ddpmForwardStepMeasure β_t x_prev) = Real.sqrt (1 - β_t) • x_prev := by
  simp [ddpmForwardStepMeasure]

/-- Parameterized Gaussian reverse diffusion transition measure
$p_\theta(\mathbf{x}_{t-1} \mid \mathbf{x}_t) =
\mathcal{N}(\mathbf{x}_{t-1};\, \boldsymbol{\mu}_\theta(\mathbf{x}_t, t),\,
\boldsymbol{\Sigma}_\theta(\mathbf{x}_t, t))$. -/
def ddpmParamReverseMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu_theta : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (Sigma_theta : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (x_t : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian (mu_theta x_t) (Sigma_theta x_t)

theorem ddpmParamReverseMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu_theta : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (Sigma_theta : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x_t : EuclideanSpace ℝ ι) :
    ddpmParamReverseMeasure mu_theta Sigma_theta x_t =
      ProbabilityTheory.multivariateGaussian (mu_theta x_t) (Sigma_theta x_t) := by rfl

scoped instance isProbabilityMeasure_ddpmParamReverseMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu_theta : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (Sigma_theta : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x_t : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (ddpmParamReverseMeasure mu_theta Sigma_theta x_t) := by
  rw [ddpmParamReverseMeasure_def]; infer_instance

/-- The forward diffusion marginal distribution given the clean signal $\mathbf{x}_0$,
$q(\mathbf{x}_t \mid \mathbf{x}_0) =
\mathcal{N}(\mathbf{x}_t; \sqrt{\bar{\alpha}_t}\,\mathbf{x}_0, (1 - \bar{\alpha}_t)\mathbf{I})$. -/
def ddpmForwardMarginalMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (αBar_t : ℝ) (x0 : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian (Real.sqrt αBar_t • x0)
    ((1 - αBar_t) • (1 : Matrix ι ι ℝ))

theorem ddpmForwardMarginalMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (αBar_t : ℝ) (x0 : EuclideanSpace ℝ ι) :
    ddpmForwardMarginalMeasure αBar_t x0 =
      ProbabilityTheory.multivariateGaussian (Real.sqrt αBar_t • x0)
        ((1 - αBar_t) • (1 : Matrix ι ι ℝ)) := by rfl

scoped instance isProbabilityMeasure_ddpmForwardMarginalMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] (αBar_t : ℝ) (x0 : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (ddpmForwardMarginalMeasure αBar_t x0) := by
  rw [ddpmForwardMarginalMeasure_def]; infer_instance

@[simp, grind =]
theorem integral_id_ddpmForwardMarginalMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {αBar_t : ℝ} {_hα₀ : 0 ≤ αBar_t} {_hα₁ : αBar_t ≤ 1} (x0 : EuclideanSpace ℝ ι) :
    ∫ x_t, x_t ∂(ddpmForwardMarginalMeasure αBar_t x0) = Real.sqrt αBar_t • x0 := by
  simp [ddpmForwardMarginalMeasure]

/-- Forward diffusion marginal recursion: scaling $\mathbf{x}_{t-1} \sim
\mathcal{N}(\sqrt{\bar{\alpha}_{t-1}}\,\mathbf{x}_0, (1 - \bar{\alpha}_{t-1})\mathbf{I})$ by
$\sqrt{1 - \beta_t}$ and convolving with independent Gaussian step noise
$\mathcal{N}(\mathbf{0}, \beta_t \mathbf{I})$ yields the step-$t$ marginal
$\mathcal{N}(\sqrt{(1 - \beta_t)\bar{\alpha}_{t-1}}\,\mathbf{x}_0,
(1 - (1 - \beta_t)\bar{\alpha}_{t-1})\mathbf{I})$. -/
theorem ddpmForwardStep_pushforward_marginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β_t αBar_prev : ℝ} (hβ₀ : 0 ≤ β_t) (hβ₁ : β_t ≤ 1)
    (hα₀ : 0 ≤ αBar_prev) (hα₁ : αBar_prev ≤ 1) (x0 : EuclideanSpace ℝ ι) :
    ((ddpmForwardMarginalMeasure αBar_prev x0).map
      (fun x_prev : EuclideanSpace ℝ ι ↦ Real.sqrt (1 - β_t) • x_prev)) ∗
        ProbabilityTheory.multivariateGaussian 0 (β_t • (1 : Matrix ι ι ℝ)) =
      ddpmForwardMarginalMeasure ((1 - β_t) * αBar_prev) x0 := by
  have h1β : 0 ≤ 1 - β_t := sub_nonneg.mpr hβ₁
  have hS_prev : (((1 - αBar_prev) • (1 : Matrix ι ι ℝ))).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr hα₁)
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (Real.sqrt αBar_prev • x0) hS_prev (0 : EuclideanSpace ℝ ι) (Real.sqrt (1 - β_t))
  simp only [zero_add] at hmap
  rw [ddpmForwardMarginalMeasure, hmap,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _
      (hS_prev.smul (sq_nonneg _)) (Matrix.PosSemidef.one.smul hβ₀), ddpmForwardMarginalMeasure]
  congr 1
  · rw [add_zero, smul_smul, ← Real.sqrt_mul' (1 - β_t) hα₀]
  · rw [Real.sq_sqrt h1β, smul_smul, ← add_smul]; congr 1; ring

/-- The clean-signal coefficient
$a_t = \frac{\sqrt{\bar{\alpha}_{t-1}}\,\beta_t}{1 - \bar{\alpha}_t}$ in the tractable DDPM
reverse posterior mean. -/
def ddpmReverseCoeffA (αBar_prev αBar_t β_t : ℝ) : ℝ :=
  (Real.sqrt αBar_prev * β_t) / (1 - αBar_t)

theorem ddpmReverseCoeffA_def (αBar_prev αBar_t β_t : ℝ) :
    ddpmReverseCoeffA αBar_prev αBar_t β_t = (Real.sqrt αBar_prev * β_t) / (1 - αBar_t) := by rfl

/-- The noisy-state coefficient
$b_t = \frac{\sqrt{\alpha_t}(1 - \bar{\alpha}_{t-1})}{1 - \bar{\alpha}_t}$ in the tractable DDPM
reverse posterior mean. -/
def ddpmReverseCoeffB (α_t αBar_prev αBar_t : ℝ) : ℝ :=
  (Real.sqrt α_t * (1 - αBar_prev)) / (1 - αBar_t)

theorem ddpmReverseCoeffB_def (α_t αBar_prev αBar_t : ℝ) :
    ddpmReverseCoeffB α_t αBar_prev αBar_t =
      (Real.sqrt α_t * (1 - αBar_prev)) / (1 - αBar_t) := by rfl

/-- The reverse posterior variance
$\tilde{\sigma}_t^2 = \frac{(1 - \alpha_t)(1 - \bar{\alpha}_{t-1})}{1 - \bar{\alpha}_t} =
\frac{\beta_t (1 - \bar{\alpha}_{t-1})}{1 - \bar{\alpha}_t}$ of the tractable DDPM reverse kernel
$q(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{x}_0)$. -/
def ddpmReverseVar (α_t αBar_prev αBar_t : ℝ) : ℝ :=
  ((1 - α_t) * (1 - αBar_prev)) / (1 - αBar_t)

theorem ddpmReverseVar_def (α_t αBar_prev αBar_t : ℝ) :
    ddpmReverseVar α_t αBar_prev αBar_t = ((1 - α_t) * (1 - αBar_prev)) / (1 - αBar_t) := by rfl

/-- The affine reverse posterior mean
$\tilde{\boldsymbol{\mu}}_t(\mathbf{x}_t, \mathbf{x}_0) = a_t\,\mathbf{x}_0 + b_t\,\mathbf{x}_t$. -/
def ddpmReverseMean {ι : Type*} (a_t b_t : ℝ) (x_t x0 : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι := a_t • x0 + b_t • x_t

theorem ddpmReverseMean_def {ι : Type*} (a_t b_t : ℝ) (x_t x0 : EuclideanSpace ℝ ι) :
    ddpmReverseMean a_t b_t x_t x0 = a_t • x0 + b_t • x_t := by rfl

@[simp, grind =]
theorem ddpmReverseMean_apply {ι : Type*} (a_t b_t : ℝ) (x_t x0 : EuclideanSpace ℝ ι) (i : ι) :
    ddpmReverseMean a_t b_t x_t x0 i = a_t * x0 i + b_t * x_t i := by rfl

/-- The reverse posterior mean $\tilde{\boldsymbol{\mu}}_t(\mathbf{x}_t, \mathbf{x}_0)$ is affine
with respect to convex combinations of the clean signal argument $\mathbf{x}_0$. -/
theorem ddpmReverseMean_affine {ι : Type*} (a_t b_t c₁ c₂ : ℝ) (hc : c₁ + c₂ = 1)
    (x_t x0₁ x0₂ : EuclideanSpace ℝ ι) :
    ddpmReverseMean a_t b_t x_t (c₁ • x0₁ + c₂ • x0₂) =
      c₁ • ddpmReverseMean a_t b_t x_t x0₁ + c₂ • ddpmReverseMean a_t b_t x_t x0₂ := by
  ext i
  simp only [ddpmReverseMean_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc a_t * (c₁ * x0₁ i + c₂ * x0₂ i) + b_t * x_t i
      = a_t * (c₁ * x0₁ i + c₂ * x0₂ i) + (c₁ + c₂) * (b_t * x_t i) := by rw [hc, one_mul]
    _ = c₁ * (a_t * x0₁ i + b_t * x_t i) + c₂ * (a_t * x0₂ i + b_t * x_t i) := by ring

/-- The tractable DDPM reverse posterior transition distribution
$q(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{x}_0) =
\mathcal{N}(\mathbf{x}_{t-1}; \tilde{\boldsymbol{\mu}}_t(\mathbf{x}_t, \mathbf{x}_0),
\tilde{\sigma}_t^2 \mathbf{I})$. -/
def ddpmReverseMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a_t b_t σTilde_t : ℝ) (x_t x0 : EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian (ddpmReverseMean a_t b_t x_t x0)
    ((σTilde_t ^ 2) • (1 : Matrix ι ι ℝ))

theorem ddpmReverseMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a_t b_t σTilde_t : ℝ) (x_t x0 : EuclideanSpace ℝ ι) :
    ddpmReverseMeasure a_t b_t σTilde_t x_t x0 =
      ProbabilityTheory.multivariateGaussian (ddpmReverseMean a_t b_t x_t x0)
        ((σTilde_t ^ 2) • (1 : Matrix ι ι ℝ)) := by rfl

scoped instance isProbabilityMeasure_ddpmReverseMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a_t b_t σTilde_t : ℝ) (x_t x0 : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (ddpmReverseMeasure a_t b_t σTilde_t x_t x0) := by
  rw [ddpmReverseMeasure_def]; infer_instance

/-- Markov transition kernel $(\mathbf{x}_t, \mathbf{x}_0) \mapsto
q(\cdot \mid \mathbf{x}_t, \mathbf{x}_0)$ of the tractable DDPM reverse posterior transition. -/
def ddpmReverseKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a_t b_t σTilde_t : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun p := ddpmReverseMeasure a_t b_t σTilde_t p.1 p.2
  measurable' :=
    ProbabilityTheory.measurable_multivariateGaussian.comp
      ((((Continuous.const_smul continuous_snd a_t).add
        (Continuous.const_smul continuous_fst b_t)).measurable).prodMk measurable_const)

@[simp, grind =]
theorem ddpmReverseKernel_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a_t b_t σTilde_t : ℝ) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ddpmReverseKernel a_t b_t σTilde_t p = ddpmReverseMeasure a_t b_t σTilde_t p.1 p.2 := by rfl

scoped instance isMarkovKernel_ddpmReverseKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a_t b_t σTilde_t : ℝ) :
    ProbabilityTheory.IsMarkovKernel (ddpmReverseKernel (ι := ι) a_t b_t σTilde_t) :=
  ⟨fun p ↦ isProbabilityMeasure_ddpmReverseMeasure a_t b_t σTilde_t p.1 p.2⟩

@[simp, grind =]
theorem integral_id_ddpmReverseMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a_t b_t σTilde_t : ℝ) (x_t x0 : EuclideanSpace ℝ ι) :
    ∫ x_prev, x_prev ∂(ddpmReverseMeasure a_t b_t σTilde_t x_t x0) =
      ddpmReverseMean a_t b_t x_t x0 := by simp [ddpmReverseMeasure]

/-- Under $\alpha_t = 1 - \beta_t$ and $\bar{\alpha}_t = \alpha_t \bar{\alpha}_{t-1}$ with
$0 < \beta_t < 1$ and $0 \le \bar{\alpha}_{t-1} < 1$, the reverse variance
$\tilde{\sigma}_t^2 = \mathrm{ddpmReverseVar}(\alpha_t, \bar{\alpha}_{t-1}, \bar{\alpha}_t)$ is
strictly positive. -/
theorem ddpmReverseVar_pos {α_t αBar_prev αBar_t β_t : ℝ}
    (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 < β_t) (hβ₁ : β_t < 1) (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev < 1) :
    0 < ddpmReverseVar α_t αBar_prev αBar_t := by
  have h1α : 1 - α_t = β_t := by linarith
  have hα_pos : 0 < α_t := by linarith
  have hαBar_lt : αBar_t < 1 := by rw [hαBar]; nlinarith
  rw [ddpmReverseVar, h1α]
  exact div_pos (mul_pos hβ₀ (sub_pos.mpr hαPrev₁)) (sub_pos.mpr hαBar_lt)

/-- Bayesian Gaussian precision identity for the DDPM reverse transition: under
$\alpha_t = 1 - \beta_t$ and $\bar{\alpha}_t = \alpha_t \bar{\alpha}_{t-1}$, the precision
$(\tilde{\sigma}_t^2)^{-1}$ equals the sum of the prior precision $(1 - \bar{\alpha}_{t-1})^{-1}$
from $q(\mathbf{x}_{t-1} \mid \mathbf{x}_0)$ and the forward transition precision
$\alpha_t / \beta_t$ from $q(\mathbf{x}_t \mid \mathbf{x}_{t-1})$. -/
theorem ddpmReverseVar_inv_eq_precision_sum {α_t αBar_prev αBar_t β_t : ℝ}
    (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 < β_t) {_hβ₁ : β_t < 1} (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev < 1) :
    (ddpmReverseVar α_t αBar_prev αBar_t)⁻¹ = (1 - αBar_prev)⁻¹ + α_t / β_t := by
  have hα_lt : α_t < 1 := by linarith
  have h1αBar : 1 - αBar_t ≠ 0 :=
    (sub_pos.mpr (hαBar ▸ (mul_le_of_le_one_left hαPrev₀ hα_lt.le).trans_lt hαPrev₁)).ne'
  have h1αPrev : 1 - αBar_prev ≠ 0 := (sub_pos.mpr hαPrev₁).ne'
  have hβ_ne : β_t ≠ 0 := hβ₀.ne'
  refine inv_eq_of_mul_eq_one_right ?_
  rw [ddpmReverseVar]; field_simp [h1αBar, h1αPrev, hβ_ne]; rw [hαBar, hα]; ring

/-- Bayesian Gaussian mean identity for the DDPM reverse transition: under
$\alpha_t = 1 - \beta_t$ and $\bar{\alpha}_t = \alpha_t \bar{\alpha}_{t-1}$, multiplying the
precision-weighted combination of $\sqrt{\bar{\alpha}_{t-1}}\,\mathbf{x}_0$ and $\mathbf{x}_t$ by
the posterior variance $\tilde{\sigma}_t^2$ yields the affine reverse mean
$a_t\,\mathbf{x}_0 + b_t\,\mathbf{x}_t$. -/
theorem ddpmReverseMean_eq_precision_weighted_mean {ι : Type*}
    {α_t αBar_prev αBar_t β_t : ℝ}
    (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 < β_t) {_hβ₁ : β_t < 1} (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev < 1)
    (x_t x0 : EuclideanSpace ℝ ι) :
    ddpmReverseVar α_t αBar_prev αBar_t •
      ((1 - αBar_prev)⁻¹ • (Real.sqrt αBar_prev • x0) + (Real.sqrt α_t / β_t) • x_t) =
      ddpmReverseMean (ddpmReverseCoeffA αBar_prev αBar_t β_t)
        (ddpmReverseCoeffB α_t αBar_prev αBar_t) x_t x0 := by
  have hα_lt : α_t < 1 := by linarith
  have h1αBar : 1 - αBar_t ≠ 0 :=
    (sub_pos.mpr (hαBar ▸ (mul_le_of_le_one_left hαPrev₀ hα_lt.le).trans_lt hαPrev₁)).ne'
  have h1α : 1 - α_t = β_t := by linarith
  have h1αPrev : 1 - αBar_prev ≠ 0 := (sub_pos.mpr hαPrev₁).ne'
  have hβ_ne : β_t ≠ 0 := hβ₀.ne'
  rw [smul_add, smul_smul, smul_smul, smul_smul, ddpmReverseMean, ddpmReverseVar,
    ddpmReverseCoeffA, ddpmReverseCoeffB, h1α]
  congr 1
  · congr 1; refine mul_right_cancel₀ h1αBar ?_; field_simp [h1αBar, h1αPrev]
  · congr 1; refine mul_right_cancel₀ h1αBar ?_; field_simp [h1αBar, hβ_ne]

/-- Tweedie's formula estimating the clean signal $\hat{\mathbf{x}}_{0|t}$ from the noisy state
$\mathbf{x}_t$ and the predicted noise $\boldsymbol{\epsilon}_\theta(\mathbf{x}_t, t)$:
$$\hat{\mathbf{x}}_{0|t} = \frac{1}{\sqrt{\bar{\alpha}_t}}
  \left(\mathbf{x}_t - \sqrt{1 - \bar{\alpha}_t}\,\boldsymbol{\epsilon}_\theta\right).$$ -/
def tweedieCleanEstimate {ι : Type*} (αBar_t : ℝ)
    (x_t eps_theta : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (1 / Real.sqrt αBar_t) • (x_t - Real.sqrt (1 - αBar_t) • eps_theta)

theorem tweedieCleanEstimate_def {ι : Type*} (αBar_t : ℝ)
    (x_t eps_theta : EuclideanSpace ℝ ι) :
    tweedieCleanEstimate αBar_t x_t eps_theta =
      (1 / Real.sqrt αBar_t) • (x_t - Real.sqrt (1 - αBar_t) • eps_theta) := by rfl

@[simp, grind =]
theorem tweedieCleanEstimate_apply {ι : Type*} (αBar_t : ℝ)
    (x_t eps_theta : EuclideanSpace ℝ ι) (i : ι) :
    tweedieCleanEstimate αBar_t x_t eps_theta i =
      (1 / Real.sqrt αBar_t) * (x_t i - Real.sqrt (1 - αBar_t) * eps_theta i) := by rfl

/-- Exact signal recovery under Tweedie's formula when $\mathbf{x}_t =
\sqrt{\bar{\alpha}_t}\,\mathbf{x}_0 + \sqrt{1 - \bar{\alpha}_t}\,\boldsymbol{\epsilon}$ and
$0 < \bar{\alpha}_t \le 1$. -/
@[simp, grind =]
theorem tweedieCleanEstimate_exact {ι : Type*} {αBar_t : ℝ} (hα : 0 < αBar_t) {_hα₁ : αBar_t ≤ 1}
    (x0 eps_theta : EuclideanSpace ℝ ι) :
    tweedieCleanEstimate αBar_t
      (Real.sqrt αBar_t • x0 + Real.sqrt (1 - αBar_t) • eps_theta) eps_theta = x0 := by
  have hsqrt : Real.sqrt αBar_t ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  rw [tweedieCleanEstimate, add_sub_cancel_right, smul_smul, one_div_mul_cancel hsqrt, one_smul]

/-- The DDPM reverse sampling transition rule
$\mathbf{x}_{t-1} = \tilde{\boldsymbol{\mu}}_t(\mathbf{x}_t, \mathbf{x}_0) +
\tilde{\sigma}_t\,\mathbf{z}$ for $\mathbf{z} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$. -/
def ddpmSamplingStep {ι : Type*} (a_t b_t σTilde_t : ℝ)
    (x_t x0 z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ddpmReverseMean a_t b_t x_t x0 + σTilde_t • z

theorem ddpmSamplingStep_def {ι : Type*} (a_t b_t σTilde_t : ℝ)
    (x_t x0 z : EuclideanSpace ℝ ι) :
    ddpmSamplingStep a_t b_t σTilde_t x_t x0 z =
      ddpmReverseMean a_t b_t x_t x0 + σTilde_t • z := by rfl

@[simp, grind =]
theorem ddpmSamplingStep_apply {ι : Type*} (a_t b_t σTilde_t : ℝ)
    (x_t x0 z : EuclideanSpace ℝ ι) (i : ι) :
    ddpmSamplingStep a_t b_t σTilde_t x_t x0 z i =
      ddpmReverseMean a_t b_t x_t x0 i + σTilde_t * z i := by rfl

@[simp, grind =]
theorem ddpmSamplingStep_zero_noise {ι : Type*} (a_t b_t σTilde_t : ℝ)
    (x_t x0 : EuclideanSpace ℝ ι) :
    ddpmSamplingStep a_t b_t σTilde_t x_t x0 0 = ddpmReverseMean a_t b_t x_t x0 := by
  simp [ddpmSamplingStep]

/-- Pushing forward a standard Gaussian vector $\mathbf{z} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$
under the DDPM reverse sampling step
$\mathbf{z} \mapsto \tilde{\boldsymbol{\mu}}_t(\mathbf{x}_t, \mathbf{x}_0) +
\tilde{\sigma}_t\,\mathbf{z}$ produces the reverse transition distribution
`ddpmReverseMeasure a_t b_t σTilde_t x_t x0`. -/
theorem map_ddpmSamplingStep_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a_t b_t σTilde_t : ℝ) (x_t x0 : EuclideanSpace ℝ ι) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map
      (ddpmSamplingStep a_t b_t σTilde_t x_t x0) =
      ddpmReverseMeasure a_t b_t σTilde_t x_t x0 := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one
    (ddpmReverseMean a_t b_t x_t x0) σTilde_t
  rw [ProbabilityTheory.multivariateGaussian_zero_one, smul_zero, add_zero] at h
  exact h

end Papers.arxiv_2512_20108
