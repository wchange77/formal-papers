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

public import Papers.arxiv_2512_20108.PosteriorReverse.ConditionalIndep
public import Papers.arxiv_2512_20108.PosteriorReverse.Mixture

/-!
# Posterior Reverse Diffusion Structure

This module formalizes Section III (Measurement-Conditioned Posterior Inference for Spectrum
Reconstruction) of *Generative Spectrum Cartography: Unified Reconstruction and Active Sensing via
Diffusion Models* (`arXiv:2512.20108v2`, `IEEE_TAES_regular_template_latex.tex`), re-exporting
`Papers.arxiv_2512_20108.PosteriorReverse.Disintegration`,
`Papers.arxiv_2512_20108.PosteriorReverse.ConditionalIndep`, and
`Papers.arxiv_2512_20108.PosteriorReverse.Mixture`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.ddpmConditionalMarginalMeasure`,
  `Papers.arxiv_2512_20108.ddpmForwardStepKernel_comp_conditionalMarginal`: conditional step-$t$
  noisy marginal distribution $p(\mathbf{x}_t \mid \mathbf{y})$ and its forward recursion.
* `Papers.arxiv_2512_20108.ddpmExactBayesianReverseKernel`,
  `Papers.arxiv_2512_20108.ddpmExactBayesianReverseKernel_comp_conditionalMarginal`,
  `Papers.arxiv_2512_20108.ddpmExactBayesianReverseKernel_ae_eq_posteriorExactReverse`: exact
  Bayesian reverse kernel, marginal preservation, and exact marginalized mixture representation.
* `Papers.arxiv_2512_20108.ddpmExactBayesianReverseChain`,
  `Papers.arxiv_2512_20108.ddpmExactBayesianReverseChain_eq_posterior`: multi-step exact
  Bayesian reverse chain recovery of $\pi_{0 \mid y}$ at $t = 0$.
* `Papers.arxiv_2512_20108.posteriorMarginalizedReverseKernel`,
  `Papers.arxiv_2512_20108.condDistrib_jointDiffusionObsMeasure_posteriorExactReverse`,
  `Papers.arxiv_2512_20108.thm_posterior_reverse_mean`: unified Section III posterior reverse
  structure theorem combining conditional-independence drop-$\mathbf{y}$, mixture expectation,
  unique MMSE optimality, and exact Bayesian reverse chain recovery.

## Source correspondence

* `IEEE_TAES_regular_template_latex.tex`, Section III (`lines 528–639`):
  `\label{eq:posterior_marginal_recursion}`, `\label{eq:posterior_reverse_mean_def}`. Note that `v2`
  Eq. `\eqref{eq:posterior_reverse_dirac}` explicitly uses `\approx`, while the earlier `v1`
  `thm:posterior_reverse_mean` is commented out at `lines 805–857`; `thm_posterior_reverse_mean`,
  `posteriorExactReverseMeasure_multivariateGaussian`, and
  `ddpmExactBayesianReverseChain_eq_posterior` formalize the exact conditional reverse
  distribution, mixture mean, covariance inflation
  $\tilde{\sigma}_t^2 \mathbf{I} + a_t^2 \boldsymbol{\Sigma}_{0 \mid t, y}$, and exact
  multi-step Bayesian reverse chain recovery (and the finite-$T$ fixed-variance plug-in
  counterexample is in `Papers.arxiv_2512_20108.LinearPosterior`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-! ### 3. Conditional marginals, marginalized reverse kernels, and exact posterior chain -/

section PosteriorReverseChain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma measurable_ddpmReverseMeasure_right (a_t b_t σTilde_t : ℝ)
    (x_t : EuclideanSpace ℝ ι) :
    Measurable (fun x0 : EuclideanSpace ℝ ι ↦ ddpmReverseMeasure a_t b_t σTilde_t x_t x0) := by
  have hfun : (fun x0 : EuclideanSpace ℝ ι ↦ ddpmReverseMeasure a_t b_t σTilde_t x_t x0) =
      (ddpmReverseKernel a_t b_t σTilde_t) ∘ (fun x0 ↦ (x_t, x0)) :=
    funext fun x0 ↦ (ddpmReverseKernel_apply a_t b_t σTilde_t (x_t, x0)).symm
  rw [hfun]
  exact (Kernel.measurable (ddpmReverseKernel a_t b_t σTilde_t)).comp
    (measurable_const.prodMk measurable_id)

/-- Conditional step-$t$ noisy marginal distribution $p(\mathbf{x}_t \mid \mathbf{y}) =
q(\mathbf{x}_t \mid \mathbf{x}_0) \circ_{\mathrm{m}} \pi_{0 \mid y}$ induced by pushing a
clean-signal posterior $\pi_{0 \mid y}$ through `ddpmForwardMarginalKernel (ddpmAlphaBar β t)`. -/
def ddpmConditionalMarginalMeasure (β : ℕ → ℝ) (t : ℕ) (π0_y : Measure (EuclideanSpace ℝ ι)) :
    Measure (EuclideanSpace ℝ ι) :=
  ddpmForwardMarginalKernel (ddpmAlphaBar β t) ∘ₘ π0_y

theorem ddpmConditionalMarginalMeasure_def (β : ℕ → ℝ) (t : ℕ)
    (π0_y : Measure (EuclideanSpace ℝ ι)) :
    ddpmConditionalMarginalMeasure β t π0_y =
      ddpmForwardMarginalKernel (ddpmAlphaBar β t) ∘ₘ π0_y := by
  rfl

@[simp, grind =]
theorem ddpmConditionalMarginalMeasure_zero (β : ℕ → ℝ) (π0_y : Measure (EuclideanSpace ℝ ι)) :
    ddpmConditionalMarginalMeasure β 0 π0_y = π0_y := by
  rw [ddpmConditionalMarginalMeasure_def, ddpmAlphaBar_zero, ddpmForwardMarginalKernel_one,
    Measure.id_comp]

scoped instance isProbabilityMeasure_ddpmConditionalMarginalMeasure (β : ℕ → ℝ) (t : ℕ)
    (π0_y : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π0_y] :
    IsProbabilityMeasure (ddpmConditionalMarginalMeasure β t π0_y) := by
  rw [ddpmConditionalMarginalMeasure_def]; infer_instance

scoped instance isFiniteMeasure_ddpmConditionalMarginalMeasure (β : ℕ → ℝ) (t : ℕ)
    (π0_y : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π0_y] :
    IsFiniteMeasure (ddpmConditionalMarginalMeasure β t π0_y) := by
  rw [ddpmConditionalMarginalMeasure_def]; infer_instance

/-- Forward recursion for the conditional DDPM noisy marginals: pushing forward
`ddpmConditionalMarginalMeasure β t π0_y` by `ddpmForwardStepKernel (β (t + 1))` yields
`ddpmConditionalMarginalMeasure β (t + 1) π0_y`. -/
theorem ddpmForwardStepKernel_comp_conditionalMarginal {β : ℕ → ℝ} {t : ℕ}
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ t + 1 → 0 ≤ β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ t + 1 → β s ≤ 1)
    (π0_y : Measure (EuclideanSpace ℝ ι)) :
    ddpmForwardStepKernel (β (t + 1)) ∘ₘ ddpmConditionalMarginalMeasure β t π0_y =
      ddpmConditionalMarginalMeasure β (t + 1) π0_y := by
  have hαPrev_nonneg : 0 ≤ ddpmAlphaBar β t :=
    ddpmAlphaBar_nonneg (fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (Nat.le_succ_of_le hs₂))
  have hαPrev_le : ddpmAlphaBar β t ≤ 1 :=
    ddpmAlphaBar_le_one (fun s hs₁ hs₂ ↦ hβ₀ s hs₁ (Nat.le_succ_of_le hs₂))
      (fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (Nat.le_succ_of_le hs₂))
  rw [ddpmConditionalMarginalMeasure_def, Measure.comp_assoc,
    ddpmForwardStepKernel_comp_marginalKernel (α_t := 1 - β (t + 1))
      (αBar_t := ddpmAlphaBar β (t + 1)) rfl (ddpmAlphaBar_succ β t)
      (hβ₀ (t + 1) (Nat.succ_pos t) le_rfl) (hβ₁ (t + 1) (Nat.succ_pos t) le_rfl)
      hαPrev_nonneg hαPrev_le,
    ← ddpmConditionalMarginalMeasure_def]

/-- Exact Bayesian step-$t$ reverse kernel
`(ddpmForwardStepKernel (β t))†(ddpmConditionalMarginalMeasure β (t - 1) π0_y)` reversing the
forward transition from step $t - 1$ to step $t$ under clean-signal posterior $\pi_{0 \mid y}$,
defined for diffusion steps $1 \le t$. -/
def ddpmExactBayesianReverseKernel (β : ℕ → ℝ) (t : ℕ) (_ht : 1 ≤ t)
    (π0_y : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π0_y] :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  (ddpmForwardStepKernel (β t))†(ddpmConditionalMarginalMeasure β (t - 1) π0_y)

theorem ddpmExactBayesianReverseKernel_def (β : ℕ → ℝ) (t : ℕ) (ht : 1 ≤ t)
    (π0_y : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π0_y] :
    ddpmExactBayesianReverseKernel β t ht π0_y =
      (ddpmForwardStepKernel (β t))†(ddpmConditionalMarginalMeasure β (t - 1) π0_y) := by
  rfl

scoped instance isMarkovKernel_ddpmExactBayesianReverseKernel (β : ℕ → ℝ) (t : ℕ) (ht : 1 ≤ t)
    (π0_y : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π0_y] :
    ProbabilityTheory.IsMarkovKernel (ddpmExactBayesianReverseKernel β t ht π0_y) := by
  rw [ddpmExactBayesianReverseKernel_def]; infer_instance

/-- One-step marginal preservation of the exact Bayesian reverse kernel: applying
`ddpmExactBayesianReverseKernel β (t + 1) (Nat.succ_pos t) π0_y` to the step-$(t + 1)$ conditional
marginal recovers the step-$t$ conditional marginal `ddpmConditionalMarginalMeasure β t π0_y`. -/
theorem ddpmExactBayesianReverseKernel_comp_conditionalMarginal {β : ℕ → ℝ} {t : ℕ}
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ t + 1 → 0 ≤ β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ t + 1 → β s ≤ 1)
    (π0_y : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π0_y] :
    ddpmExactBayesianReverseKernel β (t + 1) (Nat.succ_pos t) π0_y ∘ₘ
        ddpmConditionalMarginalMeasure β (t + 1) π0_y =
      ddpmConditionalMarginalMeasure β t π0_y := by
  rw [ddpmExactBayesianReverseKernel_def, Nat.add_sub_cancel,
    ← ddpmForwardStepKernel_comp_conditionalMarginal hβ₀ hβ₁ π0_y,
    ProbabilityTheory.posterior_comp_self]

/-- Multi-step exact Bayesian reverse diffusion chain running downward from diffusion step $T$ to
step $0$, mapping an initial step-$T$ state distribution to the resulting step-$0$ distribution. -/
def ddpmExactBayesianReverseChain (β : ℕ → ℝ) (π0_y : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure π0_y] :
    ℕ → Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι)
  | 0, μ => μ
  | t + 1, μ =>
      ddpmExactBayesianReverseChain β π0_y t
        (ddpmExactBayesianReverseKernel β (t + 1) (Nat.succ_pos t) π0_y ∘ₘ μ)

@[simp, grind =]
theorem ddpmExactBayesianReverseChain_zero (β : ℕ → ℝ) (π0_y : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure π0_y] (μ : Measure (EuclideanSpace ℝ ι)) :
    ddpmExactBayesianReverseChain β π0_y 0 μ = μ := by
  rfl

@[simp, grind =]
theorem ddpmExactBayesianReverseChain_succ (β : ℕ → ℝ) (π0_y : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure π0_y] (t : ℕ) (μ : Measure (EuclideanSpace ℝ ι)) :
    ddpmExactBayesianReverseChain β π0_y (t + 1) μ =
      ddpmExactBayesianReverseChain β π0_y t
        (ddpmExactBayesianReverseKernel β (t + 1) (Nat.succ_pos t) π0_y ∘ₘ μ) := by
  rfl

/-- Iterating `ddpmExactBayesianReverseChain` from step $T$ down to step $0$ starting from the
step-$T$ conditional marginal $p(\mathbf{x}_T \mid \mathbf{y})$ yields the exact clean-signal
posterior $\pi_{0 \mid y} = p(\mathbf{x}_0 \mid \mathbf{y})$ at $t = 0$. -/
theorem ddpmExactBayesianReverseChain_eq_posterior {β : ℕ → ℝ} {T : ℕ}
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ T → 0 ≤ β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ T → β s ≤ 1)
    (π0_y : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π0_y] :
    ddpmExactBayesianReverseChain β π0_y T (ddpmConditionalMarginalMeasure β T π0_y) = π0_y := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [ddpmExactBayesianReverseChain_succ,
      ddpmExactBayesianReverseKernel_comp_conditionalMarginal hβ₀ hβ₁ π0_y]
    exact ih (fun s hs₁ hs₂ ↦ hβ₀ s hs₁ (Nat.le_succ_of_le hs₂))
      (fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (Nat.le_succ_of_le hs₂))

/-- Exact marginalized-kernel representation of `ddpmExactBayesianReverseKernel`: for any
valid DDPM step $1 \le t$ with $0 < \beta_s < 1$ ($1 \le s \le t$) and any finite clean-signal
posterior $\pi_{0 \mid y}$, the step-$t$ exact Bayesian reverse kernel
`ddpmExactBayesianReverseKernel β t ht π0_y` agrees `ddpmConditionalMarginalMeasure β t π0_y`-almost
everywhere with the marginalized DDPM transition
$\mathbf{x}_t \mapsto \mathrm{posteriorExactReverseMeasure}\,a_t\,b_t\,\tilde{\sigma}_t\,
\mathbf{x}_t\,((\mathrm{ddpmForwardMarginalKernel}\,\bar{\alpha}_t)^\dagger
\pi_{0 \mid y}(\mathbf{x}_t))$. -/
theorem ddpmExactBayesianReverseKernel_ae_eq_posteriorExactReverse
    {β : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s < 1)
    (π0_y : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π0_y] :
    let α_t := ddpmAlpha (β t)
    let αBar_prev := ddpmAlphaBar β (t - 1)
    let αBar_t := ddpmAlphaBar β t
    let a_t := ddpmReverseCoeffA αBar_prev αBar_t (β t)
    let b_t := ddpmReverseCoeffB α_t αBar_prev αBar_t
    let σTilde_t := Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)
    let κ_x0 := (ddpmForwardMarginalKernel αBar_t)†π0_y
    ddpmExactBayesianReverseKernel β t ht π0_y =ᵐ[ddpmConditionalMarginalMeasure β t π0_y]
      fun x_t ↦ posteriorExactReverseMeasure a_t b_t σTilde_t x_t (κ_x0 x_t) := by
  intro α_t αBar_prev αBar_t a_t b_t σTilde_t κ_x0
  have ht_eq : t - 1 + 1 = t := Nat.sub_add_cancel ht
  have hαBar_rec : αBar_t = α_t * αBar_prev := by
    rw [show αBar_t = ddpmAlphaBar β (t - 1 + 1) by rw [ht_eq], ddpmAlphaBar_succ, ht_eq,
      ← ddpmAlpha_def]
  have hαPrev₀ : 0 ≤ αBar_prev :=
    (ddpmAlphaBar_pos fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (hs₂.trans (Nat.sub_le t 1))).le
  have hαPrev₁ : αBar_prev ≤ 1 := ddpmAlphaBar_le_one
    (fun s hs₁ hs₂ ↦ (hβ₀ s hs₁ (hs₂.trans (Nat.sub_le t 1))).le)
    (fun s hs₁ hs₂ ↦ (hβ₁ s hs₁ (hs₂.trans (Nat.sub_le t 1))).le)
  let η : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
    ddpmReverseKernel a_t b_t σTilde_t ∘ₖ (Kernel.id ×ₖ κ_x0)
  have hη_apply : ∀ x_t : EuclideanSpace ℝ ι,
      η x_t = posteriorExactReverseMeasure a_t b_t σTilde_t x_t (κ_x0 x_t) := fun x_t ↦ by
    ext s hs
    rw [Kernel.comp_apply' _ _ _ hs, Kernel.prod_apply, Kernel.id_apply,
      posteriorExactReverseMeasure_def,
      Measure.bind_apply hs (measurable_ddpmReverseMeasure_right a_t b_t σTilde_t x_t).aemeasurable,
      lintegral_prod _ (Kernel.measurable_coe _ hs).aemeasurable, lintegral_dirac]
    exact lintegral_congr fun x0 ↦
      congrArg (· s) (ddpmReverseKernel_apply a_t b_t σTilde_t (x_t, x0))
  have hmarg : ddpmForwardStepKernel (β t) ∘ₘ ddpmConditionalMarginalMeasure β (t - 1) π0_y =
      ddpmConditionalMarginalMeasure β t π0_y := by
    have h0 := ddpmForwardStepKernel_comp_conditionalMarginal (β := β) (t := t - 1)
      (fun s hs₁ hs₂ ↦ (hβ₀ s hs₁ (by omega)).le)
      (fun s hs₁ hs₂ ↦ (hβ₁ s hs₁ (by omega)).le) π0_y
    rwa [ht_eq] at h0
  have hae : η =ᵐ[ddpmConditionalMarginalMeasure β t π0_y]
      ddpmExactBayesianReverseKernel β t ht π0_y := by
    rw [ddpmExactBayesianReverseKernel_def, ← hmarg]
    refine ProbabilityTheory.ae_eq_posterior_of_compProd_eq ?_
    rw [hmarg]; ext s hs
    let s' : Set ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) :=
      {r | (r.1.1, r.2) ∈ s}
    have hmeas_g : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ddpmReverseKernel a_t b_t σTilde_t p (Prod.mk p ⁻¹' s')) :=
      Kernel.measurable_kernel_prodMk_left (hs.preimage (by fun_prop))
    rw [Measure.compProd_apply hs, Measure.map_apply measurable_swap hs,
      Measure.compProd_apply (hs.preimage measurable_swap),
      ddpmConditionalMarginalMeasure_def β (t - 1), Measure.lintegral_bind (Kernel.aemeasurable _)
        (Kernel.measurable_kernel_prodMk_left (hs.preimage measurable_swap)).aemeasurable]
    have hlhs_fib : ∀ x_t : EuclideanSpace ℝ ι, η x_t (Prod.mk x_t ⁻¹' s) =
        ∫⁻ x0, ddpmReverseKernel a_t b_t σTilde_t (x_t, x0) (Prod.mk (x_t, x0) ⁻¹' s')
          ∂(κ_x0 x_t) := fun x_t ↦ by
      rw [hη_apply, posteriorExactReverseMeasure_def, Measure.bind_apply (hs.preimage (by fun_prop))
        (measurable_ddpmReverseMeasure_right a_t b_t σTilde_t x_t).aemeasurable]
      exact lintegral_congr fun x0 ↦ by rw [ddpmReverseKernel_apply]; rfl
    have hrhs_fib : ∀ x0 : EuclideanSpace ℝ ι,
        ∫⁻ x_prev, ddpmForwardStepKernel (β t) x_prev
            (Prod.mk x_prev ⁻¹' (Prod.swap ⁻¹' s)) ∂ddpmForwardMarginalKernel αBar_prev x0 =
          ∫⁻ x_t, ddpmReverseKernel a_t b_t σTilde_t (x_t, x0)
            (Prod.mk (x_t, x0) ⁻¹' s') ∂ddpmForwardMarginalKernel αBar_t x0 := fun x0 ↦ by
      have hswap := congrArg (fun μ ↦ μ s)
        (compProd_ddpmReverseTransitionKernel_eq_map_swap (ddpmAlpha_def (β t)) hαBar_rec
          (hβ₀ t ht le_rfl) (hβ₁ t ht le_rfl) hαPrev₀ hαPrev₁ x0)
      rw [Measure.compProd_apply hs, Measure.map_apply measurable_swap hs,
        Measure.compProd_apply (hs.preimage measurable_swap)] at hswap
      rw [ddpmForwardMarginalKernel_apply, ddpmForwardMarginalKernel_apply, ← hswap]
      exact lintegral_congr fun x_t ↦ by
        rw [ddpmReverseTransitionKernel_apply, ddpmReverseKernel_apply]; rfl
    rw [lintegral_congr hlhs_fib, lintegral_congr hrhs_fib, ddpmConditionalMarginalMeasure_def,
      ← Measure.lintegral_compProd hmeas_g, ProbabilityTheory.compProd_posterior_eq_map_swap,
      lintegral_map hmeas_g measurable_swap]
    exact Measure.lintegral_compProd (hmeas_g.comp measurable_swap)
  filter_upwards [hae] with x_t hx_t
  exact hx_t.symm.trans (hη_apply x_t)

/-- Markov transition kernel $(\mathbf{x}_t, \mathbf{y}) \mapsto
\mathrm{posteriorExactReverseMeasure}\,a_t\,b_t\,\tilde{\sigma}_t\,\mathbf{x}_t\,
(\kappa_{x_0}(\mathbf{x}_t, \mathbf{y}))$ obtained by marginalizing `ddpmReverseKernel` over a
conditional clean-signal kernel $\kappa_{x_0}$. -/
def posteriorMarginalizedReverseKernel {Y : Type*} [MeasurableSpace Y] (a_t b_t σTilde_t : ℝ)
    (κ_x0 : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι × Y) (EuclideanSpace ℝ ι)) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι × Y) (EuclideanSpace ℝ ι) :=
  ddpmReverseKernel a_t b_t σTilde_t ∘ₖ
    (Kernel.deterministic Prod.fst measurable_fst ×ₖ κ_x0)

scoped instance isMarkovKernel_posteriorMarginalizedReverseKernel {Y : Type*} [MeasurableSpace Y]
    (a_t b_t σTilde_t : ℝ)
    (κ_x0 : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι × Y) (EuclideanSpace ℝ ι))
    [IsMarkovKernel κ_x0] :
    ProbabilityTheory.IsMarkovKernel
      (posteriorMarginalizedReverseKernel a_t b_t σTilde_t κ_x0) := by
  unfold posteriorMarginalizedReverseKernel
  infer_instance

@[simp, grind =]
theorem posteriorMarginalizedReverseKernel_apply {Y : Type*} [MeasurableSpace Y]
    (a_t b_t σTilde_t : ℝ)
    (κ_x0 : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι × Y) (EuclideanSpace ℝ ι))
    [IsMarkovKernel κ_x0] (q : EuclideanSpace ℝ ι × Y) :
    posteriorMarginalizedReverseKernel a_t b_t σTilde_t κ_x0 q =
      posteriorExactReverseMeasure a_t b_t σTilde_t q.1 (κ_x0 q) := by
  ext s hs
  rw [posteriorMarginalizedReverseKernel, Kernel.comp_apply' _ _ _ hs, Kernel.prod_apply,
    Kernel.deterministic_apply, posteriorExactReverseMeasure_def,
    Measure.bind_apply hs (measurable_ddpmReverseMeasure_right a_t b_t σTilde_t q.1).aemeasurable,
    lintegral_prod _ (Kernel.measurable_coe _ hs).aemeasurable, lintegral_dirac]
  exact lintegral_congr fun x0 ↦ congrArg (· s) (ddpmReverseKernel_apply a_t b_t σTilde_t (q.1, x0))

/-- Exact marginalized one-step posterior reverse kernel identity on `jointDiffusionObsMeasure`:
conditioning $\mathbf{x}_{t-1}$ on $(\mathbf{x}_t, \mathbf{y})$ equals marginalizing the
$\mathbf{y}$-independent DDPM reverse transition $q(\mathbf{x}_{t-1} \mid \mathbf{x}_t,
\mathbf{x}_0)$ over the conditional clean-signal posterior
$p(\mathbf{x}_0 \mid \mathbf{x}_t, \mathbf{y}) =
\mathrm{condDistrib}\,(\omega \mapsto \omega.1)\,(\omega \mapsto (\omega.2.1.2, \omega.2.2))\,P$
almost everywhere. -/
theorem condDistrib_jointDiffusionObsMeasure_posteriorExactReverse {Y : Type*} [MeasurableSpace Y]
    {α_t αBar_prev αBar_t β_t : ℝ} (hα : α_t = 1 - β_t) (hαBar : αBar_t = α_t * αBar_prev)
    (hβ₀ : 0 < β_t) (hβ₁ : β_t < 1) (hαPrev₀ : 0 ≤ αBar_prev) (hαPrev₁ : αBar_prev ≤ 1)
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π₀]
    (κ_obs : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) Y) [IsMarkovKernel κ_obs] :
    let P := jointDiffusionObsMeasure π₀ αBar_prev β_t κ_obs
    let κ_x0 := condDistrib (fun ω ↦ ω.1) (fun ω ↦ (ω.2.1.2, ω.2.2)) P
    condDistrib (fun ω ↦ ω.2.1.1) (fun ω ↦ (ω.2.1.2, ω.2.2)) P =ᵐ[
      P.map (fun ω ↦ (ω.2.1.2, ω.2.2))]
      posteriorMarginalizedReverseKernel
        (ddpmReverseCoeffA αBar_prev αBar_t β_t)
        (ddpmReverseCoeffB α_t αBar_prev αBar_t)
        (Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)) κ_x0 := by
  set P := jointDiffusionObsMeasure π₀ αBar_prev β_t κ_obs
  set a_t := ddpmReverseCoeffA αBar_prev αBar_t β_t
  set b_t := ddpmReverseCoeffB α_t αBar_prev αBar_t
  set σTilde_t := Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)
  let Z : EuclideanSpace ℝ ι × ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y) →
      EuclideanSpace ℝ ι × Y := fun ω ↦ (ω.2.1.2, ω.2.2)
  let X0 : EuclideanSpace ℝ ι × ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y) →
      EuclideanSpace ℝ ι := fun ω ↦ ω.1
  let κ_x0 := condDistrib X0 Z P
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (by fun_prop) (by fun_prop) ?_
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply (by fun_prop) hs]
  let s' : Set ((EuclideanSpace ℝ ι × Y × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) :=
    {r | ((r.1.1, r.1.2.1), r.2) ∈ s}
  have hs' : MeasurableSet s' := hs.preimage (by fun_prop)
  have hdrop := congrArg (fun μ ↦ μ s')
    (map_jointDiffusionObsMeasure_eq_compProd_drop_obs hα hαBar hβ₀ hβ₁ hαPrev₀ hαPrev₁ π₀ κ_obs)
  rw [Measure.map_apply (by fun_prop) hs', Measure.compProd_apply hs',
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs') (by fun_prop)] at hdrop
  have hlhs : ((fun x : EuclideanSpace ℝ ι × ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y) ↦
        (Z x, x.2.1.1)) ⁻¹' s) =
      ((fun ω : EuclideanSpace ℝ ι × ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × Y) ↦
        ((ω.2.1.2, ω.2.2, ω.1), ω.2.1.1)) ⁻¹' s') := rfl
  rw [hlhs, hdrop]
  have hrhs_fib : ∀ q : EuclideanSpace ℝ ι × Y,
      posteriorMarginalizedReverseKernel a_t b_t σTilde_t κ_x0 q (Prod.mk q ⁻¹' s) =
        ∫⁻ x0, ddpmObsReverseKernel (ι := ι) (Y := Y) a_t b_t σTilde_t (q.1, q.2, x0)
          (Prod.mk (q.1, q.2, x0) ⁻¹' s') ∂(κ_x0 q) := fun q ↦ by
    rw [posteriorMarginalizedReverseKernel_apply, posteriorExactReverseMeasure_def,
      Measure.bind_apply (hs.preimage (by fun_prop))
        (measurable_ddpmReverseMeasure_right a_t b_t σTilde_t q.1).aemeasurable]
    exact lintegral_congr fun x0 ↦ by rw [ddpmObsReverseKernel_apply]; rfl
  rw [lintegral_congr hrhs_fib]
  have hmeas_p : Measurable (fun p : (EuclideanSpace ℝ ι × Y) × EuclideanSpace ℝ ι ↦
      ddpmObsReverseKernel (ι := ι) (Y := Y) a_t b_t σTilde_t (p.1.1, p.1.2, p.2)
        (Prod.mk (p.1.1, p.1.2, p.2) ⁻¹' s')) :=
    (Kernel.measurable_kernel_prodMk_left hs').comp (by fun_prop)
  rw [← Measure.lintegral_compProd hmeas_p,
    compProd_map_condDistrib (by fun_prop) (by fun_prop),
    lintegral_map hmeas_p (by fun_prop)]

/-- Main posterior reverse diffusion structure theorem: for any clean-signal prior $\pi_0$, any
Markov observation channel $\kappa_{\mathrm{obs}}$ (including both the linear-Gaussian channel
`linearObsKernel` and the quantized channel `quantizedObsKernel`), and any valid DDPM schedule
$0 < \beta_s < 1$ at step $1 \le t \le T$:
(1) under `jointDiffusionObsMeasure`, the conditional one-step reverse kernel given
$(\mathbf{x}_t, \mathbf{y}, \mathbf{x}_0)$ drops $\mathbf{y}$ and coincides almost everywhere with
`ddpmObsReverseKernel` of affine mean $a_t \mathbf{x}_0 + b_t \mathbf{x}_t$, while the marginalized
one-step posterior transition $p(\mathbf{x}_{t-1} \mid \mathbf{x}_t, \mathbf{y})$ equals
`posteriorMarginalizedReverseKernel` integrated against $p(\mathbf{x}_0 \mid \mathbf{x}_t,
\mathbf{y})$;
(2) for every noisy state $\mathbf{x}_t$ and every $L^2$ clean-signal posterior $P_{0 \mid t, y}$,
`posteriorExactReverseMeasure` is a probability measure whose Bochner expectation equals the DDPM
affine reverse mean $a_t (\int \mathbf{x}_0\,\mathrm{d}P_{0 \mid t, y}) + b_t \mathbf{x}_t$
(matching `posteriorPluginReverseMeasure`), and $\int \mathbf{x}_0\,\mathrm{d}P_{0 \mid t, y}$
uniquely minimizes posterior clean-signal mean-squared error; and
(3) for every observation $\mathbf{y}$, running `ddpmExactBayesianReverseChain` from $t = T$ down
to $t = 0$ starting from `ddpmConditionalMarginalMeasure β T ((κ_obs†π₀) y)` terminates at the
exact Bayesian posterior distribution $(\kappa_{\mathrm{obs}}^\dagger \pi_0)(\mathbf{y}) =
p(\mathbf{x}_0 \mid \mathbf{y})$. -/
theorem thm_posterior_reverse_mean {Y : Type*} [MeasurableSpace Y]
    (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]
    (κ_obs : ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) Y) [IsMarkovKernel κ_obs]
    {β : ℕ → ℝ} {T t : ℕ} (ht₁ : 1 ≤ t) (htT : t ≤ T)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ T → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ T → β s < 1) :
    let α_t := ddpmAlpha (β t)
    let αBar_prev := ddpmAlphaBar β (t - 1)
    let αBar_t := ddpmAlphaBar β t
    let a_t := ddpmReverseCoeffA αBar_prev αBar_t (β t)
    let b_t := ddpmReverseCoeffB α_t αBar_prev αBar_t
    let σTilde_t := Real.sqrt (ddpmReverseVar α_t αBar_prev αBar_t)
    let P := jointDiffusionObsMeasure π₀ αBar_prev (β t) κ_obs
    (condDistrib (fun ω ↦ ω.2.1.1) (fun ω ↦ (ω.2.1.2, ω.2.2, ω.1)) P =ᵐ[
        P.map (fun ω ↦ (ω.2.1.2, ω.2.2, ω.1))]
        ddpmObsReverseKernel (ι := ι) (Y := Y) a_t b_t σTilde_t ∧
      (∀ x_t x0 : EuclideanSpace ℝ ι,
        ∫ x_prev, x_prev ∂(ddpmReverseMeasure a_t b_t σTilde_t x_t x0) =
          ddpmReverseMean a_t b_t x_t x0) ∧
      condDistrib (fun ω ↦ ω.2.1.1) (fun ω ↦ (ω.2.1.2, ω.2.2)) P =ᵐ[
        P.map (fun ω ↦ (ω.2.1.2, ω.2.2))]
        posteriorMarginalizedReverseKernel a_t b_t σTilde_t
          (condDistrib (fun ω ↦ ω.1) (fun ω ↦ (ω.2.1.2, ω.2.2)) P)) ∧
    (∀ (x_t : EuclideanSpace ℝ ι) (P_x0 : Measure (EuclideanSpace ℝ ι))
        [IsProbabilityMeasure P_x0],
      MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 P_x0 →
        IsProbabilityMeasure (posteriorExactReverseMeasure a_t b_t σTilde_t x_t P_x0) ∧
        ∫ x_prev, x_prev ∂(posteriorExactReverseMeasure a_t b_t σTilde_t x_t P_x0) =
          posteriorReverseMean a_t b_t x_t (∫ x0, x0 ∂P_x0) ∧
        ∫ x_prev, x_prev ∂(posteriorExactReverseMeasure a_t b_t σTilde_t x_t P_x0) =
          ∫ x_prev, x_prev
            ∂(posteriorPluginReverseMeasure a_t b_t σTilde_t x_t (∫ x0, x0 ∂P_x0)) ∧
        (∀ xHat : EuclideanSpace ℝ ι,
          ∫ x0, ‖x0 - ∫ x0', x0' ∂P_x0‖ ^ 2 ∂P_x0 ≤ ∫ x0, ‖x0 - xHat‖ ^ 2 ∂P_x0) ∧
        (∀ xHat : EuclideanSpace ℝ ι,
          ∫ x0, ‖x0 - xHat‖ ^ 2 ∂P_x0 = ∫ x0, ‖x0 - ∫ x0', x0' ∂P_x0‖ ^ 2 ∂P_x0 ↔
            xHat = ∫ x0', x0' ∂P_x0)) ∧
    ∀ y : Y,
      ddpmExactBayesianReverseChain β ((κ_obs†π₀) y) T
        (ddpmConditionalMarginalMeasure β T ((κ_obs†π₀) y)) = (κ_obs†π₀) y := by
  have hαBar_rec : ddpmAlphaBar β t = ddpmAlpha (β t) * ddpmAlphaBar β (t - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht₁
    rw [Nat.add_sub_cancel, ddpmAlphaBar_succ, ddpmAlpha_def]
  have hαPrev₀ : 0 ≤ ddpmAlphaBar β (t - 1) :=
    (ddpmAlphaBar_pos fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (hs₂.trans ((Nat.sub_le t 1).trans htT))).le
  have hαPrev₁ : ddpmAlphaBar β (t - 1) ≤ 1 :=
    ddpmAlphaBar_le_one
      (fun s hs₁ hs₂ ↦ (hβ₀ s hs₁ (hs₂.trans ((Nat.sub_le t 1).trans htT))).le)
      (fun s hs₁ hs₂ ↦ (hβ₁ s hs₁ (hs₂.trans ((Nat.sub_le t 1).trans htT))).le)
  have hdrop := condDistrib_jointDiffusionObsMeasure_drop_obs (ddpmAlpha_def (β t)) hαBar_rec
    (hβ₀ t ht₁ htT) (hβ₁ t ht₁ htT) hαPrev₀ hαPrev₁ π₀ κ_obs
  have hmarg := condDistrib_jointDiffusionObsMeasure_posteriorExactReverse (ddpmAlpha_def (β t))
    hαBar_rec (hβ₀ t ht₁ htT) (hβ₁ t ht₁ htT) hαPrev₀ hαPrev₁ π₀ κ_obs
  refine ⟨⟨hdrop.1, hdrop.2, hmarg⟩, fun x_t P_x0 _ hL2 ↦ ?_, fun y ↦
    ddpmExactBayesianReverseChain_eq_posterior
      (fun s hs₁ hs₂ ↦ (hβ₀ s hs₁ hs₂).le) (fun s hs₁ hs₂ ↦ (hβ₁ s hs₁ hs₂).le) ((κ_obs†π₀) y)⟩
  have hInt : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P_x0 :=
    hL2.integrable one_le_two
  have hmmse := posteriorMean_unique_mmse hL2
  refine ⟨inferInstance, integral_id_posteriorExactReverseMeasure _ _ _ x_t hInt, ?_,
    hmmse.2.1, hmmse.2.2⟩
  rw [integral_id_posteriorExactReverseMeasure _ _ _ x_t hInt,
    integral_id_posteriorPluginReverseMeasure]

end PosteriorReverseChain

end Papers.arxiv_2512_20108
