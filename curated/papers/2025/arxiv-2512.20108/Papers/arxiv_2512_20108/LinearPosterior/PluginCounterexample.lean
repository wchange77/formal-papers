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

public import Papers.arxiv_2512_20108.LinearPosterior.Disintegration
public import Papers.arxiv_2512_20108.PosteriorReverse

import Papers.arxiv_2512_20108.LinearPosterior.AffineDisintegration
import TauCeti.Probability.Moments.Covariance

/-!
# Finite-$T$ Plug-In DDPM Reverse Chain Variance Counterexample

This module formalizes the finite-$T$ fixed-variance plug-in analysis for Section III
(`\label{eq:posterior_reverse_dirac}`, `lines 574–639`) of *Generative Spectrum Cartography:
Unified Reconstruction and Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`,
`IEEE_TAES_regular_template_latex.tex`), under standard Lean axioms. In `v2`, Eq.
`\eqref{eq:posterior_reverse_dirac}` explicitly introduces a Dirac approximation `\approx` in place
of the earlier `v1` `thm:posterior_reverse_mean` (commented out at `lines 805–857`), and
`exists_plugin_ddpm_reverse_final_law_ne_posterior` constructs a genuine-carrier counterexample on
$\mathrm{Fin}\,1$ with $T = 2$, $\beta_1 = \beta_2 = 1/2$, $\pi_0 = \mathcal{N}(0, 1)$,
$\mathbf{H} = 1$, $\sigma_y = 1$, and $\mathbf{y} = 0$ ($p(\mathbf{x}_0 \mid \mathbf{y} = 0) =
\mathcal{N}(0, 1/2)$) proving that substituting the exact conditional posterior mean
$\mathbb{E}[\mathbf{x}_0 \mid \mathbf{x}_t, \mathbf{y} = 0]$ into the fixed-variance
($\tilde{\sigma}_t^2 \mathbf{I}$) DDPM reverse transitions yields a final state distribution
strictly distinct from $p(\mathbf{x}_0 \mid \mathbf{y} = 0)$ whether initialized at
$p(\mathbf{x}_2 \mid \mathbf{y} = 0)$ or $\mathcal{N}(0, 1)$, whereas the exact Bayesian reverse
chain recovers $p(\mathbf{x}_0 \mid \mathbf{y} = 0)$ identically.

## Main declarations

* `Papers.arxiv_2512_20108.ddpmPluginReverseStepKernel`,
  `Papers.arxiv_2512_20108.ddpmPluginReverseChain`,
  `Papers.arxiv_2512_20108.exists_plugin_ddpm_reverse_final_law_ne_posterior`: finite-$T$
  counterexample proving that the fixed-variance ($\tilde{\sigma}_t^2 \mathbf{I}$) plug-in DDPM
  reverse chain strictly underestimates the posterior variance at $t = 0$.

## Source correspondence

* `IEEE_TAES_regular_template_latex.tex`, Section III (`lines 574–639`, Eq.
  `\eqref{eq:posterior_reverse_dirac}`; commented `v1` `\label{thm:posterior_reverse_mean}`,
  `lines 805–857`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

private lemma posterior_congr_measure {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] [MeasurableSpace β] {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] (h : μ₁ = μ₂) (κ : Kernel α β) [IsFiniteKernel κ] :
    κ†μ₁ = κ†μ₂ := by subst h; rfl

private lemma posSemidef_smul_one {ι : Type*} [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hc

private lemma posDef_smul_one {ι : Type*} [DecidableEq ι] {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hc

private lemma inv_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one]

/-! ### 5. Finite-$T$ plug-in DDPM reverse chain variance counterexample -/

section PluginCounterexample

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Markov transition kernel $\mathbf{x}_t \mapsto \mathcal{N}(a_t\,\hat{\mathbf{x}}_0(\mathbf{x}_t)
+ b_t\,\mathbf{x}_t, \tilde{\sigma}_t^2 \mathbf{I})$ of a single fixed-variance plug-in DDPM
reverse step driven by a measurable clean-signal predictor `x0Est`, defined for steps $1 \le t$
and noise schedule $0 < \beta_s < 1$ ($1 \le s \le t$). -/
def ddpmPluginReverseStepKernel (β : ℕ → ℝ) (t : ℕ) (_ht : 1 ≤ t)
    (_hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 < β s) (_hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s < 1)
    (x0Est : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Est) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun x_t :=
    posteriorPluginReverseMeasure
      (ddpmReverseCoeffA (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t) (β t))
      (ddpmReverseCoeffB (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t))
      (Real.sqrt (ddpmReverseVar (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t)))
      x_t (x0Est x_t)
  measurable' := by
    let a_t := ddpmReverseCoeffA (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t) (β t)
    let b_t := ddpmReverseCoeffB (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t)
    let σTilde_t :=
      Real.sqrt (ddpmReverseVar (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t))
    have hfun : (fun x_t : EuclideanSpace ℝ ι ↦
        posteriorPluginReverseMeasure a_t b_t σTilde_t x_t (x0Est x_t)) =
        (ddpmReverseKernel a_t b_t σTilde_t) ∘ (fun x_t ↦ (x_t, x0Est x_t)) :=
      funext fun x_t ↦ by
        rw [Function.comp_apply, ddpmReverseKernel_apply, posteriorPluginReverseMeasure_def]
    rw [hfun]
    exact (Kernel.measurable (ddpmReverseKernel a_t b_t σTilde_t)).comp (measurable_id.prodMk hx0)

@[simp, grind =]
theorem ddpmPluginReverseStepKernel_apply (β : ℕ → ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s < 1)
    (x0Est : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Est)
    (x_t : EuclideanSpace ℝ ι) :
    ddpmPluginReverseStepKernel β t ht hβ₀ hβ₁ x0Est hx0 x_t =
      posteriorPluginReverseMeasure
        (ddpmReverseCoeffA (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t) (β t))
        (ddpmReverseCoeffB (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t))
        (Real.sqrt
          (ddpmReverseVar (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t)))
        x_t (x0Est x_t) := by
  rfl

scoped instance isMarkovKernel_ddpmPluginReverseStepKernel (β : ℕ → ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s < 1)
    (x0Est : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Est) :
    ProbabilityTheory.IsMarkovKernel (ddpmPluginReverseStepKernel β t ht hβ₀ hβ₁ x0Est hx0) :=
  ⟨fun x_t ↦ isProbabilityMeasure_posteriorPluginReverseMeasure _ _ _ x_t (x0Est x_t)⟩

/-- Multi-step fixed-variance plug-in DDPM reverse chain running downward from step $T$ to step $0$
using step-dependent measurable clean-signal predictors `x0Est` under a noise schedule
$0 < \beta_s < 1$ ($1 \le s \le T$). -/
def ddpmPluginReverseChain (β : ℕ → ℝ)
    (x0Est : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : ∀ t, Measurable (x0Est t)) :
    (T : ℕ) → (∀ s, 1 ≤ s → s ≤ T → 0 < β s) → (∀ s, 1 ≤ s → s ≤ T → β s < 1) →
      Measure (EuclideanSpace ℝ ι) → Measure (EuclideanSpace ℝ ι)
  | 0, _, _, μ => μ
  | t + 1, hβ₀, hβ₁, μ =>
      ddpmPluginReverseChain β x0Est hx0 t
        (fun s hs₁ hs₂ ↦ hβ₀ s hs₁ (Nat.le_succ_of_le hs₂))
        (fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (Nat.le_succ_of_le hs₂))
        (ddpmPluginReverseStepKernel β (t + 1) (Nat.succ_pos t) hβ₀ hβ₁
          (x0Est (t + 1)) (hx0 (t + 1)) ∘ₘ μ)

@[simp, grind =]
theorem ddpmPluginReverseChain_zero (β : ℕ → ℝ)
    (x0Est : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : ∀ t, Measurable (x0Est t))
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ 0 → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ 0 → β s < 1)
    (μ : Measure (EuclideanSpace ℝ ι)) :
    ddpmPluginReverseChain β x0Est hx0 0 hβ₀ hβ₁ μ = μ := by
  rfl

@[simp, grind =]
theorem ddpmPluginReverseChain_succ (β : ℕ → ℝ)
    (x0Est : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : ∀ t, Measurable (x0Est t))
    (t : ℕ) (hβ₀ : ∀ s, 1 ≤ s → s ≤ t + 1 → 0 < β s)
    (hβ₁ : ∀ s, 1 ≤ s → s ≤ t + 1 → β s < 1)
    (μ : Measure (EuclideanSpace ℝ ι)) :
    ddpmPluginReverseChain β x0Est hx0 (t + 1) hβ₀ hβ₁ μ =
      ddpmPluginReverseChain β x0Est hx0 t
        (fun s hs₁ hs₂ ↦ hβ₀ s hs₁ (Nat.le_succ_of_le hs₂))
        (fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (Nat.le_succ_of_le hs₂))
        (ddpmPluginReverseStepKernel β (t + 1) (Nat.succ_pos t) hβ₀ hβ₁
          (x0Est (t + 1)) (hx0 (t + 1)) ∘ₘ μ) := by
  rfl

private lemma comp_ddpmPluginReverseStepKernel_linear_zero (β : ℕ → ℝ) (t : ℕ) (ht : 1 ≤ t)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s < 1)
    {c v : ℝ} (hv : 0 ≤ v) :
    let a_t := ddpmReverseCoeffA (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t) (β t)
    let b_t := ddpmReverseCoeffB (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t)
    let v_tilde := ddpmReverseVar (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t)
    ddpmPluginReverseStepKernel β t ht hβ₀ hβ₁
        (fun x_t : EuclideanSpace ℝ ι ↦ c • x_t) (by fun_prop) ∘ₘ
        multivariateGaussian 0 (v • (1 : Matrix ι ι ℝ)) =
      multivariateGaussian 0 (((a_t * c + b_t) ^ 2 * v + v_tilde) • (1 : Matrix ι ι ℝ)) := by
  set a_t := ddpmReverseCoeffA (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t) (β t)
  set b_t := ddpmReverseCoeffB (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t)
  set v_tilde := ddpmReverseVar (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t)
  have h1α : 0 ≤ 1 - ddpmAlpha (β t) := by
    rw [ddpmAlpha_def]
    linarith [hβ₀ t ht le_rfl]
  have hαPrev₁ : ddpmAlphaBar β (t - 1) ≤ 1 :=
    ddpmAlphaBar_le_one
      (fun s hs₁ hs₂ ↦ (hβ₀ s hs₁ (hs₂.trans (Nat.sub_le t 1))).le)
      (fun s hs₁ hs₂ ↦ (hβ₁ s hs₁ (hs₂.trans (Nat.sub_le t 1))).le)
  have hαBar₁ : ddpmAlphaBar β t < 1 := ddpmAlphaBar_lt_one ht hβ₀ hβ₁
  have hvar : 0 ≤ v_tilde := by
    change 0 ≤ ddpmReverseVar (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t)
    rw [ddpmReverseVar_def]
    exact div_nonneg (mul_nonneg h1α (sub_nonneg.mpr hαPrev₁)) (sub_pos.mpr hαBar₁).le
  let F : Matrix ι ι ℝ := (a_t * c + b_t) • (1 : Matrix ι ι ℝ)
  have hκ : ∀ x_t : EuclideanSpace ℝ ι,
      ddpmPluginReverseStepKernel β t ht hβ₀ hβ₁
          (fun x : EuclideanSpace ℝ ι ↦ c • x) (by fun_prop) x_t =
        multivariateGaussian (F.toEuclideanLin x_t + 0) (v_tilde • (1 : Matrix ι ι ℝ)) :=
    fun x_t ↦ by
      rw [ddpmPluginReverseStepKernel_apply, posteriorPluginReverseMeasure_def,
        ddpmReverseMeasure_def, ddpmReverseMean_def, Real.sq_sqrt hvar,
        toEuclideanLin_smul_one, add_zero, smul_smul, ← add_smul]
  rw [comp_affineGaussian_eq (0 : EuclideanSpace ℝ ι) (posSemidef_smul_one hv) F 0
    (posSemidef_smul_one hvar) _ hκ]
  congr 1
  · simp
  · simp only [F, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
    congr 1; ring

private lemma gaussian_posterior_mean_zero_obs_fin1
    {αBar_t : ℝ} (hα₀ : 0 ≤ αBar_t) (hα₁ : αBar_t < 1) :
    let π0_y : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let κ_fwd := ddpmForwardMarginalKernel (ι := Fin 1) αBar_t
    ∀ᵐ x_t ∂(κ_fwd ∘ₘ π0_y),
      ∫ x0, x0 ∂((κ_fwd†π0_y) x_t) = (Real.sqrt αBar_t / (2 - αBar_t)) • x_t := by
  set π0_y : Measure (EuclideanSpace ℝ (Fin 1)) :=
    multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  set κ_fwd := ddpmForwardMarginalKernel (ι := Fin 1) αBar_t
  let P : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let F : Matrix (Fin 1) (Fin 1) ℝ := Real.sqrt αBar_t • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let Q : Matrix (Fin 1) (Fin 1) ℝ := (1 - αBar_t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hP : P.PosSemidef := posSemidef_smul_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hQ : Q.PosSemidef := posSemidef_smul_one (sub_pos.mpr hα₁).le
  have hκ : ∀ x0 : EuclideanSpace ℝ (Fin 1),
      κ_fwd x0 = multivariateGaussian (F.toEuclideanLin x0 + 0) Q := fun x0 ↦ by
    rw [ddpmForwardMarginalKernel_apply, ddpmForwardMarginalMeasure_def, toEuclideanLin_smul_one,
      add_zero]
  have hcomp := comp_affineGaussian_eq (0 : EuclideanSpace ℝ (Fin 1)) hP F 0 hQ κ_fwd hκ
  have hswap := compProd_affineGaussian_eq_map_swap (0 : EuclideanSpace ℝ (Fin 1)) hP F 0 hQ
    κ_fwd hκ
  let η := (affineBlockMean (0 : EuclideanSpace ℝ (Fin 1)) F 0).gaussianCondKernel
    (affineBlockCov P F Q)
  have hae : η =ᵐ[κ_fwd ∘ₘ π0_y] κ_fwd†π0_y := by
    refine ProbabilityTheory.ae_eq_posterior_of_compProd_eq ?_
    rw [show π0_y = multivariateGaussian 0 P from rfl, hcomp, hswap]
  have hblocks := affineBlockCov_eq_fromBlocks P F Q
  have h2α_pos : 0 < (2 - αBar_t) / 2 := by linarith
  have hS₂₂_eq : (affineBlockCov P F Q).submatrix Sum.inr Sum.inr =
      ((2 - αBar_t) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hblocks]; change F * P * Fᵀ + Q = _
    simp only [F, P, Q, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
    congr 1
    rw [show Real.sqrt αBar_t * (1 / 2 * Real.sqrt αBar_t) =
        (Real.sqrt αBar_t * Real.sqrt αBar_t) / 2 by ring, Real.mul_self_sqrt hα₀]
    ring
  have hS₂₂_pos : ((affineBlockCov P F Q).submatrix Sum.inr Sum.inr).PosDef := by
    rw [hS₂₂_eq]; exact posDef_smul_one h2α_pos
  have hS₁₂_eq : (affineBlockCov P F Q).submatrix Sum.inl Sum.inr =
      (Real.sqrt αBar_t / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hblocks]; change P * Fᵀ = _
    simp only [P, F, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1; ring
  filter_upwards [hae] with x_t hx_t
  rw [← hx_t, EuclideanSpace.gaussianCondKernel_apply, integral_id_multivariateGaussian,
    EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂_pos, sumEquivProd_affineBlockMean,
    hS₁₂_eq, hS₂₂_eq, inv_smul_one h2α_pos.ne']
  simp only [map_zero, add_zero, sub_zero, zero_add, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  rw [toEuclideanLin_smul_one]
  congr 1
  have hne : 2 - αBar_t ≠ 0 := by linarith
  field_simp [hne]

/-- Genuine-carrier finite-$T$ counterexample on $\iota = \kappa = \mathrm{Fin}\,1$ demonstrating
that the fixed-variance ($\tilde{\sigma}_t^2 \mathbf{I}$) plug-in DDPM reverse chain does not have
final distribution equal to $p(\mathbf{x}_0 \mid \mathbf{y})$ for finite $T = 2$:
for schedule $\beta_1 = \beta_2 = 1/2$, clean prior $\pi_0 = \mathcal{N}(0, 1)$, linear observation
matrix $\mathbf{H} = 1$, noise scale $\sigma_y = 1$, and measurement $\mathbf{y} = 0$:
(1) the exact clean-signal posterior is $p(\mathbf{x}_0 \mid \mathbf{y} = 0) =
\mathcal{N}(0, \frac{1}{2}\mathbf{I})$, and at each step $t \in \{1, 2\}$ the predictor `x0Est t`
equals the exact conditional posterior mean $\mathbb{E}[\mathbf{x}_0 \mid \mathbf{x}_t,
\mathbf{y} = 0]$ almost everywhere;
(2) running the exact Bayesian reverse chain from $p(\mathbf{x}_2 \mid \mathbf{y} = 0)$ recovers
$p(\mathbf{x}_0 \mid \mathbf{y} = 0)$ identically; yet
(3) running the fixed-variance ($\tilde{\sigma}_t^2 \mathbf{I}$) plug-in DDPM reverse chain from
either the exact conditional marginal $p(\mathbf{x}_2 \mid \mathbf{y} = 0)$ or the standard normal
initialization $\mathcal{N}(0, \mathbf{I})$ yields a final distribution at $t = 0$ strictly
distinct from $p(\mathbf{x}_0 \mid \mathbf{y} = 0)$ because omitting
$a_2^2 \mathrm{Cov}(\mathbf{x}_0 \mid \mathbf{x}_2, \mathbf{y} = 0) > 0$ strictly underestimates
the posterior variance. -/
theorem exists_plugin_ddpm_reverse_final_law_ne_posterior :
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    let π₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let σ_y : ℝ := 1
    let y₀ : EuclideanSpace ℝ (Fin 1) := 0
    let π0_y : Measure (EuclideanSpace ℝ (Fin 1)) := linearPosteriorMeasure H 1 σ_y 0 y₀
    let x0Est : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t x_t ↦ (Real.sqrt (ddpmAlphaBar β t) / (2 - ddpmAlphaBar β t)) • x_t
    have hx0 : ∀ t, Measurable (x0Est t) := fun t ↦ by fun_prop
    have hβ₀ : ∀ s, 1 ≤ s → s ≤ 2 → 0 < β s := fun _ _ _ ↦ by norm_num [β]
    have hβ₁ : ∀ s, 1 ≤ s → s ≤ 2 → β s < 1 := fun _ _ _ ↦ by norm_num [β]
    (linearPosteriorKernel H 1 σ_y 0 =ᵐ[linearObsKernel H σ_y ∘ₘ π₀]
      (linearObsKernel H σ_y)†π₀) ∧
    π0_y = multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    (∀ t, t = 1 ∨ t = 2 →
      ∀ᵐ x_t ∂(ddpmConditionalMarginalMeasure β t π0_y),
        x0Est t x_t = ∫ x0, x0 ∂(((ddpmForwardMarginalKernel (ddpmAlphaBar β t))†π0_y) x_t)) ∧
    ddpmExactBayesianReverseChain β π0_y 2 (ddpmConditionalMarginalMeasure β 2 π0_y) = π0_y ∧
    ddpmPluginReverseChain β x0Est hx0 2 hβ₀ hβ₁ (ddpmConditionalMarginalMeasure β 2 π0_y) ≠
      π0_y ∧
    ddpmPluginReverseChain β x0Est hx0 2 hβ₀ hβ₁
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≠ π0_y := by
  set β : ℕ → ℝ := fun _ ↦ 1 / 2
  set π₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  set H : Matrix (Fin 1) (Fin 1) ℝ := 1
  set σ_y : ℝ := 1
  set y₀ : EuclideanSpace ℝ (Fin 1) := 0
  set π0_y : Measure (EuclideanSpace ℝ (Fin 1)) := linearPosteriorMeasure H 1 σ_y 0 y₀
  let x0Est : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun t x_t ↦ (Real.sqrt (ddpmAlphaBar β t) / (2 - ddpmAlphaBar β t)) • x_t
  have hx0 : ∀ t, Measurable (x0Est t) := fun t ↦ by fun_prop
  have hβ₀ : ∀ s, 1 ≤ s → s ≤ 2 → 0 < β s := fun _ _ _ ↦ by norm_num [β]
  have hβ₁ : ∀ s, 1 ≤ s → s ≤ 2 → β s < 1 := fun _ _ _ ↦ by norm_num [β]
  have hπ₀_eq : π₀ = multivariateGaussian 0 ((1 ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    simp [π₀]
  have hpost_ae : linearPosteriorKernel H 1 σ_y 0 =ᵐ[linearObsKernel H σ_y ∘ₘ π₀]
      (linearObsKernel H σ_y)†π₀ := by
    have h0 := linearPosteriorKernel_ae_eq_posterior H 1 one_ne_zero 0
    dsimp only at h0
    rw [posterior_congr_measure hπ₀_eq.symm, ← hπ₀_eq] at h0
    exact h0
  have hπ0_y_eq : π0_y =
      multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [show π0_y = linearPosteriorMeasure H 1 σ_y 0 y₀ from rfl, linearPosteriorMeasure_def]
    congr 1
    · rw [lmmsePosteriorMean_eq_linearPosteriorMean isPartialIsometryMask_one 1 one_ne_zero,
        linearPosteriorMean_def]
      simp [y₀]
    · rw [lmmsePosteriorCov_def, ProbabilityTheory.kalmanMeasUpdateCov_eq_sub,
        ← lmmseGainMatrix_eq_kalmanFilterGain,
        lmmseGainMatrix_eq_maskedGainMatrix isPartialIsometryMask_one 1 one_ne_zero,
        maskedGainMatrix_def]
      ext i j; fin_cases i; fin_cases j; simp [H]; norm_num
  have hαBar1 : ddpmAlphaBar β 1 = 1 / 2 := by
    rw [ddpmAlphaBar_succ, ddpmAlphaBar_zero]; simp [β]; norm_num
  have hαBar2 : ddpmAlphaBar β 2 = 1 / 4 := by
    rw [ddpmAlphaBar_succ, hαBar1]; simp [β]; norm_num
  have hexact_est : ∀ t, t = 1 ∨ t = 2 →
      ∀ᵐ x_t ∂(ddpmConditionalMarginalMeasure β t π0_y),
        x0Est t x_t = ∫ x0, x0 ∂(((ddpmForwardMarginalKernel (ddpmAlphaBar β t))†π0_y) x_t) := by
    intro t ht
    have hα_bounds : 0 ≤ ddpmAlphaBar β t ∧ ddpmAlphaBar β t < 1 := by
      rcases ht with rfl | rfl
      · rw [hαBar1]; constructor <;> norm_num
      · rw [hαBar2]; constructor <;> norm_num
    have h0 := gaussian_posterior_mean_zero_obs_fin1 hα_bounds.1 hα_bounds.2
    dsimp only at h0
    rw [posterior_congr_measure hπ0_y_eq.symm, ← hπ0_y_eq] at h0
    rw [ddpmConditionalMarginalMeasure_def]
    filter_upwards [h0] with x_t hx_t
    exact hx_t.symm
  have hexact_chain :
      ddpmExactBayesianReverseChain β π0_y 2 (ddpmConditionalMarginalMeasure β 2 π0_y) = π0_y :=
    ddpmExactBayesianReverseChain_eq_posterior
      (fun _ _ _ ↦ by norm_num [β]) (fun _ _ _ ↦ by norm_num [β]) π0_y
  have hmarg2 : ddpmConditionalMarginalMeasure β 2 π0_y =
      multivariateGaussian 0 ((7 / 8 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [ddpmConditionalMarginalMeasure_def, hπ0_y_eq, hαBar2]
    let F₂ : Matrix (Fin 1) (Fin 1) ℝ := Real.sqrt (1 / 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hκ₂ : ∀ x0 : EuclideanSpace ℝ (Fin 1),
        ddpmForwardMarginalKernel (1 / 4) x0 =
          multivariateGaussian (F₂.toEuclideanLin x0 + 0)
            ((1 - 1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := fun x0 ↦ by
      rw [ddpmForwardMarginalKernel_apply, ddpmForwardMarginalMeasure_def, toEuclideanLin_smul_one,
        add_zero]
    rw [comp_affineGaussian_eq (0 : EuclideanSpace ℝ (Fin 1))
      (posSemidef_smul_one (by norm_num : (0 : ℝ) ≤ 1 / 2)) F₂ 0
      (posSemidef_smul_one (by norm_num : (0 : ℝ) ≤ 1 - 1 / 4))
      (ddpmForwardMarginalKernel (1 / 4)) hκ₂]
    congr 1
    · simp
    · have hsqrt4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [F₂, hsqrt4, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
      congr 1; norm_num
  have hvar1_nonneg :
      0 ≤ ddpmReverseVar (ddpmAlpha (β 1)) (ddpmAlphaBar β 0) (ddpmAlphaBar β 1) := by
    rw [ddpmReverseVar_def, ddpmAlpha_def, ddpmAlphaBar_zero, hαBar1]; simp [β]
  have hvar2_nonneg :
      0 ≤ ddpmReverseVar (ddpmAlpha (β 2)) (ddpmAlphaBar β 1) (ddpmAlphaBar β 2) := by
    rw [ddpmReverseVar_def, ddpmAlpha_def, hαBar1, hαBar2]; simp [β]; norm_num
  have hplugin_ne : ∀ v : ℝ, 0 ≤ v → (v = 7 / 8 ∨ v = 1) →
      ddpmPluginReverseChain β x0Est hx0 2 hβ₀ hβ₁
        (multivariateGaussian 0 (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ≠ π0_y := by
    intro v hv hv_case
    let c₂ : ℝ := Real.sqrt (ddpmAlphaBar β 2) / (2 - ddpmAlphaBar β 2)
    let c₁ : ℝ := Real.sqrt (ddpmAlphaBar β 1) / (2 - ddpmAlphaBar β 1)
    let a₂ := ddpmReverseCoeffA (ddpmAlphaBar β 1) (ddpmAlphaBar β 2) (β 2)
    let b₂ := ddpmReverseCoeffB (ddpmAlpha (β 2)) (ddpmAlphaBar β 1) (ddpmAlphaBar β 2)
    let vt₂ := ddpmReverseVar (ddpmAlpha (β 2)) (ddpmAlphaBar β 1) (ddpmAlphaBar β 2)
    let a₁ := ddpmReverseCoeffA (ddpmAlphaBar β 0) (ddpmAlphaBar β 1) (β 1)
    let b₁ := ddpmReverseCoeffB (ddpmAlpha (β 1)) (ddpmAlphaBar β 0) (ddpmAlphaBar β 1)
    let vt₁ := ddpmReverseVar (ddpmAlpha (β 1)) (ddpmAlphaBar β 0) (ddpmAlphaBar β 1)
    let v₁ := (a₂ * c₂ + b₂) ^ 2 * v + vt₂
    let v₀ := (a₁ * c₁ + b₁) ^ 2 * v₁ + vt₁
    have hv₁_nonneg : 0 ≤ v₁ := add_nonneg (mul_nonneg (sq_nonneg _) hv) hvar2_nonneg
    have hv₀_nonneg : 0 ≤ v₀ := add_nonneg (mul_nonneg (sq_nonneg _) hv₁_nonneg) hvar1_nonneg
    have hsq_half : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hsqrt4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hcoeff2 : (a₂ * c₂ + b₂) ^ 2 = 18 / 49 := by
      simp only [a₂, b₂, c₂, ddpmReverseCoeffA_def, ddpmReverseCoeffB_def, ddpmAlpha_def,
        hαBar1, hαBar2, hsqrt4, β]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      linear_combination (36 / 49 : ℝ) * hsq_half
    have hvt2 : vt₂ = 1 / 3 := by
      simp only [vt₂, ddpmReverseVar_def, ddpmAlpha_def, hαBar1, hαBar2, β]; norm_num
    have hcoeff1 : (a₁ * c₁ + b₁) ^ 2 = 2 / 9 := by
      simp only [a₁, b₁, c₁, ddpmReverseCoeffA_def, ddpmReverseCoeffB_def, ddpmAlpha_def,
        ddpmAlphaBar_zero, hαBar1, Real.sqrt_one, β]
      linear_combination (4 / 9 : ℝ) * hsq_half
    have hvt1 : vt₁ = 0 := by simp [vt₁, ddpmReverseVar_def, ddpmAlphaBar_zero]
    have hv₀_lt : v₀ < 1 / 2 := by
      have hv₀_eq : v₀ = (4 / 49 : ℝ) * v + 2 / 27 := by
        simp only [v₀, v₁, hcoeff2, hvt2, hcoeff1, hvt1]; ring
      rw [hv₀_eq]; rcases hv_case with rfl | rfl <;> norm_num
    have hchain_eq : ddpmPluginReverseChain β x0Est hx0 2 hβ₀ hβ₁
        (multivariateGaussian 0 (v • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
        multivariateGaussian 0 (v₀ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [ddpmPluginReverseChain_succ, ddpmPluginReverseChain_succ, ddpmPluginReverseChain_zero]
      have hβ₀1 : ∀ s, 1 ≤ s → s ≤ 1 → 0 < β s :=
        fun s hs₁ hs₂ ↦ hβ₀ s hs₁ (Nat.le_succ_of_le hs₂)
      have hβ₁1 : ∀ s, 1 ≤ s → s ≤ 1 → β s < 1 :=
        fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (Nat.le_succ_of_le hs₂)
      have hstep2 := comp_ddpmPluginReverseStepKernel_linear_zero (ι := Fin 1) β 2 (Nat.le_succ 1)
        hβ₀ hβ₁ (c := c₂) hv
      have hstep1 := comp_ddpmPluginReverseStepKernel_linear_zero (ι := Fin 1) β 1 le_rfl
        hβ₀1 hβ₁1 (c := c₁) hv₁_nonneg
      exact (congrArg (ddpmPluginReverseStepKernel β 1 le_rfl hβ₀1 hβ₁1
        (x0Est 1) (hx0 1) ∘ₘ ·) hstep2).trans hstep1
    rw [hchain_eq, hπ0_y_eq]
    intro heq
    have hcov := congrArg (fun μ ↦ TauCeti.covMatrix μ 0 0) heq
    rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 (posSemidef_smul_one hv₀_nonneg),
      TauCeti.Probability.covMatrix_multivariateGaussian 0
        (posSemidef_smul_one (by norm_num : (0 : ℝ) ≤ 1 / 2))] at hcov
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcov
    linarith
  have hne_std :
      ddpmPluginReverseChain β x0Est hx0 2 hβ₀ hβ₁
        (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≠ π0_y := by
    have hone : (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp
    rw [hone]
    exact hplugin_ne 1 (by norm_num) (Or.inr rfl)
  exact ⟨hpost_ae, hπ0_y_eq, hexact_est, hexact_chain,
    by rw [hmarg2]; exact hplugin_ne (7 / 8) (by norm_num) (Or.inl rfl), hne_std⟩

end PluginCounterexample

end Papers.arxiv_2512_20108
