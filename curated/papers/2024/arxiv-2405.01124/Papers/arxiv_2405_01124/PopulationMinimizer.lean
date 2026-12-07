module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Waida, Kimihiro Yamazaki, Atsushi
   Tokuhisa, Mutsuyo Wada, Yuichiro Wada, "Investigating Self-Supervised Image Denoising with
   Denaturation", arXiv:2405.01124 (v1), https://arxiv.org/abs/2405.01124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01124.Defs

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Population Risk Minimizers and Noise-Invariance under Denaturation

Formalizes the least-squares orthogonal risk decomposition, almost-sure characterization of
population risk minimizers, clean-image recovery at $t = 0$, zero-support sharpness
counterexample, and additive-noise invariance of Assumption 1 from Hiroki Waida, Kimihiro
Yamazaki, Atsushi Tokuhisa, Mutsuyo Wada, and Yuichiro Wada, *"Investigating Self-Supervised Image
Denoising with Denaturation"* (`arXiv:2405.01124v1`, CC BY 4.0).

## Main declarations

- `Papers.arxiv_2405_01124.slice_loss_pythagorean`,
  `Papers.arxiv_2405_01124.populationTimeAwareLoss_pythagorean`: fixed-time and product-space
  $L^2$ Pythagorean decompositions of `populationTimeAwareLoss`.
- `Papers.arxiv_2405_01124.populationMinimizer_ae_eq_denaturation`,
  `Papers.arxiv_2405_01124.populationTimeAwareLoss_le_of_ae_eq_denaturation`: almost-sure
  characterization $f^*(\bm{y}_0, \tau) = \phi_\tau(\bm{x}_0)$ of population risk minimizers.
- `Papers.arxiv_2405_01124.guarantee_for_population_minimizer`,
  `Papers.arxiv_2405_01124.guarantee_for_population_minimizer_of_ae_map`: recovery
  $f^*(\bm{y}_0, 0) = \bm{x}_0$ almost surely and $\mathbb{E}[f^*(\bm{y}_0, 0)] = \bm{x}_0$.
- `Papers.arxiv_2405_01124.counterexample_prop1_without_zero_support`: witness showing
  necessity of positive $\tau$-probability on every right-neighborhood $(0, \varepsilon)$ of $0$.
- `Papers.arxiv_2405_01124.dn2n_noise_preserves_assumption1`,
  `Papers.arxiv_2405_01124.dn2n_noise_preserves_assumption1_of_process_indep`,
  `Papers.arxiv_2405_01124.dn2nTransformedPopulationLoss_eq_populationTimeAwareLoss`: invariance
  of `denaturationDataAssumption` under zero-mean independent additive noise.

## Source correspondence

- Section 4.1 (`subsec:a guarantee for population minimizers`, `thm:guarantee for population
  minimizer`) & Appendix A.1 (`appsubsec:proof of proposition 1`, lines 288--320, 1441--1476 of
  `main_arxiv_v3.tex` in `arXiv:2405.01124v1`): `slice_loss_pythagorean`,
  `populationTimeAwareLoss_pythagorean`, `populationMinimizer_ae_eq_denaturation`,
  `guarantee_for_population_minimizer`, `guarantee_for_population_minimizer_of_ae_map`,
  `counterexample_prop1_without_zero_support`.
- Section 5 (`sec:proposed methodology`, DN2N, lines 440--452 of `main_arxiv_v3.tex`,
  `arXiv:2405.01124v1`): `dn2n_noise_preserves_assumption1`,
  `dn2n_noise_preserves_assumption1_of_process_indep`,
  `dn2nTransformedPopulationLoss_eq_populationTimeAwareLoss`.

## Formalization notes

In `arXiv:2405.01124v1`, Proposition 1 (`thm:guarantee for population minimizer`, lines 309--317)
omits $L^2$ integrability of $\bm{y}_\tau$ and $\phi_\tau(\bm{x}_0)$ (with measurable $\tau$) and
the support condition $P_\tau(\tau \in (0, \varepsilon)) > 0$ for all $\varepsilon > 0$ needed to
pass from $f^*(\bm{y}_0, \tau) = \phi_\tau(\bm{x}_0)$ almost everywhere to
$\lim_{t \downarrow 0} f^*(\bm{y}_0, t) = \bm{x}_0$ in Appendix A.1 (lines 1464--1469); see
`counterexample_prop1_without_zero_support` ($\tau \equiv 1$).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01124

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

/-! ### Fixed-Time and Product-Space Least-Squares Orthogonal Decomposition -/

section LeastSquaresHelpers

private lemma integrable_inner_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} {g₁ g₂ : α → EuclideanSpace ℝ (Fin d)}
    (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ) :
    Integrable (fun a ↦ ⟪g₁ a, g₂ a⟫_ℝ) μ := by
  have h1 : Integrable (fun a ↦ ‖g₁ a‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg₁.aestronglyMeasurable).mp hg₁
  have h2 : Integrable (fun a ↦ ‖g₂ a‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg₂.aestronglyMeasurable).mp hg₂
  refine (h1.add h2).mono' (hg₁.aestronglyMeasurable.inner hg₂.aestronglyMeasurable) ?_
  filter_upwards with a
  calc ‖⟪g₁ a, g₂ a⟫_ℝ‖
      ≤ ‖g₁ a‖ * ‖g₂ a‖ := norm_inner_le_norm _ _
    _ ≤ ‖g₁ a‖ ^ 2 + ‖g₂ a‖ ^ 2 := by nlinarith [sq_nonneg (‖g₁ a‖ - ‖g₂ a‖)]

private lemma integral_norm_sub_sq_of_inner_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : ℕ} {u m v : α → EuclideanSpace ℝ (Fin d)}
    (hum : MemLp (fun a ↦ u a - m a) 2 μ)
    (hmv : MemLp (fun a ↦ m a - v a) 2 μ)
    (hcross : (∫ a, ⟪u a - m a, m a - v a⟫_ℝ ∂μ) = 0) :
    (∫ a, ‖u a - v a‖ ^ 2 ∂μ) =
      (∫ a, ‖u a - m a‖ ^ 2 ∂μ) + (∫ a, ‖m a - v a‖ ^ 2 ∂μ) := by
  have hA_sq : Integrable (fun a ↦ ‖u a - m a‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hum.aestronglyMeasurable).mp hum
  have hB_sq : Integrable (fun a ↦ ‖m a - v a‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hmv.aestronglyMeasurable).mp hmv
  have h_in2 : Integrable (fun a ↦ 2 * ⟪u a - m a, m a - v a⟫_ℝ) μ :=
    (integrable_inner_of_memLp_two hum hmv).const_mul 2
  have hA_in : Integrable (fun a ↦ ‖u a - m a‖ ^ 2 + 2 * ⟪u a - m a, m a - v a⟫_ℝ) μ :=
    hA_sq.add h_in2
  have h_eq : (fun a ↦ ‖u a - v a‖ ^ 2) = fun a ↦
      (‖u a - m a‖ ^ 2 + 2 * ⟪u a - m a, m a - v a⟫_ℝ) + ‖m a - v a‖ ^ 2 := by
    ext a
    have hsub : u a - v a = (u a - m a) + (m a - v a) := by abel
    rw [hsub, norm_add_sq_real]
  rw [h_eq, integral_add hA_in hB_sq, integral_add hA_sq h_in2, integral_const_mul, hcross,
    mul_zero, add_zero]

private lemma integral_inner_denaturation_eq_zero {Ω_y : Type*} [MeasurableSpace Ω_y]
    (P_y : Measure Ω_y) [IsProbabilityMeasure P_y] {d : ℕ} {T : ℝ}
    {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hAssump : denaturationDataAssumption P_y T y φ x₀)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T)
    (hf_meas : Measurable (Function.uncurry f))
    (hf_int : Integrable (fun ω₁ ↦ f (y ω₁ 0) t - φ x₀ t) P_y) :
    (∫ ω₁, ⟪f (y ω₁ 0) t - φ x₀ t, φ x₀ t - y ω₁ t⟫_ℝ ∂P_y) = 0 := by
  rw [denaturationDataAssumption_def] at hAssump
  rcases hAssump with ⟨hA, _, hC⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_trans (le_of_lt ht.1) ht.2⟩
  have ht_mem : t ∈ Icc (0 : ℝ) T := ⟨le_of_lt ht.1, ht.2⟩
  have hy_int : Integrable (fun ω₁ ↦ y ω₁ t) P_y := (hA t ht_mem).1
  have h_indep_y : (fun ω₁ ↦ y ω₁ 0) ⟂ᵢ[P_y] (fun ω₁ ↦ y ω₁ t) :=
    hC 0 h0_mem t ht_mem (ne_of_lt ht.1)
  have hm₁ : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ f u t - φ x₀ t) :=
    (hf_meas.comp (measurable_id.prodMk measurable_const)).sub measurable_const
  have h_indep :
      (fun ω₁ ↦ f (y ω₁ 0) t - φ x₀ t) ⟂ᵢ[P_y] (fun ω₁ ↦ φ x₀ t - y ω₁ t) :=
    h_indep_y.comp hm₁ (measurable_const.sub measurable_id)
  have h_bilin : (∫ ω₁, ⟪f (y ω₁ 0) t - φ x₀ t, φ x₀ t - y ω₁ t⟫_ℝ ∂P_y) =
      ⟪∫ ω₁, (f (y ω₁ 0) t - φ x₀ t) ∂P_y, ∫ ω₁, (φ x₀ t - y ω₁ t) ∂P_y⟫_ℝ :=
    h_indep.integral_bilin hf_int ((integrable_const (φ x₀ t)).sub hy_int) (innerSL ℝ)
  rw [h_bilin, integral_sub (integrable_const (φ x₀ t)) hy_int, integral_const, probReal_univ,
    one_smul, (hA t ht_mem).2, sub_self, inner_zero_right]

private lemma aemeasurable_y0_of_denaturation {Ω_y Ω_τ : Type*} [MeasurableSpace Ω_y]
    [MeasurableSpace Ω_τ] {P_y : Measure Ω_y} {P_τ : Measure Ω_τ} [IsProbabilityMeasure P_τ]
    {d : ℕ} {T : ℝ} {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)} {τ : Ω_τ → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hAssump : denaturationDataAssumption P_y T y φ x₀)
    (hτ_mem : ∀ᵐ ω₂ ∂P_τ, τ ω₂ ∈ Ioc (0 : ℝ) T) :
    AEMeasurable (fun ω₁ ↦ y ω₁ 0) P_y := by
  obtain ⟨ω₂, hω₂⟩ := hτ_mem.exists
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, le_trans (le_of_lt hω₂.1) hω₂.2⟩
  rw [denaturationDataAssumption_def] at hAssump
  exact (hAssump.1 0 h0_mem).1.aestronglyMeasurable.aemeasurable

private lemma memLp_two_of_isPopulationRiskMinimizer
    {Ω_y Ω_τ : Type*} [MeasurableSpace Ω_y] [MeasurableSpace Ω_τ]
    (P_y : Measure Ω_y) (P_τ : Measure Ω_τ) [IsProbabilityMeasure P_τ]
    {d : ℕ} {T : ℝ}
    {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)} {τ : Ω_τ → ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {fStar : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hAssump : denaturationDataAssumption P_y T y φ x₀)
    (hτ_mem : ∀ᵐ ω₂ ∂P_τ, τ ω₂ ∈ Ioc (0 : ℝ) T)
    (hτ_meas : Measurable τ)
    (hφ_meas : Measurable (φ x₀))
    (hy_lp : MemLp (fun p : Ω_y × Ω_τ ↦ y p.1 (τ p.2)) 2 (P_y.prod P_τ))
    (hφ_lp : MemLp (fun p : Ω_y × Ω_τ ↦ φ x₀ (τ p.2)) 2 (P_y.prod P_τ))
    (hfStar_min : IsPopulationRiskMinimizer (P_y.prod P_τ)
      (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar) :
    MemLp (fun p : Ω_y × Ω_τ ↦ fStar (y p.1 0) (τ p.2)) 2 (P_y.prod P_τ) := by
  have hy0_aem : AEMeasurable (fun ω₁ ↦ y ω₁ 0) P_y :=
    aemeasurable_y0_of_denaturation hAssump hτ_mem
  rw [isPopulationRiskMinimizer_def] at hfStar_min
  rcases hfStar_min with ⟨hfStar_meas, hfStar_le⟩
  have hpair_aem : AEMeasurable (fun p : Ω_y × Ω_τ ↦ (y p.1 0, τ p.2)) (P_y.prod P_τ) :=
    (hy0_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (hτ_meas.comp measurable_snd).aemeasurable
  have hfStar_aem :
      AEMeasurable (fun p : Ω_y × Ω_τ ↦ fStar (y p.1 0) (τ p.2)) (P_y.prod P_τ) :=
    hfStar_meas.comp_aemeasurable hpair_aem
  have hdiff_aesm :
      AEStronglyMeasurable (fun p : Ω_y × Ω_τ ↦ fStar (y p.1 0) (τ p.2) - y p.1 (τ p.2))
        (P_y.prod P_τ) :=
    hfStar_aem.aestronglyMeasurable.sub hy_lp.aestronglyMeasurable
  have hφ_diff_lp :
      MemLp (fun p : Ω_y × Ω_τ ↦ φ x₀ (τ p.2) - y p.1 (τ p.2)) 2 (P_y.prod P_τ) :=
    hφ_lp.sub hy_lp
  have hφ_diff_sq :
      Integrable (fun p : Ω_y × Ω_τ ↦ ‖φ x₀ (τ p.2) - y p.1 (τ p.2)‖ ^ 2) (P_y.prod P_τ) :=
    (memLp_two_iff_integrable_sq_norm hφ_diff_lp.aestronglyMeasurable).mp hφ_diff_lp
  have hφ_lt_top :
      (∫⁻ p, ENNReal.ofReal (‖φ x₀ (τ p.2) - y p.1 (τ p.2)‖ ^ 2) ∂(P_y.prod P_τ)) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mp
      hφ_diff_sq.hasFiniteIntegral
  have hfStar_lt_top :
      (∫⁻ p, ENNReal.ofReal (‖fStar (y p.1 0) (τ p.2) - y p.1 (τ p.2)‖ ^ 2) ∂(P_y.prod P_τ)) <
        ⊤ :=
    (hfStar_le (fun _ t ↦ φ x₀ t) (hφ_meas.comp measurable_snd)).trans_lt hφ_lt_top
  have hdiff_fin :
      HasFiniteIntegral (fun p : Ω_y × Ω_τ ↦ ‖fStar (y p.1 0) (τ p.2) - y p.1 (τ p.2)‖ ^ 2)
        (P_y.prod P_τ) :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).mpr hfStar_lt_top
  have hdiff_sq_int :
      Integrable (fun p : Ω_y × Ω_τ ↦ ‖fStar (y p.1 0) (τ p.2) - y p.1 (τ p.2)‖ ^ 2)
        (P_y.prod P_τ) :=
    ⟨hdiff_aesm.norm.pow 2, hdiff_fin⟩
  have hdiff_lp :
      MemLp (fun p : Ω_y × Ω_τ ↦ fStar (y p.1 0) (τ p.2) - y p.1 (τ p.2)) 2 (P_y.prod P_τ) :=
    (memLp_two_iff_integrable_sq_norm hdiff_aesm).mpr hdiff_sq_int
  have h_eq : (fun p : Ω_y × Ω_τ ↦ fStar (y p.1 0) (τ p.2)) =
      fun p ↦ (fStar (y p.1 0) (τ p.2) - y p.1 (τ p.2)) + y p.1 (τ p.2) := by
    ext p; exact (sub_add_cancel _ _).symm
  rw [h_eq]
  exact hdiff_lp.add hy_lp

end LeastSquaresHelpers

section SlicePythagorean

/-- Fixed-time $L^2$ Pythagorean decomposition at $t \in (0, T]$: under
`denaturationDataAssumption`, the expected squared residual
$\mathbb{E}[\|f(\bm{y}_0, t) - \bm{y}_t\|_2^2]$ splits into the prediction error
$\mathbb{E}[\|f(\bm{y}_0, t) - \phi_t(\bm{x}_0)\|_2^2]$ and the irreducible noise variance
$\mathbb{E}[\|\phi_t(\bm{x}_0) - \bm{y}_t\|_2^2]$. -/
theorem slice_loss_pythagorean {Ω_y : Type*} [MeasurableSpace Ω_y]
    (P_y : Measure Ω_y) [IsProbabilityMeasure P_y] {d : ℕ} {T : ℝ}
    {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hAssump : denaturationDataAssumption P_y T y φ x₀)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T)
    (hf_meas : Measurable (Function.uncurry f))
    (hy_lp : MemLp (fun ω₁ ↦ y ω₁ t) 2 P_y)
    (hf_lp : MemLp (fun ω₁ ↦ f (y ω₁ 0) t) 2 P_y) :
    (∫ ω₁, ‖f (y ω₁ 0) t - y ω₁ t‖ ^ 2 ∂P_y) =
      (∫ ω₁, ‖f (y ω₁ 0) t - φ x₀ t‖ ^ 2 ∂P_y) +
        (∫ ω₁, ‖φ x₀ t - y ω₁ t‖ ^ 2 ∂P_y) := by
  have hφ_lp : MemLp (fun _ : Ω_y ↦ φ x₀ t) 2 P_y := memLp_const (φ x₀ t)
  have hA_lp : MemLp (fun ω₁ ↦ f (y ω₁ 0) t - φ x₀ t) 2 P_y := hf_lp.sub hφ_lp
  exact integral_norm_sub_sq_of_inner_zero hA_lp (hφ_lp.sub hy_lp)
    (integral_inner_denaturation_eq_zero P_y hAssump ht hf_meas (hA_lp.integrable one_le_two))

end SlicePythagorean

section ProductLeastSquares

variable {Ω_y Ω_τ : Type*} [MeasurableSpace Ω_y] [MeasurableSpace Ω_τ]
  (P_y : Measure Ω_y) (P_τ : Measure Ω_τ)
  [IsProbabilityMeasure P_y] [IsProbabilityMeasure P_τ]
  {d : ℕ} {T : ℝ}
  {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)} {τ : Ω_τ → ℝ}
  {φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {x₀ : EuclideanSpace ℝ (Fin d)}

/-- Product-space Pythagorean decomposition of `populationTimeAwareLoss` on
`(Ω_y × Ω_τ, P_y × P_τ)` under `denaturationDataAssumption` and $L^2$ integrability:
$\mathcal{L}(f) = \mathbb{E}[\|f(\bm{y}_0, \tau) - \phi_\tau(\bm{x}_0)\|_2^2] +
\mathcal{L}((u, t) \mapsto \phi_t(\bm{x}_0))$. -/
theorem populationTimeAwareLoss_pythagorean
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hAssump : denaturationDataAssumption P_y T y φ x₀)
    (hτ_mem : ∀ᵐ ω₂ ∂P_τ, τ ω₂ ∈ Ioc (0 : ℝ) T)
    (hf_meas : Measurable (Function.uncurry f))
    (hy_lp : MemLp (fun p : Ω_y × Ω_τ ↦ y p.1 (τ p.2)) 2 (P_y.prod P_τ))
    (hφ_lp : MemLp (fun p : Ω_y × Ω_τ ↦ φ x₀ (τ p.2)) 2 (P_y.prod P_τ))
    (hf_lp : MemLp (fun p : Ω_y × Ω_τ ↦ f (y p.1 0) (τ p.2)) 2 (P_y.prod P_τ)) :
    populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) f =
      (∫ p, ‖f (y p.1 0) (τ p.2) - φ x₀ (τ p.2)‖ ^ 2 ∂(P_y.prod P_τ)) +
        populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2)
          (fun _ t ↦ φ x₀ t) := by
  rw [populationTimeAwareLoss_def, populationTimeAwareLoss_def]
  have hA_lp : MemLp (fun p : Ω_y × Ω_τ ↦ f (y p.1 0) (τ p.2) - φ x₀ (τ p.2)) 2
      (P_y.prod P_τ) := hf_lp.sub hφ_lp
  have hB_lp : MemLp (fun p : Ω_y × Ω_τ ↦ φ x₀ (τ p.2) - y p.1 (τ p.2)) 2
      (P_y.prod P_τ) := hφ_lp.sub hy_lp
  refine integral_norm_sub_sq_of_inner_zero hA_lp hB_lp ?_
  rw [integral_prod_symm _ (integrable_inner_of_memLp_two hA_lp hB_lp)]
  have hA_slice := (hA_lp.integrable one_le_two).prod_left_ae
  have h_ae_zero : ∀ᵐ ω₂ ∂P_τ,
      (∫ ω₁, ⟪f (y ω₁ 0) (τ ω₂) - φ x₀ (τ ω₂), φ x₀ (τ ω₂) - y ω₁ (τ ω₂)⟫_ℝ ∂P_y) = 0 := by
    filter_upwards [hτ_mem, hA_slice] with ω₂ hω₂ hA_int
    exact integral_inner_denaturation_eq_zero P_y hAssump hω₂ hf_meas hA_int
  rw [integral_congr_ae h_ae_zero, integral_zero]

/-- Any population risk minimizer $f^*$ on `(Ω_y × Ω_τ, P_y × P_τ)` satisfies
$f^*(\bm{y}_0, \tau) = \phi_\tau(\bm{x}_0)$ almost everywhere under `P_y.prod P_τ`. -/
theorem populationMinimizer_ae_eq_denaturation
    {fStar : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hAssump : denaturationDataAssumption P_y T y φ x₀)
    (hτ_mem : ∀ᵐ ω₂ ∂P_τ, τ ω₂ ∈ Ioc (0 : ℝ) T)
    (hτ_meas : Measurable τ)
    (hφ_meas : Measurable (φ x₀))
    (hy_lp : MemLp (fun p : Ω_y × Ω_τ ↦ y p.1 (τ p.2)) 2 (P_y.prod P_τ))
    (hφ_lp : MemLp (fun p : Ω_y × Ω_τ ↦ φ x₀ (τ p.2)) 2 (P_y.prod P_τ))
    (hfStar_min : IsPopulationRiskMinimizer (P_y.prod P_τ)
      (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar) :
    ∀ᵐ p ∂(P_y.prod P_τ), fStar (y p.1 0) (τ p.2) = φ x₀ (τ p.2) := by
  have hfStar_lp : MemLp (fun p : Ω_y × Ω_τ ↦ fStar (y p.1 0) (τ p.2)) 2 (P_y.prod P_τ) :=
    memLp_two_of_isPopulationRiskMinimizer P_y P_τ hAssump hτ_mem hτ_meas hφ_meas hy_lp hφ_lp
      hfStar_min
  rw [isPopulationRiskMinimizer_def] at hfStar_min
  rcases hfStar_min with ⟨hfStar_meas, hfStar_le⟩
  have hfStar_diff_lp :
      MemLp (fun p : Ω_y × Ω_τ ↦ fStar (y p.1 0) (τ p.2) - y p.1 (τ p.2)) 2 (P_y.prod P_τ) :=
    hfStar_lp.sub hy_lp
  have hfStar_sq_int :
      Integrable (fun p : Ω_y × Ω_τ ↦ ‖fStar (y p.1 0) (τ p.2) - y p.1 (τ p.2)‖ ^ 2)
        (P_y.prod P_τ) :=
    (memLp_two_iff_integrable_sq_norm hfStar_diff_lp.aestronglyMeasurable).mp hfStar_diff_lp
  have hφ_diff_lp :
      MemLp (fun p : Ω_y × Ω_τ ↦ φ x₀ (τ p.2) - y p.1 (τ p.2)) 2 (P_y.prod P_τ) :=
    hφ_lp.sub hy_lp
  have hφ_sq_int :
      Integrable (fun p : Ω_y × Ω_τ ↦ ‖φ x₀ (τ p.2) - y p.1 (τ p.2)‖ ^ 2) (P_y.prod P_τ) :=
    (memLp_two_iff_integrable_sq_norm hφ_diff_lp.aestronglyMeasurable).mp hφ_diff_lp
  have h_le_enn :
      ENNReal.ofReal
        (populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar) ≤
      ENNReal.ofReal
        (populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2)
          (fun _ t ↦ φ x₀ t)) := by
    rw [populationTimeAwareLoss_def, populationTimeAwareLoss_def,
      ofReal_integral_eq_lintegral_ofReal hfStar_sq_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hφ_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hfStar_le (fun _ t ↦ φ x₀ t) (hφ_meas.comp measurable_snd)
  have h_le :
      populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar ≤
      populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2)
        (fun _ t ↦ φ x₀ t) :=
    (ENNReal.ofReal_le_ofReal_iff (by
      rw [populationTimeAwareLoss_def]; exact integral_nonneg fun _ ↦ sq_nonneg _)).mp h_le_enn
  have h_pyth := populationTimeAwareLoss_pythagorean P_y P_τ hAssump hτ_mem hfStar_meas
    hy_lp hφ_lp hfStar_lp
  have h_diff_lp : MemLp (fun p : Ω_y × Ω_τ ↦ fStar (y p.1 0) (τ p.2) - φ x₀ (τ p.2)) 2
      (P_y.prod P_τ) := hfStar_lp.sub hφ_lp
  have h_diff_sq :
      Integrable (fun p : Ω_y × Ω_τ ↦ ‖fStar (y p.1 0) (τ p.2) - φ x₀ (τ p.2)‖ ^ 2)
        (P_y.prod P_τ) :=
    (memLp_two_iff_integrable_sq_norm h_diff_lp.aestronglyMeasurable).mp h_diff_lp
  have h_nonneg : 0 ≤ ∫ p, ‖fStar (y p.1 0) (τ p.2) - φ x₀ (τ p.2)‖ ^ 2 ∂(P_y.prod P_τ) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have h_int_zero :
      (∫ p, ‖fStar (y p.1 0) (τ p.2) - φ x₀ (τ p.2)‖ ^ 2 ∂(P_y.prod P_τ)) = 0 := by linarith
  have h_ae_sq_zero :
      (fun p : Ω_y × Ω_τ ↦ ‖fStar (y p.1 0) (τ p.2) - φ x₀ (τ p.2)‖ ^ 2) =ᵐ[P_y.prod P_τ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h_diff_sq).mp h_int_zero
  filter_upwards [h_ae_sq_zero] with p hp
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))

/-- Converse optimality in $L^2$: any predictor $f^*$ satisfying
$f^*(\bm{y}_0, \tau) = \phi_\tau(\bm{x}_0)$ almost everywhere under `P_y.prod P_τ` achieves no
larger `populationTimeAwareLoss` than any jointly measurable $L^2$ predictor $f$. -/
theorem populationTimeAwareLoss_le_of_ae_eq_denaturation
    {fStar f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hAssump : denaturationDataAssumption P_y T y φ x₀)
    (hτ_mem : ∀ᵐ ω₂ ∂P_τ, τ ω₂ ∈ Ioc (0 : ℝ) T)
    (hy_lp : MemLp (fun p : Ω_y × Ω_τ ↦ y p.1 (τ p.2)) 2 (P_y.prod P_τ))
    (hφ_lp : MemLp (fun p : Ω_y × Ω_τ ↦ φ x₀ (τ p.2)) 2 (P_y.prod P_τ))
    (hfStar_ae : ∀ᵐ p ∂(P_y.prod P_τ), fStar (y p.1 0) (τ p.2) = φ x₀ (τ p.2))
    (hf_meas : Measurable (Function.uncurry f))
    (hf_lp : MemLp (fun p : Ω_y × Ω_τ ↦ f (y p.1 0) (τ p.2)) 2 (P_y.prod P_τ)) :
    populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar ≤
      populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) f := by
  have h_eq_loss :
      populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar =
        populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2)
          (fun _ t ↦ φ x₀ t) := by
    rw [populationTimeAwareLoss_def, populationTimeAwareLoss_def]
    refine integral_congr_ae ?_
    filter_upwards [hfStar_ae] with p hp
    rw [hp]
  rw [h_eq_loss,
    populationTimeAwareLoss_pythagorean P_y P_τ hAssump hτ_mem hf_meas hy_lp hφ_lp hf_lp]
  exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)

end ProductLeastSquares

/-! ### Clean-Image Recovery Guarantee at $t = 0$ -/

section PopulationMinimizerGuarantee

private lemma eq_at_zero_of_ae_eq_of_pos_measure_Ioo {Ω_τ : Type*} [MeasurableSpace Ω_τ]
    {P_τ : Measure Ω_τ} {d : ℕ} {τ : Ω_τ → ℝ}
    {g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg₁ : ContinuousWithinAt g₁ (Ici (0 : ℝ)) 0)
    (hg₂ : ContinuousWithinAt g₂ (Ici (0 : ℝ)) 0)
    (hτ_supp : ∀ ε : ℝ, 0 < ε → 0 < P_τ {ω₂ | τ ω₂ ∈ Ioo (0 : ℝ) ε})
    (h_ae : ∀ᵐ ω₂ ∂P_τ, g₁ (τ ω₂) = g₂ (τ ω₂)) :
    g₁ 0 = g₂ 0 := by
  by_contra hne
  have hpos : 0 < ‖g₁ 0 - g₂ 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdiff : ContinuousWithinAt (fun t ↦ g₁ t - g₂ t) (Ici (0 : ℝ)) 0 := hg₁.sub hg₂
  rw [Metric.continuousWithinAt_iff] at hdiff
  obtain ⟨ε, hε, hδ⟩ := hdiff ‖g₁ 0 - g₂ 0‖ hpos
  have h_meas_pos : 0 < P_τ {ω₂ | τ ω₂ ∈ Ioo (0 : ℝ) ε} := hτ_supp ε hε
  have h_exists : ∃ ω₂, τ ω₂ ∈ Ioo (0 : ℝ) ε ∧ g₁ (τ ω₂) = g₂ (τ ω₂) := by
    by_contra h_empty
    push Not at h_empty
    have h_le : P_τ {ω₂ | τ ω₂ ∈ Ioo (0 : ℝ) ε} ≤ P_τ {ω₂ | ¬ g₁ (τ ω₂) = g₂ (τ ω₂)} :=
      measure_mono fun ω₂ hω₂ h_eq ↦ h_empty ω₂ hω₂ h_eq
    have h_null : P_τ {ω₂ | ¬ g₁ (τ ω₂) = g₂ (τ ω₂)} = 0 := h_ae
    exact lt_irrefl (0 : ℝ≥0∞) (h_meas_pos.trans_le (h_le.trans_eq h_null))
  obtain ⟨ω₂, hω₂_mem, hω₂_eq⟩ := h_exists
  have h_dist : dist (τ ω₂) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hω₂_mem.1]
    exact hω₂_mem.2
  have h_lt := hδ (le_of_lt hω₂_mem.1) h_dist
  rw [dist_eq_norm, hω₂_eq, sub_self, zero_sub, norm_neg] at h_lt
  exact lt_irrefl _ h_lt

variable {Ω_y Ω_τ : Type*} [MeasurableSpace Ω_y] [MeasurableSpace Ω_τ]
  (P_y : Measure Ω_y) (P_τ : Measure Ω_τ)
  [IsProbabilityMeasure P_y] [IsProbabilityMeasure P_τ]
  {d : ℕ} {T : ℝ}
  {y : Ω_y → ℝ → EuclideanSpace ℝ (Fin d)} {τ : Ω_τ → ℝ}
  {φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {x₀ : EuclideanSpace ℝ (Fin d)}
  {fStar : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}

/-- Clean-image recovery guarantee for population risk minimizers: under
`denaturationDataAssumption`, clean initial condition $\phi_0(\bm{x}_0) = \bm{x}_0$, measurable
$\tau \in (0, T]$ almost surely with positive probability on every right-neighborhood
$(0, \varepsilon)$ of $0$, $L^2$ integrability of $\bm{y}_\tau$ and $\phi_\tau(\bm{x}_0)$, and
almost-sure right-continuity of $t \mapsto f^*(\bm{y}_0, t)$ at $t = 0$, any population risk
minimizer $f^*$ satisfies $f^*(\bm{y}_0, 0) = \bm{x}_0$ almost surely under `P_y` and
$\mathbb{E}[f^*(\bm{y}_0, 0)] = \bm{x}_0$. -/
theorem guarantee_for_population_minimizer
    (hAssump : denaturationDataAssumption P_y T y φ x₀)
    (hφ0 : φ x₀ 0 = x₀)
    (hτ_mem : ∀ᵐ ω₂ ∂P_τ, τ ω₂ ∈ Ioc (0 : ℝ) T)
    (hτ_meas : Measurable τ)
    (hτ_supp : ∀ ε : ℝ, 0 < ε → 0 < P_τ {ω₂ | τ ω₂ ∈ Ioo (0 : ℝ) ε})
    (hφ_meas : Measurable (φ x₀))
    (hy_lp : MemLp (fun p : Ω_y × Ω_τ ↦ y p.1 (τ p.2)) 2 (P_y.prod P_τ))
    (hφ_lp : MemLp (fun p : Ω_y × Ω_τ ↦ φ x₀ (τ p.2)) 2 (P_y.prod P_τ))
    (hfStar_min : IsPopulationRiskMinimizer (P_y.prod P_τ)
      (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar)
    (hfStar_rc : ∀ᵐ ω₁ ∂P_y, ContinuousWithinAt (fStar (y ω₁ 0)) (Ici (0 : ℝ)) 0) :
    (∀ᵐ ω₁ ∂P_y, fStar (y ω₁ 0) 0 = x₀) ∧ (∫ ω₁, fStar (y ω₁ 0) 0 ∂P_y) = x₀ := by
  have h_ae_prod := populationMinimizer_ae_eq_denaturation P_y P_τ hAssump hτ_mem hτ_meas hφ_meas
    hy_lp hφ_lp hfStar_min
  have h_ae_slice : ∀ᵐ ω₁ ∂P_y, ∀ᵐ ω₂ ∂P_τ, fStar (y ω₁ 0) (τ ω₂) = φ x₀ (τ ω₂) :=
    Measure.ae_ae_of_ae_prod h_ae_prod
  have hφ_rc : ContinuousWithinAt (φ x₀) (Ici (0 : ℝ)) 0 := by
    rw [denaturationDataAssumption_def] at hAssump; exact hAssump.2.1 x₀
  have h_ae_zero : ∀ᵐ ω₁ ∂P_y, fStar (y ω₁ 0) 0 = x₀ := by
    filter_upwards [h_ae_slice, hfStar_rc] with ω₁ h_slice h_rc
    simpa [hφ0] using eq_at_zero_of_ae_eq_of_pos_measure_Ioo h_rc hφ_rc hτ_supp h_slice
  refine ⟨h_ae_zero, ?_⟩
  rw [integral_congr_ae h_ae_zero, integral_const, probReal_univ, one_smul]

/-- Pushforward-law formulation of `guarantee_for_population_minimizer` when right-continuity of
$t \mapsto f^*(\widetilde{\bm{y}}_0, t)$ at $t = 0$ is given almost everywhere with respect to the
marginal distribution `P_y.map (fun ω₁ ↦ y ω₁ 0)`. -/
theorem guarantee_for_population_minimizer_of_ae_map
    (hAssump : denaturationDataAssumption P_y T y φ x₀)
    (hφ0 : φ x₀ 0 = x₀)
    (hτ_mem : ∀ᵐ ω₂ ∂P_τ, τ ω₂ ∈ Ioc (0 : ℝ) T)
    (hτ_meas : Measurable τ)
    (hτ_supp : ∀ ε : ℝ, 0 < ε → 0 < P_τ {ω₂ | τ ω₂ ∈ Ioo (0 : ℝ) ε})
    (hφ_meas : Measurable (φ x₀))
    (hy_lp : MemLp (fun p : Ω_y × Ω_τ ↦ y p.1 (τ p.2)) 2 (P_y.prod P_τ))
    (hφ_lp : MemLp (fun p : Ω_y × Ω_τ ↦ φ x₀ (τ p.2)) 2 (P_y.prod P_τ))
    (hfStar_min : IsPopulationRiskMinimizer (P_y.prod P_τ)
      (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar)
    (hfStar_rc : ∀ᵐ u ∂P_y.map (fun ω₁ ↦ y ω₁ 0), ContinuousWithinAt (fStar u) (Ici (0 : ℝ)) 0) :
    (∀ᵐ ω₁ ∂P_y, fStar (y ω₁ 0) 0 = x₀) ∧ (∫ ω₁, fStar (y ω₁ 0) 0 ∂P_y) = x₀ :=
  guarantee_for_population_minimizer P_y P_τ hAssump hφ0 hτ_mem hτ_meas hτ_supp hφ_meas hy_lp
    hφ_lp hfStar_min (ae_of_ae_map (aemeasurable_y0_of_denaturation hAssump hτ_mem) hfStar_rc)

end PopulationMinimizerGuarantee

/-! ### Sharpness Counterexample Without $\tau$-Support Near $0$ -/

section ZeroSupportCounterexample

/-- Explicit counterexample showing that without positive $\tau$-probability on
right-neighborhoods $(0, \varepsilon)$ of $0$, every other hypothesis of
`guarantee_for_population_minimizer` (`denaturationDataAssumption`, $\phi_0(\bm{x}_0) = \bm{x}_0$,
measurable $\tau \in (0, 1]$, $L^2$ integrability, `IsPopulationRiskMinimizer` with zero risk, and
everywhere right-continuity of $f^*$) can hold while
$\mathbb{E}[f^*(\bm{y}_0, 0)] \neq \bm{x}_0$ with unit Euclidean error. -/
theorem counterexample_prop1_without_zero_support :
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x t ↦ x + EuclideanSpace.single 0 t
    let y : Unit → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun _ t ↦ EuclideanSpace.single 0 t
    let τ : Unit → ℝ := fun _ ↦ 1
    let fStar : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 1
    let P_y : Measure Unit := Measure.dirac ()
    let P_τ : Measure Unit := Measure.dirac ()
    φ x₀ 0 = x₀ ∧
    (∀ ω₂ : Unit, τ ω₂ ∈ Ioc (0 : ℝ) 1) ∧
    Measurable τ ∧
    denaturationDataAssumption P_y 1 y φ x₀ ∧
    Measurable (φ x₀) ∧
    MemLp (fun p : Unit × Unit ↦ y p.1 (τ p.2)) 2 (P_y.prod P_τ) ∧
    MemLp (fun p : Unit × Unit ↦ φ x₀ (τ p.2)) 2 (P_y.prod P_τ) ∧
    MemLp (fun p : Unit × Unit ↦ fStar (y p.1 0) (τ p.2)) 2 (P_y.prod P_τ) ∧
    IsPopulationRiskMinimizer (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar ∧
    populationTimeAwareLoss (P_y.prod P_τ) (fun p t ↦ y p.1 t) (fun p ↦ τ p.2) fStar = 0 ∧
    (∀ u : EuclideanSpace ℝ (Fin 1), ContinuousWithinAt (fStar u) (Ici (0 : ℝ)) 0) ∧
    (∫ ω₁, fStar (y ω₁ 0) 0 ∂P_y) ≠ x₀ ∧
    ‖(∫ ω₁, fStar (y ω₁ 0) 0 ∂P_y) - x₀‖ = 1 := by
  dsimp only
  have h_single_eq : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) =
      fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext t i; simp [EuclideanSpace.single, PiLp.single_apply]
  have h_single_cont : Continuous (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) := by
    rw [h_single_eq]; exact continuous_id.smul continuous_const
  have hφ_cont : ∀ x : EuclideanSpace ℝ (Fin 1),
      Continuous (fun t : ℝ ↦ x + EuclideanSpace.single 0 t) :=
    fun x ↦ continuous_const.add h_single_cont
  have hfStar_loss :
      populationTimeAwareLoss ((Measure.dirac ()).prod (Measure.dirac ()))
        (fun (_ : Unit × Unit) (t : ℝ) ↦ EuclideanSpace.single (0 : Fin 1) t)
        (fun (_ : Unit × Unit) ↦ (1 : ℝ))
        (fun (_ : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) ↦ EuclideanSpace.single 0 1) = 0 := by
    rw [populationTimeAwareLoss_def]; simp
  have h_norm_e0 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 (0 : Fin 1)
  refine ⟨by simp [EuclideanSpace.single], fun _ ↦ ⟨zero_lt_one, le_rfl⟩, measurable_const, ?_,
    (hφ_cont 0).measurable, memLp_const _, by simp, memLp_const _,
    ?_, hfStar_loss, fun _ ↦ continuousWithinAt_const, ?_, ?_⟩
  · rw [denaturationDataAssumption_def]
    exact ⟨fun _ _ ↦ ⟨integrable_const _, by simp⟩,
      fun x ↦ (hφ_cont x).continuousWithinAt, fun _ _ _ _ _ ↦ indepFun_const_left _ _⟩
  · rw [isPopulationRiskMinimizer_def]
    refine ⟨measurable_const, fun f _ ↦ ?_⟩
    simp
  · rw [integral_dirac]
    intro h_eq
    have h_n := congrArg norm h_eq
    rw [h_norm_e0, norm_zero] at h_n
    exact one_ne_zero h_n
  · rw [integral_dirac, sub_zero]
    exact h_norm_e0

end ZeroSupportCounterexample

/-! ### Additive-Noise Invariance of Data Assumptions in Denatured-Noise2Noise -/

section DN2NNoiseInvariance

private lemma ext_prod_four {α₁ β₁ α₂ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    {μ ν : Measure ((α₁ × β₁) × (α₂ × β₂))} [IsFiniteMeasure μ]
    (h : ∀ {s₁ : Set α₁} {t₁ : Set β₁} {s₂ : Set α₂} {t₂ : Set β₂},
      MeasurableSet s₁ → MeasurableSet t₁ → MeasurableSet s₂ → MeasurableSet t₂ →
      μ ((s₁ ×ˢ t₁) ×ˢ (s₂ ×ˢ t₂)) = ν ((s₁ ×ˢ t₁) ×ˢ (s₂ ×ˢ t₂))) :
    μ = ν := by
  have h_univ : μ univ = ν univ := by simpa [univ_prod_univ] using h .univ .univ .univ .univ
  have : IsFiniteMeasure ν := ⟨by rw [← h_univ]; exact measure_lt_top μ univ⟩
  refine Measure.ext_prod fun {u} {v} hu hv ↦ ?_
  have h_left : ∀ {s₁ : Set α₁} {t₁ : Set β₁}, MeasurableSet s₁ → MeasurableSet t₁ →
      μ ((s₁ ×ˢ t₁) ×ˢ v) = ν ((s₁ ×ˢ t₁) ×ˢ v) := by
    intro s₁ t₁ hs₁ ht₁
    have h_eq : (μ.restrict ((s₁ ×ˢ t₁) ×ˢ univ)).map Prod.snd =
        (ν.restrict ((s₁ ×ˢ t₁) ×ˢ univ)).map Prod.snd := by
      have : IsFiniteMeasure ((μ.restrict ((s₁ ×ˢ t₁) ×ˢ univ)).map Prod.snd) :=
        Measure.isFiniteMeasure_map _ _
      refine Measure.ext_prod fun {s₂} {t₂} hs₂ ht₂ ↦ ?_
      simp only [Measure.map_apply measurable_snd (hs₂.prod ht₂),
        Measure.restrict_apply (measurable_snd (hs₂.prod ht₂))]
      have hset : Prod.snd ⁻¹' (s₂ ×ˢ t₂) ∩ (s₁ ×ˢ t₁) ×ˢ (univ : Set (α₂ × β₂)) =
          (s₁ ×ˢ t₁) ×ˢ (s₂ ×ˢ t₂) := by ext p; simp [mem_prod, and_comm]
      rw [hset, h hs₁ ht₁ hs₂ ht₂]
    have hv_eq := congrArg (fun m : Measure (α₂ × β₂) ↦ m v) h_eq
    simp only [Measure.map_apply measurable_snd hv,
      Measure.restrict_apply (measurable_snd hv)] at hv_eq
    have hset : Prod.snd ⁻¹' v ∩ (s₁ ×ˢ t₁) ×ˢ (univ : Set (α₂ × β₂)) = (s₁ ×ˢ t₁) ×ˢ v := by
      ext p; simp [mem_prod, and_comm]
    rwa [hset] at hv_eq
  have h_eq : (μ.restrict (univ ×ˢ v)).map Prod.fst = (ν.restrict (univ ×ˢ v)).map Prod.fst := by
    have : IsFiniteMeasure ((μ.restrict (univ ×ˢ v)).map Prod.fst) :=
      Measure.isFiniteMeasure_map _ _
    refine Measure.ext_prod fun {s₁} {t₁} hs₁ ht₁ ↦ ?_
    simp only [Measure.map_apply measurable_fst (hs₁.prod ht₁),
      Measure.restrict_apply (measurable_fst (hs₁.prod ht₁))]
    have hset : Prod.fst ⁻¹' (s₁ ×ˢ t₁) ∩ (univ : Set (α₁ × β₁)) ×ˢ v = (s₁ ×ˢ t₁) ×ˢ v := by
      ext p; simp [mem_prod]
    rw [hset, h_left hs₁ ht₁]
  have hu_eq := congrArg (fun m : Measure (α₁ × β₁) ↦ m u) h_eq
  simp only [Measure.map_apply measurable_fst hu,
    Measure.restrict_apply (measurable_fst hu)] at hu_eq
  have hset : Prod.fst ⁻¹' u ∩ (univ : Set (α₁ × β₁)) ×ˢ v = u ×ˢ v := by ext p; simp [mem_prod]
  rwa [hset] at hu_eq

private lemma indepFun_pair_swap_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    {Y₁ : Ω → α₁} {Y₂ : Ω → α₂} {Z₁ : Ω → β₁} {Z₂ : Ω → β₂}
    (hY₁ : AEMeasurable Y₁ μ) (hY₂ : AEMeasurable Y₂ μ)
    (hZ₁ : AEMeasurable Z₁ μ) (hZ₂ : AEMeasurable Z₂ μ)
    (hY : Y₁ ⟂ᵢ[μ] Y₂) (hZ : Z₁ ⟂ᵢ[μ] Z₂)
    (hYZ : (fun ω ↦ (Y₁ ω, Y₂ ω)) ⟂ᵢ[μ] (fun ω ↦ (Z₁ ω, Z₂ ω))) :
    (fun ω ↦ (Y₁ ω, Z₁ ω)) ⟂ᵢ[μ] (fun ω ↦ (Y₂ ω, Z₂ ω)) := by
  have hYZ₁ : Y₁ ⟂ᵢ[μ] Z₁ := hYZ.comp measurable_fst measurable_fst
  have hYZ₂ : Y₂ ⟂ᵢ[μ] Z₂ := hYZ.comp measurable_snd measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map (hY₁.prodMk hZ₁) (hY₂.prodMk hZ₂)]
  have : IsFiniteMeasure (μ.map fun ω ↦ ((Y₁ ω, Z₁ ω), (Y₂ ω, Z₂ ω))) :=
    Measure.isFiniteMeasure_map μ _
  refine ext_prod_four fun {s₁} {t₁} {s₂} {t₂} hs₁ ht₁ hs₂ ht₂ ↦ ?_
  have hm4 : AEMeasurable (fun ω ↦ ((Y₁ ω, Z₁ ω), (Y₂ ω, Z₂ ω))) μ :=
    (hY₁.prodMk hZ₁).prodMk (hY₂.prodMk hZ₂)
  rw [Measure.map_apply_of_aemeasurable hm4 ((hs₁.prod ht₁).prod (hs₂.prod ht₂)),
    Measure.prod_prod,
    Measure.map_apply_of_aemeasurable (hY₁.prodMk hZ₁) (hs₁.prod ht₁),
    Measure.map_apply_of_aemeasurable (hY₂.prodMk hZ₂) (hs₂.prod ht₂)]
  have hpre4 : (fun ω ↦ ((Y₁ ω, Z₁ ω), (Y₂ ω, Z₂ ω))) ⁻¹' ((s₁ ×ˢ t₁) ×ˢ (s₂ ×ˢ t₂)) =
      ((fun ω ↦ (Y₁ ω, Y₂ ω)) ⁻¹' (s₁ ×ˢ s₂)) ∩
        ((fun ω ↦ (Z₁ ω, Z₂ ω)) ⁻¹' (t₁ ×ˢ t₂)) := by
    ext ω; simp [mem_prod, and_left_comm, and_assoc]
  rw [hpre4, hYZ.measure_inter_preimage_eq_mul _ _ (hs₁.prod hs₂) (ht₁.prod ht₂)]
  change μ (Y₁ ⁻¹' s₁ ∩ Y₂ ⁻¹' s₂) * μ (Z₁ ⁻¹' t₁ ∩ Z₂ ⁻¹' t₂) =
    μ (Y₁ ⁻¹' s₁ ∩ Z₁ ⁻¹' t₁) * μ (Y₂ ⁻¹' s₂ ∩ Z₂ ⁻¹' t₂)
  rw [hY.measure_inter_preimage_eq_mul _ _ hs₁ hs₂,
    hZ.measure_inter_preimage_eq_mul _ _ ht₁ ht₂,
    hYZ₁.measure_inter_preimage_eq_mul _ _ hs₁ ht₁,
    hYZ₂.measure_inter_preimage_eq_mul _ _ hs₂ ht₂,
    mul_mul_mul_comm]

section DN2NProcessPerturbation

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ} {T : ℝ}
  {y ε : Ω → ℝ → EuclideanSpace ℝ (Fin d)}
  {φ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {x₀ : EuclideanSpace ℝ (Fin d)}

/-- Perturbing a denatured process $\bm{y}_t$ by integrable zero-mean additive noise
$\bm{\varepsilon}_t$ whose time-indexed pairs $(\bm{y}_t, \bm{\varepsilon}_t)$ and
$(\bm{y}_{t'}, \bm{\varepsilon}_{t'})$ are independent for distinct times $t \neq t'$ preserves
`denaturationDataAssumption` with the same denaturation family $\phi$ and clean target
$\bm{x}_0$. -/
theorem dn2n_noise_preserves_assumption1
    (hAssump : denaturationDataAssumption P T y φ x₀)
    (hε_int : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ ε ω t) P)
    (hε_mean : ∀ t ∈ Icc (0 : ℝ) T, (∫ ω, ε ω t ∂P) = 0)
    (h_pair_indep : ∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, t ≠ t' →
      IndepFun (fun ω ↦ (y ω t, ε ω t)) (fun ω ↦ (y ω t', ε ω t')) P) :
    denaturationDataAssumption P T (fun ω t ↦ y ω t + ε ω t) φ x₀ := by
  rw [denaturationDataAssumption_def] at hAssump ⊢
  rcases hAssump with ⟨hA, hB, _⟩
  refine ⟨fun t ht ↦ ?_, hB, fun t ht t' ht' hne ↦ ?_⟩
  · refine ⟨(hA t ht).1.add (hε_int t ht), ?_⟩
    rw [integral_add (hA t ht).1 (hε_int t ht), (hA t ht).2, hε_mean t ht, add_zero]
  · exact (h_pair_indep t ht t' ht' hne).comp continuous_add.measurable continuous_add.measurable

/-- Process-independence variant of `dn2n_noise_preserves_assumption1`: when $\bm{\varepsilon}_t$
is integrable, zero-mean, pairwise independent across distinct times $t \neq t'$, and two-time
marginals $(\bm{\varepsilon}_t, \bm{\varepsilon}_{t'})$ are independent of
$(\bm{y}_t, \bm{y}_{t'})$ under a probability measure `P`, the perturbed process
$\bm{y}_t + \bm{\varepsilon}_t$ satisfies `denaturationDataAssumption`. -/
theorem dn2n_noise_preserves_assumption1_of_process_indep [IsProbabilityMeasure P]
    (hAssump : denaturationDataAssumption P T y φ x₀)
    (hε_int : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ ε ω t) P)
    (hε_mean : ∀ t ∈ Icc (0 : ℝ) T, (∫ ω, ε ω t ∂P) = 0)
    (hε_indep : ∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, t ≠ t' →
      IndepFun (fun ω ↦ ε ω t) (fun ω ↦ ε ω t') P)
    (hyε_indep : ∀ t ∈ Icc (0 : ℝ) T, ∀ t' ∈ Icc (0 : ℝ) T, t ≠ t' →
      IndepFun (fun ω ↦ (y ω t, y ω t')) (fun ω ↦ (ε ω t, ε ω t')) P) :
    denaturationDataAssumption P T (fun ω t ↦ y ω t + ε ω t) φ x₀ := by
  refine dn2n_noise_preserves_assumption1 P hAssump hε_int hε_mean fun t ht t' ht' hne ↦ ?_
  rw [denaturationDataAssumption_def] at hAssump
  exact indepFun_pair_swap_of_indepFun
    (hAssump.1 t ht).1.aemeasurable (hAssump.1 t' ht').1.aemeasurable
    (hε_int t ht).aemeasurable (hε_int t' ht').aemeasurable
    (hAssump.2.2 t ht t' ht' hne) (hε_indep t ht t' ht' hne) (hyε_indep t ht t' ht' hne)

end DN2NProcessPerturbation

/-- Whenever $\tau \neq 0$ almost everywhere under `P`, `dn2nTransformedPopulationLoss` coincides
with `populationTimeAwareLoss` evaluated on the noise-perturbed process
$(\omega, t) \mapsto \bm{y}_0(\omega) + \bm{\varepsilon}(\omega)$ at $t = 0$ and
$\bm{y}_t(\omega) + \bm{\varepsilon}'(\omega)$ at $t \neq 0$. -/
theorem dn2nTransformedPopulationLoss_eq_populationTimeAwareLoss {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} (y : Ω → ℝ → EuclideanSpace ℝ (Fin d)) (τ : Ω → ℝ)
    (ε ε' : Ω → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (hτ_ne : ∀ᵐ ω ∂P, τ ω ≠ 0) :
    dn2nTransformedPopulationLoss P y τ ε ε' f =
      populationTimeAwareLoss P
        (fun ω t ↦
          let _ := Classical.propDecidable
          if t = 0 then y ω 0 + ε ω else y ω t + ε' ω)
        τ f := by
  rw [dn2nTransformedPopulationLoss_def, populationTimeAwareLoss_def]
  refine integral_congr_ae ?_
  filter_upwards [hτ_ne] with ω hω; simp [hω]

end DN2NNoiseInvariance

end Papers.arxiv_2405_01124
