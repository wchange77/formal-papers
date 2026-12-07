module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan R. Cangelosi, Matthias
   Heinkenschloss, "Sensitivity of ODE Solutions and Quantities of Interest with Respect to
   Component Functions in the Dynamics", arXiv:2411.09655, https://arxiv.org/abs/2411.09655,
   DOI: https://doi.org/10.1137/25m1729563. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CaratheodorySpace
public import PaperLib.Analysis.ODE.CaratheodoryPeano
public import PaperLib.NumericalAnalysis.ModelReduction.LocalLogLipschitz

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Errata Counterexamples and Repaired Companion Bounds for Component Sensitivity of ODEs

Compiling counterexamples and sharp repaired companion bounds auditing three mathematical errata
in Cangelosi and Heinkenschloss, *Sensitivity of ODE Solutions and Quantities of Interest with
Respect to Component Functions in the Dynamics* (`arXiv:2411.09655`):

1. **Lower integration limit `0` vs `t₀`**: on `I = (-1, 1)` over `Fin 1 → ℝ`, unit drift between
   `g_* = 0` and `g_hat = 1` satisfies all smoothness, `CaratheodoryCk` order-`2`, `Q`-Lipschitz,
   and integrability hypotheses, yet violates the literal bound from `0` on `(-1, 1]` (including
   `t = 0`), while satisfying the repaired bound from `t₀ = -1` on `[-1, 1]`.
2. **Appendix Nemytskii Fréchet quadratic step**: `scaledFreqSinCk` lies in `CaratheodoryCk` order
   `1` (not `2`) on `(0, 1)` with `‖δg‖ ≤ ‖g‖` against a constant base model `g` whose zero
   Jacobian is `L_g1`-Lipschitz for all `L_g1 > 0`; yet every `L₁ : ℝ` fails the claimed a.e.
   quadratic perturbation-Jacobian step, while `‖δg‖ ‖δx(t)‖` holds unconditionally.
3. **Comparison lemma regularity sharpness**: `(Ioi 0).indicator 1` on `[0, T]` (`T > 0`) refutes
   open-interval differentiability without endpoint continuity, and `TauCeti.cantorFunction` on
   `[0, 1]` refutes a.e. differentiability without absolute continuity.

## Main declarations

* `Papers.arxiv_2411_09655.Errata.error_estimate_counterexample_lower_limit_zero`,
  `Papers.arxiv_2411_09655.Errata.qNorm_sub_le_mul_integral_exp_from_init`.
* `Papers.arxiv_2411_09655.Errata.scaledFreqSinCk`,
  `Papers.arxiv_2411_09655.Errata.appendix_frechet_step_counterexample`.
* `Papers.arxiv_2411_09655.Errata.comparison_counterexample_open_deriv_discontinuous`,
  `Papers.arxiv_2411_09655.Errata.comparison_counterexample_ae_deriv_cantor`,
  `Papers.arxiv_2411_09655.Errata.comparison_of_differentiableOn_Icc`,
  `Papers.arxiv_2411_09655.Errata.comparison_of_absolutelyContinuousOnInterval_ae_deriv_le`.

## Source correspondence

* `M172956.tex`:
  - `\label{thm:error-estimate-comparison-lemma}`,
    `\label{eq:error-estimate-comparison-lemma}` (lines 719–735):
    `error_estimate_counterexample_lower_limit_zero`, `qNorm_sub_le_mul_integral_exp_from_init`.
  - `\label{thm:F-Frechet_point}`, `\label{eq:Lipschitz_g_x}` (lines 1215–1219, 1300–1308):
    `scaledFreqSinCk`, `appendix_frechet_step_counterexample`.
  - `\label{lem:comparison}` (lines 702–712):
    `comparison_counterexample_open_deriv_discontinuous`,
    `comparison_counterexample_ae_deriv_cantor`, `comparison_of_differentiableOn_Icc`,
    `comparison_of_absolutelyContinuousOnInterval_ae_deriv_le`.

## Formalization Notes

1. **`M172956.tex:731–733`**: `\eqref{eq:IVP}` has
   initial time `t_0`, yet `\eqref{eq:error-estimate-comparison-lemma}` integrates from `0`
   (`\eqref{eq:uniformly-lipschitz}` also writes `‖g_1 - g_2‖_Q` for `Q ∈ ℝ^{n_x × n_x}`, requiring
   `n_g = n_x` or the component norm of `\eqref{eq:g-error}`); refuted at `t_0 = -1` and repaired
   from `t_0`.
2. **`M172956.tex:1303–1305` (`\label{thm:F-Frechet_point}` proof)**: applies `L_g^1` of `g_x` to
   `δg_x` for `δg ∈ G^1(I)`; refuted for all `L₁ : ℝ`, while `\eqref{eq:r_23_bound}` holds via
   `‖δg(t, x + δx) - δg(t, x)‖ ≤ ‖δg‖ ‖δx(t)‖`.
3. **`M172956.tex:702–712`**: open-interval differentiability requires
   endpoint continuity (line 710 also has a stray `ds`), and a.e. differentiability requires
   absolute continuity on `[0, T]`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2411_09655.Errata

/-! ### 1. Lower integration limit `0` vs `t₀` in the perturbation error estimate -/

section LowerIntegrationLimit

private lemma qNorm_one_fin_one (v : Fin 1 → ℝ) :
    Matrix.qNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) v = |v 0| := by
  rw [Matrix.qNorm_def, Matrix.qNormSq_one, dotProduct, Fin.sum_univ_one, ← sq,
    Real.sqrt_sq_eq_abs]

private lemma localQLogLipschitz_zero_fin_one (y : Fin 1 → ℝ) :
    Matrix.localQLogLipschitz (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ 0) y = 0 := by
  have hloc := Matrix.isLocalOneSidedQLipschitz_mulVec Matrix.PosDef.one
    (0 : Matrix (Fin 1) (Fin 1) ℝ) y
  have hsmul := Matrix.localQLogLipschitz_smul_of_nonneg Matrix.PosDef.one hloc le_rfl
  rwa [show (fun x : Fin 1 → ℝ ↦ (0 : ℝ) • (0 : Matrix (Fin 1) (Fin 1) ℝ).mulVec x) =
    fun _ ↦ 0 by ext x i; simp, zero_mul] at hsmul

/-- Explicit counterexample on `I = (-1, 1)` (`t₀ = -1 < tf = 1`) over `Fin 1 → ℝ` showing that
under all smoothness, `CaratheodoryCk` order-`2`, `Q`-Lipschitz, and integrability hypotheses,
integrating the weighted logarithmic-Lipschitz Grönwall bound from `0` instead of `t₀` fails at
`t = 0` and on `(-1, 1]`, whereas integrating from `t₀ = -1` holds across `[-1, 1]`. -/
theorem error_estimate_counterexample_lower_limit_zero :
    let t₀ : ℝ := -1; let tf : ℝ := 1; let L : ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ g ↦ g
    let g_star : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ 0
    let g_hat : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 1
    let x_star : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let x_hat : ℝ → (Fin 1 → ℝ) := fun t _ ↦ t + 1
    let ε : ℝ → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 1
    let μ := volume.restrict (Ioo t₀ tf)
    t₀ < tf ∧ Q.PosDef ∧ 0 < L ∧
      Continuous (fun p : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2.1 p.2.2) ∧
      IsPreCaratheodoryCk μ 2 g_star ∧ IsPreCaratheodoryCk μ 2 g_hat ∧
      (∃ G_star G_hat : CaratheodoryCk μ (Fin 1 → ℝ) (Fin 1 → ℝ) 2,
        (∀ᵐ t ∂μ, ∀ x, G_star.rep t x = g_star t x) ∧
          (∀ᵐ t ∂μ, ∀ x, G_hat.rep t x = g_hat t x)) ∧
      AbsolutelyContinuousOnInterval x_star t₀ tf ∧ x_star t₀ = 0 ∧
      (∀ t ∈ Icc t₀ tf, HasDerivAt x_star (f t (x_star t) (g_star t (x_star t))) t) ∧
      AbsolutelyContinuousOnInterval x_hat t₀ tf ∧ x_hat t₀ = 0 ∧
      (∀ t ∈ Icc t₀ tf, HasDerivAt x_hat (f t (x_hat t) (g_hat t (x_hat t))) t) ∧
      (∀ t x g₁ g₂, Matrix.qNorm Q (f t x g₁ - f t x g₂) ≤ L * Matrix.qNorm Q (g₁ - g₂)) ∧
      (∀ t x, Matrix.qNorm Q (g_hat t x - g_star t x) ≤ ε t x) ∧
      (∀ t, Matrix.IsLocalOneSidedQLipschitz Q (fun x ↦ f t x (g_star t x)) (x_hat t)) ∧
      IntegrableOn (fun t ↦ Matrix.localQLogLipschitz Q
        (fun x ↦ f t x (g_star t x)) (x_hat t)) (Icc t₀ tf) ∧
      IntegrableOn (fun t ↦ ε t (x_hat t)) (Icc t₀ tf) ∧ (0 : ℝ) ∈ Icc t₀ tf ∧
      ¬ (Matrix.qNorm Q (x_hat 0 - x_star 0) ≤ L * ∫ s in (0 : ℝ)..0, ε s (x_hat s) *
          Real.exp (∫ τ in s..0,
            Matrix.localQLogLipschitz Q (fun x ↦ f τ x (g_star τ x)) (x_hat τ))) ∧
      (∀ t ∈ Ioc t₀ tf, ¬ (Matrix.qNorm Q (x_hat t - x_star t) ≤
          L * ∫ s in (0 : ℝ)..t, ε s (x_hat s) * Real.exp (∫ τ in s..t,
            Matrix.localQLogLipschitz Q (fun x ↦ f τ x (g_star τ x)) (x_hat τ)))) ∧
      (∀ t ∈ Icc t₀ tf, Matrix.qNorm Q (x_hat t - x_star t) ≤
          L * ∫ s in t₀..t, ε s (x_hat s) * Real.exp (∫ τ in s..t,
            Matrix.localQLogLipschitz Q (fun x ↦ f τ x (g_star τ x)) (x_hat τ))) := by
  dsimp only
  have h_hat_lip : LipschitzWith 1 (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t + 1)) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]; intro _; simp [Real.dist_eq]
  have hlog : ∀ τ : ℝ, Matrix.localQLogLipschitz (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ ↦ (0 : Fin 1 → ℝ)) (fun _ ↦ τ + 1) = 0 := fun τ ↦ localQLogLipschitz_zero_fin_one _
  have hloc : ∀ t : ℝ, Matrix.IsLocalOneSidedQLipschitz (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ ↦ (0 : Fin 1 → ℝ)) (fun _ ↦ t + 1) := fun t ↦ by
    simpa only [show (0 : Matrix (Fin 1) (Fin 1) ℝ).mulVec = fun _ ↦ 0 by ext x i; simp] using
      Matrix.isLocalOneSidedQLipschitz_mulVec Matrix.PosDef.one
        (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ ↦ t + 1)
  have hp0 := isPreCaratheodoryCk_zero (E := Fin 1 → ℝ) (F := Fin 1 → ℝ)
    (volume.restrict (Ioo (-1 : ℝ) 1)) 2
  have hp1 := isPreCaratheodoryCk_const (E := Fin 1 → ℝ)
    (volume.restrict (Ioo (-1 : ℝ) 1)) 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  refine ⟨by norm_num, Matrix.PosDef.one, zero_lt_one, continuous_snd.comp continuous_snd,
    hp0, hp1, ⟨CaratheodoryCk.mkOfPre _ hp0, CaratheodoryCk.mkOfPre _ hp1,
      CaratheodoryCk.rep_mkOfPre_ae _ hp0, CaratheodoryCk.rep_mkOfPre_ae _ hp1⟩,
    (LipschitzWith.const (0 : Fin 1 → ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval, rfl,
    fun t _ ↦ hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_const t (0 : ℝ),
    h_hat_lip.lipschitzOnWith.absolutelyContinuousOnInterval, by ext; norm_num,
    fun t _ ↦ hasDerivAt_pi.mpr fun _ ↦ by simpa using (hasDerivAt_id t).add_const (1 : ℝ),
    fun _ _ _ _ ↦ by rw [one_mul], fun _ _ ↦ by rw [sub_zero, qNorm_one_fin_one]; norm_num,
    hloc, by simp_rw [hlog]; exact integrableOn_zero,
    integrableOn_const (hs := measure_Icc_lt_top.ne), by norm_num, ?_, ?_, ?_⟩
  · rw [sub_zero, qNorm_one_fin_one, intervalIntegral.integral_same, mul_zero]; norm_num
  · intro t ht; rw [sub_zero, qNorm_one_fin_one, abs_of_nonneg (by linarith [ht.1])]
    simp_rw [hlog, intervalIntegral.integral_zero, Real.exp_zero, mul_one,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, one_mul]; linarith
  · intro t ht; rw [sub_zero, qNorm_one_fin_one, abs_of_nonneg (by linarith [ht.1])]
    simp_rw [hlog, intervalIntegral.integral_zero, Real.exp_zero, mul_one,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add, one_mul]; exact le_rfl

/-- General repaired weighted `Q`-norm perturbation estimate on `[t₀, tf]`: when two absolutely
continuous Carathéodory trajectories share the initial state at `t₀`, `f` is `L`-Lipschitz in its
component argument in the `Q`-norm along `x_hat`, and the `Q`-norm model error is bounded by `ε`,
the trajectory `Q`-error is bounded by integrating from `t₀` to `t` on `[t₀, tf]`. -/
theorem qNorm_sub_le_mul_integral_exp_from_init {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {t₀ tf L : ℝ} (ht₀ : t₀ ≤ tf) (hL : 0 ≤ L) {Ω : Set (n → ℝ)}
    {f : ℝ → (n → ℝ) → (n → ℝ) → (n → ℝ)} {g_star g_hat : ℝ → (n → ℝ) → (n → ℝ)}
    {x_hat x_star : ℝ → n → ℝ} {ε : ℝ → (n → ℝ) → ℝ} (hinit : x_hat t₀ = x_star t₀)
    (hx_hat_ac : AbsolutelyContinuousOnInterval x_hat t₀ tf)
    (hx_star_ac : AbsolutelyContinuousOnInterval x_star t₀ tf)
    (hx_star_deriv : ∀ᵐ t ∂volume.restrict (Icc t₀ tf),
      HasDerivAt x_star (f t (x_star t) (g_star t (x_star t))) t)
    (hx_hat_deriv : ∀ᵐ t ∂volume.restrict (Icc t₀ tf),
      HasDerivAt x_hat (f t (x_hat t) (g_hat t (x_hat t))) t)
    (hx_star_mem : ∀ t ∈ Icc t₀ tf, x_star t ∈ Ω)
    (hF_loc : ∀ᵐ t ∂volume.restrict (Icc t₀ tf),
      Matrix.IsLocalOneSidedQLipschitzOn Q Ω (fun x ↦ f t x (g_star t x)) (x_hat t))
    (hβ_int : IntegrableOn
      (fun t ↦ Matrix.localQLogLipschitzOn Q Ω (fun x ↦ f t x (g_star t x)) (x_hat t))
      (Icc t₀ tf))
    (hε_int : IntegrableOn (fun t ↦ ε t (x_hat t)) (Icc t₀ tf))
    (hf_lip : ∀ᵐ t ∂volume.restrict (Icc t₀ tf),
      Matrix.qNorm Q (f t (x_hat t) (g_star t (x_hat t)) - f t (x_hat t) (g_hat t (x_hat t))) ≤
        L * Matrix.qNorm Q (g_star t (x_hat t) - g_hat t (x_hat t)))
    (hg_err : ∀ᵐ t ∂volume.restrict (Icc t₀ tf),
      Matrix.qNorm Q (g_hat t (x_hat t) - g_star t (x_hat t)) ≤ ε t (x_hat t)) :
    ∀ t ∈ Icc t₀ tf, Matrix.qNorm Q (x_hat t - x_star t) ≤
        L * ∫ s in t₀..t, ε s (x_hat s) * Real.exp (∫ τ in s..t,
          Matrix.localQLogLipschitzOn Q Ω (fun x ↦ f τ x (g_star τ x)) (x_hat τ)) := by
  have hres : ∀ᵐ t ∂volume.restrict (Icc t₀ tf),
      Matrix.qNorm Q (f t (x_hat t) (g_star t (x_hat t)) - f t (x_hat t) (g_hat t (x_hat t))) ≤
        L * ε t (x_hat t) := by
    filter_upwards [hf_lip, hg_err] with t hfl hge
    rw [show g_star t (x_hat t) - g_hat t (x_hat t) = -(g_hat t (x_hat t) - g_star t (x_hat t)) by
      abel, Matrix.qNorm_neg] at hfl
    exact hfl.trans (mul_le_mul_of_nonneg_left hge hL)
  intro t ht
  simpa only [mul_assoc, intervalIntegral.integral_const_mul] using
    Matrix.qNorm_sub_le_integral_exp_of_localQLogLipschitzOn
      (F_star := fun s x ↦ f s x (g_star s x)) (F_hat := fun s x ↦ f s x (g_hat s x))
      hQ ht₀ hinit hx_hat_ac hx_star_ac hx_star_deriv hx_hat_deriv hx_star_mem hF_loc hβ_int
      (hε_int.const_mul L) hres t ht

end LowerIntegrationLimit

/-! ### 2. Appendix Nemytskii Fréchet proof-step counterexample (`G^1 \ G^2` oscillation) -/

section AppendixFrechetStep

/-- Equivalence class in `CaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) ℝ ℝ 1` generated by
`MeasureTheory.scaledFreqSinWitness`, which lies in order `1` but not order `2`. -/
noncomputable def scaledFreqSinCk :
    CaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 1)) ℝ ℝ 1 :=
  CaratheodoryCk.mkOfPre scaledFreqSinWitness
    isPreCaratheodoryCk_one_and_not_two_scaledFreqSinWitness.1

/-- Definitional unfolding of `scaledFreqSinCk`. -/
theorem scaledFreqSinCk_def :
    scaledFreqSinCk = CaratheodoryCk.mkOfPre scaledFreqSinWitness
      isPreCaratheodoryCk_one_and_not_two_scaledFreqSinWitness.1 := rfl

@[simp, grind =]
theorem norm_scaledFreqSinCk_eq : ‖scaledFreqSinCk‖ =
    caratheodoryPreNorm (volume.restrict (Ioo (0 : ℝ) 1)) 1 scaledFreqSinWitness := by
  rw [scaledFreqSinCk_def, CaratheodoryCk.norm_mkOfPre]

private lemma deriv_scaledFreqSinWitness {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    deriv (scaledFreqSinWitness t) y = Real.cos (y / t) := by
  rw [show scaledFreqSinWitness t = fun z : ℝ ↦ t * Real.sin (z / t) by
    ext z; rw [scaledFreqSinWitness_def]; simp [ht]]
  exact (((((hasDerivAt_id y).div_const t).sin).const_mul t).congr_deriv
    (by simp only [id_eq]; field_simp [ht.1.ne'])).deriv

/-- Counterexample refuting the intermediate quadratic perturbation-Jacobian inequality in the
pointwise Nemytskii Fréchet differentiability proof, paired with the valid first-order replacement
estimate: on `μ₀ = volume.restrict (Ioo 0 1)`, `δg = scaledFreqSinCk` fails order-`2` regularity,
and there exist `x : Lp ℝ ⊤ μ₀` (`0 < ‖x‖`) and `g : CaratheodoryCk μ₀ ℝ ℝ 1` (`0 < ‖g‖`,
`‖δg‖ ≤ ‖g‖`) satisfying the base Jacobian Lipschitz bound for every `L_g1 > 0` such that for
every `L₁ : ℝ`, some `δx` with `‖δx‖ ≤ ‖x‖` violates the claimed a.e. quadratic bound, while
`‖δg(t, x(t) + δx(t)) - δg(t, x(t))‖ ≤ ‖δg‖ ‖δx(t)‖` holds a.e. for all `δx`. -/
theorem appendix_frechet_step_counterexample :
    let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
    let δg : CaratheodoryCk μ₀ ℝ ℝ 1 := scaledFreqSinCk
    ¬ IsPreCaratheodoryCk μ₀ 2 scaledFreqSinWitness ∧
      ∃ (x : Lp ℝ ⊤ μ₀) (g : CaratheodoryCk μ₀ ℝ ℝ 1),
        0 < ‖x‖ ∧ 0 < ‖g‖ ∧ ‖δg‖ ≤ ‖g‖ ∧
        (∀ L_g1 : ℝ, 0 < L_g1 → ∀ᵐ t ∂μ₀, ∀ y₁ y₂ : ℝ,
          ‖fderiv ℝ (g.rep t) y₁ - fderiv ℝ (g.rep t) y₂‖ ≤ L_g1 * ‖y₁ - y₂‖) ∧
        (∀ L₁ : ℝ, ∃ δx : Lp ℝ ⊤ μ₀, ‖δx‖ ≤ ‖x‖ ∧
          ¬ (∀ᵐ t ∂μ₀, ‖δg.rep t (x t + δx t) - δg.rep t (x t)‖ ≤
              (L₁ / 2) * ‖δx t‖ ^ 2 + ‖fderiv ℝ (δg.rep t) (x t)‖ * ‖δx t‖)) ∧
        (∀ δx : Lp ℝ ⊤ μ₀,
          (∀ᵐ t ∂μ₀, ‖δg.rep t (x t + δx t) - δg.rep t (x t)‖ ≤ ‖δg‖ * ‖δx t‖) ∧
            ‖CaratheodoryCk.evalAlong (x + δx) δg - CaratheodoryCk.evalAlong x δg‖ ≤
              ‖δg‖ * ‖δx‖) := by
  dsimp only
  let μ₀ := volume.restrict (Ioo (0 : ℝ) 1)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hne : (ae μ₀).NeBot := ae_neBot.mpr fun h0 ↦ by
    have hm : μ₀ univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hm
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 0)).ne' hm
  let δg : CaratheodoryCk μ₀ ℝ ℝ 1 := scaledFreqSinCk
  let hx_mem : MemLp (fun t : ℝ ↦ (Real.pi / 2) * t) ⊤ μ₀ :=
    memLp_top_of_bound (measurable_id.const_mul (Real.pi / 2)).aestronglyMeasurable
      (Real.pi / 2) <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (div_pos hpi_pos zero_lt_two) ht.1)]
        nlinarith [ht.2]
  let x : Lp ℝ ⊤ μ₀ := hx_mem.toLp (fun t ↦ (Real.pi / 2) * t)
  let cG : ℝ := max ‖δg‖ 1
  have hcG_pos : 0 < cG := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let hg_mem : MemLp (fun _ : ℝ ↦ cG) ⊤ μ₀ := memLp_top_of_bound aestronglyMeasurable_const cG
    (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg hcG_pos.le])
  let gLp : Lp ℝ ⊤ μ₀ := hg_mem.toLp (fun _ ↦ cG)
  let g : CaratheodoryCk μ₀ ℝ ℝ 1 := CaratheodoryCk.constX ℝ 1 gLp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ by
    have hae0 : ∀ᵐ t ∂μ₀, (Real.pi / 2) * t = 0 := by
      filter_upwards [hx_mem.coeFn_toLp, hx0 ▸ Lp.coeFn_zero ℝ ⊤ μ₀] with t h1 h2
      exact h1.symm.trans h2
    have hsub : Ioo (0 : ℝ) 1 ⊆ {t : ℝ | ¬ (Real.pi / 2) * t = 0} :=
      fun t ht h0 ↦ (mul_pos (div_pos hpi_pos zero_lt_two) ht.1).ne' h0
    have hm := measure_mono_null hsub (ae_iff.mp hae0)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo] at hm
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 - 0)).ne' hm
  have hcG_le : cG ≤ ‖g‖ := by
    rw [CaratheodoryCk.norm_constX]
    have htop : eLpNorm gLp ⊤ μ₀ ≠ ⊤ := Lp.eLpNorm_ne_top gLp
    have hdef : ‖gLp‖ = (eLpNorm gLp ⊤ μ₀).toReal := Lp.norm_def gLp
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable gLp)] at htop hdef
    have hae : ∀ᵐ t ∂μ₀, cG ≤ ‖gLp‖ := by
      filter_upwards [hg_mem.coeFn_toLp, ae_le_eLpNormEssSup (f := gLp) (μ := μ₀)] with t hgt hle
      rw [hgt, ← ofReal_norm, Real.norm_of_nonneg hcG_pos.le] at hle
      simpa only [ENNReal.toReal_ofReal hcG_pos.le, ← hdef] using ENNReal.toReal_mono htop hle
    exact hae.exists.choose_spec
  have hg_lip : ∀ L_g1 : ℝ, 0 < L_g1 → ∀ᵐ t ∂μ₀, ∀ y₁ y₂ : ℝ,
      ‖fderiv ℝ (g.rep t) y₁ - fderiv ℝ (g.rep t) y₂‖ ≤ L_g1 * ‖y₁ - y₂‖ := fun L_g1 hL ↦ by
    filter_upwards [CaratheodoryCk.rep_constX_ae ℝ 1 gLp] with t hrep y₁ y₂
    rw [show g.rep t = fun _ : ℝ ↦ gLp t from funext hrep, fderiv_const_apply, fderiv_const_apply,
      sub_self, norm_zero]
    exact mul_nonneg hL.le (norm_nonneg _)
  refine ⟨isPreCaratheodoryCk_one_and_not_two_scaledFreqSinWitness.2, x, g, hx_pos,
    hcG_pos.trans_le hcG_le, (le_max_left ‖δg‖ 1).trans hcG_le, hg_lip, fun L₁ ↦ ?_, fun δx ↦ ?_⟩
  · let M : ℝ := max L₁ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right L₁ 1)
    let D : ℝ := (Real.pi ^ 2 + 1) * M
    have hD_pos : 0 < D := by positivity
    let r : ℝ := min (1 / 2) (1 / D)
    have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
    have hr_lt1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let d : ℝ → ℝ := (Ioo (0 : ℝ) r).indicator fun t ↦ -((Real.pi / 2) * t)
    have hd_meas : AEStronglyMeasurable d μ₀ :=
      ((measurable_id.const_mul (Real.pi / 2)).neg.indicator
        measurableSet_Ioo).aestronglyMeasurable
    have hd_le_x : ∀ᵐ t ∂μ₀, ‖d t‖ ≤ ‖x t‖ := by
      filter_upwards [hx_mem.coeFn_toLp] with t hxt
      rw [hxt]; dsimp only [d]
      by_cases ht : t ∈ Ioo (0 : ℝ) r
      · rw [Set.indicator_of_mem ht, norm_neg]
      · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _
    let hd_mem : MemLp d ⊤ μ₀ := MemLp.mono (Lp.memLp x) hd_meas hd_le_x
    let δx : Lp ℝ ⊤ μ₀ := hd_mem.toLp d
    have hδx_norm : ‖δx‖ ≤ ‖x‖ := Lp.norm_le_norm_of_ae_le <| by
      filter_upwards [hd_mem.coeFn_toLp, hd_le_x] with t hdt hle using hdt ▸ hle
    refine ⟨δx, hδx_norm, fun hae ↦ ?_⟩
    have hcomb : ∀ᵐ t ∂μ₀, x t = (Real.pi / 2) * t ∧ δx t = d t ∧
        (∀ y : ℝ, δg.rep t y = scaledFreqSinWitness t y) ∧
        ‖δg.rep t (x t + δx t) - δg.rep t (x t)‖ ≤
          (L₁ / 2) * ‖δx t‖ ^ 2 + ‖fderiv ℝ (δg.rep t) (x t)‖ * ‖δx t‖ := by
      filter_upwards [hx_mem.coeFn_toLp, hd_mem.coeFn_toLp,
        CaratheodoryCk.rep_mkOfPre_ae scaledFreqSinWitness
          isPreCaratheodoryCk_one_and_not_two_scaledFreqSinWitness.1, hae] with
        t hxt hdxt hrep hineq using ⟨hxt, hdxt, hrep, hineq⟩
    have hsub : Ioo (0 : ℝ) r ⊆ {t : ℝ | ¬ (x t = (Real.pi / 2) * t ∧ δx t = d t ∧
        (∀ y : ℝ, δg.rep t y = scaledFreqSinWitness t y) ∧
        ‖δg.rep t (x t + δx t) - δg.rep t (x t)‖ ≤
          (L₁ / 2) * ‖δx t‖ ^ 2 + ‖fderiv ℝ (δg.rep t) (x t)‖ * ‖δx t‖)} := by
      rintro t ht ⟨hxt, hdxt, hrep, hineq⟩
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hr_lt1⟩
      have hdt : d t = -((Real.pi / 2) * t) := Set.indicator_of_mem ht _
      have hfderiv0 : ‖fderiv ℝ (δg.rep t) ((Real.pi / 2) * t)‖ = 0 := by
        rw [funext hrep, ← norm_iteratedFDeriv_one (𝕜 := ℝ),
          norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one,
          deriv_scaledFreqSinWitness ht01, mul_div_cancel_right₀ (Real.pi / 2) ht01.1.ne',
          Real.cos_pi_div_two, norm_zero]
      rw [hxt, hdxt, hdt, add_neg_cancel, hfderiv0, zero_mul, add_zero, hrep 0, hrep _,
        scaledFreqSinWitness_def, scaledFreqSinWitness_def] at hineq
      simp only [ht01, ↓reduceIte, zero_div, Real.sin_zero, mul_zero,
        mul_div_cancel_right₀ (Real.pi / 2) ht01.1.ne', Real.sin_pi_div_two, mul_one, zero_sub,
        norm_neg, Real.norm_eq_abs, abs_of_pos ht01.1,
        abs_of_pos (mul_pos (div_pos hpi_pos zero_lt_two) ht01.1)] at hineq
      have hLM : L₁ ≤ M := le_max_left L₁ 1
      have hDt : t * D < 1 := (lt_div_iff₀ hD_pos).mp (ht.2.trans_le (min_le_right _ _))
      have h1 : (L₁ / 2) * (Real.pi / 2 * t) ^ 2 ≤ (M / 2) * (Real.pi / 2 * t) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have h2 : (M / 2) * (Real.pi / 2 * t) ^ 2 < D * t ^ 2 := by
        dsimp only [D]; nlinarith [sq_pos_of_pos ht.1]
      have h3 : D * t ^ 2 < t := by nlinarith [ht.1]
      linarith
    have hnull : μ₀ (Ioo (0 : ℝ) r) = 0 := measure_mono_null hsub (ae_iff.mp hcomb)
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo_right hr_lt1.le), Real.volume_Ioo,
      sub_zero] at hnull
    exact (ENNReal.ofReal_pos.mpr hr_pos).ne' hnull
  · exact ⟨(CaratheodoryCk.ae_norm_rep_sub_le (le_rfl : 1 ≤ 1) δg).mono fun t hlip ↦ by
      simpa only [add_sub_cancel_left] using hlip (x t + δx t) (x t),
      by simpa only [add_sub_cancel_left] using
        CaratheodoryCk.norm_evalAlong_sub_le (le_rfl : 1 ≤ 1) δg (x + δx) x⟩

end AppendixFrechetStep

/-! ### 3. Sharpness of continuity and absolute continuity in the comparison lemma -/

section ComparisonSharpness

/-- Endpoint-continuity sharpness counterexample on `[0, T]` for every `T > 0`: the jump indicator
`e = (Ioi 0).indicator 1` with `α = 0` and `β = 0` is integrable on `[0, T]` and differentiable on
`(0, T)` with `deriv e t ≤ β t * e t + α t`, yet fails continuity on `[0, T]` and violates the
comparison bound across `(0, T]` (and in particular at `t = T`). -/
theorem comparison_counterexample_open_deriv_discontinuous {T : ℝ} (hT : 0 < T) :
    let e : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)
    let α : ℝ → ℝ := 0; let β : ℝ → ℝ := 0
    IntegrableOn e (Icc 0 T) ∧ IntegrableOn α (Icc 0 T) ∧ IntegrableOn β (Icc 0 T) ∧
      ¬ ContinuousOn e (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ e t ∧ deriv e t ≤ β t * e t + α t) ∧
      (∀ t ∈ Ioc 0 T, ¬ (e t ≤ (∫ s in (0 : ℝ)..t, α s * Real.exp (∫ τ in s..t, β τ)) +
          Real.exp (∫ τ in (0 : ℝ)..t, β τ) * e 0)) ∧
      ¬ (e T ≤ (∫ s in (0 : ℝ)..T, α s * Real.exp (∫ τ in s..T, β τ)) +
          Real.exp (∫ τ in (0 : ℝ)..T, β τ) * e 0) := by
  dsimp only
  let e : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun _ ↦ (1 : ℝ)
  have he0 : e 0 = 0 := Set.indicator_of_notMem (notMem_Ioi.mpr le_rfl) _
  have hnot_cont : ¬ ContinuousOn e (Icc 0 T) := fun hcont ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont 0 ⟨le_rfl, hT.le⟩)
      (1 / 2) (by norm_num)
    let r : ℝ := min (δ / 2) T
    have hr_pos : 0 < r := lt_min (half_pos hδ) hT
    have hr_dist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hlt := hball ⟨hr_pos.le, min_le_right _ _⟩ hr_dist
    rw [show e r = 1 from Set.indicator_of_mem hr_pos _, he0, Real.dist_eq] at hlt; norm_num at hlt
  have hviol : ∀ t ∈ Ioc 0 T,
      ¬ (e t ≤ (∫ s in (0 : ℝ)..t, (0 : ℝ) * Real.exp (∫ _ in s..t, (0 : ℝ))) +
          Real.exp (∫ _ in (0 : ℝ)..t, (0 : ℝ)) * e 0) := fun t ht ↦ by
    rw [show e t = 1 from Set.indicator_of_mem ht.1 _, he0]; simp
  refine ⟨(integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioi,
    integrableOn_zero, integrableOn_zero, hnot_cont, fun t ht ↦ ?_, hviol, hviol T ⟨hT, le_rfl⟩⟩
  have hd : HasDerivAt e 0 t := by
    refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with _ hs using Set.indicator_of_mem hs _
  exact ⟨hd.differentiableAt, by rw [hd.deriv]; norm_num⟩

/-- Absolute-continuity sharpness counterexample on `[0, 1]`: `TauCeti.cantorFunction` with
`α = 0` and `β = 0` is continuous and integrable on `[0, 1]` and differentiable a.e. on `(0, 1)`
with zero derivative, yet fails `AbsolutelyContinuousOnInterval` and violates the comparison bound
at `t = 1`. -/
theorem comparison_counterexample_ae_deriv_cantor :
    let e : ℝ → ℝ := TauCeti.cantorFunction; let α : ℝ → ℝ := 0; let β : ℝ → ℝ := 0
    ContinuousOn e (Icc 0 1) ∧
      IntegrableOn e (Icc 0 1) ∧ IntegrableOn α (Icc 0 1) ∧ IntegrableOn β (Icc 0 1) ∧
      ¬ AbsolutelyContinuousOnInterval e 0 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 1),
        DifferentiableAt ℝ e t ∧ deriv e t ≤ β t * e t + α t) ∧
      ¬ (e 1 ≤ (∫ s in (0 : ℝ)..1, α s * Real.exp (∫ τ in s..1, β τ)) +
          Real.exp (∫ τ in (0 : ℝ)..1, β τ) * e 0) := by
  dsimp only
  obtain ⟨hcont, hnac, he0, hae_le, _⟩ := ODE.gronwall_counterexample_cantorFunction
  refine ⟨hcont, hcont.integrableOn_Icc, integrableOn_zero, integrableOn_zero, hnac, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae TauCeti.ae_hasDerivAt_cantorFunction, hae_le] with t hd hle
    exact ⟨hd.differentiableAt, by simpa using hle⟩
  · rw [TauCeti.cantorFunction_one, he0]; simp

/-- Valid classical signed `L^1` comparison bound on `[0, T]` when `e` is differentiable on the
closed interval `[0, T]` (ensuring continuity up to the endpoints `0` and `T`). -/
theorem comparison_of_differentiableOn_Icc {e α β : ℝ → ℝ} {T : ℝ}
    (he : DifferentiableOn ℝ e (Icc 0 T))
    (hα : IntegrableOn α (Icc 0 T)) (hβ : IntegrableOn β (Icc 0 T))
    (hle : ∀ t ∈ Ioo 0 T, deriv e t ≤ β t * e t + α t) :
    ∀ t ∈ Icc 0 T, e t ≤ (∫ s in (0 : ℝ)..t, α s * Real.exp (∫ τ in s..t, β τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, β τ) * e 0 := fun t ht ↦ by
  linarith [ODE.le_add_integral_exp_of_differentiableOn_Icc he hα hβ hle t ht]

/-- Valid Carathéodory signed `L^1` comparison bound on `[0, T]` when `e` is absolutely continuous
on `[0, T]` and satisfies `deriv e t ≤ β t * e t + α t` almost everywhere on `(0, T)`. -/
theorem comparison_of_absolutelyContinuousOnInterval_ae_deriv_le {e α β : ℝ → ℝ} {T : ℝ}
    (he : AbsolutelyContinuousOnInterval e 0 T)
    (hα : IntegrableOn α (Icc 0 T)) (hβ : IntegrableOn β (Icc 0 T))
    (hle : ∀ᵐ t ∂volume.restrict (Ioo 0 T), deriv e t ≤ β t * e t + α t) :
    ∀ t ∈ Icc 0 T, e t ≤ (∫ s in (0 : ℝ)..t, α s * Real.exp (∫ τ in s..t, β τ)) +
      Real.exp (∫ τ in (0 : ℝ)..t, β τ) * e 0 := fun t ht ↦ by
  linarith [ODE.le_add_integral_exp_of_absolutelyContinuousOnInterval_ae_deriv_le
    he hα hβ hle t ht]

end ComparisonSharpness

end Papers.arxiv_2411_09655.Errata
