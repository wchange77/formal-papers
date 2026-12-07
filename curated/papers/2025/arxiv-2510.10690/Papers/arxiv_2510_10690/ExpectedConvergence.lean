module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdurakhmon Sadiev, Peter Richtárik, Ilyas
   Fatkhullin, "Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample
   Complexity Limits", arXiv:2510.10690, https://arxiv.org/abs/2510.10690. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10690.ExpectedConvergenceSetup

import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Probability.Martingale.VectorVonBahr
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Expected Convergence Rates and Sample Complexity of `NSGDHess` (`arXiv:2510.10690`)

In-expectation convergence theorem (`thm:nsgdm_hess_app`), Appendix E initialization corollaries
(exact gradient, zero initialization, and initial minibatch), and the main convergence theorem
(`thm:nsgdm_hess`) for Algorithm 1 (`NSGDHess`), built on `ExpectedConvergenceSetup`.

## Main declarations

- **Parameter schedules & initialization** (`main.tex:529-537, 1326, 1364`):
  `nsgdHessAlphaEff`, `nsgdHessAlpha`, `nsgdHessStepsize`, `nsgdHessInitBatch`.
- **Main convergence theorems & Appendix E Corollary** (`thm:nsgdm_hess`, `thm:nsgdm_hess_app`,
  `main.tex:529-537, 1324-1414`):
  `nsgdHess_convergence_app`, `integral_norm_nsgdHessInitBatch_sub_le`,
  `nsgdHess_init_full_grad`, `nsgdHess_init_zero`, `nsgdHess_init_minibatch`,
  `nsgdHess_convergence_rate`.

## Source correspondence

- Theorem `\label{thm:nsgdm_hess_app}` (`main.tex:1324-1350`): `nsgdHess_convergence_app`.
- Appendix E Corollary (`main.tex:1353-1414`):
  `nsgdHess_init_full_grad`, `nsgdHess_init_zero`, `nsgdHess_init_minibatch`.
- Theorem `\label{thm:nsgdm_hess}` (`main.tex:529-537`): `nsgdHess_convergence_rate`.

## Formalization Notes

- In `main.tex:1398-1399`, the sum index `j = 0..B_{\mathrm{init}}` is a typographical slip for
  `j = 1..B_{\mathrm{init}}` (matching `main.tex:531, 1364, 1395`), yielding `B_{\mathrm{init}}`
  independent samples and the bound `2 \sigma / B_{\mathrm{init}}^{(p-1)/p}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_10690

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### Parameter Schedules and Main Convergence Theorems -/

section MainConvergence

/-- Effective momentum scale `α_eff` (`main.tex:532, 1326`). -/
def nsgdHessAlphaEff (Δ L σ σ_h E₀ p : ℝ) (T : ℕ) : ℝ :=
  max ((E₀ / ((T : ℝ) * σ)) ^ (p / (2 * p - 1)))
    ((Δ * (L + σ_h) / ((T : ℝ) * σ ^ 2)) ^ (p / (2 * p - 1)))

theorem nsgdHessAlphaEff_def (Δ L σ σ_h E₀ p : ℝ) (T : ℕ) :
    nsgdHessAlphaEff Δ L σ σ_h E₀ p T =
      max ((E₀ / ((T : ℝ) * σ)) ^ (p / (2 * p - 1)))
        ((Δ * (L + σ_h) / ((T : ℝ) * σ ^ 2)) ^ (p / (2 * p - 1))) := by rfl

/-- Clipped momentum parameter `α = min 1 α_eff` (`main.tex:532, 1326`). -/
def nsgdHessAlpha (Δ L σ σ_h E₀ p : ℝ) (T : ℕ) : ℝ :=
  min 1 (nsgdHessAlphaEff Δ L σ σ_h E₀ p T)

theorem nsgdHessAlpha_def (Δ L σ σ_h E₀ p : ℝ) (T : ℕ) :
    nsgdHessAlpha Δ L σ σ_h E₀ p T = min 1 (nsgdHessAlphaEff Δ L σ σ_h E₀ p T) := by rfl

/-- Stepsize `γ = √(Δ * α ^ (1 / p) / ((L + σ_h) * T))` (`main.tex:532, 1326`). -/
def nsgdHessStepsize (Δ L σ σ_h E₀ p : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt (Δ * (nsgdHessAlpha Δ L σ σ_h E₀ p T) ^ (1 / p) / ((L + σ_h) * (T : ℝ)))

theorem nsgdHessStepsize_def (Δ L σ σ_h E₀ p : ℝ) (T : ℕ) :
    nsgdHessStepsize Δ L σ σ_h E₀ p T =
      Real.sqrt (Δ * (nsgdHessAlpha Δ L σ σ_h E₀ p T) ^ (1 / p) / ((L + σ_h) * (T : ℝ))) := by
  rfl

/-- Initial minibatch gradient estimator `g₀ = (1 / B_init) ∑_j gradF x₀ ξ_{0,j}`
(`main.tex:531, 1364`). -/
def nsgdHessInitBatch {Ξ E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : E → Ξ → E) (x₀ : E) (B_init : ℕ) (ω₀ : Fin B_init → Ξ) : E :=
  (B_init : ℝ)⁻¹ • ∑ j : Fin B_init, gradF x₀ (ω₀ j)

theorem nsgdHessInitBatch_def {Ξ E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : E → Ξ → E) (x₀ : E) (B_init : ℕ) (ω₀ : Fin B_init → Ξ) :
    nsgdHessInitBatch gradF x₀ B_init ω₀ =
      (B_init : ℝ)⁻¹ • ∑ j : Fin B_init, gradF x₀ (ω₀ j) := by rfl

private lemma nsgdHessIterates_zero_step {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ g₀ : E) (α : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) (t : ℕ) :
    nsgdHessIterates gradF hessF x₀ g₀ 0 α q ξ ξ_hat t = x₀ := by
  induction t with
  | zero => exact nsgdHessIterates_zero _ _ _ _ _ _ _ _ _
  | succ k ih => rw [nsgdHessIterates_succ, zero_smul, sub_zero, ih]

/-- General convergence bound for `NSGDHess` (`\label{thm:nsgdm_hess_app}`, `main.tex:1324-1350`)
with explicit numerical constant `30` over `Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)`. -/
theorem nsgdHess_convergence_app {Ω₀ E Ξ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {F : E → ℝ} {L F_star p σ σ_h Δ E₀ : ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ₀ : Measure Ω₀} {μ_ξ : Measure Ξ}
    (hlow : IsLowerBoundedBy F F_star) (hL : HasLipschitzGradObj L F)
    (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (hμ₀ : IsProbabilityMeasure μ₀) (x₀ : E) {g₀ : Ω₀ → E}
    (hg₀_sm : StronglyMeasurable g₀) (hg₀_int : Integrable (fun ω₀ ↦ g₀ ω₀ - gradient F x₀) μ₀)
    (hΔ : F x₀ - F_star ≤ Δ) (hE₀ : ∫ ω₀, ‖g₀ ω₀ - gradient F x₀‖ ∂μ₀ ≤ E₀)
    {T : ℕ} (hT : 0 < T) :
    let γ := nsgdHessStepsize Δ L σ σ_h E₀ p T
    let α := nsgdHessAlpha Δ L σ σ_h E₀ p T
    let μ := nsgdHorizonMeasure μ₀ μ_ξ T
    let x := fun m (ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) ↦
      nsgdHessIterates gradF hessF x₀ (g₀ ω.1) γ α
        (fun k ↦ nsgdQ T k ω) (fun k ↦ nsgdXi T k ω) (fun k ↦ nsgdXiHat T k ω) m
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂μ ≤
      30 * (Real.sqrt (Δ * (L + σ_h) / (T : ℝ)) +
        σ * (Δ * (L + σ_h) / ((T : ℝ) * σ ^ 2)) ^ ((p - 1) / (2 * p - 1)) +
        E₀ / (T : ℝ) +
        σ * (E₀ / ((T : ℝ) * σ)) ^ ((p - 1) / (2 * p - 1))) := by
  intro γ α μ x
  have ⟨hp₁, hp₂, hσ_pos, hprob_ξ, _⟩ := hG
  have ⟨_, _, hσh_pos, _, _, _, _⟩ := hH
  have := hμ₀
  have := hprob_ξ
  have := isProbabilityMeasure_nsgdHorizonMeasure μ₀ μ_ξ T
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hlow x₀)).trans hΔ
  have hE₀_nn : 0 ≤ E₀ :=
    (integral_nonneg fun ω₀ ↦ norm_nonneg (g₀ ω₀ - gradient F x₀)).trans hE₀
  have hLσ_pos : 0 < L + σ_h := add_pos_of_nonneg_of_pos hL.nonneg hσh_pos
  rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
  · have hγ0 : γ = 0 := by simp [γ, nsgdHessStepsize_def, ← hΔ0]
    have hgrad0 : ‖gradient F x₀‖ = 0 := by
      have hsq := hL.norm_grad_sq_le hlow x₀
      have : ‖gradient F x₀‖ ^ 2 ≤ 0 := hsq.trans (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg two_pos.le hL.nonneg) (by linarith))
      nlinarith [norm_nonneg (gradient F x₀)]
    have hx_const : ∀ t ω, ‖gradient F (x t ω)‖ = 0 := fun t ω ↦ by
      simp only [x, hγ0, nsgdHessIterates_zero_step, hgrad0]
    simp_rw [hx_const, integral_zero, Finset.sum_const_zero, mul_zero]
    positivity
  · let X := Δ * (L + σ_h) / ((T : ℝ) * σ ^ 2)
    let Y := E₀ / ((T : ℝ) * σ)
    have hX_pos : 0 < X := by positivity
    have hY_nn : 0 ≤ Y := by positivity
    have hα_eff_pos : 0 < nsgdHessAlphaEff Δ L σ σ_h E₀ p T := by
      rw [nsgdHessAlphaEff_def]
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) (le_max_right _ _)
    have hα_pos : 0 < α := lt_min one_pos hα_eff_pos
    have hα_le : α ≤ 1 := min_le_left _ _
    have hγ_nn : 0 ≤ γ := Real.sqrt_nonneg _
    have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (by positivity)
    let err : ℕ → Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ) → ℝ := fun t ω ↦
      ‖nsgdHessMomentum gradF hessF x₀ (g₀ ω.1) γ α (fun k ↦ nsgdQ T k ω)
          (fun k ↦ nsgdXi T k ω) (fun k ↦ nsgdXiHat T k ω) t - gradient F (x t ω)‖
    have hx_sm : ∀ t < T, StronglyMeasurable (x t) := fun t ht ↦
      ((stronglyMeasurable_nsgdHessTrajectory_step gradF hessF hgrad_sm hhess_sm x₀ hg₀_sm γ α T
        t ht.le).1).mono ((nsgdFiltration Ω₀ Ξ T).le (t - 1))
    have hgrad_int : ∀ t ∈ Finset.range T, Integrable (fun ω ↦ ‖gradient F (x t ω)‖) μ :=
      fun t ht ↦ by
        rw [Finset.mem_range] at ht
        have hsm := ((continuous_gradient_of_lipschitz hL).comp_stronglyMeasurable
          (hx_sm t ht)).norm
        have hdist : ∀ ω, ‖x t ω - x₀‖ ≤ (t : ℝ) * γ := fun ω ↦ by
          clear ht hsm hx_sm
          induction t with
          | zero => simp [x, nsgdHessIterates_zero]
          | succ k ih =>
            calc ‖x (k + 1) ω - x₀‖ = ‖(x (k + 1) ω - x k ω) + (x k ω - x₀)‖ := by congr 1; abel
              _ ≤ ‖x (k + 1) ω - x k ω‖ + ‖x k ω - x₀‖ := norm_add_le _ _
              _ ≤ γ + (k : ℝ) * γ := add_le_add
                  (norm_nsgdHessIterates_sub_le gradF hessF x₀ (g₀ ω.1) hγ_nn α _ _ _ k) ih
              _ = ((k + 1 : ℕ) : ℝ) * γ := by push_cast; ring
        refine (integrable_const (‖gradient F x₀‖ + L * ((t : ℝ) * γ))).mono'
          hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖gradient F (x t ω)‖
            ≤ ‖gradient F x₀‖ + ‖gradient F (x t ω) - gradient F x₀‖ := by
              calc ‖gradient F (x t ω)‖ =
                  ‖gradient F x₀ + (gradient F (x t ω) - gradient F x₀)‖ := by congr 1; abel
                _ ≤ _ := norm_add_le _ _
          _ ≤ ‖gradient F x₀‖ + L * ‖x t ω - x₀‖ := by gcongr; exact hL.lipschitz _ _
          _ ≤ ‖gradient F x₀‖ + L * ((t : ℝ) * γ) := by
            gcongr
            · exact hL.nonneg
            · exact hdist ω
    have herr_pair : ∀ t ∈ Finset.range T, Integrable (err t) μ ∧
        ∫ ω, err t ω ∂μ ≤
          (1 - α) ^ t * E₀ + 2 * α ^ ((p - 1) / p) * σ + 12 * γ * (L + σ_h) * α ^ (-1 / p) :=
      fun t ht ↦ by
        have hpair := nsgdHess_error_bound_and_integrable hL hG hH hgrad_sm hhess_sm hμ₀ x₀ hg₀_sm
          hg₀_int hγ_nn hα_pos hα_le (Finset.mem_range.mp ht).le
        exact ⟨hpair.1, hpair.2.trans (by gcongr)⟩
    have hsum_grad_int :
        Integrable (fun ω ↦ γ * ∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖) μ :=
      (integrable_finsetSum (Finset.range T) hgrad_int).const_mul γ
    have hsum_err_int :
        Integrable (fun ω ↦ 2 * γ * ∑ t ∈ Finset.range T, err t ω) μ :=
      (integrable_finsetSum (Finset.range T) fun t ht ↦ (herr_pair t ht).1).const_mul (2 * γ)
    have hconst_add_err :
        Integrable (fun ω ↦ (F x₀ - F_star) + 2 * γ * ∑ t ∈ Finset.range T, err t ω) μ :=
      (integrable_const (F x₀ - F_star)).add hsum_err_int
    have hrhs_int : Integrable (fun ω ↦
        (F x₀ - F_star) + 2 * γ * ∑ t ∈ Finset.range T, err t ω +
          γ ^ 2 * L * (T : ℝ) / 2) μ :=
      hconst_add_err.add (integrable_const _)
    have hint_dec := integral_mono hsum_grad_int hrhs_int fun ω ↦
      nsgdHess_sum_norm_grad_le hlow hL hγ_nn gradF hessF x₀ (g₀ ω.1) α
        (fun k ↦ nsgdQ T k ω) (fun k ↦ nsgdXi T k ω) (fun k ↦ nsgdXiHat T k ω) T
    rw [integral_const_mul, integral_finsetSum _ hgrad_int,
      integral_add hconst_add_err (integrable_const _),
      integral_add (integrable_const _) hsum_err_int,
      integral_const_mul, integral_finsetSum _ fun t ht ↦ (herr_pair t ht).1,
      integral_const, integral_const, probReal_univ, one_smul, one_smul] at hint_dec
    have hsum_err : ∑ t ∈ Finset.range T, ∫ ω, err t ω ∂μ ≤
        E₀ / α + (2 * α ^ ((p - 1) / p) * σ + 12 * γ * (L + σ_h) * α ^ (-1 / p)) * (T : ℝ) := by
      have h1 := Finset.sum_le_sum fun t ht ↦ (herr_pair t ht).2
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_mul] at h1
      have hgeom : (∑ t ∈ Finset.range T, (1 - α) ^ t) * E₀ ≤ E₀ / α := by
        have hle := mul_le_mul_of_nonneg_right
          ((le_div_iff₀ hα_pos).mpr (finset_sum_one_sub_mul_le hα_le T)) hE₀_nn
        simpa [one_div, div_eq_mul_inv, mul_comm] using hle
      linarith
    have havg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂μ ≤
        Δ / (γ * (T : ℝ)) + 2 * E₀ / (α * (T : ℝ)) + 4 * α ^ ((p - 1) / p) * σ +
          25 * γ * (L + σ_h) * α ^ (-1 / p) := by
      have hdiv := div_le_div_of_nonneg_right hint_dec (mul_pos hγ_pos hT_pos).le
      rw [mul_div_mul_comm, div_self hγ_pos.ne', one_mul,
        div_eq_inv_mul (∑ t ∈ Finset.range T, _)] at hdiv
      have hterm1 : (F x₀ - F_star) / (γ * (T : ℝ)) ≤ Δ / (γ * (T : ℝ)) :=
        div_le_div_of_nonneg_right hΔ (by positivity)
      have hterm2 : 2 * γ * (∑ t ∈ Finset.range T, ∫ ω, err t ω ∂μ) / (γ * (T : ℝ)) ≤
          2 * E₀ / (α * (T : ℝ)) + 4 * α ^ ((p - 1) / p) * σ +
            24 * γ * (L + σ_h) * α ^ (-1 / p) := by
        have hmul := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_err (by positivity : 0 ≤ 2 * γ))
          (mul_pos hγ_pos hT_pos).le
        refine hmul.trans_eq ?_
        field_simp [hγ_pos.ne', hT_pos.ne', hα_pos.ne']; ring
      have hterm3 : γ ^ 2 * L * (T : ℝ) / 2 / (γ * (T : ℝ)) ≤ γ * (L + σ_h) * α ^ (-1 / p) := by
        have hα_inv_ge : 1 ≤ α ^ (-1 / p) := by
          have : (1 : ℝ) ^ (-1 / p) ≤ α ^ (-1 / p) := Real.rpow_le_rpow_of_nonpos hα_pos hα_le
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
          simpa using this
        have hL_le : L / 2 ≤ (L + σ_h) * α ^ (-1 / p) :=
          (by linarith [hL.nonneg] : L / 2 ≤ L + σ_h).trans
            (le_mul_of_one_le_right hLσ_pos.le hα_inv_ge)
        calc γ ^ 2 * L * (T : ℝ) / 2 / (γ * (T : ℝ)) = γ * (L / 2) := by
              field_simp [hγ_pos.ne', hT_pos.ne']
          _ ≤ γ * ((L + σ_h) * α ^ (-1 / p)) := mul_le_mul_of_nonneg_left hL_le hγ_nn
          _ = γ * (L + σ_h) * α ^ (-1 / p) := by ring
      calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂μ
          ≤ ((F x₀ - F_star) + 2 * γ * ∑ t ∈ Finset.range T, ∫ ω, err t ω ∂μ +
              γ ^ 2 * L * (T : ℝ) / 2) / (γ * (T : ℝ)) := hdiv
        _ = (F x₀ - F_star) / (γ * (T : ℝ)) +
              2 * γ * (∑ t ∈ Finset.range T, ∫ ω, err t ω ∂μ) / (γ * (T : ℝ)) +
              γ ^ 2 * L * (T : ℝ) / 2 / (γ * (T : ℝ)) := by ring
        _ ≤ _ := by linarith
    let u := Δ * (L + σ_h) / (α ^ (1 / p) * (T : ℝ))
    have hγsq : γ ^ 2 = Δ * α ^ (1 / p) / ((L + σ_h) * (T : ℝ)) := Real.sq_sqrt (by positivity)
    have hsqrt1 : Δ / (γ * (T : ℝ)) = Real.sqrt u := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Δ / (γ * (T : ℝ)))]
      congr 1; rw [sq]
      calc (Δ / (γ * (T : ℝ))) * (Δ / (γ * (T : ℝ))) = Δ ^ 2 / (γ ^ 2 * (T : ℝ) ^ 2) := by ring
        _ = u := by rw [hγsq]; dsimp only [u]; field_simp [hT_pos.ne', hLσ_pos.ne']
    have hsqrt2 : γ * (L + σ_h) * α ^ (-1 / p) = Real.sqrt u := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ γ * (L + σ_h) * α ^ (-1 / p))]
      congr 1; rw [sq]
      have hαp : α ^ (1 / p) * (α ^ (-1 / p)) ^ 2 = (α ^ (1 / p))⁻¹ := by
        rw [← Real.rpow_two, ← Real.rpow_mul hα_pos.le, ← Real.rpow_add hα_pos,
          show 1 / p + -1 / p * 2 = -(1 / p) by ring, Real.rpow_neg hα_pos.le]
      calc (γ * (L + σ_h) * α ^ (-1 / p)) * (γ * (L + σ_h) * α ^ (-1 / p))
          = (Δ * (L + σ_h) ^ 2 / ((L + σ_h) * (T : ℝ))) * (α ^ (1 / p) * (α ^ (-1 / p)) ^ 2) := by
            rw [show (γ * (L + σ_h) * α ^ (-1 / p)) * (γ * (L + σ_h) * α ^ (-1 / p)) =
              γ ^ 2 * (L + σ_h) ^ 2 * (α ^ (-1 / p)) ^ 2 by ring, hγsq]; ring
        _ = u := by rw [hαp]; dsimp only [u]; field_simp [hT_pos.ne', hLσ_pos.ne']
    have hb_alpha : α ^ ((p - 1) / p) ≤
        Y ^ ((p - 1) / (2 * p - 1)) + X ^ ((p - 1) / (2 * p - 1)) := by
      have h1 : α ^ ((p - 1) / p) ≤ (nsgdHessAlphaEff Δ L σ σ_h E₀ p T) ^ ((p - 1) / p) :=
        Real.rpow_le_rpow hα_pos.le (min_le_right _ _) (by positivity)
      refine h1.trans ?_
      have hexp : p / (2 * p - 1) * ((p - 1) / p) = (p - 1) / (2 * p - 1) := by
        field_simp [show p ≠ 0 by linarith, show 2 * p - 1 ≠ 0 by linarith]
      rcases le_total (Y ^ (p / (2 * p - 1))) (X ^ (p / (2 * p - 1))) with hle | hle
      · rw [nsgdHessAlphaEff_def, max_eq_right hle, ← Real.rpow_mul hX_pos.le, hexp]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hY_nn _)
      · rw [nsgdHessAlphaEff_def, max_eq_left hle, ← Real.rpow_mul hY_nn, hexp]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hX_pos.le _)
    have hb_sqrt : Real.sqrt u ≤
        Real.sqrt (Δ * (L + σ_h) / (T : ℝ)) + σ * X ^ ((p - 1) / (2 * p - 1)) := by
      rcases le_or_gt 1 (nsgdHessAlphaEff Δ L σ σ_h E₀ p T) with hge1 | hlt1
      · simp only [u, α, nsgdHessAlpha_def, min_eq_left hge1, Real.one_rpow, one_mul]
        exact le_add_of_nonneg_right (mul_nonneg hσ_pos.le (Real.rpow_nonneg hX_pos.le _))
      · have hα_ge : X ^ (p / (2 * p - 1)) ≤ α := by
          rw [show α = nsgdHessAlphaEff Δ L σ σ_h E₀ p T from min_eq_right hlt1.le,
            nsgdHessAlphaEff_def]
          exact le_max_right _ _
        have hαp_ge : X ^ (1 / (2 * p - 1)) ≤ α ^ (1 / p) := by
          have := Real.rpow_le_rpow (Real.rpow_nonneg hX_pos.le _) hα_ge
            (by positivity : 0 ≤ 1 / p)
          rwa [← Real.rpow_mul hX_pos.le, show p / (2 * p - 1) * (1 / p) = 1 / (2 * p - 1) by
            field_simp [show p ≠ 0 by linarith, show 2 * p - 1 ≠ 0 by linarith]] at this
        have hu_le : u ≤ σ ^ 2 * X ^ ((2 * p - 2) / (2 * p - 1)) := by
          have h1 : Δ * (L + σ_h) / (α ^ (1 / p) * (T : ℝ)) ≤
              Δ * (L + σ_h) / (X ^ (1 / (2 * p - 1)) * (T : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right hαp_ge hT_pos.le)
          refine h1.trans_eq ?_
          rw [show Δ * (L + σ_h) / (X ^ (1 / (2 * p - 1)) * (T : ℝ)) =
              σ ^ 2 * (X / X ^ (1 / (2 * p - 1))) by
            dsimp only [X]; field_simp [hσ_pos.ne']]
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one X]
          rw [← Real.rpow_sub hX_pos]
          congr 1; field_simp [show 2 * p - 1 ≠ 0 by linarith]; ring
        calc Real.sqrt u ≤ Real.sqrt (σ ^ 2 * X ^ ((2 * p - 2) / (2 * p - 1))) :=
              Real.sqrt_le_sqrt hu_le
          _ = σ * X ^ ((p - 1) / (2 * p - 1)) := by
              rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ_pos.le, Real.sqrt_eq_rpow,
                ← Real.rpow_mul hX_pos.le]
              congr 2; field_simp [show 2 * p - 1 ≠ 0 by linarith]
          _ ≤ _ := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have hb_E0 : E₀ / (α * (T : ℝ)) ≤ E₀ / (T : ℝ) + σ * Y ^ ((p - 1) / (2 * p - 1)) := by
      rcases le_or_gt 1 (nsgdHessAlphaEff Δ L σ σ_h E₀ p T) with hge1 | hlt1
      · simp only [α, nsgdHessAlpha_def, min_eq_left hge1, one_mul]
        exact le_add_of_nonneg_right (mul_nonneg hσ_pos.le (Real.rpow_nonneg hY_nn _))
      · rcases eq_or_lt_of_le hE₀_nn with rfl | hE₀_pos
        · simp only [zero_div]; positivity
        · have hY_pos : 0 < Y := by positivity
          have hα_ge : Y ^ (p / (2 * p - 1)) ≤ α := by
            rw [show α = nsgdHessAlphaEff Δ L σ σ_h E₀ p T from min_eq_right hlt1.le,
              nsgdHessAlphaEff_def]
            exact le_max_left _ _
          have h1 : E₀ / (α * (T : ℝ)) ≤ E₀ / (Y ^ (p / (2 * p - 1)) * (T : ℝ)) :=
            div_le_div_of_nonneg_left hE₀_nn (by positivity)
              (mul_le_mul_of_nonneg_right hα_ge hT_pos.le)
          refine (h1.trans_eq ?_).trans (le_add_of_nonneg_left (by positivity))
          rw [show E₀ / (Y ^ (p / (2 * p - 1)) * (T : ℝ)) =
              σ * (Y / Y ^ (p / (2 * p - 1))) by
            dsimp only [Y]; field_simp [hσ_pos.ne']]
          congr 1
          conv_lhs => lhs; rw [← Real.rpow_one Y]
          rw [← Real.rpow_sub hY_pos]
          congr 1
          have h2p_ne : 2 * p - 1 ≠ 0 := by linarith
          rw [eq_div_iff h2p_ne, sub_mul, one_mul, div_mul_cancel₀ _ h2p_ne]
          ring
    rw [hsqrt1, show 25 * γ * (L + σ_h) * α ^ (-1 / p) =
        25 * (γ * (L + σ_h) * α ^ (-1 / p)) by ring, hsqrt2] at havg
    have hσ_mul : 4 * α ^ ((p - 1) / p) * σ ≤
        4 * (σ * Y ^ ((p - 1) / (2 * p - 1))) + 4 * (σ * X ^ ((p - 1) / (2 * p - 1))) := by
      have h := mul_le_mul_of_nonneg_left hb_alpha
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hσ_pos.le)
      linarith [show 4 * α ^ ((p - 1) / p) * σ = 4 * σ * α ^ ((p - 1) / p) by ring,
        show 4 * σ * (Y ^ ((p - 1) / (2 * p - 1)) + X ^ ((p - 1) / (2 * p - 1))) =
          4 * (σ * Y ^ ((p - 1) / (2 * p - 1))) +
            4 * (σ * X ^ ((p - 1) / (2 * p - 1))) by ring]
    have h2E0 : 2 * E₀ / (α * (T : ℝ)) ≤
        2 * (E₀ / (T : ℝ)) + 2 * (σ * Y ^ ((p - 1) / (2 * p - 1))) := by
      rw [mul_div_assoc 2 E₀ (α * (T : ℝ))]; linarith [hb_E0]
    linarith [hb_sqrt, h2E0, Real.sqrt_nonneg (Δ * (L + σ_h) / (T : ℝ)),
      mul_nonneg hσ_pos.le (Real.rpow_nonneg hX_pos.le ((p - 1) / (2 * p - 1))),
      mul_nonneg hσ_pos.le (Real.rpow_nonneg hY_nn ((p - 1) / (2 * p - 1))),
      div_nonneg hE₀_nn hT_pos.le]

/-- Minibatch initialization error bound (`main.tex:1395-1400`):
`𝔼[‖(1/B_init) ∑_j gradF x₀ ξ_{0,j} - ∇ F x₀‖] ≤ 2 * σ / B_init ^ ((p - 1) / p)`. -/
theorem integral_norm_nsgdHessInitBatch_sub_le {E Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {F : E → ℝ} {p σ : ℝ} {gradF : E → Ξ → E} {μ_ξ : Measure Ξ}
    (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF)) (x₀ : E)
    {B_init : ℕ} (hB : 1 ≤ B_init) :
    let μ₀ : Measure (Fin B_init → Ξ) := Measure.pi fun _ ↦ μ_ξ
    Integrable (fun ω₀ ↦ nsgdHessInitBatch gradF x₀ B_init ω₀ - gradient F x₀) μ₀ ∧
      ∫ ω₀, ‖nsgdHessInitBatch gradF x₀ B_init ω₀ - gradient F x₀‖ ∂μ₀ ≤
        2 * σ / (B_init : ℝ) ^ ((p - 1) / p) := by
  obtain ⟨B', hB_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B_init ≠ 0)
  subst hB_eq
  have ⟨hp₁, hp₂, hσ_pos, hprob_ξ, hG_mom⟩ := hG
  have := hprob_ξ
  intro μ₀
  let ℱ_init : Filtration ℕ (inferInstance : MeasurableSpace (Fin (B' + 1) → Ξ)) :=
    { seq := fun n ↦ MeasurableSpace.comap
        (fun ω₀ (k : {k : Fin (B' + 1) // k.val < n}) ↦ ω₀ k.1) inferInstance
      mono' := fun m n hmn ↦ by
        let r : ({k : Fin (B' + 1) // k.val < n} → Ξ) →
            ({k : Fin (B' + 1) // k.val < m} → Ξ) :=
          fun p k ↦ p ⟨k.1, k.2.trans_le hmn⟩
        have hm : Measurable r := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _
        have hle := MeasurableSpace.comap_mono
          (g := fun (ω₀ : Fin (B' + 1) → Ξ) (k : {k : Fin (B' + 1) // k.val < n}) ↦
            ω₀ k.1) hm.comap_le
        rw [MeasurableSpace.comap_comp] at hle
        exact hle
      le' := fun n ↦ (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1).comap_le }
  let d : ℕ → (Fin (B' + 1) → Ξ) → E := fun j ω₀ ↦
    if hj : j < B' + 1 then gradF x₀ (ω₀ ⟨j, hj⟩) - gradient F x₀ else 0
  have hsm_gx : StronglyMeasurable (fun ξ ↦ gradF x₀ ξ - gradient F x₀) :=
    (hgrad_sm.of_uncurry_left).sub stronglyMeasurable_const
  have hd_sm : ∀ j, StronglyMeasurable[ℱ_init (j + 1)] (d j) := fun j ↦ by
    by_cases hj : j < B' + 1
    · have hcoord : Measurable[ℱ_init (j + 1)] (fun ω₀ : Fin (B' + 1) → Ξ ↦ ω₀ ⟨j, hj⟩) :=
        (measurable_pi_apply (⟨⟨j, hj⟩, Nat.lt_succ_self j⟩ :
          {k : Fin (B' + 1) // k.val < j + 1})).comp
          (comap_measurable
            (fun (ω₀ : Fin (B' + 1) → Ξ) (k : {k : Fin (B' + 1) // k.val < j + 1}) ↦
              ω₀ k.1))
      rw [show d j = fun ω₀ ↦ gradF x₀ (ω₀ ⟨j, hj⟩) - gradient F x₀ from
        funext fun ω₀ ↦ dite_eq_left hj]
      exact hsm_gx.comp_measurable hcoord
    · rw [show d j = 0 from funext fun ω₀ ↦ dite_eq_right hj]
      exact stronglyMeasurable_zero
  have hd_p : ∀ j, Integrable (fun ω₀ ↦ ‖d j ω₀‖ ^ p) μ₀ := fun j ↦ by
    by_cases hj : j < B' + 1
    · rw [show (fun ω₀ ↦ ‖d j ω₀‖ ^ p) =
          (fun ξ ↦ ‖gradF x₀ ξ - gradient F x₀‖ ^ p) ∘ Function.eval ⟨j, hj⟩ from
        funext fun ω₀ ↦ by simp only [Function.comp_apply, d, dite_eq_left hj]]
      exact (measurePreserving_eval (fun _ : Fin (B' + 1) ↦ μ_ξ) ⟨j, hj⟩
        ).integrable_comp_of_integrable (hG_mom x₀).2.2.1
    · rw [show (fun ω₀ ↦ ‖d j ω₀‖ ^ p) = 0 from funext fun ω₀ ↦ by
        simp only [Pi.zero_apply, d, dite_eq_right hj, norm_zero,
          Real.zero_rpow (by linarith : p ≠ 0)]]
      exact integrable_zero _ ℝ μ₀
  have hd_int : ∀ j, Integrable (d j) μ₀ := fun j ↦
    (integral_norm_le_integral_norm_rpow hp₁.le
      ((hd_sm j).mono (ℱ_init.le (j + 1))).aestronglyMeasurable (hd_p j)).1
  have hnonempty_ξ : Nonempty Ξ := nonempty_of_isProbabilityMeasure μ_ξ
  let ξ₀ : Ξ := Classical.arbitrary Ξ
  have hd_ce : ∀ j, μ₀[d j | ℱ_init j] =ᵐ[μ₀] 0 := fun j ↦ by
    by_cases hj : j < B' + 1
    · refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ_init.le j) (hd_int j)
        (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_)
        stronglyMeasurable_zero.aestronglyMeasurable).symm
      simp only [integral_zero]
      obtain ⟨B, _, rfl⟩ := hA
      let i : Fin (B' + 1) := ⟨j, hj⟩
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (B' + 1) ↦ Ξ) i
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (B' + 1) ↦ μ_ξ) i
      let pre : (Fin (B' + 1) → Ξ) → ({k : Fin (B' + 1) // k.val < j} → Ξ) :=
        fun ω₀ k ↦ ω₀ k.1
      have hpre_const : ∀ y s, pre (e.symm (s, y)) = pre (e.symm (ξ₀, y)) := fun y s ↦ by
        funext k
        have hne : k.1 ≠ i := fun heq ↦ by
          have hk := k.2; have hv := congrArg Fin.val heq; dsimp [i] at hv; omega
        obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
        simp only [pre, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
        simp_rw [← hm, Fin.insertNth_apply_succAbove]
      let A_rest : Set (Fin B' → Ξ) := {y | pre (e.symm (ξ₀, y)) ∈ B}
      have hpre_eq : e.symm ⁻¹' (pre ⁻¹' B) = Set.univ ×ˢ A_rest := by
        ext ⟨s, y⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
          A_rest, Set.mem_ofPred]
        rw [hpre_const y s]
      rw [← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding (d j) (pre ⁻¹' B),
        hpre_eq]
      have hprod_int : IntegrableOn (fun z ↦ d j (e.symm z)) (Set.univ ×ˢ A_rest)
          (μ_ξ.prod (Measure.pi fun _ : Fin B' ↦ μ_ξ)) :=
        ((hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (hd_int j)).integrableOn
      rw [setIntegral_prod _ hprod_int, setIntegral_univ]
      have hd_eq : ∀ s y, d j (e.symm (s, y)) = gradF x₀ s - gradient F x₀ := fun s y ↦ by
        simp only [d, dite_eq_left hj, e, MeasurableEquiv.piFinSuccAbove_symm_apply, i,
          Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
      simp_rw [hd_eq, setIntegral_const, integral_smul]
      rw [integral_sub (hG_mom x₀).1 (integrable_const _), integral_const, probReal_univ,
        one_smul, (hG_mom x₀).2.1, sub_self, smul_zero]
    · rw [show d j = 0 from funext fun ω₀ ↦ dite_eq_right hj, condExp_zero]
  have hmd : IsMartingaleDifference d ℱ_init μ₀ :=
    isMartingaleDifference_iff.mpr ⟨hd_sm, hd_int, hd_ce⟩
  have hsum_eq : ∀ ω₀, nsgdHessInitBatch gradF x₀ (B' + 1) ω₀ - gradient F x₀ =
      ((B' + 1 : ℕ) : ℝ)⁻¹ • martingaleSum d (B' + 1) ω₀ := fun ω₀ ↦ by
    have hB_pos : ((B' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero B')
    rw [nsgdHessInitBatch_def, martingaleSum_def, ← Fin.sum_univ_eq_sum_range]
    have hsub : ∑ j : Fin (B' + 1), d j.1 ω₀ =
        (∑ j : Fin (B' + 1), gradF x₀ (ω₀ j)) - ((B' + 1 : ℕ) : ℝ) • gradient F x₀ := by
      calc ∑ j : Fin (B' + 1), d j.1 ω₀
          = ∑ j : Fin (B' + 1), (gradF x₀ (ω₀ j) - gradient F x₀) :=
            Finset.sum_congr rfl fun j _ ↦ by
              simp only [d, dite_eq_left j.isLt, Fin.eta]
        _ = (∑ j : Fin (B' + 1), gradF x₀ (ω₀ j)) - ((B' + 1 : ℕ) : ℝ) • gradient F x₀ := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, Nat.cast_smul_eq_nsmul]
    rw [hsub, smul_sub, smul_smul, inv_mul_cancel₀ hB_pos, one_smul]
  have hint_batch : Integrable (fun ω₀ ↦ nsgdHessInitBatch gradF x₀ (B' + 1) ω₀ - gradient F x₀)
      μ₀ := by
    simp_rw [hsum_eq]
    have hms_int : Integrable (martingaleSum d (B' + 1)) μ₀ := by
      rw [show martingaleSum d (B' + 1) = fun ω₀ ↦ ∑ j ∈ Finset.range (B' + 1), d j ω₀ from
        funext fun ω₀ ↦ martingaleSum_def d (B' + 1) ω₀]
      exact integrable_finsetSum (Finset.range (B' + 1)) fun j _ ↦ hd_int j
    exact hms_int.smul _
  refine ⟨hint_batch, ?_⟩
  have hvbe := hmd.integral_norm_martingaleSum_rpow_le_of_one_le hp₁.le hp₂ (T := B' + 1)
    (fun k _ ↦ hd_p k)
  have hB_pos : (0 : ℝ) < ((B' + 1 : ℕ) : ℝ) := by positivity
  have hrhs : 2 * ∑ k ∈ Finset.range (B' + 1), ∫ ω₀, ‖d k ω₀‖ ^ p ∂μ₀ ≤
      2 * ((B' + 1 : ℕ) : ℝ) * σ ^ p := by
    have hk_le : ∀ k ∈ Finset.range (B' + 1), ∫ ω₀, ‖d k ω₀‖ ^ p ∂μ₀ ≤ σ ^ p := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hmp_eq : Measure.map (Function.eval ⟨k, hk⟩) μ₀ = μ_ξ :=
        (measurePreserving_eval (fun _ : Fin (B' + 1) ↦ μ_ξ) ⟨k, hk⟩).map_eq
      have haesm : AEStronglyMeasurable (fun ξ ↦ ‖gradF x₀ ξ - gradient F x₀‖ ^ p)
          (Measure.map (Function.eval ⟨k, hk⟩) μ₀) := by
        rw [hmp_eq]; exact (hG_mom x₀).2.2.1.aestronglyMeasurable
      have hmeas :
          Measurable (Function.eval (⟨k, hk⟩ : Fin B'.succ) : (Fin B'.succ → Ξ) → Ξ) :=
        measurable_pi_apply _
      calc ∫ ω₀, ‖d k ω₀‖ ^ p ∂μ₀
          = ∫ ω₀, ‖gradF x₀ (Function.eval ⟨k, hk⟩ ω₀) - gradient F x₀‖ ^ p ∂μ₀ := by
            congr 1; funext ω₀; simp only [d, dite_eq_left hk, Function.eval]
        _ = ∫ ξ, ‖gradF x₀ ξ - gradient F x₀‖ ^ p
              ∂(Measure.map (Function.eval ⟨k, hk⟩) μ₀) :=
            (MeasureTheory.integral_map hmeas.aemeasurable haesm).symm
        _ = ∫ ξ, ‖gradF x₀ ξ - gradient F x₀‖ ^ p ∂μ_ξ := by rw [hmp_eq]
        _ ≤ σ ^ p := (hG_mom x₀).2.2.2
    have hsum := Finset.sum_le_sum hk_le
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    linarith [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)]
  have hbatch_p : Integrable
      (fun ω₀ ↦ ‖nsgdHessInitBatch gradF x₀ (B' + 1) ω₀ - gradient F x₀‖ ^ p) μ₀ := by
    simp_rw [hsum_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le),
      Real.mul_rpow (inv_nonneg.mpr hB_pos.le) (norm_nonneg _)]
    have hms_p : Integrable (fun ω₀ ↦ ‖martingaleSum d (B' + 1) ω₀‖ ^ p) μ₀ := by
      have h_eq : martingaleSum d (B' + 1) =
          weightedNoiseSum (fun _ _ ↦ (1 : ℝ)) d (B' + 1) := by
        ext; simp
      rw [h_eq]
      exact (integrable_norm_weightedNoiseSum_rpow (μ := μ₀) hp₁.le hp₂
        (fun j ↦ (hd_sm j).mono (ℱ_init.le (j + 1))) hd_p (fun _ ↦ 1) (B' + 1)).1
    exact hms_p.const_mul _
  have hjens := (integral_norm_le_integral_norm_rpow hp₁.le
    hint_batch.aestronglyMeasurable hbatch_p).2
  have hpow_le : ∫ ω₀, ‖nsgdHessInitBatch gradF x₀ (B' + 1) ω₀ - gradient F x₀‖ ^ p ∂μ₀ ≤
      2 * ((B' + 1 : ℕ) : ℝ) ^ (1 - p) * σ ^ p := by
    simp_rw [hsum_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le),
      Real.mul_rpow (inv_nonneg.mpr hB_pos.le) (norm_nonneg _), integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left (hvbe.trans hrhs)
      (Real.rpow_nonneg (inv_nonneg.mpr hB_pos.le) p)
    have h2_eq : ((B' + 1 : ℕ) : ℝ)⁻¹ ^ p * (2 * ((B' + 1 : ℕ) : ℝ) * σ ^ p) =
        2 * ((B' + 1 : ℕ) : ℝ) ^ (1 - p) * σ ^ p := by
      calc ((B' + 1 : ℕ) : ℝ)⁻¹ ^ p * (2 * ((B' + 1 : ℕ) : ℝ) * σ ^ p)
          = 2 * (((B' + 1 : ℕ) : ℝ) ^ (-p) * ((B' + 1 : ℕ) : ℝ) ^ (1 : ℝ)) * σ ^ p := by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul hB_pos.le, neg_one_mul, Real.rpow_one]
            ring
        _ = 2 * ((B' + 1 : ℕ) : ℝ) ^ (1 - p) * σ ^ p := by
            rw [← Real.rpow_add hB_pos, show -p + 1 = 1 - p by ring]
    exact h1.trans_eq h2_eq
  have hroot := Real.rpow_le_rpow
    (integral_nonneg fun ω₀ ↦ Real.rpow_nonneg (norm_nonneg _) p) hpow_le
    (by positivity : 0 ≤ 1 / p)
  have h2 : (2 : ℝ) ^ (1 / p) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_one_of_le₀ hp₁.le (by linarith))).trans_eq (Real.rpow_one 2)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hσ_pos.le p),
    Real.mul_rpow (by norm_num) (Real.rpow_nonneg hB_pos.le _),
    ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hσ_pos.le,
    mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one,
    show (1 - p) * (1 / p) = -((p - 1) / p) by ring, Real.rpow_neg hB_pos.le] at hroot
  have hinv : 0 ≤ (((B' + 1 : ℕ) : ℝ) ^ ((p - 1) / p))⁻¹ :=
    inv_nonneg.mpr (Real.rpow_nonneg hB_pos.le ((p - 1) / p))
  have h2_mul : (2 : ℝ) ^ (1 / p) * (((B' + 1 : ℕ) : ℝ) ^ ((p - 1) / p))⁻¹ * σ ≤
      2 * σ / ((B' + 1 : ℕ) : ℝ) ^ ((p - 1) / p) := by
    rw [div_eq_mul_inv (2 * σ)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hinv) hσ_pos.le).trans_eq
      (by ring)
  calc ∫ ω₀, ‖nsgdHessInitBatch gradF x₀ (B' + 1) ω₀ - gradient F x₀‖ ∂μ₀
      ≤ (∫ ω₀, ‖nsgdHessInitBatch gradF x₀ (B' + 1) ω₀ - gradient F x₀‖ ^ p ∂μ₀) ^ (1 / p) :=
        hjens
    _ ≤ (2 : ℝ) ^ (1 / p) * (((B' + 1 : ℕ) : ℝ) ^ ((p - 1) / p))⁻¹ * σ := by
        simpa only [one_div] using hroot
    _ ≤ 2 * σ / ((B' + 1 : ℕ) : ℝ) ^ ((p - 1) / p) := h2_mul

private lemma horizon_dirac_integral_eq {E Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : E → ℝ) (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    [IsProbabilityMeasure μ_ξ] (x₀ g₀ : E) (γ α : ℝ) (T t : ℕ) :
    ∫ ω : Unit × (Fin (T + 1) → Ξ × Ξ × ℝ),
        ‖gradient F (nsgdHessIterates gradF hessF x₀ g₀ γ α
          (fun k ↦ nsgdQ T k ω) (fun k ↦ nsgdXi T k ω) (fun k ↦ nsgdXiHat T k ω) t)‖
          ∂nsgdHorizonMeasure (Measure.dirac ()) μ_ξ T =
      ∫ ω, ‖gradient F (nsgdHessIterates gradF hessF x₀ g₀ γ α
        (fun k ↦ nsgdPathQ T k ω) (fun k ↦ nsgdPathXi T k ω) (fun k ↦ nsgdPathXiHat T k ω) t)‖
        ∂(nsgdPathMeasure μ_ξ T) := by
  have := isProbabilityMeasure_nsgdStepMeasure μ_ξ
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  rw [nsgdHorizonMeasure_def]
  simp_rw [nsgdQ_def, nsgdXi_def, nsgdXiHat_def]
  rw [integral_fun_snd (f := fun ω ↦ ‖gradient F (nsgdHessIterates gradF hessF x₀ g₀ γ α
    (fun k ↦ nsgdPathQ T k ω) (fun k ↦ nsgdPathXi T k ω)
    (fun k ↦ nsgdPathXiHat T k ω) t)‖), probReal_univ, one_smul]

private lemma sigma_mul_rpow_le_div {p σ ε C A T : ℝ} (hp₁ : 1 < p)
    (hσ : 0 < σ) (hε : 0 < ε) (hC : 0 < C) (hA : 0 ≤ A) (hT : 0 < T)
    (hbound : C ^ ((2 * p - 1) / (p - 1)) * (A * σ / ε ^ 2) * (σ / ε) ^ (1 / (p - 1)) ≤ T) :
    σ * (A / (T * σ)) ^ ((p - 1) / (2 * p - 1)) ≤ ε / C := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp₁
  have h2p_sub : 0 < 2 * p - 1 := by linarith
  let q := (p - 1) / (2 * p - 1)
  have hq : 0 < q := div_pos hp_sub h2p_sub
  have hpow_rewrite : (A * σ / ε ^ 2) * (σ / ε) ^ (1 / (p - 1)) =
      (A / σ) * (σ / ε) ^ ((2 * p - 1) / (p - 1)) := by
    rw [show (2 * p - 1) / (p - 1) = 2 + 1 / (p - 1) by field_simp [hp_sub.ne']; ring,
      Real.rpow_add (div_pos hσ hε), Real.rpow_two, div_pow]
    field_simp [hσ.ne', hε.ne']
  have hbound' : (A / σ) * (C * (σ / ε)) ^ ((2 * p - 1) / (p - 1)) ≤ T := by
    rw [Real.mul_rpow hC.le (div_pos hσ hε).le]
    calc (A / σ) * (C ^ ((2 * p - 1) / (p - 1)) * (σ / ε) ^ ((2 * p - 1) / (p - 1)))
        = C ^ ((2 * p - 1) / (p - 1)) * ((A / σ) * (σ / ε) ^ ((2 * p - 1) / (p - 1))) := by ring
      _ = C ^ ((2 * p - 1) / (p - 1)) * (A * σ / ε ^ 2) * (σ / ε) ^ (1 / (p - 1)) := by
          rw [← hpow_rewrite]; ring
      _ ≤ T := hbound
  have hdiv : A / (T * σ) ≤ ((C * (σ / ε)) ^ ((2 * p - 1) / (p - 1)))⁻¹ := by
    rw [show A / (T * σ) = (A / σ) / T by ring, div_le_iff₀ hT]
    rw [mul_comm (A / σ)] at hbound'
    have hmul := mul_le_mul_of_nonneg_left hbound'
      (inv_nonneg.mpr (Real.rpow_nonneg (mul_pos hC (div_pos hσ hε)).le
        ((2 * p - 1) / (p - 1))))
    rwa [inv_mul_cancel_left₀ (Real.rpow_pos_of_pos (mul_pos hC (div_pos hσ hε)) _).ne'] at hmul
  have hpow := Real.rpow_le_rpow (by positivity) hdiv hq.le
  rw [← Real.rpow_neg (mul_pos hC (div_pos hσ hε)).le,
    ← Real.rpow_mul (mul_pos hC (div_pos hσ hε)).le,
    show -((2 * p - 1) / (p - 1)) * q = -1 by
      dsimp only [q]; field_simp [hp_sub.ne', h2p_sub.ne'],
    Real.rpow_neg_one] at hpow
  calc σ * (A / (T * σ)) ^ q ≤ σ * (C * (σ / ε))⁻¹ := mul_le_mul_of_nonneg_left hpow hσ.le
    _ = ε / C := by field_simp [hσ.ne', hC.ne']

private lemma thirty_sqrt_le_of_div_le {Δ L σ_h ε T c : ℝ} (_hΔ : 0 ≤ Δ) (hL : 0 ≤ L)
    (hσh : 0 < σ_h) (hε : 0 < ε) (hT : 0 < T) (hc : 0 < c)
    (hb : (30 * c) ^ 2 * (Δ * (L + σ_h) / ε ^ 2) ≤ T) :
    30 * Real.sqrt (Δ * (L + σ_h) / T) ≤ ε / c := by
  have h2 : Δ * (L + σ_h) / T ≤ (ε / (30 * c)) ^ 2 := by
    rw [div_le_iff₀ hT]
    calc Δ * (L + σ_h) = (ε / (30 * c)) ^ 2 * ((30 * c) ^ 2 * (Δ * (L + σ_h) / ε ^ 2)) := by
          field_simp [hε.ne', hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have hsq := (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity : 0 ≤ ε / (30 * c)))
  calc 30 * Real.sqrt (Δ * (L + σ_h) / T) ≤ 30 * (ε / (30 * c)) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = ε / c := by field_simp [hc.ne']

private lemma thirty_sigma_rpow_le_of_bound {p σ ε c A T : ℝ} (hp₁ : 1 < p)
    (hσ : 0 < σ) (hε : 0 < ε) (hc : 0 < c) (hA : 0 ≤ A) (hT : 0 < T)
    (hb : (30 * c) ^ ((2 * p - 1) / (p - 1)) * (A * σ / ε ^ 2) * (σ / ε) ^ (1 / (p - 1)) ≤ T) :
    30 * (σ * (A / (T * σ)) ^ ((p - 1) / (2 * p - 1))) ≤ ε / c := by
  have hsig := sigma_mul_rpow_le_div hp₁ hσ hε (by positivity : 0 < 30 * c) hA hT hb
  calc 30 * (σ * (A / (T * σ)) ^ ((p - 1) / (2 * p - 1))) ≤ 30 * (ε / (30 * c)) :=
        mul_le_mul_of_nonneg_left hsig (by norm_num)
    _ = ε / c := by field_simp [hc.ne']

/-- Appendix E Corollary, Part 1 (`main.tex:1356-1359, 1371-1379`): exact initial gradient
`g₀ = ∇ F x₀` (`E₀ = 0`). -/
theorem nsgdHess_init_full_grad {E Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {F : E → ℝ} {L F_star p σ σ_h Δ ε : ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hlow : IsLowerBoundedBy F F_star) (hL : HasLipschitzGradObj L F)
    (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) (hΔ : F x₀ - F_star ≤ Δ) (hε : 0 < ε) :
    ∃ T : ℕ, 0 < T ∧
      (T : ℝ) ≤ 1 + 3600 * Δ * (L + σ_h) / ε ^ 2 +
        60 ^ ((2 * p - 1) / (p - 1)) * (Δ * (L + σ_h) / ε ^ 2) * (σ / ε) ^ (1 / (p - 1)) ∧
      let γ := nsgdHessStepsize Δ L σ σ_h 0 p T
      let α := nsgdHessAlpha Δ L σ σ_h 0 p T
      let x := fun m (ω : Fin (T + 1) → Ξ × Ξ × ℝ) ↦
        nsgdHessIterates gradF hessF x₀ (gradient F x₀) γ α
          (fun k ↦ nsgdPathQ T k ω) (fun k ↦ nsgdPathXi T k ω) (fun k ↦ nsgdPathXiHat T k ω) m
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂(nsgdPathMeasure μ_ξ T) ≤
        ε := by
  have ⟨hp₁, _, hσ_pos, hprob_ξ, _⟩ := hG
  have ⟨_, _, hσh_pos, _, _, _, _⟩ := hH
  have := hprob_ξ
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hlow x₀)).trans hΔ
  let S := 3600 * Δ * (L + σ_h) / ε ^ 2 +
    60 ^ ((2 * p - 1) / (p - 1)) * (Δ * (L + σ_h) / ε ^ 2) * (σ / ε) ^ (1 / (p - 1))
  have hS_nn : 0 ≤ S := by have := hL.nonneg; positivity
  let T := max 1 (Nat.ceil S)
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT_ub : (T : ℝ) ≤ 1 + S := by
    rcases le_or_gt (Nat.ceil S) 1 with h1 | h1
    · rw [show T = 1 from max_eq_left h1]; norm_num; linarith
    · rw [show T = Nat.ceil S from max_eq_right h1.le]
      exact (Nat.ceil_lt_add_one hS_nn).le.trans_eq (add_comm S 1)
  have hT_lb : S ≤ (T : ℝ) :=
    (Nat.le_ceil S).trans (by exact_mod_cast le_max_right 1 (Nat.ceil S))
  refine ⟨T, hT, by simpa [S, add_assoc] using hT_ub, ?_⟩
  intro γ α x
  have happ := nsgdHess_convergence_app (Ω₀ := Unit) (μ₀ := Measure.dirac ()) hlow hL hG hH
    hgrad_sm hhess_sm inferInstance x₀ (g₀ := fun _ ↦ gradient F x₀)
    stronglyMeasurable_const (integrable_const _) hΔ
    (by simp : ∫ _ : Unit, ‖gradient F x₀ - gradient F x₀‖ ∂Measure.dirac () ≤ 0) hT
  simp_rw [horizon_dirac_integral_eq] at happ
  have hterm1 : 30 * Real.sqrt (Δ * (L + σ_h) / (T : ℝ)) ≤ ε / 2 :=
    thirty_sqrt_le_of_div_le hΔ_nn hL.nonneg hσh_pos hε hT_pos (by norm_num) (by
      have hnn : 0 ≤ 60 ^ ((2 * p - 1) / (p - 1)) * (Δ * (L + σ_h) / ε ^ 2) *
          (σ / ε) ^ (1 / (p - 1)) := by have := hL.nonneg; positivity
      have hsq : (30 * 2 : ℝ) ^ 2 * (Δ * (L + σ_h) / ε ^ 2) =
          3600 * Δ * (L + σ_h) / ε ^ 2 := by ring
      dsimp only [S] at hT_lb
      linarith)
  have hterm2 : 30 * (σ * (Δ * (L + σ_h) / ((T : ℝ) * σ ^ 2)) ^ ((p - 1) / (2 * p - 1))) ≤
      ε / 2 := by
    have h1 : (30 * 2 : ℝ) ^ ((2 * p - 1) / (p - 1)) *
        (Δ * (L + σ_h) / σ * σ / ε ^ 2) * (σ / ε) ^ (1 / (p - 1)) ≤ (T : ℝ) := by
      have : 0 ≤ 3600 * Δ * (L + σ_h) / ε ^ 2 := by have := hL.nonneg; positivity
      rw [show (30 * 2 : ℝ) = 60 by norm_num,
        show Δ * (L + σ_h) / σ * σ / ε ^ 2 = Δ * (L + σ_h) / ε ^ 2 by field_simp [hσ_pos.ne']]
      linarith
    have hsig := thirty_sigma_rpow_le_of_bound hp₁ hσ_pos hε (by norm_num : (0 : ℝ) < 2)
      (by have := hL.nonneg; positivity : 0 ≤ Δ * (L + σ_h) / σ) hT_pos h1
    rwa [show Δ * (L + σ_h) / σ / ((T : ℝ) * σ) = Δ * (L + σ_h) / ((T : ℝ) * σ ^ 2) by ring]
      at hsig
  have hzero : (0 : ℝ) / ((T : ℝ) * σ) = 0 := zero_div _
  rw [zero_div, hzero, Real.zero_rpow (by
    linarith [div_pos (sub_pos.mpr hp₁) (by linarith : 0 < 2 * p - 1)] :
    (p - 1) / (2 * p - 1) ≠ 0), mul_zero, add_zero, add_zero, mul_add] at happ
  linarith

/-- Appendix E Corollary, Part 2 (`main.tex:1360-1363, 1381-1393`): zero initialization
`g₀ = 0` (`E₀ = √(2 * Δ * L)`). -/
theorem nsgdHess_init_zero {E Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {F : E → ℝ} {L F_star p σ σ_h Δ ε : ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hlow : IsLowerBoundedBy F F_star) (hL : HasLipschitzGradObj L F)
    (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) (hΔ : F x₀ - F_star ≤ Δ) (hε : 0 < ε) :
    ∃ T : ℕ, 0 < T ∧
      (T : ℝ) ≤ 1 + (90 * (1 + Real.sqrt 2)) ^ 2 * (Δ * (L + σ_h) / ε ^ 2) +
        90 ^ ((2 * p - 1) / (p - 1)) * (Δ * (L + σ_h) / ε ^ 2) * (σ / ε) ^ (1 / (p - 1)) +
        90 ^ ((2 * p - 1) / (p - 1)) * (Real.sqrt (2 * Δ * L) * σ / ε ^ 2) *
          (σ / ε) ^ (1 / (p - 1)) ∧
      let E₀ := Real.sqrt (2 * Δ * L)
      let γ := nsgdHessStepsize Δ L σ σ_h E₀ p T
      let α := nsgdHessAlpha Δ L σ σ_h E₀ p T
      let x := fun m (ω : Fin (T + 1) → Ξ × Ξ × ℝ) ↦
        nsgdHessIterates gradF hessF x₀ 0 γ α
          (fun k ↦ nsgdPathQ T k ω) (fun k ↦ nsgdPathXi T k ω) (fun k ↦ nsgdPathXiHat T k ω) m
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂(nsgdPathMeasure μ_ξ T) ≤
        ε := by
  have ⟨hp₁, _, hσ_pos, hprob_ξ, _⟩ := hG
  have ⟨_, _, hσh_pos, _, _, _, _⟩ := hH
  have := hprob_ξ
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hlow x₀)).trans hΔ
  let E₀ := Real.sqrt (2 * Δ * L)
  let S := (90 * (1 + Real.sqrt 2)) ^ 2 * (Δ * (L + σ_h) / ε ^ 2) +
    90 ^ ((2 * p - 1) / (p - 1)) * (Δ * (L + σ_h) / ε ^ 2) * (σ / ε) ^ (1 / (p - 1)) +
    90 ^ ((2 * p - 1) / (p - 1)) * (E₀ * σ / ε ^ 2) * (σ / ε) ^ (1 / (p - 1))
  have hS_nn : 0 ≤ S := by have := hL.nonneg; positivity
  let T := max 1 (Nat.ceil S)
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_ub : (T : ℝ) ≤ 1 + S := by
    rcases le_or_gt (Nat.ceil S) 1 with h1 | h1
    · rw [show T = 1 from max_eq_left h1]; norm_num; linarith
    · rw [show T = Nat.ceil S from max_eq_right h1.le]
      exact (Nat.ceil_lt_add_one hS_nn).le.trans_eq (add_comm S 1)
  have hT_lb : S ≤ (T : ℝ) :=
    (Nat.le_ceil S).trans (by exact_mod_cast le_max_right 1 (Nat.ceil S))
  refine ⟨T, hT, by simpa [S, E₀, add_assoc] using hT_ub, ?_⟩
  intro E₀' γ α x
  have hE₀_bd : ∫ _ : Unit, ‖(0 : E) - gradient F x₀‖ ∂Measure.dirac () ≤ E₀ := by
    rw [integral_dirac, zero_sub, norm_neg]
    have hsq := (hL.norm_grad_sq_le hlow x₀).trans
      (mul_le_mul_of_nonneg_left hΔ (mul_nonneg two_pos.le hL.nonneg))
    calc ‖gradient F x₀‖ = Real.sqrt (‖gradient F x₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * Δ * L) := Real.sqrt_le_sqrt (by linarith)
  have happ := nsgdHess_convergence_app (Ω₀ := Unit) (μ₀ := Measure.dirac ()) hlow hL hG hH
    hgrad_sm hhess_sm inferInstance x₀ (g₀ := fun _ ↦ (0 : E))
    stronglyMeasurable_const (integrable_const _) hΔ hE₀_bd hT
  simp_rw [horizon_dirac_integral_eq] at happ
  have hE0_div : E₀ / (T : ℝ) ≤ Real.sqrt 2 * Real.sqrt (Δ * (L + σ_h) / (T : ℝ)) := by
    have hT_sqrt : Real.sqrt (T : ℝ) ≤ (T : ℝ) := by
      nlinarith [Real.sq_sqrt hT_pos.le, Real.sqrt_nonneg (T : ℝ), hT_ge1]
    refine (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hT_pos)
      hT_sqrt).trans ?_
    rw [← Real.sqrt_div (mul_nonneg (mul_nonneg two_pos.le hΔ_nn) hL.nonneg)]
    have hdiv_le : 2 * Δ * L / (T : ℝ) ≤ 2 * (Δ * (L + σ_h) / (T : ℝ)) := by
      rw [show 2 * (Δ * (L + σ_h) / (T : ℝ)) = 2 * Δ * (L + σ_h) / (T : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [hΔ_nn, hσh_pos]) hT_pos.le
    exact (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_mul two_pos.le _)
  have hterm1 : 30 * (Real.sqrt (Δ * (L + σ_h) / (T : ℝ)) + E₀ / (T : ℝ)) ≤ ε / 3 := by
    have h1 := thirty_sqrt_le_of_div_le hΔ_nn hL.nonneg hσh_pos hε hT_pos
      (by positivity : 0 < 3 * (1 + Real.sqrt 2)) (by
        have hnn2 : 0 ≤ 90 ^ ((2 * p - 1) / (p - 1)) * (Δ * (L + σ_h) / ε ^ 2) *
            (σ / ε) ^ (1 / (p - 1)) := by have := hL.nonneg; positivity
        have hnn3 : 0 ≤ 90 ^ ((2 * p - 1) / (p - 1)) * (E₀ * σ / ε ^ 2) *
            (σ / ε) ^ (1 / (p - 1)) := by positivity
        rw [show 30 * (3 * (1 + Real.sqrt 2)) = 90 * (1 + Real.sqrt 2) by ring]
        linarith)
    calc 30 * (Real.sqrt (Δ * (L + σ_h) / (T : ℝ)) + E₀ / (T : ℝ))
        ≤ (1 + Real.sqrt 2) * (30 * Real.sqrt (Δ * (L + σ_h) / (T : ℝ))) := by linarith
      _ ≤ (1 + Real.sqrt 2) * (ε / (3 * (1 + Real.sqrt 2))) := by
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 3 := by
          have hne : 1 + Real.sqrt 2 ≠ 0 := by positivity
          field_simp [hne]
  have hterm2 : 30 * (σ * (Δ * (L + σ_h) / ((T : ℝ) * σ ^ 2)) ^ ((p - 1) / (2 * p - 1))) ≤
      ε / 3 := by
    have h1 : (30 * 3 : ℝ) ^ ((2 * p - 1) / (p - 1)) *
        (Δ * (L + σ_h) / σ * σ / ε ^ 2) * (σ / ε) ^ (1 / (p - 1)) ≤ (T : ℝ) := by
      have hnn1 : 0 ≤ (90 * (1 + Real.sqrt 2)) ^ 2 * (Δ * (L + σ_h) / ε ^ 2) := by
        have := hL.nonneg; positivity
      have hnn3 : 0 ≤ 90 ^ ((2 * p - 1) / (p - 1)) * (E₀ * σ / ε ^ 2) *
          (σ / ε) ^ (1 / (p - 1)) := by positivity
      rw [show (30 * 3 : ℝ) = 90 by norm_num,
        show Δ * (L + σ_h) / σ * σ / ε ^ 2 = Δ * (L + σ_h) / ε ^ 2 by field_simp [hσ_pos.ne']]
      linarith
    have hsig := thirty_sigma_rpow_le_of_bound hp₁ hσ_pos hε (by norm_num : (0 : ℝ) < 3)
      (by have := hL.nonneg; positivity : 0 ≤ Δ * (L + σ_h) / σ) hT_pos h1
    rwa [show Δ * (L + σ_h) / σ / ((T : ℝ) * σ) = Δ * (L + σ_h) / ((T : ℝ) * σ ^ 2) by ring]
      at hsig
  have hterm3 : 30 * (σ * (E₀ / ((T : ℝ) * σ)) ^ ((p - 1) / (2 * p - 1))) ≤ ε / 3 :=
    thirty_sigma_rpow_le_of_bound hp₁ hσ_pos hε (by norm_num : (0 : ℝ) < 3)
      (Real.sqrt_nonneg _) hT_pos (by
        have hnn1 : 0 ≤ (90 * (1 + Real.sqrt 2)) ^ 2 * (Δ * (L + σ_h) / ε ^ 2) := by
          have := hL.nonneg; positivity
        have hnn2 : 0 ≤ 90 ^ ((2 * p - 1) / (p - 1)) * (Δ * (L + σ_h) / ε ^ 2) *
            (σ / ε) ^ (1 / (p - 1)) := by have := hL.nonneg; positivity
        rw [show (30 * 3 : ℝ) = 90 by norm_num]; linarith)
  linarith

/-- Appendix E Corollary, Part 3 (`main.tex:1364-1367, 1395-1414`): minibatch initial gradient
`g₀ = nsgdHessInitBatch gradF x₀ B_init` with `B_init = ⌈max 1 (max ... ...)⌉₊`. -/
theorem nsgdHess_init_minibatch {E Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {F : E → ℝ} {L F_star p σ σ_h Δ ε : ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hlow : IsLowerBoundedBy F F_star) (hL : HasLipschitzGradObj L F)
    (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) (hΔ : F x₀ - F_star ≤ Δ) (hε : 0 < ε) :
    let B_init := Nat.ceil
      (max 1 (max ((σ / ε) ^ (p / (p - 1))) ((σ / ε) ^ (p / (2 * p - 1)))))
    let E₀ := 2 * σ / (B_init : ℝ) ^ ((p - 1) / p)
    ∃ T : ℕ, 0 < T ∧
      (B_init : ℝ) + 2 * (T : ℝ) ≤ 484 + 28800 * (Δ * (L + σ_h) / ε ^ 2) +
        2 * 120 ^ ((2 * p - 1) / (p - 1)) * (Δ * (L + σ_h) / ε ^ 2) * (σ / ε) ^ (1 / (p - 1)) +
        (4 * 120 ^ ((2 * p - 1) / (p - 1)) + 1) * (σ / ε) * (σ / ε) ^ (1 / (p - 1)) +
        (σ / ε) ^ (p / (2 * p - 1)) ∧
      let γ := nsgdHessStepsize Δ L σ σ_h E₀ p T
      let α := nsgdHessAlpha Δ L σ σ_h E₀ p T
      let μ := nsgdHorizonMeasure (Measure.pi fun _ : Fin B_init ↦ μ_ξ) μ_ξ T
      let x := fun m (ω : (Fin B_init → Ξ) × (Fin (T + 1) → Ξ × Ξ × ℝ)) ↦
        nsgdHessIterates gradF hessF x₀ (nsgdHessInitBatch gradF x₀ B_init ω.1) γ α
          (fun k ↦ nsgdQ T k ω) (fun k ↦ nsgdXi T k ω) (fun k ↦ nsgdXiHat T k ω) m
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂μ ≤ ε := by
  have ⟨hp₁, _, hσ_pos, hprob_ξ, _⟩ := hG
  have ⟨_, _, hσh_pos, _, _, _, _⟩ := hH
  have := hprob_ξ
  intro B_init E₀
  have hp₀ : 0 < p := by linarith
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp₁
  have hB : 1 ≤ B_init := Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hB_pos : (0 : ℝ) < (B_init : ℝ) := by exact_mod_cast hB
  have hA1_eq : (σ / ε) ^ (p / (p - 1)) = (σ / ε) * (σ / ε) ^ (1 / (p - 1)) := by
    rw [show p / (p - 1) = 1 + 1 / (p - 1) by field_simp [hp_sub.ne']; ring,
      Real.rpow_add (div_pos hσ_pos hε), Real.rpow_one]
  have hB_ub : (B_init : ℝ) ≤ 2 + (σ / ε) * (σ / ε) ^ (1 / (p - 1)) +
      (σ / ε) ^ (p / (2 * p - 1)) := by
    have hceil : (B_init : ℝ) ≤
        max 1 (max ((σ / ε) ^ (p / (p - 1))) ((σ / ε) ^ (p / (2 * p - 1)))) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax1 : max ((σ / ε) ^ (p / (p - 1))) ((σ / ε) ^ (p / (2 * p - 1))) ≤
        (σ / ε) * (σ / ε) ^ (1 / (p - 1)) + (σ / ε) ^ (p / (2 * p - 1)) := by
      rw [← hA1_eq]
      exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg (div_pos hσ_pos hε).le _))
        (le_add_of_nonneg_left (Real.rpow_nonneg (div_pos hσ_pos hε).le _))
    have hmax2 : max 1 (max ((σ / ε) ^ (p / (p - 1))) ((σ / ε) ^ (p / (2 * p - 1)))) ≤
        1 + (σ / ε) * (σ / ε) ^ (1 / (p - 1)) + (σ / ε) ^ (p / (2 * p - 1)) := by
      refine max_le ?_ (by linarith)
      have h1 : 0 ≤ (σ / ε) * (σ / ε) ^ (1 / (p - 1)) := by positivity
      have h2 : 0 ≤ (σ / ε) ^ (p / (2 * p - 1)) := Real.rpow_nonneg (div_pos hσ_pos hε).le _
      linarith
    linarith
  have hE₀_le_2ε : E₀ ≤ 2 * ε := by
    have hB_ge_A1 : (σ / ε) ^ (p / (p - 1)) ≤ (B_init : ℝ) :=
      (le_max_left _ _ |>.trans (le_max_right 1 _)).trans (Nat.le_ceil _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos hσ_pos hε).le _) hB_ge_A1
      (div_nonneg hp_sub.le hp₀.le)
    rw [← Real.rpow_mul (div_pos hσ_pos hε).le,
      show p / (p - 1) * ((p - 1) / p) = 1 by field_simp [hp_sub.ne', hp₀.ne'],
      Real.rpow_one] at hpow
    calc E₀ = 2 * σ / (B_init : ℝ) ^ ((p - 1) / p) := rfl
      _ ≤ 2 * σ / (σ / ε) := div_le_div_of_nonneg_left (by positivity) (div_pos hσ_pos hε) hpow
      _ = 2 * ε := by field_simp [hσ_pos.ne']
  have hΔ_nn : 0 ≤ Δ := (sub_nonneg.mpr (hlow x₀)).trans hΔ
  let S := 14400 * (Δ * (L + σ_h) / ε ^ 2) +
    120 ^ ((2 * p - 1) / (p - 1)) * (Δ * (L + σ_h) / ε ^ 2) * (σ / ε) ^ (1 / (p - 1)) +
    2 * 120 ^ ((2 * p - 1) / (p - 1)) * (σ / ε) * (σ / ε) ^ (1 / (p - 1))
  have hS_nn : 0 ≤ S := by have := hL.nonneg; positivity
  let T := Nat.ceil (max 240 S)
  have hT_ge240 : (240 : ℝ) ≤ (T : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have hT : 0 < T := by
    have : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by norm_num) hT_ge240
    exact_mod_cast this
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT_lb : S ≤ (T : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
  have hT_ub : (T : ℝ) ≤ 241 + S := by
    have hc := (Nat.ceil_lt_add_one (by positivity : 0 ≤ max 240 S)).le
    have hm : max 240 S ≤ 240 + S := max_le (by linarith) (by linarith)
    linarith
  refine ⟨T, hT, by linarith, ?_⟩
  intro γ α μ x
  have hbatch := integral_norm_nsgdHessInitBatch_sub_le hG hgrad_sm x₀ hB
  have hg₀_sm : StronglyMeasurable (nsgdHessInitBatch gradF x₀ B_init) := by
    rw [show nsgdHessInitBatch gradF x₀ B_init =
        (B_init : ℝ)⁻¹ • ∑ j : Fin B_init, fun ω₀ ↦ gradF x₀ (ω₀ j) from
      funext fun ω₀ ↦ by simp only [nsgdHessInitBatch_def, Pi.smul_apply, Finset.sum_apply]]
    exact (Finset.stronglyMeasurable_sum Finset.univ fun j _ ↦
      (hgrad_sm.of_uncurry_left).comp_measurable (measurable_pi_apply j)).const_smul
      ((B_init : ℝ)⁻¹)
  have happ := nsgdHess_convergence_app hlow hL hG hH hgrad_sm hhess_sm inferInstance x₀
    hg₀_sm hbatch.1 hΔ hbatch.2 hT
  have hterm1 : 30 * Real.sqrt (Δ * (L + σ_h) / (T : ℝ)) ≤ ε / 4 :=
    thirty_sqrt_le_of_div_le hΔ_nn hL.nonneg hσh_pos hε hT_pos (by norm_num) (by
      have hnn2 : 0 ≤ 120 ^ ((2 * p - 1) / (p - 1)) * (Δ * (L + σ_h) / ε ^ 2) *
          (σ / ε) ^ (1 / (p - 1)) := by have := hL.nonneg; positivity
      have hnn3 : 0 ≤ 2 * 120 ^ ((2 * p - 1) / (p - 1)) * (σ / ε) *
          (σ / ε) ^ (1 / (p - 1)) := by positivity
      rw [show (30 * 4 : ℝ) ^ 2 = 14400 by norm_num]; linarith)
  have hterm2 : 30 * (σ * (Δ * (L + σ_h) / ((T : ℝ) * σ ^ 2)) ^ ((p - 1) / (2 * p - 1))) ≤
      ε / 4 := by
    have h1 : (30 * 4 : ℝ) ^ ((2 * p - 1) / (p - 1)) *
        (Δ * (L + σ_h) / σ * σ / ε ^ 2) * (σ / ε) ^ (1 / (p - 1)) ≤ (T : ℝ) := by
      have hnn1 : 0 ≤ 14400 * (Δ * (L + σ_h) / ε ^ 2) := by have := hL.nonneg; positivity
      have hnn3 : 0 ≤ 2 * 120 ^ ((2 * p - 1) / (p - 1)) * (σ / ε) *
          (σ / ε) ^ (1 / (p - 1)) := by positivity
      rw [show (30 * 4 : ℝ) = 120 by norm_num,
        show Δ * (L + σ_h) / σ * σ / ε ^ 2 = Δ * (L + σ_h) / ε ^ 2 by field_simp [hσ_pos.ne']]
      linarith
    have hsig := thirty_sigma_rpow_le_of_bound hp₁ hσ_pos hε (by norm_num : (0 : ℝ) < 4)
      (by have := hL.nonneg; positivity : 0 ≤ Δ * (L + σ_h) / σ) hT_pos h1
    rwa [show Δ * (L + σ_h) / σ / ((T : ℝ) * σ) = Δ * (L + σ_h) / ((T : ℝ) * σ ^ 2) by ring]
      at hsig
  have hterm3 : 30 * (E₀ / (T : ℝ)) ≤ ε / 4 := by
    calc 30 * (E₀ / (T : ℝ)) ≤ 30 * (2 * ε / 240) := by gcongr
      _ = ε / 4 := by ring
  have hterm4 : 30 * (σ * (E₀ / ((T : ℝ) * σ)) ^ ((p - 1) / (2 * p - 1))) ≤ ε / 4 := by
    have h1 : (30 * 4 : ℝ) ^ ((2 * p - 1) / (p - 1)) * (2 * ε * σ / ε ^ 2) *
        (σ / ε) ^ (1 / (p - 1)) ≤ (T : ℝ) := by
      have hnn1 : 0 ≤ 14400 * (Δ * (L + σ_h) / ε ^ 2) := by have := hL.nonneg; positivity
      have hnn2 : 0 ≤ 120 ^ ((2 * p - 1) / (p - 1)) * (Δ * (L + σ_h) / ε ^ 2) *
          (σ / ε) ^ (1 / (p - 1)) := by have := hL.nonneg; positivity
      have hsimp : (30 * 4 : ℝ) ^ ((2 * p - 1) / (p - 1)) * (2 * ε * σ / ε ^ 2) *
            (σ / ε) ^ (1 / (p - 1)) =
          2 * 120 ^ ((2 * p - 1) / (p - 1)) * (σ / ε) * (σ / ε) ^ (1 / (p - 1)) := by
        rw [show (30 * 4 : ℝ) = 120 by norm_num]; field_simp [hε.ne']
      rw [hsimp]; linarith
    have hsig := thirty_sigma_rpow_le_of_bound hp₁ hσ_pos hε (by norm_num : (0 : ℝ) < 4)
      (by positivity : 0 ≤ 2 * ε) hT_pos h1
    have hE₀_mono : (E₀ / ((T : ℝ) * σ)) ^ ((p - 1) / (2 * p - 1)) ≤
        (2 * ε / ((T : ℝ) * σ)) ^ ((p - 1) / (2 * p - 1)) :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hE₀_le_2ε (by positivity))
        (div_nonneg (sub_nonneg.mpr hp₁.le) (by linarith))
    linarith [mul_le_mul_of_nonneg_left hE₀_mono hσ_pos.le]
  linarith

/-- Main convergence theorem for `NSGDHess` (`\label{thm:nsgdm_hess}`, `main.tex:529-537`)
with minibatch initialization and 3-term sample complexity bound matching
`\label{eq:convergence_rate_thm}`. -/
theorem nsgdHess_convergence_rate {E Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {F : E → ℝ} {L F_star p σ σ_h Δ ε : ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hlow : IsLowerBoundedBy F F_star) (hL : HasLipschitzGradObj L F)
    (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) (hΔ : F x₀ - F_star ≤ Δ) (hε : 0 < ε) :
    let B_init := Nat.ceil
      (max 1 (max ((σ / ε) ^ (p / (p - 1))) ((σ / ε) ^ (p / (2 * p - 1)))))
    let E₀ := 2 * σ / (B_init : ℝ) ^ ((p - 1) / p)
    ∃ T : ℕ, 0 < T ∧
      (B_init : ℝ) + 2 * (T : ℝ) ≤ 485 + 28800 * (Δ * (L + σ_h) / ε ^ 2) +
        2 * 120 ^ ((2 * p - 1) / (p - 1)) * (Δ * (L + σ_h) / ε ^ 2) * (σ / ε) ^ (1 / (p - 1)) +
        (4 * 120 ^ ((2 * p - 1) / (p - 1)) + 2) * (σ / ε) * (σ / ε) ^ (1 / (p - 1)) ∧
      let γ := nsgdHessStepsize Δ L σ σ_h E₀ p T
      let α := nsgdHessAlpha Δ L σ σ_h E₀ p T
      let μ := nsgdHorizonMeasure (Measure.pi fun _ : Fin B_init ↦ μ_ξ) μ_ξ T
      let x := fun m (ω : (Fin B_init → Ξ) × (Fin (T + 1) → Ξ × Ξ × ℝ)) ↦
        nsgdHessIterates gradF hessF x₀ (nsgdHessInitBatch gradF x₀ B_init ω.1) γ α
          (fun k ↦ nsgdQ T k ω) (fun k ↦ nsgdXi T k ω) (fun k ↦ nsgdXiHat T k ω) m
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂μ ≤ ε := by
  have ⟨hp₁, _, hσ_pos, _, _⟩ := hG
  intro B_init E₀
  obtain ⟨T, hT, hT_bd, hconv⟩ :=
    nsgdHess_init_minibatch hlow hL hG hH hgrad_sm hhess_sm x₀ hΔ hε
  refine ⟨T, hT, ?_, hconv⟩
  have hA2_bd : (σ / ε) ^ (p / (2 * p - 1)) ≤ 1 + (σ / ε) * (σ / ε) ^ (1 / (p - 1)) := by
    have hp₀ : 0 < p := by linarith
    have hp_sub : 0 < p - 1 := sub_pos.mpr hp₁
    have hA1_eq : (σ / ε) ^ (p / (p - 1)) = (σ / ε) * (σ / ε) ^ (1 / (p - 1)) := by
      rw [show p / (p - 1) = 1 + 1 / (p - 1) by field_simp [hp_sub.ne']; ring,
        Real.rpow_add (div_pos hσ_pos hε), Real.rpow_one]
    rw [← hA1_eq]
    rcases le_or_gt (σ / ε) 1 with hle | hgt
    · have hle1 : (σ / ε) ^ (p / (2 * p - 1)) ≤ 1 :=
        Real.rpow_le_one (div_pos hσ_pos hε).le hle (div_nonneg hp₀.le (by linarith))
      linarith [Real.rpow_nonneg (div_pos hσ_pos hε).le (p / (p - 1))]
    · have hexp : p / (2 * p - 1) ≤ p / (p - 1) :=
        div_le_div_of_nonneg_left hp₀.le hp_sub (by linarith)
      have := Real.rpow_le_rpow_of_exponent_le hgt.le hexp
      linarith
  linarith

private lemma integrable_twoPointBool {β : Type*} [NormedAddCommGroup β]
    (g : Bool → β) :
    Integrable g
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
  Integrable.add_measure
    ((integrable_dirac (f := g) (a := true) (by simp)).smul_measure (by simp))
    ((integrable_dirac (f := g) (a := false) (by simp)).smul_measure (by simp))

private lemma integral_twoPointBool {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    [CompleteSpace β] (g : Bool → β) :
    ∫ b, g b ∂((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) =
      (1 / 2 : ℝ) • g true + (1 / 2 : ℝ) • g false := by
  rw [integral_add_measure
      ((integrable_dirac (f := g) (a := true) (by simp)).smul_measure (by simp))
      ((integrable_dirac (f := g) (a := false) (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]

/-- Non-vacuity witness verifying that `nsgdHess_convergence_rate` (`thm:nsgdm_hess`) is jointly
inhabited on a non-degenerate 2D quadratic objective (`E = EuclideanSpace ℝ (Fin 2)`,
`F x = ‖x‖ ^ 2 / 2`, `p = 3 / 2`, non-zero initial gradient `‖∇ F x₀‖ = 1 > ε = 1 / 2`, and
genuine two-point stochastic gradient and Hessian noise over `Bool`). -/
theorem nsgdHess_convergence_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let F : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let x₀ : E := EuclideanSpace.single 0 1
    let gradF : E → Bool → E := fun x b ↦ if b then x + x₀ else x - x₀
    let hessF : E → Bool → E →L[ℝ] E :=
      fun _ b ↦ if b then (2 : ℝ) • ContinuousLinearMap.id ℝ E else 0
    let μ_ξ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let B_init := Nat.ceil (max 1 (max (((1 : ℝ) / (1 / 2)) ^ ((3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1)))
      (((1 : ℝ) / (1 / 2)) ^ ((3 / 2 : ℝ) / (2 * (3 / 2 : ℝ) - 1)))))
    let E₀ := 2 * (1 : ℝ) / (B_init : ℝ) ^ (((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ))
    ∃ T : ℕ, 0 < T ∧
      let γ := nsgdHessStepsize 1 1 1 1 E₀ (3 / 2) T
      let α := nsgdHessAlpha 1 1 1 1 E₀ (3 / 2) T
      let μ := nsgdHorizonMeasure (Measure.pi fun _ : Fin B_init ↦ μ_ξ) μ_ξ T
      let x := fun m (ω : (Fin B_init → Bool) × (Fin (T + 1) → Bool × Bool × ℝ)) ↦
        nsgdHessIterates gradF hessF x₀ (nsgdHessInitBatch gradF x₀ B_init ω.1) γ α
          (fun k ↦ nsgdQ T k ω) (fun k ↦ nsgdXi T k ω) (fun k ↦ nsgdXiHat T k ω) m
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient F (x t ω)‖ ∂μ ≤ (1 / 2 : ℝ) := by
  intro E F x₀ gradF hessF μ_ξ B_init E₀
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [show x₀ = PiLp.single 2 (0 : Fin 2) (1 : ℝ) from rfl, PiLp.norm_single]
    simp
  have hprob : IsProbabilityMeasure μ_ξ :=
    ⟨by simp only [μ_ξ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div,
      ENNReal.inv_two_add_inv_two]⟩
  have hgrad_F : gradient F = id := funext fun y ↦ by
    have hFeq : F = fun z : E ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0 :=
      funext fun z ↦ by dsimp only [F]; ring
    rw [hFeq]
    exact (TauCeti.gradient_mul_norm_sq_add (1 : ℝ) (0 : ℝ) y).trans (one_smul ℝ y)
  have hhess_F : ∀ x : E, TauCeti.hessianOperator F x = ContinuousLinearMap.id ℝ E := fun x ↦ by
    rw [← TauCeti.fderiv_gradient F x, hgrad_F, fderiv_id]
  have hlow : IsLowerBoundedBy F 0 := fun x ↦ div_nonneg (sq_nonneg _) (by norm_num)
  have hL : HasLipschitzGradObj 1 F := by
    rw [hasLipschitzGradObj_iff, hgrad_F]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hG : HasGradBoundedCentralMoment F gradF μ_ξ (3 / 2) 1 := by
    refine ⟨by norm_num, by norm_num, by norm_num, hprob, fun x ↦
      ⟨integrable_twoPointBool _, ?_, integrable_twoPointBool _, ?_⟩⟩
    · rw [integral_twoPointBool]; simp only [gradF, ↓reduceIte, Bool.false_eq_true, hgrad_F, id_eq]
      rw [smul_add, smul_sub]
      module
    · rw [integral_twoPointBool]
      simp only [gradF, ↓reduceIte, Bool.false_eq_true, hgrad_F, id_eq, add_sub_cancel_left,
        sub_sub_cancel_left, norm_neg, hx₀_norm, Real.one_rpow, smul_eq_mul]
      norm_num
  have hH : HasHessBoundedCentralMoment F hessF μ_ξ (3 / 2) 1 := by
    refine ⟨by norm_num, by norm_num, by norm_num, hprob, hL.differentiable,
      by rw [hgrad_F]; exact differentiable_id, fun x ↦
      ⟨integrable_twoPointBool _, ?_, integrable_twoPointBool _, ?_⟩⟩
    · rw [integral_twoPointBool, hhess_F x]
      simp only [hessF, ↓reduceIte, Bool.false_eq_true, smul_zero, add_zero, smul_smul]
      norm_num
    · rw [integral_twoPointBool, hhess_F x]
      have hsub1 : (2 : ℝ) • ContinuousLinearMap.id ℝ E - ContinuousLinearMap.id ℝ E =
          ContinuousLinearMap.id ℝ E := by rw [two_smul, add_sub_cancel_right]
      have hsub0 : (0 : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E =
          -ContinuousLinearMap.id ℝ E := zero_sub _
      have hid_norm : ‖ContinuousLinearMap.id ℝ E‖ = 1 := ContinuousLinearMap.norm_id
      simp only [hessF, ↓reduceIte, Bool.false_eq_true, hsub1, hsub0, norm_neg, hid_norm,
        Real.one_rpow, smul_eq_mul]
      norm_num
  have hgrad_sm : StronglyMeasurable (Function.uncurry gradF) := by
    have heq : Function.uncurry gradF =
        fun p : E × Bool ↦ if p.2 = true then p.1 + x₀ else p.1 - x₀ :=
      funext fun ⟨x, b⟩ ↦ by cases b <;> rfl
    rw [heq]
    exact StronglyMeasurable.ite (measurableSet_eq.preimage measurable_snd)
      (continuous_fst.add continuous_const).stronglyMeasurable
      (continuous_fst.sub continuous_const).stronglyMeasurable
  have hhess_sm : StronglyMeasurable (Function.uncurry hessF) := by
    have heq : Function.uncurry hessF =
        fun p : E × Bool ↦
          if p.2 = true then (2 : ℝ) • ContinuousLinearMap.id ℝ E else 0 :=
      funext fun ⟨x, b⟩ ↦ by cases b <;> rfl
    rw [heq]
    exact StronglyMeasurable.ite (measurableSet_eq.preimage measurable_snd)
      stronglyMeasurable_const stronglyMeasurable_const
  have hΔ : F x₀ - 0 ≤ 1 := by simp [F, hx₀_norm]; norm_num
  obtain ⟨T, hT, _, hconv⟩ :=
    nsgdHess_convergence_rate hlow hL hG hH hgrad_sm hhess_sm x₀ hΔ (by norm_num : (0 : ℝ) < 1 / 2)
  exact ⟨T, hT, hconv⟩

end MainConvergence

end Papers.arxiv_2510_10690

end
