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

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2510_10690.Defs

import PaperLib.Probability.Martingale.VectorVonBahr
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Stochastic Setup, Descent Lemma, and Error Bound for `NSGDHess` (`arXiv:2510.10690`)

Foundational inequalities and canonical finite-horizon product-measure realization for Algorithm 1
(`NSGDHess`): the deterministic descent lemma (`lem:descent_lemma`), segment fundamental
theorem of calculus (`eq:expectation_of_hv`) and $p$-th moment bound for Hessian interpolation
error, and the martingale-difference momentum error bound (`lem:dev_bound`).

## Main declarations

- **Descent lemma** (`lem:descent_lemma`, `main.tex:1236-1261`):
  `norm_grad_add_sub_le_of_normalized_step`, `nsgdHess_descent_lemma`,
  `nsgdHess_sum_norm_grad_le`.
- **Segment FTC & Hessian interpolation error** (`main.tex:586-591, 1272-1278`):
  `gradient_sub_gradient_eq_integral_hessianOperator`, `nsgdHessInterpError`,
  `integrable_norm_nsgdHessInterpError_rpow`, `integrable_nsgdHessInterpError`,
  `integral_nsgdHessInterpError_eq_zero`, `integral_norm_nsgdHessInterpError_rpow_le`.
- **Stochastic realization & error recursion** (`lem:dev_bound`, `main.tex:1264-1321`):
  `nsgdStepMeasure`, `nsgdPathMeasure`, `nsgdHorizonMeasure`, `nsgdFiltration`,
  `nsgdHessMomentum_sub_gradient_eq`, `nsgdHess_error_bound_and_integrable`,
  `nsgdHess_error_bound`.

## Source correspondence

- Lemma `\label{lem:descent_lemma}` (`main.tex:1236-1261`): `nsgdHess_descent_lemma`.
- Equation `\label{eq:expectation_of_hv}` (`main.tex:586-591`):
  `gradient_sub_gradient_eq_integral_hessianOperator`.
- Lemma `\label{lem:dev_bound}` (`main.tex:1264-1321`): `nsgdHess_error_bound`.

## Formalization Notes

- In `main.tex:1306`, the factor `\alpha` inside the norm is a typographical slip omitted in
  `main.tex:1307`; our proof follows the sound bound in `main.tex:1307-1309`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_10690

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### Descent Lemma for Normalized Updates -/

section DescentLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Reusable single-step descent inequality for any normalized update `x - γ • normalizeVec g`
on an `L`-smooth objective (`0 ≤ γ`), handling `g = 0` via `normalizeVec_zero`. -/
theorem norm_grad_add_sub_le_of_normalized_step {F : E → ℝ} {L γ : ℝ}
    (hL : HasLipschitzGradObj L F) (hγ : 0 ≤ γ) (x g : E) :
    γ * ‖gradient F x‖ + F (x - γ • normalizeVec g) ≤
      F x + 2 * γ * ‖g - gradient F x‖ + γ ^ 2 * L / 2 := by
  have happly := hL.apply_le x (x - γ • normalizeVec g)
  have hdisp : x - γ • normalizeVec g - x = -(γ • normalizeVec g) := by abel
  rw [hdisp, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hγ] at happly
  have hquad : L / 2 * (γ * ‖normalizeVec g‖) ^ 2 ≤ γ ^ 2 * L / 2 := by
    have hsq : (γ * ‖normalizeVec g‖) ^ 2 ≤ γ ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg γ)
        (sq_le_one_iff₀ (norm_nonneg _) |>.mpr (norm_normalizeVec_le_one g))
    nlinarith [hL.nonneg]
  have hsplit : ⟪gradient F x, normalizeVec g⟫_ℝ =
      ‖g‖ + ⟪gradient F x - g, normalizeVec g⟫_ℝ := by
    conv_lhs => rw [show gradient F x = g + (gradient F x - g) by abel]
    rw [inner_add_left, inner_normalizeVec_right]
  have hcs : |⟪gradient F x - g, normalizeVec g⟫_ℝ| ≤ ‖g - gradient F x‖ := by
    calc |⟪gradient F x - g, normalizeVec g⟫_ℝ|
        ≤ ‖gradient F x - g‖ * ‖normalizeVec g‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖gradient F x - g‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_normalizeVec_le_one g) (norm_nonneg _)
      _ = ‖g - gradient F x‖ := by rw [mul_one, norm_sub_rev]
  have htri : ‖gradient F x‖ ≤ ‖g‖ + ‖g - gradient F x‖ := by
    calc ‖gradient F x‖ = ‖g + (gradient F x - g)‖ := by congr 1; abel
      _ ≤ ‖g‖ + ‖gradient F x - g‖ := norm_add_le _ _
      _ = ‖g‖ + ‖g - gradient F x‖ := by rw [norm_sub_rev]
  have hlin : -γ * ⟪gradient F x, normalizeVec g⟫_ℝ ≤
      -(γ * ‖gradient F x‖) + 2 * γ * ‖g - gradient F x‖ := by
    rw [hsplit]
    have h1 : -⟪gradient F x - g, normalizeVec g⟫_ℝ ≤ ‖g - gradient F x‖ :=
      (neg_le_abs _).trans hcs
    nlinarith [mul_le_mul_of_nonneg_left h1 hγ, mul_le_mul_of_nonneg_left htri hγ]
  linarith

/-- Descent lemma for `NSGDHess` (`\label{lem:descent_lemma}`, `main.tex:1236-1243`). -/
theorem nsgdHess_descent_lemma {Ξ : Type*} {F : E → ℝ} {L γ : ℝ} (F_star : ℝ)
    (hL : HasLipschitzGradObj L F) (hγ : 0 ≤ γ) (gradF : E → Ξ → E)
    (hessF : E → Ξ → E →L[ℝ] E) (x₀ g₀ : E) (α : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ)
    (T : ℕ) :
    let x := nsgdHessIterates gradF hessF x₀ g₀ γ α q ξ ξ_hat
    let g := nsgdHessMomentum gradF hessF x₀ g₀ γ α q ξ ξ_hat
    γ * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ + (F (x T) - F_star) ≤
      (F x₀ - F_star) + 2 * γ * ∑ t ∈ Finset.range T, ‖g t - gradient F (x t)‖ +
        γ ^ 2 * L * (T : ℝ) / 2 := by
  intro x g
  induction T with
  | zero => simp [x, nsgdHessIterates_zero]
  | succ k ih =>
    have hstep := norm_grad_add_sub_le_of_normalized_step hL hγ (x k) (g k)
    have hsucc : x (k + 1) = x k - γ • normalizeVec (g k) :=
      nsgdHessIterates_succ gradF hessF x₀ g₀ γ α q ξ ξ_hat k
    rw [← hsucc] at hstep
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
    linarith

/-- Summed gradient-norm upper bound obtained from `nsgdHess_descent_lemma` and
`IsLowerBoundedBy F F_star`. -/
theorem nsgdHess_sum_norm_grad_le {Ξ : Type*} {F : E → ℝ} {L F_star γ : ℝ}
    (hlow : IsLowerBoundedBy F F_star) (hL : HasLipschitzGradObj L F) (hγ : 0 ≤ γ)
    (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (x₀ g₀ : E) (α : ℝ) (q : ℕ → ℝ)
    (ξ ξ_hat : ℕ → Ξ) (T : ℕ) :
    let x := nsgdHessIterates gradF hessF x₀ g₀ γ α q ξ ξ_hat
    let g := nsgdHessMomentum gradF hessF x₀ g₀ γ α q ξ ξ_hat
    γ * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ ≤
      (F x₀ - F_star) + 2 * γ * ∑ t ∈ Finset.range T, ‖g t - gradient F (x t)‖ +
        γ ^ 2 * L * (T : ℝ) / 2 := by
  intro x g
  have hdec := nsgdHess_descent_lemma F_star hL hγ gradF hessF x₀ g₀ α q ξ ξ_hat T
  have hnn : 0 ≤ F (x T) - F_star := sub_nonneg.mpr (hlow (x T))
  linarith

end DescentLemma

/-! ### Segment Fundamental Theorem of Calculus and Hessian Interpolation Moments -/

section SegmentFTCAndHessianMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma segment_hessian_deriv_and_integrable {F : E → ℝ} {L : ℝ}
    (hL : HasLipschitzGradObj L F) (hdiff : Differentiable ℝ (gradient F)) (x₁ x₀ : E) :
    (∀ q : ℝ, HasDerivAt (fun s ↦ gradient F (s • x₁ + (1 - s) • x₀))
        (TauCeti.hessianOperator F (q • x₁ + (1 - q) • x₀) (x₁ - x₀)) q) ∧
      IntervalIntegrable
        (fun q ↦ TauCeti.hessianOperator F (q • x₁ + (1 - q) • x₀) (x₁ - x₀)) volume 0 1 := by
  let γ : ℝ → E := fun q ↦ q • x₁ + (1 - q) • x₀
  let φ : ℝ → E := fun q ↦ gradient F (γ q)
  have hγ : ∀ q : ℝ, HasDerivAt γ (x₁ - x₀) q := fun q ↦ by
    have h1 := (hasDerivAt_id' q).smul_const x₁
    have h2 := ((hasDerivAt_id' q).const_sub (1 : ℝ)).smul_const x₀
    convert h1.add h2 using 1
    simp only [one_smul, neg_smul, sub_eq_add_neg]
  have hφ : ∀ q : ℝ, HasDerivAt φ (TauCeti.hessianOperator F (γ q) (x₁ - x₀)) q := fun q ↦ by
    have hf : HasFDerivAt (gradient F) (TauCeti.hessianOperator F (γ q)) (γ q) := by
      rw [← TauCeti.fderiv_gradient F (γ q)]; exact (hdiff (γ q)).hasFDerivAt
    exact hf.comp_hasDerivAt q (hγ q)
  have hderiv : (fun q ↦ TauCeti.hessianOperator F (γ q) (x₁ - x₀)) = deriv φ :=
    funext fun q ↦ (hφ q).deriv.symm
  refine ⟨hφ, IntervalIntegrable.mono_fun'
    (intervalIntegrable_const (c := L * ‖x₁ - x₀‖))
    ((hderiv ▸ stronglyMeasurable_deriv φ).aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)⟩
  exact ((TauCeti.hessianOperator F (γ q)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hL.norm_hessianOperator_le (γ q)) (norm_nonneg _))

/-- Fundamental theorem of calculus along `[x_prev, x_curr]` (`main.tex:589-590`). -/
theorem gradient_sub_gradient_eq_integral_hessianOperator {F : E → ℝ} {L : ℝ}
    (hL : HasLipschitzGradObj L F) (hdiff : Differentiable ℝ (gradient F))
    (x_curr x_prev : E) :
    gradient F x_curr - gradient F x_prev =
      ∫ q in (0 : ℝ)..1,
        TauCeti.hessianOperator F (q • x_curr + (1 - q) • x_prev) (x_curr - x_prev) := by
  have ⟨hφ, hint⟩ := segment_hessian_deriv_and_integrable hL hdiff x_curr x_prev
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hφ q) hint
  simpa using hftc.symm

/-- Stochastic Hessian interpolation error `S_hat` between `x_prev` and `x_curr`
(`main.tex:1272`):
`hessF (q • x_curr + (1 - q) • x_prev) ξ_hat (x_curr - x_prev) - (∇ F x_curr - ∇ F x_prev)`. -/
def nsgdHessInterpError {Ξ : Type*} (F : E → ℝ) (hessF : E → Ξ → E →L[ℝ] E)
    (x_curr x_prev : E) (q : ℝ) (ξ_hat : Ξ) : E :=
  hessF (q • x_curr + (1 - q) • x_prev) ξ_hat (x_curr - x_prev) -
    (gradient F x_curr - gradient F x_prev)

theorem nsgdHessInterpError_def {Ξ : Type*} (F : E → ℝ) (hessF : E → Ξ → E →L[ℝ] E)
    (x_curr x_prev : E) (q : ℝ) (ξ_hat : Ξ) :
    nsgdHessInterpError F hessF x_curr x_prev q ξ_hat =
      hessF (q • x_curr + (1 - q) • x_prev) ξ_hat (x_curr - x_prev) -
        (gradient F x_curr - gradient F x_prev) := by rfl

private lemma three_add_rpow_le {p a b c : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ p ≤ 3 * (a ^ p + b ^ p + c ^ p) := by
  let z : Fin 3 → ℝ := ![a, b, c]
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 3))
    (fun _ ↦ (1 / 3 : ℝ)) z (fun _ _ ↦ by norm_num) (by norm_num)
    (fun i _ ↦ by fin_cases i <;> simp [z, ha, hb, hc]) hp₁
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, z] at hmean
  rw [show 1 / 3 * a + 1 / 3 * b + 1 / 3 * c = (a + b + c) / 3 by ring,
    show 1 / 3 * a ^ p + 1 / 3 * b ^ p + 1 / 3 * c ^ p = (a ^ p + b ^ p + c ^ p) / 3 by ring,
    Real.div_rpow (by linarith) (by norm_num)] at hmean
  have h3p : (0 : ℝ) < (3 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hmul := mul_le_mul_of_nonneg_left hmean h3p.le
  rw [mul_div_cancel₀ _ h3p.ne', ← mul_div_assoc, mul_div_right_comm,
    show (3 : ℝ) ^ p / 3 = (3 : ℝ) ^ (p - 1) by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]] at hmul
  have h3le : (3 : ℝ) ^ (p - 1) ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 3)
  exact hmul.trans (mul_le_mul_of_nonneg_right h3le (by positivity))

private lemma two_add_rpow_le {p a b : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ p ≤ 2 * (a ^ p + b ^ p) := by
  let z : Fin 2 → ℝ := ![a, b]
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    (fun _ ↦ (1 / 2 : ℝ)) z (fun _ _ ↦ by norm_num) (by norm_num)
    (fun i _ ↦ by fin_cases i <;> simp [z, ha, hb]) hp₁
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, z] at hmean
  rw [show 1 / 2 * a + 1 / 2 * b = (a + b) / 2 by ring,
    show 1 / 2 * a ^ p + 1 / 2 * b ^ p = (a ^ p + b ^ p) / 2 by ring,
    Real.div_rpow (by linarith) (by norm_num)] at hmean
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have hmul := mul_le_mul_of_nonneg_left hmean h2p.le
  rw [mul_div_cancel₀ _ h2p.ne', ← mul_div_assoc, mul_div_right_comm,
    show (2 : ℝ) ^ p / 2 = (2 : ℝ) ^ (p - 1) by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]] at hmul
  have h2le : (2 : ℝ) ^ (p - 1) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
  exact hmul.trans (mul_le_mul_of_nonneg_right h2le (by positivity))

private lemma stronglyMeasurable_nsgdHessInterpError {Ξ : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace E] [BorelSpace E] (F : E → ℝ) {hessF : E → Ξ → E →L[ℝ] E}
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF)) (x₁ x₀ : E) :
    StronglyMeasurable (fun p : Ξ × ℝ ↦ nsgdHessInterpError F hessF x₁ x₀ p.2 p.1) := by
  have hseg : Measurable (fun q : ℝ ↦ q • x₁ + (1 - q) • x₀) :=
    ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)).measurable
  have hop := hhess_sm.comp_measurable ((hseg.comp measurable_snd).prodMk measurable_fst)
  have heval : Continuous (fun T : E →L[ℝ] E ↦ T (x₁ - x₀)) :=
    (ContinuousLinearMap.apply ℝ E (x₁ - x₀)).continuous
  simp_rw [nsgdHessInterpError_def]
  exact (heval.comp_stronglyMeasurable hop).sub stronglyMeasurable_const

private lemma norm_nsgdHessInterpError_rpow_le {Ξ : Type*} {F : E → ℝ} {L p : ℝ}
    (hL : HasLipschitzGradObj L F) (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (hessF : E → Ξ → E →L[ℝ] E) (x₁ x₀ : E) (q : ℝ) (ξ_hat : Ξ) :
    ‖nsgdHessInterpError F hessF x₁ x₀ q ξ_hat‖ ^ p ≤
      3 * ‖x₁ - x₀‖ ^ p *
          ‖hessF (q • x₁ + (1 - q) • x₀) ξ_hat -
            TauCeti.hessianOperator F (q • x₁ + (1 - q) • x₀)‖ ^ p +
        6 * L ^ p * ‖x₁ - x₀‖ ^ p := by
  let z := q • x₁ + (1 - q) • x₀
  let v := x₁ - x₀
  have hnorm : ‖nsgdHessInterpError F hessF x₁ x₀ q ξ_hat‖ ≤
      ‖hessF z ξ_hat - TauCeti.hessianOperator F z‖ * ‖v‖ + L * ‖v‖ + L * ‖v‖ := by
    rw [nsgdHessInterpError_def, show hessF z ξ_hat v - (gradient F x₁ - gradient F x₀) =
        (hessF z ξ_hat - TauCeti.hessianOperator F z) v +
          TauCeti.hessianOperator F z v - (gradient F x₁ - gradient F x₀) by simp [z, v]]
    have h1 := ContinuousLinearMap.le_opNorm (hessF z ξ_hat - TauCeti.hessianOperator F z) v
    have h2 : ‖TauCeti.hessianOperator F z v‖ ≤ L * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hL.norm_hessianOperator_le z) (norm_nonneg v))
    have h3 : ‖gradient F x₁ - gradient F x₀‖ ≤ L * ‖v‖ := hL.lipschitz x₁ x₀
    linarith [norm_sub_le ((hessF z ξ_hat - TauCeti.hessianOperator F z) v +
        TauCeti.hessianOperator F z v) (gradient F x₁ - gradient F x₀),
      norm_add_le ((hessF z ξ_hat - TauCeti.hessianOperator F z) v)
        (TauCeti.hessianOperator F z v)]
  have hpow := (Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)).trans
    (three_add_rpow_le hp₁ hp₂ (by positivity) (mul_nonneg hL.nonneg (norm_nonneg v))
      (mul_nonneg hL.nonneg (norm_nonneg v)))
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg v),
    Real.mul_rpow hL.nonneg (norm_nonneg v)] at hpow
  linarith

private lemma nsgdHessInterpError_rpow_slice {Ξ : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace E] [BorelSpace E] {F : E → ℝ} {L p σ_h : ℝ}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hL : HasLipschitzGradObj L F) (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF)) (x₁ x₀ : E) (q : ℝ) :
    Integrable (fun ξ_hat : Ξ ↦ ‖nsgdHessInterpError F hessF x₁ x₀ q ξ_hat‖ ^ p) μ_ξ ∧
      ∫ ξ_hat, ‖nsgdHessInterpError F hessF x₁ x₀ q ξ_hat‖ ^ p ∂μ_ξ ≤
        (6 * L ^ p + 3 * σ_h ^ p) * ‖x₁ - x₀‖ ^ p := by
  have ⟨hp₁, hp₂, _, hprob, _, _, hmom⟩ := hH
  have hsm : StronglyMeasurable (fun ξ_hat ↦ ‖nsgdHessInterpError F hessF x₁ x₀ q ξ_hat‖ ^ p) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_stronglyMeasurable
      ((stronglyMeasurable_nsgdHessInterpError F hhess_sm x₁ x₀).comp_measurable
        (measurable_id.prodMk measurable_const)).norm
  let z := q • x₁ + (1 - q) • x₀
  have hdom : Integrable (fun ξ_hat : Ξ ↦
      3 * ‖x₁ - x₀‖ ^ p * ‖hessF z ξ_hat - TauCeti.hessianOperator F z‖ ^ p +
        6 * L ^ p * ‖x₁ - x₀‖ ^ p) μ_ξ :=
    (((hmom z).2.2.1).const_mul _).add (integrable_const _)
  have hint : Integrable (fun ξ_hat ↦ ‖nsgdHessInterpError F hessF x₁ x₀ q ξ_hat‖ ^ p) μ_ξ :=
    hdom.mono' hsm.aestronglyMeasurable (ae_of_all _ fun ξ_hat ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact norm_nsgdHessInterpError_rpow_le hL hp₁.le hp₂ hessF x₁ x₀ q ξ_hat)
  have hle := integral_mono hint hdom
    (fun ξ_hat ↦ norm_nsgdHessInterpError_rpow_le hL hp₁.le hp₂ hessF x₁ x₀ q ξ_hat)
  rw [integral_add (((hmom z).2.2.1).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  have h1 := mul_le_mul_of_nonneg_left (hmom z).2.2.2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg (norm_nonneg (x₁ - x₀)) p))
  refine ⟨hint, ?_⟩
  calc ∫ ξ_hat, ‖nsgdHessInterpError F hessF x₁ x₀ q ξ_hat‖ ^ p ∂μ_ξ
      ≤ 3 * ‖x₁ - x₀‖ ^ p * ∫ a, ‖hessF z a - TauCeti.hessianOperator F z‖ ^ p ∂μ_ξ +
          6 * L ^ p * ‖x₁ - x₀‖ ^ p := hle
    _ ≤ 3 * ‖x₁ - x₀‖ ^ p * σ_h ^ p + 6 * L ^ p * ‖x₁ - x₀‖ ^ p := by linarith
    _ = (6 * L ^ p + 3 * σ_h ^ p) * ‖x₁ - x₀‖ ^ p := by ring

/-- Product-measure `p`-th moment integrability for `nsgdHessInterpError` over `Ξ × ℝ`
(`main.tex:1273-1278`). -/
theorem integrable_norm_nsgdHessInterpError_rpow {Ξ : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace E] [BorelSpace E] {F : E → ℝ} {L p σ_h : ℝ}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hL : HasLipschitzGradObj L F) (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF)) (x_curr x_prev : E) :
    Integrable
      (fun r : Ξ × ℝ ↦ ‖nsgdHessInterpError F hessF x_curr x_prev r.2 r.1‖ ^ p)
      (μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1)) := by
  have ⟨hp₁, _, _, hprob, _, _, _⟩ := hH
  have hsm_pow : StronglyMeasurable
      (fun r : Ξ × ℝ ↦ ‖nsgdHessInterpError F hessF x_curr x_prev r.2 r.1‖ ^ p) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_stronglyMeasurable
      (stronglyMeasurable_nsgdHessInterpError F hhess_sm x_curr x_prev).norm
  rw [integrable_prod_iff' hsm_pow.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun q ↦ (nsgdHessInterpError_rpow_slice hL hH hhess_sm x_curr x_prev q).1,
    (integrable_const ((6 * L ^ p + 3 * σ_h ^ p) * ‖x_curr - x_prev‖ ^ p)).mono'
      (hsm_pow.norm.integral_prod_left' (μ := μ_ξ)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)⟩
  simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  exact (nsgdHessInterpError_rpow_slice hL hH hhess_sm x_curr x_prev q).2

/-- Integrability of `nsgdHessInterpError` over `μ_ξ.prod (uniformMeasure 0 1)`. -/
theorem integrable_nsgdHessInterpError {Ξ : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace E] [BorelSpace E] {F : E → ℝ} {L p σ_h : ℝ}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hL : HasLipschitzGradObj L F) (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF)) (x_curr x_prev : E) :
    Integrable (fun r : Ξ × ℝ ↦ nsgdHessInterpError F hessF x_curr x_prev r.2 r.1)
      (μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1)) := by
  have ⟨hp₁, _, _, _, _, _, _⟩ := hH
  have hsm := stronglyMeasurable_nsgdHessInterpError F hhess_sm x_curr x_prev
  have hrpow := integrable_norm_nsgdHessInterpError_rpow hL hH hhess_sm x_curr x_prev
  refine ((integrable_const (1 : ℝ)).add hrpow).mono' hsm.aestronglyMeasurable
    (ae_of_all _ fun r ↦ ?_)
  dsimp only [Pi.add_apply]
  by_cases h1 : ‖nsgdHessInterpError F hessF x_curr x_prev r.2 r.1‖ ≤ 1
  · linarith [Real.rpow_nonneg
      (norm_nonneg (nsgdHessInterpError F hessF x_curr x_prev r.2 r.1)) p]
  · have hle := (Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hp₁.le :
        ‖nsgdHessInterpError F hessF x_curr x_prev r.2 r.1‖ ^ (1 : ℝ) ≤
          ‖nsgdHessInterpError F hessF x_curr x_prev r.2 r.1‖ ^ p)
    linarith

/-- Unbiasedness of `nsgdHessInterpError`: its product-measure expectation over `(ξ_hat, q)` is
`0` (`main.tex:586-591, 1272`). -/
theorem integral_nsgdHessInterpError_eq_zero {Ξ : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace E] [BorelSpace E] {F : E → ℝ} {L p σ_h : ℝ}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hL : HasLipschitzGradObj L F) (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF)) (x_curr x_prev : E) :
    ∫ r : Ξ × ℝ, nsgdHessInterpError F hessF x_curr x_prev r.2 r.1
        ∂(μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1)) = 0 := by
  have ⟨_, _, _, hprob, _, hdiff, hmom⟩ := hH
  have hint := integrable_nsgdHessInterpError hL hH hhess_sm x_curr x_prev
  rw [integral_prod_symm _ hint]
  have hinner : ∀ q : ℝ,
      ∫ ξ_hat, nsgdHessInterpError F hessF x_curr x_prev q ξ_hat ∂μ_ξ =
        TauCeti.hessianOperator F (q • x_curr + (1 - q) • x_prev) (x_curr - x_prev) -
          (gradient F x_curr - gradient F x_prev) := fun q ↦ by
    let z := q • x_curr + (1 - q) • x_prev
    have happ_int : Integrable (fun ξ_hat ↦ hessF z ξ_hat (x_curr - x_prev)) μ_ξ :=
      (ContinuousLinearMap.apply ℝ E (x_curr - x_prev)).integrable_comp (hmom z).1
    simp_rw [nsgdHessInterpError_def]
    rw [integral_sub happ_int (integrable_const _), integral_const, probReal_univ, one_smul,
      ← ContinuousLinearMap.integral_apply (hmom z).1 (x_curr - x_prev), (hmom z).2.1]
  simp_rw [hinner]
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1), sub_zero, inv_one,
    one_smul, intervalIntegral.integral_sub
      (segment_hessian_deriv_and_integrable hL hdiff x_curr x_prev).2 intervalIntegrable_const,
    ← gradient_sub_gradient_eq_integral_hessianOperator hL hdiff x_curr x_prev,
    intervalIntegral.integral_const, sub_zero, one_smul, sub_self]

/-- Unconditional `p`-th moment bound for `nsgdHessInterpError`:
`𝔼[‖S_hat‖ ^ p] ≤ (6 * L ^ p + 3 * σ_h ^ p) * ‖x_curr - x_prev‖ ^ p` (`main.tex:1273-1278`). -/
theorem integral_norm_nsgdHessInterpError_rpow_le {Ξ : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace E] [BorelSpace E] {F : E → ℝ} {L p σ_h : ℝ}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hL : HasLipschitzGradObj L F) (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF)) (x_curr x_prev : E) :
    ∫ r : Ξ × ℝ, ‖nsgdHessInterpError F hessF x_curr x_prev r.2 r.1‖ ^ p
        ∂(μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1)) ≤
      (6 * L ^ p + 3 * σ_h ^ p) * ‖x_curr - x_prev‖ ^ p := by
  have ⟨_, _, _, hprob, _, _, _⟩ := hH
  have hint := integrable_norm_nsgdHessInterpError_rpow hL hH hhess_sm x_curr x_prev
  rw [integral_prod_symm _ hint]
  let C : ℝ := (6 * L ^ p + 3 * σ_h ^ p) * ‖x_curr - x_prev‖ ^ p
  calc ∫ q : ℝ, (∫ ξ_hat, ‖nsgdHessInterpError F hessF x_curr x_prev q ξ_hat‖ ^ p ∂μ_ξ)
          ∂(TauCeti.Probability.uniformMeasure 0 1)
      ≤ ∫ _ : ℝ, C ∂(TauCeti.Probability.uniformMeasure 0 1) :=
        integral_mono hint.integral_prod_right (integrable_const C) fun q ↦
          (nsgdHessInterpError_rpow_slice hL hH hhess_sm x_curr x_prev q).2
    _ = C := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

end SegmentFTCAndHessianMoment

/-! ### Stochastic `NSGDHess` Realization, Martingale Decomposition, and `lem:dev_bound` -/

section StochasticRealization

/-- Single-step product probability measure `μ_ξ × μ_ξ × U([0, 1])` on `Ξ × Ξ × ℝ`. -/
def nsgdStepMeasure {Ξ : Type*} [MeasurableSpace Ξ] (μ_ξ : Measure Ξ) :
    Measure (Ξ × Ξ × ℝ) :=
  μ_ξ.prod (μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1))

theorem nsgdStepMeasure_def {Ξ : Type*} [MeasurableSpace Ξ] (μ_ξ : Measure Ξ) :
    nsgdStepMeasure μ_ξ = μ_ξ.prod (μ_ξ.prod (TauCeti.Probability.uniformMeasure 0 1)) := by
  rfl

/-- Finite-horizon product measure on `Fin (T + 1) → Ξ × Ξ × ℝ`. -/
def nsgdPathMeasure {Ξ : Type*} [MeasurableSpace Ξ] (μ_ξ : Measure Ξ) (T : ℕ) :
    Measure (Fin (T + 1) → Ξ × Ξ × ℝ) :=
  Measure.pi fun _ ↦ nsgdStepMeasure μ_ξ

theorem nsgdPathMeasure_def {Ξ : Type*} [MeasurableSpace Ξ] (μ_ξ : Measure Ξ) (T : ℕ) :
    nsgdPathMeasure μ_ξ T = Measure.pi fun _ ↦ nsgdStepMeasure μ_ξ := by rfl

/-- Joint product probability measure on `Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)` combining initial
randomness `μ₀` (for `g₀`) and finite-horizon trajectory noise `nsgdPathMeasure μ_ξ T`. -/
def nsgdHorizonMeasure {Ω₀ Ξ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ξ]
    (μ₀ : Measure Ω₀) (μ_ξ : Measure Ξ) (T : ℕ) :
    Measure (Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) :=
  μ₀.prod (nsgdPathMeasure μ_ξ T)

theorem nsgdHorizonMeasure_def {Ω₀ Ξ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ξ]
    (μ₀ : Measure Ω₀) (μ_ξ : Measure Ξ) (T : ℕ) :
    nsgdHorizonMeasure μ₀ μ_ξ T = μ₀.prod (nsgdPathMeasure μ_ξ T) := by rfl

theorem isProbabilityMeasure_nsgdStepMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    (μ_ξ : Measure Ξ) [IsProbabilityMeasure μ_ξ] :
    IsProbabilityMeasure (nsgdStepMeasure μ_ξ) := by
  rw [nsgdStepMeasure_def]; infer_instance

theorem isProbabilityMeasure_nsgdPathMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    (μ_ξ : Measure Ξ) [IsProbabilityMeasure μ_ξ] (T : ℕ) :
    IsProbabilityMeasure (nsgdPathMeasure μ_ξ T) := by
  have := isProbabilityMeasure_nsgdStepMeasure μ_ξ
  rw [nsgdPathMeasure_def]; infer_instance

theorem isProbabilityMeasure_nsgdHorizonMeasure {Ω₀ Ξ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ξ] (μ₀ : Measure Ω₀) (μ_ξ : Measure Ξ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ_ξ] (T : ℕ) :
    IsProbabilityMeasure (nsgdHorizonMeasure μ₀ μ_ξ T) := by
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  rw [nsgdHorizonMeasure_def]; infer_instance

private def nsgdStepAt {Ξ : Type*} (T k : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : Ξ × Ξ × ℝ :=
  if h : k < T + 1 then ω ⟨k, h⟩ else ω ⟨0, Nat.zero_lt_succ T⟩

/-- Gradient sample `ξ_k` extracted from path noise `ω : Fin (T + 1) → Ξ × Ξ × ℝ`. -/
def nsgdPathXi {Ξ : Type*} (T k : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : Ξ :=
  (nsgdStepAt T k ω).1

/-- Hessian sample `ξ_hat_k` extracted from path noise `ω : Fin (T + 1) → Ξ × Ξ × ℝ`. -/
def nsgdPathXiHat {Ξ : Type*} (T k : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : Ξ :=
  (nsgdStepAt T k ω).2.1

/-- Interpolation parameter `q_k ∈ [0, 1]` extracted from path noise
`ω : Fin (T + 1) → Ξ × Ξ × ℝ`. -/
def nsgdPathQ {Ξ : Type*} (T k : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : ℝ :=
  (nsgdStepAt T k ω).2.2

theorem nsgdPathXi_def {Ξ : Type*} (T k : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) :
    nsgdPathXi T k ω = (if h : k < T + 1 then ω ⟨k, h⟩ else ω ⟨0, Nat.zero_lt_succ T⟩).1 := by
  rfl

theorem nsgdPathXiHat_def {Ξ : Type*} (T k : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) :
    nsgdPathXiHat T k ω =
      (if h : k < T + 1 then ω ⟨k, h⟩ else ω ⟨0, Nat.zero_lt_succ T⟩).2.1 := by rfl

theorem nsgdPathQ_def {Ξ : Type*} (T k : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) :
    nsgdPathQ T k ω =
      (if h : k < T + 1 then ω ⟨k, h⟩ else ω ⟨0, Nat.zero_lt_succ T⟩).2.2 := by rfl

/-- Gradient sample `ξ_k` on the joint space `Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)`. -/
def nsgdXi {Ω₀ Ξ : Type*} (T k : ℕ) (ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) : Ξ :=
  nsgdPathXi T k ω.2

/-- Hessian sample `ξ_hat_k` on the joint space `Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)`. -/
def nsgdXiHat {Ω₀ Ξ : Type*} (T k : ℕ) (ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) : Ξ :=
  nsgdPathXiHat T k ω.2

/-- Interpolation parameter `q_k` on the joint space `Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)`. -/
def nsgdQ {Ω₀ Ξ : Type*} (T k : ℕ) (ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) : ℝ :=
  nsgdPathQ T k ω.2

theorem nsgdXi_def {Ω₀ Ξ : Type*} (T k : ℕ) (ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) :
    nsgdXi T k ω = nsgdPathXi T k ω.2 := by rfl

theorem nsgdXiHat_def {Ω₀ Ξ : Type*} (T k : ℕ) (ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) :
    nsgdXiHat T k ω = nsgdPathXiHat T k ω.2 := by rfl

theorem nsgdQ_def {Ω₀ Ξ : Type*} (T k : ℕ) (ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) :
    nsgdQ T k ω = nsgdPathQ T k ω.2 := by rfl

/-- Prefix projection onto `Ω₀` and trajectory steps `k ≤ n`. -/
def nsgdPrefix (Ω₀ Ξ : Type*) (T n : ℕ) (ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) :
    Ω₀ × ({k : Fin (T + 1) // k.val ≤ n} → Ξ × Ξ × ℝ) :=
  (ω.1, fun k ↦ ω.2 k.1)

theorem nsgdPrefix_def (Ω₀ Ξ : Type*) (T n : ℕ) (ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) :
    nsgdPrefix Ω₀ Ξ T n ω = (ω.1, fun k ↦ ω.2 k.1) := by rfl

private lemma measurable_nsgdPrefix (Ω₀ Ξ : Type*) [MeasurableSpace Ω₀] [MeasurableSpace Ξ]
    (T n : ℕ) : Measurable (nsgdPrefix Ω₀ Ξ T n) :=
  measurable_fst.prodMk
    (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k.1).comp measurable_snd)

/-- Natural filtration of `NSGDHess` on `Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)` revealing `ω₀` and
noise coordinates `k ≤ n`. -/
def nsgdFiltration (Ω₀ Ξ : Type*) [MeasurableSpace Ω₀] [MeasurableSpace Ξ] (T : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ))) where
  seq n := MeasurableSpace.comap (nsgdPrefix Ω₀ Ξ T n) inferInstance
  mono' m n hmn := by
    let restrict :
        (Ω₀ × ({k : Fin (T + 1) // k.val ≤ n} → Ξ × Ξ × ℝ)) →
        (Ω₀ × ({k : Fin (T + 1) // k.val ≤ m} → Ξ × Ξ × ℝ)) :=
      fun p ↦ (p.1, fun k ↦ p.2 ⟨k.1, k.2.trans hmn⟩)
    have hm : Measurable restrict :=
      measurable_fst.prodMk
        (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply _).comp measurable_snd)
    have hcomp : nsgdPrefix Ω₀ Ξ T m = restrict ∘ nsgdPrefix Ω₀ Ξ T n := rfl
    dsimp only
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le
  le' n := (measurable_nsgdPrefix Ω₀ Ξ T n).comap_le

theorem nsgdFiltration_apply (Ω₀ Ξ : Type*) [MeasurableSpace Ω₀] [MeasurableSpace Ξ]
    (T n : ℕ) :
    nsgdFiltration Ω₀ Ξ T n = MeasurableSpace.comap (nsgdPrefix Ω₀ Ξ T n) inferInstance := by rfl

/-- Unrolled error recursion for `ê t = g t - ∇ F (x t)` (`main.tex:1281-1287`). -/
theorem nsgdHessMomentum_sub_gradient_eq {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (F : E → ℝ) (gradF : E → Ξ → E)
    (hessF : E → Ξ → E →L[ℝ] E) (x₀ g₀ : E) (γ α : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ)
    (t : ℕ) :
    let x := nsgdHessIterates gradF hessF x₀ g₀ γ α q ξ ξ_hat
    let g := nsgdHessMomentum gradF hessF x₀ g₀ γ α q ξ ξ_hat
    let e := fun m ↦ gradF (x m) (ξ m) - gradient F (x m)
    let S_hat := fun m ↦ nsgdHessInterpError F hessF (x m) (x (m - 1)) (q m) (ξ_hat m)
    g t - gradient F (x t) =
      (1 - α) ^ t • (g₀ - gradient F x₀) +
        ∑ j ∈ Finset.range t, (α * (1 - α) ^ (t - 1 - j)) • e (j + 1) +
        ∑ j ∈ Finset.range t, (1 - α) ^ (t - j) • S_hat (j + 1) := by
  intro x g e S_hat
  induction t with
  | zero => simp [x, g, nsgdHessIterates_zero, nsgdHessMomentum_zero]
  | succ k ih =>
    have hstep : g (k + 1) - gradient F (x (k + 1)) =
        (1 - α) • (g k - gradient F (x k)) + α • e (k + 1) + (1 - α) • S_hat (k + 1) := by
      have hm : g (k + 1) = (1 - α) •
          (g k + hessF (q (k + 1) • x (k + 1) + (1 - q (k + 1)) • x k)
            (ξ_hat (k + 1)) (x (k + 1) - x k)) + α • gradF (x (k + 1)) (ξ (k + 1)) := by
        dsimp only [g, x]; rw [nsgdHessMomentum_succ, nsgdHessMomentumStep_def]
      have hsplit : gradient F (x (k + 1)) =
          α • gradient F (x (k + 1)) + (1 - α) • gradient F (x (k + 1)) := by
        rw [← add_smul, add_sub_cancel, one_smul]
      calc g (k + 1) - gradient F (x (k + 1))
          = (1 - α) • (g k + hessF (q (k + 1) • x (k + 1) + (1 - q (k + 1)) • x k)
                (ξ_hat (k + 1)) (x (k + 1) - x k)) + α • gradF (x (k + 1)) (ξ (k + 1)) -
              (α • gradient F (x (k + 1)) + (1 - α) • gradient F (x (k + 1))) := by
            rw [hm]; conv_lhs => rhs; rw [hsplit]
        _ = _ := by
            simp only [e, S_hat, Nat.add_sub_cancel, nsgdHessInterpError_def, smul_add, smul_sub]
            abel
    have h0 : (1 - α) • (1 - α) ^ k • (g₀ - gradient F x₀) =
        (1 - α) ^ (k + 1) • (g₀ - gradient F x₀) := by rw [smul_smul, pow_succ']
    have he_sum :
        (∑ j ∈ Finset.range k, (1 - α) • (α * (1 - α) ^ (k - 1 - j)) • e (j + 1)) +
          α • e (k + 1) =
          ∑ j ∈ Finset.range (k + 1), (α * (1 - α) ^ (k + 1 - 1 - j)) • e (j + 1) := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [smul_smul, mul_left_comm, ← pow_succ', show (k - 1 - j) + 1 = k - j by omega]
    have hS_sum :
        (∑ j ∈ Finset.range k, (1 - α) • (1 - α) ^ (k - j) • S_hat (j + 1)) +
          (1 - α) • S_hat (k + 1) =
          ∑ j ∈ Finset.range (k + 1), (1 - α) ^ (k + 1 - j) • S_hat (j + 1) := by
      rw [Finset.sum_range_succ, show k + 1 - k = 1 by omega, pow_one]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [smul_smul, ← pow_succ', show (k - j) + 1 = k + 1 - j by omega]
    calc g (k + 1) - gradient F (x (k + 1))
        = (1 - α) • ((1 - α) ^ k • (g₀ - gradient F x₀) +
            ∑ j ∈ Finset.range k, (α * (1 - α) ^ (k - 1 - j)) • e (j + 1) +
            ∑ j ∈ Finset.range k, (1 - α) ^ (k - j) • S_hat (j + 1)) +
          α • e (k + 1) + (1 - α) • S_hat (k + 1) := by rw [hstep, ih]
      _ = (1 - α) ^ (k + 1) • (g₀ - gradient F x₀) +
            ((∑ j ∈ Finset.range k, (1 - α) • (α * (1 - α) ^ (k - 1 - j)) • e (j + 1)) +
              α • e (k + 1)) +
            ((∑ j ∈ Finset.range k, (1 - α) • (1 - α) ^ (k - j) • S_hat (j + 1)) +
              (1 - α) • S_hat (k + 1)) := by
          simp only [smul_add, Finset.smul_sum, h0]; abel
      _ = _ := by rw [he_sum, hS_sum]

section StochasticHelpers

variable {Ω₀ E Ξ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E]

private lemma measurable_nsgdPrefix_fst (T n : ℕ) :
    Measurable[nsgdFiltration Ω₀ Ξ T n] (fun ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ) ↦ ω.1) := by
  rw [show (fun ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ) ↦ ω.1) =
    Prod.fst ∘ nsgdPrefix Ω₀ Ξ T n from rfl]
  exact measurable_fst.comp (comap_measurable (nsgdPrefix Ω₀ Ξ T n))

private lemma measurable_nsgdPathCoord (T n k : ℕ) (hk : k < T + 1) (hkn : k ≤ n) :
    Measurable[nsgdFiltration Ω₀ Ξ T n]
      (fun ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ) ↦ ω.2 ⟨k, hk⟩) := by
  rw [show (fun ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ) ↦ ω.2 ⟨k, hk⟩) =
    (fun p : ({k : Fin (T + 1) // k.val ≤ n} → Ξ × Ξ × ℝ) ↦ p ⟨⟨k, hk⟩, hkn⟩) ∘
      Prod.snd ∘ nsgdPrefix Ω₀ Ξ T n from rfl]
  exact (measurable_pi_apply ⟨⟨k, hk⟩, hkn⟩).comp
    (measurable_snd.comp (comap_measurable (nsgdPrefix Ω₀ Ξ T n)))

private lemma measurable_nsgdQ (T k : ℕ) (hk : k < T + 1) :
    Measurable[nsgdFiltration Ω₀ Ξ T k] (nsgdQ T k) := by
  have heq : (nsgdQ T k : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ) → ℝ) =
      fun ω ↦ (ω.2 ⟨k, hk⟩).2.2 := funext fun ω ↦ by
    simp only [nsgdQ_def, nsgdPathQ_def, dite_eq_left hk]
  rw [heq]
  exact measurable_snd.comp (measurable_snd.comp (measurable_nsgdPathCoord T k k hk le_rfl))

private lemma measurable_nsgdXi (T k : ℕ) (hk : k < T + 1) :
    Measurable[nsgdFiltration Ω₀ Ξ T k] (nsgdXi T k) := by
  have heq : (nsgdXi T k : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ) → Ξ) =
      fun ω ↦ (ω.2 ⟨k, hk⟩).1 := funext fun ω ↦ by
    simp only [nsgdXi_def, nsgdPathXi_def, dite_eq_left hk]
  rw [heq]; exact measurable_fst.comp (measurable_nsgdPathCoord T k k hk le_rfl)

private lemma measurable_nsgdXiHat (T k : ℕ) (hk : k < T + 1) :
    Measurable[nsgdFiltration Ω₀ Ξ T k] (nsgdXiHat T k) := by
  have heq : (nsgdXiHat T k : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ) → Ξ) =
      fun ω ↦ (ω.2 ⟨k, hk⟩).2.1 := funext fun ω ↦ by
    simp only [nsgdXiHat_def, nsgdPathXiHat_def, dite_eq_left hk]
  rw [heq]
  exact measurable_fst.comp (measurable_snd.comp (measurable_nsgdPathCoord T k k hk le_rfl))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of `gradient F` implied by `HasLipschitzGradObj L F`. -/
theorem continuous_gradient_of_lipschitz {F : E → ℝ} {L : ℝ}
    (hL : HasLipschitzGradObj L F) : Continuous (gradient F) :=
  Metric.continuous_iff.mpr fun a ε hε ↦ by
    by_cases hL0 : L = 0
    · refine ⟨1, one_pos, fun b _ ↦ ?_⟩
      have h0 := hL.lipschitz b a; rw [hL0, zero_mul, norm_le_zero_iff] at h0
      simpa [dist_eq_norm, h0] using hε
    · have hLpos : 0 < L := lt_of_le_of_ne hL.nonneg (Ne.symm hL0)
      refine ⟨ε / L, div_pos hε hLpos, fun b hb ↦ ?_⟩
      rw [dist_eq_norm] at hb
      calc dist (gradient F b) (gradient F a) = ‖gradient F b - gradient F a‖ := dist_eq_norm _ _
        _ ≤ L * ‖b - a‖ := hL.lipschitz b a
        _ < L * (ε / L) := mul_lt_mul_of_pos_left hb hLpos
        _ = ε := mul_div_cancel₀ _ hLpos.ne'

omit [CompleteSpace E] in
/-- Adaptedness of `NSGDHess` iterates and momentum to `nsgdFiltration`. -/
theorem stronglyMeasurable_nsgdHessTrajectory_step
    (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) {g₀ : Ω₀ → E} (hg₀_sm : StronglyMeasurable g₀) (γ α : ℝ) (T : ℕ) :
    ∀ t ≤ T,
      StronglyMeasurable[nsgdFiltration Ω₀ Ξ T (t - 1)]
        (fun ω ↦ nsgdHessIterates gradF hessF x₀ (g₀ ω.1) γ α
          (fun k ↦ nsgdQ T k ω) (fun k ↦ nsgdXi T k ω) (fun k ↦ nsgdXiHat T k ω) t) ∧
      StronglyMeasurable[nsgdFiltration Ω₀ Ξ T t]
        (fun ω ↦ nsgdHessMomentum gradF hessF x₀ (g₀ ω.1) γ α
          (fun k ↦ nsgdQ T k ω) (fun k ↦ nsgdXi T k ω) (fun k ↦ nsgdXiHat T k ω) t) := by
  intro t ht
  let ℱ := nsgdFiltration Ω₀ Ξ T
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [nsgdHessIterates_zero]; exact stronglyMeasurable_const
    · simp only [nsgdHessMomentum_zero]
      exact hg₀_sm.comp_measurable (measurable_nsgdPrefix_fst T 0)
  | succ k ih =>
    obtain ⟨hxk, hgk⟩ := ih (Nat.le_of_succ_le ht)
    have hxk_k := hxk.mono (ℱ.mono (Nat.sub_le k 1))
    have hnorm_g : StronglyMeasurable[ℱ k]
        (fun ω ↦ normalizeVec (nsgdHessMomentum gradF hessF x₀ (g₀ ω.1) γ α
          (fun m ↦ nsgdQ T m ω) (fun m ↦ nsgdXi T m ω) (fun m ↦ nsgdXiHat T m ω) k)) := by
      simp_rw [normalizeVec_def]; exact hgk.norm.inv₀.smul hgk
    have hxk1 : StronglyMeasurable[ℱ k]
        (fun ω ↦ nsgdHessIterates gradF hessF x₀ (g₀ ω.1) γ α
          (fun m ↦ nsgdQ T m ω) (fun m ↦ nsgdXi T m ω) (fun m ↦ nsgdXiHat T m ω) (k + 1)) := by
      simp_rw [nsgdHessIterates_succ]; exact hxk_k.sub (hnorm_g.const_smul γ)
    refine ⟨by simpa only [Nat.add_sub_cancel] using hxk1, ?_⟩
    have hk_lt : k + 1 < T + 1 := Nat.lt_succ_of_le ht
    have hq := measurable_nsgdQ (Ω₀ := Ω₀) (Ξ := Ξ) T (k + 1) hk_lt
    have hxi := measurable_nsgdXi (Ω₀ := Ω₀) (Ξ := Ξ) T (k + 1) hk_lt
    have hxi_hat := measurable_nsgdXiHat (Ω₀ := Ω₀) (Ξ := Ξ) T (k + 1) hk_lt
    have hx_curr := hxk1.mono (ℱ.mono (Nat.le_succ k))
    have hx_prev := hxk_k.mono (ℱ.mono (Nat.le_succ k))
    have hg_prev := hgk.mono (ℱ.mono (Nat.le_succ k))
    have hq_sm : StronglyMeasurable[ℱ (k + 1)] (nsgdQ T (k + 1)) :=
      @Measurable.stronglyMeasurable _ _ _ (ℱ (k + 1)) _ _ _ _ _ hq
    have h1q_sm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ 1 - nsgdQ T (k + 1) ω) :=
      @Measurable.stronglyMeasurable _ _ _ (ℱ (k + 1)) _ _ _ _ _ (measurable_const.sub hq)
    have hz : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ nsgdQ T (k + 1) ω •
            nsgdHessIterates gradF hessF x₀ (g₀ ω.1) γ α (fun m ↦ nsgdQ T m ω)
              (fun m ↦ nsgdXi T m ω) (fun m ↦ nsgdXiHat T m ω) (k + 1) +
          (1 - nsgdQ T (k + 1) ω) •
            nsgdHessIterates gradF hessF x₀ (g₀ ω.1) γ α (fun m ↦ nsgdQ T m ω)
              (fun m ↦ nsgdXi T m ω) (fun m ↦ nsgdXiHat T m ω) k) :=
      (hq_sm.smul hx_curr).add (h1q_sm.smul hx_prev)
    have hH_op := hhess_sm.comp_measurable (hz.measurable.prodMk hxi_hat)
    have hH_vec :=
      isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        (hH_op.prodMk (hx_curr.sub hx_prev))
    have hgrad := hgrad_sm.comp_measurable (hx_curr.measurable.prodMk hxi)
    simp_rw [nsgdHessMomentum_succ, nsgdHessMomentumStep_def]
    exact ((hg_prev.add hH_vec).const_smul (1 - α)).add (hgrad.const_smul α)

private def nsgdSplitEquiv (T : ℕ) (i : Fin (T + 1)) :
    (Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) ≃ᵐ (Ω₀ × (Fin T → Ξ × Ξ × ℝ)) × (Ξ × Ξ × ℝ) :=
  ((MeasurableEquiv.refl Ω₀).prodCongr (MeasurableEquiv.piFinSuccAbove _ i)).trans
    (((MeasurableEquiv.refl Ω₀).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

private lemma nsgdSplitEquiv_symm_apply (T : ℕ) (i : Fin (T + 1))
    (y : Ω₀ × (Fin T → Ξ × Ξ × ℝ)) (s : Ξ × Ξ × ℝ) :
    (nsgdSplitEquiv (Ω₀ := Ω₀) (Ξ := Ξ) T i).symm (y, s) =
      (y.1, Fin.insertNth i s y.2) := by
  rfl

private lemma measurePreserving_nsgdSplitEquiv (μ₀ : Measure Ω₀) (μ_ξ : Measure Ξ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ_ξ] (T : ℕ) (i : Fin (T + 1)) :
    MeasurePreserving (nsgdSplitEquiv (Ω₀ := Ω₀) (Ξ := Ξ) T i)
      (nsgdHorizonMeasure μ₀ μ_ξ T)
      ((μ₀.prod (Measure.pi fun _ : Fin T ↦ nsgdStepMeasure μ_ξ)).prod
        (nsgdStepMeasure μ_ξ)) := by
  have := isProbabilityMeasure_nsgdStepMeasure μ_ξ
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  have mp1 : MeasurePreserving
      ((MeasurableEquiv.refl Ω₀).prodCongr (MeasurableEquiv.piFinSuccAbove _ i))
      (nsgdHorizonMeasure μ₀ μ_ξ T)
      (μ₀.prod ((nsgdStepMeasure μ_ξ).prod (Measure.pi fun _ : Fin T ↦ nsgdStepMeasure μ_ξ))) :=
    (MeasurePreserving.id μ₀).prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ nsgdStepMeasure μ_ξ) i)
  have mp2 : MeasurePreserving
      ((MeasurableEquiv.refl Ω₀).prodCongr MeasurableEquiv.prodComm)
      (μ₀.prod ((nsgdStepMeasure μ_ξ).prod (Measure.pi fun _ : Fin T ↦ nsgdStepMeasure μ_ξ)))
      (μ₀.prod ((Measure.pi fun _ : Fin T ↦ nsgdStepMeasure μ_ξ).prod (nsgdStepMeasure μ_ξ))) :=
    (MeasurePreserving.id μ₀).prod Measure.measurePreserving_swap
  have mp3 := (measurePreserving_prodAssoc μ₀ (Measure.pi fun _ : Fin T ↦ nsgdStepMeasure μ_ξ)
    (nsgdStepMeasure μ_ξ)).symm
  exact mp3.comp (mp2.comp mp1)

private lemma nsgdPrefix_split_symm (T j : ℕ) (hj : j < T)
    (y : Ω₀ × (Fin T → Ξ × Ξ × ℝ)) (s s' : Ξ × Ξ × ℝ) :
    nsgdPrefix Ω₀ Ξ T j
        ((nsgdSplitEquiv (Ω₀ := Ω₀) (Ξ := Ξ) T ⟨j + 1, Nat.succ_lt_succ hj⟩).symm (y, s)) =
      nsgdPrefix Ω₀ Ξ T j
        ((nsgdSplitEquiv (Ω₀ := Ω₀) (Ξ := Ξ) T ⟨j + 1, Nat.succ_lt_succ hj⟩).symm (y, s')) := by
  let i : Fin (T + 1) := ⟨j + 1, Nat.succ_lt_succ hj⟩
  simp only [nsgdPrefix_def, nsgdSplitEquiv_symm_apply]
  congr 1; funext k
  have hne : k.1 ≠ i := fun heq ↦ by
    have hk := k.2
    have hv := congrArg Fin.val heq
    dsimp [i] at hv; omega
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
  change (Fin.insertNth (α := fun _ ↦ Ξ × Ξ × ℝ) i s y.2) k.1 =
    (Fin.insertNth (α := fun _ ↦ Ξ × Ξ × ℝ) i s' y.2) k.1
  rw [← hm, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

private lemma nsgdSplitEquiv_symm_coord (T j : ℕ) (hj : j < T)
    (y : Ω₀ × (Fin T → Ξ × Ξ × ℝ)) (s : Ξ × Ξ × ℝ) :
    ((nsgdSplitEquiv (Ω₀ := Ω₀) (Ξ := Ξ) T ⟨j + 1, Nat.succ_lt_succ hj⟩).symm (y, s)).2
        ⟨j + 1, Nat.succ_lt_succ hj⟩ = s := by
  rw [nsgdSplitEquiv_symm_apply]; dsimp only; exact Fin.insertNth_apply_same _ _ _

private lemma stronglyMeasurable_const_on_split {β : Type*} [TopologicalSpace β] [T2Space β]
    {T j : ℕ} (hj : j < T) {U : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ) → β}
    (hU : StronglyMeasurable[nsgdFiltration Ω₀ Ξ T j] U)
    (y : Ω₀ × (Fin T → Ξ × Ξ × ℝ)) (s s' : Ξ × Ξ × ℝ) :
    U ((nsgdSplitEquiv (Ω₀ := Ω₀) (Ξ := Ξ) T ⟨j + 1, Nat.succ_lt_succ hj⟩).symm (y, s)) =
      U ((nsgdSplitEquiv (Ω₀ := Ω₀) (Ξ := Ξ) T ⟨j + 1, Nat.succ_lt_succ hj⟩).symm (y, s')) := by
  let e := nsgdSplitEquiv (Ω₀ := Ω₀) (Ξ := Ξ) T ⟨j + 1, Nat.succ_lt_succ hj⟩
  let ω₁ := e.symm (y, s); let ω₂ := e.symm (y, s')
  have hpre := nsgdPrefix_split_symm T j hj y s s'
  have hfn : ∀ n, hU.approx n ω₁ = hU.approx n ω₂ := fun n ↦ by
    obtain ⟨B, -, hB⟩ := @SimpleFunc.measurableSet_preimage _ _ (nsgdFiltration Ω₀ Ξ T j)
      (hU.approx n) {hU.approx n ω₂}
    have h2 : ω₂ ∈ nsgdPrefix Ω₀ Ξ T j ⁻¹' B := hB ▸ Set.mem_singleton _
    have h1 : ω₁ ∈ nsgdPrefix Ω₀ Ξ T j ⁻¹' B := by
      change nsgdPrefix Ω₀ Ξ T j (e.symm (y, s)) ∈ B
      rw [hpre]; exact h2
    rw [hB] at h1; exact Set.mem_singleton_iff.mp h1
  exact tendsto_nhds_unique (hU.tendsto_approx ω₁)
    (by simp_rw [hfn]; exact hU.tendsto_approx ω₂)

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- `L^1`-to-`L^p` Jensen bound (`1 ≤ p`): integrability of `‖X‖ ^ p` gives integrability of `X`
and `𝔼[‖X‖] ≤ (𝔼[‖X‖ ^ p]) ^ (1 / p)`. -/
theorem integral_norm_le_integral_norm_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} (hp₁ : 1 ≤ p)
    {X : Ω → E} (hX_sm : AEStronglyMeasurable X μ)
    (hX_p : Integrable (fun ω ↦ ‖X ω‖ ^ p) μ) :
    Integrable X μ ∧ ∫ ω, ‖X ω‖ ∂μ ≤ (∫ ω, ‖X ω‖ ^ p ∂μ) ^ (1 / p) := by
  have hp₀ : 0 < p := by linarith
  have hX_norm_int : Integrable (fun ω ↦ ‖X ω‖) μ := by
    refine ((integrable_const (1 : ℝ)).add hX_p).mono' hX_sm.norm (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (norm_nonneg (X ω))]
    by_cases h1 : ‖X ω‖ ≤ 1
    · linarith [Real.rpow_nonneg (norm_nonneg (X ω)) p]
    · have hle := (Real.rpow_one _).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hp₁ : ‖X ω‖ ^ (1 : ℝ) ≤ ‖X ω‖ ^ p)
      linarith
  have hjensen := (convexOn_rpow hp₁).map_integral_le
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn)
    isClosed_Ici (ae_of_all _ fun ω ↦ Set.mem_Ici.mpr (norm_nonneg (X ω))) hX_norm_int hX_p
  have hint_nn : 0 ≤ ∫ ω, ‖X ω‖ ∂μ := integral_nonneg fun ω ↦ norm_nonneg (X ω)
  have hpow := Real.rpow_le_rpow (by positivity) hjensen (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul hint_nn, mul_one_div_cancel hp₀.ne', Real.rpow_one] at hpow
  exact ⟨(integrable_norm_iff hX_sm).mp hX_norm_int, hpow⟩

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- Integrability of `weightedNoiseSum` and its `p`-th norm power (`1 ≤ p ≤ 2`). -/
theorem integrable_norm_weightedNoiseSum_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    {d : ℕ → Ω → E} (hd_sm : ∀ j, StronglyMeasurable (d j))
    (hd_p : ∀ j, Integrable (fun ω ↦ ‖d j ω‖ ^ p) μ) (w : ℕ → ℝ) (t : ℕ) :
    Integrable (fun ω ↦ ‖weightedNoiseSum (fun j _ ↦ w j) d t ω‖ ^ p) μ ∧
      Integrable (weightedNoiseSum (fun j _ ↦ w j) d t) μ := by
  have hint : Integrable (weightedNoiseSum (fun j _ ↦ w j) d t) μ := by
    induction t with
    | zero =>
      rw [show weightedNoiseSum (fun j _ ↦ w j) d 0 = 0 from
        funext fun ω ↦ weightedNoiseSum_zero _ _ ω]
      exact integrable_zero _ E μ
    | succ k ih =>
      have hk_int := (integral_norm_le_integral_norm_rpow hp₁ (hd_sm k).aestronglyMeasurable
        (hd_p k)).1.smul (w k)
      rw [show weightedNoiseSum (fun j _ ↦ w j) d (k + 1) =
          weightedNoiseSum (fun j _ ↦ w j) d k + fun ω ↦ w k • d k ω from
        funext fun ω ↦ weightedNoiseSum_succ _ _ _ _]
      exact ih.add hk_int
  have hpow_int : Integrable (fun ω ↦ ‖weightedNoiseSum (fun j _ ↦ w j) d t ω‖ ^ p) μ := by
    clear hint
    induction t with
    | zero =>
      simp only [weightedNoiseSum_zero, norm_zero, Real.zero_rpow (by linarith : p ≠ 0)]
      exact integrable_zero _ ℝ μ
    | succ k ih =>
      have hsm_k : StronglyMeasurable
          (fun ω ↦ ‖weightedNoiseSum (fun j _ ↦ w j) d (k + 1) ω‖ ^ p) := by
        refine (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_stronglyMeasurable ?_
        rw [show weightedNoiseSum (fun j _ ↦ w j) d (k + 1) =
            ∑ j ∈ Finset.range (k + 1), fun ω ↦ w j • d j ω by
          ext ω; simp only [weightedNoiseSum_def, Finset.sum_apply]]
        exact (Finset.stronglyMeasurable_sum _ fun j _ ↦ (hd_sm j).const_smul (w j)).norm
      have hk_p : Integrable (fun ω ↦ ‖w k • d k ω‖ ^ p) μ := by
        simp_rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
        exact (hd_p k).const_mul _
      refine ((ih.add hk_p).const_mul 2).mono' hsm_k.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), weightedNoiseSum_succ]
      exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) (by linarith)).trans
        (two_add_rpow_le hp₁ hp₂ (norm_nonneg _) (norm_nonneg _))
  exact ⟨hpow_int, hint⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Combined Jensen + von Bahr–Esseen `L^1` bound for a deterministically weighted martingale sum
(`1 ≤ p ≤ 2`). -/
theorem integral_norm_weightedNoiseSum_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ ‹_›} {d : ℕ → Ω → E}
    (hmd : IsMartingaleDifference d ℱ μ) {p C W : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (hC : 0 ≤ C) (hd_p : ∀ j, Integrable (fun ω ↦ ‖d j ω‖ ^ p) μ)
    (hd_bd : ∀ j, ∫ ω, ‖d j ω‖ ^ p ∂μ ≤ C) {w : ℕ → ℝ} {t : ℕ}
    (hw_bd : ∑ j ∈ Finset.range t, |w j| ^ p ≤ W) :
    Integrable (weightedNoiseSum (fun j _ ↦ w j) d t) μ ∧
      ∫ ω, ‖weightedNoiseSum (fun j _ ↦ w j) d t ω‖ ∂μ ≤ (2 * W * C) ^ (1 / p) := by
  have hpair := integrable_norm_weightedNoiseSum_rpow hp₁ hp₂
    (fun j ↦ (hmd.stronglyMeasurable_succ j).mono (ℱ.le (j + 1))) hd_p w t
  have hjens := integral_norm_le_integral_norm_rpow hp₁ hpair.2.aestronglyMeasurable hpair.1
  have hvbe := hmd.integral_norm_weightedNoiseSum_deterministic_rpow_le w hp₁ hp₂
    (fun k _ ↦ hd_p k) (T := t)
  have hsum : ∑ j ∈ Finset.range t, |w j| ^ p * ∫ ω, ‖d j ω‖ ^ p ∂μ ≤ W * C :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hd_bd j) (by positivity)).trans
      (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hw_bd hC)
  have hrpow : (∫ ω, ‖weightedNoiseSum (fun j _ ↦ w j) d t ω‖ ^ p ∂μ) ^ (1 / p) ≤
      (2 * W * C) ^ (1 / p) := by
    refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (hvbe.trans ?_) (by positivity)
    linarith [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨hpair.2, hjens.2.trans hrpow⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma martingaleStep_properties {μ₀ : Measure Ω₀} {μ_ξ : Measure Ξ}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ_ξ] (s₀ : Ξ × Ξ × ℝ) {T j : ℕ} (hj : j < T)
    {d : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ) → E}
    (hd_sm : StronglyMeasurable[nsgdFiltration Ω₀ Ξ T (j + 1)] d) {p C : ℝ} (hp₁ : 1 ≤ p)
    (f : (Ω₀ × (Fin T → Ξ × Ξ × ℝ)) → (Ξ × Ξ × ℝ) → E)
    (hf_eq : ∀ y s,
      d ((nsgdSplitEquiv (Ω₀ := Ω₀) (Ξ := Ξ) T ⟨j + 1, Nat.succ_lt_succ hj⟩).symm (y, s)) =
        f y s)
    (hf_p : ∀ y, Integrable (fun s ↦ ‖f y s‖ ^ p) (nsgdStepMeasure μ_ξ))
    (hf_le : ∀ y, ∫ s, ‖f y s‖ ^ p ∂(nsgdStepMeasure μ_ξ) ≤ C)
    (hf_zero : ∀ y, ∫ s, f y s ∂(nsgdStepMeasure μ_ξ) = 0) :
    let μ := nsgdHorizonMeasure μ₀ μ_ξ T
    Integrable (fun ω ↦ ‖d ω‖ ^ p) μ ∧
      Integrable d μ ∧
      μ[d | nsgdFiltration Ω₀ Ξ T j] =ᵐ[μ] 0 ∧
      ∫ ω, ‖d ω‖ ^ p ∂μ ≤ C := by
  intro μ
  have := isProbabilityMeasure_nsgdStepMeasure μ_ξ
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  have := isProbabilityMeasure_nsgdHorizonMeasure μ₀ μ_ξ T
  let e := nsgdSplitEquiv (Ω₀ := Ω₀) (Ξ := Ξ) T ⟨j + 1, Nat.succ_lt_succ hj⟩
  let μ_rest := μ₀.prod (Measure.pi fun _ : Fin T ↦ nsgdStepMeasure μ_ξ)
  let μ_step := nsgdStepMeasure μ_ξ
  have hfeq : ∀ y s, d (e.symm (y, s)) = f y s := hf_eq
  have hmp := measurePreserving_nsgdSplitEquiv μ₀ μ_ξ T ⟨j + 1, Nat.succ_lt_succ hj⟩
  have hpow_sm : StronglyMeasurable (fun z ↦ ‖d (e.symm z)‖ ^ p) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_stronglyMeasurable
      ((hd_sm.mono ((nsgdFiltration Ω₀ Ξ T).le (j + 1))).comp_measurable e.symm.measurable).norm
  have hpow_prod_int : Integrable (fun z ↦ ‖d (e.symm z)‖ ^ p) (μ_rest.prod μ_step) := by
    rw [integrable_prod_iff hpow_sm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y ↦ by simp_rw [hfeq]; exact hf_p y, ?_⟩
    refine (integrable_const C).mono'
      (hpow_sm.norm.integral_prod_right' (ν := μ_step)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    rw [Real.norm_of_nonneg (integral_nonneg fun s ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    simp_rw [hfeq]; exact hf_le y
  have hp_int : Integrable (fun ω ↦ ‖d ω‖ ^ p) μ :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mp hpow_prod_int
  have hd_int : Integrable d μ :=
    (integral_norm_le_integral_norm_rpow hp₁
      (hd_sm.mono ((nsgdFiltration Ω₀ Ξ T).le (j + 1))).aestronglyMeasurable hp_int).1
  have hp_le : ∫ ω, ‖d ω‖ ^ p ∂μ ≤ C := by
    rw [← hmp.symm.integral_comp' (fun ω ↦ ‖d ω‖ ^ p), integral_prod _ hpow_prod_int]
    calc ∫ y, (∫ s, ‖d (e.symm (y, s))‖ ^ p ∂μ_step) ∂μ_rest
        ≤ ∫ _ : Ω₀ × (Fin T → Ξ × Ξ × ℝ), C ∂μ_rest :=
          integral_mono hpow_prod_int.integral_prod_left (integrable_const _)
            fun y ↦ by simp_rw [hfeq]; exact hf_le y
      _ = C := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hce : μ[d | nsgdFiltration Ω₀ Ξ T j] =ᵐ[μ] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq ((nsgdFiltration Ω₀ Ξ T).le j) hd_int
      (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    simp only [integral_zero]
    obtain ⟨B, _, rfl⟩ := hA
    let A_rest : Set (Ω₀ × (Fin T → Ξ × Ξ × ℝ)) :=
      {y | nsgdPrefix Ω₀ Ξ T j (e.symm (y, s₀)) ∈ B}
    have hpre_eq : e.symm ⁻¹' (nsgdPrefix Ω₀ Ξ T j ⁻¹' B) = A_rest ×ˢ Set.univ := by
      ext ⟨y, s⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, A_rest, Set.mem_ofPred]
      rw [nsgdPrefix_split_symm T j hj y s s₀]
    rw [← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding d
      (nsgdPrefix Ω₀ Ξ T j ⁻¹' B), hpre_eq]
    have hprod_int : IntegrableOn (fun z ↦ d (e.symm z)) (A_rest ×ˢ Set.univ)
        (μ_rest.prod μ_step) :=
      ((hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hd_int).integrableOn
    rw [setIntegral_prod _ hprod_int]
    refine (setIntegral_eq_zero_of_forall_eq_zero (E := E) fun y _ ↦ ?_).symm
    rw [setIntegral_univ]
    rw [show (fun s ↦ d (e.symm (y, s))) = f y from funext (hfeq y)]
    exact hf_zero y
  exact ⟨hp_int, hd_int, hce, hp_le⟩

/-- Geometric sum bound `(∑ t < T, (1 - α)^t) * α ≤ 1` for `α ≤ 1`. -/
theorem finset_sum_one_sub_mul_le {α : ℝ} (hα₁ : α ≤ 1) (T : ℕ) :
    (∑ t ∈ Finset.range T, (1 - α) ^ t) * α ≤ 1 := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul]
    have hsum : (∑ t ∈ Finset.range k, (1 - α) ^ t) * α + (1 - α) ^ k * α =
        1 - (1 - α) ^ (k + 1) := by
      clear ih
      induction k with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, add_mul, ihm]; ring
    rw [hsum]
    linarith [pow_nonneg (sub_nonneg.mpr hα₁) (k + 1)]

/-- Integrability and expectation bound (`\label{lem:dev_bound}`, `main.tex:1264-1321`) for the
`NSGDHess` momentum error `‖g t - ∇ F (x t)‖` over `Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)`. -/
theorem nsgdHess_error_bound_and_integrable {F : E → ℝ} {L p σ σ_h : ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ₀ : Measure Ω₀} {μ_ξ : Measure Ξ}
    (hL : HasLipschitzGradObj L F) (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (hμ₀ : IsProbabilityMeasure μ₀) (x₀ : E) {g₀ : Ω₀ → E}
    (hg₀_sm : StronglyMeasurable g₀) (hg₀_int : Integrable (fun ω₀ ↦ g₀ ω₀ - gradient F x₀) μ₀)
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {T t : ℕ} (ht : t ≤ T) :
    let μ := nsgdHorizonMeasure μ₀ μ_ξ T
    let x := fun m (ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) ↦
      nsgdHessIterates gradF hessF x₀ (g₀ ω.1) γ α
        (fun k ↦ nsgdQ T k ω) (fun k ↦ nsgdXi T k ω) (fun k ↦ nsgdXiHat T k ω) m
    let g := fun m (ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) ↦
      nsgdHessMomentum gradF hessF x₀ (g₀ ω.1) γ α
        (fun k ↦ nsgdQ T k ω) (fun k ↦ nsgdXi T k ω) (fun k ↦ nsgdXiHat T k ω) m
    Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖) μ ∧
      ∫ ω, ‖g t ω - gradient F (x t ω)‖ ∂μ ≤
        (1 - α) ^ t * ∫ ω₀, ‖g₀ ω₀ - gradient F x₀‖ ∂μ₀ +
          2 * α ^ ((p - 1) / p) * σ +
          12 * γ * (L + σ_h) * α ^ (-1 / p) := by
  intro μ x g
  have ⟨hp₁, hp₂, hσ_pos, hprob_ξ, hG_mom⟩ := hG
  have ⟨_, _, hσh_pos, _, _, hdiff, _⟩ := hH
  have := hμ₀
  have := hprob_ξ
  have := isProbabilityMeasure_nsgdStepMeasure μ_ξ
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  have := isProbabilityMeasure_nsgdHorizonMeasure μ₀ μ_ξ T
  have hnonempty_ξ : Nonempty Ξ := nonempty_of_isProbabilityMeasure μ_ξ
  let s₀ : Ξ × Ξ × ℝ := (Classical.arbitrary Ξ, Classical.arbitrary Ξ, 0)
  let ℱ := nsgdFiltration Ω₀ Ξ T
  let d_e : ℕ → (Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) → E := fun j ω ↦
    if _ : j < T then gradF (x (j + 1) ω) (nsgdXi T (j + 1) ω) - gradient F (x (j + 1) ω)
    else 0
  let d_S : ℕ → (Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) → E := fun j ω ↦
    if _ : j < T then
      nsgdHessInterpError F hessF (x (j + 1) ω) (x j ω)
        (nsgdQ T (j + 1) ω) (nsgdXiHat T (j + 1) ω)
    else 0
  have hx_sm : ∀ m ≤ T, StronglyMeasurable[ℱ (m - 1)] (x m) := fun m hm ↦
    (stronglyMeasurable_nsgdHessTrajectory_step gradF hessF hgrad_sm hhess_sm x₀ hg₀_sm γ α T
      m hm).1
  have hgrad_cont := continuous_gradient_of_lipschitz hL
  have hde_sm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (d_e j) := fun j ↦ by
    by_cases hj : j < T
    · have hx1 : StronglyMeasurable[ℱ (j + 1)] (x (j + 1)) :=
        (hx_sm (j + 1) hj).mono (ℱ.mono (by omega))
      have hxi := measurable_nsgdXi (Ω₀ := Ω₀) (Ξ := Ξ) T (j + 1) (Nat.succ_lt_succ hj)
      rw [show d_e j = fun ω ↦ gradF (x (j + 1) ω) (nsgdXi T (j + 1) ω) - gradient F (x (j + 1) ω)
        from funext fun ω ↦ dite_eq_left hj]
      exact (hgrad_sm.comp_measurable (hx1.measurable.prodMk hxi)).sub
        (hgrad_cont.comp_stronglyMeasurable hx1)
    · rw [show d_e j = 0 from funext fun ω ↦ dite_eq_right hj]
      exact stronglyMeasurable_zero
  have hdS_sm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (d_S j) := fun j ↦ by
    by_cases hj : j < T
    · have hk_lt := Nat.succ_lt_succ hj
      have hx1 : StronglyMeasurable[ℱ (j + 1)] (x (j + 1)) :=
        (hx_sm (j + 1) hj).mono (ℱ.mono (by omega))
      have hx0 : StronglyMeasurable[ℱ (j + 1)] (x j) :=
        (hx_sm j hj.le).mono (ℱ.mono (le_trans (Nat.sub_le j 1) (Nat.le_succ j)))
      have hq := measurable_nsgdQ (Ω₀ := Ω₀) (Ξ := Ξ) T (j + 1) hk_lt
      have hxi_hat := measurable_nsgdXiHat (Ω₀ := Ω₀) (Ξ := Ξ) T (j + 1) hk_lt
      have hq_sm : StronglyMeasurable[ℱ (j + 1)] (nsgdQ T (j + 1)) :=
        @Measurable.stronglyMeasurable _ _ _ (ℱ (j + 1)) _ _ _ _ _ hq
      have h1q_sm : StronglyMeasurable[ℱ (j + 1)] (fun ω ↦ 1 - nsgdQ T (j + 1) ω) :=
        @Measurable.stronglyMeasurable _ _ _ (ℱ (j + 1)) _ _ _ _ _ (measurable_const.sub hq)
      have hz := (hq_sm.smul hx1).add (h1q_sm.smul hx0)
      have hH_vec :=
        isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
          ((hhess_sm.comp_measurable (hz.measurable.prodMk hxi_hat)).prodMk (hx1.sub hx0))
      rw [show d_S j = fun ω ↦
          nsgdHessInterpError F hessF (x (j + 1) ω) (x j ω) (nsgdQ T (j + 1) ω)
            (nsgdXiHat T (j + 1) ω) from funext fun ω ↦ dite_eq_left hj]
      simp_rw [nsgdHessInterpError_def]
      exact hH_vec.sub ((hgrad_cont.comp_stronglyMeasurable hx1).sub
        (hgrad_cont.comp_stronglyMeasurable hx0))
    · rw [show d_S j = 0 from funext fun ω ↦ dite_eq_right hj]
      exact stronglyMeasurable_zero
  have hde_prop : ∀ j, Integrable (fun ω ↦ ‖d_e j ω‖ ^ p) μ ∧ Integrable (d_e j) μ ∧
      μ[d_e j | ℱ j] =ᵐ[μ] 0 ∧ ∫ ω, ‖d_e j ω‖ ^ p ∂μ ≤ σ ^ p := fun j ↦ by
    by_cases hj : j < T
    · let e := nsgdSplitEquiv (Ω₀ := Ω₀) (Ξ := Ξ) T ⟨j + 1, Nat.succ_lt_succ hj⟩
      have hx1_sm : StronglyMeasurable[ℱ j] (x (j + 1)) := by
        simpa only [Nat.add_sub_cancel] using hx_sm (j + 1) hj
      let X₁ : Ω₀ × (Fin T → Ξ × Ξ × ℝ) → E := fun y ↦ x (j + 1) (e.symm (y, s₀))
      refine martingaleStep_properties s₀ hj (hde_sm j) hp₁.le
        (fun y s ↦ gradF (X₁ y) s.1 - gradient F (X₁ y)) (fun y s ↦ ?_) (fun y ↦ ?_)
        (fun y ↦ ?_) (fun y ↦ ?_)
      · dsimp only [d_e]; rw [dite_eq_left hj,
          stronglyMeasurable_const_on_split hj hx1_sm y s s₀]
        simp only [nsgdXi_def, nsgdPathXi_def, dite_eq_left (Nat.succ_lt_succ hj)]
        rw [nsgdSplitEquiv_symm_coord T j hj y s]
      · rw [nsgdStepMeasure_def]; exact (hG_mom (X₁ y)).2.2.1.comp_fst _
      · rw [nsgdStepMeasure_def,
          integral_fun_fst (f := fun ξ ↦ ‖gradF (X₁ y) ξ - gradient F (X₁ y)‖ ^ p),
          probReal_univ, one_smul]
        exact (hG_mom (X₁ y)).2.2.2
      · rw [nsgdStepMeasure_def,
          integral_fun_fst (f := fun ξ ↦ gradF (X₁ y) ξ - gradient F (X₁ y)),
          probReal_univ, one_smul, integral_sub (hG_mom (X₁ y)).1 (integrable_const _),
          integral_const, probReal_univ, one_smul, (hG_mom (X₁ y)).2.1, sub_self]
    · have h0 : d_e j = 0 := funext fun ω ↦ dite_eq_right hj
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h0]; simp [Real.zero_rpow (by linarith : p ≠ 0)]
      · rw [h0]; exact integrable_zero _ E μ
      · rw [h0, condExp_zero]
      · rw [h0]
        simp only [Pi.zero_apply, norm_zero, Real.zero_rpow (by linarith : p ≠ 0), integral_zero]
        positivity
  let C_S : ℝ := (6 * L ^ p + 3 * σ_h ^ p) * γ ^ p
  have hdS_prop : ∀ j, Integrable (fun ω ↦ ‖d_S j ω‖ ^ p) μ ∧ Integrable (d_S j) μ ∧
      μ[d_S j | ℱ j] =ᵐ[μ] 0 ∧ ∫ ω, ‖d_S j ω‖ ^ p ∂μ ≤ C_S := fun j ↦ by
    by_cases hj : j < T
    · let e := nsgdSplitEquiv (Ω₀ := Ω₀) (Ξ := Ξ) T ⟨j + 1, Nat.succ_lt_succ hj⟩
      have hx1_sm : StronglyMeasurable[ℱ j] (x (j + 1)) := by
        simpa only [Nat.add_sub_cancel] using hx_sm (j + 1) hj
      have hx0_sm : StronglyMeasurable[ℱ j] (x j) :=
        (hx_sm j hj.le).mono (ℱ.mono (Nat.sub_le j 1))
      let X₁ : Ω₀ × (Fin T → Ξ × Ξ × ℝ) → E := fun y ↦ x (j + 1) (e.symm (y, s₀))
      let X₀ : Ω₀ × (Fin T → Ξ × Ξ × ℝ) → E := fun y ↦ x j (e.symm (y, s₀))
      refine martingaleStep_properties s₀ hj (hdS_sm j) hp₁.le
        (fun y s ↦ nsgdHessInterpError F hessF (X₁ y) (X₀ y) s.2.2 s.2.1)
        (fun y s ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
      · dsimp only [d_S]; rw [dite_eq_left hj,
          stronglyMeasurable_const_on_split hj hx1_sm y s s₀,
          stronglyMeasurable_const_on_split hj hx0_sm y s s₀]
        simp only [nsgdQ_def, nsgdPathQ_def, nsgdXiHat_def, nsgdPathXiHat_def,
          dite_eq_left (Nat.succ_lt_succ hj)]
        rw [nsgdSplitEquiv_symm_coord T j hj y s]
      · rw [nsgdStepMeasure_def]
        exact (integrable_norm_nsgdHessInterpError_rpow hL hH hhess_sm (X₁ y) (X₀ y)).comp_snd _
      · rw [nsgdStepMeasure_def, integral_fun_snd
            (f := fun r : Ξ × ℝ ↦ ‖nsgdHessInterpError F hessF (X₁ y) (X₀ y) r.2 r.1‖ ^ p),
          probReal_univ, one_smul]
        have hgp : ‖X₁ y - X₀ y‖ ^ p ≤ γ ^ p := Real.rpow_le_rpow (norm_nonneg _)
          (norm_nsgdHessIterates_sub_le gradF hessF x₀ (g₀ (e.symm (y, s₀)).1) hγ α _ _ _ j)
          (by linarith)
        exact (integral_norm_nsgdHessInterpError_rpow_le hL hH hhess_sm (X₁ y) (X₀ y)).trans
          (mul_le_mul_of_nonneg_left hgp (by have := hL.nonneg; positivity))
      · rw [nsgdStepMeasure_def, integral_fun_snd
            (f := fun r : Ξ × ℝ ↦ nsgdHessInterpError F hessF (X₁ y) (X₀ y) r.2 r.1),
          probReal_univ, one_smul]
        exact integral_nsgdHessInterpError_eq_zero hL hH hhess_sm (X₁ y) (X₀ y)
    · have h0 : d_S j = 0 := funext fun ω ↦ dite_eq_right hj
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h0]; simp [Real.zero_rpow (by linarith : p ≠ 0)]
      · rw [h0]; exact integrable_zero _ E μ
      · rw [h0, condExp_zero]
      · rw [h0]
        simp only [Pi.zero_apply, norm_zero, Real.zero_rpow (by linarith : p ≠ 0), integral_zero]
        have := hL.nonneg; positivity
  have hmd_e : IsMartingaleDifference d_e ℱ μ :=
    isMartingaleDifference_iff.mpr ⟨hde_sm, fun j ↦ (hde_prop j).2.1, fun j ↦ (hde_prop j).2.2.1⟩
  have hmd_S : IsMartingaleDifference d_S ℱ μ :=
    isMartingaleDifference_iff.mpr ⟨hdS_sm, fun j ↦ (hdS_prop j).2.1, fun j ↦ (hdS_prop j).2.2.1⟩
  let w_e : ℕ → ℝ := fun j ↦ α * (1 - α) ^ (t - 1 - j)
  let w_S : ℕ → ℝ := fun j ↦ (1 - α) ^ (t - j)
  have hunroll : ∀ ω, g t ω - gradient F (x t ω) =
      (1 - α) ^ t • (g₀ ω.1 - gradient F x₀) +
        weightedNoiseSum (fun j _ ↦ w_e j) d_e t ω +
        weightedNoiseSum (fun j _ ↦ w_S j) d_S t ω := fun ω ↦ by
    dsimp only [x, g]
    rw [nsgdHessMomentum_sub_gradient_eq F gradF hessF x₀ (g₀ ω.1) γ α]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · rw [weightedNoiseSum_def]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjT : j < T := lt_of_lt_of_le (Finset.mem_range.mp hj) ht
      simp only [d_e, dite_eq_left hjT, w_e, x]
    · rw [weightedNoiseSum_def]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjT : j < T := lt_of_lt_of_le (Finset.mem_range.mp hj) ht
      simp only [d_S, dite_eq_left hjT, w_S, x, Nat.add_sub_cancel]
  have hgeom_sum : ∑ j ∈ Finset.range t, (1 - α) ^ (t - 1 - j) ≤ α⁻¹ := by
    rw [Finset.sum_range_reflect (fun j ↦ (1 - α) ^ j) t, ← one_div]
    exact (le_div_iff₀ hα₀).mpr (finset_sum_one_sub_mul_le hα₁ t)
  have hgeom_e : ∑ j ∈ Finset.range t, |w_e j| ^ p ≤ α ^ (p - 1) := by
    have hpt : ∀ j ∈ Finset.range t, |w_e j| ^ p ≤ α ^ p * (1 - α) ^ (t - 1 - j) := fun j _ ↦ by
      have hw_nn : 0 ≤ (1 - α) ^ (t - 1 - j) := pow_nonneg (sub_nonneg.mpr hα₁) _
      have hw_le : (1 - α) ^ (t - 1 - j) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hα₁) (by linarith)
      rw [abs_of_nonneg (mul_nonneg hα₀.le hw_nn), Real.mul_rpow hα₀.le hw_nn]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hw_nn hw_le hp₁.le)
        (Real.rpow_nonneg hα₀.le p)
    calc ∑ j ∈ Finset.range t, |w_e j| ^ p
        ≤ ∑ j ∈ Finset.range t, α ^ p * (1 - α) ^ (t - 1 - j) := Finset.sum_le_sum hpt
      _ = α ^ p * ∑ j ∈ Finset.range t, (1 - α) ^ (t - 1 - j) := (Finset.mul_sum _ _ _).symm
      _ ≤ α ^ p * α⁻¹ := mul_le_mul_of_nonneg_left hgeom_sum (Real.rpow_nonneg hα₀.le p)
      _ = α ^ (p - 1) := by rw [Real.rpow_sub hα₀, Real.rpow_one, div_eq_mul_inv]
  have hgeom_S : ∑ j ∈ Finset.range t, |w_S j| ^ p ≤ α⁻¹ := by
    have hpt : ∀ j ∈ Finset.range t, |w_S j| ^ p ≤ (1 - α) ^ (t - 1 - j) := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hw_nn : 0 ≤ (1 - α) ^ (t - j) := pow_nonneg (sub_nonneg.mpr hα₁) _
      have hw_le : (1 - α) ^ (t - j) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hα₁) (by linarith)
      rw [abs_of_nonneg hw_nn]
      calc ((1 - α) ^ (t - j)) ^ p
          ≤ (1 - α) ^ (t - j) := Real.rpow_le_self_of_le_one hw_nn hw_le hp₁.le
        _ ≤ (1 - α) ^ (t - 1 - j) := by
            rw [show t - j = (t - 1 - j) + 1 by omega, pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hα₁) _) (by linarith)
    exact (Finset.sum_le_sum hpt).trans hgeom_sum
  have hwe := integral_norm_weightedNoiseSum_le hmd_e hp₁.le hp₂ (by positivity)
    (fun j ↦ (hde_prop j).1) (fun j ↦ (hde_prop j).2.2.2) hgeom_e
  have hwS := integral_norm_weightedNoiseSum_le hmd_S hp₁.le hp₂
    (by have := hL.nonneg; positivity)
    (fun j ↦ (hdS_prop j).1) (fun j ↦ (hdS_prop j).2.2.2) hgeom_S
  have h0_int : Integrable (fun ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ) ↦
      ‖(1 - α) ^ t • (g₀ ω.1 - gradient F x₀)‖) μ :=
    ((hg₀_int.comp_fst _).smul ((1 - α) ^ t)).norm
  have htri_int : Integrable (fun ω ↦ ‖g t ω - gradient F (x t ω)‖) μ :=
    (((hg₀_int.comp_fst _).smul ((1 - α) ^ t)).add hwe.1 |>.add hwS.1).norm.congr
      (ae_of_all _ fun ω ↦ by
        dsimp only [Pi.add_apply, Pi.smul_apply]
        rw [← hunroll ω])
  refine ⟨htri_int, ?_⟩
  have hpt_le : ∀ ω, ‖g t ω - gradient F (x t ω)‖ ≤
      ‖(1 - α) ^ t • (g₀ ω.1 - gradient F x₀)‖ +
        ‖weightedNoiseSum (fun j _ ↦ w_e j) d_e t ω‖ +
        ‖weightedNoiseSum (fun j _ ↦ w_S j) d_S t ω‖ := fun ω ↦ by
    rw [hunroll ω]
    exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have h0e_int : Integrable (fun ω ↦ ‖(1 - α) ^ t • (g₀ ω.1 - gradient F x₀)‖ +
      ‖weightedNoiseSum (fun j _ ↦ w_e j) d_e t ω‖) μ := h0_int.add hwe.1.norm
  have hrhs_int : Integrable (fun ω ↦ ‖(1 - α) ^ t • (g₀ ω.1 - gradient F x₀)‖ +
      ‖weightedNoiseSum (fun j _ ↦ w_e j) d_e t ω‖ +
      ‖weightedNoiseSum (fun j _ ↦ w_S j) d_S t ω‖) μ := h0e_int.add hwS.1.norm
  have hint_tri := integral_mono htri_int hrhs_int hpt_le
  rw [integral_add h0e_int hwS.1.norm, integral_add h0_int hwe.1.norm] at hint_tri
  have hterm0 : ∫ ω, ‖(1 - α) ^ t • (g₀ ω.1 - gradient F x₀)‖ ∂μ =
      (1 - α) ^ t * ∫ ω₀, ‖g₀ ω₀ - gradient F x₀‖ ∂μ₀ := by
    simp_rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα₁) t),
      integral_const_mul]
    rw [show μ = μ₀.prod (nsgdPathMeasure μ_ξ T) from rfl,
      integral_fun_fst (f := fun ω₀ ↦ ‖g₀ ω₀ - gradient F x₀‖), probReal_univ, one_smul]
  have hterm_e : ∫ ω, ‖weightedNoiseSum (fun j _ ↦ w_e j) d_e t ω‖ ∂μ ≤
      2 * α ^ ((p - 1) / p) * σ := by
    have h2 : (2 : ℝ) ^ (1 / p) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_one_of_le₀ hp₁.le (by linarith))).trans_eq (Real.rpow_one 2)
    refine hwe.2.trans ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hσ_pos.le p),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hα₀.le (p - 1)),
      ← Real.rpow_mul hα₀.le, ← Real.rpow_mul hσ_pos.le,
      mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one,
      show (p - 1) * (1 / p) = (p - 1) / p by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hα₀.le _)) hσ_pos.le
  have hterm_S : ∫ ω, ‖weightedNoiseSum (fun j _ ↦ w_S j) d_S t ω‖ ∂μ ≤
      12 * γ * (L + σ_h) * α ^ (-1 / p) := by
    have hL_nn : 0 ≤ L := hL.nonneg
    have h12 : (12 : ℝ) ^ (1 / p) ≤ 12 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_one_of_le₀ hp₁.le (by linarith))).trans_eq (Real.rpow_one 12)
    have hLS := Real.rpow_add_rpow_le_add hL_nn hσh_pos.le hp₁.le
    have hCS : C_S ≤ 6 * γ ^ p * (L ^ p + σ_h ^ p) := by
      dsimp only [C_S]
      nlinarith [Real.rpow_pos_of_pos hσh_pos p, Real.rpow_nonneg hγ p]
    have hbd : 2 * α⁻¹ * C_S ≤ 12 * α⁻¹ * γ ^ p * (L ^ p + σ_h ^ p) := by
      nlinarith [inv_nonneg.mpr hα₀.le]
    have hCS_nn : 0 ≤ C_S := by dsimp only [C_S]; positivity
    have hpow := Real.rpow_le_rpow (by positivity) hbd (by positivity : 0 ≤ 1 / p)
    have hrhs_eq : (12 * α⁻¹ * γ ^ p * (L ^ p + σ_h ^ p)) ^ (1 / p) =
        (12 : ℝ) ^ (1 / p) * α ^ (-1 / p) * γ * (L ^ p + σ_h ^ p) ^ (1 / p) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hγ p),
        Real.mul_rpow (by norm_num) (inv_nonneg.mpr hα₀.le),
        ← Real.rpow_mul hγ, mul_one_div_cancel (by linarith : p ≠ 0), Real.rpow_one,
        ← Real.rpow_neg_one α, ← Real.rpow_mul hα₀.le,
        show (-1 : ℝ) * (1 / p) = -1 / p by ring]
    calc ∫ ω, ‖weightedNoiseSum (fun j _ ↦ w_S j) d_S t ω‖ ∂μ
        ≤ (2 * α⁻¹ * C_S) ^ (1 / p) := hwS.2
      _ ≤ (12 * α⁻¹ * γ ^ p * (L ^ p + σ_h ^ p)) ^ (1 / p) := hpow
      _ = (12 : ℝ) ^ (1 / p) * α ^ (-1 / p) * γ * (L ^ p + σ_h ^ p) ^ (1 / p) := hrhs_eq
      _ ≤ 12 * α ^ (-1 / p) * γ * (L + σ_h) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hα₀.le _)) hγ) hLS
            (by positivity) (by positivity)
      _ = 12 * γ * (L + σ_h) * α ^ (-1 / p) := by ring
  linarith

end StochasticHelpers

/-- Expected momentum error bound (`\label{lem:dev_bound}`, `main.tex:1264-1321`) over the
finite-horizon product space `Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)`. -/
theorem nsgdHess_error_bound {Ω₀ E Ξ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {F : E → ℝ} {L p σ σ_h : ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ₀ : Measure Ω₀} {μ_ξ : Measure Ξ}
    (hL : HasLipschitzGradObj L F) (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (hμ₀ : IsProbabilityMeasure μ₀) (x₀ : E) {g₀ : Ω₀ → E}
    (hg₀_sm : StronglyMeasurable g₀) (hg₀_int : Integrable (fun ω₀ ↦ g₀ ω₀ - gradient F x₀) μ₀)
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {T t : ℕ} (ht : t ≤ T) :
    let μ := nsgdHorizonMeasure μ₀ μ_ξ T
    let x := fun m (ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) ↦
      nsgdHessIterates gradF hessF x₀ (g₀ ω.1) γ α
        (fun k ↦ nsgdQ T k ω) (fun k ↦ nsgdXi T k ω) (fun k ↦ nsgdXiHat T k ω) m
    let g := fun m (ω : Ω₀ × (Fin (T + 1) → Ξ × Ξ × ℝ)) ↦
      nsgdHessMomentum gradF hessF x₀ (g₀ ω.1) γ α
        (fun k ↦ nsgdQ T k ω) (fun k ↦ nsgdXi T k ω) (fun k ↦ nsgdXiHat T k ω) m
    ∫ ω, ‖g t ω - gradient F (x t ω)‖ ∂μ ≤
      (1 - α) ^ t * ∫ ω₀, ‖g₀ ω₀ - gradient F x₀‖ ∂μ₀ +
        2 * α ^ ((p - 1) / p) * σ +
        12 * γ * (L + σ_h) * α ^ (-1 / p) :=
  (nsgdHess_error_bound_and_integrable hL hG hH hgrad_sm hhess_sm hμ₀ x₀ hg₀_sm hg₀_int
    hγ hα₀ hα₁ ht).2

end StochasticRealization

end Papers.arxiv_2510_10690

end
