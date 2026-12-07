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

public import Papers.arxiv_2510_10690.Defs
public import Papers.arxiv_2510_10690.ExpectedConvergenceSetup
public import Papers.arxiv_2510_10690.TechnicalLemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# High-Probability Setup, Descent Lemma, and Gradient Concentration (`arXiv:2510.10690`)

Foundational machinery for the high-probability convergence analysis of Algorithm 2
(`Clip NSGDHess`) in Appendix F (`main.tex:1425-1640`) of:

* Abdurakhmon Sadiev, Peter Richtárik, and Ilyas Fatkhullin,
  *Second-order Optimization under Heavy-Tailed Noise: Hessian Clipping and Sample Complexity
  Limits*, `arXiv:2510.10690`.

## Main declarations

- **Descent lemma** (`lem:descent_lemma_clipped_sgd`, `main.tex:1434-1483`):
  `clipNsgdHessGradErr`, `clipNsgdHessHessErr`, `clipNsgdHessIterates_succ`,
  `clipNsgdHessMomentum_sub_gradient_eq`, `clipNsgdHess_descent_lemma`.
- **Canonical finite-horizon filtration, conditional expectation, and Bernstein events**:
  `clipNsgdPathPrefix`, `clipNsgdPathFiltration`, `clipNsgdPathFiltration_apply`,
  `stronglyMeasurable_clipVec_comp`, `stronglyMeasurable_clipNsgdHessTrajectory_step`,
  `clipNsgdPathSplit`, `stronglyMeasurable_const_on_clipNsgdPathSplit`,
  `clipNsgdStepCondExp_ae_eq`, `bernstein_threshold_tail_eq`,
  `bernstein_cutkosky_event_prob_ge`, `bernstein_sq_diff_event_prob_ge`.
- **Gradient momentum concentration** (`lem:technical_lemma_hp_1`, `main.tex:1523-1640`):
  `clipNsgdGradEvent1`, `clipNsgdGradEvent2`, `clipNsgdGradEvent1_prob_ge`,
  `clipNsgdGradEvent2_prob_ge`, `clipNsgdGrad_sum_norm_le_on_events`,
  `hp_grad_momentum_concentration`.

## Source correspondence

- Lemma `\label{lem:descent_lemma_clipped_sgd}` (`main.tex:1434-1483`):
  `clipNsgdHess_descent_lemma`.
- Lemma `\label{lem:technical_lemma_hp_1}` (`main.tex:1523-1640`):
  `hp_grad_momentum_concentration`, `clipNsgdGradEvent1_prob_ge`,
  `clipNsgdGradEvent2_prob_ge`, `clipNsgdGrad_sum_norm_le_on_events`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_10690

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### 1. Deterministic Descent Lemma for `Clip NSGDHess` (`lem:descent_lemma_clipped_sgd`) -/

section ClippedDescentLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Clipped stochastic gradient error `θ_j = clip(gradF(x_j, ξ_j), λ) - ∇ F(x_j)`
(`main.tex:1443`). -/
def clipNsgdHessGradErr {Ξ : Type*} (F : E → ℝ) (gradF : E → Ξ → E)
    (hessF : E → Ξ → E →L[ℝ] E) (x₀ : E) (γ α lamG lamBarH : ℝ) (q : ℕ → ℝ)
    (ξ ξ_hat : ℕ → Ξ) (j : ℕ) : E :=
  let x := clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat
  clipVec lamG (gradF (x j) (ξ j)) - gradient F (x j)

theorem clipNsgdHessGradErr_def {Ξ : Type*} (F : E → ℝ) (gradF : E → Ξ → E)
    (hessF : E → Ξ → E →L[ℝ] E) (x₀ : E) (γ α lamG lamBarH : ℝ) (q : ℕ → ℝ)
    (ξ ξ_hat : ℕ → Ξ) (j : ℕ) :
    clipNsgdHessGradErr F gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat j =
      clipVec lamG (gradF (clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat j)
        (ξ j)) -
        gradient F (clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat j) := by
  rfl

/-- Clipped Hessian-vector product error
`ω_j = clip(hessF(x̂_j, ξ̂_j)(x_j - x_{j-1}), γ * lamBarH) - (∇ F(x_j) - ∇ F(x_{j-1}))`
(`main.tex:1444`). -/
def clipNsgdHessHessErr {Ξ : Type*} (F : E → ℝ) (gradF : E → Ξ → E)
    (hessF : E → Ξ → E →L[ℝ] E) (x₀ : E) (γ α lamG lamBarH : ℝ) (q : ℕ → ℝ)
    (ξ ξ_hat : ℕ → Ξ) (j : ℕ) : E :=
  let x := clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat
  clipVec (γ * lamBarH)
      (hessF (q j • x j + (1 - q j) • x (j - 1)) (ξ_hat j) (x j - x (j - 1))) -
    (gradient F (x j) - gradient F (x (j - 1)))

theorem clipNsgdHessHessErr_def {Ξ : Type*} (F : E → ℝ) (gradF : E → Ξ → E)
    (hessF : E → Ξ → E →L[ℝ] E) (x₀ : E) (γ α lamG lamBarH : ℝ) (q : ℕ → ℝ)
    (ξ ξ_hat : ℕ → Ξ) (j : ℕ) :
    clipNsgdHessHessErr F gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat j =
      let x := clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat
      clipVec (γ * lamBarH)
          (hessF (q j • x j + (1 - q j) • x (j - 1)) (ξ_hat j) (x j - x (j - 1))) -
        (gradient F (x j) - gradient F (x (j - 1))) := by
  rfl

omit [CompleteSpace E] in
/-- Unified normalized-step recursion `x_{t+1} = x_t - γ • normalizeVec g_t` for `Clip NSGDHess`
covering both `t = 0` (`g₀ = 0`, `x₁ = x₀`) and `t ≥ 1`. -/
theorem clipNsgdHessIterates_succ {Ξ : Type*} (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) (t : ℕ) :
    clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat (t + 1) =
      clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat t -
        γ • normalizeVec
          (clipNsgdHessMomentum gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat t) := by
  cases t with
  | zero =>
    simp [clipNsgdHessIterates_one, clipNsgdHessIterates_zero, clipNsgdHessMomentum_zero]
  | succ k =>
    exact clipNsgdHessIterates_succ_succ gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat k

/-- Unrolled momentum error identity (`main.tex:1455-1461`) for `Clip NSGDHess`. -/
theorem clipNsgdHessMomentum_sub_gradient_eq {Ξ : Type*} (F : E → ℝ) (gradF : E → Ξ → E)
    (hessF : E → Ξ → E →L[ℝ] E) (x₀ : E) {γ : ℝ} (hγ : 0 < γ) (α lamG lamBarH : ℝ)
    (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) (t : ℕ) :
    let x := clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat
    let g := clipNsgdHessMomentum gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat
    let θ := clipNsgdHessGradErr F gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat
    let ω := clipNsgdHessHessErr F gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat
    g t - gradient F (x t) =
      (1 - α) ^ t • (-gradient F x₀) +
        α • ∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) • θ j +
        ∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j + 1) • ω j := by
  intro x g θ ω
  induction t with
  | zero =>
    simp [x, g, clipNsgdHessIterates_zero, clipNsgdHessMomentum_zero]
  | succ k ih =>
    have hstep : g (k + 1) - gradient F (x (k + 1)) =
        (1 - α) • (g k - gradient F (x k)) + α • θ (k + 1) + (1 - α) • ω (k + 1) := by
      have hm : g (k + 1) = (1 - α) • (g k + clipVec (γ * lamBarH)
          (hessF (q (k + 1) • x (k + 1) + (1 - q (k + 1)) • x k)
            (ξ_hat (k + 1)) (x (k + 1) - x k))) +
          α • clipVec lamG (gradF (x (k + 1)) (ξ (k + 1))) := by
        dsimp only [g, x]
        rw [clipNsgdHessMomentum_succ, clipNsgdHessMomentumStep_eq _ _ hγ]
      have hsplit : gradient F (x (k + 1)) =
          α • gradient F (x (k + 1)) + (1 - α) • gradient F (x (k + 1)) := by
        rw [← add_smul, add_sub_cancel, one_smul]
      calc g (k + 1) - gradient F (x (k + 1))
          = (1 - α) • (g k + clipVec (γ * lamBarH)
                (hessF (q (k + 1) • x (k + 1) + (1 - q (k + 1)) • x k)
                  (ξ_hat (k + 1)) (x (k + 1) - x k))) +
              α • clipVec lamG (gradF (x (k + 1)) (ξ (k + 1))) -
              (α • gradient F (x (k + 1)) + (1 - α) • gradient F (x (k + 1))) := by
            rw [hm]; conv_lhs => rhs; rw [hsplit]
        _ = _ := by
            simp only [θ, ω, clipNsgdHessGradErr_def, clipNsgdHessHessErr_def, Nat.add_sub_cancel,
              smul_add, smul_sub]
            abel
    have h0 : (1 - α) • (1 - α) ^ k • (-gradient F x₀) =
        (1 - α) ^ (k + 1) • (-gradient F x₀) := by rw [smul_smul, pow_succ']
    have hθ_sum : (1 - α) • α • ∑ j ∈ Finset.Icc 1 k, (1 - α) ^ (k - j) • θ j +
          α • θ (k + 1) =
        α • ∑ j ∈ Finset.Icc 1 (k + 1), (1 - α) ^ (k + 1 - j) • θ j := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.sub_self, pow_zero, one_smul,
        smul_add, smul_comm (1 - α) α, Finset.smul_sum]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [smul_smul, ← pow_succ', show k - j + 1 = k + 1 - j by omega]
    have hω_sum : (1 - α) • ∑ j ∈ Finset.Icc 1 k, (1 - α) ^ (k - j + 1) • ω j +
          (1 - α) • ω (k + 1) =
        ∑ j ∈ Finset.Icc 1 (k + 1), (1 - α) ^ (k + 1 - j + 1) • ω j := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.sub_self, zero_add, pow_one,
        Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [smul_smul, ← pow_succ', show k - j + 1 + 1 = k + 1 - j + 1 by omega]
    calc g (k + 1) - gradient F (x (k + 1))
        = (1 - α) • ((1 - α) ^ k • (-gradient F x₀) +
              α • ∑ j ∈ Finset.Icc 1 k, (1 - α) ^ (k - j) • θ j +
              ∑ j ∈ Finset.Icc 1 k, (1 - α) ^ (k - j + 1) • ω j) +
            α • θ (k + 1) + (1 - α) • ω (k + 1) := by rw [hstep, ih]
      _ = (1 - α) ^ (k + 1) • (-gradient F x₀) +
            ((1 - α) • α • ∑ j ∈ Finset.Icc 1 k, (1 - α) ^ (k - j) • θ j + α • θ (k + 1)) +
            ((1 - α) • ∑ j ∈ Finset.Icc 1 k, (1 - α) ^ (k - j + 1) • ω j +
              (1 - α) • ω (k + 1)) := by
          simp only [smul_add, h0]; abel
      _ = _ := by rw [hθ_sum, hω_sum]

/-- Descent lemma for `Clip NSGDHess` (`\label{lem:descent_lemma_clipped_sgd}`,
`main.tex:1434-1483`), valid for all `T : ℕ`, `0 < γ`, and `0 < α ≤ 1`. -/
theorem clipNsgdHess_descent_lemma {Ξ : Type*} {F : E → ℝ} {L F_star γ α : ℝ}
    (hlow : IsLowerBoundedBy F F_star) (hL : HasLipschitzGradObj L F)
    (hγ : 0 < γ) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (x₀ : E) (lamG lamBarH : ℝ)
    (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) (T : ℕ) :
    let x := clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat
    let θ := clipNsgdHessGradErr F gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat
    let ω := clipNsgdHessHessErr F gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat
    let Δ₁ := F x₀ - F_star
    γ * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ + (F (x T) - F_star) ≤
      Δ₁ + γ ^ 2 * L * (T : ℝ) / 2 + (3 * γ / α) * Real.sqrt (L * Δ₁) +
        2 * γ * α * ∑ t ∈ Finset.Ico 1 T, ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) • θ j‖ +
        2 * γ * ∑ t ∈ Finset.Ico 1 T, ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j + 1) • ω j‖ := by
  intro x θ ω Δ₁
  let g := clipNsgdHessMomentum gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat
  have hbase : γ * ∑ t ∈ Finset.range T, ‖gradient F (x t)‖ + (F (x T) - F_star) ≤
      Δ₁ + 2 * γ * ∑ t ∈ Finset.range T, ‖g t - gradient F (x t)‖ +
        γ ^ 2 * L * (T : ℝ) / 2 := by
    induction T with
    | zero => simp [x, Δ₁, clipNsgdHessIterates_zero]
    | succ k ih =>
      have hstep := norm_grad_add_sub_le_of_normalized_step hL hγ.le (x k) (g k)
      have hsucc : x (k + 1) = x k - γ • normalizeVec (g k) :=
        clipNsgdHessIterates_succ gradF hessF x₀ γ α lamG lamBarH q ξ ξ_hat k
      rw [← hsucc] at hstep
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
      linarith
  have hgrad0 : ‖gradient F x₀‖ ≤ Real.sqrt (2 * L * Δ₁) :=
    Real.le_sqrt_of_sq_le (hL.norm_grad_sq_le hlow x₀)
  have herr : ∀ t : ℕ, ‖g t - gradient F (x t)‖ ≤
      (1 - α) ^ t * Real.sqrt (2 * L * Δ₁) +
        α * ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) • θ j‖ +
        ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j + 1) • ω j‖ := fun t ↦ by
    have hunroll := clipNsgdHessMomentum_sub_gradient_eq F gradF hessF x₀ hγ α lamG lamBarH q
      ξ ξ_hat t
    change g t - gradient F (x t) = _ at hunroll
    rw [hunroll]
    have htri : ‖(1 - α) ^ t • (-gradient F x₀) +
          α • ∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) • θ j +
          ∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j + 1) • ω j‖ ≤
        ‖(1 - α) ^ t • (-gradient F x₀)‖ +
          ‖α • ∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) • θ j‖ +
          ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j + 1) • ω j‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h1 : ‖(1 - α) ^ t • (-gradient F x₀)‖ ≤ (1 - α) ^ t * Real.sqrt (2 * L * Δ₁) := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα₁) t), norm_neg]
      exact mul_le_mul_of_nonneg_left hgrad0 (pow_nonneg (sub_nonneg.mpr hα₁) t)
    have h2 : ‖α • ∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) • θ j‖ =
        α * ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) • θ j‖ := by
      rw [norm_smul, Real.norm_of_nonneg hα₀.le]
    linarith
  have hdrop : ∀ (f : ℕ → ℝ), f 0 = 0 →
      ∑ t ∈ Finset.range T, f t = ∑ t ∈ Finset.Ico 1 T, f t := fun f hf0 ↦ by
    cases T with
    | zero => simp
    | succ k => rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k), hf0, zero_add]
  have hsum_err : ∑ t ∈ Finset.range T, ‖g t - gradient F (x t)‖ ≤
      (∑ t ∈ Finset.range T, (1 - α) ^ t) * Real.sqrt (2 * L * Δ₁) +
        α * ∑ t ∈ Finset.Ico 1 T, ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) • θ j‖ +
        ∑ t ∈ Finset.Ico 1 T, ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j + 1) • ω j‖ := by
    have hsum1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ herr t
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum1
    have h0θ : ‖∑ j ∈ Finset.Icc 1 0, (1 - α) ^ (0 - j) • θ j‖ = 0 := by simp
    have h0ω : ‖∑ j ∈ Finset.Icc 1 0, (1 - α) ^ (0 - j + 1) • ω j‖ = 0 := by simp
    rw [hdrop (fun t ↦ ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) • θ j‖) h0θ,
      hdrop (fun t ↦ ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j + 1) • ω j‖) h0ω] at hsum1
    exact hsum1
  have hgeom : ∑ t ∈ Finset.range T, (1 - α) ^ t ≤ 1 / α :=
    (le_div_iff₀ hα₀).mpr (finset_sum_one_sub_mul_le hα₁ T)
  have hsqrt_le : 2 * Real.sqrt (2 * L * Δ₁) ≤ 3 * Real.sqrt (L * Δ₁) := by
    have hLΔ : 0 ≤ L * Δ₁ := mul_nonneg hL.nonneg (sub_nonneg.mpr (hlow x₀))
    rw [show 2 * L * Δ₁ = 2 * (L * Δ₁) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
      have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    nlinarith [Real.sqrt_nonneg (L * Δ₁)]
  have hterm0 : 2 * γ * ((∑ t ∈ Finset.range T, (1 - α) ^ t) * Real.sqrt (2 * L * Δ₁)) ≤
      (3 * γ / α) * Real.sqrt (L * Δ₁) := by
    calc 2 * γ * ((∑ t ∈ Finset.range T, (1 - α) ^ t) * Real.sqrt (2 * L * Δ₁))
        ≤ 2 * γ * ((1 / α) * Real.sqrt (2 * L * Δ₁)) := by gcongr
      _ = (γ / α) * (2 * Real.sqrt (2 * L * Δ₁)) := by ring
      _ ≤ (γ / α) * (3 * Real.sqrt (L * Δ₁)) := by gcongr
      _ = (3 * γ / α) * Real.sqrt (L * Δ₁) := by ring
  have hmul := mul_le_mul_of_nonneg_left hsum_err (by positivity : 0 ≤ 2 * γ)
  linarith

end ClippedDescentLemma

/-! ### 2. Canonical Path Filtration, Step Conditional Expectation, and Generic Bernstein Events -/

section PathFiltrationAndCondExp

/-- Prefix projection of finite-horizon path noise `Fin (T + 1) → Ξ × Ξ × ℝ` onto steps `k ≤ n`. -/
def clipNsgdPathPrefix (Ξ : Type*) (T n : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) :
    {k : Fin (T + 1) // k.val ≤ n} → Ξ × Ξ × ℝ :=
  fun k ↦ ω k.1

theorem clipNsgdPathPrefix_def (Ξ : Type*) (T n : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) :
    clipNsgdPathPrefix Ξ T n ω = fun k ↦ ω k.1 := by rfl

private lemma measurable_clipNsgdPathPrefix (Ξ : Type*) [MeasurableSpace Ξ] (T n : ℕ) :
    Measurable (clipNsgdPathPrefix Ξ T n) :=
  measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1

/-- Natural filtration on `Fin (T + 1) → Ξ × Ξ × ℝ` revealing noise coordinates `k ≤ n`. -/
def clipNsgdPathFiltration (Ξ : Type*) [MeasurableSpace Ξ] (T : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin (T + 1) → Ξ × Ξ × ℝ)) where
  seq n := MeasurableSpace.comap (clipNsgdPathPrefix Ξ T n) inferInstance
  mono' m n hmn := by
    let restrict :
        ({k : Fin (T + 1) // k.val ≤ n} → Ξ × Ξ × ℝ) →
        ({k : Fin (T + 1) // k.val ≤ m} → Ξ × Ξ × ℝ) :=
      fun p k ↦ p ⟨k.1, k.2.trans hmn⟩
    have hm : Measurable restrict :=
      measurable_pi_iff.mpr fun k ↦
        measurable_pi_apply (⟨k.1, k.2.trans hmn⟩ : {k : Fin (T + 1) // k.val ≤ n})
    have hcomp : clipNsgdPathPrefix Ξ T m = restrict ∘ clipNsgdPathPrefix Ξ T n := rfl
    dsimp only
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le
  le' n := (measurable_clipNsgdPathPrefix Ξ T n).comap_le

theorem clipNsgdPathFiltration_apply (Ξ : Type*) [MeasurableSpace Ξ] (T n : ℕ) :
    clipNsgdPathFiltration Ξ T n =
      MeasurableSpace.comap (clipNsgdPathPrefix Ξ T n) inferInstance := by rfl

/-- Measurable equivalence splitting off coordinate `i` from `Fin (T + 1) → Ξ × Ξ × ℝ`. -/
def clipNsgdPathSplit {Ξ : Type*} [MeasurableSpace Ξ] (T : ℕ) (i : Fin (T + 1)) :
    (Fin (T + 1) → Ξ × Ξ × ℝ) ≃ᵐ (Fin T → Ξ × Ξ × ℝ) × (Ξ × Ξ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove _ i).trans MeasurableEquiv.prodComm

theorem clipNsgdPathSplit_symm_apply {Ξ : Type*} [MeasurableSpace Ξ] (T : ℕ) (i : Fin (T + 1))
    (y : Fin T → Ξ × Ξ × ℝ) (s : Ξ × Ξ × ℝ) :
    (clipNsgdPathSplit T i).symm (y, s) = Fin.insertNth i s y := by rfl

theorem measurePreserving_clipNsgdPathSplit {Ξ : Type*} [MeasurableSpace Ξ] (μ_ξ : Measure Ξ)
    [IsProbabilityMeasure μ_ξ] (T : ℕ) (i : Fin (T + 1)) :
    MeasurePreserving (clipNsgdPathSplit T i) (nsgdPathMeasure μ_ξ T)
      ((Measure.pi fun _ : Fin T ↦ nsgdStepMeasure μ_ξ).prod (nsgdStepMeasure μ_ξ)) := by
  have := isProbabilityMeasure_nsgdStepMeasure μ_ξ
  rw [nsgdPathMeasure_def]
  have mp1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (T + 1) ↦ Ξ × Ξ × ℝ) i)
      (Measure.pi fun _ : Fin (T + 1) ↦ nsgdStepMeasure μ_ξ)
      ((nsgdStepMeasure μ_ξ).prod (Measure.pi fun _ : Fin T ↦ nsgdStepMeasure μ_ξ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ nsgdStepMeasure μ_ξ) i
  exact Measure.measurePreserving_swap.comp mp1

theorem clipNsgdPathPrefix_split_symm {Ξ : Type*} [MeasurableSpace Ξ] (T j : ℕ) (hj : j < T)
    (y : Fin T → Ξ × Ξ × ℝ) (s s' : Ξ × Ξ × ℝ) :
    clipNsgdPathPrefix Ξ T j
        ((clipNsgdPathSplit T ⟨j + 1, Nat.succ_lt_succ hj⟩).symm (y, s)) =
      clipNsgdPathPrefix Ξ T j
        ((clipNsgdPathSplit T ⟨j + 1, Nat.succ_lt_succ hj⟩).symm (y, s')) := by
  let i : Fin (T + 1) := ⟨j + 1, Nat.succ_lt_succ hj⟩
  funext k
  have hne : k.1 ≠ i := fun heq ↦ by
    have hk := k.2
    have hv := congrArg Fin.val heq
    dsimp [i] at hv; omega
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
  change (Fin.insertNth (α := fun _ ↦ Ξ × Ξ × ℝ) i s y) k.1 =
    (Fin.insertNth (α := fun _ ↦ Ξ × Ξ × ℝ) i s' y) k.1
  rw [← hm, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

theorem clipNsgdPathSplit_symm_coord {Ξ : Type*} [MeasurableSpace Ξ] (T j : ℕ) (hj : j < T)
    (y : Fin T → Ξ × Ξ × ℝ) (s : Ξ × Ξ × ℝ) :
    (clipNsgdPathSplit T ⟨j + 1, Nat.succ_lt_succ hj⟩).symm (y, s)
      ⟨j + 1, Nat.succ_lt_succ hj⟩ = s := by
  rw [clipNsgdPathSplit_symm_apply]; exact Fin.insertNth_apply_same _ _ _

/-- Any `clipNsgdPathFiltration Ξ T j`-strongly measurable function into a `T2Space` is
independent of coordinate `j + 1`. -/
theorem stronglyMeasurable_const_on_clipNsgdPathSplit {Ξ β : Type*} [MeasurableSpace Ξ]
    [TopologicalSpace β] [T2Space β] {T j : ℕ} (hj : j < T)
    {U : (Fin (T + 1) → Ξ × Ξ × ℝ) → β}
    (hU : StronglyMeasurable[clipNsgdPathFiltration Ξ T j] U)
    (y : Fin T → Ξ × Ξ × ℝ) (s s' : Ξ × Ξ × ℝ) :
    U ((clipNsgdPathSplit T ⟨j + 1, Nat.succ_lt_succ hj⟩).symm (y, s)) =
      U ((clipNsgdPathSplit T ⟨j + 1, Nat.succ_lt_succ hj⟩).symm (y, s')) := by
  let e := clipNsgdPathSplit (Ξ := Ξ) T ⟨j + 1, Nat.succ_lt_succ hj⟩
  let ω₁ := e.symm (y, s)
  let ω₂ := e.symm (y, s')
  have hpre := clipNsgdPathPrefix_split_symm T j hj y s s'
  have hfn : ∀ n, hU.approx n ω₁ = hU.approx n ω₂ := fun n ↦ by
    obtain ⟨B, -, hB⟩ := @SimpleFunc.measurableSet_preimage _ _ (clipNsgdPathFiltration Ξ T j)
      (hU.approx n) {hU.approx n ω₂}
    have h2 : ω₂ ∈ clipNsgdPathPrefix Ξ T j ⁻¹' B := hB ▸ Set.mem_singleton _
    have h1 : ω₁ ∈ clipNsgdPathPrefix Ξ T j ⁻¹' B := by
      change clipNsgdPathPrefix Ξ T j (e.symm (y, s)) ∈ B
      rw [hpre]; exact h2
    rw [hB] at h1; exact Set.mem_singleton_iff.mp h1
  exact tendsto_nhds_unique (hU.tendsto_approx ω₁)
    (by simp_rw [hfn]; exact hU.tendsto_approx ω₂)

/-- Coordinate `k ≤ n` is measurable wrt `clipNsgdPathFiltration Ξ T n`. -/
theorem measurable_clipNsgdPathCoord {Ξ : Type*} [MeasurableSpace Ξ] (T n k : ℕ)
    (hk : k < T + 1) (hkn : k ≤ n) :
    Measurable[clipNsgdPathFiltration Ξ T n]
      (fun ω : Fin (T + 1) → Ξ × Ξ × ℝ ↦ ω ⟨k, hk⟩) := by
  rw [show (fun ω : Fin (T + 1) → Ξ × Ξ × ℝ ↦ ω ⟨k, hk⟩) =
      (fun p : ({k : Fin (T + 1) // k.val ≤ n} → Ξ × Ξ × ℝ) ↦ p ⟨⟨k, hk⟩, hkn⟩) ∘
        clipNsgdPathPrefix Ξ T n from rfl]
  exact (measurable_pi_apply ⟨⟨k, hk⟩, hkn⟩).comp (comap_measurable (clipNsgdPathPrefix Ξ T n))

/-- Composition of `clipVec R` with any strongly measurable map preserves strong measurability. -/
theorem stronglyMeasurable_clipVec_comp {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Ω → E}
    (hf : StronglyMeasurable[m] f) (R : ℝ) :
    StronglyMeasurable[m] (fun ω ↦ clipVec R (f ω)) := by
  simp_rw [clipVec_apply, InformationTheory.ballClip_def]
  have hset : MeasurableSet[m] {ω | ‖f ω‖ ≤ R} :=
    measurableSet_Iic.preimage hf.norm.measurable
  exact StronglyMeasurable.ite hset hf ((stronglyMeasurable_const.div hf.norm).smul hf)

/-- Adaptedness of `Clip NSGDHess` iterates (`ℱ (t - 1)`) and momentum (`ℱ t`) to
`clipNsgdPathFiltration Ξ T` for all `t ≤ T`. -/
theorem stronglyMeasurable_clipNsgdHessTrajectory_step {E Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) (γ α lamG lamBarH : ℝ) (T : ℕ) :
    ∀ t ≤ T,
      StronglyMeasurable[clipNsgdPathFiltration Ξ T (t - 1)]
        (fun ω : Fin (T + 1) → Ξ × Ξ × ℝ ↦
          clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
            (fun k ↦ nsgdPathQ T k ω) (fun k ↦ nsgdPathXi T k ω)
            (fun k ↦ nsgdPathXiHat T k ω) t) ∧
      StronglyMeasurable[clipNsgdPathFiltration Ξ T t]
        (fun ω : Fin (T + 1) → Ξ × Ξ × ℝ ↦
          clipNsgdHessMomentum gradF hessF x₀ γ α lamG lamBarH
            (fun k ↦ nsgdPathQ T k ω) (fun k ↦ nsgdPathXi T k ω)
            (fun k ↦ nsgdPathXiHat T k ω) t) := by
  intro t ht
  let ℱ := clipNsgdPathFiltration Ξ T
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [clipNsgdHessIterates_zero]; exact stronglyMeasurable_const
    · simp only [clipNsgdHessMomentum_zero]; exact stronglyMeasurable_const
  | succ k ih =>
    obtain ⟨hxk, hgk⟩ := ih (Nat.le_of_succ_le ht)
    have hxk_k := hxk.mono (ℱ.mono (Nat.sub_le k 1))
    have hxk1 : StronglyMeasurable[ℱ k]
        (fun ω ↦ clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
          (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
          (fun m ↦ nsgdPathXiHat T m ω) (k + 1)) := by
      cases k with
      | zero =>
        change StronglyMeasurable[ℱ 0] (fun _ ↦ x₀)
        exact stronglyMeasurable_const
      | succ m =>
        have hnorm_g : StronglyMeasurable[ℱ (m + 1)]
            (fun ω ↦ normalizeVec (clipNsgdHessMomentum gradF hessF x₀ γ α lamG lamBarH
              (fun j ↦ nsgdPathQ T j ω) (fun j ↦ nsgdPathXi T j ω)
              (fun j ↦ nsgdPathXiHat T j ω) (m + 1))) := by
          simp_rw [normalizeVec_def]; exact hgk.norm.inv₀.smul hgk
        simp_rw [clipNsgdHessIterates_succ_succ]
        exact hxk_k.sub (hnorm_g.const_smul γ)
    refine ⟨by simpa only [Nat.add_sub_cancel] using hxk1, ?_⟩
    have hk_lt : k + 1 < T + 1 := Nat.lt_succ_of_le ht
    have hcoord := measurable_clipNsgdPathCoord (Ξ := Ξ) T (k + 1) (k + 1) hk_lt le_rfl
    have hxi : Measurable[ℱ (k + 1)] (nsgdPathXi T (k + 1)) := by
      have heq : (nsgdPathXi (Ξ := Ξ) T (k + 1)) = fun ω ↦ (ω ⟨k + 1, hk_lt⟩).1 :=
        funext fun ω ↦ by simp only [nsgdPathXi_def, dite_eq_left hk_lt]
      rw [heq]; exact measurable_fst.comp hcoord
    have hxi_hat : Measurable[ℱ (k + 1)] (nsgdPathXiHat T (k + 1)) := by
      have heq : (nsgdPathXiHat (Ξ := Ξ) T (k + 1)) = fun ω ↦ (ω ⟨k + 1, hk_lt⟩).2.1 :=
        funext fun ω ↦ by simp only [nsgdPathXiHat_def, dite_eq_left hk_lt]
      rw [heq]; exact measurable_fst.comp (measurable_snd.comp hcoord)
    have hq : Measurable[ℱ (k + 1)] (nsgdPathQ T (k + 1)) := by
      have heq : (nsgdPathQ (Ξ := Ξ) T (k + 1)) = fun ω ↦ (ω ⟨k + 1, hk_lt⟩).2.2 :=
        funext fun ω ↦ by simp only [nsgdPathQ_def, dite_eq_left hk_lt]
      rw [heq]; exact measurable_snd.comp (measurable_snd.comp hcoord)
    have hx_curr := hxk1.mono (ℱ.mono (Nat.le_succ k))
    have hx_prev := hxk_k.mono (ℱ.mono (Nat.le_succ k))
    have hg_prev := hgk.mono (ℱ.mono (Nat.le_succ k))
    have hq_sm : StronglyMeasurable[ℱ (k + 1)] (nsgdPathQ T (k + 1)) :=
      @Measurable.stronglyMeasurable _ _ _ (ℱ (k + 1)) _ _ _ _ _ hq
    have h1q_sm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ 1 - nsgdPathQ T (k + 1) ω) :=
      @Measurable.stronglyMeasurable _ _ _ (ℱ (k + 1)) _ _ _ _ _ (measurable_const.sub hq)
    have hz := (hq_sm.smul hx_curr).add (h1q_sm.smul hx_prev)
    have hH_op := hhess_sm.comp_measurable (hz.measurable.prodMk hxi_hat)
    have hH_vec := isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      (hH_op.prodMk (hx_curr.sub hx_prev))
    have hH_clip := (stronglyMeasurable_clipVec_comp (hH_vec.const_smul γ⁻¹) lamBarH).const_smul γ
    have hgrad := hgrad_sm.comp_measurable (hx_curr.measurable.prodMk hxi)
    have hgrad_clip := stronglyMeasurable_clipVec_comp hgrad lamG
    simp_rw [clipNsgdHessMomentum_succ, clipNsgdHessMomentumStep_def]
    exact ((hg_prev.add hH_clip).const_smul (1 - α)).add (hgrad_clip.const_smul α)

/-- General step-wise conditional expectation formula on `nsgdPathMeasure μ_ξ T` for any
uniformly bounded function `φ (U ω) (ω ⟨j + 1, _⟩)` whose first argument `U` is `ℱ j`-measurable
and constant along coordinate `j + 1`. -/
theorem clipNsgdStepCondExp_ae_eq {Ξ α β : Type*} [MeasurableSpace Ξ] [MeasurableSpace α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] [CompleteSpace β]
    {μ_ξ : Measure Ξ} [IsProbabilityMeasure μ_ξ] {T j : ℕ} (hj : j < T)
    {U : (Fin (T + 1) → Ξ × Ξ × ℝ) → α}
    (hU_m : Measurable[clipNsgdPathFiltration Ξ T j] U)
    (hU_const : ∀ y s s',
      U ((clipNsgdPathSplit T ⟨j + 1, Nat.succ_lt_succ hj⟩).symm (y, s)) =
        U ((clipNsgdPathSplit T ⟨j + 1, Nat.succ_lt_succ hj⟩).symm (y, s')))
    {φ : α → (Ξ × Ξ × ℝ) → β} (hφ_sm : StronglyMeasurable (Function.uncurry φ))
    (hφ_bdd : ∃ C : ℝ, ∀ a s, ‖φ a s‖ ≤ C) :
    let μ := nsgdPathMeasure μ_ξ T
    let ℱ := clipNsgdPathFiltration Ξ T
    let d := fun ω : Fin (T + 1) → Ξ × Ξ × ℝ ↦ φ (U ω) (ω ⟨j + 1, Nat.succ_lt_succ hj⟩)
    let v := fun ω : Fin (T + 1) → Ξ × Ξ × ℝ ↦ ∫ s, φ (U ω) s ∂(nsgdStepMeasure μ_ξ)
    StronglyMeasurable[ℱ (j + 1)] d ∧
      Integrable d μ ∧
      StronglyMeasurable[ℱ j] v ∧
      μ[d | ℱ j] =ᵐ[μ] v := by
  intro μ ℱ d v
  have := isProbabilityMeasure_nsgdStepMeasure μ_ξ
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  have hnonempty_ξ : Nonempty Ξ := nonempty_of_isProbabilityMeasure μ_ξ
  let s₀ : Ξ × Ξ × ℝ := (Classical.arbitrary Ξ, Classical.arbitrary Ξ, 0)
  obtain ⟨C, hC⟩ := hφ_bdd
  have hcoord := measurable_clipNsgdPathCoord (Ξ := Ξ) T (j + 1) (j + 1)
    (Nat.succ_lt_succ hj) le_rfl
  have hd_sm : StronglyMeasurable[ℱ (j + 1)] d :=
    hφ_sm.comp_measurable ((hU_m.mono (ℱ.mono (Nat.le_succ j)) le_rfl).prodMk hcoord)
  have hd_int : Integrable d μ :=
    Integrable.of_bound (hd_sm.mono (ℱ.le (j + 1))).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ hC _ _)
  have hbar_sm : StronglyMeasurable (fun a : α ↦ ∫ s, φ a s ∂(nsgdStepMeasure μ_ξ)) :=
    hφ_sm.integral_prod_right' (ν := nsgdStepMeasure μ_ξ)
  have hv_sm : StronglyMeasurable[ℱ j] v := hbar_sm.comp_measurable hU_m
  have hv_int : Integrable v μ :=
    Integrable.of_bound (hv_sm.mono (ℱ.le j)).aestronglyMeasurable C (ae_of_all _ fun ω ↦ by
      calc ‖∫ s, φ (U ω) s ∂(nsgdStepMeasure μ_ξ)‖
          ≤ ∫ s, ‖φ (U ω) s‖ ∂(nsgdStepMeasure μ_ξ) := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : Ξ × Ξ × ℝ, C ∂(nsgdStepMeasure μ_ξ) :=
            integral_mono
              (Integrable.of_bound
                (hφ_sm.comp_measurable
                  (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
                C (ae_of_all _ fun s ↦ by rw [norm_norm]; exact hC _ s))
              (integrable_const C) (fun s ↦ hC _ s)
        _ = C := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have hce : μ[d | ℱ j] =ᵐ[μ] v := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le j) hd_int
      (fun _ _ _ ↦ hv_int.integrableOn) (fun A hA _ ↦ ?_)
      hv_sm.aestronglyMeasurable).symm
    obtain ⟨B, hB_meas, rfl⟩ := hA
    let e := clipNsgdPathSplit (Ξ := Ξ) T ⟨j + 1, Nat.succ_lt_succ hj⟩
    let μ_rest : Measure (Fin T → Ξ × Ξ × ℝ) := Measure.pi fun _ : Fin T ↦ nsgdStepMeasure μ_ξ
    let μ_step := nsgdStepMeasure μ_ξ
    have hmp := measurePreserving_clipNsgdPathSplit μ_ξ T ⟨j + 1, Nat.succ_lt_succ hj⟩
    let A_rest : Set (Fin T → Ξ × Ξ × ℝ) :=
      {y | clipNsgdPathPrefix Ξ T j (e.symm (y, s₀)) ∈ B}
    have hpre_eq : e.symm ⁻¹' (clipNsgdPathPrefix Ξ T j ⁻¹' B) = A_rest ×ˢ Set.univ := by
      ext ⟨y, s⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, A_rest, Set.mem_ofPred]
      rw [clipNsgdPathPrefix_split_symm T j hj y s s₀]
    rw [← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding d
        (clipNsgdPathPrefix Ξ T j ⁻¹' B),
      ← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding v
        (clipNsgdPathPrefix Ξ T j ⁻¹' B), hpre_eq]
    have hd_prod : IntegrableOn (fun z ↦ d (e.symm z)) (A_rest ×ˢ Set.univ)
        (μ_rest.prod μ_step) :=
      ((hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hd_int).integrableOn
    have hv_prod : IntegrableOn (fun z ↦ v (e.symm z)) (A_rest ×ˢ Set.univ)
        (μ_rest.prod μ_step) :=
      ((hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hv_int).integrableOn
    rw [setIntegral_prod _ hd_prod, setIntegral_prod _ hv_prod]
    refine setIntegral_congr_fun ?_ fun y _ ↦ ?_
    · have hA_meas : MeasurableSet (clipNsgdPathPrefix Ξ T j ⁻¹' B) :=
        (ℱ.le j) _ ⟨B, hB_meas, rfl⟩
      have he_meas : MeasurableSet (A_rest ×ˢ (Set.univ : Set (Ξ × Ξ × ℝ))) :=
        hpre_eq ▸ e.symm.measurable hA_meas
      have hsec : A_rest = (fun y ↦ (y, s₀)) ⁻¹' (A_rest ×ˢ Set.univ) := by ext y; simp
      rw [hsec]
      exact (measurable_id.prodMk measurable_const) he_meas
    · rw [setIntegral_univ, setIntegral_univ]
      have hLHS : ∀ s, d (e.symm (y, s)) = φ (U (e.symm (y, s₀))) s := fun s ↦ by
        dsimp only [d]
        rw [hU_const y s s₀, clipNsgdPathSplit_symm_coord T j hj y s]
      have hRHS : ∀ s, v (e.symm (y, s)) = ∫ s', φ (U (e.symm (y, s₀))) s' ∂μ_step := fun s ↦ by
        dsimp only [v]; rw [hU_const y s s₀]
      simp_rw [hLHS, hRHS, integral_const, probReal_univ, one_smul]
  exact ⟨hd_sm, hd_int, hv_sm, hce⟩

/-- Algebraic calibration of the Bernstein threshold (`main.tex:1562-1564, 1612`). -/
theorem bernstein_threshold_tail_eq {c G δ' : ℝ} (hc : 0 < c) (hG : 0 < G)
    (hδ₀ : 0 < δ') (hδ₁ : δ' ≤ 1 / 2) :
    let L := Real.log (2 / δ')
    let b := (c / 3 + Real.sqrt (c ^ 2 / 9 + 2 * G)) * L
    1 < L ∧ 0 < b ∧
      2 * Real.exp (-b ^ 2 / (2 * (G * L) + 2 * c * b / 3)) = δ' ∧
      b ≤ (2 / 3 * c + Real.sqrt (2 * G)) * L := by
  intro L b
  have h2δ : 4 ≤ 2 / δ' := by rw [le_div_iff₀ hδ₀]; linarith
  have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hL : 1 < L := by
    dsimp only [L]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (hexp1.trans_le h2δ)
  have hr_pos : 0 < c / 3 + Real.sqrt (c ^ 2 / 9 + 2 * G) := by positivity
  have hb_pos : 0 < b := mul_pos hr_pos (by linarith)
  have hquad : (c / 3 + Real.sqrt (c ^ 2 / 9 + 2 * G)) ^ 2 =
      2 * G + 2 * c * (c / 3 + Real.sqrt (c ^ 2 / 9 + 2 * G)) / 3 := by
    have hsq : Real.sqrt (c ^ 2 / 9 + 2 * G) ^ 2 = c ^ 2 / 9 + 2 * G :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have hden_pos : 0 < 2 * (G * L) + 2 * c * b / 3 := by positivity
  have hexp_eq : -b ^ 2 / (2 * (G * L) + 2 * c * b / 3) = -L := by
    rw [div_eq_iff hden_pos.ne']
    have hmul : b ^ 2 = (2 * (G * L) + 2 * c * b / 3) * L := by
      dsimp only [b]
      calc ((c / 3 + Real.sqrt (c ^ 2 / 9 + 2 * G)) * L) ^ 2
          = (c / 3 + Real.sqrt (c ^ 2 / 9 + 2 * G)) ^ 2 * L ^ 2 := by ring
        _ = (2 * G + 2 * c * (c / 3 + Real.sqrt (c ^ 2 / 9 + 2 * G)) / 3) * L ^ 2 := by
            rw [hquad]
        _ = _ := by ring
    linarith
  have htail : 2 * Real.exp (-b ^ 2 / (2 * (G * L) + 2 * c * b / 3)) = δ' := by
    rw [hexp_eq, Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 2 / δ')]
    field_simp [hδ₀.ne']
  have hb_le : b ≤ (2 / 3 * c + Real.sqrt (2 * G)) * L := by
    have hsqrt_add : Real.sqrt (c ^ 2 / 9 + 2 * G) ≤ c / 3 + Real.sqrt (2 * G) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq : Real.sqrt (2 * G) ^ 2 = 2 * G := Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (2 * G)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  exact ⟨hL, hb_pos, htail, hb_le⟩

/-- Generic measurability and `≥ 1 - δ'` tail bound for the Cutkosky–Bernstein event of any
uniformly bounded Hilbert-space martingale-difference sequence `W` with conditional variance
envelope `V`. -/
theorem bernstein_cutkosky_event_prob_ge {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → E} {V : ℕ → Ω → ℝ}
    (hmdW : IsMartingaleDifference W ℱ μ) {c G δ' : ℝ} (hc : 0 < c) (hG : 0 < G)
    (hδ₀ : 0 < δ') (hδ₁ : δ' ≤ 1 / 2)
    (hW_bdd : ∀ k ω, ‖W k ω‖ ≤ c) (hV_sm : ∀ k, StronglyMeasurable[ℱ k] (V k))
    (hV_nn : ∀ k ω, 0 ≤ V k ω)
    (hV_ce : ∀ k, μ[fun ω ↦ ‖W k ω‖ ^ 2 | ℱ k] =ᵐ[μ] V k) (t : ℕ) :
    let L := Real.log (2 / δ')
    let b := (c / 3 + Real.sqrt (c ^ 2 / 9 + 2 * G)) * L
    let A := {ω | |∑ k ∈ Finset.range t, cutkoskySignedProjectionSeq (fun i ↦ W i ω) k| ≤ b ∨
      G * L < ∑ k ∈ Finset.range t, V k ω}
    MeasurableSet A ∧ 1 - δ' ≤ μ.real A := by
  intro L b A
  have hmdC := cutkosky_martingale_diff hmdW
  have hmeas : MeasurableSet A := by
    have hsumC : Measurable (fun ω ↦ |∑ k ∈ Finset.range t,
        cutkoskySignedProjectionSeq (fun i ↦ W i ω) k|) :=
      continuous_abs.measurable.comp (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        (hmdC.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).measurable
    have hsumV : Measurable (fun ω ↦ ∑ k ∈ Finset.range t, V k ω) :=
      (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ (hV_sm k).mono (ℱ.le k)).measurable
    exact (measurableSet_Iic.preimage hsumC).union (measurableSet_Ioi.preimage hsumV)
  have ⟨hL, hb, htail, _⟩ := bernstein_threshold_tail_eq hc hG hδ₀ hδ₁
  have hC_bdd : ∀ k < t, ∀ᵐ ω ∂μ, |cutkoskySignedProjectionSeq (fun i ↦ W i ω) k| ≤ c :=
    fun k _ ↦ ae_of_all _ fun ω ↦ (abs_cutkosky_weight_le _ k).trans (hW_bdd k ω)
  have hC_var : ∀ k < t, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ cutkoskySignedProjectionSeq (fun i ↦ W i ω') k ^ 2 | ℱ k] ω ≤ V k ω :=
    fun k _ ↦ by
      have hCsq_int : Integrable
          (fun ω ↦ cutkoskySignedProjectionSeq (fun i ↦ W i ω) k ^ 2) μ :=
        Integrable.of_bound
          (((hmdC.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).pow 2).aestronglyMeasurable
          (c ^ 2) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_cutkosky_weight_le _ k).trans (hW_bdd k ω)) 2)
      have hWsq_int : Integrable (fun ω ↦ ‖W k ω‖ ^ 2) μ :=
        Integrable.of_bound
          (((hmdW.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).norm.pow 2).aestronglyMeasurable
          (c ^ 2) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hW_bdd k ω) 2)
      have hmono := condExp_mono hCsq_int hWsq_int (m := ℱ k) (ae_of_all _ fun ω ↦ by
        dsimp only; rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_cutkosky_weight_le _ k) 2)
      filter_upwards [hmono, hV_ce k] with ω h1 h2
      exact h1.trans_eq h2
  have hGL : 0 < G * L := mul_pos hG (zero_lt_one.trans hL)
  have hbern := martingale_bernstein_ineq hmdC hc hb hGL hC_bdd
    (fun k _ ↦ hV_sm k) (fun k _ ω ↦ hV_nn k ω) hC_var
  rw [htail] at hbern
  have hcompl : Aᶜ = {ω | b < |∑ k ∈ Finset.range t,
      cutkoskySignedProjectionSeq (fun i ↦ W i ω) k| ∧ ∑ k ∈ Finset.range t, V k ω ≤ G * L} := by
    ext ω; simp [A, not_or, not_le, not_lt]
  have h1 := probReal_compl_eq_one_sub (μ := μ) hmeas
  rw [hcompl] at h1
  exact ⟨hmeas, by linarith⟩

/-- Generic measurability and `≥ 1 - δ'` tail bound for the squared-norm fluctuation Bernstein
event of any uniformly bounded Hilbert-space martingale-difference sequence `W` with conditional
variance envelope `V`. -/
theorem bernstein_sq_diff_event_prob_ge {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → E} {V : ℕ → Ω → ℝ}
    (hmdW : IsMartingaleDifference W ℱ μ) {c G₂ δ' : ℝ} (hc : 0 < c) (hG₂ : 0 < G₂)
    (hδ₀ : 0 < δ') (hδ₁ : δ' ≤ 1 / 2)
    (hW_bdd : ∀ k ω, ‖W k ω‖ ≤ c) (hV_sm : ∀ k, StronglyMeasurable[ℱ k] (V k))
    (hV_nn : ∀ k ω, 0 ≤ V k ω) (hV_bdd : ∀ k ω, V k ω ≤ c ^ 2)
    (hV_ce : ∀ k, μ[fun ω ↦ ‖W k ω‖ ^ 2 | ℱ k] =ᵐ[μ] V k) (t : ℕ) :
    let c₂ := 2 * c ^ 2
    let L := Real.log (2 / δ')
    let b₂ := (c₂ / 3 + Real.sqrt (c₂ ^ 2 / 9 + 2 * G₂)) * L
    let A := {ω | |∑ k ∈ Finset.range t, (‖W k ω‖ ^ 2 - V k ω)| ≤ b₂ ∨
      G₂ * L < ∑ k ∈ Finset.range t, 4 * c ^ 2 * V k ω}
    MeasurableSet A ∧ 1 - δ' ≤ μ.real A := by
  intro c₂ L b₂ A
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ‖W k ω‖ ^ 2 - V k ω
  have hY_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Y k) := fun k ↦
    ((hmdW.stronglyMeasurable_succ k).norm.pow 2).sub ((hV_sm k).mono (ℱ.mono (Nat.le_succ k)))
  have hmeas : MeasurableSet A := by
    have hsumY : Measurable (fun ω ↦ |∑ k ∈ Finset.range t, Y k ω|) :=
      continuous_abs.measurable.comp (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        (hY_sm k).mono (ℱ.le (k + 1))).measurable
    have hsumV : Measurable (fun ω ↦ ∑ k ∈ Finset.range t, 4 * c ^ 2 * V k ω) :=
      (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        ((hV_sm k).mono (ℱ.le k)).const_mul _).measurable
    exact (measurableSet_Iic.preimage hsumY).union (measurableSet_Ioi.preimage hsumV)
  have hY_bdd : ∀ k ω, |Y k ω| ≤ c₂ := fun k ω ↦ by
    dsimp only [Y, c₂]
    have h1 : ‖W k ω‖ ^ 2 ≤ c ^ 2 := by
      have := hW_bdd k ω; nlinarith [norm_nonneg (W k ω)]
    exact abs_le.mpr ⟨by linarith [hV_bdd k ω, sq_nonneg ‖W k ω‖, sq_nonneg c],
      by linarith [hV_nn k ω, sq_nonneg c]⟩
  have hY_int : ∀ k, Integrable (Y k) μ := fun k ↦
    Integrable.of_bound ((hY_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable c₂
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hY_bdd k ω)
  have hWsq_int : ∀ k, Integrable (fun ω ↦ ‖W k ω‖ ^ 2) μ := fun k ↦
    Integrable.of_bound
      (((hmdW.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).norm.pow 2).aestronglyMeasurable
      (c ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have := hW_bdd k ω; nlinarith [norm_nonneg (W k ω)])
  have hV_int : ∀ k, Integrable (V k) μ := fun k ↦
    Integrable.of_bound ((hV_sm k).mono (ℱ.le k)).aestronglyMeasurable (c ^ 2)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hV_nn k ω)]; exact hV_bdd k ω)
  have hmdY : IsMartingaleDifference Y ℱ μ := by
    refine isMartingaleDifference_iff.mpr ⟨hY_sm, hY_int, fun k ↦ ?_⟩
    have hsub := condExp_sub (hWsq_int k) (hV_int k) (ℱ k)
    have hVk := condExp_of_stronglyMeasurable (ℱ.le k) (hV_sm k) (hV_int k)
    filter_upwards [hsub, hV_ce k] with ω hs hce
    change μ[(fun ω' ↦ ‖W k ω'‖ ^ 2) - V k | ℱ k] ω = 0
    rw [hs, Pi.sub_apply, hce, hVk, sub_self]
  have hc₂ : 0 < c₂ := by positivity
  have ⟨hL, hb₂, htail, _⟩ := bernstein_threshold_tail_eq hc₂ hG₂ hδ₀ hδ₁
  have hY_var : ∀ k < t, ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ Y k ω' ^ 2 | ℱ k] ω ≤ 4 * c ^ 2 * V k ω := fun k _ ↦ by
    have hYsq_int : Integrable (fun ω ↦ Y k ω ^ 2) μ :=
      Integrable.of_bound (((hY_sm k).mono (ℱ.le (k + 1))).pow 2).aestronglyMeasurable (c₂ ^ 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hY_bdd k ω) 2)
    have hdom_int : Integrable (fun ω ↦ c₂ • (‖W k ω‖ ^ 2 + V k ω)) μ :=
      ((hWsq_int k).add (hV_int k)).smul c₂
    have hmono := condExp_mono hYsq_int hdom_int (m := ℱ k) (ae_of_all _ fun ω ↦ by
      have habs : |Y k ω| ≤ ‖W k ω‖ ^ 2 + V k ω :=
        abs_le.mpr ⟨by linarith [sq_nonneg ‖W k ω‖], by linarith [hV_nn k ω]⟩
      calc Y k ω ^ 2 = |Y k ω| * |Y k ω| := by rw [← sq, sq_abs]
        _ ≤ c₂ • (‖W k ω‖ ^ 2 + V k ω) := by
            rw [smul_eq_mul]; exact mul_le_mul (hY_bdd k ω) habs (abs_nonneg _) hc₂.le)
    have hcmul := condExp_smul (m₀ := mΩ) (μ := μ) c₂ (fun ω ↦ ‖W k ω‖ ^ 2 + V k ω) (ℱ k)
    have hadd := condExp_add (hWsq_int k) (hV_int k) (ℱ k)
    have hVk := condExp_of_stronglyMeasurable (ℱ.le k) (hV_sm k) (hV_int k)
    filter_upwards [hmono, hcmul, hadd, hV_ce k] with ω hm hc' ha hce
    have h1 : μ[fun ω' ↦ c₂ • (‖W k ω'‖ ^ 2 + V k ω') | ℱ k] ω = c₂ * (2 * V k ω) := by
      change μ[c₂ • fun ω' ↦ ‖W k ω'‖ ^ 2 + V k ω' | ℱ k] ω = c₂ * (2 * V k ω)
      rw [hc', Pi.smul_apply, smul_eq_mul]
      change c₂ * μ[(fun ω' ↦ ‖W k ω'‖ ^ 2) + V k | ℱ k] ω = c₂ * (2 * V k ω)
      rw [ha, Pi.add_apply, hce, hVk]; ring
    rw [h1] at hm
    dsimp only [c₂] at hm
    linarith
  have hG₂L : 0 < G₂ * L := mul_pos hG₂ (zero_lt_one.trans hL)
  have hbern := martingale_bernstein_ineq hmdY hc₂ hb₂ hG₂L
    (fun k _ ↦ ae_of_all _ (hY_bdd k))
    (fun k _ ↦ (hV_sm k).const_mul (4 * c ^ 2))
    (fun k _ ω ↦ mul_nonneg (by positivity) (hV_nn k ω)) hY_var
  rw [htail] at hbern
  have hcompl : Aᶜ = {ω | b₂ < |∑ k ∈ Finset.range t, Y k ω| ∧
      ∑ k ∈ Finset.range t, 4 * c ^ 2 * V k ω ≤ G₂ * L} := by
    ext ω; simp [A, Y, not_or, not_le, not_lt]
  have h1 := probReal_compl_eq_one_sub (μ := μ) hmeas
  rw [hcompl] at h1
  exact ⟨hmeas, by linarith⟩

end PathFiltrationAndCondExp

/-! ### 3. High-Probability Concentration of Gradient Momentum (`lem:technical_lemma_hp_1`) -/

section GradMomentumConcentration

variable {E Ξ : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Conditional expectation `𝔼_ξ[clip(gradF(u, ξ), lamG)]` for a fixed point `u`. -/
def clipGradMean (gradF : E → Ξ → E) (μ_ξ : Measure Ξ) (lamG : ℝ) (u : E) : E :=
  ∫ ξ, clipVec lamG (gradF u ξ) ∂μ_ξ

theorem clipGradMean_def (gradF : E → Ξ → E) (μ_ξ : Measure Ξ) (lamG : ℝ) (u : E) :
    clipGradMean gradF μ_ξ lamG u = ∫ ξ, clipVec lamG (gradF u ξ) ∂μ_ξ := by rfl

/-- Conditional variance `𝔼_ξ[‖clip(gradF(u, ξ), lamG) - clipGradMean(u)‖²]` for a fixed `u`. -/
def clipGradCondVar (gradF : E → Ξ → E) (μ_ξ : Measure Ξ) (lamG : ℝ) (u : E) : ℝ :=
  ∫ ξ, ‖clipVec lamG (gradF u ξ) - clipGradMean gradF μ_ξ lamG u‖ ^ 2 ∂μ_ξ

theorem clipGradCondVar_def (gradF : E → Ξ → E) (μ_ξ : Measure Ξ) (lamG : ℝ) (u : E) :
    clipGradCondVar gradF μ_ξ lamG u =
      ∫ ξ, ‖clipVec lamG (gradF u ξ) - clipGradMean gradF μ_ξ lamG u‖ ^ 2 ∂μ_ξ := by rfl

/-- Unbiased clipped gradient increment `θ_j^u` (`main.tex:1495`) on path space. -/
def clipNsgdGradUnbiased (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (T : ℕ) (k : ℕ)
    (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : E :=
  if k < T then
    let x := clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
      (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω) (fun m ↦ nsgdPathXiHat T m ω)
    clipVec lamG (gradF (x (k + 1)) (nsgdPathXi T (k + 1) ω)) -
      clipGradMean gradF μ_ξ lamG (x (k + 1))
  else 0

/-- Weighted unbiased gradient vector `(1 - α)^{t - 1 - k} • θ_{k+1}^u` for `k < t`. -/
def clipNsgdGradWeighted (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (T t : ℕ) (k : ℕ)
    (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : E :=
  if k < t then
    (1 - α) ^ (t - 1 - k) • clipNsgdGradUnbiased gradF hessF μ_ξ x₀ γ α lamG lamBarH T k ω
  else 0

/-- Conditional variance envelope `(1 - α)^{2(t - 1 - k)} * clipGradCondVar (x_{k+1})`. -/
def clipNsgdGradVarEnv (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (T t : ℕ) (k : ℕ)
    (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : ℝ :=
  if k < t then
    let x := clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
      (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω) (fun m ↦ nsgdPathXiHat T m ω)
    (1 - α) ^ (2 * (t - 1 - k)) * clipGradCondVar gradF μ_ξ lamG (x (k + 1))
  else 0

/-- Cutkosky scalar projection `V_k^t` for the weighted unbiased gradient sum (`main.tex:1542`). -/
def clipNsgdGradCutkosky (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (T t : ℕ) (k : ℕ)
    (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : ℝ :=
  cutkoskySignedProjectionSeq
    (fun i ↦ clipNsgdGradWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t i ω) k

/-- Squared-norm martingale difference `Y_k^t` (`main.tex:1540`). -/
def clipNsgdGradSqDiff (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH : ℝ) (T t : ℕ) (k : ℕ)
    (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : ℝ :=
  ‖clipNsgdGradWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ ^ 2 -
    clipNsgdGradVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω

/-- Unconditional Bernstein event `E_{①, t}` (`\label{eq:def_event_one}`, `main.tex:1607`). -/
def clipNsgdGradEvent1 (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH p σ δ' : ℝ) (T t : ℕ) : Set (Fin (T + 1) → Ξ × Ξ × ℝ) :=
  let c₁ := 2 * lamG
  let G₁ := 18 * lamG ^ (2 - p) * σ ^ p / α
  let L := Real.log (2 / δ')
  let b₁ := (c₁ / 3 + Real.sqrt (c₁ ^ 2 / 9 + 2 * G₁)) * L
  {ω | |∑ k ∈ Finset.range t,
        clipNsgdGradCutkosky gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω| ≤ b₁ ∨
      G₁ * L < ∑ k ∈ Finset.range t,
        clipNsgdGradVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω}

/-- Unconditional Bernstein event `E_{②, t}` (`\label{eq:def_event_two}`, `main.tex:1619`). -/
def clipNsgdGradEvent2 (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (μ_ξ : Measure Ξ)
    (x₀ : E) (γ α lamG lamBarH p σ δ' : ℝ) (T t : ℕ) : Set (Fin (T + 1) → Ξ × Ξ × ℝ) :=
  let c₂ := 8 * lamG ^ 2
  let G₂ := 16 * 18 * lamG ^ (4 - p) * σ ^ p / α
  let L := Real.log (2 / δ')
  let b₂ := (c₂ / 3 + Real.sqrt (c₂ ^ 2 / 9 + 2 * G₂)) * L
  {ω | |∑ k ∈ Finset.range t,
        clipNsgdGradSqDiff gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω| ≤ b₂ ∨
      G₂ * L < ∑ k ∈ Finset.range t,
        16 * lamG ^ 2 * clipNsgdGradVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω}

private lemma clipGradCondVar_nonneg (gradF : E → Ξ → E) (μ_ξ : Measure Ξ) (lamG : ℝ) (u : E) :
    0 ≤ clipGradCondVar gradF μ_ξ lamG u :=
  integral_nonneg fun _ ↦ sq_nonneg _

section GradConcentrationProofs

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] [BorelSpace E] in
private lemma stronglyMeasurable_clipGradMean (gradF : E → Ξ → E) (μ_ξ : Measure Ξ)
    [IsProbabilityMeasure μ_ξ] (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (lamG : ℝ) : StronglyMeasurable (clipGradMean gradF μ_ξ lamG) :=
  (stronglyMeasurable_clipVec_comp hgrad_sm lamG).integral_prod_right' (ν := μ_ξ)

omit [CompleteSpace E] [BorelSpace E] in
private lemma stronglyMeasurable_clipGradCondVar (gradF : E → Ξ → E) (μ_ξ : Measure Ξ)
    [IsProbabilityMeasure μ_ξ] (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (lamG : ℝ) : StronglyMeasurable (clipGradCondVar gradF μ_ξ lamG) := by
  have hm := stronglyMeasurable_clipGradMean gradF μ_ξ hgrad_sm lamG
  have hdiff : StronglyMeasurable
      (fun p : E × Ξ ↦ ‖clipVec lamG (gradF p.1 p.2) - clipGradMean gradF μ_ξ lamG p.1‖ ^ 2) :=
    ((stronglyMeasurable_clipVec_comp hgrad_sm lamG).sub
      (hm.comp_measurable (measurable_fst : Measurable (Prod.fst : E × Ξ → E)))).norm.pow 2
  exact hdiff.integral_prod_right' (ν := μ_ξ)

omit [CompleteSpace E] [BorelSpace E] in
private lemma norm_clipNsgdGradUnbiased_le (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    {μ_ξ : Measure Ξ} [IsProbabilityMeasure μ_ξ]
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (x₀ : E) (γ α : ℝ) {lamG : ℝ} (hlamG : 0 ≤ lamG) (lamBarH : ℝ) (T k : ℕ)
    (ω : Fin (T + 1) → Ξ × Ξ × ℝ) :
    ‖clipNsgdGradUnbiased gradF hessF μ_ξ x₀ γ α lamG lamBarH T k ω‖ ≤ 2 * lamG := by
  dsimp only [clipNsgdGradUnbiased]
  split_ifs with hk
  · exact norm_clipVec_sub_expectation_le (μ := μ_ξ)
      (hgrad_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      hlamG _
  · rw [norm_zero]; linarith

omit [CompleteSpace E] [BorelSpace E] in
private lemma clipGradCondVar_le_four_sq (gradF : E → Ξ → E) {μ_ξ : Measure Ξ}
    [IsProbabilityMeasure μ_ξ] (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    {lamG : ℝ} (hlamG : 0 ≤ lamG) (u : E) :
    clipGradCondVar gradF μ_ξ lamG u ≤ 4 * lamG ^ 2 := by
  have hu_sm : StronglyMeasurable (gradF u) :=
    hgrad_sm.comp_measurable ((measurable_const : Measurable fun _ : Ξ ↦ u).prodMk measurable_id)
  have hsm : StronglyMeasurable
      (fun ξ ↦ ‖clipVec lamG (gradF u ξ) - clipGradMean gradF μ_ξ lamG u‖ ^ 2) :=
    ((stronglyMeasurable_clipVec_comp hu_sm lamG).sub stronglyMeasurable_const).norm.pow 2
  have hpt : ∀ ξ, ‖clipVec lamG (gradF u ξ) - clipGradMean gradF μ_ξ lamG u‖ ^ 2 ≤
      4 * lamG ^ 2 := fun ξ ↦ by
    have h1 : ‖clipVec lamG (gradF u ξ) - clipGradMean gradF μ_ξ lamG u‖ ≤ 2 * lamG := by
      rw [clipGradMean_def]
      exact norm_clipVec_sub_expectation_le (μ := μ_ξ) hu_sm.aestronglyMeasurable hlamG ξ
    nlinarith [norm_nonneg (clipVec lamG (gradF u ξ) - clipGradMean gradF μ_ξ lamG u)]
  calc clipGradCondVar gradF μ_ξ lamG u
      ≤ ∫ _ : Ξ, 4 * lamG ^ 2 ∂μ_ξ :=
        integral_mono
          (Integrable.of_bound hsm.aestronglyMeasurable (4 * lamG ^ 2) (ae_of_all _ fun ξ ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ξ))
          (integrable_const _) hpt
    _ = 4 * lamG ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma clipNsgdGradWeighted_properties {gradF : E → Ξ → E} {hessF : E → Ξ → E →L[ℝ] E}
    (μ_ξ : Measure Ξ) [IsProbabilityMeasure μ_ξ]
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) (γ : ℝ) {α lamG : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hlamG : 0 ≤ lamG)
    (lamBarH : ℝ) {T t : ℕ} (ht : t ≤ T) :
    let μ := nsgdPathMeasure μ_ξ T
    let ℱ := clipNsgdPathFiltration Ξ T
    let W := clipNsgdGradWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t
    let V := clipNsgdGradVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t
    IsMartingaleDifference W ℱ μ ∧
      (∀ k ω, ‖W k ω‖ ≤ 2 * lamG) ∧ (∀ k, StronglyMeasurable[ℱ k] (V k)) ∧
      (∀ k ω, 0 ≤ V k ω) ∧ (∀ k ω, V k ω ≤ 4 * lamG ^ 2) ∧
      (∀ k, μ[fun ω ↦ ‖W k ω‖ ^ 2 | ℱ k] =ᵐ[μ] V k) := by
  intro μ ℱ W V
  have := isProbabilityMeasure_nsgdStepMeasure μ_ξ
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  let X : ℕ → (Fin (T + 1) → Ξ × Ξ × ℝ) → E := fun m ω ↦
    clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
      (fun j ↦ nsgdPathQ T j ω) (fun j ↦ nsgdPathXi T j ω) (fun j ↦ nsgdPathXiHat T j ω) m
  have hx_sm : ∀ m ≤ T, StronglyMeasurable[ℱ (m - 1)] (X m) := fun m hm ↦
    (stronglyMeasurable_clipNsgdHessTrajectory_step gradF hessF hgrad_sm hhess_sm
      x₀ γ α lamG lamBarH T m hm).1
  have hpow_le : ∀ k, (1 - α) ^ k ≤ 1 := fun k ↦ pow_le_one₀ (sub_nonneg.mpr hα₁) (by linarith)
  have hW_bdd : ∀ k ω, ‖W k ω‖ ≤ 2 * lamG := fun k ω ↦ by
    dsimp only [W, clipNsgdGradWeighted]; split_ifs
    · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα₁) _)]
      exact (mul_le_mul (hpow_le _)
        (norm_clipNsgdGradUnbiased_le gradF hessF hgrad_sm x₀ γ α hlamG lamBarH T k ω)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [norm_zero]; linarith
  have hV_sm : ∀ k, StronglyMeasurable[ℱ k] (V k) := fun k ↦ by
    by_cases hkt : k < t
    · have hx1 : StronglyMeasurable[ℱ k] (X (k + 1)) := by
        simpa only [Nat.add_sub_cancel] using hx_sm (k + 1) (by omega)
      have heq : V k = fun ω ↦
          (1 - α) ^ (2 * (t - 1 - k)) * clipGradCondVar gradF μ_ξ lamG (X (k + 1) ω) :=
        funext fun ω ↦ by simp only [V, clipNsgdGradVarEnv, hkt, ↓reduceIte, X]
      rw [heq]
      exact ((stronglyMeasurable_clipGradCondVar gradF μ_ξ hgrad_sm lamG).comp_measurable
        hx1.measurable).const_mul _
    · have heq : V k = 0 := funext fun ω ↦ by
        simp only [V, clipNsgdGradVarEnv, hkt, ↓reduceIte, Pi.zero_apply]
      rw [heq]; exact stronglyMeasurable_zero
  have hV_nn : ∀ k ω, 0 ≤ V k ω := fun k ω ↦ by
    dsimp only [V, clipNsgdGradVarEnv]; split_ifs
    · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hα₁) _)
        (clipGradCondVar_nonneg gradF μ_ξ lamG _)
    · exact le_rfl
  have hV_bdd : ∀ k ω, V k ω ≤ 4 * lamG ^ 2 := fun k ω ↦ by
    dsimp only [V, clipNsgdGradVarEnv]; split_ifs
    · exact (mul_le_mul (hpow_le _) (clipGradCondVar_le_four_sq gradF hgrad_sm hlamG _)
        (clipGradCondVar_nonneg gradF μ_ξ lamG _) zero_le_one).trans_eq (one_mul _)
    · positivity
  have hstep_vec : ∀ k, StronglyMeasurable[ℱ (k + 1)] (W k) ∧ Integrable (W k) μ ∧
      μ[W k | ℱ k] =ᵐ[μ] 0 ∧ μ[fun ω ↦ ‖W k ω‖ ^ 2 | ℱ k] =ᵐ[μ] V k := fun k ↦ by
    by_cases hkt : k < t
    · have hkT : k < T := lt_of_lt_of_le hkt ht
      have hx1 : StronglyMeasurable[ℱ k] (X (k + 1)) := by
        simpa only [Nat.add_sub_cancel] using hx_sm (k + 1) hkT
      let φ : E → (Ξ × Ξ × ℝ) → E := fun u s ↦
        (1 - α) ^ (t - 1 - k) • (clipVec lamG (gradF u s.1) - clipGradMean gradF μ_ξ lamG u)
      have hφ_sm : StronglyMeasurable (Function.uncurry φ) := by
        have hg : StronglyMeasurable (fun p : E × (Ξ × Ξ × ℝ) ↦ gradF p.1 p.2.1) :=
          hgrad_sm.comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        have hm : StronglyMeasurable
            (fun p : E × (Ξ × Ξ × ℝ) ↦ clipGradMean gradF μ_ξ lamG p.1) :=
          (stronglyMeasurable_clipGradMean gradF μ_ξ hgrad_sm lamG).comp_measurable measurable_fst
        exact ((stronglyMeasurable_clipVec_comp hg lamG).sub hm).const_smul _
      have hφ_pt : ∀ u s, ‖φ u s‖ ≤ 2 * lamG := fun u s ↦ by
        dsimp only [φ]
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα₁) _)]
        have hu_sm : StronglyMeasurable (gradF u) :=
          hgrad_sm.comp_measurable ((measurable_const : Measurable fun _ : Ξ ↦ u).prodMk
            measurable_id)
        exact (mul_le_mul (hpow_le _)
          (norm_clipVec_sub_expectation_le (μ := μ_ξ) hu_sm.aestronglyMeasurable hlamG s.1)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hW_eq : W k = fun ω ↦ φ (X (k + 1) ω) (ω ⟨k + 1, Nat.succ_lt_succ hkT⟩) :=
        funext fun ω ↦ by
          simp only [W, clipNsgdGradWeighted, clipNsgdGradUnbiased, hkt, hkT, ↓reduceIte, φ, X,
            nsgdPathXi_def, dite_eq_left (Nat.succ_lt_succ hkT)]
      have hres := clipNsgdStepCondExp_ae_eq (μ_ξ := μ_ξ) hkT hx1.measurable
        (stronglyMeasurable_const_on_clipNsgdPathSplit hkT hx1) hφ_sm ⟨2 * lamG, hφ_pt⟩
      have hzero_int : ∀ u, ∫ s, φ u s ∂(nsgdStepMeasure μ_ξ) = 0 := fun u ↦ by
        dsimp only [φ]
        rw [integral_smul, nsgdStepMeasure_def,
          integral_fun_fst (f := fun ξ ↦ clipVec lamG (gradF u ξ) - clipGradMean gradF μ_ξ lamG u),
          probReal_univ, one_smul]
        have hu_sm : StronglyMeasurable (gradF u) :=
          hgrad_sm.comp_measurable ((measurable_const : Measurable fun _ : Ξ ↦ u).prodMk
            measurable_id)
        have hint_clip : Integrable (fun ξ ↦ clipVec lamG (gradF u ξ)) μ_ξ :=
          Integrable.of_bound (stronglyMeasurable_clipVec_comp hu_sm lamG).aestronglyMeasurable
            lamG (ae_of_all _ fun ξ ↦ by
              rw [clipVec_apply]; exact InformationTheory.norm_ballClip_le hlamG _)
        rw [integral_sub hint_clip (integrable_const _), integral_const, probReal_univ, one_smul,
          ← clipGradMean_def, sub_self, smul_zero]
      have hce0 : μ[W k | ℱ k] =ᵐ[μ] 0 := by
        rw [hW_eq]; filter_upwards [hres.2.2.2] with ω hω; rw [hω, hzero_int]; rfl
      let ψ : E → (Ξ × Ξ × ℝ) → ℝ := fun u s ↦ ‖φ u s‖ ^ 2
      have hψ_sm : StronglyMeasurable (Function.uncurry ψ) := hφ_sm.norm.pow 2
      have hres2 := clipNsgdStepCondExp_ae_eq (μ_ξ := μ_ξ) hkT hx1.measurable
        (stronglyMeasurable_const_on_clipNsgdPathSplit hkT hx1) (φ := ψ) hψ_sm
        ⟨4 * lamG ^ 2, fun u s ↦ by
          dsimp only [ψ]; rw [Real.norm_of_nonneg (sq_nonneg _)]
          have := hφ_pt u s; nlinarith [norm_nonneg (φ u s)]⟩
      have hsq_eq : (fun ω ↦ ‖W k ω‖ ^ 2) =
          fun ω ↦ ψ (X (k + 1) ω) (ω ⟨k + 1, Nat.succ_lt_succ hkT⟩) :=
        funext fun ω ↦ by dsimp only [ψ]; rw [hW_eq]
      have hce_sq : μ[fun ω ↦ ‖W k ω‖ ^ 2 | ℱ k] =ᵐ[μ] V k := by
        rw [hsq_eq]
        filter_upwards [hres2.2.2.2] with ω hω
        rw [hω]
        let u := X (k + 1) ω
        change ∫ s, ‖(1 - α) ^ (t - 1 - k) •
            (clipVec lamG (gradF u s.1) - clipGradMean gradF μ_ξ lamG u)‖ ^ 2
              ∂(nsgdStepMeasure μ_ξ) =
          if k < t then (1 - α) ^ (2 * (t - 1 - k)) * clipGradCondVar gradF μ_ξ lamG u else 0
        simp only [hkt, ↓reduceIte]
        simp_rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα₁) _), mul_pow,
          ← pow_mul, mul_comm (t - 1 - k) 2]
        rw [integral_const_mul, nsgdStepMeasure_def,
          integral_fun_fst (f := fun ξ ↦
            ‖clipVec lamG (gradF u ξ) - clipGradMean gradF μ_ξ lamG u‖ ^ 2),
          probReal_univ, one_smul, ← clipGradCondVar_def]
      exact ⟨hW_eq ▸ hres.1, hW_eq ▸ hres.2.1, hce0, hce_sq⟩
    · have hW0 : W k = 0 := funext fun ω ↦ by
        simp only [W, clipNsgdGradWeighted, hkt, ↓reduceIte, Pi.zero_apply]
      have hV0 : V k = 0 := funext fun ω ↦ by
        simp only [V, clipNsgdGradVarEnv, hkt, ↓reduceIte, Pi.zero_apply]
      refine ⟨hW0 ▸ stronglyMeasurable_zero, hW0 ▸ integrable_zero _ E μ,
        by rw [hW0, condExp_zero], ?_⟩
      have hsq0 : (fun ω ↦ ‖W k ω‖ ^ 2) = 0 := funext fun ω ↦ by rw [hW0]; simp
      rw [hsq0, hV0, condExp_zero]
  exact ⟨isMartingaleDifference_iff.mpr
      ⟨fun k ↦ (hstep_vec k).1, fun k ↦ (hstep_vec k).2.1, fun k ↦ (hstep_vec k).2.2.1⟩,
    hW_bdd, hV_sm, hV_nn, hV_bdd, fun k ↦ (hstep_vec k).2.2.2⟩

/-- Measurability and unconditional high-probability lower bound `1 - δ' ≤ μ.real E₁`
for `clipNsgdGradEvent1` (`main.tex:1610`). -/
theorem clipNsgdGradEvent1_prob_ge {gradF : E → Ξ → E} {hessF : E → Ξ → E →L[ℝ] E}
    {μ_ξ : Measure Ξ} [IsProbabilityMeasure μ_ξ]
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) (γ : ℝ) {α lamG p σ δ' : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hlamG : 0 < lamG)
    (hσ : 0 < σ) (hδ₀ : 0 < δ') (hδ₁ : δ' ≤ 1 / 2) (lamBarH : ℝ) {T t : ℕ} (ht : t ≤ T) :
    MeasurableSet (clipNsgdGradEvent1 gradF hessF μ_ξ x₀ γ α lamG lamBarH p σ δ' T t) ∧
      1 - δ' ≤ (nsgdPathMeasure μ_ξ T).real
        (clipNsgdGradEvent1 gradF hessF μ_ξ x₀ γ α lamG lamBarH p σ δ' T t) := by
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  have ⟨hmdW, hW_bdd, hV_sm, hV_nn, _, hV_ce⟩ :=
    clipNsgdGradWeighted_properties μ_ξ hgrad_sm hhess_sm x₀ γ hα₀.le hα₁ hlamG.le lamBarH ht
  have hG₁ : 0 < 18 * lamG ^ (2 - p) * σ ^ p / α :=
    div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hlamG _))
      (Real.rpow_pos_of_pos hσ _)) hα₀
  exact bernstein_cutkosky_event_prob_ge hmdW (by positivity : 0 < 2 * lamG) hG₁ hδ₀ hδ₁
    hW_bdd hV_sm hV_nn hV_ce t

/-- Measurability and unconditional high-probability lower bound `1 - δ' ≤ μ.real E₂`
for `clipNsgdGradEvent2` (`main.tex:1621`). -/
theorem clipNsgdGradEvent2_prob_ge {gradF : E → Ξ → E} {hessF : E → Ξ → E →L[ℝ] E}
    {μ_ξ : Measure Ξ} [IsProbabilityMeasure μ_ξ]
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) (γ : ℝ) {α lamG p σ δ' : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hlamG : 0 < lamG)
    (hσ : 0 < σ) (hδ₀ : 0 < δ') (hδ₁ : δ' ≤ 1 / 2) (lamBarH : ℝ) {T t : ℕ} (ht : t ≤ T) :
    MeasurableSet (clipNsgdGradEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p σ δ' T t) ∧
      1 - δ' ≤ (nsgdPathMeasure μ_ξ T).real
        (clipNsgdGradEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p σ δ' T t) := by
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  have ⟨hmdW, hW_bdd, hV_sm, hV_nn, hV_bdd, hV_ce⟩ :=
    clipNsgdGradWeighted_properties μ_ξ hgrad_sm hhess_sm x₀ γ hα₀.le hα₁ hlamG.le lamBarH ht
  have hG₂ : 0 < 16 * 18 * lamG ^ (4 - p) * σ ^ p / α :=
    div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hlamG _))
      (Real.rpow_pos_of_pos hσ _)) hα₀
  have hres := bernstein_sq_diff_event_prob_ge hmdW (by positivity : 0 < 2 * lamG) hG₂ hδ₀ hδ₁
    hW_bdd hV_sm hV_nn (fun k ω ↦ (hV_bdd k ω).trans_eq (by ring)) hV_ce t
  have hc2 : 2 * (2 * lamG) ^ 2 = 8 * lamG ^ 2 := by ring
  have h4c : 4 * (2 * lamG) ^ 2 = 16 * lamG ^ 2 := by ring
  have heq : clipNsgdGradEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p σ δ' T t =
      {ω | |∑ k ∈ Finset.range t,
          (‖clipNsgdGradWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ ^ 2 -
            clipNsgdGradVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω)| ≤
          ((2 * (2 * lamG) ^ 2) / 3 +
            Real.sqrt ((2 * (2 * lamG) ^ 2) ^ 2 / 9 +
              2 * (16 * 18 * lamG ^ (4 - p) * σ ^ p / α))) *
            Real.log (2 / δ') ∨
        (16 * 18 * lamG ^ (4 - p) * σ ^ p / α) * Real.log (2 / δ') <
          ∑ k ∈ Finset.range t, 4 * (2 * lamG) ^ 2 *
            clipNsgdGradVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω} := by
    ext ω
    simp only [clipNsgdGradEvent2, clipNsgdGradSqDiff, hc2, h4c]
  exact heq ▸ hres

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise deterministic implication on `clipNsgdGradEvent1 ∩ clipNsgdGradEvent2` under the
gradient-norm condition `∀ j ∈ Icc 1 t, ‖∇ F (x_j ω)‖ ≤ lamG / 2` (`main.tex:1627-1639`). -/
theorem clipNsgdGrad_sum_norm_le_on_events {F : E → ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ} {p σ : ℝ}
    (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (x₀ : E) (γ : ℝ) {α lamG δ' : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hlamG_lb : σ / α ^ (1 / p) ≤ lamG) (hδ₀ : 0 < δ') (hδ₁ : δ' ≤ 1 / 2)
    (lamBarH : ℝ) {T t : ℕ} (ht : t ≤ T) {ω : Fin (T + 1) → Ξ × Ξ × ℝ}
    (hE1 : ω ∈ clipNsgdGradEvent1 gradF hessF μ_ξ x₀ γ α lamG lamBarH p σ δ' T t)
    (hE2 : ω ∈ clipNsgdGradEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p σ δ' T t)
    (hgrad_bd : ∀ j ∈ Finset.Icc 1 t,
      ‖gradient F (clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
        (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
        (fun m ↦ nsgdPathXiHat T m ω) j)‖ ≤ lamG / 2) :
    let θ := clipNsgdHessGradErr F gradF hessF x₀ γ α lamG lamBarH
      (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω) (fun m ↦ nsgdPathXiHat T m ω)
    ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) • θ j‖ ≤ 22 * lamG * Real.log (2 / δ') := by
  intro θ
  have ⟨hp₁, hp₂, hσ, hprob, hG_mom⟩ := hG
  have := hprob
  let x := clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
    (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω) (fun m ↦ nsgdPathXiHat T m ω)
  have hαp_pos : 0 < α ^ (1 / p) := Real.rpow_pos_of_pos hα₀ _
  have hlamG : 0 < lamG := lt_of_lt_of_le (div_pos hσ hαp_pos) hlamG_lb
  set c₁ := 2 * lamG
  set G₁ := 18 * lamG ^ (2 - p) * σ ^ p / α
  set c₂ := 8 * lamG ^ 2
  set G₂ := 16 * 18 * lamG ^ (4 - p) * σ ^ p / α
  set L := Real.log (2 / δ')
  set b₁ := (c₁ / 3 + Real.sqrt (c₁ ^ 2 / 9 + 2 * G₁)) * L
  set b₂ := (c₂ / 3 + Real.sqrt (c₂ ^ 2 / 9 + 2 * G₂)) * L
  have hc₁ : 0 < c₁ := by positivity
  have hG₁ : 0 < G₁ := div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hlamG _))
    (Real.rpow_pos_of_pos hσ _)) hα₀
  have hc₂ : 0 < c₂ := by positivity
  have hG₂ : 0 < G₂ := div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hlamG _))
    (Real.rpow_pos_of_pos hσ _)) hα₀
  have ⟨hL, _, _, hb₁_le⟩ := bernstein_threshold_tail_eq hc₁ hG₁ hδ₀ hδ₁
  have ⟨_, _, _, hb₂_le⟩ := bernstein_threshold_tail_eq hc₂ hG₂ hδ₀ hδ₁
  have hL_nn : 0 ≤ L := zero_le_one.trans hL.le
  have hu_le : σ ^ p / (α * lamG ^ p) ≤ 1 := by
    have hpow := Real.rpow_le_rpow (div_pos hσ hαp_pos).le hlamG_lb (by linarith : 0 ≤ p)
    rw [Real.div_rpow hσ.le hαp_pos.le, ← Real.rpow_mul hα₀.le,
      one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one, div_le_iff₀ hα₀] at hpow
    rw [div_le_one (mul_pos hα₀ (Real.rpow_pos_of_pos hlamG p))]
    linarith
  have hG₁_le : G₁ ≤ 18 * lamG ^ 2 := by
    have hG₁_eq : G₁ = 18 * lamG ^ 2 * (σ ^ p / (α * lamG ^ p)) := by
      simp only [G₁]; rw [Real.rpow_sub hlamG, Real.rpow_two]
      field_simp [hα₀.ne', (Real.rpow_pos_of_pos hlamG p).ne']
    rw [hG₁_eq]; exact mul_le_of_le_one_right (by positivity) hu_le
  have hG₂_le : G₂ ≤ 16 * 18 * lamG ^ 4 := by
    have hG₂_eq : G₂ = 16 * 18 * lamG ^ 4 * (σ ^ p / (α * lamG ^ p)) := by
      simp only [G₂]
      rw [Real.rpow_sub hlamG, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hα₀.ne', (Real.rpow_pos_of_pos hlamG p).ne']
    rw [hG₂_eq]; exact mul_le_of_le_one_right (by positivity) hu_le
  have hgeom : ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) ≤ 1 / α := by
    rw [Finset.sum_range_reflect (fun k ↦ (1 - α) ^ k) t]
    exact (le_div_iff₀ hα₀).mpr (finset_sum_one_sub_mul_le hα₁ t)
  have hsumV_le : ∑ k ∈ Finset.range t,
      clipNsgdGradVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω ≤ G₁ := by
    have hpt : ∀ k ∈ Finset.range t,
        clipNsgdGradVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω ≤
          (1 - α) ^ (t - 1 - k) * (18 * lamG ^ (2 - p) * σ ^ p) := fun k hk ↦ by
      have hkt : k < t := Finset.mem_range.mp hk
      simp only [clipNsgdGradVarEnv, hkt, ↓reduceIte]
      have hpow_le : (1 - α) ^ (2 * (t - 1 - k)) ≤ (1 - α) ^ (t - 1 - k) := by
        rw [two_mul, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hα₁) _)
          (pow_le_one₀ (sub_nonneg.mpr hα₁) (by linarith))
      have hm := hG_mom (x (k + 1))
      have hvar_bd : clipGradCondVar gradF μ_ξ lamG (x (k + 1)) ≤ 18 * lamG ^ (2 - p) * σ ^ p :=
        integral_norm_clipVec_sub_expectation_sq_le hm.1.aestronglyMeasurable hlamG.le
          (by linarith) hp₂ (hgrad_bd (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          hm.2.2.1 hm.2.2.2
      exact mul_le_mul hpow_le hvar_bd (clipGradCondVar_nonneg gradF μ_ξ lamG _)
        (pow_nonneg (sub_nonneg.mpr hα₁) _)
    calc ∑ k ∈ Finset.range t, clipNsgdGradVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω
        ≤ ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (18 * lamG ^ (2 - p) * σ ^ p) :=
          Finset.sum_le_sum hpt
      _ = (∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k)) * (18 * lamG ^ (2 - p) * σ ^ p) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / α) * (18 * lamG ^ (2 - p) * σ ^ p) := by gcongr
      _ = G₁ := by simp only [G₁]; ring
  have h1_bd : |∑ k ∈ Finset.range t,
      clipNsgdGradCutkosky gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω| ≤ b₁ := by
    rcases hE1 with h | h
    · exact h
    · exact absurd h (not_lt.mpr (hsumV_le.trans (le_mul_of_one_le_right hG₁.le hL.le)))
  have h2_bd : |∑ k ∈ Finset.range t,
      clipNsgdGradSqDiff gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω| ≤ b₂ := by
    rcases hE2 with h | h
    · exact h
    · have hsumV2 : ∑ k ∈ Finset.range t,
          16 * lamG ^ 2 * clipNsgdGradVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω ≤ G₂ := by
        rw [← Finset.mul_sum]
        have hG₂_eq : 16 * lamG ^ 2 * G₁ = G₂ := by
          simp only [G₁, G₂]
          rw [show (4 : ℝ) - p = 2 + (2 - p) by ring, Real.rpow_add hlamG, Real.rpow_two]; ring
        rw [← hG₂_eq]; exact mul_le_mul_of_nonneg_left hsumV_le (by positivity)
      exact absurd h (not_lt.mpr (hsumV2.trans (le_mul_of_one_le_right hG₂.le hL.le)))
  let θ_b : ℕ → E := fun j ↦ clipGradMean gradF μ_ξ lamG (x j) - gradient F (x j)
  have hsum_split : ∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) • θ j =
      (∑ k ∈ Finset.range t,
        clipNsgdGradWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω) +
        ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) • θ_b (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nbij (fun j ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at hab; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨k + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by simp⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hj1 : j - 1 < t := by omega
      have hjT : j - 1 < T := by omega
      have hsucc : j - 1 + 1 = j := by omega
      simp only [clipNsgdGradWeighted, clipNsgdGradUnbiased, hj1, hjT, ↓reduceIte, hsucc,
        show t - 1 - (j - 1) = t - j by omega, ← smul_add]
      congr 1; simp only [θ, θ_b, clipNsgdHessGradErr_def, x]; abel
  have hcut := cutkosky_signed_sum_bound_two_mul
    (fun k ↦ clipNsgdGradWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω) t
  have hsq_decomp : ∑ k ∈ Finset.range t,
      ‖clipNsgdGradWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ ^ 2 =
      (∑ k ∈ Finset.range t, clipNsgdGradSqDiff gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω) +
        ∑ k ∈ Finset.range t, clipNsgdGradVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [clipNsgdGradSqDiff]; ring
  have hbias_le : ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) • θ_b (k + 1)‖ ≤ 4 * lamG * L := by
    have h2p : (2 : ℝ) ^ p ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp₂).trans_eq (by norm_num)
    have hpt : ∀ k ∈ Finset.range t, ‖(1 - α) ^ (t - 1 - k) • θ_b (k + 1)‖ ≤
        (1 - α) ^ (t - 1 - k) * (4 * σ ^ p / lamG ^ (p - 1)) := fun k hk ↦ by
      have hkt : k < t := Finset.mem_range.mp hk
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα₁) _)]
      have hm := hG_mom (x (k + 1))
      have hb_pt : ‖θ_b (k + 1)‖ ≤ 2 ^ p * σ ^ p / lamG ^ (p - 1) :=
        norm_integral_clipVec_sub_le hm.1 hm.2.1 hlamG hp₁.le
          (hgrad_bd (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hm.2.2.1 hm.2.2.2
      exact mul_le_mul_of_nonneg_left (hb_pt.trans (by gcongr))
        (pow_nonneg (sub_nonneg.mpr hα₁) _)
    have h4 : (1 / α) * (4 * σ ^ p / lamG ^ (p - 1)) ≤ 4 * lamG := by
      have heq : (1 / α) * (4 * σ ^ p / lamG ^ (p - 1)) = 4 * lamG * (σ ^ p / (α * lamG ^ p)) := by
        rw [Real.rpow_sub hlamG, Real.rpow_one]
        field_simp [hα₀.ne', hlamG.ne', (Real.rpow_pos_of_pos hlamG p).ne']
      rw [heq]; exact mul_le_of_le_one_right (by positivity) hu_le
    calc ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) • θ_b (k + 1)‖
        ≤ ∑ k ∈ Finset.range t, ‖(1 - α) ^ (t - 1 - k) • θ_b (k + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) * (4 * σ ^ p / lamG ^ (p - 1)) :=
          Finset.sum_le_sum hpt
      _ = (∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k)) * (4 * σ ^ p / lamG ^ (p - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / α) * (4 * σ ^ p / lamG ^ (p - 1)) := by gcongr
      _ ≤ 4 * lamG := h4
      _ ≤ 4 * lamG * L := le_mul_of_one_le_right (by positivity) hL.le
  have hb₁_num : b₁ ≤ (22 / 3) * lamG * L := by
    have hsqrt : Real.sqrt (2 * G₁) ≤ 6 * lamG :=
      (Real.sqrt_le_sqrt (by
        have h1 : 2 * G₁ ≤ 2 * (18 * lamG ^ 2) := mul_le_mul_of_nonneg_left hG₁_le two_pos.le
        exact h1.trans_eq (by ring))).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : 2 / 3 * c₁ + Real.sqrt (2 * G₁) ≤ (22 / 3) * lamG := by
      dsimp only [c₁]; linarith
    exact hb₁_le.trans (mul_le_mul_of_nonneg_right h1 hL_nn)
  have hb₂_num : b₂ ≤ (88 / 3) * lamG ^ 2 * L := by
    have hsqrt : Real.sqrt (2 * G₂) ≤ 24 * lamG ^ 2 :=
      (Real.sqrt_le_sqrt (by
        have h1 : 2 * G₂ ≤ 2 * (16 * 18 * lamG ^ 4) := mul_le_mul_of_nonneg_left hG₂_le two_pos.le
        exact h1.trans_eq (by ring))).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : 2 / 3 * c₂ + Real.sqrt (2 * G₂) ≤ (88 / 3) * lamG ^ 2 := by
      dsimp only [c₂]; linarith
    exact hb₂_le.trans (mul_le_mul_of_nonneg_right h1 hL_nn)
  have hsqrt_num : Real.sqrt (2 * ∑ k ∈ Finset.range t,
      ‖clipNsgdGradWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ ^ 2) ≤
      (32 / 3) * lamG * L := by
    have hL_le_sq : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hL_nn hL.le
    have h1_le_sq : (1 : ℝ) ≤ L ^ 2 := hL.le.trans hL_le_sq
    have hrad : 2 * ∑ k ∈ Finset.range t,
        ‖clipNsgdGradWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ ^ 2 ≤
        ((32 / 3) * lamG * L) ^ 2 := by
      rw [hsq_decomp]
      calc 2 * ((∑ k ∈ Finset.range t,
              clipNsgdGradSqDiff gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω) +
              ∑ k ∈ Finset.range t,
                clipNsgdGradVarEnv gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω)
          ≤ 2 * (b₂ + G₁) :=
            mul_le_mul_of_nonneg_left (add_le_add ((le_abs_self _).trans h2_bd) hsumV_le) two_pos.le
        _ ≤ 2 * ((88 / 3) * lamG ^ 2 * L + 18 * lamG ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hb₂_num hG₁_le) two_pos.le
        _ = (176 / 3) * (lamG ^ 2 * L) + 36 * (lamG ^ 2 * 1) := by ring
        _ ≤ (176 / 3) * (lamG ^ 2 * L ^ 2) + 36 * (lamG ^ 2 * L ^ 2) := by gcongr
        _ = (284 / 3) * (lamG ^ 2 * L ^ 2) := by ring
        _ ≤ (1024 / 9) * (lamG ^ 2 * L ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = ((32 / 3) * lamG * L) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))
  rw [hsum_split]
  calc ‖(∑ k ∈ Finset.range t,
          clipNsgdGradWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω) +
          ∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) • θ_b (k + 1)‖
      ≤ ‖∑ k ∈ Finset.range t,
          clipNsgdGradWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ +
          ‖∑ k ∈ Finset.range t, (1 - α) ^ (t - 1 - k) • θ_b (k + 1)‖ := norm_add_le _ _
    _ ≤ (|∑ k ∈ Finset.range t,
          clipNsgdGradCutkosky gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω| +
          Real.sqrt (2 * ∑ k ∈ Finset.range t,
            ‖clipNsgdGradWeighted gradF hessF μ_ξ x₀ γ α lamG lamBarH T t k ω‖ ^ 2)) +
          4 * lamG * L := add_le_add hcut hbias_le
    _ ≤ ((22 / 3) * lamG * L + (32 / 3) * lamG * L) + 4 * lamG * L :=
        add_le_add (add_le_add (h1_bd.trans hb₁_num) hsqrt_num) le_rfl
    _ = 22 * lamG * L := by ring

/-- Standalone high-probability concentration bound for the clipped gradient momentum sum
(`\label{lem:technical_lemma_hp_1}`, `main.tex:1523-1640`). -/
theorem hp_grad_momentum_concentration {F : E → ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ} {p σ : ℝ}
    (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) (γ : ℝ) {α lamG δ' : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hlamG_lb : σ / α ^ (1 / p) ≤ lamG) (hδ₀ : 0 < δ') (hδ₁ : δ' ≤ 1 / 2)
    (lamBarH : ℝ) {T t : ℕ} (ht : t ≤ T)
    (hgrad_bd : ∀ j ∈ Finset.Icc 1 t, ∀ᵐ ω ∂(nsgdPathMeasure μ_ξ T),
      ‖gradient F (clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
        (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
        (fun m ↦ nsgdPathXiHat T m ω) j)‖ ≤ lamG / 2) :
    1 - 2 * δ' ≤ (nsgdPathMeasure μ_ξ T).real
      {ω | ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) •
          clipNsgdHessGradErr F gradF hessF x₀ γ α lamG lamBarH
            (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
            (fun m ↦ nsgdPathXiHat T m ω) j‖ ≤ 22 * lamG * Real.log (2 / δ')} := by
  have ⟨_, _, hσ, hprob, _⟩ := hG
  have := hprob
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  let μ := nsgdPathMeasure μ_ξ T
  have hlamG : 0 < lamG := lt_of_lt_of_le (div_pos hσ (Real.rpow_pos_of_pos hα₀ _)) hlamG_lb
  let E₁ := clipNsgdGradEvent1 gradF hessF μ_ξ x₀ γ α lamG lamBarH p σ δ' T t
  let E₂ := clipNsgdGradEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p σ δ' T t
  have ⟨hE1_m, hE1_p⟩ := clipNsgdGradEvent1_prob_ge (μ_ξ := μ_ξ) (p := p) hgrad_sm hhess_sm x₀ γ
    hα₀ hα₁ hlamG hσ hδ₀ hδ₁ lamBarH ht
  have ⟨hE2_m, hE2_p⟩ := clipNsgdGradEvent2_prob_ge (μ_ξ := μ_ξ) (p := p) hgrad_sm hhess_sm x₀ γ
    hα₀ hα₁ hlamG hσ hδ₀ hδ₁ lamBarH ht
  have hinter : 1 - 2 * δ' ≤ μ.real (E₁ ∩ E₂) := by
    have hcompl_le : μ.real (E₁ ∩ E₂)ᶜ ≤ μ.real E₁ᶜ + μ.real E₂ᶜ := by
      rw [Set.compl_inter]; exact measureReal_union_le E₁ᶜ E₂ᶜ
    rw [probReal_compl_eq_one_sub (hE1_m.inter hE2_m),
      probReal_compl_eq_one_sub hE1_m, probReal_compl_eq_one_sub hE2_m] at hcompl_le
    linarith
  have hae_grad : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.Icc 1 t,
      ‖gradient F (clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
        (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
        (fun m ↦ nsgdPathXiHat T m ω) j)‖ ≤ lamG / 2 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hgrad_bd
  have hmono : μ.real (E₁ ∩ E₂) ≤ μ.real
      {ω | ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) •
          clipNsgdHessGradErr F gradF hessF x₀ γ α lamG lamBarH
            (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
            (fun m ↦ nsgdPathXiHat T m ω) j‖ ≤ 22 * lamG * Real.log (2 / δ')} := by
    refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
    filter_upwards [hae_grad] with ω hω ⟨h1, h2⟩
    exact clipNsgdGrad_sum_norm_le_on_events hG x₀ γ hα₀ hα₁ hlamG_lb hδ₀ hδ₁ lamBarH ht
      h1 h2 hω
  exact hinter.trans hmono

end GradConcentrationProofs

end GradMomentumConcentration

end Papers.arxiv_2510_10690

end
