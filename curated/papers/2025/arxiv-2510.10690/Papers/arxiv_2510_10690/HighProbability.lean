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
public import Papers.arxiv_2510_10690.HighProbabilityHess
public import Papers.arxiv_2510_10690.HighProbabilitySetup

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# High-Probability Convergence Rates and Sample Complexity of `Clip NSGDHess` (`arXiv:2510.10690`)

High-probability convergence theorem (`thm:main_theorem_hp_app`, `thm:main_theorem_hp`) and
oracle sample complexity corollary (`cor:high_probability`) for Algorithm 2 (`Clip NSGDHess`),
proved under standard Lean axioms by induction over `τ < T` on the good event `G_τ` combining
`HighProbabilitySetup` and `HighProbabilityHess`.

## Main declarations

- **Parameter schedules (`main.tex:600-613, 1777-1782`)**:
  `clipNsgdHessAlpha`, `clipNsgdHessLamG`, `clipNsgdHessLamBarH`, `clipNsgdHessStepsizeCap`.
- **High-probability convergence and sample complexity (`thm:main_theorem_hp_app`,
  `thm:main_theorem_hp`, `cor:high_probability`)**:
  `clipNsgdHess_convergence_app`, `clipNsgdHess_convergence`, `clipNsgdHess_convergence_log_ratio`,
  `clipNsgdHess_sample_complexity`.
- **Non-vacuity check**: `clipNsgdHess_convergence_witness`.

## Source correspondence

- Theorem `\label{thm:main_theorem_hp_app}` (`main.tex:1771-1798`):
  `clipNsgdHess_convergence_app`, `clipNsgdHess_convergence`, `clipNsgdHess_sample_complexity`.
- Theorem `\label{thm:main_theorem_hp}` (`main.tex:598-626`):
  `clipNsgdHess_convergence`, `clipNsgdHess_convergence_log_ratio`.
- Corollary `\label{cor:high_probability}` (`main.tex:629-635`):
  `clipNsgdHess_sample_complexity`.

## Formalization Notes

- In `main.tex:1867`, `E_T` is written for the final inductive event `E_{T-1}`, which already
  provides `γ * ∑_{t=0}^{T-1} ‖∇ F(x_t)‖ + Δ_T ≤ 2 Δ₁` with probability at least
  `1 - ((T - 1) / T) δ ≥ 1 - δ`.
- In `main.tex:1848`, `clipNsgdHess_descent_lemma` bounds the full trajectory including the initial
  term `γ ‖∇ F(x_0)‖ ≤ (√2 / 12) Δ₁ ≤ Δ₁` uniformly across both the base case `τ = 0` and `τ ≥ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_10690

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### High-Probability Parameter Schedules -/

section HighProbabilityParameters

/-- Momentum schedule `α = T ^ (-p / (2 * p - 1))` for `Clip NSGDHess`
(`main.tex:601, 1782`). -/
def clipNsgdHessAlpha (p : ℝ) (T : ℕ) : ℝ :=
  (T : ℝ) ^ (-(p / (2 * p - 1)))

theorem clipNsgdHessAlpha_def (p : ℝ) (T : ℕ) :
    clipNsgdHessAlpha p T = (T : ℝ) ^ (-(p / (2 * p - 1))) := by rfl

/-- Gradient clipping threshold `λ = max (4 * √(L * Δ₁)) (σ / α ^ (1 / p))`
(`main.tex:602, 1782`). -/
def clipNsgdHessLamG (L Δ₁ σ α p : ℝ) : ℝ :=
  max (4 * Real.sqrt (L * Δ₁)) (σ / α ^ (1 / p))

theorem clipNsgdHessLamG_def (L Δ₁ σ α p : ℝ) :
    clipNsgdHessLamG L Δ₁ σ α p = max (4 * Real.sqrt (L * Δ₁)) (σ / α ^ (1 / p)) := by rfl

/-- Normalized Hessian clipping threshold `lamBarH = 2 * (L + σ_h) / α ^ (1 / p)`
(`main.tex:595, 604, 1782`). -/
def clipNsgdHessLamBarH (L σ_h α p : ℝ) : ℝ :=
  2 * (L + σ_h) / α ^ (1 / p)

theorem clipNsgdHessLamBarH_def (L σ_h α p : ℝ) :
    clipNsgdHessLamBarH L σ_h α p = 2 * (L + σ_h) / α ^ (1 / p) := by rfl

/-- Five-term stepsize upper bound `\label{eq:stepsize_hp_part}` (`main.tex:1777`). -/
def clipNsgdHessStepsizeCap (Δ₁ L σ σ_h p : ℝ) (T : ℕ) (δ : ℝ) : ℝ :=
  let α := clipNsgdHessAlpha p T
  let log8 := Real.log (8 * (T : ℝ) / δ)
  min ((1 / 2 : ℝ) * Real.sqrt (Δ₁ / (L * (T : ℝ))))
    (min ((α / 12) * Real.sqrt (Δ₁ / L))
      (min ((1 / (1408 * α * (T : ℝ) * log8)) * Real.sqrt (Δ₁ / L))
        (min (Δ₁ / (352 * σ * α ^ ((p - 1) / p) * (T : ℝ) * log8))
          (Real.sqrt (Δ₁ * α ^ (1 / p) / (968 * (L + σ_h) * (T : ℝ) * log8))))))

theorem clipNsgdHessStepsizeCap_def (Δ₁ L σ σ_h p : ℝ) (T : ℕ) (δ : ℝ) :
    clipNsgdHessStepsizeCap Δ₁ L σ σ_h p T δ =
      let α := clipNsgdHessAlpha p T
      let log8 := Real.log (8 * (T : ℝ) / δ)
      min ((1 / 2 : ℝ) * Real.sqrt (Δ₁ / (L * (T : ℝ))))
        (min ((α / 12) * Real.sqrt (Δ₁ / L))
          (min ((1 / (1408 * α * (T : ℝ) * log8)) * Real.sqrt (Δ₁ / L))
            (min (Δ₁ / (352 * σ * α ^ ((p - 1) / p) * (T : ℝ) * log8))
              (Real.sqrt (Δ₁ * α ^ (1 / p) / (968 * (L + σ_h) * (T : ℝ) * log8)))))) := by
  rfl

/-- Canonical `Clip NSGDHess` iterate trajectory on the `T`-step product space
`Fin (T + 1) → Ξ × Ξ × ℝ`. -/
def clipNsgdHessPath {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (x₀ : E)
    (γ α lamG lamBarH : ℝ) (T m : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : E :=
  clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
    (fun k ↦ nsgdPathQ T k ω) (fun k ↦ nsgdPathXi T k ω) (fun k ↦ nsgdPathXiHat T k ω) m

theorem clipNsgdHessPath_def {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (x₀ : E)
    (γ α lamG lamBarH : ℝ) (T m : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) :
    clipNsgdHessPath gradF hessF x₀ γ α lamG lamBarH T m ω =
      clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
        (fun k ↦ nsgdPathQ T k ω) (fun k ↦ nsgdPathXi T k ω) (fun k ↦ nsgdPathXiHat T k ω) m := by
  unfold clipNsgdHessPath; rfl

/-- Canonical `Clip NSGDHess` iterate trajectory instantiated at the Theorem 2 parameter
schedules `(α, lamG, lamBarH, γ)` for failure probability `δ` and horizon `T`. -/
def clipNsgdHessScheduledPath {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (x₀ : E)
    (Δ₁ L σ σ_h p δ : ℝ) (T m : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) : E :=
  let α := clipNsgdHessAlpha p T
  clipNsgdHessPath gradF hessF x₀ (clipNsgdHessStepsizeCap Δ₁ L σ σ_h p T δ) α
    (clipNsgdHessLamG L Δ₁ σ α p) (clipNsgdHessLamBarH L σ_h α p) T m ω

theorem clipNsgdHessScheduledPath_def {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E) (x₀ : E)
    (Δ₁ L σ σ_h p δ : ℝ) (T m : ℕ) (ω : Fin (T + 1) → Ξ × Ξ × ℝ) :
    clipNsgdHessScheduledPath gradF hessF x₀ Δ₁ L σ σ_h p δ T m ω =
      let α := clipNsgdHessAlpha p T
      clipNsgdHessPath gradF hessF x₀ (clipNsgdHessStepsizeCap Δ₁ L σ σ_h p T δ) α
        (clipNsgdHessLamG L Δ₁ σ α p) (clipNsgdHessLamBarH L σ_h α p) T m ω := by
  unfold clipNsgdHessScheduledPath; rfl

end HighProbabilityParameters

/-! ### Auxiliary Bounds and Main High-Probability Convergence Theorems -/

section HighProbabilityConvergence

private lemma one_lt_log_eight_mul_div {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) :
    1 < Real.log (8 * (T : ℝ) / δ) := by
  have hT_ge : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have h8 : 8 ≤ 8 * (T : ℝ) / δ := by
    rw [le_div_iff₀ hδ₀]; nlinarith
  have hexp1 : Real.exp 1 < 8 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (hexp1.trans_le h8)

private lemma clipNsgdHessAlpha_pos {p : ℝ} {T : ℕ} (hT : 1 ≤ T) :
    0 < clipNsgdHessAlpha p T := by
  rw [clipNsgdHessAlpha_def]
  exact Real.rpow_pos_of_pos (by exact_mod_cast hT) _

private lemma clipNsgdHessAlpha_le_one {p : ℝ} (hp₁ : 1 < p) {T : ℕ} (hT : 1 ≤ T) :
    clipNsgdHessAlpha p T ≤ 1 := by
  rw [clipNsgdHessAlpha_def]
  have hT_ge : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hexp : -(p / (2 * p - 1)) ≤ 0 :=
    neg_nonpos.mpr (div_nonneg (by linarith) (by linarith))
  exact Real.rpow_le_one_of_one_le_of_nonpos hT_ge hexp

private lemma clipNsgdHessStepsizeCap_nonneg {Δ₁ L σ σ_h p : ℝ} (hΔ : 0 ≤ Δ₁) (_hL : 0 ≤ L)
    (hσ : 0 < σ) (_hσh : 0 < σ_h) (_hp₁ : 1 < p) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    0 ≤ clipNsgdHessStepsizeCap Δ₁ L σ σ_h p T δ := by
  rw [clipNsgdHessStepsizeCap_def]
  have hα := (clipNsgdHessAlpha_pos (p := p) hT).le
  have hlog := (one_lt_log_eight_mul_div hT hδ₀ hδ₁).le
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := by positivity
  refine le_min (by positivity) (le_min (by positivity) (le_min (by positivity)
    (le_min (div_nonneg hΔ (by positivity)) (Real.sqrt_nonneg _))))

private lemma clipNsgdHessStepsizeCap_pos {Δ₁ L σ σ_h p : ℝ} (hΔ : 0 < Δ₁) (hL : 0 < L)
    (hσ : 0 < σ) (hσh : 0 < σ_h) (_hp₁ : 1 < p) {T : ℕ} (hT : 1 ≤ T) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    0 < clipNsgdHessStepsizeCap Δ₁ L σ σ_h p T δ := by
  rw [clipNsgdHessStepsizeCap_def]
  have hα := clipNsgdHessAlpha_pos (p := p) hT
  have hlog := zero_lt_one.trans (one_lt_log_eight_mul_div hT hδ₀ hδ₁)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (div_pos hΔ (by positivity)) (Real.sqrt_pos.mpr (by positivity)))))

private lemma clipNsgdHessIterates_zero_step {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : E → Ξ → E) (hessF : E → Ξ → E →L[ℝ] E)
    (x₀ : E) (α lamG lamBarH : ℝ) (q : ℕ → ℝ) (ξ ξ_hat : ℕ → Ξ) (t : ℕ) :
    clipNsgdHessIterates gradF hessF x₀ 0 α lamG lamBarH q ξ ξ_hat t = x₀ := by
  induction t with
  | zero => exact clipNsgdHessIterates_zero gradF hessF x₀ 0 α lamG lamBarH q ξ ξ_hat
  | succ k ih => rw [clipNsgdHessIterates_succ, zero_smul, sub_zero, ih]

/-- General high-probability convergence theorem for `Clip NSGDHess`
(`\label{thm:main_theorem_hp_app}`, `main.tex:1771-1787`): for any `1 ≤ T`, `δ ∈ (0, 1]`, and
stepsize `0 < γ ≤ clipNsgdHessStepsizeCap Δ₁ L σ σ_h p T δ`, with probability at least `1 - δ`,
`(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖∇ F (x t ω)‖ ≤ 2 * Δ₁ / (γ * T)`. -/
theorem clipNsgdHess_convergence_app {E Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {F : E → ℝ} {L F_star p σ σ_h Δ₁ γ δ : ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hlow : IsLowerBoundedBy F F_star) (hL : HasLipschitzGradObj L F)
    (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) (hΔ : F x₀ - F_star ≤ Δ₁) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) (hγ₀ : 0 < γ)
    (hγ_le : γ ≤ clipNsgdHessStepsizeCap Δ₁ L σ σ_h p T δ) :
    let α := clipNsgdHessAlpha p T
    let lamG := clipNsgdHessLamG L Δ₁ σ α p
    let lamBarH := clipNsgdHessLamBarH L σ_h α p
    let x := fun m (ω : Fin (T + 1) → Ξ × Ξ × ℝ) ↦
      clipNsgdHessIterates gradF hessF x₀ γ α lamG lamBarH
        (fun k ↦ nsgdPathQ T k ω) (fun k ↦ nsgdPathXi T k ω) (fun k ↦ nsgdPathXiHat T k ω) m
    1 - δ ≤ (nsgdPathMeasure μ_ξ T).real
      {ω | (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ≤
        2 * Δ₁ / (γ * (T : ℝ))} := by
  intro α lamG lamBarH x
  have ⟨hp₁, hp₂, hσ, hprob_ξ, _⟩ := hG
  have ⟨_, _, hσh, _, _, _, _⟩ := hH
  have := hprob_ξ
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  let μ := nsgdPathMeasure μ_ξ T
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hΔ_nn : 0 ≤ Δ₁ := (sub_nonneg.mpr (hlow x₀)).trans hΔ
  have hL_nn : 0 ≤ L := hL.nonneg
  have hγ_t1 : γ ≤ (1 / 2 : ℝ) * Real.sqrt (Δ₁ / (L * (T : ℝ))) :=
    hγ_le.trans (min_le_left _ _)
  have hγ_t2 : γ ≤ (α / 12) * Real.sqrt (Δ₁ / L) :=
    hγ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ_t3 : γ ≤ (1 / (1408 * α * (T : ℝ) * Real.log (8 * (T : ℝ) / δ))) *
      Real.sqrt (Δ₁ / L) :=
    hγ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hγ_t4 : γ ≤ Δ₁ / (352 * σ * α ^ ((p - 1) / p) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ)) :=
    hγ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hγ_t5 : γ ≤ Real.sqrt (Δ₁ * α ^ (1 / p) /
      (968 * (L + σ_h) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ))) :=
    hγ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hsqrt1_pos : 0 < Real.sqrt (Δ₁ / (L * (T : ℝ))) := by linarith
  have hdiv_pos : 0 < Δ₁ / (L * (T : ℝ)) := Real.sqrt_pos.mp hsqrt1_pos
  have hΔ_pos : 0 < Δ₁ := by
    by_contra hcon
    have h0 : Δ₁ = 0 := le_antisymm (not_lt.mp hcon) hΔ_nn
    simp [h0] at hdiv_pos
  have hL_pos : 0 < L := by
    by_contra hcon
    have h0 : L = 0 := le_antisymm (not_lt.mp hcon) hL_nn
    simp [h0] at hdiv_pos
  have hα₀ : 0 < α := clipNsgdHessAlpha_pos hT
  have hα₁ : α ≤ 1 := clipNsgdHessAlpha_le_one hp₁ hT
  have hlog8 : 1 < Real.log (8 * (T : ℝ) / δ) := one_lt_log_eight_mul_div hT hδ₀ hδ₁
  have hlamG_pos : 0 < lamG :=
    lt_of_lt_of_le (div_pos hσ (Real.rpow_pos_of_pos hα₀ _)) (le_max_right _ _)
  have hlamG_lb : σ / α ^ (1 / p) ≤ lamG := le_max_right _ _
  have hlamG_grad : 4 * Real.sqrt (L * Δ₁) ≤ lamG := le_max_left _ _
  have hlamBarH_pos : 0 < lamBarH :=
    div_pos (mul_pos two_pos (add_pos hL_pos hσh)) (Real.rpow_pos_of_pos hα₀ _)
  have hlamH_L : 2 * γ * L ≤ γ * lamBarH := by
    have hαp_le1 : α ^ (1 / p) ≤ 1 := Real.rpow_le_one hα₀.le hα₁ (by positivity)
    have h1 : 2 * L ≤ 2 * (L + σ_h) / α ^ (1 / p) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hα₀ _)]
      nlinarith [mul_le_of_le_one_right (mul_nonneg two_pos.le hL_pos.le) hαp_le1]
    rw [show 2 * γ * L = γ * (2 * L) by ring, show γ * lamBarH = γ * (2 * (L + σ_h) / α ^ (1 / p))
      by simp only [lamBarH, clipNsgdHessLamBarH_def]]
    exact mul_le_mul_of_nonneg_left h1 hγ₀.le
  have hlamH_lb : γ * (L + σ_h) / α ^ (1 / p) ≤ γ * lamBarH := by
    have heq : γ * lamBarH = 2 * (γ * (L + σ_h) / α ^ (1 / p)) := by
      simp only [lamBarH, clipNsgdHessLamBarH_def]; ring
    rw [heq]
    linarith [div_pos (mul_pos hγ₀ (add_pos hL_pos hσh)) (Real.rpow_pos_of_pos hα₀ (1 / p))]
  let δ' : ℝ := δ / (4 * (T : ℝ))
  have hδ'₀ : 0 < δ' := by positivity
  have hδ'₁ : δ' ≤ 1 / 2 := by
    dsimp only [δ']
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (T : ℝ))]
    have h1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    nlinarith
  have h2δ' : 2 / δ' = 8 * (T : ℝ) / δ := by
    dsimp only [δ']; field_simp [hδ₀.ne']; norm_num
  have hlog2δ' : Real.log (2 / δ') = Real.log (8 * (T : ℝ) / δ) := by rw [h2δ']
  let E_ev : ℕ → Set (Fin (T + 1) → Ξ × Ξ × ℝ) := fun τ ↦
    {ω | ∀ s ≤ τ, γ * ∑ j ∈ Finset.range (s + 1), ‖gradient F (x j ω)‖ +
      (F (x (s + 1) ω) - F_star) ≤ 2 * Δ₁}
  let E1 : ℕ → Set (Fin (T + 1) → Ξ × Ξ × ℝ) := fun τ ↦
    ⋂ t ∈ Finset.Icc 1 τ, clipNsgdGradEvent1 gradF hessF μ_ξ x₀ γ α lamG lamBarH p σ δ' T t
  let E2 : ℕ → Set (Fin (T + 1) → Ξ × Ξ × ℝ) := fun τ ↦
    ⋂ t ∈ Finset.Icc 1 τ, clipNsgdGradEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p σ δ' T t
  let E3 : ℕ → Set (Fin (T + 1) → Ξ × Ξ × ℝ) := fun τ ↦
    ⋂ t ∈ Finset.Icc 1 τ, clipNsgdHessEvent1 gradF hessF μ_ξ x₀ γ α lamG lamBarH p L σ_h δ' T t
  let E4 : ℕ → Set (Fin (T + 1) → Ξ × Ξ × ℝ) := fun τ ↦
    ⋂ t ∈ Finset.Icc 1 τ, clipNsgdHessEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p L σ_h δ' T t
  let G : ℕ → Set (Fin (T + 1) → Ξ × Ξ × ℝ) := fun τ ↦
    E_ev τ ∩ E1 τ ∩ E2 τ ∩ E3 τ ∩ E4 τ
  have hx_sm_top : ∀ m ≤ T, StronglyMeasurable (x m) := fun m hm ↦
    ((stronglyMeasurable_clipNsgdHessTrajectory_step gradF hessF hgrad_sm hhess_sm
      x₀ γ α lamG lamBarH T m hm).1).mono ((clipNsgdPathFiltration Ξ T).le _)
  have hE_meas : ∀ τ < T, MeasurableSet (E_ev τ) := fun τ hτ ↦ by
    have heq : E_ev τ = ⋂ s ∈ Finset.range (τ + 1),
        {ω | γ * ∑ j ∈ Finset.range (s + 1), ‖gradient F (x j ω)‖ +
          (F (x (s + 1) ω) - F_star) ≤ 2 * Δ₁} := by
      ext ω
      simp only [E_ev, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff, Set.mem_ofPred_eq]
    rw [heq]
    refine MeasurableSet.biInter (Set.to_countable _) fun s hs ↦ ?_
    have hsT : s < T := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hτ
    have hm_sum : Measurable (fun ω ↦ γ * ∑ j ∈ Finset.range (s + 1), ‖gradient F (x j ω)‖) :=
      (Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        ((continuous_gradient_of_lipschitz hL).comp_stronglyMeasurable
          (hx_sm_top j (by have := Finset.mem_range.mp hj; omega))).norm).const_mul γ |>.measurable
    have hm_val : Measurable (fun ω ↦ F (x (s + 1) ω) - F_star) :=
      ((hL.differentiable.continuous.comp_stronglyMeasurable
        (hx_sm_top (s + 1) (by omega))).sub stronglyMeasurable_const).measurable
    exact measurableSet_Iic.preimage (hm_sum.add hm_val)
  have hE1234_meas : ∀ τ ≤ T, MeasurableSet (E1 τ) ∧ MeasurableSet (E2 τ) ∧
      MeasurableSet (E3 τ) ∧ MeasurableSet (E4 τ) := fun τ hτ ↦
    ⟨MeasurableSet.biInter (Set.to_countable _) fun t ht ↦
        (clipNsgdGradEvent1_prob_ge (μ_ξ := μ_ξ) (p := p) hgrad_sm hhess_sm x₀ γ hα₀ hα₁
          hlamG_pos hσ hδ'₀ hδ'₁ lamBarH (Finset.mem_Icc.mp ht |>.2.trans hτ)).1,
      MeasurableSet.biInter (Set.to_countable _) fun t ht ↦
        (clipNsgdGradEvent2_prob_ge (μ_ξ := μ_ξ) (p := p) hgrad_sm hhess_sm x₀ γ hα₀ hα₁
          hlamG_pos hσ hδ'₀ hδ'₁ lamBarH (Finset.mem_Icc.mp ht |>.2.trans hτ)).1,
      MeasurableSet.biInter (Set.to_countable _) fun t ht ↦
        (clipNsgdHessEvent1_prob_ge (μ_ξ := μ_ξ) (p := p) hgrad_sm hhess_sm x₀ hγ₀ hα₀ hα₁
          lamG hlamBarH_pos hL_nn hσh hδ'₀ hδ'₁ (Finset.mem_Icc.mp ht |>.2.trans hτ)).1,
      MeasurableSet.biInter (Set.to_countable _) fun t ht ↦
        (clipNsgdHessEvent2_prob_ge (μ_ξ := μ_ξ) (p := p) hgrad_sm hhess_sm x₀ hγ₀ hα₀ hα₁
          lamG hlamBarH_pos hL_nn hσh hδ'₀ hδ'₁ (Finset.mem_Icc.mp ht |>.2.trans hτ)).1⟩
  have hG_meas : ∀ τ < T, MeasurableSet (G τ) := fun τ hτ ↦ by
    obtain ⟨m1, m2, m3, m4⟩ := hE1234_meas τ hτ.le
    exact (((hE_meas τ hτ).inter m1).inter m2).inter m3 |>.inter m4
  have hterm1_bd : γ ^ 2 * L * (T : ℝ) / 2 ≤ Δ₁ / 8 := by
    have hsq : γ ^ 2 ≤ (1 / 4 : ℝ) * (Δ₁ / (L * (T : ℝ))) := by
      calc γ ^ 2 ≤ ((1 / 2 : ℝ) * Real.sqrt (Δ₁ / (L * (T : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ hγ₀.le hγ_t1 2
        _ = (1 / 4 : ℝ) * (Real.sqrt (Δ₁ / (L * (T : ℝ)))) ^ 2 := by ring
        _ = (1 / 4 : ℝ) * (Δ₁ / (L * (T : ℝ))) := by rw [Real.sq_sqrt hdiv_pos.le]
    calc γ ^ 2 * L * (T : ℝ) / 2
        ≤ (1 / 4 : ℝ) * (Δ₁ / (L * (T : ℝ))) * L * (T : ℝ) / 2 := by gcongr
      _ = Δ₁ / 8 := by field_simp [hL_pos.ne', hT_pos.ne']; norm_num
  have hterm2_bd : (3 * γ / α) * Real.sqrt (L * Δ₁) ≤ Δ₁ / 4 := by
    have hmul := mul_le_mul_of_nonneg_right hγ_t2 (Real.sqrt_nonneg (L * Δ₁))
    have hsq : Real.sqrt (Δ₁ / L) * Real.sqrt (L * Δ₁) = Δ₁ := by
      rw [← Real.sqrt_mul (div_pos hΔ_pos hL_pos).le,
        show (Δ₁ / L) * (L * Δ₁) = Δ₁ ^ 2 by field_simp [hL_pos.ne'], Real.sqrt_sq hΔ_pos.le]
    calc (3 * γ / α) * Real.sqrt (L * Δ₁)
        ≤ (3 * ((α / 12) * Real.sqrt (Δ₁ / L)) / α) * Real.sqrt (L * Δ₁) := by gcongr
      _ = (1 / 4 : ℝ) * (Real.sqrt (Δ₁ / L) * Real.sqrt (L * Δ₁)) := by
          field_simp [hα₀.ne']; ring
      _ = Δ₁ / 4 := by rw [hsq]; ring
  have hterm2_F : (3 * γ / α) * Real.sqrt (L * (F x₀ - F_star)) ≤ Δ₁ / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hΔ hL_nn))
      (by positivity)).trans hterm2_bd
  have hterm34_bd : 44 * γ * α * (T : ℝ) * lamG * Real.log (8 * (T : ℝ) / δ) ≤ Δ₁ / 8 := by
    have hLΔ_sq : Real.sqrt (Δ₁ / L) * Real.sqrt (L * Δ₁) = Δ₁ := by
      rw [← Real.sqrt_mul (div_pos hΔ_pos hL_pos).le,
        show (Δ₁ / L) * (L * Δ₁) = Δ₁ ^ 2 by field_simp [hL_pos.ne'], Real.sqrt_sq hΔ_pos.le]
    have hlog_ne : Real.log (8 * (T : ℝ) / δ) ≠ 0 := (zero_lt_one.trans hlog8).ne'
    rcases le_total (4 * Real.sqrt (L * Δ₁)) (σ / α ^ (1 / p)) with hmax | hmax
    · rw [show lamG = σ / α ^ (1 / p) from max_eq_right hmax]
      have hα_exp : α * (α ^ (1 / p))⁻¹ = α ^ ((p - 1) / p) := by
        conv_lhs => lhs; rw [← Real.rpow_one α]
        rw [← Real.rpow_neg hα₀.le, ← Real.rpow_add hα₀]
        congr 1; field_simp [show p ≠ 0 by linarith]; ring
      have hαp_ne : α ^ ((p - 1) / p) ≠ 0 := (Real.rpow_pos_of_pos hα₀ _).ne'
      have hkey (L8 : ℝ) (hL8 : L8 ≠ 0) :
          Δ₁ / (352 * σ * α ^ ((p - 1) / p) * (T : ℝ) * L8) *
            (44 * σ * α ^ ((p - 1) / p) * (T : ℝ) * L8) = Δ₁ / 8 := by
        field_simp [hσ.ne', hαp_ne, hT_pos.ne', hL8]; norm_num
      have hmul := mul_le_mul_of_nonneg_right hγ_t4
        (by positivity : 0 ≤ 44 * α * (T : ℝ) * (σ / α ^ (1 / p)) * Real.log (8 * (T : ℝ) / δ))
      calc 44 * γ * α * (T : ℝ) * (σ / α ^ (1 / p)) * Real.log (8 * (T : ℝ) / δ)
          = γ * (44 * α * (T : ℝ) * (σ / α ^ (1 / p)) * Real.log (8 * (T : ℝ) / δ)) := by ring
        _ ≤ Δ₁ / (352 * σ * α ^ ((p - 1) / p) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ)) *
            (44 * α * (T : ℝ) * (σ / α ^ (1 / p)) * Real.log (8 * (T : ℝ) / δ)) := hmul
        _ = Δ₁ / (352 * σ * α ^ ((p - 1) / p) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ)) *
            (44 * σ * α ^ ((p - 1) / p) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ)) := by
              rw [show 44 * α * (T : ℝ) * (σ / α ^ (1 / p)) * Real.log (8 * (T : ℝ) / δ) =
                44 * σ * (α * (α ^ (1 / p))⁻¹) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ) by ring,
                hα_exp]
        _ = Δ₁ / 8 := hkey _ hlog_ne
    · rw [show lamG = 4 * Real.sqrt (L * Δ₁) from max_eq_left hmax]
      have hkey (L8 : ℝ) (hL8 : L8 ≠ 0) :
          (1 / (1408 * α * (T : ℝ) * L8)) * Real.sqrt (Δ₁ / L) *
            (44 * α * (T : ℝ) * (4 * Real.sqrt (L * Δ₁)) * L8) =
          (176 / 1408 : ℝ) * (Real.sqrt (Δ₁ / L) * Real.sqrt (L * Δ₁)) := by
        field_simp [hα₀.ne', hT_pos.ne', hL8]; ring
      have hmul := mul_le_mul_of_nonneg_right hγ_t3
        (by positivity : 0 ≤ 44 * α * (T : ℝ) * (4 * Real.sqrt (L * Δ₁)) *
          Real.log (8 * (T : ℝ) / δ))
      calc 44 * γ * α * (T : ℝ) * (4 * Real.sqrt (L * Δ₁)) * Real.log (8 * (T : ℝ) / δ)
          = γ * (44 * α * (T : ℝ) * (4 * Real.sqrt (L * Δ₁)) *
              Real.log (8 * (T : ℝ) / δ)) := by ring
        _ ≤ (1 / (1408 * α * (T : ℝ) * Real.log (8 * (T : ℝ) / δ))) * Real.sqrt (Δ₁ / L) *
              (44 * α * (T : ℝ) * (4 * Real.sqrt (L * Δ₁)) * Real.log (8 * (T : ℝ) / δ)) := hmul
        _ = (176 / 1408 : ℝ) * (Real.sqrt (Δ₁ / L) * Real.sqrt (L * Δ₁)) := hkey _ hlog_ne
        _ = Δ₁ / 8 := by rw [hLΔ_sq]; ring
  have hterm5_bd : 118 * γ * (T : ℝ) * (γ * lamBarH) * Real.log (8 * (T : ℝ) / δ) ≤ Δ₁ / 4 := by
    have hsq : γ ^ 2 ≤ Δ₁ * α ^ (1 / p) /
        (968 * (L + σ_h) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ)) := by
      calc γ ^ 2 ≤ (Real.sqrt (Δ₁ * α ^ (1 / p) /
              (968 * (L + σ_h) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ)))) ^ 2 :=
            pow_le_pow_left₀ hγ₀.le hγ_t5 2
        _ = Δ₁ * α ^ (1 / p) /
              (968 * (L + σ_h) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ)) :=
            Real.sq_sqrt (by positivity)
    have heq : 118 * γ * (T : ℝ) * (γ * lamBarH) * Real.log (8 * (T : ℝ) / δ) =
        γ ^ 2 * (236 * (L + σ_h) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ) / α ^ (1 / p)) := by
      simp only [lamBarH, clipNsgdHessLamBarH_def]; ring
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_right hsq
      (by positivity : 0 ≤ 236 * (L + σ_h) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ) / α ^ (1 / p))
    have hlog_ne : Real.log (8 * (T : ℝ) / δ) ≠ 0 := (zero_lt_one.trans hlog8).ne'
    have hLσ_ne : L + σ_h ≠ 0 := (add_pos hL_pos hσh).ne'
    have hαp_ne : α ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hα₀ _).ne'
    have hkey (L8 : ℝ) (hL8 : L8 ≠ 0) :
        Δ₁ * α ^ (1 / p) / (968 * (L + σ_h) * (T : ℝ) * L8) *
          (236 * (L + σ_h) * (T : ℝ) * L8 / α ^ (1 / p)) = (236 / 968 : ℝ) * Δ₁ := by
      field_simp [hLσ_ne, hT_pos.ne', hL8, hαp_ne]
    refine h1.trans ?_
    rw [hkey _ hlog_ne]
    linarith
  have hind : ∀ τ < T, 1 - (τ : ℝ) * δ / (T : ℝ) ≤ μ.real (G τ) := by
    intro τ hτ
    induction τ with
    | zero =>
      have hG0 : G 0 = Set.univ := by
        ext ω
        simp only [G, E_ev, E1, E2, E3, E4, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1),
          Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.notMem_empty,
          IsEmpty.forall_iff, implies_true, and_true, Set.mem_univ, iff_true]
        intro s hs
        obtain rfl : s = 0 := by omega
        have hdes := clipNsgdHess_descent_lemma hlow hL hγ₀ hα₀ hα₁ gradF hessF x₀ lamG
          lamBarH (fun k ↦ nsgdPathQ T k ω) (fun k ↦ nsgdPathXi T k ω)
          (fun k ↦ nsgdPathXiHat T k ω) 1
        simp only [Finset.Ico_eq_empty_of_le (le_refl 1), Finset.sum_empty, mul_zero,
          add_zero, Nat.cast_one] at hdes
        have hγL1 : γ ^ 2 * L * 1 / 2 ≤ γ ^ 2 * L * (T : ℝ) / 2 := by
          have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
          gcongr
        dsimp only [x]
        linarith [hdes, hΔ, hγL1, hterm1_bd, hterm2_F]
      rw [hG0, probReal_univ, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    | succ k ih =>
      have hkT : k < T := Nat.lt_of_succ_lt hτ
      have ihk := ih hkT
      let E₁' := clipNsgdGradEvent1 gradF hessF μ_ξ x₀ γ α lamG lamBarH p σ δ' T (k + 1)
      let E₂' := clipNsgdGradEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p σ δ' T (k + 1)
      let E₅' := clipNsgdHessEvent1 gradF hessF μ_ξ x₀ γ α lamG lamBarH p L σ_h δ' T (k + 1)
      let E₆' := clipNsgdHessEvent2 gradF hessF μ_ξ x₀ γ α lamG lamBarH p L σ_h δ' T (k + 1)
      have ⟨hE1_m, hE1_p⟩ := clipNsgdGradEvent1_prob_ge (μ_ξ := μ_ξ) (p := p) hgrad_sm hhess_sm
        x₀ γ hα₀ hα₁ hlamG_pos hσ hδ'₀ hδ'₁ lamBarH hτ.le
      have ⟨hE2_m, hE2_p⟩ := clipNsgdGradEvent2_prob_ge (μ_ξ := μ_ξ) (p := p) hgrad_sm hhess_sm
        x₀ γ hα₀ hα₁ hlamG_pos hσ hδ'₀ hδ'₁ lamBarH hτ.le
      have ⟨hE5_m, hE5_p⟩ := clipNsgdHessEvent1_prob_ge (μ_ξ := μ_ξ) (p := p) hgrad_sm hhess_sm
        x₀ hγ₀ hα₀ hα₁ lamG hlamBarH_pos hL_nn hσh hδ'₀ hδ'₁ hτ.le
      have ⟨hE6_m, hE6_p⟩ := clipNsgdHessEvent2_prob_ge (μ_ξ := μ_ξ) (p := p) hgrad_sm hhess_sm
        x₀ hγ₀ hα₀ hα₁ lamG hlamBarH_pos hL_nn hσh hδ'₀ hδ'₁ hτ.le
      have hsub : G k ∩ E₁' ∩ E₂' ∩ E₅' ∩ E₆' ⊆ G (k + 1) := by
        intro ω ⟨⟨⟨⟨hGk, h1⟩, h2⟩, h5⟩, h6⟩
        obtain ⟨⟨⟨⟨hEk, hE1k⟩, hE2k⟩, hE3k⟩, hE4k⟩ := hGk
        have hIcc_eq : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) :=
          Finset.ext fun n ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hE1_succ : ω ∈ E1 (k + 1) := by
          simp only [E1, hIcc_eq, Finset.mem_insert, Set.mem_iInter, forall_eq_or_imp]
          exact ⟨h1, fun t ht ↦ Set.mem_iInter₂.mp hE1k t ht⟩
        have hE2_succ : ω ∈ E2 (k + 1) := by
          simp only [E2, hIcc_eq, Finset.mem_insert, Set.mem_iInter, forall_eq_or_imp]
          exact ⟨h2, fun t ht ↦ Set.mem_iInter₂.mp hE2k t ht⟩
        have hE3_succ : ω ∈ E3 (k + 1) := by
          simp only [E3, hIcc_eq, Finset.mem_insert, Set.mem_iInter, forall_eq_or_imp]
          exact ⟨h5, fun t ht ↦ Set.mem_iInter₂.mp hE3k t ht⟩
        have hE4_succ : ω ∈ E4 (k + 1) := by
          simp only [E4, hIcc_eq, Finset.mem_insert, Set.mem_iInter, forall_eq_or_imp]
          exact ⟨h6, fun t ht ↦ Set.mem_iInter₂.mp hE4k t ht⟩
        have hgrad_bd : ∀ j ∈ Finset.Icc 1 (k + 1), ‖gradient F (x j ω)‖ ≤ lamG / 2 :=
          fun j hj ↦ by
            rw [Finset.mem_Icc] at hj
            have hEj := hEk (j - 1) (by omega)
            rw [Nat.sub_add_cancel hj.1] at hEj
            have hsum_nn : 0 ≤ γ * ∑ i ∈ Finset.range j, ‖gradient F (x i ω)‖ :=
              mul_nonneg hγ₀.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            have hgap : F (x j ω) - F_star ≤ 2 * Δ₁ := by linarith
            have hsq := (hL.norm_grad_sq_le hlow (x j ω)).trans
              (mul_le_mul_of_nonneg_left hgap (mul_nonneg two_pos.le hL_nn))
            have hnorm_le : ‖gradient F (x j ω)‖ ≤ 2 * Real.sqrt (L * Δ₁) := by
              rw [show 2 * L * (2 * Δ₁) = 2 ^ 2 * (L * Δ₁) by ring] at hsq
              have h1 := (Real.le_sqrt_of_sq_le hsq).trans_eq
                (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2) _)
              simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using h1
            linarith [hlamG_grad]
        have hE_succ : ω ∈ E_ev (k + 1) := by
          intro s hs
          by_cases hsk : s ≤ k
          · exact hEk s hsk
          · obtain rfl : s = k + 1 := by omega
            have hdes := clipNsgdHess_descent_lemma hlow hL hγ₀ hα₀ hα₁ gradF hessF x₀ lamG
              lamBarH (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
              (fun m ↦ nsgdPathXiHat T m ω) (k + 2)
            have hθ_sum : ∀ t ∈ Finset.Ico 1 (k + 2),
                ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) •
                  clipNsgdHessGradErr F gradF hessF x₀ γ α lamG lamBarH
                    (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
                    (fun m ↦ nsgdPathXiHat T m ω) j‖ ≤ 22 * lamG * Real.log (8 * (T : ℝ) / δ) :=
              fun t ht ↦ by
                rw [Finset.mem_Ico] at ht
                have ht_icc : t ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨ht.1, by omega⟩
                rw [← hlog2δ']
                exact clipNsgdGrad_sum_norm_le_on_events hG x₀ γ hα₀ hα₁ hlamG_lb hδ'₀ hδ'₁
                  lamBarH (by omega : t ≤ T) (Set.mem_iInter₂.mp hE1_succ t ht_icc)
                  (Set.mem_iInter₂.mp hE2_succ t ht_icc) fun j hj ↦
                    hgrad_bd j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
                      (Finset.mem_Icc.mp hj).2.trans (by omega)⟩)
            have hω_sum : ∀ t ∈ Finset.Ico 1 (k + 2),
                ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j + 1) •
                  clipNsgdHessHessErr F gradF hessF x₀ γ α lamG lamBarH
                    (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
                    (fun m ↦ nsgdPathXiHat T m ω) j‖ ≤
                  59 * (γ * lamBarH) * Real.log (8 * (T : ℝ) / δ) :=
              fun t ht ↦ by
                rw [Finset.mem_Ico] at ht
                have ht_icc : t ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨ht.1, by omega⟩
                rw [← hlog2δ']
                exact clipNsgdHess_sum_norm_le_on_events hL hH hhess_sm x₀ hγ₀ hα₀ hα₁ hlamH_L
                  hlamH_lb hδ'₀ hδ'₁ (by omega : t ≤ T) (Set.mem_iInter₂.mp hE3_succ t ht_icc)
                  (Set.mem_iInter₂.mp hE4_succ t ht_icc)
            have hsum_θ : 2 * γ * α * ∑ t ∈ Finset.Ico 1 (k + 2),
                ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j) •
                  clipNsgdHessGradErr F gradF hessF x₀ γ α lamG lamBarH
                    (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
                    (fun m ↦ nsgdPathXiHat T m ω) j‖ ≤ Δ₁ / 8 := by
              have h1 := Finset.sum_le_sum hθ_sum
              simp only [Finset.sum_const, Nat.card_Ico,
                show k + 2 - 1 = k + 1 by omega, nsmul_eq_mul] at h1
              have hkT_cast : ((k + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hτ.le
              calc _
                  ≤ 2 * γ * α * (((k + 1 : ℕ) : ℝ) * (22 * lamG * Real.log (8 * (T : ℝ) / δ))) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ ≤ 2 * γ * α * ((T : ℝ) * (22 * lamG * Real.log (8 * (T : ℝ) / δ))) := by
                    gcongr
                _ = 44 * γ * α * (T : ℝ) * lamG * Real.log (8 * (T : ℝ) / δ) := by ring
                _ ≤ Δ₁ / 8 := hterm34_bd
            have hsum_ω : 2 * γ * ∑ t ∈ Finset.Ico 1 (k + 2),
                ‖∑ j ∈ Finset.Icc 1 t, (1 - α) ^ (t - j + 1) •
                  clipNsgdHessHessErr F gradF hessF x₀ γ α lamG lamBarH
                    (fun m ↦ nsgdPathQ T m ω) (fun m ↦ nsgdPathXi T m ω)
                    (fun m ↦ nsgdPathXiHat T m ω) j‖ ≤ Δ₁ / 4 := by
              have h1 := Finset.sum_le_sum hω_sum
              simp only [Finset.sum_const, Nat.card_Ico,
                show k + 2 - 1 = k + 1 by omega, nsmul_eq_mul] at h1
              have hkT_cast : ((k + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hτ.le
              calc _
                  ≤ 2 * γ * (((k + 1 : ℕ) : ℝ) *
                      (59 * (γ * lamBarH) * Real.log (8 * (T : ℝ) / δ))) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ ≤ 2 * γ * ((T : ℝ) * (59 * (γ * lamBarH) * Real.log (8 * (T : ℝ) / δ))) := by
                    gcongr
                _ = 118 * γ * (T : ℝ) * (γ * lamBarH) * Real.log (8 * (T : ℝ) / δ) := by ring
                _ ≤ Δ₁ / 4 := hterm5_bd
            have hquad : γ ^ 2 * L * ((k + 2 : ℕ) : ℝ) / 2 ≤ Δ₁ / 8 := by
              have hk2T : ((k + 2 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hτ
              calc γ ^ 2 * L * ((k + 2 : ℕ) : ℝ) / 2
                  ≤ γ ^ 2 * L * (T : ℝ) / 2 := by gcongr
                _ ≤ Δ₁ / 8 := hterm1_bd
            dsimp only [x]
            linarith [hdes, hΔ, hquad, hterm2_F, hsum_θ, hsum_ω]
        exact ⟨⟨⟨⟨hE_succ, hE1_succ⟩, hE2_succ⟩, hE3_succ⟩, hE4_succ⟩
      have hprob_inter : 1 - ((k + 1 : ℕ) : ℝ) * δ / (T : ℝ) ≤
          μ.real (G k ∩ E₁' ∩ E₂' ∩ E₅' ∩ E₆') := by
        have hm := (((hG_meas k hkT).inter hE1_m).inter hE2_m).inter hE5_m |>.inter hE6_m
        have hcomp : μ.real (G k ∩ E₁' ∩ E₂' ∩ E₅' ∩ E₆')ᶜ ≤
            μ.real (G k)ᶜ + μ.real E₁'ᶜ + μ.real E₂'ᶜ + μ.real E₅'ᶜ + μ.real E₆'ᶜ := by
          have h1 := measureReal_union_le (μ := μ) (G k ∩ E₁' ∩ E₂' ∩ E₅')ᶜ E₆'ᶜ
          have h2 := measureReal_union_le (μ := μ) (G k ∩ E₁' ∩ E₂')ᶜ E₅'ᶜ
          have h3 := measureReal_union_le (μ := μ) (G k ∩ E₁')ᶜ E₂'ᶜ
          have h4 := measureReal_union_le (μ := μ) (G k)ᶜ E₁'ᶜ
          simp only [Set.compl_inter] at h1 h2 h3 h4 ⊢
          linarith
        rw [probReal_compl_eq_one_sub hm, probReal_compl_eq_one_sub (hG_meas k hkT),
          probReal_compl_eq_one_sub hE1_m, probReal_compl_eq_one_sub hE2_m,
          probReal_compl_eq_one_sub hE5_m, probReal_compl_eq_one_sub hE6_m] at hcomp
        have heq_sub : ((k + 1 : ℕ) : ℝ) * δ / (T : ℝ) = (k : ℝ) * δ / (T : ℝ) + 4 * δ' := by
          dsimp only [δ']; push_cast; field_simp [hT_pos.ne']
        linarith
      exact hprob_inter.trans (measureReal_mono hsub)
  have hlast := hind (T - 1) (Nat.sub_lt hT zero_lt_one)
  have hdelta_le : 1 - δ ≤ μ.real (G (T - 1)) := by
    have h1 : ((T - 1 : ℕ) : ℝ) * δ / (T : ℝ) ≤ δ := by
      rw [div_le_iff₀ hT_pos]
      have hcast : ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T 1
      exact (mul_le_mul_of_nonneg_right hcast hδ₀.le).trans_eq (mul_comm _ _)
    linarith
  have hfinal_sub : G (T - 1) ⊆ {ω | (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ‖gradient F (x t ω)‖ ≤ 2 * Δ₁ / (γ * (T : ℝ))} := fun ω hω ↦ by
    have hE := hω.1.1.1.1 (T - 1) le_rfl
    rw [Nat.sub_add_cancel hT] at hE
    have hnn : 0 ≤ F (x T ω) - F_star := sub_nonneg.mpr (hlow (x T ω))
    have hsum_le : γ * ∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ≤ 2 * Δ₁ := by linarith
    have hdiv := div_le_div_of_nonneg_right hsum_le (mul_pos hγ₀ hT_pos).le
    rwa [mul_div_mul_comm, div_self hγ₀.ne', one_mul,
      div_eq_inv_mul (∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖)] at hdiv
  exact hdelta_le.trans (measureReal_mono hfinal_sub)

/-- Explicit high-probability convergence rate for `Clip NSGDHess`
(`\label{thm:main_theorem_hp}`, `main.tex:598-626, 1788-1791`) at
`γ = clipNsgdHessStepsizeCap Δ₁ L σ σ_h p T δ`. -/
theorem clipNsgdHess_convergence {E Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {F : E → ℝ} {L F_star p σ σ_h Δ₁ δ : ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hlow : IsLowerBoundedBy F F_star) (hL : HasLipschitzGradObj L F)
    (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) (hΔ : F x₀ - F_star ≤ Δ₁) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) :
    let α := clipNsgdHessAlpha p T
    let lamG := clipNsgdHessLamG L Δ₁ σ α p
    let lamBarH := clipNsgdHessLamBarH L σ_h α p
    let γ := clipNsgdHessStepsizeCap Δ₁ L σ σ_h p T δ
    let x := clipNsgdHessPath gradF hessF x₀ γ α lamG lamBarH T
    1 - δ ≤ (nsgdPathMeasure μ_ξ T).real
      {ω | (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ≤
        2816 * ((Real.sqrt (Δ₁ * (L + σ_h)) + σ) /
          (T : ℝ) ^ ((p - 1) / (2 * p - 1))) * Real.log (8 * (T : ℝ) / δ)} := by
  intro α lamG lamBarH γ x
  have ⟨hp₁, hp₂, hσ, hprob_ξ, _⟩ := hG
  have ⟨_, _, hσh, _, _, _, _⟩ := hH
  have := hprob_ξ
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hΔ_nn : 0 ≤ Δ₁ := (sub_nonneg.mpr (hlow x₀)).trans hΔ
  have hL_nn : 0 ≤ L := hL.nonneg
  have hlog8 : 1 < Real.log (8 * (T : ℝ) / δ) := one_lt_log_eight_mul_div hT hδ₀ hδ₁
  have hq_nn : 0 ≤ (p - 1) / (2 * p - 1) := div_nonneg (by linarith) (by linarith)
  have hTq_pos : 0 < (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := Real.rpow_pos_of_pos hT_pos _
  let R_rate : ℝ := 2816 * ((Real.sqrt (Δ₁ * (L + σ_h)) + σ) /
    (T : ℝ) ^ ((p - 1) / (2 * p - 1))) * Real.log (8 * (T : ℝ) / δ)
  rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
  · have hγ0 : γ = 0 := by
      simp only [γ, clipNsgdHessStepsizeCap_def, ← hΔ0, zero_div, Real.sqrt_zero, mul_zero,
        zero_mul, min_self]
    have hgrad0 : ‖gradient F x₀‖ = 0 := by
      have hsq := hL.norm_grad_sq_le hlow x₀
      have h0 : ‖gradient F x₀‖ ^ 2 ≤ 0 := hsq.trans (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg two_pos.le hL_nn) (by linarith))
      nlinarith [norm_nonneg (gradient F x₀)]
    have hset : {ω | (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ≤ R_rate} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hzero : ∀ t, ‖gradient F (x t ω)‖ = 0 := fun t ↦ by
        simp only [x, clipNsgdHessPath_def, hγ0, clipNsgdHessIterates_zero_step, hgrad0]
      simp_rw [hzero, Finset.sum_const_zero, mul_zero]
      dsimp only [R_rate]; positivity
    rw [hset, probReal_univ]; linarith
  · rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
    · have hγ0 : γ = 0 := by
        have hα := (clipNsgdHessAlpha_pos (p := p) hT).le
        have hl := hlog8.le
        simp only [γ, clipNsgdHessStepsizeCap_def, ← hL0, zero_mul, div_zero, Real.sqrt_zero,
          mul_zero]
        exact min_eq_left (le_min le_rfl (le_min le_rfl
          (le_min (div_nonneg hΔ_pos.le (by positivity)) (Real.sqrt_nonneg _))))
      have hgrad_zero : ∀ y : E, ‖gradient F y‖ = 0 := fun y ↦ by
        have hsq := hL.norm_grad_sq_le hlow y
        rw [← hL0, mul_zero, zero_mul] at hsq
        nlinarith [norm_nonneg (gradient F y)]
      have hset : {ω | (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ≤ R_rate} =
          Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        simp_rw [hgrad_zero, Finset.sum_const_zero, mul_zero]
        dsimp only [R_rate]; positivity
      rw [hset, probReal_univ]; linarith
    · have hγ_pos : 0 < γ :=
        clipNsgdHessStepsizeCap_pos hΔ_pos hL_pos hσ hσh hp₁ hT hδ₀ hδ₁
      have hconv := clipNsgdHess_convergence_app hlow hL hG hH hgrad_sm hhess_sm x₀ hΔ hδ₀ hδ₁
        hT hγ_pos (le_refl γ)
      have hα_pos : 0 < α := clipNsgdHessAlpha_pos hT
      have hM_bound : 2 * Δ₁ / (γ * (T : ℝ)) ≤
          2816 * ((Real.sqrt (Δ₁ * (L + σ_h)) + σ) / (T : ℝ) ^ ((p - 1) / (2 * p - 1))) *
            Real.log (8 * (T : ℝ) / δ) := by
        let q := (p - 1) / (2 * p - 1)
        let M := Real.sqrt (Δ₁ * (L + σ_h)) + σ
        let R := 2816 * (M / (T : ℝ) ^ q) * Real.log (8 * (T : ℝ) / δ)
        have hL_le : Real.sqrt (L * Δ₁) ≤ Real.sqrt (Δ₁ * (L + σ_h)) :=
          Real.sqrt_le_sqrt (by nlinarith [hΔ_pos.le, hσh.le])
        have hM_ge_sq : Real.sqrt (L * Δ₁) ≤ M := hL_le.trans (le_add_of_nonneg_right hσ.le)
        have hM_ge_sig : σ ≤ M := le_add_of_nonneg_left (Real.sqrt_nonneg _)
        have hM_pos : 0 < M := lt_of_lt_of_le hσ hM_ge_sig
        have h2p_pos : 0 < 2 * p - 1 := by linarith
        have hT_half_le_q : (T : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (T : ℝ) ^ (-q) :=
          Real.rpow_le_rpow_of_exponent_le hT_ge1 (by
            dsimp only [q]
            rw [neg_le_neg_iff, div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith)
        have hTq_inv : ((T : ℝ) ^ q)⁻¹ = (T : ℝ) ^ (-q) := (Real.rpow_neg hT_pos.le q).symm
        have hαT_eq : α * (T : ℝ) = (T : ℝ) ^ q := by
          dsimp only [α]; rw [clipNsgdHessAlpha_def]
          conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
          rw [← Real.rpow_add hT_pos]
          congr 1; dsimp only [q]
          rw [neg_add_eq_sub, one_sub_div h2p_pos.ne']
          congr 1; ring
        have hα_le_Tq : α ≤ ((T : ℝ) ^ q)⁻¹ := by
          rw [hTq_inv]; dsimp only [α]; rw [clipNsgdHessAlpha_def]
          exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by
            dsimp only [q]; rw [neg_le_neg_iff, div_le_div_iff₀ h2p_pos h2p_pos]
            nlinarith)
        have hαpq_eq : α ^ ((p - 1) / p) = ((T : ℝ) ^ q)⁻¹ := by
          rw [hTq_inv]; dsimp only [α]; rw [clipNsgdHessAlpha_def, ← Real.rpow_mul hT_pos.le]
          congr 1; dsimp only [q]; field_simp [show p ≠ 0 by linarith, h2p_pos.ne']
        have hαpT_eq : α ^ (1 / p) * (T : ℝ) = ((T : ℝ) ^ q) ^ 2 := by
          dsimp only [α]; rw [clipNsgdHessAlpha_def, ← Real.rpow_mul hT_pos.le]
          conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
          rw [← Real.rpow_add hT_pos, ← Real.rpow_two, ← Real.rpow_mul hT_pos.le]
          congr 1; dsimp only [q]
          have hp_ne : p ≠ 0 := by linarith
          calc -(p / (2 * p - 1)) * (1 / p) + 1
              = -(1 / (2 * p - 1)) + 1 := by field_simp [hp_ne, h2p_pos.ne']
            _ = (2 * p - 1 - 1) / (2 * p - 1) := by rw [neg_add_eq_sub, one_sub_div h2p_pos.ne']
            _ = (p - 1) / (2 * p - 1) * 2 := by ring
        have hb1 : 2 * Δ₁ / (((1 / 2 : ℝ) * Real.sqrt (Δ₁ / (L * (T : ℝ)))) * (T : ℝ)) ≤ R := by
          have h1 : 2 * Δ₁ / (((1 / 2 : ℝ) * Real.sqrt (Δ₁ / (L * (T : ℝ)))) * (T : ℝ)) =
              4 * Real.sqrt (L * Δ₁) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
            have hsq : Real.sqrt (Δ₁ / (L * (T : ℝ))) * Real.sqrt (L * Δ₁) =
                Δ₁ / Real.sqrt (T : ℝ) := by
              rw [← Real.sqrt_mul (div_pos hΔ_pos (mul_pos hL_pos hT_pos)).le,
                show Δ₁ / (L * (T : ℝ)) * (L * Δ₁) = Δ₁ ^ 2 / (T : ℝ) by
                  field_simp [hL_pos.ne'],
                Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hΔ_pos.le]
            have hinv : (T : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (T : ℝ))⁻¹ := by
              rw [Real.rpow_neg hT_pos.le, ← Real.sqrt_eq_rpow]
            rw [hinv]
            have hs1 : Real.sqrt (Δ₁ / (L * (T : ℝ))) ≠ 0 :=
              (Real.sqrt_pos.mpr (div_pos hΔ_pos (mul_pos hL_pos hT_pos))).ne'
            have hs2 : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
            have hs3 : Real.sqrt (L * Δ₁) = Δ₁ / (Real.sqrt (T : ℝ) *
                Real.sqrt (Δ₁ / (L * (T : ℝ)))) := by
              rw [eq_div_iff (mul_ne_zero hs2 hs1)]
              calc Real.sqrt (L * Δ₁) * (Real.sqrt (T : ℝ) * Real.sqrt (Δ₁ / (L * (T : ℝ))))
                  = Real.sqrt (T : ℝ) *
                      (Real.sqrt (Δ₁ / (L * (T : ℝ))) * Real.sqrt (L * Δ₁)) := by ring
                _ = Real.sqrt (T : ℝ) * (Δ₁ / Real.sqrt (T : ℝ)) := by rw [hsq]
                _ = Δ₁ := mul_div_cancel₀ _ hs2
            rw [hs3]; field_simp [hs1, hs2, hT_pos.ne']; rw [Real.sq_sqrt hT_pos.le]; ring
          rw [h1]
          calc 4 * Real.sqrt (L * Δ₁) * (T : ℝ) ^ (-(1 / 2 : ℝ))
              ≤ 4 * M * (T : ℝ) ^ (-q) := by gcongr
            _ = 4 * (M / (T : ℝ) ^ q) * 1 := by rw [← hTq_inv]; ring
            _ ≤ 2816 * (M / (T : ℝ) ^ q) * Real.log (8 * (T : ℝ) / δ) := by
                gcongr; linarith [hlog8]
        have hb2 : 2 * Δ₁ / (((α / 12) * Real.sqrt (Δ₁ / L)) * (T : ℝ)) ≤ R := by
          have hs : Real.sqrt (Δ₁ / L) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hΔ_pos hL_pos)).ne'
          have hsq : Real.sqrt (Δ₁ / L) * Real.sqrt (L * Δ₁) = Δ₁ := by
            rw [← Real.sqrt_mul (div_pos hΔ_pos hL_pos).le,
              show (Δ₁ / L) * (L * Δ₁) = Δ₁ ^ 2 by field_simp [hL_pos.ne'],
              Real.sqrt_sq hΔ_pos.le]
          have h1 : 2 * Δ₁ / (((α / 12) * Real.sqrt (Δ₁ / L)) * (T : ℝ)) =
              24 * (Real.sqrt (L * Δ₁) / (T : ℝ) ^ q) := by
            rw [show Real.sqrt (L * Δ₁) = Δ₁ / Real.sqrt (Δ₁ / L) by
              field_simp [hs]; linarith [hsq]]
            field_simp [hα_pos.ne', hs, hT_pos.ne', hTq_pos.ne']
            rw [hαT_eq]; ring
          rw [h1]
          calc 24 * (Real.sqrt (L * Δ₁) / (T : ℝ) ^ q)
              ≤ 24 * (M / (T : ℝ) ^ q) := by gcongr
            _ = 24 * (M / (T : ℝ) ^ q) * 1 := (mul_one _).symm
            _ ≤ 2816 * (M / (T : ℝ) ^ q) * Real.log (8 * (T : ℝ) / δ) := by
                gcongr; linarith [hlog8]
        have hb3 : 2 * Δ₁ / (((1 / (1408 * α * (T : ℝ) * Real.log (8 * (T : ℝ) / δ))) *
              Real.sqrt (Δ₁ / L)) * (T : ℝ)) ≤ R := by
          have hs : Real.sqrt (Δ₁ / L) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hΔ_pos hL_pos)).ne'
          have hsq : Real.sqrt (Δ₁ / L) * Real.sqrt (L * Δ₁) = Δ₁ := by
            rw [← Real.sqrt_mul (div_pos hΔ_pos hL_pos).le,
              show (Δ₁ / L) * (L * Δ₁) = Δ₁ ^ 2 by field_simp [hL_pos.ne'],
              Real.sqrt_sq hΔ_pos.le]
          have hlog_ne : Real.log (8 * (T : ℝ) / δ) ≠ 0 := (zero_lt_one.trans hlog8).ne'
          have h1 : 2 * Δ₁ / (((1 / (1408 * α * (T : ℝ) * Real.log (8 * (T : ℝ) / δ))) *
                Real.sqrt (Δ₁ / L)) * (T : ℝ)) =
              2816 * (Real.sqrt (L * Δ₁) * α) * Real.log (8 * (T : ℝ) / δ) := by
            rw [show Real.sqrt (L * Δ₁) = Δ₁ / Real.sqrt (Δ₁ / L) by
              field_simp [hs]; linarith [hsq]]
            field_simp [hα_pos.ne', hT_pos.ne', hlog_ne, hs]; ring
          rw [h1]
          calc 2816 * (Real.sqrt (L * Δ₁) * α) * Real.log (8 * (T : ℝ) / δ)
              ≤ 2816 * (M * ((T : ℝ) ^ q)⁻¹) * Real.log (8 * (T : ℝ) / δ) := by gcongr
            _ = R := by simp only [R, div_eq_mul_inv]
        have hb4 : 2 * Δ₁ / ((Δ₁ / (352 * σ * α ^ ((p - 1) / p) * (T : ℝ) *
              Real.log (8 * (T : ℝ) / δ))) * (T : ℝ)) ≤ R := by
          have hlog_ne : Real.log (8 * (T : ℝ) / δ) ≠ 0 := (zero_lt_one.trans hlog8).ne'
          have hαp_ne : α ^ ((p - 1) / p) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
          have h1 : 2 * Δ₁ / ((Δ₁ / (352 * σ * α ^ ((p - 1) / p) * (T : ℝ) *
                Real.log (8 * (T : ℝ) / δ))) * (T : ℝ)) =
              704 * (σ * α ^ ((p - 1) / p)) * Real.log (8 * (T : ℝ) / δ) := by
            field_simp [hΔ_pos.ne', hσ.ne', hαp_ne, hT_pos.ne', hlog_ne]; ring
          rw [h1, hαpq_eq]
          calc 704 * (σ * ((T : ℝ) ^ q)⁻¹) * Real.log (8 * (T : ℝ) / δ)
              ≤ 2816 * (M * ((T : ℝ) ^ q)⁻¹) * Real.log (8 * (T : ℝ) / δ) := by
                gcongr; norm_num
            _ = R := by simp only [R, div_eq_mul_inv]
        have hb5 : 2 * Δ₁ / (Real.sqrt (Δ₁ * α ^ (1 / p) /
              (968 * (L + σ_h) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ))) * (T : ℝ)) ≤ R := by
          have hs_pos : 0 < Real.sqrt (Δ₁ * α ^ (1 / p) /
              (968 * (L + σ_h) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ))) :=
            Real.sqrt_pos.mpr (by positivity)
          have h1 : 2 * Δ₁ / (Real.sqrt (Δ₁ * α ^ (1 / p) /
                (968 * (L + σ_h) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ))) * (T : ℝ)) =
              2 * Real.sqrt 968 * (Real.sqrt (Δ₁ * (L + σ_h)) / (T : ℝ) ^ q) *
                Real.sqrt (Real.log (8 * (T : ℝ) / δ)) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Δ₁ / (Real.sqrt _ * (T : ℝ))),
              ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt 968 *
                (Real.sqrt (Δ₁ * (L + σ_h)) / (T : ℝ) ^ q) *
                Real.sqrt (Real.log (8 * (T : ℝ) / δ)))]
            congr 1
            simp only [div_pow, mul_pow,
              Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 968),
              Real.sq_sqrt (by positivity : 0 ≤ Δ₁ * (L + σ_h)),
              Real.sq_sqrt (zero_lt_one.trans hlog8).le,
              Real.sq_sqrt (by positivity :
                0 ≤ Δ₁ * α ^ (1 / p) / (968 * (L + σ_h) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ)))]
            rw [← hαpT_eq]
            have hlog_ne : Real.log (8 * (T : ℝ) / δ) ≠ 0 := (zero_lt_one.trans hlog8).ne'
            have hαp_ne : α ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
            have hLσ_ne : L + σ_h ≠ 0 := (add_pos hL_pos hσh).ne'
            field_simp [hΔ_pos.ne', hαp_ne, hLσ_ne, hT_pos.ne', hlog_ne]
          have h2sqrt : 2 * Real.sqrt 968 ≤ 64 := by
            have : Real.sqrt 968 ≤ 32 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            linarith
          have hsqrt_log : Real.sqrt (Real.log (8 * (T : ℝ) / δ)) ≤
              Real.log (8 * (T : ℝ) / δ) := by
            rw [Real.sqrt_le_left (zero_lt_one.trans hlog8).le]
            exact le_self_pow₀ hlog8.le (by norm_num : 2 ≠ 0)
          rw [h1]
          calc 2 * Real.sqrt 968 * (Real.sqrt (Δ₁ * (L + σ_h)) / (T : ℝ) ^ q) *
                Real.sqrt (Real.log (8 * (T : ℝ) / δ))
              ≤ 2816 * (M / (T : ℝ) ^ q) * Real.log (8 * (T : ℝ) / δ) := by
                gcongr
                · linarith
                · exact le_add_of_nonneg_right hσ.le
            _ = R := rfl
        have hγ_cases : γ = (1 / 2 : ℝ) * Real.sqrt (Δ₁ / (L * (T : ℝ))) ∨
            γ = (α / 12) * Real.sqrt (Δ₁ / L) ∨
            γ = (1 / (1408 * α * (T : ℝ) * Real.log (8 * (T : ℝ) / δ))) *
              Real.sqrt (Δ₁ / L) ∨
            γ = Δ₁ / (352 * σ * α ^ ((p - 1) / p) * (T : ℝ) * Real.log (8 * (T : ℝ) / δ)) ∨
            γ = Real.sqrt (Δ₁ * α ^ (1 / p) / (968 * (L + σ_h) * (T : ℝ) *
              Real.log (8 * (T : ℝ) / δ))) := by
          dsimp only [γ]; rw [clipNsgdHessStepsizeCap_def]
          rcases min_choice ((1 / 2 : ℝ) * Real.sqrt (Δ₁ / (L * (T : ℝ))))
              (min ((α / 12) * Real.sqrt (Δ₁ / L)) _) with h | h
          · exact Or.inl h
          · rcases min_choice ((α / 12) * Real.sqrt (Δ₁ / L)) _ with h2 | h2
            · exact Or.inr (Or.inl (h.trans h2))
            · rcases min_choice ((1 / (1408 * α * (T : ℝ) * Real.log (8 * (T : ℝ) / δ))) *
                Real.sqrt (Δ₁ / L)) _ with h3 | h3
              · exact Or.inr (Or.inr (Or.inl (h.trans (h2.trans h3))))
              · rcases min_choice (Δ₁ / (352 * σ * α ^ ((p - 1) / p) * (T : ℝ) *
                    Real.log (8 * (T : ℝ) / δ))) _ with h4 | h4
                · exact Or.inr (Or.inr (Or.inr (Or.inl (h.trans (h2.trans (h3.trans h4))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (h.trans (h2.trans (h3.trans h4))))))
        rcases hγ_cases with h | h | h | h | h <;> rw [h]
        · exact hb1
        · exact hb2
        · exact hb3
        · exact hb4
        · exact hb5
      exact hconv.trans (measureReal_mono fun _ hω ↦ hω.trans hM_bound)

/-- Form of `clipNsgdHess_convergence` using `Real.log (T / δ)` (`main.tex:620-624, 1790`)
whenever `2 ≤ (T : ℝ) / δ` (in particular for any `T ≥ 1` and `δ ≤ 1 / 2`). -/
theorem clipNsgdHess_convergence_log_ratio {E Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {F : E → ℝ} {L F_star p σ σ_h Δ₁ δ : ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hlow : IsLowerBoundedBy F F_star) (hL : HasLipschitzGradObj L F)
    (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) (hΔ : F x₀ - F_star ≤ Δ₁) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) (hTδ : 2 ≤ (T : ℝ) / δ) :
    let x := clipNsgdHessScheduledPath gradF hessF x₀ Δ₁ L σ σ_h p δ T
    1 - δ ≤ (nsgdPathMeasure μ_ξ T).real
      {ω | (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ≤
        11264 * ((Real.sqrt (Δ₁ * (L + σ_h)) + σ) /
          (T : ℝ) ^ ((p - 1) / (2 * p - 1))) * Real.log ((T : ℝ) / δ)} := by
  have ⟨hp₁, _, hσ, hprob_ξ, _⟩ := hG
  have ⟨_, _, hσh, _, _, _, _⟩ := hH
  have := hprob_ξ
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hΔ_nn : 0 ≤ Δ₁ := (sub_nonneg.mpr (hlow x₀)).trans hΔ
  have hL_nn : 0 ≤ L := hL.nonneg
  have hlog_le : Real.log (8 * (T : ℝ) / δ) ≤ 4 * Real.log ((T : ℝ) / δ) := by
    rw [show 8 * (T : ℝ) / δ = 8 * ((T : ℝ) / δ) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    have hpow : (8 : ℝ) ≤ ((T : ℝ) / δ) ^ (3 : ℕ) := by
      have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hTδ 3
      linarith
    have hlog8 : Real.log 8 ≤ 3 * Real.log ((T : ℝ) / δ) := by
      calc Real.log 8 ≤ Real.log (((T : ℝ) / δ) ^ (3 : ℕ)) :=
            Real.log_le_log (by norm_num) hpow
        _ = 3 * Real.log ((T : ℝ) / δ) := by rw [Real.log_pow]; norm_num
    linarith
  have hconv := clipNsgdHess_convergence hlow hL hG hH hgrad_sm hhess_sm x₀ hΔ hδ₀ hδ₁ hT
  have hle : 2816 * ((Real.sqrt (Δ₁ * (L + σ_h)) + σ) /
        (T : ℝ) ^ ((p - 1) / (2 * p - 1))) * Real.log (8 * (T : ℝ) / δ) ≤
      11264 * ((Real.sqrt (Δ₁ * (L + σ_h)) + σ) /
        (T : ℝ) ^ ((p - 1) / (2 * p - 1))) * Real.log ((T : ℝ) / δ) := by
    have hcoef : 2816 * ((Real.sqrt (Δ₁ * (L + σ_h)) + σ) /
        (T : ℝ) ^ ((p - 1) / (2 * p - 1))) ≥ 0 := by positivity
    calc 2816 * ((Real.sqrt (Δ₁ * (L + σ_h)) + σ) /
            (T : ℝ) ^ ((p - 1) / (2 * p - 1))) * Real.log (8 * (T : ℝ) / δ)
        ≤ 2816 * ((Real.sqrt (Δ₁ * (L + σ_h)) + σ) /
            (T : ℝ) ^ ((p - 1) / (2 * p - 1))) * (4 * Real.log ((T : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left hlog_le hcoef
      _ = 11264 * ((Real.sqrt (Δ₁ * (L + σ_h)) + σ) /
            (T : ℝ) ^ ((p - 1) / (2 * p - 1))) * Real.log ((T : ℝ) / δ) := by ring
  dsimp only
  simp_rw [clipNsgdHessScheduledPath_def]
  exact hconv.trans (measureReal_mono fun _ hω ↦ hω.trans hle)

/-- High-probability sample complexity corollary for `Clip NSGDHess`
(`\label{cor:high_probability}`, `main.tex:629-635`, and `main.tex:1792-1797`). -/
theorem clipNsgdHess_sample_complexity {E Ξ : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] {F : E → ℝ} {L F_star p σ σ_h Δ₁ δ ε : ℝ} {gradF : E → Ξ → E}
    {hessF : E → Ξ → E →L[ℝ] E} {μ_ξ : Measure Ξ}
    (hlow : IsLowerBoundedBy F F_star) (hL : HasLipschitzGradObj L F)
    (hG : HasGradBoundedCentralMoment F gradF μ_ξ p σ)
    (hH : HasHessBoundedCentralMoment F hessF μ_ξ p σ_h)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradF))
    (hhess_sm : StronglyMeasurable (Function.uncurry hessF))
    (x₀ : E) (hΔ : F x₀ - F_star ≤ Δ₁) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hε : 0 < ε) :
    let m := (2 * p - 1) / (p - 1)
    let M := Real.sqrt (Δ₁ * (L + σ_h)) + σ
    let R := max 1 (M / ε)
    let W := (16 / δ) * (5632 * m * R) ^ m
    ∃ T : ℕ, 0 < T ∧
      (T : ℝ) ≤ 1 + (2816 * m * R * Real.log W) ^ m ∧
      let x := clipNsgdHessScheduledPath gradF hessF x₀ Δ₁ L σ σ_h p δ T
      1 - δ ≤ (nsgdPathMeasure μ_ξ T).real
        {ω | (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ≤ ε} := by
  have ⟨hp₁, _, hσ, hprob_ξ, _⟩ := hG
  have ⟨_, _, hσh, _, _, _, _⟩ := hH
  have := hprob_ξ
  intro m M R W
  have hΔ_nn : 0 ≤ Δ₁ := (sub_nonneg.mpr (hlow x₀)).trans hΔ
  have hL_nn : 0 ≤ L := hL.nonneg
  have hM_pos : 0 < M := lt_of_lt_of_le hσ (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hm_ge3 : 3 ≤ m := by
    dsimp only [m]
    rw [le_div_iff₀ (sub_pos.mpr hp₁)]
    linarith
  have hm_pos : 0 < m := by linarith
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hW_ge_exp1 : Real.exp 1 < W := by
    have hbase : 16896 ≤ 5632 * m * R := by nlinarith
    have hpow : 16896 ≤ (5632 * m * R) ^ m := by
      have h1 : (16896 : ℝ) ^ (3 : ℝ) ≤ (5632 * m * R) ^ m :=
        (Real.rpow_le_rpow (by norm_num) hbase (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hm_ge3)
      have h2 : (16896 : ℝ) ≤ (16896 : ℝ) ^ (3 : ℝ) := by
        calc (16896 : ℝ) ≤ (16896 : ℝ) ^ (3 : ℕ) := by norm_num
          _ = (16896 : ℝ) ^ (3 : ℝ) := by norm_cast
      exact h2.trans h1
    have h16 : 16 ≤ 16 / δ := by rw [le_div_iff₀ hδ₀]; linarith
    have hexp1 : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    have hW_ge : 16 ≤ W := by
      dsimp only [W]
      nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 5632 * m * R) m]
    linarith
  have hlogW : 1 < Real.log W := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hW_ge_exp1
  have hW_pos : 0 < W := lt_trans (Real.exp_pos 1) hW_ge_exp1
  let S : ℝ := (2816 * m * R * Real.log W) ^ m
  have hbase_S : 1 ≤ 2816 * m * R := by nlinarith
  have hS_ge1 : 1 ≤ S :=
    Real.one_le_rpow (by nlinarith [hlogW, hbase_S]) hm_pos.le
  let T := max 1 (Nat.ceil S)
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hT_eq : T = Nat.ceil S := max_eq_right (Nat.one_le_ceil_iff.mpr (by linarith))
  have hT_ub : (T : ℝ) ≤ 1 + S := by
    rw [hT_eq]
    exact (Nat.ceil_lt_add_one (by linarith)).le.trans_eq (add_comm S 1)
  have hT_lb : S ≤ (T : ℝ) := by
    rw [hT_eq]; exact Nat.le_ceil S
  have hT_ub2 : (T : ℝ) ≤ 2 * S := by linarith
  have hlog_half : Real.log W ≤ 2 * W ^ (1 / 2 : ℝ) := by
    have h1 : Real.log (W ^ (1 / 2 : ℝ)) ≤ W ^ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hW_pos _)
    rw [Real.log_rpow hW_pos] at h1
    linarith
  have h8Tδ_le : 8 * (T : ℝ) / δ ≤ W ^ m := by
    have hlog_pow : (Real.log W) ^ m ≤ 2 ^ m * W ^ (m / 2) := by
      have h1 := Real.rpow_le_rpow (by linarith) hlog_half hm_pos.le
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hW_pos.le _),
        ← Real.rpow_mul hW_pos.le, show (1 / 2 : ℝ) * m = m / 2 by ring] at h1
      exact h1
    have hmul_pow : (2816 * m * R) ^ m * 2 ^ m = (5632 * m * R) ^ m := by
      rw [← Real.mul_rpow (by positivity) (by norm_num)]
      congr 1; ring
    have hW_ge1 : 1 ≤ W := (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) ≤ W)
    have hexp_le : 1 + m / 2 ≤ m := by linarith
    calc 8 * (T : ℝ) / δ ≤ 8 * (2 * S) / δ := by gcongr
      _ = (16 / δ) * ((2816 * m * R) ^ m * (Real.log W) ^ m) := by
          dsimp only [S]
          rw [Real.mul_rpow (by positivity) (by linarith)]
          ring
      _ ≤ (16 / δ) * ((2816 * m * R) ^ m * (2 ^ m * W ^ (m / 2))) := by gcongr
      _ = ((16 / δ) * ((2816 * m * R) ^ m * 2 ^ m)) * W ^ (m / 2) := by ring
      _ = W * W ^ (m / 2) := by rw [hmul_pow]
      _ = W ^ (1 + m / 2) := by
          conv_lhs => lhs; rw [← Real.rpow_one W]
          rw [← Real.rpow_add hW_pos]
      _ ≤ W ^ m := Real.rpow_le_rpow_of_exponent_le hW_ge1 hexp_le
  have hlog8_le : Real.log (8 * (T : ℝ) / δ) ≤ m * Real.log W := by
    have h1 := Real.log_le_log (by positivity : 0 < 8 * (T : ℝ) / δ) h8Tδ_le
    rwa [Real.log_rpow hW_pos] at h1
  have hT_rpow_ge : 2816 * R * Real.log (8 * (T : ℝ) / δ) ≤
      (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by
    have hm_inv : m⁻¹ = (p - 1) / (2 * p - 1) := by
      dsimp only [m]; rw [inv_div]
    have hS_rpow := Real.rpow_le_rpow (by positivity) hT_lb (inv_nonneg.mpr hm_pos.le)
    dsimp only [S] at hS_rpow
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hm_pos.ne', Real.rpow_one, hm_inv]
      at hS_rpow
    calc 2816 * R * Real.log (8 * (T : ℝ) / δ)
        ≤ 2816 * R * (m * Real.log W) := by gcongr
      _ = 2816 * m * R * Real.log W := by ring
      _ ≤ (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := hS_rpow
  have hrate_le : 2816 * (M / (T : ℝ) ^ ((p - 1) / (2 * p - 1))) *
      Real.log (8 * (T : ℝ) / δ) ≤ ε := by
    have hTq_pos : 0 < (T : ℝ) ^ ((p - 1) / (2 * p - 1)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hT) _
    have hMR : M / ε ≤ R := le_max_right _ _
    have hmul : 2816 * (M / ε) * Real.log (8 * (T : ℝ) / δ) ≤
        (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by
      calc 2816 * (M / ε) * Real.log (8 * (T : ℝ) / δ)
          ≤ 2816 * R * Real.log (8 * (T : ℝ) / δ) := by
            gcongr
            exact (zero_lt_one.trans (one_lt_log_eight_mul_div hT hδ₀ hδ₁)).le
        _ ≤ (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := hT_rpow_ge
    rw [show 2816 * (M / (T : ℝ) ^ ((p - 1) / (2 * p - 1))) * Real.log (8 * (T : ℝ) / δ) =
        ε * (2816 * (M / ε) * Real.log (8 * (T : ℝ) / δ)) /
          (T : ℝ) ^ ((p - 1) / (2 * p - 1)) by field_simp [hε.ne', hTq_pos.ne']]
    rw [div_le_iff₀ hTq_pos]
    exact mul_le_mul_of_nonneg_left hmul hε.le
  have := isProbabilityMeasure_nsgdPathMeasure μ_ξ T
  refine ⟨T, hT, hT_ub, ?_⟩
  have hconv := clipNsgdHess_convergence hlow hL hG hH hgrad_sm hhess_sm x₀ hΔ hδ₀ hδ₁ hT
  dsimp only
  simp_rw [clipNsgdHessScheduledPath_def]
  exact hconv.trans (measureReal_mono fun _ hω ↦ hω.trans hrate_le)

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

/-- Non-vacuity witness verifying that `clipNsgdHess_sample_complexity` (`cor:high_probability`)
and `clipNsgdHess_convergence` (`thm:main_theorem_hp`) are jointly inhabited on a non-degenerate
2D quadratic objective (`E = EuclideanSpace ℝ (Fin 2)`, `F x = ‖x‖ ^ 2 / 2`, `p = 3 / 2`, `0 < γ`,
non-zero initial gradient `‖∇ F x₀‖ = 1 > ε = 1 / 2`, and two-point stochastic noise on `Bool`). -/
theorem clipNsgdHess_convergence_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let F : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let x₀ : E := EuclideanSpace.single 0 1
    let gradF : E → Bool → E := fun x b ↦ if b then x + x₀ else x - x₀
    let hessF : E → Bool → E →L[ℝ] E :=
      fun _ b ↦ if b then (2 : ℝ) • ContinuousLinearMap.id ℝ E else 0
    let μ_ξ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    ∃ T : ℕ, 0 < T ∧
      let α := clipNsgdHessAlpha (3 / 2) T
      let lamG := clipNsgdHessLamG 1 1 1 α (3 / 2)
      let lamBarH := clipNsgdHessLamBarH 1 1 α (3 / 2)
      let γ := clipNsgdHessStepsizeCap 1 1 1 1 (3 / 2) T (1 / 4)
      let x := clipNsgdHessPath gradF hessF x₀ γ α lamG lamBarH T
      0 < γ ∧
        1 - (1 / 4 : ℝ) ≤ (nsgdPathMeasure μ_ξ T).real
          {ω | (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradient F (x t ω)‖ ≤ (1 / 2 : ℝ)} := by
  intro E F x₀ gradF hessF μ_ξ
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
  obtain ⟨T, hT, _, hconv⟩ := clipNsgdHess_sample_complexity hlow hL hG hH hgrad_sm hhess_sm x₀
    hΔ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
  have hγ_pos : 0 < clipNsgdHessStepsizeCap 1 1 1 1 (3 / 2) T (1 / 4) :=
    clipNsgdHessStepsizeCap_pos one_pos one_pos one_pos one_pos (by norm_num) hT
      (by norm_num) (by norm_num)
  exact ⟨T, hT, hγ_pos, hconv⟩

end HighProbabilityConvergence

end Papers.arxiv_2510_10690

end
