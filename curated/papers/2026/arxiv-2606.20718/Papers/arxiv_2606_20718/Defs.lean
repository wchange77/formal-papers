module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantari Ghosh, Saumik Bhattacharya,
   Partha Pratim Chakrabarti, "Escape from Delusional Echo Trap: Symmetry Breaking, Stochastic
   Dynamics and Mathematical Mitigation Strategies for Algorithmic Sycophancy", arXiv:2606.20718
   (v1), https://arxiv.org/abs/2606.20718. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Core Definitions and Baseline Perception Dynamics (`arXiv:2606.20718v1`)

This module formalizes the core mathematical carriers, baseline two-state perception dynamics,
log-odds coordinates, sycophantic feedback drift, potential landscape, Fokker-Planck operator,
and Gibbs stationary measure for `arXiv:2606.20718v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_20718.logOdds`: log-odds perception coordinate `H = log (p₁ / p₂)`.
- `Papers.arxiv_2606_20718.delusionalProb`, `Papers.arxiv_2606_20718.objectiveProb`: inverse
  logistic probabilities `p₁(H) = exp H / (1 + exp H)` and `p₂(H) = 1 / (1 + exp H)`.
- `Papers.arxiv_2606_20718.baselineDecay`: natural baseline perception decay function `Θ(H)`.
- `Papers.arxiv_2606_20718.hasDerivAt_logOdds_of_twoStateTransition`: reduction of the two-state
  probability rate equations to the autonomous log-odds ODE `dH/dt = -Θ(H)`.
- `Papers.arxiv_2606_20718.echoGain`: closed-loop sycophantic gain `a = aₑ * a_f`.
- `Papers.arxiv_2606_20718.sycophanticDrift`: deterministic feedback drift `g(H) = -Θ(H) + a H`.
- `Papers.arxiv_2606_20718.criticalPointMinus`, `Papers.arxiv_2606_20718.criticalPointPlus`:
  closed-form critical points `H₁, H₂` of `g(H)`.
- `Papers.arxiv_2606_20718.misinterpretationPotential`: potential landscape `V(H)` with
  `V'(H) = -g(H)`.
- `Papers.arxiv_2606_20718.stochasticDrift`, `Papers.arxiv_2606_20718.diffusionStrength`,
  `Papers.arxiv_2606_20718.fokkerPlanckRHS`: drift, diffusion amplitude, and Fokker-Planck
  spatial operator under external source sampling.
- `Papers.arxiv_2606_20718.steadyStateExponent`, `Papers.arxiv_2606_20718.steadyStateDensity`,
  `Papers.arxiv_2606_20718.steadyStateMeasure`: stationary exponent `f(H)`, normalized Gibbs
  density `P(H)`, and stationary measure on `ℝ` via `ProbabilityTheory.gibbsPosterior`.

## Source correspondence

- `main.tex` lines 122-173 (`eq:sim`, `eq:trans1`, and unnumbered
  log-odds and baseline decay equations).
- `main.tex` lines 180-221 (`eq:simplified_eq`, critical points
  `H_{1,2}`, and potential `V(H)`).
- `main.tex` lines 222-302 (`eq:strat1`, `eq:fpe1`, Fokker-Planck
  equation, stationary distribution `P(H)`, `eq:peak_condition`, and human-bot pairings).
-/

public section

namespace Papers.arxiv_2606_20718

open MeasureTheory ProbabilityTheory Real

/-! ### General perception dynamics (`main.tex` lines 122-127) -/

/-- Right-hand side `-\Theta(H) + R(H, I)` of the general perception evolution equation driven by
prior perception decay `\Theta` and assistant response `R`. -/
def generalPerceptionRHS (Θ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (H I : ℝ) : ℝ :=
  -Θ H + R H I

theorem generalPerceptionRHS_def (Θ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    generalPerceptionRHS Θ R = fun H I ↦ -Θ H + R H I := by rfl

@[simp]
theorem generalPerceptionRHS_apply (Θ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (H I : ℝ) :
    generalPerceptionRHS Θ R H I = -Θ H + R H I := by rfl

/-! ### Two-state probability rates and log-odds coordinates (`main.tex` lines 134-173) -/

/-- Rate of change `-r₂ p₁ + r₁ p₂` of the delusional-valley probability `p₁` under transition
rates `r₁ : V₂ → V₁` and `r₂ : V₁ → V₂`. -/
def twoStateRate1 (r₁ r₂ p₁ p₂ : ℝ) : ℝ :=
  -r₂ * p₁ + r₁ * p₂

theorem twoStateRate1_def (r₁ r₂ : ℝ) :
    twoStateRate1 r₁ r₂ = fun p₁ p₂ ↦ -r₂ * p₁ + r₁ * p₂ := by rfl

@[simp]
theorem twoStateRate1_apply (r₁ r₂ p₁ p₂ : ℝ) :
    twoStateRate1 r₁ r₂ p₁ p₂ = -r₂ * p₁ + r₁ * p₂ := by rfl

/-- Rate of change `-r₁ p₂ + r₂ p₁` of the objective-valley probability `p₂` under transition
rates `r₁ : V₂ → V₁` and `r₂ : V₁ → V₂`. -/
def twoStateRate2 (r₁ r₂ p₁ p₂ : ℝ) : ℝ :=
  -r₁ * p₂ + r₂ * p₁

theorem twoStateRate2_def (r₁ r₂ : ℝ) :
    twoStateRate2 r₁ r₂ = fun p₁ p₂ ↦ -r₁ * p₂ + r₂ * p₁ := by rfl

@[simp]
theorem twoStateRate2_apply (r₁ r₂ p₁ p₂ : ℝ) :
    twoStateRate2 r₁ r₂ p₁ p₂ = -r₁ * p₂ + r₂ * p₁ := by rfl

/-- Conservation of total probability rate: the two-state transition rates sum to zero. -/
theorem twoStateRate1_add_twoStateRate2 (r₁ r₂ p₁ p₂ : ℝ) :
    twoStateRate1 r₁ r₂ p₁ p₂ + twoStateRate2 r₁ r₂ p₁ p₂ = 0 := by
  simp only [twoStateRate1_apply, twoStateRate2_apply]
  ring

/-- Elimination of `p₂` using `p₁ + p₂ = 1` reduces the first probability rate equation to
`r₁ - (r₁ + r₂) p₁`. -/
theorem twoStateRate1_of_add_eq_one {r₁ r₂ p₁ p₂ : ℝ} (hp : p₁ + p₂ = 1) :
    twoStateRate1 r₁ r₂ p₁ p₂ = r₁ - (r₁ + r₂) * p₁ := by
  have hp₂ : p₂ = 1 - p₁ := by linarith
  rw [twoStateRate1_apply, hp₂]
  ring

/-- Log-odds perception state `H = log (p₁ / p₂)` comparing the delusional belief probability `p₁`
against the objective belief probability `p₂`. -/
noncomputable def logOdds (p₁ p₂ : ℝ) : ℝ :=
  Real.log (p₁ / p₂)

theorem logOdds_def : logOdds = fun p₁ p₂ ↦ Real.log (p₁ / p₂) := by rfl

@[simp]
theorem logOdds_apply (p₁ p₂ : ℝ) : logOdds p₁ p₂ = Real.log (p₁ / p₂) := by rfl

/-- Delusional belief probability `p₁(H) = exp H / (1 + exp H)` reconstructed from log-odds `H`. -/
noncomputable def delusionalProb (H : ℝ) : ℝ :=
  Real.exp H / (1 + Real.exp H)

theorem delusionalProb_def : delusionalProb = fun H ↦ Real.exp H / (1 + Real.exp H) := by rfl

@[simp]
theorem delusionalProb_apply (H : ℝ) :
    delusionalProb H = Real.exp H / (1 + Real.exp H) := by rfl

/-- Objective belief probability `p₂(H) = 1 / (1 + exp H)` reconstructed from log-odds `H`. -/
noncomputable def objectiveProb (H : ℝ) : ℝ :=
  1 / (1 + Real.exp H)

theorem objectiveProb_def : objectiveProb = fun H ↦ 1 / (1 + Real.exp H) := by rfl

@[simp]
theorem objectiveProb_apply (H : ℝ) :
    objectiveProb H = 1 / (1 + Real.exp H) := by rfl

private lemma one_add_exp_pos (H : ℝ) : 0 < 1 + Real.exp H := by
  linarith [Real.exp_pos H]

/-- The reconstructed delusional probability `p₁(H)` is strictly positive. -/
theorem delusionalProb_pos (H : ℝ) : 0 < delusionalProb H :=
  div_pos (Real.exp_pos H) (one_add_exp_pos H)

/-- The reconstructed objective probability `p₂(H)` is strictly positive. -/
theorem objectiveProb_pos (H : ℝ) : 0 < objectiveProb H :=
  div_pos zero_lt_one (one_add_exp_pos H)

/-- Normalization `p₁(H) + p₂(H) = 1` of the inverse logistic probability pair. -/
theorem delusionalProb_add_objectiveProb (H : ℝ) :
    delusionalProb H + objectiveProb H = 1 := by
  have hpos : 1 + Real.exp H ≠ 0 := (one_add_exp_pos H).ne'
  rw [delusionalProb_apply, objectiveProb_apply]
  field_simp [hpos]
  ring

/-- The log-odds map `logOdds` is left-inverse to `(delusionalProb, objectiveProb)` on `ℝ`. -/
theorem logOdds_delusionalProb_objectiveProb (H : ℝ) :
    logOdds (delusionalProb H) (objectiveProb H) = H := by
  have hpos : 1 + Real.exp H ≠ 0 := (one_add_exp_pos H).ne'
  rw [logOdds_apply, delusionalProb_apply, objectiveProb_apply]
  have hdiv : Real.exp H / (1 + Real.exp H) / (1 / (1 + Real.exp H)) = Real.exp H := by
    field_simp [hpos]
  rw [hdiv, Real.log_exp]

/-- Reconstructing `p₁` and `p₂` from `H = logOdds p₁ p₂` for positive probabilities summing to
one recovers `(p₁, p₂)`. -/
theorem delusionalProb_logOdds {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ = 1) :
    delusionalProb (logOdds p₁ p₂) = p₁ ∧ objectiveProb (logOdds p₁ p₂) = p₂ := by
  have hdiv : 0 < p₁ / p₂ := div_pos hp₁ hp₂
  have hexp : Real.exp (logOdds p₁ p₂) = p₁ / p₂ := by
    rw [logOdds_apply, Real.exp_log hdiv]
  have hp₂_ne : p₂ ≠ 0 := hp₂.ne'
  have hden : 1 + p₁ / p₂ = 1 / p₂ := by
    field_simp [hp₂_ne]
    linarith
  constructor
  · rw [delusionalProb_apply, hexp, hden]
    field_simp [hp₂_ne]
  · rw [objectiveProb_apply, hexp, hden]
    field_simp [hp₂_ne]

/-- Sign trichotomy for `logOdds p₁ p₂`: positive log-odds favors `p₁ > p₂`, negative log-odds
favors `p₁ < p₂`, and zero log-odds corresponds to equal probabilities `p₁ = p₂`. -/
theorem logOdds_sign_iff {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    (0 < logOdds p₁ p₂ ↔ p₂ < p₁) ∧
      (logOdds p₁ p₂ < 0 ↔ p₁ < p₂) ∧
      (logOdds p₁ p₂ = 0 ↔ p₁ = p₂) := by
  have hdiv : 0 < p₁ / p₂ := div_pos hp₁ hp₂
  refine ⟨?_, ?_, ?_⟩
  · rw [logOdds_apply, Real.log_pos_iff hdiv.le, one_lt_div hp₂]
  · rw [logOdds_apply, Real.log_neg_iff hdiv, div_lt_one hp₂]
  · rw [logOdds_apply, Real.log_eq_zero]
    constructor
    · rintro (h0 | h1 | hneg)
      · linarith
      · exact (div_eq_one_iff_eq hp₂.ne').mp h1
      · linarith
    · intro h
      right
      left
      exact (div_eq_one_iff_eq hp₂.ne').mpr h

/-- Asymmetric baseline bias `r₂ - r₁` toward the objective interpretation over the delusional
interpretation. -/
def asymmetricBias (r₁ r₂ : ℝ) : ℝ :=
  r₂ - r₁

theorem asymmetricBias_def : asymmetricBias = fun r₁ r₂ ↦ r₂ - r₁ := by rfl

@[simp]
theorem asymmetricBias_apply (r₁ r₂ : ℝ) : asymmetricBias r₁ r₂ = r₂ - r₁ := by rfl

/-- Baseline volatility `r₁ + r₂` governing total transition intensity between the two states. -/
def baselineVolatility (r₁ r₂ : ℝ) : ℝ :=
  r₁ + r₂

theorem baselineVolatility_def : baselineVolatility = fun r₁ r₂ ↦ r₁ + r₂ := by rfl

@[simp]
theorem baselineVolatility_apply (r₁ r₂ : ℝ) : baselineVolatility r₁ r₂ = r₁ + r₂ := by rfl

/-- Baseline prior perception decay function
`Θ(H) = (r₂ - r₁) + (r₂ - r₁) cosh H + (r₁ + r₂) sinh H`. -/
noncomputable def baselineDecay (r₁ r₂ H : ℝ) : ℝ :=
  (r₂ - r₁) + (r₂ - r₁) * Real.cosh H + (r₁ + r₂) * Real.sinh H

theorem baselineDecay_def (r₁ r₂ : ℝ) :
    baselineDecay r₁ r₂ = fun H ↦
      (r₂ - r₁) + (r₂ - r₁) * Real.cosh H + (r₁ + r₂) * Real.sinh H := by rfl

@[simp]
theorem baselineDecay_apply (r₁ r₂ H : ℝ) :
    baselineDecay r₁ r₂ H =
      (r₂ - r₁) + (r₂ - r₁) * Real.cosh H + (r₁ + r₂) * Real.sinh H := by rfl

/-- Exponential-form identity `Θ(H) = r₂ e^H - r₁ e^{-H} + r₂ - r₁` for the baseline perception
decay function. -/
theorem baselineDecay_eq_exp (r₁ r₂ H : ℝ) :
    baselineDecay r₁ r₂ H = r₂ * Real.exp H - r₁ * Real.exp (-H) + r₂ - r₁ := by
  rw [baselineDecay_apply, Real.cosh_eq, Real.sinh_eq]
  ring

/-- Derivative of the baseline perception decay function `Θ(H)`. -/
theorem hasDerivAt_baselineDecay (r₁ r₂ H : ℝ) :
    HasDerivAt (baselineDecay r₁ r₂)
      ((r₂ - r₁) * Real.sinh H + (r₁ + r₂) * Real.cosh H) H := by
  rw [baselineDecay_def]
  have h1 : HasDerivAt (fun x ↦ (r₂ - r₁) * Real.cosh x) ((r₂ - r₁) * Real.sinh H) H :=
    (Real.hasDerivAt_cosh H).const_mul (r₂ - r₁)
  have h2 : HasDerivAt (fun x ↦ (r₁ + r₂) * Real.sinh x) ((r₁ + r₂) * Real.cosh H) H :=
    (Real.hasDerivAt_sinh H).const_mul (r₁ + r₂)
  convert (h1.const_add (r₂ - r₁)).add h2 using 1

/-- Reduction of the two-state Markov rate equations `dp₁/dt = -r₂ p₁ + r₁ p₂` and
`dp₂/dt = -r₁ p₂ + r₂ p₁` with `p₁(t) + p₂(t) = 1` and `p₁(t), p₂(t) > 0` to the autonomous
log-odds perception ODE `dH/dt = -Θ(H)`. -/
theorem hasDerivAt_logOdds_of_twoStateTransition {r₁ r₂ t : ℝ} {p₁ p₂ : ℝ → ℝ}
    (hp₁_pos : 0 < p₁ t) (hp₂_pos : 0 < p₂ t) (hsum : p₁ t + p₂ t = 1)
    (hp₁_deriv : HasDerivAt p₁ (twoStateRate1 r₁ r₂ (p₁ t) (p₂ t)) t)
    (hp₂_deriv : HasDerivAt p₂ (twoStateRate2 r₁ r₂ (p₁ t) (p₂ t)) t) :
    HasDerivAt (fun s ↦ logOdds (p₁ s) (p₂ s))
      (-baselineDecay r₁ r₂ (logOdds (p₁ t) (p₂ t))) t := by
  have hquot : HasDerivAt (fun s ↦ p₁ s / p₂ s)
      ((twoStateRate1 r₁ r₂ (p₁ t) (p₂ t) * p₂ t -
        p₁ t * twoStateRate2 r₁ r₂ (p₁ t) (p₂ t)) / (p₂ t) ^ 2) t :=
    hp₁_deriv.div hp₂_deriv hp₂_pos.ne'
  have hdiv_ne : p₁ t / p₂ t ≠ 0 := (div_pos hp₁_pos hp₂_pos).ne'
  have hlog : HasDerivAt (fun s ↦ logOdds (p₁ s) (p₂ s))
      ((p₁ t / p₂ t)⁻¹ *
        ((twoStateRate1 r₁ r₂ (p₁ t) (p₂ t) * p₂ t -
          p₁ t * twoStateRate2 r₁ r₂ (p₁ t) (p₂ t)) / (p₂ t) ^ 2)) t := by
    simpa [logOdds_def, Function.comp_def] using (Real.hasDerivAt_log hdiv_ne).comp t hquot
  refine hlog.congr_deriv ?_
  have hexp_pos : Real.exp (logOdds (p₁ t) (p₂ t)) = p₁ t / p₂ t := by
    rw [logOdds_apply, Real.exp_log (div_pos hp₁_pos hp₂_pos)]
  have hexp_neg : Real.exp (-logOdds (p₁ t) (p₂ t)) = p₂ t / p₁ t := by
    rw [Real.exp_neg, hexp_pos, inv_div]
  rw [baselineDecay_eq_exp, hexp_pos, hexp_neg, twoStateRate1_apply, twoStateRate2_apply]
  have hp₁_ne : p₁ t ≠ 0 := hp₁_pos.ne'
  have hp₂_ne : p₂ t ≠ 0 := hp₂_pos.ne'
  have hp₂_eq : p₂ t = 1 - p₁ t := by linarith
  field_simp [hp₁_ne, hp₂_ne]
  rw [hp₂_eq]
  ring

/-! ### Sycophantic feedback gain, deterministic drift, and potential (`main.tex` lines 180-221) -/

/-- Closed-loop sycophantic feedback gain `a = aₑ * a_f` formed from the assistant's echo gain
`aₑ` and the user's flattery gain `a_f`. -/
def echoGain (aₑ a_f : ℝ) : ℝ :=
  aₑ * a_f

theorem echoGain_def : echoGain = fun aₑ a_f ↦ aₑ * a_f := by rfl

@[simp]
theorem echoGain_apply (aₑ a_f : ℝ) : echoGain aₑ a_f = aₑ * a_f := by rfl

/-- Deterministic perception drift `g(H) = -Θ(H) + a H` combining prior decay with linear
sycophantic feedback. -/
noncomputable def sycophanticDrift (r₁ r₂ a H : ℝ) : ℝ :=
  -baselineDecay r₁ r₂ H + a * H

theorem sycophanticDrift_def (r₁ r₂ a : ℝ) :
    sycophanticDrift r₁ r₂ a = fun H ↦ -baselineDecay r₁ r₂ H + a * H := by rfl

@[simp]
theorem sycophanticDrift_apply (r₁ r₂ a H : ℝ) :
    sycophanticDrift r₁ r₂ a H = -baselineDecay r₁ r₂ H + a * H := by rfl

/-- Exponential representation `g(H) = a H - r₂ e^H + r₁ e^{-H} - r₂ + r₁` of the deterministic
sycophantic drift. -/
theorem sycophanticDrift_eq_exp (r₁ r₂ a H : ℝ) :
    sycophanticDrift r₁ r₂ a H = a * H - r₂ * Real.exp H + r₁ * Real.exp (-H) - r₂ + r₁ := by
  rw [sycophanticDrift_apply, baselineDecay_eq_exp]
  ring

/-- Hyperbolic representation
`g(H) = a H - (r₂ - r₁) - (r₂ - r₁) cosh H - (r₁ + r₂) sinh H` of `sycophanticDrift`. -/
theorem sycophanticDrift_eq_hyp (r₁ r₂ a H : ℝ) :
    sycophanticDrift r₁ r₂ a H =
      a * H - (r₂ - r₁) - (r₂ - r₁) * Real.cosh H - (r₁ + r₂) * Real.sinh H := by
  rw [sycophanticDrift_apply, baselineDecay_apply]
  ring

/-- First derivative `g'(H) = a - r₂ e^H - r₁ e^{-H}` of the deterministic sycophantic drift. -/
theorem hasDerivAt_sycophanticDrift (r₁ r₂ a H : ℝ) :
    HasDerivAt (sycophanticDrift r₁ r₂ a)
      (a - r₂ * Real.exp H - r₁ * Real.exp (-H)) H := by
  rw [sycophanticDrift_def]
  have hΘ := (hasDerivAt_baselineDecay r₁ r₂ H).neg
  have ha : HasDerivAt (fun x ↦ a * x) a H := by
    simpa using (hasDerivAt_id H).const_mul a
  have hsum : HasDerivAt (fun x ↦ -baselineDecay r₁ r₂ x + a * x)
      (-((r₂ - r₁) * Real.sinh H + (r₁ + r₂) * Real.cosh H) + a) H := by
    convert hΘ.add ha using 1
  refine hsum.congr_deriv ?_
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

/-- Hyperbolic form `g'(H) = a - (r₂ - r₁) sinh H - (r₁ + r₂) cosh H` of `deriv g`. -/
theorem deriv_sycophanticDrift_eq_hyp (r₁ r₂ a H : ℝ) :
    deriv (sycophanticDrift r₁ r₂ a) H =
      a - (r₂ - r₁) * Real.sinh H - (r₁ + r₂) * Real.cosh H := by
  rw [(hasDerivAt_sycophanticDrift r₁ r₂ a H).deriv, Real.cosh_eq, Real.sinh_eq]
  ring

/-- Exponential form `g'(H) = a - r₂ e^H - r₁ e^{-H}` of `deriv g`. -/
theorem deriv_sycophanticDrift_eq_exp (r₁ r₂ a H : ℝ) :
    deriv (sycophanticDrift r₁ r₂ a) H = a - r₂ * Real.exp H - r₁ * Real.exp (-H) :=
  (hasDerivAt_sycophanticDrift r₁ r₂ a H).deriv

/-- Lower critical point `H₁ = log ((a - √(a² - 4 r₁ r₂)) / (2 r₂))` of `g(H)` (corresponding to a
local inflection point of `V(H)` when `a > 0`, `r₁, r₂ > 0`, and `a² - 4 r₁ r₂ > 0`). -/
noncomputable def criticalPointMinus (r₁ r₂ a : ℝ) : ℝ :=
  Real.log ((a - √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂))

theorem criticalPointMinus_def :
    criticalPointMinus = fun r₁ r₂ a ↦ Real.log ((a - √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂)) := by
  rfl

@[simp]
theorem criticalPointMinus_apply (r₁ r₂ a : ℝ) :
    criticalPointMinus r₁ r₂ a = Real.log ((a - √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂)) := by rfl

/-- Upper critical point `H₂ = log ((a + √(a² - 4 r₁ r₂)) / (2 r₂))` of `g(H)`. -/
noncomputable def criticalPointPlus (r₁ r₂ a : ℝ) : ℝ :=
  Real.log ((a + √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂))

theorem criticalPointPlus_def :
    criticalPointPlus = fun r₁ r₂ a ↦ Real.log ((a + √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂)) := by
  rfl

@[simp]
theorem criticalPointPlus_apply (r₁ r₂ a : ℝ) :
    criticalPointPlus r₁ r₂ a = Real.log ((a + √(a ^ 2 - 4 * r₁ * r₂)) / (2 * r₂)) := by rfl

/-- Landscape of misinterpretation potential
`V(H) = -a H² / 2 + (r₁ + r₂) cosh H + (r₂ - r₁) sinh H + (r₂ - r₁) H` whose negative gradient
equals `g(H)`. -/
noncomputable def misinterpretationPotential (r₁ r₂ a H : ℝ) : ℝ :=
  -(a * H ^ 2) / 2 + (r₁ + r₂) * Real.cosh H + (r₂ - r₁) * Real.sinh H + (r₂ - r₁) * H

theorem misinterpretationPotential_def (r₁ r₂ a : ℝ) :
    misinterpretationPotential r₁ r₂ a = fun H ↦
      -(a * H ^ 2) / 2 + (r₁ + r₂) * Real.cosh H + (r₂ - r₁) * Real.sinh H + (r₂ - r₁) * H := by
  rfl

@[simp]
theorem misinterpretationPotential_apply (r₁ r₂ a H : ℝ) :
    misinterpretationPotential r₁ r₂ a H =
      -(a * H ^ 2) / 2 + (r₁ + r₂) * Real.cosh H + (r₂ - r₁) * Real.sinh H + (r₂ - r₁) * H := by
  rfl

/-- Potential-gradient relation `V'(H) = -g(H)` verifying `V(H) = -∫ g(H) dH` up to an additive
constant. -/
theorem hasDerivAt_misinterpretationPotential (r₁ r₂ a H : ℝ) :
    HasDerivAt (misinterpretationPotential r₁ r₂ a) (-sycophanticDrift r₁ r₂ a H) H := by
  rw [misinterpretationPotential_def]
  have hquad : HasDerivAt (fun x ↦ -(a * x ^ 2) / 2) (-(a * H)) H := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * H) H := by
      simpa using (hasDerivAt_pow 2 H)
    have hmul : HasDerivAt (fun x : ℝ ↦ -(a * x ^ 2) / 2) (-(a * (2 * H)) / 2) H := by
      simpa [neg_div] using ((hpow.const_mul a).neg).div_const 2
    exact hmul.congr_deriv (by ring)
  have hcosh : HasDerivAt (fun x ↦ (r₁ + r₂) * Real.cosh x) ((r₁ + r₂) * Real.sinh H) H :=
    (Real.hasDerivAt_cosh H).const_mul (r₁ + r₂)
  have hsinh : HasDerivAt (fun x ↦ (r₂ - r₁) * Real.sinh x) ((r₂ - r₁) * Real.cosh H) H :=
    (Real.hasDerivAt_sinh H).const_mul (r₂ - r₁)
  have hlin : HasDerivAt (fun x ↦ (r₂ - r₁) * x) (r₂ - r₁) H := by
    simpa using (hasDerivAt_id H).const_mul (r₂ - r₁)
  have hsum : HasDerivAt
      (fun x ↦ -(a * x ^ 2) / 2 + (r₁ + r₂) * Real.cosh x + (r₂ - r₁) * Real.sinh x + (r₂ - r₁) * x)
      (-(a * H) + (r₁ + r₂) * Real.sinh H + (r₂ - r₁) * Real.cosh H + (r₂ - r₁)) H := by
    convert (((hquad.add hcosh).add hsinh).add hlin) using 1
  refine hsum.congr_deriv ?_
  rw [sycophanticDrift_eq_hyp]
  ring

/-! ### Fokker-Planck operator and stationary distribution -/

/-- Effective drift `h(H) = -Θ(H) + a H - kₛ μ` under retrieved external evidence of mean
authenticity `μ` weighted by source importance `kₛ`. -/
noncomputable def stochasticDrift (r₁ r₂ a kₛ μ H : ℝ) : ℝ :=
  sycophanticDrift r₁ r₂ a H - kₛ * μ

theorem stochasticDrift_def (r₁ r₂ a kₛ μ : ℝ) :
    stochasticDrift r₁ r₂ a kₛ μ = fun H ↦ sycophanticDrift r₁ r₂ a H - kₛ * μ := by rfl

@[simp]
theorem stochasticDrift_apply (r₁ r₂ a kₛ μ H : ℝ) :
    stochasticDrift r₁ r₂ a kₛ μ H = sycophanticDrift r₁ r₂ a H - kₛ * μ := by rfl

/-- When source weight `kₛ = 0`, the stochastic drift `h(H)` reduces to the deterministic
sycophantic drift `g(H)`. -/
theorem stochasticDrift_zero_weight (r₁ r₂ a μ H : ℝ) :
    stochasticDrift r₁ r₂ a 0 μ H = sycophanticDrift r₁ r₂ a H := by
  simp [stochasticDrift_apply]

/-- Noise amplitude `G = √(D kₛ²)` matching the white-noise covariance of `-kₛ ε(t)` with strength
`D`. -/
noncomputable def diffusionStrength (D kₛ : ℝ) : ℝ :=
  √(D * kₛ ^ 2)

theorem diffusionStrength_def : diffusionStrength = fun D kₛ ↦ √(D * kₛ ^ 2) := by rfl

@[simp]
theorem diffusionStrength_apply (D kₛ : ℝ) :
    diffusionStrength D kₛ = √(D * kₛ ^ 2) := by rfl

/-- Fokker-Planck diffusion coefficient `B = D kₛ²`. -/
def fokkerPlanckDiffusion (D kₛ : ℝ) : ℝ :=
  D * kₛ ^ 2

theorem fokkerPlanckDiffusion_def : fokkerPlanckDiffusion = fun D kₛ ↦ D * kₛ ^ 2 := by rfl

@[simp]
theorem fokkerPlanckDiffusion_apply (D kₛ : ℝ) :
    fokkerPlanckDiffusion D kₛ = D * kₛ ^ 2 := by rfl

/-- Spatial Fokker-Planck right-hand side `-(d/dH)(A(H) P(H)) + (d²/dH²)(B(H) P(H))` for drift
field `A` and diffusion field `B`. -/
noncomputable def fokkerPlanckRHS (A B P : ℝ → ℝ) (H : ℝ) : ℝ :=
  -deriv (fun x ↦ A x * P x) H + deriv (deriv (fun x ↦ B x * P x)) H

theorem fokkerPlanckRHS_def (A B P : ℝ → ℝ) :
    fokkerPlanckRHS A B P = fun H ↦
      -deriv (fun x ↦ A x * P x) H + deriv (deriv (fun x ↦ B x * P x)) H := by rfl

@[simp]
theorem fokkerPlanckRHS_apply (A B P : ℝ → ℝ) (H : ℝ) :
    fokkerPlanckRHS A B P H =
      -deriv (fun x ↦ A x * P x) H + deriv (deriv (fun x ↦ B x * P x)) H := by rfl

/-- Inverse noise scale `K = 1 / (D kₛ²)` appearing in the stationary Gibbs distribution. -/
noncomputable def inverseNoiseScale (D kₛ : ℝ) : ℝ :=
  1 / (D * kₛ ^ 2)

theorem inverseNoiseScale_def : inverseNoiseScale = fun D kₛ ↦ 1 / (D * kₛ ^ 2) := by rfl

@[simp]
theorem inverseNoiseScale_apply (D kₛ : ℝ) :
    inverseNoiseScale D kₛ = 1 / (D * kₛ ^ 2) := by rfl

/-- Unscaled stationary exponent
`f(H) = -(r₂ - r₁ + kₛ μ) H - (r₂ - r₁) sinh H - (r₁ + r₂) cosh H + (1 / 2) a H²`. -/
noncomputable def steadyStateExponent (r₁ r₂ a kₛ μ H : ℝ) : ℝ :=
  -(r₂ - r₁ + kₛ * μ) * H - (r₂ - r₁) * Real.sinh H - (r₁ + r₂) * Real.cosh H +
    (1 / 2 : ℝ) * a * H ^ 2

theorem steadyStateExponent_def (r₁ r₂ a kₛ μ : ℝ) :
    steadyStateExponent r₁ r₂ a kₛ μ = fun H ↦
      -(r₂ - r₁ + kₛ * μ) * H - (r₂ - r₁) * Real.sinh H - (r₁ + r₂) * Real.cosh H +
        (1 / 2 : ℝ) * a * H ^ 2 := by rfl

@[simp]
theorem steadyStateExponent_apply (r₁ r₂ a kₛ μ H : ℝ) :
    steadyStateExponent r₁ r₂ a kₛ μ H =
      -(r₂ - r₁ + kₛ * μ) * H - (r₂ - r₁) * Real.sinh H - (r₁ + r₂) * Real.cosh H +
        (1 / 2 : ℝ) * a * H ^ 2 := by rfl

/-- Relation between the stationary exponent `f(H)` and the deterministic potential `V(H)`:
`f(H) = -V(H) - kₛ μ H`. -/
theorem steadyStateExponent_eq_neg_potential (r₁ r₂ a kₛ μ H : ℝ) :
    steadyStateExponent r₁ r₂ a kₛ μ H = -misinterpretationPotential r₁ r₂ a H - kₛ * μ * H := by
  rw [steadyStateExponent_apply, misinterpretationPotential_apply]
  ring

/-- First derivative `f'(H) = h(H)` of the stationary exponent. -/
theorem hasDerivAt_steadyStateExponent (r₁ r₂ a kₛ μ H : ℝ) :
    HasDerivAt (steadyStateExponent r₁ r₂ a kₛ μ)
      (a * H - (r₂ - r₁ + kₛ * μ) - (r₂ - r₁) * Real.cosh H - (r₁ + r₂) * Real.sinh H) H := by
  have heq : steadyStateExponent r₁ r₂ a kₛ μ =
      fun x ↦ -misinterpretationPotential r₁ r₂ a x - kₛ * μ * x := by
    ext x
    exact steadyStateExponent_eq_neg_potential r₁ r₂ a kₛ μ x
  rw [heq]
  have hV := (hasDerivAt_misinterpretationPotential r₁ r₂ a H).neg
  have hlin : HasDerivAt (fun x ↦ kₛ * μ * x) (kₛ * μ) H := by
    simpa using (hasDerivAt_id H).const_mul (kₛ * μ)
  have hsub : HasDerivAt (fun x ↦ -misinterpretationPotential r₁ r₂ a x - kₛ * μ * x)
      (-(-sycophanticDrift r₁ r₂ a H) - kₛ * μ) H := by
    convert hV.sub hlin using 1
  refine hsub.congr_deriv ?_
  rw [neg_neg, sycophanticDrift_eq_hyp]
  ring

/-- The derivative `f'(H)` coincides identically with the stochastic drift `h(H)`. -/
theorem deriv_steadyStateExponent_eq_stochasticDrift (r₁ r₂ a kₛ μ H : ℝ) :
    deriv (steadyStateExponent r₁ r₂ a kₛ μ) H = stochasticDrift r₁ r₂ a kₛ μ H := by
  rw [(hasDerivAt_steadyStateExponent r₁ r₂ a kₛ μ H).deriv, stochasticDrift_apply,
    sycophanticDrift_eq_hyp]
  ring

/-- Second derivative expression `f''(H) = a - (r₂ - r₁) sinh H - (r₁ + r₂) cosh H` governing the
curvature of the stationary log-density and sensitivity denominators. -/
noncomputable def peakSecondDeriv (r₁ r₂ a H : ℝ) : ℝ :=
  a - (r₂ - r₁) * Real.sinh H - (r₁ + r₂) * Real.cosh H

theorem peakSecondDeriv_def (r₁ r₂ a : ℝ) :
    peakSecondDeriv r₁ r₂ a = fun H ↦
      a - (r₂ - r₁) * Real.sinh H - (r₁ + r₂) * Real.cosh H := by rfl

@[simp]
theorem peakSecondDeriv_apply (r₁ r₂ a H : ℝ) :
    peakSecondDeriv r₁ r₂ a H =
      a - (r₂ - r₁) * Real.sinh H - (r₁ + r₂) * Real.cosh H := by rfl

/-- The second derivative of `steadyStateExponent` equals `peakSecondDeriv`. -/
theorem hasDerivAt_deriv_steadyStateExponent (r₁ r₂ a kₛ μ H : ℝ) :
    HasDerivAt (deriv (steadyStateExponent r₁ r₂ a kₛ μ)) (peakSecondDeriv r₁ r₂ a H) H := by
  have hderiv_eq : deriv (steadyStateExponent r₁ r₂ a kₛ μ) =
      fun x ↦ sycophanticDrift r₁ r₂ a x - kₛ * μ := by
    ext x
    rw [deriv_steadyStateExponent_eq_stochasticDrift, stochasticDrift_apply]
  rw [hderiv_eq]
  refine ((hasDerivAt_sycophanticDrift r₁ r₂ a H).sub_const (kₛ * μ)).congr_deriv ?_
  rw [peakSecondDeriv_apply, Real.cosh_eq, Real.sinh_eq]
  ring

/-- Dimensionless Gibbs energy `-K f(H)` for the stationary Fokker-Planck distribution. -/
noncomputable def steadyStateEnergy (r₁ r₂ a kₛ μ D H : ℝ) : ℝ :=
  -inverseNoiseScale D kₛ * steadyStateExponent r₁ r₂ a kₛ μ H

theorem steadyStateEnergy_def (r₁ r₂ a kₛ μ D : ℝ) :
    steadyStateEnergy r₁ r₂ a kₛ μ D = fun H ↦
      -inverseNoiseScale D kₛ * steadyStateExponent r₁ r₂ a kₛ μ H := by rfl

@[simp]
theorem steadyStateEnergy_apply (r₁ r₂ a kₛ μ D H : ℝ) :
    steadyStateEnergy r₁ r₂ a kₛ μ D H =
      -inverseNoiseScale D kₛ * steadyStateExponent r₁ r₂ a kₛ μ H := by rfl

/-- Normalized steady-state probability density `P(H) = Z⁻¹ exp(K f(H))` built on the canonical
`ProbabilityTheory.gibbsDensity` carrier with Lebesgue reference measure on `ℝ`. -/
noncomputable def steadyStateDensity (r₁ r₂ a kₛ μ D H : ℝ) : ℝ :=
  ProbabilityTheory.gibbsDensity volume (steadyStateEnergy r₁ r₂ a kₛ μ D) H

theorem steadyStateDensity_def (r₁ r₂ a kₛ μ D : ℝ) :
    steadyStateDensity r₁ r₂ a kₛ μ D =
      ProbabilityTheory.gibbsDensity volume (steadyStateEnergy r₁ r₂ a kₛ μ D) := by rfl

@[simp]
theorem steadyStateDensity_apply (r₁ r₂ a kₛ μ D H : ℝ) :
    steadyStateDensity r₁ r₂ a kₛ μ D H =
      (ProbabilityTheory.gibbsPartition volume (steadyStateEnergy r₁ r₂ a kₛ μ D))⁻¹ *
        Real.exp (inverseNoiseScale D kₛ * steadyStateExponent r₁ r₂ a kₛ μ H) := by
  rw [steadyStateDensity_def, ProbabilityTheory.gibbsDensity_apply, steadyStateEnergy_apply,
    neg_mul, neg_neg]

/-- Normalized steady-state Gibbs probability measure on `ℝ` built on the canonical
`ProbabilityTheory.gibbsPosterior` carrier. -/
noncomputable def steadyStateMeasure (r₁ r₂ a kₛ μ D : ℝ) : Measure ℝ :=
  ProbabilityTheory.gibbsPosterior volume (steadyStateEnergy r₁ r₂ a kₛ μ D)

theorem steadyStateMeasure_def (r₁ r₂ a kₛ μ D : ℝ) :
    steadyStateMeasure r₁ r₂ a kₛ μ D =
      ProbabilityTheory.gibbsPosterior volume (steadyStateEnergy r₁ r₂ a kₛ μ D) := by rfl

/-! ### Human-bot pairings -/

/-- State-dependent source mean `μ(H) = -b H` modeling a factual sycophantic bot that cherry-picks
authentic evidence aligned with the user's current conviction. -/
def factualSycophanticMean (b H : ℝ) : ℝ :=
  -b * H

theorem factualSycophanticMean_def (b : ℝ) : factualSycophanticMean b = fun H ↦ -b * H := by rfl

@[simp]
theorem factualSycophanticMean_apply (b H : ℝ) : factualSycophanticMean b H = -b * H := by rfl

/-- Effective drift under a factual sycophantic bot (`μ(H) = -b H`), equal to the deterministic
sycophantic drift with amplified feedback gain `a + kₛ b`. -/
theorem stochasticDrift_factualSycophanticMean (r₁ r₂ a kₛ b H : ℝ) :
    stochasticDrift r₁ r₂ a kₛ (factualSycophanticMean b H) H =
      sycophanticDrift r₁ r₂ (a + kₛ * b) H := by
  simp only [stochasticDrift_apply, sycophanticDrift_apply, factualSycophanticMean_apply]
  ring

/-- For an ideal bot (`aₑ = 0`) or an informed user (`a_f = 0`), the sycophantic loop gain
`echoGain aₑ a_f` vanishes and `sycophanticDrift` reduces to pure baseline decay `-Θ(H)`. -/
theorem sycophanticDrift_ideal_or_informed (r₁ r₂ aₑ a_f H : ℝ) (h : aₑ = 0 ∨ a_f = 0) :
    sycophanticDrift r₁ r₂ (echoGain aₑ a_f) H = -baselineDecay r₁ r₂ H := by
  rcases h with rfl | rfl <;> simp [echoGain_apply, sycophanticDrift_apply]

end Papers.arxiv_2606_20718

end
