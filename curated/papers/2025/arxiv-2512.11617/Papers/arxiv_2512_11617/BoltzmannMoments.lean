module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sasha Glendinning, Susana N. Gomes,
   Marie-Therese Wolfram, "What is the optimal way to lie? From microscopic to kinetic
   descriptions of consensus control", arXiv:2512.11617v1, https://arxiv.org/abs/2512.11617v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11617.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak Boltzmann Collision Operators, Moment Evolution, and Quasi-Invariant Limits

This module formalizes Section 4.3 of Glendinning, Gomes, and Wolfram (`arXiv:2512.11617v1`):
weak Boltzmann collision operators (`sec:boltzmann-eqnanal`), mass conservation, constant-`P`
mean and second-moment evolution equations, and the quasi-invariant rescaling limit
(`sec:quasi-invariant-limit`), under standard Lean axioms.

## Main declarations

- `boltzmannTruthCollision`, `boltzmannTruthCollision_def`, `boltzmannLiarCollision`,
  `boltzmannLiarCollision_def`, `boltzmannCollision_const_one`, `boltzmannLiarCollision_id_constP`,
  `boltzmannTruthCollision_id_constP`, `boltzmannTruthCollision_sq_constP_integral_eq`,
  `boltzmannTruthCollision_sq_constP`, `boltzmannLiarCollision_sq_constP_integral_eq`,
  `boltzmannLiarCollision_sq_constP`, `boltzmannSecondMoment_collision_sum`,
  `boltzmannSecondMoment_collision_sum_moments`: weak Boltzmann collision operators, mass
  conservation, and first- and second-moment collision evaluations.
- `boltzmannConstPMeanRate`, `boltzmannConstPMean`, `boltzmannConstPMean_hasDerivAt`,
  `boltzmannConstPMean_tendsto`, `boltzmannSecondMoment_rhs_identity`,
  `boltzmannSecondMoment_steadyMean_identity`, `boltzmannSecondMoment_decay_rate_nonpos`,
  `boltzmannSecondMoment_centered_nonneg`, `expInt`, `boltzmannConstPSecondMoment`,
  `boltzmannConstPSecondMoment_hasDerivAt`, `boltzmannSecondMoment_decay_rate_pos`,
  `boltzmannSecondMoment_decay_rate_neg_of_strict`, `boltzmannConstPSecondMoment_tendsto`,
  `boltzmannConstPSecondMoment_centered_tendsto`, `boltzmannSecondMoment_ode_eq`,
  `boltzmannSecondMoment_ode_tendsto`, `quasiInvariant_meanRate_eq`,
  `quasiInvariant_meanRate_line682_counterexample`, `quasiInvariant_meanRate_tendsto`,
  `quasiInvariant_secondMoment_tendsto`, `quasiInvariant_secondMoment_xd_coeff_eq`,
  `quasiInvariant_secondMoment_line685_counterexample`, `boltzmannMoments_witness`: moment ODEs,
  quasi-invariant rescaling limits, and non-vacuity witness.

## Source correspondence

- `main.tex`, Section 4.3 (`sec:boltzmann-eqnanal`,
  `sec:quasi-invariant-limit`).

## Formalization notes

- In `sec:quasi-invariant-limit` (line 682), the pre-limit mean drift denominator is written
  `\kappa + \varepsilon P` instead of `\kappa + \varepsilon P^2` (see
  `quasiInvariant_meanRate_eq` and `quasiInvariant_meanRate_line682_counterexample`); both yield
  the same `ε → 0⁺` limit (`quasiInvariant_meanRate_tendsto`).
- In `sec:quasi-invariant-limit` (line 685), the pre-limit `x_d^2` coefficient denominator is
  written `(\kappa + \varepsilon P)^2` instead of `(\kappa + \varepsilon P^2)^2` (see
  `quasiInvariant_secondMoment_xd_coeff_eq` and
  `quasiInvariant_secondMoment_line685_counterexample`); both yield the same `ε → 0⁺` limit
  (`quasiInvariant_secondMoment_tendsto`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_11617

open Filter MeasureTheory Topology

/-! ### 1. Weak Boltzmann Collision Operators and Moment Evolution (`sec:boltzmann-eqnanal`) -/

/-- Weak Boltzmann truth-teller collision operator `(Q_T(f_T, f_T), φ)` (`eq:boltz-rhs`). -/
def boltzmannTruthCollision {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P D φ fT : ℝ → ℝ) (Θ : Ω → ℝ) (ηT α : ℝ) : ℝ :=
  ηT * ∫ ω, (∫ x in opinionInterval, ∫ x' in opinionInterval,
    (φ (binaryTruthUpdate P D α x x' (Θ ω)) - φ x) * fT x * fT x') ∂μ

lemma boltzmannTruthCollision_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P D φ fT : ℝ → ℝ) (Θ : Ω → ℝ) (ηT α : ℝ) :
    boltzmannTruthCollision μ P D φ fT Θ ηT α =
      ηT * ∫ ω, (∫ x in opinionInterval, ∫ x' in opinionInterval,
        (φ (binaryTruthUpdate P D α x x' (Θ ω)) - φ x) * fT x * fT x') ∂μ := rfl

/-- Weak Boltzmann liar collision operator `(Q_L(f_T, ρ δ_{x_d}), φ)` (`eq:boltz-liar-rhs`). -/
def boltzmannLiarCollision {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P D φ fT : ℝ → ℝ) (Θ : Ω → ℝ) (ηL α ν xd ρ : ℝ) : ℝ :=
  ρ * ηL * ∫ ω, (∫ x in opinionInterval,
    (φ (binaryLiarUpdate P D α ν xd x (Θ ω)) - φ x) * fT x) ∂μ

lemma boltzmannLiarCollision_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P D φ fT : ℝ → ℝ) (Θ : Ω → ℝ) (ηL α ν xd ρ : ℝ) :
    boltzmannLiarCollision μ P D φ fT Θ ηL α ν xd ρ =
      ρ * ηL * ∫ ω, (∫ x in opinionInterval,
        (φ (binaryLiarUpdate P D α ν xd x (Θ ω)) - φ x) * fT x) ∂μ := rfl

/-- Conservation of total truth-teller mass: evaluating either weak collision operator against
`φ(x) = 1` yields `0` (line 617). -/
theorem boltzmannCollision_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P D fT : ℝ → ℝ) (Θ : Ω → ℝ) (ηT ηL α ν xd ρ : ℝ) :
    boltzmannTruthCollision μ P D (fun _ ↦ 1) fT Θ ηT α = 0 ∧
      boltzmannLiarCollision μ P D (fun _ ↦ 1) fT Θ ηL α ν xd ρ = 0 := by
  simp [boltzmannTruthCollision_def, boltzmannLiarCollision_def]

/-- Exponential relaxation rate of the mean opinion for constant interaction kernel
`P(x) = P₀` (line 632). -/
def boltzmannConstPMeanRate (ρ ηL α ν P₀ : ℝ) : ℝ :=
  ρ * ηL * ((ν * α * P₀ + α ^ 2 * P₀ ^ 2) / (ν + α ^ 2 * P₀ ^ 2))

lemma boltzmannConstPMeanRate_def (ρ ηL α ν P₀ : ℝ) :
    boltzmannConstPMeanRate ρ ηL α ν P₀ =
      ρ * ηL * ((ν * α * P₀ + α ^ 2 * P₀ ^ 2) / (ν + α ^ 2 * P₀ ^ 2)) := rfl

/-- Constant-`P` liar weak collision operator evaluated on `φ = id` reduces to the linear mean
relaxation drift `boltzmannConstPMeanRate ρ ηL α ν P₀ * (-mT + xd)` (`eq:mean-oneliar`,
line 632). -/
theorem boltzmannLiarCollision_id_constP {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {D fT : ℝ → ℝ} {Θ : Ω → ℝ} {ηL α ν xd ρ P₀ mT : ℝ}
    (hΘ_int : Integrable Θ μ) (hΘ_zero : ∫ ω, Θ ω ∂μ = 0)
    (hf_int : IntegrableOn fT opinionInterval volume)
    (hxf_int : IntegrableOn (fun x ↦ x * fT x) opinionInterval volume)
    (hDf_int : IntegrableOn (fun x ↦ D x * fT x) opinionInterval volume)
    (hmass : ∫ x in opinionInterval, fT x = 1)
    (hmean : ∫ x in opinionInterval, x * fT x = mT) :
    boltzmannLiarCollision μ (fun _ ↦ P₀) D id fT Θ ηL α ν xd ρ =
      boltzmannConstPMeanRate ρ ηL α ν P₀ * (-mT + xd) := by
  set c : ℝ := α * P₀ * ((ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2))
  have hinner : ∀ ω : Ω, (∫ x in opinionInterval,
      (id (binaryLiarUpdate (fun _ ↦ P₀) D α ν xd x (Θ ω)) - id x) * fT x) =
      c * (-mT + xd) + Θ ω * ∫ x in opinionInterval, D x * fT x := by
    intro ω
    have hpt : ∀ x : ℝ, (id (binaryLiarUpdate (fun _ ↦ P₀) D α ν xd x (Θ ω)) - id x) * fT x =
        (c * xd * fT x - c * (x * fT x)) + Θ ω * (D x * fT x) := by
      intro x; simp only [id_eq, binaryLiarUpdate_def, c]; ring
    simp_rw [hpt]
    let h1 := hf_int.const_mul (c * xd); let h2 := hxf_int.const_mul c
    have h12 : IntegrableOn (fun x ↦ c * xd * fT x - c * (x * fT x)) opinionInterval volume :=
      h1.sub h2
    rw [integral_add h12 (hDf_int.const_mul (Θ ω)), integral_sub h1 h2, integral_const_mul,
      integral_const_mul, integral_const_mul, hmass, hmean]; ring
  simp_rw [boltzmannLiarCollision_def, hinner]
  rw [integral_add (integrable_const _) (hΘ_int.mul_const _), integral_const, probReal_univ,
    one_smul, integral_mul_const, hΘ_zero, zero_mul, add_zero, boltzmannConstPMeanRate_def]
  simp only [c]; ring

/-- Constant-`P` truth-teller weak collision operator evaluated on `φ = id` vanishes by Fubini
antisymmetry (`integral_integral_swap`, line 626). -/
theorem boltzmannTruthCollision_id_constP {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {D fT : ℝ → ℝ} {Θ : Ω → ℝ} {ηT α P₀ : ℝ}
    (hΘ_zero : ∫ ω, Θ ω ∂μ = 0)
    (hf_int : IntegrableOn fT opinionInterval volume)
    (hxf_int : IntegrableOn (fun x ↦ x * fT x) opinionInterval volume)
    (hDf_int : IntegrableOn (fun x ↦ D x * fT x) opinionInterval volume) :
    boltzmannTruthCollision μ (fun _ ↦ P₀) D id fT Θ ηT α = 0 := by
  let νI : Measure ℝ := volume.restrict opinionInterval
  have hf_ν : Integrable fT νI := hf_int
  have hxf_ν : Integrable (fun x ↦ x * fT x) νI := hxf_int
  have hDf_ν : Integrable (fun x ↦ D x * fT x) νI := hDf_int
  have hswap : (∫ x, (∫ x', fT x * (x' * fT x') ∂νI) ∂νI) =
      ∫ x, (∫ x', (x * fT x) * fT x' ∂νI) ∂νI := by
    rw [integral_integral_swap (hf_ν.mul_prod hxf_ν)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ by ring))
  have hinner : ∀ ω : Ω, (∫ x, (∫ x',
      (id (binaryTruthUpdate (fun _ ↦ P₀) D α x x' (Θ ω)) - id x) * fT x * fT x' ∂νI) ∂νI) =
      Θ ω * ∫ x, (∫ x', (D x * fT x) * fT x' ∂νI) ∂νI := by
    intro ω
    have hpt : ∀ x x' : ℝ,
        (id (binaryTruthUpdate (fun _ ↦ P₀) D α x x' (Θ ω)) - id x) * fT x * fT x' =
          α * P₀ * (fT x * (x' * fT x') - (x * fT x) * fT x') +
            Θ ω * ((D x * fT x) * fT x') := by
      intro x x'; simp only [id_eq, binaryTruthUpdate_def]; ring
    simp_rw [hpt]
    let hA_x (x : ℝ) := hxf_ν.const_mul (fT x)
    let hB_x (x : ℝ) := hf_ν.const_mul (x * fT x)
    let hC_x (x : ℝ) := hf_ν.const_mul (D x * fT x)
    have hA_int : Integrable (fun x ↦ ∫ x', fT x * (x' * fT x') ∂νI) νI := by
      simp_rw [integral_const_mul]; exact hf_ν.mul_const _
    have hB_int : Integrable (fun x ↦ ∫ x', (x * fT x) * fT x' ∂νI) νI := by
      simp_rw [integral_const_mul]; exact hxf_ν.mul_const _
    have hC_int : Integrable (fun x ↦ ∫ x', (D x * fT x) * fT x' ∂νI) νI := by
      simp_rw [integral_const_mul]; exact hDf_ν.mul_const _
    have h1 : ∀ x : ℝ, (∫ x', α * P₀ * (fT x * (x' * fT x') - (x * fT x) * fT x') +
        Θ ω * ((D x * fT x) * fT x') ∂νI) =
        α * P₀ * ((∫ x', fT x * (x' * fT x') ∂νI) - ∫ x', (x * fT x) * fT x' ∂νI) +
          Θ ω * ∫ x', (D x * fT x) * fT x' ∂νI := by
      intro x
      have hAB : Integrable (fun x' ↦ fT x * (x' * fT x') - (x * fT x) * fT x') νI :=
        (hA_x x).sub (hB_x x)
      rw [integral_add (hAB.const_mul _) ((hC_x x).const_mul _),
        integral_const_mul, integral_sub (hA_x x) (hB_x x), integral_const_mul (Θ ω)]
    simp_rw [h1]
    have hAB_int : Integrable
        (fun x ↦ (∫ x', fT x * (x' * fT x') ∂νI) - ∫ x', (x * fT x) * fT x' ∂νI) νI :=
      hA_int.sub hB_int
    rw [integral_add (hAB_int.const_mul _) (hC_int.const_mul _),
      integral_const_mul, integral_sub hA_int hB_int, integral_const_mul, hswap, sub_self,
      mul_zero, zero_add]
  rw [boltzmannTruthCollision_def]
  change ηT * ∫ ω, (∫ x, (∫ x',
    (id (binaryTruthUpdate (fun _ ↦ P₀) D α x x' (Θ ω)) - id x) * fT x * fT x' ∂νI) ∂νI) ∂μ = 0
  simp_rw [hinner]; rw [integral_mul_const, hΘ_zero, zero_mul, mul_zero]

/-- Exact analytical solution `m_T(t)` to the constant-`P` mean opinion ODE (line 636). -/
def boltzmannConstPMean (ρ ηL α ν P₀ xd m₀ t : ℝ) : ℝ :=
  (m₀ - xd) * Real.exp (-boltzmannConstPMeanRate ρ ηL α ν P₀ * t) + xd

lemma boltzmannConstPMean_def (ρ ηL α ν P₀ xd m₀ t : ℝ) :
    boltzmannConstPMean ρ ηL α ν P₀ xd m₀ t =
      (m₀ - xd) * Real.exp (-boltzmannConstPMeanRate ρ ηL α ν P₀ * t) + xd := rfl

@[simp]
lemma boltzmannConstPMean_zero (ρ ηL α ν P₀ xd m₀ : ℝ) :
    boltzmannConstPMean ρ ηL α ν P₀ xd m₀ 0 = m₀ := by simp [boltzmannConstPMean_def]

/-- `boltzmannConstPMean` solves the constant-`P` mean opinion ODE (line 632). -/
theorem boltzmannConstPMean_hasDerivAt (ρ ηL α ν P₀ xd m₀ t : ℝ) :
    HasDerivAt (boltzmannConstPMean ρ ηL α ν P₀ xd m₀)
      (boltzmannConstPMeanRate ρ ηL α ν P₀ *
        (-boltzmannConstPMean ρ ηL α ν P₀ xd m₀ t + xd)) t := by
  set r := boltzmannConstPMeanRate ρ ηL α ν P₀
  have h1 : HasDerivAt (fun s : ℝ ↦ -r * s) (-r) t := by
    simpa using (hasDerivAt_id t).const_mul (-r)
  have h2 : HasDerivAt (fun s : ℝ ↦ (m₀ - xd) * Real.exp (-r * s) + xd)
      ((m₀ - xd) * (Real.exp (-r * t) * (-r))) t := by
    simpa using ((Real.hasDerivAt_exp (-r * t)).comp t h1).const_mul (m₀ - xd) |>.add_const xd
  exact h2.congr_deriv (by rw [boltzmannConstPMean_def]; ring)

/-- Exponential convergence `m_T(t) → x_d` as `t → +∞` for `ρ, η_L, P₀, ν, α > 0` (line 638). -/
theorem boltzmannConstPMean_tendsto {ρ ηL α ν P₀ xd m₀ : ℝ}
    (hρ : 0 < ρ) (hηL : 0 < ηL) (hP₀ : 0 < P₀) (hν : 0 < ν) (hα : 0 < α) :
    Tendsto (boltzmannConstPMean ρ ηL α ν P₀ xd m₀) atTop (nhds xd) := by
  have hr : 0 < boltzmannConstPMeanRate ρ ηL α ν P₀ := by
    rw [boltzmannConstPMeanRate_def]; positivity
  have hlin : Tendsto (fun t : ℝ ↦ -boltzmannConstPMeanRate ρ ηL α ν P₀ * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-boltzmannConstPMeanRate ρ ηL α ν P₀ * t))
      atTop (nhds 0) := Real.tendsto_exp_atBot.comp hlin
  rw [show boltzmannConstPMean ρ ηL α ν P₀ xd m₀ =
      fun t ↦ (m₀ - xd) * Real.exp (-boltzmannConstPMeanRate ρ ηL α ν P₀ * t) + xd from rfl]
  simpa only [mul_zero, zero_add] using (hexp.const_mul (m₀ - xd)).add_const xd

/-- Exact algebraic expansion of the diffusion-free second-moment RHS in terms of `V_T`, `m_T`,
and `x_d` (lines 648–659). -/
theorem boltzmannSecondMoment_rhs_identity (ηT ηL ρ α P₀ γ xd m V : ℝ) :
    ηT * (α ^ 2 * P₀ ^ 2 * (2 * V - 2 * m ^ 2) + 2 * α * P₀ * (m ^ 2 - V)) +
      ρ * ηL * (α ^ 2 * P₀ ^ 2 * γ ^ 2 * (xd ^ 2 - 2 * xd * m + V) +
        2 * α * P₀ * γ * (xd * m - V)) =
      (2 * ηT * (α ^ 2 * P₀ ^ 2 - α * P₀) +
        ρ * ηL * (α ^ 2 * P₀ ^ 2 * γ ^ 2 - 2 * α * P₀ * γ)) * V +
      2 * ηT * (-α ^ 2 * P₀ ^ 2 + α * P₀) * m ^ 2 +
      ρ * ηL * α ^ 2 * P₀ ^ 2 * γ ^ 2 * xd ^ 2 +
      2 * ρ * ηL * (-α ^ 2 * P₀ ^ 2 * γ ^ 2 + α * P₀ * γ) * xd * m := by ring

/-- Specialization of `boltzmannSecondMoment_rhs_identity` at `m = x_d` (line 663). -/
theorem boltzmannSecondMoment_steadyMean_identity (ηT ηL ρ α P₀ γ xd V : ℝ) :
    (2 * ηT * (α ^ 2 * P₀ ^ 2 - α * P₀) +
        ρ * ηL * (α ^ 2 * P₀ ^ 2 * γ ^ 2 - 2 * α * P₀ * γ)) * V +
      2 * ηT * (-α ^ 2 * P₀ ^ 2 + α * P₀) * xd ^ 2 +
      ρ * ηL * α ^ 2 * P₀ ^ 2 * γ ^ 2 * xd ^ 2 +
      2 * ρ * ηL * (-α ^ 2 * P₀ ^ 2 * γ ^ 2 + α * P₀ * γ) * xd * xd =
      (-2 * ηT * α * P₀ * (1 - α * P₀) -
        ρ * ηL * α * P₀ * γ * (2 - α * P₀ * γ)) * (V - xd ^ 2) := by ring

/-- Sufficient condition `0 ≤ α P₀ ≤ 1` and `0 ≤ α P₀ γ ≤ 2` for non-positivity of the
second-moment decay rate (line 665). -/
theorem boltzmannSecondMoment_decay_rate_nonpos {ηT ηL ρ α P₀ γ : ℝ}
    (hηT : 0 ≤ ηT) (hηL : 0 ≤ ηL) (hρ : 0 ≤ ρ)
    (h1_lo : 0 ≤ α * P₀) (h1_hi : α * P₀ ≤ 1)
    (h2_lo : 0 ≤ α * P₀ * γ) (h2_hi : α * P₀ * γ ≤ 2) :
    -2 * ηT * α * P₀ * (1 - α * P₀) - ρ * ηL * α * P₀ * γ * (2 - α * P₀ * γ) ≤ 0 := by
  have ht1 : 0 ≤ 2 * ηT * (α * P₀) * (1 - α * P₀) := mul_nonneg (by positivity) (by linarith)
  have ht2 : 0 ≤ ρ * ηL * (α * P₀ * γ) * (2 - α * P₀ * γ) :=
    mul_nonneg (by positivity) (by linarith)
  linarith [show 2 * ηT * α * P₀ * (1 - α * P₀) = 2 * ηT * (α * P₀) * (1 - α * P₀) by ring,
    show ρ * ηL * α * P₀ * γ * (2 - α * P₀ * γ) = ρ * ηL * (α * P₀ * γ) * (2 - α * P₀ * γ) by ring]

/-- Mean-square distance `V_T - 2 x_d m_T + x_d^2 = (V_T - m_T^2) + (m_T - x_d)^2 ≥ 0`
(line 669). -/
theorem boltzmannSecondMoment_centered_nonneg (V m xd : ℝ) (hvar : m ^ 2 ≤ V) :
    0 ≤ V - 2 * xd * m + xd ^ 2 := by nlinarith [sq_nonneg (m - xd)]

private lemma boltzmann_quad_noise_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Θ : Ω → ℝ} {σ A CT Dint : ℝ}
    (hΘ_int : Integrable Θ μ) (hΘ_zero : ∫ ω, Θ ω ∂μ = 0)
    (hΘ_sq_int : Integrable (fun ω ↦ Θ ω ^ 2) μ) (hΘ_sq : ∫ ω, Θ ω ^ 2 ∂μ = σ ^ 2) :
    (∫ ω, A + Θ ω * CT + Θ ω ^ 2 * Dint ∂μ) = A + σ ^ 2 * Dint := by
  have h1 : Integrable (fun _ : Ω ↦ A) μ := integrable_const A
  have h2 : Integrable (fun ω : Ω ↦ Θ ω * CT) μ := hΘ_int.mul_const CT
  have h3 : Integrable (fun ω : Ω ↦ Θ ω ^ 2 * Dint) μ := hΘ_sq_int.mul_const Dint
  have ha : (∫ ω : Ω, A + Θ ω * CT + Θ ω ^ 2 * Dint ∂μ) =
      (∫ ω : Ω, A + Θ ω * CT ∂μ) + ∫ ω : Ω, Θ ω ^ 2 * Dint ∂μ :=
    integral_add (f := fun ω : Ω ↦ A + Θ ω * CT) (g := fun ω : Ω ↦ Θ ω ^ 2 * Dint) (h1.add h2) h3
  have hb : (∫ ω : Ω, A + Θ ω * CT ∂μ) = (∫ _ : Ω, A ∂μ) + ∫ ω : Ω, Θ ω * CT ∂μ :=
    integral_add (f := fun _ : Ω ↦ A) (g := fun ω : Ω ↦ Θ ω * CT) h1 h2
  rw [ha, hb, integral_const, probReal_univ, one_smul, integral_mul_const, integral_mul_const,
    hΘ_zero, zero_mul, add_zero, hΘ_sq]

private lemma boltzmannTruthCollision_sq_drift_inner_eq {fT : ℝ → ℝ} {α P₀ mT VT : ℝ}
    (hf : Integrable fT (volume.restrict opinionInterval))
    (hxf : Integrable (fun x ↦ x * fT x) (volume.restrict opinionInterval))
    (hx2f : Integrable (fun x ↦ x ^ 2 * fT x) (volume.restrict opinionInterval))
    (hmass : ∫ x in opinionInterval, fT x = 1) (hmean : ∫ x in opinionInterval, x * fT x = mT)
    (hsec : ∫ x in opinionInterval, x ^ 2 * fT x = VT) (x : ℝ) :
    (∫ x' in opinionInterval,
        (α ^ 2 * P₀ ^ 2 * (x' - x) ^ 2 + 2 * α * P₀ * x * (x' - x)) * fT x * fT x') =
      (α ^ 2 * P₀ ^ 2) * (VT * fT x) + (2 * α * P₀ - 2 * α ^ 2 * P₀ ^ 2) * (mT * (x * fT x)) +
        (α ^ 2 * P₀ ^ 2 - 2 * α * P₀) * (x ^ 2 * fT x) := by
  let νI : Measure ℝ := volume.restrict opinionInterval
  have hm : ∫ x', fT x' ∂νI = 1 := hmass
  have hn : ∫ x', x' * fT x' ∂νI = mT := hmean
  have hs : ∫ x', x' ^ 2 * fT x' ∂νI = VT := hsec
  let f1 : ℝ → ℝ := fun x' ↦ (α ^ 2 * P₀ ^ 2) * (fT x * (x' ^ 2 * fT x'))
  let f2 : ℝ → ℝ := fun x' ↦ (2 * α * P₀ - 2 * α ^ 2 * P₀ ^ 2) * ((x * fT x) * (x' * fT x'))
  let f3 : ℝ → ℝ := fun x' ↦ (α ^ 2 * P₀ ^ 2 - 2 * α * P₀) * ((x ^ 2 * fT x) * fT x')
  have hpt : ∀ x' : ℝ, (α ^ 2 * P₀ ^ 2 * (x' - x) ^ 2 + 2 * α * P₀ * x * (x' - x)) *
      fT x * fT x' = f1 x' + f2 x' + f3 x' := by intro x'; dsimp only [f1, f2, f3]; ring
  change (∫ x', (α ^ 2 * P₀ ^ 2 * (x' - x) ^ 2 + 2 * α * P₀ * x * (x' - x)) *
    fT x * fT x' ∂νI) = _
  simp_rw [hpt]
  have i1 : Integrable f1 νI := (hx2f.const_mul _).const_mul _
  have i2 : Integrable f2 νI := (hxf.const_mul _).const_mul _
  have i3 : Integrable f3 νI := (hf.const_mul _).const_mul _
  rw [integral_add (f := fun x' ↦ f1 x' + f2 x') (g := f3) (i1.add i2) i3,
    integral_add (f := f1) (g := f2) i1 i2]
  dsimp only [f1, f2, f3]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, hs, hn, hm]; ring

/-- Evaluation of the truth-teller second-moment drift double integral in terms of `m_T` and
`V_T` (`main.tex:648–659`). -/
theorem boltzmannTruthCollision_sq_constP_integral_eq
    {fT : ℝ → ℝ} {α P₀ mT VT : ℝ}
    (hf_int : IntegrableOn fT opinionInterval volume)
    (hxf_int : IntegrableOn (fun x ↦ x * fT x) opinionInterval volume)
    (hx2f_int : IntegrableOn (fun x ↦ x ^ 2 * fT x) opinionInterval volume)
    (hmass : ∫ x in opinionInterval, fT x = 1) (hmean : ∫ x in opinionInterval, x * fT x = mT)
    (hsec : ∫ x in opinionInterval, x ^ 2 * fT x = VT) :
    ∫ x in opinionInterval, ∫ x' in opinionInterval,
        (α ^ 2 * P₀ ^ 2 * (x' - x) ^ 2 + 2 * α * P₀ * x * (x' - x)) * fT x * fT x' =
      α ^ 2 * P₀ ^ 2 * (2 * VT - 2 * mT ^ 2) + 2 * α * P₀ * (mT ^ 2 - VT) := by
  let νI : Measure ℝ := volume.restrict opinionInterval
  have hm : ∫ x, fT x ∂νI = 1 := hmass
  have hn : ∫ x, x * fT x ∂νI = mT := hmean
  have hs : ∫ x, x ^ 2 * fT x ∂νI = VT := hsec
  simp_rw [boltzmannTruthCollision_sq_drift_inner_eq hf_int hxf_int hx2f_int hmass hmean hsec]
  let g1 : ℝ → ℝ := fun x ↦ (α ^ 2 * P₀ ^ 2) * (VT * fT x)
  let g2 : ℝ → ℝ := fun x ↦ (2 * α * P₀ - 2 * α ^ 2 * P₀ ^ 2) * (mT * (x * fT x))
  let g3 : ℝ → ℝ := fun x ↦ (α ^ 2 * P₀ ^ 2 - 2 * α * P₀) * (x ^ 2 * fT x)
  have j1 : Integrable g1 νI := (hf_int.const_mul _).const_mul _
  have j2 : Integrable g2 νI := (hxf_int.const_mul _).const_mul _
  have j3 : Integrable g3 νI := hx2f_int.const_mul _
  change (∫ x, g1 x + g2 x + g3 x ∂νI) = _
  rw [integral_add (f := fun x ↦ g1 x + g2 x) (g := g3) (j1.add j2) j3,
    integral_add (f := g1) (g := g2) j1 j2]
  dsimp only [g1, g2, g3]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, hm, hn, hs]; ring

/-- Evaluation of `boltzmannTruthCollision` on `φ(x) = x^2` for constant `P(x) = P₀` under
probability-measure noise `Θ` of mean `0` and variance `σ^2` (`main.tex:648`). -/
theorem boltzmannTruthCollision_sq_constP {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {D fT : ℝ → ℝ} {Θ : Ω → ℝ} {ηT α P₀ σ mT VT : ℝ}
    (hΘ_int : Integrable Θ μ) (hΘ_zero : ∫ ω, Θ ω ∂μ = 0)
    (hΘ_sq_int : Integrable (fun ω ↦ Θ ω ^ 2) μ) (hΘ_sq : ∫ ω, Θ ω ^ 2 ∂μ = σ ^ 2)
    (hf_int : IntegrableOn fT opinionInterval volume)
    (hxf_int : IntegrableOn (fun x ↦ x * fT x) opinionInterval volume)
    (hx2f_int : IntegrableOn (fun x ↦ x ^ 2 * fT x) opinionInterval volume)
    (hDf_int : IntegrableOn (fun x ↦ D x * fT x) opinionInterval volume)
    (hxDf_int : IntegrableOn (fun x ↦ x * D x * fT x) opinionInterval volume)
    (hD2f_int : IntegrableOn (fun x ↦ D x ^ 2 * fT x) opinionInterval volume)
    (hmass : ∫ x in opinionInterval, fT x = 1) (hmean : ∫ x in opinionInterval, x * fT x = mT)
    (hsec : ∫ x in opinionInterval, x ^ 2 * fT x = VT) :
    boltzmannTruthCollision μ (fun _ ↦ P₀) D (fun x ↦ x ^ 2) fT Θ ηT α =
      ηT * (α ^ 2 * P₀ ^ 2 * (2 * VT - 2 * mT ^ 2) + 2 * α * P₀ * (mT ^ 2 - VT)) +
        ηT * σ ^ 2 * ∫ x in opinionInterval, D x ^ 2 * fT x := by
  let νI : Measure ℝ := volume.restrict opinionInterval
  have hm : ∫ x, fT x ∂νI = 1 := hmass
  have hn : ∫ x, x * fT x ∂νI = mT := hmean
  let A : ℝ := α ^ 2 * P₀ ^ 2 * (2 * VT - 2 * mT ^ 2) + 2 * α * P₀ * (mT ^ 2 - VT)
  let Dint : ℝ := ∫ x, D x ^ 2 * fT x ∂νI
  let K : ℝ → ℝ → ℝ := fun x x' ↦
    (α ^ 2 * P₀ ^ 2 * (x' - x) ^ 2 + 2 * α * P₀ * x * (x' - x)) * fT x * fT x'
  let L : ℝ → ℝ → ℝ := fun x x' ↦
    2 * (1 - α * P₀) * ((x * D x * fT x) * fT x') + 2 * α * P₀ * ((D x * fT x) * (x' * fT x'))
  let CT : ℝ := ∫ x, ∫ x', L x x' ∂νI ∂νI
  have hdrift_inner := boltzmannTruthCollision_sq_drift_inner_eq (α := α) (P₀ := P₀)
    hf_int hxf_int hx2f_int hmass hmean hsec
  have hdrift_int : Integrable (fun x ↦ ∫ x', K x x' ∂νI) νI := by
    simp_rw [show (fun x ↦ ∫ x', K x x' ∂νI) = fun x ↦
      (α ^ 2 * P₀ ^ 2) * (VT * fT x) + (2 * α * P₀ - 2 * α ^ 2 * P₀ ^ 2) * (mT * (x * fT x)) +
        (α ^ 2 * P₀ ^ 2 - 2 * α * P₀) * (x ^ 2 * fT x) from funext hdrift_inner]
    exact (((hf_int.const_mul _).const_mul _).add ((hxf_int.const_mul _).const_mul _)).add
      (hx2f_int.const_mul _)
  have hdrift_eq : (∫ x, ∫ x', K x x' ∂νI ∂νI) = A :=
    boltzmannTruthCollision_sq_constP_integral_eq hf_int hxf_int hx2f_int hmass hmean hsec
  have hlin_inner : ∀ x : ℝ, (∫ x', L x x' ∂νI) =
      2 * (1 - α * P₀) * (x * D x * fT x) + 2 * α * P₀ * mT * (D x * fT x) := by
    intro x; dsimp only [L]
    rw [integral_add ((hf_int.const_mul _).const_mul _) ((hxf_int.const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hm, hn]; ring
  have hlin_int : Integrable (fun x ↦ ∫ x', L x x' ∂νI) νI := by
    simp_rw [hlin_inner]; exact (hxDf_int.const_mul _).add (hDf_int.const_mul _)
  have hquad_inner : ∀ x : ℝ, (∫ x', (D x ^ 2 * fT x) * fT x' ∂νI) = D x ^ 2 * fT x := by
    intro x; rw [integral_const_mul, hm, mul_one]
  have hquad_int : Integrable (fun x ↦ ∫ x', (D x ^ 2 * fT x) * fT x' ∂νI) νI := by
    simp_rw [hquad_inner]; exact hD2f_int
  have hinner : ∀ ω : Ω, (∫ x, (∫ x', (binaryTruthUpdate (fun _ ↦ P₀) D α x x' (Θ ω) ^ 2 -
      x ^ 2) * fT x * fT x' ∂νI) ∂νI) = A + Θ ω * CT + Θ ω ^ 2 * Dint := by
    intro ω
    have hpt : ∀ x x' : ℝ,
        (binaryTruthUpdate (fun _ ↦ P₀) D α x x' (Θ ω) ^ 2 - x ^ 2) * fT x * fT x' =
          (K x x' + Θ ω * L x x') + Θ ω ^ 2 * ((D x ^ 2 * fT x) * fT x') := by
      intro x x'; simp only [binaryTruthUpdate_def, K, L]; ring
    have hinner_x : ∀ x : ℝ, (∫ x', (binaryTruthUpdate (fun _ ↦ P₀) D α x x' (Θ ω) ^ 2 -
        x ^ 2) * fT x * fT x' ∂νI) = ((∫ x', K x x' ∂νI) + Θ ω * ∫ x', L x x' ∂νI) +
          Θ ω ^ 2 * ∫ x', (D x ^ 2 * fT x) * fT x' ∂νI := by
      intro x; simp_rw [hpt]
      have k1 : Integrable (fun x' ↦ K x x') νI := by
        have h0 : K x = fun x' ↦ (α ^ 2 * P₀ ^ 2) * (fT x * (x' ^ 2 * fT x')) +
            (2 * α * P₀ - 2 * α ^ 2 * P₀ ^ 2) * ((x * fT x) * (x' * fT x')) +
            (α ^ 2 * P₀ ^ 2 - 2 * α * P₀) * ((x ^ 2 * fT x) * fT x') := by
          ext x'; dsimp only [K]; ring
        rw [show (fun x' ↦ K x x') = K x from rfl, h0]
        exact (((hx2f_int.const_mul _).const_mul _).add
          ((hxf_int.const_mul _).const_mul _)).add ((hf_int.const_mul _).const_mul _)
      have k2 : Integrable (fun x' ↦ L x x') νI :=
        ((hf_int.const_mul _).const_mul _).add ((hxf_int.const_mul _).const_mul _)
      rw [integral_add (f := fun x' ↦ K x x' + Θ ω * L x x')
          (g := fun x' ↦ Θ ω ^ 2 * ((D x ^ 2 * fT x) * fT x'))
          (k1.add (k2.const_mul _)) ((hf_int.const_mul _).const_mul _),
        integral_add (f := fun x' ↦ K x x') (g := fun x' ↦ Θ ω * L x x') k1 (k2.const_mul _),
        integral_const_mul (Θ ω), integral_const_mul (Θ ω ^ 2)]
    simp_rw [hinner_x]
    rw [integral_add (f := fun x ↦ (∫ x', K x x' ∂νI) + Θ ω * ∫ x', L x x' ∂νI)
        (g := fun x ↦ Θ ω ^ 2 * ∫ x', (D x ^ 2 * fT x) * fT x' ∂νI)
        (hdrift_int.add (hlin_int.const_mul _)) (hquad_int.const_mul _),
      integral_add (f := fun x ↦ ∫ x', K x x' ∂νI) (g := fun x ↦ Θ ω * ∫ x', L x x' ∂νI)
        hdrift_int (hlin_int.const_mul _),
      integral_const_mul (Θ ω), integral_const_mul (Θ ω ^ 2), hdrift_eq]
    rw [show (∫ x, ∫ x', (D x ^ 2 * fT x) * fT x' ∂νI ∂νI) =
      Dint by simp_rw [hquad_inner]; rfl]
  rw [boltzmannTruthCollision_def]
  change ηT * ∫ ω, (∫ x, (∫ x', (binaryTruthUpdate (fun _ ↦ P₀) D α x x' (Θ ω) ^ 2 -
    x ^ 2) * fT x * fT x' ∂νI) ∂νI) ∂μ = _
  simp_rw [hinner]; rw [boltzmann_quad_noise_integral μ hΘ_int hΘ_zero hΘ_sq_int hΘ_sq]
  dsimp only [A, Dint]; ring

/-- Evaluation of the liar second-moment drift integral in terms of `m_T` and `V_T`
(`main.tex:648–659`). -/
theorem boltzmannLiarCollision_sq_constP_integral_eq
    {fT : ℝ → ℝ} {α P₀ γ xd mT VT : ℝ}
    (hf_int : IntegrableOn fT opinionInterval volume)
    (hxf_int : IntegrableOn (fun x ↦ x * fT x) opinionInterval volume)
    (hx2f_int : IntegrableOn (fun x ↦ x ^ 2 * fT x) opinionInterval volume)
    (hmass : ∫ x in opinionInterval, fT x = 1) (hmean : ∫ x in opinionInterval, x * fT x = mT)
    (hsec : ∫ x in opinionInterval, x ^ 2 * fT x = VT) :
    ∫ x in opinionInterval,
        (α ^ 2 * P₀ ^ 2 * γ ^ 2 * (xd - x) ^ 2 + 2 * α * P₀ * γ * x * (xd - x)) * fT x =
      α ^ 2 * P₀ ^ 2 * γ ^ 2 * (xd ^ 2 - 2 * xd * mT + VT) + 2 * α * P₀ * γ * (xd * mT - VT) := by
  let νI : Measure ℝ := volume.restrict opinionInterval
  have hm : ∫ x, fT x ∂νI = 1 := hmass
  have hn : ∫ x, x * fT x ∂νI = mT := hmean
  have hs : ∫ x, x ^ 2 * fT x ∂νI = VT := hsec
  let g1 : ℝ → ℝ := fun x ↦ (α ^ 2 * P₀ ^ 2 * γ ^ 2 * xd ^ 2) * fT x
  let g2 : ℝ → ℝ := fun x ↦ (2 * α * P₀ * γ * xd * (1 - α * P₀ * γ)) * (x * fT x)
  let g3 : ℝ → ℝ := fun x ↦ (α ^ 2 * P₀ ^ 2 * γ ^ 2 - 2 * α * P₀ * γ) * (x ^ 2 * fT x)
  have hpt : ∀ x : ℝ, (α ^ 2 * P₀ ^ 2 * γ ^ 2 * (xd - x) ^ 2 +
      2 * α * P₀ * γ * x * (xd - x)) * fT x = g1 x + g2 x + g3 x := by
    intro x; dsimp only [g1, g2, g3]; ring
  change ∫ x, (α ^ 2 * P₀ ^ 2 * γ ^ 2 * (xd - x) ^ 2 +
    2 * α * P₀ * γ * x * (xd - x)) * fT x ∂νI = _
  simp_rw [hpt]
  have i1 := hf_int.const_mul (α ^ 2 * P₀ ^ 2 * γ ^ 2 * xd ^ 2)
  have i2 := hxf_int.const_mul (2 * α * P₀ * γ * xd * (1 - α * P₀ * γ))
  have i3 := hx2f_int.const_mul (α ^ 2 * P₀ ^ 2 * γ ^ 2 - 2 * α * P₀ * γ)
  rw [integral_add (f := fun x ↦ g1 x + g2 x) (g := g3) (i1.add i2) i3,
    integral_add (f := g1) (g := g2) i1 i2]
  dsimp only [g1, g2, g3]; rw [integral_const_mul, integral_const_mul, integral_const_mul,
    hm, hn, hs]; ring

/-- Evaluation of `boltzmannLiarCollision` on `φ(x) = x^2` for constant `P(x) = P₀` under
probability-measure noise `Θ` of mean `0` and variance `σ^2` (`main.tex:648`). -/
theorem boltzmannLiarCollision_sq_constP {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {D fT : ℝ → ℝ} {Θ : Ω → ℝ} {ηL α ν xd ρ P₀ σ mT VT : ℝ}
    (hΘ_int : Integrable Θ μ) (hΘ_zero : ∫ ω, Θ ω ∂μ = 0)
    (hΘ_sq_int : Integrable (fun ω ↦ Θ ω ^ 2) μ) (hΘ_sq : ∫ ω, Θ ω ^ 2 ∂μ = σ ^ 2)
    (hf_int : IntegrableOn fT opinionInterval volume)
    (hxf_int : IntegrableOn (fun x ↦ x * fT x) opinionInterval volume)
    (hx2f_int : IntegrableOn (fun x ↦ x ^ 2 * fT x) opinionInterval volume)
    (hDf_int : IntegrableOn (fun x ↦ D x * fT x) opinionInterval volume)
    (hxDf_int : IntegrableOn (fun x ↦ x * D x * fT x) opinionInterval volume)
    (hD2f_int : IntegrableOn (fun x ↦ D x ^ 2 * fT x) opinionInterval volume)
    (hmass : ∫ x in opinionInterval, fT x = 1) (hmean : ∫ x in opinionInterval, x * fT x = mT)
    (hsec : ∫ x in opinionInterval, x ^ 2 * fT x = VT) :
    let γ := (ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)
    boltzmannLiarCollision μ (fun _ ↦ P₀) D (fun x ↦ x ^ 2) fT Θ ηL α ν xd ρ =
      ρ * ηL * (α ^ 2 * P₀ ^ 2 * γ ^ 2 * (xd ^ 2 - 2 * xd * mT + VT) +
        2 * α * P₀ * γ * (xd * mT - VT)) +
        ρ * ηL * σ ^ 2 * ∫ x in opinionInterval, D x ^ 2 * fT x := by
  intro γ
  let νI : Measure ℝ := volume.restrict opinionInterval
  let A : ℝ := α ^ 2 * P₀ ^ 2 * γ ^ 2 * (xd ^ 2 - 2 * xd * mT + VT) +
    2 * α * P₀ * γ * (xd * mT - VT)
  let CL : ℝ := ∫ x, 2 * (1 - α * P₀ * γ) * (x * D x * fT x) +
    2 * α * P₀ * γ * xd * (D x * fT x) ∂νI
  let Dint : ℝ := ∫ x, D x ^ 2 * fT x ∂νI
  have hdrift_eq : (∫ x, (α ^ 2 * P₀ ^ 2 * γ ^ 2 * (xd - x) ^ 2 +
      2 * α * P₀ * γ * x * (xd - x)) * fT x ∂νI) = A :=
    boltzmannLiarCollision_sq_constP_integral_eq hf_int hxf_int hx2f_int hmass hmean hsec
  have hinner : ∀ ω : Ω, (∫ x,
      (binaryLiarUpdate (fun _ ↦ P₀) D α ν xd x (Θ ω) ^ 2 - x ^ 2) * fT x ∂νI) =
      A + Θ ω * CL + Θ ω ^ 2 * Dint := by
    intro ω
    let t1 : ℝ → ℝ := fun x ↦
      (α ^ 2 * P₀ ^ 2 * γ ^ 2 * (xd - x) ^ 2 + 2 * α * P₀ * γ * x * (xd - x)) * fT x
    let t2 : ℝ → ℝ := fun x ↦
      2 * (1 - α * P₀ * γ) * (x * D x * fT x) + 2 * α * P₀ * γ * xd * (D x * fT x)
    let t3 : ℝ → ℝ := fun x ↦ D x ^ 2 * fT x
    have hpt : ∀ x : ℝ, (binaryLiarUpdate (fun _ ↦ P₀) D α ν xd x (Θ ω) ^ 2 - x ^ 2) * fT x =
        t1 x + Θ ω * t2 x + Θ ω ^ 2 * t3 x := by
      intro x; simp only [t1, t2, t3, binaryLiarUpdate_def, γ]; ring
    simp_rw [hpt]
    have hdrift : Integrable t1 νI := by
      have h0 : t1 = fun x ↦ (α ^ 2 * P₀ ^ 2 * γ ^ 2 * xd ^ 2) * fT x +
          (2 * α * P₀ * γ * xd * (1 - α * P₀ * γ)) * (x * fT x) +
          (α ^ 2 * P₀ ^ 2 * γ ^ 2 - 2 * α * P₀ * γ) * (x ^ 2 * fT x) := by
        ext x; dsimp only [t1]; ring
      rw [h0]; exact ((hf_int.const_mul _).add (hxf_int.const_mul _)).add (hx2f_int.const_mul _)
    have hlin : Integrable t2 νI := (hxDf_int.const_mul _).add (hDf_int.const_mul _)
    rw [integral_add (f := fun x ↦ t1 x + Θ ω * t2 x) (g := fun x ↦ Θ ω ^ 2 * t3 x)
        (hdrift.add (hlin.const_mul _)) (hD2f_int.const_mul _),
      integral_add (f := t1) (g := fun x ↦ Θ ω * t2 x) hdrift (hlin.const_mul _)]
    dsimp only [t1, t2, t3]
    rw [integral_const_mul (Θ ω), integral_const_mul (Θ ω ^ 2), hdrift_eq]
  rw [boltzmannLiarCollision_def]
  change ρ * ηL * ∫ ω, (∫ x,
    (binaryLiarUpdate (fun _ ↦ P₀) D α ν xd x (Θ ω) ^ 2 - x ^ 2) * fT x ∂νI) ∂μ = _
  simp_rw [hinner]; rw [boltzmann_quad_noise_integral μ hΘ_int hΘ_zero hΘ_sq_int hΘ_sq]
  dsimp only [A, Dint]; ring

/-- Combined second-moment Boltzmann collision sum `(Q_T(f_T, f_T), x^2) + (Q_L(f_T, f_L), x^2)`
matching `main.tex:648` verbatim, including the diffusion variance term
`(η_T + ρ η_L) σ^2 ∫_{[-1, 1]} D(x)^2 f_T(x) dx`. -/
theorem boltzmannSecondMoment_collision_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {D fT : ℝ → ℝ} {Θ : Ω → ℝ} {ηT ηL α ν xd ρ P₀ σ mT VT : ℝ}
    (hΘ_int : Integrable Θ μ) (hΘ_zero : ∫ ω, Θ ω ∂μ = 0)
    (hΘ_sq_int : Integrable (fun ω ↦ Θ ω ^ 2) μ) (hΘ_sq : ∫ ω, Θ ω ^ 2 ∂μ = σ ^ 2)
    (hf_int : IntegrableOn fT opinionInterval volume)
    (hxf_int : IntegrableOn (fun x ↦ x * fT x) opinionInterval volume)
    (hx2f_int : IntegrableOn (fun x ↦ x ^ 2 * fT x) opinionInterval volume)
    (hDf_int : IntegrableOn (fun x ↦ D x * fT x) opinionInterval volume)
    (hxDf_int : IntegrableOn (fun x ↦ x * D x * fT x) opinionInterval volume)
    (hD2f_int : IntegrableOn (fun x ↦ D x ^ 2 * fT x) opinionInterval volume)
    (hmass : ∫ x in opinionInterval, fT x = 1) (hmean : ∫ x in opinionInterval, x * fT x = mT)
    (hsec : ∫ x in opinionInterval, x ^ 2 * fT x = VT) :
    let γ := (ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)
    boltzmannTruthCollision μ (fun _ ↦ P₀) D (fun x ↦ x ^ 2) fT Θ ηT α +
        boltzmannLiarCollision μ (fun _ ↦ P₀) D (fun x ↦ x ^ 2) fT Θ ηL α ν xd ρ =
      ηT * (∫ x in opinionInterval, ∫ x' in opinionInterval,
          (α ^ 2 * P₀ ^ 2 * (x' - x) ^ 2 + 2 * α * P₀ * x * (x' - x)) * fT x * fT x') +
        ρ * ηL * (∫ x in opinionInterval,
          (α ^ 2 * P₀ ^ 2 * γ ^ 2 * (xd - x) ^ 2 + 2 * α * P₀ * γ * x * (xd - x)) * fT x) +
        (ηT + ρ * ηL) * σ ^ 2 * ∫ x in opinionInterval, D x ^ 2 * fT x := by
  intro γ
  rw [boltzmannTruthCollision_sq_constP μ hΘ_int hΘ_zero hΘ_sq_int hΘ_sq hf_int hxf_int hx2f_int
      hDf_int hxDf_int hD2f_int hmass hmean hsec,
    boltzmannLiarCollision_sq_constP μ hΘ_int hΘ_zero hΘ_sq_int hΘ_sq hf_int hxf_int hx2f_int
      hDf_int hxDf_int hD2f_int hmass hmean hsec,
    boltzmannTruthCollision_sq_constP_integral_eq hf_int hxf_int hx2f_int hmass hmean hsec,
    boltzmannLiarCollision_sq_constP_integral_eq (γ := γ)
      hf_int hxf_int hx2f_int hmass hmean hsec]; ring

/-- Moment-expanded form of `boltzmannSecondMoment_collision_sum` matching `main.tex:659` plus
the diffusion variance term. -/
theorem boltzmannSecondMoment_collision_sum_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {D fT : ℝ → ℝ} {Θ : Ω → ℝ} {ηT ηL α ν xd ρ P₀ σ mT VT : ℝ}
    (hΘ_int : Integrable Θ μ) (hΘ_zero : ∫ ω, Θ ω ∂μ = 0)
    (hΘ_sq_int : Integrable (fun ω ↦ Θ ω ^ 2) μ) (hΘ_sq : ∫ ω, Θ ω ^ 2 ∂μ = σ ^ 2)
    (hf_int : IntegrableOn fT opinionInterval volume)
    (hxf_int : IntegrableOn (fun x ↦ x * fT x) opinionInterval volume)
    (hx2f_int : IntegrableOn (fun x ↦ x ^ 2 * fT x) opinionInterval volume)
    (hDf_int : IntegrableOn (fun x ↦ D x * fT x) opinionInterval volume)
    (hxDf_int : IntegrableOn (fun x ↦ x * D x * fT x) opinionInterval volume)
    (hD2f_int : IntegrableOn (fun x ↦ D x ^ 2 * fT x) opinionInterval volume)
    (hmass : ∫ x in opinionInterval, fT x = 1) (hmean : ∫ x in opinionInterval, x * fT x = mT)
    (hsec : ∫ x in opinionInterval, x ^ 2 * fT x = VT) :
    let γ := (ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)
    boltzmannTruthCollision μ (fun _ ↦ P₀) D (fun x ↦ x ^ 2) fT Θ ηT α +
        boltzmannLiarCollision μ (fun _ ↦ P₀) D (fun x ↦ x ^ 2) fT Θ ηL α ν xd ρ =
      (2 * ηT * (α ^ 2 * P₀ ^ 2 - α * P₀) +
          ρ * ηL * (α ^ 2 * P₀ ^ 2 * γ ^ 2 - 2 * α * P₀ * γ)) * VT +
        2 * ηT * (-α ^ 2 * P₀ ^ 2 + α * P₀) * mT ^ 2 +
        ρ * ηL * α ^ 2 * P₀ ^ 2 * γ ^ 2 * xd ^ 2 +
        2 * ρ * ηL * (-α ^ 2 * P₀ ^ 2 * γ ^ 2 + α * P₀ * γ) * xd * mT +
        (ηT + ρ * ηL) * σ ^ 2 * ∫ x in opinionInterval, D x ^ 2 * fT x := by
  intro γ
  rw [boltzmannSecondMoment_collision_sum μ hΘ_int hΘ_zero hΘ_sq_int hΘ_sq hf_int hxf_int hx2f_int
      hDf_int hxDf_int hD2f_int hmass hmean hsec,
    boltzmannTruthCollision_sq_constP_integral_eq hf_int hxf_int hx2f_int hmass hmean hsec,
    boltzmannLiarCollision_sq_constP_integral_eq (γ := γ)
      hf_int hxf_int hx2f_int hmass hmean hsec, boltzmannSecondMoment_rhs_identity]

/-- Normalized exponential integral kernel `(exp(μ t) - 1) / μ` (equal to `t` at `μ = 0`). -/
def expInt (μ t : ℝ) : ℝ := if μ = 0 then t else (Real.exp (μ * t) - 1) / μ

lemma expInt_def (μ t : ℝ) : expInt μ t = if μ = 0 then t else (Real.exp (μ * t) - 1) / μ := rfl

@[simp]
lemma expInt_zero (μ : ℝ) : expInt μ 0 = 0 := by by_cases h : μ = 0 <;> simp [expInt_def, h]

private lemma expInt_hasDerivAt (μ t : ℝ) : HasDerivAt (expInt μ) (Real.exp (μ * t)) t := by
  by_cases h : μ = 0
  · subst h; rw [show expInt 0 = id by ext s; simp [expInt_def], zero_mul, Real.exp_zero]
    exact hasDerivAt_id t
  · rw [show expInt μ = fun s : ℝ ↦ (Real.exp (μ * s) - 1) / μ by ext s; simp [expInt_def, h]]
    have h1 := ((hasDerivAt_id t).const_mul μ).congr_deriv (mul_one μ)
    exact (((Real.hasDerivAt_exp (μ * t)).comp t h1).sub_const 1).div_const μ
      |>.congr_deriv (by field_simp [h])

private lemma exp_neg_mul_expInt_tendsto {lam a : ℝ} (hlam : 0 < lam) (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ Real.exp (-lam * t) * expInt (lam - a) t) atTop (nhds 0) := by
  by_cases h : lam - a = 0
  · rw [show (fun t : ℝ ↦ Real.exp (-lam * t) * expInt (lam - a) t) =
        fun t : ℝ ↦ (1 / lam) * ((lam * t) ^ 1 * Real.exp (-(lam * t))) by
      ext t; simp [expInt_def, h]; field_simp [hlam.ne']]
    simpa only [Function.comp_def, id_eq, mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Tendsto.const_mul_atTop hlam tendsto_id)).const_mul (1 / lam)
  · rw [show (fun t : ℝ ↦ Real.exp (-lam * t) * expInt (lam - a) t) =
        fun t : ℝ ↦ (Real.exp (-a * t) - Real.exp (-lam * t)) / (lam - a) by
      ext t; simp only [expInt_def, h, ↓reduceIte]
      rw [mul_div_assoc', mul_sub, mul_one, ← Real.exp_add, show -lam * t + (lam - a) * t =
        -a * t by ring]]
    have h1 := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
      tendsto_id)
    have h2 := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
      tendsto_id)
    simpa only [Function.comp_def, id_eq, sub_zero, zero_div] using
      (h1.sub h2).div_const (lam - a)

private lemma secondMomentModel_hasDerivAt (xd V₀ lam r c₁ c₂ t : ℝ) :
    let F : ℝ → ℝ := fun s ↦ (V₀ - xd ^ 2) + c₁ * expInt (lam - r) s + c₂ * expInt (lam - 2 * r) s
    HasDerivAt (fun s : ℝ ↦ xd ^ 2 + Real.exp (-lam * s) * F s)
      (-lam * (Real.exp (-lam * t) * F t) + c₁ * Real.exp (-r * t) +
        c₂ * Real.exp (-r * t) ^ 2) t := by
  intro F
  have hE : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t :=
    (Real.hasDerivAt_exp (-lam * t)).comp t
      (((hasDerivAt_id t).const_mul (-lam)).congr_deriv (mul_one (-lam)))
  have hF : HasDerivAt F (c₁ * Real.exp ((lam - r) * t) + c₂ * Real.exp ((lam - 2 * r) * t)) t :=
    ((hasDerivAt_const t (V₀ - xd ^ 2)).add ((expInt_hasDerivAt (lam - r) t).const_mul c₁)).add
      ((expInt_hasDerivAt (lam - 2 * r) t).const_mul c₂) |>.congr_deriv (by ring)
  refine ((hasDerivAt_const t (xd ^ 2)).add (hE.mul hF)).congr_deriv ?_
  have hexp1 : Real.exp (-lam * t) * Real.exp ((lam - r) * t) = Real.exp (-r * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-lam * t) * Real.exp ((lam - 2 * r) * t) = Real.exp (-2 * r * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexpsq : Real.exp (-r * t) ^ 2 = Real.exp (-2 * r * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexpsq]
  linear_combination c₁ * hexp1 + c₂ * hexp2

private lemma secondMomentModel_tendsto {xd V₀ lam r c₁ c₂ : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ xd ^ 2 + Real.exp (-lam * t) *
        ((V₀ - xd ^ 2) + c₁ * expInt (lam - r) t + c₂ * expInt (lam - 2 * r) t))
      atTop (nhds (xd ^ 2)) := by
  have hexp0 := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam)
    tendsto_id)
  have ht1 : Tendsto (fun t : ℝ ↦ (V₀ - xd ^ 2) * Real.exp (-lam * t)) atTop (nhds 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using hexp0.const_mul (V₀ - xd ^ 2)
  have ht2 : Tendsto (fun t : ℝ ↦ c₁ * (Real.exp (-lam * t) * expInt (lam - r) t))
      atTop (nhds 0) := by
    simpa only [mul_zero] using (exp_neg_mul_expInt_tendsto hlam hr).const_mul c₁
  have ht3 : Tendsto (fun t : ℝ ↦ c₂ * (Real.exp (-lam * t) * expInt (lam - 2 * r) t))
      atTop (nhds 0) := by
    simpa only [mul_zero] using (exp_neg_mul_expInt_tendsto hlam (by linarith)).const_mul c₂
  rw [show (fun t : ℝ ↦ xd ^ 2 + Real.exp (-lam * t) *
        ((V₀ - xd ^ 2) + c₁ * expInt (lam - r) t + c₂ * expInt (lam - 2 * r) t)) =
      fun t : ℝ ↦ xd ^ 2 + ((V₀ - xd ^ 2) * Real.exp (-lam * t) +
        c₁ * (Real.exp (-lam * t) * expInt (lam - r) t) +
        c₂ * (Real.exp (-lam * t) * expInt (lam - 2 * r) t)) by ext t; ring]
  simpa only [add_zero] using tendsto_const_nhds.add ((ht1.add ht2).add ht3)

/-- Exact analytical solution `V_T(t)` to the diffusion-free (`σ = 0` or `D = 0`) constant-`P`
second-moment ODE (`main.tex:658–660`), handling both generic and resonant decay rates. -/
def boltzmannConstPSecondMoment (ηT ρ ηL α ν P₀ xd m₀ V₀ t : ℝ) : ℝ :=
  let γ := (ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)
  let r := boltzmannConstPMeanRate ρ ηL α ν P₀
  let lam := 2 * ηT * α * P₀ * (1 - α * P₀) + ρ * ηL * α * P₀ * γ * (2 - α * P₀ * γ)
  let c₁ := (4 * ηT * α * P₀ * (1 - α * P₀) + 2 * ρ * ηL * α * P₀ * γ * (1 - α * P₀ * γ)) *
    xd * (m₀ - xd)
  let c₂ := 2 * ηT * α * P₀ * (1 - α * P₀) * (m₀ - xd) ^ 2
  xd ^ 2 + Real.exp (-lam * t) * ((V₀ - xd ^ 2) + c₁ * expInt (lam - r) t +
    c₂ * expInt (lam - 2 * r) t)

lemma boltzmannConstPSecondMoment_def (ηT ρ ηL α ν P₀ xd m₀ V₀ t : ℝ) :
    boltzmannConstPSecondMoment ηT ρ ηL α ν P₀ xd m₀ V₀ t =
      let γ := (ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)
      let r := boltzmannConstPMeanRate ρ ηL α ν P₀
      let lam := 2 * ηT * α * P₀ * (1 - α * P₀) + ρ * ηL * α * P₀ * γ * (2 - α * P₀ * γ)
      let c₁ := (4 * ηT * α * P₀ * (1 - α * P₀) + 2 * ρ * ηL * α * P₀ * γ * (1 - α * P₀ * γ)) *
        xd * (m₀ - xd)
      let c₂ := 2 * ηT * α * P₀ * (1 - α * P₀) * (m₀ - xd) ^ 2
      xd ^ 2 + Real.exp (-lam * t) * ((V₀ - xd ^ 2) + c₁ * expInt (lam - r) t +
        c₂ * expInt (lam - 2 * r) t) := rfl

@[simp]
lemma boltzmannConstPSecondMoment_zero (ηT ρ ηL α ν P₀ xd m₀ V₀ : ℝ) :
    boltzmannConstPSecondMoment ηT ρ ηL α ν P₀ xd m₀ V₀ 0 = V₀ := by
  simp [boltzmannConstPSecondMoment_def]

private lemma boltzmannSecondMoment_ode_alg (ηT ρ ηL a γ xd d₀ E₁ F : ℝ) :
    (-(2 * ηT * a * (1 - a) + ρ * ηL * a * γ * (2 - a * γ))) * F +
        (4 * ηT * a * (1 - a) + 2 * ρ * ηL * a * γ * (1 - a * γ)) * xd * d₀ * E₁ +
        2 * ηT * a * (1 - a) * d₀ ^ 2 * E₁ ^ 2 =
      (2 * ηT * (a ^ 2 - a) + ρ * ηL * (a ^ 2 * γ ^ 2 - 2 * a * γ)) * (xd ^ 2 + F) +
        2 * ηT * (-a ^ 2 + a) * (d₀ * E₁ + xd) ^ 2 + ρ * ηL * a ^ 2 * γ ^ 2 * xd ^ 2 +
        2 * ρ * ηL * (-a ^ 2 * γ ^ 2 + a * γ) * xd * (d₀ * E₁ + xd) := by ring

/-- `boltzmannConstPSecondMoment` solves the diffusion-free constant-`P` second-moment ODE
(`main.tex:658–660`) at every `t : ℝ`. -/
theorem boltzmannConstPSecondMoment_hasDerivAt (ηT ρ ηL α ν P₀ xd m₀ V₀ t : ℝ) :
    let γ := (ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)
    let mT := boltzmannConstPMean ρ ηL α ν P₀ xd m₀
    HasDerivAt (boltzmannConstPSecondMoment ηT ρ ηL α ν P₀ xd m₀ V₀)
      ((2 * ηT * (α ^ 2 * P₀ ^ 2 - α * P₀) +
          ρ * ηL * (α ^ 2 * P₀ ^ 2 * γ ^ 2 - 2 * α * P₀ * γ)) *
          boltzmannConstPSecondMoment ηT ρ ηL α ν P₀ xd m₀ V₀ t +
        2 * ηT * (-α ^ 2 * P₀ ^ 2 + α * P₀) * mT t ^ 2 +
        ρ * ηL * α ^ 2 * P₀ ^ 2 * γ ^ 2 * xd ^ 2 +
        2 * ρ * ηL * (-α ^ 2 * P₀ ^ 2 * γ ^ 2 + α * P₀ * γ) * xd * mT t) t := by
  intro γ mT
  let r := boltzmannConstPMeanRate ρ ηL α ν P₀
  let lam := 2 * ηT * α * P₀ * (1 - α * P₀) + ρ * ηL * α * P₀ * γ * (2 - α * P₀ * γ)
  let c₁ := (4 * ηT * α * P₀ * (1 - α * P₀) + 2 * ρ * ηL * α * P₀ * γ * (1 - α * P₀ * γ)) *
    xd * (m₀ - xd)
  let c₂ := 2 * ηT * α * P₀ * (1 - α * P₀) * (m₀ - xd) ^ 2
  rw [show boltzmannConstPSecondMoment ηT ρ ηL α ν P₀ xd m₀ V₀ = fun s : ℝ ↦
      xd ^ 2 + Real.exp (-lam * s) * ((V₀ - xd ^ 2) + c₁ * expInt (lam - r) s +
        c₂ * expInt (lam - 2 * r) s) from rfl]
  refine (secondMomentModel_hasDerivAt xd V₀ lam r c₁ c₂ t).congr_deriv ?_
  have hmval : mT t = (m₀ - xd) * Real.exp (-r * t) + xd := rfl
  rw [hmval]
  set Fval := Real.exp (-lam * t) *
    ((V₀ - xd ^ 2) + c₁ * expInt (lam - r) t + c₂ * expInt (lam - 2 * r) t)
  have halg := boltzmannSecondMoment_ode_alg ηT ρ ηL (α * P₀) γ xd (m₀ - xd)
    (Real.exp (-r * t)) Fval
  calc -lam * Fval + c₁ * Real.exp (-r * t) + c₂ * Real.exp (-r * t) ^ 2
      = -(2 * ηT * (α * P₀) * (1 - α * P₀) + ρ * ηL * (α * P₀) * γ * (2 - α * P₀ * γ)) * Fval +
          (4 * ηT * (α * P₀) * (1 - α * P₀) + 2 * ρ * ηL * (α * P₀) * γ * (1 - α * P₀ * γ)) *
            xd * (m₀ - xd) * Real.exp (-r * t) +
          2 * ηT * (α * P₀) * (1 - α * P₀) * (m₀ - xd) ^ 2 * Real.exp (-r * t) ^ 2 := by
        dsimp only [lam, c₁, c₂]; ring
    _ = (2 * ηT * ((α * P₀) ^ 2 - α * P₀) +
          ρ * ηL * ((α * P₀) ^ 2 * γ ^ 2 - 2 * (α * P₀) * γ)) * (xd ^ 2 + Fval) +
        2 * ηT * (-(α * P₀) ^ 2 + α * P₀) * ((m₀ - xd) * Real.exp (-r * t) + xd) ^ 2 +
        ρ * ηL * (α * P₀) ^ 2 * γ ^ 2 * xd ^ 2 +
        2 * ρ * ηL * (-(α * P₀) ^ 2 * γ ^ 2 + α * P₀ * γ) * xd *
          ((m₀ - xd) * Real.exp (-r * t) + xd) := halg
    _ = _ := by dsimp only [Fval]; ring

/-- Under the standing kinetic hypotheses (`0 ≤ η_T`, `0 < ρ, η_L, P₀, ν, α`, and `α P₀ ≤ 1`),
`α P₀ γ ≤ 1 < 2` holds automatically and the second-moment decay rate `λ` is strictly positive
(`main.tex:663–665`). -/
theorem boltzmannSecondMoment_decay_rate_pos {ηT ρ ηL α ν P₀ : ℝ}
    (hηT : 0 ≤ ηT) (hρ : 0 < ρ) (hηL : 0 < ηL) (hP₀ : 0 < P₀) (hν : 0 < ν) (hα : 0 < α)
    (hαP : α * P₀ ≤ 1) :
    let γ := (ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)
    α * P₀ * γ ≤ 1 ∧
      0 < 2 * ηT * α * P₀ * (1 - α * P₀) + ρ * ηL * α * P₀ * γ * (2 - α * P₀ * γ) := by
  intro γ
  have hd : 0 < ν + α ^ 2 * P₀ ^ 2 := by positivity
  have hαPγ_pos : 0 < α * P₀ * γ := mul_pos (mul_pos hα hP₀) (div_pos (by positivity) hd)
  have hαPγ_le : α * P₀ * γ ≤ 1 := by
    rw [show α * P₀ * γ = (ν * (α * P₀) + α ^ 2 * P₀ ^ 2) / (ν + α ^ 2 * P₀ ^ 2) by
      dsimp only [γ]; ring, div_le_one hd]; nlinarith
  have ht1 : 0 ≤ 2 * ηT * (α * P₀) * (1 - α * P₀) := mul_nonneg (by positivity) (by linarith)
  have ht2 : 0 < ρ * ηL * (α * P₀ * γ) * (2 - α * P₀ * γ) :=
    mul_pos (mul_pos (mul_pos hρ hηL) hαPγ_pos) (by linarith)
  exact ⟨hαPγ_le, by linarith⟩

/-- Sharp strict-negativity criterion for the general second-moment prefactor
`-2 η_T α P₀ (1 - α P₀) - ρ η_L α P₀ γ (2 - α P₀ γ)` (`main.tex:663–665`). -/
theorem boltzmannSecondMoment_decay_rate_neg_of_strict {ηT ηL ρ α P₀ γ : ℝ}
    (hηT : 0 ≤ ηT) (hηL : 0 ≤ ηL) (hρ : 0 ≤ ρ) (h1_lo : 0 ≤ α * P₀) (h1_hi : α * P₀ ≤ 1)
    (h2_lo : 0 ≤ α * P₀ * γ) (h2_hi : α * P₀ * γ ≤ 2)
    (hstrict : (0 < ηT ∧ 0 < α * P₀ ∧ α * P₀ < 1) ∨
      (0 < ρ * ηL ∧ 0 < α * P₀ * γ ∧ α * P₀ * γ < 2)) :
    -2 * ηT * α * P₀ * (1 - α * P₀) - ρ * ηL * α * P₀ * γ * (2 - α * P₀ * γ) < 0 := by
  have ht1 : 0 ≤ 2 * ηT * (α * P₀) * (1 - α * P₀) := mul_nonneg (by positivity) (by linarith)
  have ht2 : 0 ≤ ρ * ηL * (α * P₀ * γ) * (2 - α * P₀ * γ) :=
    mul_nonneg (by positivity) (by linarith)
  rcases hstrict with ⟨hηT', h1a, h1b⟩ | ⟨hρηL, h2a, h2b⟩
  · have := mul_pos (mul_pos (by positivity : 0 < 2 * ηT) h1a) (by linarith : 0 < 1 - α * P₀)
    linarith
  · have := mul_pos (mul_pos hρηL h2a) (by linarith : 0 < 2 - α * P₀ * γ); linarith

/-- Exponential convergence `V_T(t) → x_d^2` as `t → +∞` (`main.tex:667`). -/
theorem boltzmannConstPSecondMoment_tendsto {ηT ρ ηL α ν P₀ xd m₀ V₀ : ℝ}
    (hηT : 0 ≤ ηT) (hρ : 0 < ρ) (hηL : 0 < ηL) (hP₀ : 0 < P₀) (hν : 0 < ν) (hα : 0 < α)
    (hαP : α * P₀ ≤ 1) :
    Tendsto (boltzmannConstPSecondMoment ηT ρ ηL α ν P₀ xd m₀ V₀) atTop (nhds (xd ^ 2)) := by
  have hr : 0 < boltzmannConstPMeanRate ρ ηL α ν P₀ := by
    rw [boltzmannConstPMeanRate_def]; positivity
  exact secondMomentModel_tendsto
    (boltzmannSecondMoment_decay_rate_pos hηT hρ hηL hP₀ hν hα hαP).2 hr

/-- Convergence of the mean-square distance `V_T(t) - 2 x_d m_T(t) + x_d^2 → 0` as `t → +∞`
(`main.tex:667–670`). -/
theorem boltzmannConstPSecondMoment_centered_tendsto {ηT ρ ηL α ν P₀ xd m₀ V₀ : ℝ}
    (hηT : 0 ≤ ηT) (hρ : 0 < ρ) (hηL : 0 < ηL) (hP₀ : 0 < P₀) (hν : 0 < ν) (hα : 0 < α)
    (hαP : α * P₀ ≤ 1) :
    Tendsto (fun t : ℝ ↦
        boltzmannConstPSecondMoment ηT ρ ηL α ν P₀ xd m₀ V₀ t -
          2 * xd * boltzmannConstPMean ρ ηL α ν P₀ xd m₀ t + xd ^ 2) atTop (nhds 0) := by
  have hV := boltzmannConstPSecondMoment_tendsto (m₀ := m₀) (V₀ := V₀) (xd := xd)
    hηT hρ hηL hP₀ hν hα hαP
  have hm := boltzmannConstPMean_tendsto (xd := xd) (m₀ := m₀) hρ hηL hP₀ hν hα
  have hlim := ((hV.sub (hm.const_mul (2 * xd))).add_const (xd ^ 2))
  rw [show xd ^ 2 - 2 * xd * xd + xd ^ 2 = 0 by ring] at hlim; exact hlim

/-- Uniqueness for the diffusion-free constant-`P` second-moment ODE: any differentiable `V`
satisfying `main.tex:658–660` with `m_T(t) = boltzmannConstPMean ... t` agrees everywhere with
`boltzmannConstPSecondMoment ... (V 0)`. -/
theorem boltzmannSecondMoment_ode_eq {ηT ρ ηL α ν P₀ xd m₀ : ℝ} {V : ℝ → ℝ}
    (hode : ∀ t : ℝ, HasDerivAt V
      ((2 * ηT * (α ^ 2 * P₀ ^ 2 - α * P₀) +
          ρ * ηL * (α ^ 2 * P₀ ^ 2 * ((ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)) ^ 2 -
            2 * α * P₀ * ((ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)))) * V t +
        2 * ηT * (-α ^ 2 * P₀ ^ 2 + α * P₀) * boltzmannConstPMean ρ ηL α ν P₀ xd m₀ t ^ 2 +
        ρ * ηL * α ^ 2 * P₀ ^ 2 * ((ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)) ^ 2 * xd ^ 2 +
        2 * ρ * ηL * (-α ^ 2 * P₀ ^ 2 * ((ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)) ^ 2 +
          α * P₀ * ((ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2))) * xd *
          boltzmannConstPMean ρ ηL α ν P₀ xd m₀ t) t) :
    ∀ t : ℝ, V t = boltzmannConstPSecondMoment ηT ρ ηL α ν P₀ xd m₀ (V 0) t := by
  let γ := (ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)
  let lam := 2 * ηT * α * P₀ * (1 - α * P₀) + ρ * ηL * α * P₀ * γ * (2 - α * P₀ * γ)
  let Vex : ℝ → ℝ := boltzmannConstPSecondMoment ηT ρ ηL α ν P₀ xd m₀ (V 0)
  let W : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * (V t - Vex t)
  have hW_deriv : ∀ t : ℝ, HasDerivAt W 0 t := by
    intro t
    have hE : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t :=
      (Real.hasDerivAt_exp (lam * t)).comp t
        (((hasDerivAt_id t).const_mul lam).congr_deriv (mul_one lam))
    have hdiff : HasDerivAt (fun s : ℝ ↦ V s - Vex s) (-lam * (V t - Vex t)) t := by
      refine ((hode t).sub (boltzmannConstPSecondMoment_hasDerivAt
        ηT ρ ηL α ν P₀ xd m₀ (V 0) t)).congr_deriv ?_
      dsimp only [Vex, lam, γ]; ring
    exact (hE.mul hdiff).congr_deriv (by ring)
  intro t
  have hWt : W t = W 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hW_deriv s).differentiableAt) (fun s ↦ (hW_deriv s).deriv) t 0
  rw [show W 0 = 0 by simp [W, Vex]] at hWt
  rcases mul_eq_zero.mp hWt with h0 | hsub
  · exact absurd h0 (Real.exp_ne_zero _)
  · exact sub_eq_zero.mp hsub

/-- Convergence of any differentiable solution `V` to the diffusion-free second-moment ODE
(`main.tex:658–670`): `V(t) → x_d^2` and `V(t) - 2 x_d m_T(t) + x_d^2 → 0` as `t → +∞`. -/
theorem boltzmannSecondMoment_ode_tendsto {ηT ρ ηL α ν P₀ xd m₀ : ℝ}
    (hηT : 0 ≤ ηT) (hρ : 0 < ρ) (hηL : 0 < ηL) (hP₀ : 0 < P₀) (hν : 0 < ν) (hα : 0 < α)
    (hαP : α * P₀ ≤ 1) {V : ℝ → ℝ}
    (hode : ∀ t : ℝ, HasDerivAt V
      ((2 * ηT * (α ^ 2 * P₀ ^ 2 - α * P₀) +
          ρ * ηL * (α ^ 2 * P₀ ^ 2 * ((ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)) ^ 2 -
            2 * α * P₀ * ((ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)))) * V t +
        2 * ηT * (-α ^ 2 * P₀ ^ 2 + α * P₀) * boltzmannConstPMean ρ ηL α ν P₀ xd m₀ t ^ 2 +
        ρ * ηL * α ^ 2 * P₀ ^ 2 * ((ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)) ^ 2 * xd ^ 2 +
        2 * ρ * ηL * (-α ^ 2 * P₀ ^ 2 * ((ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2)) ^ 2 +
          α * P₀ * ((ν + α * P₀) / (ν + α ^ 2 * P₀ ^ 2))) * xd *
          boltzmannConstPMean ρ ηL α ν P₀ xd m₀ t) t) :
    Tendsto V atTop (nhds (xd ^ 2)) ∧
      Tendsto (fun t : ℝ ↦ V t - 2 * xd * boltzmannConstPMean ρ ηL α ν P₀ xd m₀ t + xd ^ 2)
        atTop (nhds 0) := by
  rw [show V = boltzmannConstPSecondMoment ηT ρ ηL α ν P₀ xd m₀ (V 0) from
    funext (boltzmannSecondMoment_ode_eq hode)]
  exact ⟨boltzmannConstPSecondMoment_tendsto hηT hρ hηL hP₀ hν hα hαP,
    boltzmannConstPSecondMoment_centered_tendsto hηT hρ hηL hP₀ hν hα hαP⟩

/-! ### 2. Quasi-Invariant Rescaling Limits (`sec:quasi-invariant-limit`) -/

private lemma quasiInvariant_gamma_eq {κ P₀ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) :
    (ε * κ + ε * P₀) / (ε * κ + ε ^ 2 * P₀ ^ 2) = (κ + P₀) / (κ + ε * P₀ ^ 2) := by
  have hd : ε * κ + ε ^ 2 * P₀ ^ 2 ≠ 0 := by
    have : 0 < ε * (κ + ε * P₀ ^ 2) := by positivity
    linarith [show ε * (κ + ε * P₀ ^ 2) = ε * κ + ε ^ 2 * P₀ ^ 2 by ring]
  have hd' : κ + ε * P₀ ^ 2 ≠ 0 := by positivity
  field_simp [hε.ne', hd, hd']

private lemma quasiInvariant_gamma_congr {κ P₀ : ℝ} (hκ : 0 < κ) :
    (fun ε : ℝ ↦ (ε * κ + ε * P₀) / (ε * κ + ε ^ 2 * P₀ ^ 2)) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)] (fun ε : ℝ ↦ (κ + P₀) / (κ + ε * P₀ ^ 2)) := by
  filter_upwards [self_mem_nhdsWithin] with ε hε; exact quasiInvariant_gamma_eq hκ hε

/-- Exact pre-limit rescaled mean drift rate under `α = ε`, `η_L = 1 / (c_L ε)`, `ν = ε κ`,
showing the denominator `κ + ε P₀^2` (`sec:quasi-invariant-limit`, line 682). -/
theorem quasiInvariant_meanRate_eq {ρ cL κ P₀ ε : ℝ} (hcL : cL ≠ 0) (hκ : 0 < κ) (hε : 0 < ε) :
    boltzmannConstPMeanRate ρ (1 / (cL * ε)) ε (ε * κ) P₀ =
      (ρ / cL) * ((κ * P₀ + P₀ ^ 2) / (κ + ε * P₀ ^ 2)) := by
  rw [boltzmannConstPMeanRate_def]
  calc ρ * (1 / (cL * ε)) * ((ε * κ * ε * P₀ + ε ^ 2 * P₀ ^ 2) / (ε * κ + ε ^ 2 * P₀ ^ 2))
      = (ρ / cL) * P₀ * ((ε * κ + ε * P₀) / (ε * κ + ε ^ 2 * P₀ ^ 2)) := by
          field_simp [hcL, hε.ne']
    _ = (ρ / cL) * P₀ * ((κ + P₀) / (κ + ε * P₀ ^ 2)) := by
        rw [quasiInvariant_gamma_eq (P₀ := P₀) hκ hε]
    _ = (ρ / cL) * ((κ * P₀ + P₀ ^ 2) / (κ + ε * P₀ ^ 2)) := by ring

/-- Counterexample showing that the printed pre-limit mean drift denominator `κ + ε P₀` in
line 682 of `sec:quasi-invariant-limit` differs from the exact coefficient `κ + ε P₀^2` at
`ρ = 1`, `c_L = 1`, `κ = 1`, `ε = 1`, `P₀ = 1/2`. -/
theorem quasiInvariant_meanRate_line682_counterexample :
    let ρ : ℝ := 1; let cL : ℝ := 1; let κ : ℝ := 1; let ε : ℝ := 1; let P₀ : ℝ := 1 / 2
    0 < ρ ∧ 0 < cL ∧ 0 < κ ∧ 0 < ε ∧ 0 < P₀ ∧ P₀ < 1 ∧
      boltzmannConstPMeanRate ρ (1 / (cL * ε)) ε (ε * κ) P₀ ≠
        (ρ / cL) * ((κ * P₀ + P₀ ^ 2) / (κ + ε * P₀)) := by
  dsimp only; rw [boltzmannConstPMeanRate_def]; norm_num

/-- Quasi-invariant limit (`ε → 0⁺`) of the rescaled constant-`P` mean drift rate under
`α = ε`, `η_L = 1 / (c_L ε)`, `ν = ε κ` (`eq:boltzmann-mean-quasi-invariant`, line 689). -/
theorem quasiInvariant_meanRate_tendsto {ρ cL κ P₀ : ℝ} (hcL : cL ≠ 0) (hκ : 0 < κ) :
    Tendsto (fun ε : ℝ ↦ boltzmannConstPMeanRate ρ (1 / (cL * ε)) ε (ε * κ) P₀)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((ρ / cL) * ((κ * P₀ + P₀ ^ 2) / κ))) := by
  refine Tendsto.congr' (f₁ := fun ε ↦ (ρ / cL) * ((κ * P₀ + P₀ ^ 2) / (κ + ε * P₀ ^ 2))) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (quasiInvariant_meanRate_eq hcL hκ hε).symm
  · have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      continuous_id.continuousWithinAt
    have hden : Tendsto (fun ε : ℝ ↦ κ + ε * P₀ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds κ) := by
      simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hid.mul_const (P₀ ^ 2))
    exact (tendsto_const_nhds.div hden hκ.ne').const_mul (ρ / cL)

/-- Quasi-invariant limits (`ε → 0⁺`) of the five rescaled second-moment coefficients under
`α = ε`, `η_T = 1/(c_T ε)`, `η_L = 1/(c_L ε)`, `σ^2 = ε ζ`, `ν = ε κ` (line 693). -/
theorem quasiInvariant_secondMoment_tendsto {ρ cT cL κ ζ P₀ : ℝ}
    (hcT : cT ≠ 0) (hcL : cL ≠ 0) (hκ : 0 < κ) :
    let γ : ℝ → ℝ := fun ε ↦ (ε * κ + ε * P₀) / (ε * κ + ε ^ 2 * P₀ ^ 2)
    Tendsto (fun ε : ℝ ↦ 2 * (1 / (cT * ε)) * (ε ^ 2 * P₀ ^ 2 - ε * P₀) +
          ρ * (1 / (cL * ε)) * (ε ^ 2 * P₀ ^ 2 * γ ε ^ 2 - 2 * ε * P₀ * γ ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(2 / cT) * P₀ - (ρ / cL) * (2 * P₀ * (κ + P₀) / κ))) ∧
    Tendsto (fun ε : ℝ ↦ 2 * (1 / (cT * ε)) * (-ε ^ 2 * P₀ ^ 2 + ε * P₀))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 / cT) * P₀)) ∧
    Tendsto (fun ε : ℝ ↦ ρ * (1 / (cL * ε)) * ε ^ 2 * P₀ ^ 2 * γ ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun ε : ℝ ↦ 2 * ρ * (1 / (cL * ε)) * (-ε ^ 2 * P₀ ^ 2 * γ ε ^ 2 + ε * P₀ * γ ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((ρ / cL) * (2 * P₀ * (κ + P₀) / κ))) ∧
    Tendsto (fun ε : ℝ ↦ (1 / (cT * ε) + ρ / (cL * ε)) * (ε * ζ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ζ * (1 / cT + ρ / cL))) := by
  intro γ
  have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuous_id.continuousWithinAt
  have hden : Tendsto (fun ε : ℝ ↦ κ + ε * P₀ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds κ) := by
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hid.mul_const (P₀ ^ 2))
  have hγ : Tendsto γ (nhdsWithin 0 (Set.Ioi 0)) (nhds ((κ + P₀) / κ)) :=
    (tendsto_const_nhds.div hden hκ.ne').congr' (quasiInvariant_gamma_congr hκ).symm
  have hcongr_pos : ∀ {f g : ℝ → ℝ}, (∀ ε : ℝ, ε ≠ 0 → f ε = g ε) →
      f =ᶠ[nhdsWithin 0 (Set.Ioi 0)] g := fun h ↦ by
    filter_upwards [self_mem_nhdsWithin] with ε hε; exact h ε (ne_of_gt hε)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Tendsto.congr' (f₁ := fun ε ↦ (2 / cT) * (ε * P₀ ^ 2 - P₀) +
        (ρ / cL) * (ε * P₀ ^ 2 * γ ε ^ 2 - 2 * P₀ * γ ε))
      (hcongr_pos fun ε hε0 ↦ by field_simp [hcT, hcL, hε0]) ?_
    convert (((hid.mul tendsto_const_nhds).sub tendsto_const_nhds).const_mul (2 / cT)).add
      ((((hid.mul tendsto_const_nhds).mul (hγ.pow 2)).sub (hγ.const_mul (2 * P₀))).const_mul
        (ρ / cL)) using 1; congr 1; ring
  · refine Tendsto.congr' (f₁ := fun ε ↦ (2 / cT) * (-ε * P₀ ^ 2 + P₀))
      (hcongr_pos fun ε hε0 ↦ by field_simp [hcT, hε0]) ?_
    convert ((hid.neg.mul tendsto_const_nhds).add tendsto_const_nhds).const_mul (2 / cT) using 1
    congr 1; ring
  · refine Tendsto.congr' (f₁ := fun ε ↦ (ρ / cL) * ε * P₀ ^ 2 * γ ε ^ 2)
      (hcongr_pos fun ε hε0 ↦ by field_simp [hcL, hε0]) ?_
    convert ((hid.const_mul (ρ / cL)).mul tendsto_const_nhds).mul (hγ.pow 2) using 1; congr 1; ring
  · refine Tendsto.congr' (f₁ := fun ε ↦ (2 * ρ / cL) * (-ε * P₀ ^ 2 * γ ε ^ 2 + P₀ * γ ε))
      (hcongr_pos fun ε hε0 ↦ by field_simp [hcL, hε0]) ?_
    convert (((hid.neg.mul tendsto_const_nhds).mul (hγ.pow 2)).add
      (hγ.const_mul P₀)).const_mul (2 * ρ / cL) using 1; congr 1; ring
  · exact tendsto_const_nhds.congr' (hcongr_pos fun ε hε0 ↦ by field_simp [hcT, hcL, hε0])

/-- Exact pre-limit `x_d^2` coefficient in the rescaled second-moment ODE (line 685), showing
the denominator `(κ + ε P₀^2)^2`. -/
theorem quasiInvariant_secondMoment_xd_coeff_eq {ρ cL κ P₀ ε : ℝ}
    (hcL : cL ≠ 0) (hκ : 0 < κ) (hε : 0 < ε) :
    let γ : ℝ := (ε * κ + ε * P₀) / (ε * κ + ε ^ 2 * P₀ ^ 2)
    ρ * (1 / (cL * ε)) * ε ^ 2 * P₀ ^ 2 * γ ^ 2 =
      (ρ / cL) * ε * P₀ ^ 2 * ((κ + P₀) ^ 2 / (κ + ε * P₀ ^ 2) ^ 2) := by
  intro γ; rw [show γ = (κ + P₀) / (κ + ε * P₀ ^ 2) from quasiInvariant_gamma_eq hκ hε]
  field_simp [hcL, hε.ne']

/-- Counterexample showing that the printed `x_d^2` denominator `(κ + ε P₀)^2` in line 685 of
`sec:quasi-invariant-limit` differs from the exact coefficient `(κ + ε P₀^2)^2` at
`ρ = 1`, `c_L = 1`, `P₀ = 1/2`, `κ = 1`, `ε = 1`. -/
theorem quasiInvariant_secondMoment_line685_counterexample :
    let ρ : ℝ := 1; let cL : ℝ := 1; let P₀ : ℝ := 1 / 2; let κ : ℝ := 1; let ε : ℝ := 1
    (ρ / cL) * ε * P₀ ^ 2 * ((κ + P₀) ^ 2 / (κ + ε * P₀ ^ 2) ^ 2) ≠
      (ρ / cL) * ε * P₀ ^ 2 * ((κ + P₀) ^ 2 / (κ + ε * P₀) ^ 2) := by norm_num

/-- Unconditional non-vacuity witness instantiating the first- and second-moment collision operator
evaluations (with `D(x) = 1 - x^2` and symmetric non-zero Rademacher noise `Θ = ±1/8` on `Bool`)
as well as the `t → +∞` convergence of `m_T(t)`, `V_T(t)`, and `V_T(t) - 2 x_d m_T(t) + x_d^2`. -/
theorem boltzmannMoments_witness :
    let μ : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
    let D : ℝ → ℝ := fun x ↦ 1 - x ^ 2
    let fT : ℝ → ℝ := fun _ ↦ 1 / 2
    let Θ : Bool → ℝ := fun b ↦ if b then 1 / 8 else -(1 / 8)
    let γ : ℝ := (1 + (1 / 2 : ℝ) * (1 / 2)) / (1 + (1 / 2) ^ 2 * (1 / 2) ^ 2)
    boltzmannTruthCollision μ (fun _ ↦ (1 / 2 : ℝ)) D id fT Θ 1 (1 / 2) = 0 ∧
      boltzmannLiarCollision μ (fun _ ↦ (1 / 2 : ℝ)) D id fT Θ 1 (1 / 2) 1 (1 / 4) (1 / 2) =
        boltzmannConstPMeanRate (1 / 2) 1 (1 / 2) 1 (1 / 2) * (1 / 4) ∧
      boltzmannTruthCollision μ (fun _ ↦ (1 / 2 : ℝ)) D (fun x ↦ x ^ 2) fT Θ 1 (1 / 2) +
          boltzmannLiarCollision μ (fun _ ↦ (1 / 2 : ℝ)) D (fun x ↦ x ^ 2) fT Θ
            1 (1 / 2) 1 (1 / 4) (1 / 2) =
        1 * (∫ x in opinionInterval, ∫ x' in opinionInterval,
            ((1 / 2 : ℝ) ^ 2 * (1 / 2) ^ 2 * (x' - x) ^ 2 +
              2 * (1 / 2) * (1 / 2) * x * (x' - x)) * fT x * fT x') +
          (1 / 2) * 1 * (∫ x in opinionInterval,
            ((1 / 2 : ℝ) ^ 2 * (1 / 2) ^ 2 * γ ^ 2 * (1 / 4 - x) ^ 2 +
              2 * (1 / 2) * (1 / 2) * γ * x * (1 / 4 - x)) * fT x) +
          (1 + (1 / 2 : ℝ) * 1) * (1 / 8) ^ 2 * ∫ x in opinionInterval, D x ^ 2 * fT x ∧
      Tendsto (boltzmannConstPMean (1 / 2) 1 (1 / 2) 1 (1 / 2) (1 / 4) 0) atTop (nhds (1 / 4)) ∧
      Tendsto (boltzmannConstPSecondMoment 1 (1 / 2) 1 (1 / 2) 1 (1 / 2) (1 / 4) 0 (1 / 3))
        atTop (nhds ((1 / 4) ^ 2)) ∧
      Tendsto (fun t : ℝ ↦
          boltzmannConstPSecondMoment 1 (1 / 2) 1 (1 / 2) 1 (1 / 2) (1 / 4) 0 (1 / 3) t -
            2 * (1 / 4) * boltzmannConstPMean (1 / 2) 1 (1 / 2) 1 (1 / 2) (1 / 4) 0 t +
            (1 / 4) ^ 2) atTop (nhds 0) := by
  let μ : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
  let D : ℝ → ℝ := fun x ↦ 1 - x ^ 2
  let fT : ℝ → ℝ := fun _ ↦ 1 / 2
  let Θ : Bool → ℝ := fun b ↦ if b then 1 / 8 else -(1 / 8)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    change (1 / 2 : ENNReal) * (Measure.dirac true Set.univ + Measure.dirac false Set.univ) = 1
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _)]
    rw [show (1 : ENNReal) + 1 = 2 from by norm_num, one_div, ENNReal.inv_mul_cancel] <;> simp⟩
  have hint_bool : ∀ g : Bool → ℝ, Integrable g μ ∧ ∫ ω, g ω ∂μ = (g true + g false) / 2 := by
    intro g
    have h1 : Integrable g (Measure.dirac true) := integrable_dirac eNorm_lt_top
    have h2 : Integrable g (Measure.dirac false) := integrable_dirac eNorm_lt_top
    refine ⟨(h1.add_measure h2).smul_measure (by simp : (1 / 2 : ENNReal) ≠ ⊤), ?_⟩
    rw [show μ = (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false) from rfl,
      integral_smul_measure, integral_add_measure h1 h2, integral_dirac, integral_dirac,
      smul_eq_mul]
    norm_num [ENNReal.toReal_div]; ring
  have hΘ_int := (hint_bool Θ).1
  have hΘ_zero : ∫ ω, Θ ω ∂μ = 0 := by rw [(hint_bool Θ).2]; simp [Θ]
  have hΘ_sq_int := (hint_bool (fun ω ↦ Θ ω ^ 2)).1
  have hΘ_sq : ∫ ω, Θ ω ^ 2 ∂μ = (1 / 8 : ℝ) ^ 2 := by
    rw [(hint_bool (fun ω ↦ Θ ω ^ 2)).2]; norm_num [Θ]
  have hIcc : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn g opinionInterval volume :=
    fun g hg ↦ hg.continuousOn.integrableOn_compact isCompact_Icc
  have hf_int := hIcc fT continuous_const
  have hxf_int := hIcc (fun x ↦ x * fT x) (continuous_id.mul continuous_const)
  have hx2f_int := hIcc (fun x ↦ x ^ 2 * fT x) ((continuous_pow 2).mul continuous_const)
  have hDf_int := hIcc (fun x ↦ D x * fT x)
    ((continuous_const.sub (continuous_pow 2)).mul continuous_const)
  have hxDf_int := hIcc (fun x ↦ x * D x * fT x)
    ((continuous_id.mul (continuous_const.sub (continuous_pow 2))).mul continuous_const)
  have hD2f_int := hIcc (fun x ↦ D x ^ 2 * fT x)
    (((continuous_const.sub (continuous_pow 2)).pow 2).mul continuous_const)
  have hmass : ∫ x in opinionInterval, fT x = 1 := by
    simp [fT, opinionInterval_def, Measure.real, Real.volume_Icc]; norm_num
  have hmean : ∫ x in opinionInterval, x * fT x = 0 := by
    simp only [fT, integral_mul_const]
    have h0 : ∫ x in opinionInterval, x = 0 := by
      rw [opinionInterval_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) (f := id)
      simp only [id_eq, neg_neg] at hneg
      rw [intervalIntegral.integral_neg] at hneg; linarith
    rw [h0, zero_mul]
  have hsec : ∫ x in opinionInterval, x ^ 2 * fT x = 1 / 3 := by
    simp only [fT, integral_mul_const]
    rw [show ∫ x in opinionInterval, x ^ 2 = 2 / 3 by
      rw [opinionInterval_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]; norm_num]
    norm_num
  refine ⟨boltzmannTruthCollision_id_constP μ hΘ_zero hf_int hxf_int hDf_int, ?_, ?_,
    boltzmannConstPMean_tendsto (by norm_num) one_pos (by norm_num) one_pos (by norm_num),
    boltzmannConstPSecondMoment_tendsto zero_le_one (by norm_num) one_pos (by norm_num)
      one_pos (by norm_num) (by norm_num),
    boltzmannConstPSecondMoment_centered_tendsto zero_le_one (by norm_num) one_pos (by norm_num)
      one_pos (by norm_num) (by norm_num)⟩
  · have hL := boltzmannLiarCollision_id_constP (fT := fT) (ηL := 1) (α := 1 / 2) (ν := 1)
      (xd := 1 / 4) (ρ := 1 / 2) (P₀ := 1 / 2) (mT := 0) μ hΘ_int hΘ_zero
      hf_int hxf_int hDf_int hmass hmean
    rw [neg_zero, zero_add] at hL; exact hL
  · simpa only [μ, D, fT, Θ] using boltzmannSecondMoment_collision_sum (D := D) (fT := fT)
      (Θ := Θ) (ηT := 1) (ηL := 1) (α := 1 / 2) (ν := 1) (xd := 1 / 4) (ρ := 1 / 2)
      (P₀ := 1 / 2) (σ := 1 / 8) (mT := 0) (VT := 1 / 3) μ hΘ_int hΘ_zero hΘ_sq_int hΘ_sq
      hf_int hxf_int hx2f_int hDf_int hxDf_int hD2f_int hmass hmean hsec

end Papers.arxiv_2512_11617
