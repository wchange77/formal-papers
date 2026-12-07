module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athena Helena Xiourouppa, Dmitry Mikhin,
   Melissa Humphries, John Maclean, "An insightful approach to bearings-only tracking in
   log-polar coordinates", arXiv:2406.19599 (v1), https://arxiv.org/abs/2406.19599v1, DOI:
   https://doi.org/10.1109/TAES.2025.3547317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2406_19599.HigherMoments

/-!
# Exact Third Raw Moment of Post-Manoeuvre Bearing Rate (Appendix B)

This module formalizes Appendix B (`\label{app:ExampleMoment}`,
Eq. `\label{eq:ThirdRawBearingRate}`) of Xiourouppa, Mikhin, Humphries, and Maclean
(`arXiv:2406.19599v1`), proving the exact closed-form
third raw moment `𝔼[(x₁⁺)³]` of the post-manoeuvre bearing rate in Log-Polar Coordinates (LPC) and
exhibiting an explicit positive-definite covariance counterexample to the printed linear-in-`Δv`
terms and left-hand-side label in Eq. `eq:ThirdRawBearingRate`, all under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2406_19599.lpcBaseCos` and `Papers.arxiv_2406_19599.lpcBaseSin`:
  unweighted trigonometric-exponential Gaussian factors `C_{m,n}` and `S_{m,n}`.
* `Papers.arxiv_2406_19599.thirdRawBearingRateExact`: exact closed-form formula for the third
  raw moment `𝔼[(x₁⁺)³]` of the post-manoeuvre bearing rate.
* `Papers.arxiv_2406_19599.thirdRawBearingRatePrinted`: candidate printed formula from
  Eq. `eq:ThirdRawBearingRate` with cross-covariance linear terms `(μ₁ + σ₁₀ + σ₃₁)` and
  `(μ₁ - σ₁₀ + σ₃₁)`.
* `Papers.arxiv_2406_19599.integral_lpcTurnMap_one_pow_three`: proof that
  `𝔼[(x₁⁺)³] = thirdRawBearingRateExact Δvx Δvy μ S` for every positive-semidefinite prior.
* `Papers.arxiv_2406_19599.thirdRawBearingRate_printed_ne`: positive-definite counterexample
  refuting both the printed RHS linear-in-`Δv` terms and the printed LHS `𝔼[x₁³]`.
* `Papers.arxiv_2406_19599.thirdRawBearingRatePrinted_eq_exact_of_uncorrelated`: coincidence of
  the printed and exact formulas when `S 1 0 = 0` and `S 3 1 = 0`.

## Source correspondence

Formalizes Appendix B (`app:ExampleMoment`, Eq. `eq:ThirdRawBearingRate`) of Xiourouppa, Mikhin,
Humphries, and Maclean (`arXiv:2406.19599v1`).

## Formalization Notes

* In Appendix B, Eq. `eq:ThirdRawBearingRate` (`arXiv:2406.19599v1`):
  1. The left-hand side prints `𝔼[x₁³]` instead of the post-manoeuvre moment `𝔼[(x₁⁺)³]`.
  2. The linear-in-`Δv₀` and linear-in-`Δv₁` terms print
     `σ₁₁ C₁,₁ + ((μ₁ - σ₃₁) C₁,₁ - σ₁₀ S₁,₁) (μ₁ + σ₁₀ + σ₃₁)` and
     `σ₁₁ S₁,₁ + (σ₁₀ C₁,₁ + (μ₁ - σ₃₁) S₁,₁) (μ₁ - σ₁₀ + σ₃₁)`, which differ from the exact
     moments `E[(0,2,0,0),1,1]^{(c)} = ((μ₁ - σ₃₁)² - σ₁₀² + σ₁₁) C₁,₁ - 2 (μ₁ - σ₃₁) σ₁₀ S₁,₁`
     and `E[(0,2,0,0),1,1]^{(s)} = ((μ₁ - σ₃₁)² - σ₁₀² + σ₁₁) S₁,₁ + 2 (μ₁ - σ₃₁) σ₁₀ C₁,₁`
     whenever `σ₁₀ ≠ 0` or `σ₃₁ ≠ 0`.
  Theorem `thirdRawBearingRate_printed_ne` exhibits an explicit `PosDef` covariance witness at
  `μ = 0`, `S = Matrix.of ![![1, 1/2, 0, 0], ![1/2, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]`,
  `Δvx = 1`, `Δvy = 0`, where the exact value is `-3/4 * exp 4 - 5/2` while the printed RHS
  evaluates to `-3/4 * exp 4 - 13/4` and the printed LHS `𝔼[x₁³]` equals `0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2406_19599

private lemma posSemidef_symm_tb {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef)
    (i j : Fin 4) : S i j = S j i := by
  simpa using hS.isHermitian.apply j i

/-- Unweighted trigonometric-exponential Gaussian cosine factor
`C_{m,n} = exp (-m * μ₃ - (n² σ₀₀ - m² σ₃₃)/2) * cos (n μ₀ - m n σ₃₀)`. -/
def lpcBaseCos (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (m n : ℕ) : ℝ :=
  Real.exp (-(m : ℝ) * μ 3 - (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * S 0 0 - (m : ℝ) ^ 2 * S 3 3)) *
    Real.cos ((n : ℝ) * μ 0 - (m : ℝ) * (n : ℝ) * S 3 0)

/-- Definitional equality for `lpcBaseCos`. -/
theorem lpcBaseCos_def :
    lpcBaseCos = fun (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (m n : ℕ) ↦
      Real.exp (-(m : ℝ) * μ 3 - (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * S 0 0 - (m : ℝ) ^ 2 * S 3 3)) *
        Real.cos ((n : ℝ) * μ 0 - (m : ℝ) * (n : ℝ) * S 3 0) := by rfl

/-- Applied formula for `lpcBaseCos`. -/
@[simp]
theorem lpcBaseCos_apply (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (m n : ℕ) : lpcBaseCos μ S m n =
      Real.exp (-(m : ℝ) * μ 3 - (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * S 0 0 - (m : ℝ) ^ 2 * S 3 3)) *
        Real.cos ((n : ℝ) * μ 0 - (m : ℝ) * (n : ℝ) * S 3 0) := by rfl

/-- Unweighted trigonometric-exponential Gaussian sine factor
`S_{m,n} = exp (-m * μ₃ - (n² σ₀₀ - m² σ₃₃)/2) * sin (n μ₀ - m n σ₃₀)`. -/
def lpcBaseSin (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (m n : ℕ) : ℝ :=
  Real.exp (-(m : ℝ) * μ 3 - (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * S 0 0 - (m : ℝ) ^ 2 * S 3 3)) *
    Real.sin ((n : ℝ) * μ 0 - (m : ℝ) * (n : ℝ) * S 3 0)

/-- Definitional equality for `lpcBaseSin`. -/
theorem lpcBaseSin_def :
    lpcBaseSin = fun (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) (m n : ℕ) ↦
      Real.exp (-(m : ℝ) * μ 3 - (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * S 0 0 - (m : ℝ) ^ 2 * S 3 3)) *
        Real.sin ((n : ℝ) * μ 0 - (m : ℝ) * (n : ℝ) * S 3 0) := by rfl

/-- Applied formula for `lpcBaseSin`. -/
@[simp]
theorem lpcBaseSin_apply (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (m n : ℕ) : lpcBaseSin μ S m n =
      Real.exp (-(m : ℝ) * μ 3 - (1 / 2 : ℝ) * ((n : ℝ) ^ 2 * S 0 0 - (m : ℝ) ^ 2 * S 3 3)) *
        Real.sin ((n : ℝ) * μ 0 - (m : ℝ) * (n : ℝ) * S 3 0) := by rfl

/-- Exact closed-form expression for the third raw moment `𝔼[(x₁⁺)³]` of the post-manoeuvre
bearing rate in Log-Polar Coordinates, for ownship velocity change `(Δvx, Δvy)` and Gaussian
prior `(μ, S)`. -/
def thirdRawBearingRateExact (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -(3 / 4 : ℝ) * (Δvx ^ 3 + Δvx * Δvy ^ 2) * lpcBaseCos μ S 3 1 +
    (-(1 / 4 : ℝ) * Δvx ^ 3 + (3 / 4 : ℝ) * Δvx * Δvy ^ 2) * lpcBaseCos μ S 3 3 +
    ((3 / 4 : ℝ) * Δvx ^ 2 * Δvy - (1 / 4 : ℝ) * Δvy ^ 3) * lpcBaseSin μ S 3 3 +
    (3 / 4 : ℝ) * (Δvx ^ 2 * Δvy + Δvy ^ 3) * lpcBaseSin μ S 3 1 +
    (3 / 2 : ℝ) * (Δvx ^ 2 + Δvy ^ 2) * (μ 1 - 2 * S 3 1) * Real.exp (-2 * μ 3 + 2 * S 3 3) +
    (3 / 2 : ℝ) * ((μ 1 - 2 * S 3 1) * lpcBaseCos μ S 2 2 - 2 * S 1 0 * lpcBaseSin μ S 2 2) *
      (Δvx ^ 2 - Δvy ^ 2) -
    3 * (2 * S 1 0 * lpcBaseCos μ S 2 2 + (μ 1 - 2 * S 3 1) * lpcBaseSin μ S 2 2) * Δvx * Δvy -
    3 * (((μ 1 - S 3 1) ^ 2 - S 1 0 ^ 2 + S 1 1) * lpcBaseCos μ S 1 1 -
      2 * (μ 1 - S 3 1) * S 1 0 * lpcBaseSin μ S 1 1) * Δvx +
    3 * (((μ 1 - S 3 1) ^ 2 - S 1 0 ^ 2 + S 1 1) * lpcBaseSin μ S 1 1 +
      2 * (μ 1 - S 3 1) * S 1 0 * lpcBaseCos μ S 1 1) * Δvy +
    (μ 1 ^ 2 + S 1 1) * μ 1 + 2 * μ 1 * S 1 1

/-- Definitional equality for `thirdRawBearingRateExact`. -/
theorem thirdRawBearingRateExact_def :
    thirdRawBearingRateExact =
      fun (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) ↦
      -(3 / 4 : ℝ) * (Δvx ^ 3 + Δvx * Δvy ^ 2) * lpcBaseCos μ S 3 1 +
      (-(1 / 4 : ℝ) * Δvx ^ 3 + (3 / 4 : ℝ) * Δvx * Δvy ^ 2) * lpcBaseCos μ S 3 3 +
      ((3 / 4 : ℝ) * Δvx ^ 2 * Δvy - (1 / 4 : ℝ) * Δvy ^ 3) * lpcBaseSin μ S 3 3 +
      (3 / 4 : ℝ) * (Δvx ^ 2 * Δvy + Δvy ^ 3) * lpcBaseSin μ S 3 1 +
      (3 / 2 : ℝ) * (Δvx ^ 2 + Δvy ^ 2) * (μ 1 - 2 * S 3 1) * Real.exp (-2 * μ 3 + 2 * S 3 3) +
      (3 / 2 : ℝ) * ((μ 1 - 2 * S 3 1) * lpcBaseCos μ S 2 2 - 2 * S 1 0 * lpcBaseSin μ S 2 2) *
        (Δvx ^ 2 - Δvy ^ 2) -
      3 * (2 * S 1 0 * lpcBaseCos μ S 2 2 + (μ 1 - 2 * S 3 1) * lpcBaseSin μ S 2 2) * Δvx * Δvy -
      3 * (((μ 1 - S 3 1) ^ 2 - S 1 0 ^ 2 + S 1 1) * lpcBaseCos μ S 1 1 -
        2 * (μ 1 - S 3 1) * S 1 0 * lpcBaseSin μ S 1 1) * Δvx +
      3 * (((μ 1 - S 3 1) ^ 2 - S 1 0 ^ 2 + S 1 1) * lpcBaseSin μ S 1 1 +
        2 * (μ 1 - S 3 1) * S 1 0 * lpcBaseCos μ S 1 1) * Δvy +
      (μ 1 ^ 2 + S 1 1) * μ 1 + 2 * μ 1 * S 1 1 := by rfl

/-- Applied formula for `thirdRawBearingRateExact`. -/
@[simp]
theorem thirdRawBearingRateExact_apply (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    thirdRawBearingRateExact Δvx Δvy μ S =
      -(3 / 4 : ℝ) * (Δvx ^ 3 + Δvx * Δvy ^ 2) * lpcBaseCos μ S 3 1 +
      (-(1 / 4 : ℝ) * Δvx ^ 3 + (3 / 4 : ℝ) * Δvx * Δvy ^ 2) * lpcBaseCos μ S 3 3 +
      ((3 / 4 : ℝ) * Δvx ^ 2 * Δvy - (1 / 4 : ℝ) * Δvy ^ 3) * lpcBaseSin μ S 3 3 +
      (3 / 4 : ℝ) * (Δvx ^ 2 * Δvy + Δvy ^ 3) * lpcBaseSin μ S 3 1 +
      (3 / 2 : ℝ) * (Δvx ^ 2 + Δvy ^ 2) * (μ 1 - 2 * S 3 1) * Real.exp (-2 * μ 3 + 2 * S 3 3) +
      (3 / 2 : ℝ) * ((μ 1 - 2 * S 3 1) * lpcBaseCos μ S 2 2 - 2 * S 1 0 * lpcBaseSin μ S 2 2) *
        (Δvx ^ 2 - Δvy ^ 2) -
      3 * (2 * S 1 0 * lpcBaseCos μ S 2 2 + (μ 1 - 2 * S 3 1) * lpcBaseSin μ S 2 2) * Δvx * Δvy -
      3 * (((μ 1 - S 3 1) ^ 2 - S 1 0 ^ 2 + S 1 1) * lpcBaseCos μ S 1 1 -
        2 * (μ 1 - S 3 1) * S 1 0 * lpcBaseSin μ S 1 1) * Δvx +
      3 * (((μ 1 - S 3 1) ^ 2 - S 1 0 ^ 2 + S 1 1) * lpcBaseSin μ S 1 1 +
        2 * (μ 1 - S 3 1) * S 1 0 * lpcBaseCos μ S 1 1) * Δvy +
      (μ 1 ^ 2 + S 1 1) * μ 1 + 2 * μ 1 * S 1 1 := by rfl

/-- Alternative third-moment candidate expression whose linear-in-`Δv` terms factor through
`(μ₁ + σ₁₀ + σ₃₁)` and `(μ₁ - σ₁₀ + σ₃₁)`, agreeing with `thirdRawBearingRateExact` when
`σ₁₀ = σ₃₁ = 0` and differing on correlated priors. -/
def thirdRawBearingRatePrinted (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -(3 / 4 : ℝ) * (Δvx ^ 3 + Δvx * Δvy ^ 2) * lpcBaseCos μ S 3 1 +
    (-(1 / 4 : ℝ) * Δvx ^ 3 + (3 / 4 : ℝ) * Δvx * Δvy ^ 2) * lpcBaseCos μ S 3 3 +
    ((3 / 4 : ℝ) * Δvx ^ 2 * Δvy - (1 / 4 : ℝ) * Δvy ^ 3) * lpcBaseSin μ S 3 3 +
    (3 / 4 : ℝ) * (Δvx ^ 2 * Δvy + Δvy ^ 3) * lpcBaseSin μ S 3 1 +
    (3 / 2 : ℝ) * (Δvx ^ 2 + Δvy ^ 2) * (μ 1 - 2 * S 3 1) * Real.exp (-2 * μ 3 + 2 * S 3 3) +
    (3 / 2 : ℝ) * ((μ 1 - 2 * S 3 1) * lpcBaseCos μ S 2 2 - 2 * S 1 0 * lpcBaseSin μ S 2 2) *
      (Δvx ^ 2 - Δvy ^ 2) -
    3 * (2 * S 1 0 * lpcBaseCos μ S 2 2 + (μ 1 - 2 * S 3 1) * lpcBaseSin μ S 2 2) * Δvx * Δvy -
    3 * (S 1 1 * lpcBaseCos μ S 1 1 + ((μ 1 - S 3 1) * lpcBaseCos μ S 1 1 -
      S 1 0 * lpcBaseSin μ S 1 1) * (μ 1 + S 1 0 + S 3 1)) * Δvx +
    3 * (S 1 1 * lpcBaseSin μ S 1 1 + (S 1 0 * lpcBaseCos μ S 1 1 +
      (μ 1 - S 3 1) * lpcBaseSin μ S 1 1) * (μ 1 - S 1 0 + S 3 1)) * Δvy +
    (μ 1 ^ 2 + S 1 1) * μ 1 + 2 * μ 1 * S 1 1

/-- Definitional equality for `thirdRawBearingRatePrinted`. -/
theorem thirdRawBearingRatePrinted_def :
    thirdRawBearingRatePrinted =
      fun (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ) ↦
      -(3 / 4 : ℝ) * (Δvx ^ 3 + Δvx * Δvy ^ 2) * lpcBaseCos μ S 3 1 +
      (-(1 / 4 : ℝ) * Δvx ^ 3 + (3 / 4 : ℝ) * Δvx * Δvy ^ 2) * lpcBaseCos μ S 3 3 +
      ((3 / 4 : ℝ) * Δvx ^ 2 * Δvy - (1 / 4 : ℝ) * Δvy ^ 3) * lpcBaseSin μ S 3 3 +
      (3 / 4 : ℝ) * (Δvx ^ 2 * Δvy + Δvy ^ 3) * lpcBaseSin μ S 3 1 +
      (3 / 2 : ℝ) * (Δvx ^ 2 + Δvy ^ 2) * (μ 1 - 2 * S 3 1) * Real.exp (-2 * μ 3 + 2 * S 3 3) +
      (3 / 2 : ℝ) * ((μ 1 - 2 * S 3 1) * lpcBaseCos μ S 2 2 - 2 * S 1 0 * lpcBaseSin μ S 2 2) *
        (Δvx ^ 2 - Δvy ^ 2) -
      3 * (2 * S 1 0 * lpcBaseCos μ S 2 2 + (μ 1 - 2 * S 3 1) * lpcBaseSin μ S 2 2) * Δvx * Δvy -
      3 * (S 1 1 * lpcBaseCos μ S 1 1 + ((μ 1 - S 3 1) * lpcBaseCos μ S 1 1 -
        S 1 0 * lpcBaseSin μ S 1 1) * (μ 1 + S 1 0 + S 3 1)) * Δvx +
      3 * (S 1 1 * lpcBaseSin μ S 1 1 + (S 1 0 * lpcBaseCos μ S 1 1 +
        (μ 1 - S 3 1) * lpcBaseSin μ S 1 1) * (μ 1 - S 1 0 + S 3 1)) * Δvy +
      (μ 1 ^ 2 + S 1 1) * μ 1 + 2 * μ 1 * S 1 1 := by rfl

/-- Applied formula for `thirdRawBearingRatePrinted`. -/
@[simp]
theorem thirdRawBearingRatePrinted_apply (Δvx Δvy : ℝ) (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    thirdRawBearingRatePrinted Δvx Δvy μ S =
      -(3 / 4 : ℝ) * (Δvx ^ 3 + Δvx * Δvy ^ 2) * lpcBaseCos μ S 3 1 +
      (-(1 / 4 : ℝ) * Δvx ^ 3 + (3 / 4 : ℝ) * Δvx * Δvy ^ 2) * lpcBaseCos μ S 3 3 +
      ((3 / 4 : ℝ) * Δvx ^ 2 * Δvy - (1 / 4 : ℝ) * Δvy ^ 3) * lpcBaseSin μ S 3 3 +
      (3 / 4 : ℝ) * (Δvx ^ 2 * Δvy + Δvy ^ 3) * lpcBaseSin μ S 3 1 +
      (3 / 2 : ℝ) * (Δvx ^ 2 + Δvy ^ 2) * (μ 1 - 2 * S 3 1) * Real.exp (-2 * μ 3 + 2 * S 3 3) +
      (3 / 2 : ℝ) * ((μ 1 - 2 * S 3 1) * lpcBaseCos μ S 2 2 - 2 * S 1 0 * lpcBaseSin μ S 2 2) *
        (Δvx ^ 2 - Δvy ^ 2) -
      3 * (2 * S 1 0 * lpcBaseCos μ S 2 2 + (μ 1 - 2 * S 3 1) * lpcBaseSin μ S 2 2) * Δvx * Δvy -
      3 * (S 1 1 * lpcBaseCos μ S 1 1 + ((μ 1 - S 3 1) * lpcBaseCos μ S 1 1 -
        S 1 0 * lpcBaseSin μ S 1 1) * (μ 1 + S 1 0 + S 3 1)) * Δvx +
      3 * (S 1 1 * lpcBaseSin μ S 1 1 + (S 1 0 * lpcBaseCos μ S 1 1 +
        (μ 1 - S 3 1) * lpcBaseSin μ S 1 1) * (μ 1 - S 1 0 + S 3 1)) * Δvy +
      (μ 1 ^ 2 + S 1 1) * μ 1 + 2 * μ 1 * S 1 1 := by rfl

private lemma trig_cubic_identities (θ : ℝ) :
    Real.cos θ ^ 3 = (3 / 4 : ℝ) * Real.cos θ + (1 / 4 : ℝ) * Real.cos (3 * θ) ∧
    Real.sin θ ^ 3 = (3 / 4 : ℝ) * Real.sin θ - (1 / 4 : ℝ) * Real.sin (3 * θ) ∧
    Real.cos θ ^ 2 * Real.sin θ = (1 / 4 : ℝ) * Real.sin θ + (1 / 4 : ℝ) * Real.sin (3 * θ) ∧
    Real.cos θ * Real.sin θ ^ 2 = (1 / 4 : ℝ) * Real.cos θ - (1 / 4 : ℝ) * Real.cos (3 * θ) ∧
    Real.cos θ ^ 2 = (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (2 * θ) ∧
    Real.sin θ ^ 2 = (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (2 * θ) := by
  have hc3 : Real.cos (3 * θ) = Real.cos (2 * θ + θ) := congrArg Real.cos (by ring)
  have hs3 : Real.sin (3 * θ) = Real.sin (2 * θ + θ) := congrArg Real.sin (by ring)
  have hsc := Real.sin_sq_add_cos_sq θ
  have hc2 := Real.cos_two_mul θ
  rw [hc3, hs3, Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
  refine ⟨?_, ?_, ?_, ?_, by linarith, by linarith⟩
  · have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
    calc Real.cos θ ^ 3 = (3 / 4 : ℝ) * Real.cos θ + (1 / 4 : ℝ) * ((2 * Real.cos θ ^ 2 - 1) *
        Real.cos θ - 2 * Real.cos θ * (1 - Real.cos θ ^ 2)) := by ring
      _ = _ := by rw [← hs]; ring
  · have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    calc Real.sin θ ^ 3 = (3 / 4 : ℝ) * Real.sin θ - (1 / 4 : ℝ) * (2 * Real.sin θ *
        (1 - Real.sin θ ^ 2) + (2 * (1 - Real.sin θ ^ 2) - 1) * Real.sin θ) := by ring
      _ = _ := by rw [← hc]; ring
  · have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    calc Real.cos θ ^ 2 * Real.sin θ = (1 / 4 : ℝ) * Real.sin θ + (1 / 4 : ℝ) *
        (2 * Real.sin θ * Real.cos θ ^ 2 + (2 * Real.cos θ ^ 2 - 1) * Real.sin θ) := by
          rw [hc]; ring
      _ = _ := by ring
  · have hs : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
    calc Real.cos θ * Real.sin θ ^ 2 = (1 / 4 : ℝ) * Real.cos θ - (1 / 4 : ℝ) *
        ((2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.sin θ ^ 2 * Real.cos θ) := by
          rw [hs]; ring
      _ = _ := by ring

private lemma prod_fin4_single_one (k : Fin 4) (a : ℕ) (x : EuclideanSpace ℝ (Fin 4)) :
    (∏ i : Fin 4, x i ^ (if i = k then a else 0)) = x k ^ a := by
  rw [Finset.prod_eq_single k]; · simp
  · intro i _ hik; simp [hik]
  · simp

private lemma expectedCosMoment_zero_base (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (m n : ℕ) :
    expectedCosMoment μ S 0 m n = lpcBaseCos μ S m n := by
  rw [expectedCosMoment_zero μ hS m n, lpcBaseCos_apply, posSemidef_symm_tb hS 0 3]

private lemma expectedSinMoment_zero_base (μ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) (m n : ℕ) :
    expectedSinMoment μ S 0 m n = lpcBaseSin μ S m n := by
  rw [expectedSinMoment_zero μ hS m n, lpcBaseSin_apply, posSemidef_symm_tb hS 0 3]

private lemma integrable_coord1_pow_exp_cos (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (a m n : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      x 1 ^ a * Real.exp (-(m : ℝ) * x 3) * Real.cos ((n : ℝ) * x 0))
      (multivariateGaussian μ S) :=
  (integrable_prod_pow_mul_exp_mul_cos_multivariateGaussian μ S
    (fun i ↦ if i = 1 then a else 0) m n).congr
    (ae_of_all _ fun x ↦ by dsimp only; rw [prod_fin4_single_one])

private lemma integrable_coord1_pow_exp_sin (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (a m n : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 4) ↦
      x 1 ^ a * Real.exp (-(m : ℝ) * x 3) * Real.sin ((n : ℝ) * x 0))
      (multivariateGaussian μ S) :=
  (integrable_prod_pow_mul_exp_mul_sin_multivariateGaussian μ S
    (fun i ↦ if i = 1 then a else 0) m n).congr
    (ae_of_all _ fun x ↦ by dsimp only; rw [prod_fin4_single_one])

private lemma integral_coord1_pow_exp_cos (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (a m n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
        x 1 ^ a * Real.exp (-(m : ℝ) * x 3) * Real.cos ((n : ℝ) * x 0)
        ∂(multivariateGaussian μ S) =
      expectedCosMoment μ S (fun i ↦ if i = 1 then a else 0) m n := by
  rw [expectedCosMoment_apply]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [prod_fin4_single_one])

private lemma integral_coord1_pow_exp_sin (μ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (a m n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 4),
        x 1 ^ a * Real.exp (-(m : ℝ) * x 3) * Real.sin ((n : ℝ) * x 0)
        ∂(multivariateGaussian μ S) =
      expectedSinMoment μ S (fun i ↦ if i = 1 then a else 0) m n := by
  rw [expectedSinMoment_apply]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [prod_fin4_single_one])

/-- Exact third raw moment `𝔼[(x₁⁺)³]` of the post-manoeuvre bearing rate for any
positive-semidefinite Gaussian prior `N(μ, S)`. -/
theorem integral_lpcTurnMap_one_pow_three (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) :
    ∫ x : EuclideanSpace ℝ (Fin 4), lpcTurnMap Δvx Δvy x 1 ^ 3 ∂(multivariateGaussian μ S) =
      thirdRawBearingRateExact Δvx Δvy μ S := by
  let ν := multivariateGaussian μ S
  let terms : Fin 10 → EuclideanSpace ℝ (Fin 4) → ℝ := ![
    fun x ↦ x 1 ^ 3 * Real.exp (-(0 : ℕ) * x 3) * Real.cos ((0 : ℕ) * x 0),
    fun x ↦ 3 * Δvy * (x 1 ^ 2 * Real.exp (-(1 : ℕ) * x 3) * Real.sin ((1 : ℕ) * x 0)),
    fun x ↦ -(3 * Δvx) * (x 1 ^ 2 * Real.exp (-(1 : ℕ) * x 3) * Real.cos ((1 : ℕ) * x 0)),
    fun x ↦ (3 / 2 * (Δvx ^ 2 + Δvy ^ 2)) *
      (x 1 ^ 1 * Real.exp (-(2 : ℕ) * x 3) * Real.cos ((0 : ℕ) * x 0)),
    fun x ↦ (3 / 2 * (Δvx ^ 2 - Δvy ^ 2)) *
      (x 1 ^ 1 * Real.exp (-(2 : ℕ) * x 3) * Real.cos ((2 : ℕ) * x 0)),
    fun x ↦ -(3 * Δvx * Δvy) * (x 1 ^ 1 * Real.exp (-(2 : ℕ) * x 3) * Real.sin ((2 : ℕ) * x 0)),
    fun x ↦ (-(3 / 4 : ℝ) * Δvx ^ 3 - (3 / 4 : ℝ) * Δvx * Δvy ^ 2) *
      (x 1 ^ 0 * Real.exp (-(3 : ℕ) * x 3) * Real.cos ((1 : ℕ) * x 0)),
    fun x ↦ (-(1 / 4 : ℝ) * Δvx ^ 3 + (3 / 4 : ℝ) * Δvx * Δvy ^ 2) *
      (x 1 ^ 0 * Real.exp (-(3 : ℕ) * x 3) * Real.cos ((3 : ℕ) * x 0)),
    fun x ↦ ((3 / 4 : ℝ) * Δvx ^ 2 * Δvy + (3 / 4 : ℝ) * Δvy ^ 3) *
      (x 1 ^ 0 * Real.exp (-(3 : ℕ) * x 3) * Real.sin ((1 : ℕ) * x 0)),
    fun x ↦ ((3 / 4 : ℝ) * Δvx ^ 2 * Δvy - (1 / 4 : ℝ) * Δvy ^ 3) *
      (x 1 ^ 0 * Real.exp (-(3 : ℕ) * x 3) * Real.sin ((3 : ℕ) * x 0))]
  have hint : ∀ i : Fin 10, Integrable (terms i) ν := fun i ↦ by
    fin_cases i
    · exact integrable_coord1_pow_exp_cos μ S 3 0 0
    · exact (integrable_coord1_pow_exp_sin μ S 2 1 1).const_mul _
    · exact (integrable_coord1_pow_exp_cos μ S 2 1 1).const_mul _
    · exact (integrable_coord1_pow_exp_cos μ S 1 2 0).const_mul _
    · exact (integrable_coord1_pow_exp_cos μ S 1 2 2).const_mul _
    · exact (integrable_coord1_pow_exp_sin μ S 1 2 2).const_mul _
    · exact (integrable_coord1_pow_exp_cos μ S 0 3 1).const_mul _
    · exact (integrable_coord1_pow_exp_cos μ S 0 3 3).const_mul _
    · exact (integrable_coord1_pow_exp_sin μ S 0 3 1).const_mul _
    · exact (integrable_coord1_pow_exp_sin μ S 0 3 3).const_mul _
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin 4),
      lpcTurnMap Δvx Δvy x 1 ^ 3 = ∑ i : Fin 10, terms i x := fun x ↦ by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue,
      lpcTurnMap_apply_one, lpcTurnPerturbBeta_apply, terms, Matrix.cons_val_zero,
      Matrix.cons_val_succ]
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, Real.cos_zero, mul_one,
      Nat.cast_one, neg_mul, one_mul, Nat.cast_ofNat, pow_one, pow_zero]
    have hE2 : Real.exp (-x 3) ^ 2 = Real.exp (-2 * x 3) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hE3 : Real.exp (-x 3) ^ 3 = Real.exp (-3 * x 3) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hsc : Real.sin (x 0) * Real.cos (x 0) = (1 / 2 : ℝ) * Real.sin (2 * x 0) := by
      linarith [Real.sin_two_mul (x 0)]
    rcases trig_cubic_identities (x 0) with ⟨hc3, hs3, hc2s, hcs2, hc2, hs2⟩
    calc (x 1 - Real.exp (-x 3) * (Δvx * Real.cos (x 0) - Δvy * Real.sin (x 0))) ^ 3
        = x 1 ^ 3 + 3 * Δvy * (x 1 ^ 2 * Real.exp (-x 3) * Real.sin (x 0)) -
            3 * Δvx * (x 1 ^ 2 * Real.exp (-x 3) * Real.cos (x 0)) +
            3 * Δvx ^ 2 * x 1 * Real.exp (-x 3) ^ 2 * Real.cos (x 0) ^ 2 -
            6 * Δvx * Δvy * x 1 * Real.exp (-x 3) ^ 2 * (Real.sin (x 0) * Real.cos (x 0)) +
            3 * Δvy ^ 2 * x 1 * Real.exp (-x 3) ^ 2 * Real.sin (x 0) ^ 2 -
            Δvx ^ 3 * Real.exp (-x 3) ^ 3 * Real.cos (x 0) ^ 3 +
            3 * Δvx ^ 2 * Δvy * Real.exp (-x 3) ^ 3 * (Real.cos (x 0) ^ 2 * Real.sin (x 0)) -
            3 * Δvx * Δvy ^ 2 * Real.exp (-x 3) ^ 3 * (Real.cos (x 0) * Real.sin (x 0) ^ 2) +
            Δvy ^ 3 * Real.exp (-x 3) ^ 3 * Real.sin (x 0) ^ 3 := by ring
      _ = _ := by rw [hE2, hE3, hc3, hs3, hc2s, hcs2, hc2, hs2, hsc]; ring
  rw [integral_congr_ae (ae_of_all _ hpoint), integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, terms,
    Matrix.cons_val_zero, Matrix.cons_val_succ, ν, integral_const_mul,
    integral_coord1_pow_exp_cos, integral_coord1_pow_exp_sin]
  have hexp20 : expectedCosMoment μ S 0 2 0 = Real.exp (-2 * μ 3 + 2 * S 3 3) := by
    rw [expectedCosMoment_zero μ hS 2 0]
    simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, mul_zero, sub_self, Real.cos_zero,
      mul_one]
    exact congrArg Real.exp (by ring)
  rw [expectedCosMoment_single_three_zero_zero μ hS 1, expectedSinMoment_single_two μ hS 1 1 1,
    expectedCosMoment_single_two μ hS 1 1 1, expectedCosMoment_single_one μ hS 1 2 0,
    expectedCosMoment_single_one μ hS 1 2 2, expectedSinMoment_single_one μ hS 1 2 2,
    show (fun i : Fin 4 ↦ if i = 1 then 0 else 0) = (0 : Fin 4 → ℕ) by ext; simp,
    expectedCosMoment_zero_base μ hS 3 1, expectedCosMoment_zero_base μ hS 3 3,
    expectedSinMoment_zero_base μ hS 3 1, expectedSinMoment_zero_base μ hS 3 3,
    expectedCosMoment_zero_base μ hS 2 2, expectedSinMoment_zero_base μ hS 2 2,
    expectedCosMoment_zero_base μ hS 1 1, expectedSinMoment_zero_base μ hS 1 1,
    hexp20, expectedSinMoment_zero_freq, posSemidef_symm_tb hS 0 1,
    thirdRawBearingRateExact_apply]
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, zero_mul, one_mul, sq]; ring

private def witnessCov : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 1 / 2, 0, 0], ![1 / 2, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

private lemma witnessCov_posDef : witnessCov.PosDef := by
  have hherm : witnessCov.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessCov]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (witnessCov *ᵥ x) =
      (x 0 + (1 / 2 : ℝ) * x 1) ^ 2 + (3 / 4 : ℝ) * x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, witnessCov]; ring
  rw [hquad]
  refine lt_of_le_of_ne (by positivity) fun hzero ↦ ?_
  have h01 : (x 0 + (1 / 2 : ℝ) * x 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h1 : x 1 ^ 2 = 0 := by
    nlinarith [sq_nonneg (x 0 + (1 / 2 : ℝ) * x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have h2 : x 2 ^ 2 = 0 := by
    nlinarith [sq_nonneg (x 0 + (1 / 2 : ℝ) * x 1), sq_nonneg (x 1), sq_nonneg (x 3)]
  have h3 : x 3 ^ 2 = 0 := by
    nlinarith [sq_nonneg (x 0 + (1 / 2 : ℝ) * x 1), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hx1 := sq_eq_zero_iff.mp h1; have hx2 := sq_eq_zero_iff.mp h2
  have hx3 := sq_eq_zero_iff.mp h3
  have hx0 : x 0 = 0 := by have := sq_eq_zero_iff.mp h01; linarith
  exact hx (by ext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3])

/-- Positive-definite counterexample comparing `thirdRawBearingRateExact`,
`thirdRawBearingRatePrinted`, and `𝔼[x₁³]`: at `μ = 0`,
`S = Matrix.of ![![1, 1/2, 0, 0], ![1/2, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]`, `Δvx = 1`,
`Δvy = 0`, the covariance `S` is positive definite, the exact post-manoeuvre third moment equals
`-(3 / 4 : ℝ) * Real.exp 4 - 5 / 2`, `thirdRawBearingRatePrinted` equals
`-(3 / 4 : ℝ) * Real.exp 4 - 13 / 4`, and the pre-manoeuvre moment `𝔼[x₁³]` equals `0`. -/
theorem thirdRawBearingRate_printed_ne :
    let S : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![1, 1 / 2, 0, 0], ![1 / 2, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    S.PosDef ∧
      (∫ x : EuclideanSpace ℝ (Fin 4), lpcTurnMap 1 0 x 1 ^ 3 ∂(multivariateGaussian 0 S)) =
        -(3 / 4 : ℝ) * Real.exp 4 - 5 / 2 ∧
      thirdRawBearingRatePrinted 1 0 0 S = -(3 / 4 : ℝ) * Real.exp 4 - 13 / 4 ∧
      (∫ x : EuclideanSpace ℝ (Fin 4), lpcTurnMap 1 0 x 1 ^ 3 ∂(multivariateGaussian 0 S)) ≠
        thirdRawBearingRatePrinted 1 0 0 S ∧
      (∫ x : EuclideanSpace ℝ (Fin 4), x 1 ^ 3 ∂(multivariateGaussian 0 S)) = 0 ∧
      (∫ x : EuclideanSpace ℝ (Fin 4), x 1 ^ 3 ∂(multivariateGaussian 0 S)) ≠
        thirdRawBearingRateExact 1 0 0 S := by
  let ν₀ := multivariateGaussian 0 witnessCov
  have hS : witnessCov.PosDef := witnessCov_posDef
  have hexact_val : thirdRawBearingRateExact 1 0 0 witnessCov =
      -(3 / 4 : ℝ) * Real.exp 4 - 5 / 2 := by
    rw [thirdRawBearingRateExact_apply]
    simp only [lpcBaseCos_apply, lpcBaseSin_apply, witnessCov, PiLp.zero_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three]
    norm_num [Real.cos_zero, Real.sin_zero, Real.exp_zero]; ring
  have hprint_val : thirdRawBearingRatePrinted 1 0 0 witnessCov =
      -(3 / 4 : ℝ) * Real.exp 4 - 13 / 4 := by
    rw [thirdRawBearingRatePrinted_apply]
    simp only [lpcBaseCos_apply, lpcBaseSin_apply, witnessCov, PiLp.zero_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three]
    norm_num [Real.cos_zero, Real.sin_zero, Real.exp_zero]; ring
  have hlhs_int : (∫ x : EuclideanSpace ℝ (Fin 4), lpcTurnMap 1 0 x 1 ^ 3 ∂ν₀) =
      -(3 / 4 : ℝ) * Real.exp 4 - 5 / 2 := by
    rw [integral_lpcTurnMap_one_pow_three 1 0 0 hS.posSemidef, hexact_val]
  have hx1_cube : (∫ x : EuclideanSpace ℝ (Fin 4), x 1 ^ 3 ∂ν₀) = 0 := by
    have h0 := expectedCosMoment_zero_zero 0 witnessCov (fun i : Fin 4 ↦ if i = 1 then 3 else 0)
    have heq : (∫ x : EuclideanSpace ℝ (Fin 4),
        (∏ k : Fin 4, x k ^ (if k = 1 then 3 else 0)) ∂ν₀) =
        ∫ x : EuclideanSpace ℝ (Fin 4), x 1 ^ 3 ∂ν₀ :=
      integral_congr_ae (ae_of_all _ fun x ↦ prod_fin4_single_one 1 3 x)
    rw [heq] at h0; rw [← h0, expectedCosMoment_single_three_zero_zero 0 hS.posSemidef 1]; simp
  have hne_rhs : (-(3 / 4 : ℝ) * Real.exp 4 - 5 / 2) ≠ -(3 / 4 : ℝ) * Real.exp 4 - 13 / 4 := by
    linarith
  have hne_lhs : (0 : ℝ) ≠ -(3 / 4 : ℝ) * Real.exp 4 - 5 / 2 := by
    have := Real.exp_pos 4; linarith
  change witnessCov.PosDef ∧
    (∫ x : EuclideanSpace ℝ (Fin 4), lpcTurnMap 1 0 x 1 ^ 3 ∂ν₀) =
      -(3 / 4 : ℝ) * Real.exp 4 - 5 / 2 ∧
    thirdRawBearingRatePrinted 1 0 0 witnessCov = -(3 / 4 : ℝ) * Real.exp 4 - 13 / 4 ∧
    (∫ x : EuclideanSpace ℝ (Fin 4), lpcTurnMap 1 0 x 1 ^ 3 ∂ν₀) ≠
      thirdRawBearingRatePrinted 1 0 0 witnessCov ∧
    (∫ x : EuclideanSpace ℝ (Fin 4), x 1 ^ 3 ∂ν₀) = 0 ∧
    (∫ x : EuclideanSpace ℝ (Fin 4), x 1 ^ 3 ∂ν₀) ≠ thirdRawBearingRateExact 1 0 0 witnessCov
  exact ⟨hS, hlhs_int, hprint_val, hlhs_int.symm ▸ hprint_val.symm ▸ hne_rhs,
    hx1_cube, hx1_cube.symm ▸ hexact_val.symm ▸ hne_lhs⟩

/-- When `S 1 0 = 0` and `S 3 1 = 0`, `thirdRawBearingRatePrinted` agrees with
`thirdRawBearingRateExact`. -/
theorem thirdRawBearingRatePrinted_eq_exact_of_uncorrelated (Δvx Δvy : ℝ)
    (μ : EuclideanSpace ℝ (Fin 4)) (S : Matrix (Fin 4) (Fin 4) ℝ)
    (h10 : S 1 0 = 0) (h31 : S 3 1 = 0) :
    thirdRawBearingRatePrinted Δvx Δvy μ S = thirdRawBearingRateExact Δvx Δvy μ S := by
  rw [thirdRawBearingRatePrinted_apply, thirdRawBearingRateExact_apply, h10, h31]; ring

end Papers.arxiv_2406_19599
