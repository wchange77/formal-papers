module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ru Wang, Chengchang Liu, John C. S. Lui,
   "On the Convergence of Stochastic Low-Rank Adaptation", arXiv:2607.21975 (v1),
   https://arxiv.org/abs/2607.21975v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21975.StormTracking

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# LoRA-STORM `O(ε⁻⁶)` Stochastic Oracle Complexity Theorem

Formalization of Theorem 5.2 (`thm:variance-reduced`, `\eqref{eq:variance-reduced-complexity}`)
from Ru Wang, Chengchang Liu, and John C. S. Lui, *On the Convergence of Stochastic Low-Rank
Adaptation* (`arXiv:2607.21975v1`), proved under standard Lean axioms.

## Main declarations

* `storm_convergence`: Theorem 5.2 (`thm:variance-reduced`,
  `\eqref{eq:variance-reduced-complexity}`) establishing `𝔼_{I, ξ}[‖∇ J(V_I)‖_F] ≤ ε` with
  `2 T - 1 = O(ε⁻⁶)` stochastic oracle evaluations under lower boundedness, finite variance,
  and mean-square smoothness.

## Source correspondence

From `main.tex` (`arXiv:2607.21975v1`):

* Section `\label{sec:variance-reduction}` and Appendix `\label{app:variance-reduced}`,
  Theorem `\label{thm:variance-reduced}`: `storm_convergence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2607_21975

/-- Entrywise product `MeasurableSpace` structure on real matrices. -/
local instance instStormConvMeasurableSpaceMatrix {p q : Type*} :
    MeasurableSpace (Matrix p q ℝ) :=
  (inferInstance : MeasurableSpace (p → q → ℝ))

local instance instStormConvSecondCountableTopologyMatrix {p q : Type*} [Finite p] [Finite q] :
    SecondCountableTopology (Matrix p q ℝ) :=
  (inferInstance : SecondCountableTopology (p → q → ℝ))

local instance instStormConvBorelSpaceMatrix {p q : Type*} [Finite p] [Finite q] :
    BorelSpace (Matrix p q ℝ) := by
  have := @Finite.to_countable p _; have := @Finite.to_countable q _
  exact (inferInstance : BorelSpace (p → q → ℝ))

local instance instStormConvPseudoMetrizableSpaceMatrix {p q : Type*} [Finite p] [Finite q] :
    TopologicalSpace.PseudoMetrizableSpace (Matrix p q ℝ) := by
  have := @Finite.to_countable p _; have := @Finite.to_countable q _
  exact (inferInstance : TopologicalSpace.PseudoMetrizableSpace (p → q → ℝ))

local instance instStormConvOpensMeasurableSpaceMatrixFrob {p q : Type*} [Fintype p] [Fintype q] :
    @OpensMeasurableSpace (Matrix p q ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
      instStormConvMeasurableSpaceMatrix where
  borel_le := instStormConvBorelSpaceMatrix.measurable_eq.ge

local instance instStormConvPseudoMetrizableSpaceMatrixFrob {p q : Type*} [Fintype p] [Fintype q] :
    @TopologicalSpace.PseudoMetrizableSpace (Matrix p q ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace := by
  have := @Finite.to_countable p _; have := @Finite.to_countable q _
  exact (inferInstance : TopologicalSpace.PseudoMetrizableSpace (p → q → ℝ))

/-! ### Theorem 5.2: Convergence and `O(ε⁻⁶)` Stochastic Oracle Complexity -/

section Convergence

variable {m n r Ξ : Type*} [Fintype m] [Fintype n] [Fintype r]

private lemma rpow_le_neg_one_sixth {T : ℕ} (hT : 1 ≤ T) {b : ℝ} (hb : b ≤ -(1 / 6 : ℝ)) :
    (T : ℝ) ^ b ≤ (T : ℝ) ^ (-(1 / 6 : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hT) hb

private lemma storm_complexity_rpow_bound {ell Δ vnorm g0 σ ε : ℝ}
    (hell : 0 ≤ ell) (hΔ : 0 ≤ Δ) (hv : 0 ≤ vnorm) (hg0 : 0 ≤ g0) (hσ : 0 ≤ σ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let T := stormComplexity ell Δ vnorm g0 σ ε
    1 ≤ T ∧
      Δ / (stormEta T * T) + 2 * stormInitNoise σ vnorm / (stormA T * T) +
        2 * Real.sqrt (2 * stormA T) * stormNoiseScale σ vnorm T +
        2 * stormMssLip ell g0 σ vnorm T * stormEta T / Real.sqrt (stormA T) +
        stormLocalLip ell g0 vnorm T * stormEta T / 2 ≤ ε := by
  intro T
  set C := stormConst ell Δ vnorm g0 σ
  have hC1 : 1 ≤ C := le_max_left 1 _
  have hε_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε1
  have hC_eps : 1 ≤ C ^ 6 * ε⁻¹ ^ 6 := by
    have h1 : 1 ≤ C ^ 6 := one_le_pow₀ hC1
    have h2 : 1 ≤ ε⁻¹ ^ 6 := one_le_pow₀ hε_inv
    nlinarith
  have hT_ge_one : 1 ≤ T := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
    have : C ^ 6 * ε⁻¹ ^ 6 ≤ 0 := Nat.ceil_eq_zero.1 h0
    linarith
  refine ⟨hT_ge_one, ?_⟩
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.succ_le_iff.1 hT_ge_one)
  have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT_ge_one
  set a := stormA T
  set η := stormEta T
  set RT := stormRadius vnorm T
  set ST := stormNoiseScale σ vnorm T
  set S0 := stormInitNoise σ vnorm
  set ΛT := stormMssLip ell g0 σ vnorm T
  set LT := stormLocalLip ell g0 vnorm T
  have ha0 : 0 < a := stormA_pos hT_ge_one
  have hη0 : 0 < η := stormEta_pos hT_ge_one
  have hRT0 : 0 ≤ RT := stormRadius_nonneg hv hT_ge_one
  set Rbar := 1 + vnorm
  have hRbar0 : 0 < Rbar := by positivity
  have hRT_le : RT ≤ Rbar * (T : ℝ) ^ (1 / 6 : ℝ) := by
    have hTη : (T : ℝ) * η = (T : ℝ) ^ (1 / 6 : ℝ) := by
      dsimp only [η]; rw [stormEta_def]
      conv_lhs => arg 1; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hTpos]; norm_num
    have h1T : (1 : ℝ) ≤ (T : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
    have hV0T : vnorm ≤ vnorm * (T : ℝ) ^ (1 / 6 : ℝ) := le_mul_of_one_le_right hv h1T
    dsimp only [RT, Rbar]; rw [stormRadius_def]; linarith
  have hRTsq_le : RT ^ 2 ≤ Rbar ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      RT ^ 2 ≤ (Rbar * (T : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by gcongr
      _ = Rbar ^ 2 * ((T : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by ring
      _ = Rbar ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast ((T : ℝ) ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hTpos.le]; norm_num
  have hΛT_le : ΛT ≤ (Real.sqrt 3 * ell * Rbar ^ 2 + 2 * g0 + Real.sqrt 2 * σ) *
      (T : ℝ) ^ (1 / 3 : ℝ) := by
    have hΛsq : stormMssLipSq ell g0 σ vnorm T ≤
        (Real.sqrt 3 * ell * RT ^ 2 + 2 * g0 + Real.sqrt 2 * σ) ^ 2 := by
      rw [stormMssLipSq_def]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h1 : 2 * (g0 + ell * RT ^ 2 / 2) ^ 2 ≤ 4 * g0 ^ 2 + 4 * (ell * RT ^ 2 / 2) ^ 2 := by
        nlinarith [sq_nonneg (g0 - ell * RT ^ 2 / 2)]
      have hcross : 0 ≤ Real.sqrt 3 * ell * RT ^ 2 * (2 * g0) +
          Real.sqrt 3 * ell * RT ^ 2 * (Real.sqrt 2 * σ) + 2 * g0 * (Real.sqrt 2 * σ) := by
        positivity
      calc
        2 * ell ^ 2 * stormRadius vnorm T ^ 4 +
            2 * ((g0 + ell * stormRadius vnorm T ^ 2 / 2) ^ 2 + σ ^ 2)
          = 2 * ell ^ 2 * RT ^ 4 + 2 * (g0 + ell * RT ^ 2 / 2) ^ 2 + 2 * σ ^ 2 := by
            dsimp only [RT]; ring
        _ ≤ 2 * ell ^ 2 * RT ^ 4 +
              (4 * g0 ^ 2 + 4 * (ell * RT ^ 2 / 2) ^ 2) + 2 * σ ^ 2 := by linarith
        _ = Real.sqrt 3 ^ 2 * ell ^ 2 * RT ^ 4 + 4 * g0 ^ 2 + Real.sqrt 2 ^ 2 * σ ^ 2 := by
            rw [hsq3, hsq2]; ring
        _ = (Real.sqrt 3 * ell * RT ^ 2) ^ 2 + (2 * g0) ^ 2 + (Real.sqrt 2 * σ) ^ 2 := by ring
        _ ≤ (Real.sqrt 3 * ell * RT ^ 2 + 2 * g0 + Real.sqrt 2 * σ) ^ 2 := by linarith
    have h1 : ΛT ≤ Real.sqrt 3 * ell * RT ^ 2 + 2 * g0 + Real.sqrt 2 * σ :=
      (Real.sqrt_le_sqrt hΛsq).trans_eq (Real.sqrt_sq (by positivity))
    have h1T : (1 : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
    have hG0T : 2 * g0 ≤ 2 * g0 * (T : ℝ) ^ (1 / 3 : ℝ) :=
      le_mul_of_one_le_right (by positivity) h1T
    have hσT : Real.sqrt 2 * σ ≤ Real.sqrt 2 * σ * (T : ℝ) ^ (1 / 3 : ℝ) :=
      le_mul_of_one_le_right (by positivity) h1T
    have hellRT : Real.sqrt 3 * ell * RT ^ 2 ≤
        (Real.sqrt 3 * ell * Rbar ^ 2) * (T : ℝ) ^ (1 / 3 : ℝ) := by
      calc
        Real.sqrt 3 * ell * RT ^ 2
          ≤ Real.sqrt 3 * ell * (Rbar ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ)) := by gcongr
        _ = (Real.sqrt 3 * ell * Rbar ^ 2) * (T : ℝ) ^ (1 / 3 : ℝ) := by ring
    calc
      ΛT ≤ Real.sqrt 3 * ell * RT ^ 2 + 2 * g0 + Real.sqrt 2 * σ := h1
      _ ≤ (Real.sqrt 3 * ell * Rbar ^ 2) * (T : ℝ) ^ (1 / 3 : ℝ) +
            2 * g0 * (T : ℝ) ^ (1 / 3 : ℝ) + Real.sqrt 2 * σ * (T : ℝ) ^ (1 / 3 : ℝ) := by linarith
      _ = (Real.sqrt 3 * ell * Rbar ^ 2 + 2 * g0 + Real.sqrt 2 * σ) *
            (T : ℝ) ^ (1 / 3 : ℝ) := by ring
  have h1 : Δ / (η * T) = Δ * (T : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have hηT : η * T = (T : ℝ) ^ (1 / 6 : ℝ) := by
      dsimp only [η]; rw [stormEta_def]
      conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hTpos]; norm_num
    rw [hηT, div_eq_mul_inv, ← Real.rpow_neg hTpos.le]
  have h2 : 2 * S0 / (a * T) ≤ 2 * σ * vnorm * (T : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have haT : a * T = (T : ℝ) ^ (1 / 3 : ℝ) := by
      dsimp only [a]; rw [stormA_def]
      conv_lhs => arg 2; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hTpos]; norm_num
    calc
      2 * S0 / (a * T) = 2 * σ * vnorm * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
        dsimp only [S0]
        rw [stormInitNoise_def, haT, div_eq_mul_inv, ← Real.rpow_neg hTpos.le]; ring
      _ ≤ 2 * σ * vnorm * (T : ℝ) ^ (-(1 / 6 : ℝ)) := by
        have := rpow_le_neg_one_sixth hT_ge_one (b := -(1 / 3 : ℝ)) (by norm_num); gcongr
  have h3 : 2 * Real.sqrt (2 * a) * ST ≤ 2 * Real.sqrt 2 * σ * Rbar * (T : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have hsqrta : Real.sqrt (2 * a) = Real.sqrt 2 * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num)]
      dsimp only [a]; rw [stormA_def, Real.sqrt_eq_rpow ((T : ℝ) ^ (-(2 / 3 : ℝ))),
        ← Real.rpow_mul hTpos.le]; norm_num
    calc
      2 * Real.sqrt (2 * a) * ST
        = 2 * Real.sqrt 2 * σ * RT * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
          dsimp only [ST]; rw [stormNoiseScale_def, hsqrta]; ring
      _ ≤ 2 * Real.sqrt 2 * σ * (Rbar * (T : ℝ) ^ (1 / 6 : ℝ)) * (T : ℝ) ^ (-(1 / 3 : ℝ)) := by
          gcongr
      _ = 2 * Real.sqrt 2 * σ * Rbar * ((T : ℝ) ^ (1 / 6 : ℝ) * (T : ℝ) ^ (-(1 / 3 : ℝ))) := by
          ring
      _ = 2 * Real.sqrt 2 * σ * Rbar * (T : ℝ) ^ (-(1 / 6 : ℝ)) := by
          rw [← Real.rpow_add hTpos]; norm_num
  have h4 : 2 * ΛT * η / Real.sqrt a ≤
      2 * (Real.sqrt 3 * ell * Rbar ^ 2 + 2 * g0 + Real.sqrt 2 * σ) *
        (T : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have hη_div : η / Real.sqrt a = (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp only [η, a]; rw [stormEta_def, stormA_def, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hTpos.le, ← Real.rpow_sub hTpos]; norm_num
    calc
      2 * ΛT * η / Real.sqrt a = 2 * ΛT * (η / Real.sqrt a) := by ring
      _ ≤ 2 * ((Real.sqrt 3 * ell * Rbar ^ 2 + 2 * g0 + Real.sqrt 2 * σ) *
            (T : ℝ) ^ (1 / 3 : ℝ)) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hη_div]; gcongr
      _ = 2 * (Real.sqrt 3 * ell * Rbar ^ 2 + 2 * g0 + Real.sqrt 2 * σ) *
            ((T : ℝ) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = 2 * (Real.sqrt 3 * ell * Rbar ^ 2 + 2 * g0 + Real.sqrt 2 * σ) *
            (T : ℝ) ^ (-(1 / 6 : ℝ)) := by rw [← Real.rpow_add hTpos]; norm_num
  have h5 : LT * η / 2 ≤ (g0 / 2 + 3 * ell * Rbar ^ 2 / 4) * (T : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have hLT_le : LT ≤ (g0 + 3 * ell * Rbar ^ 2 / 2) * (T : ℝ) ^ (1 / 3 : ℝ) := by
      have h1T : (1 : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
      have hG0T : g0 ≤ g0 * (T : ℝ) ^ (1 / 3 : ℝ) := le_mul_of_one_le_right hg0 h1T
      have hellRT' : 3 * ell * RT ^ 2 / 2 ≤ (3 * ell * Rbar ^ 2 / 2) * (T : ℝ) ^ (1 / 3 : ℝ) := by
        calc
          3 * ell * RT ^ 2 / 2
            ≤ 3 * ell * (Rbar ^ 2 * (T : ℝ) ^ (1 / 3 : ℝ)) / 2 := by gcongr
          _ = (3 * ell * Rbar ^ 2 / 2) * (T : ℝ) ^ (1 / 3 : ℝ) := by ring
      calc
        LT = g0 + 3 * ell * RT ^ 2 / 2 := stormLocalLip_def _ _ _ _
        _ ≤ g0 * (T : ℝ) ^ (1 / 3 : ℝ) +
              (3 * ell * Rbar ^ 2 / 2) * (T : ℝ) ^ (1 / 3 : ℝ) := by linarith
        _ = (g0 + 3 * ell * Rbar ^ 2 / 2) * (T : ℝ) ^ (1 / 3 : ℝ) := by ring
    calc
      LT * η / 2 ≤ ((g0 + 3 * ell * Rbar ^ 2 / 2) * (T : ℝ) ^ (1 / 3 : ℝ)) *
          (T : ℝ) ^ (-(5 / 6 : ℝ)) / 2 := by dsimp only [η]; rw [stormEta_def]; gcongr
      _ = (g0 / 2 + 3 * ell * Rbar ^ 2 / 4) *
            ((T : ℝ) ^ (1 / 3 : ℝ) * (T : ℝ) ^ (-(5 / 6 : ℝ))) := by ring
      _ = (g0 / 2 + 3 * ell * Rbar ^ 2 / 4) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hTpos]; norm_num
      _ ≤ (g0 / 2 + 3 * ell * Rbar ^ 2 / 4) * (T : ℝ) ^ (-(1 / 6 : ℝ)) := by
          have := rpow_le_neg_one_sixth hT_ge_one (b := -(1 / 2 : ℝ)) (by norm_num); gcongr
  have hconst_le :
      Δ + 2 * σ * vnorm + 2 * Real.sqrt 2 * σ * Rbar +
        2 * (Real.sqrt 3 * ell * Rbar ^ 2 + 2 * g0 + Real.sqrt 2 * σ) +
        (g0 / 2 + 3 * ell * Rbar ^ 2 / 4) ≤ C := by
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrt3_le : Real.sqrt 3 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hV0_le : vnorm ≤ Rbar := by dsimp only [Rbar]; linarith
    have h1_le : (1 : ℝ) ≤ Rbar := by dsimp only [Rbar]; linarith
    have hσ_term : 2 * σ * vnorm + 2 * Real.sqrt 2 * σ * Rbar + 2 * (Real.sqrt 2 * σ) ≤
        8 * (Rbar * σ) := by nlinarith [mul_nonneg hRbar0.le hσ]
    have hG_term : 2 * (2 * g0) + g0 / 2 ≤ 8 * (Rbar * g0) := by nlinarith
    have hell_term : 2 * (Real.sqrt 3 * ell * Rbar ^ 2) + 3 * ell * Rbar ^ 2 / 4 ≤
        8 * (ell * Rbar ^ 2) := by nlinarith [mul_nonneg hell (sq_nonneg Rbar)]
    have h8 : 8 * (1 + Δ + Rbar * (g0 + σ) + ell * Rbar ^ 2) ≤ C := le_max_right 1 _
    linarith
  have hC_rpow : C * (T : ℝ) ^ (-(1 / 6 : ℝ)) ≤ ε := by
    have hbase : (C * ε⁻¹) ^ 6 ≤ (T : ℝ) := by
      calc (C * ε⁻¹) ^ 6 = C ^ 6 * ε⁻¹ ^ 6 := by ring
        _ ≤ (T : ℝ) := Nat.le_ceil _
    have hpow16 : C * ε⁻¹ ≤ (T : ℝ) ^ (1 / 6 : ℝ) := by
      calc C * ε⁻¹ = ((C * ε⁻¹) ^ 6) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_natCast (C * ε⁻¹) 6, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (T : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    calc
      C * (T : ℝ) ^ (-(1 / 6 : ℝ)) = C * ((T : ℝ) ^ (1 / 6 : ℝ))⁻¹ := by
        rw [Real.rpow_neg hTpos.le]
      _ ≤ C * (C * ε⁻¹)⁻¹ := by gcongr
      _ = ε := by field_simp [(zero_lt_one.trans_le hC1).ne', hε0.ne']
  have hpow_nn : 0 ≤ (T : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg hTpos.le _
  have hsum5 :
      Δ / (η * T) + 2 * S0 / (a * T) + 2 * Real.sqrt (2 * a) * ST +
          2 * ΛT * η / Real.sqrt a + LT * η / 2 ≤
        (Δ + 2 * σ * vnorm + 2 * Real.sqrt 2 * σ * Rbar +
          2 * (Real.sqrt 3 * ell * Rbar ^ 2 + 2 * g0 + Real.sqrt 2 * σ) +
          (g0 / 2 + 3 * ell * Rbar ^ 2 / 4)) * (T : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have hlin5 :
        Δ / (η * T) + 2 * S0 / (a * T) + 2 * Real.sqrt (2 * a) * ST +
            2 * ΛT * η / Real.sqrt a + LT * η / 2 ≤
          Δ * (T : ℝ) ^ (-(1 / 6 : ℝ)) + 2 * σ * vnorm * (T : ℝ) ^ (-(1 / 6 : ℝ)) +
            2 * Real.sqrt 2 * σ * Rbar * (T : ℝ) ^ (-(1 / 6 : ℝ)) +
            2 * (Real.sqrt 3 * ell * Rbar ^ 2 + 2 * g0 + Real.sqrt 2 * σ) *
              (T : ℝ) ^ (-(1 / 6 : ℝ)) +
            (g0 / 2 + 3 * ell * Rbar ^ 2 / 4) * (T : ℝ) ^ (-(1 / 6 : ℝ)) :=
      add_le_add (add_le_add (add_le_add (add_le_add (le_of_eq h1) h2) h3) h4) h5
    exact hlin5.trans_eq (by ring)
  exact hsum5.trans ((mul_le_mul_of_nonneg_right hconst_le hpow_nn).trans hC_rpow)

private lemma integrable_prod_of_bound_integral_nonneg {P Ξ : Type*} [MeasurableSpace P]
    [MeasurableSpace Ξ] {μ : Measure P} [IsProbabilityMeasure μ]
    {ν : Measure Ξ} [IsFiniteMeasure ν] {g : P → Ξ → ℝ}
    (hgm : Measurable (Function.uncurry g))
    (hgnn : ∀ p ξ, 0 ≤ g p ξ)
    (hgInt : ∀ p, Integrable (g p) ν)
    {B : ℝ}
    (hgB : ∀ p, ∫ ξ, g p ξ ∂ν ≤ B) :
    Integrable (Function.uncurry g) (μ.prod ν) := by
  rw [integrable_prod_iff hgm.aestronglyMeasurable]
  refine ⟨ae_of_all _ hgInt, ?_⟩
  have haesm : AEStronglyMeasurable (fun p ↦ ∫ ξ, ‖Function.uncurry g (p, ξ)‖ ∂ν) μ :=
    hgm.norm.aestronglyMeasurable.integral_prod_right'
  refine (integrable_const B).mono' haesm (ae_of_all _ fun p ↦ ?_)
  have heq : (fun ξ ↦ ‖Function.uncurry g (p, ξ)‖) = g p := by
    ext ξ
    exact Real.norm_of_nonneg (hgnn p ξ)
  rw [heq, Real.norm_of_nonneg (integral_nonneg (hgnn p))]
  exact hgB p

private lemma storm_integrable_factorStochGrad_past [MeasurableSpace Ξ] (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀]
    {ell σ RT LT : ℝ} (hσ : 0 ≤ σ) (hRT0 : 0 ≤ RT)
    {f : Matrix m n ℝ → ℝ} {gradF : Matrix m n ℝ → Matrix m n ℝ}
    (hf_lip : TauCeti.HasLipschitzGrad ell f gradF)
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (hInt : ∀ W, Integrable (gradStoch W) μ₀)
    (hUnb : ∀ W, ∫ ξ, gradStoch W ξ ∂μ₀ = gradF W)
    (hIntVar : ∀ W, Integrable (fun ξ ↦ ‖gradStoch W ξ - gradF W‖ ^ 2) μ₀)
    (hVar : ∀ W, ∫ ξ, ‖gradStoch W ξ - gradF W‖ ^ 2 ∂μ₀ ≤ σ ^ 2)
    (hG_bd : ∀ V : Matrix (m ⊕ n) r ℝ,
      ‖V‖ ≤ RT → ‖loraGrad (r := r) gradF V‖ ≤ LT * RT + ‖loraGrad (r := r) gradF 0‖)
    {t : ℕ} (Vp : (Fin (t + 1) → Ξ) → Matrix (m ⊕ n) r ℝ)
    (hVp_m : Measurable Vp) (hVp_norm : ∀ p, ‖Vp p‖ ≤ RT) :
    Integrable (fun ω ↦
      ‖factorStochGrad gradStoch (Vp (pastSamples (t + 1) ω)) (ω (t + 1))‖)
      (iidProductMeasure μ₀) := by
  let _ := hf_lip
  let G0 : Matrix (m ⊕ n) r ℝ := loraGrad (r := r) gradF 0
  have hfsg := measurable_uncurry_factorStochGrad_storm (r := r) hMeas
  have hg_meas : Measurable (Function.uncurry fun p ξ ↦
      ‖factorStochGrad gradStoch (Vp p) ξ‖) := by
    change Measurable (fun q : (Fin (t + 1) → Ξ) × Ξ ↦
      ‖Function.uncurry (factorStochGrad gradStoch) (Vp q.1, q.2)‖)
    exact (hfsg.comp ((hVp_m.comp measurable_fst).prodMk measurable_snd)).norm
  have hprod : Integrable (Function.uncurry fun p ξ ↦
      ‖factorStochGrad gradStoch (Vp p) ξ‖)
      ((Measure.pi fun _ : Fin (t + 1) ↦ μ₀).prod μ₀) := by
    refine integrable_prod_of_bound_integral_nonneg
      (g := fun p ξ ↦ ‖factorStochGrad gradStoch (Vp p) ξ‖)
      (B := (LT * RT + ‖G0‖) + σ * RT)
      hg_meas
      (fun _ _ ↦ norm_nonneg _)
      (fun p ↦ (integral_factorStochGrad_eq μ₀ (Vp p) (hInt _) (hUnb _)).1.norm)
      (fun p ↦ ?_)
    have h1 := integral_factorStochGrad_eq μ₀ (Vp p) (hInt _) (hUnb _)
    have hvar_p := (integral_norm_factorStochGrad_sub_sq_le μ₀ (Vp p)
      (hInt _) (hIntVar _) (hVar _)).2
    have hsq_i := (integral_norm_factorStochGrad_sub_sq_le μ₀ (Vp p)
      (hInt _) (hIntVar _) (hVar _)).1
    have hdiff_i : Integrable (fun ξ ↦ ‖factorStochGrad gradStoch (Vp p) ξ -
        loraGrad gradF (Vp p)‖) μ₀ := (h1.1.sub (integrable_const _)).norm
    have hvar_R :
        ∫ ξ, ‖factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p)‖ ^ 2
          ∂μ₀ ≤ (σ * RT) ^ 2 := by
      have hV := hVp_norm p
      have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
      calc
        ∫ ξ, ‖factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p)‖ ^ 2 ∂μ₀
          ≤ σ ^ 2 * ‖Vp p‖ ^ 2 := hvar_p
        _ ≤ σ ^ 2 * RT ^ 2 := by gcongr
        _ = (σ * RT) ^ 2 := by ring
    have hcs1 :
        ∫ ξ, ‖factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p)‖ ∂μ₀ ≤ σ * RT := by
      have hnonneg : 0 ≤ ∫ ξ,
          (‖factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p)‖ ^ 2 -
            2 * (σ * RT) * ‖factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p)‖ +
            (σ * RT) ^ 2) ∂μ₀ :=
        integral_nonneg fun ξ ↦ by
          dsimp only [Pi.zero_apply]
          have := sq_nonneg
            (‖factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p)‖ - σ * RT)
          linarith
      rw [integral_add
          (f := fun ξ ↦ ‖factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p)‖ ^ 2 -
            2 * (σ * RT) * ‖factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p)‖)
          (g := fun _ ↦ (σ * RT) ^ 2)
          (hsq_i.sub (hdiff_i.const_mul _)) (integrable_const _),
        integral_sub
          (f := fun ξ ↦ ‖factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p)‖ ^ 2)
          (g := fun ξ ↦ 2 * (σ * RT) * ‖factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p)‖)
          hsq_i (hdiff_i.const_mul _),
        integral_const_mul, integral_const] at hnonneg
      simp only [probReal_univ, one_smul] at hnonneg
      by_cases hσR : σ * RT = 0
      · have h0' :
            ∫ ξ, ‖factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p)‖ ^ 2 ∂μ₀ = 0 :=
          le_antisymm (by simpa [hσR] using hvar_R) (integral_nonneg fun _ ↦ sq_nonneg _)
        have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_i).1 h0'
        have hae0' : (fun ξ ↦ ‖factorStochGrad gradStoch (Vp p) ξ -
            loraGrad gradF (Vp p)‖) =ᵐ[μ₀] 0 := by
          filter_upwards [hae0] with ξ hξ
          exact sq_eq_zero_iff.1 hξ
        simp [integral_congr_ae hae0', hσR]
      · have hpos' : 0 < σ * RT := lt_of_le_of_ne (mul_nonneg hσ hRT0) (Ne.symm hσR)
        nlinarith
    calc
      ∫ ξ, ‖factorStochGrad gradStoch (Vp p) ξ‖ ∂μ₀
        ≤ ∫ ξ, (‖factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p)‖ +
            ‖loraGrad gradF (Vp p)‖) ∂μ₀ := by
          refine integral_mono h1.1.norm (hdiff_i.add (integrable_const _)) fun ξ ↦ ?_
          simpa using norm_add_le
            (factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p))
            (loraGrad gradF (Vp p))
      _ = (∫ ξ, ‖factorStochGrad gradStoch (Vp p) ξ - loraGrad gradF (Vp p)‖ ∂μ₀) +
            ‖loraGrad gradF (Vp p)‖ := by
          rw [integral_add hdiff_i (integrable_const _), integral_const]
          simp
      _ ≤ σ * RT + (LT * RT + ‖G0‖) := add_le_add hcs1 (hG_bd (Vp p) (hVp_norm p))
      _ = (LT * RT + ‖G0‖) + σ * RT := add_comm _ _
  exact integrable_step_iidProduct μ₀ (t + 1)
    (Φ := fun p ξ ↦ ‖factorStochGrad gradStoch (Vp p) ξ‖) hprod

private lemma storm_integrable_grad_and_error [MeasurableSpace Ξ] (μ₀ : Measure Ξ)
    [IsProbabilityMeasure μ₀]
    {ell σ : ℝ} (hσ : 0 ≤ σ) {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} (hf_lip : TauCeti.HasLipschitzGrad ell f gradF)
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (hInt : ∀ W, Integrable (gradStoch W) μ₀)
    (hUnb : ∀ W, ∫ ξ, gradStoch W ξ ∂μ₀ = gradF W)
    (hIntVar : ∀ W, Integrable (fun ξ ↦ ‖gradStoch W ξ - gradF W‖ ^ 2) μ₀)
    (hVar : ∀ W, ∫ ξ, ‖gradStoch W ξ - gradF W‖ ^ 2 ∂μ₀ ≤ σ ^ 2)
    (V₀ : Matrix (m ⊕ n) r ℝ) {T : ℕ} (hT_ge_one : 1 ≤ T) :
    (∀ t ≤ T,
      Integrable (fun ω ↦ ‖loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖)
        (iidProductMeasure μ₀)) ∧
    (∀ t < T,
      Integrable (fun ω ↦
        ‖stormDirection gradStoch V₀ T ω t -
          loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖) (iidProductMeasure μ₀)) := by
  obtain ⟨RT, hRT_eq⟩ : ∃ x, x = stormRadius ‖V₀‖ T := ⟨_, rfl⟩
  obtain ⟨LT, hLT_eq⟩ : ∃ x, x = stormLocalLip ell ‖gradF 0‖ ‖V₀‖ T := ⟨_, rfl⟩
  have hRT0 : 0 ≤ RT := hRT_eq ▸ stormRadius_nonneg (norm_nonneg V₀) hT_ge_one
  have hLT0 : 0 ≤ LT :=
    hLT_eq ▸ stormLocalLip_nonneg hf_lip.nonneg (norm_nonneg _) (norm_nonneg _) hT_ge_one
  have hcont_grad : Continuous (loraGrad (r := r) gradF) :=
    continuous_loraGrad_storm hf_lip.continuous_grad
  let G0 : Matrix (m ⊕ n) r ℝ := loraGrad (r := r) gradF 0
  have h0 : ‖(0 : Matrix (m ⊕ n) r ℝ)‖ ≤ RT := by simpa using hRT0
  have hLT_val : ‖gradF 0‖ + 3 * ell * RT ^ 2 / 2 = LT := by
    rw [hLT_eq, stormLocalLip_def, ← hRT_eq]
  have hG_bd : ∀ V : Matrix (m ⊕ n) r ℝ, ‖V‖ ≤ RT → ‖loraGrad gradF V‖ ≤ LT * RT + ‖G0‖ := by
    intro V hV
    have hlip := norm_loraGrad_sub_le_on_closedBall hf_lip h0 hV
    rw [sub_zero, hLT_val] at hlip
    have hlip' : ‖loraGrad gradF V - G0‖ ≤ LT * RT :=
      hlip.trans (mul_le_mul_of_nonneg_left hV hLT0)
    have htri := norm_add_le (loraGrad gradF V - G0) G0
    rw [sub_add_cancel] at htri
    linarith
  have hG_int : ∀ t ≤ T,
      Integrable (fun ω ↦ ‖loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖)
        (iidProductMeasure μ₀) := by
    intro t ht
    have hm : AEStronglyMeasurable
        (fun ω ↦ ‖loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖) (iidProductMeasure μ₀) :=
      (hcont_grad.measurable.comp
        (measurable_stormIterate hMeas V₀ T t)).norm.aestronglyMeasurable
    refine (integrable_const (LT * RT + ‖G0‖)).mono' hm (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hG_bd _ (hRT_eq ▸ storm_norm_iterate_le gradStoch V₀ hT_ge_one ω ht)
  have hD_int : ∀ t < T,
      Integrable (fun ω ↦ ‖stormDirection gradStoch V₀ T ω t‖) (iidProductMeasure μ₀) := by
    intro t ht
    induction t with
    | zero =>
      have h0' := (integral_factorStochGrad_eq μ₀ V₀
        (hInt (loraProduct V₀)) (hUnb (loraProduct V₀))).1
      have hstep := integrable_step_iidProduct μ₀ 0
        (Φ := fun _ ξ ↦ ‖factorStochGrad gradStoch V₀ ξ‖)
        (measurePreserving_snd.integrable_comp_of_integrable h0'.norm)
      refine hstep.congr (ae_of_all _ fun ω ↦ ?_)
      simp
    | succ t ih =>
      let Vp0 : (Fin (t + 1) → Ξ) → Matrix (m ⊕ n) r ℝ := fun p ↦
        (stormStatePrefix gradStoch V₀ T t p).1
      let Vp1 : (Fin (t + 1) → Ξ) → Matrix (m ⊕ n) r ℝ := fun p ↦
        let st := stormStatePrefix gradStoch V₀ T t p
        st.1 - (stormEta T / ‖st.2‖) • st.2
      have hVp0_m : Measurable Vp0 :=
        measurable_fst.comp (measurable_stormStatePrefix hMeas V₀ T t)
      have hVp1_m : Measurable Vp1 := by
        have hD := measurable_snd.comp (measurable_stormStatePrefix hMeas V₀ T t)
        exact hVp0_m.sub ((measurable_const.div hD.norm).smul hD)
      have hVp0_norm : ∀ p, ‖Vp0 p‖ ≤ RT := fun p ↦
        hRT_eq ▸ storm_norm_prefix_le gradStoch V₀ hT_ge_one (Nat.le_of_lt (Nat.lt_of_succ_lt ht)) p
      have hVp1_norm : ∀ p, ‖Vp1 p‖ ≤ RT := fun p ↦ by
        let ω : ℕ → Ξ := fun k ↦ if hk : k < t + 1 then p ⟨k, hk⟩ else p ⟨0, Nat.zero_lt_succ t⟩
        have hp : pastSamples (t + 1) ω = p := by
          ext ⟨k, hk⟩
          simp only [pastSamples_apply, ω, hk, ↓reduceDIte]
        have hst : Vp1 p = stormIterate gradStoch V₀ T ω (t + 1) := by
          rw [stormIterate_succ, stormIterate_def, stormDirection_def, stormState_eq_prefix, hp]
        rw [hst]
        exact hRT_eq ▸ storm_norm_iterate_le gradStoch V₀ hT_ge_one ω (Nat.le_of_lt ht)
      have hG_t_int :
          Integrable (fun ω ↦
            ‖factorStochGrad gradStoch (stormIterate gradStoch V₀ T ω t) (ω (t + 1))‖)
            (iidProductMeasure μ₀) := by
        refine (storm_integrable_factorStochGrad_past μ₀ hσ hRT0 hf_lip hMeas hInt hUnb
          hIntVar hVar hG_bd Vp0 hVp0_m hVp0_norm).congr (ae_of_all _ fun ω ↦ ?_)
        have h0eq : Vp0 (pastSamples (t + 1) ω) = stormIterate gradStoch V₀ T ω t := by
          simp [Vp0, stormIterate_def, stormState_eq_prefix]
        dsimp only
        rw [h0eq]
      have hG_t1_int :
          Integrable (fun ω ↦
            ‖factorStochGrad gradStoch (stormIterate gradStoch V₀ T ω (t + 1)) (ω (t + 1))‖)
            (iidProductMeasure μ₀) := by
        refine (storm_integrable_factorStochGrad_past μ₀ hσ hRT0 hf_lip hMeas hInt hUnb
          hIntVar hVar hG_bd Vp1 hVp1_m hVp1_norm).congr (ae_of_all _ fun ω ↦ ?_)
        have h1eq : Vp1 (pastSamples (t + 1) ω) = stormIterate gradStoch V₀ T ω (t + 1) := by
          rw [stormIterate_succ, stormIterate_def, stormDirection_def, stormState_eq_prefix]
        dsimp only
        rw [h1eq]
      have hdom : ∀ ω,
          ‖stormDirection gradStoch V₀ T ω (t + 1)‖ ≤
            ‖factorStochGrad gradStoch (stormIterate gradStoch V₀ T ω (t + 1)) (ω (t + 1))‖ +
              (1 - stormA T) * (‖stormDirection gradStoch V₀ T ω t‖ +
                ‖factorStochGrad gradStoch (stormIterate gradStoch V₀ T ω t) (ω (t + 1))‖) := by
        intro ω
        rw [stormDirection_succ]
        have htri1 := norm_add_le
          (factorStochGrad gradStoch (stormIterate gradStoch V₀ T ω (t + 1)) (ω (t + 1)))
          ((1 - stormA T) • (stormDirection gradStoch V₀ T ω t -
            factorStochGrad gradStoch (stormIterate gradStoch V₀ T ω t) (ω (t + 1))))
        have htri2 := norm_sub_le (stormDirection gradStoch V₀ T ω t)
          (factorStochGrad gradStoch (stormIterate gradStoch V₀ T ω t) (ω (t + 1)))
        rw [norm_smul, Real.norm_of_nonneg (one_sub_stormA_nonneg hT_ge_one)] at htri1
        nlinarith [one_sub_stormA_nonneg hT_ge_one]
      have hbound_int := hG_t1_int.add
        (((ih (Nat.lt_of_succ_lt ht)).add hG_t_int).const_mul (1 - stormA T))
      refine hbound_int.mono'
        ((measurable_stormDirection hMeas V₀ T (t + 1)).norm.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hdom ω
  refine ⟨hG_int, fun t ht ↦ ?_⟩
  have hm : AEStronglyMeasurable
      (fun ω ↦ ‖stormDirection gradStoch V₀ T ω t -
        loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖) (iidProductMeasure μ₀) :=
    ((measurable_stormDirection hMeas V₀ T t).sub
      (hcont_grad.measurable.comp
        (measurable_stormIterate hMeas V₀ T t))).norm.aestronglyMeasurable
  refine ((hD_int t ht).add (hG_int t (Nat.le_of_lt ht))).mono' hm (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_sub_le _ _

/-- Theorem 5.2 (`thm:variance-reduced`, `\eqref{eq:variance-reduced-complexity}`): under lower
boundedness, finite variance `σ^2`, and mean-square smoothness `ℓ`, for any `ε ∈ (0, 1]`,
running Algorithm 3 (`alg:lora-storm`) with horizon
`T = stormComplexity ℓ (loraObj f V₀ - f_star) ‖V₀‖ ‖gradF 0‖ σ ε` satisfies `1 ≤ T`, uses
`stormOracleCalls T = 2 T - 1` stochastic-oracle calls, and achieves
`𝔼_{I, ξ}[‖∇ J(V_I)‖_F] ≤ ε`. -/
theorem storm_convergence [MeasurableSpace Ξ] (μ₀ : Measure Ξ) [IsProbabilityMeasure μ₀]
    {ell f_star σ ε : ℝ} (hell : 0 ≤ ell) (hσ : 0 ≤ σ) {f : Matrix m n ℝ → ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ}
    (hf_fderiv : ∀ W : Matrix m n ℝ, HasFDerivAt f (frobDualCLM (gradF W)) W)
    (hlb : ∀ W, f_star ≤ f W)
    {gradStoch : Matrix m n ℝ → Ξ → Matrix m n ℝ}
    (hMeas : Measurable (Function.uncurry gradStoch))
    (hInt : ∀ W, Integrable (gradStoch W) μ₀)
    (hUnb : ∀ W, ∫ ξ, gradStoch W ξ ∂μ₀ = gradF W)
    (hIntVar : ∀ W, Integrable (fun ξ ↦ ‖gradStoch W ξ - gradF W‖ ^ 2) μ₀)
    (hVar : ∀ W, ∫ ξ, ‖gradStoch W ξ - gradF W‖ ^ 2 ∂μ₀ ≤ σ ^ 2)
    (hIntMss : ∀ W W', Integrable (fun ξ ↦ ‖gradStoch W ξ - gradStoch W' ξ‖ ^ 2) μ₀)
    (hMss : ∀ W W',
      ∫ ξ, ‖gradStoch W ξ - gradStoch W' ξ‖ ^ 2 ∂μ₀ ≤ ell ^ 2 * ‖W - W'‖ ^ 2)
    (V₀ : Matrix (m ⊕ n) r ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let T := stormComplexity ell (loraObj f V₀ - f_star) ‖V₀‖ ‖gradF 0‖ σ ε
    1 ≤ T ∧ stormOracleCalls T = 2 * T - 1 ∧
      ∀ [NeZero T],
        ∫ p, ‖loraGrad gradF (stormIterate gradStoch V₀ T p.2 p.1)‖
          ∂uniformIterateMeasure μ₀ T ≤ ε := by
  intro T
  set Δ := loraObj f V₀ - f_star
  have hΔ : 0 ≤ Δ := by
    have h0 := hlb (loraProduct V₀)
    change f_star ≤ loraObj f V₀ at h0
    dsimp only [Δ]; linarith
  obtain ⟨hT_ge_one, hscalar⟩ := storm_complexity_rpow_bound hell hΔ (norm_nonneg V₀)
    (norm_nonneg (gradF 0)) hσ hε0 hε1
  refine ⟨hT_ge_one, rfl, ?_⟩
  intro _
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (Nat.succ_le_iff.1 hT_ge_one)
  have hf_lip : TauCeti.HasLipschitzGrad ell f gradF := by
    refine ⟨hell, fun W ↦ ?_, fun W W' ↦ norm_grad_sub_le_of_mss μ₀ hell (hInt W) (hInt W')
      (hUnb W) (hUnb W') (hIntMss W W') (hMss W W')⟩
    have h1 := hasFDerivAt_iff_isLittleO.1 (hf_fderiv W)
    refine (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix m n ℝ) _
      Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ f ((innerSL ℝ) (gradF W)) W).2 ?_
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Asymptotics.isLittleO_iff.1 h1 hc] with W' hW'
    simp only [innerSL_apply_apply]
    exact hW'
  set a := stormA T
  set η := stormEta T
  set RT := stormRadius ‖V₀‖ T
  set ST := stormNoiseScale σ ‖V₀‖ T
  set S0 := stormInitNoise σ ‖V₀‖
  set ΛT := stormMssLip ell ‖gradF 0‖ σ ‖V₀‖ T
  set LT := stormLocalLip ell ‖gradF 0‖ ‖V₀‖ T
  have ha0 : 0 < a := stormA_pos hT_ge_one
  have hη0 : 0 < η := stormEta_pos hT_ge_one
  have hLT0 : 0 ≤ LT := stormLocalLip_nonneg hell (norm_nonneg _) (norm_nonneg _) hT_ge_one
  obtain ⟨hG_int, hE_int⟩ := storm_integrable_grad_and_error μ₀ hσ hf_lip hMeas hInt hUnb
    hIntVar hVar V₀ hT_ge_one
  have hstep_desc : ∀ ω, ∀ t < T,
      loraObj f (stormIterate gradStoch V₀ T ω (t + 1)) ≤
        loraObj f (stormIterate gradStoch V₀ T ω t) -
          η * ‖loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖ +
          2 * η *
            ‖stormDirection gradStoch V₀ T ω t -
              loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖ +
          LT * η ^ 2 / 2 := by
    intro ω t ht
    set Vt := stormIterate gradStoch V₀ T ω t
    set Vt1 := stormIterate gradStoch V₀ T ω (t + 1)
    set Gt := loraGrad gradF Vt
    set Dt := stormDirection gradStoch V₀ T ω t
    set Et := Dt - Gt
    have hVt := storm_norm_iterate_le gradStoch V₀ hT_ge_one ω (Nat.le_of_lt ht)
    have hVt1 := storm_norm_iterate_le gradStoch V₀ hT_ge_one ω (Nat.succ_le_of_lt ht)
    have hquad : loraObj f Vt1 ≤ loraObj f Vt + ⟪Gt, Vt1 - Vt⟫_ℝ + LT / 2 * ‖Vt1 - Vt‖ ^ 2 :=
      loraObj_le_add_inner_add_div_norm_sq_on_closedBall hf_lip hVt hVt1
    have hstep_norm := storm_step_norm_le gradStoch V₀ hT_ge_one ω t
    have hquad_term : LT / 2 * ‖Vt1 - Vt‖ ^ 2 ≤ LT * η ^ 2 / 2 := by
      calc
        LT / 2 * ‖Vt1 - Vt‖ ^ 2 ≤ LT / 2 * η ^ 2 := by gcongr
        _ = LT * η ^ 2 / 2 := by ring
    have hlin : ⟪Gt, Vt1 - Vt⟫_ℝ ≤ -η * ‖Gt‖ + 2 * η * ‖Et‖ := by
      by_cases hD : Dt = 0
      · have hVt1_eq : Vt1 = Vt := by simp [Vt1, Vt, stormIterate_succ, Dt, hD]
        have hEt_eq : ‖Et‖ = ‖Gt‖ := by simp [Et, hD]
        rw [hVt1_eq, sub_self, inner_zero_right, hEt_eq]
        nlinarith [norm_nonneg Gt]
      · have hDpos : 0 < ‖Dt‖ := norm_pos_iff.2 hD
        have hdiff : Vt1 - Vt = (-(η / ‖Dt‖)) • Dt := by
          simp [Vt1, Vt, stormIterate_succ, Dt, η, neg_smul]
        have hinner1 : ⟪Gt, Vt1 - Vt⟫_ℝ = -(η / ‖Dt‖) * ⟪Gt, Dt⟫_ℝ := by
          rw [hdiff, real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial,
            real_inner_comm]
        have hGt_eq : Gt = Dt - Et := by
          dsimp only [Et]
          abel
        have hinner2 : ⟪Gt, Dt⟫_ℝ = ‖Dt‖ ^ 2 - ⟪Et, Dt⟫_ℝ := by
          rw [hGt_eq, inner_sub_left, real_inner_self_eq_norm_sq]
        have hcs : ⟪Et, Dt⟫_ℝ ≤ ‖Et‖ * ‖Dt‖ := real_inner_le_norm Et Dt
        have htri : ‖Gt‖ ≤ ‖Dt‖ + ‖Et‖ := by
          rw [hGt_eq]
          exact norm_sub_le Dt Et
        have halign : ‖Gt‖ - 2 * ‖Et‖ ≤ ⟪Gt, Dt⟫_ℝ / ‖Dt‖ := by
          rw [le_div_iff₀ hDpos]
          have h1 : (‖Gt‖ - 2 * ‖Et‖) * ‖Dt‖ ≤ (‖Dt‖ - ‖Et‖) * ‖Dt‖ :=
            mul_le_mul_of_nonneg_right (by linarith) hDpos.le
          have h2 : (‖Dt‖ - ‖Et‖) * ‖Dt‖ = ‖Dt‖ ^ 2 - ‖Et‖ * ‖Dt‖ := by ring
          linarith
        calc
          ⟪Gt, Vt1 - Vt⟫_ℝ = -η * (⟪Gt, Dt⟫_ℝ / ‖Dt‖) := by
            rw [hinner1]
            ring
          _ ≤ -η * (‖Gt‖ - 2 * ‖Et‖) := by nlinarith
          _ = -η * ‖Gt‖ + 2 * η * ‖Et‖ := by ring
    linarith
  have htele_sum :
      η * ∑ t ∈ range T,
          ∫ ω, ‖loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖ ∂iidProductMeasure μ₀ ≤
        Δ +
          2 * η * ∑ t ∈ range T,
            ∫ ω,
              ‖stormDirection gradStoch V₀ T ω t -
                loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖ ∂iidProductMeasure μ₀ +
          (T : ℝ) * (LT * η ^ 2 / 2) := by
    have hpt_bd : ∀ ω,
        η * ∑ t ∈ range T, ‖loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖ ≤
          Δ +
            2 * η * ∑ t ∈ range T,
              ‖stormDirection gradStoch V₀ T ω t -
                loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖ +
            (T : ℝ) * (LT * η ^ 2 / 2) := by
      intro ω
      have hsum_desc := sum_le_sum fun t ht ↦ hstep_desc ω t (mem_range.1 ht)
      have htel :
          ∑ t ∈ range T,
              (loraObj f (stormIterate gradStoch V₀ T ω (t + 1)) -
                loraObj f (stormIterate gradStoch V₀ T ω t)) =
            loraObj f (stormIterate gradStoch V₀ T ω T) - loraObj f V₀ := by
        simpa [stormIterate_zero] using
          sum_range_sub (fun t ↦ loraObj f (stormIterate gradStoch V₀ T ω t)) T
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
        ← mul_sum] at hsum_desc
      rw [sum_sub_distrib] at htel
      have hlow : f_star ≤ loraObj f (stormIterate gradStoch V₀ T ω T) := hlb (loraProduct _)
      dsimp only [Δ]
      linarith
    have hG_sum_int := integrable_finsetSum (range T) fun t ht ↦
      hG_int t (Nat.le_of_lt (mem_range.1 ht))
    have hE_sum_int := integrable_finsetSum (range T) fun t ht ↦ hE_int t (mem_range.1 ht)
    have hint_mono := integral_mono (hG_sum_int.const_mul η)
      (((integrable_const Δ).add (hE_sum_int.const_mul (2 * η))).add
        (integrable_const ((T : ℝ) * (LT * η ^ 2 / 2)))) hpt_bd
    simp only [Pi.add_apply] at hint_mono
    rw [integral_const_mul,
      integral_finsetSum (range T) fun t ht ↦ hG_int t (Nat.le_of_lt (mem_range.1 ht)),
      integral_add (f := fun ω ↦ Δ + 2 * η * ∑ t ∈ range T,
          ‖stormDirection gradStoch V₀ T ω t -
            loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖)
        (g := fun _ ↦ (T : ℝ) * (LT * η ^ 2 / 2))
        ((integrable_const Δ).add (hE_sum_int.const_mul (2 * η)))
        (integrable_const ((T : ℝ) * (LT * η ^ 2 / 2))),
      integral_add (f := fun _ ↦ Δ) (g := fun ω ↦ 2 * η * ∑ t ∈ range T,
          ‖stormDirection gradStoch V₀ T ω t -
            loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖)
        (integrable_const Δ) (hE_sum_int.const_mul (2 * η)),
      integral_const_mul,
      integral_finsetSum (range T) fun t ht ↦ hE_int t (mem_range.1 ht),
      integral_const, integral_const] at hint_mono
    simp only [probReal_univ, one_smul] at hint_mono
    exact hint_mono
  have htrack := storm_tracking μ₀ hell hσ hMeas hInt hUnb hIntVar hVar hIntMss hMss V₀ hT_ge_one
  have hmain_bound :
      (1 / (T : ℝ)) *
          ∑ t ∈ range T,
            ∫ ω, ‖loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖ ∂iidProductMeasure μ₀ ≤
        Δ / (η * T) + 2 * S0 / (a * T) + 2 * Real.sqrt (2 * a) * ST +
          2 * ΛT * η / Real.sqrt a + LT * η / 2 := by
    set SG := ∑ t ∈ range T,
      ∫ ω, ‖loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖ ∂iidProductMeasure μ₀
    set SE := ∑ t ∈ range T,
      ∫ ω, ‖stormDirection gradStoch V₀ T ω t -
        loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖ ∂iidProductMeasure μ₀
    have h1 : (1 / (T : ℝ)) * SG = (η * T)⁻¹ * (η * SG) := by field_simp [hTpos.ne', hη0.ne']
    have h2 := mul_le_mul_of_nonneg_left htele_sum (by positivity : 0 ≤ (η * T)⁻¹)
    have h3 : (η * T)⁻¹ * (Δ + 2 * η * SE + (T : ℝ) * (LT * η ^ 2 / 2)) =
        Δ / (η * T) + 2 * ((1 / (T : ℝ)) * SE) + LT * η / 2 := by field_simp [hTpos.ne', hη0.ne']
    have h4 : 2 * ((1 / (T : ℝ)) * SE) ≤
        2 * (S0 / (a * T) + Real.sqrt (2 * a) * ST + ΛT * η / Real.sqrt a) :=
      mul_le_mul_of_nonneg_left htrack (by norm_num)
    have h5 : 2 * (S0 / (a * T) + Real.sqrt (2 * a) * ST + ΛT * η / Real.sqrt a) =
        2 * S0 / (a * T) + 2 * Real.sqrt (2 * a) * ST + 2 * ΛT * η / Real.sqrt a := by ring
    linarith
  have hunif := integral_uniformIterateMeasure μ₀ T
    (g := fun (i : Fin T) ω ↦ ‖loraGrad gradF (stormIterate gradStoch V₀ T ω i.1)‖)
    (fun i ↦ hG_int i.1 (Nat.le_of_lt i.2))
  have hsum_fin :
      (∑ i : Fin T,
        ∫ ω, ‖loraGrad gradF (stormIterate gradStoch V₀ T ω i.1)‖ ∂iidProductMeasure μ₀) =
      ∑ t ∈ range T,
        ∫ ω, ‖loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖ ∂iidProductMeasure μ₀ :=
    Fin.sum_univ_eq_sum_range
      (fun t : ℕ ↦
        ∫ ω, ‖loraGrad gradF (stormIterate gradStoch V₀ T ω t)‖ ∂iidProductMeasure μ₀) T
  rw [hunif, hsum_fin]
  exact hmain_bound.trans hscalar

end Convergence


end Papers.arxiv_2607_21975

end
