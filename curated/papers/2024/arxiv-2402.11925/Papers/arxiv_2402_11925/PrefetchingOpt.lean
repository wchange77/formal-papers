module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujin Kook, Won-Yong Shin, Seong-Lyun Kim,
   Seung-Woo Ko, "Energy-Efficient Edge Learning via Joint Data Deepening-and-Prefetching",
   arXiv:2402.11925 (v1), https://arxiv.org/abs/2402.11925. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Distributions.BinomialMoments
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2402_11925.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field

/-!
# Optimal Two-Stage Data Prefetching Policy and KKT Analysis

This module formalizes the two-stage stochastic data-prefetching problem, its binomial-moment
convex upper-bound relaxation, Karush-Kuhn-Tucker (KKT) optimality system, closed-form interior
and boundary-clamped solutions, and parameter sensitivity asymptotics (`arXiv:2402.11925v1`):

1. **Two-stage stochastic energy**: `prefetchEnergy`, `invChannelMean`, product factorization
   `expectedRemainingOffloadEnergy_eq`, `stochasticPrefetchObj`, and relaxation bound
   `stochasticPrefetchObj_le_upperBoundPrefetchObj` to `upperBoundPrefetchObj`.
2. **Convexity and KKT**: `upperBoundPrefetchDeriv`, `strictConvexOn_upperBoundPrefetchObj`,
   `prefetchLagrangian`, `SatisfiesPrefetchKKT`, and `isMinOn_and_unique_of_satisfiesPrefetchKKT`.
3. **Closed-form and clamped minimizers**: `prefetchRatioParam`, `prop1PrefetchFormula`,
   `prop1PrefetchFormula_le_iff`, `isMinOn_prop1PrefetchFormula`, `optimalPrefetch`
   (`isMinOn_optimalPrefetch`), and `errata_prop1_boundary_overflow_witness`.
4. **Sensitivity and asymptotics**: strict monotonicity and `0⁺` / `+∞` limits.

## Source correspondence and errata

- `arXiv:2402.11925v1`, `section:optimal_data_prefetching` (`EQ :energy(p_k)`, `EQ : energy(n_k)`,
  `problem:overall`, `Problem:upper bound`, `proposition 1`, `eq:Optimal_sol`) and `appendix1`.
- **Errata**: (1) `prop1PrefetchFormula ≤ s_k` iff
  `prefetchRatioParam * ρ_k ^ (1 / (ℓ - 1)) * (ℓ / 2) ≤ s_k` (`prop1PrefetchFormula_le_iff`),
  violated at `errata_prop1_boundary_overflow_witness` where `optimalPrefetch = s_k` (`η > 0`);
  (2) as `τ → +∞` (`ρ_k > 0`), `prop1PrefetchFormula → s_k + ℓ / (2 ρ_k)`, its zero-shift
  approximation converges to `s_k` (`> s_k ρ_k` for `0 < ρ_k < 1`), and `optimalPrefetch → s_k`.
-/

public section

namespace Papers.arxiv_2402_11925

open MeasureTheory Filter ProbabilityTheory
open scoped unitInterval Topology

/-! ### 1. Two-Stage Stochastic Prefetching Formulation and Moment Relaxation -/

/-- Stage-1 wireless energy to prefetch `p` elements of `α` bits over duration `τ` and gain `h`. -/
noncomputable def prefetchEnergy (lam α h τ ℓ p : ℝ) : ℝ := offloadEnergy lam (α * p) τ h ℓ
theorem prefetchEnergy_def (lam α h τ ℓ p : ℝ) :
    prefetchEnergy lam α h τ ℓ p = offloadEnergy lam (α * p) τ h ℓ := by rfl
@[simp] theorem prefetchEnergy_zero {lam α h τ ℓ : ℝ} (hℓ : 0 < ℓ) :
    prefetchEnergy lam α h τ ℓ 0 = 0 := by
  rw [prefetchEnergy_def, mul_zero, offloadEnergy_zero_bits hℓ]
/-- Factored monomial form `(λ α^ℓ / (h τ^{ℓ - 1})) p^ℓ` of Stage-1 prefetching energy. -/
theorem prefetchEnergy_eq {lam α h τ ℓ p : ℝ} (hα : 0 ≤ α) (hp : 0 ≤ p) :
    prefetchEnergy lam α h τ ℓ p = lam * α ^ ℓ / (h * τ ^ (ℓ - 1)) * p ^ ℓ := by
  rw [prefetchEnergy_def, offloadEnergy_mul_bits lam hα hp τ h ℓ]

/-- Expected inverse channel gain `𝔼[h⁻¹]` under a channel-gain measure `μh` on `ℝ`. -/
noncomputable def invChannelMean (μh : Measure ℝ) : ℝ := ∫ h, h⁻¹ ∂μh
theorem invChannelMean_def (μh : Measure ℝ) : invChannelMean μh = ∫ h, h⁻¹ ∂μh := by rfl
/-- Nonnegativity of `invChannelMean μh` under almost everywhere nonnegative channel gains. -/
theorem invChannelMean_nonneg {μh : Measure ℝ} (hh : ∀ᵐ h ∂μh, 0 ≤ h) :
    0 ≤ invChannelMean μh := by
  rw [invChannelMean_def]; refine integral_nonneg_of_ae ?_
  filter_upwards [hh] with h hnonneg using inv_nonneg.mpr hnonneg
/-- Positivity of `invChannelMean μh` for a probability law on `(0, ∞)` with integrable `h⁻¹`. -/
theorem invChannelMean_pos {μh : Measure ℝ} [IsProbabilityMeasure μh]
    (hh : ∀ᵐ h ∂μh, 0 < h) (hint : Integrable (fun h : ℝ ↦ h⁻¹) μh) :
    0 < invChannelMean μh := by
  rw [invChannelMean_def, integral_pos_iff_support_of_nonneg_ae]
  · have hc : μh (Function.support fun h : ℝ ↦ h⁻¹)ᶜ = 0 := ae_iff.mp <| by
      filter_upwards [hh] with h hpos using Function.mem_support.mpr (inv_ne_zero hpos.ne')
    have huniv := measure_univ_le_add_compl (μ := μh) (s := Function.support fun h : ℝ ↦ h⁻¹)
    rw [measure_univ, hc, add_zero] at huniv; exact zero_lt_one.trans_le huniv
  · filter_upwards [hh] with h hpos using inv_nonneg.mpr hpos.le
  · exact hint

/-- Product-measure factorization of expected Stage-2 offloading energy on `Bin(s - p, ρ) × μh`. -/
theorem expectedRemainingOffloadEnergy_eq {lam α t : ℝ} {ℓ s p : ℕ} {ρ : unitInterval}
    {μh : Measure ℝ} [SFinite μh] (hlam : 0 ≤ lam) (hα : 0 ≤ α) (ht : 0 < t) (hℓ : 1 ≤ ℓ)
    (hp : p ≤ s) (hint : Integrable (fun h : ℝ ↦ h⁻¹) μh) (hh : ∀ᵐ h ∂μh, 0 < h) :
    Integrable (fun z : ℕ × ℝ ↦ offloadEnergy lam (α * (z.1 : ℝ)) t z.2 (ℓ : ℝ))
        ((binomial (s - p) ρ).prod μh) ∧
      0 ≤ ∫ z : ℕ × ℝ, offloadEnergy lam (α * (z.1 : ℝ)) t z.2 (ℓ : ℝ)
        ∂((binomial (s - p) ρ).prod μh) ∧ (s - p : ℕ) + p = s ∧
      ∫ z : ℕ × ℝ, offloadEnergy lam (α * (z.1 : ℝ)) t z.2 (ℓ : ℝ)
        ∂((binomial (s - p) ρ).prod μh) = lam * (invChannelMean μh * α ^ ℓ / t ^ (ℓ - 1)) *
          ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ) := by
  have hsub : ((ℓ : ℝ) - 1) = ((ℓ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hℓ, Nat.cast_one]
  let c : ℝ := lam * α ^ ℓ / t ^ (ℓ - 1)
  have hfac (z : ℕ × ℝ) :
      offloadEnergy lam (α * (z.1 : ℝ)) t z.2 (ℓ : ℝ) = ((z.1 : ℝ) ^ ℓ) * (c * z.2⁻¹) := by
    rw [offloadEnergy_mul_bits lam hα (Nat.cast_nonneg z.1) t z.2 (ℓ : ℝ),
      Real.rpow_natCast, Real.rpow_natCast, hsub, Real.rpow_natCast]; dsimp only [c]; ring
  have hint_main : Integrable (fun z : ℕ × ℝ ↦ offloadEnergy lam (α * (z.1 : ℝ)) t z.2 (ℓ : ℝ))
      ((binomial (s - p) ρ).prod μh) :=
    ((integrable_binomial fun n : ℕ ↦ (n : ℝ) ^ ℓ).mul_prod (hint.const_mul c)).congr
      (ae_of_all _ fun z ↦ (hfac z).symm)
  have heq : ∫ z : ℕ × ℝ, offloadEnergy lam (α * (z.1 : ℝ)) t z.2 (ℓ : ℝ)
        ∂((binomial (s - p) ρ).prod μh) = lam * (invChannelMean μh * α ^ ℓ / t ^ (ℓ - 1)) *
        ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ) := by
    simp_rw [hfac]; rw [integral_prod_mul (fun n : ℕ ↦ (n : ℝ) ^ ℓ) (fun h : ℝ ↦ c * h⁻¹),
      integral_const_mul, ← invChannelMean_def]; dsimp only [c]; ring
  have hinv := invChannelMean_nonneg (by filter_upwards [hh] with h hpos using hpos.le)
  have hmom : 0 ≤ ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ) :=
    integral_nonneg fun n ↦ pow_nonneg (Nat.cast_nonneg n) ℓ
  have ht_nn : 0 ≤ t ^ (ℓ - 1) := pow_nonneg ht.le (ℓ - 1)
  exact ⟨hint_main, by rw [heq]; positivity, Nat.sub_add_cancel hp, heq⟩

/-- Exact two-stage stochastic prefetching objective for `p` prefetched and `Bin(s - p, ρ)`
remaining samples. -/
noncomputable def stochasticPrefetchObj (lam α h ν τ t : ℝ) (ℓ s : ℕ) (ρ : unitInterval)
    (p : ℕ) : ℝ := lam * α ^ ℓ / (h * τ ^ (ℓ - 1)) * (p : ℝ) ^ ℓ +
  lam * (ν * α ^ ℓ / t ^ (ℓ - 1)) * ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ)
theorem stochasticPrefetchObj_def (lam α h ν τ t : ℝ) (ℓ s : ℕ) (ρ : unitInterval) (p : ℕ) :
    stochasticPrefetchObj lam α h ν τ t ℓ s ρ p = lam * α ^ ℓ / (h * τ ^ (ℓ - 1)) * (p : ℝ) ^ ℓ +
      lam * (ν * α ^ ℓ / t ^ (ℓ - 1)) * ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ) := by rfl
/-- Normalized continuous upper-bound prefetching objective via `((s - p) ρ + ℓ / 2)^ℓ`. -/
noncomputable def upperBoundPrefetchObj (h ν τ t ℓ s ρ p : ℝ) : ℝ :=
  p ^ ℓ / (h * τ ^ (ℓ - 1)) + ν / t ^ (ℓ - 1) * ((s - p) * ρ + ℓ / 2) ^ ℓ
theorem upperBoundPrefetchObj_def (h ν τ t ℓ s ρ p : ℝ) :
    upperBoundPrefetchObj h ν τ t ℓ s ρ p =
      p ^ ℓ / (h * τ ^ (ℓ - 1)) + ν / t ^ (ℓ - 1) * ((s - p) * ρ + ℓ / 2) ^ ℓ := by rfl
/-- Moment-relaxation bound from `stochasticPrefetchObj` to `upperBoundPrefetchObj`. -/
theorem stochasticPrefetchObj_le_upperBoundPrefetchObj {lam α h ν τ t : ℝ} {ℓ s p : ℕ}
    {ρ : unitInterval} (hlam : 0 ≤ lam) (hα : 0 ≤ α) (hh : 0 < h) (hν : 0 ≤ ν) (hτ : 0 < τ)
    (ht : 0 < t) (hℓ : 1 ≤ ℓ) (hp : p ≤ s) :
    0 ≤ stochasticPrefetchObj lam α h ν τ t ℓ s ρ p ∧
      stochasticPrefetchObj lam α h ν τ t ℓ s ρ p ≤
        lam * α ^ ℓ * upperBoundPrefetchObj h ν τ t (ℓ : ℝ) (s : ℝ) (ρ : ℝ) (p : ℝ) := by
  have hmom : 0 ≤ ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ) :=
    integral_nonneg fun n ↦ pow_nonneg (Nat.cast_nonneg n) ℓ
  have hτ_nn := pow_nonneg hτ.le (ℓ - 1); have ht_nn := pow_nonneg ht.le (ℓ - 1)
  have hc : 0 ≤ lam * (ν * α ^ ℓ / t ^ (ℓ - 1)) := by positivity
  refine ⟨by rw [stochasticPrefetchObj_def]; positivity, ?_⟩
  rw [stochasticPrefetchObj_def, upperBoundPrefetchObj_def]
  have hsub_ℓ : ((ℓ : ℝ) - 1) = ((ℓ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hℓ, Nat.cast_one]
  have hahle := integral_pow_binomial_le_add_half_pow (s - p) ρ ℓ
  rw [Nat.cast_sub hp] at hahle; simp only [Real.rpow_natCast, hsub_ℓ]
  linarith [mul_le_mul_of_nonneg_left hahle hc,
    show lam * α ^ ℓ * ((p : ℝ) ^ ℓ / (h * τ ^ (ℓ - 1)) +
        ν / t ^ (ℓ - 1) * (((s : ℝ) - (p : ℝ)) * (ρ : ℝ) + (ℓ : ℝ) / 2) ^ ℓ) =
      lam * α ^ ℓ / (h * τ ^ (ℓ - 1)) * (p : ℝ) ^ ℓ + lam * (ν * α ^ ℓ / t ^ (ℓ - 1)) *
        (((s : ℝ) - (p : ℝ)) * (ρ : ℝ) + (ℓ : ℝ) / 2) ^ ℓ by ring]

/-! ### 2. Strict Convexity, Derivative, and KKT Optimality System -/

/-- Derivative of `upperBoundPrefetchObj h ν τ t ℓ s ρ` with respect to `p`. -/
noncomputable def upperBoundPrefetchDeriv (h ν τ t ℓ s ρ p : ℝ) : ℝ :=
  ℓ * p ^ (ℓ - 1) / (h * τ ^ (ℓ - 1)) - ℓ * ν * ρ / t ^ (ℓ - 1) * ((s - p) * ρ + ℓ / 2) ^ (ℓ - 1)
theorem upperBoundPrefetchDeriv_def (h ν τ t ℓ s ρ p : ℝ) :
    upperBoundPrefetchDeriv h ν τ t ℓ s ρ p = ℓ * p ^ (ℓ - 1) / (h * τ ^ (ℓ - 1)) -
      ℓ * ν * ρ / t ^ (ℓ - 1) * ((s - p) * ρ + ℓ / 2) ^ (ℓ - 1) := by rfl

/-- For `1 < ℓ` and `p : ℝ`, `upperBoundPrefetchObj` has derivative `upperBoundPrefetchDeriv`. -/
theorem hasDerivAt_upperBoundPrefetchObj {h ν τ t ℓ s ρ : ℝ} (hℓ : 1 < ℓ) (p : ℝ) :
    HasDerivAt (upperBoundPrefetchObj h ν τ t ℓ s ρ)
      (upperBoundPrefetchDeriv h ν τ t ℓ s ρ p) p := by
  have h1 :=
    (Real.hasDerivAt_rpow_const (x := p) (p := ℓ) (Or.inr hℓ.le)).div_const (h * τ ^ (ℓ - 1))
  have haff : HasDerivAt (fun x : ℝ ↦ (s - x) * ρ + ℓ / 2) (-ρ) p := by
    simpa only [neg_one_mul, add_zero] using
      (((hasDerivAt_id' p).const_sub s).mul_const ρ).add_const (ℓ / 2)
  have h2 := ((Real.hasDerivAt_rpow_const (Or.inr hℓ.le)).comp p haff).const_mul (ν / t ^ (ℓ - 1))
  rw [show upperBoundPrefetchObj h ν τ t ℓ s ρ =
      fun x : ℝ ↦ x ^ ℓ / (h * τ ^ (ℓ - 1)) + ν / t ^ (ℓ - 1) * ((s - x) * ρ + ℓ / 2) ^ ℓ by
    ext x; exact upperBoundPrefetchObj_def h ν τ t ℓ s ρ x,
    show upperBoundPrefetchDeriv h ν τ t ℓ s ρ p = ℓ * p ^ (ℓ - 1) / (h * τ ^ (ℓ - 1)) +
      ν / t ^ (ℓ - 1) * (ℓ * ((s - p) * ρ + ℓ / 2) ^ (ℓ - 1) * (-ρ)) by
    rw [upperBoundPrefetchDeriv_def]; ring]
  exact h1.add h2

/-- Strict convexity of `upperBoundPrefetchObj` on `[0, s]` (`0 < h, τ, t`, `0 ≤ ν, ρ`, `1 < ℓ`). -/
theorem strictConvexOn_upperBoundPrefetchObj {h ν τ t ℓ s ρ : ℝ}
    (hh : 0 < h) (hν : 0 ≤ ν) (hτ : 0 < τ) (ht : 0 < t) (hℓ : 1 < ℓ) (hρ : 0 ≤ ρ) :
    StrictConvexOn ℝ (Set.Icc 0 s) (upperBoundPrefetchObj h ν τ t ℓ s ρ) := by
  let c₁ : ℝ := (h * τ ^ (ℓ - 1))⁻¹; let c₂ : ℝ := ν / t ^ (ℓ - 1)
  have hc₁ : 0 < c₁ := inv_pos.mpr (mul_pos hh (Real.rpow_pos_of_pos hτ (ℓ - 1)))
  have hc₂ : 0 ≤ c₂ := div_nonneg hν (Real.rpow_pos_of_pos ht (ℓ - 1)).le
  have hsub := (strictConvexOn_rpow hℓ).subset
    (fun _ (hp : _ ∈ Set.Icc 0 s) ↦ Set.mem_Ici.mpr hp.1) (convex_Icc 0 s)
  have hf₁ : StrictConvexOn ℝ (Set.Icc 0 s) (fun p : ℝ ↦ c₁ * p ^ ℓ) :=
    ⟨convex_Icc 0 s, fun x hx y hy hxy a b ha hb hab ↦ by
      have hlt := mul_lt_mul_of_pos_left (hsub.2 hx hy hxy ha hb hab) hc₁
      dsimp only; simp only [smul_eq_mul] at hlt ⊢
      linarith [show c₁ * (a * x ^ ℓ + b * y ^ ℓ) = a * (c₁ * x ^ ℓ) + b * (c₁ * y ^ ℓ) by ring]⟩
  have hg : ConvexOn ℝ (Set.Icc 0 s) (fun p : ℝ ↦ c₂ * ((s - p) * ρ + ℓ / 2) ^ ℓ) :=
    ⟨convex_Icc 0 s, fun x hx y hy a b ha hb hab ↦ by
      have hu : (s - x) * ρ + ℓ / 2 ∈ Set.Ici 0 :=
        Set.mem_Ici.mpr (by have := sub_nonneg.mpr hx.2; positivity)
      have hv : (s - y) * ρ + ℓ / 2 ∈ Set.Ici 0 :=
        Set.mem_Ici.mpr (by have := sub_nonneg.mpr hy.2; positivity)
      have hle := mul_le_mul_of_nonneg_left ((convexOn_rpow hℓ.le).2 hu hv ha hb hab) hc₂
      dsimp only; rw [show (s - (a • x + b • y)) * ρ + ℓ / 2 =
          a • ((s - x) * ρ + ℓ / 2) + b • ((s - y) * ρ + ℓ / 2) by
        simp only [smul_eq_mul]; linear_combination (s * ρ + ℓ / 2) * hab.symm]
      simp only [smul_eq_mul] at hle ⊢
      linarith [show c₂ * (a * ((s - x) * ρ + ℓ / 2) ^ ℓ + b * ((s - y) * ρ + ℓ / 2) ^ ℓ) =
        a * (c₂ * ((s - x) * ρ + ℓ / 2) ^ ℓ) + b * (c₂ * ((s - y) * ρ + ℓ / 2) ^ ℓ) by ring]⟩
  rw [show upperBoundPrefetchObj h ν τ t ℓ s ρ =
      fun p : ℝ ↦ c₁ * p ^ ℓ + c₂ * ((s - p) * ρ + ℓ / 2) ^ ℓ by
    ext p; simp only [upperBoundPrefetchObj_def, c₁, c₂, div_eq_mul_inv]; ring]
  exact StrictConvexOn.add_convexOn hf₁ hg

/-- Lagrangian `upperBoundPrefetchObj + η (p - s)` associated with `p ≤ s` on `[0, s]`. -/
noncomputable def prefetchLagrangian (h ν τ t ℓ s ρ p η : ℝ) : ℝ :=
  upperBoundPrefetchObj h ν τ t ℓ s ρ p + η * (p - s)
theorem prefetchLagrangian_def (h ν τ t ℓ s ρ p η : ℝ) :
    prefetchLagrangian h ν τ t ℓ s ρ p η =
      upperBoundPrefetchObj h ν τ t ℓ s ρ p + η * (p - s) := by rfl
/-- Partial derivative of `prefetchLagrangian` with respect to `p`. -/
theorem hasDerivAt_prefetchLagrangian {h ν τ t ℓ s ρ : ℝ} (hℓ : 1 < ℓ) (p η : ℝ) :
    HasDerivAt (fun x : ℝ ↦ prefetchLagrangian h ν τ t ℓ s ρ x η)
      (upperBoundPrefetchDeriv h ν τ t ℓ s ρ p + η) p := by
  have hlin : HasDerivAt (fun x : ℝ ↦ η * (x - s)) η p := by
    simpa only [sub_zero, mul_one] using ((hasDerivAt_id' p).sub_const s).const_mul η
  rw [show (fun x : ℝ ↦ prefetchLagrangian h ν τ t ℓ s ρ x η) =
      fun x : ℝ ↦ upperBoundPrefetchObj h ν τ t ℓ s ρ x + η * (x - s) by
    ext x; exact prefetchLagrangian_def h ν τ t ℓ s ρ x η]
  exact (hasDerivAt_upperBoundPrefetchObj hℓ p).add hlin

/-- KKT optimality system for minimizing `upperBoundPrefetchObj` over `p ∈ [0, s]`. -/
def SatisfiesPrefetchKKT (h ν τ t ℓ s ρ p η : ℝ) : Prop :=
  p ∈ Set.Icc 0 s ∧ 0 ≤ η ∧ 0 ≤ upperBoundPrefetchDeriv h ν τ t ℓ s ρ p + η ∧
    p * (upperBoundPrefetchDeriv h ν τ t ℓ s ρ p + η) = 0 ∧ η * (p - s) = 0
theorem satisfiesPrefetchKKT_def (h ν τ t ℓ s ρ p η : ℝ) :
    SatisfiesPrefetchKKT h ν τ t ℓ s ρ p η ↔
      p ∈ Set.Icc 0 s ∧ 0 ≤ η ∧ 0 ≤ upperBoundPrefetchDeriv h ν τ t ℓ s ρ p + η ∧
        p * (upperBoundPrefetchDeriv h ν τ t ℓ s ρ p + η) = 0 ∧ η * (p - s) = 0 := by rfl

/-- Strict global optimality and uniqueness from `SatisfiesPrefetchKKT` on `[0, s]`. -/
theorem isMinOn_and_unique_of_satisfiesPrefetchKKT {h ν τ t ℓ s ρ pStar η : ℝ}
    (hh : 0 < h) (hν : 0 ≤ ν) (hτ : 0 < τ) (ht : 0 < t) (hℓ : 1 < ℓ) (hρ : 0 ≤ ρ)
    (hkkt : SatisfiesPrefetchKKT h ν τ t ℓ s ρ pStar η) :
    IsMinOn (upperBoundPrefetchObj h ν τ t ℓ s ρ) (Set.Icc 0 s) pStar ∧
      ∀ p ∈ Set.Icc 0 s, p ≠ pStar →
        upperBoundPrefetchObj h ν τ t ℓ s ρ pStar < upperBoundPrefetchObj h ν τ t ℓ s ρ p := by
  rw [satisfiesPrefetchKKT_def] at hkkt; obtain ⟨hpStar, hη, hdη, hcomp0, hcomps⟩ := hkkt
  let f := upperBoundPrefetchObj h ν τ t ℓ s ρ; let d := upperBoundPrefetchDeriv h ν τ t ℓ s ρ pStar
  have hconv := strictConvexOn_upperBoundPrefetchObj (s := s) hh hν hτ ht hℓ hρ
  have hderiv := hasDerivAt_upperBoundPrefetchObj (h := h) (ν := ν) (τ := τ) (t := t)
    (s := s) (ρ := ρ) hℓ pStar
  have hstrict : ∀ p ∈ Set.Icc 0 s, p ≠ pStar → f pStar < f p := fun p hp hne ↦ by
    have hdir : 0 ≤ d * (p - pStar) := by
      have hid : d * (p - pStar) =
          (d + η) * p - pStar * (d + η) + η * (s - p) + η * (pStar - s) := by ring
      rw [hid, hcomp0, hcomps]; linarith [mul_nonneg hdη hp.1, mul_nonneg hη (sub_nonneg.mpr hp.2)]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hslope := hconv.slope_lt_of_hasDerivAt hp hpStar hlt hderiv
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hslope; linarith
    · have hslope := hconv.lt_slope_of_hasDerivAt hpStar hp hgt hderiv
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hslope; linarith
  exact ⟨fun p hp ↦ (eq_or_ne p pStar).elim (· ▸ le_rfl) fun hne ↦ (hstrict p hp hne).le, hstrict⟩

/-! ### 3. Closed-Form Stationary Root, Feasibility Criterion, and Clamped Global Minimizer -/

/-- Dimensionless prefetching control ratio `(h ν)^{1 / (ℓ - 1)} (τ / t)`. -/
noncomputable def prefetchRatioParam (h ν τ t ℓ : ℝ) : ℝ := (h * ν) ^ (1 / (ℓ - 1)) * (τ / t)
theorem prefetchRatioParam_def (h ν τ t ℓ : ℝ) :
    prefetchRatioParam h ν τ t ℓ = (h * ν) ^ (1 / (ℓ - 1)) * (τ / t) := by rfl
theorem prefetchRatioParam_nonneg {h ν τ t ℓ : ℝ}
    (hh : 0 ≤ h) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (ht : 0 ≤ t) : 0 ≤ prefetchRatioParam h ν τ t ℓ := by
  rw [prefetchRatioParam_def]; positivity
/-- Positivity of `prefetchRatioParam` when `h, ν, τ, t > 0`. -/
theorem prefetchRatioParam_pos {h ν τ t ℓ : ℝ}
    (hh : 0 < h) (hν : 0 < ν) (hτ : 0 < τ) (ht : 0 < t) : 0 < prefetchRatioParam h ν τ t ℓ := by
  rw [prefetchRatioParam_def]; positivity
@[simp] theorem prefetchRatioParam_zero_tau (h ν t ℓ : ℝ) :
    prefetchRatioParam h ν 0 t ℓ = 0 := by simp only [prefetchRatioParam_def, zero_div, mul_zero]
/-- Unconstrained closed-form stationary prefetching root. -/
noncomputable def prop1PrefetchFormula (h ν τ t ℓ s ρ : ℝ) : ℝ :=
  (prefetchRatioParam h ν τ t ℓ * ρ ^ (1 / (ℓ - 1)) /
    (1 + prefetchRatioParam h ν τ t ℓ * ρ ^ (ℓ / (ℓ - 1)))) * (s * ρ + ℓ / 2)
theorem prop1PrefetchFormula_def (h ν τ t ℓ s ρ : ℝ) :
    prop1PrefetchFormula h ν τ t ℓ s ρ = (prefetchRatioParam h ν τ t ℓ * ρ ^ (1 / (ℓ - 1)) /
      (1 + prefetchRatioParam h ν τ t ℓ * ρ ^ (ℓ / (ℓ - 1)))) * (s * ρ + ℓ / 2) := by rfl
/-- Clamped optimal prefetching control `min s (prop1PrefetchFormula h ν τ t ℓ s ρ)` on `[0, s]`. -/
noncomputable def optimalPrefetch (h ν τ t ℓ s ρ : ℝ) : ℝ :=
  min s (prop1PrefetchFormula h ν τ t ℓ s ρ)
theorem optimalPrefetch_def (h ν τ t ℓ s ρ : ℝ) :
    optimalPrefetch h ν τ t ℓ s ρ = min s (prop1PrefetchFormula h ν τ t ℓ s ρ) := by rfl
/-- Nonnegativity of `prop1PrefetchFormula` for nonnegative physical parameters. -/
theorem prop1PrefetchFormula_nonneg {h ν τ t ℓ s ρ : ℝ}
    (hh : 0 ≤ h) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) :
    0 ≤ prop1PrefetchFormula h ν τ t ℓ s ρ := by
  rw [prop1PrefetchFormula_def]; have hφ := prefetchRatioParam_nonneg hh hν hτ ht (ℓ := ℓ)
  have hr1 := Real.rpow_nonneg hρ (1 / (ℓ - 1)); have hr2 := Real.rpow_nonneg hρ (ℓ / (ℓ - 1))
  positivity
/-- Strict positivity of `prop1PrefetchFormula` when `h, ν, τ, t, ℓ, ρ > 0` and `0 ≤ s`. -/
theorem prop1PrefetchFormula_pos {h ν τ t ℓ s ρ : ℝ}
    (hh : 0 < h) (hν : 0 < ν) (hτ : 0 < τ) (ht : 0 < t) (hℓ : 0 < ℓ) (hs : 0 ≤ s) (hρ : 0 < ρ) :
    0 < prop1PrefetchFormula h ν τ t ℓ s ρ := by
  rw [prop1PrefetchFormula_def]; have hφ := prefetchRatioParam_pos hh hν hτ ht (ℓ := ℓ)
  have hr1 := Real.rpow_pos_of_pos hρ (1 / (ℓ - 1))
  have hr2 := Real.rpow_pos_of_pos hρ (ℓ / (ℓ - 1)); positivity
/-- At zero reduction ratio `ρ = 0`, `prop1PrefetchFormula` vanishes for every `1 < ℓ`. -/
@[simp] theorem prop1PrefetchFormula_zero_rho {h ν τ t ℓ s : ℝ} (hℓ : 1 < ℓ) :
    prop1PrefetchFormula h ν τ t ℓ s 0 = 0 := by
  have hexp : 1 / (ℓ - 1) ≠ 0 := (div_pos one_pos (sub_pos.mpr hℓ)).ne'
  simp only [prop1PrefetchFormula_def, Real.zero_rpow hexp, mul_zero, zero_div, zero_mul]

private lemma rpow_inv_sub_one_mul_self {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) (hℓ : 1 < ℓ) :
    ρ ^ (1 / (ℓ - 1)) * ρ = ρ ^ (ℓ / (ℓ - 1)) := by
  have hsub : 0 < ℓ - 1 := sub_pos.mpr hℓ
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · rw [Real.zero_rpow (div_pos one_pos hsub).ne',
      Real.zero_rpow (div_pos (zero_lt_one.trans hℓ) hsub).ne', mul_zero]
  · rw [← Real.rpow_add_one hρ_pos.ne']; congr 1; field_simp [hsub.ne']; ring
private lemma prefetchRatioParam_rpow_sub_one {h ν τ t ℓ : ℝ}
    (hh : 0 ≤ h) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hℓ : 1 < ℓ) :
    (prefetchRatioParam h ν τ t ℓ) ^ (ℓ - 1) = (h * ν) * (τ ^ (ℓ - 1) / t ^ (ℓ - 1)) := by
  rw [prefetchRatioParam_def, Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hh hν) _)
    (div_nonneg hτ ht), ← Real.rpow_mul (mul_nonneg hh hν),
    one_div_mul_cancel (sub_pos.mpr hℓ).ne', Real.rpow_one, Real.div_rpow hτ ht]
private lemma shifted_mean_prop1PrefetchFormula {h ν τ t ℓ s ρ : ℝ}
    (hh : 0 ≤ h) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hℓ : 1 < ℓ) (hρ : 0 ≤ ρ) :
    (s - prop1PrefetchFormula h ν τ t ℓ s ρ) * ρ + ℓ / 2 =
      (s * ρ + ℓ / 2) / (1 + prefetchRatioParam h ν τ t ℓ * ρ ^ (ℓ / (ℓ - 1))) := by
  rw [prop1PrefetchFormula_def, ← rpow_inv_sub_one_mul_self hρ hℓ]
  have hφ : 0 ≤ prefetchRatioParam h ν τ t ℓ := prefetchRatioParam_nonneg hh hν hτ ht
  have hu : 0 ≤ ρ ^ (1 / (ℓ - 1)) := Real.rpow_nonneg hρ (1 / (ℓ - 1))
  generalize prefetchRatioParam h ν τ t ℓ = φ, ρ ^ (1 / (ℓ - 1)) = u at hφ hu ⊢
  have hD : 1 + φ * (u * ρ) ≠ 0 := (by positivity : 0 < 1 + φ * (u * ρ)).ne'
  field_simp [hD]; ring

/-- Unconditional stationarity: `prop1PrefetchFormula` is a root of `upperBoundPrefetchDeriv`. -/
theorem upperBoundPrefetchDeriv_prop1PrefetchFormula {h ν τ t ℓ s ρ : ℝ}
    (hh : 0 < h) (hν : 0 ≤ ν) (hτ : 0 < τ) (ht : 0 < t) (hℓ : 1 < ℓ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) :
    upperBoundPrefetchDeriv h ν τ t ℓ s ρ (prop1PrefetchFormula h ν τ t ℓ s ρ) = 0 := by
  let φ := prefetchRatioParam h ν τ t ℓ; let D := 1 + φ * ρ ^ (ℓ / (ℓ - 1)); let S := s * ρ + ℓ / 2
  have hφ_nn : 0 ≤ φ := prefetchRatioParam_nonneg hh.le hν hτ.le ht.le
  have hD_pos : 0 < D := by
    dsimp only [D]; linarith [mul_nonneg hφ_nn (Real.rpow_nonneg hρ (ℓ / (ℓ - 1)))]
  have hp_eq : prop1PrefetchFormula h ν τ t ℓ s ρ = (φ * ρ ^ (1 / (ℓ - 1))) * (S / D) := by
    rw [prop1PrefetchFormula_def]; dsimp only [φ, D, S]; ring
  have hρ_pow : (ρ ^ (1 / (ℓ - 1))) ^ (ℓ - 1) = ρ := by
    rw [← Real.rpow_mul hρ, one_div_mul_cancel (sub_pos.mpr hℓ).ne', Real.rpow_one]
  have hp_pow : (prop1PrefetchFormula h ν τ t ℓ s ρ) ^ (ℓ - 1) =
      (h * ν) * (τ ^ (ℓ - 1) / t ^ (ℓ - 1)) * ρ * (S / D) ^ (ℓ - 1) := by
    rw [hp_eq, Real.mul_rpow (mul_nonneg hφ_nn (Real.rpow_nonneg hρ _))
        (div_nonneg (by dsimp only [S]; positivity) hD_pos.le),
      Real.mul_rpow hφ_nn (Real.rpow_nonneg hρ _),
      prefetchRatioParam_rpow_sub_one hh.le hν hτ.le ht.le hℓ, hρ_pow]
  have hcoeff : ℓ * ((h * ν) * (τ ^ (ℓ - 1) / t ^ (ℓ - 1)) * ρ) / (h * τ ^ (ℓ - 1)) =
      ℓ * ν * ρ / t ^ (ℓ - 1) := by
    field_simp [hh.ne', (Real.rpow_pos_of_pos hτ (ℓ - 1)).ne',
      (Real.rpow_pos_of_pos ht (ℓ - 1)).ne']
  rw [upperBoundPrefetchDeriv_def,
    shifted_mean_prop1PrefetchFormula hh.le hν hτ.le ht.le hℓ hρ, hp_pow]; dsimp only [φ, D, S]
  linear_combination
    ((s * ρ + ℓ / 2) / (1 + prefetchRatioParam h ν τ t ℓ * ρ ^ (ℓ / (ℓ - 1)))) ^ (ℓ - 1) * hcoeff

/-- Exact upper-boundary feasibility criterion for `prop1PrefetchFormula ≤ s`. -/
theorem prop1PrefetchFormula_le_iff {h ν τ t ℓ s ρ : ℝ}
    (hh : 0 < h) (hν : 0 ≤ ν) (hτ : 0 < τ) (ht : 0 < t) (hℓ : 1 < ℓ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) :
    (prop1PrefetchFormula h ν τ t ℓ s ρ ≤ s ↔
      prefetchRatioParam h ν τ t ℓ * ρ ^ (1 / (ℓ - 1)) * (ℓ / 2) ≤ s) ∧
    (prefetchRatioParam h ν τ t ℓ * ρ ^ (1 / (ℓ - 1)) * (ℓ / 2) ≤ s ↔
      0 ≤ upperBoundPrefetchDeriv h ν τ t ℓ s ρ s) := by
  let φ := prefetchRatioParam h ν τ t ℓ; let a := φ * ρ ^ (1 / (ℓ - 1))
  have hsub_pos : 0 < ℓ - 1 := sub_pos.mpr hℓ
  have hφ_nn : 0 ≤ φ := prefetchRatioParam_nonneg hh.le hν hτ.le ht.le
  have ha_nn : 0 ≤ a := mul_nonneg hφ_nn (Real.rpow_nonneg hρ _)
  have hD_eq : 1 + φ * ρ ^ (ℓ / (ℓ - 1)) = 1 + a * ρ := by
    dsimp only [a]; rw [mul_assoc, rpow_inv_sub_one_mul_self hρ hℓ]
  constructor
  · rw [prop1PrefetchFormula_def]
    change a / (1 + φ * ρ ^ (ℓ / (ℓ - 1))) * (s * ρ + ℓ / 2) ≤ s ↔ a * (ℓ / 2) ≤ s
    rw [hD_eq, div_mul_eq_mul_div, div_le_iff₀ (by linarith [mul_nonneg ha_nn hρ])]
    exact ⟨fun hle ↦ by linarith, fun hle ↦ by linarith⟩
  · rw [upperBoundPrefetchDeriv_def, sub_self, zero_mul, zero_add, sub_nonneg]
    have hτ_pos := Real.rpow_pos_of_pos hτ (ℓ - 1); have ht_pos := Real.rpow_pos_of_pos ht (ℓ - 1)
    have hℓ_pos : 0 < ℓ := zero_lt_one.trans hℓ
    have hlhs_pow : (a * (ℓ / 2)) ^ (ℓ - 1) =
        (h * ν) * (τ ^ (ℓ - 1) / t ^ (ℓ - 1)) * ρ * (ℓ / 2) ^ (ℓ - 1) := by
      dsimp only [a]; rw [Real.mul_rpow ha_nn (by positivity),
        Real.mul_rpow hφ_nn (Real.rpow_nonneg hρ _),
        prefetchRatioParam_rpow_sub_one hh.le hν hτ.le ht.le hℓ,
        ← Real.rpow_mul hρ, one_div_mul_cancel hsub_pos.ne', Real.rpow_one]
    rw [← Real.rpow_le_rpow_iff (mul_nonneg ha_nn (by positivity)) hs hsub_pos, hlhs_pow,
      le_div_iff₀ (mul_pos hh hτ_pos),
      show ℓ * ν * ρ / t ^ (ℓ - 1) * (ℓ / 2) ^ (ℓ - 1) * (h * τ ^ (ℓ - 1)) =
        ℓ * (h * ν * (τ ^ (ℓ - 1) / t ^ (ℓ - 1)) * ρ * (ℓ / 2) ^ (ℓ - 1)) by
        field_simp [ht_pos.ne']]
    exact ⟨fun hle ↦ mul_le_mul_of_nonneg_left hle hℓ_pos.le,
      fun hle ↦ le_of_mul_le_mul_left hle hℓ_pos⟩

/-- Interior-regime KKT satisfaction and strict global optimality of `prop1PrefetchFormula`. -/
theorem strict_min_prop1PrefetchFormula {h ν τ t ℓ s ρ : ℝ}
    (hh : 0 < h) (hν : 0 ≤ ν) (hτ : 0 < τ) (ht : 0 < t) (hℓ : 1 < ℓ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hfeas : prefetchRatioParam h ν τ t ℓ * ρ ^ (1 / (ℓ - 1)) * (ℓ / 2) ≤ s) :
    prop1PrefetchFormula h ν τ t ℓ s ρ ∈ Set.Icc 0 s ∧
      SatisfiesPrefetchKKT h ν τ t ℓ s ρ (prop1PrefetchFormula h ν τ t ℓ s ρ) 0 ∧
      ∀ p ∈ Set.Icc 0 s, p ≠ prop1PrefetchFormula h ν τ t ℓ s ρ →
        upperBoundPrefetchObj h ν τ t ℓ s ρ (prop1PrefetchFormula h ν τ t ℓ s ρ) <
          upperBoundPrefetchObj h ν τ t ℓ s ρ p := by
  have hmem : prop1PrefetchFormula h ν τ t ℓ s ρ ∈ Set.Icc 0 s :=
    ⟨prop1PrefetchFormula_nonneg hh.le hν hτ.le ht.le (zero_lt_one.trans hℓ).le hs hρ,
      (prop1PrefetchFormula_le_iff hh hν hτ ht hℓ hs hρ).1.mpr hfeas⟩
  have hstat := upperBoundPrefetchDeriv_prop1PrefetchFormula hh hν hτ ht hℓ hs hρ
  have hkkt : SatisfiesPrefetchKKT h ν τ t ℓ s ρ (prop1PrefetchFormula h ν τ t ℓ s ρ) 0 := by
    rw [satisfiesPrefetchKKT_def]; refine ⟨hmem, le_rfl, ?_, ?_, zero_mul _⟩ <;> simp [hstat]
  exact ⟨hmem, hkkt, (isMinOn_and_unique_of_satisfiesPrefetchKKT hh hν hτ ht hℓ hρ hkkt).2⟩

/-- Interior-regime `IsMinOn` optimality of `prop1PrefetchFormula` over `[0, s]`. -/
theorem isMinOn_prop1PrefetchFormula {h ν τ t ℓ s ρ : ℝ}
    (hh : 0 < h) (hν : 0 ≤ ν) (hτ : 0 < τ) (ht : 0 < t) (hℓ : 1 < ℓ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hfeas : prefetchRatioParam h ν τ t ℓ * ρ ^ (1 / (ℓ - 1)) * (ℓ / 2) ≤ s) :
    IsMinOn (upperBoundPrefetchObj h ν τ t ℓ s ρ) (Set.Icc 0 s)
      (prop1PrefetchFormula h ν τ t ℓ s ρ) :=
  (isMinOn_and_unique_of_satisfiesPrefetchKKT hh hν hτ ht hℓ hρ
    (strict_min_prop1PrefetchFormula hh hν hτ ht hℓ hs hρ hfeas).2.1).1

/-- Unconditional KKT satisfaction and strict global optimality of `optimalPrefetch` on `[0, s]`. -/
theorem strict_min_optimalPrefetch {h ν τ t ℓ s ρ : ℝ}
    (hh : 0 < h) (hν : 0 ≤ ν) (hτ : 0 < τ) (ht : 0 < t) (hℓ : 1 < ℓ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) :
    optimalPrefetch h ν τ t ℓ s ρ ∈ Set.Icc 0 s ∧
      SatisfiesPrefetchKKT h ν τ t ℓ s ρ (optimalPrefetch h ν τ t ℓ s ρ)
        (max 0 (-upperBoundPrefetchDeriv h ν τ t ℓ s ρ s)) ∧
      ∀ p ∈ Set.Icc 0 s, p ≠ optimalPrefetch h ν τ t ℓ s ρ →
        upperBoundPrefetchObj h ν τ t ℓ s ρ (optimalPrefetch h ν τ t ℓ s ρ) <
          upperBoundPrefetchObj h ν τ t ℓ s ρ p := by
  have hiff := prop1PrefetchFormula_le_iff hh hν hτ ht hℓ hs hρ
  have hkkt : SatisfiesPrefetchKKT h ν τ t ℓ s ρ (optimalPrefetch h ν τ t ℓ s ρ)
      (max 0 (-upperBoundPrefetchDeriv h ν τ t ℓ s ρ s)) := by
    rcases le_or_gt (prop1PrefetchFormula h ν τ t ℓ s ρ) s with hle | hgt
    · have hfeas := hiff.1.mp hle
      rw [max_eq_left (neg_nonpos.mpr (hiff.2.mp hfeas)), optimalPrefetch_def, min_eq_right hle]
      exact (strict_min_prop1PrefetchFormula hh hν hτ ht hℓ hs hρ hfeas).2.1
    · have hd_neg : upperBoundPrefetchDeriv h ν τ t ℓ s ρ s < 0 := by
        by_contra hnn; push Not at hnn; exact not_le_of_gt hgt (hiff.1.mpr (hiff.2.mpr hnn))
      rw [max_eq_right (neg_nonneg.mpr hd_neg.le), optimalPrefetch_def, min_eq_left hgt.le,
        satisfiesPrefetchKKT_def]
      refine ⟨⟨hs, le_rfl⟩, neg_nonneg.mpr hd_neg.le, ?_, ?_, ?_⟩ <;> simp
  exact ⟨((satisfiesPrefetchKKT_def ..).mp hkkt).1, hkkt,
    (isMinOn_and_unique_of_satisfiesPrefetchKKT hh hν hτ ht hℓ hρ hkkt).2⟩

/-- Unconditional `IsMinOn` optimality of `optimalPrefetch` over `[0, s]`. -/
theorem isMinOn_optimalPrefetch {h ν τ t ℓ s ρ : ℝ}
    (hh : 0 < h) (hν : 0 ≤ ν) (hτ : 0 < τ) (ht : 0 < t) (hℓ : 1 < ℓ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ) :
    IsMinOn (upperBoundPrefetchObj h ν τ t ℓ s ρ) (Set.Icc 0 s) (optimalPrefetch h ν τ t ℓ s ρ) :=
  (isMinOn_and_unique_of_satisfiesPrefetchKKT hh hν hτ ht hℓ hρ
    (strict_min_optimalPrefetch hh hν hτ ht hℓ hs hρ).2.1).1
/-- Pointwise variational inequality comparing `optimalPrefetch` against any `p ∈ [0, s]`. -/
theorem upperBoundPrefetchObj_optimalPrefetch_le {h ν τ t ℓ s ρ p : ℝ}
    (hh : 0 < h) (hν : 0 ≤ ν) (hτ : 0 < τ) (ht : 0 < t) (hℓ : 1 < ℓ) (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hp : p ∈ Set.Icc 0 s) :
    upperBoundPrefetchObj h ν τ t ℓ s ρ (optimalPrefetch h ν τ t ℓ s ρ) ≤
      upperBoundPrefetchObj h ν τ t ℓ s ρ p := isMinOn_optimalPrefetch hh hν hτ ht hℓ hs hρ hp

/-- Boundary-overflow witness at `(h, ν, τ, t, ℓ, s, ρ) = (2, 2, 1, 1, 3, 1, 1 / 2)`. -/
theorem errata_prop1_boundary_overflow_witness :
    1 < prop1PrefetchFormula 2 2 1 1 3 1 (1 / 2) ∧
      upperBoundPrefetchDeriv 2 2 1 1 3 1 (1 / 2) 1 = -21 / 4 ∧
      upperBoundPrefetchDeriv 2 2 1 1 3 1 (1 / 2) 1 < 0 ∧
      optimalPrefetch 2 2 1 1 3 1 (1 / 2) = 1 ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1, p ≠ 1 → upperBoundPrefetchObj 2 2 1 1 3 1 (1 / 2) 1 <
        upperBoundPrefetchObj 2 2 1 1 3 1 (1 / 2) p := by
  have hd : upperBoundPrefetchDeriv 2 2 1 1 3 1 (1 / 2) 1 = -21 / 4 := by
    rw [upperBoundPrefetchDeriv_def]; norm_num
  have hiff := prop1PrefetchFormula_le_iff (h := 2) (ν := 2) (τ := 1) (t := 1) (ℓ := 3) (s := 1)
    (ρ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hgt : 1 < prop1PrefetchFormula 2 2 1 1 3 1 (1 / 2) := by
    by_contra hle; push Not at hle
    exact not_le_of_gt (by linarith : upperBoundPrefetchDeriv 2 2 1 1 3 1 (1 / 2) 1 < 0)
      (hiff.2.mp (hiff.1.mp hle))
  have hopt : optimalPrefetch 2 2 1 1 3 1 (1 / 2) = 1 := by
    rw [optimalPrefetch_def]; exact min_eq_left hgt.le
  have hstrict := (strict_min_optimalPrefetch (h := 2) (ν := 2) (τ := 1) (t := 1) (ℓ := 3)
    (s := 1) (ρ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2
  rw [hopt] at hstrict; exact ⟨hgt, hd, by linarith, hopt, hstrict⟩

/-! ### 4. Parameter Sensitivity Monotonicity and Asymptotic Regimes -/

/-- Strict monotonicity of `prefetchRatioParam` in `h` on `(0, ∞)` (`0 < ν, τ, t`, `1 < ℓ`). -/
theorem strictMonoOn_prefetchRatioParam_channel {ν τ t ℓ : ℝ}
    (hν : 0 < ν) (hτ : 0 < τ) (ht : 0 < t) (hℓ : 1 < ℓ) :
    StrictMonoOn (fun h ↦ prefetchRatioParam h ν τ t ℓ) (Set.Ioi 0) := by
  intro h₁ hh₁ h₂ _ hh₁₂; dsimp only; rw [prefetchRatioParam_def, prefetchRatioParam_def]
  exact mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow (mul_nonneg hh₁.le hν.le) (mul_lt_mul_of_pos_right hh₁₂ hν)
      (div_pos one_pos (sub_pos.mpr hℓ))) (div_pos hτ ht)
/-- Strict monotonicity of `prefetchRatioParam` in `τ` on `(0, ∞)` (`0 < h, ν, t`). -/
theorem strictMonoOn_prefetchRatioParam_tau {h ν t ℓ : ℝ} (hh : 0 < h) (hν : 0 < ν) (ht : 0 < t) :
    StrictMonoOn (fun τ ↦ prefetchRatioParam h ν τ t ℓ) (Set.Ioi 0) := by
  intro τ₁ _ τ₂ _ hτ₁₂; dsimp only; rw [prefetchRatioParam_def, prefetchRatioParam_def]
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hτ₁₂ ht)
    (Real.rpow_pos_of_pos (mul_pos hh hν) _)
/-- Strict monotonicity of the closed-form prefetching map in `φ` on `[0, ∞)`. -/
theorem strictMonoOn_prefetchFormula_ratio {ℓ s ρ : ℝ} (hℓ : 1 < ℓ) (hs : 0 ≤ s) (hρ : 0 < ρ) :
    StrictMonoOn
      (fun φ : ℝ ↦ (φ * ρ ^ (1 / (ℓ - 1)) / (1 + φ * ρ ^ (ℓ / (ℓ - 1)))) * (s * ρ + ℓ / 2))
      (Set.Ici 0) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hφ₁₂; dsimp only
  let a := ρ ^ (1 / (ℓ - 1)); let b := ρ ^ (ℓ / (ℓ - 1))
  have ha : 0 < a := Real.rpow_pos_of_pos hρ _; have hb : 0 < b := Real.rpow_pos_of_pos hρ _
  have hℓ_pos : 0 < ℓ := zero_lt_one.trans hℓ
  have hd₁ : 0 < 1 + φ₁ * b := by linarith [mul_nonneg (Set.mem_Ici.mp hφ₁) hb.le]
  have hd₂ : 0 < 1 + φ₂ * b := by linarith [mul_nonneg (Set.mem_Ici.mp hφ₂) hb.le]
  refine mul_lt_mul_of_pos_right ?_ (by positivity)
  rw [div_lt_div_iff₀ hd₁ hd₂]
  linarith [mul_lt_mul_of_pos_right hφ₁₂ ha,
    show φ₁ * a * (1 + φ₂ * b) = φ₁ * a + φ₁ * φ₂ * a * b by ring,
    show φ₂ * a * (1 + φ₁ * b) = φ₂ * a + φ₁ * φ₂ * a * b by ring]

private lemma tendsto_zero_rational_prefetch {α : Type*} {l : Filter α} {φ : α → ℝ}
    (hφ : Tendsto φ l (𝓝 0)) (ℓ s ρ : ℝ) :
    Tendsto (fun x ↦ (φ x * ρ ^ (1 / (ℓ - 1)) / (1 + φ x * ρ ^ (ℓ / (ℓ - 1)))) * (s * ρ + ℓ / 2))
      l (𝓝 0) := by
  have hnum : Tendsto (fun x ↦ φ x * ρ ^ (1 / (ℓ - 1))) l (𝓝 0) := by
    simpa only [zero_mul] using hφ.mul_const (ρ ^ (1 / (ℓ - 1)))
  have hden : Tendsto (fun x ↦ 1 + φ x * ρ ^ (ℓ / (ℓ - 1))) l (𝓝 1) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hφ.mul_const (ρ ^ (ℓ / (ℓ - 1))))
  have hquot := (hnum.div hden one_ne_zero).mul_const (s * ρ + ℓ / 2)
  rwa [zero_div, zero_mul] at hquot
/-- As `τ → 0⁺`, both `prefetchRatioParam` and `prop1PrefetchFormula` converge to `0`. -/
theorem tendsto_prefetch_tau_nhdsGT_zero (h ν t ℓ s ρ : ℝ) :
    Tendsto (fun τ ↦ prefetchRatioParam h ν τ t ℓ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun τ ↦ prop1PrefetchFormula h ν τ t ℓ s ρ) (𝓝[>] 0) (𝓝 0) := by
  have hφ : Tendsto (fun τ ↦ prefetchRatioParam h ν τ t ℓ) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun τ : ℝ ↦ (h * ν) ^ (1 / (ℓ - 1)) * (τ / t)) := by fun_prop
    simpa only [prefetchRatioParam_def, zero_div, mul_zero] using
      (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact ⟨hφ, (tendsto_zero_rational_prefetch hφ ℓ s ρ).congr
    fun τ ↦ (prop1PrefetchFormula_def h ν τ t ℓ s ρ).symm⟩
/-- As `h → 0⁺` (`1 < ℓ`), both `prefetchRatioParam` and `prop1PrefetchFormula` converge to `0`. -/
theorem tendsto_prefetch_channel_nhdsGT_zero (ν τ t : ℝ) {ℓ : ℝ} (hℓ : 1 < ℓ) (s ρ : ℝ) :
    Tendsto (fun h ↦ prefetchRatioParam h ν τ t ℓ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h ↦ prop1PrefetchFormula h ν τ t ℓ s ρ) (𝓝[>] 0) (𝓝 0) := by
  have hexp_pos : 0 < 1 / (ℓ - 1) := div_pos one_pos (sub_pos.mpr hℓ)
  have hφ : Tendsto (fun h ↦ prefetchRatioParam h ν τ t ℓ) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ (h * ν) ^ (1 / (ℓ - 1)) * (τ / t)) 0 :=
      ((continuousAt_id.mul continuousAt_const).rpow_const (Or.inr hexp_pos.le)).mul
        continuousAt_const
    have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [zero_mul, Real.zero_rpow hexp_pos.ne', zero_mul] at hlim
    exact hlim.congr fun h ↦ (prefetchRatioParam_def h ν τ t ℓ).symm
  exact ⟨hφ, (tendsto_zero_rational_prefetch hφ ℓ s ρ).congr
    fun h ↦ (prop1PrefetchFormula_def h ν τ t ℓ s ρ).symm⟩

/-- Large-duration asymptotics as `τ → +∞` (`0 < h, ν, t, ρ`, `1 < ℓ`). -/
theorem tendsto_prefetch_tau_atTop {h ν t ℓ : ℝ}
    (hh : 0 < h) (hν : 0 < ν) (ht : 0 < t) (hℓ : 1 < ℓ) (s : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun τ ↦ prefetchRatioParam h ν τ t ℓ) atTop atTop ∧
      Tendsto (fun τ ↦ prop1PrefetchFormula h ν τ t ℓ s ρ) atTop (𝓝 (s + ℓ / (2 * ρ))) ∧
      Tendsto (fun τ ↦ (prefetchRatioParam h ν τ t ℓ * ρ ^ (1 / (ℓ - 1)) /
        (1 + prefetchRatioParam h ν τ t ℓ * ρ ^ (ℓ / (ℓ - 1)))) * (s * ρ)) atTop (𝓝 s) ∧
      Tendsto (fun τ ↦ optimalPrefetch h ν τ t ℓ s ρ) atTop (𝓝 s) := by
  have hφ_top : Tendsto (fun τ ↦ prefetchRatioParam h ν τ t ℓ) atTop atTop :=
    (Filter.Tendsto.const_mul_atTop
      (div_pos (Real.rpow_pos_of_pos (mul_pos hh hν) (1 / (ℓ - 1))) ht) tendsto_id).congr
      fun τ ↦ by simp only [id_eq]; rw [prefetchRatioParam_def]; ring
  have hden_top :
      Tendsto (fun τ ↦ 1 + prefetchRatioParam h ν τ t ℓ * ρ ^ (ℓ / (ℓ - 1))) atTop atTop :=
    (tendsto_atTop_add_const_left atTop 1
      (Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hρ _) hφ_top)).congr fun τ ↦ by ring
  have hfrac_lim :
      Tendsto (fun τ ↦ prefetchRatioParam h ν τ t ℓ * ρ ^ (1 / (ℓ - 1)) /
        (1 + prefetchRatioParam h ν τ t ℓ * ρ ^ (ℓ / (ℓ - 1)))) atTop (𝓝 ρ⁻¹) := by
    have hsub1 :
        Tendsto (fun τ ↦ ρ⁻¹ * (1 - (1 + prefetchRatioParam h ν τ t ℓ * ρ ^ (ℓ / (ℓ - 1)))⁻¹))
          atTop (𝓝 ρ⁻¹) := by
      simpa only [Function.comp_def, sub_zero, mul_one] using (tendsto_const_nhds (x := ρ⁻¹)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hden_top))
    refine hsub1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with τ hτ0
    have hφ0 := prefetchRatioParam_nonneg hh.le hν.le hτ0 ht.le (ℓ := ℓ)
    have hD_pos : 0 < 1 + prefetchRatioParam h ν τ t ℓ * (ρ ^ (1 / (ℓ - 1)) * ρ) := by
      linarith [mul_nonneg hφ0 (mul_nonneg (Real.rpow_nonneg hρ.le (1 / (ℓ - 1))) hρ.le)]
    change ρ⁻¹ * (1 - (1 + prefetchRatioParam h ν τ t ℓ * ρ ^ (ℓ / (ℓ - 1)))⁻¹) =
      prefetchRatioParam h ν τ t ℓ * ρ ^ (1 / (ℓ - 1)) /
        (1 + prefetchRatioParam h ν τ t ℓ * ρ ^ (ℓ / (ℓ - 1)))
    rw [← rpow_inv_sub_one_mul_self hρ.le hℓ]; field_simp [hρ.ne', hD_pos.ne']; ring
  have hprop1_lim :
      Tendsto (fun τ ↦ prop1PrefetchFormula h ν τ t ℓ s ρ) atTop (𝓝 (s + ℓ / (2 * ρ))) := by
    have hm := hfrac_lim.mul_const (s * ρ + ℓ / 2)
    rw [show ρ⁻¹ * (s * ρ + ℓ / 2) = s + ℓ / (2 * ρ) by field_simp [hρ.ne']] at hm
    exact hm.congr fun τ ↦ (prop1PrefetchFormula_def h ν τ t ℓ s ρ).symm
  have happrox_lim :
      Tendsto (fun τ ↦ (prefetchRatioParam h ν τ t ℓ * ρ ^ (1 / (ℓ - 1)) /
        (1 + prefetchRatioParam h ν τ t ℓ * ρ ^ (ℓ / (ℓ - 1)))) * (s * ρ)) atTop (𝓝 s) := by
    simpa only [show ρ⁻¹ * (s * ρ) = s by field_simp [hρ.ne']] using hfrac_lim.mul_const (s * ρ)
  have hopt_lim : Tendsto (fun τ ↦ optimalPrefetch h ν τ t ℓ s ρ) atTop (𝓝 s) := by
    have hℓ_pos : 0 < ℓ := zero_lt_one.trans hℓ
    have hm := (tendsto_const_nhds (x := s)).min hprop1_lim
    rw [min_eq_left (by linarith [show 0 ≤ ℓ / (2 * ρ) by positivity])] at hm
    exact hm.congr fun τ ↦ (optimalPrefetch_def h ν τ t ℓ s ρ).symm
  exact ⟨hφ_top, hprop1_lim, happrox_lim, hopt_lim⟩

/-- For `0 < s` and `0 < ρ < 1`, the zero-shift approximation eventually exceeds `s ρ`. -/
theorem eventually_lt_approxPrefetch_tau_atTop {h ν t ℓ s ρ : ℝ}
    (hh : 0 < h) (hν : 0 < ν) (ht : 0 < t) (hℓ : 1 < ℓ) (hs : 0 < s) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    ∀ᶠ τ in atTop, s * ρ <
      (prefetchRatioParam h ν τ t ℓ * ρ ^ (1 / (ℓ - 1)) /
        (1 + prefetchRatioParam h ν τ t ℓ * ρ ^ (ℓ / (ℓ - 1)))) * (s * ρ) :=
  (tendsto_prefetch_tau_atTop hh hν ht hℓ s hρ0).2.2.1.eventually
    (eventually_gt_nhds (by nlinarith))

end Papers.arxiv_2402_11925
