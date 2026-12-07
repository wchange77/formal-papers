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

public import Papers.arxiv_2402_11925.PrefetchingOpt
public import Papers.arxiv_2402_11925.ThresholdDesign

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Energy Efficiency Comparison, Gain-Ratio Regimes, and End-to-End JD2P Non-Vacuity

This module formalizes the multi-round expected wireless energy comparison between joint data
deepening-and-prefetching (JD2P) and one-shot compression (OSC), characterizes the normalized
energy-gain ratio and training-duration fraction condition, establishes rigorous repaired upper
bounds alongside counterexamples to three heuristic steps in the source derivation, and proves an
end-to-end multi-round intended-domain non-vacuity theorem (`arXiv:2402.11925v1`):

1. **One-shot compression (OSC) expected energy**: per-round benchmark `oscRoundExpectedEnergy`,
   `K`-round total `oscTotalExpectedEnergy`, and expectation identity
   `oscTotalExpectedEnergy_eq_integral` from `offloadEnergy` across `K` channel realizations.
2. **JD2P expected energy and pairwise efficiency reduction**: exact deterministic-prefetch round
   energy `jd2pDetRoundEnergy`, channel-adaptive upper-bound round energy `jd2pAdaptiveRoundUpper`,
   `K`-round total `jd2pTotalExpectedEnergy`, and pairwise reduction
   `jd2pTotal_lt_oscTotal_of_pairwise` when `n₁ = M` and `t₁ = tK`.
3. **Variational-moment upper bounds, discrepancy witnesses, and gain-ratio analysis**:
   counterexamples `errata_prop1_exceeds_expected_acs`,
   `errata_eq21_naive_binomial_surrogate_false`, and `errata_eq24_insufficient_small_gamma`;
   repaired bounds `jd2pAdaptiveRoundUpper_le_expectedAcsTest` and
   `jd2pDetRoundEnergy_ceil_le_expectedAcs`; normalized ratio `energyGainRatio`, exact
   normalization `energyGainRatio_normalization`, dominant-term equivalence
   `secondTerm_lt_one_iff_condition`, necessity `condition_of_energyGainRatio_lt_one`, sharp global
   minimum `isMinOn_energyGainRatio_inv_two_sub` at `γ = 1 / (2 - ρ)`, and universal bounds
   `mul_one_sub_le_one_fourth`, `one_sub_one_fourth_rpow_le_condition`, and
   `condition_universal_lower_bound_two_three`.
4. **End-to-end intended-domain witness**: `exists_intended_domain_jd2p_witness` at
   `(D, F, M, C, K, ℓ) = (4, 3, 4, 3, 2, 3)` jointly inhabiting feature prefix/padding,
   positive-definite Mahalanobis overlap, Shannon/gap clarity, strict deepening, interior optimal
   prefetching, and strict total expected energy savings over OSC.

## Source correspondence and errata

- `arXiv:2402.11925v1`, `subsection:energy.efficiency.analysis` (`eq:E_bench`, `eq:E_jd2p`,
  `eq:energy_efficiency`, `eq:upperbound_for_Jd2p`, `eq:energy_gain`, `eq:condition`, and the
  parameter-effect remark).
- **Errata**: (1) `prop1PrefetchFormula` and `optimalPrefetch` can strictly exceed `s_k ρ_k`
  (`errata_prop1_exceeds_expected_acs`); (2) replacing `𝔼[n^ℓ]` by `(𝔼[n])^ℓ` violates the claimed
  upper bound both at `p = s_k ρ_k` and uniformly over all `p ≤ s_k`
  (`errata_eq21_naive_binomial_surrogate_false`), repaired via variational testing at `s_k ρ_k`
  plus Ahle's raw-moment bound (`jd2pAdaptiveRoundUpper_le_expectedAcsTest`); (3) the high-`ρ`
  condition `γ < 1 - (ρ (1 - ρ))^{ℓ / (ℓ - 1)}` is necessary (`condition_of_energyGainRatio_lt_one`)
  but not sufficient when `γ` is small (`errata_eq24_insufficient_small_gamma`), whereas at
  `γ = 1 / (2 - ρ)` one achieves `(ρ (2 - ρ))^ℓ < 1` for every `ρ ∈ [0, 1)`
  (`isMinOn_energyGainRatio_inv_two_sub`); at `ℓ = 2, 3`, `1 - (1 / 4)^{ℓ / (ℓ - 1)}` evaluates to
  `15 / 16 = 0.9375` and `7 / 8 = 0.875` (`condition_universal_lower_bound_two_three`).
-/

public section

namespace Papers.arxiv_2402_11925

open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval MatrixOrder RealInnerProductSpace

/-! ### 1. One-Shot Compression (OSC) Expected Energy -/

/-- Expected wireless offloading energy `λ ν (α M)^ℓ / t₀^{ℓ - 1}` of one non-terminal OSC round
transmitting `M` samples of `α` bits over duration `t₀` with inverse-channel mean `ν`. -/
noncomputable def oscRoundExpectedEnergy (lam ν α t₀ ℓ : ℝ) (M : ℕ) : ℝ :=
  lam * ν * (α * (M : ℝ)) ^ ℓ / t₀ ^ (ℓ - 1)
theorem oscRoundExpectedEnergy_def (lam ν α t₀ ℓ : ℝ) (M : ℕ) :
    oscRoundExpectedEnergy lam ν α t₀ ℓ M =
      lam * ν * (α * (M : ℝ)) ^ ℓ / t₀ ^ (ℓ - 1) := by rfl

/-- Nonnegativity of `oscRoundExpectedEnergy` for `0 ≤ lam, ν, α` and `0 < t₀`. -/
theorem oscRoundExpectedEnergy_nonneg {lam ν α t₀ ℓ : ℝ} (hlam : 0 ≤ lam) (hν : 0 ≤ ν)
    (hα : 0 ≤ α) (ht₀ : 0 < t₀) (M : ℕ) : 0 ≤ oscRoundExpectedEnergy lam ν α t₀ ℓ M := by
  rw [oscRoundExpectedEnergy_def]
  exact div_nonneg (mul_nonneg (mul_nonneg hlam hν)
    (Real.rpow_nonneg (mul_nonneg hα (Nat.cast_nonneg M)) ℓ)) (Real.rpow_pos_of_pos ht₀ _).le

/-- Strict positivity of `oscRoundExpectedEnergy` for `0 < lam, ν, α, t₀` and `1 ≤ M`. -/
theorem oscRoundExpectedEnergy_pos {lam ν α t₀ ℓ : ℝ} {M : ℕ} (hlam : 0 < lam) (hν : 0 < ν)
    (hα : 0 < α) (ht₀ : 0 < t₀) (hM : 1 ≤ M) : 0 < oscRoundExpectedEnergy lam ν α t₀ ℓ M := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [oscRoundExpectedEnergy_def]
  exact div_pos (mul_pos (mul_pos hlam hν) (Real.rpow_pos_of_pos (mul_pos hα hMpos) ℓ))
    (Real.rpow_pos_of_pos ht₀ _)

/-- Total `K`-round OSC expected wireless offloading energy across `K - 1` rounds of duration `t₀`
and a terminal round of duration `tK`. -/
noncomputable def oscTotalExpectedEnergy (lam ν α t₀ tK ℓ : ℝ) (M K : ℕ) : ℝ :=
  ((K - 1 : ℕ) : ℝ) * oscRoundExpectedEnergy lam ν α t₀ ℓ M +
    lam * ν * (α * (M : ℝ)) ^ ℓ / tK ^ (ℓ - 1)
theorem oscTotalExpectedEnergy_def (lam ν α t₀ tK ℓ : ℝ) (M K : ℕ) :
    oscTotalExpectedEnergy lam ν α t₀ tK ℓ M K =
      ((K - 1 : ℕ) : ℝ) * oscRoundExpectedEnergy lam ν α t₀ ℓ M +
        lam * ν * (α * (M : ℝ)) ^ ℓ / tK ^ (ℓ - 1) := by rfl

private lemma integrable_and_integral_fin_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (f : Fin n → Ω → ℝ) (hf : ∀ i : Fin n, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i : Fin n, f i ω) P ∧
      ∫ ω, (∑ i : Fin n, f i ω) ∂P = ∑ i : Fin n, ∫ ω, f i ω ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h_int, h_eq⟩ := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have hf0 := hf 0
    simp_rw [Fin.sum_univ_succ]
    exact ⟨hf0.add h_int, (integral_add hf0 h_int).trans (by rw [h_eq])⟩

/-- Expectation derivation of `oscTotalExpectedEnergy` over `K ≥ 1` rounds for any channel process
`h : Fin K → Ω → ℝ` whose reciprocals have integrable expectation `ν`. -/
theorem oscTotalExpectedEnergy_eq_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (lam ν α t₀ tK ℓ : ℝ) (M : ℕ) {K : ℕ} (hK : 1 ≤ K) (h : Fin K → Ω → ℝ)
    (hint : ∀ j : Fin K, Integrable (fun ω ↦ (h j ω)⁻¹) P)
    (hmean : ∀ j : Fin K, ∫ ω, (h j ω)⁻¹ ∂P = ν) :
    ∫ ω, ((∑ k : Fin (K - 1),
        offloadEnergy lam (α * (M : ℝ)) t₀ (h (Fin.castLE (Nat.sub_le K 1) k) ω) ℓ) +
      offloadEnergy lam (α * (M : ℝ)) tK (h ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ ω) ℓ) ∂P =
      oscTotalExpectedEnergy lam ν α t₀ tK ℓ M K := by
  have hterm (t : ℝ) (j : Fin K) :
      Integrable (fun ω ↦ offloadEnergy lam (α * (M : ℝ)) t (h j ω) ℓ) P ∧
        ∫ ω, offloadEnergy lam (α * (M : ℝ)) t (h j ω) ℓ ∂P =
          lam * ν * (α * (M : ℝ)) ^ ℓ / t ^ (ℓ - 1) := by
    let c := lam * (α * (M : ℝ)) ^ ℓ / t ^ (ℓ - 1)
    have hfun : (fun ω ↦ offloadEnergy lam (α * (M : ℝ)) t (h j ω) ℓ) =
        fun ω ↦ c * (h j ω)⁻¹ := by
      ext ω; rw [offloadEnergy_def]; dsimp only [c]; ring
    rw [hfun, integral_const_mul, hmean j]
    exact ⟨(hint j).const_mul c, by dsimp only [c]; ring⟩
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_fin_sum P (K - 1)
    (fun k ω ↦ offloadEnergy lam (α * (M : ℝ)) t₀ (h (Fin.castLE (Nat.sub_le K 1) k) ω) ℓ)
    fun k ↦ (hterm t₀ (Fin.castLE (Nat.sub_le K 1) k)).1
  let jLast : Fin K := ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
  rw [integral_add hsum_int (hterm tK jLast).1, hsum_eq]
  simp only [(hterm t₀ _).2, (hterm tK jLast).2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, oscTotalExpectedEnergy_def, oscRoundExpectedEnergy_def]

/-! ### 2. JD2P Expected Energy and Pairwise Efficiency Reduction -/

/-- Exact expected round wireless energy of JD2P under deterministic prefetch count `p ≤ s`,
inverse-channel mean `ν`, Stage-1 duration `τ`, Stage-2 duration `t`, and `Bin(s - p, ρ)` load. -/
noncomputable def jd2pDetRoundEnergy (lam ν α τ t : ℝ) (ℓ s : ℕ) (ρ : unitInterval) (p : ℕ) : ℝ :=
  lam * ν * ((α * (p : ℝ)) ^ ℓ / τ ^ (ℓ - 1) +
    α ^ ℓ / t ^ (ℓ - 1) * ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ))
theorem jd2pDetRoundEnergy_def (lam ν α τ t : ℝ) (ℓ s : ℕ) (ρ : unitInterval) (p : ℕ) :
    jd2pDetRoundEnergy lam ν α τ t ℓ s ρ p = lam * ν * ((α * (p : ℝ)) ^ ℓ / τ ^ (ℓ - 1) +
      α ^ ℓ / t ^ (ℓ - 1) * ∫ n : ℕ, (n : ℝ) ^ ℓ ∂(binomial (s - p) ρ)) := by rfl

/-- For `ν ≠ 0`, `jd2pDetRoundEnergy` coincides with `stochasticPrefetchObj` evaluated at effective
Stage-1 channel gain `h = ν⁻¹`. -/
theorem jd2pDetRoundEnergy_eq_stochasticPrefetchObj {lam ν α τ t : ℝ} (hν : ν ≠ 0)
    (ℓ s : ℕ) (ρ : unitInterval) (p : ℕ) :
    jd2pDetRoundEnergy lam ν α τ t ℓ s ρ p =
      stochasticPrefetchObj lam α ν⁻¹ ν τ t ℓ s ρ p := by
  rw [jd2pDetRoundEnergy_def, stochasticPrefetchObj_def, mul_pow]
  field_simp [hν]

/-- Channel-adaptive JD2P per-round upper-bound expected energy integrating the minimized continuous
relaxation `upperBoundPrefetchObj ... (optimalPrefetch ...)` with respect to `μh`. -/
noncomputable def jd2pAdaptiveRoundUpper (lam α τ t ℓ s ρ : ℝ) (μh : Measure ℝ) : ℝ :=
  lam * α ^ ℓ * ∫ h, upperBoundPrefetchObj h (invChannelMean μh) τ t ℓ s ρ
    (optimalPrefetch h (invChannelMean μh) τ t ℓ s ρ) ∂μh
theorem jd2pAdaptiveRoundUpper_def (lam α τ t ℓ s ρ : ℝ) (μh : Measure ℝ) :
    jd2pAdaptiveRoundUpper lam α τ t ℓ s ρ μh =
      lam * α ^ ℓ * ∫ h, upperBoundPrefetchObj h (invChannelMean μh) τ t ℓ s ρ
        (optimalPrefetch h (invChannelMean μh) τ t ℓ s ρ) ∂μh := by rfl

/-- Total `K`-round JD2P expected wireless energy combining initial round-1 offloading of `n₁`
samples over duration `t₁` with transition energies `eRound k` over `1 ≤ k ≤ K - 1`. -/
noncomputable def jd2pTotalExpectedEnergy (lam ν α t₁ ℓ : ℝ) (n₁ K : ℕ) (eRound : ℕ → ℝ) : ℝ :=
  lam * ν * (α * (n₁ : ℝ)) ^ ℓ / t₁ ^ (ℓ - 1) + ∑ k ∈ Finset.Icc 1 (K - 1), eRound k
theorem jd2pTotalExpectedEnergy_def (lam ν α t₁ ℓ : ℝ) (n₁ K : ℕ) (eRound : ℕ → ℝ) :
    jd2pTotalExpectedEnergy lam ν α t₁ ℓ n₁ K eRound =
      lam * ν * (α * (n₁ : ℝ)) ^ ℓ / t₁ ^ (ℓ - 1) + ∑ k ∈ Finset.Icc 1 (K - 1), eRound k := by rfl

/-- Pairwise energy-efficiency reduction: when `2 ≤ K`, `n₁ = M`, and `t₁ = tK`, the initial JD2P
round-1 offload energy cancels OSC's terminal round-`K` energy, so per-transition dominance
`eRound k < oscRoundExpectedEnergy` for all `1 ≤ k ≤ K - 1` implies strict total energy savings. -/
theorem jd2pTotal_lt_oscTotal_of_pairwise {lam ν α t₀ t₁ tK ℓ : ℝ} {n₁ M K : ℕ}
    {eRound : ℕ → ℝ} (hK : 2 ≤ K) (hn₁ : n₁ = M) (ht₁ : t₁ = tK)
    (hpair : ∀ k ∈ Finset.Icc 1 (K - 1), eRound k < oscRoundExpectedEnergy lam ν α t₀ ℓ M) :
    jd2pTotalExpectedEnergy lam ν α t₁ ℓ n₁ K eRound <
      oscTotalExpectedEnergy lam ν α t₀ tK ℓ M K := by
  subst hn₁; subst ht₁
  rw [jd2pTotalExpectedEnergy_def, oscTotalExpectedEnergy_def]
  have hne : (Finset.Icc 1 (K - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne hpair
  have hcard : #(Finset.Icc 1 (K - 1)) = K - 1 := by simp [Nat.card_Icc]
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hlt
  linarith

/-- Ratio-criterion form of pairwise JD2P energy efficiency: if `oscRoundExpectedEnergy > 0` and
`eRound k / oscRoundExpectedEnergy < 1` for every `k ∈ Finset.Icc 1 (K - 1)` (`2 ≤ K`), then total
JD2P expected energy is strictly less than total OSC expected energy. -/
theorem jd2pTotal_lt_oscTotal_of_ratio_lt_one {lam ν α t₀ tK ℓ : ℝ} {M K : ℕ}
    {eRound : ℕ → ℝ} (hK : 2 ≤ K) (hosc : 0 < oscRoundExpectedEnergy lam ν α t₀ ℓ M)
    (hratio : ∀ k ∈ Finset.Icc 1 (K - 1),
      eRound k / oscRoundExpectedEnergy lam ν α t₀ ℓ M < 1) :
    jd2pTotalExpectedEnergy lam ν α tK ℓ M K eRound <
      oscTotalExpectedEnergy lam ν α t₀ tK ℓ M K :=
  jd2pTotal_lt_oscTotal_of_pairwise hK rfl rfl fun k hk ↦ (div_lt_one hosc).mp (hratio k hk)

/-! ### 3. Discrepancy Counterexamples, Repaired Moment Bounds, and Gain-Ratio Analysis -/

/-- Counterexample at `(h, ν, τ, t, ℓ, s, ρ) = (100, 1, 1, 1, 3, 1000, 1 / 2)` (`φ = 10`): both
`prop1PrefetchFormula` and the clamped minimizer `optimalPrefetch` lie strictly inside `(500, 1000]`
and strictly exceed the expected ambiguous count `s * ρ = 500`. -/
theorem errata_prop1_exceeds_expected_acs :
    prefetchRatioParam 100 1 1 1 3 = 10 ∧
      1000 * (1 / 2 : ℝ) < prop1PrefetchFormula 100 1 1 1 3 1000 (1 / 2) ∧
      optimalPrefetch 100 1 1 1 3 1000 (1 / 2) = prop1PrefetchFormula 100 1 1 1 3 1000 (1 / 2) ∧
      1000 * (1 / 2 : ℝ) < optimalPrefetch 100 1 1 1 3 1000 (1 / 2) := by
  have hφ : prefetchRatioParam 100 1 1 1 3 = 10 := by
    rw [prefetchRatioParam_def, show (100 * 1 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast 10 2, ← Real.rpow_mul (by norm_num)]; norm_num
  let u : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have hu_sq : u ^ 2 = 1 / 2 := by
    dsimp only [u]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
  have hu_gt : 100 / 503 < u := by nlinarith [sq_nonneg (u - 100 / 503)]
  have hu_lt : u < 1 := by nlinarith [sq_nonneg (1 - u)]
  have hr32 : (1 / 2 : ℝ) ^ ((3 : ℝ) / (3 - 1)) = u / 2 := by
    rw [show (3 : ℝ) / (3 - 1) = 1 / 2 + 1 by norm_num, Real.rpow_add_one (by norm_num)]
    dsimp only [u]; ring
  have hp_eq : prop1PrefetchFormula 100 1 1 1 3 1000 (1 / 2) = 5015 * u / (1 + 5 * u) := by
    rw [prop1PrefetchFormula_def, hφ, show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num, hr32]
    change (10 * u / (1 + 10 * (u / 2))) * (1000 * (1 / 2) + 3 / 2) = 5015 * u / (1 + 5 * u)
    field_simp [show (1 + 5 * u : ℝ) ≠ 0 by positivity]; ring
  have hgt : 1000 * (1 / 2 : ℝ) < prop1PrefetchFormula 100 1 1 1 3 1000 (1 / 2) := by
    rw [hp_eq, lt_div_iff₀ (by positivity)]; linarith
  have hle : prop1PrefetchFormula 100 1 1 1 3 1000 (1 / 2) ≤ 1000 := by
    rw [hp_eq, div_le_iff₀ (by positivity)]; linarith
  have hopt : optimalPrefetch 100 1 1 1 3 1000 (1 / 2) =
      prop1PrefetchFormula 100 1 1 1 3 1000 (1 / 2) := by
    rw [optimalPrefetch_def]; exact min_eq_right hle
  exact ⟨hφ, hgt, hopt, hopt ▸ hgt⟩

/-- Counterexample showing that replacing `𝔼[n^3]` with `(𝔼[n])^3` in Stage 2 fails as an upper
bound on `jd2pDetRoundEnergy` (`s = 10, ρ = 1 / 2, ℓ = 3`): (1) at `τ = t = 1 / 2` and `p = 5`,
exact energy strictly exceeds `562.5`; (2) at `τ = 3 / 4, t = 1 / 4`, exact energy strictly exceeds
the naive surrogate `(10 / 2)^3 / (3 / 4)^2 + (10 / 4)^3 / (1 / 4)^2 = 4250 / 9` for EVERY integer
prefetch choice `p ≤ 10`. -/
theorem errata_eq21_naive_binomial_surrogate_false :
    let ρHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    (10 * (1 / 2 : ℝ)) ^ 3 / (1 / 2) ^ 2 + (10 * (1 / 2 : ℝ) * (1 - 1 / 2)) ^ 3 / (1 / 2) ^ 2 <
        jd2pDetRoundEnergy 1 1 1 (1 / 2) (1 / 2) 3 10 ρHalf 5 ∧
      ∀ p : ℕ, p ≤ 10 →
        (10 * (1 / 2 : ℝ)) ^ 3 / (3 / 4) ^ 2 +
            (10 * (1 / 2 : ℝ) * (1 - 1 / 2)) ^ 3 / (1 / 4) ^ 2 <
          jd2pDetRoundEnergy 1 1 1 (3 / 4) (1 / 4) 3 10 ρHalf p := by
  intro ρHalf
  have hρval : (ρHalf : ℝ) = 1 / 2 := rfl
  constructor
  · rw [jd2pDetRoundEnergy_def]
    have hlt := pow_mean_lt_integral_pow_binomial (n := 5) (ℓ := 3) (p := ρHalf)
      (by decide) (by decide) (by rw [hρval]; norm_num) (by rw [hρval]; norm_num)
    simp only [hρval] at hlt; norm_num at hlt ⊢; linarith
  · intro p hp
    rw [jd2pDetRoundEnergy_def]
    by_cases hp5 : p = 5
    · subst hp5
      have hlt := pow_mean_lt_integral_pow_binomial (n := 5) (ℓ := 3) (p := ρHalf)
        (by decide) (by decide) (by rw [hρval]; norm_num) (by rw [hρval]; norm_num)
      simp only [hρval] at hlt; norm_num at hlt ⊢; linarith
    · have hle := pow_mean_le_integral_pow_binomial (10 - p) ρHalf 3
      simp only [hρval] at hle
      interval_cases p <;> first | (norm_num at hle ⊢; linarith) | norm_num at hp5

/-- Repaired channel-adaptive upper bound: testing `optimalPrefetch` against `p = s * ρ ∈ [0, s]`
bounds `jd2pAdaptiveRoundUpper` by
`λ 𝔼[h⁻¹] α^ℓ ((s ρ)^ℓ / τ^{ℓ - 1} + (s ρ (1 - ρ) + ℓ / 2)^ℓ / t^{ℓ - 1})`. -/
theorem jd2pAdaptiveRoundUpper_le_expectedAcsTest {lam α τ t ℓ s ρ : ℝ} {μh : Measure ℝ}
    [IsProbabilityMeasure μh] (hh : ∀ᵐ h ∂μh, 0 < h) (hint : Integrable (fun h : ℝ ↦ h⁻¹) μh)
    (hlam : 0 ≤ lam) (hα : 0 ≤ α) (hτ : 0 < τ) (ht : 0 < t) (hℓ : 1 < ℓ) (hs : 0 ≤ s)
    (hρ : ρ ∈ Set.Icc 0 1) :
    jd2pAdaptiveRoundUpper lam α τ t ℓ s ρ μh ≤
      lam * invChannelMean μh * α ^ ℓ *
        ((s * ρ) ^ ℓ / τ ^ (ℓ - 1) + (s * ρ * (1 - ρ) + ℓ / 2) ^ ℓ / t ^ (ℓ - 1)) := by
  let ν := invChannelMean μh
  have hν : 0 ≤ ν := invChannelMean_nonneg (by filter_upwards [hh] with h hpos using hpos.le)
  have htest_mem : s * ρ ∈ Set.Icc 0 s := ⟨mul_nonneg hs hρ.1, mul_le_of_le_one_right hs hρ.2⟩
  let f : ℝ → ℝ := fun h ↦
    upperBoundPrefetchObj h ν τ t ℓ s ρ (optimalPrefetch h ν τ t ℓ s ρ)
  let c₁ : ℝ := (s * ρ) ^ ℓ / τ ^ (ℓ - 1)
  let c₂ : ℝ := ν / t ^ (ℓ - 1) * (s * ρ * (1 - ρ) + ℓ / 2) ^ ℓ
  let g : ℝ → ℝ := fun h ↦ c₁ * h⁻¹ + c₂
  have hg_int : Integrable g μh := (hint.const_mul c₁).add (integrable_const c₂)
  have hf_meas : Measurable f := by
    dsimp only [f]
    simp_rw [upperBoundPrefetchObj_def, optimalPrefetch_def, prop1PrefetchFormula_def,
      prefetchRatioParam_def]
    fun_prop
  have hfg_ae : ∀ᵐ h ∂μh, 0 ≤ f h ∧ f h ≤ g h := by
    filter_upwards [hh] with h hpos
    have hmem := (strict_min_optimalPrefetch hpos hν hτ ht hℓ hs hρ.1).1
    have hle := upperBoundPrefetchObj_optimalPrefetch_le hpos hν hτ ht hℓ hs hρ.1 htest_mem
    have hf0 : 0 ≤ f h := by
      dsimp only [f]; rw [upperBoundPrefetchObj_def]
      have hp0 : 0 ≤ optimalPrefetch h ν τ t ℓ s ρ := hmem.1
      have hsub0 : 0 ≤ s - optimalPrefetch h ν τ t ℓ s ρ := sub_nonneg.mpr hmem.2
      have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
      have hτp := Real.rpow_pos_of_pos hτ (ℓ - 1); have htp := Real.rpow_pos_of_pos ht (ℓ - 1)
      have hρ0 : 0 ≤ ρ := hρ.1
      positivity
    have hg_eq : upperBoundPrefetchObj h ν τ t ℓ s ρ (s * ρ) = g h := by
      rw [upperBoundPrefetchObj_def]; dsimp only [g, c₁, c₂]
      rw [show (s - s * ρ) * ρ + ℓ / 2 = s * ρ * (1 - ρ) + ℓ / 2 by ring]; ring
    exact ⟨hf0, hg_eq ▸ hle⟩
  have hf_int : Integrable f μh := hg_int.mono' hf_meas.aestronglyMeasurable
    (by filter_upwards [hfg_ae] with h ⟨hf0, hle⟩; rw [Real.norm_of_nonneg hf0]; exact hle)
  have hint_le : ∫ h, f h ∂μh ≤ ∫ h, g h ∂μh :=
    integral_mono_ae hf_int hg_int (by filter_upwards [hfg_ae] with h hh' using hh'.2)
  have hint_g : ∫ h, g h ∂μh = c₁ * ν + c₂ := by
    dsimp only [g]
    rw [integral_add (hint.const_mul c₁) (integrable_const c₂), integral_const_mul,
      ← invChannelMean_def]
    simp [ν]
  rw [jd2pAdaptiveRoundUpper_def]
  have hmul := mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_g)
    (mul_nonneg hlam (Real.rpow_nonneg hα ℓ))
  exact hmul.trans_eq (by dsimp only [f, c₁, c₂, ν]; ring)

/-- Repaired discrete integer-prefetch upper bound at `p = ⌈s * ρ⌉₊ ≤ s` via Ahle's binomial
raw-moment bound. -/
theorem jd2pDetRoundEnergy_ceil_le_expectedAcs {lam ν α τ t : ℝ} {ℓ s : ℕ} {ρ : unitInterval}
    (hlam : 0 ≤ lam) (hν : 0 ≤ ν) (hα : 0 ≤ α) (hτ : 0 < τ) (ht : 0 < t) (hℓ : 1 ≤ ℓ) :
    ⌈(s : ℝ) * (ρ : ℝ)⌉₊ ≤ s ∧
      jd2pDetRoundEnergy lam ν α τ t ℓ s ρ ⌈(s : ℝ) * (ρ : ℝ)⌉₊ ≤
        lam * ν * α ^ ℓ * (((s : ℝ) * (ρ : ℝ) + 1) ^ ℓ / τ ^ (ℓ - 1) +
          ((s : ℝ) * (ρ : ℝ) * (1 - (ρ : ℝ)) + (ℓ : ℝ) / 2) ^ ℓ / t ^ (ℓ - 1)) := by
  let p : ℕ := ⌈(s : ℝ) * (ρ : ℝ)⌉₊
  have hsρ_nn : 0 ≤ (s : ℝ) * (ρ : ℝ) := mul_nonneg (Nat.cast_nonneg s) ρ.2.1
  have hp_le_s : p ≤ s := Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg s) ρ.2.2)
  refine ⟨hp_le_s, ?_⟩
  rcases eq_or_lt_of_le hν with rfl | hν_pos
  · simp [jd2pDetRoundEnergy_def]
  · rw [jd2pDetRoundEnergy_eq_stochasticPrefetchObj hν_pos.ne']
    have hbridge := (stochasticPrefetchObj_le_upperBoundPrefetchObj (ρ := ρ) hlam hα
      (inv_pos.mpr hν_pos) hν_pos.le hτ ht hℓ hp_le_s).2
    rw [upperBoundPrefetchObj_def] at hbridge
    have hsub_ℓ : ((ℓ : ℝ) - 1) = ((ℓ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hℓ, Nat.cast_one]
    simp only [Real.rpow_natCast, hsub_ℓ] at hbridge
    have hp_ub : (p : ℝ) ≤ (s : ℝ) * (ρ : ℝ) + 1 := (Nat.ceil_lt_add_one hsρ_nn).le
    have hp_lb : (s : ℝ) * (ρ : ℝ) ≤ (p : ℝ) := Nat.le_ceil _
    have hpow1 : (p : ℝ) ^ ℓ ≤ ((s : ℝ) * (ρ : ℝ) + 1) ^ ℓ :=
      pow_le_pow_left₀ (Nat.cast_nonneg p) hp_ub ℓ
    have hrem : ((s : ℝ) - (p : ℝ)) * (ρ : ℝ) + (ℓ : ℝ) / 2 ≤
        (s : ℝ) * (ρ : ℝ) * (1 - (ρ : ℝ)) + (ℓ : ℝ) / 2 := by
      have : ((s : ℝ) - (p : ℝ)) * (ρ : ℝ) ≤
          ((s : ℝ) - (s : ℝ) * (ρ : ℝ)) * (ρ : ℝ) :=
        mul_le_mul_of_nonneg_right (sub_le_sub_left hp_lb (s : ℝ)) ρ.2.1
      linarith [show ((s : ℝ) - (s : ℝ) * (ρ : ℝ)) * (ρ : ℝ) =
        (s : ℝ) * (ρ : ℝ) * (1 - (ρ : ℝ)) by ring]
    have hrem_nn : 0 ≤ ((s : ℝ) - (p : ℝ)) * (ρ : ℝ) + (ℓ : ℝ) / 2 := by
      have hsp : (0 : ℝ) ≤ (s : ℝ) - (p : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hp_le_s)
      have hρ0 : (0 : ℝ) ≤ (ρ : ℝ) := ρ.2.1
      have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
      positivity
    have hpow2 : (((s : ℝ) - (p : ℝ)) * (ρ : ℝ) + (ℓ : ℝ) / 2) ^ ℓ ≤
        ((s : ℝ) * (ρ : ℝ) * (1 - (ρ : ℝ)) + (ℓ : ℝ) / 2) ^ ℓ :=
      pow_le_pow_left₀ hrem_nn hrem ℓ
    have hτ_pos : 0 < τ ^ (ℓ - 1) := pow_pos hτ (ℓ - 1)
    have ht_pos : 0 < t ^ (ℓ - 1) := pow_pos ht (ℓ - 1)
    have hterm1 : (p : ℝ) ^ ℓ / (ν⁻¹ * τ ^ (ℓ - 1)) ≤
        ν * (((s : ℝ) * (ρ : ℝ) + 1) ^ ℓ / τ ^ (ℓ - 1)) := by
      rw [show (p : ℝ) ^ ℓ / (ν⁻¹ * τ ^ (ℓ - 1)) = ν * ((p : ℝ) ^ ℓ / τ ^ (ℓ - 1)) by
        field_simp [hν_pos.ne', hτ_pos.ne']]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow1 hτ_pos.le) hν_pos.le
    have hterm2 : ν / t ^ (ℓ - 1) * (((s : ℝ) - (p : ℝ)) * (ρ : ℝ) + (ℓ : ℝ) / 2) ^ ℓ ≤
        ν * (((s : ℝ) * (ρ : ℝ) * (1 - (ρ : ℝ)) + (ℓ : ℝ) / 2) ^ ℓ / t ^ (ℓ - 1)) := by
      rw [div_mul_eq_mul_div, mul_div_assoc']
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hν_pos.le) ht_pos.le
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
      (mul_nonneg hlam (pow_nonneg hα ℓ))
    exact hbridge.trans (hsum.trans_eq (by ring))

/-- Normalized JD2P-to-OSC asymptotic energy-gain ratio
`((1 / γ)^{ℓ - 1} + (1 / (1 - γ))^{ℓ - 1} (1 - ρ)^ℓ) ρ^ℓ` for duration fraction `γ = τ / t₀`. -/
noncomputable def energyGainRatio (ℓ γ ρ : ℝ) : ℝ :=
  ((1 / γ) ^ (ℓ - 1) + (1 / (1 - γ)) ^ (ℓ - 1) * (1 - ρ) ^ ℓ) * ρ ^ ℓ
theorem energyGainRatio_def (ℓ γ ρ : ℝ) :
    energyGainRatio ℓ γ ρ =
      ((1 / γ) ^ (ℓ - 1) + (1 / (1 - γ)) ^ (ℓ - 1) * (1 - ρ) ^ ℓ) * ρ ^ ℓ := by rfl

/-- Counterexample at `(ℓ, ρ, γ) = (2, 1 / 2, 1 / 8)`: the high-`ρ` condition
`γ < 1 - (ρ (1 - ρ))^{ℓ / (ℓ - 1)}` (`1 / 8 < 15 / 16`) holds, yet
`energyGainRatio 2 (1 / 8) (1 / 2) = 29 / 14 > 1`. -/
theorem errata_eq24_insufficient_small_gamma :
    (1 / 8 : ℝ) ∈ Set.Ioo 0 1 ∧
      (1 / 8 : ℝ) < 1 - ((1 / 2 : ℝ) * (1 - 1 / 2)) ^ ((2 : ℝ) / (2 - 1)) ∧
      energyGainRatio 2 (1 / 8) (1 / 2) = 29 / 14 ∧
      1 < energyGainRatio 2 (1 / 8) (1 / 2) := by
  rw [energyGainRatio_def]; norm_num

/-- Exact normalization of the zero-shift JD2P surrogate against `oscRoundExpectedEnergy` for
`0 < τ < t₀`, `1 ≤ M`, and `0 ≤ s ≤ M`, with equality to `energyGainRatio` at `s = M`. -/
theorem energyGainRatio_normalization {lam ν α t₀ τ ℓ s ρ : ℝ} {M : ℕ}
    (hlam : 0 < lam) (hν : 0 < ν) (hα : 0 < α) (hτ : 0 < τ) (hτt₀ : τ < t₀) (hℓ : 1 < ℓ)
    (hM : 1 ≤ M) (hs0 : 0 ≤ s) (hsM : s ≤ (M : ℝ)) (hρ : ρ ∈ Set.Icc 0 1) :
    let eSurr := lam * ν * α ^ ℓ * (1 / τ ^ (ℓ - 1) + (1 - ρ) ^ ℓ / (t₀ - τ) ^ (ℓ - 1)) *
      (s * ρ) ^ ℓ
    eSurr / oscRoundExpectedEnergy lam ν α t₀ ℓ M =
        (s / (M : ℝ)) ^ ℓ * energyGainRatio ℓ (τ / t₀) ρ ∧
      (s / (M : ℝ)) ^ ℓ * energyGainRatio ℓ (τ / t₀) ρ ≤ energyGainRatio ℓ (τ / t₀) ρ ∧
      (s = (M : ℝ) →
        eSurr / oscRoundExpectedEnergy lam ν α t₀ ℓ M = energyGainRatio ℓ (τ / t₀) ρ) := by
  intro eSurr
  have ht₀ : 0 < t₀ := hτ.trans hτt₀
  have ht : 0 < t₀ - τ := sub_pos.mpr hτt₀
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have h1 : (1 / (τ / t₀)) ^ (ℓ - 1) = t₀ ^ (ℓ - 1) / τ ^ (ℓ - 1) := by
    rw [one_div, inv_div, Real.div_rpow ht₀.le hτ.le]
  have h2 : (1 / (1 - τ / t₀)) ^ (ℓ - 1) = t₀ ^ (ℓ - 1) / (t₀ - τ) ^ (ℓ - 1) := by
    rw [show 1 - τ / t₀ = (t₀ - τ) / t₀ by field_simp [ht₀.ne'], one_div, inv_div,
      Real.div_rpow ht₀.le ht.le]
  have heq : eSurr / oscRoundExpectedEnergy lam ν α t₀ ℓ M =
      (s / (M : ℝ)) ^ ℓ * energyGainRatio ℓ (τ / t₀) ρ := by
    dsimp only [eSurr]
    rw [oscRoundExpectedEnergy_def, energyGainRatio_def, Real.mul_rpow hs0 hρ.1,
      Real.mul_rpow hα.le hMpos.le, Real.div_rpow hs0 hMpos.le, h1, h2]
    have hc1 := (Real.rpow_pos_of_pos hα ℓ).ne'; have hc2 := (Real.rpow_pos_of_pos hMpos ℓ).ne'
    have hc3 := (Real.rpow_pos_of_pos ht₀ (ℓ - 1)).ne'
    have hc4 := (Real.rpow_pos_of_pos hτ (ℓ - 1)).ne'
    have hc5 := (Real.rpow_pos_of_pos ht (ℓ - 1)).ne'
    field_simp [hlam.ne', hν.ne', hc1, hc2, hc3, hc4, hc5]
  have hgain_nn : 0 ≤ energyGainRatio ℓ (τ / t₀) ρ := by
    rw [energyGainRatio_def, h1, h2]
    have := Real.rpow_pos_of_pos ht₀ (ℓ - 1); have := Real.rpow_pos_of_pos hτ (ℓ - 1)
    have := Real.rpow_pos_of_pos ht (ℓ - 1); have := hρ.1
    positivity
  have hratio_le : (s / (M : ℝ)) ^ ℓ ≤ 1 := by
    calc (s / (M : ℝ)) ^ ℓ ≤ (1 : ℝ) ^ ℓ :=
          Real.rpow_le_rpow (div_nonneg hs0 hMpos.le) ((div_le_one hMpos).mpr hsM)
            (zero_lt_one.trans hℓ).le
      _ = 1 := Real.one_rpow ℓ
  refine ⟨heq, (mul_le_mul_of_nonneg_right hratio_le hgain_nn).trans_eq (one_mul _), fun hs ↦ ?_⟩
  rw [heq, hs, div_self hMpos.ne', Real.one_rpow, one_mul]

/-- Exact equivalence for the dominant high-`ρ` second term of `energyGainRatio`: for
`γ ∈ (0, 1)`, `ρ ∈ [0, 1]`, and `1 < ℓ`, `((1 / (1 - γ))^{ℓ - 1} (1 - ρ)^ℓ) ρ^ℓ < 1` iff
`γ < 1 - (ρ (1 - ρ))^{ℓ / (ℓ - 1)}`. -/
theorem secondTerm_lt_one_iff_condition {ℓ γ ρ : ℝ} (hγ : γ ∈ Set.Ioo 0 1)
    (hρ : ρ ∈ Set.Icc 0 1) (hℓ : 1 < ℓ) :
    ((1 / (1 - γ)) ^ (ℓ - 1) * (1 - ρ) ^ ℓ) * ρ ^ ℓ < 1 ↔
      γ < 1 - (ρ * (1 - ρ)) ^ (ℓ / (ℓ - 1)) := by
  let u := ρ * (1 - ρ)
  have hu : 0 ≤ u := mul_nonneg hρ.1 (sub_nonneg.mpr hρ.2)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hsub : 0 < ℓ - 1 := sub_pos.mpr hℓ
  have hlhs : ((1 / (1 - γ)) ^ (ℓ - 1) * (1 - ρ) ^ ℓ) * ρ ^ ℓ = u ^ ℓ / (1 - γ) ^ (ℓ - 1) := by
    rw [mul_assoc, ← Real.mul_rpow (sub_nonneg.mpr hρ.2) hρ.1, mul_comm (1 - ρ) ρ,
      Real.div_rpow zero_le_one h1γ.le, Real.one_rpow]
    dsimp only [u]; ring
  have hpow : (u ^ (ℓ / (ℓ - 1))) ^ (ℓ - 1) = u ^ ℓ := by
    rw [← Real.rpow_mul hu, div_mul_cancel₀ ℓ hsub.ne']
  rw [hlhs, div_lt_one (Real.rpow_pos_of_pos h1γ _), ← hpow,
    Real.rpow_lt_rpow_iff (Real.rpow_nonneg hu _) h1γ.le hsub]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Necessity of both endpoint conditions whenever `energyGainRatio ℓ γ ρ < 1` (`γ, ρ ∈ (0, 1)`,
`1 < ℓ`). -/
theorem condition_of_energyGainRatio_lt_one {ℓ γ ρ : ℝ} (hγ : γ ∈ Set.Ioo 0 1)
    (hρ : ρ ∈ Set.Ioo 0 1) (hℓ : 1 < ℓ) (hlt : energyGainRatio ℓ γ ρ < 1) :
    γ < 1 - (ρ * (1 - ρ)) ^ (ℓ / (ℓ - 1)) ∧ ρ ^ (ℓ / (ℓ - 1)) < γ := by
  rw [energyGainRatio_def, add_mul] at hlt
  have hsub : 0 < ℓ - 1 := sub_pos.mpr hℓ
  have h1_pos : 0 < (1 / γ) ^ (ℓ - 1) * ρ ^ ℓ :=
    mul_pos (Real.rpow_pos_of_pos (div_pos one_pos hγ.1) _) (Real.rpow_pos_of_pos hρ.1 _)
  have h2_pos : 0 < (1 / (1 - γ)) ^ (ℓ - 1) * (1 - ρ) ^ ℓ * ρ ^ ℓ :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (div_pos one_pos (sub_pos.mpr hγ.2)) _)
      (Real.rpow_pos_of_pos (sub_pos.mpr hρ.2) _)) (Real.rpow_pos_of_pos hρ.1 _)
  refine ⟨(secondTerm_lt_one_iff_condition hγ ⟨hρ.1.le, hρ.2.le⟩ hℓ).mp (by linarith), ?_⟩
  have hfirst : ρ ^ ℓ / γ ^ (ℓ - 1) < 1 := by
    have : (1 / γ) ^ (ℓ - 1) * ρ ^ ℓ < 1 := by linarith
    rwa [Real.div_rpow zero_le_one hγ.1.le, Real.one_rpow, one_div_mul_eq_div] at this
  rw [div_lt_one (Real.rpow_pos_of_pos hγ.1 _),
    show ρ ^ ℓ = (ρ ^ (ℓ / (ℓ - 1))) ^ (ℓ - 1) by
      rw [← Real.rpow_mul hρ.1.le, div_mul_cancel₀ ℓ hsub.ne'],
    Real.rpow_lt_rpow_iff (Real.rpow_nonneg hρ.1.le _) hγ.1.le hsub] at hfirst
  exact hfirst

/-- Sharp global minimum of `energyGainRatio ℓ · ρ` over `γ ∈ (0, 1)` (`ρ ∈ [0, 1)`, `1 < ℓ`): at
`γ = 1 / (2 - ρ) ∈ (0, 1)`, `energyGainRatio` attains its minimum `(ρ (2 - ρ))^ℓ < 1`. -/
theorem isMinOn_energyGainRatio_inv_two_sub {ℓ ρ : ℝ} (hρ : ρ ∈ Set.Ico 0 1) (hℓ : 1 < ℓ) :
    1 / (2 - ρ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      energyGainRatio ℓ (1 / (2 - ρ)) ρ = (ρ * (2 - ρ)) ^ ℓ ∧
      (ρ * (2 - ρ)) ^ ℓ < 1 ∧
      IsMinOn (fun γ ↦ energyGainRatio ℓ γ ρ) (Set.Ioo 0 1) (1 / (2 - ρ)) := by
  have h2ρ : 1 < 2 - ρ := by linarith [hρ.2]
  have h2ρ_pos : 0 < 2 - ρ := zero_lt_one.trans h2ρ
  have hmem : 1 / (2 - ρ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos one_pos h2ρ_pos, (div_lt_one h2ρ_pos).mpr h2ρ⟩
  have hterm_id {z : ℝ} (hz : 0 < z) (a : ℝ) (ha : 0 ≤ a) :
      z * (a / z) ^ ℓ = (1 / z) ^ (ℓ - 1) * a ^ ℓ := by
    rw [Real.div_rpow ha hz.le, Real.div_rpow zero_le_one hz.le, Real.one_rpow,
      show z ^ ℓ = z ^ (ℓ - 1) * z by rw [← Real.rpow_add_one hz.ne']; ring_nf]
    have hzne : z ^ (ℓ - 1) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
    field_simp [hz.ne', hzne]
  have hval : energyGainRatio ℓ (1 / (2 - ρ)) ρ = (ρ * (2 - ρ)) ^ ℓ := by
    have h1m : 1 - 1 / (2 - ρ) = (1 - ρ) / (2 - ρ) := by field_simp [h2ρ_pos.ne']; ring
    have h1m_pos : 0 < 1 - 1 / (2 - ρ) := sub_pos.mpr hmem.2
    rw [energyGainRatio_def, add_mul, mul_assoc ((1 / (1 - (1 / (2 - ρ)))) ^ (ℓ - 1)),
      ← Real.mul_rpow (sub_nonneg.mpr hρ.2.le) hρ.1, mul_comm (1 - ρ) ρ,
      ← hterm_id hmem.1 ρ hρ.1, ← hterm_id h1m_pos (ρ * (1 - ρ))
        (mul_nonneg hρ.1 (sub_nonneg.mpr hρ.2.le))]
    have hq1 : ρ / (1 / (2 - ρ)) = ρ * (2 - ρ) := by field_simp [h2ρ_pos.ne']
    have hq2 : ρ * (1 - ρ) / (1 - 1 / (2 - ρ)) = ρ * (2 - ρ) := by
      rw [h1m]; field_simp [h2ρ_pos.ne', (sub_pos.mpr hρ.2).ne']
    rw [hq1, hq2]; ring
  have hlt1 : (ρ * (2 - ρ)) ^ ℓ < 1 := by
    have hprod_lt : ρ * (2 - ρ) < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr hρ.2)]
    calc (ρ * (2 - ρ)) ^ ℓ < (1 : ℝ) ^ ℓ :=
          Real.rpow_lt_rpow (mul_nonneg hρ.1 h2ρ_pos.le) hprod_lt (zero_lt_one.trans hℓ)
      _ = 1 := Real.one_rpow ℓ
  refine ⟨hmem, hval, hlt1, fun γ hγ ↦ ?_⟩
  change energyGainRatio ℓ (1 / (2 - ρ)) ρ ≤ energyGainRatio ℓ γ ρ
  rw [hval, energyGainRatio_def, add_mul, mul_assoc ((1 / (1 - γ)) ^ (ℓ - 1)),
    ← Real.mul_rpow (sub_nonneg.mpr hρ.2.le) hρ.1, mul_comm (1 - ρ) ρ, ← hterm_id hγ.1 ρ hρ.1,
    ← hterm_id (sub_pos.mpr hγ.2) (ρ * (1 - ρ)) (mul_nonneg hρ.1 (sub_nonneg.mpr hρ.2.le))]
  have hu₁ : ρ / γ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (div_nonneg hρ.1 hγ.1.le)
  have hu₂ : ρ * (1 - ρ) / (1 - γ) ∈ Set.Ici (0 : ℝ) :=
    Set.mem_Ici.mpr (div_nonneg (mul_nonneg hρ.1 (sub_nonneg.mpr hρ.2.le)) (sub_pos.mpr hγ.2).le)
  have hj := (convexOn_rpow hℓ.le).2 hu₁ hu₂ hγ.1.le (sub_pos.mpr hγ.2).le (add_sub_cancel γ 1)
  simp only [smul_eq_mul] at hj
  have hcomb : γ * (ρ / γ) + (1 - γ) * (ρ * (1 - ρ) / (1 - γ)) = ρ * (2 - ρ) := by
    field_simp [hγ.1.ne', (sub_pos.mpr hγ.2).ne']; ring
  rwa [hcomb] at hj

/-- Quadratic upper bound `ρ * (1 - ρ) ≤ 1 / 4` on `ℝ`, attained at `ρ = 1 / 2`. -/
theorem mul_one_sub_le_one_fourth (ρ : ℝ) : ρ * (1 - ρ) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (ρ - 1 / 2)]

/-- Universal lower bound `1 - (1 / 4)^{ℓ / (ℓ - 1)} ≤ 1 - (ρ (1 - ρ))^{ℓ / (ℓ - 1)}` for
`ρ ∈ [0, 1]` and `1 < ℓ`. -/
theorem one_sub_one_fourth_rpow_le_condition {ρ ℓ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hℓ : 1 < ℓ) :
    1 - (1 / 4 : ℝ) ^ (ℓ / (ℓ - 1)) ≤ 1 - (ρ * (1 - ρ)) ^ (ℓ / (ℓ - 1)) := by
  have hexp : 0 ≤ ℓ / (ℓ - 1) := div_nonneg (zero_lt_one.trans hℓ).le (sub_pos.mpr hℓ).le
  linarith [Real.rpow_le_rpow (mul_nonneg h0 (sub_nonneg.mpr h1))
    (mul_one_sub_le_one_fourth ρ) hexp]

/-- Exact evaluations of the universal duration-fraction threshold `1 - (1 / 4)^{ℓ / (ℓ - 1)}` at
`ℓ = 2` (`15 / 16`) and `ℓ = 3` (`7 / 8`). -/
theorem condition_universal_lower_bound_two_three :
    1 - (1 / 4 : ℝ) ^ ((2 : ℝ) / (2 - 1)) = 15 / 16 ∧
      1 - (1 / 4 : ℝ) ^ ((3 : ℝ) / (3 - 1)) = 7 / 8 := by
  refine ⟨by norm_num, ?_⟩
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (1 / 2) 2,
    ← Real.rpow_mul (by norm_num)]; norm_num

/-! ### 4. End-to-End Multi-Round JD2P Intended-Domain Non-Vacuity Theorem -/

/-- Concrete multi-round JD2P system witness at `(D, F, M, C, K, ℓ) = (4, 3, 4, 3, 2, 3)` jointly
verifying feature prefix/zero-padding round-trip, Gaussian Mahalanobis ellipsoid coverage and
`svmOverlapThreshold` attainment, negative-entropy and posterior-gap clarity metrics, empirical
threshold calibration, strict multi-round data deepening, exact interior optimal prefetching
`optimalPrefetch = prop1PrefetchFormula = 10 / 9`, and strict total expected energy savings over
OSC. -/
theorem exists_intended_domain_jd2p_witness :
    ∃ (d : Fin 4 → EuclideanSpace ℝ (Fin 4)) (x : Fin 4 → EuclideanSpace ℝ (Fin 3))
      (c : Fin 4 → Fin 3) (pPost : Fin 4 → PMF (Fin 3))
      (β : ℕ → Fin 4 → ℝ) (βBar : ℕ → ℝ) (w₁ : EuclideanSpace ℝ (Fin 1)),
      (∀ m, d m ≠ 0 ∧ featurePrefix 3 (by decide) (d m) = x m ∧ ‖d m‖ = ‖x m‖) ∧
      w₁ ≠ 0 ∧
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ)).real
        (mahalanobisRegion 0 1 (mahalanobisThreshold 1 (1 / 2))) = 1 / 2 ∧
      (∃ xStar ∈ mahalanobisRegion (0 : EuclideanSpace ℝ (Fin 1)) 1
            (mahalanobisThreshold 1 (1 / 2)) ∩
          mahalanobisRegion 0 1 (mahalanobisThreshold 1 (1 / 2)),
        svmClarity w₁ 0 xStar = svmOverlapThreshold w₁ 0 0 1 0 1 (1 / 2)) ∧
      negEntropyClarity (pPost 3) = -Real.log 3 ∧
      (∀ m, β 1 m = posteriorGapClarity (pPost m)) ∧
      βBar 1 = dnnEmpiricalThreshold Finset.univ (fun m ↦ dnnPredict (pPost m)) c (β 1) (1 / 4) ∧
      #(ccsRound 4 β βBar 1) = 3 ∧ #(acsSet 4 β βBar 2) = 1 ∧
      deepeningRatio 4 2 β βBar = 5 / 8 ∧
      0 < deepeningRatio 4 2 β βBar ∧ deepeningRatio 4 2 β βBar < 1 ∧
      optimalPrefetch 1 1 (1 / 2) (1 / 2) 3 4 (1 / 4) =
        prop1PrefetchFormula 1 1 (1 / 2) (1 / 2) 3 4 (1 / 4) ∧
      optimalPrefetch 1 1 (1 / 2) (1 / 2) 3 4 (1 / 4) = 10 / 9 ∧
      jd2pTotalExpectedEnergy 1 1 1 (1 / 2) 3 4 2
          (fun _ ↦ jd2pAdaptiveRoundUpper 1 1 (1 / 2) (1 / 2) 3 4 (1 / 4) (Measure.dirac 1)) <
        oscTotalExpectedEnergy 1 1 1 1 (1 / 2) 3 4 2 := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun m ↦
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i ↦ ((m.val + 1 : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ))
  let d : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun m ↦ zeroPadFeatures (by decide : 3 ≤ 4) (x m)
  let c : Fin 4 → Fin 3 := ![0, 0, 0, 1]
  let pPost : Fin 4 → PMF (Fin 3) :=
    ![PMF.pure 0, PMF.pure 0, PMF.pure 0, PMF.uniformFintype (Fin 3)]
  let β : ℕ → Fin 4 → ℝ := fun _ m ↦ posteriorGapClarity (pPost m)
  let cHat : Fin 4 → Fin 3 := fun m ↦ dnnPredict (pPost m)
  let βBar : ℕ → ℝ := fun _ ↦ dnnEmpiricalThreshold Finset.univ cHat c (β 1) (1 / 4)
  let w₁ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
  have hd : ∀ m, d m ≠ 0 ∧ featurePrefix 3 (by decide) (d m) = x m ∧ ‖d m‖ = ‖x m‖ := fun m ↦ by
    refine ⟨fun h0 ↦ ?_, featurePrefix_zeroPadFeatures (by decide) (x m),
      norm_zeroPadFeatures (by decide) (x m)⟩
    have hm0 : featurePrefix 3 (by decide) (d m) 0 = 0 := by rw [h0]; simp
    rw [featurePrefix_zeroPadFeatures] at hm0
    have hval : ((m.val + 1 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) = 0 := hm0
    have hpos : 0 < ((m.val + 1 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hw₁ : w₁ ≠ 0 := fun h0 ↦ by
    have hw0 : w₁ 0 = 0 := by rw [h0]; simp
    exact one_ne_zero hw0
  have hcov : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)).real
        (mahalanobisRegion 0 1 (mahalanobisThreshold 1 (1 / 2))) = 1 / 2 := by
    rw [mahalanobisRegion_def]
    exact gaussian_mahalanobisDist_le_threshold_eq (by decide) 0 Matrix.PosDef.one (by norm_num)
  have hne_ov : (mahalanobisRegion (0 : EuclideanSpace ℝ (Fin 1)) 1
      (mahalanobisThreshold 1 (1 / 2)) ∩
      mahalanobisRegion 0 1 (mahalanobisThreshold 1 (1 / 2))).Nonempty :=
    ⟨0, center_mem_mahalanobisRegion 0 1 (mahalanobisThreshold_nonneg 1 (1 / 2)),
      center_mem_mahalanobisRegion 0 1 (mahalanobisThreshold_nonneg 1 (1 / 2))⟩
  obtain ⟨xStar, hxStar, -, hxStar_eq⟩ :=
    exists_isMaxOn_svmOverlapThreshold w₁ 0 Matrix.PosDef.one Matrix.PosDef.one hne_ov
  have hent : negEntropyClarity (pPost 3) = -Real.log 3 := by
    dsimp only [pPost, Matrix.cons_val_three]
    exact (negEntropyClarity_uniform (C := 3)).trans (by norm_num)
  have hpred_unif : dnnPredict (PMF.uniformFintype (Fin 3)) = 0 := by
    rw [dnnPredict_def]
    apply le_antisymm (Finset.min'_le _ 0 (by simp [PMF.uniformFintype_apply])) (Fin.zero_le _)
  have hcHat : ∀ m : Fin 4, cHat m = 0 := fun m ↦ by
    fin_cases m <;> simp [cHat, pPost, hpred_unif]
  have hβ_vals : β 1 0 = 1 ∧ β 1 1 = 1 ∧ β 1 2 = 1 ∧ β 1 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [β, pPost, posteriorGapClarity_pure (by decide : 2 ≤ 3)]
  have herr_set : Finset.univ.filter (fun m : Fin 4 ↦ cHat m ≠ c m) = {3} := by
    ext m; fin_cases m <;> simp [hcHat, c]
  have herr_rate : empiricalErrorRate Finset.univ cHat c = 1 / 4 := by
    rw [empiricalErrorRate_def, herr_set]; norm_num
  obtain ⟨mStar, -, hmNe, hβBar_eq⟩ :=
    (le_empiricalErrorClarity_dnnEmpiricalThreshold Finset.univ_nonempty cHat c (β 1)
      ⟨by norm_num, herr_rate.symm.le⟩).2.2
  have hmStar3 : mStar = 3 := by
    have : mStar ∈ Finset.univ.filter (fun m : Fin 4 ↦ cHat m ≠ c m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmNe⟩
    rwa [herr_set, Finset.mem_singleton] at this
  have hβBar0 : βBar 1 = 0 := by dsimp only [βBar]; rw [hβBar_eq, hmStar3, hβ_vals.2.2.2]
  have hacs2 : acsSet 4 β βBar 2 = {3} := by
    ext m; rw [acsSet_succ 4 β βBar le_rfl, mem_acsNext, acsSet_one, hβBar0]
    fin_cases m <;> simp [hβ_vals.1, hβ_vals.2.1, hβ_vals.2.2.1, hβ_vals.2.2.2]
  have hcard_acs2 : #(acsSet 4 β βBar 2) = 1 := by rw [hacs2]; rfl
  have hcard_ccs1 : #(ccsRound 4 β βBar 1) = 3 := by
    have hpart := sum_card_ccsRound_add_card_acsSet 4 β βBar 1
    simp only [Finset.Icc_self, Finset.sum_singleton, hcard_acs2] at hpart; omega
  have hdeep : deepeningRatio 4 2 β βBar = 5 / 8 := by
    rw [deepeningRatio_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by decide), acsSet_one, hcard_acs2]; norm_num
  have hφ1 : prefetchRatioParam 1 1 (1 / 2) (1 / 2) 3 = 1 := by
    rw [prefetchRatioParam_def]; norm_num
  have hr12 : (1 / 4 : ℝ) ^ ((1 : ℝ) / (3 - 1)) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (1 / 2) 2,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hr32 : (1 / 4 : ℝ) ^ ((3 : ℝ) / (3 - 1)) = 1 / 8 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (1 / 2) 2,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hp109 : prop1PrefetchFormula 1 1 (1 / 2) (1 / 2) 3 4 (1 / 4) = 10 / 9 := by
    rw [prop1PrefetchFormula_def, hφ1, hr12, hr32]; norm_num
  have hopt109 : optimalPrefetch 1 1 (1 / 2) (1 / 2) 3 4 (1 / 4) = 10 / 9 := by
    rw [optimalPrefetch_def, hp109]; norm_num
  have hinv_dirac : invChannelMean (Measure.dirac (1 : ℝ)) = 1 := by
    rw [invChannelMean_def, integral_dirac]; norm_num
  have hadapt_lt : jd2pAdaptiveRoundUpper 1 1 (1 / 2) (1 / 2) 3 4 (1 / 4) (Measure.dirac 1) <
      oscRoundExpectedEnergy 1 1 1 1 3 4 := by
    have hpos_ae : ∀ᵐ h ∂Measure.dirac (1 : ℝ), 0 < h := by
      rw [ae_iff, Measure.dirac_apply' (1 : ℝ) (by measurability : MeasurableSet {a : ℝ | ¬0 < a})]
      simp
    have hub := jd2pAdaptiveRoundUpper_le_expectedAcsTest (lam := 1) (α := 1) (τ := 1 / 2)
      (t := 1 / 2) (ℓ := 3) (s := 4) (ρ := 1 / 4) (μh := Measure.dirac (1 : ℝ))
      hpos_ae (integrable_dirac (by norm_num))
      zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩
    rw [hinv_dirac] at hub; rw [oscRoundExpectedEnergy_def]; norm_num at hub ⊢; linarith
  have htot_lt := jd2pTotal_lt_oscTotal_of_pairwise (tK := 1 / 2) (by decide : 2 ≤ 2) rfl rfl
    (fun k _ ↦ hadapt_lt)
  exact ⟨d, x, c, pPost, β, βBar, w₁, hd, hw₁, hcov, ⟨xStar, hxStar, hxStar_eq⟩, hent,
    fun _ ↦ rfl, rfl, hcard_ccs1, hcard_acs2, hdeep, by linarith, by linarith,
    hopt109.trans hp109.symm, hopt109, htot_lt⟩

end Papers.arxiv_2402_11925
