module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban, "Risk-Controlled Post-Processing of
Decision Policies", arXiv:2605.06479 (v1), https://arxiv.org/abs/2605.06479. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2605_06479.PopulationOracle
public import Papers.arxiv_2605_06479.RankDefs

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Population Near-Optimality Constants, Remarks, and Exact-Safe Value

This module formalizes the near-optimality schedules, threshold-disagreement modulus remark,
drift-condition interpretation remark, and exact-safe population optimal value theorem (without an
atomlessness assumption) from Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar Dobriban,
*"Risk-Controlled Post-Processing of Decision Policies"* (`arXiv:2605.06479v1`), proved under
standard Lean axioms:

- **Constants and schedules** (Appendix C.1 and C.3):
  `Papers.«arxiv-2605.06479».constC4`, `Papers.«arxiv-2605.06479».constC5`,
  `Papers.«arxiv-2605.06479».constC6`, `Papers.«arxiv-2605.06479».nearOptEpsN`,
  `Papers.«arxiv-2605.06479».nearOptNuN`, `Papers.«arxiv-2605.06479».nearOptEtaN`, and the
  explicit upper bound `Papers.«arxiv-2605.06479».nearOptEtaN_le_const`.
- **Threshold-disagreement modulus** (Remark in Appendix C.3):
  `Papers.«arxiv-2605.06479».thresholdDisagreement_le_add`,
  `Papers.«arxiv-2605.06479».thresholdDisagreement_add_le_modulus`,
  `Papers.«arxiv-2605.06479».thresholdDisagreement_le_modulus`,
  `Papers.«arxiv-2605.06479».thresholdDisagreement_le_thresholdApproxError`, and
  `Papers.«arxiv-2605.06479».thresholdApproxError_le_of_bddDensity`.
- **Drift-condition interpretation** (Remark in Section 4.1):
  `Papers.«arxiv-2605.06479».trueSwitchBenefit`,
  `Papers.«arxiv-2605.06479».trueSwitchBenefit_oracleFallback`,
  `Papers.«arxiv-2605.06479».condExp_driftVar_ae_eq_trueSwitchBenefit`,
  `Papers.«arxiv-2605.06479».condExp_driftVar_ae_eq_condExp_trueSwitchBenefit`, and
  `Papers.«arxiv-2605.06479».oracle_drift_cond`.
- **Exact-safe population optimal value without atomlessness** (Appendix D.9):
  `Papers.«arxiv-2605.06479».condViolationRisk_eq_zero_of_isExactSafe`,
  `Papers.«arxiv-2605.06479».minCondRisk_eq_zero_of_isExactSafe`,
  `Papers.«arxiv-2605.06479».oracleScore_eq_baselineRisk_of_isExactSafe`,
  `Papers.«arxiv-2605.06479».oracleRiskCurve_mono`,
  `Papers.«arxiv-2605.06479».oracleRiskCurve_eq_setIntegral_baselineRisk`,
  `Papers.«arxiv-2605.06479».oracleRiskCurve_eq_setIntegral_oracleScore`, and
  `Papers.«arxiv-2605.06479».populationOptimalValue_eq_of_exactSafe_crossing`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2605.06479v1`):
- Appendix C.1 (`\ref{app:constants}`) and C.3 (`\ref{app:near-optimality-full}`,
  `\ref{thm:near-opt}`): constants $C_4, C_5, C_6$, schedules $\varepsilon_n(\delta),
  \nu_n(\delta), \eta_n(\delta)$, and threshold-disagreement remark.
- Section 4.1: Remark on interpretation of the drift condition.
- Appendix D.9 (`\ref{sec:proof-thm-near-opt}`): exact-safe optimal value
  $J^* = \mathbb{P}(\Delta(X) < \tau^*)$ without atomlessness.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_06479

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter Function
open scoped ENNReal NNReal Topology

section ConstantsAndSchedules

/-- Constant $C_4 := \sqrt{2}\,L_J / C_R$ in the near-optimality bound. -/
@[expose] def constC4 (L_J C_R : ℝ) : ℝ :=
  Real.sqrt 2 * L_J / C_R

theorem constC4_def (L_J C_R : ℝ) :
    constC4 L_J C_R = Real.sqrt 2 * L_J / C_R :=
  rfl

theorem constC4_nonneg {L_J C_R : ℝ} (hL : 0 ≤ L_J) (hC : 0 < C_R) :
    0 ≤ constC4 L_J C_R := by
  rw [constC4_def]
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hL) hC.le

/-- Constant $C_5 := 2 L_J / C_R$ in the near-optimality bound. -/
@[expose] def constC5 (L_J C_R : ℝ) : ℝ :=
  2 * L_J / C_R

theorem constC5_def (L_J C_R : ℝ) :
    constC5 L_J C_R = 2 * L_J / C_R :=
  rfl

theorem constC5_nonneg {L_J C_R : ℝ} (hL : 0 ≤ L_J) (hC : 0 < C_R) :
    0 ≤ constC5 L_J C_R := by
  rw [constC5_def]
  exact div_nonneg (mul_nonneg zero_le_two hL) hC.le

/-- Constant $C_6 := 1 + L_J / C_R$ in the near-optimality bound. -/
@[expose] def constC6 (L_J C_R : ℝ) : ℝ :=
  1 + L_J / C_R

theorem constC6_def (L_J C_R : ℝ) :
    constC6 L_J C_R = 1 + L_J / C_R :=
  rfl

theorem constC6_nonneg {L_J C_R : ℝ} (hL : 0 ≤ L_J) (hC : 0 < C_R) :
    0 ≤ constC6 L_J C_R := by
  rw [constC6_def]
  exact add_nonneg zero_le_one (div_nonneg hL hC.le)

/-- Uniform bumped-risk approximation schedule
$\varepsilon_n(\delta) := \frac{n}{n+1}\varepsilon_{1,n}(\delta) + \frac{1}{n+1} +
\varepsilon_\Delta$. -/
@[expose] def nearOptEpsN (n : ℕ) (pHat δ epsDelta : ℝ) : ℝ :=
  (n : ℝ) / (n + 1 : ℝ) * adaptiveConcBound n pHat δ + 1 / (n + 1 : ℝ) + epsDelta

theorem nearOptEpsN_def (n : ℕ) (pHat δ epsDelta : ℝ) :
    nearOptEpsN n pHat δ epsDelta =
      (n : ℝ) / (n + 1 : ℝ) * adaptiveConcBound n pHat δ + 1 / (n + 1 : ℝ) + epsDelta :=
  rfl

/-- Threshold deviation schedule $\nu_n(\delta) := C_R^{-1}(\varepsilon_n(\delta) +
\frac{1}{n+1})$. -/
@[expose] def nearOptNuN (n : ℕ) (C_R pHat δ epsDelta : ℝ) : ℝ :=
  C_R⁻¹ * (nearOptEpsN n pHat δ epsDelta + 1 / (n + 1 : ℝ))

theorem nearOptNuN_def (n : ℕ) (C_R pHat δ epsDelta : ℝ) :
    nearOptNuN n C_R pHat δ epsDelta =
      C_R⁻¹ * (nearOptEpsN n pHat δ epsDelta + 1 / (n + 1 : ℝ)) :=
  rfl

/-- Agreement sub-optimality schedule $\eta_n(\delta) := L_J \nu_n(\delta) +
\varepsilon_\Delta$. -/
@[expose] def nearOptEtaN (n : ℕ) (L_J C_R pHat δ epsDelta : ℝ) : ℝ :=
  L_J * nearOptNuN n C_R pHat δ epsDelta + epsDelta

theorem nearOptEtaN_def (n : ℕ) (L_J C_R pHat δ epsDelta : ℝ) :
    nearOptEtaN n L_J C_R pHat δ epsDelta =
      L_J * nearOptNuN n C_R pHat δ epsDelta + epsDelta :=
  rfl

private theorem adaptiveConcBound_nonneg (n : ℕ) (pHat δ : ℝ) :
    0 ≤ adaptiveConcBound n pHat δ := by
  rw [adaptiveConcBound_def]
  exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem nearOptEpsN_nonneg (n : ℕ) (pHat δ : ℝ) {epsDelta : ℝ} (heps : 0 ≤ epsDelta) :
    0 ≤ nearOptEpsN n pHat δ epsDelta := by
  rw [nearOptEpsN_def]
  have h1 : 0 ≤ (n : ℝ) / (n + 1 : ℝ) * adaptiveConcBound n pHat δ :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity))
      (adaptiveConcBound_nonneg n pHat δ)
  have h2 : 0 ≤ (1 : ℝ) / (n + 1 : ℝ) := by positivity
  linarith

theorem nearOptNuN_nonneg (n : ℕ) {C_R : ℝ} (hC : 0 < C_R) (pHat δ : ℝ) {epsDelta : ℝ}
    (heps : 0 ≤ epsDelta) :
    0 ≤ nearOptNuN n C_R pHat δ epsDelta := by
  rw [nearOptNuN_def]
  exact mul_nonneg (inv_nonneg.mpr hC.le)
    (add_nonneg (nearOptEpsN_nonneg n pHat δ heps) (by positivity))

theorem nearOptEtaN_nonneg (n : ℕ) {L_J C_R : ℝ} (hL : 0 ≤ L_J) (hC : 0 < C_R) (pHat δ : ℝ)
    {epsDelta : ℝ} (heps : 0 ≤ epsDelta) :
    0 ≤ nearOptEtaN n L_J C_R pHat δ epsDelta := by
  rw [nearOptEtaN_def]
  exact add_nonneg (mul_nonneg hL (nearOptNuN_nonneg n hC pHat δ heps)) heps

/-- Explicit rate bound for $\eta_n(\delta)$ in terms of $C_4, C_5, C_6$. -/
theorem nearOptEtaN_le_const {n : ℕ} (hn : 0 < n) {L_J C_R pHat δ : ℝ} (hL : 0 ≤ L_J)
    (hC : 0 < C_R) (hp : pHat ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (epsDelta : ℝ) :
    nearOptEtaN n L_J C_R pHat δ epsDelta ≤
      constC4 L_J C_R * Real.sqrt (Real.log (4 / δ) / n) +
        constC5 L_J C_R / (n + 1 : ℝ) + constC6 L_J C_R * epsDelta := by
  have hadapt := adaptiveConcBound_le hn hp hδ0 hδ1
  have hfrac : (n : ℝ) / (n + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have heps_le : nearOptEpsN n pHat δ epsDelta ≤
      Real.sqrt (2 * Real.log (4 / δ) / n) + 1 / (n + 1 : ℝ) + epsDelta := by
    rw [nearOptEpsN_def]
    have hm1 : (n : ℝ) / (n + 1 : ℝ) * adaptiveConcBound n pHat δ ≤
        1 * adaptiveConcBound n pHat δ :=
      mul_le_mul_of_nonneg_right hfrac (adaptiveConcBound_nonneg n pHat δ)
    linarith
  have hnu_le : nearOptNuN n C_R pHat δ epsDelta ≤
      C_R⁻¹ * (Real.sqrt (2 * Real.log (4 / δ) / n) + 2 / (n + 1 : ℝ) + epsDelta) := by
    rw [nearOptNuN_def]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hC.le)
    have h2 : (2 : ℝ) / (n + 1 : ℝ) = 1 / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) := by ring
    linarith
  have heta_le : nearOptEtaN n L_J C_R pHat δ epsDelta ≤
      L_J * (C_R⁻¹ * (Real.sqrt (2 * Real.log (4 / δ) / n) + 2 / (n + 1 : ℝ) + epsDelta)) +
        epsDelta := by
    rw [nearOptEtaN_def]
    linarith [mul_le_mul_of_nonneg_left hnu_le hL]
  have hsqrt : Real.sqrt (2 * Real.log (4 / δ) / n) =
      Real.sqrt 2 * Real.sqrt (Real.log (4 / δ) / n) := by
    rw [mul_div_assoc, Real.sqrt_mul zero_le_two]
  have hrhs :
      L_J * (C_R⁻¹ * (Real.sqrt (2 * Real.log (4 / δ) / n) + 2 / (n + 1 : ℝ) + epsDelta)) +
          epsDelta =
        constC4 L_J C_R * Real.sqrt (Real.log (4 / δ) / n) +
          constC5 L_J C_R / (n + 1 : ℝ) + constC6 L_J C_R * epsDelta := by
    rw [hsqrt, constC4_def, constC5_def, constC6_def]
    ring
  linarith

end ConstantsAndSchedules

section ThresholdDisagreement

/-- Pointwise disagreement event bound in terms of score error and margin mass. -/
theorem thresholdDisagreement_le_add {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (ΔHat Δ : 𝒳 → ℝ) (τ u : ℝ) :
    P.real {ω | decide (ΔHat (X ω) < τ) ≠ decide (Δ (X ω) < τ)} ≤
      P.real {ω | u < |ΔHat (X ω) - Δ (X ω)|} + P.real {ω | |Δ (X ω) - τ| ≤ u} := by
  have hsub : {ω | decide (ΔHat (X ω) < τ) ≠ decide (Δ (X ω) < τ)} ⊆
      {ω | u < |ΔHat (X ω) - Δ (X ω)|} ∪ {ω | |Δ (X ω) - τ| ≤ u} := by
    intro ω hω
    by_cases hm : |Δ (X ω) - τ| ≤ u
    · exact Or.inr hm
    · refine Or.inl ?_
      have hgt : u < |Δ (X ω) - τ| := lt_of_not_ge hm
      simp only [Set.mem_ofPred_eq, ne_eq, decide_eq_decide] at hω
      by_cases h1 : ΔHat (X ω) < τ
      · have h2 : τ ≤ Δ (X ω) := not_lt.mp fun hlt ↦ hω (iff_of_true h1 hlt)
        have hdiff : u < Δ (X ω) - τ := by
          rwa [abs_of_nonneg (sub_nonneg.mpr h2)] at hgt
        have hsub' : u < Δ (X ω) - ΔHat (X ω) := by linarith
        exact hsub'.trans_le ((le_abs_self _).trans_eq (abs_sub_comm _ _))
      · have h2 : Δ (X ω) < τ := by
          by_contra hge
          exact hω (iff_of_false h1 hge)
        have hdiff : u < τ - Δ (X ω) := by
          rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2.le)] at hgt
        have hsub' : u < ΔHat (X ω) - Δ (X ω) := by linarith [not_lt.mp h1]
        exact hsub'.trans_le (le_abs_self _)
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Upper bound by the uniform threshold-disagreement modulus at any $\tau \in [0, 1]$. -/
theorem thresholdDisagreement_add_le_modulus {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (ΔHat Δ : 𝒳 → ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    P.real {ω | u < |ΔHat (X ω) - Δ (X ω)|} + P.real {ω | |Δ (X ω) - τ| ≤ u} ≤
      thresholdDisagreementModulus P X ΔHat Δ u := by
  rw [thresholdDisagreementModulus_def]
  refine add_le_add le_rfl ?_
  have hbdd : BddAbove
      (Set.range (fun t : Set.Icc (0 : ℝ) 1 ↦ P.real {ω | |Δ (X ω) - t.1| ≤ u})) :=
    ⟨P.real Set.univ, fun _ ⟨_, ht⟩ ↦ ht ▸ measureReal_mono (Set.subset_univ _)⟩
  exact le_ciSup hbdd ⟨τ, hτ⟩

/-- Threshold-disagreement bound by $\mathcal{E}_\Delta(u)$ for $\tau \in [0, 1]$. -/
theorem thresholdDisagreement_le_modulus {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (ΔHat Δ : 𝒳 → ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    P.real {ω | decide (ΔHat (X ω) < τ) ≠ decide (Δ (X ω) < τ)} ≤
      thresholdDisagreementModulus P X ΔHat Δ u :=
  (thresholdDisagreement_le_add P X ΔHat Δ τ u).trans
    (thresholdDisagreement_add_le_modulus P X ΔHat Δ hτ u)

/-- Uniform threshold-disagreement bound by $\varepsilon_\Delta = \inf_{u > 0}
\mathcal{E}_\Delta(u)$ for $\tau \in [0, 1]$. -/
theorem thresholdDisagreement_le_thresholdApproxError {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (ΔHat Δ : 𝒳 → ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | decide (ΔHat (X ω) < τ) ≠ decide (Δ (X ω) < τ)} ≤
      thresholdApproxError P X ΔHat Δ := by
  rw [thresholdApproxError_def]
  refine le_csInf ⟨thresholdDisagreementModulus P X ΔHat Δ 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨u, _, rfl⟩
  exact thresholdDisagreement_le_modulus P X ΔHat Δ hτ u

/-- If $|\hat{\Delta}(X) - \Delta(X)| \le a$ almost surely and the law of $\Delta(X)$ has
Lebesgue density bounded by $M$, then $\varepsilon_\Delta \le 2 M a$. -/
theorem thresholdApproxError_le_of_bddDensity {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (ΔHat Δ : 𝒳 → ℝ)
    (hΔX : AEMeasurable (fun ω ↦ Δ (X ω)) P)
    {a : ℝ} (ha : 0 ≤ a) (hae : ∀ᵐ ω ∂P, |ΔHat (X ω) - Δ (X ω)| ≤ a)
    {M : ℝ≥0} (hdens : P.map (fun ω ↦ Δ (X ω)) ≤ (M : ℝ≥0∞) • volume) :
    thresholdApproxError P X ΔHat Δ ≤ 2 * (M : ℝ) * a := by
  have hmod_le : ∀ u : ℝ, a < u →
      thresholdDisagreementModulus P X ΔHat Δ u ≤ 2 * (M : ℝ) * u := by
    intro u hu
    have hu_pos : 0 < u := ha.trans_lt hu
    have hnull : P.real {ω | u < |ΔHat (X ω) - Δ (X ω)|} = 0 := by
      have hsub : {ω | u < |ΔHat (X ω) - Δ (X ω)|} ⊆
          {ω | ¬ (|ΔHat (X ω) - Δ (X ω)| ≤ a)} := by
        intro ω hω hle
        exact absurd (hle.trans_lt hu) (not_lt.mpr hω.le)
      have hzero : P.real {ω | ¬ (|ΔHat (X ω) - Δ (X ω)| ≤ a)} = 0 := by
        rw [Measure.real_def, ae_iff.mp hae, ENNReal.toReal_zero]
      exact measureReal_mono_null hsub hzero
    have hsup : ⨆ t : Set.Icc (0 : ℝ) 1, P.real {ω | |Δ (X ω) - t.1| ≤ u} ≤
        2 * (M : ℝ) * u := by
      have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
      refine ciSup_le fun t ↦ ?_
      have hpre : {ω | |Δ (X ω) - t.1| ≤ u} =
          (fun ω ↦ Δ (X ω)) ⁻¹' Set.Icc (t.1 - u) (t.1 + u) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_sub_le_iff]
        constructor <;> intro h <;> constructor <;> linarith
      have hmeas : P ((fun ω ↦ Δ (X ω)) ⁻¹' Set.Icc (t.1 - u) (t.1 + u)) ≤
          (M : ℝ≥0∞) * ENNReal.ofReal (2 * u) := by
        calc
          P ((fun ω ↦ Δ (X ω)) ⁻¹' Set.Icc (t.1 - u) (t.1 + u))
              = (P.map (fun ω ↦ Δ (X ω))) (Set.Icc (t.1 - u) (t.1 + u)) :=
            (Measure.map_apply_of_aemeasurable hΔX measurableSet_Icc).symm
          _ ≤ ((M : ℝ≥0∞) • volume) (Set.Icc (t.1 - u) (t.1 + u)) := hdens _
          _ = (M : ℝ≥0∞) * volume (Set.Icc (t.1 - u) (t.1 + u)) := by
            rw [smul_apply, smul_eq_mul]
          _ = (M : ℝ≥0∞) * ENNReal.ofReal (2 * u) := by
            rw [Real.volume_Icc]
            ring_nf
      have htoReal : P.real {ω | |Δ (X ω) - t.1| ≤ u} ≤ (M : ℝ) * (2 * u) := by
        rw [hpre, Measure.real_def]
        refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
          ENNReal.ofReal_ne_top) hmeas).trans_eq ?_
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by linarith)]
      linarith
    rw [thresholdDisagreementModulus_def, hnull, zero_add]
    exact hsup
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let d : ℝ := 2 * (M : ℝ) + 1
  have hd_pos : 0 < d := by positivity
  let u : ℝ := a + ε / d
  have hu_gt : a < u := lt_add_of_pos_right a (div_pos hε hd_pos)
  have hu_pos : 0 < u := ha.trans_lt hu_gt
  have hinf : thresholdApproxError P X ΔHat Δ ≤
      thresholdDisagreementModulus P X ΔHat Δ u := by
    rw [thresholdApproxError_def]
    refine csInf_le ⟨0, fun _ ⟨v, _, hv⟩ ↦ hv ▸ thresholdDisagreementModulus_nonneg P X ΔHat Δ v⟩
      ⟨u, hu_pos, rfl⟩
  have hmul : 2 * (M : ℝ) * u ≤ 2 * (M : ℝ) * a + ε := by
    have hfrac : 2 * (M : ℝ) * (ε / d) ≤ ε := by
      have hle : 2 * (M : ℝ) ≤ d := by linarith
      calc
        2 * (M : ℝ) * (ε / d) = (2 * (M : ℝ) / d) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one hd_pos).mpr hle) hε.le
        _ = ε := one_mul ε
    calc
      2 * (M : ℝ) * u = 2 * (M : ℝ) * a + 2 * (M : ℝ) * (ε / d) := by dsimp only [u]; ring
      _ ≤ 2 * (M : ℝ) * a + ε := by linarith
  exact hinf.trans ((hmod_le u hu_gt).trans hmul)

end ThresholdDisagreement

section DriftConditionInterpretation

/-- True conditional violation risk reduction
$\widetilde{\Delta}(x) := g_0(x) - g(\hat{\pi}_*(x), x)$ obtained by switching to
$\hat{\pi}_*$. -/
@[expose] def trueSwitchBenefit {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ πHat : 𝒳 → 𝒜) (x : 𝒳) : ℝ :=
  baselineRisk P X Y ℓ c π₀ x - condViolationRisk P X Y ℓ c (πHat x) x

theorem trueSwitchBenefit_def {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ πHat : 𝒳 → 𝒜) (x : 𝒳) :
    trueSwitchBenefit P X Y ℓ c π₀ πHat x =
      baselineRisk P X Y ℓ c π₀ x - condViolationRisk P X Y ℓ c (πHat x) x :=
  rfl

/-- In the oracle case $\hat{\pi}_* = \pi_*$, `trueSwitchBenefit` equals `oracleScore`. -/
theorem trueSwitchBenefit_oracleFallback {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) :
    trueSwitchBenefit P X Y ℓ c π₀ (oracleFallback P X Y ℓ c π₀) =
      oracleScore P X Y ℓ c π₀ := by
  ext x
  rw [trueSwitchBenefit_def, condViolationRisk_oracleFallback, oracleScore_def]

@[simp]
theorem trueSwitchBenefit_oracleFallback_apply {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (x : 𝒳) :
    trueSwitchBenefit P X Y ℓ c π₀ (oracleFallback P X Y ℓ c π₀) x =
      oracleScore P X Y ℓ c π₀ x := by
  rw [trueSwitchBenefit_oracleFallback]

private theorem measurable_condViolationRisk_comp {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    {π : 𝒳 → 𝒜} (hπ : Measurable π) :
    Measurable (fun x ↦ condViolationRisk P X Y ℓ c (π x) x) :=
  measurable_baselineRisk P X Y ℓ hℓ c π hπ

private theorem measurable_violInd_pair {𝒳 𝒴 𝒜 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a)) (c : ℝ)
    {π : 𝒳 → 𝒜} (hπ : Measurable π) :
    Measurable (fun p : 𝒳 × 𝒴 ↦ if c ≤ ℓ (π p.1) p.2 then (1 : ℝ) else 0) := by
  classical
  have hfin : Fintype 𝒜 := Fintype.ofFinite 𝒜
  have hcomp : Measurable (fun p : 𝒳 × 𝒴 ↦ ℓ (π p.1) p.2) := by
    have heq : (fun p : 𝒳 × 𝒴 ↦ ℓ (π p.1) p.2) =
        fun p : 𝒳 × 𝒴 ↦ ∑ a : 𝒜, if π p.1 = a then ℓ a p.2 else 0 := by
      ext p
      simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      Measurable.ite ((hπ.comp measurable_fst) (measurableSet_singleton a))
        ((hℓ a).comp measurable_snd) measurable_const
  exact Measurable.ite (measurableSet_le measurable_const hcomp) measurable_const measurable_const

private theorem condExp_violInd_ae_eq {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) {π : 𝒳 → 𝒜} (hπ : Measurable π) :
    P[fun ω ↦ if c ≤ ℓ (π (X ω)) (Y ω) then (1 : ℝ) else 0 |
        MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ condViolationRisk P X Y ℓ c (π (X ω)) (X ω) := by
  let f : 𝒳 × 𝒴 → ℝ := fun p ↦ if c ≤ ℓ (π p.1) p.2 then 1 else 0
  have hf_meas : Measurable f := measurable_violInd_pair ℓ hℓ c hπ
  have hint : Integrable (fun ω ↦ f (X ω, Y ω)) P := by
    refine Integrable.of_bound (hf_meas.comp (hX.prodMk hY)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [f]
    split_ifs <;> norm_num
  have hce := condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable
    hf_meas.stronglyMeasurable hint
  refine hce.trans (Eventually.of_forall fun ω ↦ ?_)
  have hs : MeasurableSet {y : 𝒴 | c ≤ ℓ (π (X ω)) y} :=
    measurableSet_le measurable_const (hℓ (π (X ω)))
  have hind : (fun y ↦ f (X ω, y)) =
      {y : 𝒴 | c ≤ ℓ (π (X ω)) y}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext y
    simp [f, Set.indicator]
  dsimp only
  rw [hind, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
    ← condViolationRisk_def]

/-- Conditional expectation identity $\mathbb{E}[W \mid X] = \widetilde{\Delta}(X)$ a.s. -/
theorem condExp_driftVar_ae_eq_trueSwitchBenefit {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) {π₀ πHat : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (hπHat : Measurable πHat) :
    P[fun ω ↦ driftVar π₀ πHat ℓ c (X ω) (Y ω) | MeasurableSpace.comap X inferInstance]
      =ᵐ[P] fun ω ↦ trueSwitchBenefit P X Y ℓ c π₀ πHat (X ω) := by
  let f₀ : Ω → ℝ := fun ω ↦ baselineViolInd π₀ ℓ c (X ω) (Y ω)
  let f₁ : Ω → ℝ := fun ω ↦ fallbackViolInd πHat ℓ c (X ω) (Y ω)
  have hf₀_int : Integrable f₀ P := by
    refine Integrable.of_bound
      ((measurable_violInd_pair ℓ hℓ c hπ₀).comp (hX.prodMk hY)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [f₀]
    rw [baselineViolInd_def]
    split_ifs <;> norm_num
  have hf₁_int : Integrable f₁ P := by
    refine Integrable.of_bound
      ((measurable_violInd_pair ℓ hℓ c hπHat).comp (hX.prodMk hY)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [f₁]
    rw [fallbackViolInd_def]
    split_ifs <;> norm_num
  have hsub_fn : (fun ω ↦ driftVar π₀ πHat ℓ c (X ω) (Y ω)) = f₀ - f₁ := by
    ext ω
    rw [Pi.sub_apply, driftVar_def]
  have hce₀ : P[f₀ | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ baselineRisk P X Y ℓ c π₀ (X ω) :=
    condExp_violInd_ae_eq P hX hY ℓ hℓ c hπ₀
  have hce₁ : P[f₁ | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      fun ω ↦ condViolationRisk P X Y ℓ c (πHat (X ω)) (X ω) :=
    condExp_violInd_ae_eq P hX hY ℓ hℓ c hπHat
  rw [hsub_fn]
  refine (condExp_sub hf₀_int hf₁_int _).trans ?_
  filter_upwards [hce₀, hce₁] with ω h0 h1
  rw [Pi.sub_apply, h0, h1, trueSwitchBenefit_def]

/-- Tower-property conditional expectation identity
$\mathbb{E}[W \mid \hat{\Delta}(X)] = \mathbb{E}[\widetilde{\Delta}(X) \mid \hat{\Delta}(X)]$
a.s. -/
theorem condExp_driftVar_ae_eq_condExp_trueSwitchBenefit {Ω 𝒳 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) {π₀ πHat : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (hπHat : Measurable πHat)
    {ΔHat : 𝒳 → ℝ} (hΔHat : Measurable ΔHat) :
    P[fun ω ↦ driftVar π₀ πHat ℓ c (X ω) (Y ω) |
        MeasurableSpace.comap (fun ω ↦ ΔHat (X ω)) inferInstance] =ᵐ[P]
      P[fun ω ↦ trueSwitchBenefit P X Y ℓ c π₀ πHat (X ω) |
        MeasurableSpace.comap (fun ω ↦ ΔHat (X ω)) inferInstance] := by
  have hmΔX : MeasurableSpace.comap (fun ω ↦ ΔHat (X ω)) inferInstance ≤
      MeasurableSpace.comap X inferInstance :=
    (hΔHat.comp (comap_measurable X)).comap_le
  have htower :
      P[P[fun ω ↦ driftVar π₀ πHat ℓ c (X ω) (Y ω) |
          MeasurableSpace.comap X inferInstance] |
          MeasurableSpace.comap (fun ω ↦ ΔHat (X ω)) inferInstance] =ᵐ[P]
        P[fun ω ↦ driftVar π₀ πHat ℓ c (X ω) (Y ω) |
          MeasurableSpace.comap (fun ω ↦ ΔHat (X ω)) inferInstance] :=
    condExp_condExp_of_le hmΔX hX.comap_le
  have hcongr := condExp_congr_ae
    (m := MeasurableSpace.comap (fun ω ↦ ΔHat (X ω)) inferInstance)
    (condExp_driftVar_ae_eq_trueSwitchBenefit P hX hY ℓ hℓ c hπ₀ hπHat)
  exact htower.symm.trans hcongr

/-- Oracle specialization of the drift condition: when $\hat{\pi}_* = \pi_*$ and
$\hat{\Delta} = \Delta$, the conditional mean $\mu_W = \mathrm{id}$ satisfies
$\mathbb{E}[W \mid \Delta(X)] = \Delta(X)$ a.s. and $\mu_W(z) \ge 1 \cdot z^1$ on $(0, 1]$. -/
theorem oracle_drift_cond {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) :
    let Δ := oracleScore P X Y ℓ c π₀
    let πStar := oracleFallback P X Y ℓ c π₀
    let μW : ℝ → ℝ := id
    (P[fun ω ↦ driftVar π₀ πStar ℓ c (X ω) (Y ω) |
        MeasurableSpace.comap (fun ω ↦ Δ (X ω)) inferInstance] =ᵐ[P]
        fun ω ↦ μW (Δ (X ω))) ∧
      (∀ z ∈ Set.Ioc (0 : ℝ) 1, (1 : ℝ) * z ^ (1 : ℝ) ≤ μW z) := by
  intro Δ πStar μW
  have hπStar : Measurable πStar := measurable_oracleFallback P X Y ℓ hℓ c π₀ hπ₀
  have hΔ : Measurable Δ := measurable_oracleScore P X Y ℓ hℓ c π₀ hπ₀
  refine ⟨?_, fun z _ ↦ by simp [μW]⟩
  have hce := condExp_driftVar_ae_eq_condExp_trueSwitchBenefit P hX hY ℓ hℓ c hπ₀ hπStar hΔ
  have hswitch : (fun ω ↦ trueSwitchBenefit P X Y ℓ c π₀ πStar (X ω)) =
      fun ω ↦ Δ (X ω) := by
    ext ω
    exact trueSwitchBenefit_oracleFallback_apply P X Y ℓ c π₀ (X ω)
  have hΔ_meas : @Measurable Ω ℝ (MeasurableSpace.comap (fun ω ↦ Δ (X ω)) inferInstance) _
      (fun ω ↦ Δ (X ω)) :=
    @Measurable.of_comap_le Ω ℝ _ _ (fun ω ↦ Δ (X ω)) le_rfl
  have hΔ_int : Integrable (fun ω ↦ Δ (X ω)) P := by
    refine Integrable.of_bound (hΔ.comp hX).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (oracleScore_nonneg P X Y ℓ c π₀ (X ω))]
    exact oracleScore_le_one P X Y ℓ c π₀ (X ω)
  have hmle : MeasurableSpace.comap (fun ω ↦ Δ (X ω)) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hΔ.comp hX).comap_le
  have hself : P[fun ω ↦ Δ (X ω) | MeasurableSpace.comap (fun ω ↦ Δ (X ω)) inferInstance] =
      fun ω ↦ Δ (X ω) :=
    condExp_of_stronglyMeasurable hmle hΔ_meas.stronglyMeasurable hΔ_int
  rw [hswitch, hself] at hce
  exact hce

end DriftConditionInterpretation

section ExactSafePopulation

/-- Under exact safety, the conditional violation risk of $\pi_{\mathrm{safe}}(x)$ vanishes
at every $x \in \mathcal{X}$. -/
theorem condViolationRisk_eq_zero_of_isExactSafe {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (πSafe : 𝒳 → 𝒜) (hsafe : IsExactSafe πSafe ℓ c) (x : 𝒳) :
    condViolationRisk P X Y ℓ c (πSafe x) x = 0 := by
  rw [condViolationRisk_def]
  have hempty : {y : 𝒴 | c ≤ ℓ (πSafe x) y} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ not_le.mpr (hsafe x y) hy
  rw [hempty, measureReal_empty]

/-- Under exact safety, the minimal conditional violation risk vanishes identically:
$g_*(x) = 0$ for all $x \in \mathcal{X}$. -/
theorem minCondRisk_eq_zero_of_isExactSafe {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (πSafe : 𝒳 → 𝒜) (hsafe : IsExactSafe πSafe ℓ c) (x : 𝒳) :
    minCondRisk P X Y ℓ c x = 0 := by
  refine le_antisymm ?_ (minCondRisk_nonneg P X Y ℓ c x)
  calc
    minCondRisk P X Y ℓ c x ≤ condViolationRisk P X Y ℓ c (πSafe x) x :=
      minCondRisk_le P X Y ℓ c (πSafe x) x
    _ = 0 := condViolationRisk_eq_zero_of_isExactSafe P X Y ℓ c πSafe hsafe x

/-- Under exact safety, the oracle score coincides with the baseline conditional risk:
$\Delta(x) = g_0(x)$ for all $x \in \mathcal{X}$. -/
theorem oracleScore_eq_baselineRisk_of_isExactSafe {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ πSafe : 𝒳 → 𝒜) (hsafe : IsExactSafe πSafe ℓ c) (x : 𝒳) :
    oracleScore P X Y ℓ c π₀ x = baselineRisk P X Y ℓ c π₀ x := by
  rw [oracleScore_def, minCondRisk_eq_zero_of_isExactSafe P X Y ℓ c πSafe hsafe x, sub_zero]

/-- Monotonicity of the oracle safe-action risk curve $R^*(\tau)$. -/
theorem oracleRiskCurve_mono {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (ℓ : 𝒜 → 𝒴 → ℝ) (c : ℝ) (π₀ : 𝒳 → 𝒜) (Δ : 𝒳 → ℝ) :
    Monotone (oracleRiskCurve P X Y ℓ c π₀ Δ) := by
  intro τ₁ τ₂ hτ
  rw [oracleRiskCurve_def, oracleRiskCurve_def]
  exact measureReal_mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2.trans_le hτ⟩

/-- Disintegration formula $R^*(\tau) = \int_{\{\Delta < \tau\}} g_0 \, d(P_X)$. -/
theorem oracleRiskCurve_eq_setIntegral_baselineRisk {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Finite 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) {Δ : 𝒳 → ℝ} (hΔ : Measurable Δ) (τ : ℝ) :
    oracleRiskCurve P X Y ℓ c π₀ Δ τ =
      ∫ x in {x | Δ x < τ}, baselineRisk P X Y ℓ c π₀ x ∂(P.map X) := by
  classical
  have hfin : Fintype 𝒜 := Fintype.ofFinite 𝒜
  let S : Set (𝒳 × 𝒴) := {p | c ≤ ℓ (π₀ p.1) p.2 ∧ Δ p.1 < τ}
  have hcomp : Measurable (fun p : 𝒳 × 𝒴 ↦ ℓ (π₀ p.1) p.2) := by
    have heq : (fun p : 𝒳 × 𝒴 ↦ ℓ (π₀ p.1) p.2) =
        fun p : 𝒳 × 𝒴 ↦ ∑ a : 𝒜, if π₀ p.1 = a then ℓ a p.2 else 0 := by
      ext p
      simp
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      Measurable.ite ((hπ₀.comp measurable_fst) (measurableSet_singleton a))
        ((hℓ a).comp measurable_snd) measurable_const
  have hmS : MeasurableSet S :=
    (measurableSet_le measurable_const hcomp).inter ((hΔ.comp measurable_fst) measurableSet_Iio)
  let f : 𝒳 × 𝒴 → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hmS
  have hXY_meas : Measurable (fun ω ↦ (X ω, Y ω)) := hX.prodMk hY
  have hint : Integrable (fun ω ↦ f (X ω, Y ω)) P := by
    refine Integrable.of_bound (hf_meas.comp hXY_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [f, Set.indicator]
    split_ifs <;> norm_num
  have h1 : oracleRiskCurve P X Y ℓ c π₀ Δ τ = ∫ ω, f (X ω, Y ω) ∂P := by
    rw [← integral_map hXY_meas.aemeasurable hf_meas.aestronglyMeasurable]
    change oracleRiskCurve P X Y ℓ c π₀ Δ τ = ∫ p : 𝒳 × 𝒴, S.indicator (fun _ ↦ (1 : ℝ)) p ∂_
    rw [integral_indicator hmS, setIntegral_const, smul_eq_mul, mul_one,
      oracleRiskCurve_def, Measure.real, Measure.real, Measure.map_apply hXY_meas hmS]
    rfl
  have hce : (∫ ω, f (X ω, Y ω) ∂P) =
      ∫ ω, (∫ y, f (X ω, y) ∂condDistrib Y X P (X ω)) ∂P := by
    rw [← integral_condExp hX.comap_le]
    exact integral_congr_ae
      (condExp_prod_ae_eq_integral_condDistrib hX hY.aemeasurable
        hf_meas.stronglyMeasurable hint)
  have hinner : ∀ x, (∫ y, f (x, y) ∂condDistrib Y X P x) =
      {x | Δ x < τ}.indicator (baselineRisk P X Y ℓ c π₀) x := by
    intro x
    by_cases hx : Δ x < τ
    · have hs : MeasurableSet {y : 𝒴 | c ≤ ℓ (π₀ x) y} :=
        measurableSet_le measurable_const (hℓ (π₀ x))
      have hind_y : (fun y ↦ f (x, y)) =
          {y : 𝒴 | c ≤ ℓ (π₀ x) y}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext y
        simp [f, S, hx, Set.indicator]
      rw [hind_y, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
        ← condViolationRisk_def, ← baselineRisk_def, Set.indicator_of_mem hx]
    · have hind_y : (fun y ↦ f (x, y)) = fun _ ↦ (0 : ℝ) := by
        ext y
        simp [f, S, hx]
      rw [hind_y, integral_zero, Set.indicator_of_notMem hx]
  have hSlt : MeasurableSet {x | Δ x < τ} := hΔ measurableSet_Iio
  have hints_meas : Measurable (fun x ↦ ∫ y, f (x, y) ∂condDistrib Y X P x) := by
    have heq : (fun x ↦ ∫ y, f (x, y) ∂condDistrib Y X P x) =
        {x | Δ x < τ}.indicator (baselineRisk P X Y ℓ c π₀) := funext hinner
    rw [heq]
    exact (measurable_baselineRisk P X Y ℓ hℓ c π₀ hπ₀).indicator hSlt
  rw [h1, hce, ← integral_map hX.aemeasurable hints_meas.aestronglyMeasurable,
    ← integral_indicator hSlt]
  exact integral_congr_ae (Eventually.of_forall hinner)

/-- Under exact safety, $R^*(\tau) = \int_{\{\Delta < \tau\}} \Delta \, d(P_X)$. -/
theorem oracleRiskCurve_eq_setIntegral_oracleScore {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c : ℝ) {π₀ : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (πSafe : 𝒳 → 𝒜)
    (hsafe : IsExactSafe πSafe ℓ c) (τ : ℝ) :
    oracleRiskCurve P X Y ℓ c π₀ (oracleScore P X Y ℓ c π₀) τ =
      ∫ x in {x | oracleScore P X Y ℓ c π₀ x < τ},
        oracleScore P X Y ℓ c π₀ x ∂(P.map X) := by
  have hΔ := measurable_oracleScore P X Y ℓ hℓ c π₀ hπ₀
  rw [oracleRiskCurve_eq_setIntegral_baselineRisk P hX hY ℓ hℓ c hπ₀ hΔ τ]
  exact setIntegral_congr_fun (hΔ measurableSet_Iio) fun x _ ↦
    (oracleScore_eq_baselineRisk_of_isExactSafe P X Y ℓ c π₀ πSafe hsafe x).symm

/-- Exact-safe population optimal value without atomlessness: if $\pi_{\mathrm{safe}}$ is
exact-safe and $\tau^* \in (0, 1)$ solves $R^*(\tau^*) = \varepsilon$, then
$J^* = \mathbb{P}(\Delta(X) < \tau^*)$. -/
theorem populationOptimalValue_eq_of_exactSafe_crossing {Ω 𝒳 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → 𝒴} (hY : Measurable Y) (ℓ : 𝒜 → 𝒴 → ℝ) (hℓ : ∀ a, Measurable (ℓ a))
    (c ε : ℝ) {π₀ πSafe : 𝒳 → 𝒜} (hπ₀ : Measurable π₀) (hπSafe : Measurable πSafe)
    (hsafe : IsExactSafe πSafe ℓ c) {τStar : ℝ} (hτ : τStar ∈ Set.Ioo (0 : ℝ) 1)
    (hcross : oracleRiskCurve P X Y ℓ c π₀ (oracleScore P X Y ℓ c π₀) τStar = ε) :
    populationOptimalValue P X Y ℓ c ε π₀ =
      P.real {ω | oracleScore P X Y ℓ c π₀ (X ω) < τStar} := by
  let Δ := oracleScore P X Y ℓ c π₀
  have hΔ : Measurable Δ := measurable_oracleScore P X Y ℓ hℓ c π₀ hπ₀
  have hΔ_bdd : ∀ x, Δ x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨oracleScore_nonneg P X Y ℓ c π₀ x, oracleScore_le_one P X Y ℓ c π₀ x⟩
  let Slt : Set 𝒳 := {x | Δ x < τStar}
  have hSlt : MeasurableSet Slt := hΔ measurableSet_Iio
  let πWitness : 𝒳 → 𝒜 := fun x ↦ if Δ x < τStar then π₀ x else πSafe x
  have hπW_meas : Measurable πWitness := Measurable.ite hSlt hπ₀ hπSafe
  have hrisk_eq : violationRisk P X Y ℓ c πWitness = ε := by
    have hset : {ω | c ≤ ℓ (πWitness (X ω)) (Y ω)} =
        {ω | c ≤ ℓ (π₀ (X ω)) (Y ω) ∧ Δ (X ω) < τStar} := by
      ext ω
      dsimp only [Set.mem_ofPred_eq, πWitness]
      by_cases hlt : Δ (X ω) < τStar
      · simp [hlt]
      · simp [hlt, not_le.mpr (hsafe (X ω) (Y ω))]
    rw [violationRisk_def, hset, ← oracleRiskCurve_def, hcross]
  have hfeas : IsFeasiblePolicy P X Y ℓ c ε πWitness := ⟨hπW_meas, hrisk_eq.le⟩
  have hagree_ge : P.real {ω | Δ (X ω) < τStar} ≤ agreementProb P X π₀ πWitness := by
    rw [agreementProb_def]
    refine measureReal_mono fun ω hω ↦ ?_
    dsimp only [Set.mem_ofPred_eq, πWitness] at hω ⊢
    simp [hω]
  have hτ_pos : 0 < τStar := hτ.1
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  have hΔ_int : Integrable Δ (P.map X) := by
    refine Integrable.of_bound hΔ.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hΔ_bdd x).1]
    exact (hΔ_bdd x).2
  have hdual_eq :
      (∫ x, posPart (1 - (1 / τStar) * Δ x) ∂(P.map X)) + (1 / τStar) * ε =
        P.real {ω | Δ (X ω) < τStar} := by
    have hpt : (fun x ↦ posPart (1 - (1 / τStar) * Δ x)) =
        fun x ↦ Slt.indicator (fun _ ↦ (1 : ℝ)) x - (1 / τStar) * Slt.indicator Δ x := by
      ext x
      by_cases hx : x ∈ Slt
      · have hle1 : (1 / τStar) * Δ x ≤ 1 := by
          rw [one_div, inv_mul_le_one₀ hτ_pos]
          exact (hx : Δ x < τStar).le
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, posPart_def,
          max_eq_right (sub_nonneg.mpr hle1)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero, sub_zero,
          posPart_eq_zero_iff, sub_nonpos, one_div, le_inv_mul_iff₀ hτ_pos, mul_one]
        exact not_lt.mp hx
    have h1_eq : (∫ x, Slt.indicator (fun _ ↦ (1 : ℝ)) x ∂(P.map X)) =
        P.real {ω | Δ (X ω) < τStar} := by
      rw [integral_indicator hSlt, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Measure.map_apply hX hSlt, Measure.real_def]
      rfl
    have h2_eq : (∫ x, Slt.indicator Δ x ∂(P.map X)) = ε := by
      rw [integral_indicator hSlt, ← oracleRiskCurve_eq_setIntegral_oracleScore
        P hX hY ℓ hℓ c hπ₀ πSafe hsafe τStar, hcross]
    rw [hpt, integral_sub ((integrable_const (1 : ℝ)).indicator hSlt)
      ((hΔ_int.indicator hSlt).const_mul (1 / τStar)), integral_const_mul, h1_eq, h2_eq]
    ring
  have hmax : ∀ π, IsFeasiblePolicy P X Y ℓ c ε π →
      agreementProb P X π₀ π ≤ P.real {ω | Δ (X ω) < τStar} := by
    intro π hπ
    obtain ⟨S, hS, _, hSagree, hSrisk⟩ :=
      exists_measurableSet_of_isFeasiblePolicy P hX hY ℓ hℓ c ε hπ₀ hπ
    have hmin_zero : (∫ x, minCondRisk P X Y ℓ c x ∂(P.map X)) = 0 := by
      simp [minCondRisk_eq_zero_of_isExactSafe P X Y ℓ c πSafe hsafe]
    rw [hmin_zero, sub_zero] at hSrisk
    have hbound := set_lagrangian_bound (P.map X) hΔ hΔ_bdd hS hSrisk
      (one_div_nonneg.mpr hτ_pos.le)
    linarith [hSagree, hbound, hdual_eq]
  rw [populationOptimalValue_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨agreementProb P X π₀ πWitness, ⟨πWitness, hfeas, rfl⟩⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩
    exact hmax π hπ
  · refine hagree_ge.trans (le_csSup ?_ ⟨πWitness, hfeas, rfl⟩)
    refine ⟨P.real {ω | Δ (X ω) < τStar}, ?_⟩
    rintro _ ⟨π, hπ, rfl⟩
    exact hmax π hπ

end ExactSafePopulation

end

end Papers.arxiv_2605_06479
