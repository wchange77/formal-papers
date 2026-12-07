module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Crosara, Nicola Laurenti, Leonardo
   Badia, "It Is Rude to Ask a Sensor Its Age-of-Information: Status Updates Against an
   Eavesdropping Node", arXiv:2306.08475 (v1), https://arxiv.org/abs/2306.08475v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.AgeOfInformation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Definitions and Basic Properties of the Confidentiality-Aware AoI Objective

Core definitions, algebraic reformulations, comparison bounds, and boundary limits for the
status-update eavesdropping model of Crosara, Laurenti, and Badia (`arXiv:2306.08475v1`):

1. **Instantaneous and stationary AoI**: instantaneous Age of Information
   $\delta(t) = t - \sigma(t)$, normalized ($\mu = 1$) average AoI at the
   legitimate receiver $\Delta_{\mathrm{B}}(\rho)$, and normalized
   average AoI at the eavesdropper
   $\Delta_{\mathrm{E}}(\beta, \rho) = \Delta_{\mathrm{B}}(\beta\rho)$.
2. **Bergson social welfare objective**: competing utilities
   $u_1(\rho) = 1 / \Delta_{\mathrm{B}}(\rho)$ and
   $u_2(\beta, \rho) = \Delta_{\mathrm{E}}(\beta, \rho)$, combined
   into $f(\beta, a, \rho) = [u_1(\rho)]^{a+1} u_2(\beta, \rho)$, together
   with its rational-power factored representation.
3. **Comparison bounds and endpoint limits**: upper bound
   $\Delta_{\mathrm{E}}(\beta, \rho) \le \beta^{-1} \Delta_{\mathrm{B}}(\rho)$, confidentiality
   gap $\Delta_{\mathrm{B}}(\rho) - \beta \Delta_{\mathrm{E}}(\beta, \rho) \ge 1 - \beta$,
   and endpoint limits $\lim_{\rho \to 0^+} f(\beta, a, \rho) = 0$ and
   $\lim_{\rho \to 1^-} f(\beta, a, \rho) = 0$.

## Main declarations

- `Papers.arxiv_2306_08475.instantaneousAoI`
- `Papers.arxiv_2306_08475.legitimateAoI`, `Papers.arxiv_2306_08475.eavesdropperAoI`
- `Papers.arxiv_2306_08475.legitimateUtility`, `Papers.arxiv_2306_08475.eavesdropperUtility`
- `Papers.arxiv_2306_08475.bergsonObjective`,
  `Papers.arxiv_2306_08475.bergsonObjective_eq_factored`,
  `Papers.arxiv_2306_08475.eavesdropperAoI_le_inv_mul_legitimateAoI`,
  `Papers.arxiv_2306_08475.legitimateAoI_sub_mul_eavesdropperAoI`,
  `Papers.arxiv_2306_08475.tendsto_bergsonObjective_zero_right`,
  `Papers.arxiv_2306_08475.tendsto_bergsonObjective_one_left`.

## Source correspondence

`PaperBalkanCom.tex` (`arXiv:2306.08475v1`):
- `\label{eq:aoi}` (Section I, line 81)
- `\label{eqn:utilities}` (Section IV-A, line 185)
- `\label{eqn:deltaB}`, `\label{eqn:deltaE}` (Section IV-B, lines 210 and 217)
- `\label{eqn:objfun}` (Section IV-B, line 224)

## Formalization Notes

In `PaperBalkanCom.tex:226`, the rational-power expression writes
$(\rho - 1)^{a+1} / (\beta\rho - 1)$ instead of $(1 - \rho)^{a+1} / (1 - \beta\rho)$;
`bergsonObjective_eq_factored` uses the sign-consistent form $(1 - \rho)^{a+1} / (1 - \beta\rho)$.
-/

@[expose] public section

noncomputable section

open Filter Set Topology ProbabilityTheory

namespace Papers.arxiv_2306_08475

private lemma mul_lt_one_of_le_one_of_lt_one {β ρ : ℝ} (hβ1 : β ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : β * ρ < 1 := by
  nlinarith

/-! ### 1. Instantaneous and Stationary Average Age of Information -/

section AoIDefinitions

/-- Instantaneous Age of Information $\delta(t) = t - \sigma(t)$ at time $t$ when the most
recently received update was generated at time $\sigma(t)$. -/
def instantaneousAoI (t σ : ℝ) : ℝ := t - σ

lemma instantaneousAoI_def (t σ : ℝ) : instantaneousAoI t σ = t - σ := rfl

@[simp] lemma instantaneousAoI_self (t : ℝ) : instantaneousAoI t t = 0 := sub_self t

lemma instantaneousAoI_nonneg {t σ : ℝ} (h : σ ≤ t) : 0 ≤ instantaneousAoI t σ :=
  sub_nonneg.mpr h

lemma instantaneousAoI_sub (t₁ t₂ σ : ℝ) :
    instantaneousAoI t₂ σ - instantaneousAoI t₁ σ = t₂ - t₁ := by
  simp only [instantaneousAoI_def]
  ring

/-- Expected stationary Age of Information $\Delta_{\mathrm{B}}(\rho)$ at the legitimate
receiver Bob in an FCFS $M/M/1$ queue with normalized service rate $\mu = 1$ and offered load
$\rho$. -/
def legitimateAoI (ρ : ℝ) : ℝ := mm1NormAverageAoI ρ

lemma legitimateAoI_def (ρ : ℝ) : legitimateAoI ρ = mm1NormAverageAoI ρ := rfl

lemma legitimateAoI_eq_div {ρ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    legitimateAoI ρ = (ρ ^ 3 - ρ ^ 2 + 1) / (ρ * (1 - ρ)) :=
  mm1NormAverageAoI_eq_div hρ0 hρ1

lemma two_lt_legitimateAoI {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 2 < legitimateAoI ρ :=
  two_lt_mm1NormAverageAoI hρ0 hρ1

lemma legitimateAoI_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < legitimateAoI ρ :=
  mm1NormAverageAoI_pos hρ0 hρ1

lemma continuousOn_legitimateAoI : ContinuousOn legitimateAoI (Ioo 0 1) :=
  continuousOn_mm1NormAverageAoI

/-- Expected stationary Age of Information $\Delta_{\mathrm{E}}(\beta, \rho) =
\Delta_{\mathrm{B}}(\beta\rho)$ at the eavesdropper Eve when each packet is independently
captured with probability $\beta$. -/
def eavesdropperAoI (β ρ : ℝ) : ℝ := mm1NormAverageAoI (β * ρ)

lemma eavesdropperAoI_def (β ρ : ℝ) : eavesdropperAoI β ρ = mm1NormAverageAoI (β * ρ) := rfl

@[simp] lemma eavesdropperAoI_one_left (ρ : ℝ) : eavesdropperAoI 1 ρ = legitimateAoI ρ := by
  simp [eavesdropperAoI_def, legitimateAoI_def]

lemma eavesdropperAoI_eq_div {β ρ : ℝ} (hβ0 : β ≠ 0) (hρ0 : ρ ≠ 0) (hβρ1 : β * ρ ≠ 1) :
    eavesdropperAoI β ρ = (β ^ 3 * ρ ^ 3 - β ^ 2 * ρ ^ 2 + 1) / (β * ρ * (1 - β * ρ)) := by
  rw [eavesdropperAoI_def, mm1NormAverageAoI_eq_div (mul_ne_zero hβ0 hρ0) hβρ1]
  ring

lemma eavesdropperAoI_pos {β ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < eavesdropperAoI β ρ :=
  mm1NormAverageAoI_pos (mul_pos hβ0 hρ0) (mul_lt_one_of_le_one_of_lt_one hβ1 hρ0 hρ1)

end AoIDefinitions

/-! ### 2. Utilities and Bergson Social Welfare Objective -/

section ObjectiveDefinition

/-- Legitimate-receiver utility $u_1(\rho) = 1 / \Delta_{\mathrm{B}}(\rho)$. -/
def legitimateUtility (ρ : ℝ) : ℝ := (legitimateAoI ρ)⁻¹

lemma legitimateUtility_def (ρ : ℝ) : legitimateUtility ρ = (legitimateAoI ρ)⁻¹ := rfl

lemma legitimateUtility_pos {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) : 0 < legitimateUtility ρ :=
  inv_pos.mpr (legitimateAoI_pos hρ0 hρ1)

/-- Eavesdropper-staleness utility $u_2(\beta, \rho) = \Delta_{\mathrm{E}}(\beta, \rho)$. -/
def eavesdropperUtility (β ρ : ℝ) : ℝ := eavesdropperAoI β ρ

lemma eavesdropperUtility_def (β ρ : ℝ) : eavesdropperUtility β ρ = eavesdropperAoI β ρ := rfl

@[simp] lemma eavesdropperUtility_one_left (ρ : ℝ) :
    eavesdropperUtility 1 ρ = legitimateAoI ρ :=
  eavesdropperAoI_one_left ρ

/-- Confidentiality-aware Bergson social welfare objective
$f(\beta, a, \rho) = [u_1(\rho)]^{a+1} u_2(\beta, \rho) =
\Delta_{\mathrm{E}}(\beta, \rho) / [\Delta_{\mathrm{B}}(\rho)]^{a+1}$ with trade-off weight
$a > 0$, capture probability $\beta \in (0, 1]$, and offered load $\rho \in (0, 1)$. -/
def bergsonObjective (β a ρ : ℝ) : ℝ :=
  legitimateUtility ρ ^ (a + 1) * eavesdropperUtility β ρ

lemma bergsonObjective_def (β a ρ : ℝ) :
    bergsonObjective β a ρ = legitimateUtility ρ ^ (a + 1) * eavesdropperUtility β ρ := rfl

/-- Ratio form $f(\beta, a, \rho) = \Delta_{\mathrm{E}}(\beta, \rho) /
[\Delta_{\mathrm{B}}(\rho)]^{a+1}$ for $\rho \in (0, 1)$. -/
theorem bergsonObjective_eq_div {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (β a : ℝ) :
    bergsonObjective β a ρ = eavesdropperAoI β ρ / legitimateAoI ρ ^ (a + 1) := by
  rw [bergsonObjective_def, legitimateUtility_def, eavesdropperUtility_def,
    Real.inv_rpow (le_of_lt (legitimateAoI_pos hρ0 hρ1))]
  ring

/-- At $\beta = 1$, $f(1, a, \rho) = [\Delta_{\mathrm{B}}(\rho)]^{-a}$ for $\rho \in (0, 1)$. -/
theorem bergsonObjective_one_left {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (a : ℝ) :
    bergsonObjective 1 a ρ = legitimateAoI ρ ^ (-a) := by
  have hpos := legitimateAoI_pos hρ0 hρ1
  rw [bergsonObjective_eq_div hρ0 hρ1, eavesdropperAoI_one_left,
    div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hpos)]
  conv_lhs =>
    lhs
    rw [← Real.rpow_one (legitimateAoI ρ)]
  rw [← Real.rpow_add hpos]
  congr 1
  ring

/-- Rational-power factored form of the Bergson objective function (`\label{eqn:objfun}`,
with sign-consistent factors $(1 - \rho)^{a+1}$ and $(1 - \beta\rho)$). -/
theorem bergsonObjective_eq_factored {β a ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    bergsonObjective β a ρ =
      ((β ^ 3 * ρ ^ 3 - β ^ 2 * ρ ^ 2 + 1) * ρ ^ a * (1 - ρ) ^ (a + 1)) /
        (β * (1 - β * ρ) * (ρ ^ 3 - ρ ^ 2 + 1) ^ (a + 1)) := by
  have hβρ1 : β * ρ < 1 := mul_lt_one_of_le_one_of_lt_one hβ1 hρ0 hρ1
  have hcubic : 0 < ρ ^ 3 - ρ ^ 2 + 1 := by nlinarith [sq_nonneg ρ]
  have hsub : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1βρ : 0 < 1 - β * ρ := sub_pos.mpr hβρ1
  rw [bergsonObjective_def, legitimateUtility_def, eavesdropperUtility_def,
    legitimateAoI_eq_div (ne_of_gt hρ0) (ne_of_lt hρ1),
    eavesdropperAoI_eq_div (ne_of_gt hβ0) (ne_of_gt hρ0) (ne_of_lt hβρ1),
    inv_div, Real.div_rpow (mul_nonneg (le_of_lt hρ0) (le_of_lt hsub)) (le_of_lt hcubic),
    Real.mul_rpow (le_of_lt hρ0) (le_of_lt hsub), Real.rpow_add_one (ne_of_gt hρ0)]
  field_simp [ne_of_gt hβ0, ne_of_gt hρ0, ne_of_gt h1βρ,
    ne_of_gt (Real.rpow_pos_of_pos hcubic _)]

/-- Positivity of $f(\beta, a, \rho)$ on the interior domain $\beta \in (0, 1]$,
$\rho \in (0, 1)$. -/
theorem bergsonObjective_pos {β a ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < bergsonObjective β a ρ := by
  rw [bergsonObjective_def]
  exact mul_pos (Real.rpow_pos_of_pos (legitimateUtility_pos hρ0 hρ1) _)
    (eavesdropperAoI_pos hβ0 hβ1 hρ0 hρ1)

/-- Continuity of $\rho \mapsto f(\beta, a, \rho)$ on $(0, 1)$ for $\beta \in (0, 1]$. -/
theorem continuousOn_bergsonObjective {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ContinuousOn (bergsonObjective β a) (Ioo 0 1) := by
  have heq : bergsonObjective β a =
      fun ρ ↦ (legitimateAoI ρ)⁻¹ ^ (a + 1) * mm1NormAverageAoI (β * ρ) :=
    funext fun ρ ↦ bergsonObjective_def β a ρ
  rw [heq]
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.rpow_const ?_ ?_
    · exact continuousOn_legitimateAoI.inv₀ fun ρ hρ ↦ ne_of_gt (legitimateAoI_pos hρ.1 hρ.2)
    · intro ρ hρ
      left
      exact ne_of_gt (inv_pos.mpr (legitimateAoI_pos hρ.1 hρ.2))
  · refine continuousOn_mm1NormAverageAoI.comp (continuous_const.mul continuous_id).continuousOn ?_
    intro ρ hρ
    exact ⟨mul_pos hβ0 hρ.1, mul_lt_one_of_le_one_of_lt_one hβ1 hρ.1 hρ.2⟩

end ObjectiveDefinition

/-! ### 3. Comparison Inequalities and Boundary Limits -/

section ComparisonAndLimits

/-- Fundamental comparison bound $\Delta_{\mathrm{E}}(\beta, \rho) \le \beta^{-1}
\Delta_{\mathrm{B}}(\rho)$ for $\beta \in (0, 1]$ and $\rho \in (0, 1)$. -/
theorem eavesdropperAoI_le_inv_mul_legitimateAoI {β ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    eavesdropperAoI β ρ ≤ β⁻¹ * legitimateAoI ρ := by
  have hβρ1 : β * ρ < 1 := mul_lt_one_of_le_one_of_lt_one hβ1 hρ0 hρ1
  rw [eavesdropperAoI_def, legitimateAoI_def, mm1NormAverageAoI_def, mm1NormAverageAoI_def]
  have h1 : (1 : ℝ) ≤ β⁻¹ := (one_le_inv₀ hβ0).mpr hβ1
  have h2 : (β * ρ)⁻¹ = β⁻¹ * ρ⁻¹ := by ring
  have h3 : (β * ρ) ^ 2 / (1 - β * ρ) ≤ β⁻¹ * (ρ ^ 2 / (1 - ρ)) := by
    have hβsq : β ^ 2 ≤ 1 := by nlinarith
    have hnum : (β * ρ) ^ 2 ≤ ρ ^ 2 := by
      calc (β * ρ) ^ 2 = β ^ 2 * ρ ^ 2 := by ring
      _ ≤ 1 * ρ ^ 2 := mul_le_mul_of_nonneg_right hβsq (sq_nonneg ρ)
      _ = ρ ^ 2 := one_mul _
    have hden : 1 - ρ ≤ 1 - β * ρ := by nlinarith
    have hfrac1 : (β * ρ) ^ 2 / (1 - β * ρ) ≤ ρ ^ 2 / (1 - ρ) :=
      div_le_div₀ (sq_nonneg ρ) hnum (sub_pos.mpr hρ1) hden
    have hfrac2 : ρ ^ 2 / (1 - ρ) ≤ β⁻¹ * (ρ ^ 2 / (1 - ρ)) :=
      le_mul_of_one_le_left (div_nonneg (sq_nonneg ρ) (le_of_lt (sub_pos.mpr hρ1))) h1
    linarith
  linarith

/-- Confidentiality gap $\Delta_{\mathrm{B}}(\rho) - \beta \Delta_{\mathrm{E}}(\beta, \rho)
\ge 1 - \beta$ for $\beta \in (0, 1]$ and $\rho \in (0, 1)$. -/
theorem legitimateAoI_sub_mul_eavesdropperAoI {β ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    1 - β ≤ legitimateAoI ρ - β * eavesdropperAoI β ρ := by
  have hβρ1 : β * ρ < 1 := mul_lt_one_of_le_one_of_lt_one hβ1 hρ0 hρ1
  rw [legitimateAoI_def, eavesdropperAoI_def, mm1NormAverageAoI_def, mm1NormAverageAoI_def]
  have hinv : β * (β * ρ)⁻¹ = ρ⁻¹ := by
    field_simp [ne_of_gt hβ0, ne_of_gt hρ0]
  have htail : β * ((β * ρ) ^ 2 / (1 - β * ρ)) ≤ ρ ^ 2 / (1 - ρ) := by
    have hβcube : β ^ 3 ≤ 1 := by nlinarith [sq_nonneg β]
    have hnum : β * (β * ρ) ^ 2 ≤ ρ ^ 2 := by
      calc β * (β * ρ) ^ 2 = β ^ 3 * ρ ^ 2 := by ring
      _ ≤ 1 * ρ ^ 2 := mul_le_mul_of_nonneg_right hβcube (sq_nonneg ρ)
      _ = ρ ^ 2 := one_mul _
    have hden : 1 - ρ ≤ 1 - β * ρ := by nlinarith
    simpa [mul_div_assoc'] using div_le_div₀ (sq_nonneg ρ) hnum (sub_pos.mpr hρ1) hden
  linarith

/-- Upper bound $f(\beta, a, \rho) \le \beta^{-1} [\Delta_{\mathrm{B}}(\rho)]^{-a}$ for
$\beta \in (0, 1]$ and $\rho \in (0, 1)$. -/
theorem bergsonObjective_le_inv_mul_rpow {β a ρ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    bergsonObjective β a ρ ≤ β⁻¹ * legitimateAoI ρ ^ (-a) := by
  have hpos := legitimateAoI_pos hρ0 hρ1
  rw [bergsonObjective_eq_div hρ0 hρ1, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hpos)]
  have hmul : legitimateAoI ρ ^ (-(a + 1)) =
      legitimateAoI ρ ^ (-a) * (legitimateAoI ρ)⁻¹ := by
    have heq : -(a + 1) = -a + (-1 : ℝ) := by ring
    rw [heq, Real.rpow_add hpos, Real.rpow_neg_one]
  rw [hmul]
  have hcmp := eavesdropperAoI_le_inv_mul_legitimateAoI hβ0 hβ1 hρ0 hρ1
  have hrpow_nn : 0 ≤ legitimateAoI ρ ^ (-a) := Real.rpow_nonneg (le_of_lt hpos) _
  calc
    eavesdropperAoI β ρ * (legitimateAoI ρ ^ (-a) * (legitimateAoI ρ)⁻¹)
      = legitimateAoI ρ ^ (-a) * (eavesdropperAoI β ρ * (legitimateAoI ρ)⁻¹) := by ring
    _ ≤ legitimateAoI ρ ^ (-a) * (β⁻¹ * legitimateAoI ρ * (legitimateAoI ρ)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcmp (inv_nonneg.mpr (le_of_lt hpos))) hrpow_nn
    _ = β⁻¹ * legitimateAoI ρ ^ (-a) := by
      field_simp [ne_of_gt hpos]

/-- As $\rho \to 0^+$, $f(\beta, a, \rho) \to 0$ for every $\beta \in (0, 1]$ and $a > 0$. -/
theorem tendsto_bergsonObjective_zero_right {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) :
    Tendsto (bergsonObjective β a) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hupper : Tendsto (fun ρ ↦ β⁻¹ * legitimateAoI ρ ^ (-a))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hpow : Tendsto (fun ρ ↦ legitimateAoI ρ ^ (-a))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) :=
      (tendsto_rpow_neg_atTop ha).comp tendsto_mm1NormAverageAoI_zero_right
    simpa using hpow.const_mul β⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      ρ hρ0 hρ1
    exact le_of_lt (bergsonObjective_pos hβ0 hβ1 hρ0 hρ1)
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      ρ hρ0 hρ1
    exact bergsonObjective_le_inv_mul_rpow hβ0 hβ1 hρ0 hρ1

/-- As $\rho \to 1^-$, $f(\beta, a, \rho) \to 0$ for every $\beta \in (0, 1]$ and $a > 0$. -/
theorem tendsto_bergsonObjective_one_left {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (ha : 0 < a) :
    Tendsto (bergsonObjective β a) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
  have hupper : Tendsto (fun ρ ↦ β⁻¹ * legitimateAoI ρ ^ (-a))
      (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
    have hpow : Tendsto (fun ρ ↦ legitimateAoI ρ ^ (-a))
        (nhdsWithin 1 (Iio 1)) (𝓝 0) :=
      (tendsto_rpow_neg_atTop ha).comp tendsto_mm1NormAverageAoI_one_left
    simpa using hpow.const_mul β⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
      ρ hρ0 hρ1
    exact le_of_lt (bergsonObjective_pos hβ0 hβ1 hρ0 hρ1)
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
      ρ hρ0 hρ1
    exact bergsonObjective_le_inv_mul_rpow hβ0 hβ1 hρ0 hρ1

end ComparisonAndLimits

end Papers.arxiv_2306_08475

end
