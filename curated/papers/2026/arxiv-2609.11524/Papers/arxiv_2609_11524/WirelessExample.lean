module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Osvaldo Simeone,
   "Risk-Averse Decision Making with Multi-Level Reliability Guarantees", arXiv:2609.11524 (v1),
   https://arxiv.org/abs/2609.11524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2609_11524.Dual
public import Papers.arxiv_2609_11524.PredictionSets

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two-Channel Diversity Wireless Transmission System and Multi-Level Pareto Analysis

This file formalizes Section 5 of `arXiv:2609.11524v1`: the diversity-based wireless communication
model, its canonical probability measures and Markov kernels ($X \sim \mathrm{Unif}[-1, 1]$,
$Z \mid X = x \sim \mathrm{Bern}(q(x))$, $G_1 \sim \mathrm{Exp}(1)$,
$G_2 \sim \mathrm{Gamma}(6, 1/6)$), unified instantiation of Lemma 1 sandwich bounds, Theorem 1
strong duality, and Proposition 1 prediction-set equivalence on the `[0, 1]`-constrained wireless
action utility (`wirelessActionUtility` on `unitInterval`), discrete-grid cumulative maximization
over ordered reliability levels $t_1 \le t_2$, tightening monotonicity and equal-outage collapse
along the Figure 2 and Figure 3 outage grids, and the supported Pareto frontier certificate
trade-off across service levels.

## Main declarations

* `Papers.arxiv_2609_11524.WirelessState`, `Papers.arxiv_2609_11524.wirelessLinkProb`,
  `Papers.arxiv_2609_11524.wirelessSideInfoMeasure`,
  `Papers.arxiv_2609_11524.wirelessBlockageKernel`,
  `Papers.arxiv_2609_11524.wirelessRayleighMeasure`,
  `Papers.arxiv_2609_11524.wirelessNakagamiMeasure`,
  `Papers.arxiv_2609_11524.wirelessStateKernel`,
  `Papers.arxiv_2609_11524.wirelessJointMeasure`.
* `Papers.arxiv_2609_11524.wirelessKappa`, `Papers.arxiv_2609_11524.wirelessRho`,
  `Papers.arxiv_2609_11524.wirelessUmax`, `Papers.arxiv_2609_11524.wirelessCombinedGain`,
  `Papers.arxiv_2609_11524.rateOfGain`, `Papers.arxiv_2609_11524.wirelessRateUtility`,
  `Papers.arxiv_2609_11524.wirelessActionUtility`,
  `Papers.arxiv_2609_11524.le_rateOfGain_iff`.
* `Papers.arxiv_2609_11524.prefixMax`,
  `Papers.arxiv_2609_11524.sup_orderedPairs_eq_sup_prefixMax`.
* `Papers.arxiv_2609_11524.fig2Alpha1`, `Papers.arxiv_2609_11524.fig2Alpha2Grid`,
  `Papers.arxiv_2609_11524.fig3Alpha1`, `Papers.arxiv_2609_11524.fig3Alpha2Grid`,
  `Papers.arxiv_2609_11524.radpoOpt_mono_outage`,
  `Papers.arxiv_2609_11524.radpoOpt_two_eq_singleLevelOpt_of_eq`,
  `Papers.arxiv_2609_11524.pareto_frontier_certificate_tradeoff`,
  `Papers.arxiv_2609_11524.radpoObj_pareto_certificate_tradeoff`.
* `Papers.arxiv_2609_11524.isRegularDualInstance_wireless`,
  `Papers.arxiv_2609_11524.isRegularDualInstance_fig2`,
  `Papers.arxiv_2609_11524.isRegularDualInstance_fig3`,
  `Papers.arxiv_2609_11524.wireless_radpo_sandwich`,
  `Papers.arxiv_2609_11524.wireless_radpoOpt_eq_racpoOpt`,
  `Papers.arxiv_2609_11524.wireless_fig2_antitone_grid`,
  `Papers.arxiv_2609_11524.wireless_fig2_right_endpoint`,
  `Papers.arxiv_2609_11524.wireless_fig3_antitone_grid`,
  `Papers.arxiv_2609_11524.wireless_fig3_equal_outage`,
  `Papers.arxiv_2609_11524.wireless_calibration_strong_duality`.

## Source correspondence

* `main.tex` (`arXiv:2609.11524v1`):
  * Section 5, paragraph 1 (stochastic channel & side-information
    model): `wirelessSideInfoMeasure`, `isProbabilityMeasure_wirelessSideInfoMeasure`,
    `isAtomless_wirelessSideInfoMeasure`, `wirelessClampedLinkProb`, `wirelessBlockageKernel`,
    `wirelessRayleighMeasure`, `wirelessNakagamiMeasure`, `wirelessStateKernel`,
    `wirelessJointMeasure`, `isRegularDualInstance_wireless`, `wireless_radpo_sandwich`,
    `wireless_radpoOpt_eq_racpoOpt`, `wireless_calibration_strong_duality`
  * Section 5, Eq. (16): `WirelessState`, `wirelessLinkProb`,
    `wirelessKappa`, `wirelessCombinedGain`, `wirelessCombinedGain_blocked`,
    `wirelessCombinedGain_unblocked`, `wirelessCombinedGain_nonneg`
  * Section 5, Eq. (17): `wirelessRho`, `wirelessUmax`, `rateOfGain`,
    `wirelessRateUtility`, `wirelessActionUtility`, `wirelessRateUtility_eq_of_nonneg_gains`,
    `wirelessActionUtility_eq_of_nonneg_gains`, `isBoundedUtility_wirelessRateUtility`,
    `isBoundedUtility_wirelessActionUtility`, `rateOfGain_monotone`, `le_rateOfGain_iff`
  * Section 5, paragraph 2 (cumulative maximization over $t_1 \le t_2$): `prefixMax`,
    `prefixMax_zero`, `prefixMax_succ`, `sup_orderedPairs_eq_sup_prefixMax`
  * Section 5, paragraph 3 and Figure 2: `fig2Alpha1`, `fig2Alpha2Grid`,
    `isOutageLevelSeq_fig2`, `isRegularDualInstance_fig2`, `IsRADPOFeasible.mono_outage`,
    `radpoOpt_mono_outage`, `radpoOpt_two_mono_second_outage`, `radpoOpt_fig2_antitone_grid`,
    `wireless_fig2_antitone_grid`, `radpoOpt_two_eq_singleLevelOpt_of_eq`,
    `radpoOpt_fig2_right_endpoint`, `wireless_fig2_right_endpoint`
  * Section 5, paragraph 4 and Figure 3: `fig3Alpha1`, `fig3Alpha2Grid`,
    `isOutageLevelSeq_fig3`, `isRegularDualInstance_fig3`, `radpoOpt_fig3_antitone_grid`,
    `wireless_fig3_antitone_grid`, `radpoOpt_fig3_equal_outage`, `wireless_fig3_equal_outage`,
    `pareto_frontier_certificate_tradeoff`, `radpoObj_pareto_certificate_tradeoff`

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators ProbabilityTheory

noncomputable section

namespace Papers.arxiv_2609_11524

/-! ### Two-Channel Diversity Wireless Transmission System -/

/-- Unobserved wireless channel state $Y = (Z, G_1, G_2)$, where $Z \in \mathrm{Bool}$ is the
second-channel availability indicator (`true` when unblocked, `false` when blocked), $G_1 \in
\mathbb{R}$ is the first-channel power gain, and $G_2 \in \mathbb{R}$ is the second-channel power
gain. -/
abbrev WirelessState : Type := Bool × ℝ × ℝ

/-- Conditional link-availability probability $q(x) = 0.85 + 0.05 x = \frac{17}{20} +
\frac{1}{20} x$ of the second wireless channel given side information $x \in [-1, 1]$. -/
def wirelessLinkProb (x : ℝ) : ℝ :=
  17 / 20 + (1 / 20) * x

theorem wirelessLinkProb_def (x : ℝ) :
    wirelessLinkProb x = 17 / 20 + (1 / 20) * x := by
  rfl

/-- The conditional link-availability probability $q(x)$ is strictly increasing in the side
information $x$. -/
theorem wirelessLinkProb_strictMono : StrictMono wirelessLinkProb := by
  intro x y hxy
  unfold wirelessLinkProb
  linarith

/-- The conditional link-availability probability $q(x)$ is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem wirelessLinkProb_continuous : Continuous wirelessLinkProb := by
  unfold wirelessLinkProb
  fun_prop

/-- For side information $x \in [-1, 1]$, the conditional link-availability probability $q(x)$ lies
in $[4/5, 9/10] = [0.80, 0.90]$. -/
theorem wirelessLinkProb_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    wirelessLinkProb x ∈ Set.Icc (4 / 5 : ℝ) (9 / 10) := by
  rcases hx with ⟨hx_lo, hx_hi⟩
  unfold wirelessLinkProb
  constructor <;> linarith

/-- For side information $x \in [-1, 1]$, the conditional link-availability probability satisfies
$0 < q(x) < 1$. -/
theorem wirelessLinkProb_pos_and_lt_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < wirelessLinkProb x ∧ wirelessLinkProb x < 1 := by
  have hmem := wirelessLinkProb_mem_Icc hx
  rcases hmem with ⟨hlo, hhi⟩
  constructor <;> linarith

/-! ### Nominal Wireless System and Outage Grid Parameters -/

/-- Nominal relative power gain $\kappa = 10^{11/10}$ ($11\text{ dB}$) of the second wireless
channel. -/
noncomputable def wirelessKappa : ℝ :=
  (10 : ℝ) ^ ((11 : ℝ) / 10)

theorem wirelessKappa_def :
    wirelessKappa = (10 : ℝ) ^ ((11 : ℝ) / 10) := by
  rfl

/-- The nominal relative gain $\kappa = 10^{11/10}$ is strictly greater than $1$. -/
theorem one_lt_wirelessKappa : 1 < wirelessKappa := by
  unfold wirelessKappa
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

/-- The nominal relative gain $\kappa = 10^{11/10}$ is strictly positive. -/
theorem wirelessKappa_pos : 0 < wirelessKappa :=
  lt_trans zero_lt_one one_lt_wirelessKappa

theorem wirelessKappa_nonneg : 0 ≤ wirelessKappa :=
  le_of_lt wirelessKappa_pos

/-- Nominal signal-to-noise ratio parameter $\rho = 10$ ($10\text{ dB}$). -/
def wirelessRho : ℝ := 10

theorem wirelessRho_def : wirelessRho = 10 := by
  rfl

theorem wirelessRho_pos : 0 < wirelessRho := by
  unfold wirelessRho
  norm_num

theorem wirelessRho_nonneg : 0 ≤ wirelessRho :=
  le_of_lt wirelessRho_pos

/-- Nominal maximum transmission rate $u_{\max} = 8$ ($\text{bit/s/Hz}$). -/
def wirelessUmax : ℝ := 8

theorem wirelessUmax_def : wirelessUmax = 8 := by
  rfl

theorem wirelessUmax_pos : 0 < wirelessUmax := by
  unfold wirelessUmax
  norm_num

theorem wirelessUmax_nonneg : 0 ≤ wirelessUmax :=
  le_of_lt wirelessUmax_pos

/-- Fixed first-level target outage probability $\alpha_1 = 0.15$ ($85\%$ coverage) for the
equal-weight stress experiment. -/
def fig2Alpha1 : ℝ := 3 / 20

theorem fig2Alpha1_def : fig2Alpha1 = 3 / 20 := by
  rfl

/-- Grid of second-level target outage probabilities
$\alpha_2 \in \{0.15, 0.10, 0.05, 0.03, 0.01\}$ ($85\%$ to $99\%$ coverage) for the equal-weight
stress experiment. -/
def fig2Alpha2Grid : Fin 5 → ℝ :=
  ![3 / 20, 1 / 10, 1 / 20, 3 / 100, 1 / 100]

theorem fig2Alpha2Grid_def :
    fig2Alpha2Grid = ![3 / 20, 1 / 10, 1 / 20, 3 / 100, 1 / 100] := by
  rfl

/-- The second-level outage probability grid `fig2Alpha2Grid` is antitone in the grid index. -/
theorem fig2Alpha2Grid_antitone : Antitone fig2Alpha2Grid := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [fig2Alpha2Grid]

/-- Every pair $(\alpha_1, \alpha_2)$ in the equal-weight stress experiment grid satisfies
$1 > \alpha_1 \ge \alpha_2 > 0$. -/
theorem isOutageLevelSeq_fig2 (j : Fin 5) :
    IsOutageLevelSeq ![fig2Alpha1, fig2Alpha2Grid j] := by
  rw [isOutageLevelSeq_iff]
  refine ⟨?_, ?_⟩
  · intro k
    fin_cases k <;> fin_cases j <;> norm_num [fig2Alpha1, fig2Alpha2Grid]
  · intro k₁ k₂
    fin_cases k₁ <;> fin_cases k₂ <;> fin_cases j <;>
      norm_num [fig2Alpha1, fig2Alpha2Grid]

/-- Fixed first-level target outage probability $\alpha_1 = 0.20$ ($80\%$ coverage) for the
supported Pareto frontier experiment. -/
def fig3Alpha1 : ℝ := 1 / 5

theorem fig3Alpha1_def : fig3Alpha1 = 1 / 5 := by
  rfl

/-- Grid of second-level target outage probabilities
$\alpha_2 \in \{0.20, 0.15, 0.10, 0.05, 0.03, 0.01\}$ ($80\%$ to $99\%$ coverage) for the
supported Pareto frontier experiment. -/
def fig3Alpha2Grid : Fin 6 → ℝ :=
  ![1 / 5, 3 / 20, 1 / 10, 1 / 20, 3 / 100, 1 / 100]

theorem fig3Alpha2Grid_def :
    fig3Alpha2Grid = ![1 / 5, 3 / 20, 1 / 10, 1 / 20, 3 / 100, 1 / 100] := by
  rfl

/-- The second-level outage probability grid `fig3Alpha2Grid` is antitone in the grid index. -/
theorem fig3Alpha2Grid_antitone : Antitone fig3Alpha2Grid := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [fig3Alpha2Grid]

/-- Every pair $(\alpha_1, \alpha_2)$ in the Pareto frontier experiment grid satisfies
$1 > \alpha_1 \ge \alpha_2 > 0$. -/
theorem isOutageLevelSeq_fig3 (j : Fin 6) :
    IsOutageLevelSeq ![fig3Alpha1, fig3Alpha2Grid j] := by
  rw [isOutageLevelSeq_iff]
  refine ⟨?_, ?_⟩
  · intro k
    fin_cases k <;> fin_cases j <;> norm_num [fig3Alpha1, fig3Alpha2Grid]
  · intro k₁ k₂
    fin_cases k₁ <;> fin_cases k₂ <;> fin_cases j <;>
      norm_num [fig3Alpha1, fig3Alpha2Grid]

/-! ### Maximum-Ratio Combining (MRC) Channel Gain and Rate Utility -/

/-- Combined power gain $H(a, (Z, G_1, G_2)) = (1 - a) G_1 + \kappa a \mathbf{1}_Z G_2$ under
maximum-ratio combining when power fraction $a \in [0, 1]$ is allocated to the second channel. -/
def wirelessCombinedGain (κ : ℝ) (a : ℝ) (y : WirelessState) : ℝ :=
  (1 - a) * y.2.1 + if y.1 then κ * a * y.2.2 else 0

theorem wirelessCombinedGain_def (κ : ℝ) (a : ℝ) (y : WirelessState) :
    wirelessCombinedGain κ a y = (1 - a) * y.2.1 + if y.1 then κ * a * y.2.2 else 0 := by
  rfl

/-- When the second channel is blocked ($Z = \mathrm{false}$), the combined gain reduces to the
scaled first-channel power gain $(1 - a) G_1$. -/
@[simp, grind =]
theorem wirelessCombinedGain_blocked (κ a g₁ g₂ : ℝ) :
    wirelessCombinedGain κ a (false, g₁, g₂) = (1 - a) * g₁ := by
  simp [wirelessCombinedGain]

/-- When the second channel is unblocked ($Z = \mathrm{true}$), the combined gain is the linear
combination $(1 - a) G_1 + \kappa a G_2$. -/
@[simp, grind =]
theorem wirelessCombinedGain_unblocked (κ a g₁ g₂ : ℝ) :
    wirelessCombinedGain κ a (true, g₁, g₂) = (1 - a) * g₁ + κ * a * g₂ := by
  simp [wirelessCombinedGain]

/-- Assigning zero power to the second channel ($a = 0$) yields pure first-channel gain $G_1$
regardless of blockage. -/
@[simp, grind =]
theorem wirelessCombinedGain_zero_action (κ : ℝ) (y : WirelessState) :
    wirelessCombinedGain κ 0 y = y.2.1 := by
  simp [wirelessCombinedGain]

/-- Assigning full power to the second channel ($a = 1$) yields $\kappa \mathbf{1}_Z G_2$. -/
@[simp, grind =]
theorem wirelessCombinedGain_one_action (κ : ℝ) (y : WirelessState) :
    wirelessCombinedGain κ 1 y = if y.1 then κ * y.2.2 else 0 := by
  simp [wirelessCombinedGain]

/-- Nonnegativity of the combined channel gain $H(a, Y)$ for $a \in [0, 1]$, $\kappa \ge 0$, and
nonnegative channel gains $G_1, G_2 \ge 0$. -/
theorem wirelessCombinedGain_nonneg {κ a : ℝ} {y : WirelessState}
    (hκ : 0 ≤ κ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hg₁ : 0 ≤ y.2.1) (hg₂ : 0 ≤ y.2.2) :
    0 ≤ wirelessCombinedGain κ a y := by
  rcases ha with ⟨ha0, ha1⟩
  unfold wirelessCombinedGain
  have h1 : 0 ≤ (1 - a) * y.2.1 := mul_nonneg (sub_nonneg.mpr ha1) hg₁
  have h2 : 0 ≤ (if y.1 then κ * a * y.2.2 else 0) := by
    split_ifs
    · exact mul_nonneg (mul_nonneg hκ ha0) hg₂
    · exact le_rfl
  linarith

/-- Continuity of the combined channel gain $a \mapsto H(a, y)$ for any fixed channel state $y$. -/
@[fun_prop]
theorem wirelessCombinedGain_continuous_action (κ : ℝ) (y : WirelessState) :
    Continuous (fun a : ℝ ↦ wirelessCombinedGain κ a y) := by
  unfold wirelessCombinedGain
  split_ifs
  · fun_prop
  · fun_prop

/-- Joint measurability of the combined channel gain $(a, y) \mapsto H(a, y)$. -/
@[fun_prop]
theorem wirelessCombinedGain_measurable (κ : ℝ) :
    Measurable (fun p : ℝ × WirelessState ↦ wirelessCombinedGain κ p.1 p.2) := by
  unfold wirelessCombinedGain
  refine Measurable.add ?_ ?_
  · exact (measurable_const.sub measurable_fst).mul
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  · refine Measurable.ite ?_ ?_ measurable_const
    · have hm : Measurable (fun p : ℝ × WirelessState ↦ p.2.1) :=
        measurable_fst.comp measurable_snd
      exact hm (MeasurableSet.singleton true)
    · exact ((measurable_const.mul measurable_fst).mul
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- Capped logarithmic transmission rate $\min\{\log_2(1 + \rho \max(0, h)), u_{\max}\}$ as a
function of the combined channel gain $h$. -/
noncomputable def rateOfGain (ρ umax h : ℝ) : ℝ :=
  min (Real.logb 2 (1 + ρ * max 0 h)) umax

theorem rateOfGain_def (ρ umax h : ℝ) :
    rateOfGain ρ umax h = min (Real.logb 2 (1 + ρ * max 0 h)) umax := by
  rfl

/-- For nonpositive channel gain $h \le 0$, the transmission rate is $\min(0, u_{\max})$. -/
@[simp, grind =]
theorem rateOfGain_of_nonpos (ρ umax : ℝ) {h : ℝ} (hh : h ≤ 0) :
    rateOfGain ρ umax h = min 0 umax := by
  simp [rateOfGain, max_eq_left hh]

/-- For nonnegative channel gain $h \ge 0$, `rateOfGain` simplifies to
$\min\{\log_2(1 + \rho h), u_{\max}\}$. -/
theorem rateOfGain_eq_of_nonneg (ρ umax : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    rateOfGain ρ umax h = min (Real.logb 2 (1 + ρ * h)) umax := by
  simp [rateOfGain, max_eq_right hh]

/-- The transmission rate map $h \mapsto \mathrm{rateOfGain}(\rho, u_{\max}, h)$ is monotone
increasing in the combined channel gain $h$ whenever $\rho \ge 0$. -/
theorem rateOfGain_monotone {ρ : ℝ} (hρ : 0 ≤ ρ) (umax : ℝ) :
    Monotone (rateOfGain ρ umax) := by
  intro h₁ h₂ hh
  unfold rateOfGain
  refine min_le_min_right umax ?_
  have hmax : max 0 h₁ ≤ max 0 h₂ := max_le_max_left 0 hh
  have hpos₁ : 0 < 1 + ρ * max 0 h₁ := by
    have : 0 ≤ ρ * max 0 h₁ := mul_nonneg hρ (le_max_left 0 h₁)
    linarith
  have hle : 1 + ρ * max 0 h₁ ≤ 1 + ρ * max 0 h₂ := by
    linarith [mul_le_mul_of_nonneg_left hmax hρ]
  exact Real.logb_le_logb_of_le (by norm_num) hpos₁ hle

/-- The transmission rate map $h \mapsto \mathrm{rateOfGain}(\rho, u_{\max}, h)$ is continuous on
$\mathbb{R}$ whenever $\rho \ge 0$. -/
theorem rateOfGain_continuous {ρ : ℝ} (hρ : 0 ≤ ρ) (umax : ℝ) :
    Continuous (rateOfGain ρ umax) := by
  unfold rateOfGain
  refine Continuous.min ?_ continuous_const
  refine Continuous.logb ?_ ?_
  · exact continuous_const.add (continuous_const.mul (continuous_const.max continuous_id))
  · intro h
    have : 0 ≤ ρ * max 0 h := mul_nonneg hρ (le_max_left 0 h)
    linarith

/-- Monotone threshold inversion for the transmission rate: for target rate $v \le u_{\max}$,
signal-to-noise ratio $\rho > 0$, and nonnegative combined channel gain $h \ge 0$, the rate reaches
at least $v$ if and only if the combined channel gain satisfies $h \ge (2^v - 1) / \rho$. -/
theorem le_rateOfGain_iff {ρ umax h v : ℝ}
    (hv_umax : v ≤ umax) (hρ : 0 < ρ) (hh : 0 ≤ h) :
    v ≤ rateOfGain ρ umax h ↔ ((2 : ℝ) ^ v - 1) / ρ ≤ h := by
  rw [rateOfGain_eq_of_nonneg ρ umax hh, le_min_iff, and_iff_left hv_umax]
  have hpos : 0 < 1 + ρ * h := by
    have : 0 ≤ ρ * h := mul_nonneg (le_of_lt hρ) hh
    linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos, div_le_iff₀ hρ]
  constructor <;> intro hle <;> linarith

/-- Specialization of threshold inversion when $0 \le v < u_{\max}$, $\rho > 0$, and $h \ge 0$. -/
theorem le_rateOfGain_iff_of_lt_umax {ρ umax h v : ℝ}
    (hv_lt : v < umax) (hρ : 0 < ρ) (hh : 0 ≤ h) :
    v ≤ rateOfGain ρ umax h ↔ ((2 : ℝ) ^ v - 1) / ρ ≤ h :=
  le_rateOfGain_iff (le_of_lt hv_lt) hρ hh

/-- Wireless transmission rate utility
$u(a, Y) = \min\{\log_2(1 + \rho \max(0, H(a, Y))), u_{\max}\}$. -/
noncomputable def wirelessRateUtility (κ ρ umax : ℝ) (a : ℝ) (y : WirelessState) : ℝ :=
  min (Real.logb 2 (1 + ρ * max 0 (wirelessCombinedGain κ a y))) umax

theorem wirelessRateUtility_def (κ ρ umax : ℝ) (a : ℝ) (y : WirelessState) :
    wirelessRateUtility κ ρ umax a y =
      min (Real.logb 2 (1 + ρ * max 0 (wirelessCombinedGain κ a y))) umax := by
  rfl

/-- `wirelessRateUtility` factors as `rateOfGain` composed with `wirelessCombinedGain`. -/
theorem wirelessRateUtility_eq_rateOfGain (κ ρ umax a : ℝ) (y : WirelessState) :
    wirelessRateUtility κ ρ umax a y = rateOfGain ρ umax (wirelessCombinedGain κ a y) := by
  rfl

/-- For physical power allocations $a \in [0, 1]$, $\kappa \ge 0$, and nonnegative channel power
gains $G_1, G_2 \ge 0$, the positive-part guard $\max(0, H(a, Y))$ is redundant and
$u(a, Y) = \min\{\log_2(1 + \rho H(a, Y)), u_{\max}\}$. -/
theorem wirelessRateUtility_eq_of_nonneg_gains {κ ρ umax a : ℝ} {y : WirelessState}
    (hκ : 0 ≤ κ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hg₁ : 0 ≤ y.2.1) (hg₂ : 0 ≤ y.2.2) :
    wirelessRateUtility κ ρ umax a y =
      min (Real.logb 2 (1 + ρ * wirelessCombinedGain κ a y)) umax := by
  rw [wirelessRateUtility_eq_rateOfGain,
    rateOfGain_eq_of_nonneg ρ umax (wirelessCombinedGain_nonneg hκ ha hg₁ hg₂)]

/-- The wireless transmission rate utility satisfies `IsBoundedUtility` with upper bound $u_{\max}$
whenever $\rho \ge 0$ and $0 \le u_{\max}$. -/
theorem isBoundedUtility_wirelessRateUtility (κ : ℝ) {ρ umax : ℝ}
    (hρ : 0 ≤ ρ) (humax : 0 ≤ umax) :
    IsBoundedUtility (wirelessRateUtility κ ρ umax) umax := by
  rw [isBoundedUtility_iff]
  intro a y
  unfold wirelessRateUtility
  refine ⟨le_min ?_ humax, min_le_right _ _⟩
  apply Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
  have : 0 ≤ ρ * max 0 (wirelessCombinedGain κ a y) :=
    mul_nonneg hρ (le_max_left 0 _)
  linarith

/-- The wireless transmission rate utility with the paper's nominal parameters
($\kappa = 10^{11/10}$, $\rho = 10$, $u_{\max} = 8$) satisfies `IsBoundedUtility` with upper bound
$u_{\max} = 8$. -/
theorem isBoundedUtility_nominalWireless :
    IsBoundedUtility (wirelessRateUtility wirelessKappa wirelessRho wirelessUmax) wirelessUmax :=
  isBoundedUtility_wirelessRateUtility wirelessKappa wirelessRho_nonneg wirelessUmax_nonneg

/-- Continuity of the wireless transmission rate utility $a \mapsto u(a, y)$ in the action $a$
whenever $\rho \ge 0$. -/
theorem wirelessRateUtility_continuous_action (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (umax : ℝ)
    (y : WirelessState) :
    Continuous (fun a : ℝ ↦ wirelessRateUtility κ ρ umax a y) :=
  (rateOfGain_continuous hρ umax).comp (wirelessCombinedGain_continuous_action κ y)

/-- Joint measurability of the wireless transmission rate utility $(a, y) \mapsto u(a, y)$ whenever
$\rho \ge 0$. -/
theorem wirelessRateUtility_measurable (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (umax : ℝ) :
    Measurable (fun p : ℝ × WirelessState ↦ wirelessRateUtility κ ρ umax p.1 p.2) :=
  (rateOfGain_continuous hρ umax).measurable.comp (wirelessCombinedGain_measurable κ)

/-- Threshold inversion for the wireless transmission rate utility on physical states: for
$v \le u_{\max}$, $\rho > 0$, $\kappa \ge 0$, $a \in [0, 1]$, and $G_1, G_2 \ge 0$, the utility
 satisfies $u(a, Y) \ge v$ if and only if the combined channel gain satisfies
$H(a, Y) \ge (2^v - 1) / \rho$. -/
theorem le_wirelessRateUtility_iff {κ ρ umax a v : ℝ} {y : WirelessState}
    (hv_umax : v ≤ umax) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hg₁ : 0 ≤ y.2.1) (hg₂ : 0 ≤ y.2.2) :
    v ≤ wirelessRateUtility κ ρ umax a y ↔ ((2 : ℝ) ^ v - 1) / ρ ≤ wirelessCombinedGain κ a y :=
  le_rateOfGain_iff hv_umax hρ (wirelessCombinedGain_nonneg hκ ha hg₁ hg₂)

/-! ### Cumulative Maximization Over Ordered Discrete Grids $t_1 \le t_2$ -/

/-- Prefix cumulative maximum $\max_{i \le j} f_1(i)$ of a level-1 discrete grid objective
$f_1 : \mathrm{Fin}(N + 1) \to \mathbb{R}$ up to grid index $j$. -/
def prefixMax {N : ℕ} (f₁ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℝ :=
  Finset.sup' (Finset.univ.filter (fun i : Fin (N + 1) ↦ i ≤ j)) ⟨j, by simp⟩ f₁

theorem prefixMax_def {N : ℕ} (f₁ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    prefixMax f₁ j =
      Finset.sup' (Finset.univ.filter (fun i : Fin (N + 1) ↦ i ≤ j)) ⟨j, by simp⟩ f₁ := by
  rfl

/-- For every grid index $i \le j$, $f_1(i) \le \mathrm{prefixMax}(f_1, j)$. -/
theorem le_prefixMax {N : ℕ} (f₁ : Fin (N + 1) → ℝ) {i j : Fin (N + 1)} (hij : i ≤ j) :
    f₁ i ≤ prefixMax f₁ j := by
  unfold prefixMax
  exact Finset.le_sup' f₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩)

/-- Upper-bound universal property of `prefixMax`: $\mathrm{prefixMax}(f_1, j) \le c$ if and only if
$f_1(i) \le c$ for all $i \le j$. -/
@[simp, grind =]
theorem prefixMax_le_iff {N : ℕ} (f₁ : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (c : ℝ) :
    prefixMax f₁ j ≤ c ↔ ∀ i : Fin (N + 1), i ≤ j → f₁ i ≤ c := by
  constructor
  · intro h i hij
    exact le_trans (le_prefixMax f₁ hij) h
  · intro h
    unfold prefixMax
    refine Finset.sup'_le _ _ (fun i hi ↦ ?_)
    exact h i (Finset.mem_filter.mp hi).2

/-- The prefix cumulative maximum $j \mapsto \mathrm{prefixMax}(f_1, j)$ is monotone increasing in
the grid index $j$. -/
theorem prefixMax_monotone {N : ℕ} (f₁ : Fin (N + 1) → ℝ) :
    Monotone (prefixMax f₁) := by
  intro j₁ j₂ hj
  rw [prefixMax_le_iff]
  intro i hij₁
  exact le_prefixMax f₁ (le_trans hij₁ hj)

/-- Base case of the cumulative maximum recursion: at index $0$, $\mathrm{prefixMax}(f_1, 0) =
f_1(0)$. -/
@[simp, grind =]
theorem prefixMax_zero {N : ℕ} (f₁ : Fin (N + 1) → ℝ) :
    prefixMax f₁ 0 = f₁ 0 := by
  apply le_antisymm
  · rw [prefixMax_le_iff]
    intro i hi
    have hi0 : i = 0 := le_antisymm hi (Fin.zero_le i)
    rw [hi0]
  · exact le_prefixMax f₁ le_rfl

/-- $O(1)$ step recursion for the prefix cumulative maximum:
$\mathrm{prefixMax}(f_1, j + 1) = \max(\mathrm{prefixMax}(f_1, j), f_1(j + 1))$. -/
@[simp, grind =]
theorem prefixMax_succ {N : ℕ} (f₁ : Fin (N + 1) → ℝ) (j : Fin N) :
    prefixMax f₁ j.succ = max (prefixMax f₁ j.castSucc) (f₁ j.succ) := by
  apply le_antisymm
  · rw [prefixMax_le_iff]
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact le_max_right _ _
    · have hij : i ≤ j.castSucc := Nat.le_of_lt_succ hlt
      exact le_trans (le_prefixMax f₁ hij) (le_max_left _ _)
  · refine max_le ?_ (le_prefixMax f₁ le_rfl)
    exact prefixMax_monotone f₁ (Fin.castSucc_le_succ j)

/-- Exact cumulative-maximization reduction over ordered discrete grids: maximizing
$f_1(i) + f_2(j)$ over all ordered index pairs $(i, j)$ with $i \le j$ equals the single-index
maximum $\max_j (\mathrm{prefixMax}(f_1, j) + f_2(j))$. -/
theorem sup_orderedPairs_eq_sup_prefixMax {N : ℕ} (f₁ f₂ : Fin (N + 1) → ℝ) :
    Finset.sup'
      (Finset.univ.filter (fun p : Fin (N + 1) × Fin (N + 1) ↦ p.1 ≤ p.2))
      ⟨(0, 0), by simp⟩
      (fun p ↦ f₁ p.1 + f₂ p.2) =
    Finset.sup'
      Finset.univ
      ⟨0, by simp⟩
      (fun j : Fin (N + 1) ↦ prefixMax f₁ j + f₂ j) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ ?_
    rintro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hle : f₁ i + f₂ j ≤ prefixMax f₁ j + f₂ j := by
      linarith [le_prefixMax f₁ hp]
    exact le_trans hle (Finset.le_sup' (fun k : Fin (N + 1) ↦ prefixMax f₁ k + f₂ k)
      (Finset.mem_univ j))
  · refine Finset.sup'_le _ _ ?_
    intro j _
    have hpref : prefixMax f₁ j ≤
        Finset.sup'
          (Finset.univ.filter (fun p : Fin (N + 1) × Fin (N + 1) ↦ p.1 ≤ p.2))
          ⟨(0, 0), by simp⟩
          (fun p ↦ f₁ p.1 + f₂ p.2) - f₂ j := by
      refine (prefixMax_le_iff f₁ j _).mpr (fun i hij ↦ ?_)
      have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin (N + 1) × Fin (N + 1) ↦ p.1 ≤ p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩
      have hsup := Finset.le_sup' (fun p : Fin (N + 1) × Fin (N + 1) ↦ f₁ p.1 + f₂ p.2) hmem
      linarith
    linarith

/-! ### Tightening Monotonicity and Equal-Outage Collapse -/

/-- Relaxing the target outage probabilities from $\boldsymbol{\alpha}$ to $\boldsymbol{\alpha}'$
with $\alpha_k \le \alpha'_k$ preserves $\mathrm{RA\text{-}DPO}$ feasibility; equivalently,
tightening $\alpha'_k$ to $\alpha_k \le \alpha'_k$ shrinks the feasible set. -/
theorem IsRADPOFeasible.mono_outage {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (X × Y)} {u : A → Y → ℝ} {umax : ℝ} {K : ℕ}
    {α α' : Fin K → ℝ} {a : X → A} {ν : Fin K → X → ℝ}
    (hfeas : IsRADPOFeasible P u umax α a ν) (hα : ∀ k : Fin K, α k ≤ α' k) :
    IsRADPOFeasible P u umax α' a ν := by
  rw [isRADPOFeasible_iff] at hfeas ⊢
  refine ⟨hfeas.1, fun k ↦ ?_, hfeas.2.2⟩
  have hrel := hfeas.2.1 k
  have hk := hα k
  linarith

/-- The set of achievable $\mathrm{RA\text{-}DPO}$ objective values is monotone increasing with
respect to the target outage probability vector $\boldsymbol{\alpha}$. -/
theorem radpoFeasibleValSet_mono_outage {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (u : A → Y → ℝ) (umax : ℝ) {K : ℕ}
    {α α' : Fin K → ℝ} (hα : ∀ k : Fin K, α k ≤ α' k) (w : Fin K → ℝ) :
    radpoFeasibleValSet P u umax α w ⊆ radpoFeasibleValSet P u umax α' w := by
  intro v hv
  rw [mem_radpoFeasibleValSet_iff] at hv ⊢
  rcases hv with ⟨a, ν, hfeas, rfl⟩
  exact ⟨a, ν, hfeas.mono_outage hα, rfl⟩

/-- Monotonicity of the multi-level optimal value $\mathrm{OPT}(\boldsymbol{\alpha})$ with respect
to the outage probability vector $\boldsymbol{\alpha}$: tightening reliability requirements
($\alpha_k \le \alpha'_k$) decreases or preserves the optimal weighted certificate value. -/
theorem radpoOpt_mono_outage {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α α' w : Fin K → ℝ}
    (hα0 : ∀ k : Fin K, 0 ≤ α k) (hα : ∀ k : Fin K, α k ≤ α' k) (hw : ∀ k : Fin K, 0 ≤ w k) :
    radpoOpt P u umax α w ≤ radpoOpt P u umax α' w := by
  rw [radpoOpt_le_iff hu humax hα0 hw]
  intro a ν hfeas
  exact le_radpoOpt_of_isRADPOFeasible hw (hfeas.mono_outage hα)

/-- Two-level specialization of outage monotonicity: for fixed first-level outage probability
$\alpha_1 \ge 0$, lowering the second-level outage probability from $\alpha'_2$ to
$\alpha_2 \le \alpha'_2$ decreases or preserves $\mathrm{OPT}((\alpha_1, \alpha_2))$. -/
theorem radpoOpt_two_mono_second_outage {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {α₁ α₂ α₂' : ℝ} {w : Fin 2 → ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (h₂ : α₂ ≤ α₂') (hw : ∀ k : Fin 2, 0 ≤ w k) :
    radpoOpt P u umax ![α₁, α₂] w ≤ radpoOpt P u umax ![α₁, α₂'] w := by
  refine radpoOpt_mono_outage P hu humax ?_ ?_ hw
  · intro k
    fin_cases k <;> simp [hα₁, hα₂]
  · intro k
    fin_cases k <;> simp [h₂]

/-- Along the equal-weight stress test grid `fig2Alpha2Grid`, increasing the grid index $j$
(which lowers $\alpha_2$ from $0.15$ down to $0.01$) monotonically decreases the optimal value
$\mathrm{OPT}((\alpha_1, \alpha_2))$. -/
theorem radpoOpt_fig2_antitone_grid {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {w : Fin 2 → ℝ} (hw : ∀ k : Fin 2, 0 ≤ w k) :
    Antitone (fun j : Fin 5 ↦ radpoOpt P u umax ![fig2Alpha1, fig2Alpha2Grid j] w) := by
  intro j₁ j₂ hj
  have hseq₂ := isOutageLevelSeq_fig2 j₂
  exact radpoOpt_two_mono_second_outage P hu humax (hseq₂.nonneg 0) (hseq₂.nonneg 1)
    (fig2Alpha2Grid_antitone hj) hw

/-- Along the Pareto experiment grid `fig3Alpha2Grid`, increasing the grid index $j$ (which lowers
$\alpha_2$ from $0.20$ down to $0.01$) monotonically shifts the scalarized optimal value
$\mathrm{OPT}((\alpha_1, \alpha_2))$ downward. -/
theorem radpoOpt_fig3_antitone_grid {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {w : Fin 2 → ℝ} (hw : ∀ k : Fin 2, 0 ≤ w k) :
    Antitone (fun j : Fin 6 ↦ radpoOpt P u umax ![fig3Alpha1, fig3Alpha2Grid j] w) := by
  intro j₁ j₂ hj
  have hseq₂ := isOutageLevelSeq_fig3 j₂
  exact radpoOpt_two_mono_second_outage P hu humax (hseq₂.nonneg 0) (hseq₂.nonneg 1)
    (fig3Alpha2Grid_antitone hj) hw

/-- When all $K$ service levels share the same outage probability $\alpha_0 \ge 0$, the multi-level
optimal value $\mathrm{OPT}((\alpha_0, \dots, \alpha_0))$ collapses to the single-level optimal
value $\mathrm{OPT}(\alpha_0)$ for any simplex weight vector $w$. -/
theorem radpoOpt_const_eq_singleLevelOpt {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {K : ℕ} {α₀ : ℝ} (hα₀ : 0 ≤ α₀) {w : Fin K → ℝ} (hw : IsSimplexWeight w) :
    radpoOpt P u umax (fun _ : Fin K ↦ α₀) w = singleLevelOpt P u umax α₀ := by
  apply le_antisymm
  · calc radpoOpt P u umax (fun _ : Fin K ↦ α₀) w
        ≤ ∑ k : Fin K, w k * singleLevelOpt P u umax α₀ :=
          radpoOpt_le_sum_mul_singleLevelOpt P hu humax (fun _ ↦ hα₀) hw.nonneg
      _ = (∑ k : Fin K, w k) * singleLevelOpt P u umax α₀ := (Finset.sum_mul _ _ _).symm
      _ = singleLevelOpt P u umax α₀ := by rw [hw.sum_eq_one, one_mul]
  · rw [singleLevelOpt_le_iff hu humax hα₀]
    intro a ν₀ hfeas
    rw [isSingleLevelFeasible_iff] at hfeas
    have hradpo : IsRADPOFeasible P u umax (fun _ : Fin K ↦ α₀) a (fun _ ↦ ν₀) := by
      rw [isRADPOFeasible_iff]
      exact ⟨fun _ x ↦ hfeas.1 x, fun _ ↦ hfeas.2, fun _ _ _ _ ↦ le_rfl⟩
    have hobj : radpoObj P.fst w (fun _ ↦ ν₀) = singleLevelObj P.fst ν₀ := by
      rw [radpoObj_def, singleLevelObj_def, ← Finset.sum_mul, hw.sum_eq_one, one_mul]
    rw [← hobj]
    exact le_radpoOpt_of_isRADPOFeasible hw.nonneg hradpo

/-- Two-level equal-outage collapse: when $\alpha_1 = \alpha_2 = \alpha_0 \ge 0$, the two-level
optimal value $\mathrm{OPT}((\alpha_0, \alpha_0))$ coincides with the single-level optimal value
$\mathrm{OPT}(\alpha_0)$ for every simplex weight vector $w = (w_1, w_2)$. -/
theorem radpoOpt_two_eq_singleLevelOpt_of_eq {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {α₀ : ℝ} (hα₀ : 0 ≤ α₀) {w : Fin 2 → ℝ} (hw : IsSimplexWeight w) :
    radpoOpt P u umax ![α₀, α₀] w = singleLevelOpt P u umax α₀ := by
  have hconst : (![α₀, α₀] : Fin 2 → ℝ) = fun _ : Fin 2 ↦ α₀ := by
    ext k
    fin_cases k <;> rfl
  rw [hconst, radpoOpt_const_eq_singleLevelOpt P hu humax hα₀ hw]

/-- At the right endpoint $j = 0$ of the equal-weight stress test grid (`fig2Alpha2Grid 0 =
fig2Alpha1 = 0.15`), the two-level optimum coincides with the single-level optimum
$\mathrm{OPT}(0.15)$. -/
theorem radpoOpt_fig2_right_endpoint {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {w : Fin 2 → ℝ} (hw : IsSimplexWeight w) :
    radpoOpt P u umax ![fig2Alpha1, fig2Alpha2Grid 0] w = singleLevelOpt P u umax fig2Alpha1 := by
  have h0 : fig2Alpha2Grid 0 = fig2Alpha1 := rfl
  rw [h0]
  exact radpoOpt_two_eq_singleLevelOpt_of_eq P hu humax (by norm_num [fig2Alpha1]) hw

/-- At the equal-outage index $j = 0$ of the Pareto frontier grid (`fig3Alpha2Grid 0 =
fig3Alpha1 = 0.20`), the two-level optimum coincides with the single-level optimum
$\mathrm{OPT}(0.20)$ for every simplex weight vector $w$. -/
theorem radpoOpt_fig3_equal_outage {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] [Nonempty A]
    {u : A → Y → ℝ} {umax : ℝ} (hu : IsBoundedUtility u umax) (humax : 0 ≤ umax)
    {w : Fin 2 → ℝ} (hw : IsSimplexWeight w) :
    radpoOpt P u umax ![fig3Alpha1, fig3Alpha2Grid 0] w = singleLevelOpt P u umax fig3Alpha1 := by
  have h0 : fig3Alpha2Grid 0 = fig3Alpha1 := rfl
  rw [h0]
  exact radpoOpt_two_eq_singleLevelOpt_of_eq P hu humax (by norm_num [fig3Alpha1]) hw

/-! ### Supported Pareto Frontier Certificate Trade-Off -/

/-- Supported Pareto frontier trade-off along simplex weights $(w_1, 1 - w_1)$: if certificate
expectation pairs $(E_1, E_2)$ and $(E'_1, E'_2)$ are scalarized-optimal at weights
$(w_1, 1 - w_1)$ and $(w'_1, 1 - w'_1)$ respectively with $0 \le w_1 < w'_1 \le 1$, then increasing
the weight on the first service level from $w_1$ to $w'_1$ increases the first-level expected
certificate ($E_1 \le E'_1$) at the price of decreasing the second-level expected certificate
($E'_2 \le E_2$), with strict decrease $E'_2 < E_2$ whenever $0 < w_1$ and $E_1 < E'_1$. -/
theorem pareto_frontier_certificate_tradeoff
    {w₁ w₁' E₁ E₂ E₁' E₂' : ℝ}
    (hw₁ : 0 ≤ w₁) (hww : w₁ < w₁') (hw₁' : w₁' ≤ 1)
    (hopt₁ : w₁ * E₁' + (1 - w₁) * E₂' ≤ w₁ * E₁ + (1 - w₁) * E₂)
    (hopt₂ : w₁' * E₁ + (1 - w₁') * E₂ ≤ w₁' * E₁' + (1 - w₁') * E₂') :
    E₁ ≤ E₁' ∧ E₂' ≤ E₂ ∧ (0 < w₁ → E₁ < E₁' → E₂' < E₂) := by
  have hE1 : E₁ ≤ E₁' := by
    have hmul : 0 ≤ (w₁' - w₁) * (E₁' - E₁) := by nlinarith
    have hpos : 0 < w₁' - w₁ := sub_pos.mpr hww
    have hnonneg : 0 ≤ E₁' - E₁ := nonneg_of_mul_nonneg_right hmul hpos
    linarith
  have hE2 : E₂' ≤ E₂ := by
    have hmul : 0 ≤ (w₁' - w₁) * (E₂ - E₂') := by nlinarith
    have hpos : 0 < w₁' - w₁ := sub_pos.mpr hww
    have hnonneg : 0 ≤ E₂ - E₂' := nonneg_of_mul_nonneg_right hmul hpos
    linarith
  refine ⟨hE1, hE2, fun hw₁_pos hlt ↦ ?_⟩
  have h1w : 0 < 1 - w₁ := by linarith
  have hmul : 0 < (1 - w₁) * (E₂ - E₂') := by nlinarith
  have hpos : 0 < E₂ - E₂' := pos_of_mul_pos_right hmul (le_of_lt h1w)
  linarith

/-- Two-level `radpoObj` specialization of the supported Pareto frontier trade-off: if certificate
tuples $\nu, \nu' : \mathrm{Fin}\,2 \to X \to \mathbb{R}$ satisfy scalarized optimality at weight
vectors $![w_1, 1 - w_1]$ and $![w'_1, 1 - w'_1]$ with $0 \le w_1 < w'_1 \le 1$, then
$\mathbb{E}_X[\nu_1(X)] \le \mathbb{E}_X[\nu'_1(X)]$ and
$\mathbb{E}_X[\nu'_2(X)] \le \mathbb{E}_X[\nu_2(X)]$. -/
theorem radpoObj_pareto_certificate_tradeoff {X : Type*} [MeasurableSpace X]
    (P_X : Measure X) {w₁ w₁' : ℝ} {ν ν' : Fin 2 → X → ℝ}
    (hw₁ : 0 ≤ w₁) (hww : w₁ < w₁') (hw₁' : w₁' ≤ 1)
    (hopt₁ : radpoObj P_X ![w₁, 1 - w₁] ν' ≤ radpoObj P_X ![w₁, 1 - w₁] ν)
    (hopt₂ : radpoObj P_X ![w₁', 1 - w₁'] ν ≤ radpoObj P_X ![w₁', 1 - w₁'] ν') :
    rieszIntegralExt P_X (ν 0) ≤ rieszIntegralExt P_X (ν' 0) ∧
      rieszIntegralExt P_X (ν' 1) ≤ rieszIntegralExt P_X (ν 1) ∧
      (0 < w₁ → rieszIntegralExt P_X (ν 0) < rieszIntegralExt P_X (ν' 0) →
        rieszIntegralExt P_X (ν' 1) < rieszIntegralExt P_X (ν 1)) := by
  simp only [radpoObj_def, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hopt₁ hopt₂
  exact pareto_frontier_certificate_tradeoff hw₁ hww hw₁' hopt₁ hopt₂

/-! ### Canonical Wireless Probability Model and Unified Multi-Level Specializations -/

/-- Nominal wireless transmission rate utility restricted to physical power-allocation fractions
$a \in [0, 1]$ (`unitInterval = ↥(Set.Icc (0 : ℝ) 1)`). -/
noncomputable def wirelessActionUtility (a : unitInterval) (y : WirelessState) : ℝ :=
  wirelessRateUtility wirelessKappa wirelessRho wirelessUmax (a : ℝ) y

theorem wirelessActionUtility_def (a : unitInterval) (y : WirelessState) :
    wirelessActionUtility a y =
      wirelessRateUtility wirelessKappa wirelessRho wirelessUmax (a : ℝ) y := by
  rfl

/-- For nonnegative channel power gains $G_1, G_2 \ge 0$ and any power allocation
$a \in [0, 1]$ (`unitInterval`), `wirelessActionUtility` equals
$\min\{\log_2(1 + \rho H(a, Y)), u_{\max}\}$. -/
theorem wirelessActionUtility_eq_of_nonneg_gains (a : unitInterval) {y : WirelessState}
    (hg₁ : 0 ≤ y.2.1) (hg₂ : 0 ≤ y.2.2) :
    wirelessActionUtility a y =
      min (Real.logb 2 (1 + wirelessRho * wirelessCombinedGain wirelessKappa (a : ℝ) y))
        wirelessUmax :=
  wirelessRateUtility_eq_of_nonneg_gains wirelessKappa_nonneg a.2 hg₁ hg₂

/-- `wirelessActionUtility` takes values in $[0, u_{\max}]$ (`IsBoundedUtility`). -/
theorem isBoundedUtility_wirelessActionUtility :
    IsBoundedUtility wirelessActionUtility wirelessUmax :=
  isBoundedUtility_iff.mpr fun a y ↦
    ⟨isBoundedUtility_nominalWireless.nonneg (a : ℝ) y,
      isBoundedUtility_nominalWireless.le_umax (a : ℝ) y⟩

/-- Marginal side-information distribution $X \sim \mathrm{Unif}[-1, 1]$ on $\mathbb{R}$, modeled
canonically via conditional Lebesgue measure `ProbabilityTheory.cond volume (Set.Icc (-1) 1)`. -/
noncomputable def wirelessSideInfoMeasure : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc (-1 : ℝ) 1)

theorem wirelessSideInfoMeasure_def :
    wirelessSideInfoMeasure = ProbabilityTheory.cond volume (Set.Icc (-1 : ℝ) 1) := by
  rfl

/-- `wirelessSideInfoMeasure` ($\mathrm{Unif}[-1, 1]$) is a probability measure. -/
theorem isProbabilityMeasure_wirelessSideInfoMeasure :
    IsProbabilityMeasure wirelessSideInfoMeasure := by
  rw [wirelessSideInfoMeasure_def]
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Icc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

local instance instIsProbabilityMeasureWirelessSideInfoMeasure :
    IsProbabilityMeasure wirelessSideInfoMeasure :=
  isProbabilityMeasure_wirelessSideInfoMeasure

/-- `wirelessSideInfoMeasure` ($\mathrm{Unif}[-1, 1]$) is atomless (non-atomic). -/
theorem isAtomless_wirelessSideInfoMeasure :
    IsAtomless wirelessSideInfoMeasure := by
  rw [wirelessSideInfoMeasure_def]
  exact IsAtomless.of_absolutelyContinuous ProbabilityTheory.cond_absolutelyContinuous

local instance instIsAtomlessWirelessSideInfoMeasure :
    IsAtomless wirelessSideInfoMeasure :=
  isAtomless_wirelessSideInfoMeasure

/-- Under `wirelessSideInfoMeasure`, side information $X$ lies in $[-1, 1]$ almost surely. -/
theorem ae_mem_Icc_wirelessSideInfoMeasure :
    ∀ᵐ x ∂wirelessSideInfoMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [wirelessSideInfoMeasure_def]
  exact ProbabilityTheory.ae_cond_mem measurableSet_Icc

/-- Clamped conditional link-availability probability $\mathrm{clamp}_{[0, 1]}(q(x)) \in [0, 1]$,
which agrees identically with $q(x) = 0.85 + 0.05 x$ for all $x \in [-1, 1]$. -/
noncomputable def wirelessClampedLinkProb (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (wirelessLinkProb x)),
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩⟩

theorem coe_wirelessClampedLinkProb_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (wirelessClampedLinkProb x : ℝ) = wirelessLinkProb x := by
  obtain ⟨hpos, hlt⟩ := wirelessLinkProb_pos_and_lt_one hx
  change max 0 (min 1 (wirelessLinkProb x)) = wirelessLinkProb x
  rw [min_eq_right (le_of_lt hlt), max_eq_right (le_of_lt hpos)]

@[fun_prop]
theorem continuous_wirelessClampedLinkProb : Continuous wirelessClampedLinkProb :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min wirelessLinkProb_continuous)) _

private theorem measurable_bernoulliMeasure_of_continuous {f : ℝ → unitInterval}
    (hf : Continuous f) :
    Measurable (fun x : ℝ ↦ ProbabilityTheory.bernoulliMeasure true false (f x)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  by_cases ht : true ∈ s <;> by_cases hfa : false ∈ s
  · simp_rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_mem _ hs ht hfa]
    exact measurable_const
  · simp_rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ hs ht hfa]
    exact (ENNReal.continuous_coe.comp (unitInterval.toNNReal_continuous.comp hf)).measurable
  · simp_rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ hs ht hfa]
    exact (ENNReal.continuous_coe.comp
      (unitInterval.toNNReal_continuous.comp (unitInterval.continuous_symm.comp hf))).measurable
  · simp_rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _ hs ht hfa]
    exact measurable_const

/-- Conditional link-availability Markov kernel $Z \mid X = x \sim \mathrm{Bern}(q(x))$ on
$\mathrm{Bool}$. -/
noncomputable def wirelessBlockageKernel : Kernel ℝ Bool where
  toFun x := ProbabilityTheory.bernoulliMeasure true false (wirelessClampedLinkProb x)
  measurable' := measurable_bernoulliMeasure_of_continuous continuous_wirelessClampedLinkProb

@[simp, grind =]
theorem wirelessBlockageKernel_apply (x : ℝ) :
    wirelessBlockageKernel x =
      ProbabilityTheory.bernoulliMeasure true false (wirelessClampedLinkProb x) := by
  rfl

theorem isMarkovKernel_wirelessBlockageKernel : IsMarkovKernel wirelessBlockageKernel :=
  ⟨fun x ↦ by rw [wirelessBlockageKernel_apply]; infer_instance⟩

local instance instIsMarkovKernelWirelessBlockageKernel :
    IsMarkovKernel wirelessBlockageKernel :=
  isMarkovKernel_wirelessBlockageKernel

/-- For side information $x \in [-1, 1]$, the conditional probability that the second channel is
unblocked ($Z = \mathrm{true}$) equals $q(x) = 0.85 + 0.05 x$. -/
theorem wirelessBlockageKernel_real_true {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (wirelessBlockageKernel x).real {true} = wirelessLinkProb x := by
  rw [wirelessBlockageKernel_apply,
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (MeasurableSet.singleton true) rfl (by decide),
    coe_wirelessClampedLinkProb_of_mem_Icc hx]

/-- First-channel Rayleigh fading power-gain distribution $G_1 \sim \mathrm{Exp}(1)$. -/
noncomputable def wirelessRayleighMeasure : Measure ℝ :=
  ProbabilityTheory.expMeasure 1

theorem wirelessRayleighMeasure_def :
    wirelessRayleighMeasure = ProbabilityTheory.expMeasure 1 := by
  rfl

theorem isProbabilityMeasure_wirelessRayleighMeasure :
    IsProbabilityMeasure wirelessRayleighMeasure :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one

local instance instIsProbabilityMeasureWirelessRayleighMeasure :
    IsProbabilityMeasure wirelessRayleighMeasure :=
  isProbabilityMeasure_wirelessRayleighMeasure

/-- Second-channel Nakagami fading power-gain distribution $G_2 \sim \mathrm{Gamma}(6, 1/6)$ (shape
$6$, rate $6$, unit mean). -/
noncomputable def wirelessNakagamiMeasure : Measure ℝ :=
  ProbabilityTheory.gammaMeasure 6 6

theorem wirelessNakagamiMeasure_def :
    wirelessNakagamiMeasure = ProbabilityTheory.gammaMeasure 6 6 := by
  rfl

theorem isProbabilityMeasure_wirelessNakagamiMeasure :
    IsProbabilityMeasure wirelessNakagamiMeasure :=
  ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

local instance instIsProbabilityMeasureWirelessNakagamiMeasure :
    IsProbabilityMeasure wirelessNakagamiMeasure :=
  isProbabilityMeasure_wirelessNakagamiMeasure

/-- Conditional wireless channel-state Markov kernel $Y = (Z, G_1, G_2) \mid X = x$, combining
$Z \mid X = x \sim \mathrm{Bern}(q(x))$ with independent $(G_1, G_2) \sim \mathrm{Exp}(1) \otimes
\mathrm{Gamma}(6, 1/6)$. -/
noncomputable def wirelessStateKernel : Kernel ℝ WirelessState :=
  wirelessBlockageKernel ×ₖ Kernel.const ℝ (wirelessRayleighMeasure.prod wirelessNakagamiMeasure)

theorem wirelessStateKernel_def :
    wirelessStateKernel =
      wirelessBlockageKernel ×ₖ
        Kernel.const ℝ (wirelessRayleighMeasure.prod wirelessNakagamiMeasure) := by
  rfl

theorem wirelessStateKernel_apply (x : ℝ) :
    wirelessStateKernel x =
      (wirelessBlockageKernel x).prod (wirelessRayleighMeasure.prod wirelessNakagamiMeasure) := by
  rw [wirelessStateKernel_def, Kernel.prod_apply, Kernel.const_apply]

theorem isMarkovKernel_wirelessStateKernel : IsMarkovKernel wirelessStateKernel := by
  rw [wirelessStateKernel_def]
  infer_instance

local instance instIsMarkovKernelWirelessStateKernel :
    IsMarkovKernel wirelessStateKernel :=
  isMarkovKernel_wirelessStateKernel

/-- Joint distribution $P_{X, Y} = P_X \otimes \kappa$ of side information $X \in \mathbb{R}$ and
wireless channel state $Y = (Z, G_1, G_2) \in \mathrm{WirelessState}$. -/
noncomputable def wirelessJointMeasure : Measure (ℝ × WirelessState) :=
  wirelessSideInfoMeasure.compProd wirelessStateKernel

theorem wirelessJointMeasure_def :
    wirelessJointMeasure = wirelessSideInfoMeasure.compProd wirelessStateKernel := by
  rfl

theorem isProbabilityMeasure_wirelessJointMeasure :
    IsProbabilityMeasure wirelessJointMeasure := by
  rw [wirelessJointMeasure_def]
  infer_instance

local instance instIsProbabilityMeasureWirelessJointMeasure :
    IsProbabilityMeasure wirelessJointMeasure :=
  isProbabilityMeasure_wirelessJointMeasure

/-- Multi-level sandwich bounds specialized to the `[0, 1]`-constrained wireless transmission
system (`wirelessJointMeasure`, `wirelessActionUtility`, `wirelessUmax`). -/
theorem wireless_radpo_sandwich {n : ℕ} {α w : Fin (n + 1) → ℝ}
    (hα : IsOutageLevelSeq α) (hw : IsSimplexWeight w) :
    singleLevelOpt wirelessJointMeasure wirelessActionUtility wirelessUmax (α (Fin.last n)) ≤
      radpoOpt wirelessJointMeasure wirelessActionUtility wirelessUmax α w ∧
    radpoOpt wirelessJointMeasure wirelessActionUtility wirelessUmax α w ≤
      ∑ k : Fin (n + 1),
        w k * singleLevelOpt wirelessJointMeasure wirelessActionUtility wirelessUmax (α k) :=
  radpo_sandwich wirelessJointMeasure isBoundedUtility_wirelessActionUtility
    wirelessUmax_nonneg hα hw

/-- Prediction-set optimal-value equivalence specialized to the `[0, 1]`-constrained wireless
transmission system (`wirelessJointMeasure`, `wirelessActionUtility`, `wirelessUmax`). -/
theorem wireless_radpoOpt_eq_racpoOpt {K : ℕ} {α w : Fin K → ℝ}
    (hα : IsOutageLevelSeq α) (hw : IsSimplexWeight w) :
    radpoOpt wirelessJointMeasure wirelessActionUtility wirelessUmax α w =
      racpoOpt wirelessJointMeasure wirelessActionUtility wirelessUmax α w :=
  radpoOpt_eq_racpoOpt wirelessJointMeasure isBoundedUtility_wirelessActionUtility
    wirelessUmax_nonneg hα.nonneg hw.nonneg

/-- Tightening monotonicity of the `[0, 1]`-constrained wireless optimal value along the
equal-weight stress experiment grid `fig2Alpha2Grid`. -/
theorem wireless_fig2_antitone_grid {w : Fin 2 → ℝ} (hw : ∀ k : Fin 2, 0 ≤ w k) :
    Antitone (fun j : Fin 5 ↦
      radpoOpt wirelessJointMeasure wirelessActionUtility wirelessUmax
        ![fig2Alpha1, fig2Alpha2Grid j] w) :=
  radpoOpt_fig2_antitone_grid wirelessJointMeasure isBoundedUtility_wirelessActionUtility
    wirelessUmax_nonneg hw

/-- Right-endpoint single-level collapse of the `[0, 1]`-constrained wireless optimal value at
`fig2Alpha2Grid 0 = fig2Alpha1 = 0.15`. -/
theorem wireless_fig2_right_endpoint {w : Fin 2 → ℝ} (hw : IsSimplexWeight w) :
    radpoOpt wirelessJointMeasure wirelessActionUtility wirelessUmax
      ![fig2Alpha1, fig2Alpha2Grid 0] w =
    singleLevelOpt wirelessJointMeasure wirelessActionUtility wirelessUmax fig2Alpha1 :=
  radpoOpt_fig2_right_endpoint wirelessJointMeasure isBoundedUtility_wirelessActionUtility
    wirelessUmax_nonneg hw

/-- Tightening monotonicity of the `[0, 1]`-constrained wireless optimal value along the Pareto
frontier experiment grid `fig3Alpha2Grid`. -/
theorem wireless_fig3_antitone_grid {w : Fin 2 → ℝ} (hw : ∀ k : Fin 2, 0 ≤ w k) :
    Antitone (fun j : Fin 6 ↦
      radpoOpt wirelessJointMeasure wirelessActionUtility wirelessUmax
        ![fig3Alpha1, fig3Alpha2Grid j] w) :=
  radpoOpt_fig3_antitone_grid wirelessJointMeasure isBoundedUtility_wirelessActionUtility
    wirelessUmax_nonneg hw

/-- Equal-outage single-level collapse of the `[0, 1]`-constrained wireless optimal value at
`fig3Alpha2Grid 0 = fig3Alpha1 = 0.20`. -/
theorem wireless_fig3_equal_outage {w : Fin 2 → ℝ} (hw : IsSimplexWeight w) :
    radpoOpt wirelessJointMeasure wirelessActionUtility wirelessUmax
      ![fig3Alpha1, fig3Alpha2Grid 0] w =
    singleLevelOpt wirelessJointMeasure wirelessActionUtility wirelessUmax fig3Alpha1 :=
  radpoOpt_fig3_equal_outage wirelessJointMeasure isBoundedUtility_wirelessActionUtility
    wirelessUmax_nonneg hw

/-- The two-channel diversity wireless transmission model satisfies all regularity conditions
`IsRegularDualInstance` for multi-level Lagrangian calibration strong duality on the compact
power-allocation interval $\mathcal{A} = [0, 1]$ for every outage level sequence
$\boldsymbol{\alpha}$ and simplex weight vector $\mathbf{w}$. -/
theorem isRegularDualInstance_wireless {K : ℕ} {α w : Fin K → ℝ}
    (hα : IsOutageLevelSeq α) (hw : IsSimplexWeight w) :
    IsRegularDualInstance wirelessSideInfoMeasure wirelessStateKernel
      (wirelessRateUtility wirelessKappa wirelessRho wirelessUmax) wirelessUmax
      (Set.Icc (0 : ℝ) 1) α w :=
  IsRegularDualInstance.of_continuousOn_utility
    wirelessSideInfoMeasure wirelessStateKernel
    isBoundedUtility_nominalWireless wirelessUmax_nonneg
    (wirelessRateUtility_measurable wirelessKappa wirelessRho_nonneg wirelessUmax)
    (Set.nonempty_Icc.mpr zero_le_one) isCompact_Icc
    (fun y ↦ (wirelessRateUtility_continuous_action
      wirelessKappa wirelessRho_nonneg wirelessUmax y).continuousOn)
    hα hw

/-- Dual calibration regularity holds at every grid index $j \in \mathrm{Fin}\,5$ of the
equal-weight stress experiment grid `fig2Alpha2Grid`. -/
theorem isRegularDualInstance_fig2 (j : Fin 5) {w : Fin 2 → ℝ} (hw : IsSimplexWeight w) :
    IsRegularDualInstance wirelessSideInfoMeasure wirelessStateKernel
      (wirelessRateUtility wirelessKappa wirelessRho wirelessUmax) wirelessUmax
      (Set.Icc (0 : ℝ) 1) ![fig2Alpha1, fig2Alpha2Grid j] w :=
  isRegularDualInstance_wireless (isOutageLevelSeq_fig2 j) hw

/-- Dual calibration regularity holds at every grid index $j \in \mathrm{Fin}\,6$ of the Pareto
frontier experiment grid `fig3Alpha2Grid`. -/
theorem isRegularDualInstance_fig3 (j : Fin 6) {w : Fin 2 → ℝ} (hw : IsSimplexWeight w) :
    IsRegularDualInstance wirelessSideInfoMeasure wirelessStateKernel
      (wirelessRateUtility wirelessKappa wirelessRho wirelessUmax) wirelessUmax
      (Set.Icc (0 : ℝ) 1) ![fig3Alpha1, fig3Alpha2Grid j] w :=
  isRegularDualInstance_wireless (isOutageLevelSeq_fig3 j) hw

/-- Unified strong duality, primal certificate recovery, and nested prediction-set optimality on the
nominal wireless transmission model: an optimal dual multiplier $\boldsymbol{\beta}^* \ge
\mathbf{0}$ and Borel `[0, 1]`-valued power-allocation policy $a^*_0$ exist, the quantile rate
certificates $\nu^*_{0, k}(x) = Q_{t^*_{0, k}(x)}(x; a^*_0(x))$ and induced nested prediction sets
solve `IsRADPOOptimal` and `IsRACPOOptimal` on `wirelessActionUtility`, and all four optimal values
(`radpoOpt`, `racpoOpt`, `borelRADPOOpt`, and `dualOpt`) coincide. -/
theorem wireless_calibration_strong_duality {K : ℕ} {α w : Fin K → ℝ}
    (hα : IsOutageLevelSeq α) (hw : IsSimplexWeight w) :
    ∃ (βStar : Fin K → ℝ) (aStar₀ : ℝ → ℝ) (tStar₀ : Fin K → ℝ → ℝ),
      ∃ ha₀ : ∀ x : ℝ, aStar₀ x ∈ Set.Icc (0 : ℝ) 1,
      let u := wirelessRateUtility wirelessKappa wirelessRho wirelessUmax
      let aPol : ℝ → unitInterval := fun x ↦ ⟨aStar₀ x, ha₀ x⟩
      let νStar₀ : Fin K → ℝ → ℝ :=
        fun k x ↦ condUtilityQuantile wirelessStateKernel u wirelessUmax x (aStar₀ x) (tStar₀ k x)
      (∀ k : Fin K, 0 ≤ βStar k) ∧
      IsReducedFeasible wirelessSideInfoMeasure α tStar₀ ∧
      IsBorelRADPOFeasible wirelessJointMeasure u wirelessUmax (Set.Icc (0 : ℝ) 1) α
        aStar₀ νStar₀ ∧
      IsRADPOOptimal wirelessJointMeasure wirelessActionUtility wirelessUmax α w aPol νStar₀ ∧
      IsRACPOOptimal wirelessJointMeasure wirelessActionUtility wirelessUmax α w
        (inducedPredSet wirelessActionUtility aPol νStar₀) ∧
      dualObj wirelessSideInfoMeasure wirelessStateKernel u wirelessUmax (Set.Icc (0 : ℝ) 1) α w
        βStar =
        dualOpt wirelessSideInfoMeasure wirelessStateKernel u wirelessUmax (Set.Icc (0 : ℝ) 1) α
          w ∧
      radpoObj wirelessSideInfoMeasure w νStar₀ =
        radpoOpt wirelessJointMeasure wirelessActionUtility wirelessUmax α w ∧
      radpoOpt wirelessJointMeasure wirelessActionUtility wirelessUmax α w =
        racpoOpt wirelessJointMeasure wirelessActionUtility wirelessUmax α w ∧
      radpoOpt wirelessJointMeasure wirelessActionUtility wirelessUmax α w =
        borelRADPOOpt wirelessJointMeasure u wirelessUmax (Set.Icc (0 : ℝ) 1) α w ∧
      borelRADPOOpt wirelessJointMeasure u wirelessUmax (Set.Icc (0 : ℝ) 1) α w =
        dualOpt wirelessSideInfoMeasure wirelessStateKernel u wirelessUmax (Set.Icc (0 : ℝ) 1) α
          w := by
  obtain ⟨βStar, aStar₀, tStar₀, ha₀, hβ, ht₀_feas, hbor_feas, hopt_dpo, hd_opt, hobj_bor,
      hrad_bor, hbor_dual⟩ :=
    calibration_radpo_certificate_recovery (isRegularDualInstance_wireless hα hw)
      (wirelessRateUtility_measurable wirelessKappa wirelessRho_nonneg wirelessUmax)
  rw [← wirelessJointMeasure_def] at hbor_feas hopt_dpo hrad_bor hbor_dual
  have hopt_cpo := (isRACPOOptimal_inducedPredSet isBoundedUtility_wirelessActionUtility
    wirelessUmax_nonneg hα.nonneg hw.nonneg hopt_dpo).1
  exact ⟨βStar, aStar₀, tStar₀, ha₀, hβ, ht₀_feas, hbor_feas, hopt_dpo, hopt_cpo, hd_opt,
    hobj_bor.trans hrad_bor.symm, wireless_radpoOpt_eq_racpoOpt hα hw, hrad_bor, hbor_dual⟩

end Papers.arxiv_2609_11524

end
