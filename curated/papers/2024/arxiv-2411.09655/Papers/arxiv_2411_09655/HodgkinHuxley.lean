module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan R. Cangelosi, Matthias
   Heinkenschloss, "Sensitivity of ODE Solutions and Quantities of Interest with Respect to
   Component Functions in the Dynamics", arXiv:2411.09655, https://arxiv.org/abs/2411.09655,
   DOI: https://doi.org/10.1137/25m1729563. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2411_09655.Nemytskii
public import Papers.arxiv_2411_09655.PerturbationBounds

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Hodgkin–Huxley Squid Giant Axon Benchmark ODE Model

This module formalizes the one-compartment Hodgkin–Huxley squid giant axon benchmark ODE problem on
$(0, 50)$ studied in the supplementary material:
1. **Biophysical membrane parameters** (`hhVRest`, `hhCM`, `hhENa`, `hhEK`, `hhEL`, `hhGNa`,
   `hhGK`, `hhGL`, `hhMembraneCurrent`) and the removable-singularity-guarded exponential rate
   quotient `hhExpQuot` ($u / (e^u - 1)$ extended by $1$ at $u = 0$), proved strictly positive and
   globally continuous on $\mathbb{R}$.
2. **Six voltage-dependent ion-channel gating rates** (`hhAlphaN`, `hhBetaN`, `hhAlphaM`,
   `hhBetaM`, `hhAlphaH`, `hhBetaH`), their exact quotient identities away from removable
   singularities, global continuity, strict positivity on $\mathbb{R}$, and resting steady-state
   initial gating equilibrium `hhInitState` with all initial gates in $(0, 1)$.
3. **Order-2 Carathéodory regularity of the logistic gating rate**
   (`isPreCaratheodoryCk_two_hhBetaH`, `hhBetaHComp`) in
   $\mathcal{G}^2((0, 50); \mathbb{R}^4, \mathbb{R}^1)$.
4. **Coupled four-state Hodgkin–Huxley ODE dynamics and six-component perturbations**
   (`hhDynamics`, `hhTrueRates`, `hhDeltaRates`, `hhPerturbedRates`), componentwise model-error
   bound `hasComponentwiseModelErrorBound_hh`, resting distinctness for $\epsilon \ne 0$, and $C^1$
   local-Lipschitz regularity (`hasLagrangianC1Assumptions_hhVoltageTrackingLagrangian`) of the
   quadratic voltage-tracking running cost `hhVoltageTrackingLagrangian`.

## Main declarations

* **Membrane parameters & rate quotient**: `Papers.arxiv_2411_09655.hhVRest`,
  `Papers.arxiv_2411_09655.hhCM`, `Papers.arxiv_2411_09655.hhENa`,
  `Papers.arxiv_2411_09655.hhEK`, `Papers.arxiv_2411_09655.hhEL`,
  `Papers.arxiv_2411_09655.hhGNa`, `Papers.arxiv_2411_09655.hhGK`,
  `Papers.arxiv_2411_09655.hhGL`, `Papers.arxiv_2411_09655.hhMembraneCurrent`,
  `Papers.arxiv_2411_09655.hhExpQuot`, `Papers.arxiv_2411_09655.hhExpQuot_of_ne_zero`,
  `Papers.arxiv_2411_09655.hhExpQuot_pos`, `Papers.arxiv_2411_09655.continuous_hhExpQuot`.
* **Voltage-gating rate laws & steady-state equilibrium**: `Papers.arxiv_2411_09655.hhAlphaN`,
  `Papers.arxiv_2411_09655.hhAlphaN_eq_div`, `Papers.arxiv_2411_09655.hhBetaN`,
  `Papers.arxiv_2411_09655.hhAlphaM`, `Papers.arxiv_2411_09655.hhAlphaM_eq_div`,
  `Papers.arxiv_2411_09655.hhBetaM`, `Papers.arxiv_2411_09655.hhAlphaH`,
  `Papers.arxiv_2411_09655.hhBetaH`, `Papers.arxiv_2411_09655.hhSteadyGate`,
  `Papers.arxiv_2411_09655.hhInitState`, `Papers.arxiv_2411_09655.hhSteadyGate_mem_Ioo`,
  `Papers.arxiv_2411_09655.hhSteadyGate_hhVRest_mem_Ioo`,
  `Papers.arxiv_2411_09655.hhSteadyGate_equilibrium`,
  `Papers.arxiv_2411_09655.isPreCaratheodoryCk_two_hhBetaH`,
  `Papers.arxiv_2411_09655.hhBetaHComp`.
* **Dynamics, perturbations & voltage-tracking QoI**: `Papers.arxiv_2411_09655.hhDynamics`,
  `Papers.arxiv_2411_09655.hhTrueRates`, `Papers.arxiv_2411_09655.hhDeltaRates`,
  `Papers.arxiv_2411_09655.hhPerturbedRates`,
  `Papers.arxiv_2411_09655.hhPerturbedRates_ne_trueRates`,
  `Papers.arxiv_2411_09655.hasComponentwiseModelErrorBound_hh`,
  `Papers.arxiv_2411_09655.hhVoltageTrackingLagrangian`,
  `Papers.arxiv_2411_09655.hasLagrangianC1Assumptions_hhVoltageTrackingLagrangian`.

## Source correspondence

* `M172956_supplement.tex` (`arXiv:2411.09655`):
  - `\label{sec:numerics_hh}`, `\label{tab:Table_parameters_HHmodel_def}`
    (`M172956_supplement.tex:159–218`): `hhVRest`, `hhCM`, `hhENa`, `hhEK`, `hhEL`, `hhGNa`,
    `hhGK`, `hhGL`, `hhMembraneCurrent`.
  - `\label{eq:HH_model-alpha-beta}` (`M172956_supplement.tex:184–200`): `hhExpQuot`,
    `hhExpQuot_of_ne_zero`, `hhExpQuot_pos`, `continuous_hhExpQuot`, `hhAlphaN`, `hhAlphaN_eq_div`,
    `hhBetaN`, `hhAlphaM`, `hhAlphaM_eq_div`, `hhBetaM`, `hhAlphaH`, `hhBetaH`, `hhSteadyGate`,
    `hhInitState`, `hhSteadyGate_mem_Ioo`, `hhSteadyGate_hhVRest_mem_Ioo`,
    `hhSteadyGate_equilibrium`, `isPreCaratheodoryCk_two_hhBetaH`, `hhBetaHComp`.
  - `\label{eq:HH_model}`,
    `\label{eq:h_equation}` (`M172956_supplement.tex:169–266`): `hhDynamics`, `hhTrueRates`,
    `hhDeltaRates`, `hhPerturbedRates`, `hhPerturbedRates_ne_trueRates`,
    `hasComponentwiseModelErrorBound_hh`.
  - `\label{eq:HH_QoI}` (`M172956_supplement.tex:336–370`): `hhVoltageTrackingLagrangian`,
    `hasLagrangianC1Assumptions_hhVoltageTrackingLagrangian`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2411_09655

section HodgkinHuxley

local instance instIsFiniteMeasureHHIoo :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 50)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 50

/-! ### 1. Membrane biophysical parameters and removable-singularity rate quotient -/

/-- Resting membrane potential $V_{\mathrm{rest}} = -65\;\mathrm{mV}$. -/
def hhVRest : ℝ := -65
theorem hhVRest_def : hhVRest = -65 := by rfl

/-- Specific membrane capacitance $C_M = 1\;\mu\mathrm{F}/\mathrm{cm}^2$. -/
def hhCM : ℝ := 1
theorem hhCM_def : hhCM = 1 := by rfl

/-- Sodium reversal potential $E_{\mathrm{Na}} = 50\;\mathrm{mV}$. -/
def hhENa : ℝ := 50
theorem hhENa_def : hhENa = 50 := by rfl

/-- Potassium reversal potential $E_{\mathrm{K}} = -77\;\mathrm{mV}$. -/
def hhEK : ℝ := -77
theorem hhEK_def : hhEK = -77 := by rfl

/-- Leak reversal potential $E_{\mathrm{L}} = -54.387\;\mathrm{mV}$. -/
def hhEL : ℝ := -54.387
theorem hhEL_def : hhEL = -54.387 := by rfl

/-- Maximal sodium conductance $g_{\mathrm{Na}} = 120\;\mathrm{mS}/\mathrm{cm}^2$. -/
def hhGNa : ℝ := 120
theorem hhGNa_def : hhGNa = 120 := by rfl

/-- Maximal potassium conductance $g_{\mathrm{K}} = 36\;\mathrm{mS}/\mathrm{cm}^2$. -/
def hhGK : ℝ := 36
theorem hhGK_def : hhGK = 36 := by rfl

/-- Maximal leak conductance $g_{\mathrm{L}} = 0.3\;\mathrm{mS}/\mathrm{cm}^2$. -/
def hhGL : ℝ := 0.3
theorem hhGL_def : hhGL = 0.3 := by rfl

/-- Prescribed constant external membrane current $I(t) = 10\;\mu\mathrm{A}/\mathrm{cm}^2$. -/
def hhMembraneCurrent (_t : ℝ) : ℝ := 10
theorem hhMembraneCurrent_def : hhMembraneCurrent = fun _ : ℝ ↦ 10 := by rfl
@[simp, grind =]
theorem hhMembraneCurrent_apply (t : ℝ) : hhMembraneCurrent t = 10 := by rfl

/-- Removable-singularity-guarded exponential rate quotient
$\psi(u) = u / (\exp(u) - 1)$ for $u \ne 0$ and $\psi(0) = 1$. -/
noncomputable def hhExpQuot (u : ℝ) : ℝ :=
  if u = 0 then 1 else u / (Real.exp u - 1)
theorem hhExpQuot_def (u : ℝ) :
    hhExpQuot u = if u = 0 then 1 else u / (Real.exp u - 1) := by rfl

@[simp, grind =]
theorem hhExpQuot_zero : hhExpQuot 0 = 1 := by
  rw [hhExpQuot_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Away from $u = 0$, `hhExpQuot u` equals $u / (\exp u - 1)$. -/
theorem hhExpQuot_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    hhExpQuot u = u / (Real.exp u - 1) := by
  rw [hhExpQuot_def, ite_eq_right_iff.mpr fun h ↦ (hu h).elim]

/-- Strict positivity of `hhExpQuot u` for every $u \in \mathbb{R}$. -/
theorem hhExpQuot_pos (u : ℝ) : 0 < hhExpQuot u := by
  rw [hhExpQuot_def]
  split_ifs with hu
  · exact zero_lt_one
  · rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · exact div_pos_of_neg_of_neg hlt
        (by linarith [Real.exp_strictMono hlt, Real.exp_zero])
    · exact (hu rfl).elim
    · exact div_pos hgt (by linarith [Real.exp_strictMono hgt, Real.exp_zero])

/-- Global continuity of `hhExpQuot` across the removable singularity at $u = 0$. -/
theorem continuous_hhExpQuot : Continuous hhExpQuot := by
  rw [continuous_iff_continuousAt]
  intro u₀
  by_cases hu₀ : u₀ = 0
  · subst hu₀
    rw [← continuousWithinAt_compl_self]
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)
    rw [Real.exp_zero] at hslope
    have hinv := hslope.inv₀ one_ne_zero
    rw [ContinuousWithinAt, hhExpQuot_zero, ← inv_one]
    refine hinv.congr' (eventually_nhdsWithin_of_forall fun u (hu : u ∈ ({0} : Set ℝ)ᶜ) ↦ ?_)
    have hne : u ≠ 0 := hu
    rw [hhExpQuot_of_ne_zero hne, zero_add, smul_eq_mul, mul_inv, inv_inv, div_eq_mul_inv]
  · have hden : Real.exp u₀ - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hu₀ (Real.exp_strictMono.injective (h.trans Real.exp_zero.symm))
    have hcont : ContinuousAt (fun u : ℝ ↦ u / (Real.exp u - 1)) u₀ :=
      continuousAt_id.div (Real.continuous_exp.continuousAt.sub continuousAt_const) hden
    refine hcont.congr (Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hu₀) ?_)
    exact fun u hu ↦ (hhExpQuot_of_ne_zero hu).symm

/-! ### 2. Six Hodgkin–Huxley voltage-gating rate functions -/

/-- Potassium activation forward rate
$\alpha_n(V) = 0.1\,\psi((10 - (V - V_{\mathrm{rest}})) / 10)$. -/
noncomputable def hhAlphaN (V : ℝ) : ℝ :=
  0.1 * hhExpQuot ((10 - (V - hhVRest)) / 10)
theorem hhAlphaN_def (V : ℝ) :
    hhAlphaN V = 0.1 * hhExpQuot ((10 - (V - hhVRest)) / 10) := by rfl

/-- Exact quotient formula for `hhAlphaN` whenever $V - V_{\mathrm{rest}} \ne 10$. -/
theorem hhAlphaN_eq_div {V : ℝ} (hV : V - hhVRest ≠ 10) :
    hhAlphaN V =
      0.01 * (10 - (V - hhVRest)) / (Real.exp ((10 - (V - hhVRest)) / 10) - 1) := by
  have hne : (10 - (V - hhVRest)) / 10 ≠ 0 := by intro h0; apply hV; linarith
  rw [hhAlphaN_def, hhExpQuot_of_ne_zero hne]; ring

/-- Potassium activation backward rate
$\beta_n(V) = 0.125 \exp(-(V - V_{\mathrm{rest}}) / 80)$. -/
noncomputable def hhBetaN (V : ℝ) : ℝ :=
  0.125 * Real.exp (-(V - hhVRest) / 80)
theorem hhBetaN_def (V : ℝ) :
    hhBetaN V = 0.125 * Real.exp (-(V - hhVRest) / 80) := by rfl

/-- Sodium activation forward rate
$\alpha_m(V) = \psi((25 - (V - V_{\mathrm{rest}})) / 10)$. -/
noncomputable def hhAlphaM (V : ℝ) : ℝ :=
  hhExpQuot ((25 - (V - hhVRest)) / 10)
theorem hhAlphaM_def (V : ℝ) :
    hhAlphaM V = hhExpQuot ((25 - (V - hhVRest)) / 10) := by rfl

/-- Exact quotient formula for `hhAlphaM` whenever $V - V_{\mathrm{rest}} \ne 25$. -/
theorem hhAlphaM_eq_div {V : ℝ} (hV : V - hhVRest ≠ 25) :
    hhAlphaM V =
      0.1 * (25 - (V - hhVRest)) / (Real.exp ((25 - (V - hhVRest)) / 10) - 1) := by
  have hne : (25 - (V - hhVRest)) / 10 ≠ 0 := by intro h0; apply hV; linarith
  rw [hhAlphaM_def, hhExpQuot_of_ne_zero hne]; ring

/-- Sodium activation backward rate $\beta_m(V) = 4 \exp(-(V - V_{\mathrm{rest}}) / 18)$. -/
noncomputable def hhBetaM (V : ℝ) : ℝ :=
  4 * Real.exp (-(V - hhVRest) / 18)
theorem hhBetaM_def (V : ℝ) :
    hhBetaM V = 4 * Real.exp (-(V - hhVRest) / 18) := by rfl

/-- Sodium inactivation forward rate $\alpha_h(V) = 0.07 \exp(-(V - V_{\mathrm{rest}}) / 20)$. -/
noncomputable def hhAlphaH (V : ℝ) : ℝ :=
  0.07 * Real.exp (-(V - hhVRest) / 20)
theorem hhAlphaH_def (V : ℝ) :
    hhAlphaH V = 0.07 * Real.exp (-(V - hhVRest) / 20) := by rfl

/-- Sodium inactivation backward logistic rate
$\beta_h(V) = 1 / (\exp((30 - (V - V_{\mathrm{rest}})) / 10) + 1)$. -/
noncomputable def hhBetaH (V : ℝ) : ℝ :=
  1 / (Real.exp ((30 - (V - hhVRest)) / 10) + 1)
theorem hhBetaH_def (V : ℝ) :
    hhBetaH V = 1 / (Real.exp ((30 - (V - hhVRest)) / 10) + 1) := by rfl

/-- Global continuity of `hhAlphaN`. -/
theorem continuous_hhAlphaN : Continuous hhAlphaN :=
  continuous_const.mul (continuous_hhExpQuot.comp
    ((continuous_const.sub (continuous_id.sub continuous_const)).div_const 10))

/-- Global continuity of `hhBetaN`. -/
theorem continuous_hhBetaN : Continuous hhBetaN :=
  continuous_const.mul (Real.continuous_exp.comp
    ((continuous_id.sub continuous_const).neg.div_const 80))

/-- Global continuity of `hhAlphaM`. -/
theorem continuous_hhAlphaM : Continuous hhAlphaM :=
  continuous_hhExpQuot.comp
    ((continuous_const.sub (continuous_id.sub continuous_const)).div_const 10)

/-- Global continuity of `hhBetaM`. -/
theorem continuous_hhBetaM : Continuous hhBetaM :=
  continuous_const.mul (Real.continuous_exp.comp
    ((continuous_id.sub continuous_const).neg.div_const 18))

/-- Global continuity of `hhAlphaH`. -/
theorem continuous_hhAlphaH : Continuous hhAlphaH :=
  continuous_const.mul (Real.continuous_exp.comp
    ((continuous_id.sub continuous_const).neg.div_const 20))

/-- Global continuity of `hhBetaH`. -/
theorem continuous_hhBetaH : Continuous hhBetaH :=
  continuous_const.div
    ((Real.continuous_exp.comp
      ((continuous_const.sub (continuous_id.sub continuous_const)).div_const 10)).add
      continuous_const)
    fun V ↦ by positivity

/-- Strict positivity of `hhAlphaN V` on $\mathbb{R}$. -/
theorem hhAlphaN_pos (V : ℝ) : 0 < hhAlphaN V :=
  mul_pos (by norm_num) (hhExpQuot_pos _)

/-- Strict positivity of `hhBetaN V` on $\mathbb{R}$. -/
theorem hhBetaN_pos (V : ℝ) : 0 < hhBetaN V :=
  mul_pos (by norm_num) (Real.exp_pos _)

/-- Strict positivity of `hhAlphaM V` on $\mathbb{R}$. -/
theorem hhAlphaM_pos (V : ℝ) : 0 < hhAlphaM V :=
  hhExpQuot_pos _

/-- Strict positivity of `hhBetaM V` on $\mathbb{R}$. -/
theorem hhBetaM_pos (V : ℝ) : 0 < hhBetaM V :=
  mul_pos (by norm_num) (Real.exp_pos _)

/-- Strict positivity of `hhAlphaH V` on $\mathbb{R}$. -/
theorem hhAlphaH_pos (V : ℝ) : 0 < hhAlphaH V :=
  mul_pos (by norm_num) (Real.exp_pos _)

/-- Strict positivity of `hhBetaH V` on $\mathbb{R}$. -/
theorem hhBetaH_pos (V : ℝ) : 0 < hhBetaH V := by
  rw [hhBetaH_def]; exact div_pos zero_lt_one (by positivity)

/-! ### 3. Steady-state initial gating values and resting equilibrium -/

/-- Steady-state gating fraction $y_\infty(V) = \alpha(V) / (\alpha(V) + \beta(V))$. -/
noncomputable def hhSteadyGate (α β : ℝ → ℝ) (V : ℝ) : ℝ :=
  α V / (α V + β V)
theorem hhSteadyGate_def (α β : ℝ → ℝ) (V : ℝ) :
    hhSteadyGate α β V = α V / (α V + β V) := by rfl

/-- Resting steady-state initial condition
$(V_{\mathrm{rest}}, n_\infty(V_{\mathrm{rest}}), m_\infty(V_{\mathrm{rest}}),
h_\infty(V_{\mathrm{rest}})) \in \mathbb{R}^4$. -/
noncomputable def hhInitState : EuclideanSpace ℝ (Fin 4) :=
  !₂[hhVRest,
    hhSteadyGate hhAlphaN hhBetaN hhVRest,
    hhSteadyGate hhAlphaM hhBetaM hhVRest,
    hhSteadyGate hhAlphaH hhBetaH hhVRest]
theorem hhInitState_def :
    hhInitState =
      !₂[hhVRest,
        hhSteadyGate hhAlphaN hhBetaN hhVRest,
        hhSteadyGate hhAlphaM hhBetaM hhVRest,
        hhSteadyGate hhAlphaH hhBetaH hhVRest] := by rfl

/-- Whenever $\alpha(V) > 0$ and $\beta(V) > 0$, the steady-state gate `hhSteadyGate α β V` lies
strictly in $(0, 1)$. -/
theorem hhSteadyGate_mem_Ioo {α β : ℝ → ℝ} {V : ℝ} (hα : 0 < α V) (hβ : 0 < β V) :
    hhSteadyGate α β V ∈ Ioo (0 : ℝ) 1 := by
  rw [hhSteadyGate_def]
  exact ⟨div_pos hα (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- All three resting initial gating variables $n(0), m(0), h(0)$ at $V_{\mathrm{rest}}$ lie
strictly inside $(0, 1)$. -/
theorem hhSteadyGate_hhVRest_mem_Ioo :
    hhSteadyGate hhAlphaN hhBetaN hhVRest ∈ Ioo (0 : ℝ) 1 ∧
      hhSteadyGate hhAlphaM hhBetaM hhVRest ∈ Ioo (0 : ℝ) 1 ∧
      hhSteadyGate hhAlphaH hhBetaH hhVRest ∈ Ioo (0 : ℝ) 1 :=
  ⟨hhSteadyGate_mem_Ioo (hhAlphaN_pos _) (hhBetaN_pos _),
    hhSteadyGate_mem_Ioo (hhAlphaM_pos _) (hhBetaM_pos _),
    hhSteadyGate_mem_Ioo (hhAlphaH_pos _) (hhBetaH_pos _)⟩

/-- Exact steady-state gating equilibrium identity
$\alpha(V)(1 - y_\infty(V)) - \beta(V)\,y_\infty(V) = 0$ whenever $\alpha(V) + \beta(V) \ne 0$. -/
theorem hhSteadyGate_equilibrium {α β : ℝ → ℝ} {V : ℝ} (hsum : α V + β V ≠ 0) :
    α V * (1 - hhSteadyGate α β V) - β V * hhSteadyGate α β V = 0 := by
  rw [hhSteadyGate_def]; field_simp [hsum]; ring

/-- Steady-state gating equilibrium under strict positivity $\alpha(V) > 0$ and $\beta(V) > 0$. -/
theorem hhSteadyGate_equilibrium_of_pos {α β : ℝ → ℝ} {V : ℝ} (hα : 0 < α V) (hβ : 0 < β V) :
    α V * (1 - hhSteadyGate α β V) - β V * hhSteadyGate α β V = 0 :=
  hhSteadyGate_equilibrium (by linarith)

/-! ### 4. Global $\mathcal{G}^2$ regularity of the logistic gating rate $\beta_h$ -/

private noncomputable def hhFin1Equiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := !₂[r]
  map_add' _ _ := by ext i; fin_cases i; simp
  map_smul' _ _ := by ext i; fin_cases i; simp
  invFun v := v 0
  left_inv _ := by simp
  right_inv v := by ext i; fin_cases i; simp
  norm_map' _ := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma hhBetaH_eq_sigmoid (V : ℝ) :
    hhBetaH V = Real.sigmoid (V / 10 + (-hhVRest - 30) / 10) := by
  rw [hhBetaH_def, Real.sigmoid_def, one_div, add_comm (Real.exp _)]
  congr 2; ring

/-- Order-2 Carathéodory pre-space membership of the lifted logistic gating rate
$(t, x) \mapsto (\beta_h(x_0))$ on $(0, 50) \times \mathbb{R}^4$. -/
theorem isPreCaratheodoryCk_two_hhBetaH :
    MeasureTheory.IsPreCaratheodoryCk (volume.restrict (Ioo (0 : ℝ) 50)) 2
      (fun _t (x : EuclideanSpace ℝ (Fin 4)) ↦
        (!₂[hhBetaH (x 0)] : EuclideanSpace ℝ (Fin 1))) := by
  let c : ℝ := (-hhVRest - 30) / 10
  let φ : ℝ → ℝ := fun u ↦ Real.sigmoid (u + c)
  let P : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := (1 / 10 : ℝ) • EuclideanSpace.proj 0
  let S : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight !₂[10, 0, 0, 0]
  have hPS : Function.RightInverse S P := fun r ↦ by simp [P, S]
  have heq : (fun x : EuclideanSpace ℝ (Fin 4) ↦ (!₂[hhBetaH (x 0)] : EuclideanSpace ℝ (Fin 1))) =
      hhFin1Equiv ∘ (φ ∘ P) := by
    ext x i; fin_cases i
    simp [hhFin1Equiv, φ, c, P, hhBetaH_eq_sigmoid, div_eq_inv_mul]
  have hc2 : ContDiff ℝ 2 φ :=
    (contDiff_sigmoid.of_le le_top).comp (contDiff_id.add contDiff_const)
  refine ⟨ae_of_all _ fun _ ↦ heq ▸ hhFin1Equiv.contDiff.comp (hc2.comp P.contDiff),
    fun _ ↦ aestronglyMeasurable_const, fun n _ ↦ ?_⟩
  obtain ⟨C, hC⟩ := Real.exists_abs_iteratedDeriv_sigmoid_le n
  let B : ℝ := max C 0 * ‖P‖ ^ n
  refine (essSup_le_of_ae_le (ENNReal.ofReal B) (ae_of_all _ fun _ ↦ iSup_le fun x ↦ ?_)).trans_lt
    ENNReal.ofReal_lt_top
  rw [← ofReal_norm, heq, hhFin1Equiv.norm_iteratedFDeriv_comp_left]
  refine ENNReal.ofReal_le_ofReal
    ((P.norm_iteratedFDeriv_comp_right_le_of_rightInverse S hPS φ x n).trans ?_)
  have hshift : ‖iteratedFDeriv ℝ n φ (P x)‖ = |iteratedDeriv n Real.sigmoid (P x + c)| := by
    change ‖iteratedFDeriv ℝ n (fun z ↦ Real.sigmoid (z + c)) (P x)‖ = _
    rw [iteratedFDeriv_comp_add_right, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  rw [hshift]
  exact mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left C 0)) (by positivity)

/-- Embedded logistic gating rate $\beta_h$ in `ComponentSpace 0 50 (Fin 4) (Fin 1) 2`. -/
noncomputable def hhBetaHComp : ComponentSpace 0 50 (Fin 4) (Fin 1) 2 :=
  MeasureTheory.CaratheodoryCk.mkOfPre
    (fun _t (x : EuclideanSpace ℝ (Fin 4)) ↦ (!₂[hhBetaH (x 0)] : EuclideanSpace ℝ (Fin 1)))
    isPreCaratheodoryCk_two_hhBetaH
theorem hhBetaHComp_def :
    hhBetaHComp =
      MeasureTheory.CaratheodoryCk.mkOfPre
        (fun _t (x : EuclideanSpace ℝ (Fin 4)) ↦ (!₂[hhBetaH (x 0)] : EuclideanSpace ℝ (Fin 1)))
        isPreCaratheodoryCk_two_hhBetaH := by rfl

/-! ### 5. Four-state Hodgkin–Huxley ODE dynamics and six-component perturbation laws -/

/-- Four-state Hodgkin–Huxley ODE right-hand side for state $x = (V, n, m, h) \in \mathbb{R}^4$
and six-component rate vector $g = (\alpha_n, \alpha_m, \alpha_h, \beta_n, \beta_m, \beta_h) \in
\mathbb{R}^6$. -/
noncomputable def hhDynamics (t : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (g : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(1 / hhCM) *
      (-hhGK * x 1 ^ 4 * (x 0 - hhEK) - hhGNa * x 2 ^ 3 * x 3 * (x 0 - hhENa) -
        hhGL * (x 0 - hhEL) + hhMembraneCurrent t),
    g 0 * (1 - x 1) - g 3 * x 1,
    g 1 * (1 - x 2) - g 4 * x 2,
    g 2 * (1 - x 3) - g 5 * x 3]
theorem hhDynamics_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (g : EuclideanSpace ℝ (Fin 6)) :
    hhDynamics t x g =
      !₂[(1 / hhCM) *
          (-hhGK * x 1 ^ 4 * (x 0 - hhEK) - hhGNa * x 2 ^ 3 * x 3 * (x 0 - hhENa) -
            hhGL * (x 0 - hhEL) + hhMembraneCurrent t),
        g 0 * (1 - x 1) - g 3 * x 1,
        g 1 * (1 - x 2) - g 4 * x 2,
        g 2 * (1 - x 3) - g 5 * x 3] := by rfl

/-- True six-component Hodgkin–Huxley gating rate vector
$g_*(t, x) = [\alpha_n(V), \alpha_m(V), \alpha_h(V), \beta_n(V), \beta_m(V), \beta_h(V)]$. -/
noncomputable def hhTrueRates (_t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 6) :=
  !₂[hhAlphaN (x 0), hhAlphaM (x 0), hhAlphaH (x 0),
    hhBetaN (x 0), hhBetaM (x 0), hhBetaH (x 0)]
theorem hhTrueRates_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    hhTrueRates t x =
      !₂[hhAlphaN (x 0), hhAlphaM (x 0), hhAlphaH (x 0),
        hhBetaN (x 0), hhBetaM (x 0), hhBetaH (x 0)] := by rfl

/-- Six-component Hodgkin–Huxley rate perturbation direction
$\delta g(t, x) = [0.5\,\alpha_n(V), -0.2\,\alpha_m(V), -0.3\,\alpha_h(V), 0.5\,\beta_n(V),
-0.3\,\beta_m(V), -0.2\,\beta_h(V)]$. -/
noncomputable def hhDeltaRates (_t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 6) :=
  !₂[0.5 * hhAlphaN (x 0), -0.2 * hhAlphaM (x 0), -0.3 * hhAlphaH (x 0),
    0.5 * hhBetaN (x 0), -0.3 * hhBetaM (x 0), -0.2 * hhBetaH (x 0)]
theorem hhDeltaRates_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    hhDeltaRates t x =
      !₂[0.5 * hhAlphaN (x 0), -0.2 * hhAlphaM (x 0), -0.3 * hhAlphaH (x 0),
        0.5 * hhBetaN (x 0), -0.3 * hhBetaM (x 0), -0.2 * hhBetaH (x 0)] := by rfl

/-- Perturbed six-component Hodgkin–Huxley gating rate vector
$\widehat{g}^\epsilon(t, x) = g_*(t, x) + \epsilon\,\delta g(t, x)$. -/
noncomputable def hhPerturbedRates (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 6) :=
  hhTrueRates t x + ε • hhDeltaRates t x
theorem hhPerturbedRates_def (ε t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    hhPerturbedRates ε t x = hhTrueRates t x + ε • hhDeltaRates t x := by rfl

/-- Function-level perturbation identity `hhPerturbedRates ε = hhTrueRates + ε • hhDeltaRates`. -/
theorem hhPerturbedRates_eq_add_smul (ε : ℝ) :
    hhPerturbedRates ε = hhTrueRates + ε • hhDeltaRates := by rfl

/-- At `hhInitState` under `hhTrueRates`, all three gating derivatives `(n', m', h')` vanish. -/
theorem hhDynamics_initState_gating_zero (t : ℝ) :
    hhDynamics t hhInitState (hhTrueRates t hhInitState) 1 = 0 ∧
      hhDynamics t hhInitState (hhTrueRates t hhInitState) 2 = 0 ∧
      hhDynamics t hhInitState (hhTrueRates t hhInitState) 3 = 0 := by
  simp only [hhDynamics_def, hhTrueRates_def, hhInitState_def, Fin.isValue, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨hhSteadyGate_equilibrium_of_pos (hhAlphaN_pos _) (hhBetaN_pos _),
    hhSteadyGate_equilibrium_of_pos (hhAlphaM_pos _) (hhBetaM_pos _),
    hhSteadyGate_equilibrium_of_pos (hhAlphaH_pos _) (hhBetaH_pos _)⟩

/-- Strict distinctness of `hhPerturbedRates ε 0 hhInitState` from `hhTrueRates 0 hhInitState`
whenever $\epsilon \ne 0$. -/
theorem hhPerturbedRates_ne_trueRates {ε : ℝ} (hε : ε ≠ 0) :
    hhPerturbedRates ε 0 hhInitState ≠ hhTrueRates 0 hhInitState := by
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 0) heq
  simp only [hhPerturbedRates_def, hhTrueRates_def, hhDeltaRates_def, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
  have hmul : ε * (0.5 * hhAlphaN (hhInitState 0)) = 0 := by linarith
  exact mul_ne_zero hε (mul_pos (by norm_num) (hhAlphaN_pos _)).ne' hmul

/-- Exact componentwise model-error bound `HasComponentwiseModelErrorBound` for the six-component
Hodgkin–Huxley gating perturbations on `(0, 50) × ℝ⁴`. -/
theorem hasComponentwiseModelErrorBound_hh (ε : ℝ) :
    HasComponentwiseModelErrorBound 0 50 Set.univ (hhPerturbedRates ε) hhTrueRates
      (fun t x ↦ WithLp.toLp 2 fun j ↦ |ε| * |hhDeltaRates t x j|) := by
  refine ae_of_all _ fun t x _ j ↦ ?_
  simp only [hhPerturbedRates_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    add_sub_cancel_left, abs_mul, le_rfl]

/-! ### 6. Quadratic voltage-tracking running cost and $C^1$ local-Lipschitz regularity -/

/-- Quadratic membrane-voltage tracking running cost
$l(t, x, g) = (V - V_*(t))^2 = (x_0 - V_*(t))^2$. -/
noncomputable def hhVoltageTrackingLagrangian (V_star : ℝ → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 6) → ℝ :=
  fun t x _ ↦ (EuclideanSpace.proj 0 x - V_star t) ^ 2
theorem hhVoltageTrackingLagrangian_def (V_star : ℝ → ℝ) :
    hhVoltageTrackingLagrangian V_star =
      fun t x _ ↦ (EuclideanSpace.proj 0 x - V_star t) ^ 2 := by rfl

@[simp, grind =]
theorem hhVoltageTrackingLagrangian_apply (V_star : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (g : EuclideanSpace ℝ (Fin 6)) :
    hhVoltageTrackingLagrangian V_star t x g = (x 0 - V_star t) ^ 2 := by rfl

/-- For every target voltage trace $V_* \in L^\infty(0, 50)$, `hhVoltageTrackingLagrangian V_star`
satisfies `HasLagrangianC1Assumptions 0 50`. -/
theorem hasLagrangianC1Assumptions_hhVoltageTrackingLagrangian {V_star : ℝ → ℝ}
    (hV : MemLp V_star ⊤ (volume.restrict (Ioo 0 50))) :
    HasLagrangianC1Assumptions 0 50 (hhVoltageTrackingLagrangian V_star) := by
  exact hasLagrangianC1Assumptions_quadraticTracking (EuclideanSpace.proj 0) hV

end HodgkinHuxley

end Papers.arxiv_2411_09655
