module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antoine Aspeel, Amaury Gouverneur, Raphaël M. Jungers, and Benoit Macq, "Optimal Intermittent
Particle Filter", arXiv:2204.06265 (v1), https://arxiv.org/abs/2204.06265, DOI
https://doi.org/10.1109/TSP.2022.3179877. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2204_06265.DynamicProgramming
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strict Separation Counterexample (`arXiv:2204.06265`)

This module formalizes the three-step switching dynamical system on a product probability space
of a fair Rademacher initial state and two independent $\mathcal{U}([-6, 6])$ process-noise inputs
from Aspeel, Gouverneur, Jungers, and Macq (`arXiv:2204.06265v1`), proving under standard Lean
axioms that the multistage stochastic program filter achieves zero expected mean square error
while both the online filter and the offline filter incur expected mean square error equal to $1$.

## Main declarations

- **Probability space & $\mathcal{U}([-6, 6])$ law**: `CounterexampleSpace`,
  `counterexampleUniform`, `counterexampleUniform_eq_cond_Icc`,
  `integral_id_counterexampleUniform`, `integral_sq_counterexampleUniform`,
  `counterexampleUniform_singleton_zero`, `counterexampleMeasure`.
- **Switching dynamical system**: `counterexampleEvolution`, `counterexampleInit`,
  `counterexampleNoise`, `counterexampleObs`, `counterexampleTarget`, `counterexampleTarget_zero`,
  `counterexampleTarget_one`, `counterexampleTarget_two`, `counterexampleTarget_two_ae`,
  `measurable_counterexampleObs`, `measurable_counterexampleTarget`, `memLp_counterexampleTarget`.
- **Conditional variances & offline search**: `counterexample_filterEstimate_of_mem`,
  `counterexample_filterErrorVar_of_mem`, `counterexample_filterErrorVar_zero_nil`,
  `counterexample_filterErrorVar_zero_12`, `counterexample_filterEstimate_one_0`,
  `counterexample_filterErrorVar_one_0`, `counterexample_filterErrorVar_one_02`,
  `counterexample_filterEstimate_two_01`, `counterexample_filterErrorVar_two_01`,
  `counterexample_offlineScheduleCost_01`, `counterexample_offlineScheduleCost_02`,
  `counterexample_offlineScheduleCost_12`, `counterexample_offlineOptimalSchedule`,
  `counterexample_offlineOptimalValue`.
- **Online vs. stochastic program & strict separation**: `counterexample_onlineNextTime_nil`,
  `counterexample_onlineNextTime_one`, `counterexample_onlinePolicyCostToGo`,
  `counterexample_spBranchCost_zero_one`, `counterexample_spBranchCost_zero_two`,
  `counterexample_spNextTime_zero_ae`, `counterexample_spCostToGo_zero_ae`,
  `counterexample_spNextTime_nil`, `counterexample_spCostToGo`,
  `counterexample_strict_separation`.

## Source correspondence

- `main.tex` (`arXiv:2204.06265v1`), Section 2.2: –
  , , and strict separation
  $V_0(\emptyset; \emptyset) = 0 < 1 = F_0(\emptyset; \emptyset) = J_0(\emptyset; \emptyset)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_06265

open Filter MeasureTheory ProbabilityTheory

open scoped ENNReal Topology

/-! ### Probability space and $\mathcal{U}([-6, 6])$ law -/

/-- Sample space `Bool × ℝ × ℝ` carrying the fair Rademacher initial sign and two independent
real-valued process-noise draws. -/
abbrev CounterexampleSpace : Type := Bool × ℝ × ℝ

/-- Uniform probability measure $\mathcal{U}([-6, 6])$ on `ℝ`. -/
noncomputable def counterexampleUniform : Measure ℝ :=
  TauCeti.Probability.uniformMeasure (-6) 6

/-- Definitional unfolding of `counterexampleUniform`. -/
lemma counterexampleUniform_def :
    counterexampleUniform = TauCeti.Probability.uniformMeasure (-6) 6 := rfl

/-- Conditioning Lebesgue measure on $[-6, 6]$ agrees identically with `counterexampleUniform`. -/
theorem counterexampleUniform_eq_cond_Icc :
    ProbabilityTheory.cond volume (Set.Icc (-6 : ℝ) 6) = counterexampleUniform :=
  Measure.ext fun t ht ↦ by
    rw [ProbabilityTheory.cond_apply measurableSet_Icc, counterexampleUniform_def,
      TauCeti.Probability.uniformMeasure_apply, Real.volume_Icc, Set.inter_comm]
    congr 1
    rw [← Measure.restrict_apply ht, ← Measure.restrict_apply ht,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

/-- `counterexampleUniform` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_counterexampleUniform :
    IsProbabilityMeasure counterexampleUniform :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- First moment of $\mathcal{U}([-6, 6])$: $\int x \, d\mu = 0$. -/
theorem integral_id_counterexampleUniform : ∫ x, x ∂counterexampleUniform = 0 := by
  rw [counterexampleUniform_def, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
  norm_num

/-- Second moment of $\mathcal{U}([-6, 6])$: $\int x^2 \, d\mu = 12$. -/
theorem integral_sq_counterexampleUniform : ∫ x, x ^ 2 ∂counterexampleUniform = 12 := by
  have hvar := TauCeti.Probability.variance_id_uniformMeasure (a := -6) (b := 6) (by norm_num)
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simp only [id_eq, TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (-6 : ℝ) < 6)]
    at hvar
  norm_num at hvar; exact hvar

/-- The singleton `{0}` has measure zero under `counterexampleUniform`. -/
theorem counterexampleUniform_singleton_zero : counterexampleUniform {0} = 0 := by
  have h0 : volume (({0} : Set ℝ) ∩ Set.Ioc (-6) 6) = 0 :=
    measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [counterexampleUniform_def, TauCeti.Probability.uniformMeasure_apply, h0, mul_zero]

private lemma integrable_id_counterexampleUniform : Integrable id counterexampleUniform :=
  (memLp_of_bounded (a := -6) (b := 6)
    (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx)
    measurable_id.aestronglyMeasurable 1).integrable le_rfl

private lemma integrable_sq_counterexampleUniform :
    Integrable (fun x : ℝ ↦ x ^ 2) counterexampleUniform :=
  (memLp_of_bounded (a := 0) (b := 36)
    (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦
      ⟨sq_nonneg x, by change x ^ 2 ≤ 36; nlinarith [hx.1, hx.2]⟩)
    (measurable_id.pow_const 2).aestronglyMeasurable 1).integrable le_rfl

private lemma coinTossMeasure_eq :
    coinTossMeasure = (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false) := rfl

/-- `coinTossMeasure` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_coinTossMeasure : IsProbabilityMeasure coinTossMeasure := by
  refine ⟨?_⟩; rw [coinTossMeasure_eq]
  simp only [smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul, show (1 : ENNReal) + 1 = 2 by norm_num]
  exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

private lemma integral_coinTossMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂coinTossMeasure = (1 / 2 : ℝ) * (f true + f false) := by
  rw [coinTossMeasure_eq]
  simp only [integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    smul_eq_mul]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_dirac,
    integral_dirac]

/-- Product probability measure on `CounterexampleSpace` combining `coinTossMeasure` with two
independent copies of `counterexampleUniform`. -/
noncomputable def counterexampleMeasure : Measure CounterexampleSpace :=
  coinTossMeasure.prod (counterexampleUniform.prod counterexampleUniform)

/-- Definitional unfolding of `counterexampleMeasure`. -/
lemma counterexampleMeasure_def :
    counterexampleMeasure =
      coinTossMeasure.prod (counterexampleUniform.prod counterexampleUniform) := rfl

/-- `counterexampleMeasure` is a probability measure on `CounterexampleSpace`. -/
instance isProbabilityMeasure_counterexampleMeasure :
    IsProbabilityMeasure counterexampleMeasure := by
  rw [counterexampleMeasure_def]; infer_instance

private lemma measurePreserving_noise_zero :
    MeasurePreserving (fun ω : CounterexampleSpace ↦ ω.2.1)
      counterexampleMeasure counterexampleUniform :=
  (measurePreserving_fst (μ := counterexampleUniform) (ν := counterexampleUniform)).comp
    (measurePreserving_snd (μ := coinTossMeasure)
      (ν := counterexampleUniform.prod counterexampleUniform))

private lemma measurePreserving_noise_one :
    MeasurePreserving (fun ω : CounterexampleSpace ↦ ω.2.2)
      counterexampleMeasure counterexampleUniform :=
  (measurePreserving_snd (μ := counterexampleUniform) (ν := counterexampleUniform)).comp
    (measurePreserving_snd (μ := coinTossMeasure)
      (ν := counterexampleUniform.prod counterexampleUniform))

/-! ### Switching dynamical system -/

/-- Three-step switching state-space dynamics with noiseless identity observations and target. -/
noncomputable def counterexampleEvolution : StateSpaceEvolution ℝ ℝ ℝ ℝ ℝ where
  transition
    | 0, x, w => if x = 1 then w else 0
    | 1, x, w => if x ≠ 0 then 0 else w
    | _ + 2, x, _ => x
  observation _ x _ := x
  targetMap _ x := x

/-- Initial Rademacher state $x(0, \omega) \in \{-1, 1\}$ read from the first coordinate. -/
def counterexampleInit (ω : CounterexampleSpace) : ℝ := coinTossInit ω.1

/-- Process-noise sequence $w(0, \omega) = \omega_{2,1}$, $w(1, \omega) = \omega_{2,2}$, and
$w(t, \omega) = 0$ for $t \ge 2$. -/
def counterexampleNoise : ℕ → CounterexampleSpace → ℝ
  | 0 => fun ω ↦ ω.2.1
  | 1 => fun ω ↦ ω.2.2
  | _ + 2 => fun _ ↦ 0

/-- Observation sequence $y(t, \omega)$ of the switching system. -/
noncomputable def counterexampleObs : ℕ → CounterexampleSpace → ℝ :=
  measSeq counterexampleEvolution counterexampleInit counterexampleNoise (fun _ _ ↦ 0)

/-- Target sequence $z(t, \omega)$ of the switching system. -/
noncomputable def counterexampleTarget : ℕ → CounterexampleSpace → ℝ :=
  targetSeq counterexampleEvolution counterexampleInit counterexampleNoise

local notation "μ₀" => counterexampleMeasure
local notation "y₀" => counterexampleObs
local notation "z₀" => counterexampleTarget

/-- Observations and targets coincide identically at every time step. -/
theorem counterexampleObs_eq_target : counterexampleObs = counterexampleTarget := rfl

/-- Explicit formula for `counterexampleTarget 0`. -/
@[simp, grind =] theorem counterexampleTarget_zero (ω : CounterexampleSpace) :
    counterexampleTarget 0 ω = if ω.1 then 1 else -1 := rfl

/-- Explicit formula for `counterexampleObs 0`. -/
@[simp, grind =] theorem counterexampleObs_zero (ω : CounterexampleSpace) :
    counterexampleObs 0 ω = if ω.1 then 1 else -1 := rfl

/-- Explicit coordinate formula for `counterexampleTarget 1`. -/
@[simp, grind =] theorem counterexampleTarget_one (ω : CounterexampleSpace) :
    counterexampleTarget 1 ω = if ω.1 then ω.2.1 else 0 := by
  change (if (if ω.1 then (1 : ℝ) else -1) = 1 then ω.2.1 else 0) = _; cases ω.1 <;> norm_num

/-- Explicit coordinate formula for `counterexampleObs 1`. -/
@[simp, grind =] theorem counterexampleObs_one (ω : CounterexampleSpace) :
    counterexampleObs 1 ω = if ω.1 then ω.2.1 else 0 := counterexampleTarget_one ω

/-- Explicit coordinate formula for `counterexampleTarget 2`. -/
@[simp, grind =] theorem counterexampleTarget_two (ω : CounterexampleSpace) :
    counterexampleTarget 2 ω =
      if ω.1 then (if ω.2.1 ≠ 0 then 0 else ω.2.2) else ω.2.2 := by
  change (if z₀ 1 ω ≠ 0 then 0 else ω.2.2) = _; rw [counterexampleTarget_one]; cases ω.1 <;> simp

/-- Explicit coordinate formula for `counterexampleObs 2`. -/
@[simp, grind =] theorem counterexampleObs_two (ω : CounterexampleSpace) :
    counterexampleObs 2 ω =
      if ω.1 then (if ω.2.1 ≠ 0 then 0 else ω.2.2) else ω.2.2 := counterexampleTarget_two ω

private lemma counterexampleTarget_add_two (k : ℕ) : z₀ (k + 2) = z₀ 2 := by
  induction k with | zero => rfl | succ _ ih => exact ih

/-- Almost everywhere under `counterexampleMeasure`, `counterexampleTarget 2` equals `0` when
$\omega_1 = \mathrm{true}$ and $\omega_{2,2}$ when $\omega_1 = \mathrm{false}$. -/
theorem counterexampleTarget_two_ae :
    counterexampleTarget 2 =ᵐ[counterexampleMeasure] fun ω ↦ if ω.1 then 0 else ω.2.2 := by
  filter_upwards [measurePreserving_noise_zero.quasiMeasurePreserving.ae
    (compl_mem_ae_iff.mpr counterexampleUniform_singleton_zero)] with ω hne
  simp [show ω.2.1 ≠ 0 from hne]

private lemma measurable_on_bool (a : Bool → ℝ) : Measurable a := by
  rw [show a = Set.indicator {true} (fun _ ↦ a true) + Set.indicator {false} (fun _ ↦ a false) by
    ext b; cases b <;> simp]
  exact (measurable_const.indicator (measurableSet_singleton true)).add
    (measurable_const.indicator (measurableSet_singleton false))

private lemma measurable_counterexampleTransition (k : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ counterexampleEvolution.transition k p.1 p.2 := by
  match k with
  | 0 =>
    exact Measurable.ite (measurable_fst (measurableSet_singleton (1 : ℝ)))
      measurable_snd measurable_const
  | 1 =>
    exact Measurable.ite ((measurable_fst (measurableSet_singleton (0 : ℝ))).compl)
      measurable_const measurable_snd
  | _ + 2 => exact measurable_fst

/-- Measurability of `counterexampleObs t` at every time step $t$. -/
theorem measurable_counterexampleObs (t : ℕ) : Measurable (counterexampleObs t) :=
  measurable_measSeq counterexampleEvolution
    ((measurable_on_bool coinTossInit).comp measurable_fst)
    (fun | 0 => measurable_fst.comp measurable_snd | 1 => measurable_snd.comp measurable_snd
         | _ + 2 => measurable_const)
    measurable_counterexampleTransition (fun _ ↦ measurable_const) (fun _ ↦ measurable_fst) t

/-- Measurability of `counterexampleTarget t` at every time step $t$. -/
theorem measurable_counterexampleTarget (t : ℕ) : Measurable (counterexampleTarget t) :=
  counterexampleObs_eq_target ▸ measurable_counterexampleObs t

/-- Every target variable `counterexampleTarget t` belongs to $L^2(\mu)$. -/
theorem memLp_counterexampleTarget (t : ℕ) :
    MemLp (counterexampleTarget t) 2 counterexampleMeasure := by
  refine memLp_of_bounded (a := -6) (b := 6) ?_
    (measurable_counterexampleTarget t).aestronglyMeasurable 2
  have hae := (measurePreserving_noise_zero.quasiMeasurePreserving.ae
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure).and
    (measurePreserving_noise_one.quasiMeasurePreserving.ae
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
  refine hae.mono fun ⟨b, w₀, w₁⟩ ⟨h1, h2⟩ ↦ ?_
  have h1' := Set.Ioc_subset_Icc_self h1; have h2' := Set.Ioc_subset_Icc_self h2
  match t with
  | 0 => cases b <;> exact ⟨by norm_num, by norm_num⟩
  | 1 => rw [counterexampleTarget_one]; cases b <;> [exact ⟨by norm_num, by norm_num⟩; exact h1']
  | k + 2 =>
    rw [congrFun (counterexampleTarget_add_two k) (b, w₀, w₁), counterexampleTarget_two]
    cases b; · exact h2'
    simp only [↓reduceIte]; split_ifs; exacts [⟨by norm_num, by norm_num⟩, h2']

/-- Every target variable `counterexampleTarget t` is integrable under `counterexampleMeasure`. -/
theorem integrable_counterexampleTarget (t : ℕ) :
    Integrable (counterexampleTarget t) counterexampleMeasure :=
  (memLp_counterexampleTarget t).integrable one_le_two

/-! ### Conditional error variances and offline search ($T = 2$, $N = 2$) -/

/-- Whenever $t \in ts$, the filter estimate equals `counterexampleTarget t` identically. -/
theorem counterexample_filterEstimate_of_mem {t : ℕ} {ts : List ℕ} (ht : t ∈ ts) :
    filterEstimate counterexampleMeasure counterexampleObs counterexampleTarget t ts =
      counterexampleTarget t := by
  rw [filterEstimate_def]
  have hm : causalObsSigma y₀ ts t ≤ Prod.instMeasurableSpace :=
    causalObsSigma_le fun s _ _ ↦ measurable_counterexampleObs s
  have hsm := (measurable_of_mem_causalObsSigma y₀ ht le_rfl).stronglyMeasurable
  exact condExp_of_stronglyMeasurable hm (counterexampleObs_eq_target ▸ hsm)
    (integrable_counterexampleTarget t)

/-- Whenever $t \in ts$, the conditional error variance vanishes identically. -/
theorem counterexample_filterErrorVar_of_mem {t : ℕ} {ts : List ℕ} (ht : t ∈ ts) :
    filterErrorVar counterexampleMeasure counterexampleObs counterexampleTarget t ts = 0 := by
  rw [filterErrorVar_def, counterexample_filterEstimate_of_mem ht]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact condExp_zero

private lemma integral_bool_counterexample (a : Bool → ℝ) :
    ∫ ω, a ω.1 ∂μ₀ = (1 / 2 : ℝ) * (a true + a false) := by
  rw [show (fun ω : CounterexampleSpace ↦ a ω.1) = fun ω ↦ a ω.1 * (1 : ℝ × ℝ → ℝ) ω.2 by
      ext ω; simp,
    counterexampleMeasure_def, integral_prod_mul, integral_coinTossMeasure]; simp

/-- Unobserved estimate at $t = 0$ with $ts = []$ is identically `0`. -/
theorem counterexample_filterEstimate_zero_nil :
    filterEstimate counterexampleMeasure counterexampleObs counterexampleTarget 0 [] = 0 := by
  ext ω; rw [filterEstimate_nil, Pi.zero_apply]
  have h := integral_bool_counterexample fun b ↦ if b then (1 : ℝ) else -1
  simpa using h

/-- Unobserved conditional error variance at $t = 0$ with $ts = []$ is identically `1`. -/
theorem counterexample_filterErrorVar_zero_nil (ω : CounterexampleSpace) :
    filterErrorVar counterexampleMeasure counterexampleObs counterexampleTarget 0 [] ω = 1 := by
  rw [filterErrorVar_def, counterexample_filterEstimate_zero_nil, causalObsSigma_nil, condExp_bot]
  change (∫ ω', ‖z₀ 0 ω' - 0‖ ^ 2 ∂μ₀) = 1
  rw [show (fun ω' : CounterexampleSpace ↦ ‖z₀ 0 ω' - 0‖ ^ 2) = fun _ ↦ (1 : ℝ) by
    ext ⟨b, _⟩; cases b <;> norm_num [counterexampleTarget_zero]]; simp

/-- By causality, schedule `[1, 2]` has conditional error variance `1` at $t = 0$. -/
theorem counterexample_filterErrorVar_zero_12 (ω : CounterexampleSpace) :
    filterErrorVar counterexampleMeasure counterexampleObs counterexampleTarget 0 [1, 2] ω =
      1 := by
  have hEq := filterErrorVar_append_of_gt μ₀ y₀ z₀ (ts₁ := []) (ts₂ := [1, 2]) (t := 0) (by simp)
  exact (congrFun hEq ω).trans (counterexample_filterErrorVar_zero_nil ω)

private lemma stronglyMeasurable_bool_obsSigma {ts : List ℕ} (h0 : 0 ∈ ts) (a : Bool → ℝ) :
    StronglyMeasurable[obsSigma y₀ ts] (fun ω : CounterexampleSpace ↦ a ω.1) := by
  have hset : MeasurableSet[obsSigma y₀ ts] {ω : CounterexampleSpace | y₀ 0 ω = 1} :=
    (measurable_of_mem_obsSigma y₀ h0) (measurableSet_singleton 1)
  rw [show (fun ω : CounterexampleSpace ↦ a ω.1) =
      Set.indicator {ω | y₀ 0 ω = 1} (fun _ ↦ a true) +
        Set.indicator {ω | y₀ 0 ω = 1}ᶜ (fun _ ↦ a false) by
    ext ⟨b, _⟩; cases b <;> norm_num [Set.indicator]]
  exact (stronglyMeasurable_const.indicator hset).add
    (stronglyMeasurable_const.indicator hset.compl)

private lemma integrable_bool_counterexample (a : Bool → ℝ) :
    Integrable (fun ω : CounterexampleSpace ↦ a ω.1) μ₀ :=
  (memLp_of_bounded (a := min (a true) (a false)) (b := max (a true) (a false))
    (Eventually.of_forall fun ⟨b, _⟩ ↦ by cases b <;> simp)
    ((measurable_on_bool a).comp measurable_fst).aestronglyMeasurable 1).integrable le_rfl

private lemma integrable_bool_mul_comp (a : Bool → ℝ) {π : CounterexampleSpace → ℝ}
    (hmp : MeasurePreserving π μ₀ counterexampleUniform) {φ : ℝ → ℝ}
    (hφ : Integrable φ counterexampleUniform) :
    Integrable (fun ω ↦ a ω.1 * φ (π ω)) μ₀ :=
  (hmp.integrable_comp_of_integrable hφ).bdd_mul (c := max ‖a true‖ ‖a false‖)
    ((measurable_on_bool a).comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun ⟨b, _⟩ ↦ by cases b <;> simp)

private lemma condExp_obsSigma_zero_mul (a : Bool → ℝ) {φ : ℝ → ℝ}
    (hφ : Integrable φ counterexampleUniform) :
    μ₀[fun ω ↦ a ω.1 * φ ω.2.1 | obsSigma y₀ [0]] =ᵐ[μ₀]
      fun ω ↦ a ω.1 * ∫ x, φ x ∂counterexampleUniform := by
  have hm₀ : obsSigma y₀ [0] ≤ Prod.instMeasurableSpace :=
    obsSigma_le fun s _ ↦ measurable_counterexampleObs s
  have hm_fst : obsSigma y₀ [0] ≤ MeasurableSpace.comap Prod.fst inferInstance :=
    iSup₂_le fun s hs ↦ by
      rw [List.mem_toFinset, List.mem_singleton] at hs; subst hs
      rw [show (fun ω : CounterexampleSpace ↦ y₀ 0 ω) = coinTossInit ∘ Prod.fst from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_on_bool coinTossInit).comap_le
  let c : ℝ := ∫ x, φ x ∂counterexampleUniform
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₀
    (integrable_bool_mul_comp a measurePreserving_noise_zero hφ)
    (fun _ _ _ ↦ ((integrable_bool_counterexample a).mul_const c).integrableOn) (fun s hs _ ↦ ?_)
    ((stronglyMeasurable_bool_obsSigma (ts := [0]) (by simp) a).mul
      (stronglyMeasurable_const (b := c))).aestronglyMeasurable).symm
  obtain ⟨E, _, rfl⟩ := hm_fst s hs
  rw [show Prod.fst ⁻¹' E = E ×ˢ (Set.univ : Set (ℝ × ℝ)) by ext ⟨_, _⟩; simp,
    counterexampleMeasure_def]
  have h1 := setIntegral_prod_mul (μ := coinTossMeasure)
    (ν := counterexampleUniform.prod counterexampleUniform) a (fun p : ℝ × ℝ ↦ φ p.1) E Set.univ
  have h2 := setIntegral_prod_mul (μ := coinTossMeasure)
    (ν := counterexampleUniform.prod counterexampleUniform) a (fun _ : ℝ × ℝ ↦ c) E Set.univ
  have hν : ∫ p : ℝ × ℝ, φ p.1 ∂counterexampleUniform.prod counterexampleUniform = c := by
    simpa using integral_prod_mul (μ := counterexampleUniform) (ν := counterexampleUniform)
      φ (fun _ : ℝ ↦ (1 : ℝ))
  simp [Measure.restrict_univ, hν] at h1 h2; exact h2.trans h1.symm

/-- Conditional estimate of $z(1)$ given $y(0)$ vanishes almost everywhere. -/
theorem counterexample_filterEstimate_one_0 :
    filterEstimate counterexampleMeasure counterexampleObs counterexampleTarget 1 [0]
      =ᵐ[counterexampleMeasure] 0 := by
  rw [filterEstimate_def, causalObsSigma_eq_obsSigma_of_le y₀ (by simp),
    show z₀ 1 = fun ω : CounterexampleSpace ↦ (if ω.1 then (1 : ℝ) else 0) * ω.2.1 by
      ext ⟨b, _⟩; cases b <;> simp]
  refine (condExp_obsSigma_zero_mul (fun b ↦ if b then 1 else 0)
    integrable_id_counterexampleUniform).trans (Eventually.of_forall fun _ ↦ ?_)
  simp [integral_id_counterexampleUniform]

/-- Conditional error variance of $z(1)$ given $y(0)$ is `12` if $\omega_1 = \mathrm{true}$ and
`0` otherwise. -/
theorem counterexample_filterErrorVar_one_0 :
    filterErrorVar counterexampleMeasure counterexampleObs counterexampleTarget 1 [0]
      =ᵐ[counterexampleMeasure] fun ω ↦ if ω.1 then 12 else 0 := by
  rw [filterErrorVar_def, causalObsSigma_eq_obsSigma_of_le y₀ (by simp)]
  have hsq : (fun ω ↦ ‖z₀ 1 ω - filterEstimate μ₀ y₀ z₀ 1 [0] ω‖ ^ 2) =ᵐ[μ₀]
      fun ω ↦ (if ω.1 then (1 : ℝ) else 0) * ω.2.1 ^ 2 := by
    filter_upwards [counterexample_filterEstimate_one_0] with ⟨b, _⟩ hω
    rw [hω, Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs, counterexampleTarget_one]
    cases b <;> simp
  refine (condExp_congr_ae hsq).trans ((condExp_obsSigma_zero_mul (fun b ↦ if b then 1 else 0)
    integrable_sq_counterexampleUniform).trans (Eventually.of_forall fun ⟨b, _⟩ ↦ ?_))
  rw [integral_sq_counterexampleUniform]; cases b <;> simp

/-- By causality, `[0, 2]` has the same conditional error variance at $t = 1$ as `[0]`. -/
theorem counterexample_filterErrorVar_one_02 :
    filterErrorVar counterexampleMeasure counterexampleObs counterexampleTarget 1 [0, 2]
      =ᵐ[counterexampleMeasure] fun ω ↦ if ω.1 then 12 else 0 := by
  have hEq := filterErrorVar_append_of_gt μ₀ y₀ z₀ (ts₁ := [0]) (ts₂ := [2]) (t := 1) (by simp)
  rw [show ([0] ++ [2] : List ℕ) = [0, 2] from rfl] at hEq
  rw [hEq]; exact counterexample_filterErrorVar_one_0

private lemma condExp_obsSigma_01_mul (a : Bool → ℝ) {φ : ℝ → ℝ}
    (hφ : Integrable φ counterexampleUniform) :
    μ₀[fun ω ↦ a ω.1 * φ ω.2.2 | obsSigma y₀ [0, 1]] =ᵐ[μ₀]
      fun ω ↦ a ω.1 * ∫ x, φ x ∂counterexampleUniform := by
  have hm₀₁ : obsSigma y₀ [0, 1] ≤ Prod.instMeasurableSpace :=
    obsSigma_le fun s _ ↦ measurable_counterexampleObs s
  let π₁₂ : CounterexampleSpace → Bool × ℝ := fun ω ↦ (ω.1, ω.2.1)
  have hm_π : obsSigma y₀ [0, 1] ≤ MeasurableSpace.comap π₁₂ inferInstance :=
    iSup₂_le fun s hs ↦ by
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · rw [show (fun ω : CounterexampleSpace ↦ y₀ 0 ω) =
            (coinTossInit ∘ Prod.fst) ∘ π₁₂ from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (((measurable_on_bool coinTossInit).comp measurable_fst).comap_le)
      · rw [show (fun ω : CounterexampleSpace ↦ y₀ 1 ω) =
            (fun q : Bool × ℝ ↦ (if q.1 then (1 : ℝ) else 0) * q.2) ∘ π₁₂ by
          ext ⟨b, _⟩; cases b <;> simp [π₁₂], ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          ((((measurable_on_bool fun b ↦ if b then (1 : ℝ) else 0).comp measurable_fst).mul
            measurable_snd).comap_le)
  let c : ℝ := ∫ x, φ x ∂counterexampleUniform
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₀₁
    (integrable_bool_mul_comp a measurePreserving_noise_one hφ)
    (fun _ _ _ ↦ ((integrable_bool_counterexample a).mul_const c).integrableOn) (fun s hs _ ↦ ?_)
    ((stronglyMeasurable_bool_obsSigma (ts := [0, 1]) (by simp) a).mul
      (stronglyMeasurable_const (b := c))).aestronglyMeasurable).symm
  obtain ⟨B, _, rfl⟩ := hm_π s hs
  let μ₁₂ := coinTossMeasure.prod counterexampleUniform
  rw [counterexampleMeasure_def, ← Measure.prodAssoc_prod,
    MeasurableEquiv.prodAssoc.measurableEmbedding.setIntegral_map,
    MeasurableEquiv.prodAssoc.measurableEmbedding.setIntegral_map,
    show MeasurableEquiv.prodAssoc ⁻¹' (π₁₂ ⁻¹' B) = B ×ˢ (Set.univ : Set ℝ) by
      ext ⟨⟨_, _⟩, _⟩; simp [π₁₂, MeasurableEquiv.prodAssoc]]
  have h1 := setIntegral_prod_mul (μ := μ₁₂) (ν := counterexampleUniform)
    (fun p : Bool × ℝ ↦ a p.1) φ B Set.univ
  have h2 := setIntegral_prod_mul (μ := μ₁₂) (ν := counterexampleUniform)
    (fun p : Bool × ℝ ↦ a p.1) (fun _ : ℝ ↦ c) B Set.univ
  simp [Measure.restrict_univ] at h1 h2
  simpa [MeasurableEquiv.prodAssoc, c] using h2.trans h1.symm

/-- Conditional estimate of $z(2)$ given $y(0), y(1)$ vanishes almost everywhere. -/
theorem counterexample_filterEstimate_two_01 :
    filterEstimate counterexampleMeasure counterexampleObs counterexampleTarget 2 [0, 1]
      =ᵐ[counterexampleMeasure] 0 := by
  rw [filterEstimate_def, causalObsSigma_eq_obsSigma_of_le y₀ (by simp)]
  have hae : z₀ 2 =ᵐ[μ₀] fun ω ↦ (if ω.1 then (0 : ℝ) else 1) * ω.2.2 :=
    counterexampleTarget_two_ae.mono fun ⟨b, _⟩ hω ↦ by rw [hω]; cases b <;> simp
  refine (condExp_congr_ae hae).trans ((condExp_obsSigma_01_mul (fun b ↦ if b then 0 else 1)
    integrable_id_counterexampleUniform).trans (Eventually.of_forall fun _ ↦ ?_))
  simp [integral_id_counterexampleUniform]

/-- Conditional error variance of $z(2)$ given $y(0), y(1)$ is `0` if $\omega_1 = \mathrm{true}$
and `12` otherwise. -/
theorem counterexample_filterErrorVar_two_01 :
    filterErrorVar counterexampleMeasure counterexampleObs counterexampleTarget 2 [0, 1]
      =ᵐ[counterexampleMeasure] fun ω ↦ if ω.1 then 0 else 12 := by
  rw [filterErrorVar_def, causalObsSigma_eq_obsSigma_of_le y₀ (by simp)]
  have hsq : (fun ω ↦ ‖z₀ 2 ω - filterEstimate μ₀ y₀ z₀ 2 [0, 1] ω‖ ^ 2) =ᵐ[μ₀]
      fun ω ↦ (if ω.1 then (0 : ℝ) else 1) * ω.2.2 ^ 2 := by
    filter_upwards [counterexampleTarget_two_ae, counterexample_filterEstimate_two_01]
      with ⟨b, _⟩ hz hest
    rw [hz, hest, Pi.zero_apply, sub_zero, Real.norm_eq_abs, sq_abs]; cases b <;> simp
  refine (condExp_congr_ae hsq).trans ((condExp_obsSigma_01_mul (fun b ↦ if b then 0 else 1)
    integrable_sq_counterexampleUniform).trans (Eventually.of_forall fun ⟨b, _⟩ ↦ ?_))
  rw [integral_sq_counterexampleUniform]; cases b <;> simp

private lemma continuationsList_two_two_one : continuationsList 2 2 [1] = [[2]] := by
  rw [continuationsList_of_lt (by simp), show nextCandidates 2 2 [1] = [2] by decide]
  simp [continuationsList_of_le]

/-- Complete list of admissible schedules of length $N = 2$ over horizon $T = 2$. -/
theorem counterexample_continuationsList :
    continuationsList 2 2 [] = [[0, 1], [0, 2], [1, 2]] := by
  have h0 : continuationsList 2 2 [0] = [[1], [2]] := by
    rw [continuationsList_of_lt (by simp), show nextCandidates 2 2 [0] = [1, 2] by decide]
    simp [continuationsList_of_le]
  rw [continuationsList_of_lt (by simp), show nextCandidates 2 2 [] = [0, 1] by decide]
  simp [h0, continuationsList_two_two_one]

private lemma finset_Icc_zero_two : Finset.Icc (0 : ℕ) 2 = {0, 1, 2} := by decide

/-- Offline expected cumulative error variance of schedule `[0, 1]` equals `6`. -/
theorem counterexample_offlineScheduleCost_01 :
    offlineScheduleCost counterexampleMeasure counterexampleObs counterexampleTarget 2 [0, 1] =
      6 := by
  rw [offlineScheduleCost_def, integral_congr_ae (g := fun ω ↦ if ω.1 then (0 : ℝ) else 12)
    (counterexample_filterErrorVar_two_01.mono fun ω h2 ↦ by
      rw [finset_Icc_zero_two]; simp [counterexample_filterErrorVar_of_mem (t := 0) (ts := [0, 1])
        (by simp), counterexample_filterErrorVar_of_mem (t := 1) (ts := [0, 1]) (by simp), h2]),
    integral_bool_counterexample (fun b ↦ if b then 0 else 12)]; norm_num

/-- Offline expected cumulative error variance of schedule `[0, 2]` equals `6`. -/
theorem counterexample_offlineScheduleCost_02 :
    offlineScheduleCost counterexampleMeasure counterexampleObs counterexampleTarget 2 [0, 2] =
      6 := by
  rw [offlineScheduleCost_def, integral_congr_ae (g := fun ω ↦ if ω.1 then (12 : ℝ) else 0)
    (counterexample_filterErrorVar_one_02.mono fun ω h1 ↦ by
      rw [finset_Icc_zero_two]; simp [counterexample_filterErrorVar_of_mem (t := 0) (ts := [0, 2])
        (by simp), counterexample_filterErrorVar_of_mem (t := 2) (ts := [0, 2]) (by simp), h1]),
    integral_bool_counterexample (fun b ↦ if b then 12 else 0)]; norm_num

/-- Offline expected cumulative error variance of schedule `[1, 2]` equals `1`. -/
theorem counterexample_offlineScheduleCost_12 :
    offlineScheduleCost counterexampleMeasure counterexampleObs counterexampleTarget 2 [1, 2] =
      1 := by
  rw [offlineScheduleCost_def, show (fun ω ↦ ∑ t ∈ Finset.Icc 0 2, filterErrorVar μ₀ y₀ z₀ t
      [1, 2] ω) = fun _ ↦ (1 : ℝ) by
    ext ω; rw [finset_Icc_zero_two]; simp [counterexample_filterErrorVar_zero_12,
      counterexample_filterErrorVar_of_mem (t := 1) (ts := [1, 2]) (by simp),
      counterexample_filterErrorVar_of_mem (t := 2) (ts := [1, 2]) (by simp)]]; simp

/-- Exhaustive search selects `[1, 2]` as the unique optimal offline schedule for $T = 2$,
$N = 2$. -/
theorem counterexample_offlineOptimalSchedule :
    offlineOptimalSchedule counterexampleMeasure counterexampleObs counterexampleTarget 2 2 =
      [1, 2] := by
  have hne : continuationsList 2 2 [] ≠ [] := by rw [counterexample_continuationsList]; simp
  rw [offlineOptimalSchedule_def]; simp only [hne, ↓reduceDIte]
  refine listArgmin_eq_of_lt hne _ (by simp [counterexample_continuationsList]) fun y hy h ↦ ?_
  rw [counterexample_continuationsList] at hy; simp only [List.mem_cons, List.not_mem_nil] at hy
  rcases hy with rfl | rfl | rfl | hfalse
  · rw [counterexample_offlineScheduleCost_12, counterexample_offlineScheduleCost_01]; norm_num
  · rw [counterexample_offlineScheduleCost_12, counterexample_offlineScheduleCost_02]; norm_num
  · exact absurd rfl h
  · exact False.elim hfalse

/-- The optimal offline expected mean square error for $T = 2$, $N = 2$ equals `1`. -/
theorem counterexample_offlineOptimalValue :
    offlineOptimalValue counterexampleMeasure counterexampleObs counterexampleTarget 2 2 = 1 := by
  have hne : continuationsList 2 2 [] ≠ [] := by rw [counterexample_continuationsList]; simp
  rw [offlineOptimalValue_def]; simp only [hne, ↓reduceIte]
  rw [counterexample_offlineOptimalSchedule, counterexample_offlineScheduleCost_12]

/-! ### Online filter, stochastic program filter, and strict separation -/

private lemma listArgmin_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []) (f : α → ℝ) :
    listArgmin l₁ hl₁ f = listArgmin l₂ hl₂ f := by subst h; rfl

/-- At $j = 0$, the online filter selects first measurement time $t_1 = 1$. -/
theorem counterexample_onlineNextTime_nil (ω : CounterexampleSpace) :
    onlineNextTime counterexampleMeasure counterexampleObs counterexampleTarget 2 2 [] ω = 1 := by
  rw [onlineNextTime_nil, counterexample_offlineOptimalSchedule]; rfl

/-- Given first measurement $t_1 = 1$, the online filter selects second measurement $t_2 = 2$. -/
theorem counterexample_onlineNextTime_one (ω : CounterexampleSpace) :
    onlineNextTime counterexampleMeasure counterexampleObs counterexampleTarget 2 2 [1] ω =
      2 := by
  have hne : continuationsList 2 2 [1] ≠ [] := by rw [continuationsList_two_two_one]; simp
  rw [onlineNextTime_def, onlineOptimalExt_def]; simp only [hne, ↓reduceDIte]
  rw [listArgmin_eq_of_eq continuationsList_two_two_one hne (List.cons_ne_nil [2] []) _,
    listArgmin_singleton]; rfl

private lemma counterexample_onlinePolicyCostToGo_one (ω : CounterexampleSpace) :
    onlinePolicyCostToGo μ₀ y₀ z₀ 2 2 [1] ω = 0 := by
  have hne : nextCandidates 2 2 [1] ≠ [] := by
    rw [show nextCandidates 2 2 [1] = [2] by decide]; simp
  rw [onlinePolicyCostToGo_of_lt _ _ _ (by simp : ([1] : List ℕ).length < 2) hne ω,
    counterexample_onlineNextTime_one ω, show Finset.Ico (prevTime [1]) 2 = {1} by decide,
    Finset.sum_singleton, counterexample_filterErrorVar_of_mem (by simp), Pi.zero_apply, zero_add,
    show (fun ω' ↦ onlinePolicyCostToGo μ₀ y₀ z₀ 2 2
      ([1] ++ [onlineNextTime μ₀ y₀ z₀ 2 2 [1] ω']) ω') = 0 by
      ext ω'
      rw [counterexample_onlineNextTime_one ω', show ([1] ++ [2] : List ℕ) = [1, 2] from rfl,
        onlinePolicyCostToGo_of_le _ _ _ (by simp : 2 ≤ ([1, 2] : List ℕ).length) ω',
        show Finset.Icc (prevTime [1, 2]) 2 = {2} by decide, Finset.sum_singleton,
        counterexample_filterErrorVar_of_mem (by simp)], condExp_zero, Pi.zero_apply]

/-- Executing the online policy from `[]` incurs expected mean square error `1` identically. -/
theorem counterexample_onlinePolicyCostToGo (ω : CounterexampleSpace) :
    onlinePolicyCostToGo counterexampleMeasure counterexampleObs counterexampleTarget 2 2 [] ω =
      1 := by
  have hne : nextCandidates 2 2 [] ≠ [] := by
    rw [show nextCandidates 2 2 [] = [0, 1] by decide]; simp
  rw [onlinePolicyCostToGo_of_lt _ _ _ (by simp : ([] : List ℕ).length < 2) hne ω,
    counterexample_onlineNextTime_nil ω, show Finset.Ico (prevTime []) 1 = {0} by decide,
    Finset.sum_singleton, counterexample_filterErrorVar_zero_nil ω,
    show (fun ω' ↦ onlinePolicyCostToGo μ₀ y₀ z₀ 2 2
      ([] ++ [onlineNextTime μ₀ y₀ z₀ 2 2 [] ω']) ω') = 0 by
      ext ω'; rw [counterexample_onlineNextTime_nil ω', List.nil_append,
        counterexample_onlinePolicyCostToGo_one ω', Pi.zero_apply],
    condExp_zero, Pi.zero_apply, add_zero]

/-- Stochastic-program branch cost at prefix `[0]` for candidate next time $s = 1$. -/
theorem counterexample_spBranchCost_zero_one :
    spBranchCost counterexampleMeasure counterexampleObs counterexampleTarget 2 2 [0] 1
      =ᵐ[counterexampleMeasure] fun ω ↦ if ω.1 then 0 else 12 := by
  have hcost01 : spCostToGo μ₀ y₀ z₀ 2 2 [0, 1] =ᵐ[μ₀] fun ω ↦ if ω.1 then (0 : ℝ) else 12 := by
    filter_upwards [counterexample_filterErrorVar_two_01] with ω h2
    rw [spCostToGo_of_le _ _ _ (by simp : 2 ≤ ([0, 1] : List ℕ).length) ω,
      show Finset.Icc (prevTime [0, 1]) 2 = {1, 2} by decide]
    simp [counterexample_filterErrorVar_of_mem (t := 1) (ts := [0, 1]) (by simp), h2]
  have hm₀ : obsSigma y₀ [0] ≤ Prod.instMeasurableSpace :=
    obsSigma_le fun s _ ↦ measurable_counterexampleObs s
  have hce : μ₀[spCostToGo μ₀ y₀ z₀ 2 2 [0, 1] | obsSigma y₀ [0]] =ᵐ[μ₀]
      fun ω ↦ if ω.1 then (0 : ℝ) else 12 := by
    refine (condExp_congr_ae hcost01).trans ?_
    rw [condExp_of_stronglyMeasurable hm₀
      (stronglyMeasurable_bool_obsSigma (by simp) fun b ↦ if b then 0 else 12)
      (integrable_bool_counterexample fun b ↦ if b then 0 else 12)]
  filter_upwards [hce] with ω hω
  rw [spBranchCost_def, show Finset.Ico (prevTime [0]) 1 = {0} by decide, Finset.sum_singleton,
    counterexample_filterErrorVar_of_mem (by simp), Pi.zero_apply, zero_add]; exact hω

/-- Stochastic-program branch cost at prefix `[0]` for candidate next time $s = 2$. -/
theorem counterexample_spBranchCost_zero_two :
    spBranchCost counterexampleMeasure counterexampleObs counterexampleTarget 2 2 [0] 2
      =ᵐ[counterexampleMeasure] fun ω ↦ if ω.1 then 12 else 0 := by
  have hcost02 : spCostToGo μ₀ y₀ z₀ 2 2 [0, 2] = 0 := by
    ext ω; rw [spCostToGo_of_le _ _ _ (by simp : 2 ≤ ([0, 2] : List ℕ).length) ω,
      show Finset.Icc (prevTime [0, 2]) 2 = {2} by decide, Finset.sum_singleton,
      counterexample_filterErrorVar_of_mem (by simp)]
  filter_upwards [counterexample_filterErrorVar_one_0] with ω h1
  rw [spBranchCost_def, show [0] ++ [2] = [0, 2] from rfl, hcost02, condExp_zero, Pi.zero_apply,
    add_zero, show Finset.Ico (prevTime [0]) 2 = {0, 1} by decide]
  simp [counterexample_filterErrorVar_of_mem (t := 0) (ts := [0]) (by simp), h1]

/-- After observing $y(0)$, the stochastic program selects $t_2 = 1$ if $y(0) = 1$ and $t_2 = 2$
otherwise almost everywhere. -/
theorem counterexample_spNextTime_zero_ae :
    ∀ᵐ ω ∂counterexampleMeasure,
      spNextTime counterexampleMeasure counterexampleObs counterexampleTarget 2 2 [0] ω =
        if counterexampleObs 0 ω = 1 then 1 else 2 := by
  have hcand : nextCandidates 2 2 [0] = [1, 2] := by decide
  have hne : nextCandidates 2 2 [0] ≠ [] := by rw [hcand]; simp
  filter_upwards [counterexample_spBranchCost_zero_one, counterexample_spBranchCost_zero_two]
    with ⟨b, p⟩ hb1 hb2
  rw [spNextTime_def]; simp only [show ¬(2 ≤ ([0] : List ℕ).length) by simp, ↓reduceIte, hne,
    ↓reduceDIte, listArgmin_eq_of_eq hcand hne (List.cons_ne_nil 1 [2]) _,
    listArgmin_cons_of_ne_nil 1 (List.cons_ne_nil 2 []) _]
  rw [listArgmin_singleton, hb1, hb2, counterexampleObs_zero]; cases b <;> norm_num

/-- At prefix `[0]`, the stochastic-program cost-to-go vanishes almost everywhere. -/
theorem counterexample_spCostToGo_zero_ae :
    spCostToGo counterexampleMeasure counterexampleObs counterexampleTarget 2 2 [0]
      =ᵐ[counterexampleMeasure] 0 := by
  have hne : nextCandidates 2 2 [0] ≠ [] := by
    rw [show nextCandidates 2 2 [0] = [1, 2] by decide]; simp
  filter_upwards [counterexample_spNextTime_zero_ae, counterexample_spBranchCost_zero_one,
    counterexample_spBranchCost_zero_two] with ⟨b, p⟩ hnext hb1 hb2
  rw [spCostToGo_eq_spBranchCost _ _ _ (by simp : ([0] : List ℕ).length < 2) hne (b, p), hnext,
    counterexampleObs_zero]
  cases b <;> norm_num at hb1 hb2 ⊢ <;> assumption

private lemma counterexample_spBranchCost_nil_zero (ω : CounterexampleSpace) :
    spBranchCost μ₀ y₀ z₀ 2 2 [] 0 ω = 0 := by
  rw [spBranchCost_def, show Finset.Ico (prevTime []) 0 = ∅ by decide, Finset.sum_empty, zero_add,
    List.nil_append, obsSigma_nil, condExp_bot]
  change ∫ ω', spCostToGo μ₀ y₀ z₀ 2 2 [0] ω' ∂μ₀ = 0
  rw [integral_congr_ae counterexample_spCostToGo_zero_ae]; simp

private lemma counterexample_spBranchCost_nil_one (ω : CounterexampleSpace) :
    spBranchCost μ₀ y₀ z₀ 2 2 [] 1 ω = 1 := by
  have hcost1 : spCostToGo μ₀ y₀ z₀ 2 2 [1] = 0 := by
    ext ω'; have hcand : nextCandidates 2 2 [1] = [2] := by decide
    have hne : nextCandidates 2 2 [1] ≠ [] := by rw [hcand]; simp
    have hcost12 : spCostToGo μ₀ y₀ z₀ 2 2 [1, 2] = 0 := by
      ext ω''; rw [spCostToGo_of_le _ _ _ (by simp : 2 ≤ ([1, 2] : List ℕ).length) ω'',
        show Finset.Icc (prevTime [1, 2]) 2 = {2} by decide, Finset.sum_singleton,
        counterexample_filterErrorVar_of_mem (by simp)]
    rw [spCostToGo_of_lt _ _ _ (by simp : ([1] : List ℕ).length < 2) hne ω',
      listArgmin_eq_of_eq hcand hne (List.cons_ne_nil 2 []) _, listArgmin_singleton,
      spBranchCost_def, show [1] ++ [2] = [1, 2] from rfl, hcost12, condExp_zero, Pi.zero_apply,
      add_zero, show Finset.Ico (prevTime [1]) 2 = {1} by decide, Finset.sum_singleton,
      counterexample_filterErrorVar_of_mem (by simp), Pi.zero_apply]
  rw [spBranchCost_def, show Finset.Ico (prevTime []) 1 = {0} by decide, Finset.sum_singleton,
    counterexample_filterErrorVar_zero_nil ω, List.nil_append, hcost1, condExp_zero,
    Pi.zero_apply, add_zero]

/-- At $j = 0$, the stochastic program selects first measurement time $t_1 = 0$ identically. -/
theorem counterexample_spNextTime_nil (ω : CounterexampleSpace) :
    spNextTime counterexampleMeasure counterexampleObs counterexampleTarget 2 2 [] ω = 0 := by
  have hcand : nextCandidates 2 2 [] = [0, 1] := by decide
  have hne : nextCandidates 2 2 [] ≠ [] := by rw [hcand]; simp
  rw [spNextTime_def]; simp only [show ¬(2 ≤ ([] : List ℕ).length) by simp, ↓reduceIte, hne,
    ↓reduceDIte, listArgmin_eq_of_eq hcand hne (List.cons_ne_nil 0 [1]) _,
    listArgmin_cons_of_ne_nil 0 (List.cons_ne_nil 1 []) _]
  rw [listArgmin_singleton, counterexample_spBranchCost_nil_zero ω,
    counterexample_spBranchCost_nil_one ω]; norm_num

/-- At $j = 0$, the stochastic program achieves expected mean square error `0` identically. -/
theorem counterexample_spCostToGo (ω : CounterexampleSpace) :
    spCostToGo counterexampleMeasure counterexampleObs counterexampleTarget 2 2 [] ω = 0 := by
  have hne : nextCandidates 2 2 [] ≠ [] := by
    rw [show nextCandidates 2 2 [] = [0, 1] by decide]; simp
  rw [spCostToGo_eq_spBranchCost _ _ _ (by simp : ([] : List ℕ).length < 2) hne ω,
    counterexample_spNextTime_nil ω, counterexample_spBranchCost_nil_zero ω]

/-- Strict separation between the multistage stochastic program filter and both the online and
offline intermittent filters: $V_0(\emptyset; \emptyset) = 0 < 1 = F_0(\emptyset; \emptyset) =
J_0(\emptyset; \emptyset)$. -/
theorem counterexample_strict_separation (ω : CounterexampleSpace) :
    spCostToGo counterexampleMeasure counterexampleObs counterexampleTarget 2 2 [] ω = 0 ∧
      onlinePolicyCostToGo counterexampleMeasure counterexampleObs
        counterexampleTarget 2 2 [] ω = 1 ∧
      offlineOptimalValue counterexampleMeasure counterexampleObs
        counterexampleTarget 2 2 = 1 ∧
      spCostToGo counterexampleMeasure counterexampleObs counterexampleTarget 2 2 [] ω <
        onlinePolicyCostToGo counterexampleMeasure counterexampleObs
          counterexampleTarget 2 2 [] ω := by
  rw [counterexample_spCostToGo ω, counterexample_onlinePolicyCostToGo ω,
    counterexample_offlineOptimalValue]; norm_num

end Papers.arxiv_2204_06265
