module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin R. Ellis-Mohr, Max Hartman, Lav R.
   Varshney, "Energy-Aware Routing to Large Reasoning Models", arXiv:2601.00823 (v2),
   https://arxiv.org/abs/2601.00823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00823.BatteryDynamics
public import Papers.arxiv_2601_00823.RoutingModel
public import PaperLib.Probability.FunctionalLimit.Donsker
public import TauCeti.Probability.Distributions.CompoundPoisson.Moments
public import TauCeti.Probability.Distributions.CompoundPoisson.RandomSum
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Independence.InfinitePi

/-!
# Ergodic Arrivals, Compound Poisson Consumption, and Myopic Battery Random Walk

Formalization of Section 3.1–3.3 (`general.tex`) and Appendix A Lemma 2
(`appendix.tex`, `\label{lem:myopicexpenditurevariance}`) of Austin R. Ellis-Mohr,
Max Hartman, and Lav R. Varshney, *Energy-Aware Routing to Large Reasoning Models*
(`arXiv:2601.00823v2`).

## Main declarations

- `ErgodicArrivalModel`, `myopicDrift`, `myopicVariance`: stationary arrival and harvesting
  parameters ($\overline{K}$, $\overline{R}$, $\sigma_R^2$, $\mathbb{E}[E_{\mathrm{LB}}(X)]$,
  $\mathbb{E}[E_{\mathrm{LB}}(X)^2]$), myopic battery drift $\mu_{B_{\mathrm{my}}}$, per-step
  variance $\sigma_{B_{\mathrm{my}}}^2$, and deficit/surplus/critical operating regimes.
- `compoundSum`, `hasLaw_compoundSum`, `integral_compoundPoisson`, `variance_compoundPoisson`,
  `variance_compoundPoisson_eq_total_variance`: compound Poisson per-slot energy lower bound
  $\overline{C}_{\mathrm{LB}} = \overline{K}\,\mathbb{E}[E_{\mathrm{LB}}(X)]$ and variance
  $\overline{K}\,\mathbb{E}[E_{\mathrm{LB}}(X)^2]$.
- `hasLaw_sum_compoundPoisson`, `variance_sum_compoundPoisson`: Appendix A Lemma 2
  (`\label{lem:myopicexpenditurevariance}`) establishing
  $\mathrm{Var}(\sum_{t=0}^{T-1} C_t^{\mathrm{my}}) =
  \overline{K} T\,\mathbb{E}[E_{\mathrm{LB}}(X)^2]$.
- `integral_uncontrolledBattery_myopic`, `variance_uncontrolledBattery_myopic`: exact mean
  $T\,\mu_{B_{\mathrm{my}}}$ and variance $T\,\sigma_{B_{\mathrm{my}}}^2$ of the uncontrolled
  myopic battery random walk.
- `tendsto_myopicBatteryWalk_wienerMeasure`, `tendsto_myopicBatteryWalk_stdWienerMeasure`:
  Donsker functional central limit convergence (`\eqref{eq:donsker}`) of the centered rescaled
  myopic battery walk to Wiener measure and standard Brownian motion.
- `policyDrift`, `policyDrift_le_myopicDrift`, `policyDrift_lt_myopicDrift`, `meanVarianceRatio`,
  `perTaskTotalOverhead`, `perTaskTotalOverhead_nonneg`, `effectiveSlack_feasible_dispatch_mem`:
  routing-error and dispatcher self-energy drift shift, relative mean–variance ratio $\kappa$,
  and latency overhead contraction.
- `exists_ergodic_myopic_walk_witness`: concrete multi-slot stochastic witness in the critical
  regime ($\mu_{B_{\mathrm{my}}} = 0$, $\sigma_{B_{\mathrm{my}}}^2 > 0$).

## Source correspondence

- `general.tex`:
  - §3.1 (`\label{ass:stationary}`, lines 6–40): `ErgodicArrivalModel`, `integral_compoundPoisson`.
  - §3.2.1 (lines 61–96): `myopicDrift`, `myopicVariance`,
    `integral_uncontrolledBattery_myopic`, `variance_uncontrolledBattery_myopic`.
  - §3.2.2 (`\eqref{eq:donsker}`, lines 98–142): `tendsto_myopicBatteryWalk_wienerMeasure`,
    `tendsto_myopicBatteryWalk_stdWienerMeasure`, `IsDeficitRegime`, `IsSurplusRegime`,
    `IsCriticalRegime`.
  - §3.3 (lines 144–164): `policyDrift`, `policyDrift_le_myopicDrift`, `meanVarianceRatio`,
    `perTaskTotalOverhead`, `effectiveSlack_feasible_dispatch_mem`.
- `appendix.tex`:
  - Appendix A Lemma 2 (`\label{lem:myopicexpenditurevariance}`, lines 103–131):
    `variance_compoundPoisson`, `hasLaw_sum_compoundPoisson`, `variance_sum_compoundPoisson`.
-/

@[expose] public section

namespace Papers.arxiv_2601_00823

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Ergodic arrival parameters, drift, variance, and operating regimes -/

section ErgodicModel

/-- Drift $\mu_{B_{\mathrm{my}}} = \overline{R} - \overline{K}\,\mathbb{E}[E_{\mathrm{LB}}(X)]$
of the uncontrolled myopic battery random walk. -/
def myopicDrift (Rbar Kbar meanE : ℝ) : ℝ := Rbar - Kbar * meanE

lemma myopicDrift_def (Rbar Kbar meanE : ℝ) :
    myopicDrift Rbar Kbar meanE = Rbar - Kbar * meanE := rfl

@[simp, grind =]
lemma myopicDrift_zero_rate (Rbar meanE : ℝ) :
    myopicDrift Rbar 0 meanE = Rbar := by simp [myopicDrift]

/-- Per-step variance
$\sigma_{B_{\mathrm{my}}}^2 = \sigma_R^2 + \overline{K}\,\mathbb{E}[E_{\mathrm{LB}}(X)^2]$
of the uncontrolled myopic battery random walk. -/
def myopicVariance (σR2 Kbar secondMomE : ℝ) : ℝ := σR2 + Kbar * secondMomE

lemma myopicVariance_def (σR2 Kbar secondMomE : ℝ) :
    myopicVariance σR2 Kbar secondMomE = σR2 + Kbar * secondMomE := rfl

@[simp, grind =]
lemma myopicVariance_zero_rate (σR2 secondMomE : ℝ) :
    myopicVariance σR2 0 secondMomE = σR2 := by simp [myopicVariance]

/-- Nonnegativity of `myopicVariance` under nonnegative inputs. -/
theorem myopicVariance_nonneg {σR2 Kbar secondMomE : ℝ}
    (hσ : 0 ≤ σR2) (hK : 0 ≤ Kbar) (hE : 0 ≤ secondMomE) :
    0 ≤ myopicVariance σR2 Kbar secondMomE := by
  rw [myopicVariance_def]; positivity

/-- Strict positivity of `myopicVariance` when harvest variance is strictly positive. -/
theorem myopicVariance_pos_of_harvestVar_pos {σR2 Kbar secondMomE : ℝ}
    (hσ : 0 < σR2) (hK : 0 ≤ Kbar) (hE : 0 ≤ secondMomE) :
    0 < myopicVariance σR2 Kbar secondMomE := by
  rw [myopicVariance_def]; have := mul_nonneg hK hE; linarith

/-- Moment parameterization of the stationary ergodic arrival and harvesting model
(`Assumption \ref{ass:stationary}` in `general.tex`). -/
@[ext]
structure ErgodicArrivalModel where
  /-- Mean task arrival rate $\overline{K} \ge 0$ per slot. -/
  arrivalRate : ℝ≥0
  /-- Mean harvested energy $\overline{R} = \mathbb{E}[R_t]$ per slot. -/
  meanHarvest : ℝ
  /-- Harvested energy variance $\sigma_R^2 = \mathrm{Var}(R_t)$ per slot. -/
  harvestVar : ℝ
  harvestVar_nonneg : 0 ≤ harvestVar
  /-- First moment $\mathbb{E}[E_{\mathrm{LB}}(X)]$ of arrival-feasible task energy. -/
  meanTaskEnergy : ℝ
  /-- Second raw moment $\mathbb{E}[E_{\mathrm{LB}}(X)^2]$ of arrival-feasible task energy. -/
  secondMomentTaskEnergy : ℝ
  meanTaskEnergy_nonneg : 0 ≤ meanTaskEnergy
  meanTaskEnergy_sq_le_secondMoment : meanTaskEnergy ^ 2 ≤ secondMomentTaskEnergy

theorem ErgodicArrivalModel.secondMomentTaskEnergy_nonneg (m : ErgodicArrivalModel) :
    0 ≤ m.secondMomentTaskEnergy :=
  (sq_nonneg m.meanTaskEnergy).trans m.meanTaskEnergy_sq_le_secondMoment

/-- Expected arrival-feasible consumption rate
$\overline{C}_{\mathrm{LB}} = \overline{K}\,\mathbb{E}[E_{\mathrm{LB}}(X)]$. -/
def ErgodicArrivalModel.meanConsumptionRate (m : ErgodicArrivalModel) : ℝ :=
  (m.arrivalRate : ℝ) * m.meanTaskEnergy

/-- Variance $\mathrm{Var}(E_{\mathrm{LB}}(X))$ of arrival-feasible task energy. -/
def ErgodicArrivalModel.taskEnergyVar (m : ErgodicArrivalModel) : ℝ :=
  m.secondMomentTaskEnergy - m.meanTaskEnergy ^ 2

/-- Per-slot variance
$\mathrm{Var}(C_t^{\mathrm{my}}) = \overline{K}\,\mathbb{E}[E_{\mathrm{LB}}(X)^2]$
of lumped myopic energy consumption. -/
def ErgodicArrivalModel.consumptionVar (m : ErgodicArrivalModel) : ℝ :=
  (m.arrivalRate : ℝ) * m.secondMomentTaskEnergy

/-- Law-of-total-variance decomposition of per-slot consumption variance (`appendix.tex`
lines 128–129). -/
theorem ErgodicArrivalModel.consumptionVar_eq_decomp (m : ErgodicArrivalModel) :
    m.consumptionVar = (m.arrivalRate : ℝ) * (m.taskEnergyVar + m.meanTaskEnergy ^ 2) := by
  rw [consumptionVar, taskEnergyVar]; ring

/-- Myopic battery drift $\mu_{B_{\mathrm{my}}} = \overline{R} - \overline{C}_{\mathrm{LB}}$. -/
def ErgodicArrivalModel.drift (m : ErgodicArrivalModel) : ℝ :=
  myopicDrift m.meanHarvest m.arrivalRate m.meanTaskEnergy

/-- Myopic battery per-step variance $\sigma_{B_{\mathrm{my}}}^2$. -/
def ErgodicArrivalModel.variance (m : ErgodicArrivalModel) : ℝ :=
  myopicVariance m.harvestVar m.arrivalRate m.secondMomentTaskEnergy

theorem ErgodicArrivalModel.variance_nonneg (m : ErgodicArrivalModel) : 0 ≤ m.variance :=
  myopicVariance_nonneg m.harvestVar_nonneg m.arrivalRate.coe_nonneg
    m.secondMomentTaskEnergy_nonneg

/-- Persistent-deficit regime $\overline{C}_{\mathrm{LB}} > \overline{R}$. -/
def ErgodicArrivalModel.IsDeficitRegime (m : ErgodicArrivalModel) : Prop :=
  m.meanHarvest < m.meanConsumptionRate

/-- Persistent-surplus regime $\overline{C}_{\mathrm{LB}} < \overline{R}$. -/
def ErgodicArrivalModel.IsSurplusRegime (m : ErgodicArrivalModel) : Prop :=
  m.meanConsumptionRate < m.meanHarvest

/-- Critical balanced regime $\overline{C}_{\mathrm{LB}} = \overline{R}$. -/
def ErgodicArrivalModel.IsCriticalRegime (m : ErgodicArrivalModel) : Prop :=
  m.meanConsumptionRate = m.meanHarvest

theorem ErgodicArrivalModel.isDeficitRegime_iff_drift_neg (m : ErgodicArrivalModel) :
    m.IsDeficitRegime ↔ m.drift < 0 := by
  rw [IsDeficitRegime, drift, myopicDrift_def, meanConsumptionRate]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem ErgodicArrivalModel.isSurplusRegime_iff_drift_pos (m : ErgodicArrivalModel) :
    m.IsSurplusRegime ↔ 0 < m.drift := by
  rw [IsSurplusRegime, drift, myopicDrift_def, meanConsumptionRate]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem ErgodicArrivalModel.isCriticalRegime_iff_drift_zero (m : ErgodicArrivalModel) :
    m.IsCriticalRegime ↔ m.drift = 0 := by
  rw [IsCriticalRegime, drift, myopicDrift_def, meanConsumptionRate]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end ErgodicModel

/-! ### Compound Poisson consumption moments and Appendix A Lemma 2 -/

section CompoundPoissonConsumption

/-- Random compound sum $\sum_{k=0}^{K(\omega)-1} Y_k(\omega)$ over a random arrival count `K`. -/
def compoundSum {Ω : Type*} (K : Ω → ℕ) (Y : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (K ω), Y k ω

lemma compoundSum_def {Ω : Type*} (K : Ω → ℕ) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    compoundSum K Y ω = ∑ k ∈ Finset.range (K ω), Y k ω := rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- When `K` has law `poissonMeasure Kbar` and is independent of the i.i.d. sequence `Y`, the
random sum `compoundSum K Y` has law `compoundPoissonMeasure Kbar (P.map (Y 0))`. -/
theorem hasLaw_compoundSum {Kbar : ℝ≥0} {K : Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hK : HasLaw K (ProbabilityTheory.poissonMeasure Kbar) P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hY_meas : AEMeasurable (Y 0) P) (hKY : IndepFun K (fun ω k ↦ Y k ω) P) :
    HasLaw (compoundSum K Y) (compoundPoissonMeasure Kbar (P.map (Y 0))) P :=
  hY_indep.hasLaw_sum_range_compoundPoissonMeasure
    (fun k ↦ (hY_ident k).symm.hasLaw (hasLaw_map hY_meas)) hK hKY

private lemma memLp_id_map_of_memLp {X : Ω → ℝ} (hX : MemLp X 2 P) : MemLp id 2 (P.map X) :=
  (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr (by simpa using hX)

private lemma integrable_id_map_of_integrable {X : Ω → ℝ} (hX : Integrable X P) :
    Integrable id (P.map X) :=
  (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr (by simpa using hX)

private lemma memLp_of_hasLaw_id {X : Ω → ℝ} {μ : Measure ℝ}
    (hX : HasLaw X μ P) (hμ : MemLp id 2 μ) : MemLp X 2 P := by
  rw [← hX.map_eq] at hμ
  exact (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp (by simpa using hμ)

private lemma integrable_of_hasLaw_id {X : Ω → ℝ} {μ : Measure ℝ}
    (hX : HasLaw X μ P) (hμ : Integrable id μ) : Integrable X P := by
  rw [← hX.map_eq] at hμ
  exact (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mp (by simpa using hμ)

variable [IsProbabilityMeasure P]

/-- Square-integrability of `compoundSum K Y` when `Y 0` lies in `L²(P)`. -/
theorem memLp_compoundSum {Kbar : ℝ≥0} {K : Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hK : HasLaw K (ProbabilityTheory.poissonMeasure Kbar) P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hY_L2 : MemLp (Y 0) 2 P) (hKY : IndepFun K (fun ω k ↦ Y k ω) P) :
    MemLp (compoundSum K Y) 2 P := by
  have hprob : IsProbabilityMeasure (P.map (Y 0)) :=
    (hasLaw_map hY_L2.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  exact memLp_of_hasLaw_id (hasLaw_compoundSum hK hY_indep hY_ident hY_L2.aemeasurable hKY)
    (memLp_two_id_compoundPoissonMeasure (memLp_id_map_of_memLp hY_L2) Kbar)

/-- Expected per-slot compound Poisson consumption (`general.tex` lines 34–40):
$\mathbb{E}\bigl[\sum_{k=0}^{K-1} Y_k\bigr] = \overline{K}\,\mathbb{E}[Y_0]$. -/
theorem integral_compoundPoisson {Kbar : ℝ≥0} {K : Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hK : HasLaw K (ProbabilityTheory.poissonMeasure Kbar) P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hY_int : Integrable (Y 0) P) (hKY : IndepFun K (fun ω k ↦ Y k ω) P) :
    ∫ ω, ∑ k ∈ Finset.range (K ω), Y k ω ∂P = (Kbar : ℝ) * ∫ ω, Y 0 ω ∂P := by
  have hprob : IsProbabilityMeasure (P.map (Y 0)) :=
    (hasLaw_map hY_int.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  have hint := integral_of_hasLaw_compoundPoissonMeasure (integrable_id_map_of_integrable hY_int)
    (hasLaw_compoundSum hK hY_indep hY_ident hY_int.aemeasurable hKY)
  change ∫ ω, compoundSum K Y ω ∂P = (Kbar : ℝ) * ∫ x, id x ∂P.map (Y 0) at hint
  rwa [integral_map hY_int.aemeasurable aestronglyMeasurable_id] at hint

/-- Per-slot compound Poisson consumption variance (`general.tex` lines 84–85,
`appendix.tex` lines 103–131):
$\mathrm{Var}\bigl(\sum_{k=0}^{K-1} Y_k\bigr) = \overline{K}\,\mathbb{E}[Y_0^2]$. -/
theorem variance_compoundPoisson {Kbar : ℝ≥0} {K : Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hK : HasLaw K (ProbabilityTheory.poissonMeasure Kbar) P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hY_L2 : MemLp (Y 0) 2 P) (hKY : IndepFun K (fun ω k ↦ Y k ω) P) :
    Var[fun ω ↦ ∑ k ∈ Finset.range (K ω), Y k ω; P] = (Kbar : ℝ) * ∫ ω, (Y 0 ω) ^ 2 ∂P := by
  have hprob : IsProbabilityMeasure (P.map (Y 0)) :=
    (hasLaw_map hY_L2.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  have hvar := variance_of_hasLaw_compoundPoissonMeasure
    (hasLaw_compoundSum hK hY_indep hY_ident hY_L2.aemeasurable hKY)
  have hsq_meas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (P.map (Y 0)) := by fun_prop
  rwa [integral_map hY_L2.aemeasurable hsq_meas] at hvar

/-- Law-of-total-variance decomposition for `compoundSum` (`appendix.tex` lines 124–129):
$\mathrm{Var}\bigl(\sum_{k=0}^{K-1} Y_k\bigr) =
\overline{K}\,\mathrm{Var}(Y_0) + \overline{K}\,(\mathbb{E}[Y_0])^2$. -/
theorem variance_compoundPoisson_eq_total_variance {Kbar : ℝ≥0} {K : Ω → ℕ} {Y : ℕ → Ω → ℝ}
    (hK : HasLaw K (ProbabilityTheory.poissonMeasure Kbar) P)
    (hY_indep : iIndepFun Y P) (hY_ident : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hY_L2 : MemLp (Y 0) 2 P) (hKY : IndepFun K (fun ω k ↦ Y k ω) P) :
    Var[fun ω ↦ ∑ k ∈ Finset.range (K ω), Y k ω; P] =
      (Kbar : ℝ) * Var[Y 0; P] + (Kbar : ℝ) * (∫ ω, Y 0 ω ∂P) ^ 2 := by
  rw [variance_compoundPoisson hK hY_indep hY_ident hY_L2 hKY, variance_eq_sub hY_L2]
  simp only [Pi.pow_apply]; ring

/-- Multi-slot compound Poisson superposition (`appendix.tex` lines 110–126): when per-slot
consumptions $C_t = \sum_{k=0}^{K_t - 1} Y_{t,k}$ are mutually independent across $t \in [0, T)$,
their cumulative sum $\sum_{t=0}^{T-1} C_t$ has law
`compoundPoissonMeasure ((T : ℝ≥0) * Kbar) (P.map (Y 0 0))`. -/
theorem hasLaw_sum_compoundPoisson {Kbar : ℝ≥0} {K : ℕ → Ω → ℕ} {Y : ℕ → ℕ → Ω → ℝ}
    (hK : ∀ t, HasLaw (K t) (ProbabilityTheory.poissonMeasure Kbar) P)
    (hY_indep : ∀ t, iIndepFun (Y t) P)
    (hY_ident : ∀ t k, IdentDistrib (Y t k) (Y 0 0) P P)
    (hY_meas : AEMeasurable (Y 0 0) P)
    (hKY : ∀ t, IndepFun (K t) (fun ω k ↦ Y t k ω) P)
    (hC_indep : iIndepFun (fun t ω ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω) P) (T : ℕ) :
    HasLaw (fun ω ↦ ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range (K t ω), Y t k ω)
      (compoundPoissonMeasure ((T : ℝ≥0) * Kbar) (P.map (Y 0 0))) P := by
  have hprob : IsProbabilityMeasure (P.map (Y 0 0)) :=
    (hasLaw_map hY_meas).isProbabilityMeasure_iff.mp inferInstance
  let C : ℕ → Ω → ℝ := fun t ω ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω
  have hC_law : ∀ t, HasLaw (C t) (compoundPoissonMeasure Kbar (P.map (Y 0 0))) P := by
    intro t
    have hlaw_t := hasLaw_compoundSum (hK t) (hY_indep t)
      (fun k ↦ (hY_ident t k).trans (hY_ident t 0).symm)
      (hY_ident t 0).aemeasurable_fst (hKY t)
    rwa [(hY_ident t 0).map_eq] at hlaw_t
  induction T with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul,
      compoundPoissonMeasure_zero]
    exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  | succ T ih =>
    have hind_step : IndepFun (fun ω ↦ ∑ t ∈ Finset.range T, C t ω) (C T) P := by
      convert hC_indep.indepFun_finsetSum_of_notMem₀ (fun t ↦ (hC_law t).aemeasurable)
        Finset.notMem_range_self using 1
      ext ω; simp [C]
    have hadd := hind_step.hasLaw_add_compoundPoissonMeasure ih (hC_law T)
    have hrate : (T : ℝ≥0) * Kbar + Kbar = ((T + 1 : ℕ) : ℝ≥0) * Kbar := by push_cast; ring
    rw [hrate] at hadd
    refine (hasLaw_congr (Filter.Eventually.of_forall fun ω ↦ ?_)).mp hadd
    simp only [Pi.add_apply, Finset.sum_range_succ, C]

/-- **Appendix A Lemma 2 (`\label{lem:myopicexpenditurevariance}`, `appendix.tex` lines 103–108)**:
Under i.i.d. Poisson($\overline{K}$) arrivals and i.i.d. task energies with finite second moment,
the variance of cumulative myopic consumption over $T$ slots is
$\mathrm{Var}\bigl(\sum_{t=0}^{T-1} C_t^{\mathrm{my}}\bigr) =
\overline{K} T\,\mathbb{E}[E_{\mathrm{LB}}(X)^2]$. -/
theorem variance_sum_compoundPoisson {Kbar : ℝ≥0} {K : ℕ → Ω → ℕ} {Y : ℕ → ℕ → Ω → ℝ}
    (hK : ∀ t, HasLaw (K t) (ProbabilityTheory.poissonMeasure Kbar) P)
    (hY_indep : ∀ t, iIndepFun (Y t) P)
    (hY_ident : ∀ t k, IdentDistrib (Y t k) (Y 0 0) P P)
    (hY_L2 : MemLp (Y 0 0) 2 P)
    (hKY : ∀ t, IndepFun (K t) (fun ω k ↦ Y t k ω) P)
    (hC_indep : iIndepFun (fun t ω ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω) P) (T : ℕ) :
    Var[fun ω ↦ ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range (K t ω), Y t k ω; P] =
      (Kbar : ℝ) * (T : ℝ) * ∫ ω, (Y 0 0 ω) ^ 2 ∂P := by
  let C : ℕ → Ω → ℝ := fun t ω ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω
  have hC_L2 : ∀ t, MemLp (C t) 2 P := fun t ↦
    memLp_compoundSum (hK t) (hY_indep t) (fun k ↦ (hY_ident t k).trans (hY_ident t 0).symm)
      ((hY_ident t 0).memLp_iff.mpr hY_L2) (hKY t)
  have hsum_eq : (fun ω ↦ ∑ t ∈ Finset.range T, C t ω) = ∑ t ∈ Finset.range T, C t := by
    ext ω; simp
  rw [hsum_eq, IndepFun.variance_sum (fun t _ ↦ hC_L2 t)
    (fun i _ j _ hij ↦ hC_indep.indepFun hij)]
  have hterm : ∀ t ∈ Finset.range T, Var[C t; P] = (Kbar : ℝ) * ∫ ω, (Y 0 0 ω) ^ 2 ∂P := by
    intro t _
    have hv := variance_compoundPoisson (hK t) (hY_indep t)
      (fun k ↦ (hY_ident t k).trans (hY_ident t 0).symm)
      ((hY_ident t 0).memLp_iff.mpr hY_L2) (hKY t)
    rw [hv]; congr 1
    exact ((hY_ident t 0).comp (measurable_id.pow_const 2)).integral_eq
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end CompoundPoissonConsumption

/-! ### Myopic battery random walk drift, variance, and Donsker diffusion limit -/

section MyopicBatteryWalk

/-- Grid-node identity connecting `donskerWalk T` of centered myopic increments to the centered
rescaled uncontrolled battery trajectory `(B_k - μ k) / √T` (`\eqref{eq:donsker}`). -/
theorem donskerWalk_myopic_node {Ω : Type*} {T k : ℕ} (hT : 1 ≤ T)
    (hmem : (k : ℝ) / T ∈ Set.Icc (0 : ℝ) 1) (R C : ℕ → Ω → ℝ) (μ : ℝ) (ω : Ω) :
    donskerWalk T (fun t ω' ↦ (R t ω' - C t ω') - μ) ω ⟨(k : ℝ) / T, hmem⟩ =
      (uncontrolledBattery 0 (fun t ↦ R t ω) (fun t ↦ C t ω) k - μ * (k : ℝ)) / √(T : ℝ) := by
  rw [donskerWalk_node hT, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, uncontrolledBattery_eq_add_sum, zero_add, div_eq_inv_mul]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_sum_range_of_integrable {f : ℕ → Ω → ℝ}
    (hf : ∀ t, Integrable (f t) P) (T : ℕ) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range T, f t ω) P := by
  induction T with
  | zero => simp
  | succ T ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hf T)

/-- Expected uncontrolled myopic battery trajectory at horizon `T` (`general.tex` lines 70–80,
90–92): $\mathbb{E}[B_T^{\mathrm{my}}] = T\,\mu_{B_{\mathrm{my}}}$. -/
theorem integral_uncontrolledBattery_myopic {Kbar : ℝ≥0} {Rbar meanE : ℝ}
    {R : ℕ → Ω → ℝ} {K : ℕ → Ω → ℕ} {Y : ℕ → ℕ → Ω → ℝ}
    (hR_ident : ∀ t, IdentDistrib (R t) (R 0) P P)
    (hR_int : Integrable (R 0) P)
    (hR_mean : ∫ ω, R 0 ω ∂P = Rbar)
    (hK : ∀ t, HasLaw (K t) (ProbabilityTheory.poissonMeasure Kbar) P)
    (hY_indep : ∀ t, iIndepFun (Y t) P)
    (hY_ident : ∀ t k, IdentDistrib (Y t k) (Y 0 0) P P)
    (hY_int : Integrable (Y 0 0) P)
    (hKY : ∀ t, IndepFun (K t) (fun ω k ↦ Y t k ω) P)
    (hY_mean : ∫ ω, Y 0 0 ω ∂P = meanE) (T : ℕ) :
    ∫ ω, uncontrolledBattery 0 (fun t ↦ R t ω)
        (fun t ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω) T ∂P =
      (T : ℝ) * myopicDrift Rbar Kbar meanE := by
  let C : ℕ → Ω → ℝ := fun t ω ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω
  have hR_int_t : ∀ t, Integrable (R t) P := fun t ↦ (hR_ident t).integrable_iff.mpr hR_int
  have hC_int_t : ∀ t, Integrable (C t) P := by
    intro t
    have hY0_t : Integrable (Y t 0) P := (hY_ident t 0).integrable_iff.mpr hY_int
    have hprob : IsProbabilityMeasure (P.map (Y t 0)) :=
      (hasLaw_map hY0_t.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
    exact integrable_of_hasLaw_id
      (hasLaw_compoundSum (hK t) (hY_indep t)
        (fun k ↦ (hY_ident t k).trans (hY_ident t 0).symm) hY0_t.aemeasurable (hKY t))
      (integrable_id_compoundPoissonMeasure (integrable_id_map_of_integrable hY0_t) Kbar)
  have hbat : (fun ω ↦ uncontrolledBattery 0 (fun t ↦ R t ω) (fun t ↦ C t ω) T) =
      fun ω ↦ ∑ t ∈ Finset.range T, R t ω - ∑ t ∈ Finset.range T, C t ω := by
    ext ω; rw [uncontrolledBattery_eq_add_sub_sum, zero_add]
  rw [hbat, integral_sub (integrable_sum_range_of_integrable hR_int_t T)
    (integrable_sum_range_of_integrable hC_int_t T),
    integral_finsetSum _ fun t _ ↦ hR_int_t t, integral_finsetSum _ fun t _ ↦ hC_int_t t]
  have hR_sum : ∑ t ∈ Finset.range T, ∫ ω, R t ω ∂P = (T : ℝ) * Rbar := by
    rw [Finset.sum_congr rfl fun t _ ↦ (hR_ident t).integral_eq.trans hR_mean,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hC_sum : ∑ t ∈ Finset.range T, ∫ ω, C t ω ∂P = (T : ℝ) * ((Kbar : ℝ) * meanE) := by
    have ht : ∀ t ∈ Finset.range T, ∫ ω, C t ω ∂P = (Kbar : ℝ) * meanE := fun t _ ↦ by
      rw [integral_compoundPoisson (hK t) (hY_indep t)
        (fun k ↦ (hY_ident t k).trans (hY_ident t 0).symm)
        ((hY_ident t 0).integrable_iff.mpr hY_int) (hKY t), (hY_ident t 0).integral_eq, hY_mean]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hR_sum, hC_sum, myopicDrift_def]; ring

/-- Variance of the uncontrolled myopic battery trajectory at horizon `T` (`general.tex` lines
72–75, 81–96): $\mathrm{Var}(B_T^{\mathrm{my}}) = T\,\sigma_{B_{\mathrm{my}}}^2$. -/
theorem variance_uncontrolledBattery_myopic {Kbar : ℝ≥0} {σR2 secondMomE : ℝ}
    {R : ℕ → Ω → ℝ} {K : ℕ → Ω → ℕ} {Y : ℕ → ℕ → Ω → ℝ}
    (hR_indep : iIndepFun R P)
    (hR_ident : ∀ t, IdentDistrib (R t) (R 0) P P)
    (hR_L2 : MemLp (R 0) 2 P)
    (hR_var : Var[R 0; P] = σR2)
    (hK : ∀ t, HasLaw (K t) (ProbabilityTheory.poissonMeasure Kbar) P)
    (hY_indep : ∀ t, iIndepFun (Y t) P)
    (hY_ident : ∀ t k, IdentDistrib (Y t k) (Y 0 0) P P)
    (hY_L2 : MemLp (Y 0 0) 2 P)
    (hKY : ∀ t, IndepFun (K t) (fun ω k ↦ Y t k ω) P)
    (hY_secondMom : ∫ ω, (Y 0 0 ω) ^ 2 ∂P = secondMomE)
    (hC_indep : iIndepFun (fun t ω ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω) P)
    (hRC_indep : IndepFun (fun ω t ↦ R t ω)
      (fun ω t ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω) P) (T : ℕ) :
    Var[fun ω ↦ uncontrolledBattery 0 (fun t ↦ R t ω)
        (fun t ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω) T; P] =
      (T : ℝ) * myopicVariance σR2 Kbar secondMomE := by
  let C : ℕ → Ω → ℝ := fun t ω ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω
  have hR_L2_t : ∀ t, MemLp (R t) 2 P := fun t ↦ (hR_ident t).memLp_iff.mpr hR_L2
  have hC_L2_t : ∀ t, MemLp (C t) 2 P := fun t ↦
    memLp_compoundSum (hK t) (hY_indep t) (fun k ↦ (hY_ident t k).trans (hY_ident t 0).symm)
      ((hY_ident t 0).memLp_iff.mpr hY_L2) (hKY t)
  have hSR_L2 : MemLp (fun ω ↦ ∑ t ∈ Finset.range T, R t ω) 2 P := by
    convert memLp_finsetSum' (Finset.range T) fun t _ ↦ hR_L2_t t using 1; ext ω; simp
  have hSC_L2 : MemLp (fun ω ↦ ∑ t ∈ Finset.range T, C t ω) 2 P := by
    convert memLp_finsetSum' (Finset.range T) fun t _ ↦ hC_L2_t t using 1; ext ω; simp
  have hsum_meas : Measurable (fun z : ℕ → ℝ ↦ ∑ t ∈ Finset.range T, z t) :=
    Finset.measurable_sum (Finset.range T) fun t _ ↦ measurable_pi_apply t
  have hbat : (fun ω ↦ uncontrolledBattery 0 (fun t ↦ R t ω) (fun t ↦ C t ω) T) =
      fun ω ↦ (∑ t ∈ Finset.range T, R t ω) +
        (-fun ω' ↦ ∑ t ∈ Finset.range T, C t ω') ω := by
    ext ω; rw [uncontrolledBattery_eq_add_sub_sum, zero_add, Pi.neg_apply, sub_eq_add_neg]
  rw [hbat, ((hRC_indep.comp hsum_meas hsum_meas).neg_right).variance_fun_add hSR_L2 hSC_L2.neg,
    variance_neg]
  have hSR_var : Var[fun ω ↦ ∑ t ∈ Finset.range T, R t ω; P] = (T : ℝ) * σR2 := by
    have hsum_eq : (fun ω ↦ ∑ t ∈ Finset.range T, R t ω) = ∑ t ∈ Finset.range T, R t := by
      ext ω; simp
    rw [hsum_eq, IndepFun.variance_sum (fun t _ ↦ hR_L2_t t)
      (fun i _ j _ hij ↦ hR_indep.indepFun hij),
      Finset.sum_congr rfl fun t _ ↦ (hR_ident t).variance_eq.trans hR_var,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hSC_var : Var[fun ω ↦ ∑ t ∈ Finset.range T, C t ω; P] =
      (T : ℝ) * ((Kbar : ℝ) * secondMomE) := by
    rw [variance_sum_compoundPoisson hK hY_indep hY_ident hY_L2 hKY hC_indep T, hY_secondMom]
    ring
  rw [hSR_var, hSC_var, myopicVariance_def]; ring

/-- **Donsker diffusion approximation (`\eqref{eq:donsker}`, `general.tex` lines 98–104)**:
For i.i.d. square-integrable myopic battery increments $Z_t = R_t - C_t^{\mathrm{my}}$ with mean
$\mu = \mathbb{E}[Z_0]$ and variance $v = \mathrm{Var}(Z_0)$, the centered polygonal
walks `donskerWalk T (fun t ω ↦ (R t ω - C t ω) - μ)` converge weakly in
`ProbabilityMeasure C(unitInterval, ℝ)` to `wienerMeasure v`. -/
theorem tendsto_myopicBatteryWalk_wienerMeasure
    {R C : ℕ → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hZ_indep : iIndepFun (fun t ω ↦ R t ω - C t ω) P)
    (hZ_ident : ∀ t, IdentDistrib (fun ω ↦ R t ω - C t ω) (fun ω ↦ R 0 ω - C 0 ω) P P)
    (hZ_L2 : MemLp (fun ω ↦ R 0 ω - C 0 ω) 2 P)
    (hZ_mean : ∫ ω, (R 0 ω - C 0 ω) ∂P = μ)
    (hZ_var : Var[fun ω ↦ R 0 ω - C 0 ω; P] = v) :
    Tendsto (β := ProbabilityMeasure C(unitInterval, ℝ))
      (fun T : ℕ ↦ ⟨P.map (donskerWalk T (fun t ω ↦ (R t ω - C t ω) - μ)), inferInstance⟩)
      atTop (𝓝 (wienerMeasure v)) := by
  have hrew : (fun t ω ↦ (R t ω - C t ω) - μ) =
      fun t ω ↦ (R t ω - C t ω) - P[fun ω' ↦ R 0 ω' - C 0 ω'] := by
    ext t ω; rw [hZ_mean]
  rw [hrew]
  exact tendsto_donskerWalk_sub_mean_of_variance hZ_indep hZ_ident hZ_L2 hZ_var

/-- Standardized Donsker diffusion approximation (`\eqref{eq:donsker}`): dividing the centered
myopic battery walk by $\sigma > 0$ where $\sigma^2 = \mathrm{Var}(R_0 - C_0^{\mathrm{my}})$
yields weak convergence to `stdWienerMeasure` (`wienerMeasure 1`). -/
theorem tendsto_myopicBatteryWalk_stdWienerMeasure
    {R C : ℕ → Ω → ℝ} {μ σ : ℝ}
    (hσ : 0 < σ)
    (hZ_indep : iIndepFun (fun t ω ↦ R t ω - C t ω) P)
    (hZ_ident : ∀ t, IdentDistrib (fun ω ↦ R t ω - C t ω) (fun ω ↦ R 0 ω - C 0 ω) P P)
    (hZ_L2 : MemLp (fun ω ↦ R 0 ω - C 0 ω) 2 P)
    (hZ_mean : ∫ ω, (R 0 ω - C 0 ω) ∂P = μ)
    (hZ_var : Var[fun ω ↦ R 0 ω - C 0 ω; P] = σ ^ 2) :
    Tendsto (β := ProbabilityMeasure C(unitInterval, ℝ))
      (fun T : ℕ ↦
        ⟨P.map (donskerWalk T (fun t ω ↦ ((R t ω - C t ω) - μ) / σ)), inferInstance⟩)
      atTop (𝓝 stdWienerMeasure) := by
  let W : ℕ → Ω → ℝ := fun t ω ↦ σ⁻¹ * ((R t ω - C t ω) - μ)
  have hW_eq : (fun t ω ↦ ((R t ω - C t ω) - μ) / σ) = W := by
    ext t ω; simp [W, div_eq_inv_mul]
  rw [hW_eq]
  have hW_indep : iIndepFun W P :=
    hZ_indep.comp (fun _ x ↦ σ⁻¹ * (x - μ)) fun _ ↦ (measurable_sub_const μ).const_mul σ⁻¹
  have hW_ident : ∀ t, IdentDistrib (W t) (W 0) P P := fun t ↦
    (hZ_ident t).comp ((measurable_sub_const μ).const_mul σ⁻¹)
  have hW_L2 : MemLp (W 0) 2 P := (hZ_L2.sub (memLp_const μ)).const_mul σ⁻¹
  have hW_mean : P[W 0] = 0 := by
    dsimp only [W]
    rw [integral_const_mul, integral_sub (hZ_L2.integrable one_le_two) (integrable_const μ),
      integral_const, probReal_univ, one_smul, hZ_mean, sub_self, mul_zero]
  have hW_var : Var[W 0; P] = (1 : ℝ≥0) := by
    dsimp only [W]
    rw [variance_const_mul, variance_sub_const hZ_L2.aestronglyMeasurable, hZ_var]
    have hne : σ ≠ 0 := hσ.ne'
    push_cast; field_simp
  exact tendsto_donskerWalk_wienerMeasure hW_indep hW_ident hW_L2 hW_mean hW_var

end MyopicBatteryWalk

/-! ### Routing-error drift shift, mean-variance ratio, and overhead (`general.tex` §3.3) -/

section RoutingErrorAndOverhead

/-- Policy battery drift
$\mu_\pi = \overline{R} - \overline{K}\,(\mathbb{E}[E_{\mathrm{LB}}(X)] +
\mathbb{E}[\Delta E_i^\pi(X)] + \mathbb{E}[E_\pi^{\mathrm{self}}(X)])$
incorporating excess routing energy and dispatcher self-energy (`general.tex` lines 146–164). -/
def policyDrift (Rbar Kbar meanELB meanExcess meanSelf : ℝ) : ℝ :=
  Rbar - Kbar * (meanELB + meanExcess + meanSelf)

/-- Decomposition of `policyDrift` as myopic drift minus cumulative overhead rate
$\overline{K}\,(\mathbb{E}[\Delta E_i^\pi(X)] + \mathbb{E}[E_\pi^{\mathrm{self}}(X)])$. -/
theorem policyDrift_eq_myopicDrift_sub (Rbar Kbar meanELB meanExcess meanSelf : ℝ) :
    policyDrift Rbar Kbar meanELB meanExcess meanSelf =
      myopicDrift Rbar Kbar meanELB - Kbar * (meanExcess + meanSelf) := by
  rw [policyDrift, myopicDrift_def]; ring

/-- Nonnegative excess routing energy and dispatcher self-energy cannot increase battery drift
above the myopic baseline (`general.tex` lines 150, 164). -/
theorem policyDrift_le_myopicDrift {Rbar Kbar meanELB meanExcess meanSelf : ℝ}
    (hK : 0 ≤ Kbar) (hExcess : 0 ≤ meanExcess) (hSelf : 0 ≤ meanSelf) :
    policyDrift Rbar Kbar meanELB meanExcess meanSelf ≤ myopicDrift Rbar Kbar meanELB := by
  rw [policyDrift_eq_myopicDrift_sub]
  have := mul_nonneg hK (add_nonneg hExcess hSelf); linarith

/-- Strictly positive arrival rate and total routing overhead strictly decrease battery drift
below the myopic baseline. -/
theorem policyDrift_lt_myopicDrift {Rbar Kbar meanELB meanExcess meanSelf : ℝ}
    (hK : 0 < Kbar) (hOver : 0 < meanExcess + meanSelf) :
    policyDrift Rbar Kbar meanELB meanExcess meanSelf < myopicDrift Rbar Kbar meanELB := by
  rw [policyDrift_eq_myopicDrift_sub]
  have := mul_pos hK hOver; linarith

/-- Relative mean–variance ratio $\kappa = \frac{\mu T}{\sigma \sqrt{2T / \pi}}$ comparing
linear drift scaling against diffusive fluctuation scaling (`general.tex` lines 152, 160). -/
noncomputable def meanVarianceRatio (μ σ : ℝ) (T : ℕ) : ℝ :=
  μ * (T : ℝ) / (σ * Real.sqrt (2 * (T : ℝ) / Real.pi))

@[simp, grind =]
lemma meanVarianceRatio_zero_drift (σ : ℝ) (T : ℕ) :
    meanVarianceRatio 0 σ T = 0 := by simp [meanVarianceRatio]

@[simp, grind =]
lemma meanVarianceRatio_zero_horizon (μ σ : ℝ) :
    meanVarianceRatio μ σ 0 = 0 := by simp [meanVarianceRatio]

/-- Total per-task routing energy overhead $E_\pi^{\mathrm{self}}(x) + \Delta E_i^\pi(x)$
(`general.tex` line 164). -/
noncomputable def perTaskTotalOverhead {M Θ : Type*} [Fintype M]
    (e : M → Task Θ → ℕ → ℝ) (ψ : M → Θ → ℕ → ℝ) (selfEnergy : Task Θ → ℝ)
    (x : Task Θ) (d : TaskDispatch M) : ℝ :=
  selfEnergy x + perTaskExcessEnergy e ψ x d

/-- Nonnegativity of `perTaskTotalOverhead` for any feasible dispatch under nonnegative dispatcher
self-energy and slot energy rates. -/
theorem perTaskTotalOverhead_nonneg {M Θ : Type*} [Fintype M]
    (e : M → Task Θ → ℕ → ℝ) (ψ : M → Θ → ℕ → ℝ) (selfEnergy : Task Θ → ℝ)
    (x : Task Θ) (d : TaskDispatch M) (hd : IsFeasibleDispatch ψ x d)
    (hself : 0 ≤ selfEnergy x) (he : ∀ u, 1 ≤ u → 0 ≤ e d.model x u) :
    0 ≤ perTaskTotalOverhead e ψ selfEnergy x d :=
  add_nonneg hself (perTaskExcessEnergy_nonneg e ψ x d hd he)

/-- Dispatcher latency overhead $\xi \ge 0$ shrinks effective slack
$\sigma(x, s(x)) \mapsto \sigma(x, s(x)) - \xi$ (`general.tex` line 164): any dispatch meeting
the reduced-slack deadline and tolerance constraint selects a model in `feasibleModels`. -/
theorem effectiveSlack_feasible_dispatch_mem {M Θ : Type*} (ψ : M → Θ → ℕ → ℝ)
    (x : Task Θ) (d : TaskDispatch M) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hdead : (d.dispatchTime : ℝ) + (d.thinkingTime : ℝ) ≤ (x.arrivalTime : ℝ) + x.latency - ξ)
    (htol : MeetsTolerance ψ d.model x d.thinkingTime) :
    d.model ∈ feasibleModels ψ x d.dispatchTime := by
  apply feasibleModels_sub_of_overhead ψ x d.dispatchTime hξ
  obtain ⟨τ, hcoe, hle⟩ :=
    WithTop.le_coe_iff.mp (le_minServiceTime_of_meetsTolerance ψ d.model x htol)
  refine ⟨τ, hcoe, ?_⟩
  rw [remainingSlack_def]
  have hcast : (τ : ℝ) ≤ (d.thinkingTime : ℝ) := Nat.cast_le.mpr hle
  linarith

end RoutingErrorAndOverhead

/-! ### Concrete multi-slot non-vacuity witness -/

section NonVacuityWitness

private lemma iIndepFun_const_family {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {c : ℝ} :
    iIndepFun (fun (_ : ℕ) (_ : Ω') ↦ c) P' := by
  rw [iIndepFun_iff]
  intro s f hf
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      ← ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    obtain ⟨B, -, hB⟩ := hf a (Finset.mem_insert_self a s)
    by_cases hc : c ∈ B
    · have h1 : f a = Set.univ := by ext ω; simp [← hB, hc]
      simp [h1]
    · have h0 : f a = ∅ := by ext ω; simp [← hB, hc]
      simp [h0]

private lemma iIndepFun_comp_measurePreserving {Ω₁ Ω₂ α : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {proj : Ω₁ → Ω₂} (hmp : MeasurePreserving proj P₁ P₂)
    {f : ℕ → Ω₂ → α} (hf_meas : ∀ t, Measurable (f t)) (hf : iIndepFun f P₂) :
    iIndepFun (fun t ω ↦ f t (proj ω)) P₁ := by
  classical
  rw [iIndepFun_iff] at hf ⊢
  intro s g hg
  let B : ℕ → Set α := fun i ↦ if hi : i ∈ s then (hg i hi).choose else Set.univ
  have hB_meas : ∀ i ∈ s, MeasurableSet (B i) := fun i hi ↦ by
    simp only [B, dite_eq_left hi]; exact (hg i hi).choose_spec.1
  have hg_eq : ∀ i ∈ s, g i = proj ⁻¹' (f i ⁻¹' B i) := fun i hi ↦ by
    ext ω
    have hspec := (hg i hi).choose_spec.2
    simp only [B, dite_eq_left hi, Set.mem_preimage]
    exact (Set.ext_iff.mp hspec ω).symm
  have hpre : (⋂ i ∈ s, g i) = proj ⁻¹' (⋂ i ∈ s, f i ⁻¹' B i) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
    exact forall₂_congr fun i hi ↦ by rw [hg_eq i hi]; rfl
  have hmeas_int : MeasurableSet (⋂ i ∈ s, f i ⁻¹' B i) := by
    simp_rw [← Finset.mem_coe]
    exact MeasurableSet.biInter s.countable_toSet fun i hi ↦ (hB_meas i hi).preimage (hf_meas i)
  rw [hpre, hmp.measure_preimage hmeas_int.nullMeasurableSet,
    hf s fun i hi ↦ ⟨B i, hB_meas i hi, rfl⟩]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hg_eq i hi, hmp.measure_preimage ((hB_meas i hi).preimage (hf_meas i)).nullMeasurableSet]

/-- Concrete multi-slot stochastic non-vacuity witness on
$\Omega = (\mathbb{N} \to \mathbb{N}) \times (\mathbb{N} \to \mathbb{N})$ equipped with the
product of countable i.i.d. $\mathrm{Poisson}(1)$ laws, verifying `integral_compoundPoisson`,
`variance_compoundPoisson`, `variance_sum_compoundPoisson` (Lemma 2),
`integral_uncontrolledBattery_myopic`, `variance_uncontrolledBattery_myopic`, and strict drift
reduction `policyDrift_lt_myopicDrift` in the critical regime. -/
theorem exists_ergodic_myopic_walk_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P)
      (m : ErgodicArrivalModel)
      (R : ℕ → Ω → ℝ) (K : ℕ → Ω → ℕ) (Y : ℕ → ℕ → Ω → ℝ),
      m.IsCriticalRegime ∧
      m.drift = 0 ∧
      0 < m.variance ∧
      (∫ ω, ∑ k ∈ Finset.range (K 0 ω), Y 0 k ω ∂P = m.meanConsumptionRate) ∧
      (Var[fun ω ↦ ∑ k ∈ Finset.range (K 0 ω), Y 0 k ω; P] = m.consumptionVar) ∧
      (∀ T : ℕ, Var[fun ω ↦ ∑ t ∈ Finset.range T, ∑ k ∈ Finset.range (K t ω), Y t k ω; P] =
        (T : ℝ) * m.consumptionVar) ∧
      (∀ T : ℕ, ∫ ω, uncontrolledBattery 0 (fun t ↦ R t ω)
        (fun t ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω) T ∂P = 0) ∧
      (∀ T : ℕ, Var[fun ω ↦ uncontrolledBattery 0 (fun t ↦ R t ω)
        (fun t ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω) T; P] = (T : ℝ) * m.variance) ∧
      policyDrift m.meanHarvest m.arrivalRate m.meanTaskEnergy (1 / 2) (1 / 4) < m.drift := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.poissonMeasure 1
  let Ω := (ℕ → ℕ) × (ℕ → ℕ)
  let P : Measure Ω := P₀.prod P₀
  let m : ErgodicArrivalModel :=
    { arrivalRate := 1, meanHarvest := 2, harvestVar := 4, harvestVar_nonneg := by norm_num,
      meanTaskEnergy := 2, secondMomentTaskEnergy := 4, meanTaskEnergy_nonneg := by norm_num,
      meanTaskEnergy_sq_le_secondMoment := by norm_num }
  let R : ℕ → Ω → ℝ := fun t ω ↦ 2 * (ω.1 t : ℝ)
  let K : ℕ → Ω → ℕ := fun t ω ↦ ω.2 t
  let Y : ℕ → ℕ → Ω → ℝ := fun _ _ _ ↦ 2
  have hmp_eval (t : ℕ) : MeasurePreserving (fun x : ℕ → ℕ ↦ x t) P₀
      (ProbabilityTheory.poissonMeasure 1) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ProbabilityTheory.poissonMeasure 1) t
  have hK : ∀ t, HasLaw (K t) (ProbabilityTheory.poissonMeasure 1) P := fun t ↦
    ((hmp_eval t).comp measurePreserving_snd).hasLaw
  have hY_indep : ∀ t, iIndepFun (Y t) P := fun _ ↦ iIndepFun_const_family
  have hY_ident : ∀ t k, IdentDistrib (Y t k) (Y 0 0) P P := fun _ _ ↦
    IdentDistrib.refl aemeasurable_const
  have hY_L2 : MemLp (Y 0 0) 2 P := memLp_const 2
  have hKY : ∀ t, IndepFun (K t) (fun ω k ↦ Y t k ω) P := fun t ↦
    indepFun_const_right (K t) (fun _ ↦ (2 : ℝ))
  have hY_mean : ∫ ω, Y 0 0 ω ∂P = 2 := by simp [Y]
  have hY_sq : ∫ ω, (Y 0 0 ω) ^ 2 ∂P = 4 := by simp [Y]; norm_num
  have hK_indep : iIndepFun K P :=
    iIndepFun_comp_measurePreserving measurePreserving_snd (fun t ↦ measurable_pi_apply t)
      (TauCeti.Probability.iIndepFun_eval_infinitePi
        fun _ : ℕ ↦ ProbabilityTheory.poissonMeasure 1)
  have hC_indep : iIndepFun (fun t ω ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω) P :=
    hK_indep.comp (fun _ n ↦ ∑ _ ∈ Finset.range n, (2 : ℝ)) fun _ ↦ Measurable.of_discrete
  have hRC_indep : IndepFun (fun ω t ↦ R t ω)
      (fun ω t ↦ ∑ k ∈ Finset.range (K t ω), Y t k ω) P :=
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).comp
      (φ := fun (x : ℕ → ℕ) (t : ℕ) ↦ 2 * (x t : ℝ))
      (ψ := fun (x : ℕ → ℕ) (t : ℕ) ↦ ∑ _ ∈ Finset.range (x t), (2 : ℝ))
      (Measurable.of_eval fun t ↦ measurable_const.mul
        (measurable_from_top.comp (measurable_pi_apply t)))
      (Measurable.of_eval fun t ↦
        (Measurable.of_discrete (f := fun n : ℕ ↦ ∑ _ ∈ Finset.range n, (2 : ℝ))).comp
          (measurable_pi_apply t))
  have hR_indep : iIndepFun R P :=
    iIndepFun_comp_measurePreserving measurePreserving_fst
      (fun t ↦ measurable_const.mul (measurable_from_top.comp (measurable_pi_apply t)))
      ((TauCeti.Probability.iIndepFun_eval_infinitePi
        fun _ : ℕ ↦ ProbabilityTheory.poissonMeasure 1).comp
        (fun _ (n : ℕ) ↦ 2 * (n : ℝ)) fun _ ↦ Measurable.of_discrete)
  have hR_law (t : ℕ) : HasLaw (R t) ((ProbabilityTheory.poissonMeasure 1).map
      (fun n : ℕ ↦ 2 * (n : ℝ))) P :=
    MeasurePreserving.fun_comp_hasLaw (Y := fun n : ℕ ↦ 2 * (n : ℝ))
      ⟨Measurable.of_discrete, rfl⟩
      ((hmp_eval t).comp measurePreserving_fst).hasLaw
  have hR_ident : ∀ t, IdentDistrib (R t) (R 0) P P := fun t ↦
    (hR_law t).identDistrib (hR_law 0)
  have hnat_law : HasLaw (fun ω : Ω ↦ (ω.1 0 : ℝ))
      ((ProbabilityTheory.poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) P :=
    MeasurePreserving.fun_comp_hasLaw
      ⟨Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)), rfl⟩
      ((hmp_eval 0).comp measurePreserving_fst).hasLaw
  have hR_L2 : MemLp (R 0) 2 P :=
    (memLp_of_hasLaw_id hnat_law (memLp_id_map_cast_poissonMeasure 1 2)).const_mul 2
  have hR_mean : ∫ ω, R 0 ω ∂P = 2 := by
    have hm0 : ∫ ω, (ω.1 0 : ℝ) ∂P = 1 := by
      simpa using integral_of_hasLaw_map_cast_poissonMeasure hnat_law
    dsimp only [R]; rw [integral_const_mul, hm0]; norm_num
  have hR_var : Var[R 0; P] = 4 := by
    have hv0 : Var[fun ω : Ω ↦ (ω.1 0 : ℝ); P] = 1 := by
      simpa using variance_of_hasLaw_map_cast_poissonMeasure hnat_law
    dsimp only [R]; rw [variance_const_mul, hv0]; norm_num
  refine ⟨Ω, inferInstance, P, inferInstance, m, R, K, Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ErgodicArrivalModel.IsCriticalRegime, ErgodicArrivalModel.meanConsumptionRate, m]
  · simp [ErgodicArrivalModel.drift, myopicDrift, m]
  · simp [ErgodicArrivalModel.variance, myopicVariance, m]
  · rw [integral_compoundPoisson (hK 0) (hY_indep 0) (hY_ident 0)
      (hY_L2.integrable one_le_two) (hKY 0), hY_mean]
    simp [ErgodicArrivalModel.meanConsumptionRate, m]
  · rw [variance_compoundPoisson (hK 0) (hY_indep 0) (hY_ident 0) hY_L2 (hKY 0), hY_sq]
    simp [ErgodicArrivalModel.consumptionVar, m]
  · intro T
    rw [variance_sum_compoundPoisson hK hY_indep hY_ident hY_L2 hKY hC_indep T, hY_sq]
    simp [ErgodicArrivalModel.consumptionVar, m]
  · intro T
    rw [integral_uncontrolledBattery_myopic hR_ident (hR_L2.integrable one_le_two) hR_mean
      hK hY_indep hY_ident (hY_L2.integrable one_le_two) hKY hY_mean T]
    simp [myopicDrift]
  · intro T
    exact variance_uncontrolledBattery_myopic hR_indep hR_ident hR_L2 hR_var
      hK hY_indep hY_ident hY_L2 hKY hY_sq hC_indep hRC_indep T
  · simp [policyDrift, ErgodicArrivalModel.drift, myopicDrift, m]; norm_num

end NonVacuityWitness

end Papers.arxiv_2601_00823
