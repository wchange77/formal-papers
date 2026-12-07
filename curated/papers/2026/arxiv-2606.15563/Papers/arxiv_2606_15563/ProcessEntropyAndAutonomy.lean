module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos R. B. Azevedo, "Minimal Oversight:
   Uncertainty-Aware Governance for Delegated AI Systems", arXiv:2606.15563 (v1),
   https://arxiv.org/abs/2606.15563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import Papers.arxiv_2606_15563.ReturnOperator
public import TauCeti.Probability.Distributions.Levy.Cdf

import PaperLib.Probability.OptimalStopping.BrownianOptionalSampling
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Map
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Process Entropy, Process-Complexity Sensitivity, Autonomy Buffer, and Autonomy Time

Formalizes workflow process entropy (bits), Proposition 2 (process-complexity sensitivity),
effective autonomy buffer, drifted/zero-drift Lévy autonomy times (Proposition 3), optimal
intervention scheduling, and DAG node priority (`arXiv:2606.15563v1`).

## Source correspondence (`paper_complete.tex`)
- Eq. (14) (lines 914–930): `rvEntropyBits`, `processEntropy`,
  `workflowProcessEntropy`, `workflowProcessEntropy_nonneg`, `deterministic_component_entropy_zero`,
  `rvEntropyBits_eq_logb_card_of_map_uniform`, `rvEntropyBits_uniform_bool_eq_one`,
  `rvEntropyBits_pi_finset_of_iIndepFun`, `workflowProcessEntropy_eq_joint_of_iIndepFun`,
  `condEntropyRVReal_prod_div_eq_add_of_condMutualInfo_zero`.
- Proposition 2 & Eq. (15) (lines 941–998): `mutualInfo_chain_rule_bounds_of_indep`,
  `mutualInfo_le_condMutualInfo_of_indep`, `isMode_of_half_le`,
  `expected_sq_dev_le_mul_pmfShannonEntropy`, `taylor_quadratic_bound_of_deriv_zero`,
  `local_processComplexity_revealed_channel`, `local_processComplexity_unrevealed`,
  `unrevealed_routing_processComplexity_counterexample`.
- Eq. (16) & Proposition 3 (lines 1017–1126): `delegationProcessCapacity`,
  `effectiveAutonomyBuffer`, `effectiveAutonomyBuffer_pos_iff`, `autonomyTime`, `qualityProcess`,
  `autonomyStoppingTime`, `expected_autonomyStoppingTime_eq_autonomyTime`,
  `variance_autonomyStoppingTime_eq`, `variance_autonomyStoppingTime_mono_nu`,
  `probReal_autonomyStoppingTime_lt_one_of_neg_drift`,
  `hasLaw_autonomyStoppingTime_zero_drift_levyMeasure`,
  `not_integrable_autonomyStoppingTime_zero_drift`, `cdf_autonomyStoppingTime_zero_drift_scaling`,
  `cdf_autonomyStoppingTime_zero_drift_quantile`.
- Scheduling, DAG, & worked examples (1001–1005, 1116–1139, 1357, 1434–1438):
  `autonomyTime_mono_factors`, `worked_example_delegationProcessCapacity`,
  `worked_example_sdlc_autonomyTime`, `optimal_intervention_schedule_le`, `nodePriorityProxyScore`,
  `dagDelegationCentrality`, `dagDelegationCentrality_lt_of_adj`, `dagNodePriorityScore`,
  `dagNodePriorityScore_nonneg`, `dagNodePriorityScore_mono`, `dagNodePriorityScore_lt_of_adj`.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_15563

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Filter InformationTheory

/-! ### Process entropy of a delegated workflow (in bits) -/

/-- Base-$2$ Shannon entropy (in bits) of a finite discrete random variable $X$ under $P$. -/
def rvEntropyBits {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y]
    (X : Ω → Y) (P : Measure Ω) : ℝ := shannonEntropyRVReal X P / Real.log 2
/-- Unfolding of `rvEntropyBits`. -/
lemma rvEntropyBits_def {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y]
    (X : Ω → Y) (P : Measure Ω) :
    rvEntropyBits X P = shannonEntropyRVReal X P / Real.log 2 := by rfl

/-- Total process entropy $H(\mathrm{routing}) + H(\mathrm{tools}) + H(\mathrm{timing})$. -/
def processEntropy (hRouting hTools hTiming : ℝ) : ℝ := hRouting + hTools + hTiming
/-- Unfolding of `processEntropy`. -/
lemma processEntropy_def (hRouting hTools hTiming : ℝ) :
    processEntropy hRouting hTools hTiming = hRouting + hTools + hTiming := by rfl

/-- Node-decomposed workflow process entropy in bits across nodes $v \in s$. -/
def workflowProcessEntropy {Ω V α β γ : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [Fintype β] [MeasurableSpace β] [Fintype γ] [MeasurableSpace γ]
    (s : Finset V) (routeRV : V → Ω → α) (toolRV : V → Ω → β) (timeRV : V → Ω → γ)
    (P : Measure Ω) : ℝ :=
  processEntropy (∑ v ∈ s, rvEntropyBits (routeRV v) P)
    (∑ v ∈ s, rvEntropyBits (toolRV v) P) (∑ v ∈ s, rvEntropyBits (timeRV v) P)
/-- Unfolding of `workflowProcessEntropy`. -/
lemma workflowProcessEntropy_def {Ω V α β γ : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [Fintype β] [MeasurableSpace β] [Fintype γ] [MeasurableSpace γ]
    (s : Finset V) (routeRV : V → Ω → α) (toolRV : V → Ω → β) (timeRV : V → Ω → γ)
    (P : Measure Ω) :
    workflowProcessEntropy s routeRV toolRV timeRV P =
      processEntropy (∑ v ∈ s, rvEntropyBits (routeRV v) P)
        (∑ v ∈ s, rvEntropyBits (toolRV v) P) (∑ v ∈ s, rvEntropyBits (timeRV v) P) := by rfl

private lemma rvEntropyBits_nonneg {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (X : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] : 0 ≤ rvEntropyBits X P := by
  refine div_nonneg ?_ (Real.log_pos (by norm_num)).le
  rw [shannonEntropyRVReal_def]
  by_cases hX : AEMeasurable X P
  · have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
    exact shannonEntropyReal_nonneg _
  · have : Nonempty Y := Measure.nonempty_of_not_aemeasurable hX
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hX (IsProbabilityMeasure.ne_zero P),
      shannonEntropyReal_dirac]

/-- Nonnegativity of `workflowProcessEntropy` under any probability measure `P`. -/
theorem workflowProcessEntropy_nonneg {Ω V α β γ : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (s : Finset V) (routeRV : V → Ω → α) (toolRV : V → Ω → β) (timeRV : V → Ω → γ)
    (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ workflowProcessEntropy s routeRV toolRV timeRV P := by
  rw [workflowProcessEntropy_def, processEntropy_def]
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun v _ ↦ rvEntropyBits_nonneg (routeRV v) P)
    (Finset.sum_nonneg fun v _ ↦ rvEntropyBits_nonneg (toolRV v) P))
    (Finset.sum_nonneg fun v _ ↦ rvEntropyBits_nonneg (timeRV v) P)

/-- Deterministic decisions across nodes $v \in s$ carry $0$ bits of process entropy. -/
theorem deterministic_component_entropy_zero {Ω V α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Finset V) (rv : V → Ω → α)
    (P : Measure Ω) [IsProbabilityMeasure P] (hdet : ∀ v ∈ s, ∃ c : α, rv v = fun _ ↦ c) :
    ∑ v ∈ s, rvEntropyBits (rv v) P = 0 :=
  Finset.sum_eq_zero fun v hv ↦ by
    rcases hdet v hv with ⟨c, hc⟩
    rw [rvEntropyBits_def, hc, shannonEntropyRVReal_const, zero_div]

/-- A uniform variable over a nonempty finite alphabet $\alpha$ has entropy $\log_2 |\alpha|$. -/
theorem rvEntropyBits_eq_logb_card_of_map_uniform {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (X : Ω → α) (P : Measure Ω)
    (hmap : P.map X = (PMF.uniformFintype α).toMeasure) :
    rvEntropyBits X P = Real.logb 2 (Fintype.card α) := by
  rw [rvEntropyBits_def, shannonEntropyRVReal_def, hmap, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype α)).mpr rfl, Real.logb]

/-- A uniform binary decision carries exactly $1$ bit of process entropy. -/
theorem rvEntropyBits_uniform_bool_eq_one {Ω : Type*} [MeasurableSpace Ω] (X : Ω → Bool)
    (P : Measure Ω) (hmap : P.map X = (PMF.uniformFintype Bool).toMeasure) :
    rvEntropyBits X P = 1 := by
  rw [rvEntropyBits_eq_logb_card_of_map_uniform X P hmap, Fintype.card_bool, Nat.cast_ofNat,
    Real.logb, div_self (Real.log_pos (by norm_num)).ne']

/-- Joint bit entropy of mutually independent variables across $s$ equals the sum over $s$. -/
theorem rvEntropyBits_pi_finset_of_iIndepFun {Ω V : Type*} [DecidableEq V] {δ : V → Type*}
    [MeasurableSpace Ω] [∀ v, Fintype (δ v)] [∀ v, MeasurableSpace (δ v)]
    [∀ v, MeasurableSingletonClass (δ v)] (s : Finset V) (U : ∀ v, Ω → δ v) (P : Measure Ω)
    [IsProbabilityMeasure P] (hU : ∀ v ∈ s, AEMeasurable (U v) P)
    (hind : iIndepFun (fun v : s ↦ U v.1) P) :
    rvEntropyBits (fun ω (v : s) ↦ U v.1 ω) P = ∑ v ∈ s, rvEntropyBits (U v) P := by
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  have hcomp : shannonEntropyRVReal (fun ω k ↦ U (e.symm k).1 ω) P =
      shannonEntropyRVReal (fun ω (v : s) ↦ U v.1 ω) P :=
    shannonEntropyRVReal_comp_equiv (MeasurableEquiv.piCongrLeft (fun v : s ↦ δ v.1) e.symm).symm
      (AEMeasurable.of_eval fun v : s ↦ hU v.1 v.2)
  rw [rvEntropyBits_def, ← hcomp,
    shannonEntropyRVReal_pi_fin (fun k ↦ hU (e.symm k).1 (e.symm k).2)]
  have hterm (k : Fin (Fintype.card s)) : condEntropyRVReal (U (e.symm k).1)
      (fun ω (j : Fin k.val) ↦ U (e.symm ⟨j.val, j.isLt.trans k.isLt⟩).1 ω) P =
      shannonEntropyRVReal (U (e.symm k).1) P := by
    refine (condEntropyRVReal_eq_shannonEntropyRVReal_iff (hU _ (e.symm k).2)
      (AEMeasurable.of_eval fun j ↦ hU _ (e.symm _).2)).mpr ?_
    have hfin := (hind.precomp (g := (e.symm : Fin (Fintype.card s) → s))
      e.symm.injective).indepFun_finset₀ {k} (Finset.Iio k) (by simp) fun k' ↦ hU _ (e.symm k').2
    exact hfin.comp (measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ :
        ({k} : Finset (Fin (Fintype.card s)))))
      (Measurable.of_eval fun j : Fin k.val ↦ measurable_pi_apply
        (⟨⟨j.val, j.isLt.trans k.isLt⟩, Finset.mem_Iio.mpr j.isLt⟩ : Finset.Iio k))
  simp_rw [hterm, rvEntropyBits_def, ← Finset.sum_div]
  rw [Equiv.sum_comp e.symm (fun v : s ↦ shannonEntropyRVReal (U v.1) P),
    Finset.sum_coe_sort s (fun v ↦ shannonEntropyRVReal (U v) P)]

/-- Under mutual node and intra-node independence, joint entropy equals `workflowProcessEntropy`. -/
theorem workflowProcessEntropy_eq_joint_of_iIndepFun {Ω V α β γ : Type*} [DecidableEq V]
    [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (s : Finset V) (routeRV : V → Ω → α) (toolRV : V → Ω → β)
    (timeRV : V → Ω → γ) (P : Measure Ω) [IsProbabilityMeasure P]
    (hroute : ∀ v ∈ s, AEMeasurable (routeRV v) P)
    (htool : ∀ v ∈ s, AEMeasurable (toolRV v) P) (htime : ∀ v ∈ s, AEMeasurable (timeRV v) P)
    (hindNodes : iIndepFun (fun (v : s) ω ↦ (routeRV v.1 ω, (toolRV v.1 ω, timeRV v.1 ω))) P)
    (hindRT : ∀ v ∈ s, routeRV v ⟂ᵢ[P] (fun ω ↦ (toolRV v ω, timeRV v ω)))
    (hindTT : ∀ v ∈ s, toolRV v ⟂ᵢ[P] timeRV v) :
    rvEntropyBits (fun ω (v : s) ↦ (routeRV v.1 ω, (toolRV v.1 ω, timeRV v.1 ω))) P =
      workflowProcessEntropy s routeRV toolRV timeRV P := by
  rw [rvEntropyBits_pi_finset_of_iIndepFun s (fun v ω ↦ (routeRV v ω, (toolRV v ω, timeRV v ω)))
    P (fun v hv ↦ (hroute v hv).prodMk ((htool v hv).prodMk (htime v hv))) hindNodes]
  have hnode : ∀ v ∈ s, rvEntropyBits (fun ω ↦ (routeRV v ω, (toolRV v ω, timeRV v ω))) P =
      rvEntropyBits (routeRV v) P + rvEntropyBits (toolRV v) P + rvEntropyBits (timeRV v) P :=
    fun v hv ↦ by simp only [rvEntropyBits_def,
      (shannonEntropyRVReal_prod_eq_add_iff (hroute v hv)
        ((htool v hv).prodMk (htime v hv))).mpr (hindRT v hv),
      (shannonEntropyRVReal_prod_eq_add_iff (htool v hv) (htime v hv)).mpr (hindTT v hv)]; ring
  rw [Finset.sum_congr rfl hnode, workflowProcessEntropy_def, processEntropy_def,
    Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- Conditional independence (`condMutualInfoRVReal U V X P = 0`) makes conditional entropy additive
in bits. -/
theorem condEntropyRVReal_prod_div_eq_add_of_condMutualInfo_zero {Ω α β δ : Type*}
    [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [Fintype β]
    [MeasurableSpace β] [Fintype δ] [MeasurableSpace δ] {U : Ω → α} {V : Ω → β} {X : Ω → δ}
    {P : Measure Ω} (h0 : condMutualInfoRVReal U V X P = 0) :
    condEntropyRVReal (fun ω ↦ (U ω, V ω)) X P / Real.log 2 =
      condEntropyRVReal U X P / Real.log 2 + condEntropyRVReal V X P / Real.log 2 := by
  rw [condMutualInfoRVReal_def] at h0
  rw [← add_div, show condEntropyRVReal (fun ω ↦ (U ω, V ω)) X P =
    condEntropyRVReal U X P + condEntropyRVReal V X P by linarith]

/-! ### Proposition 2: Local Process-Complexity Sensitivity Law -/

/-- **Chain-rule mutual-information bounds in bits** when $X \perp\!\!\!\perp R$:
$I(X; Y \mid R) - H(R) \le I(X; Y) \le I(X; Y \mid R)$. -/
theorem mutualInfo_chain_rule_bounds_of_indep {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {R : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hR : AEMeasurable R P) (hind : X ⟂ᵢ[P] R) :
    condMutualInfoRVReal X Y R P / Real.log 2 - shannonEntropyRVReal R P / Real.log 2 ≤
      (mutualInfoRV X Y P).toReal / Real.log 2 ∧
    (mutualInfoRV X Y P).toReal / Real.log 2 ≤ condMutualInfoRVReal X Y R P / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hswap : condEntropyRVReal X (fun ω ↦ (Y ω, R ω)) P =
      condEntropyRVReal X (fun ω ↦ (R ω, Y ω)) P :=
    (condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hX (hY.prodMk hR)).symm
  have hXR := (condEntropyRVReal_eq_shannonEntropyRVReal_iff hX hR).mpr hind
  have h1 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hY
  have h2 := condMutualInfoRVReal_eq_cond_sub hX hY hR
  refine ⟨?_, ?_⟩
  · rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    linarith [condMutualInfoRVReal_eq_cond_sub hX hR hY, condMutualInfoRVReal_comm hX hR hY,
      condMutualInfoRVReal_eq_cond_sub hR hX hY, condEntropyRVReal_le_shannonEntropyRVReal hR hY,
      condEntropyRVReal_nonneg R (fun ω ↦ (X ω, Y ω)) P]
  · refine div_le_div_of_nonneg_right ?_ hlog2.le
    linarith [condEntropyRVReal_prod_right_le hX hR hY]

/-- **Exogenous workflow chain-rule upper bound**: when $X \perp\!\!\!\perp R$,
$I(X; Y) \le I(X; Y \mid R)$ in nats. -/
theorem mutualInfo_le_condMutualInfo_of_indep {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {R : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hR : AEMeasurable R P) (hind : X ⟂ᵢ[P] R) :
    (mutualInfoRV X Y P).toReal ≤ condMutualInfoRVReal X Y R P :=
  (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))).mp
    (mutualInfo_chain_rule_bounds_of_indep hX hY hR hind).2

/-- A point $r_0$ carrying at least mass $1/2$ is a mode of `pR`. -/
lemma isMode_of_half_le {γ : Type*} (pR : PMF γ) (r₀ : γ) (hp₀ : 1 / 2 ≤ (pR r₀).toReal) :
    ∀ r : γ, pR r ≤ pR r₀ := by
  classical
  intro r; by_cases hrr : r = r₀
  · simp [hrr]
  · have hle : pR r + pR r₀ ≤ 1 := by
      simpa [Finset.sum_pair hrr, pR.tsum_coe] using sum_le_tsum ({r, r₀} : Finset γ) (f := ⇑pR)
    have hle' := ENNReal.toReal_mono ENNReal.one_ne_top hle
    rw [ENNReal.toReal_add (pR.apply_ne_top r) (pR.apply_ne_top r₀), ENNReal.toReal_one] at hle'
    exact (ENNReal.toReal_le_toReal (pR.apply_ne_top r) (pR.apply_ne_top r₀)).mp (by linarith)

/-- **Modal entropy–dispersion bound**: for a mode $r_0$ of `pR` and
$|\mathrm{coord}(r) - \mathrm{coord}(r_0)| \le L$,
$\mathbb{E}[(\mathrm{coord}(R) - \mathrm{coord}(r_0))^2] \le L^2 H_2(p_R)$. -/
theorem expected_sq_dev_le_mul_pmfShannonEntropy {γ : Type*} [Fintype γ] (pR : PMF γ) (r₀ : γ)
    (coord : γ → ℝ) {L : ℝ} (hmode : ∀ r : γ, pR r ≤ pR r₀)
    (hbdd : ∀ r : γ, |coord r - coord r₀| ≤ L) :
    ∑ r : γ, (pR r).toReal * (coord r - coord r₀) ^ 2 ≤
      L ^ 2 * (pmfShannonEntropyReal pR / Real.log 2) := by
  classical
  have hL : 0 ≤ L := (abs_nonneg _).trans (hbdd r₀)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := (Real.log_lt_log (by norm_num)
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])).trans_eq (Real.log_exp 1)
  have hp₀_pos : 0 < (pR r₀).toReal := by
    by_contra hp0; push Not at hp0
    linarith [pR.sum_toReal_eq_one, show ∑ r : γ, (pR r).toReal ≤ 0 from
      Finset.sum_nonpos fun r _ ↦ (ENNReal.toReal_mono (pR.apply_ne_top r₀) (hmode r)).trans hp0]
  have hp₀_le : (pR r₀).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (pR.coe_le_one r₀)).trans_eq ENNReal.toReal_one
  have hneg_log_le : -Real.log (pR r₀).toReal ≤ pmfShannonEntropyReal pR := by
    rw [pmfShannonEntropyReal_def, show -Real.log (pR r₀).toReal =
      ∑ r : γ, (pR r).toReal * (-Real.log (pR r₀).toReal) by
      rw [← Finset.sum_mul, pR.sum_toReal_eq_one, one_mul]]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    by_cases hpr : (pR r).toReal = 0
    · simp [hpr]
    · have hlog_le := Real.log_le_log (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpr))
        (ENNReal.toReal_mono (pR.apply_ne_top r₀) (hmode r))
      rw [Real.negMulLog]; nlinarith [ENNReal.toReal_nonneg (a := pR r)]
  have h1sub : 1 - (pR r₀).toReal ≤ pmfShannonEntropyReal pR / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr <| (mul_le_of_le_one_right (sub_nonneg.mpr hp₀_le)
      hlog2_lt.le).trans (by linarith [Real.log_le_sub_one_of_pos hp₀_pos])
  have hsum_dev : ∑ r : γ, (pR r).toReal * (coord r - coord r₀) ^ 2 ≤
      L ^ 2 * (1 - (pR r₀).toReal) := by
    have hs_eq : ∑ r ∈ Finset.univ.erase r₀, (pR r).toReal = 1 - (pR r₀).toReal := by
      linarith [pR.sum_toReal_eq_one,
        Finset.add_sum_erase Finset.univ (fun r ↦ (pR r).toReal) (Finset.mem_univ r₀)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), sub_self, sq, mul_zero,
      mul_zero, zero_add, ← hs_eq, Finset.mul_sum]
    simp_rw [mul_comm (L ^ 2)]
    refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [← sq_abs (coord r - coord r₀)]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hL]; exact hbdd r)
  exact hsum_dev.trans (mul_le_mul_of_nonneg_left h1sub (sq_nonneg L))

/-- **Second-order Taylor curvature bound**: if $C \in C^2(\mathbb{R})$, $C'(x_0) = 0$, and
$|C''(y)| \le M_2$, then $|C(x) - C(x_0)| \le \frac{1}{2} M_2 (x - x_0)^2$. -/
theorem taylor_quadratic_bound_of_deriv_zero {C : ℝ → ℝ} {x₀ M₂ : ℝ} (hC : ContDiff ℝ 2 C)
    (hderiv : deriv C x₀ = 0) (hM₂ : ∀ y : ℝ, |iteratedDeriv 2 C y| ≤ M₂) (x : ℝ) :
    |C x - C x₀| ≤ (1 / 2) * M₂ * (x - x₀) ^ 2 := by
  rcases eq_or_ne x₀ x with rfl | hx; · simp
  obtain ⟨x', _, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := C) (x := x)
    (x₀ := x₀) (n := 1) hx (by convert hC.contDiffOn; norm_num)
  have hpoly : taylorWithinEval C 1 (uIcc x₀ x) x₀ x = C x₀ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
      iteratedDerivWithin_zero, Nat.factorial_one, pow_one, iteratedDerivWithin_one, smul_eq_mul]
    rw [((hC.differentiable (by norm_num)) x₀).derivWithin
      ((uniqueDiffOn_uIcc hx).uniqueDiffWithinAt left_mem_uIcc), hderiv, mul_zero, add_zero]
  rw [hpoly, show (1 + 1 : ℕ) = 2 from rfl] at hx'
  rw [hx', abs_div, abs_mul, abs_pow, sq_abs, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM₂ x') (sq_nonneg (x - x₀)))
    (show (0 : ℝ) ≤ 2 by norm_num)]

/-- **Proposition 2 (Revealed-Routing Channel Sensitivity Law)**: for `stateAwareChannel pR W`,
$C_{\mathrm{op}} - \lambda H_W \le I(p_X, W_{\mathrm{SI}}) \le C(W_{\mathrm{SI}})$. -/
theorem local_processComplexity_revealed_channel {α β γ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] (W : γ → DiscreteChannel α β) (pR : PMF γ) (pX : PMF α) (r₀ : γ) (coord : γ → ℝ)
    (C : ℝ → ℝ) {C_op M₂ L lam H_W : ℝ} (hmode : ∀ r : γ, pR r ≤ pR r₀)
    (hbdd : ∀ r : γ, |coord r - coord r₀| ≤ L)
    (hW : ∀ r : γ, channelMutualInfo pX (W r) = C (coord r)) (hC : ContDiff ℝ 2 C)
    (hderiv : deriv C (coord r₀) = 0) (hM₂ : ∀ y : ℝ, |iteratedDeriv 2 C y| ≤ M₂)
    (hC₀ : C (coord r₀) = C_op) (hlam : lam = (1 / 2) * M₂ * L ^ 2)
    (hH : pmfShannonEntropyReal pR / Real.log 2 ≤ H_W) :
    C_op - lam * H_W ≤ channelMutualInfo pX (stateAwareChannel pR W) ∧
      C_op - lam * H_W ≤ infoCapacity (stateAwareChannel pR W) := by
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ (coord r₀))
  have hlam_nn : 0 ≤ lam := by rw [hlam]; positivity
  have hexp_gap : C_op - ∑ r : γ, (pR r).toReal * C (coord r) ≤
      (1 / 2) * M₂ * ∑ r : γ, (pR r).toReal * (coord r - coord r₀) ^ 2 := by
    rw [show C_op = ∑ r : γ, (pR r).toReal * C (coord r₀) by
      rw [← Finset.sum_mul, pR.sum_toReal_eq_one, one_mul, hC₀], ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hpt := (abs_le.mp (taylor_quadratic_bound_of_deriv_zero hC hderiv hM₂ (coord r))).1
    nlinarith [ENNReal.toReal_nonneg (a := pR r)]
  have hstep1 := mul_le_mul_of_nonneg_left
    (expected_sq_dev_le_mul_pmfShannonEntropy pR r₀ coord hmode hbdd)
    (show 0 ≤ (1 / 2) * M₂ by positivity)
  rw [← mul_assoc, ← hlam] at hstep1
  have h1 : C_op - lam * H_W ≤ channelMutualInfo pX (stateAwareChannel pR W) := by
    rw [channelMutualInfo_stateAwareChannel]; simp_rw [hW]
    linarith [mul_le_mul_of_nonneg_left hH hlam_nn]
  exact ⟨h1, h1.trans (channelMutualInfo_le_infoCapacity pX _)⟩

private lemma indep_and_marginals_of_joint_stateAware {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β]
    [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {R : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hR : AEMeasurable R P)
    (W : γ → DiscreteChannel α β) (pX : PMF α) (pR : PMF γ)
    (hjoint : P.map (fun ω ↦ (X ω, (Y ω, R ω))) =
      (channelJointPMF pX (stateAwareChannel pR W)).toMeasure) :
    X ⟂ᵢ[P] R ∧ P.map R = pR.toMeasure := by
  classical
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β; let _ := Fintype.ofFinite γ
  have hproj : Measurable (fun z : α × (β × γ) ↦ (z.1, z.2.2)) := by fun_prop
  have hmap : P.map (fun ω ↦ (X ω, R ω)) =
      (P.map (fun ω ↦ (X ω, (Y ω, R ω)))).map (fun z : α × (β × γ) ↦ (z.1, z.2.2)) :=
    (AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable (hX.prodMk (hY.prodMk hR))).symm
  have hXR : P.map (fun ω ↦ (X ω, R ω)) = pX.toMeasure.prod pR.toMeasure := by
    rw [hmap, hjoint, PMF.toMeasure_map _ _ hproj]
    refine Measure.ext_of_singleton fun ⟨x, r⟩ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      show {((x, r) : α × γ)} = ({x} : Set α) ×ˢ ({r} : Set γ) from by ext; simp,
      Measure.prod_prod, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply, tsum_fintype]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x _ fun hx ↦ absurd (Finset.mem_univ x) hx]
    · simp_rw [Finset.sum_comm (s := Finset.univ (α := β))]
      rw [Finset.sum_eq_single r _ fun hr ↦ absurd (Finset.mem_univ r) hr]
      · have hsum1 : ∑ y : β, (W r x) y = 1 := by simpa [tsum_fintype] using (W r x).tsum_coe
        simp only [↓reduceIte, channelJointPMF_apply, stateAwareChannel_apply]
        simp_rw [← Finset.mul_sum, hsum1, mul_one]
      · exact fun _ _ hr' ↦ Finset.sum_eq_zero fun _ _ ↦
          ite_eq_right fun h ↦ hr' (congrArg Prod.snd h).symm
    · exact fun _ _ hx' ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right fun h ↦ hx' (congrArg Prod.fst h).symm
  have hmapX : P.map X = pX.toMeasure := by
    rw [← Measure.fst_map_prodMk₀ hX hR, hXR, Measure.fst_prod]
  have hmapR : P.map R = pR.toMeasure := by
    rw [← Measure.snd_map_prodMk₀ hX hR, hXR, Measure.snd_prod]
  exact ⟨(indepFun_iff_map_prod_eq_prod_map_map hX hR).mpr (by rw [hXR, hmapX, hmapR]), hmapR⟩

/-- **Unrevealed-routing sensitivity law**: when routing state $R$ is unobserved, the chain-rule
penalty $-I(X; R \mid Y) \ge -H(R)$ gives $C_{\mathrm{op}} - (\lambda + 1) H_W \le I(X; Y)$. -/
theorem local_processComplexity_unrevealed {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {R : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hR : AEMeasurable R P)
    (W : γ → DiscreteChannel α β) (pX : PMF α) (pR : PMF γ)
    (hjoint : P.map (fun ω ↦ (X ω, (Y ω, R ω))) =
      (channelJointPMF pX (stateAwareChannel pR W)).toMeasure)
    (r₀ : γ) (coord : γ → ℝ) (C : ℝ → ℝ) {C_op M₂ L lam H_W : ℝ}
    (hmode : ∀ r : γ, pR r ≤ pR r₀) (hbdd : ∀ r : γ, |coord r - coord r₀| ≤ L)
    (hW : ∀ r : γ, channelMutualInfo pX (W r) = C (coord r)) (hC : ContDiff ℝ 2 C)
    (hderiv : deriv C (coord r₀) = 0) (hM₂ : ∀ y : ℝ, |iteratedDeriv 2 C y| ≤ M₂)
    (hC₀ : C (coord r₀) = C_op) (hlam : lam = (1 / 2) * M₂ * L ^ 2)
    (hH : pmfShannonEntropyReal pR / Real.log 2 ≤ H_W) :
    C_op - (lam + 1) * H_W ≤ (mutualInfoRV X Y P).toReal / Real.log 2 := by
  obtain ⟨hind, hmapR⟩ := indep_and_marginals_of_joint_stateAware hX hY hR W pX pR hjoint
  have hrev := (local_processComplexity_revealed_channel W pR pX r₀ coord C hmode hbdd hW hC
    hderiv hM₂ hC₀ hlam hH).1
  have hcmi : condMutualInfoRVReal X Y R P / Real.log 2 =
      channelMutualInfo pX (stateAwareChannel pR W) := by
    rw [condMutualInfoRVReal_eq_cond_sub hX hY hR,
      (condEntropyRVReal_eq_shannonEntropyRVReal_iff hX hR).mpr hind,
      ← toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX (hY.prodMk hR), mutualInfoRV_def, hjoint,
      toReal_mutualInfo_channelJointPMF]
  have hHR : shannonEntropyRVReal R P / Real.log 2 = pmfShannonEntropyReal pR / Real.log 2 := by
    rw [shannonEntropyRVReal_def, hmapR, shannonEntropyReal_toMeasure]
  linarith [(mutualInfo_chain_rule_bounds_of_indep hX hY hR hind).1]

/-- **Counterexample to unrevealed routing without chain-rule penalty**: for independent
$X, R \sim \mathrm{Bern}(1/2)$ and $Y = X \oplus R$, revealed routing achieves $1$ bit whereas
$I(X; Y) / \log 2 = 0 < 1 = C_{\mathrm{op}} - 0 \cdot H(R)$. -/
theorem unrevealed_routing_processComplexity_counterexample :
    let P : Measure (Bool × Bool) :=
      (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure
    let X : Bool × Bool → Bool := Prod.fst
    let R : Bool × Bool → Bool := Prod.snd
    let Y : Bool × Bool → Bool := fun ω ↦ xor ω.1 ω.2
    let pX : PMF Bool := PMF.uniformFintype Bool
    let pR : PMF Bool := PMF.uniformFintype Bool
    let W : Bool → DiscreteChannel Bool Bool := fun r ↦
      if r then binarySymmetricChannel 1 zero_le_one le_rfl
      else binarySymmetricChannel 0 le_rfl zero_le_one
    IsProbabilityMeasure P ∧ X ⟂ᵢ[P] R ∧ (∀ r : Bool, channelMutualInfo pX (W r) = 1) ∧
      channelMutualInfo pX (stateAwareChannel pR W) = 1 ∧
      (mutualInfoRV X Y P).toReal / Real.log 2 = 0 ∧
      (mutualInfoRV X Y P).toReal / Real.log 2 <
        1 - 0 * (pmfShannonEntropyReal pR / Real.log 2) := by
  dsimp only
  set P := (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure
  set W : Bool → DiscreteChannel Bool Bool := fun r ↦
    if r then binarySymmetricChannel 1 zero_le_one le_rfl
    else binarySymmetricChannel 0 le_rfl zero_le_one
  have hU (b : Bool) : (PMF.uniformFintype Bool).toMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat]
  have hW : ∀ r : Bool, channelMutualInfo (PMF.uniformFintype Bool) (W r) = 1 := fun r ↦ by
    cases r <;> simp [W, channelMutualInfo_uniformFintype_binarySymmetricChannel]
  have hrev : channelMutualInfo (PMF.uniformFintype Bool)
      (stateAwareChannel (PMF.uniformFintype Bool) W) = 1 := by
    rw [channelMutualInfo_stateAwareChannel]
    simp_rw [hW, mul_one, (PMF.uniformFintype Bool).sum_toReal_eq_one]
  have hindXY : (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[P] (fun ω : Bool × Bool ↦ xor ω.1 ω.2) := by
    have hpt (a b : Bool) : P {(a, b)} = (2 : ℝ≥0∞)⁻¹ * 2⁻¹ := by
      rw [show ({(a, b)} : Set (Bool × Bool)) = {a} ×ˢ {b} from by ext; simp, Measure.prod_prod,
        hU, hU]
    refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      Measurable.of_discrete.aemeasurable).mpr (Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_)
    have hmapX : P.map Prod.fst {x} = 2⁻¹ := by change P.fst {x} = _; rw [Measure.fst_prod, hU]
    have hmapY : P.map (fun ω : Bool × Bool ↦ xor ω.1 ω.2) {y} = 2⁻¹ := by
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
        show (fun ω : Bool × Bool ↦ xor ω.1 ω.2) ⁻¹' {y} = {(false, y)} ∪ {(true, !y)} from by
          ext ⟨a, b⟩; cases a <;> cases b <;> cases y <;> simp,
        measure_union (by simp) (measurableSet_singleton _), hpt, hpt, ← two_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [Measure.map_apply (measurable_fst.prodMk Measurable.of_discrete)
        (measurableSet_singleton _),
      show (fun ω : Bool × Bool ↦ (ω.1, xor ω.1 ω.2)) ⁻¹' {(x, y)} = {(x, xor x y)} from by
        ext ⟨a, b⟩; cases a <;> cases b <;> cases x <;> cases y <;> simp,
      hpt, show ({(x, y)} : Set (Bool × Bool)) = {x} ×ˢ {y} from by ext; simp,
      Measure.prod_prod, hmapX, hmapY]
  have hmi0 : (mutualInfoRV (Prod.fst : Bool × Bool → Bool)
      (fun ω : Bool × Bool ↦ xor ω.1 ω.2) P).toReal / Real.log 2 = 0 := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_fst.aemeasurable
      Measurable.of_discrete.aemeasurable,
      (condEntropyRVReal_eq_shannonEntropyRVReal_iff measurable_fst.aemeasurable
        Measurable.of_discrete.aemeasurable).mpr hindXY, sub_self, zero_div]
  refine ⟨inferInstance, indepFun_prod measurable_id measurable_id, hW, hrev, hmi0, ?_⟩
  rw [hmi0]; norm_num

/-! ### Delegation process capacity, effective autonomy buffer, and Autonomy Time -/

/-- Delegation process capacity $H_{\max}(p_{\min}) = (C_{\mathrm{op}} - p_{\min}) / \lambda$. -/
def delegationProcessCapacity (C_op p_min lam : ℝ) : ℝ := (C_op - p_min) / lam
/-- Unfolding of `delegationProcessCapacity`. -/
lemma delegationProcessCapacity_def (C_op p_min lam : ℝ) :
    delegationProcessCapacity C_op p_min lam = (C_op - p_min) / lam := by rfl

/-- Effective autonomy buffer $B_{\mathrm{eff}} = C_{\mathrm{op}} - p_{\min} - \lambda H(W)$. -/
def effectiveAutonomyBuffer (C_op p_min lam H_W : ℝ) : ℝ := C_op - p_min - lam * H_W
/-- Unfolding of `effectiveAutonomyBuffer`. -/
lemma effectiveAutonomyBuffer_def (C_op p_min lam H_W : ℝ) :
    effectiveAutonomyBuffer C_op p_min lam H_W = C_op - p_min - lam * H_W := by rfl

/-- For $\lambda > 0$, `effectiveAutonomyBuffer` is positive iff
$H(W) < \mathrm{delegationProcessCapacity}$. -/
theorem effectiveAutonomyBuffer_pos_iff {C_op p_min lam H_W : ℝ} (hlam : 0 < lam) :
    0 < effectiveAutonomyBuffer C_op p_min lam H_W ↔
      H_W < delegationProcessCapacity C_op p_min lam := by
  rw [effectiveAutonomyBuffer_def, delegationProcessCapacity_def, lt_div_iff₀ hlam]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Drift-dominated autonomy time $T_{\mathrm{auto}}^* = B_{\mathrm{eff}} / \mu_{\mathrm{eff}}$. -/
def autonomyTime (C_op p_min lam H_W mu_eff : ℝ) : ℝ :=
  effectiveAutonomyBuffer C_op p_min lam H_W / mu_eff
/-- Unfolding of `autonomyTime`. -/
lemma autonomyTime_def (C_op p_min lam H_W mu_eff : ℝ) :
    autonomyTime C_op p_min lam H_W mu_eff =
      effectiveAutonomyBuffer C_op p_min lam H_W / mu_eff := by rfl

/-- Drifted Brownian quality $\sigma(t) = \sigma_0 - \mu_{\mathrm{eff}} t +
\nu_{\mathrm{eff}} W(t)$. -/
def qualityProcess {Ω : Type*} (σ₀ mu_eff nu_eff : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := σ₀ - mu_eff * (t : ℝ) + nu_eff * W t ω
/-- Unfolding of `qualityProcess`. -/
lemma qualityProcess_def {Ω : Type*} (σ₀ mu_eff nu_eff : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) :
    qualityProcess σ₀ mu_eff nu_eff W t ω = σ₀ - mu_eff * (t : ℝ) + nu_eff * W t ω := by rfl

/-- First-passage autonomy stopping time $\tau_{p_{\min}} = \inf\{t \ge 0 \mid
\sigma(t) \le p_{\min}\}$. -/
def autonomyStoppingTime {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (p_min : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  hittingAfter X (Iic p_min) 0 ω
/-- Unfolding of `autonomyStoppingTime`. -/
lemma autonomyStoppingTime_def {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (p_min : ℝ) (ω : Ω) :
    autonomyStoppingTime X p_min ω = hittingAfter X (Iic p_min) 0 ω := by rfl

private lemma autonomyStoppingTime_eq_levelPassageTime {Ω : Type*}
    (σ₀ p_min mu_eff nu_eff c : ℝ) (hc : 0 < c) (W W' : ℝ≥0 → Ω → ℝ)
    (hW' : ∀ t ω, nu_eff * W t ω = -(c * W' t ω)) (ω : Ω) :
    autonomyStoppingTime (qualityProcess σ₀ mu_eff nu_eff W) p_min ω =
      levelPassageTime (driftedBrownian (mu_eff / c) 1 W') ((σ₀ - p_min) / c) ω := by
  classical
  have hiff (t : ℝ≥0) : qualityProcess σ₀ mu_eff nu_eff W t ω ∈ Iic p_min ↔
      driftedBrownian (mu_eff / c) 1 W' t ω ∈ Ici ((σ₀ - p_min) / c) := by
    simp only [mem_Iic, mem_Ici, qualityProcess_def, driftedBrownian_apply, one_mul]
    rw [div_le_iff₀ hc, hW' t ω]
    have : (mu_eff / c) * (t : ℝ) * c = mu_eff * (t : ℝ) := by field_simp [hc.ne']
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [autonomyStoppingTime_def, levelPassageTime_def, hittingAfter_def, hittingAfter_def]
  simp only [exists_congr fun j ↦ and_congr_right fun _ ↦ hiff j, show
    {t : ℝ≥0 | 0 ≤ t ∧ qualityProcess σ₀ mu_eff nu_eff W t ω ∈ Iic p_min} =
    {t : ℝ≥0 | 0 ≤ t ∧ driftedBrownian (mu_eff / c) 1 W' t ω ∈ Ici ((σ₀ - p_min) / c)} from
      by ext t; simp only [Set.mem_ofPred_eq, hiff]]

private lemma autonomyStoppingTime_nu_zero_pos_drift {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (σ₀ p_min mu_eff : ℝ) (hmargin : 0 < σ₀ - p_min) (hmu : 0 < mu_eff) (ω : Ω) :
    (((autonomyStoppingTime (qualityProcess σ₀ mu_eff 0 W) p_min ω).untopD 0 : ℝ≥0) : ℝ) =
      (σ₀ - p_min) / mu_eff := by
  let t₀ : ℝ≥0 := ⟨(σ₀ - p_min) / mu_eff, div_nonneg hmargin.le hmu.le⟩
  have hmem : ∀ j : ℝ≥0, (0 ≤ j ∧ qualityProcess σ₀ mu_eff 0 W j ω ∈ Iic p_min) ↔ t₀ ≤ j := by
    intro j
    simp only [zero_le, true_and, mem_Iic, qualityProcess_def, zero_mul, add_zero]
    change σ₀ - mu_eff * (j : ℝ) ≤ p_min ↔ (σ₀ - p_min) / mu_eff ≤ (j : ℝ)
    rw [div_le_iff₀ hmu]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hset : {i : ℝ≥0 | 0 ≤ i ∧ qualityProcess σ₀ mu_eff 0 W i ω ∈ Iic p_min} = Ici t₀ := by
    ext j; exact hmem j
  rw [autonomyStoppingTime_def, hittingAfter_def]
  dsimp only
  split_ifs with h
  · simp only [hset, csInf_Ici]
    rfl
  · exact absurd ⟨t₀, (hmem t₀).mpr le_rfl⟩ h

section
open TauCeti.Probability (IsFilteredPreBrownianReal levyMeasure levyMeasure_eq_withDensity
  measurable_levyPDF levyPDF_eq_ofReal toReal_levyPDF levyPDFReal_of_lt cdf_levyMeasure_eq)
open TauCeti.Real (erfc)
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
  (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
include hW hcont h0

private lemma exists_brownian_reduction_of_ne_zero (σ₀ p_min mu_eff nu_eff : ℝ) (hnu : nu_eff ≠ 0) :
    ∃ (c : ℝ) (W' : ℝ≥0 → Ω → ℝ), 0 < c ∧ c ^ 2 = nu_eff ^ 2 ∧
      IsFilteredPreBrownianReal ℱ W' P ∧ (∀ ω, Continuous (W' · ω)) ∧ (∀ ω, W' 0 ω = 0) ∧
      (∀ ω, autonomyStoppingTime (qualityProcess σ₀ mu_eff nu_eff W) p_min ω =
        levelPassageTime (driftedBrownian (mu_eff / c) 1 W') ((σ₀ - p_min) / c) ω) := by
  rcases lt_or_gt_of_ne hnu with hneg | hpos
  · exact ⟨-nu_eff, W, neg_pos.mpr hneg, by ring, hW, hcont, h0, fun ω ↦
      autonomyStoppingTime_eq_levelPassageTime σ₀ p_min mu_eff nu_eff (-nu_eff) (neg_pos.mpr hneg)
        W W (fun _ _ ↦ by ring) ω⟩
  · exact ⟨nu_eff, fun t ω ↦ -W t ω, hpos, rfl, isFilteredPreBrownianReal_neg hW,
      fun ω ↦ (hcont ω).neg, fun ω ↦ by simp [h0 ω], fun ω ↦
      autonomyStoppingTime_eq_levelPassageTime σ₀ p_min mu_eff nu_eff nu_eff hpos W
        (fun t ω ↦ -W t ω) (fun _ _ ↦ by ring) ω⟩

/-- **Proposition 3 (Autonomy Time)**: under $\mu_{\mathrm{eff}} > 0$ and
$\sigma_0 - p_{\min} = B_{\mathrm{eff}} > 0$, the expected first-passage autonomy time equals
$B_{\mathrm{eff}} / \mu_{\mathrm{eff}} = T_{\mathrm{auto}}^*$ for all $\nu_{\mathrm{eff}} \in
\mathbb{R}$. -/
theorem expected_autonomyStoppingTime_eq_autonomyTime {C_op p_min lam H_W σ₀ mu_eff nu_eff : ℝ}
    (hmargin : σ₀ - p_min = effectiveAutonomyBuffer C_op p_min lam H_W)
    (hB : 0 < effectiveAutonomyBuffer C_op p_min lam H_W) (hmu : 0 < mu_eff) :
    ∫ ω, (((autonomyStoppingTime (qualityProcess σ₀ mu_eff nu_eff W) p_min ω).untopD 0 : ℝ≥0) : ℝ)
      ∂P = autonomyTime C_op p_min lam H_W mu_eff := by
  by_cases hnu : nu_eff = 0
  · subst hnu
    have : IsProbabilityMeasure P := (hW.hasLaw ∅).isProbabilityMeasure_iff.mpr inferInstance
    simp_rw [autonomyStoppingTime_nu_zero_pos_drift W σ₀ p_min mu_eff (hmargin ▸ hB) hmu]
    rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      autonomyTime_def, hmargin]
  · obtain ⟨c, W', hc, _, hW', hcont', h0', heq⟩ :=
      exists_brownian_reduction_of_ne_zero hW hcont h0 σ₀ p_min mu_eff nu_eff hnu
    simp_rw [heq]
    rw [hW'.integral_levelPassageTime_driftedBrownian hcont' h0' (div_pos hmu hc)
      (div_pos (hmargin ▸ hB) hc), autonomyTime_def, ← hmargin]
    field_simp [hc.ne', hmu.ne']

/-- **Dispersion of first-passage autonomy time**: under the hypotheses of Proposition 3,
$\mathrm{Var}(\tau_{p_{\min}}) = B_{\mathrm{eff}} \nu_{\mathrm{eff}}^2 / \mu_{\mathrm{eff}}^3$
for all $\nu_{\mathrm{eff}} \in \mathbb{R}$. -/
theorem variance_autonomyStoppingTime_eq {C_op p_min lam H_W σ₀ mu_eff nu_eff : ℝ}
    (hmargin : σ₀ - p_min = effectiveAutonomyBuffer C_op p_min lam H_W)
    (hB : 0 < effectiveAutonomyBuffer C_op p_min lam H_W) (hmu : 0 < mu_eff) :
    variance (fun ω ↦ (((autonomyStoppingTime (qualityProcess σ₀ mu_eff nu_eff W) p_min ω).untopD
      0 : ℝ≥0) : ℝ)) P = effectiveAutonomyBuffer C_op p_min lam H_W * nu_eff ^ 2 / mu_eff ^ 3 := by
  by_cases hnu : nu_eff = 0
  · subst hnu
    have : IsProbabilityMeasure P := (hW.hasLaw ∅).isProbabilityMeasure_iff.mpr inferInstance
    simp_rw [autonomyStoppingTime_nu_zero_pos_drift W σ₀ p_min mu_eff (hmargin ▸ hB) hmu]
    rw [variance_eq_integral aemeasurable_const]
    simp
  · obtain ⟨c, W', hc, hc2, hW', hcont', h0', heq⟩ :=
      exists_brownian_reduction_of_ne_zero hW hcont h0 σ₀ p_min mu_eff nu_eff hnu
    simp_rw [heq]
    rw [hW'.variance_levelPassageTime_driftedBrownian hcont' h0' (div_pos hmu hc)
      (div_pos (hmargin ▸ hB) hc), ← hmargin, ← hc2]
    field_simp [hc.ne', hmu.ne']

/-- Variance of the drifted first-passage autonomy time is nondecreasing in
$\nu_{\mathrm{eff}}^2$. -/
theorem variance_autonomyStoppingTime_mono_nu {C_op p_min lam H_W σ₀ mu_eff nu₁ nu₂ : ℝ}
    (hmargin : σ₀ - p_min = effectiveAutonomyBuffer C_op p_min lam H_W)
    (hB : 0 < effectiveAutonomyBuffer C_op p_min lam H_W) (hmu : 0 < mu_eff)
    (hle : nu₁ ^ 2 ≤ nu₂ ^ 2) :
    variance (fun ω ↦ (((autonomyStoppingTime (qualityProcess σ₀ mu_eff nu₁ W) p_min ω).untopD 0 :
        ℝ≥0) : ℝ)) P ≤
      variance (fun ω ↦ (((autonomyStoppingTime (qualityProcess σ₀ mu_eff nu₂ W) p_min ω).untopD 0 :
        ℝ≥0) : ℝ)) P := by
  rw [variance_autonomyStoppingTime_eq hW hcont h0 hmargin hB hmu,
    variance_autonomyStoppingTime_eq hW hcont h0 hmargin hB hmu]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hB.le) (pow_pos hmu 3).le

/-- Under favorable drift ($\mu_{\mathrm{eff}} < 0$) and $B_{\mathrm{eff}} > 0$, the hitting
probability is strictly less than $1$ for all $\nu_{\mathrm{eff}} \in \mathbb{R}$. -/
theorem probReal_autonomyStoppingTime_lt_one_of_neg_drift {C_op p_min lam H_W σ₀ mu_eff nu_eff : ℝ}
    (hmargin : σ₀ - p_min = effectiveAutonomyBuffer C_op p_min lam H_W)
    (hB : 0 < effectiveAutonomyBuffer C_op p_min lam H_W) (hmu : mu_eff < 0) :
    P.real {ω | autonomyStoppingTime (qualityProcess σ₀ mu_eff nu_eff W) p_min ω < ⊤} < 1 := by
  by_cases hnu : nu_eff = 0
  · subst hnu
    have htop : ∀ ω, autonomyStoppingTime (qualityProcess σ₀ mu_eff 0 W) p_min ω = ⊤ := fun ω ↦ by
      rw [autonomyStoppingTime_def, hittingAfter_eq_top_iff]
      intro j _
      simp only [mem_Iic, qualityProcess_def, zero_mul, add_zero, not_le]
      have : 0 ≤ -mu_eff * (j : ℝ) := mul_nonneg (neg_pos.mpr hmu).le j.2
      linarith [hmargin ▸ hB]
    simp [htop]
  · obtain ⟨c, W', hc, _, hW', hcont', h0', heq⟩ :=
      exists_brownian_reduction_of_ne_zero hW hcont h0 σ₀ p_min mu_eff nu_eff hnu
    simp_rw [heq]
    exact hW'.probReal_levelPassageTime_driftedBrownian_lt_top_lt_one_of_neg hcont' h0'
      (div_neg_of_neg_of_pos hmu hc) (div_pos (hmargin ▸ hB) hc)

/-- **Zero-drift Lévy hitting law**: at $\mu_{\mathrm{eff}} = 0$, the autonomy stopping time
follows `levyMeasure 0 ((σ₀ - p_min) ^ 2 / nu_eff ^ 2)`. -/
theorem hasLaw_autonomyStoppingTime_zero_drift_levyMeasure {C_op p_min lam H_W σ₀ nu_eff : ℝ}
    (hmargin : σ₀ - p_min = effectiveAutonomyBuffer C_op p_min lam H_W)
    (hB : 0 < effectiveAutonomyBuffer C_op p_min lam H_W) (hnu : nu_eff ≠ 0) :
    HasLaw (fun ω ↦ (((autonomyStoppingTime (qualityProcess σ₀ 0 nu_eff W) p_min ω).untopD 0 :
        ℝ≥0) : ℝ)) (levyMeasure 0 ((σ₀ - p_min) ^ 2 / nu_eff ^ 2)) P := by
  obtain ⟨c, W', hc, hc2, hW', hcont', h0', heq⟩ :=
    exists_brownian_reduction_of_ne_zero hW hcont h0 σ₀ p_min 0 nu_eff hnu
  simp_rw [heq, zero_div, driftedBrownian_zero_one]; rw [← hc2, ← div_pow]
  exact hW'.hasLaw_levelPassageTime_levyMeasure hcont' h0' (div_pos (hmargin ▸ hB) hc)

/-- **Infinite mean first-passage time at zero drift**: at $\mu_{\mathrm{eff}} = 0$ with
$B_{\mathrm{eff}} > 0$ and $\nu_{\mathrm{eff}} \ne 0$, the stopping time is not integrable. -/
theorem not_integrable_autonomyStoppingTime_zero_drift {C_op p_min lam H_W σ₀ nu_eff : ℝ}
    (hmargin : σ₀ - p_min = effectiveAutonomyBuffer C_op p_min lam H_W)
    (hB : 0 < effectiveAutonomyBuffer C_op p_min lam H_W) (hnu : nu_eff ≠ 0) :
    ¬ Integrable (fun ω ↦ (((autonomyStoppingTime (qualityProcess σ₀ 0 nu_eff W) p_min ω).untopD
        0 : ℝ≥0) : ℝ)) P := by
  intro hInt
  set c : ℝ := (σ₀ - p_min) ^ 2 / nu_eff ^ 2
  have hc : 0 < c := div_pos (sq_pos_of_pos (hmargin ▸ hB)) (sq_pos_of_ne_zero hnu)
  have hlaw := hasLaw_autonomyStoppingTime_zero_drift_levyMeasure hW hcont h0 hmargin hB hnu
  have hInt_map : Integrable id (levyMeasure 0 c) :=
    hlaw.map_eq ▸ (integrable_map_measure aestronglyMeasurable_id hlaw.aemeasurable).mpr hInt
  rw [levyMeasure_eq_withDensity, integrable_withDensity_iff (measurable_levyPDF 0 c)
    (ae_of_all volume fun x ↦ by rw [levyPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)] at hInt_map
  simp only [id_eq, toReal_levyPDF] at hInt_map
  set K : ℝ := √(c / (2 * Real.pi)) * Real.exp (-1 / 2)
  have hK : 0 < K := mul_pos (Real.sqrt_pos.mpr (div_pos hc (by positivity))) (Real.exp_pos _)
  refine not_integrableOn_Ioi_rpow_of_neg_one_le (a := c) (s := -(1 / 2 : ℝ)) (by norm_num)
    (Integrable.mono' ((hInt_map.integrableOn (s := Ioi c)).const_mul K⁻¹)
      (measurable_id.pow_const _).aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx_pos : 0 < x := hc.trans hx
  rw [levyPDFReal_of_lt hx_pos, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _),
    ← inv_mul_cancel_left₀ hK.ne' (x ^ (-(1 / 2 : ℝ)))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hK.le)
  have hexp : Real.exp (-1 / 2) ≤ Real.exp (-c / (2 * x)) := Real.exp_le_exp.mpr <| by
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mem_Ioi.mp hx]
  rw [sub_zero, show x * (√(c / (2 * Real.pi)) * x ^ (-(3 / 2 : ℝ)) * Real.exp (-c / (2 * x))) =
    (√(c / (2 * Real.pi)) * Real.exp (-c / (2 * x))) * (x * x ^ (-(3 / 2 : ℝ))) by ring,
    show x * x ^ (-(3 / 2 : ℝ)) = x ^ (-(1 / 2 : ℝ)) by
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; norm_num]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _))
    (Real.rpow_nonneg hx_pos.le _)

/-- **Zero-drift CDF formula**: for $t > 0$, the CDF is $\mathrm{erfc}(\sqrt{c / (2t)})$ with
$c = (\sigma_0 - p_{\min})^2 / \nu_{\mathrm{eff}}^2$. -/
theorem cdf_autonomyStoppingTime_zero_drift_scaling {C_op p_min lam H_W σ₀ nu_eff t : ℝ}
    (hmargin : σ₀ - p_min = effectiveAutonomyBuffer C_op p_min lam H_W)
    (hB : 0 < effectiveAutonomyBuffer C_op p_min lam H_W) (hnu : nu_eff ≠ 0) (ht : 0 < t) :
    cdf (P.map (fun ω ↦ (((autonomyStoppingTime (qualityProcess σ₀ 0 nu_eff W) p_min ω).untopD 0 :
        ℝ≥0) : ℝ))) t = erfc (√(((σ₀ - p_min) ^ 2 / nu_eff ^ 2) / (2 * t))) := by
  have hc : 0 < (σ₀ - p_min) ^ 2 / nu_eff ^ 2 :=
    div_pos (sq_pos_of_pos (hmargin ▸ hB)) (sq_pos_of_ne_zero hnu)
  rw [(hasLaw_autonomyStoppingTime_zero_drift_levyMeasure hW hcont h0 hmargin hB hnu).map_eq,
    cdf_levyMeasure_eq hc 0 t, ite_eq_right (not_le.mpr ht), sub_zero]

/-- **Dimensionless quantile scaling at zero drift**: evaluating the zero-drift CDF at
$t = q \cdot (\sigma_0 - p_{\min})^2 / \nu_{\mathrm{eff}}^2$ ($q > 0$) gives
$\mathrm{erfc}(\sqrt{1 / (2q)})$. -/
theorem cdf_autonomyStoppingTime_zero_drift_quantile {C_op p_min lam H_W σ₀ nu_eff q : ℝ}
    (hmargin : σ₀ - p_min = effectiveAutonomyBuffer C_op p_min lam H_W)
    (hB : 0 < effectiveAutonomyBuffer C_op p_min lam H_W) (hnu : nu_eff ≠ 0) (hq : 0 < q) :
    cdf (P.map (fun ω ↦ (((autonomyStoppingTime (qualityProcess σ₀ 0 nu_eff W) p_min ω).untopD 0 :
        ℝ≥0) : ℝ))) (q * ((σ₀ - p_min) ^ 2 / nu_eff ^ 2)) = erfc (√(1 / (2 * q))) := by
  have hc : 0 < (σ₀ - p_min) ^ 2 / nu_eff ^ 2 :=
    div_pos (sq_pos_of_pos (hmargin ▸ hB)) (sq_pos_of_ne_zero hnu)
  rw [cdf_autonomyStoppingTime_zero_drift_scaling hW hcont h0 hmargin hB hnu (mul_pos hq hc)]
  congr 2; field_simp [(hmargin ▸ hB).ne', hnu, hq.ne']

end

/-! ### Five factors of autonomy, optimal intervention schedule, and DAG node priority -/

/-- **Five factors of autonomy**: for $\mu_{\mathrm{eff}} > 0$, $T_{\mathrm{auto}}^*$ increases
with $C_{\mathrm{op}}$ and decreases with $p_{\min}$, $H(W)$, $\lambda$, and $\mu_{\mathrm{eff}}$.
-/
theorem autonomyTime_mono_factors {C₁ C₂ p₁ p₂ lam₁ lam₂ H₁ H₂ mu₁ mu₂ : ℝ} (hC : C₁ ≤ C₂)
    (hp : p₂ ≤ p₁) (hlam_nn : 0 ≤ lam₁) (hlam : lam₂ ≤ lam₁) (hH_nn : 0 ≤ H₂) (hH : H₂ ≤ H₁)
    (hmu₂ : 0 < mu₂) (hmu : mu₂ ≤ mu₁) (hB : 0 ≤ effectiveAutonomyBuffer C₂ p₂ lam₂ H₂) :
    autonomyTime C₁ p₁ lam₁ H₁ mu₁ ≤ autonomyTime C₂ p₂ lam₂ H₂ mu₂ := by
  rw [autonomyTime_def, autonomyTime_def]
  exact div_le_div₀ hB (by rw [effectiveAutonomyBuffer_def, effectiveAutonomyBuffer_def]; nlinarith)
    hmu₂ hmu

/-- **Worked example (lines 1001--1005)**: with $C_{\mathrm{op}} = 0.80$, $p_{\min} = 0.50$, and
$\lambda = 0.02/\mathrm{bit}$, the delegation process capacity is $15$ bits. -/
theorem worked_example_delegationProcessCapacity :
    delegationProcessCapacity (4 / 5) (1 / 2) (1 / 50) = 15 := by
  norm_num [delegationProcessCapacity_def]

/-- **Worked example (SDLC workflow, lines 1434--1438)**: with $C_{\mathrm{op}} = 0.86$,
$p_{\min} = 0.75$, $\lambda = 0.02/\mathrm{bit}$, $H(W) = 2.3$ bits, and $\mu_{\mathrm{eff}} =
0.012$, the effective buffer is $0.064 = 8 / 125$ and autonomy time is $16 / 3$. -/
theorem worked_example_sdlc_autonomyTime :
    effectiveAutonomyBuffer (43 / 50) (3 / 4) (1 / 50) (23 / 10) = 8 / 125 ∧
      autonomyTime (43 / 50) (3 / 4) (1 / 50) (23 / 10) (3 / 250) = 16 / 3 := by
  norm_num [effectiveAutonomyBuffer_def, autonomyTime_def]

/-- **Optimal human intervention schedule**: for `cost v ≥ 0` and `T_auto v > 0`,
$f^*(v) = 1 / T_{\mathrm{auto}}(v)$ is positive and minimizes total review cost. -/
theorem optimal_intervention_schedule_le {V : Type*} (s : Finset V) (cost T_auto f : V → ℝ)
    (hT : ∀ v ∈ s, 0 < T_auto v) (hcost : ∀ v ∈ s, 0 ≤ cost v)
    (hfreq : ∀ v ∈ s, 1 / T_auto v ≤ f v) :
    (∀ v ∈ s, 0 < 1 / T_auto v) ∧ ∑ v ∈ s, (1 / T_auto v) * cost v ≤ ∑ v ∈ s, f v * cost v :=
  ⟨fun v hv ↦ one_div_pos.mpr (hT v hv),
    Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right (hfreq v hv) (hcost v hv)⟩

/-- Heuristic node intervention priority score $S(v) = \mathrm{DC}(v) \times M^*(v) \times
\kappa(v)$. -/
def nodePriorityProxyScore (dc mStar kappa : ℝ) : ℝ := dc * mStar * kappa
/-- Unfolding of `nodePriorityProxyScore`. -/
lemma nodePriorityProxyScore_def (dc mStar kappa : ℝ) :
    nodePriorityProxyScore dc mStar kappa = dc * mStar * kappa := by rfl

/-- Downstream reachability count $\mathrm{DC}(v) = |\{w \in V \mid v \leadsto^* w\}|$ on $D$. -/
def dagDelegationCentrality {V : Type*} [Fintype V] (D : Digraph V) (v : V) : ℕ := by
  classical exact (Finset.univ.filter (Relation.ReflTransGen D.Adj v)).card
/-- Unfolding of `dagDelegationCentrality`. -/
lemma dagDelegationCentrality_def {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    dagDelegationCentrality D v =
      (by classical exact (Finset.univ.filter (Relation.ReflTransGen D.Adj v)).card) := by rfl

/-- In any finite acyclic digraph $D$, an arc $u \to v$ implies $\mathrm{DC}(v) < \mathrm{DC}(u)$.
-/
theorem dagDelegationCentrality_lt_of_adj {V : Type*} [Fintype V] {D : Digraph V}
    (hacyc : D.IsAcyclic) {u v : V} (huv : D.Adj u v) :
    dagDelegationCentrality D v < dagDelegationCentrality D u := by
  classical
  rw [dagDelegationCentrality_def, dagDelegationCentrality_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun w hw ↦ ?_) |>.mpr ⟨u, ?_, ?_⟩)
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      Relation.ReflTransGen.head huv (Finset.mem_filter.mp hw).2
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Relation.ReflTransGen.refl
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      fun hvu ↦ hacyc.not_transGen_self u (Relation.TransGen.head' huv hvu)

/-- DAG node priority score $S(v) = \mathrm{DC}_D(v) \cdot M^*(\sigma_{\mathrm{raw}}(v), c(v))
\cdot \kappa(v)$. -/
def dagNodePriorityScore {V : Type*} [Fintype V] (D : Digraph V) (σ_raw c kappa : V → ℝ)
    (v : V) : ℝ :=
  nodePriorityProxyScore (dagDelegationCentrality D v : ℝ) (maskingIndex (σ_raw v) (c v)) (kappa v)
/-- Unfolding of `dagNodePriorityScore`. -/
lemma dagNodePriorityScore_def {V : Type*} [Fintype V] (D : Digraph V) (σ_raw c kappa : V → ℝ)
    (v : V) : dagNodePriorityScore D σ_raw c kappa v = nodePriorityProxyScore
      (dagDelegationCentrality D v : ℝ) (maskingIndex (σ_raw v) (c v)) (kappa v) := by rfl

private lemma maskingIndex_nonneg_of_Ioc {σ c : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hc : 0 ≤ c) :
    0 ≤ maskingIndex σ c := by
  rw [maskingIndex_eq_one_add hσ0.ne']
  exact add_nonneg zero_le_one (div_nonneg (mul_nonneg (sub_nonneg.mpr hσ1) hc) hσ0.le)

/-- Nonnegativity of `dagNodePriorityScore` for $0 < \sigma_{\mathrm{raw}}(v) \le 1$,
$0 \le c(v)$, and $0 \le \kappa(v)$. -/
theorem dagNodePriorityScore_nonneg {V : Type*} [Fintype V] (D : Digraph V)
    (σ_raw c kappa : V → ℝ) {v : V} (hσ0 : 0 < σ_raw v) (hσ1 : σ_raw v ≤ 1) (hc : 0 ≤ c v)
    (hκ : 0 ≤ kappa v) : 0 ≤ dagNodePriorityScore D σ_raw c kappa v := by
  rw [dagNodePriorityScore_def, nodePriorityProxyScore_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (maskingIndex_nonneg_of_Ioc hσ0 hσ1 hc)) hκ

/-- Monotonicity of `dagNodePriorityScore`: increasing in $c(v)$ and $\kappa(v)$, and
decreasing in $\sigma_{\mathrm{raw}}(v)$. -/
theorem dagNodePriorityScore_mono {V : Type*} [Fintype V] (D : Digraph V)
    {σ₁ σ₂ c₁ c₂ κ₁ κ₂ : V → ℝ} {v : V} (hσ2 : 0 < σ₂ v) (hσ1 : σ₁ v ≤ 1) (hσ : σ₂ v ≤ σ₁ v)
    (hc1 : 0 ≤ c₁ v) (hc : c₁ v ≤ c₂ v) (hκ1 : 0 ≤ κ₁ v) (hκ : κ₁ v ≤ κ₂ v) :
    dagNodePriorityScore D σ₁ c₁ κ₁ v ≤ dagNodePriorityScore D σ₂ c₂ κ₂ v := by
  have hσ1_pos : 0 < σ₁ v := hσ2.trans_le hσ
  have hm1 := maskingIndex_nonneg_of_Ioc hσ1_pos hσ1 hc1
  have hm : maskingIndex (σ₁ v) (c₁ v) ≤ maskingIndex (σ₂ v) (c₂ v) := by
    rw [maskingIndex_eq_one_add hσ1_pos.ne', maskingIndex_eq_one_add hσ2.ne', add_le_add_iff_left,
      div_le_div_iff₀ hσ1_pos hσ2]
    have : (1 - σ₂ v) * c₂ v * σ₁ v - (1 - σ₁ v) * c₁ v * σ₂ v =
        (1 - σ₁ v) * σ₂ v * (c₂ v - c₁ v) + (σ₁ v - σ₂ v) * c₂ v := by ring
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hσ1) hσ2.le) (sub_nonneg.mpr hc),
      mul_nonneg (sub_nonneg.mpr hσ) (hc1.trans hc)]
  simp only [dagNodePriorityScore_def, nodePriorityProxyScore_def]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) hκ hκ1
    (mul_nonneg (Nat.cast_nonneg _) (hm1.trans hm))

/-- Strict upstream dominance along any arc $u \to v$ of an acyclic digraph $D$ for equal local
$(\sigma_{\mathrm{raw}}, c, \kappa)$ and $\kappa > 0$. -/
theorem dagNodePriorityScore_lt_of_adj {V : Type*} [Fintype V] {D : Digraph V}
    (hacyc : D.IsAcyclic) (σ_raw c kappa : V → ℝ) {u v : V} (huv : D.Adj u v)
    (hσeq : σ_raw u = σ_raw v) (hceq : c u = c v) (hκeq : kappa u = kappa v)
    (hσ0 : 0 < σ_raw v) (hσ1 : σ_raw v ≤ 1) (hc : 0 ≤ c v) (hκ : 0 < kappa v) :
    dagNodePriorityScore D σ_raw c kappa v < dagNodePriorityScore D σ_raw c kappa u := by
  have hdc : (dagDelegationCentrality D v : ℝ) < (dagDelegationCentrality D u : ℝ) :=
    Nat.cast_lt.mpr (dagDelegationCentrality_lt_of_adj hacyc huv)
  have hm_pos : 0 < maskingIndex (σ_raw v) (c v) := by
    rw [maskingIndex_eq_one_add hσ0.ne']
    linarith [div_nonneg (mul_nonneg (sub_nonneg.mpr hσ1) hc) hσ0.le]
  simp only [dagNodePriorityScore_def, nodePriorityProxyScore_def, hσeq, hceq, hκeq]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hdc hm_pos) hκ

end Papers.arxiv_2606_15563
end
