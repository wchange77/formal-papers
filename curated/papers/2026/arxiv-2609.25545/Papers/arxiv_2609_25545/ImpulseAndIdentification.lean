module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Pieter Johannes Andrée, "Identifiable
   Uniqueness of Impulsively Forced, Inert, and Stabilized Body Trajectories",
   arXiv:2609.25545, https://arxiv.org/abs/2609.25545. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25545.ResidualModel
public import Papers.arxiv_2609_25545.InnovationDynamics
public import Papers.arxiv_2609_25545.LagOneProjection
public import Papers.arxiv_2609_25545.KurtosisAndMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Order.Compact

/-!
# Local Impulse Responses, Joint Regime Reduction, and Class Consistency

Formalizes same-history local impulse responses (Proposition `prop:o4`, Remarks `rem:smodes` and
`rem:adoption`), weighted signature geometry and the detectable tracking-error floor (`sec:joint`,
Assumption `ass:resolution`), joint reduction and identifiable uniqueness (Corollary `cor:joint`),
nearest-signature class consistency (Corollary `cor:classconsistency`), and compact-parameter
extremum-criterion regime consistency (`sec:inference`) from `arXiv:2609.25545` using standard
Lean axioms.

## Source correspondence

- `\label{prop:o4}`, `\label{rem:adoption}`:
  `impulseLevelResponse`, `impulseLevelResponse_doubleIntegrator`, `impulseLevelResponse_inert`,
  `impulseLevelResponse_stabilized`, `impulseLevelResponse_unknown_size_absorption`,
  `impulseVarianceResponse`, `impulseVarianceResponse_inert_eq_zero`, `stabilizedImpulseVarResp`,
  `impulseVarianceResponse_stabilized_ae`, `stabilizedImpulseVarResp_neg`,
  `posDef_recoveryScaled_cov`, `antitone_stabilizedImpulseVarResp`,
  `tendsto_stabilizedImpulseVarResp`, `impulseVarianceResponse_constGain_ae`,
  `impulseVarianceResponse_referenceAdoption`.
- `\label{sec:joint}`, `\eqref{eq:resolution-gap}`,
  `\eqref{eq:tracking-floor}`, `\eqref{eq:signature-class-set}`:
  `weightedSupNorm`, `weightedSupNorm_equiv_norm`, `signatureDist`, `abs_signatureDist_sub_le`,
  `rivalResolutionGap`, `rivalResolutionGap_eq_inf_rival`, `compatibleRegimes`,
  `tolCompatibleRegimes`, `HasDetectableTrackingFloor`.
- `\label{cor:joint}`, `\eqref{eq:endpoint-reduction}`:
  `SatisfiesJointReduction`, `impulsive_not_satisfiesJointReduction`,
  `inert_satisfiesJointReduction`, `stabilized_satisfiesJointReduction_of_contrast`,
  `stabilized_satisfiesJointReduction_of_zero_lam`, `jointReduction_subset_inert_stabilized`,
  `o2_contrast_stabilized_pos_of_lam_pos`, `o2_contrast_stabilized_pos_iff_of_lam_zero`,
  `o2_contrast_stabilized_const_gain_pos_iff`, `o3_contrast_stabilized_pos`,
  `o4b_contrast_stabilized_pos`, `constGainLevel`, `inert_sub_constGainLevel_pos`,
  `population_regime_unique_of_jointReduction_and_contrast`, `observational_uniqueness_det`,
  `observational_uniqueness_prob`.
- `\label{cor:classconsistency}`, `\label{sec:inference}`:
  `IsNearestSignatureClassifier`, `classSeparationGap`,
  `mem_compatibleRegimes_of_weightedSupNorm_lt`, `tendsto_probReal_mem_compatibleRegimes`,
  `tendsto_probReal_eq_of_compatibleRegimes_singleton`,
  `tendsto_probReal_mem_pair_of_compatibleRegimes_pair`, `tendsto_probReal_enlargedSignature_eq`,
  `ae_eventually_mem_compatibleRegimes`, `populationSolutionSet`, `identifiedRegimeSet`,
  `tendsto_probReal_mem_identifiedRegimeSet`, `exists_threeRegime_identification_witness`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2609_25545

/-! ### Section 1: Proposition `prop:o4` — Local impulse level and variance responses -/

section ImpulseResponses

variable {Ω : Type*}

/-- Same-history local displacement level response along direction $u$:
$\mu_h(\mathcal{H}_0, \delta) = \mathbb{E}[\langle u, e^{\delta}_{t_0 + h} \rangle \mid m_0] -
\mathbb{E}[\langle u, e^{0}_{t_0 + h} \rangle \mid m_0]$. -/
noncomputable def impulseLevelResponse {mΩ : MeasurableSpace Ω} (μ : Measure[mΩ] Ω)
    (m₀ : MeasurableSpace Ω) (u : EuclideanSpace ℝ (Fin 3))
    (ePert eBase : Ω → EuclideanSpace ℝ (Fin 3)) (ω : Ω) : ℝ :=
  μ[fun z ↦ ⟪u, ePert z⟫_ℝ | m₀] ω - μ[fun z ↦ ⟪u, eBase z⟫_ℝ | m₀] ω

theorem impulseLevelResponse_def {mΩ : MeasurableSpace Ω} (μ : Measure[mΩ] Ω)
    (m₀ : MeasurableSpace Ω) (u : EuclideanSpace ℝ (Fin 3))
    (ePert eBase : Ω → EuclideanSpace ℝ (Fin 3)) :
    impulseLevelResponse μ m₀ u ePert eBase =
      fun ω ↦ μ[fun z ↦ ⟪u, ePert z⟫_ℝ | m₀] ω - μ[fun z ↦ ⟪u, eBase z⟫_ℝ | m₀] ω := by rfl

@[simp, grind =]
theorem impulseLevelResponse_apply {mΩ : MeasurableSpace Ω} (μ : Measure[mΩ] Ω)
    (m₀ : MeasurableSpace Ω) (u : EuclideanSpace ℝ (Fin 3))
    (ePert eBase : Ω → EuclideanSpace ℝ (Fin 3)) (ω : Ω) :
    impulseLevelResponse μ m₀ u ePert eBase ω =
      μ[fun z ↦ ⟪u, ePert z⟫_ℝ | m₀] ω - μ[fun z ↦ ⟪u, eBase z⟫_ℝ | m₀] ω := by rfl

/-- Tower-property centering: conditional centering given $m_1 \ge m$ implies conditional
centering given $m$. -/
theorem condExp_eq_zero_of_condExp_eq_zero_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m m₁ mΩ : MeasurableSpace Ω}
    {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] (hm : m ≤ m₁) (hm₁ : m₁ ≤ mΩ)
    {ε : Ω → E} (hε : μ[ε | m₁] =ᵐ[μ] 0) : μ[ε | m] =ᵐ[μ] 0 :=
  (condExp_condExp_of_le hm hm₁).symm.trans
    ((condExp_congr_ae hε).trans (EventuallyEq.of_eq condExp_zero))

private lemma integrable_inner_of_integrable {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    (u : EuclideanSpace ℝ (Fin 3)) {f : Ω → EuclideanSpace ℝ (Fin 3)} (hf : Integrable f μ) :
    Integrable (fun ω ↦ ⟪u, f ω⟫_ℝ) μ := by
  simpa only [Function.comp_def, innerSL_apply_apply] using (innerSL ℝ u).integrable_comp hf

private lemma condExp_inner_zero {m mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    (u : EuclideanSpace ℝ (Fin 3)) {f : Ω → EuclideanSpace ℝ (Fin 3)}
    (hf : Integrable f μ) (hf0 : μ[f | m] =ᵐ[μ] 0) : μ[fun z ↦ ⟪u, f z⟫_ℝ | m] =ᵐ[μ] 0 := by
  filter_upwards [((innerSL ℝ u).comp_condExp_comm (m := m) hf).symm, hf0] with ω h1 h2
  have h1' : μ[fun z ↦ ⟪u, f z⟫_ℝ | m] ω = ⟪u, μ[f | m] ω⟫_ℝ := h1
  change μ[fun z ↦ ⟪u, f z⟫_ℝ | m] ω = 0; rw [h1', h2, Pi.zero_apply, inner_zero_right]

private lemma condExp_inner_eq {m mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    (u : EuclideanSpace ℝ (Fin 3)) {f g : Ω → EuclideanSpace ℝ (Fin 3)}
    (hf : Integrable f μ) (hg : Integrable g μ) (heq : μ[f | m] =ᵐ[μ] μ[g | m]) :
    μ[fun z ↦ ⟪u, f z⟫_ℝ | m] =ᵐ[μ] μ[fun z ↦ ⟪u, g z⟫_ℝ | m] := by
  filter_upwards [((innerSL ℝ u).comp_condExp_comm (m := m) hf).symm,
    ((innerSL ℝ u).comp_condExp_comm (m := m) hg).symm, heq] with ω h1 h2 h3
  have h1' : μ[fun z ↦ ⟪u, f z⟫_ℝ | m] ω = ⟪u, μ[f | m] ω⟫_ℝ := h1
  have h2' : μ[fun z ↦ ⟪u, g z⟫_ℝ | m] ω = ⟪u, μ[g | m] ω⟫_ℝ := h2
  rw [h1', h2', h3]

private lemma integrable_inner_doubleIntegratorPropagate {mΩ : MeasurableSpace Ω}
    {μ : Measure[mΩ] Ω} (Δt : ℝ) (h : ℕ) (u : EuclideanSpace ℝ (Fin 3))
    {z₀ : Ω → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    {b ε : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} (hz₀ : Integrable z₀ μ)
    (hb : ∀ j < h, Integrable (b j) μ) (hε : ∀ j < h, Integrable (ε j) μ) :
    Integrable (fun ω ↦ ⟪u, (doubleIntegratorPropagate Δt (z₀ ω)
      (fun j ↦ b j ω + ε j ω) h).1⟫_ℝ) μ := by
  rw [show (fun ω ↦ ⟪u, (doubleIntegratorPropagate Δt (z₀ ω)
      (fun j ↦ b j ω + ε j ω) h).1⟫_ℝ) = fun ω ↦ ⟪u, (z₀ ω).1⟫_ℝ +
      ((h : ℝ) * Δt) * ⟪u, (z₀ ω).2⟫_ℝ + ∑ j ∈ Finset.range h,
        (((h - 1 - j : ℕ) : ℝ) * Δt) * (⟪u, b j ω⟫_ℝ + ⟪u, ε j ω⟫_ℝ) from funext fun _ ↦ by
    simp only [doubleIntegratorPropagate_fst, inner_add_right, inner_smul_right, inner_sum]]
  exact ((integrable_inner_of_integrable u hz₀.fst).add
    ((integrable_inner_of_integrable u hz₀.snd).const_mul _)).add
    (integrable_finsetSum _ fun j hj ↦ ((integrable_inner_of_integrable u
      (hb j (Finset.mem_range.mp hj))).add
      (integrable_inner_of_integrable u (hε j (Finset.mem_range.mp hj)))).const_mul _)

/-- Unknown-size absorption (`prop:o4`(i)): for $\eta > 0$, $\eta \|\delta\| h \Delta t =
\|\eta \delta\| h \Delta t$, so retained slope alone does not separate (I) and (S). -/
theorem impulseLevelResponse_unknown_size_absorption {η : ℝ} (hη : 0 < η)
    (δ : EuclideanSpace ℝ (Fin 3)) (h : ℕ) (Δt : ℝ) :
    η * ‖δ‖ * (h : ℝ) * Δt = ‖η • δ‖ * (h : ℝ) * Δt := by
  rw [norm_smul, Real.norm_of_nonneg hη.le]

section LevelResponses

variable {m mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
  (hm : m ≤ mΩ) (Δt : ℝ) (h : ℕ) {δ : EuclideanSpace ℝ (Fin 3)} (hδ : δ ≠ 0)
  {z₀ : Ω → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
  {bPert bBase εPert εBase : ℕ → Ω → EuclideanSpace ℝ (Fin 3)}
  (hz₀ : Integrable z₀ μ)
  (hbPert : ∀ j < h, Integrable (bPert j) μ) (hbBase : ∀ j < h, Integrable (bBase j) μ)
  (hεPert : ∀ j < h, Integrable (εPert j) μ) (hεBase : ∀ j < h, Integrable (εBase j) μ)
  (hbEq : ∀ j < h, μ[bPert j | m] =ᵐ[μ] μ[bBase j | m])
  (hεPert0 : ∀ j < h, μ[εPert j | m] =ᵐ[μ] 0) (hεBase0 : ∀ j < h, μ[εBase j | m] =ᵐ[μ] 0)

include hm hδ hz₀ hbPert hbBase hεPert hεBase hbEq hεPert0 hεBase0

/-- **Proposition `prop:o4`(i) (Local impulse level response, O4a)**: in the double-integrator
model, equal initial states, equal expected predictable inputs given $m$, and conditionally
centered future innovations given $m$ yield $\mu_h = \eta \|\delta\| h \Delta t$ a.e. -/
theorem impulseLevelResponse_doubleIntegrator (η : ℝ) :
    ∀ᵐ ω ∂μ, impulseLevelResponse μ m (‖δ‖⁻¹ • δ)
      (fun z ↦ (doubleIntegratorPropagate Δt (z₀ z + (0, η • δ))
        (fun j ↦ bPert j z + εPert j z) h).1)
      (fun z ↦ (doubleIntegratorPropagate Δt (z₀ z)
        (fun j ↦ bBase j z + εBase j z) h).1) ω = η * ‖δ‖ * (h : ℝ) * Δt := by
  set u : EuclideanSpace ℝ (Fin 3) := ‖δ‖⁻¹ • δ
  let ePert z := (doubleIntegratorPropagate Δt (z₀ z + (0, η • δ))
    (fun j ↦ bPert j z + εPert j z) h).1
  let eBase z := (doubleIntegratorPropagate Δt (z₀ z) (fun j ↦ bBase j z + εBase j z) h).1
  have hintP : Integrable (fun z ↦ ⟪u, ePert z⟫_ℝ) μ :=
    integrable_inner_doubleIntegratorPropagate Δt h u
      (hz₀.add (integrable_const (0, η • δ))) hbPert hεPert
  have hintB : Integrable (fun z ↦ ⟪u, eBase z⟫_ℝ) μ :=
    integrable_inner_doubleIntegratorPropagate Δt h u hz₀ hbBase hεBase
  let term : ℕ → Ω → ℝ := fun j z ↦ (((h - 1 - j : ℕ) : ℝ) * Δt) *
    ((⟪u, bPert j z⟫_ℝ - ⟪u, bBase j z⟫_ℝ) + (⟪u, εPert j z⟫_ℝ - ⟪u, εBase j z⟫_ℝ))
  have hdiff : (fun z ↦ ⟪u, ePert z⟫_ℝ - ⟪u, eBase z⟫_ℝ) =
      fun z ↦ (η * ‖δ‖ * (h : ℝ) * Δt) + ∑ j ∈ Finset.range h, term j z := funext fun z ↦ by
    have huδ : ⟪u, δ⟫_ℝ = ‖δ‖ := by
      simp only [u, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
      field_simp [norm_ne_zero_iff.mpr hδ]
    have hsub : ePert z - eBase z = (((h : ℝ) * Δt * η) • δ) + ∑ j ∈ Finset.range h,
        (((h - 1 - j : ℕ) : ℝ) * Δt) • ((bPert j z - bBase j z) + (εPert j z - εBase j z)) := by
      have hr (p q r s₁ s₂ : EuclideanSpace ℝ (Fin 3)) :
          (p + (q + r) + s₁) - (p + q + s₂) = r + (s₁ - s₂) := by abel
      simp only [ePert, eBase, doubleIntegratorPropagate_fst, Prod.fst_add, Prod.snd_add,
        add_zero, smul_add, smul_smul]
      rw [hr, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_sub]; abel)
    rw [← inner_sub_right, hsub, inner_add_right, inner_smul_right, huδ, inner_sum]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by
      simp only [term, inner_smul_right, inner_add_right, inner_sub_right])
  have hterm_int : ∀ j ∈ Finset.range h, Integrable (term j) μ := fun j hj ↦
    let hjlt := Finset.mem_range.mp hj
    (((integrable_inner_of_integrable u (hbPert j hjlt)).sub
      (integrable_inner_of_integrable u (hbBase j hjlt))).add
      ((integrable_inner_of_integrable u (hεPert j hjlt)).sub
      (integrable_inner_of_integrable u (hεBase j hjlt)))).const_mul _
  have hterm_ce : ∀ j ∈ Finset.range h, μ[term j | m] =ᵐ[μ] 0 := fun j hj ↦ by
    have hjlt := Finset.mem_range.mp hj
    have hbP_i := integrable_inner_of_integrable u (hbPert j hjlt)
    have hbB_i := integrable_inner_of_integrable u (hbBase j hjlt)
    have hεP_i := integrable_inner_of_integrable u (hεPert j hjlt)
    have hεB_i := integrable_inner_of_integrable u (hεBase j hjlt)
    filter_upwards [condExp_smul (μ := μ) (((h - 1 - j : ℕ) : ℝ) * Δt)
        (fun z ↦ (⟪u, bPert j z⟫_ℝ - ⟪u, bBase j z⟫_ℝ) +
          (⟪u, εPert j z⟫_ℝ - ⟪u, εBase j z⟫_ℝ)) m,
      condExp_add (hbP_i.sub hbB_i) (hεP_i.sub hεB_i) m, condExp_sub hbP_i hbB_i m,
      condExp_sub hεP_i hεB_i m,
      condExp_inner_eq u (hbPert j hjlt) (hbBase j hjlt) (hbEq j hjlt),
      condExp_inner_zero u (hεPert j hjlt) (hεPert0 j hjlt),
      condExp_inner_zero u (hεBase j hjlt) (hεBase0 j hjlt)] with ω h1 h2 h3 h4 h5 h6 h7
    change μ[(((h - 1 - j : ℕ) : ℝ) * Δt) • _ | m] ω = 0
    rw [h1, Pi.smul_apply, smul_eq_mul]
    change (((h - 1 - j : ℕ) : ℝ) * Δt) *
      μ[((fun z ↦ ⟪u, bPert j z⟫_ℝ) - (fun z ↦ ⟪u, bBase j z⟫_ℝ)) +
        ((fun z ↦ ⟪u, εPert j z⟫_ℝ) - (fun z ↦ ⟪u, εBase j z⟫_ℝ)) | m] ω = 0
    rw [h2, Pi.add_apply, h3, h4, Pi.sub_apply, Pi.sub_apply, h5, h6, h7]; simp
  have hsum_ce : μ[∑ j ∈ Finset.range h, term j | m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_finsetSum hterm_int m,
      ae_all_iff.mpr fun j : Fin h ↦ hterm_ce j.1 (Finset.mem_range.mpr j.2)] with ω h1 h2
    rw [h1, Finset.sum_apply]; exact Finset.sum_eq_zero fun j hj ↦ h2 ⟨j, Finset.mem_range.mp hj⟩
  filter_upwards [condExp_sub hintP hintB m,
    condExp_add (integrable_const (η * ‖δ‖ * (h : ℝ) * Δt))
      (integrable_finsetSum _ hterm_int) m, hsum_ce] with ω hsub_ω hadd_ω hsum_ω
  rw [impulseLevelResponse_apply]
  change (μ[fun z ↦ ⟪u, ePert z⟫_ℝ | m] - μ[fun z ↦ ⟪u, eBase z⟫_ℝ | m]) ω = _
  rw [← hsub_ω, show ((fun z ↦ ⟪u, ePert z⟫_ℝ) - (fun z ↦ ⟪u, eBase z⟫_ℝ)) =
      (fun _ ↦ η * ‖δ‖ * (h : ℝ) * Δt) + (fun z ↦ ∑ j ∈ Finset.range h, term j z) from hdiff,
    hadd_ω, Pi.add_apply, condExp_const hm,
    show (fun z ↦ ∑ j ∈ Finset.range h, term j z) = ∑ j ∈ Finset.range h, term j from
      funext fun _ ↦ by simp, hsum_ω, Pi.zero_apply, add_zero]

/-- Specialization of `prop:o4`(i) to the inert regime ($\eta = 1$). -/
theorem impulseLevelResponse_inert :
    ∀ᵐ ω ∂μ, impulseLevelResponse μ m (‖δ‖⁻¹ • δ)
      (fun z ↦ (doubleIntegratorPropagate Δt (z₀ z + (0, δ))
        (fun j ↦ bPert j z + εPert j z) h).1)
      (fun z ↦ (doubleIntegratorPropagate Δt (z₀ z)
        (fun j ↦ bBase j z + εBase j z) h).1) ω = ‖δ‖ * (h : ℝ) * Δt := by
  simpa only [one_smul, one_mul] using
    impulseLevelResponse_doubleIntegrator hm Δt h hδ hz₀ hbPert hbBase hεPert hεBase
      hbEq hεPert0 hεBase0 1

/-- Specialization of `prop:o4`(i) to the stabilized regime with onset retention
$\eta \in (0, 1]$ and $\Delta t \ge 0$. -/
theorem impulseLevelResponse_stabilized (hΔt : 0 ≤ Δt) {η : ℝ} (hη : η ∈ Set.Ioc 0 1) :
    ∀ᵐ ω ∂μ,
      let μS := impulseLevelResponse μ m (‖δ‖⁻¹ • δ)
        (fun z ↦ (doubleIntegratorPropagate Δt (z₀ z + (0, η • δ))
          (fun j ↦ bPert j z + εPert j z) h).1)
        (fun z ↦ (doubleIntegratorPropagate Δt (z₀ z)
          (fun j ↦ bBase j z + εBase j z) h).1) ω
      μS = η * ‖δ‖ * (h : ℝ) * Δt ∧ μS = ‖η • δ‖ * (h : ℝ) * Δt ∧
        μS ≤ ‖δ‖ * (h : ℝ) * Δt := by
  filter_upwards [impulseLevelResponse_doubleIntegrator hm Δt h hδ hz₀ hbPert hbBase
    hεPert hεBase hbEq hεPert0 hεBase0 η] with ω hω
  refine ⟨hω, hω.trans (impulseLevelResponse_unknown_size_absorption hη.1 δ h Δt), ?_⟩
  have hnn : 0 ≤ ‖δ‖ * (h : ℝ) * Δt := by positivity
  rw [hω]; nlinarith [hη.2]

end LevelResponses

/-- Both conditional covariances $(1 - K)^2 V_0$ and $V_0$ remain positive definite for
$K \ne 1$ and $V_0 \succ 0$ (`proof:o4`). -/
theorem posDef_recoveryScaled_cov {ι : Type*} {K : ℝ} {V₀ : Matrix ι ι ℝ}
    (hK : K ≠ 1) (hV₀ : V₀.PosDef) : ((1 - K) ^ 2 • V₀).PosDef :=
  hV₀.smul (sq_pos_of_ne_zero (sub_ne_zero.mpr hK.symm))

section VarianceResponses

variable {ι : Type*} [Fintype ι] {m mΩ : MeasurableSpace Ω}

/-- Same-history conditional-variance impulse response
$v_h(\mathcal{H}_0, \delta) = \mathbb{E}[\mathrm{tr}\,H_{t_0+h}^{\delta} \mid m] -
\mathbb{E}[\mathrm{tr}\,H_{t_0+h}^{0} \mid m]$. -/
noncomputable def impulseVarianceResponse (μ : Measure[mΩ] Ω) (m : MeasurableSpace Ω)
    (HPert HBase : Ω → Matrix ι ι ℝ) (ω : Ω) : ℝ :=
  μ[fun z ↦ (HPert z).trace | m] ω - μ[fun z ↦ (HBase z).trace | m] ω

theorem impulseVarianceResponse_def (μ : Measure[mΩ] Ω) (m : MeasurableSpace Ω)
    (HPert HBase : Ω → Matrix ι ι ℝ) : impulseVarianceResponse μ m HPert HBase =
      fun ω ↦ μ[fun z ↦ (HPert z).trace | m] ω - μ[fun z ↦ (HBase z).trace | m] ω := by rfl

@[simp, grind =]
theorem impulseVarianceResponse_apply (μ : Measure[mΩ] Ω) (m : MeasurableSpace Ω)
    (HPert HBase : Ω → Matrix ι ι ℝ) (ω : Ω) : impulseVarianceResponse μ m HPert HBase ω =
      μ[fun z ↦ (HPert z).trace | m] ω - μ[fun z ↦ (HBase z).trace | m] ω := by rfl

private lemma condExp_trace_const_ae {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {H : Ω → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} (hH : H =ᵐ[μ] fun _ ↦ M) :
    μ[fun z ↦ (H z).trace | m] =ᵐ[μ] fun _ ↦ M.trace :=
  (condExp_congr_ae (hH.mono fun _ h ↦ by rw [h])).trans
    (EventuallyEq.of_eq (condExp_const hm _))

/-- **Proposition `prop:o4`(ii), inert case ($v_h^{\mathrm{I}} = 0$)**: under Assumption `ass:A2`,
equal conditional expected exogenous covariance traces yield zero variance response a.e. -/
theorem impulseVarianceResponse_inert_eq_zero {W : Type*} {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    (C : Matrix ι ι ℝ) (G : W → Matrix ι ι ℝ) (WPert WBase : Ω → W)
    (hGP : Integrable (fun ω ↦ (G (WPert ω)).trace) μ)
    (hGB : Integrable (fun ω ↦ (G (WBase ω)).trace) μ)
    (hEq : μ[fun ω ↦ (G (WPert ω)).trace | m] =ᵐ[μ] μ[fun ω ↦ (G (WBase ω)).trace | m]) :
    impulseVarianceResponse μ m (fun ω ↦ inertExogenousCov C (G (WPert ω)))
      (fun ω ↦ inertExogenousCov C (G (WBase ω))) =ᵐ[μ] 0 := by
  have htr (X : Ω → W) : (fun z ↦ (inertExogenousCov C (G (X z))).trace) =
      (fun _ ↦ C.trace) + (fun z ↦ (G (X z)).trace) :=
    funext fun _ ↦ by simp [inertExogenousCov_def, Matrix.trace_add]
  filter_upwards [condExp_add (integrable_const C.trace) hGP m,
    condExp_add (integrable_const C.trace) hGB m, hEq] with ω h1 h2 h3
  rw [impulseVarianceResponse_apply, htr WPert, htr WBase, h1, h2, Pi.add_apply, Pi.add_apply, h3,
    sub_self]; rfl

/-- Population/conditional-law version of $v_h^{\mathrm{I}} = 0$: identically distributed quiet
environments give zero expected exogenous covariance trace difference. -/
theorem impulseVarianceResponse_inert_unconditional_eq_zero {W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace W] {μ : Measure Ω} (C : Matrix ι ι ℝ) (G : W → Matrix ι ι ℝ)
    {WPert WBase : Ω → W} (hIdent : IdentDistrib WPert WBase μ μ)
    (hmeas : Measurable (fun w ↦ (inertExogenousCov C (G w)).trace)) :
    (∫ ω, (inertExogenousCov C (G (WPert ω))).trace ∂μ) -
      (∫ ω, (inertExogenousCov C (G (WBase ω))).trace ∂μ) = 0 := by
  have heq := (hIdent.comp hmeas).integral_eq; dsimp only [Function.comp_def] at heq
  rw [heq, sub_self]

/-- Algebraic reaction-gain conditional-variance response
$v_h^{\mathrm{S}} = \mathrm{tr}[(1 - K)^2 V_0] - \mathrm{tr}\,V_0$. -/
def stabilizedImpulseVarResp (K : ℝ) (V₀ : Matrix ι ι ℝ) : ℝ :=
  ((1 - K) ^ 2 • V₀).trace - V₀.trace

theorem stabilizedImpulseVarResp_def (K : ℝ) (V₀ : Matrix ι ι ℝ) :
    stabilizedImpulseVarResp K V₀ = ((1 - K) ^ 2 • V₀).trace - V₀.trace := by rfl

theorem stabilizedImpulseVarResp_eq_sq_sub_one (K : ℝ) (V₀ : Matrix ι ι ℝ) :
    stabilizedImpulseVarResp K V₀ = ((1 - K) ^ 2 - 1) * V₀.trace := by
  rw [stabilizedImpulseVarResp_def, Matrix.trace_smul, smul_eq_mul]; ring

theorem stabilizedImpulseVarResp_eq_neg (K : ℝ) (V₀ : Matrix ι ι ℝ) :
    stabilizedImpulseVarResp K V₀ = -(K * (2 - K) * V₀.trace) := by
  rw [stabilizedImpulseVarResp_eq_sq_sub_one]; ring

@[simp, grind =]
theorem stabilizedImpulseVarResp_zero (V₀ : Matrix ι ι ℝ) :
    stabilizedImpulseVarResp 0 V₀ = 0 := by simp [stabilizedImpulseVarResp_eq_neg]

/-- Bridge from `impulseVarianceResponse` to `stabilizedImpulseVarResp`. -/
theorem impulseVarianceResponse_stabilized_ae {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (K : ℝ) (V₀ : Matrix ι ι ℝ) {HPert HBase : Ω → Matrix ι ι ℝ}
    (hP : HPert =ᵐ[μ] fun _ ↦ (1 - K) ^ 2 • V₀) (hB : HBase =ᵐ[μ] fun _ ↦ V₀) :
    impulseVarianceResponse μ m HPert HBase =ᵐ[μ] fun _ ↦ stabilizedImpulseVarResp K V₀ := by
  filter_upwards [condExp_trace_const_ae hm hP, condExp_trace_const_ae hm hB] with ω h1 h2
  rw [impulseVarianceResponse_apply, h1, h2, stabilizedImpulseVarResp_def]

/-- Strict negativity of `stabilizedImpulseVarResp` for $K \in (0, 1)$ and $V_0 \succ 0$. -/
theorem stabilizedImpulseVarResp_neg [Nonempty ι] {K : ℝ} {V₀ : Matrix ι ι ℝ}
    (hK0 : 0 < K) (hK1 : K < 1) (hV₀ : V₀.PosDef) : stabilizedImpulseVarResp K V₀ < 0 := by
  rw [stabilizedImpulseVarResp_eq_neg]
  nlinarith [mul_pos (mul_pos hK0 (show 0 < 2 - K by linarith)) hV₀.trace_pos]

/-- Monotonicity (`prop:o4`(ii)): $h \mapsto v_h^{\mathrm{S}}$ is antitone along a nondecreasing
gain path $K(h) \in [0, 1]$ whenever $\mathrm{tr}\,V_0 \ge 0$. -/
theorem antitone_stabilizedImpulseVarResp {K : ℕ → ℝ} {V₀ : Matrix ι ι ℝ}
    (hmono : Monotone K) (hK : ∀ h, K h ∈ Set.Icc 0 1) (hV₀ : 0 ≤ V₀.trace) :
    Antitone (fun h ↦ stabilizedImpulseVarResp (K h) V₀) := fun h₁ h₂ hle ↦ by
  dsimp only; rw [stabilizedImpulseVarResp_eq_sq_sub_one, stabilizedImpulseVarResp_eq_sq_sub_one]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_le_pow_left₀
    (sub_nonneg.mpr (hK h₂).2) (sub_le_sub_left (hmono hle) 1) 2) 1) hV₀

/-- Idealized asymptotic limit (`prop:o4`(ii)): $K(h) \to K_{\max} \in (0, 1)$ implies
$v_h^{\mathrm{S}} \to -K_{\max}(2 - K_{\max})\,\mathrm{tr}\,V_0 < 0$. -/
theorem tendsto_stabilizedImpulseVarResp [Nonempty ι] {K : ℕ → ℝ} {Kmax : ℝ} {V₀ : Matrix ι ι ℝ}
    (hlim : Tendsto K atTop (𝓝 Kmax)) (hKmax : Kmax ∈ Set.Ioo 0 1) (hV₀ : V₀.PosDef) :
    Tendsto (fun h ↦ stabilizedImpulseVarResp (K h) V₀) atTop
        (𝓝 (-(Kmax * (2 - Kmax) * V₀.trace))) ∧ -(Kmax * (2 - Kmax) * V₀.trace) < 0 := by
  refine ⟨?_, by simpa [stabilizedImpulseVarResp_eq_neg] using
    stabilizedImpulseVarResp_neg hKmax.1 hKmax.2 hV₀⟩
  rw [show (fun h ↦ stabilizedImpulseVarResp (K h) V₀) =
    fun h ↦ -(K h * (2 - K h) * V₀.trace) from funext fun _ ↦ stabilizedImpulseVarResp_eq_neg _ _]
  exact ((hlim.mul (tendsto_const_nhds.sub hlim)).mul tendsto_const_nhds).neg

/-- Remark `rem:smodes`: identical constant gain $K$ in both continuations yields zero impulse
variance response a.e. -/
theorem impulseVarianceResponse_constGain_ae {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (K : ℝ) (V₀ : Matrix ι ι ℝ) {HPert HBase : Ω → Matrix ι ι ℝ}
    (hP : HPert =ᵐ[μ] fun _ ↦ (1 - K) ^ 2 • V₀) (hB : HBase =ᵐ[μ] fun _ ↦ (1 - K) ^ 2 • V₀) :
    impulseVarianceResponse μ m HPert HBase =ᵐ[μ] 0 := by
  filter_upwards [condExp_trace_const_ae hm hP, condExp_trace_const_ae hm hB] with ω h1 h2
  rw [impulseVarianceResponse_apply, h1, h2, sub_self]; rfl

/-- Remark `rem:adoption`: deterministic translation $c$ of the recovery-scaled velocity
innovation leaves `condCovMatrix` unchanged and preserves `stabilizedImpulseVarResp K V₀` a.e. -/
theorem impulseVarianceResponse_referenceAdoption {μ : Measure[mΩ] Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (K : ℝ) (V₀ : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι)
    {rPert rBase : Ω → EuclideanSpace ℝ ι} (hrP : MemLp rPert 2 μ)
    (hVP : condCovMatrix μ m rPert rPert =ᵐ[μ] fun _ ↦ V₀)
    (hVB : condCovMatrix μ m rBase rBase =ᵐ[μ] fun _ ↦ V₀) :
    let εPert := (fun _ ↦ c) + recoveryScaledInput (fun _ ↦ K) rPert
    let εBase := recoveryScaledInput 0 rBase
    (condCovMatrix μ m εPert εPert =ᵐ[μ] fun _ ↦ (1 - K) ^ 2 • V₀) ∧
      impulseVarianceResponse μ m
        (condCovMatrix μ m εPert εPert) (condCovMatrix μ m εBase εBase) =ᵐ[μ]
          fun _ ↦ stabilizedImpulseVarResp K V₀ := by
  intro εPert εBase
  have hrecP : MemLp (recoveryScaledInput (fun _ ↦ K) rPert) 2 μ := by
    rw [recoveryScaledInput_const]; exact hrP.const_smul (1 - K)
  have hcovP : condCovMatrix μ m εPert εPert =ᵐ[μ] fun _ ↦ (1 - K) ^ 2 • V₀ := by
    filter_upwards [condCovMatrix_add_predictable (m := m) hm (memLp_const c) hrecP
        aestronglyMeasurable_const,
      condCovMatrix_recoveryScaledInput (m := m) hm (K := fun _ ↦ K) (M := |K|)
        aestronglyMeasurable_const (fun _ ↦ le_rfl) hrP, hVP] with ω h1 h2 h3
    rw [h1, h2, h3]
  exact ⟨hcovP, impulseVarianceResponse_stabilized_ae hm K V₀ hcovP
    (by simpa [εBase, recoveryScaledInput_zero] using hVB)⟩

end VarianceResponses

end ImpulseResponses

/-! ### Section 2: Weighted signature geometry, resolution gap, and tracking floor -/

section WeightedNormAndDist

variable {m : ℕ} [NeZero m] {a : Fin m → ℝ}

/-- Dimensionless weighted sup norm $\|x\|_a = \max_{1 \le j \le m} |x_j| / a_j$ on $\mathbb{R}^m$
(`sec:joint`). -/
noncomputable def weightedSupNorm (a x : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ |x j| / a j

theorem weightedSupNorm_def (a x : Fin m → ℝ) :
    weightedSupNorm a x = Finset.univ.sup' Finset.univ_nonempty fun j ↦ |x j| / a j := by rfl

theorem le_weightedSupNorm (a x : Fin m → ℝ) (j : Fin m) : |x j| / a j ≤ weightedSupNorm a x :=
  Finset.le_sup' (f := fun k ↦ |x k| / a k) (Finset.mem_univ j)

theorem weightedSupNorm_le_iff (a x : Fin m → ℝ) {r : ℝ} :
    weightedSupNorm a x ≤ r ↔ ∀ j, |x j| / a j ≤ r := by
  simp [weightedSupNorm_def, Finset.sup'_le_iff]

@[simp, grind =]
theorem weightedSupNorm_zero (a : Fin m → ℝ) : weightedSupNorm a 0 = 0 :=
  le_antisymm ((weightedSupNorm_le_iff a 0).mpr fun _ ↦ by simp)
    (by simpa using le_weightedSupNorm a 0 0)

@[simp, grind =]
theorem weightedSupNorm_neg (a x : Fin m → ℝ) : weightedSupNorm a (-x) = weightedSupNorm a x := by
  simp only [weightedSupNorm_def, Pi.neg_apply, abs_neg]

theorem weightedSupNorm_sub_comm (a x y : Fin m → ℝ) :
    weightedSupNorm a (x - y) = weightedSupNorm a (y - x) := by
  rw [← weightedSupNorm_neg a (x - y), neg_sub]

theorem weightedSupNorm_nonneg (ha : ∀ j, 0 < a j) (x : Fin m → ℝ) : 0 ≤ weightedSupNorm a x :=
  (div_nonneg (abs_nonneg (x 0)) (ha 0).le).trans (le_weightedSupNorm a x 0)

theorem weightedSupNorm_eq_zero_iff (ha : ∀ j, 0 < a j) (x : Fin m → ℝ) :
    weightedSupNorm a x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ h ▸ weightedSupNorm_zero a⟩
  have h0 := le_antisymm ((le_weightedSupNorm a x j).trans h.le)
    (div_nonneg (abs_nonneg _) (ha j).le)
  exact abs_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (ha j).ne')

theorem weightedSupNorm_add_le (ha : ∀ j, 0 < a j) (x y : Fin m → ℝ) :
    weightedSupNorm a (x + y) ≤ weightedSupNorm a x + weightedSupNorm a y :=
  (weightedSupNorm_le_iff a (x + y)).mpr fun j ↦
    ((div_le_div_of_nonneg_right (abs_add_le _ _) (ha j).le).trans_eq (add_div _ _ _)).trans
      (add_le_add (le_weightedSupNorm a x j) (le_weightedSupNorm a y j))

theorem weightedSupNorm_sub_le_add (ha : ∀ j, 0 < a j) (x y z : Fin m → ℝ) :
    weightedSupNorm a (x - z) ≤ weightedSupNorm a (x - y) + weightedSupNorm a (y - z) := by
  simpa only [sub_add_sub_cancel] using weightedSupNorm_add_le ha (x - y) (y - z)

theorem abs_weightedSupNorm_sub_le (ha : ∀ j, 0 < a j) (x y : Fin m → ℝ) :
    |weightedSupNorm a x - weightedSupNorm a y| ≤ weightedSupNorm a (x - y) := by
  have h1 := weightedSupNorm_add_le ha (y - x) x
  have h2 := weightedSupNorm_add_le ha (x - y) y
  rw [sub_add_cancel, weightedSupNorm_sub_comm] at h1; rw [sub_add_cancel] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Norm equivalence between `weightedSupNorm a` and `‖·‖` on `Fin m → ℝ` for positive scales. -/
theorem weightedSupNorm_equiv_norm (ha : ∀ j, 0 < a j) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : Fin m → ℝ,
      c₁ * ‖x‖ ≤ weightedSupNorm a x ∧ weightedSupNorm a x ≤ c₂ * ‖x‖ := by
  set aMax := Finset.univ.sup' Finset.univ_nonempty a
  set aMin := Finset.univ.inf' Finset.univ_nonempty a
  have haMax : 0 < aMax := (ha 0).trans_le (Finset.le_sup' (f := a) (Finset.mem_univ 0))
  have haMin : 0 < aMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ ha j
  refine ⟨aMax⁻¹, inv_pos.mpr haMax, aMin⁻¹, inv_pos.mpr haMin, fun x ↦ ⟨?_, ?_⟩⟩
  · have hle : ‖x‖ ≤ aMax * weightedSupNorm a x :=
      (pi_norm_le_iff_of_nonneg (mul_nonneg haMax.le (weightedSupNorm_nonneg ha x))).mpr fun j ↦
        by
          rw [Real.norm_eq_abs]
          have h1 := (div_le_div_of_nonneg_left (abs_nonneg _) (ha j)
            (Finset.le_sup' (f := a) (Finset.mem_univ j))).trans (le_weightedSupNorm a x j)
          rwa [div_le_iff₀ haMax, mul_comm] at h1
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr haMax.le)).trans_eq
      (by field_simp [haMax.ne'])
  · exact (weightedSupNorm_le_iff a x).mpr fun j ↦
      ((div_le_div_of_nonneg_right (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j)
        (ha j).le).trans (div_le_div_of_nonneg_left (norm_nonneg x) haMin
          (Finset.inf'_le (f := a) (Finset.mem_univ j)))).trans_eq (div_eq_inv_mul _ _)

/-- Distance $D_S(x) = \inf_{u \in S} \|x - u\|_a$ from $x \in \mathbb{R}^m$ to $S$. -/
noncomputable def signatureDist (a : Fin m → ℝ) (S : Set (Fin m → ℝ)) (x : Fin m → ℝ) : ℝ :=
  sInf ((fun u ↦ weightedSupNorm a (x - u)) '' S)

theorem signatureDist_def (a : Fin m → ℝ) (S : Set (Fin m → ℝ)) (x : Fin m → ℝ) :
    signatureDist a S x = sInf ((fun u ↦ weightedSupNorm a (x - u)) '' S) := by rfl

theorem signatureDist_nonneg (ha : ∀ j, 0 < a j) (S : Set (Fin m → ℝ)) (x : Fin m → ℝ) :
    0 ≤ signatureDist a S x :=
  Real.sInf_nonneg fun _ ⟨_, _, hu⟩ ↦ hu ▸ weightedSupNorm_nonneg ha _

theorem signatureDist_le_of_mem (ha : ∀ j, 0 < a j) {S : Set (Fin m → ℝ)} {u : Fin m → ℝ}
    (hu : u ∈ S) (x : Fin m → ℝ) : signatureDist a S x ≤ weightedSupNorm a (x - u) :=
  csInf_le ⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ weightedSupNorm_nonneg ha _⟩ ⟨u, hu, rfl⟩

theorem signatureDist_eq_zero_of_mem (ha : ∀ j, 0 < a j) {S : Set (Fin m → ℝ)} {x : Fin m → ℝ}
    (hx : x ∈ S) : signatureDist a S x = 0 :=
  le_antisymm (by simpa [sub_self] using signatureDist_le_of_mem ha hx x)
    (signatureDist_nonneg ha S x)

theorem le_signatureDist_iff (ha : ∀ j, 0 < a j) {S : Set (Fin m → ℝ)} (hS : S.Nonempty)
    (x : Fin m → ℝ) {r : ℝ} : r ≤ signatureDist a S x ↔ ∀ u ∈ S, r ≤ weightedSupNorm a (x - u) :=
  ⟨fun h _ hu ↦ h.trans (signatureDist_le_of_mem ha hu x),
   fun h ↦ le_csInf (hS.image _) fun _ ⟨u, hu, heq⟩ ↦ heq ▸ h u hu⟩

/-- 1-Lipschitz continuity of `signatureDist` (`proof:classconsistency`). -/
theorem abs_signatureDist_sub_le (ha : ∀ j, 0 < a j) {S : Set (Fin m → ℝ)} (hS : S.Nonempty)
    (x y : Fin m → ℝ) :
    |signatureDist a S x - signatureDist a S y| ≤ weightedSupNorm a (x - y) := by
  have hstep (p q : Fin m → ℝ) :
      signatureDist a S p - signatureDist a S q ≤ weightedSupNorm a (p - q) := by
    have hle : signatureDist a S p - weightedSupNorm a (p - q) ≤ signatureDist a S q :=
      (le_signatureDist_iff ha hS q).mpr fun u hu ↦ by
        linarith [signatureDist_le_of_mem ha hu p, weightedSupNorm_sub_le_add ha p q u]
    linarith
  have hsym := hstep y x; rw [weightedSupNorm_sub_comm] at hsym
  exact abs_le.mpr ⟨by linarith, hstep x y⟩

/-- Rival resolution gap (`eq:resolution-gap`):
$\delta_R(s) = \inf_{u \in \bigcup_{R' \ne R} \mathcal{S}_{R'}} \|s - u\|_a$. -/
noncomputable def rivalResolutionGap (a : Fin m → ℝ)
    (S : DynamicalRegime → Set (Fin m → ℝ)) (R : DynamicalRegime) (s : Fin m → ℝ) : ℝ :=
  sInf ((fun u ↦ weightedSupNorm a (s - u)) '' ⋃ (R' : DynamicalRegime) (_ : R' ≠ R), S R')

theorem rivalResolutionGap_def (a : Fin m → ℝ) (S : DynamicalRegime → Set (Fin m → ℝ))
    (R : DynamicalRegime) (s : Fin m → ℝ) : rivalResolutionGap a S R s =
      sInf ((fun u ↦ weightedSupNorm a (s - u)) ''
        ⋃ (R' : DynamicalRegime) (_ : R' ≠ R), S R') := by rfl

theorem rivalResolutionGap_nonneg (ha : ∀ j, 0 < a j) (S : DynamicalRegime → Set (Fin m → ℝ))
    (R : DynamicalRegime) (s : Fin m → ℝ) : 0 ≤ rivalResolutionGap a S R s :=
  Real.sInf_nonneg fun _ ⟨_, _, hu⟩ ↦ hu ▸ weightedSupNorm_nonneg ha _

theorem rivalResolutionGap_le_of_mem (ha : ∀ j, 0 < a j) (S : DynamicalRegime → Set (Fin m → ℝ))
    {R R' : DynamicalRegime} (hR' : R' ≠ R) {u : Fin m → ℝ} (hu : u ∈ S R') (s : Fin m → ℝ) :
    rivalResolutionGap a S R s ≤ weightedSupNorm a (s - u) :=
  csInf_le ⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ weightedSupNorm_nonneg ha _⟩
    ⟨u, Set.mem_iUnion₂.mpr ⟨R', hR', hu⟩, rfl⟩

theorem rivalResolutionGap_le_signatureDist (ha : ∀ j, 0 < a j)
    (S : DynamicalRegime → Set (Fin m → ℝ)) {R R' : DynamicalRegime} (hR' : R' ≠ R)
    (hS' : (S R').Nonempty) (s : Fin m → ℝ) :
    rivalResolutionGap a S R s ≤ signatureDist a (S R') s :=
  (le_signatureDist_iff ha hS' s).mpr fun _ hu ↦ rivalResolutionGap_le_of_mem ha S hR' hu s

/-- Removing any single regime from `DynamicalRegime` leaves a nonempty set of rivals. -/
theorem erase_dynamicalRegime_nonempty (R : DynamicalRegime) :
    (Finset.univ.erase R).Nonempty := by
  cases R <;> [exact ⟨.impulsive, by simp⟩; exact ⟨.inert, by simp⟩; exact ⟨.inert, by simp⟩]

/-- The rival resolution gap equals the minimum signature distance to rival regimes $R' \ne R$. -/
theorem rivalResolutionGap_eq_inf_rival (ha : ∀ j, 0 < a j)
    (S : DynamicalRegime → Set (Fin m → ℝ)) (R : DynamicalRegime)
    (hS : ∀ R' ≠ R, (S R').Nonempty) (s : Fin m → ℝ) :
    rivalResolutionGap a S R s = (Finset.univ.erase R).inf' (erase_dynamicalRegime_nonempty R)
      (fun R' ↦ signatureDist a (S R') s) := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro R' hR'
    have hne := (Finset.mem_erase.mp hR').1
    exact rivalResolutionGap_le_signatureDist ha S hne (hS R' hne) s
  · obtain ⟨R₁, hR₁⟩ := erase_dynamicalRegime_nonempty R
    have hne₁ := (Finset.mem_erase.mp hR₁).1; obtain ⟨u₁, hu₁⟩ := hS R₁ hne₁
    refine le_csInf ⟨weightedSupNorm a (s - u₁), u₁, Set.mem_iUnion₂.mpr ⟨R₁, hne₁, hu₁⟩, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩; obtain ⟨R', hR', hu'⟩ := Set.mem_iUnion₂.mp hu
    exact (Finset.inf'_le (f := fun R'' ↦ signatureDist a (S R'') s)
      (Finset.mem_erase.mpr ⟨hR', Finset.mem_univ R'⟩)).trans (signatureDist_le_of_mem ha hu' s)

/-- Tolerance-$\varepsilon$ compatible regime set (`cor:joint`(iii)). -/
def tolCompatibleRegimes (a : Fin m → ℝ) (S : DynamicalRegime → Set (Fin m → ℝ))
    (ε : ℝ) (sHat : Fin m → ℝ) : Set DynamicalRegime := {R | signatureDist a (S R) sHat ≤ ε}

theorem tolCompatibleRegimes_def (a : Fin m → ℝ) (S : DynamicalRegime → Set (Fin m → ℝ))
    (ε : ℝ) (sHat : Fin m → ℝ) :
    tolCompatibleRegimes a S ε sHat = {R | signatureDist a (S R) sHat ≤ ε} := by rfl

@[simp, grind =]
theorem mem_tolCompatibleRegimes_iff (a : Fin m → ℝ) (S : DynamicalRegime → Set (Fin m → ℝ))
    (ε : ℝ) (sHat : Fin m → ℝ) (R : DynamicalRegime) :
    R ∈ tolCompatibleRegimes a S ε sHat ↔ signatureDist a (S R) sHat ≤ ε := by exact Iff.rfl

end WeightedNormAndDist

/-- Population compatible regime set $\mathcal{R}(s) = \{R : s \in \mathcal{S}_R\}$
(`eq:signature-class-set`). -/
def compatibleRegimes {m : ℕ} (S : DynamicalRegime → Set (Fin m → ℝ)) (s : Fin m → ℝ) :
    Set DynamicalRegime := {R | s ∈ S R}

theorem compatibleRegimes_def {m : ℕ} (S : DynamicalRegime → Set (Fin m → ℝ)) (s : Fin m → ℝ) :
    compatibleRegimes S s = {R | s ∈ S R} := by rfl

@[simp, grind =]
theorem mem_compatibleRegimes_iff {m : ℕ} (S : DynamicalRegime → Set (Fin m → ℝ))
    (s : Fin m → ℝ) (R : DynamicalRegime) : R ∈ compatibleRegimes S s ↔ s ∈ S R := by
  exact Iff.rfl

section TrackingFloor

variable {ι E F Ω : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Detectable tracking-error floor (`ass:resolution`, `eq:tracking-floor`):
$\tau_{\mathrm{obs}} > 0$ and $\|P(s - o)\|_{\mathcal{I}} > \tau_{\mathrm{obs}}$. -/
def HasDetectableTrackingFloor (ℐ : Finset ι) (μ : Measure Ω) (P : ι → E →L[ℝ] F)
    (s o : ι → Ω → E) (τObs : ℝ) : Prop :=
  0 < τObs ∧ τObs < windowRmsNorm ℐ μ (fun t ω ↦ P t (propagatedResidual (s t ω) (o t ω)))

theorem hasDetectableTrackingFloor_def (ℐ : Finset ι) (μ : Measure Ω) (P : ι → E →L[ℝ] F)
    (s o : ι → Ω → E) (τObs : ℝ) : HasDetectableTrackingFloor ℐ μ P s o τObs = (0 < τObs ∧
      τObs < windowRmsNorm ℐ μ (fun t ω ↦ P t (propagatedResidual (s t ω) (o t ω)))) := by rfl

@[simp]
theorem hasDetectableTrackingFloor_iff (ℐ : Finset ι) (μ : Measure Ω) (P : ι → E →L[ℝ] F)
    (s o : ι → Ω → E) (τObs : ℝ) : HasDetectableTrackingFloor ℐ μ P s o τObs ↔ 0 < τObs ∧
      τObs < windowRmsNorm ℐ μ (fun t ω ↦ P t (propagatedResidual (s t ω) (o t ω))) := by
  exact Iff.rfl

/-- A detectable tracking floor rules out exact cancellation ($o = s$). -/
theorem HasDetectableTrackingFloor.ne_offset {ℐ : Finset ι} {μ : Measure Ω} {P : ι → E →L[ℝ] F}
    {s o : ι → Ω → E} {τObs : ℝ} (h : HasDetectableTrackingFloor ℐ μ P s o τObs) : o ≠ s := by
  rintro rfl
  have hzero : (fun t ω ↦ P t (propagatedResidual (o t ω) (o t ω))) = 0 := by funext t ω; simp
  rw [hasDetectableTrackingFloor_iff, hzero, windowRmsNorm_zero] at h; linarith [h.1, h.2]

/-- A detectable tracking floor rules out unforced zero-forcing / zero-offset trajectories. -/
theorem HasDetectableTrackingFloor.not_zero_forcing_zero_offset {ℐ : Finset ι} {μ : Measure Ω}
    {P : ι → E →L[ℝ] F} {s o : ι → Ω → E} {τObs : ℝ}
    (h : HasDetectableTrackingFloor ℐ μ P s o τObs) : ¬ (s = 0 ∧ o = 0) :=
  fun ⟨hs, ho⟩ ↦ h.ne_offset (ho.trans hs.symm)

end TrackingFloor

/-! ### Section 3: Corollary `cor:joint` — Joint reduction and identifiable uniqueness -/

section JointUniqueness

/-- Joint O1--O3 reduction condition (`eq:endpoint-reduction`):
$\mathsf{F}_R = 1$ and ($\kappa_R = \kappa_{\mathrm{I}}$ or $d_{2,R} > 0$ or $d_{3,R} > 0$). -/
def SatisfiesJointReduction (F : Prop) (κ κI d₂ d₃ : ℝ) : Prop :=
  F ∧ (κ = κI ∨ 0 < d₂ ∨ 0 < d₃)

theorem satisfiesJointReduction_def (F : Prop) (κ κI d₂ d₃ : ℝ) :
    SatisfiesJointReduction F κ κI d₂ d₃ = (F ∧ (κ = κI ∨ 0 < d₂ ∨ 0 < d₃)) := by rfl

@[simp]
theorem satisfiesJointReduction_iff (F : Prop) (κ κI d₂ d₃ : ℝ) :
    SatisfiesJointReduction F κ κI d₂ d₃ ↔ F ∧ (κ = κI ∨ 0 < d₂ ∨ 0 < d₃) := by exact Iff.rfl

/-- **Corollary `cor:joint`(i), inert retention**: a stationary purely non-deterministic inert
forecast residual satisfies O1 ($\rho(\Phi) < 1$) and `SatisfiesJointReduction`. -/
theorem inert_satisfiesJointReduction {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {μ : Measure Ω} {q : ℤ → Ω → EuclideanSpace ℝ ι}
    (hq : IsStationaryForecastResidual μ q) (κI : ℝ) : SatisfiesJointReduction
      (spectralRadius ℂ ((lagOneProjection μ q).map Complex.ofReal) < 1) κI κI 0 0 :=
  ⟨hq.spectralRadius_lagOneProjection_lt_one, Or.inl rfl⟩

/-- **Corollary `cor:joint`(i), stabilized retention via contrast**. -/
theorem stabilized_satisfiesJointReduction_of_contrast {FS : Prop} {κS κI d₂ d₃ : ℝ}
    (hF : FS) (hcon : 0 < d₂ ∨ 0 < d₃) : SatisfiesJointReduction FS κS κI d₂ d₃ :=
  ⟨hF, Or.inr hcon⟩

/-- Conditional-law $\lambda = 0$ shape preservation (`cor:joint`(i)). -/
theorem stabilized_condStdMoment_zero_lam_ae {Ω ι : Type*} [Fintype ι]
    {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {K : Ω → ℝ} {M : ℝ} (hKm : AEStronglyMeasurable[m] K μ) (hKb : ∀ᵐ ω ∂μ, |K ω| ≤ M)
    (hKlt : ∀ᵐ ω ∂μ, K ω < 1) {ζ ν : Ω → EuclideanSpace ℝ ι} (v : EuclideanSpace ℝ ι)
    (hζ : MemLp ζ 4 μ) :
    condStdCentralMoment μ m
        (fun ω ↦ ⟪v, recoveryScaledInput K (withinStepMixedInput 0 ζ ν) ω⟫_ℝ) 4 =ᵐ[μ]
      condStdCentralMoment μ m (fun ω ↦ ⟪v, ζ ω⟫_ℝ) 4 := by
  rw [withinStepMixedInput_zero]
  exact condStdCentralMoment_proj_recoveryScaledInput (k := 4) hm hKm hKb hKlt v
    (by simpa using hζ)

/-- **Corollary `cor:joint`(i), set reduction**: excluding (C) reduces candidates satisfying
`SatisfiesJointReduction` to a subset of $\{\mathrm{I}, \mathrm{S}\}$. -/
theorem jointReduction_subset_inert_stabilized
    (F : DynamicalRegime → Prop) (κ d₂ d₃ : DynamicalRegime → ℝ) (κI : ℝ)
    (hC : ¬ SatisfiesJointReduction (F .impulsive) (κ .impulsive) κI
      (d₂ .impulsive) (d₃ .impulsive)) :
    {R : DynamicalRegime | SatisfiesJointReduction (F R) (κ R) κI (d₂ R) (d₃ R)} ⊆
      {.inert, .stabilized} := fun R hR ↦ by
  cases R <;> [exact Or.inl rfl; exact (hC hR).elim; exact Or.inr rfl]

section SingleSpaceKurtosis

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Corollary `cor:joint`(i), impulsive exclusion**: independent positive-variance external and
body channels with $\kappa_e = \kappa_{\mathrm{I}} > 0$ and $\kappa_b \le \kappa_{\mathrm{I}}$
yield $\kappa_{\mathrm{C}} < \kappa_{\mathrm{I}}$ and fail `SatisfiesJointReduction`. -/
theorem impulsive_not_satisfiesJointReduction {Z_e Z_b : Ω → ℝ} {κI : ℝ} (FC : Prop)
    (hIndep : IndepFun Z_e Z_b μ) (hZe : MemLp Z_e 4 μ) (hZb : MemLp Z_b 4 μ)
    (hZe0 : ∫ ω, Z_e ω ∂μ = 0) (hZb0 : ∫ ω, Z_b ω ∂μ = 0)
    (hVZe : 0 < Var[Z_e; μ]) (hVZb : 0 < Var[Z_b; μ])
    (hKe : excessKurtosis Z_e μ = κI) (hκI : 0 < κI) (hκb : excessKurtosis Z_b μ ≤ κI) :
    excessKurtosis (Z_e + Z_b) μ < κI ∧
      ¬ SatisfiesJointReduction FC (excessKurtosis (Z_e + Z_b) μ) κI 0 0 := by
  have hlt := (impulsive_excessKurtosis_lt_inert hIndep hZe hZb hZe0 hZb0 hVZe hVZb
    hKe hκI hκb).2
  exact ⟨hlt, fun hred ↦ by rcases hred.2 with heq | h2 | h3 <;> linarith⟩

/-- **Corollary `cor:joint`(i), stabilized retention at $\lambda = 0$**. -/
theorem stabilized_satisfiesJointReduction_of_zero_lam {Z N : Ω → ℝ} {K lam κI d₂ d₃ : ℝ}
    {FS : Prop} (hZ : Integrable Z μ) (hK : K < 1) (hlam : lam = 0)
    (hmatch : excessKurtosis Z μ = κI) (hF : FS) :
    let εS : Ω → ℝ := fun ω ↦ (1 - K) * ((1 - lam) * Z ω + lam * N ω)
    excessKurtosis εS μ = κI ∧ SatisfiesJointReduction FS (excessKurtosis εS μ) κI d₂ d₃ := by
  intro εS; subst hlam
  have hκ : excessKurtosis εS μ = κI := by
    rw [show εS = fun ω ↦ (1 - K) * Z ω + 0 from funext fun _ ↦ by simp [εS],
      excessKurtosis_const_mul_add_const hZ (sub_ne_zero.mpr hK.ne') 0, hmatch]
  exact ⟨hκ, hF, Or.inl hκ⟩

/-- **Corollary `cor:joint`(ii), O3 shape attenuation** ($0 < \lambda \le 1$, including
$\lambda = 1$). -/
theorem o3_contrast_stabilized_pos {Z N : Ω → ℝ}
    (hIndep : IndepFun Z N μ) (hZ : MemLp Z 4 μ) (hN : MemLp N 4 μ)
    (hZ0 : ∫ ω, Z ω ∂μ = 0) (hN0 : ∫ ω, N ω ∂μ = 0)
    (hVarZ : 0 < Var[Z; μ]) (hVarN : 0 < Var[N; μ])
    (hκZ : 0 < excessKurtosis Z μ) (hκN : excessKurtosis N μ = 0)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    let R : Ω → ℝ := fun ω ↦ (1 - lam) * Z ω + lam * N ω
    let w : ℝ := kurtosisWeight lam Var[Z; μ] Var[N; μ]
    excessKurtosis R μ = w ^ 2 * excessKurtosis Z μ ∧
      excessKurtosis Z μ - excessKurtosis R μ = (1 - w ^ 2) * excessKurtosis Z μ ∧
      0 < excessKurtosis Z μ - excessKurtosis R μ := by
  intro R w
  rcases eq_or_lt_of_le hlam1 with rfl | hlam_lt
  · have hw : w = 0 := kurtosisWeight_one Var[Z; μ] Var[N; μ]
    have hR : excessKurtosis R μ = 0 := by simp [R, hκN]
    exact ⟨by simp [hR, hw], by simp [hR, hw], by linarith⟩
  · have hbd := stabilized_excessKurtosis_bounds hIndep hZ hN hZ0 hN0 hVarZ hVarN
      hκZ hκN hlam0 hlam_lt
    exact ⟨hbd.2.1, by rw [hbd.2.1]; ring, sub_pos.mpr hbd.2.2⟩

end SingleSpaceKurtosis

section TwoWindowO2

variable {Ω_e Ω_q : Type*} [MeasurableSpace Ω_e] [MeasurableSpace Ω_q]
  {μ_e : Measure Ω_e} {μ_q : Measure Ω_q} [IsProbabilityMeasure μ_e] [IsProbabilityMeasure μ_q]
  {V_e K_e : Ω_e → ℝ} {V_q : Ω_q → ℝ}

/-- **Corollary `cor:joint`(ii), O2 variance attenuation ($\lambda > 0$)**. -/
theorem o2_contrast_stabilized_pos_of_lam_pos {lam trF : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hVe : Integrable V_e μ_e) (hVq : Integrable V_q μ_q)
    (hVe_nn : 0 ≤ᵐ[μ_e] V_e) (htrF : 0 ≤ trF)
    (hKm : AEStronglyMeasurable K_e μ_e) (hK01 : ∀ᵐ ω ∂μ_e, 0 ≤ K_e ω ∧ K_e ω ≤ 1)
    (hΔV : 0 < (∫ ω, V_e ω ∂μ_e) - (∫ ω, V_q ω ∂μ_q)) :
    0 < ((∫ ω, V_e ω ∂μ_e) - (∫ ω, V_q ω ∂μ_q)) -
      ((∫ ω, (1 - K_e ω) ^ 2 * ((1 - lam) ^ 2 * V_e ω + lam ^ 2 * trF) ∂μ_e) -
        (∫ ω, ((1 - lam) ^ 2 * V_q ω + lam ^ 2 * trF) ∂μ_q)) :=
  sub_pos.mpr (stabilized_variance_contrast_lt_of_lam_pos hlam0 hlam1 hVe hVq hVe_nn htrF
    hKm hK01 hΔV)

/-- **Corollary `cor:joint`(ii), O2 variance attenuation ($\lambda = 0$)**. -/
theorem o2_contrast_stabilized_pos_iff_of_lam_zero
    (hVe : Integrable V_e μ_e) (hVq : Integrable V_q μ_q)
    (hKm : AEStronglyMeasurable K_e μ_e) (hK01 : ∀ᵐ ω ∂μ_e, 0 ≤ K_e ω ∧ K_e ω ≤ 1) :
    0 < ((∫ ω, V_e ω ∂μ_e) - (∫ ω, V_q ω ∂μ_q)) -
        ((∫ ω, (1 - K_e ω) ^ 2 * V_e ω ∂μ_e) - (∫ ω, V_q ω ∂μ_q)) ↔
      0 < ∫ ω, (1 - (1 - K_e ω) ^ 2) * V_e ω ∂μ_e :=
  sub_pos.trans (stabilized_variance_contrast_lt_iff_of_lam_zero hVe hVq hKm hK01)

end TwoWindowO2

/-- **Corollary `cor:joint`(ii), constant-gain O2 contrast**. -/
theorem o2_contrast_stabilized_const_gain_pos_iff {K lam ΔV : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hΔV : 0 < ΔV) :
    0 < ΔV - (1 - K) ^ 2 * (1 - lam) ^ 2 * ΔV ↔ 0 < K ∨ 0 < lam :=
  sub_pos.trans (stabilized_variance_contrast_const_gain_lt_iff hK0 hK1 hlam0 hlam1 hΔV)

/-- **Corollary `cor:joint`(ii), O4b contrast formula**. -/
theorem o4b_contrast_stabilized_eq {ι : Type*} [Fintype ι] (K : ℝ) (V₀ : Matrix ι ι ℝ) :
    -stabilizedImpulseVarResp K V₀ = K * (2 - K) * V₀.trace := by
  rw [stabilizedImpulseVarResp_eq_neg, neg_neg]

/-- **Corollary `cor:joint`(ii), O4b strict separation**. -/
theorem o4b_contrast_stabilized_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : ℝ} {V₀ : Matrix ι ι ℝ} (hK0 : 0 < K) (hK1 : K < 1) (hV₀ : V₀.PosDef) :
    0 < -stabilizedImpulseVarResp K V₀ := neg_pos.mpr (stabilizedImpulseVarResp_neg hK0 hK1 hV₀)

/-- Constant-gain stabilized variance level
$L_{\mathrm{S}} = (1 - K)^2 [(1 - \lambda)^2 V + \lambda^2 F]$ (`cor:joint`(ii)). -/
def constGainLevel (K lam V F : ℝ) : ℝ := (1 - K) ^ 2 * ((1 - lam) ^ 2 * V + lam ^ 2 * F)

theorem constGainLevel_def (K lam V F : ℝ) :
    constGainLevel K lam V F = (1 - K) ^ 2 * ((1 - lam) ^ 2 * V + lam ^ 2 * F) := by rfl

@[simp, grind =]
theorem constGainLevel_zero_zero (V F : ℝ) : constGainLevel 0 0 V F = V := by
  simp [constGainLevel_def]

/-- Exact constant-gain level contrast identity (`proof:joint`). -/
theorem inert_sub_constGainLevel_eq (K lam V F : ℝ) :
    V - constGainLevel K lam V F =
      K * (2 - K) * V + (1 - K) ^ 2 * lam * ((2 - lam) * V - lam * F) := by
  rw [constGainLevel_def]; ring

/-- **Corollary `cor:joint`(ii), constant-gain variance level separation**. -/
theorem inert_sub_constGainLevel_pos {K lam V F : ℝ} (hV : 0 < V) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcond : (lam = 0 ∧ 0 < K) ∨ (0 < lam ∧ lam * F < (2 - lam) * V)) :
    0 < V - constGainLevel K lam V F := by
  rw [inert_sub_constGainLevel_eq]
  rcases hcond with ⟨rfl, hKpos⟩ | ⟨hlamPos, hFlt⟩
  · simp only [mul_zero, zero_mul, add_zero]; exact mul_pos (mul_pos hKpos (by linarith)) hV
  · linarith [mul_nonneg (mul_nonneg hK0 (show 0 ≤ 2 - K by linarith)) hV.le,
      mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hK1)) hlamPos) (sub_pos.mpr hFlt)]

/-- **Corollary `cor:joint`(i)--(ii), population uniqueness across all three regimes**. -/
theorem population_regime_unique_of_jointReduction_and_contrast
    (F : DynamicalRegime → Prop) (κ d₂ d₃ d₄ ΔL : DynamicalRegime → ℝ) (κI : ℝ)
    (hC : ¬ SatisfiesJointReduction (F .impulsive) (κ .impulsive) κI
      (d₂ .impulsive) (d₃ .impulsive))
    (hI_red : SatisfiesJointReduction (F .inert) (κ .inert) κI (d₂ .inert) (d₃ .inert))
    (hI_d₂ : d₂ .inert = 0) (hI_d₃ : d₃ .inert = 0)
    (hI_d₄ : d₄ .inert = 0) (hI_ΔL : ΔL .inert = 0)
    (hS_red : SatisfiesJointReduction (F .stabilized) (κ .stabilized) κI
      (d₂ .stabilized) (d₃ .stabilized))
    (hS_pos : 0 < d₂ .stabilized ∨ 0 < d₃ .stabilized ∨
      0 < d₄ .stabilized ∨ 0 < ΔL .stabilized) :
    ∀ R₁ R₂ : DynamicalRegime,
      (SatisfiesJointReduction (F R₁) (κ R₁) κI (d₂ R₁) (d₃ R₁) ↔
        SatisfiesJointReduction (F R₂) (κ R₂) κI (d₂ R₂) (d₃ R₂)) →
      ((0 < d₂ R₁ ∨ 0 < d₃ R₁ ∨ 0 < d₄ R₁ ∨ 0 < ΔL R₁) ↔
        (0 < d₂ R₂ ∨ 0 < d₃ R₂ ∨ 0 < d₄ R₂ ∨ 0 < ΔL R₂)) → R₁ = R₂ := by
  have hI0 : ¬ (0 < d₂ .inert ∨ 0 < d₃ .inert ∨ 0 < d₄ .inert ∨ 0 < ΔL .inert) := by
    simp [hI_d₂, hI_d₃, hI_d₄, hI_ΔL]
  intro R₁ R₂ hred hpos; cases R₁ <;> cases R₂ <;> first | rfl | tauto

/-- **Corollary `cor:joint`(iii), deterministic observational uniqueness**: when
$s \in \mathcal{S}_R$, $\delta_R(s) > 2\varepsilon$, and $\|\widehat{s} - s\|_a \le \varepsilon$,
$R$ is the unique tolerance-$\varepsilon$ compatible regime. -/
theorem observational_uniqueness_det {m : ℕ} [NeZero m] {a : Fin m → ℝ} (ha : ∀ j, 0 < a j)
    {S : DynamicalRegime → Set (Fin m → ℝ)} (hS : ∀ R', (S R').Nonempty)
    {R : DynamicalRegime} {s sHat : Fin m → ℝ} {ε : ℝ}
    (hs : s ∈ S R) (hgap : 2 * ε < rivalResolutionGap a S R s)
    (herr : weightedSupNorm a (sHat - s) ≤ ε) :
    tolCompatibleRegimes a S ε sHat = {R} ∧ ∀ R' ≠ R, ε < signatureDist a (S R') sHat := by
  have hR_mem : R ∈ tolCompatibleRegimes a S ε sHat :=
    (signatureDist_le_of_mem ha hs sHat).trans herr
  have hrival : ∀ R' ≠ R, ε < signatureDist a (S R') sHat := fun R' hR' ↦ by
    have hlb : rivalResolutionGap a S R s - ε ≤ signatureDist a (S R') sHat :=
      (le_signatureDist_iff ha (hS R') sHat).mpr fun u hu ↦ by
        have h2 := weightedSupNorm_sub_le_add ha s sHat u
        rw [weightedSupNorm_sub_comm a s sHat] at h2
        linarith [rivalResolutionGap_le_of_mem ha S hR' hu s]
    linarith
  refine ⟨Set.ext fun R' ↦ ?_, hrival⟩
  simp only [Set.mem_singleton_iff]
  exact ⟨fun hm ↦ by by_contra hne; exact not_lt.mpr hm (hrival R' hne), fun h ↦ h ▸ hR_mem⟩

/-- **Corollary `cor:joint`(iii), probabilistic observational uniqueness**. -/
theorem observational_uniqueness_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} [NeZero m] {a : Fin m → ℝ} (ha : ∀ j, 0 < a j)
    {S : DynamicalRegime → Set (Fin m → ℝ)} (hS : ∀ R', (S R').Nonempty)
    {R : DynamicalRegime} {s : Fin m → ℝ} {sHat : Ω → Fin m → ℝ} {ε α : ℝ}
    (hs : s ∈ S R) (hgap : 2 * ε < rivalResolutionGap a S R s)
    (hprob : 1 - α ≤ μ.real {ω | weightedSupNorm a (sHat ω - s) ≤ ε}) :
    1 - α ≤ μ.real {ω | tolCompatibleRegimes a S ε (sHat ω) = {R}} :=
  hprob.trans (measureReal_mono (fun _ hω ↦ (observational_uniqueness_det ha hS hs hgap hω).1)
    (measure_ne_top μ _))

end JointUniqueness

/-! ### Section 4: Corollary `cor:classconsistency` and extremum-criterion consistency -/

section SignatureConsistency

variable {m : ℕ} [NeZero m] {a : Fin m → ℝ}

/-- Nearest-signature classifier predicate: $\widehat{R}(\omega) \in
\arg\min_R D_{\mathcal{S}_R}(\widehat{s}(\omega))$ (`cor:classconsistency`). -/
def IsNearestSignatureClassifier {Ω : Type*} (a : Fin m → ℝ)
    (S : DynamicalRegime → Set (Fin m → ℝ)) (sHat : Ω → Fin m → ℝ)
    (Rhat : Ω → DynamicalRegime) : Prop :=
  ∀ ω R', signatureDist a (S (Rhat ω)) (sHat ω) ≤ signatureDist a (S R') (sHat ω)

theorem isNearestSignatureClassifier_def {Ω : Type*} (a : Fin m → ℝ)
    (S : DynamicalRegime → Set (Fin m → ℝ)) (sHat : Ω → Fin m → ℝ) (Rhat : Ω → DynamicalRegime) :
    IsNearestSignatureClassifier a S sHat Rhat =
      ∀ ω R', signatureDist a (S (Rhat ω)) (sHat ω) ≤ signatureDist a (S R') (sHat ω) := by rfl

@[simp]
theorem isNearestSignatureClassifier_iff {Ω : Type*} (a : Fin m → ℝ)
    (S : DynamicalRegime → Set (Fin m → ℝ)) (sHat : Ω → Fin m → ℝ) (Rhat : Ω → DynamicalRegime) :
    IsNearestSignatureClassifier a S sHat Rhat ↔
      ∀ ω R', signatureDist a (S (Rhat ω)) (sHat ω) ≤ signatureDist a (S R') (sHat ω) := by
  exact Iff.rfl

/-- Separation gap $\gamma(s) = \inf_{R \notin \mathcal{R}(s)} D_{\mathcal{S}_R}(s)$
(`cor:classconsistency`). -/
noncomputable def classSeparationGap (a : Fin m → ℝ)
    (S : DynamicalRegime → Set (Fin m → ℝ)) (s : Fin m → ℝ) : ℝ :=
  sInf ((fun R ↦ signatureDist a (S R) s) '' (compatibleRegimes S s)ᶜ)

theorem classSeparationGap_def (a : Fin m → ℝ) (S : DynamicalRegime → Set (Fin m → ℝ))
    (s : Fin m → ℝ) : classSeparationGap a S s =
      sInf ((fun R ↦ signatureDist a (S R) s) '' (compatibleRegimes S s)ᶜ) := by rfl

/-- When `(compatibleRegimes S s)ᶜ` is nonempty, `classSeparationGap` equals the finite minimum
`Finset.inf'` of `signatureDist a (S R) s` over $R \notin \mathcal{R}(s)$. -/
theorem classSeparationGap_eq_inf' (S : DynamicalRegime → Set (Fin m → ℝ)) (s : Fin m → ℝ)
    [DecidablePred (· ∈ compatibleRegimes S s)]
    (h : (Finset.univ.filter (· ∉ compatibleRegimes S s)).Nonempty) :
    classSeparationGap a S s = (Finset.univ.filter (· ∉ compatibleRegimes S s)).inf' h
      (fun R ↦ signatureDist a (S R) s) := by
  set F := Finset.univ.filter (· ∉ compatibleRegimes S s)
  have himg : (fun R ↦ signatureDist a (S R) s) '' (compatibleRegimes S s)ᶜ =
      ((F.image fun R ↦ signatureDist a (S R) s : Finset ℝ) : Set ℝ) := by ext r; simp [F]
  rw [classSeparationGap_def, himg]
  refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun R hR ↦
    csInf_le (Finset.bddBelow _) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hR)))
    (le_csInf (Finset.coe_nonempty.mpr (h.image _)) fun r hr ↦ ?_)
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
  exact Finset.inf'_le (f := fun R' ↦ signatureDist a (S R') s) hR

theorem classSeparationGap_le_signatureDist (ha : ∀ j, 0 < a j)
    (S : DynamicalRegime → Set (Fin m → ℝ)) (s : Fin m → ℝ) {R : DynamicalRegime}
    (hR : R ∉ compatibleRegimes S s) : classSeparationGap a S s ≤ signatureDist a (S R) s :=
  csInf_le ⟨0, fun _ ⟨R', _, heq⟩ ↦ heq ▸ signatureDist_nonneg ha (S R') s⟩ ⟨R, hR, rfl⟩

theorem classSeparationGap_pos_iff (S : DynamicalRegime → Set (Fin m → ℝ)) (s : Fin m → ℝ)
    (hcomp : (compatibleRegimes S s)ᶜ.Nonempty) : 0 < classSeparationGap a S s ↔
      ∀ R ∉ compatibleRegimes S s, 0 < signatureDist a (S R) s := by
  classical
  have hf : (Finset.univ.filter (· ∉ compatibleRegimes S s)).Nonempty := by
    obtain ⟨R, hR⟩ := hcomp; exact ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_univ R, hR⟩⟩
  rw [classSeparationGap_eq_inf' S s hf, Finset.lt_inf'_iff]; simp

/-- Deterministic inclusion step of `proof:classconsistency`: $\|\widehat{s} - s\|_a < \gamma / 2$
forces every nearest-signature minimizer into $\mathcal{R}(s)$. -/
theorem mem_compatibleRegimes_of_weightedSupNorm_lt {a : Fin m → ℝ} (ha : ∀ j, 0 < a j)
    {S : DynamicalRegime → Set (Fin m → ℝ)} (hS : ∀ R, (S R).Nonempty)
    {R₀ Rhat : DynamicalRegime} {s sHat : Fin m → ℝ} {γ : ℝ}
    (hs : s ∈ S R₀) (hsep : ∀ R ∉ compatibleRegimes S s, γ ≤ signatureDist a (S R) s)
    (hmin : ∀ R', signatureDist a (S Rhat) sHat ≤ signatureDist a (S R') sHat)
    (herr : weightedSupNorm a (sHat - s) < γ / 2) : Rhat ∈ compatibleRegimes S s := by
  by_contra hnot
  have h1 := abs_signatureDist_sub_le ha (hS R₀) sHat s
  rw [signatureDist_eq_zero_of_mem ha hs, sub_zero,
    abs_of_nonneg (signatureDist_nonneg ha (S R₀) sHat)] at h1
  linarith [(abs_le.mp (abs_signatureDist_sub_le ha (hS Rhat) sHat s)).1, hsep Rhat hnot, hmin R₀]

private lemma exists_norm_radius_mem_compatibleRegimes {a : Fin m → ℝ} (ha : ∀ j, 0 < a j)
    {S : DynamicalRegime → Set (Fin m → ℝ)} (hS : ∀ R, (S R).Nonempty)
    {R₀ : DynamicalRegime} {s : Fin m → ℝ} (hs : s ∈ S R₀)
    (hcomp : (compatibleRegimes S s)ᶜ.Nonempty)
    (hgap : ∀ R ∉ compatibleRegimes S s, 0 < signatureDist a (S R) s) :
    ∃ δ > 0, ∀ (sHat : Fin m → ℝ) (Rhat : DynamicalRegime), ‖sHat - s‖ < δ →
      (∀ R', signatureDist a (S Rhat) sHat ≤ signatureDist a (S R') sHat) →
      Rhat ∈ compatibleRegimes S s := by
  set γ := classSeparationGap a S s
  have hγ : 0 < γ := (classSeparationGap_pos_iff S s hcomp).mpr hgap
  obtain ⟨_, _, c₂, hc₂, hnorm⟩ := weightedSupNorm_equiv_norm ha
  refine ⟨γ / (2 * c₂), div_pos hγ (by linarith), fun sHat Rhat hlt hmin ↦ ?_⟩
  have hlt_w : weightedSupNorm a (sHat - s) < γ / 2 :=
    ((hnorm _).2.trans_lt (mul_lt_mul_of_pos_left hlt hc₂)).trans_eq (by field_simp [hc₂.ne'])
  exact mem_compatibleRegimes_of_weightedSupNorm_lt ha hS hs
    (fun _ hR ↦ classSeparationGap_le_signatureDist ha S s hR) hmin hlt_w

end SignatureConsistency

private lemma tendsto_probReal_one_of_compl_subset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : ℕ → Set Ω}
    (hsub : ∀ T, (A T)ᶜ ⊆ B T) (hA : Tendsto (fun T ↦ μ.real (A T)) atTop (𝓝 0)) :
    Tendsto (fun T ↦ μ.real (B T)) atTop (𝓝 1) := by
  have hlow : ∀ T, 1 - μ.real (A T) ≤ μ.real (B T) := fun T ↦ by
    have h1 : (1 : ℝ≥0∞) ≤ μ (A T) + μ (B T) :=
      measure_univ.symm.trans_le ((measure_mono fun ω _ ↦
        (em (ω ∈ A T)).imp_right (fun h ↦ hsub T h)).trans (measure_union_le _ _))
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) h1
    rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at h2
    simp only [Measure.real_def]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds hlow
    (fun _ ↦ measureReal_le_one)
  simpa only [sub_zero] using tendsto_const_nhds.sub hA

section ConvergenceInProbability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} [NeZero m] {a : Fin m → ℝ} {S : DynamicalRegime → Set (Fin m → ℝ)}
  {R₀ : DynamicalRegime} {s : Fin m → ℝ}
  {sHat : ℕ → Ω → Fin m → ℝ} {Rhat : ℕ → Ω → DynamicalRegime}

/-- **Corollary `cor:classconsistency` (convergence in probability to $\mathcal{R}(s)$)**. -/
theorem tendsto_probReal_mem_compatibleRegimes (ha : ∀ j, 0 < a j) (hS : ∀ R, (S R).Nonempty)
    (hs : s ∈ S R₀) (hgap : ∀ R ∉ compatibleRegimes S s, 0 < signatureDist a (S R) s)
    (hconv : TendstoInMeasure μ sHat atTop (fun _ ↦ s))
    (hclf : ∀ T, IsNearestSignatureClassifier a S (sHat T) (Rhat T)) :
    Tendsto (fun T ↦ μ.real {ω | Rhat T ω ∈ compatibleRegimes S s}) atTop (𝓝 1) := by
  by_cases hcomp : (compatibleRegimes S s)ᶜ.Nonempty
  · obtain ⟨δ, hδ, hrad⟩ := exists_norm_radius_mem_compatibleRegimes ha hS hs hcomp hgap
    exact tendsto_probReal_one_of_compl_subset
      (fun T ω hω ↦ hrad (sHat T ω) (Rhat T ω) (not_le.mp hω) (hclf T ω))
      ((tendstoInMeasure_iff_measureReal_norm.mp hconv) δ hδ)
  · have huniv : ∀ T, {ω | Rhat T ω ∈ compatibleRegimes S s} = Set.univ := fun T ↦
      Set.eq_univ_iff_forall.mpr fun ω ↦ by by_contra hnot; exact hcomp ⟨Rhat T ω, hnot⟩
    simp only [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]
    exact tendsto_const_nhds

/-- Singleton consistency (`cor:classconsistency`). -/
theorem tendsto_probReal_eq_of_compatibleRegimes_singleton (ha : ∀ j, 0 < a j)
    (hS : ∀ R, (S R).Nonempty) (hsingle : compatibleRegimes S s = {R₀})
    (hgap : ∀ R ≠ R₀, 0 < signatureDist a (S R) s)
    (hconv : TendstoInMeasure μ sHat atTop (fun _ ↦ s))
    (hclf : ∀ T, IsNearestSignatureClassifier a S (sHat T) (Rhat T)) :
    Tendsto (fun T ↦ μ.real {ω | Rhat T ω = R₀}) atTop (𝓝 1) := by
  have hs : s ∈ S R₀ := (mem_compatibleRegimes_iff S s R₀).mp (hsingle ▸ Set.mem_singleton R₀)
  simpa only [hsingle, Set.mem_singleton_iff] using
    tendsto_probReal_mem_compatibleRegimes ha hS hs
      (fun R hR ↦ hgap R (by rwa [hsingle, Set.mem_singleton_iff] at hR)) hconv hclf

/-- Unresolved pair retention (`cor:classconsistency`). -/
theorem tendsto_probReal_mem_pair_of_compatibleRegimes_pair (ha : ∀ j, 0 < a j)
    (hS : ∀ R, (S R).Nonempty) (hpair : compatibleRegimes S s = {.inert, .stabilized})
    (hgap : 0 < signatureDist a (S .impulsive) s)
    (hconv : TendstoInMeasure μ sHat atTop (fun _ ↦ s))
    (hclf : ∀ T, IsNearestSignatureClassifier a S (sHat T) (Rhat T)) :
    Tendsto (fun T ↦ μ.real {ω | Rhat T ω = .inert ∨ Rhat T ω = .stabilized}) atTop (𝓝 1) := by
  have hs : s ∈ S .inert := (mem_compatibleRegimes_iff S s .inert).mp (hpair ▸ Or.inl rfl)
  have hgap' : ∀ R ∉ compatibleRegimes S s, 0 < signatureDist a (S R) s := fun R hR ↦ by
    cases R <;> [exact (hR (hpair ▸ Or.inl rfl)).elim; exact hgap;
      exact (hR (hpair ▸ Or.inr rfl)).elim]
  simpa only [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] using
    tendsto_probReal_mem_compatibleRegimes ha hS hs hgap' hconv hclf

end ConvergenceInProbability

/-- Appending a consistently estimated coordinate via `Fin.snoc` preserves convergence in
measure. -/
theorem tendstoInMeasure_finSnoc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : ℕ}
    {sHat : ℕ → Ω → Fin m → ℝ} {s : Fin m → ℝ} {sExtra : ℕ → Ω → ℝ} {sExtra₀ : ℝ}
    (h1 : TendstoInMeasure μ sHat atTop (fun _ ↦ s))
    (h2 : TendstoInMeasure μ sExtra atTop (fun _ ↦ sExtra₀)) :
    TendstoInMeasure μ (fun T ω ↦ Fin.snoc (α := fun _ ↦ ℝ) (sHat T ω) (sExtra T ω)) atTop
      (fun _ ↦ Fin.snoc (α := fun _ ↦ ℝ) s sExtra₀) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at h1 h2 ⊢; intro ε hε
  have hsub : ∀ T,
      {ω | ε ≤ ‖Fin.snoc (α := fun _ ↦ ℝ) (sHat T ω) (sExtra T ω) -
          Fin.snoc (α := fun _ ↦ ℝ) s sExtra₀‖} ⊆
        {ω | ε ≤ ‖sHat T ω - s‖} ∪ {ω | ε ≤ ‖sExtra T ω - sExtra₀‖} := fun T ω hω ↦ by
    by_contra hnot
    have h1' : ‖sHat T ω - s‖ < ε := not_le.mp fun h ↦ hnot (Or.inl h)
    have h2' : ‖sExtra T ω - sExtra₀‖ < ε := not_le.mp fun h ↦ hnot (Or.inr h)
    exact not_lt.mpr hω ((pi_norm_lt_iff hε).mpr fun j ↦ Fin.lastCases (by simpa using h2')
      (fun i ↦ by simpa using (norm_le_pi_norm (sHat T ω - s) i).trans_lt h1') j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (h1 ε hε).add (h2 ε hε)) (fun _ ↦ measureReal_nonneg)
    fun T ↦ (measureReal_mono (hsub T) (measure_ne_top μ _)).trans (measureReal_union_le _ _)

/-- Enlarged-signature consistency (`cor:classconsistency`). -/
theorem tendsto_probReal_enlargedSignature_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    {aExt : Fin (m + 1) → ℝ} (haExt : ∀ j, 0 < aExt j)
    {SExt : DynamicalRegime → Set (Fin (m + 1) → ℝ)} (hSExt : ∀ R, (SExt R).Nonempty)
    {R₀ : DynamicalRegime} {s : Fin m → ℝ} {sExtra₀ : ℝ}
    (hsingle : compatibleRegimes SExt (Fin.snoc (α := fun _ ↦ ℝ) s sExtra₀) = {R₀})
    (hgap : ∀ R ≠ R₀, 0 < signatureDist aExt (SExt R) (Fin.snoc (α := fun _ ↦ ℝ) s sExtra₀))
    {sHat : ℕ → Ω → Fin m → ℝ} {sExtra : ℕ → Ω → ℝ}
    (h1 : TendstoInMeasure μ sHat atTop (fun _ ↦ s))
    (h2 : TendstoInMeasure μ sExtra atTop (fun _ ↦ sExtra₀))
    {RhatExt : ℕ → Ω → DynamicalRegime}
    (hclf : ∀ T, IsNearestSignatureClassifier aExt SExt
      (fun ω ↦ Fin.snoc (α := fun _ ↦ ℝ) (sHat T ω) (sExtra T ω)) (RhatExt T)) :
    Tendsto (fun T ↦ μ.real {ω | RhatExt T ω = R₀}) atTop (𝓝 1) :=
  tendsto_probReal_eq_of_compatibleRegimes_singleton haExt hSExt hsingle hgap
    (tendstoInMeasure_finSnoc h1 h2) hclf

section AlmostSureConsistency

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ} [NeZero m]
  {a : Fin m → ℝ} {S : DynamicalRegime → Set (Fin m → ℝ)} {R₀ : DynamicalRegime}
  {s : Fin m → ℝ} {sHat : ℕ → Ω → Fin m → ℝ} {Rhat : ℕ → Ω → DynamicalRegime}

/-- Almost-sure eventual class-set membership (`cor:classconsistency`, final sentence). -/
theorem ae_eventually_mem_compatibleRegimes (ha : ∀ j, 0 < a j) (hS : ∀ R, (S R).Nonempty)
    (hs : s ∈ S R₀) (hgap : ∀ R ∉ compatibleRegimes S s, 0 < signatureDist a (S R) s)
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun T ↦ sHat T ω) atTop (𝓝 s))
    (hclf : ∀ T, IsNearestSignatureClassifier a S (sHat T) (Rhat T)) :
    ∀ᵐ ω ∂μ, ∀ᶠ T in atTop, Rhat T ω ∈ compatibleRegimes S s := by
  by_cases hcomp : (compatibleRegimes S s)ᶜ.Nonempty
  · obtain ⟨δ, hδ, hrad⟩ := exists_norm_radius_mem_compatibleRegimes ha hS hs hcomp hgap
    filter_upwards [hconv] with ω hω
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hω δ hδ)] with T hT
    exact hrad (sHat T ω) (Rhat T ω) (by simpa [dist_eq_norm] using hT) (hclf T ω)
  · exact Eventually.of_forall fun ω ↦ Eventually.of_forall fun T ↦ by
      by_contra hnot; exact hcomp ⟨Rhat T ω, hnot⟩

/-- Almost-sure eventual singleton recovery (`cor:classconsistency`, final sentence). -/
theorem ae_eventually_eq_of_compatibleRegimes_singleton (ha : ∀ j, 0 < a j)
    (hS : ∀ R, (S R).Nonempty) (hsingle : compatibleRegimes S s = {R₀})
    (hgap : ∀ R ≠ R₀, 0 < signatureDist a (S R) s)
    (hconv : ∀ᵐ ω ∂μ, Tendsto (fun T ↦ sHat T ω) atTop (𝓝 s))
    (hclf : ∀ T, IsNearestSignatureClassifier a S (sHat T) (Rhat T)) :
    ∀ᵐ ω ∂μ, ∀ᶠ T in atTop, Rhat T ω = R₀ := by
  have hs : s ∈ S R₀ := (mem_compatibleRegimes_iff S s R₀).mp (hsingle ▸ Set.mem_singleton R₀)
  simpa only [hsingle, Set.mem_singleton_iff] using
    ae_eventually_mem_compatibleRegimes ha hS hs
      (fun R hR ↦ hgap R (by rwa [hsingle, Set.mem_singleton_iff] at hR)) hconv hclf

end AlmostSureConsistency

/-! #### Compact-parameter extremum-criterion regime consistency (`sec:inference`) -/

section ExtremumConsistency

variable {X : Type*}

/-- Population solution set $\Theta^\star = \arg\max_{(R, \theta) \in \Theta} Q(R, \theta)$
(`eq:population-solution-set`). -/
def populationSolutionSet (Θ : DynamicalRegime → Set X) (Q : DynamicalRegime → X → ℝ) :
    Set (DynamicalRegime × X) := {p | p.2 ∈ Θ p.1 ∧ ∀ R' θ', θ' ∈ Θ R' → Q R' θ' ≤ Q p.1 p.2}

theorem populationSolutionSet_def (Θ : DynamicalRegime → Set X) (Q : DynamicalRegime → X → ℝ) :
    populationSolutionSet Θ Q =
      {p | p.2 ∈ Θ p.1 ∧ ∀ R' θ', θ' ∈ Θ R' → Q R' θ' ≤ Q p.1 p.2} := by rfl

@[simp]
theorem mem_populationSolutionSet_iff (Θ : DynamicalRegime → Set X)
    (Q : DynamicalRegime → X → ℝ) (p : DynamicalRegime × X) : p ∈ populationSolutionSet Θ Q ↔
      p.2 ∈ Θ p.1 ∧ ∀ R' θ', θ' ∈ Θ R' → Q R' θ' ≤ Q p.1 p.2 := by exact Iff.rfl

/-- Identified regime set $\mathcal{R}^\star = \{R : \exists \theta \in \Theta_R,\;
(R, \theta) \in \Theta^\star\}$ (`eq:identified-regime-set`). -/
def identifiedRegimeSet (Θ : DynamicalRegime → Set X) (Q : DynamicalRegime → X → ℝ) :
    Set DynamicalRegime := {R | ∃ θ ∈ Θ R, (R, θ) ∈ populationSolutionSet Θ Q}

theorem identifiedRegimeSet_def (Θ : DynamicalRegime → Set X) (Q : DynamicalRegime → X → ℝ) :
    identifiedRegimeSet Θ Q = {R | ∃ θ ∈ Θ R, (R, θ) ∈ populationSolutionSet Θ Q} := by rfl

@[simp]
theorem mem_identifiedRegimeSet_iff (Θ : DynamicalRegime → Set X)
    (Q : DynamicalRegime → X → ℝ) (R : DynamicalRegime) :
    R ∈ identifiedRegimeSet Θ Q ↔ ∃ θ ∈ Θ R, ∀ R' θ', θ' ∈ Θ R' → Q R' θ' ≤ Q R θ := by
  simp only [identifiedRegimeSet_def, Set.mem_ofPred_eq, mem_populationSolutionSet_iff,
    and_self_left]

section ExtremumTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace X] {Θ : DynamicalRegime → Set X} {Q : DynamicalRegime → X → ℝ}
  {R₀ : DynamicalRegime} {θ₀ : X} {Qhat : ℕ → Ω → DynamicalRegime → X → ℝ}
  {Rhat : ℕ → Ω → DynamicalRegime} {θHat : ℕ → Ω → X}
  (hK : ∀ R, IsCompact (Θ R)) (hcont : ∀ R, ContinuousOn (Q R) (Θ R))
  (hθ₀ : θ₀ ∈ Θ R₀) (hQ₀ : ∀ R' θ', θ' ∈ Θ R' → Q R' θ' ≤ Q R₀ θ₀)
  (hUnif : ∀ δ > 0, Tendsto (fun T ↦ μ.real
    {ω | ∃ R, ∃ θ ∈ Θ R, δ ≤ |Qhat T ω R θ - Q R θ|}) atTop (𝓝 0))
  (hmax : ∀ T ω, θHat T ω ∈ Θ (Rhat T ω) ∧
    ∀ R' θ', θ' ∈ Θ R' → Qhat T ω R' θ' ≤ Qhat T ω (Rhat T ω) (θHat T ω))

include hK hcont hθ₀ hQ₀ hUnif hmax

/-- Compact-parameter extremum-criterion regime consistency (`sec:inference`). -/
theorem tendsto_probReal_mem_identifiedRegimeSet :
    Tendsto (fun T ↦ μ.real {ω | Rhat T ω ∈ identifiedRegimeSet Θ Q}) atTop (𝓝 1) := by
  classical
  let bad := Finset.univ.filter fun R ↦ R ∉ identifiedRegimeSet Θ Q ∧ (Θ R).Nonempty
  by_cases hbad : bad.Nonempty
  · have hgap_each : ∀ R ∈ bad, ∃ g > 0, ∀ θ ∈ Θ R, Q R θ ≤ Q R₀ θ₀ - g := fun R hR ↦ by
      have ⟨hnot, hne⟩ := (Finset.mem_filter.mp hR).2
      obtain ⟨θR, hθR_mem, hθR_max⟩ := (hK R).exists_isMaxOn hne (hcont R)
      have hlt : Q R θR < Q R₀ θ₀ := (lt_or_eq_of_le (hQ₀ R θR hθR_mem)).resolve_right fun heq ↦
        hnot ((mem_identifiedRegimeSet_iff Θ Q R).mpr
          ⟨θR, hθR_mem, fun R' θ' hθ' ↦ (hQ₀ R' θ' hθ').trans_eq heq.symm⟩)
      exact ⟨Q R₀ θ₀ - Q R θR, sub_pos.mpr hlt, fun θ hθ ↦ by
        have hle' : Q R θ ≤ Q R θR := hθR_max hθ; linarith⟩
    choose g hg_pos hg_le using hgap_each
    let gFin R := if hR : R ∈ bad then g R hR else 1
    set γ := bad.inf' hbad gFin
    have hγ : 0 < γ := (Finset.lt_inf'_iff hbad).mpr fun R hR ↦ by
      simp only [gFin, hR, ↓reduceDIte]; exact hg_pos R hR
    refine tendsto_probReal_one_of_compl_subset (fun T ω hω ↦ ?_) (hUnif (γ / 2) (half_pos hγ))
    have hbd : ∀ R, ∀ θ ∈ Θ R, |Qhat T ω R θ - Q R θ| < γ / 2 := fun R θ hθ ↦
      not_le.mp fun hge ↦ hω ⟨R, θ, hθ, hge⟩
    by_contra hnot
    have hRhat_bad : Rhat T ω ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, ⟨θHat T ω, (hmax T ω).1⟩⟩
    have hγ_le : γ ≤ g (Rhat T ω) hRhat_bad := by
      simpa only [gFin, hRhat_bad, ↓reduceDIte] using Finset.inf'_le (f := gFin) hRhat_bad
    have hQ_ub : Q (Rhat T ω) (θHat T ω) ≤ Q R₀ θ₀ - γ :=
      (hg_le (Rhat T ω) hRhat_bad (θHat T ω) (hmax T ω).1).trans (sub_le_sub_left hγ_le _)
    linarith [(abs_lt.mp (hbd (Rhat T ω) (θHat T ω) (hmax T ω).1)).2,
      (abs_lt.mp (hbd R₀ θ₀ hθ₀)).1, (hmax T ω).2 R₀ θ₀ hθ₀]
  · have huniv : ∀ T, {ω | Rhat T ω ∈ identifiedRegimeSet Θ Q} = Set.univ := fun T ↦
      Set.eq_univ_iff_forall.mpr fun ω ↦ by
        by_contra hnot; exact hbad ⟨Rhat T ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot,
          ⟨θHat T ω, (hmax T ω).1⟩⟩⟩
    simp only [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]
    exact tendsto_const_nhds

/-- Singleton consistency under the compact-parameter extremum criterion (`sec:inference`). -/
theorem tendsto_probReal_eq_of_identifiedRegimeSet_singleton
    (hsingle : identifiedRegimeSet Θ Q = {R₀}) :
    Tendsto (fun T ↦ μ.real {ω | Rhat T ω = R₀}) atTop (𝓝 1) := by
  simpa only [hsingle, Set.mem_singleton_iff] using
    tendsto_probReal_mem_identifiedRegimeSet hK hcont hθ₀ hQ₀ hUnif hmax

/-- Unresolved pair retention under the compact-parameter extremum criterion (`sec:inference`). -/
theorem tendsto_probReal_mem_pair_of_identifiedRegimeSet_pair
    (hpair : identifiedRegimeSet Θ Q = {.inert, .stabilized}) :
    Tendsto (fun T ↦ μ.real {ω | Rhat T ω = .inert ∨ Rhat T ω = .stabilized}) atTop (𝓝 1) := by
  simpa only [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] using
    tendsto_probReal_mem_identifiedRegimeSet hK hcont hθ₀ hQ₀ hUnif hmax

end ExtremumTheorems

end ExtremumConsistency

/-! ### Section 5: Joint three-regime non-vacuity witness -/

/-- Concrete nontrivial three-regime witness built from real O2/O3/O4b signature values
($d_2$, $\kappa$, $-v_h$) jointly satisfying `HasDetectableTrackingFloor`,
$\delta_{\mathrm{S}}(s) > 2\varepsilon$, deterministic observational uniqueness, and
nearest-signature singleton consistency. -/
theorem exists_threeRegime_identification_witness :
    ∃ (a : Fin 3 → ℝ) (S : DynamicalRegime → Set (Fin 3 → ℝ))
      (s : Fin 3 → ℝ) (ε τObs : ℝ)
      (sForc oOff : Fin 1 → Unit → EuclideanSpace ℝ (Fin 3))
      (sHat : ℕ → Unit → Fin 3 → ℝ) (Rhat : ℕ → Unit → DynamicalRegime),
      (∀ j, 0 < a j) ∧ (∀ R, (S R).Nonempty) ∧
      s ∈ S .stabilized ∧ compatibleRegimes S s = {.stabilized} ∧
      0 < ε ∧ 2 * ε < rivalResolutionGap a S .stabilized s ∧
      HasDetectableTrackingFloor (Finset.univ : Finset (Fin 1)) (Measure.dirac ())
        (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) sForc oOff τObs ∧
      (∀ T ≥ 2, tolCompatibleRegimes a S ε (sHat T ()) = {.stabilized}) ∧
      (∀ T, IsNearestSignatureClassifier a S (sHat T) (Rhat T)) ∧
      Tendsto (fun T ↦ (Measure.dirac ()).real {ω | Rhat T ω = .stabilized}) atTop (𝓝 1) := by
  let a : Fin 3 → ℝ := fun _ ↦ 1
  have ha : ∀ j, 0 < a j := fun _ ↦ zero_lt_one
  let S : DynamicalRegime → Set (Fin 3 → ℝ)
    | .inert => {v | v 0 = 0 ∧ v 1 = 2 ∧ v 2 = 0}
    | .impulsive => {v | v 0 = 0 ∧ v 1 ∈ Set.Icc 0 1 ∧ v 2 = 0}
    | .stabilized => {v | v 0 ∈ Set.Icc (1 / 2) 2 ∧ v 1 ∈ Set.Icc (1 / 4) 1 ∧ v 2 ∈ Set.Icc 1 3}
  have hS : ∀ R, (S R).Nonempty := fun R ↦ by
    cases R <;> [exact ⟨![0, 2, 0], by simp [S]⟩; exact ⟨![0, 1 / 2, 0], by norm_num [S]⟩;
      exact ⟨![1, 1 / 2, 2], by norm_num [S]⟩]
  let d4 : ℝ := -stabilizedImpulseVarResp (1 / 2) (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hd4 : d4 = 9 / 4 := by
    simp only [d4, o4b_contrast_stabilized_eq, Matrix.trace_one, Fintype.card_fin]; norm_num
  let s : Fin 3 → ℝ := ![1, 1 / 2, d4]
  have hs_mem : s ∈ S .stabilized := by
    simp only [S, s, hd4, Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  have hcompat : compatibleRegimes S s = {.stabilized} := Set.ext fun R ↦ by
    cases R with
    | inert => simp only [mem_compatibleRegimes_iff, Set.mem_singleton_iff, S, s, hd4,
        Set.mem_ofPred_eq, Matrix.cons_val_zero]; norm_num
    | impulsive => simp only [mem_compatibleRegimes_iff, Set.mem_singleton_iff, S, s, hd4,
        Set.mem_ofPred_eq, Matrix.cons_val_zero]; norm_num
    | stabilized => simpa only [mem_compatibleRegimes_iff, Set.mem_singleton_iff, iff_true]
  have hgap_ge : (9 / 4 : ℝ) ≤ rivalResolutionGap a S .stabilized s := by
    rw [rivalResolutionGap_eq_inf_rival ha S .stabilized (fun R' _ ↦ hS R') s, Finset.le_inf'_iff]
    intro R' hR'; have hne := (Finset.mem_erase.mp hR').1
    refine (le_signatureDist_iff ha (hS R') s).mpr fun u hu ↦ ?_
    have hu2 : u 2 = 0 := by cases R' <;> [exact hu.2.2; exact hu.2.2; exact (hne rfl).elim]
    have hs2 : s 2 = 9 / 4 := by simp [s, hd4]
    have h := le_weightedSupNorm a (s - u) 2
    simp only [Pi.sub_apply, a, hs2, hu2, sub_zero, div_one] at h
    rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4)] at h
  have hgap_gt : 2 * (1 / 2 : ℝ) < rivalResolutionGap a S .stabilized s := by linarith
  have hgap_pos : ∀ R ≠ .stabilized, 0 < signatureDist a (S R) s := fun R hR ↦ by
    linarith [rivalResolutionGap_le_signatureDist ha S hR (hS R) s]
  let sForc : Fin 1 → Unit → EuclideanSpace ℝ (Fin 3) :=
    fun _ _ ↦ WithLp.toLp 2 (![2, 0, 0] : Fin 3 → ℝ)
  let oOff : Fin 1 → Unit → EuclideanSpace ℝ (Fin 3) :=
    fun _ _ ↦ WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)
  have hfloor : HasDetectableTrackingFloor (Finset.univ : Finset (Fin 1)) (Measure.dirac ())
      (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) sForc oOff (1 / 2) := by
    have hnorm : ‖propagatedResidual (sForc 0 ()) (oOff 0 ())‖ = 1 := by
      rw [propagatedResidual_def, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [sForc, oOff]; norm_num
    refine ⟨by norm_num, ?_⟩; rw [windowRmsNorm_def]; simp [hnorm]; norm_num
  let sHat : ℕ → Unit → Fin 3 → ℝ := fun T _ ↦ s + (1 / ((T : ℝ) + 1)) • ![1, 0, 0]
  have hunit_eq : ∀ x : Fin 3 → ℝ, weightedSupNorm a x = ‖x‖ := fun x ↦ le_antisymm
    ((weightedSupNorm_le_iff a x).mpr fun j ↦ by
      simpa [a, Real.norm_eq_abs] using norm_le_pi_norm x j)
    ((pi_norm_le_iff_of_nonneg (weightedSupNorm_nonneg ha x)).mpr fun j ↦ by
      simpa [a, Real.norm_eq_abs] using le_weightedSupNorm a x j)
  have hnorm_val : ∀ T, ‖sHat T () - s‖ = 1 / ((T : ℝ) + 1) := fun T ↦ by
    have h1 : ‖(![1, 0, 0] : Fin 3 → ℝ)‖ = 1 := le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by fin_cases j <;> norm_num)
      (by simpa using norm_le_pi_norm (![1, 0, 0] : Fin 3 → ℝ) 0)
    rw [show sHat T () - s = (1 / ((T : ℝ) + 1)) • (![1, 0, 0] : Fin 3 → ℝ) by simp [sHat],
      norm_smul, Real.norm_of_nonneg (by positivity), h1, mul_one]
  have huniq : ∀ T ≥ 2, tolCompatibleRegimes a S (1 / 2) (sHat T ()) = {.stabilized} := fun T hT ↦
    (observational_uniqueness_det ha hS hs_mem hgap_gt (by
      rw [hunit_eq, hnorm_val T]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ T + 1)))).1
  have hconv : TendstoInMeasure (Measure.dirac ()) sHat atTop (fun _ ↦ s) := by
    rw [tendstoInMeasure_iff_measureReal_norm]; intro δ hδ
    refine tendsto_const_nhds.congr'
      (((tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 δ hδ).mono fun T hT ↦ ?_)
    have hempty : {ω : Unit | δ ≤ ‖sHat T ω - s‖} = ∅ := by ext ⟨⟩; simpa [hnorm_val T] using hT
    dsimp only; rw [hempty, measureReal_empty]
  have hex_min : ∀ T ω, ∃ R : DynamicalRegime,
      ∀ R', signatureDist a (S R) (sHat T ω) ≤ signatureDist a (S R') (sHat T ω) := fun T ω ↦ by
    obtain ⟨R, _, hR⟩ := Finset.exists_min_image Finset.univ
      (fun R' ↦ signatureDist a (S R') (sHat T ω)) ⟨.inert, Finset.mem_univ _⟩
    exact ⟨R, fun R' ↦ hR R' (Finset.mem_univ R')⟩
  choose Rhat hRhat using hex_min
  exact ⟨a, S, s, 1 / 2, 1 / 2, sForc, oOff, sHat, Rhat, ha, hS, hs_mem, hcompat,
    by norm_num, hgap_gt, hfloor, huniq, hRhat,
    tendsto_probReal_eq_of_compatibleRegimes_singleton ha hS hcompat hgap_pos hconv hRhat⟩

end Papers.arxiv_2609_25545
