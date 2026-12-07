module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Díaz-Infante Velasco, Yofre H.
   García Gómez, Jesús Adolfo Minjárez-Sosa, "Recursive Filtering and Stochastic Control under
   Finite Partition-Based Observations", arXiv:2608.13825 (v1), https://arxiv.org/abs/2608.13825.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import TauCeti.MeasureTheory.Integral.Bind
public import TauCeti.Probability.ConditionalProbability
public import PaperLib.MeasureTheory.Constructions.SuslinProbability
public import Papers.arxiv_2608_13825.Model
public import Papers.arxiv_2608_13825.Filtration

/-!
# Recursive Filtering under Partition-Based Observations

This module formalizes the three-stage recursive Bayesian filter for controlled hidden-state
processes observed through finite measurable state-space partitions under standard Lean axioms:
predictive Markov propagation, class-restricted unnormalized conditional measures and observation
probabilities, globally extended normalized posterior updates with harmless unreachable zero-mass
branches, classwise Radon–Nikodym and transition-density recursions, Giry Borel measurability and
trajectory well-posedness, and the prediction–likelihood representation.

## Main declarations

* `Papers.arxiv_2608_13825.predictiveOp`, `Papers.arxiv_2608_13825.one_step_prediction`,
  `Papers.arxiv_2608_13825.condExp_next_state_eq_predictiveOp`: predictive propagation
  $\mathcal{L}_u : \mathcal{P}(\mathcal{X}) \to \mathcal{P}(\mathcal{X})$ and one-step conditional
  predictive law $\pi_{t+1}^- = \mathcal{L}_{U_t}\pi_t$.
* `Papers.arxiv_2608_13825.unnormClassOp`, `Papers.arxiv_2608_13825.unnormClassMeasureOp`,
  `Papers.arxiv_2608_13825.classProb`, `Papers.arxiv_2608_13825.classProbENNReal`:
  class-restricted unnormalized conditional measure $\widetilde{\mathcal{L}}_{u,j}\mu$, predictive
  observation probability $p_j(\mu, u)$, and unique positive linear extension to finite measures.
* `Papers.arxiv_2608_13825.ZeroMassBranchReference`, `Papers.arxiv_2608_13825.filterUpdate`,
  `Papers.arxiv_2608_13825.measure_obsProcess_succ_eq_and_classProb_eq_zero`: reference measures
  $\rho_j$ on zero-mass branches, normalized update $\Phi_j(\mu, u)$, and nullity of unreachable
  observation branches.
* `Papers.arxiv_2608_13825.unnormClassDensity`, `Papers.arxiv_2608_13825.normClassDensity`,
  `Papers.arxiv_2608_13825.HasClassTransitionDensity`,
  `Papers.arxiv_2608_13825.explicitUnnormClassDensity`,
  `Papers.arxiv_2608_13825.explicitNormClassDensity`: classwise Radon–Nikodym and transition
  density recursions.
* `Papers.arxiv_2608_13825.random_filter_recursion`,
  `Papers.arxiv_2608_13825.recursive_filter_main`,
  `Papers.arxiv_2608_13825.recursive_posterior_density`,
  `Papers.arxiv_2608_13825.measurable_classProb`,
  `Papers.arxiv_2608_13825.measurable_filterUpdate`,
  `Papers.arxiv_2608_13825.classLikelihood`: main recursive filtering theorem, recursive density
  corollary, well-posedness and trajectory invariance, and deterministic indicator likelihoods.

## Source correspondence

* Section 4.1–4.7 & Appendix A (, Proposition 3
  , Proposition 4 ,
  Assumption 3 , Remark 5 ,
  Theorem 3 , Corollary 2 ,
  Proposition 5 , ,
  `arXiv:2608.13825v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13825

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

section ModelInstances

variable {Ω 𝒳 𝒰 E V : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
  [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}

instance BasicModelAssumptions.instIsProbabilityMeasureP
    (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) : IsProbabilityMeasure M.P := M.isProbabilityMeasure_P

instance BasicModelAssumptions.instIsProbabilityMeasureEta
    (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) : IsProbabilityMeasure M.ν_η :=
  M.isProbabilityMeasure_η

instance BasicModelAssumptions.instIsProbabilityMeasureEps
    (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) : IsProbabilityMeasure M.ν_ε :=
  M.isProbabilityMeasure_ε

end ModelInstances

private theorem measurable_sub_prodMk {Ω β γ : Type*} {𝒢 : MeasurableSpace Ω}
    [MeasurableSpace β] [MeasurableSpace γ] {f : Ω → β} {g : Ω → γ}
    (hf : Measurable[𝒢] f) (hg : Measurable[𝒢] g) : Measurable[𝒢] (fun ω ↦ (f ω, g ω)) :=
  @Measurable.prodMk Ω 𝒢 β γ _ _ f g hf hg

/-! ### Predictive propagation and one-step conditional prediction -/

section PredictiveOp

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]

/-- Action-indexed predictive propagation operator $\mathcal{L}_u : \mathcal{P}(\mathcal{X}) \to
\mathcal{P}(\mathcal{X})$ pushing a prior probability measure $\mu$ through the controlled Markov
kernel $Q(\cdot \mid x, u)$. -/
noncomputable def predictiveOp (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (u : 𝒰) (μ : ProbabilityMeasure 𝒳) : ProbabilityMeasure 𝒳 :=
  ⟨Q.comap (fun x ↦ (x, u)) measurable_prodMk_right ∘ₘ (μ : Measure 𝒳), inferInstance⟩

theorem coe_predictiveOp (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (u : 𝒰) (μ : ProbabilityMeasure 𝒳) :
    (predictiveOp Q u μ : Measure 𝒳) =
      Q.comap (fun x ↦ (x, u)) measurable_prodMk_right ∘ₘ (μ : Measure 𝒳) := rfl

@[simp]
theorem predictiveOp_toMeasure_apply (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (u : 𝒰) (μ : ProbabilityMeasure 𝒳) {C : Set 𝒳} (hC : MeasurableSet C) :
    (predictiveOp Q u μ : Measure 𝒳) C = ∫⁻ x, Q (x, u) C ∂(μ : Measure 𝒳) := by
  rw [coe_predictiveOp, Measure.bind_apply hC (Kernel.aemeasurable _)]; rfl

theorem predictiveOp_real_apply (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (u : 𝒰) (μ : ProbabilityMeasure 𝒳) {C : Set 𝒳} (hC : MeasurableSet C) :
    (predictiveOp Q u μ : Measure 𝒳).real C = ∫ x, (Q (x, u)).real C ∂(μ : Measure 𝒳) := by
  simp only [Measure.real, predictiveOp_toMeasure_apply Q u μ hC]
  exact (integral_toReal ((Q.measurable_coe hC).comp measurable_prodMk_right).aemeasurable
    (ae_of_all _ fun _ ↦ measure_lt_top _ _)).symm

theorem lintegral_predictiveOp (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q]
    (u : 𝒰) (μ : ProbabilityMeasure 𝒳) {φ : 𝒳 → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x', φ x' ∂(predictiveOp Q u μ : Measure 𝒳) =
      ∫⁻ x, ∫⁻ x', φ x' ∂Q (x, u) ∂(μ : Measure 𝒳) := by
  rw [coe_predictiveOp, Measure.lintegral_bind (Kernel.aemeasurable _) hφ.aemeasurable]; rfl

theorem integral_predictiveOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (u : 𝒰) (μ : ProbabilityMeasure 𝒳)
    {φ : 𝒳 → E} (hφ : Integrable φ (predictiveOp Q u μ : Measure 𝒳)) :
    ∫ x', φ x' ∂(predictiveOp Q u μ : Measure 𝒳) = ∫ x, ∫ x', φ x' ∂Q (x, u) ∂(μ : Measure 𝒳) := by
  rw [coe_predictiveOp] at hφ ⊢; rw [Measure.integral_bind (Kernel.aemeasurable _) hφ]; rfl

theorem predictiveOp_stateKernel_apply {E V : Type*} [MeasurableSpace E] [MeasurableSpace V]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) (ν_ε : Measure V)
    [IsProbabilityMeasure ν_η] [IsProbabilityMeasure ν_ε]
    (u : 𝒰) (μ : ProbabilityMeasure 𝒳) {C : Set 𝒳} (hC : MeasurableSet C) :
    (predictiveOp (stateKernel G hG ν_η ν_ε) u μ : Measure 𝒳) C =
      ∫⁻ x, ∫⁻ e, ∫⁻ v, C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (G (x, u, e, v))
        ∂ν_ε ∂ν_η ∂(μ : Measure 𝒳) := by
  rw [predictiveOp_toMeasure_apply _ u μ hC]
  exact lintegral_congr fun x ↦ stateKernel_apply G hG ν_η ν_ε x u hC

theorem integral_predictiveOp_stateKernel {E V : Type*} [MeasurableSpace E] [MeasurableSpace V]
    (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G) (ν_η : Measure E) (ν_ε : Measure V)
    [IsProbabilityMeasure ν_η] [IsProbabilityMeasure ν_ε] (u : 𝒰) (μ : ProbabilityMeasure 𝒳)
    {φ : 𝒳 → ℝ} (hφ : Measurable φ) (hφ_bdd : ∃ B, ∀ x, ‖φ x‖ ≤ B) :
    ∫ x', φ x' ∂(predictiveOp (stateKernel G hG ν_η ν_ε) u μ : Measure 𝒳) =
      ∫ x, ∫ e, ∫ v, φ (G (x, u, e, v)) ∂ν_ε ∂ν_η ∂(μ : Measure 𝒳) := by
  obtain ⟨B, hB⟩ := hφ_bdd
  rw [integral_predictiveOp _ u μ (Integrable.of_bound hφ.aestronglyMeasurable B (ae_of_all _ hB))]
  exact integral_congr_ae (ae_of_all _ fun x ↦ integral_stateKernel G hG ν_η ν_ε x u
    (Integrable.of_bound hφ.aestronglyMeasurable B (ae_of_all _ hB)))

theorem measurable_predictiveOp (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] :
    Measurable fun p : ProbabilityMeasure 𝒳 × 𝒰 ↦ predictiveOp Q p.2 p.1 := by
  rw [ProbabilityMeasure.measurable_iff_forall_measurableSet_apply]
  intro C hC; simp_rw [predictiveOp_toMeasure_apply _ _ _ hC]
  let κ : Kernel (ProbabilityMeasure 𝒳 × 𝒰) 𝒳 :=
    (TauCeti.Probability.samplingKernel 𝒳).comap Prod.fst measurable_fst
  have hf : Measurable fun q : (ProbabilityMeasure 𝒳 × 𝒰) × 𝒳 ↦ Q (q.2, q.1.2) C :=
    (Q.measurable_coe hC).comp (measurable_snd.prodMk measurable_fst.snd)
  simpa [κ] using Measurable.lintegral_kernel_prod_right' (κ := κ) hf

end PredictiveOp

private structure SubMeasRef (Ω : Type*) (_𝒢 : MeasurableSpace Ω) where val : Ω

private instance instMeasurableSpaceSubMeasRef {Ω : Type*} (𝒢 : MeasurableSpace Ω) :
    MeasurableSpace (SubMeasRef Ω 𝒢) := 𝒢.comap SubMeasRef.val

private def toSubMeasRef {Ω : Type*} (𝒢 : MeasurableSpace Ω) (ω : Ω) : SubMeasRef Ω 𝒢 := ⟨ω⟩

private theorem measurable_toSubMeasRef {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (h𝒢 : 𝒢 ≤ mΩ) : Measurable (toSubMeasRef 𝒢) := by
  rw [measurable_iff_comap_le]
  have h : (𝒢.comap SubMeasRef.val).comap (toSubMeasRef 𝒢) = 𝒢 := by
    rw [MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_id
  exact h.trans_le h𝒢

private def subMeasRefKernel {Ω 𝒳 : Type*} {𝒢 : MeasurableSpace Ω} [MeasurableSpace 𝒳]
    (π : Ω → ProbabilityMeasure 𝒳) (hπ : Measurable[𝒢] π) : Kernel (SubMeasRef Ω 𝒢) 𝒳 :=
  ⟨fun ω ↦ (π ω.val : Measure 𝒳),
    fun _ hs ↦ (@Measurable.of_comap_le (SubMeasRef Ω 𝒢) Ω _ 𝒢 SubMeasRef.val le_rfl)
      (hπ (measurable_subtype_coe hs))⟩

private instance instIsMarkovKernelSubMeasRefKernel {Ω 𝒳 : Type*} {𝒢 : MeasurableSpace Ω}
    [MeasurableSpace 𝒳] (π : Ω → ProbabilityMeasure 𝒳) (hπ : Measurable[𝒢] π) :
    IsMarkovKernel (subMeasRefKernel π hπ) := ⟨fun ω ↦ (π ω.val).prop⟩

private theorem setIntegral_regular_pair_eq {Ω 𝒳 𝒰 : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    {P : Measure Ω} [IsFiniteMeasure P] {h𝒢 : 𝒢 ≤ mΩ} {Z : Ω → 𝒳} {U : Ω → 𝒰}
    {π : Ω → ProbabilityMeasure 𝒳} (hπ : IsRegularCondProbVersion 𝒢 P h𝒢 Z π)
    (hZ : Measurable Z) (hU : Measurable[𝒢] U) {ψ : 𝒳 × 𝒰 → ℝ} (hψ : Measurable ψ)
    (hψ_bdd : ∃ B, ∀ p, ‖ψ p‖ ≤ B) :
    StronglyMeasurable[𝒢] (fun ω ↦ ∫ x, ψ (x, U ω) ∂(π ω : Measure 𝒳)) ∧
      ∀ ⦃A : Set Ω⦄, MeasurableSet[𝒢] A →
        ∫ ω in A, (∫ x, ψ (x, U ω) ∂(π ω : Measure 𝒳)) ∂P = ∫ ω in A, ψ (Z ω, U ω) ∂P := by
  obtain ⟨B, hB⟩ := hψ_bdd
  have hsub : Measurable (toSubMeasRef 𝒢) := measurable_toSubMeasRef h𝒢
  have hP' : IsFiniteMeasure (P.map (toSubMeasRef 𝒢)) := Measure.isFiniteMeasure_map P _
  let κ := subMeasRefKernel π hπ.measurable
  have hcomp_eq : (P.map (toSubMeasRef 𝒢)) ⊗ₘ κ = P.map (fun ω ↦ (toSubMeasRef 𝒢 ω, Z ω)) := by
    refine Measure.ext_prod fun {A} {C} hA hC ↦ ?_
    rw [Measure.compProd_apply_prod hA hC, Measure.restrict_map hsub hA,
      lintegral_map (κ.measurable_coe hC) hsub,
      Measure.map_apply (hsub.prodMk hZ) (hA.prod hC), mk_preimage_prod]
    rcases hA with ⟨D, hD, rfl⟩
    have hpre : toSubMeasRef 𝒢 ⁻¹' (SubMeasRef.val ⁻¹' D) = D := rfl
    have hreal : ∫ ω in D, (π ω : Measure 𝒳).real C ∂P = P.real (D ∩ Z ⁻¹' C) := by
      rw [setIntegral_congr_ae (h𝒢 D hD) ((hπ.measureReal_ae_eq_condExp hC).mono fun _ h _ ↦ h)]
      change ∫ ω in D, P[(Z ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω ∂P = _
      rw [setIntegral_condExp h𝒢 ((integrable_const (1 : ℝ)).indicator (hZ hC)) hD,
        setIntegral_indicator (hZ hC), setIntegral_const, smul_eq_mul, mul_one, inter_comm]
    simp_rw [Measure.real] at hreal
    have hm : Measurable fun ω : Ω ↦ (π ω : Measure 𝒳) C := (κ.measurable_coe hC).comp hsub
    rw [integral_toReal hm.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)] at hreal
    have hfin : (∫⁻ a in D, (π a : Measure 𝒳) C ∂P) ≠ ⊤ :=
      ((setLIntegral_le_lintegral _ _).trans_lt ((lintegral_mono fun a ↦
        (measure_mono (subset_univ C)).trans_eq (π a).prop.measure_univ).trans_lt
        (by rw [lintegral_const, one_mul]; exact measure_lt_top P univ))).ne
    rw [hpre]; exact (ENNReal.toReal_eq_toReal_iff' hfin (measure_ne_top P _)).mp hreal
  have hU' : Measurable (fun y : SubMeasRef Ω 𝒢 ↦ U y.val) :=
    fun _ hs ↦ (@Measurable.of_comap_le (SubMeasRef Ω 𝒢) Ω _ 𝒢 SubMeasRef.val le_rfl) (hU hs)
  let Ψ : SubMeasRef Ω 𝒢 × 𝒳 → ℝ := fun p ↦ ψ (p.2, U p.1.val)
  have hΨ : Measurable Ψ := hψ.comp (measurable_snd.prodMk (hU'.comp measurable_fst))
  have hSM' : StronglyMeasurable (fun y : SubMeasRef Ω 𝒢 ↦ ∫ x, Ψ (y, x) ∂κ y) :=
    hΨ.stronglyMeasurable.integral_kernel_prod_right'
  refine ⟨hSM'.comp_measurable (@measurable_toSubMeasRef Ω 𝒢 𝒢 le_rfl), fun A hA ↦ ?_⟩
  let A' : Set (SubMeasRef Ω 𝒢) := SubMeasRef.val ⁻¹' A
  have hA' : MeasurableSet A' := ⟨A, hA, rfl⟩
  have hProdInt : Integrable Ψ ((P.map (toSubMeasRef 𝒢)) ⊗ₘ κ) :=
    Integrable.of_bound hΨ.aestronglyMeasurable B (ae_of_all _ fun p ↦ hB (p.2, U p.1.val))
  change ∫ ω in toSubMeasRef 𝒢 ⁻¹' A',
      (fun y : SubMeasRef Ω 𝒢 ↦ ∫ x, Ψ (y, x) ∂κ y) (toSubMeasRef 𝒢 ω) ∂P = _
  rw [← setIntegral_map hA' hSM'.aestronglyMeasurable hsub.aemeasurable]
  simp_rw [show ∀ y : SubMeasRef Ω 𝒢, ∫ x, Ψ (y, x) ∂κ y = ∫ x in Set.univ, Ψ (y, x) ∂κ y from
    fun _ ↦ by simp]
  rw [← Measure.setIntegral_compProd hA' MeasurableSet.univ hProdInt.integrableOn, hcomp_eq,
    setIntegral_map (hA'.prod MeasurableSet.univ) hΨ.aestronglyMeasurable
      (hsub.prodMk hZ).aemeasurable]
  have hpre : (fun ω ↦ (toSubMeasRef 𝒢 ω, Z ω)) ⁻¹' (A' ×ˢ Set.univ) = A := by
    ext ω; simp [A', toSubMeasRef]
  rw [hpre]; rfl

section OneStepPrediction

variable {Ω 𝒳 𝒰 E V : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
  [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}

/-- Conditional expectation of any bounded Borel function of the next hidden state $X_{t+1}$ given
the controller filtration $\mathcal{H}_t$, expressed both via $\mathcal{L}_{U_t}\pi_t$ and as an
iterated integral over $(x, e, v)$. -/
theorem condExp_next_state_eq_predictiveOp (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (t : ℕ)
    {φ : 𝒳 → ℝ} (hφ : Measurable φ) (hφ_bdd : ∃ B, ∀ x, ‖φ x‖ ≤ B) :
    M.P[φ ∘ M.X (t + 1) | ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
      (fun ω ↦ ∫ x', φ x' ∂(predictiveOp (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
        (M.U t ω) (M.π t ω) : Measure 𝒳)) ∧
    M.P[φ ∘ M.X (t + 1) | ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
      (fun ω ↦ ∫ x, ∫ e, ∫ v, φ (M.G (x, M.U t ω, e, v))
        ∂M.ν_ε ∂M.ν_η ∂(M.π t ω : Measure 𝒳)) := by
  let Q := stateKernel M.G M.measurable_G M.ν_η M.ν_ε
  have : IsMarkovKernel Q := inferInstance
  obtain ⟨B, hB⟩ := hφ_bdd
  have hmain : M.P[φ ∘ M.X (t + 1) | ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
      fun ω ↦ ∫ x', φ x' ∂(predictiveOp Q (M.U t ω) (M.π t ω) : Measure 𝒳) := by
    let ψ : 𝒳 × 𝒰 → ℝ := fun xu ↦ ∫ x', φ x' ∂Q xu
    have hψ_meas : Measurable ψ :=
      (hφ.stronglyMeasurable.comp_measurable measurable_snd).integral_kernel_prod_right'.measurable
    have hψ_bdd : ∀ xu : 𝒳 × 𝒰, ‖ψ xu‖ ≤ max B 0 := fun xu ↦ by
      have : IsProbabilityMeasure (Q xu) := IsMarkovKernel.isProbabilityMeasure xu
      exact (norm_integral_le_integral_norm φ).trans
        ((integral_mono (Integrable.of_bound hφ.norm.aestronglyMeasurable B
          (ae_of_all _ fun x ↦ by simpa using hB x)) (integrable_const _)
          fun x ↦ (hB x).trans (le_max_left B 0)).trans_eq (by simp))
    obtain ⟨hSM_rhs, hSet_rhs⟩ := setIntegral_regular_pair_eq (M.isRegular_π t) (M.measurable_X t)
      (M.admissible.nonanticipative t) hψ_meas ⟨max B 0, hψ_bdd⟩
    have hrhs_eq : (fun ω ↦ ∫ x', φ x' ∂(predictiveOp Q (M.U t ω) (M.π t ω) : Measure 𝒳)) =
        fun ω ↦ ∫ x, ψ (x, M.U t ω) ∂(M.π t ω : Measure 𝒳) :=
      funext fun ω ↦ integral_predictiveOp Q (M.U t ω) (M.π t ω)
        (Integrable.of_bound hφ.aestronglyMeasurable B (ae_of_all _ hB))
    rw [hrhs_eq]
    have hInt_lhs : Integrable (φ ∘ M.X (t + 1)) M.P :=
      Integrable.of_bound (hφ.comp (M.measurable_X (t + 1))).aestronglyMeasurable B
        (ae_of_all _ fun ω ↦ hB (M.X (t + 1) ω))
    have hInt_rhs : Integrable (fun ω ↦ ∫ x, ψ (x, M.U t ω) ∂(M.π t ω : Measure 𝒳)) M.P :=
      Integrable.of_bound (hSM_rhs.mono (M.ctrlFiltration_le t)).aestronglyMeasurable (max B 0)
        (ae_of_all _ fun ω ↦ (norm_integral_le_integral_norm _).trans
          ((integral_mono (Integrable.of_bound
            (hψ_meas.comp measurable_prodMk_right).norm.aestronglyMeasurable (max B 0)
            (ae_of_all _ fun x ↦ by simpa using hψ_bdd (x, M.U t ω)))
            (integrable_const _) fun x ↦ hψ_bdd (x, M.U t ω)).trans_eq (by simp)))
    refine (ae_eq_condExp_of_forall_setIntegral_eq (M.ctrlFiltration_le t) hInt_lhs
      (fun _ _ _ ↦ hInt_rhs.integrableOn) (fun A hA _ ↦ ?_) hSM_rhs.aestronglyMeasurable).symm
    rw [hSet_rhs hA]
    have hIndℱ := indep_ctrlFiltration_sup_state_noise M.measurable_G M.part M.dynamics
      M.independence M.measurable_X₀ M.measurable_η M.measurable_ε
      (fun s _ ↦ M.admissible.nonanticipative s) (t := t)
    let W : Ω → Fin 2 × (𝒳 × 𝒰) :=
      fun ω ↦ (A.indicator (fun _ ↦ (1 : Fin 2)) ω, (M.X t ω, M.U t ω))
    let N : Ω → E × V := fun ω ↦ (M.η t ω, M.ε t ω)
    have hW_ℱ : Measurable[ctrlFiltration (obsProcess M.part M.X) M.U t ⊔
        MeasurableSpace.comap (M.X t) inferInstance] W :=
      measurable_sub_prodMk ((measurable_const.indicator hA).mono le_sup_left le_rfl)
        (measurable_sub_prodMk
          ((@Measurable.of_comap_le Ω 𝒳 _ _ (M.X t) le_rfl).mono le_sup_right le_rfl)
          ((M.admissible.nonanticipative t).mono le_sup_left le_rfl))
    have hW_m : Measurable W :=
      (measurable_const.indicator (M.ctrlFiltration_le t A hA)).prodMk
        ((M.measurable_X t).prodMk (M.measurable_U t))
    have hN_m : Measurable N := (M.measurable_η t).prodMk (M.measurable_ε t)
    have hIndWN : IndepFun W N M.P := indep_of_indep_of_le hIndℱ hW_ℱ.comap_le le_rfl
    have hMapWN : M.P.map (fun ω ↦ (W ω, N ω)) = (M.P.map W).prod (M.ν_η.prod M.ν_ε) :=
      (hIndWN.hasLaw_prod (HasLaw.mk hW_m.aemeasurable rfl) (M.independence.hasLaw_pair t)).map_eq
    let sgn : Fin 2 → ℝ := fun b ↦ if b = 1 then 1 else 0
    have hsgn_meas : Measurable sgn := measurable_of_countable sgn
    let F : (Fin 2 × (𝒳 × 𝒰)) × (E × V) → ℝ :=
      fun q ↦ sgn q.1.1 * φ (M.G (q.1.2.1, q.1.2.2, q.2.1, q.2.2))
    have hF_meas : Measurable F :=
      (hsgn_meas.comp measurable_fst.fst).mul (hφ.comp (M.measurable_G.comp
        (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk
          (measurable_snd.fst.prodMk measurable_snd.snd)))))
    have hF_int : Integrable F ((M.P.map W).prod (M.ν_η.prod M.ν_ε)) := by
      have : IsProbabilityMeasure (M.P.map W) :=
        ⟨by rw [Measure.map_apply hW_m MeasurableSet.univ]; simp⟩
      refine Integrable.of_bound hF_meas.aestronglyMeasurable (max B 0) (ae_of_all _ fun q ↦ ?_)
      dsimp only [F, sgn]
      split_ifs
      · simpa using (hB _).trans (le_max_left B 0)
      · simp
    have hLHS : ∫ q, F q ∂(M.P.map (fun ω ↦ (W ω, N ω))) =
        ∫ ω in A, (φ ∘ M.X (t + 1)) ω ∂M.P := by
      rw [integral_map (hW_m.prodMk hN_m).aemeasurable hF_meas.aestronglyMeasurable,
        ← integral_indicator (M.ctrlFiltration_le t A hA)]
      congr with ω; by_cases hω : ω ∈ A <;> simp [F, W, N, sgn, hω, M.dynamics t ω]
    have hRHS : ∫ q, F q ∂((M.P.map W).prod (M.ν_η.prod M.ν_ε)) =
        ∫ ω in A, ψ (M.X t ω, M.U t ω) ∂M.P := by
      rw [integral_prod F hF_int]
      have hinner : ∀ w : Fin 2 × (𝒳 × 𝒰),
          (∫ ev, F (w, ev) ∂(M.ν_η.prod M.ν_ε)) = sgn w.1 * ψ w.2 := fun w ↦ by
        dsimp only [F, ψ, Q]; rw [integral_const_mul]; congr 1
        have hG_m : Measurable (fun ev : E × V ↦ M.G (w.2.1, w.2.2, ev.1, ev.2)) :=
          M.measurable_G.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        rw [stateKernel_apply_eq_map, integral_map hG_m.aemeasurable hφ.aestronglyMeasurable]
      simp_rw [hinner]
      have hw_meas : Measurable (fun w : Fin 2 × (𝒳 × 𝒰) ↦ sgn w.1 * ψ w.2) :=
        (hsgn_meas.comp measurable_fst).mul (hψ_meas.comp measurable_snd)
      rw [integral_map hW_m.aemeasurable hw_meas.aestronglyMeasurable,
        ← integral_indicator (M.ctrlFiltration_le t A hA)]
      congr with ω; by_cases hω : ω ∈ A <;> simp [W, sgn, hω]
    rw [← hRHS, ← hMapWN, hLHS]
  exact ⟨hmain, hmain.mono fun ω hω ↦ hω.trans
    (integral_predictiveOp_stateKernel M.G M.measurable_G M.ν_η M.ν_ε
      (M.U t ω) (M.π t ω) hφ ⟨B, hB⟩)⟩

/-- One-step predictive propagation identity $\pi_{t+1}^- = \mathcal{L}_{U_t}\pi_t$ almost surely
under $\mathbb{P}$. -/
theorem one_step_prediction (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (t : ℕ) :
    M.π_pred t =ᵐ[M.P] fun ω ↦
      predictiveOp (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) (M.U t ω) (M.π t ω) := by
  have := M.standardBorel_𝒳
  have hPair : Measurable[ctrlFiltration (obsProcess M.part M.X) M.U t]
      (fun ω ↦ (M.π t ω, M.U t ω)) :=
    measurable_sub_prodMk (M.isRegular_π t).measurable (M.admissible.nonanticipative t)
  have hmPred := measurable_predictiveOp (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
  refine ae_eq_of_forall_measurableSet_measureReal_eq (M.ctrlFiltration_le t)
    (M.isRegular_π_pred t).measurable (fun _ hs ↦ hPair (hmPred hs)) fun C hC ↦ ?_
  have hφ_bdd : ∃ B, ∀ x : 𝒳, ‖C.indicator (fun _ ↦ (1 : ℝ)) x‖ ≤ B :=
    ⟨1, fun x ↦ by by_cases hx : x ∈ C <;> simp [hx]⟩
  refine ((M.isRegular_π_pred t).measureReal_ae_eq_condExp hC).trans
    ((condExp_next_state_eq_predictiveOp M t (measurable_const.indicator hC) hφ_bdd).1.mono
      fun _ hω ↦ ?_)
  simpa [integral_indicator hC, Measure.real] using hω

end OneStepPrediction

/-! ### Class-restricted unnormalized conditional measures and observation probabilities -/

section ClassRestricted

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}

/-- Class-restricted unnormalized conditional measure $\widetilde{\mathcal{L}}_{u,j}\mu(C) =
(\mathcal{L}_u\mu)(C \cap O_j)$ associated with observable class $O_j$. -/
noncomputable def unnormClassOp (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (u : 𝒰) (j : Fin (r + 1)) (μ : ProbabilityMeasure 𝒳) : Measure 𝒳 :=
  restrictMeasure (predictiveOp Q u μ : Measure 𝒳) (Part.obsClass j)

/-- Positive linear extension of $\nu \mapsto (\mathcal{L}_u\nu)|_{O_j}$ to arbitrary measures. -/
noncomputable def unnormClassMeasureOp (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) (u : 𝒰) (j : Fin (r + 1)) (ν : Measure 𝒳) : Measure 𝒳 :=
  restrictMeasure (Q.comap (fun x ↦ (x, u)) measurable_prodMk_right ∘ₘ ν) (Part.obsClass j)

theorem unnormClassMeasureOp_coe_prob (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (u : 𝒰) (j : Fin (r + 1)) (μ : ProbabilityMeasure 𝒳) :
    unnormClassMeasureOp Part Q u j (μ : Measure 𝒳) = unnormClassOp Part Q u j μ := rfl

instance instIsFiniteMeasureUnnormClassOp (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (u : 𝒰) (j : Fin (r + 1))
    (μ : ProbabilityMeasure 𝒳) : IsFiniteMeasure (unnormClassOp Part Q u j μ) := by
  rw [unnormClassOp, restrictMeasure_def]; infer_instance

instance instIsFiniteMeasureUnnormClassMeasureOp (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (u : 𝒰) (j : Fin (r + 1))
    (ν : Measure 𝒳) [IsFiniteMeasure ν] : IsFiniteMeasure (unnormClassMeasureOp Part Q u j ν) := by
  rw [unnormClassMeasureOp, restrictMeasure_def]; infer_instance

@[simp]
theorem unnormClassOp_apply (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (u : 𝒰) (j : Fin (r + 1)) (μ : ProbabilityMeasure 𝒳) (C : Set 𝒳) :
    unnormClassOp Part Q u j μ C = (predictiveOp Q u μ : Measure 𝒳) (C ∩ Part.obsClass j) :=
  restrictMeasure_apply_of_measurableSet _ (Part.measurableSet_obsClass j) C

theorem unnormClassOp_compl_obsClass (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (u : 𝒰) (j : Fin (r + 1)) (μ : ProbabilityMeasure 𝒳) :
    unnormClassOp Part Q u j μ (Part.obsClass j)ᶜ = 0 := by simp

/-- Extended-nonnegative-real predictive probability $(\mathcal{L}_u\mu)(O_j)$ of class $j$. -/
noncomputable def classProbENNReal (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (μ : ProbabilityMeasure 𝒳) (u : 𝒰) (j : Fin (r + 1)) : ℝ≥0∞ :=
  (predictiveOp Q u μ : Measure 𝒳) (Part.obsClass j)

/-- One-step predictive probability $p_j(\mu, u) = (\mathcal{L}_u\mu)(O_j) \in [0, 1]$ of
observing class $j$ after applying action $u$ from prior $\mu$. -/
noncomputable def classProb (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (μ : ProbabilityMeasure 𝒳) (u : 𝒰) (j : Fin (r + 1)) : ℝ :=
  (predictiveOp Q u μ : Measure 𝒳).real (Part.obsClass j)

theorem unnormClassOp_univ_eq (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (u : 𝒰) (j : Fin (r + 1)) (μ : ProbabilityMeasure 𝒳) :
    unnormClassOp Part Q u j μ Set.univ = classProbENNReal Part Q μ u j := by
  simp [classProbENNReal]

theorem unnormClassOp_real_univ_eq (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (u : 𝒰) (j : Fin (r + 1)) (μ : ProbabilityMeasure 𝒳) :
    (unnormClassOp Part Q u j μ).real Set.univ = classProb Part Q μ u j := by
  simp [Measure.real, classProb]

theorem classProb_nonneg (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (μ : ProbabilityMeasure 𝒳) (u : 𝒰) (j : Fin (r + 1)) :
    0 ≤ classProb Part Q μ u j := measureReal_nonneg

theorem classProb_le_one (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (μ : ProbabilityMeasure 𝒳) (u : 𝒰) (j : Fin (r + 1)) :
    classProb Part Q μ u j ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

theorem classProb_eq_zero_iff (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (μ : ProbabilityMeasure 𝒳) (u : 𝒰) (j : Fin (r + 1)) :
    classProb Part Q μ u j = 0 ↔ (predictiveOp Q u μ : Measure 𝒳) (Part.obsClass j) = 0 := by
  rw [classProb, Measure.real, ENNReal.toReal_eq_zero_iff]
  exact or_iff_left (measure_ne_top _ _)

theorem classProb_pos_iff (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (μ : ProbabilityMeasure 𝒳) (u : 𝒰) (j : Fin (r + 1)) :
    0 < classProb Part Q μ u j ↔ (predictiveOp Q u μ : Measure 𝒳) (Part.obsClass j) ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, classProb_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨classProb_nonneg Part Q μ u j, h⟩⟩

theorem isProbabilityMeasure_unnormClassOp_iff (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (u : 𝒰) (j : Fin (r + 1))
    (μ : ProbabilityMeasure 𝒳) :
    IsProbabilityMeasure (unnormClassOp Part Q u j μ) ↔ classProb Part Q μ u j = 1 := by
  rw [isProbabilityMeasure_iff, unnormClassOp_univ_eq]
  have hof : ENNReal.ofReal (classProb Part Q μ u j) = classProbENNReal Part Q μ u j :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [← hof]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have htr := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (classProb_nonneg Part Q μ u j), ENNReal.toReal_one] at htr

theorem sum_classProbENNReal_eq_one (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (μ : ProbabilityMeasure 𝒳) (u : 𝒰) :
    ∑ j : Fin (r + 1), classProbENNReal Part Q μ u j = 1 := by
  simp only [classProbENNReal]
  rw [← measure_biUnion_finset (fun _ _ _ _ hij ↦ Part.pairwiseDisjoint_obsClass hij)
    (fun i _ ↦ Part.measurableSet_obsClass i)]
  simp [Part.iUnion_obsClass_eq_univ]

theorem sum_classProb_eq_one (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (μ : ProbabilityMeasure 𝒳) (u : 𝒰) :
    ∑ j : Fin (r + 1), classProb Part Q μ u j = 1 := by
  have heq : (fun j ↦ classProb Part Q μ u j) =
      fun j ↦ (classProbENNReal Part Q μ u j).toReal := rfl
  rw [heq, ← ENNReal.toReal_sum (s := Finset.univ) (f := fun j ↦ classProbENNReal Part Q μ u j)
    (fun _ _ ↦ measure_ne_top _ _), sum_classProbENNReal_eq_one, ENNReal.toReal_one]

theorem sum_classProb_castSucc_eq_one_of_residual_empty (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (μ : ProbabilityMeasure 𝒳) (u : 𝒰)
    (hempty : Part.obsClass (Fin.last r) = ∅) :
    ∑ j : Fin r, classProb Part Q μ u j.castSucc = 1 := by
  have h := sum_classProb_eq_one Part Q μ u
  rw [Fin.sum_univ_castSucc] at h
  have hlast : classProb Part Q μ u (Fin.last r) = 0 := by simp [classProb, hempty]
  linarith

theorem unnormClassOp_stateKernel_apply {E V : Type*} [MeasurableSpace E] [MeasurableSpace V]
    (Part : ObservablePartition 𝒳 m r) (G : 𝒳 × 𝒰 × E × V → 𝒳) (hG : Measurable G)
    (ν_η : Measure E) (ν_ε : Measure V) [IsProbabilityMeasure ν_η] [IsProbabilityMeasure ν_ε]
    (u : 𝒰) (j : Fin (r + 1)) (μ : ProbabilityMeasure 𝒳) {C : Set 𝒳} (hC : MeasurableSet C) :
    unnormClassOp Part (stateKernel G hG ν_η ν_ε) u j μ C =
      ∫⁻ x, ∫⁻ e, ∫⁻ v, (C ∩ Part.obsClass j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (G (x, u, e, v))
        ∂ν_ε ∂ν_η ∂(μ : Measure 𝒳) := by
  rw [unnormClassOp_apply]
  exact predictiveOp_stateKernel_apply G hG ν_η ν_ε u μ (hC.inter (Part.measurableSet_obsClass j))

theorem measurable_classProb (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (j : Fin (r + 1)) :
    Measurable fun p : ProbabilityMeasure 𝒳 × 𝒰 ↦ classProb Part Q p.1 p.2 j :=
  (ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp (measurable_predictiveOp Q)
    (Part.obsClass j) (Part.measurableSet_obsClass j)).ennreal_toReal

theorem unnormClassMeasureOp_zero (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    (u : 𝒰) (j : Fin (r + 1)) : unnormClassMeasureOp Part Q u j 0 = 0 := by
  simp [unnormClassMeasureOp, restrictMeasure_def]

theorem unnormClassMeasureOp_add (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    (u : 𝒰) (j : Fin (r + 1)) (ν₁ ν₂ : Measure 𝒳) :
    unnormClassMeasureOp Part Q u j (ν₁ + ν₂) =
      unnormClassMeasureOp Part Q u j ν₁ + unnormClassMeasureOp Part Q u j ν₂ := by
  rw [unnormClassMeasureOp, unnormClassMeasureOp, unnormClassMeasureOp, restrictMeasure_def,
    restrictMeasure_def, restrictMeasure_def, Measure.comp_add, Measure.restrict_add]

theorem unnormClassMeasureOp_smul (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    (u : 𝒰) (j : Fin (r + 1)) (c : ℝ≥0∞) (ν : Measure 𝒳) :
    unnormClassMeasureOp Part Q u j (c • ν) = c • unnormClassMeasureOp Part Q u j ν := by
  rw [unnormClassMeasureOp, unnormClassMeasureOp, restrictMeasure_def, restrictMeasure_def,
    Measure.comp_smul, Measure.restrict_smul]

theorem unnormClassMeasureOp_mono (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    (u : 𝒰) (j : Fin (r + 1)) {ν₁ ν₂ : Measure 𝒳} (h : ν₁ ≤ ν₂) :
    unnormClassMeasureOp Part Q u j ν₁ ≤ unnormClassMeasureOp Part Q u j ν₂ :=
  Measure.le_iff.mpr fun C hC ↦ by
    simp only [unnormClassMeasureOp, restrictMeasure_apply _ _ hC,
      Measure.bind_apply (hC.inter (Part.measurableSet_obsClass j)) (Kernel.aemeasurable _)]
    exact lintegral_mono' h le_rfl

theorem unnormClassOp_convex_comb (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (u : 𝒰) (j : Fin (r + 1)) {μ μ₁ μ₂ : ProbabilityMeasure 𝒳} {a b : ℝ≥0∞}
    (hconv : (μ : Measure 𝒳) = a • (μ₁ : Measure 𝒳) + b • (μ₂ : Measure 𝒳)) :
    unnormClassOp Part Q u j μ =
      a • unnormClassOp Part Q u j μ₁ + b • unnormClassOp Part Q u j μ₂ := by
  rw [← unnormClassMeasureOp_coe_prob, hconv, unnormClassMeasureOp_add, unnormClassMeasureOp_smul,
    unnormClassMeasureOp_smul, unnormClassMeasureOp_coe_prob, unnormClassMeasureOp_coe_prob]

/-- Any operator on measures that vanishes at zero, is positively homogeneous over probability
measures, and extends $\widetilde{\mathcal{L}}_{u,j}$ on $\mathcal{P}(\mathcal{X})$ agrees uniquely
with `unnormClassMeasureOp` on the cone of finite nonnegative measures on $\mathcal{X}$. -/
theorem eq_unnormClassMeasureOp_of_prob (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (u : 𝒰) (j : Fin (r + 1)) {T : Measure 𝒳 → Measure 𝒳} (h0 : T 0 = 0)
    (hsmul : ∀ (c : ℝ≥0∞) (μ : ProbabilityMeasure 𝒳),
      T (c • (μ : Measure 𝒳)) = c • T (μ : Measure 𝒳))
    (hprob : ∀ μ : ProbabilityMeasure 𝒳, T (μ : Measure 𝒳) = unnormClassOp Part Q u j μ)
    (ν : Measure 𝒳) [IsFiniteMeasure ν] : T ν = unnormClassMeasureOp Part Q u j ν := by
  by_cases hν : ν Set.univ = 0
  · rw [Measure.measure_univ_eq_zero.mp hν, h0, unnormClassMeasureOp_zero]
  · have htop : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
    let μ₀ : ProbabilityMeasure 𝒳 :=
      ⟨(ν Set.univ)⁻¹ • ν, ⟨by simp [ENNReal.inv_mul_cancel hν htop]⟩⟩
    have hν_eq : ν = (ν Set.univ) • (μ₀ : Measure 𝒳) := by
      change ν = (ν Set.univ) • ((ν Set.univ)⁻¹ • ν)
      rw [smul_smul, ENNReal.mul_inv_cancel hν htop, one_smul]
    rw [hν_eq, hsmul, hprob, unnormClassMeasureOp_smul, unnormClassMeasureOp_coe_prob]

end ClassRestricted

section ClassCondExp

variable {Ω 𝒳 𝒰 E V : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
  [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}

theorem condExp_state_obsProcess_eq_unnormClassOp (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r)
    (t : ℕ) (j : Fin (r + 1)) {C : Set 𝒳} (hC : MeasurableSet C) :
    M.P[(fun ω ↦ C.indicator (fun _ ↦ (1 : ℝ)) (M.X (t + 1) ω) *
        {ω' | obsProcess M.part M.X (t + 1) ω' = j}.indicator (fun _ ↦ (1 : ℝ)) ω) |
      ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
    fun ω ↦ (unnormClassOp M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
      (M.U t ω) j (M.π t ω)).real C := by
  have hCJ : MeasurableSet (C ∩ M.part.obsClass j) := hC.inter (M.part.measurableSet_obsClass j)
  have hfun : (fun ω ↦ C.indicator (fun _ ↦ (1 : ℝ)) (M.X (t + 1) ω) *
      {ω' | obsProcess M.part M.X (t + 1) ω' = j}.indicator (fun _ ↦ (1 : ℝ)) ω) =
      ((C ∩ M.part.obsClass j).indicator fun _ ↦ (1 : ℝ)) ∘ M.X (t + 1) := by
    ext ω; rw [indicator_obsProcess_eq]
    by_cases hxC : M.X (t + 1) ω ∈ C <;> by_cases hxJ : M.X (t + 1) ω ∈ M.part.obsClass j <;>
      simp [hxC, hxJ]
  rw [hfun]
  have hbdd : ∃ B, ∀ x : 𝒳, ‖(C ∩ M.part.obsClass j).indicator (fun _ ↦ (1 : ℝ)) x‖ ≤ B :=
    ⟨1, fun x ↦ by by_cases hx : x ∈ C ∩ M.part.obsClass j <;> simp [hx]⟩
  refine (condExp_next_state_eq_predictiveOp M t (measurable_const.indicator hCJ) hbdd).1.mono
    fun _ hω ↦ ?_
  simpa [integral_indicator hCJ, Measure.real] using hω

theorem condExp_obsProcess_succ_eq_classProb (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r)
    (t : ℕ) (j : Fin (r + 1)) :
    M.P[{ω | obsProcess M.part M.X (t + 1) ω = j}.indicator (fun _ ↦ (1 : ℝ)) |
      ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
    fun ω ↦ classProb M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
      (M.π t ω) (M.U t ω) j := by
  simpa [unnormClassOp_real_univ_eq] using
    condExp_state_obsProcess_eq_unnormClassOp M t j MeasurableSet.univ

end ClassCondExp

/-! ### Normalized conditional filter, zero-mass branches, and nullity of unreachable events -/

/-- Family of fixed reference probability measures $\rho_j \in \mathcal{P}(\mathcal{X})$ supported
on each nonempty observable class $O_j$, used solely to extend the normalized filter update to
unreachable zero-mass branches $p_j(\mu, u) = 0$. -/
structure ZeroMassBranchReference {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) where
  /-- Fixed reference probability measure $\rho_j \in \mathcal{P}(\mathcal{X})$ for each
  nonempty observable class $O_j$. -/
  ref : ∀ j : Fin (r + 1), (Part.obsClass j).Nonempty → ProbabilityMeasure 𝒳
  /-- Each reference probability measure concentrates on $O_j$: $\rho_j(O_j) = 1$. -/
  ref_obsClass_eq_one : ∀ (j : Fin (r + 1)) (hj : (Part.obsClass j).Nonempty),
    (ref j hj : Measure 𝒳) (Part.obsClass j) = 1

theorem ZeroMassBranchReference.nonempty {𝒳 : Type*} [MeasurableSpace 𝒳] {m r : ℕ}
    (Part : ObservablePartition 𝒳 m r) : Nonempty (ZeroMassBranchReference Part) :=
  ⟨⟨fun _ hj ↦ diracProba hj.some, fun _ hj ↦ diracProba_toMeasure_apply_of_mem hj.some_mem⟩⟩

section FilterUpdate

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}

/-- Globally defined normalized conditional filter map $\Phi_j : \mathcal{P}(\mathcal{X}) \times
\mathcal{U} \to \mathcal{P}(\mathcal{X})$ equal to $(\widetilde{\mathcal{L}}_{u,j}\mu) /
p_j(\mu, u)$ when $p_j(\mu, u) > 0$ and to $\rho_j$ when $p_j(\mu, u) = 0$. -/
noncomputable def filterUpdate (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part) (j : Fin (r + 1))
    (hj : (Part.obsClass j).Nonempty) (μ : ProbabilityMeasure 𝒳) (u : 𝒰) :
    ProbabilityMeasure 𝒳 := by
  classical
  exact if h : (predictiveOp Q u μ : Measure 𝒳) (Part.obsClass j) = 0
    then Z.ref j hj else condProbMeasure (predictiveOp Q u μ) (Part.obsClass j) h

theorem filterUpdate_of_ne_zero (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part) (j : Fin (r + 1))
    (hj : (Part.obsClass j).Nonempty) {μ : ProbabilityMeasure 𝒳} {u : 𝒰}
    (h : (predictiveOp Q u μ : Measure 𝒳) (Part.obsClass j) ≠ 0) :
    filterUpdate Part Q Z j hj μ u = condProbMeasure (predictiveOp Q u μ) (Part.obsClass j) h := by
  classical rw [filterUpdate]; split_ifs with h0; exacts [(h h0).elim, rfl]

theorem filterUpdate_of_pos (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part) (j : Fin (r + 1))
    (hj : (Part.obsClass j).Nonempty) {μ : ProbabilityMeasure 𝒳} {u : 𝒰}
    (h : 0 < classProb Part Q μ u j) :
    filterUpdate Part Q Z j hj μ u =
      condProbMeasure (predictiveOp Q u μ) (Part.obsClass j)
        ((classProb_pos_iff Part Q μ u j).mp h) :=
  filterUpdate_of_ne_zero Part Q Z j hj ((classProb_pos_iff Part Q μ u j).mp h)

theorem filterUpdate_of_zero (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part) (j : Fin (r + 1))
    (hj : (Part.obsClass j).Nonempty) {μ : ProbabilityMeasure 𝒳} {u : 𝒰}
    (h : classProb Part Q μ u j = 0) : filterUpdate Part Q Z j hj μ u = Z.ref j hj := by
  classical
  have h0 := (classProb_eq_zero_iff Part Q μ u j).mp h
  rw [filterUpdate]; split_ifs; rfl

theorem filterUpdate_toMeasure_apply_of_pos (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part) (j : Fin (r + 1))
    (hj : (Part.obsClass j).Nonempty) {μ : ProbabilityMeasure 𝒳} {u : 𝒰}
    (h : 0 < classProb Part Q μ u j) {C : Set 𝒳} (hC : MeasurableSet C) :
    (filterUpdate Part Q Z j hj μ u : Measure 𝒳) C =
      unnormClassOp Part Q u j μ C / classProbENNReal Part Q μ u j := by
  rw [filterUpdate_of_pos Part Q Z j hj h, condProbMeasure_toMeasure_apply _ _ _ hC,
    unnormClassOp_apply, classProbENNReal]

theorem filterUpdate_real_apply_of_pos (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part) (j : Fin (r + 1))
    (hj : (Part.obsClass j).Nonempty) {μ : ProbabilityMeasure 𝒳} {u : 𝒰}
    (h : 0 < classProb Part Q μ u j) {C : Set 𝒳} (hC : MeasurableSet C) :
    (filterUpdate Part Q Z j hj μ u : Measure 𝒳).real C =
      (unnormClassOp Part Q u j μ).real C / classProb Part Q μ u j := by
  simp only [Measure.real, filterUpdate_toMeasure_apply_of_pos Part Q Z j hj h hC,
    ENNReal.toReal_div, classProb, classProbENNReal]

theorem filterUpdate_obsClass_eq_one (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part) (j : Fin (r + 1))
    (hj : (Part.obsClass j).Nonempty) (μ : ProbabilityMeasure 𝒳) (u : 𝒰) :
    (filterUpdate Part Q Z j hj μ u : Measure 𝒳) (Part.obsClass j) = 1 := by
  classical
  rw [filterUpdate]; split_ifs with h
  · exact Z.ref_obsClass_eq_one j hj
  · exact condProbMeasure_self (predictiveOp Q u μ) (Part.obsClass j) h

theorem measurable_filterUpdate (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part) (j : Fin (r + 1))
    (hj : (Part.obsClass j).Nonempty) :
    Measurable fun p : ProbabilityMeasure 𝒳 × 𝒰 ↦ filterUpdate Part Q Z j hj p.1 p.2 := by
  classical
  rw [ProbabilityMeasure.measurable_iff_forall_measurableSet_apply]
  intro C hC
  have hmPred := ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp
    (measurable_predictiveOp Q)
  have hf_den := hmPred (Part.obsClass j) (Part.measurableSet_obsClass j)
  have hf_num := hmPred (C ∩ Part.obsClass j) (hC.inter (Part.measurableSet_obsClass j))
  let S₀ : Set (ProbabilityMeasure 𝒳 × 𝒰) :=
    {p | (predictiveOp Q p.2 p.1 : Measure 𝒳) (Part.obsClass j) = 0}
  have hpiece : (fun p : ProbabilityMeasure 𝒳 × 𝒰 ↦
        (filterUpdate Part Q Z j hj p.1 p.2 : Measure 𝒳) C) =
      S₀.piecewise (fun _ ↦ (Z.ref j hj : Measure 𝒳) C)
        (fun p ↦ (predictiveOp Q p.2 p.1 : Measure 𝒳) (C ∩ Part.obsClass j) /
          (predictiveOp Q p.2 p.1 : Measure 𝒳) (Part.obsClass j)) := by
    ext p
    by_cases hp : (predictiveOp Q p.2 p.1 : Measure 𝒳) (Part.obsClass j) = 0
    · rw [Set.piecewise_eq_of_mem _ _ _ hp,
        filterUpdate_of_zero Part Q Z j hj ((classProb_eq_zero_iff Part Q p.1 p.2 j).mpr hp)]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hp, filterUpdate_of_ne_zero Part Q Z j hj hp,
        condProbMeasure_toMeasure_apply _ _ _ hC]
  rw [hpiece]
  exact Measurable.piecewise (measurableSet_eq_fun hf_den measurable_const)
    measurable_const (hf_num.div hf_den)

end FilterUpdate

/-- Zero-mass branches are unreachable along admissible sample paths: the joint event
$\{Y_{t+1} = j,\; p_j(\pi_t, U_t) = 0\}$ has probability zero under $\mathbb{P}$. -/
theorem measure_obsProcess_succ_eq_and_classProb_eq_zero {Ω 𝒳 𝒰 E V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
    [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}
    (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (t : ℕ) (j : Fin (r + 1)) :
    M.P {ω | obsProcess M.part M.X (t + 1) ω = j ∧
      classProb M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
        (M.π t ω) (M.U t ω) j = 0} = 0 := by
  let Q := stateKernel M.G M.measurable_G M.ν_η M.ν_ε
  have : IsMarkovKernel Q := inferInstance
  let Z_j : Set Ω := {ω | classProb M.part Q (M.π t ω) (M.U t ω) j = 0}
  have hPair : Measurable[ctrlFiltration (obsProcess M.part M.X) M.U t]
      (fun ω ↦ (M.π t ω, M.U t ω)) :=
    measurable_sub_prodMk (M.isRegular_π t).measurable (M.admissible.nonanticipative t)
  have hp_meas : Measurable[ctrlFiltration (obsProcess M.part M.X) M.U t]
      (fun ω ↦ classProb M.part Q (M.π t ω) (M.U t ω) j) :=
    fun _ hs ↦ hPair (measurable_classProb M.part Q j hs)
  have hZ_j : MeasurableSet[ctrlFiltration (obsProcess M.part M.X) M.U t] Z_j :=
    hp_meas (measurableSet_singleton 0)
  let E_obs : Set Ω := {ω | obsProcess M.part M.X (t + 1) ω = j}
  have hE_obs : MeasurableSet E_obs := by
    change MeasurableSet {ω | obsProcess M.part M.X (t + 1) ω = j}
    rw [setOf_obsProcess_eq]; exact M.measurable_X (t + 1) (M.part.measurableSet_obsClass j)
  rw [show {ω | obsProcess M.part M.X (t + 1) ω = j ∧
      classProb M.part Q (M.π t ω) (M.U t ω) j = 0} = Z_j ∩ E_obs by ext ω; exact and_comm]
  have hreal : M.P.real (Z_j ∩ E_obs) = 0 := by
    rw [show M.P.real (Z_j ∩ E_obs) = ∫ ω in Z_j, E_obs.indicator (fun _ ↦ (1 : ℝ)) ω ∂M.P by
        rw [setIntegral_indicator hE_obs, setIntegral_const, smul_eq_mul, mul_one],
      ← setIntegral_condExp (M.ctrlFiltration_le t)
        ((integrable_const (1 : ℝ)).indicator hE_obs) hZ_j,
      setIntegral_congr_ae (M.ctrlFiltration_le t Z_j hZ_j)
        ((condExp_obsProcess_succ_eq_classProb M t j).mono fun _ h _ ↦ h),
      setIntegral_congr_fun (M.ctrlFiltration_le t Z_j hZ_j) (fun _ (hω : _ = 0) ↦ hω),
      integral_zero]
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
  exact hreal.resolve_right (measure_ne_top M.P _)

/-! ### Density representation by observable class -/

section ClassDensity

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}

/-- Unnormalized class density $\widetilde{z}_j(\cdot; \mu, u) = d(\widetilde{\mathcal{L}}_{u,j}\mu)
/ d\lambda_j$ with respect to a classwise reference measure $\lambda_j$. -/
noncomputable def unnormClassDensity (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (lam_j : Measure 𝒳) (μ : ProbabilityMeasure 𝒳) (u : 𝒰)
    (j : Fin (r + 1)) : 𝒳 → ℝ≥0∞ :=
  (unnormClassOp Part Q u j μ).rnDeriv lam_j

/-- Normalized class density $z_j(x'; \mu, u) = \widetilde{z}_j(x'; \mu, u) / \int_{O_j}
\widetilde{z}_j(y; \mu, u)\,\lambda_j(dy)$ with respect to $\lambda_j$. -/
noncomputable def normClassDensity (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    [IsMarkovKernel Q] (lam_j : Measure 𝒳) (μ : ProbabilityMeasure 𝒳) (u : 𝒰)
    (j : Fin (r + 1)) (x' : 𝒳) : ℝ≥0∞ :=
  unnormClassDensity Part Q lam_j μ u j x' /
    ∫⁻ y in Part.obsClass j, unnormClassDensity Part Q lam_j μ u j y ∂lam_j

theorem classProbENNReal_eq_setLIntegral_unnormClassDensity (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] {lam_j : Measure 𝒳} [SigmaFinite lam_j]
    {μ : ProbabilityMeasure 𝒳} {u : 𝒰} {j : Fin (r + 1)}
    (hac : unnormClassOp Part Q u j μ ≪ lam_j) :
    classProbENNReal Part Q μ u j =
      ∫⁻ x' in Part.obsClass j, unnormClassDensity Part Q lam_j μ u j x' ∂lam_j := by
  rw [unnormClassDensity, Measure.setLIntegral_rnDeriv hac, unnormClassOp_apply,
    inter_self, classProbENNReal]

theorem classProb_eq_setIntegral_unnormClassDensity (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] {lam_j : Measure 𝒳} [SigmaFinite lam_j]
    {μ : ProbabilityMeasure 𝒳} {u : 𝒰} {j : Fin (r + 1)}
    (hac : unnormClassOp Part Q u j μ ≪ lam_j) :
    classProb Part Q μ u j =
      ∫ x' in Part.obsClass j, (unnormClassDensity Part Q lam_j μ u j x').toReal ∂lam_j := by
  rw [unnormClassDensity, Measure.setIntegral_toReal_rnDeriv hac, Measure.real,
    unnormClassOp_apply, inter_self, classProb, Measure.real]

theorem filterUpdate_eq_withDensity_normClassDensity (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    (j : Fin (r + 1)) (hj : (Part.obsClass j).Nonempty) {lam_j : Measure 𝒳} [SigmaFinite lam_j]
    {μ : ProbabilityMeasure 𝒳} {u : 𝒰} (hac : unnormClassOp Part Q u j μ ≪ lam_j)
    (hpos : 0 < classProb Part Q μ u j) :
    (filterUpdate Part Q Z j hj μ u : Measure 𝒳) =
      lam_j.withDensity (normClassDensity Part Q lam_j μ u j) := by
  ext C hC
  rw [filterUpdate_toMeasure_apply_of_pos Part Q Z j hj hpos hC,
    classProbENNReal_eq_setLIntegral_unnormClassDensity Part Q hac,
    ← Measure.withDensity_rnDeriv_eq _ _ hac, withDensity_apply _ hC, withDensity_apply _ hC]
  simp only [normClassDensity, unnormClassDensity, div_eq_mul_inv]
  rw [lintegral_mul_const _ (Measure.measurable_rnDeriv _ _)]

theorem rnDeriv_filterUpdate_ae_eq_normClassDensity (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (Z : ZeroMassBranchReference Part)
    (j : Fin (r + 1)) (hj : (Part.obsClass j).Nonempty) {lam_j : Measure 𝒳} [SigmaFinite lam_j]
    {μ : ProbabilityMeasure 𝒳} {u : 𝒰} (hac : unnormClassOp Part Q u j μ ≪ lam_j)
    (hpos : 0 < classProb Part Q μ u j) :
    (filterUpdate Part Q Z j hj μ u : Measure 𝒳).rnDeriv lam_j =ᵐ[lam_j]
      normClassDensity Part Q lam_j μ u j := by
  rw [filterUpdate_eq_withDensity_normClassDensity Part Q Z j hj hac hpos]
  exact Measure.rnDeriv_withDensity lam_j ((Measure.measurable_rnDeriv _ _).div measurable_const)

/-- Existence of a jointly Borel measurable nonnegative class-dependent transition density
$q_j(x' \mid x, u)$ representing $Q(C \cap O_j \mid x, u)$ with respect to $\lambda_j$. -/
structure HasClassTransitionDensity (Part : ObservablePartition 𝒳 m r) (Q : Kernel (𝒳 × 𝒰) 𝒳)
    (j : Fin (r + 1)) (lam_j : Measure 𝒳) (q : 𝒳 → 𝒳 → 𝒰 → ℝ≥0∞) : Prop where
  /-- Joint Borel measurability of $(x', x, u) \mapsto q_j(x' \mid x, u)$. -/
  measurable_q : Measurable fun p : 𝒳 × 𝒳 × 𝒰 ↦ q p.1 p.2.1 p.2.2
  /-- Classwise transition density identity $Q(C \cap O_j \mid x, u) = \int_{C \cap O_j}
  q_j(x' \mid x, u)\,\lambda_j(dx')$ for all Borel sets $C$. -/
  apply_inter_obsClass : ∀ (x : 𝒳) (u : 𝒰) ⦃C : Set 𝒳⦄, MeasurableSet C →
    Q (x, u) (C ∩ Part.obsClass j) = ∫⁻ x' in C ∩ Part.obsClass j, q x' x u ∂lam_j

/-- Explicit integral formula $\mathbf{1}_{O_j}(x') \int_{\mathcal{X}} q_j(x' \mid x, u)\,\mu(dx)$
for the unnormalized class density induced by a class transition density $q_j$. -/
noncomputable def explicitUnnormClassDensity (Part : ObservablePartition 𝒳 m r)
    (q : 𝒳 → 𝒳 → 𝒰 → ℝ≥0∞) (j : Fin (r + 1)) (μ : ProbabilityMeasure 𝒳) (u : 𝒰) (x' : 𝒳) : ℝ≥0∞ :=
  (Part.obsClass j).indicator (fun x' ↦ ∫⁻ x, q x' x u ∂(μ : Measure 𝒳)) x'

/-- Normalized explicit class density $\widetilde{z}_j(x') / \int_{O_j} \widetilde{z}_j(y)\,
\lambda_j(dy)$ induced by a class transition density $q_j$. -/
noncomputable def explicitNormClassDensity (Part : ObservablePartition 𝒳 m r) (lam_j : Measure 𝒳)
    (q : 𝒳 → 𝒳 → 𝒰 → ℝ≥0∞) (j : Fin (r + 1)) (μ : ProbabilityMeasure 𝒳) (u : 𝒰) (x' : 𝒳) : ℝ≥0∞ :=
  explicitUnnormClassDensity Part q j μ u x' /
    ∫⁻ y in Part.obsClass j, explicitUnnormClassDensity Part q j μ u y ∂lam_j

theorem HasClassTransitionDensity.measurable_explicitUnnormClassDensity
    {Part : ObservablePartition 𝒳 m r} {Q : Kernel (𝒳 × 𝒰) 𝒳} {j : Fin (r + 1)}
    {lam_j : Measure 𝒳} {q : 𝒳 → 𝒳 → 𝒰 → ℝ≥0∞} (hq : HasClassTransitionDensity Part Q j lam_j q)
    (μ : ProbabilityMeasure 𝒳) (u : 𝒰) : Measurable (explicitUnnormClassDensity Part q j μ u) :=
  (hq.measurable_q.comp (measurable_fst.prodMk
    (measurable_snd.prodMk measurable_const))).lintegral_prod_right'.indicator
    (Part.measurableSet_obsClass j)

theorem HasClassTransitionDensity.unnormClassOp_eq_withDensity
    {Part : ObservablePartition 𝒳 m r} {Q : Kernel (𝒳 × 𝒰) 𝒳} [IsMarkovKernel Q]
    {j : Fin (r + 1)} {lam_j : Measure 𝒳} [SigmaFinite lam_j] {q : 𝒳 → 𝒳 → 𝒰 → ℝ≥0∞}
    (hq : HasClassTransitionDensity Part Q j lam_j q) (μ : ProbabilityMeasure 𝒳) (u : 𝒰) :
    unnormClassOp Part Q u j μ = lam_j.withDensity (explicitUnnormClassDensity Part q j μ u) := by
  ext C hC
  have hCJ : MeasurableSet (C ∩ Part.obsClass j) := hC.inter (Part.measurableSet_obsClass j)
  rw [unnormClassOp_apply, predictiveOp_toMeasure_apply _ _ _ hCJ, withDensity_apply _ hC]
  simp_rw [hq.apply_inter_obsClass _ u hC, ← lintegral_indicator hCJ]
  have hqu : Measurable fun p : 𝒳 × 𝒳 ↦
      (C ∩ Part.obsClass j).indicator (fun x' ↦ q x' p.1 u) p.2 :=
    (hq.measurable_q.comp (measurable_snd.prodMk
      (measurable_fst.prodMk measurable_const))).indicator (measurable_snd hCJ)
  rw [lintegral_lintegral_swap hqu.aemeasurable, ← lintegral_indicator hC]
  congr with x'
  by_cases hxC : x' ∈ C <;> by_cases hxJ : x' ∈ Part.obsClass j <;>
    simp [explicitUnnormClassDensity, hxC, hxJ]

theorem HasClassTransitionDensity.absolutelyContinuous_unnormClassOp
    {Part : ObservablePartition 𝒳 m r} {Q : Kernel (𝒳 × 𝒰) 𝒳} [IsMarkovKernel Q]
    {j : Fin (r + 1)} {lam_j : Measure 𝒳} [SigmaFinite lam_j] {q : 𝒳 → 𝒳 → 𝒰 → ℝ≥0∞}
    (hq : HasClassTransitionDensity Part Q j lam_j q) (μ : ProbabilityMeasure 𝒳) (u : 𝒰) :
    unnormClassOp Part Q u j μ ≪ lam_j := by
  rw [hq.unnormClassOp_eq_withDensity μ u]; exact withDensity_absolutelyContinuous _ _

theorem HasClassTransitionDensity.unnormClassDensity_ae_eq_explicit
    {Part : ObservablePartition 𝒳 m r} {Q : Kernel (𝒳 × 𝒰) 𝒳} [IsMarkovKernel Q]
    {j : Fin (r + 1)} {lam_j : Measure 𝒳} [SigmaFinite lam_j] {q : 𝒳 → 𝒳 → 𝒰 → ℝ≥0∞}
    (hq : HasClassTransitionDensity Part Q j lam_j q) (μ : ProbabilityMeasure 𝒳) (u : 𝒰) :
    unnormClassDensity Part Q lam_j μ u j =ᵐ[lam_j] explicitUnnormClassDensity Part q j μ u := by
  rw [unnormClassDensity, hq.unnormClassOp_eq_withDensity μ u]
  exact Measure.rnDeriv_withDensity lam_j (hq.measurable_explicitUnnormClassDensity μ u)

theorem HasClassTransitionDensity.filterUpdate_eq_withDensity_explicit
    {Part : ObservablePartition 𝒳 m r} {Q : Kernel (𝒳 × 𝒰) 𝒳} [IsMarkovKernel Q]
    (Z : ZeroMassBranchReference Part) {j : Fin (r + 1)} (hj : (Part.obsClass j).Nonempty)
    {lam_j : Measure 𝒳} [SigmaFinite lam_j] {q : 𝒳 → 𝒳 → 𝒰 → ℝ≥0∞}
    (hq : HasClassTransitionDensity Part Q j lam_j q) {μ : ProbabilityMeasure 𝒳} {u : 𝒰}
    (hpos : 0 < classProb Part Q μ u j) :
    (filterUpdate Part Q Z j hj μ u : Measure 𝒳) =
      lam_j.withDensity (explicitNormClassDensity Part lam_j q j μ u) := by
  ext C hC
  rw [filterUpdate_toMeasure_apply_of_pos Part Q Z j hj hpos hC,
    hq.unnormClassOp_eq_withDensity μ u, withDensity_apply _ hC, withDensity_apply _ hC]
  have h1 := congrArg (fun ν : Measure 𝒳 ↦ ν (Part.obsClass j))
    (hq.unnormClassOp_eq_withDensity μ u)
  rw [unnormClassOp_apply, inter_self, withDensity_apply _ (Part.measurableSet_obsClass j)] at h1
  rw [classProbENNReal, h1]
  simp only [explicitNormClassDensity, div_eq_mul_inv]
  rw [lintegral_mul_const _ (hq.measurable_explicitUnnormClassDensity μ u)]

theorem HasClassTransitionDensity.explicitUnnormClassDensity_of_withDensity
    {Part : ObservablePartition 𝒳 m r} {Q : Kernel (𝒳 × 𝒰) 𝒳} {j : Fin (r + 1)}
    {lam_j : Measure 𝒳} {q : 𝒳 → 𝒳 → 𝒰 → ℝ≥0∞} (hq : HasClassTransitionDensity Part Q j lam_j q)
    {k : Fin (r + 1)} {lam_k : Measure 𝒳} {z : 𝒳 → ℝ≥0∞} (hz : Measurable z)
    {μ : ProbabilityMeasure 𝒳}
    (hμ : (μ : Measure 𝒳) = (lam_k.restrict (Part.obsClass k)).withDensity z) (u : 𝒰) (x' : 𝒳) :
    explicitUnnormClassDensity Part q j μ u x' =
      (Part.obsClass j).indicator
        (fun x' ↦ ∫⁻ x in Part.obsClass k, q x' x u * z x ∂lam_k) x' := by
  have hqx : Measurable fun x : 𝒳 ↦ q x' x u :=
    hq.measurable_q.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  by_cases hx' : x' ∈ Part.obsClass j
  · rw [explicitUnnormClassDensity, indicator_of_mem hx', indicator_of_mem hx', hμ,
      lintegral_withDensity_eq_lintegral_mul _ hz hqx]
    exact lintegral_congr fun x ↦ mul_comm (z x) (q x' x u)
  · simp [explicitUnnormClassDensity, hx']

end ClassDensity

/-! ### Main recursive filtering theorem and recursive density corollary -/

private theorem exists_inter_obsProcess_eq_of_measurableSet_sup {Ω : Type*} {r : ℕ}
    (𝒢 : MeasurableSpace Ω) (Y_next : Ω → Fin (r + 1)) {E_set : Set Ω}
    (hE : MeasurableSet[𝒢 ⊔ MeasurableSpace.comap Y_next inferInstance] E_set) :
    ∀ j : Fin (r + 1), ∃ A : Set Ω,
      MeasurableSet[𝒢] A ∧ E_set ∩ {ω | Y_next ω = j} = A ∩ {ω | Y_next ω = j} := by
  let m_decomp : MeasurableSpace Ω :=
    { MeasurableSet' := fun S ↦ ∀ j : Fin (r + 1), ∃ A : Set Ω,
        MeasurableSet[𝒢] A ∧ S ∩ {ω | Y_next ω = j} = A ∩ {ω | Y_next ω = j}
      measurableSet_empty := fun _ ↦ ⟨∅, @MeasurableSet.empty Ω 𝒢, rfl⟩
      measurableSet_compl := fun S hS j ↦ by
        obtain ⟨A, hA, hSA⟩ := hS j
        refine ⟨Aᶜ, hA.compl, Set.ext fun ω ↦ ⟨fun ⟨hnS, hY⟩ ↦
          ⟨fun hAω ↦ hnS ((Set.ext_iff.mp hSA ω).mpr ⟨hAω, hY⟩).1, hY⟩,
          fun ⟨hnA, hY⟩ ↦ ⟨fun hSω ↦ hnA ((Set.ext_iff.mp hSA ω).mp ⟨hSω, hY⟩).1, hY⟩⟩⟩
      measurableSet_iUnion := fun f hf ↦ by
        choose A hA hSA using fun n j ↦ hf n j
        refine fun j ↦ ⟨⋃ n, A n j, MeasurableSet.iUnion (fun n ↦ hA n j), ?_⟩
        rw [iUnion_inter, iUnion_inter]; exact iUnion_congr fun n ↦ hSA n j }
  have hle : 𝒢 ⊔ MeasurableSpace.comap Y_next inferInstance ≤ m_decomp := by
    refine sup_le (fun A hA _ ↦ ⟨A, hA, rfl⟩) ?_
    rintro _ ⟨S, _, rfl⟩ j; classical
    by_cases hj : j ∈ S
    · refine ⟨Set.univ, @MeasurableSet.univ Ω 𝒢, Set.ext fun ω ↦ ?_⟩
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hj, h⟩⟩
    · refine ⟨∅, @MeasurableSet.empty Ω 𝒢, Set.ext fun ω ↦ ?_⟩
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, false_and,
        iff_false, not_and]
      exact fun hS hY ↦ hj (hY ▸ hS)
  exact hle E_set hE

section MainTheorem

variable {Ω 𝒳 𝒰 E V : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒰]
  [MeasurableSpace E] [MeasurableSpace V] {m r : ℕ}

private theorem isRegularCondProbVersion_random_filterUpdate
    (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (Z : ZeroMassBranchReference M.part) (t : ℕ) :
    IsRegularCondProbVersion (ctrlFiltration (obsProcess M.part M.X) M.U (t + 1)) M.P
      (M.ctrlFiltration_le (t + 1)) (M.X (t + 1))
      (fun ω ↦ filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z
        (obsProcess M.part M.X (t + 1) ω)
        ⟨M.X (t + 1) ω, M.part.mem_obsClass_obsClassMap (M.X (t + 1) ω)⟩
        (M.π t ω) (M.U t ω)) := by
  classical
  let Y := obsProcess M.part M.X
  let Q := stateKernel M.G M.measurable_G M.ν_η M.ν_ε
  have : IsMarkovKernel Q := inferInstance
  let π_cand : Ω → ProbabilityMeasure 𝒳 := fun ω ↦
    filterUpdate M.part Q Z (Y (t + 1) ω)
      ⟨M.X (t + 1) ω, M.part.mem_obsClass_obsClassMap (M.X (t + 1) ω)⟩ (M.π t ω) (M.U t ω)
  have hPair_t : Measurable[ctrlFiltration Y M.U t] (fun ω ↦ (M.π t ω, M.U t ω)) :=
    measurable_sub_prodMk (M.isRegular_π t).measurable (M.admissible.nonanticipative t)
  have hPair_next : Measurable[ctrlFiltration Y M.U (t + 1)] (fun ω ↦ (M.π t ω, M.U t ω)) :=
    hPair_t.mono (ctrlFiltration_mono Y M.U (Nat.le_succ t)) le_rfl
  have hY_next : Measurable[ctrlFiltration Y M.U (t + 1)] (Y (t + 1)) :=
    measurable_Y_ctrlFiltration Y M.U (le_refl (t + 1))
  have hm_cand : Measurable[ctrlFiltration Y M.U (t + 1)] π_cand := by
    rw [@ProbabilityMeasure.measurable_iff_forall_measurableSet_apply
      Ω 𝒳 (ctrlFiltration Y M.U (t + 1)) _]
    intro C hC
    have hsum_eq : (fun ω ↦ (π_cand ω : Measure 𝒳) C) = fun ω ↦
        ∑ j : Fin (r + 1), (if hj : (M.part.obsClass j).Nonempty then
          (Y (t + 1) ⁻¹' {j}).indicator
            (fun ω' ↦ (filterUpdate M.part Q Z j hj (M.π t ω') (M.U t ω') : Measure 𝒳) C) ω
        else 0) := by
      ext ω; rw [Finset.sum_eq_single (Y (t + 1) ω)]
      · have hj₀ : (M.part.obsClass (Y (t + 1) ω)).Nonempty :=
          ⟨M.X (t + 1) ω, M.part.mem_obsClass_obsClassMap (M.X (t + 1) ω)⟩
        split_ifs; simp [π_cand]
      · intro j _ hj_ne; split_ifs <;> simp [Ne.symm hj_ne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsum_eq]
    refine Finset.measurable_sum (m := ctrlFiltration Y M.U (t + 1)) Finset.univ fun j _ ↦ ?_
    split_ifs with hj
    · have hm_upd := ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp
        (measurable_filterUpdate M.part Q Z j hj) C hC
      have hm_ω : Measurable[ctrlFiltration Y M.U (t + 1)]
          (fun ω' ↦ (filterUpdate M.part Q Z j hj (M.π t ω') (M.U t ω') : Measure 𝒳) C) :=
        fun _ hs ↦ hPair_next (hm_upd hs)
      exact hm_ω.indicator (hY_next (measurableSet_singleton j))
    · exact measurable_const
  refine ⟨hm_cand, fun C hC ↦ ?_⟩
  have hSM_cand : StronglyMeasurable[ctrlFiltration Y M.U (t + 1)]
      (fun ω ↦ (π_cand ω : Measure 𝒳).real C) :=
    ((@ProbabilityMeasure.measurable_iff_forall_measurableSet_apply
      Ω 𝒳 (ctrlFiltration Y M.U (t + 1)) _ _).mp hm_cand C hC).ennreal_toReal.stronglyMeasurable
  have hInt_cand : Integrable (fun ω ↦ (π_cand ω : Measure 𝒳).real C) M.P :=
    Integrable.of_bound (hSM_cand.mono (M.ctrlFiltration_le (t + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
  have hInt_ind : Integrable ((C.indicator fun _ ↦ (1 : ℝ)) ∘ M.X (t + 1)) M.P :=
    (integrable_const (1 : ℝ)).indicator (M.measurable_X (t + 1) hC)
  refine ae_eq_condExp_of_forall_setIntegral_eq (M.ctrlFiltration_le (t + 1)) hInt_ind
    (fun _ _ _ ↦ hInt_cand.integrableOn) (fun E_set hE _ ↦ ?_) hSM_cand.aestronglyMeasurable
  have hE' : MeasurableSet[ctrlFiltration Y M.U t ⊔
      MeasurableSpace.comap (Y (t + 1)) inferInstance] E_set := by
    rwa [← ctrlFiltration_succ_of_measurable_U (M.admissible.nonanticipative t)]
  choose A_fam hA_fam hEA_fam using
    exists_inter_obsProcess_eq_of_measurableSet_sup (ctrlFiltration Y M.U t) (Y (t + 1)) hE'
  have hpart_disj : Pairwise fun j k : Fin (r + 1) ↦
      Disjoint (E_set ∩ {ω | Y (t + 1) ω = j}) (E_set ∩ {ω | Y (t + 1) ω = k}) :=
    fun _ _ hjk ↦ Disjoint.mono inter_subset_right inter_subset_right
      (Set.disjoint_left.mpr fun _ hj hk ↦ hjk (hj.symm.trans hk))
  have hpart_meas : ∀ j : Fin (r + 1), MeasurableSet (E_set ∩ {ω | Y (t + 1) ω = j}) :=
    fun j ↦ (M.ctrlFiltration_le (t + 1) E_set hE).inter
      (M.ctrlFiltration_le (t + 1) _ (hY_next (measurableSet_singleton j)))
  have hpart_union : (⋃ j ∈ (Finset.univ : Finset (Fin (r + 1))),
      E_set ∩ {ω | Y (t + 1) ω = j}) = E_set := by ext ω; simp
  conv_lhs => rw [← hpart_union]
  conv_rhs => rw [← hpart_union]
  rw [integral_biUnion_finset Finset.univ (fun j _ ↦ hpart_meas j)
      (fun _ _ _ _ hjk ↦ hpart_disj hjk) (fun _ _ ↦ hInt_ind.integrableOn),
    integral_biUnion_finset Finset.univ (fun j _ ↦ hpart_meas j)
      (fun _ _ _ _ hjk ↦ hpart_disj hjk) (fun _ _ ↦ hInt_cand.integrableOn)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hEA_fam j]
  by_cases hj : (M.part.obsClass j).Nonempty
  · let A := A_fam j
    have hA : MeasurableSet[ctrlFiltration Y M.U t] A := hA_fam j
    let S_pos : Set Ω := {ω | 0 < classProb M.part Q (M.π t ω) (M.U t ω) j}
    let S_zero : Set Ω := {ω | classProb M.part Q (M.π t ω) (M.U t ω) j = 0}
    have hp_meas : Measurable[ctrlFiltration Y M.U t]
        (fun ω ↦ classProb M.part Q (M.π t ω) (M.U t ω) j) :=
      fun _ hs ↦ hPair_t (measurable_classProb M.part Q j hs)
    have hS_pos : MeasurableSet[ctrlFiltration Y M.U t] S_pos := hp_meas measurableSet_Ioi
    have hS_zero : MeasurableSet[ctrlFiltration Y M.U t] S_zero :=
      hp_meas (measurableSet_singleton 0)
    have hnull : M.P ((A ∩ S_zero) ∩ {ω | Y (t + 1) ω = j}) = 0 := by
      refine measure_mono_null ?_ (measure_obsProcess_succ_eq_and_classProb_eq_zero M t j)
      exact fun _ ⟨⟨_, h0⟩, hy⟩ ↦ ⟨hy, h0⟩
    have hsplit : A ∩ {ω | Y (t + 1) ω = j} =
        ((A ∩ S_pos) ∩ {ω | Y (t + 1) ω = j}) ∪ ((A ∩ S_zero) ∩ {ω | Y (t + 1) ω = j}) := by
      ext ω; simp only [mem_inter_iff, mem_union, mem_ofPred_eq, S_pos, S_zero]
      exact ⟨fun ⟨hωA, hωY⟩ ↦ ((classProb_nonneg M.part Q (M.π t ω) (M.U t ω) j).lt_or_eq).imp
          (fun hpos ↦ ⟨⟨hωA, hpos⟩, hωY⟩) (fun hzero ↦ ⟨⟨hωA, hzero.symm⟩, hωY⟩),
        fun h ↦ h.elim (fun ⟨⟨hωA, _⟩, hωY⟩ ↦ ⟨hωA, hωY⟩) (fun ⟨⟨hωA, _⟩, hωY⟩ ↦ ⟨hωA, hωY⟩)⟩
    have hdisj_split : Disjoint ((A ∩ S_pos) ∩ {ω | Y (t + 1) ω = j})
        ((A ∩ S_zero) ∩ {ω | Y (t + 1) ω = j}) :=
      Set.disjoint_left.mpr fun _ ⟨⟨_, hpos⟩, _⟩ ⟨⟨_, h0⟩, _⟩ ↦ hpos.ne' h0
    have hm_Y_j : MeasurableSet {ω | Y (t + 1) ω = j} :=
      M.ctrlFiltration_le (t + 1) _ (hY_next (measurableSet_singleton j))
    have hm_pos_inter : MeasurableSet ((A ∩ S_pos) ∩ {ω | Y (t + 1) ω = j}) :=
      (M.ctrlFiltration_le t _ (hA.inter hS_pos)).inter hm_Y_j
    have hm_zero_inter : MeasurableSet ((A ∩ S_zero) ∩ {ω | Y (t + 1) ω = j}) :=
      (M.ctrlFiltration_le t _ (hA.inter hS_zero)).inter hm_Y_j
    rw [hsplit, setIntegral_union hdisj_split hm_zero_inter hInt_ind.integrableOn
        hInt_ind.integrableOn,
      setIntegral_union hdisj_split hm_zero_inter hInt_cand.integrableOn hInt_cand.integrableOn,
      setIntegral_measure_zero _ hnull, setIntegral_measure_zero _ hnull, add_zero, add_zero]
    let A_pos := A ∩ S_pos
    have hA_pos : MeasurableSet[ctrlFiltration Y M.U t] A_pos := hA.inter hS_pos
    let g : Ω → ℝ := S_pos.indicator fun ω ↦
      (unnormClassOp M.part Q (M.U t ω) j (M.π t ω)).real C /
        classProb M.part Q (M.π t ω) (M.U t ω) j
    have hm_num : Measurable fun p : ProbabilityMeasure 𝒳 × 𝒰 ↦
        (unnormClassOp M.part Q p.2 j p.1).real C := by
      simpa only [Measure.real, unnormClassOp_apply] using
        (ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp
          (measurable_predictiveOp Q) (C ∩ M.part.obsClass j)
          (hC.inter (M.part.measurableSet_obsClass j))).ennreal_toReal
    have hunnorm_meas : Measurable[ctrlFiltration Y M.U t]
        (fun ω ↦ (unnormClassOp M.part Q (M.U t ω) j (M.π t ω)).real C) :=
      fun _ hs ↦ hPair_t (hm_num hs)
    have hg_sm : StronglyMeasurable[ctrlFiltration Y M.U t] g :=
      ((hunnorm_meas.div hp_meas).indicator hS_pos).stronglyMeasurable
    have hg_bdd : ∀ ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
      by_cases hω : ω ∈ S_pos
      · have hpos : 0 < classProb M.part Q (M.π t ω) (M.U t ω) j := hω
        dsimp only [g]
        rw [indicator_of_mem hω, Real.norm_of_nonneg (div_nonneg measureReal_nonneg hpos.le)]
        refine (div_le_one hpos).mpr ?_; rw [← unnormClassOp_real_univ_eq]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ C))
      · simp [g, hω]
    have hcand_on : EqOn (fun ω ↦ (π_cand ω : Measure 𝒳).real C) g
        (A_pos ∩ {ω | Y (t + 1) ω = j}) := by
      rintro ω ⟨⟨_, hpos⟩, hωY⟩; dsimp only [π_cand, g]; rw [indicator_of_mem hpos]
      have hupd : filterUpdate M.part Q Z (Y (t + 1) ω)
          ⟨M.X (t + 1) ω, M.part.mem_obsClass_obsClassMap (M.X (t + 1) ω)⟩
          (M.π t ω) (M.U t ω) = filterUpdate M.part Q Z j hj (M.π t ω) (M.U t ω) := by
        cases hωY; rfl
      rw [hupd, filterUpdate_real_apply_of_pos M.part Q Z j hj hpos hC]
    rw [setIntegral_congr_fun hm_pos_inter hcand_on]
    let indY : Ω → ℝ := {ω | Y (t + 1) ω = j}.indicator (fun _ ↦ (1 : ℝ))
    have hindY_meas : Measurable indY := measurable_const.indicator hm_Y_j
    have hindY_int : Integrable indY M.P := (integrable_const (1 : ℝ)).indicator hm_Y_j
    have hg_mul_int : Integrable (g * indY) M.P :=
      Integrable.of_bound
        (((hg_sm.mono (M.ctrlFiltration_le t)).measurable).mul hindY_meas).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          dsimp only [Pi.mul_apply, indY]
          by_cases hy : Y (t + 1) ω = j
          · rw [indicator_of_mem hy, mul_one]; exact hg_bdd ω
          · simp [hy])
    have hrhs_prod : ∫ ω in A_pos ∩ {ω | Y (t + 1) ω = j}, g ω ∂M.P =
        ∫ ω in A_pos, (g * indY) ω ∂M.P := by
      rw [← setIntegral_indicator hm_Y_j]; congr with ω
      by_cases hy : Y (t + 1) ω = j <;> simp [indY, hy]
    have hae_on : ∀ᵐ ω ∂M.P, ω ∈ A_pos →
        M.P[g * indY | ctrlFiltration Y M.U t] ω =
          (unnormClassOp M.part Q (M.U t ω) j (M.π t ω)).real C := by
      refine ((condExp_mul_of_stronglyMeasurable_left hg_sm hg_mul_int hindY_int).and
        (condExp_obsProcess_succ_eq_classProb M t j)).mono fun ω ⟨hmul, hprob⟩ ⟨_, hpos⟩ ↦ ?_
      have hpos' : 0 < classProb M.part Q (M.π t ω) (M.U t ω) j := hpos
      rw [hmul, Pi.mul_apply, hprob]
      dsimp only [g]; rw [indicator_of_mem hpos, div_mul_cancel₀ _ hpos'.ne']
    rw [hrhs_prod, ← setIntegral_condExp (M.ctrlFiltration_le t) hg_mul_int hA_pos,
      setIntegral_congr_ae (M.ctrlFiltration_le t A_pos hA_pos) hae_on]
    have hjoint_int : Integrable (fun ω ↦ C.indicator (fun _ ↦ (1 : ℝ)) (M.X (t + 1) ω) *
        indY ω) M.P :=
      Integrable.of_bound
        (((measurable_const.indicator hC).comp (M.measurable_X (t + 1))).mul
          hindY_meas).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          by_cases hx : M.X (t + 1) ω ∈ C <;> by_cases hy : Y (t + 1) ω = j <;> simp [indY, hx, hy])
    rw [← setIntegral_congr_ae (M.ctrlFiltration_le t A_pos hA_pos)
        ((condExp_state_obsProcess_eq_unnormClassOp M t j hC).mono fun _ h _ ↦ h),
      setIntegral_condExp (M.ctrlFiltration_le t) hjoint_int hA_pos,
      ← setIntegral_indicator hm_Y_j]
    congr with ω; by_cases hy : Y (t + 1) ω = j <;> simp [indY, hy]
  · have hempty : {ω | Y (t + 1) ω = j} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hY ↦
        hj ⟨M.X (t + 1) ω, (obsProcess_eq_iff M.part M.X (t + 1) ω j).mp hY⟩
    simp [hempty]

/-- Random-label recursive filtering identity $\pi_{t+1} = \Phi_{Y_{t+1}}(\pi_t, U_t)$ holding
$\mathbb{P}$-almost surely at every stage $t \in \mathbb{N}$. -/
theorem random_filter_recursion (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r)
    (Z : ZeroMassBranchReference M.part) (t : ℕ) :
    ∀ᵐ ω ∂M.P, M.π (t + 1) ω =
      filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z
        (obsProcess M.part M.X (t + 1) ω)
        ⟨M.X (t + 1) ω, M.part.mem_obsClass_obsClassMap (M.X (t + 1) ω)⟩
        (M.π t ω) (M.U t ω) := by
  have := M.standardBorel_𝒳
  exact (M.isRegular_π (t + 1)).ae_eq (isRegularCondProbVersion_random_filterUpdate M Z t)

theorem filter_eq_on_reachable_ae (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r)
    (Z : ZeroMassBranchReference M.part) (t : ℕ)
    (j : Fin (r + 1)) (hj : (M.part.obsClass j).Nonempty) :
    ∀ᵐ ω ∂M.P, obsProcess M.part M.X (t + 1) ω = j →
      0 < classProb M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) (M.π t ω) (M.U t ω) j →
      M.π (t + 1) ω =
        filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z j hj
          (M.π t ω) (M.U t ω) ∧
      ∀ ⦃C : Set 𝒳⦄, MeasurableSet C →
        (M.π (t + 1) ω : Measure 𝒳) C =
          unnormClassOp M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
            (M.U t ω) j (M.π t ω) C /
          unnormClassOp M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
            (M.U t ω) j (M.π t ω) Set.univ := by
  refine (random_filter_recursion M Z t).mono fun ω hrec hY hpos ↦ ?_
  have hupd : M.π (t + 1) ω =
      filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z j hj
        (M.π t ω) (M.U t ω) := by rw [hrec]; cases hY; rfl
  exact ⟨hupd, fun _ hC ↦ by
    rw [hupd, filterUpdate_toMeasure_apply_of_pos _ _ Z j hj hpos hC, unnormClassOp_univ_eq]⟩

/-- Main recursive filtering theorem under finite partition-based observations, combining
(i) one-step predictive propagation $\pi_{t+1}^- = \mathcal{L}_{U_t}\pi_t$,
(ii) class-restricted unnormalized conditional expectation and triple-integral representation,
(iii) total mass identity $\widetilde{\pi}_{t+1}^j(\mathcal{X}) = p_j(\pi_t, U_t) =
\mathbb{P}(Y_{t+1} = j \mid \mathcal{H}_t)$, and
(iv) reachable classwise Bayes normalization together with the almost-sure random-label recursion
$\pi_{t+1} = \Phi_{Y_{t+1}}(\pi_t, U_t)$. -/
theorem recursive_filter_main (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r)
    (Z : ZeroMassBranchReference M.part) (t : ℕ) :
    (M.π_pred t =ᵐ[M.P] fun ω ↦
      predictiveOp (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) (M.U t ω) (M.π t ω)) ∧
    (∀ (j : Fin (r + 1)) ⦃C : Set 𝒳⦄, MeasurableSet C →
      M.P[(fun ω ↦ C.indicator (fun _ ↦ (1 : ℝ)) (M.X (t + 1) ω) *
          {ω' | obsProcess M.part M.X (t + 1) ω' = j}.indicator (fun _ ↦ (1 : ℝ)) ω) |
        ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
      (fun ω ↦ (unnormClassOp M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
        (M.U t ω) j (M.π t ω)).real C) ∧
      ∀ ω, unnormClassOp M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
          (M.U t ω) j (M.π t ω) C =
        ∫⁻ x, ∫⁻ e, ∫⁻ v, (C ∩ M.part.obsClass j).indicator (fun _ ↦ (1 : ℝ≥0∞))
          (M.G (x, M.U t ω, e, v)) ∂M.ν_ε ∂M.ν_η ∂(M.π t ω : Measure 𝒳)) ∧
    (∀ j : Fin (r + 1),
      (∀ ω, (unnormClassOp M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
          (M.U t ω) j (M.π t ω)).real Set.univ =
        classProb M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) (M.π t ω) (M.U t ω) j) ∧
      M.P[{ω | obsProcess M.part M.X (t + 1) ω = j}.indicator (fun _ ↦ (1 : ℝ)) |
        ctrlFiltration (obsProcess M.part M.X) M.U t] =ᵐ[M.P]
      fun ω ↦ classProb M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
        (M.π t ω) (M.U t ω) j) ∧
    ((∀ (j : Fin (r + 1)) (hj : (M.part.obsClass j).Nonempty),
      ∀ᵐ ω ∂M.P, obsProcess M.part M.X (t + 1) ω = j →
        0 < classProb M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
          (M.π t ω) (M.U t ω) j →
        M.π (t + 1) ω =
          filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z j hj
            (M.π t ω) (M.U t ω) ∧
        ∀ ⦃C : Set 𝒳⦄, MeasurableSet C →
          (M.π (t + 1) ω : Measure 𝒳) C =
            unnormClassOp M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
              (M.U t ω) j (M.π t ω) C /
            unnormClassOp M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
              (M.U t ω) j (M.π t ω) Set.univ) ∧
      (∀ᵐ ω ∂M.P, M.π (t + 1) ω =
        filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z
          (obsProcess M.part M.X (t + 1) ω)
          ⟨M.X (t + 1) ω, M.part.mem_obsClass_obsClassMap (M.X (t + 1) ω)⟩
          (M.π t ω) (M.U t ω))) :=
  ⟨one_step_prediction M t,
    fun j _ hC ↦ ⟨condExp_state_obsProcess_eq_unnormClassOp M t j hC,
      fun ω ↦ unnormClassOp_stateKernel_apply M.part M.G M.measurable_G M.ν_η M.ν_ε
        (M.U t ω) j (M.π t ω) hC⟩,
    fun j ↦ ⟨fun ω ↦ unnormClassOp_real_univ_eq M.part _ (M.U t ω) j (M.π t ω),
      condExp_obsProcess_succ_eq_classProb M t j⟩,
    ⟨fun j hj ↦ filter_eq_on_reachable_ae M Z t j hj, random_filter_recursion M Z t⟩⟩

/-- Recursive posterior density representation on $\{Y_{t+1} = j,\; p_j(\pi_t, U_t) > 0\}$ when
each nonempty observable class admits a transition density $q_j$ with respect to $\lambda_j$. -/
theorem recursive_posterior_density (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r)
    (lam : Fin (r + 1) → Measure 𝒳) [∀ j, SigmaFinite (lam j)]
    (q : Fin (r + 1) → 𝒳 → 𝒳 → 𝒰 → ℝ≥0∞)
    (hq : ∀ j, (M.part.obsClass j).Nonempty →
      HasClassTransitionDensity M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) j (lam j) (q j))
    (t : ℕ) (j : Fin (r + 1)) :
    ∀ᵐ ω ∂M.P, obsProcess M.part M.X (t + 1) ω = j →
      0 < classProb M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) (M.π t ω) (M.U t ω) j →
      (M.π (t + 1) ω : Measure 𝒳) =
        (lam j).withDensity
          (explicitNormClassDensity M.part (lam j) (q j) j (M.π t ω) (M.U t ω)) := by
  obtain ⟨Z⟩ := ZeroMassBranchReference.nonempty M.part
  refine (random_filter_recursion M Z t).mono fun ω hrec hY hpos ↦ ?_
  have hj : (M.part.obsClass j).Nonempty :=
    ⟨M.X (t + 1) ω, (obsProcess_eq_iff M.part M.X (t + 1) ω j).mp hY⟩
  have hupd : M.π (t + 1) ω =
      filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z j hj
        (M.π t ω) (M.U t ω) := by rw [hrec]; cases hY; rfl
  rw [hupd]; exact (hq j hj).filterUpdate_eq_withDensity_explicit Z hj hpos

/-- Density-to-density propagation formula when the prior filtered law $\pi_t(\omega)$ admits a
class-dependent density $z_t^k$ with respect to $\lambda_k$ on $O_k$. -/
theorem recursive_density_to_density (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r)
    (lam : Fin (r + 1) → Measure 𝒳) (q : Fin (r + 1) → 𝒳 → 𝒳 → 𝒰 → ℝ≥0∞) {j k : Fin (r + 1)}
    (hq : HasClassTransitionDensity M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
      j (lam j) (q j))
    {t : ℕ} {ω : Ω} {z_t : 𝒳 → ℝ≥0∞} (hz_t : Measurable z_t)
    (hπ_t : (M.π t ω : Measure 𝒳) = ((lam k).restrict (M.part.obsClass k)).withDensity z_t)
    (x' : 𝒳) :
    explicitUnnormClassDensity M.part (q j) j (M.π t ω) (M.U t ω) x' =
      (M.part.obsClass j).indicator
        (fun x' ↦ ∫⁻ x in M.part.obsClass k, q j x' x (M.U t ω) * z_t x ∂lam k) x' :=
  hq.explicitUnnormClassDensity_of_withDensity hz_t hπ_t (M.U t ω) x'

/-! ### Well-posedness of the filtering maps and trajectory invariance -/

/-- Changing the zero-mass reference family $\rho_j$ leaves the entire sample-path sequence of
posterior filter updates $\Phi_{Y_{t+1}}(\pi_t, U_t)$ unchanged $\mathbb{P}$-almost surely. -/
theorem random_filter_traj_ae_eq_of_zeroMassBranchReference
    (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r) (Z₁ Z₂ : ZeroMassBranchReference M.part) :
    ∀ᵐ ω ∂M.P, ∀ t : ℕ,
      filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z₁
        (obsProcess M.part M.X (t + 1) ω)
        ⟨M.X (t + 1) ω, M.part.mem_obsClass_obsClassMap (M.X (t + 1) ω)⟩
        (M.π t ω) (M.U t ω) =
      filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z₂
        (obsProcess M.part M.X (t + 1) ω)
        ⟨M.X (t + 1) ω, M.part.mem_obsClass_obsClassMap (M.X (t + 1) ω)⟩
        (M.π t ω) (M.U t ω) :=
  ae_all_iff.mpr fun t ↦
    ((random_filter_recursion M Z₁ t).and (random_filter_recursion M Z₂ t)).mono
      fun _ ⟨h₁, h₂⟩ ↦ h₁.symm.trans h₂

/-- The induced probability law of the reachable information-state trajectory
$t \mapsto (Y_{t+1}, \Phi_{Y_{t+1}}(\pi_t, U_t))$ is invariant under the choice of zero-mass
branch reference measures $\rho_j$. -/
theorem map_random_filter_traj_eq (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r)
    (Z₁ Z₂ : ZeroMassBranchReference M.part) :
    M.P.map (fun ω (t : ℕ) ↦ (obsProcess M.part M.X (t + 1) ω,
      filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z₁
        (obsProcess M.part M.X (t + 1) ω)
        ⟨M.X (t + 1) ω, M.part.mem_obsClass_obsClassMap (M.X (t + 1) ω)⟩
        (M.π t ω) (M.U t ω))) =
    M.P.map (fun ω (t : ℕ) ↦ (obsProcess M.part M.X (t + 1) ω,
      filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z₂
        (obsProcess M.part M.X (t + 1) ω)
        ⟨M.X (t + 1) ω, M.part.mem_obsClass_obsClassMap (M.X (t + 1) ω)⟩
        (M.π t ω) (M.U t ω))) :=
  Measure.map_congr <| (random_filter_traj_ae_eq_of_zeroMassBranchReference M Z₁ Z₂).mono
    fun _ hω ↦ funext fun t ↦ congrArg (Prod.mk _) (hω t)

/-- Consolidated well-posedness properties of the filtering operators on $\mathcal{P}(\mathcal{X})$:
probability-measure preservation of $\mathcal{L}_u$, finite support on $O_j$ of
$\widetilde{\mathcal{L}}_{u,j}\mu$, Borel measurability and unit simplex sum of $p_j$, Borel
measurability and class-concentration of $\Phi_j$, and invariance of the reachable information-state
trajectory law with respect to $\rho_j$. -/
theorem filter_well_posedness (M : BasicModelAssumptions Ω 𝒳 𝒰 E V m r)
    (Z₁ Z₂ : ZeroMassBranchReference M.part) :
    (∀ (μ : ProbabilityMeasure 𝒳) (u : 𝒰),
      (predictiveOp (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) u μ : Measure 𝒳) Set.univ = 1) ∧
    (∀ (μ : ProbabilityMeasure 𝒳) (u : 𝒰) (j : Fin (r + 1)),
      unnormClassOp M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) u j μ Set.univ ≤ 1 ∧
      unnormClassOp M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
        u j μ (M.part.obsClass j)ᶜ = 0) ∧
    ((∀ j : Fin (r + 1), Measurable fun p : ProbabilityMeasure 𝒳 × 𝒰 ↦
        classProb M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) p.1 p.2 j) ∧
      ∀ (μ : ProbabilityMeasure 𝒳) (u : 𝒰),
        ∑ j : Fin (r + 1),
          classProb M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) μ u j = 1) ∧
    (∀ (j : Fin (r + 1)) (hj : (M.part.obsClass j).Nonempty),
      (Measurable fun p : ProbabilityMeasure 𝒳 × 𝒰 ↦
        filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z₁ j hj p.1 p.2) ∧
      ∀ (μ : ProbabilityMeasure 𝒳) (u : 𝒰),
        (filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε)
          Z₁ j hj μ u : Measure 𝒳) (M.part.obsClass j) = 1) ∧
    (M.P.map (fun ω (t : ℕ) ↦ (obsProcess M.part M.X (t + 1) ω,
        filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z₁
          (obsProcess M.part M.X (t + 1) ω)
          ⟨M.X (t + 1) ω, M.part.mem_obsClass_obsClassMap (M.X (t + 1) ω)⟩
          (M.π t ω) (M.U t ω))) =
      M.P.map (fun ω (t : ℕ) ↦ (obsProcess M.part M.X (t + 1) ω,
        filterUpdate M.part (stateKernel M.G M.measurable_G M.ν_η M.ν_ε) Z₂
          (obsProcess M.part M.X (t + 1) ω)
          ⟨M.X (t + 1) ω, M.part.mem_obsClass_obsClassMap (M.X (t + 1) ω)⟩
          (M.π t ω) (M.U t ω)))) := by
  let Q := stateKernel M.G M.measurable_G M.ν_η M.ν_ε
  have : IsMarkovKernel Q := inferInstance
  exact ⟨fun _ _ ↦ measure_univ,
    fun _ _ _ ↦ ⟨by rw [unnormClassOp_univ_eq]; exact prob_le_one,
      unnormClassOp_compl_obsClass _ _ _ _ _⟩,
    ⟨fun j ↦ measurable_classProb M.part Q j, fun μ u ↦ sum_classProb_eq_one M.part Q μ u⟩,
    fun j hj ↦ ⟨measurable_filterUpdate M.part Q Z₁ j hj,
      fun μ u ↦ filterUpdate_obsClass_eq_one M.part Q Z₁ j hj μ u⟩,
    map_random_filter_traj_eq M Z₁ Z₂⟩

end MainTheorem

/-! ### Relation with classical unnormalized filtering -/

section ClassicalLikelihood

variable {𝒳 𝒰 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] {m r : ℕ}

/-- Deterministic indicator likelihood $g_j(x') = \mathbf{1}_{O_j}(x')$ associated with observable
class $O_j$. -/
noncomputable def classLikelihood (Part : ObservablePartition 𝒳 m r) (j : Fin (r + 1)) :
    𝒳 → ℝ≥0∞ :=
  (Part.obsClass j).indicator 1

@[simp, grind =]
theorem classLikelihood_apply (Part : ObservablePartition 𝒳 m r) (j : Fin (r + 1)) (x' : 𝒳) :
    classLikelihood Part j x' = (Part.obsClass j).indicator 1 x' := rfl

theorem measurable_classLikelihood (Part : ObservablePartition 𝒳 m r) (j : Fin (r + 1)) :
    Measurable (classLikelihood Part j) :=
  measurable_const.indicator (Part.measurableSet_obsClass j)

/-- Discrete-time prediction–likelihood representation
$\widetilde{\mathcal{L}}_{u,j}\mu(C) = \int_{\mathcal{X}} \int_{\mathcal{X}} \mathbf{1}_C(x')
g_j(x')\,Q(dx' \mid x, u)\,\mu(dx)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem unnormClassOp_eq_likelihood_lintegral (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (u : 𝒰) (j : Fin (r + 1))
    (μ : ProbabilityMeasure 𝒳) {C : Set 𝒳} (hC : MeasurableSet C) :
    unnormClassOp Part Q u j μ C =
      ∫⁻ x, ∫⁻ x', C.indicator 1 x' * classLikelihood Part j x' ∂Q (x, u) ∂(μ : Measure 𝒳) := by
  have hCJ : MeasurableSet (C ∩ Part.obsClass j) := hC.inter (Part.measurableSet_obsClass j)
  have h1 : Measurable ((C ∩ Part.obsClass j).indicator (1 : 𝒳 → ℝ≥0∞)) :=
    measurable_one.indicator hCJ
  rw [unnormClassOp_apply, ← lintegral_indicator_one hCJ, lintegral_predictiveOp Q u μ h1]
  congr with x; congr with x'
  by_cases hxC : x' ∈ C <;> by_cases hxJ : x' ∈ Part.obsClass j <;> simp [hxC, hxJ]

/-- Real-valued discrete-time prediction–likelihood representation of
$\widetilde{\mathcal{L}}_{u,j}\mu(C)$. -/
theorem unnormClassOp_real_eq_likelihood_integral (Part : ObservablePartition 𝒳 m r)
    (Q : Kernel (𝒳 × 𝒰) 𝒳) [IsMarkovKernel Q] (u : 𝒰) (j : Fin (r + 1))
    (μ : ProbabilityMeasure 𝒳) {C : Set 𝒳} (hC : MeasurableSet C) :
    (unnormClassOp Part Q u j μ).real C =
      ∫ x, ∫ x', C.indicator (1 : 𝒳 → ℝ) x' * (classLikelihood Part j x').toReal
        ∂Q (x, u) ∂(μ : Measure 𝒳) := by
  have hCJ : MeasurableSet (C ∩ Part.obsClass j) := hC.inter (Part.measurableSet_obsClass j)
  let φ : 𝒳 → ℝ := (C ∩ Part.obsClass j).indicator 1
  have hφ_eq : φ = fun x' ↦ C.indicator (1 : 𝒳 → ℝ) x' * (classLikelihood Part j x').toReal := by
    ext x'; by_cases hxC : x' ∈ C <;> by_cases hxJ : x' ∈ Part.obsClass j <;> simp [φ, hxC, hxJ]
  have hInt : Integrable φ (predictiveOp Q u μ : Measure 𝒳) :=
    (integrable_const (1 : ℝ)).indicator hCJ
  have h1 : (unnormClassOp Part Q u j μ).real C =
      ∫ x', φ x' ∂(predictiveOp Q u μ : Measure 𝒳) := by
    rw [integral_indicator_one hCJ]; simp [Measure.real]
  rw [h1, integral_predictiveOp Q u μ hInt]; simp_rw [hφ_eq]

end ClassicalLikelihood

end Papers.arxiv_2608_13825
